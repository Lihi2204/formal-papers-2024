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

public import Papers.arxiv_2403_02198.RestrictionRecognizers

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Theorem 3 Definitions, General DAG Recognizer, and Structural Bounds

Provides the general polynomial-time DAG recognizer `isDAGBool`, the Theorem 3 restriction
`PerfectSchedDAGRestriction` and its polynomial-time recognizer, and the reduction construction
`thm3RedCore` together with its structural bounds (DAG rank, degrees, amounts, assets).
-/

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Reusable Polynomial-Time General DAG Recognizer -/

/-- General polynomial-time Boolean DAG recognizer: iterates `dagStep I` `I.initAssets.length`
times from `List.replicate I.initAssets.length true` and checks that no vertex remains active. -/
@[expose] def isDAGBool (I : IDMInstance) : Bool :=
  ((List.range I.initAssets.length).foldl (fun acc _ => dagStep I acc)
    (List.replicate I.initAssets.length true)).all fun b => !b

private lemma foldl_dagStep_eq_dagReachVec (I : IDMInstance) (k : ℕ) :
    (List.range k).foldl (fun acc _ => dagStep I acc)
      (List.replicate I.initAssets.length true) = dagReachVec I k := by
  induction k with
  | zero => simp [dagReachVec_zero]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih]
    rfl

private lemma isDAG_iff_maxPathLen_pred {I : IDMInstance} (hI : I.IsWellFormed) :
    I.IsDAG ↔ I.IsDAGWithMaxPathLen (I.numNodes - 1) := by
  constructor
  · rintro ⟨ord, hord⟩
    refine ⟨fun v => (Finset.range I.numNodes |>.filter fun u => ord u < ord v).card,
      fun v hv => ?_, fun d hd => ?_⟩
    · have hsub : (Finset.range I.numNodes).filter (fun u => ord u < ord v) ⊆
          (Finset.range I.numNodes).erase v := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase] at hu ⊢
        exact ⟨fun h => by subst h; exact lt_irrefl _ hu.2, hu.1⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hv), Finset.card_range] at hcard
      exact hcard
    · apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨d.debtor, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨(hI.2 d hd).1, hord d hd⟩
        · simp
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
        exact ⟨hu.1, hu.2.trans (hord d hd)⟩
  · exact IDMInstance.IsDAGWithMaxPathLen.isDAG

theorem isDAGBool_eq_true_iff {I : IDMInstance} (hI : I.IsWellFormed) :
    isDAGBool I = true ↔ I.IsDAG := by
  unfold isDAGBool
  rw [foldl_dagStep_eq_dagReachVec, hI.1]
  by_cases hn : I.numNodes = 0
  · rw [hn]
    have hdebts : I.debts = [] := by
      cases h : I.debts with
      | nil => rfl
      | cons d _ =>
        have hlt := (hI.2 d (by simp [h])).1
        omega
    simp [dagReachVec_zero, hI.1, hn, IDMInstance.IsDAG_eq, hdebts]
  · have heq : I.numNodes = (I.numNodes - 1) + 1 := by omega
    rw [heq]
    have hstep : ((dagReachVec I ((I.numNodes - 1) + 1)).all fun b => !b) =
        isDAGWithMaxPathLenBool (I.numNodes - 1) I := rfl
    rw [hstep, isDAGWithMaxPathLenBool_eq_true_iff hI (I.numNodes - 1),
      ← isDAG_iff_maxPathLen_pred hI]

private lemma computableInPolyTime_dagStep :
    ComputableInPolyTime (fun p : IDMInstance × List Bool => dagStep p.1 p.2)
      (encPair encIDM (encList encBool)) (encList encBool) := by
  dsimp only [dagStep_eq]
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


theorem computableInPolyTime_isDAGBool :
    ComputableInPolyTime isDAGBool encIDM encBool := by
  unfold isDAGBool
  have hassets : ComputableInPolyTime (fun I : IDMInstance => I.initAssets)
      encIDM (encList encNat) :=
    encIDM_initAssets_polyTime (by fun_prop)
  have hnU : ComputableInPolyTime (fun I : IDMInstance => I.initAssets.length) encIDM encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hassets
  have hrange : ComputableInPolyTime (fun I : IDMInstance => List.range I.initAssets.length)
      encIDM (encList encUnary) :=
    (show ComputableInPolyTime List.range encUnary (encList encUnary) by fun_prop).comp hnU
  have hinit : ComputableInPolyTime
      (fun I : IDMInstance => List.replicate I.initAssets.length true)
      encIDM (encList encBool) := by
    have hmap : ComputableInPolyTime
        (fun I : IDMInstance => (List.range I.initAssets.length).map fun _ => true)
        encIDM (encList encBool) :=
      ComputableInPolyTime.mapWithInput hrange (const true)
    rwa [show (fun I : IDMInstance => (List.range I.initAssets.length).map fun _ => true) =
        (fun I => List.replicate I.initAssets.length true) from funext fun I => by simp] at hmap
  have hstep : ComputableInPolyTime
      (fun p : (IDMInstance × List Bool) × ℕ => dagStep p.1.1 p.1.2)
      (encPair (encPair encIDM (encList encBool)) encUnary) (encList encBool) :=
    computableInPolyTime_dagStep.comp (fst (encPair encIDM (encList encBool)) encUnary)
  have hfold : ComputableInPolyTime
      (fun I : IDMInstance => (List.range I.initAssets.length).foldl (fun acc _ => dagStep I acc)
        (List.replicate I.initAssets.length true))
      encIDM (encList encBool) := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (encA := encUnary) (encL := encList encUnary) (encB := encList encBool)
      (par := fun I : IDMInstance => I)
      (list := fun I : IDMInstance => List.range I.initAssets.length)
      (init := fun I : IDMInstance => List.replicate I.initAssets.length true)
      (step := fun I acc _ => dagStep I acc)
      (by fun_prop) hrange hinit hstep
      (growth := fun I => (encList encBool (List.replicate I.initAssets.length true)).length)
      hinit.polyBounded_length ?_
    intro I state _ _
    have hlen_bool : ∀ L : List Bool,
        (encList encBool L).length = L.length * (frame (encBool true)).length := by
      intro L
      induction L with
      | nil => rfl
      | cons b bs ih =>
        have hfb : (frame (encBool b)).length = (frame (encBool true)).length := by
          cases b <;> rfl
        change (frame (encBool b) ++ encList encBool bs).length = _
        rw [List.length_append, hfb, ih, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hlen_bool (dagStep I state), hlen_bool (List.replicate I.initAssets.length true)]
    simp [dagStep_eq]
  refine ComputableInPolyTime.allWithInput hfold ?_
  exact (show ComputableInPolyTime (fun b : Bool => !b) encBool encBool by fun_prop).comp
    (snd encIDM encBool)

/-! ### Theorem 3 Structural Restriction & Polytime Recognizer -/

/-- Exact structural restriction of Theorem 3 (`thm:perfschedDAG`, `tcs_idm.tex:1039`). -/
@[expose] def PerfectSchedDAGRestriction (I : IDMInstance) : Prop :=
  I.lifetime ≤ 3 ∧
  I.IsDAG ∧
  (∀ v < I.numNodes, I.outDegree v ≤ 3) ∧
  (∀ v < I.numNodes, I.inDegree v ≤ 3) ∧
  (∀ d ∈ I.debts, d.amount ≤ 2) ∧
  (∀ a ∈ I.initAssets, a ≤ 3)

/-- Polynomial-time Boolean recognizer for `PerfectSchedDAGRestriction` (on well-formed `I`). -/
@[expose] def perfectSchedDAGRestrictionBool (I : IDMInstance) : Bool :=
  (I.debts.all fun d => decide (d.deadline ≤ 3) && decide (d.amount ≤ 2)) &&
  (I.initAssets.all fun a => decide (a ≤ 3)) &&
  isDAGBool I &&
  ((List.range I.initAssets.length).all fun v =>
    decide (I.outDegree v ≤ 3) && decide (I.inDegree v ≤ 3))

private lemma lifetime_le_iff (I : IDMInstance) (T : ℕ) :
    I.lifetime ≤ T ↔ ∀ d ∈ I.debts, d.deadline ≤ T := by
  constructor
  · intro h d hd
    exact (I.le_lifetime_of_mem hd).trans h
  · intro hall
    dsimp only [IDMInstance.lifetime_eq]
    suffices ∀ (ds : List Debt) (acc : ℕ), acc ≤ T → (∀ d ∈ ds, d.deadline ≤ T) →
        ds.foldl (fun a d => max a d.deadline) acc ≤ T from
      this I.debts 0 (Nat.zero_le T) hall
    intro ds
    induction ds with
    | nil => intro acc h _; exact h
    | cons d ds ih =>
      intro acc hacc hd
      have hdt := hd d List.mem_cons_self
      exact ih (max acc d.deadline) (max_le hacc hdt) fun x hx =>
        hd x (List.mem_cons_of_mem _ hx)

theorem perfectSchedDAGRestrictionBool_eq_true_iff {I : IDMInstance} (hI : I.IsWellFormed) :
    perfectSchedDAGRestrictionBool I = true ↔ PerfectSchedDAGRestriction I := by
  unfold perfectSchedDAGRestrictionBool PerfectSchedDAGRestriction
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, hI.1,
    isDAGBool_eq_true_iff hI, lifetime_le_iff]
  constructor
  · rintro ⟨⟨⟨hda, ha⟩, hdag⟩, hdeg⟩
    exact ⟨fun d hd => (hda d hd).1, hdag, fun v hv => (hdeg v hv).1,
      fun v hv => (hdeg v hv).2, fun d hd => (hda d hd).2, ha⟩
  · rintro ⟨hdl, hdag, hout, hin, hamt, ha⟩
    exact ⟨⟨⟨fun d hd => ⟨hdl d hd, hamt d hd⟩, ha⟩, hdag⟩,
      fun v hv => ⟨hout v hv, hin v hv⟩⟩

theorem computableInPolyTime_perfectSchedDAGRestrictionBool :
    ComputableInPolyTime perfectSchedDAGRestrictionBool encIDM encBool := by
  unfold perfectSchedDAGRestrictionBool
  have hdebts : ComputableInPolyTime (fun I : IDMInstance => I.debts) encIDM (encList encDebt) :=
    encIDM_debts_polyTime (by fun_prop)
  have hassets : ComputableInPolyTime (fun I : IDMInstance => I.initAssets)
      encIDM (encList encNat) :=
    encIDM_initAssets_polyTime (by fun_prop)
  have h1 : ComputableInPolyTime
      (fun I : IDMInstance => I.debts.all fun d => decide (d.deadline ≤ 3) && decide (d.amount ≤ 2))
      encIDM encBool := by
    refine ComputableInPolyTime.allWithInput hdebts ?_
    have hd : ComputableInPolyTime (fun p : IDMInstance × Debt => p.2)
        (encPair encIDM encDebt) encDebt := snd encIDM encDebt
    have hdl : ComputableInPolyTime (fun p : IDMInstance × Debt => decide (p.2.deadline ≤ 3))
        (encPair encIDM encDebt) encBool :=
      (show ComputableInPolyTime (fun n : ℕ => decide (n ≤ 3)) encNat encBool by fun_prop).comp
        (encDebt_deadline_polyTime hd)
    have ham : ComputableInPolyTime (fun p : IDMInstance × Debt => decide (p.2.amount ≤ 2))
        (encPair encIDM encDebt) encBool :=
      (show ComputableInPolyTime (fun n : ℕ => decide (n ≤ 2)) encNat encBool by fun_prop).comp
        (encDebt_amount_polyTime hd)
    exact (hdl.prod ham).trans (show ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
      (encPair encBool encBool) encBool by fun_prop)
  have h2 : ComputableInPolyTime (fun I : IDMInstance => I.initAssets.all fun a => decide (a ≤ 3))
      encIDM encBool := by
    refine ComputableInPolyTime.allWithInput hassets ?_
    exact (show ComputableInPolyTime (fun n : ℕ => decide (n ≤ 3)) encNat encBool by fun_prop).comp
      (snd encIDM encNat)
  have h3 := computableInPolyTime_isDAGBool
  have h4 : ComputableInPolyTime
      (fun I : IDMInstance => (List.range I.initAssets.length).all fun v =>
        decide (I.outDegree v ≤ 3) && decide (I.inDegree v ≤ 3))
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
    have ho3 : ComputableInPolyTime (fun p : IDMInstance × ℕ => decide (p.1.outDegree p.2 ≤ 3))
        (encPair encIDM encUnary) encBool :=
      (show ComputableInPolyTime (fun n : ℕ => decide (n ≤ 3)) encUnary encBool by fun_prop).comp
        hout
    have hi3 : ComputableInPolyTime (fun p : IDMInstance × ℕ => decide (p.1.inDegree p.2 ≤ 3))
        (encPair encIDM encUnary) encBool :=
      (show ComputableInPolyTime (fun n : ℕ => decide (n ≤ 3)) encUnary encBool by fun_prop).comp
        hin
    exact (ho3.prod hi3).trans (show ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
      (encPair encBool encBool) encBool by fun_prop)
  have hand : ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
      (encPair encBool encBool) encBool := by fun_prop
  exact ((((h1.prod h2).trans hand).prod h3).trans hand).prod h4 |>.trans hand

/-! ### Theorem 3 Reduction Construction (Figures 7–8) -/

/-- Literal index `k = 2 * i + (if b then 0 else 1) ∈ [0, 2n)`. -/
@[expose] def thm3LitIdx (i : ℕ) (b : Bool) : ℕ :=
  2 * i + if b then 0 else 1

/-- Core reduction from a valid `CNF3Reg` formula `Φ` to the `(14n + 2m)`-node DAG of Theorem 3
(Figures 7–8, with per-clause private sinks `d_j` so `inDegree d_j = 1 ≤ 3`). -/
@[expose] def thm3RedCore (Φ : CNF3Reg) : IDMInstance :=
  let n := Φ.numVars
  let m := Φ.clauses.length
  let varDebts : List Debt :=
    (List.range n).flatMap fun i =>
      [⟨i, n + i, 1, 3, 3⟩,
       ⟨n + i, 4 * n + 5 * (2 * i) + 2, 1, 1, 3⟩,
       ⟨n + i, 4 * n + 5 * (2 * i + 1) + 2, 1, 1, 3⟩]
  let mulDebts : List Debt :=
    (List.range (2 * n)).flatMap fun k =>
      let b := 4 * n + 5 * k
      [⟨b, b + 1, 2, 3, 3⟩,
       ⟨b + 1, 2 * n + k, 2, 1, 3⟩,
       ⟨b + 1, b + 2, 1, 2, 3⟩,
       ⟨b + 1, b + 3, 1, 1, 3⟩,
       ⟨b + 2, b + 3, 1, 1, 2⟩,
       ⟨b + 3, b + 4, 1, 1, 1⟩]
  let litDebts : List Debt :=
    (List.range m).flatMap fun j =>
      (Φ.clauses.getD j []).map fun l =>
        ⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j, 1, 1, 3⟩
  let clauseDebts : List Debt :=
    (List.range m).map fun j =>
      ⟨14 * n + j, 14 * n + m + j, 1, 1, 1⟩
  let assets : List ℕ :=
    List.replicate n 1 ++ List.replicate n 1 ++ List.replicate (2 * n) 0 ++
    (List.range (2 * n)).flatMap (fun _ => [2, 2, 0, 0, 0]) ++
    List.replicate (2 * m) 0
  ⟨14 * n + 2 * m, varDebts ++ mulDebts ++ litDebts ++ clauseDebts, assets⟩

/-- Total polynomial-time reduction `CNF3Reg → IDMInstance` for Theorem 3. -/
@[expose] def thm3Reduction (Φ : CNF3Reg) : IDMInstance :=
  thm3RedCore (normalizeCNF3Reg Φ)

theorem thm3LitIdx_eq (i : ℕ) (b : Bool) :
    thm3LitIdx i b = 2 * i + if b then 0 else 1 := rfl

theorem thm3RedCore_eq (Φ : CNF3Reg) :
    thm3RedCore Φ =
      let n := Φ.numVars; let m := Φ.clauses.length
      ⟨14 * n + 2 * m,
        ((List.range n).flatMap fun i =>
          [⟨i, n + i, 1, 3, 3⟩, ⟨n + i, 4 * n + 5 * (2 * i) + 2, 1, 1, 3⟩,
           ⟨n + i, 4 * n + 5 * (2 * i + 1) + 2, 1, 1, 3⟩]) ++
        ((List.range (2 * n)).flatMap fun k =>
          let b := 4 * n + 5 * k
          [⟨b, b + 1, 2, 3, 3⟩, ⟨b + 1, 2 * n + k, 2, 1, 3⟩, ⟨b + 1, b + 2, 1, 2, 3⟩,
           ⟨b + 1, b + 3, 1, 1, 3⟩, ⟨b + 2, b + 3, 1, 1, 2⟩, ⟨b + 3, b + 4, 1, 1, 1⟩]) ++
        ((List.range m).flatMap fun j =>
          (Φ.clauses.getD j []).map fun l =>
            ⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j, 1, 1, 3⟩) ++
        ((List.range m).map fun j => ⟨14 * n + j, 14 * n + m + j, 1, 1, 1⟩),
        List.replicate n 1 ++ List.replicate n 1 ++ List.replicate (2 * n) 0 ++
        (List.range (2 * n)).flatMap (fun _ => [2, 2, 0, 0, 0]) ++
        List.replicate (2 * m) 0⟩ := rfl

theorem thm3Reduction_eq (Φ : CNF3Reg) :
    thm3Reduction Φ = thm3RedCore (normalizeCNF3Reg Φ) := rfl

private lemma flatMap_const_length {α β : Type*} (l : List α) (c : List β) :
    (l.flatMap fun _ => c).length = l.length * c.length := by
  induction l with
  | nil => simp
  | cons _ as ih => simp [ih, Nat.add_mul, Nat.add_comm]

theorem thm3RedCore_debt_cases (Φ : CNF3Reg) (d : Debt) (hd : d ∈ (thm3RedCore Φ).debts) :
    (∃ i < Φ.numVars,
      d = ⟨i, Φ.numVars + i, 1, 3, 3⟩ ∨
      d = ⟨Φ.numVars + i, 4 * Φ.numVars + 5 * (2 * i) + 2, 1, 1, 3⟩ ∨
      d = ⟨Φ.numVars + i, 4 * Φ.numVars + 5 * (2 * i + 1) + 2, 1, 1, 3⟩) ∨
    (∃ k < 2 * Φ.numVars,
      let b := 4 * Φ.numVars + 5 * k
      d = ⟨b, b + 1, 2, 3, 3⟩ ∨
      d = ⟨b + 1, 2 * Φ.numVars + k, 2, 1, 3⟩ ∨
      d = ⟨b + 1, b + 2, 1, 2, 3⟩ ∨
      d = ⟨b + 1, b + 3, 1, 1, 3⟩ ∨
      d = ⟨b + 2, b + 3, 1, 1, 2⟩ ∨
      d = ⟨b + 3, b + 4, 1, 1, 1⟩) ∨
    (∃ j < Φ.clauses.length, ∃ l ∈ Φ.clauses.getD j [],
      d = ⟨2 * Φ.numVars + thm3LitIdx l.1 l.2, 14 * Φ.numVars + j, 1, 1, 3⟩) ∨
    (∃ j < Φ.clauses.length,
      d = ⟨14 * Φ.numVars + j, 14 * Φ.numVars + Φ.clauses.length + j, 1, 1, 1⟩) := by
  simp only [thm3RedCore, List.mem_append] at hd
  rcases hd with ((hv | hm) | hl) | hc
  · left
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hv
    exact hv
  · right; left
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hm
    exact hm
  · right; right; left
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hl
    rcases hl with ⟨j, hj, l, hlmem, rfl⟩
    exact ⟨j, hj, l, hlmem, rfl⟩
  · right; right; right
    simp only [List.mem_map, List.mem_range] at hc
    rcases hc with ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩

theorem thm3RedCore_isWellFormed {Φ : CNF3Reg} (hΦ : Φ.IsValid) :
    (thm3RedCore Φ).IsWellFormed := by
  refine ⟨?_, ?_⟩
  · simp [thm3RedCore]
    omega
  · intro d hd
    change d.debtor < 14 * Φ.numVars + 2 * Φ.clauses.length ∧
      d.creditor < 14 * Φ.numVars + 2 * Φ.clauses.length ∧
      1 ≤ d.amount ∧ 1 ≤ d.start ∧ d.start ≤ d.deadline
    rcases thm3RedCore_debt_cases Φ d hd with
      ⟨i, hi, rfl | rfl | rfl⟩ |
      ⟨k, hk, rfl | rfl | rfl | rfl | rfl | rfl⟩ |
      ⟨j, hj, l, hlmem, rfl⟩ |
      ⟨j, hj, rfl⟩
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · have hcl : Φ.clauses.getD j [] ∈ Φ.clauses := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      have hllt : l.1 < Φ.numVars := (hΦ.2.2.1 _ hcl).2.2 l hlmem
      dsimp only [thm3LitIdx]
      cases l.2 <;> simp <;> omega
    · dsimp only; omega

theorem thm3RedCore_lifetime {Φ : CNF3Reg} (hΦ : Φ.IsValid) :
    (thm3RedCore Φ).lifetime = 3 := by
  have hle : (thm3RedCore Φ).lifetime ≤ 3 := by
    rw [lifetime_le_iff]
    intro d hd
    rcases thm3RedCore_debt_cases Φ d hd with
      ⟨_, _, rfl | rfl | rfl⟩ |
      ⟨_, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ |
      ⟨_, _, _, _, rfl⟩ |
      ⟨_, _, rfl⟩ <;> simp
  have hge : 3 ≤ (thm3RedCore Φ).lifetime := by
    have hmem : (⟨0, Φ.numVars, 1, 3, 3⟩ : Debt) ∈ (thm3RedCore Φ).debts := by
      simp only [thm3RedCore, List.mem_append]
      left; left; left
      rw [List.mem_flatMap]
      exact ⟨0, List.mem_range.mpr hΦ.2.1, by simp⟩
    exact (thm3RedCore Φ).le_lifetime_of_mem hmem
  omega

private lemma filter_flatMap_length {α β : Type*} (l : List α) (f : α → List β) (p : β → Bool) :
    ((l.flatMap f).filter p).length = (l.map fun a => ((f a).filter p).length).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.filter_append, ih]

private lemma list_sum_range_le_const (N B : ℕ) (f : ℕ → ℕ)
    (h : ∃! i, i < N ∧ 0 < f i) (hb : ∀ i < N, f i ≤ B) :
    ((List.range N).map f).sum ≤ B := by
  rcases h with ⟨i0, ⟨hi0, _⟩, huniq⟩
  have hsum : ∀ k, ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih, Finset.sum_range_succ]
  rw [hsum, Finset.sum_eq_single i0]
  · exact hb i0 hi0
  · intro j hj hne
    have hj' := Finset.mem_range.mp hj
    by_contra hnz
    exact hne (huniq j ⟨hj', Nat.pos_of_ne_zero hnz⟩)
  · intro hnm; exact absurd (Finset.mem_range.mpr hi0) hnm

private lemma list_sum_range_le_of_at_most_one (N B : ℕ) (f : ℕ → ℕ)
    (h : ∀ i j, i < N → j < N → 0 < f i → 0 < f j → i = j)
    (hb : ∀ i < N, f i ≤ B) :
    ((List.range N).map f).sum ≤ B := by
  by_cases hex : ∃ i, i < N ∧ 0 < f i
  · rcases hex with ⟨i0, hi0, hpos⟩
    exact list_sum_range_le_const N B f
      ⟨i0, ⟨hi0, hpos⟩, fun j ⟨hj, hp⟩ => h j i0 hj hi0 hp hpos⟩ hb
  · have hzero : ∀ i ∈ List.range N, f i = 0 := by
      intro i hi
      by_contra hnz
      exact hex ⟨i, List.mem_range.mp hi, Nat.pos_of_ne_zero hnz⟩
    have h0 : ((List.range N).map f).sum = 0 := by
      apply List.sum_eq_zero; intro x hx
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩; exact hzero i hi
    omega

private lemma thm3RedCore_isDAG {Φ : CNF3Reg} (hΦ : Φ.IsValid) :
    (thm3RedCore Φ).IsDAG := by
  set n := Φ.numVars
  set m := Φ.clauses.length
  let rank : ℕ → ℕ := fun v =>
    if v < n then 0
    else if v < 2 * n then 1
    else if v < 4 * n then 2
    else if v < 14 * n then (v - 4 * n) % 5
    else if v < 14 * n + m then 3
    else 4
  have hr0 : ∀ i < n, rank i = 0 := fun i hi => by simp [rank, hi]
  have hr1 : ∀ i < n, rank (n + i) = 1 := fun i hi => by
    simp [rank, show ¬ n + i < n by omega, show n + i < 2 * n by omega]
  have hr2 : ∀ k < 2 * n, rank (2 * n + k) = 2 := fun k hk => by
    simp [rank, show ¬ 2 * n + k < n by omega, show ¬ 2 * n + k < 2 * n by omega,
      show 2 * n + k < 4 * n by omega]
  have hrm : ∀ k < 2 * n, ∀ r < 5, rank (4 * n + 5 * k + r) = r := fun k hk r hr => by
    have h1 : ¬ 4 * n + 5 * k + r < n := by omega
    have h2 : ¬ 4 * n + 5 * k + r < 2 * n := by omega
    have h3 : ¬ 4 * n + 5 * k + r < 4 * n := by omega
    have h4 : 4 * n + 5 * k + r < 14 * n := by omega
    simp only [rank, h1, h2, h3, h4, ↓reduceIte]
    omega
  have hr3 : ∀ j < m, rank (14 * n + j) = 3 := fun j hj => by
    simp [rank, show ¬ 14 * n + j < n by omega, show ¬ 14 * n + j < 2 * n by omega,
      show ¬ 14 * n + j < 4 * n by omega, show ¬ 14 * n + j < 14 * n by omega,
      show 14 * n + j < 14 * n + m by omega]
  have hr4 : ∀ j < m, rank (14 * n + m + j) = 4 := fun j hj => by
    simp [rank, show ¬ 14 * n + m + j < n by omega, show ¬ 14 * n + m + j < 2 * n by omega,
      show ¬ 14 * n + m + j < 4 * n by omega, show ¬ 14 * n + m + j < 14 * n by omega,
      show ¬ 14 * n + m + j < 14 * n + m by omega]
  refine ⟨rank, fun d hd => ?_⟩
  rcases thm3RedCore_debt_cases Φ d hd with
    ⟨i, hi, rfl | rfl | rfl⟩ |
    ⟨k, hk, rfl | rfl | rfl | rfl | rfl | rfl⟩ |
    ⟨j, hj, l, hlmem, rfl⟩ |
    ⟨j, hj, rfl⟩
  · dsimp only; rw [hr0 i hi, hr1 i hi]; decide
  · dsimp only; rw [hr1 i hi, hrm (2 * i) (by omega) 2 (by decide)]; decide
  · dsimp only; rw [hr1 i hi, hrm (2 * i + 1) (by omega) 2 (by decide)]; decide
  · dsimp only
    have h0 := hrm k hk 0 (by decide)
    rw [Nat.add_zero] at h0
    rw [h0, hrm k hk 1 (by decide)]; decide
  · dsimp only; rw [hrm k hk 1 (by decide), hr2 k hk]; decide
  · dsimp only; rw [hrm k hk 1 (by decide), hrm k hk 2 (by decide)]; decide
  · dsimp only; rw [hrm k hk 1 (by decide), hrm k hk 3 (by decide)]; decide
  · dsimp only; rw [hrm k hk 2 (by decide), hrm k hk 3 (by decide)]; decide
  · dsimp only; rw [hrm k hk 3 (by decide), hrm k hk 4 (by decide)]; decide
  · have hcl : Φ.clauses.getD j [] ∈ Φ.clauses := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    have hllt : l.1 < n := (hΦ.2.2.1 _ hcl).2.2 l hlmem
    have hlt2 : thm3LitIdx l.1 l.2 < 2 * n := by
      dsimp only [thm3LitIdx]; cases l.2 <;> simp <;> omega
    dsimp only; rw [hr2 _ hlt2, hr3 j hj]; decide
  · dsimp only; rw [hr3 j hj, hr4 j hj]; decide

private lemma thm3RedCore_outDegree {Φ : CNF3Reg} (hΦ : Φ.IsValid) :
    ∀ v < (thm3RedCore Φ).numNodes, (thm3RedCore Φ).outDegree v ≤ 3 := by
  intro v hv
  dsimp only [IDMInstance.outDegree_eq]
  simp only [thm3RedCore, List.filter_append, List.length_append, filter_flatMap_length]
  set n := Φ.numVars
  set m := Φ.clauses.length
  have hvar_zero : 2 * n ≤ v →
      ((List.range n).map fun i =>
        (([⟨i, n + i, 1, 3, 3⟩, ⟨n + i, 4 * n + 5 * (2 * i) + 2, 1, 1, 3⟩,
          ⟨n + i, 4 * n + 5 * (2 * i + 1) + 2, 1, 1, 3⟩] : List Debt).filter
          fun d => decide (d.debtor = v)).length).sum = 0 := by
    intro hge; apply List.sum_eq_zero; intro x hx
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    have hi' := List.mem_range.mp hi
    simp [show i ≠ v by omega, show n + i ≠ v by omega]
  have hmul_zero : v < 4 * n ∨ 14 * n ≤ v →
      ((List.range (2 * n)).map fun k =>
        (([⟨4 * n + 5 * k, 4 * n + 5 * k + 1, 2, 3, 3⟩,
          ⟨4 * n + 5 * k + 1, 2 * n + k, 2, 1, 3⟩,
          ⟨4 * n + 5 * k + 1, 4 * n + 5 * k + 2, 1, 2, 3⟩,
          ⟨4 * n + 5 * k + 1, 4 * n + 5 * k + 3, 1, 1, 3⟩,
          ⟨4 * n + 5 * k + 2, 4 * n + 5 * k + 3, 1, 1, 2⟩,
          ⟨4 * n + 5 * k + 3, 4 * n + 5 * k + 4, 1, 1, 1⟩] : List Debt).filter
          fun d => decide (d.debtor = v)).length).sum = 0 := by
    intro hor; apply List.sum_eq_zero; intro x hx
    rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
    have hk' := List.mem_range.mp hk
    simp [show 4 * n + 5 * k ≠ v by omega,
      show 4 * n + 5 * k + 1 ≠ v by omega, show 4 * n + 5 * k + 2 ≠ v by omega,
      show 4 * n + 5 * k + 3 ≠ v by omega]
  have hlit_zero : v < 2 * n ∨ 4 * n ≤ v →
      ((List.range m).map fun j =>
        (((Φ.clauses.getD j []).map fun l =>
          (⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j, 1, 1, 3⟩ : Debt)).filter
          fun d => decide (d.debtor = v)).length).sum = 0 := by
    intro hor; apply List.sum_eq_zero; intro x hx
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    have hj' := List.mem_range.mp hj
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro d hd
    rcases List.mem_map.mp hd with ⟨l, hlmem, rfl⟩
    have hcl : Φ.clauses.getD j [] ∈ Φ.clauses := by
      rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
    have hllt : l.1 < n := (hΦ.2.2.1 _ hcl).2.2 l hlmem
    simp only [thm3LitIdx]
    cases l.2 <;> simp <;> omega
  have hcl_zero : v < 14 * n ∨ 14 * n + m ≤ v →
      (((List.range m).map fun j =>
        (⟨14 * n + j, 14 * n + m + j, 1, 1, 1⟩ : Debt)).filter
        fun d => decide (d.debtor = v)).length = 0 := by
    intro hor
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro d hd
    rcases List.mem_map.mp hd with ⟨j, hj, rfl⟩
    have hj' := List.mem_range.mp hj
    simp only [decide_eq_true_eq]; omega
  by_cases hv1 : v < 2 * n
  · rw [hmul_zero (Or.inl (by omega)), hlit_zero (Or.inl hv1), hcl_zero (Or.inl (by omega))]
    have hvar_le : ((List.range n).map fun i =>
        (([⟨i, n + i, 1, 3, 3⟩, ⟨n + i, 4 * n + 5 * (2 * i) + 2, 1, 1, 3⟩,
          ⟨n + i, 4 * n + 5 * (2 * i + 1) + 2, 1, 1, 3⟩] : List Debt).filter
          fun d => decide (d.debtor = v)).length).sum ≤ 2 := by
      refine list_sum_range_le_of_at_most_one n 2 _ ?_ ?_
      · intro i j hi hj hpi hpj
        have hi_eq : i = v ∨ n + i = v := by
          by_contra hne; push Not at hne
          simp [hne.1, hne.2] at hpi
        have hj_eq : j = v ∨ n + j = v := by
          by_contra hne; push Not at hne
          simp [hne.1, hne.2] at hpj
        omega
      · intro i hi
        by_cases h1 : i = v
        · simp [h1, show n ≠ 0 by omega]
        · by_cases h2 : n + i = v
          · simp [h1, h2]
          · simp [h1, h2]
    omega
  · by_cases hv2 : v < 4 * n
    · rw [hvar_zero (by omega), hmul_zero (Or.inl hv2), hcl_zero (Or.inl (by omega))]
      -- `v = 2n + k` is a literal node; appears at most twice across all clauses!
      let k := v - 2 * n
      let lit : Literal ℕ := (k / 2, decide (k % 2 = 0))
      have hlit_eq : 2 * n + thm3LitIdx lit.1 lit.2 = v := by
        dsimp only [lit, thm3LitIdx, k]
        by_cases hev : (v - 2 * n) % 2 = 0 <;> simp [hev] <;> omega
      have hlit_inj : ∀ l : Literal ℕ, 2 * n + thm3LitIdx l.1 l.2 = v ↔ l = lit := by
        intro l; constructor
        · intro heq
          dsimp only [thm3LitIdx] at heq
          rcases l with ⟨lv, lb⟩
          cases lb <;> simp only [↓reduceIte, Bool.false_eq_true] at heq
          · have hmod : (v - 2 * n) % 2 = 1 := by omega
            have hdiv : (v - 2 * n) / 2 = lv := by omega
            simp [lit, k, hmod, hdiv]
          · have hmod : (v - 2 * n) % 2 = 0 := by omega
            have hdiv : (v - 2 * n) / 2 = lv := by omega
            simp [lit, k, hmod, hdiv]
        · rintro rfl; exact hlit_eq
      have hsum_eq :
          ((List.range m).map fun j =>
            (((Φ.clauses.getD j []).map fun l =>
              (⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j, 1, 1, 3⟩ : Debt)).filter
              fun d => decide (d.debtor = v)).length).sum =
          (Φ.clauses.flatten.filter fun l => l == lit).length := by
        have hstep : ∀ j < m,
            (((Φ.clauses.getD j []).map fun l =>
              (⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j, 1, 1, 3⟩ : Debt)).filter
              fun d => decide (d.debtor = v)).length =
            ((Φ.clauses.getD j []).filter fun l => l == lit).length := by
          intro j _
          rw [List.filter_map, List.length_map]
          congr 1
          apply List.filter_congr
          intro l _
          by_cases h : l = lit <;> simp [Function.comp, hlit_inj l, h, hlit_eq]
        have hmap_eq :
            ((List.range m).map fun j =>
              (((Φ.clauses.getD j []).map fun l =>
                (⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j, 1, 1, 3⟩ : Debt)).filter
                fun d => decide (d.debtor = v)).length) =
            Φ.clauses.map fun c => (c.filter fun l => l == lit).length := by
          apply List.ext_getElem (by simp [m])
          intro j hj1 hj2
          simp only [List.getElem_map, List.getElem_range]
          rw [hstep j (by simpa [m] using hj1), List.getD_eq_getElem _ _ (by simpa [m] using hj1)]
        rw [hmap_eq]
        clear hmap_eq hstep
        induction Φ.clauses with
        | nil => simp
        | cons c cs ih => simp [List.filter_append, ih]
      rw [hsum_eq]
      have hcnt := hΦ.2.2.2 (k / 2) (by dsimp only [k]; omega)
      by_cases hev : k % 2 = 0
      · have hlit_t : lit = (k / 2, true) := by simp [lit, hev]
        rw [hlit_t]
        change 0 + 0 + CNF3Reg.posCount Φ.clauses (k / 2) + 0 ≤ 3
        omega
      · have hlit_f : lit = (k / 2, false) := by simp [lit, hev]
        rw [hlit_f]
        change 0 + 0 + CNF3Reg.negCount Φ.clauses (k / 2) + 0 ≤ 3
        omega
    · by_cases hv3 : v < 14 * n
      · rw [hvar_zero (by omega), hlit_zero (Or.inr (by omega)), hcl_zero (Or.inl hv3)]
        have hmul_le : ((List.range (2 * n)).map fun k =>
            (([⟨4 * n + 5 * k, 4 * n + 5 * k + 1, 2, 3, 3⟩,
              ⟨4 * n + 5 * k + 1, 2 * n + k, 2, 1, 3⟩,
              ⟨4 * n + 5 * k + 1, 4 * n + 5 * k + 2, 1, 2, 3⟩,
              ⟨4 * n + 5 * k + 1, 4 * n + 5 * k + 3, 1, 1, 3⟩,
              ⟨4 * n + 5 * k + 2, 4 * n + 5 * k + 3, 1, 1, 2⟩,
              ⟨4 * n + 5 * k + 3, 4 * n + 5 * k + 4, 1, 1, 1⟩] : List Debt).filter
              fun d => decide (d.debtor = v)).length).sum ≤ 3 := by
          refine list_sum_range_le_of_at_most_one (2 * n) 3 _ ?_ ?_
          · intro k1 k2 hk1 hk2 hp1 hp2
            have h1 : 4 * n + 5 * k1 ≤ v ∧ v < 4 * n + 5 * k1 + 5 := by
              by_contra hno
              simp [show 4 * n + 5 * k1 ≠ v by omega,
                show 4 * n + 5 * k1 + 1 ≠ v by omega, show 4 * n + 5 * k1 + 2 ≠ v by omega,
                show 4 * n + 5 * k1 + 3 ≠ v by omega] at hp1
            have h2 : 4 * n + 5 * k2 ≤ v ∧ v < 4 * n + 5 * k2 + 5 := by
              by_contra hno
              simp [show 4 * n + 5 * k2 ≠ v by omega,
                show 4 * n + 5 * k2 + 1 ≠ v by omega, show 4 * n + 5 * k2 + 2 ≠ v by omega,
                show 4 * n + 5 * k2 + 3 ≠ v by omega] at hp2
            omega
          · intro k _
            by_cases h0 : 4 * n + 5 * k = v
            · simp [h0]
            · by_cases h1 : 4 * n + 5 * k + 1 = v
              · simp [h0, h1, show 4 * n + 5 * k + 2 ≠ v by omega,
                  show 4 * n + 5 * k + 3 ≠ v by omega]
              · by_cases h2 : 4 * n + 5 * k + 2 = v
                · simp [h0, h1, h2, show 4 * n + 5 * k + 3 ≠ v by omega]
                · by_cases h3 : 4 * n + 5 * k + 3 = v
                  · simp [h0, h1, h2, h3]
                  · simp [h0, h1, h2, h3]
        omega
      · rw [hvar_zero (by omega), hmul_zero (Or.inr (by omega)), hlit_zero (Or.inr (by omega))]
        have hcl_le : (((List.range m).map fun j =>
            (⟨14 * n + j, 14 * n + m + j, 1, 1, 1⟩ : Debt)).filter
            fun d => decide (d.debtor = v)).length ≤ 1 := by
          rw [List.filter_map, List.length_map]
          have hsub : ((List.range m).filter fun j => decide (14 * n + j = v)).length ≤ 1 := by
            have hnd : ((List.range m).filter fun j => decide (14 * n + j = v)).Nodup :=
              List.Nodup.filter _ List.nodup_range
            cases hL : (List.range m).filter (fun j => decide (14 * n + j = v)) with
            | nil => simp
            | cons a as =>
              cases as with
              | nil => simp
              | cons b bs =>
                rw [hL] at hnd
                have ha : 14 * n + a = v := by
                  have := (List.mem_filter.mp (by rw [hL]; exact List.mem_cons_self)).2
                  simpa using this
                have hb : 14 * n + b = v := by
                  have := (List.mem_filter.mp
                    (by rw [hL]; exact List.mem_cons_of_mem _ List.mem_cons_self)).2
                  simpa using this
                have hne : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
                omega
          exact hsub
        omega

private lemma thm3RedCore_inDegree {Φ : CNF3Reg} (hΦ : Φ.IsValid) :
    ∀ v < (thm3RedCore Φ).numNodes, (thm3RedCore Φ).inDegree v ≤ 3 := by
  intro v hv
  dsimp only [IDMInstance.inDegree_eq]
  simp only [thm3RedCore, List.filter_append, List.length_append, filter_flatMap_length]
  set n := Φ.numVars
  set m := Φ.clauses.length
  have hvar_le : ((List.range n).map fun i =>
      (([⟨i, n + i, 1, 3, 3⟩, ⟨n + i, 4 * n + 5 * (2 * i) + 2, 1, 1, 3⟩,
        ⟨n + i, 4 * n + 5 * (2 * i + 1) + 2, 1, 1, 3⟩] : List Debt).filter
        fun d => decide (d.creditor = v)).length).sum ≤ 1 := by
    refine list_sum_range_le_of_at_most_one n 1 _ ?_ ?_
    · intro i j hi hj hpi hpj
      have h1 : n + i = v ∨ 4 * n + 5 * (2 * i) + 2 = v ∨ 4 * n + 5 * (2 * i + 1) + 2 = v := by
        by_contra hno; push Not at hno
        simp [hno.1, hno.2.1, hno.2.2] at hpi
      have h2 : n + j = v ∨ 4 * n + 5 * (2 * j) + 2 = v ∨ 4 * n + 5 * (2 * j + 1) + 2 = v := by
        by_contra hno; push Not at hno
        simp [hno.1, hno.2.1, hno.2.2] at hpj
      omega
    · intro i hi
      by_cases h1 : n + i = v
      · simp [h1, show 4 * n + 5 * (2 * i) + 2 ≠ v by omega,
          show 4 * n + 5 * (2 * i + 1) + 2 ≠ v by omega]
      · by_cases h2 : 4 * n + 5 * (2 * i) + 2 = v
        · simp [h1, h2, show 4 * n + 5 * (2 * i + 1) + 2 ≠ v by omega]
        · by_cases h3 : 4 * n + 5 * (2 * i + 1) + 2 = v
          · simp [h1, h2, h3]
          · simp [h1, h2, h3]
  have hmul_le : ((List.range (2 * n)).map fun k =>
      (([⟨4 * n + 5 * k, 4 * n + 5 * k + 1, 2, 3, 3⟩,
        ⟨4 * n + 5 * k + 1, 2 * n + k, 2, 1, 3⟩,
        ⟨4 * n + 5 * k + 1, 4 * n + 5 * k + 2, 1, 2, 3⟩,
        ⟨4 * n + 5 * k + 1, 4 * n + 5 * k + 3, 1, 1, 3⟩,
        ⟨4 * n + 5 * k + 2, 4 * n + 5 * k + 3, 1, 1, 2⟩,
        ⟨4 * n + 5 * k + 3, 4 * n + 5 * k + 4, 1, 1, 1⟩] : List Debt).filter
        fun d => decide (d.creditor = v)).length).sum ≤ 2 := by
    refine list_sum_range_le_of_at_most_one (2 * n) 2 _ ?_ ?_
    · intro k1 k2 hk1 hk2 hp1 hp2
      have h1 : 2 * n + k1 = v ∨ (4 * n + 5 * k1 + 1 ≤ v ∧ v ≤ 4 * n + 5 * k1 + 4) := by
        by_contra hno; push Not at hno
        simp [show 4 * n + 5 * k1 + 1 ≠ v by omega, hno.1,
          show 4 * n + 5 * k1 + 2 ≠ v by omega, show 4 * n + 5 * k1 + 3 ≠ v by omega,
          show 4 * n + 5 * k1 + 4 ≠ v by omega] at hp1
      have h2 : 2 * n + k2 = v ∨ (4 * n + 5 * k2 + 1 ≤ v ∧ v ≤ 4 * n + 5 * k2 + 4) := by
        by_contra hno; push Not at hno
        simp [show 4 * n + 5 * k2 + 1 ≠ v by omega, hno.1,
          show 4 * n + 5 * k2 + 2 ≠ v by omega, show 4 * n + 5 * k2 + 3 ≠ v by omega,
          show 4 * n + 5 * k2 + 4 ≠ v by omega] at hp2
      omega
    · intro k hk
      by_cases h0 : 2 * n + k = v
      · simp [h0, show 4 * n + 5 * k + 1 ≠ v by omega,
          show 4 * n + 5 * k + 2 ≠ v by omega, show 4 * n + 5 * k + 3 ≠ v by omega,
          show 4 * n + 5 * k + 4 ≠ v by omega]
      · by_cases h1 : 4 * n + 5 * k + 1 = v
        · simp [h0, h1, show 4 * n + 5 * k + 2 ≠ v by omega,
            show 4 * n + 5 * k + 3 ≠ v by omega, show 4 * n + 5 * k + 4 ≠ v by omega]
        · by_cases h2 : 4 * n + 5 * k + 2 = v
          · simp [h0, h1, h2, show 4 * n + 5 * k + 3 ≠ v by omega,
              show 4 * n + 5 * k + 4 ≠ v by omega]
          · by_cases h3 : 4 * n + 5 * k + 3 = v
            · simp [h0, h1, h2, h3, show 4 * n + 5 * k + 4 ≠ v by omega]
            · by_cases h4 : 4 * n + 5 * k + 4 = v
              · simp [h0, h1, h2, h3, h4]
              · simp [h0, h1, h2, h3, h4]
  have hlit_zero : v < 14 * n ∨ 14 * n + m ≤ v →
      ((List.range m).map fun j =>
        (((Φ.clauses.getD j []).map fun l =>
          (⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j, 1, 1, 3⟩ : Debt)).filter
          fun d => decide (d.creditor = v)).length).sum = 0 := by
    intro hor; apply List.sum_eq_zero; intro x hx
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    have hj' := List.mem_range.mp hj
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro d hd
    rcases List.mem_map.mp hd with ⟨_, _, rfl⟩
    simp only [decide_eq_true_eq]; omega
  have hcl_zero : v < 14 * n + m →
      (((List.range m).map fun j =>
        (⟨14 * n + j, 14 * n + m + j, 1, 1, 1⟩ : Debt)).filter
        fun d => decide (d.creditor = v)).length = 0 := by
    intro hlt
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro d hd
    rcases List.mem_map.mp hd with ⟨j, _, rfl⟩
    simp only [decide_eq_true_eq]; omega
  by_cases hv1 : v < 14 * n
  · rw [hlit_zero (Or.inl hv1), hcl_zero (by omega)]
    omega
  · have hvar0 : ((List.range n).map fun i =>
        (([⟨i, n + i, 1, 3, 3⟩, ⟨n + i, 4 * n + 5 * (2 * i) + 2, 1, 1, 3⟩,
          ⟨n + i, 4 * n + 5 * (2 * i + 1) + 2, 1, 1, 3⟩] : List Debt).filter
          fun d => decide (d.creditor = v)).length).sum = 0 := by
      apply List.sum_eq_zero; intro x hx
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      have hi' := List.mem_range.mp hi
      simp [show n + i ≠ v by omega,
        show 4 * n + 5 * (2 * i) + 2 ≠ v by omega,
        show 4 * n + 5 * (2 * i + 1) + 2 ≠ v by omega]
    have hmul0 : ((List.range (2 * n)).map fun k =>
        (([⟨4 * n + 5 * k, 4 * n + 5 * k + 1, 2, 3, 3⟩,
          ⟨4 * n + 5 * k + 1, 2 * n + k, 2, 1, 3⟩,
          ⟨4 * n + 5 * k + 1, 4 * n + 5 * k + 2, 1, 2, 3⟩,
          ⟨4 * n + 5 * k + 1, 4 * n + 5 * k + 3, 1, 1, 3⟩,
          ⟨4 * n + 5 * k + 2, 4 * n + 5 * k + 3, 1, 1, 2⟩,
          ⟨4 * n + 5 * k + 3, 4 * n + 5 * k + 4, 1, 1, 1⟩] : List Debt).filter
          fun d => decide (d.creditor = v)).length).sum = 0 := by
      apply List.sum_eq_zero; intro x hx
      rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
      have hk' := List.mem_range.mp hk
      simp [show 4 * n + 5 * k + 1 ≠ v by omega,
        show 2 * n + k ≠ v by omega, show 4 * n + 5 * k + 2 ≠ v by omega,
        show 4 * n + 5 * k + 3 ≠ v by omega, show 4 * n + 5 * k + 4 ≠ v by omega]
    rw [hvar0, hmul0]
    by_cases hv2 : v < 14 * n + m
    · rw [hcl_zero hv2]
      have hlit_le : ((List.range m).map fun j =>
          (((Φ.clauses.getD j []).map fun l =>
            (⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j, 1, 1, 3⟩ : Debt)).filter
            fun d => decide (d.creditor = v)).length).sum ≤ 3 := by
        refine list_sum_range_le_of_at_most_one m 3 _ ?_ ?_
        · intro j1 j2 _ _ hp1 hp2
          have h1 : 14 * n + j1 = v := by
            by_contra hne
            have : (((Φ.clauses.getD j1 []).map fun l =>
                (⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j1, 1, 1, 3⟩ : Debt)).filter
                fun d => decide (d.creditor = v)) = [] := by
              rw [List.filter_eq_nil_iff]; intro d hd
              rcases List.mem_map.mp hd with ⟨_, _, rfl⟩
              simp only [decide_eq_true_eq]; exact hne
            rw [this] at hp1; simp at hp1
          have h2 : 14 * n + j2 = v := by
            by_contra hne
            have : (((Φ.clauses.getD j2 []).map fun l =>
                (⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j2, 1, 1, 3⟩ : Debt)).filter
                fun d => decide (d.creditor = v)) = [] := by
              rw [List.filter_eq_nil_iff]; intro d hd
              rcases List.mem_map.mp hd with ⟨_, _, rfl⟩
              simp only [decide_eq_true_eq]; exact hne
            rw [this] at hp2; simp at hp2
          omega
        · intro j hj
          have hcl : Φ.clauses.getD j [] ∈ Φ.clauses := by
            rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
          have hlen := (hΦ.2.2.1 _ hcl).1
          have hle := List.length_filter_le (fun d : Debt => decide (d.creditor = v))
            ((Φ.clauses.getD j []).map fun l =>
              ⟨2 * n + thm3LitIdx l.1 l.2, 14 * n + j, 1, 1, 3⟩)
          rw [List.length_map] at hle
          omega
      omega
    · rw [hlit_zero (Or.inr (by omega))]
      have hcl_le : (((List.range m).map fun j =>
          (⟨14 * n + j, 14 * n + m + j, 1, 1, 1⟩ : Debt)).filter
          fun d => decide (d.creditor = v)).length ≤ 1 := by
        rw [List.filter_map, List.length_map]
        have hsub : ((List.range m).filter fun j => decide (14 * n + m + j = v)).length ≤ 1 := by
          have hnd : ((List.range m).filter fun j => decide (14 * n + m + j = v)).Nodup :=
            List.Nodup.filter _ List.nodup_range
          cases hL : (List.range m).filter (fun j => decide (14 * n + m + j = v)) with
          | nil => simp
          | cons a as =>
            cases as with
            | nil => simp
            | cons b bs =>
              rw [hL] at hnd
              have ha : 14 * n + m + a = v := by
                have := (List.mem_filter.mp (by rw [hL]; exact List.mem_cons_self)).2
                simpa using this
              have hb : 14 * n + m + b = v := by
                have := (List.mem_filter.mp
                  (by rw [hL]; exact List.mem_cons_of_mem _ List.mem_cons_self)).2
                simpa using this
              have hne : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
              omega
        exact hsub
      omega

theorem thm3RedCore_restriction {Φ : CNF3Reg} (hΦ : Φ.IsValid) :
    PerfectSchedDAGRestriction (thm3RedCore Φ) := by
  refine ⟨by rw [thm3RedCore_lifetime hΦ], thm3RedCore_isDAG hΦ,
    thm3RedCore_outDegree hΦ, thm3RedCore_inDegree hΦ, ?_, ?_⟩
  · intro d hd
    rcases thm3RedCore_debt_cases Φ d hd with
      ⟨_, _, rfl | rfl | rfl⟩ |
      ⟨_, _, rfl | rfl | rfl | rfl | rfl | rfl⟩ |
      ⟨_, _, _, _, rfl⟩ |
      ⟨_, _, rfl⟩ <;> simp
  · intro a ha
    simp only [thm3RedCore, List.mem_append, List.mem_replicate, List.mem_flatMap,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, _, rfl | rfl | rfl | rfl | rfl⟩) |
      ⟨_, rfl⟩ <;> decide

/-! ### Initial Asset Lookup and Perfect-Schedule Characterization -/

theorem thm3RedCore_initAsset (Φ : CNF3Reg) (v : ℕ) :
    (thm3RedCore Φ).initAsset v =
      if v < 2 * Φ.numVars then 1
      else if v < 4 * Φ.numVars then 0
      else if v < 14 * Φ.numVars then
        if (v - 4 * Φ.numVars) % 5 < 2 then 2 else 0
      else 0 := by
  set n := Φ.numVars
  set m := Φ.clauses.length
  dsimp only [IDMInstance.initAsset_eq, thm3RedCore]
  have hrep12 : List.replicate n 1 ++ List.replicate n 1 = List.replicate (2 * n) 1 := by
    rw [← List.replicate_add]; congr 1; omega
  rw [hrep12]
  have hget_mul : ∀ (N x : ℕ), x < 5 * N →
      ((List.range N).flatMap fun _ => ([2, 2, 0, 0, 0] : List ℕ)).getD x 0 =
        if x % 5 < 2 then 2 else 0 := by
    intro N
    induction N with
    | zero => intro x hx; omega
    | succ N ih =>
      intro x hx
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      have hlen : ((List.range N).flatMap fun _ => ([2, 2, 0, 0, 0] : List ℕ)).length = 5 * N := by
        rw [flatMap_const_length, List.length_range, List.length_cons, List.length_cons,
          List.length_cons, List.length_cons, List.length_singleton]; omega
      by_cases hlt : x < 5 * N
      · rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
          List.getElem_append_left (by omega),
          ← List.getD_eq_getElem _ _ (by omega)]
        exact ih x hlt
      · rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
          List.getElem_append_right (by omega)]
        rw [← List.getD_eq_getElem _ 0 (by simp [hlen]; omega), hlen]
        have hrem : x - 5 * N < 5 := by omega
        have hmod : x % 5 = x - 5 * N := by omega
        rw [hmod]
        generalize x - 5 * N = r at hrem ⊢
        interval_cases r <;> rfl
  by_cases h1 : v < 2 * n
  · simp only [h1, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_replicate]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v < 4 * n
    · simp only [h2, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega), List.getElem_replicate]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : v < 14 * n
      · simp only [h3, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        rw [← List.getD_eq_getElem _ 0 (by rw [flatMap_const_length]; simp; omega)]
        simp only [List.length_append, List.length_replicate]
        rw [show v - (2 * n + 2 * n) = v - 4 * n by omega]
        exact hget_mul (2 * n) (v - 4 * n) (by omega)
      · simp only [h3, ↓reduceIte]
        by_cases h4 : v < 14 * n + 2 * m
        · rw [List.getD_eq_getElem _ _ (by simp; omega),
            List.getElem_append_right (by simp; omega),
            List.getElem_replicate]
        · rw [List.getD_eq_default _ _ (by simp; omega)]

/-- Every perfect AoN schedule is also a perfect PP schedule (no debt is overdue, so withholding
is vacuous, and AoN payments are integer multiples of `amount`). -/
theorem isPerfectSchedule_aon_to_pp {I : IDMInstance} {σ : Schedule}
    (h : I.IsPerfectSchedule .AoN σ) : I.IsPerfectSchedule .PP σ := by
  refine ⟨⟨?_, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, ?_⟩, h.2⟩
  · intro e t ht1 ht2
    rcases h.1.1 e t ht1 ht2 with h0 | ha
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨I.debts[e].amount, ha⟩
  · intro v _ t ⟨_, _, e, _, hov, _⟩
    exact h.2 e t hov

theorem sum_Icc_1_t_eq (f : ℕ → ℚ) :
    (∑ τ ∈ Finset.Icc 1 1, f τ = f 1) ∧
    (∑ τ ∈ Finset.Icc 1 2, f τ = f 1 + f 2) ∧
    (∑ τ ∈ Finset.Icc 1 3, f τ = f 1 + f 2 + f 3) := by
  refine ⟨by simp, ?_, ?_⟩
  · have h : Finset.Icc 1 2 = {1, 2} := by decide
    rw [h, Finset.sum_pair (by decide)]
  · have h : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [h, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    ring

end Papers.arxiv_2403_02198
