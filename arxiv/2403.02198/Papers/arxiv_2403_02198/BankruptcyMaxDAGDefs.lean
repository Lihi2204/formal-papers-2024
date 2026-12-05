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
public import Papers.arxiv_2403_02198.RestrictionRecognizers
public import Papers.arxiv_2403_02198.SubcubicISPrep

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Reusable Polynomial-Time DAG Recognizer (`thm7_isDAGBool`) -/

/-- Polynomial-time DAG recognizer on well-formed IDM instances: iterates `dagStep` `n + 1` times
from `List.replicate n true` (`n = I.initAssets.length`) and checks that no walk of length `n + 1`
remains. -/
@[expose] def thm7_isDAGBool (I : IDMInstance) : Bool :=
  ((dagStep I)^[I.initAssets.length + 1] (List.replicate I.initAssets.length true)).all fun b => !b

private lemma dagStep_iterate_eq_dagReachVec (I : IDMInstance) (k : ℕ) :
    (dagStep I)^[k] (List.replicate I.initAssets.length true) = dagReachVec I k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem thm7_isDAGBool_eq_true_iff {I : IDMInstance} (hI : I.IsWellFormed) :
    thm7_isDAGBool I = true ↔ I.IsDAG := by
  unfold thm7_isDAGBool
  rw [dagStep_iterate_eq_dagReachVec]
  change isDAGWithMaxPathLenBool I.initAssets.length I = true ↔ I.IsDAG
  rw [isDAGWithMaxPathLenBool_eq_true_iff hI I.initAssets.length, hI.1]
  constructor
  · exact IDMInstance.IsDAGWithMaxPathLen.isDAG
  · rintro ⟨ord, hord⟩
    let rk : ℕ → ℕ := fun v => ((Finset.range I.numNodes).filter fun u => ord u < ord v).card
    refine ⟨rk, fun v hv => ?_, fun d hd => ?_⟩
    · calc rk v ≤ (Finset.range I.numNodes).card := Finset.card_filter_le _ _
        _ = I.numNodes := Finset.card_range _
    · have hdeb := (hI.2 d hd).1
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun w hw => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range] at hw ⊢
        exact ⟨hw.1, lt_trans hw.2 (hord d hd)⟩
      · have hin : d.debtor ∈ (Finset.range I.numNodes).filter (fun w => ord w < ord d.creditor) :=
          by simp [hdeb, hord d hd]
        rw [← heq] at hin
        exact lt_irrefl _ (Finset.mem_filter.mp hin).2

private lemma computableInPolyTime_dagStep' :
    ComputableInPolyTime (fun p : IDMInstance × List Bool => dagStep p.1 p.2)
      (encPair encIDM (encList encBool)) (encList encBool) := by
  dsimp only [dagStep_eq]
  let encIn := encPair encIDM (encList encBool)
  have hI : ComputableInPolyTime (fun p : IDMInstance × List Bool => p.1) encIn encIDM := fst _ _
  have hA : ComputableInPolyTime (fun p : IDMInstance × List Bool => p.2) encIn (encList encBool) :=
    snd _ _
  have hassets := encIDM_initAssets_polyTime hI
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
  have hdeb := encDebt_debtor_polyTime hd
  have hcred := encDebt_creditor_polyTime hd
  have huB : ComputableInPolyTime (fun r : ((IDMInstance × List Bool) × ℕ) × Debt => r.1.2)
      encD encNat := unary_to_binary.comp ((snd encIn encUnary).comp (fst encU encDebt))
  have heq : ComputableInPolyTime
      (fun r : ((IDMInstance × List Bool) × ℕ) × Debt => decide (r.2.debtor = r.1.2))
      encD encBool :=
    (show ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 = s.2))
      (encPair encNat encNat) encBool by fun_prop).comp (hdeb.prod huB)
  have hnU' := hnU.comp ((fst encIn encUnary).comp (fst encU encDebt))
  have hnB' := unary_to_binary.comp hnU'
  have hleB : ComputableInPolyTime
      (fun r : ((IDMInstance × List Bool) × ℕ) × Debt =>
        decide (r.2.creditor ≤ r.1.1.1.initAssets.length)) encD encBool :=
    (show ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 ≤ s.2))
      (encPair encNat encNat) encBool by fun_prop).comp (hcred.prod hnB')
  have hminB : ComputableInPolyTime
      (fun r : ((IDMInstance × List Bool) × ℕ) × Debt =>
        min r.2.creditor r.1.1.1.initAssets.length) encD encNat := by
    have hite := ComputableInPolyTime.ite hleB hcred hnB'
    dsimp only [Function.comp_def] at hite
    rwa [show (fun r : ((IDMInstance × List Bool) × ℕ) × Debt =>
          if decide (r.2.creditor ≤ r.1.1.1.initAssets.length) = true then r.2.creditor
          else r.1.1.1.initAssets.length) =
        (fun r => min r.2.creditor r.1.1.1.initAssets.length) from
      funext fun r => by simp [Nat.min_def]] at hite
  have hminU := binary_to_unary_bounded hminB hnU' (fun _ => Nat.min_le_right _ _)
  have hact := hA.comp ((fst encIn encUnary).comp (fst encU encDebt))
  have hget := (hact.prod hminU).trans (ComputableInPolyTime.listGetD (encA := encBool) false)
  exact (heq.prod hget).trans
    (show ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
      (encPair encBool encBool) encBool by fun_prop)

theorem computableInPolyTime_thm7_isDAGBool :
    ComputableInPolyTime thm7_isDAGBool encIDM encBool := by
  have hnU : ComputableInPolyTime (fun I : IDMInstance => I.initAssets.length) encIDM encUnary :=
    (ComputableInPolyTime.length_list encNat).comp (encIDM_initAssets_polyTime (by fun_prop))
  have hcount : ComputableInPolyTime (fun I : IDMInstance => I.initAssets.length + 1)
      encIDM encUnary :=
    (show ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary by fun_prop).comp hnU
  have hinit : ComputableInPolyTime (fun I : IDMInstance => List.replicate I.initAssets.length true)
      encIDM (encList encBool) := by
    have hrep : ComputableInPolyTime (fun n : ℕ => List.replicate n true)
        encUnary (encList encBool) := by
      have hmap : ComputableInPolyTime (fun n : ℕ => (List.range n).map fun _ => true)
          encUnary (encList encBool) :=
        ComputableInPolyTime.mapWithInput (by fun_prop) (const true)
      rwa [show (fun n : ℕ => (List.range n).map fun _ => true) =
          (fun n => List.replicate n true) from funext fun n => by simp] at hmap
    exact hrep.comp hnU
  have hlen_bool : ∀ (L : List Bool), (encList encBool L).length ≤ 3 * L.length := by
    intro L
    have h1 := length_encList_le encBool L (b := 1) fun b _ => by cases b <;> decide
    omega
  have hsize : PolyBounded (fun I : IDMInstance => (encIDM I).length)
      (fun I : IDMInstance => 3 * (encIDM I).length) :=
    PolyBounded.of_forall_le 3 1 fun _ => by rw [Nat.pow_one]; omega
  have hiter : ComputableInPolyTime
      (fun I : IDMInstance => (dagStep I)^[I.initAssets.length + 1]
        (List.replicate I.initAssets.length true)) encIDM (encList encBool) := by
    refine (ComputableInPolyTime.iterateWith_spec (par := fun I : IDMInstance => I)
      (by fun_prop) hcount hinit computableInPolyTime_dagStep'
      (fun I _ state => state.length = I.initAssets.length)
      (fun I => by simp)
      (fun I _ _ _ _ => by simp [dagStep_eq])
      hsize
      (fun I _ state _ hlen => ?_)).1
    have h1 := hlen_bool state
    have h2 : I.initAssets.length ≤ (encIDM I).length :=
      (length_le_length_encList encNat I.initAssets).trans (encIDM_initAssets_length_le I)
    omega
  unfold thm7_isDAGBool
  refine ComputableInPolyTime.allWithInput hiter ?_
  exact (show ComputableInPolyTime (fun b : Bool => !b) encBool encBool by fun_prop).comp
    (snd encIDM encBool)

/-! ### Part 1: Theorem 7 — `BankruptcyMaximization` on Bounded-Degree DAGs -/

/-- Structural restriction of Theorem 7 (`thm:bankmax`, `tcs_idm.tex:1674`). -/
@[expose] def BankruptcyMaxDAGRestriction (I : IDMInstance) : Prop :=
  I.lifetime = 2 ∧
  I.IsDAG ∧
  (∀ v < I.numNodes, I.outDegree v ≤ 2) ∧
  (∀ v < I.numNodes, I.inDegree v ≤ 3) ∧
  (∀ d ∈ I.debts, d.amount ≤ 2) ∧
  (∀ a ∈ I.initAssets, a ≤ 3)

/-- Polynomial-time Boolean recognizer for `BankruptcyMaxDAGRestriction` (on well-formed `I`). -/
@[expose] def bankruptcyMaxDAGRestrictionBool (I : IDMInstance) : Bool :=
  (I.debts.any fun d => decide (d.deadline = 2)) &&
  (I.debts.all fun d => decide (d.deadline ≤ 2) && decide (d.amount ≤ 2)) &&
  (I.initAssets.all fun a => decide (a ≤ 3)) &&
  thm7_isDAGBool I &&
  ((List.range I.initAssets.length).all fun v =>
    decide (I.outDegree v ≤ 2) && decide (I.inDegree v ≤ 3))

theorem lifetime_eq_two_iff {I : IDMInstance} :
    I.lifetime = 2 ↔ (∃ d ∈ I.debts, d.deadline = 2) ∧ ∀ d ∈ I.debts, d.deadline ≤ 2 := by
  constructor
  · intro hlife
    have hall : ∀ d ∈ I.debts, d.deadline ≤ 2 := fun d hd => hlife ▸ I.le_lifetime_of_mem hd
    suffices ∃ d ∈ I.debts, d.deadline = 2 from ⟨this, hall⟩
    by_contra hno; push Not at hno
    have hle1 : I.lifetime ≤ 1 := by
      dsimp only [IDMInstance.lifetime_eq]
      suffices ∀ (ds : List Debt) (acc : ℕ), acc ≤ 1 → (∀ d ∈ ds, d.deadline ≤ 1) →
          ds.foldl (fun a d => max a d.deadline) acc ≤ 1 from
        this I.debts 0 (by omega) fun d hd => by have := hall d hd; have := hno d hd; omega
      intro ds; induction ds with
      | nil => intro acc h _; exact h
      | cons d ds ih =>
        intro acc hacc hd; have hd1 := hd d List.mem_cons_self
        exact ih (max acc d.deadline) (by omega) fun x hx => hd x (List.mem_cons_of_mem _ hx)
    omega
  · rintro ⟨⟨d0, hd0, hdl0⟩, hall⟩
    have hge : 2 ≤ I.lifetime := by have := I.le_lifetime_of_mem hd0; omega
    have hle : I.lifetime ≤ 2 := by
      dsimp only [IDMInstance.lifetime_eq]
      suffices ∀ (ds : List Debt) (acc : ℕ), acc ≤ 2 → (∀ d ∈ ds, d.deadline ≤ 2) →
          ds.foldl (fun a d => max a d.deadline) acc ≤ 2 from
        this I.debts 0 (by omega) hall
      intro ds; induction ds with
      | nil => intro acc h _; exact h
      | cons d ds ih =>
        intro acc hacc hd; have hd2 := hd d List.mem_cons_self
        exact ih (max acc d.deadline) (by omega) fun x hx => hd x (List.mem_cons_of_mem _ hx)
    omega

theorem bankruptcyMaxDAGRestrictionBool_eq_true_iff {I : IDMInstance} (hI : I.IsWellFormed) :
    bankruptcyMaxDAGRestrictionBool I = true ↔ BankruptcyMaxDAGRestriction I := by
  unfold bankruptcyMaxDAGRestrictionBool BankruptcyMaxDAGRestriction
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, hI.1, lifetime_eq_two_iff, thm7_isDAGBool_eq_true_iff hI]
  constructor
  · rintro ⟨⟨⟨⟨hex, hda⟩, ha⟩, hdag⟩, hdeg⟩
    exact ⟨⟨hex, fun d hd => (hda d hd).1⟩, hdag, fun v hv => (hdeg v hv).1,
      fun v hv => (hdeg v hv).2, fun d hd => (hda d hd).2, ha⟩
  · rintro ⟨⟨hex, hdl⟩, hdag, hout, hin, hamt, ha⟩
    exact ⟨⟨⟨⟨hex, fun d hd => ⟨hdl d hd, hamt d hd⟩⟩, ha⟩, hdag⟩,
      fun v hv => ⟨hout v hv, hin v hv⟩⟩

theorem computableInPolyTime_bankruptcyMaxDAGRestrictionBool :
    ComputableInPolyTime bankruptcyMaxDAGRestrictionBool encIDM encBool := by
  unfold bankruptcyMaxDAGRestrictionBool
  have hdebts : ComputableInPolyTime (fun I : IDMInstance => I.debts) encIDM (encList encDebt) :=
    encIDM_debts_polyTime (by fun_prop)
  have hassets : ComputableInPolyTime (fun I : IDMInstance => I.initAssets) encIDM (encList encNat)
    := encIDM_initAssets_polyTime (by fun_prop)
  have hand : ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
      (encPair encBool encBool) encBool := by fun_prop
  have h1 : ComputableInPolyTime
      (fun I : IDMInstance => I.debts.any fun d => decide (d.deadline = 2)) encIDM encBool :=
    ComputableInPolyTime.anyWithInput hdebts
      ((show ComputableInPolyTime (fun n : ℕ => decide (n = 2)) encNat encBool by fun_prop).comp
        (encDebt_deadline_polyTime (snd encIDM encDebt)))
  have h2 : ComputableInPolyTime
      (fun I : IDMInstance => I.debts.all fun d => decide (d.deadline ≤ 2) && decide (d.amount ≤ 2))
      encIDM encBool := by
    refine ComputableInPolyTime.allWithInput hdebts ?_
    have hdl := (show ComputableInPolyTime (fun n : ℕ => decide (n ≤ 2))
      encNat encBool by fun_prop).comp (encDebt_deadline_polyTime (snd encIDM encDebt))
    have ham := (show ComputableInPolyTime (fun n : ℕ => decide (n ≤ 2))
      encNat encBool by fun_prop).comp (encDebt_amount_polyTime (snd encIDM encDebt))
    exact (hdl.prod ham).trans hand
  have h3 : ComputableInPolyTime (fun I : IDMInstance => I.initAssets.all fun a => decide (a ≤ 3))
      encIDM encBool :=
    ComputableInPolyTime.allWithInput hassets
      ((show ComputableInPolyTime (fun n : ℕ => decide (n ≤ 3)) encNat encBool by fun_prop).comp
        (snd encIDM encNat))
  have h4 := computableInPolyTime_thm7_isDAGBool
  have h5 : ComputableInPolyTime
      (fun I : IDMInstance => (List.range I.initAssets.length).all fun v =>
        decide (I.outDegree v ≤ 2) && decide (I.inDegree v ≤ 3)) encIDM encBool := by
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
        have hdb := encDebt_debtor_polyTime (snd (encPair encIDM encUnary) encDebt)
        have hvB := unary_to_binary.comp
          ((snd encIDM encUnary).comp (fst (encPair encIDM encUnary) encDebt))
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
        have hcr := encDebt_creditor_polyTime (snd (encPair encIDM encUnary) encDebt)
        have hvB := unary_to_binary.comp
          ((snd encIDM encUnary).comp (fst (encPair encIDM encUnary) encDebt))
        exact (show ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 = s.2))
          (encPair encNat encNat) encBool by fun_prop).comp (hcr.prod hvB)
      exact (ComputableInPolyTime.length_list encDebt).comp hflt
    have ho2 := (show ComputableInPolyTime (fun n : ℕ => decide (n ≤ 2))
      encUnary encBool by fun_prop).comp hout
    have hi3 := (show ComputableInPolyTime (fun n : ℕ => decide (n ≤ 3))
      encUnary encBool by fun_prop).comp hin
    exact (ho2.prod hi3).trans hand
  exact ((((((h1.prod h2).trans hand).prod h3).trans hand).prod h4).trans hand).prod h5
    |>.trans hand

/-! #### Normalization of `SubcubicISInstance` -/

/-- Polynomial-time Boolean validity checker for `SubcubicISInstance.IsValid`. -/
@[expose] def subcubicISValidBool (G : SubcubicISInstance) : Bool :=
  (G.edges.all fun e => decide ((G.edges.filter fun e' => e' == e).length = 1)) &&
  (G.edges.all fun e => decide (e.1 < e.2 ∧ e.2 < G.numNodes)) &&
  ((List.range G.numNodes).all fun v => decide (1 ≤ G.degree v ∧ G.degree v ≤ 3))

private lemma nodup_iff_all_filter_eq_one {α : Type*} [DecidableEq α] (L : List α) :
    L.Nodup ↔ ∀ x ∈ L, (L.filter fun y => y == x).length = 1 := by
  have hcnt : ∀ x : α, (L.filter fun y => y == x).length = L.count x := by
    intro x; induction L with
    | nil => simp
    | cons a as ih => by_cases h : a = x <;> simp [h, ih]
  simp_rw [hcnt]
  clear hcnt
  constructor
  · intro hnd x hx; exact List.count_eq_one_of_mem hnd hx
  · intro hall; induction L with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      refine List.nodup_cons.mpr ⟨?_, ih ?_⟩
      · intro ha; have h1 := hall a List.mem_cons_self
        rw [List.count_cons_self] at h1
        have hpos : 0 < as.count a := List.count_pos_iff.mpr ha; omega
      · intro x hx; have h1 := hall x (List.mem_cons_of_mem _ hx)
        by_cases hxa : a = x
        · subst hxa; rw [List.count_cons_self] at h1
          have hpos : 0 < as.count a := List.count_pos_iff.mpr hx; omega
        · rwa [List.count_cons_of_ne hxa] at h1

private lemma subcubicISValidBool_eq_true_iff (G : SubcubicISInstance) :
    subcubicISValidBool G = true ↔ G.IsValid := by
  dsimp only [subcubicISValidBool, SubcubicISInstance.IsValid_eq]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    nodup_iff_all_filter_eq_one]
  tauto

/-- Normalize any `SubcubicISInstance` to a valid nonempty instance (`1 ≤ numNodes`,
`1 ≤ edges.length`) preserving membership in `SubcubicIndependentSet`. -/
@[expose] def normalizeSubcubicIS (G : SubcubicISInstance) : SubcubicISInstance :=
  if subcubicISValidBool G then
    if G.numNodes = 0 then
      if G.target = 0 then ⟨2, [(0, 1)], 1⟩ else ⟨2, [(0, 1)], 2⟩
    else G
  else ⟨2, [(0, 1)], 2⟩

theorem subcubicIS_yes_valid : (⟨2, [(0, 1)], 1⟩ : SubcubicISInstance) ∈
    SubcubicIndependentSet := by
  refine ⟨⟨by decide, by decide, fun v hv => by interval_cases v <;> decide⟩, ?_⟩
  refine ⟨{0}, fun v hv => by simp only [Finset.mem_singleton] at hv; subst hv; decide, by decide,
    fun e he => by simp only [List.mem_singleton] at he; rcases he with rfl; decide⟩

theorem subcubicIS_no_valid : (⟨2, [(0, 1)], 2⟩ : SubcubicISInstance).IsValid ∧
    (⟨2, [(0, 1)], 2⟩ : SubcubicISInstance) ∉ SubcubicIndependentSet := by
  refine ⟨⟨by decide, by decide, fun v hv => by interval_cases v <;> decide⟩, ?_⟩
  rintro ⟨_, S, hSlt, hScard, hSind⟩
  have hsub : S ⊆ {0, 1} := fun v hv => by have := hSlt v hv; dsimp only at this; simp; omega
  have hle : S.card ≤ ({0, 1} : Finset ℕ).card := Finset.card_le_card hsub
  have heq : S = {0, 1} :=
    Finset.eq_of_subset_of_card_le hsub (by dsimp only at hScard; simp; omega)
  exact hSind (0, 1) (by simp) ⟨by simp [heq], by simp [heq]⟩

theorem normalizeSubcubicIS_valid (G : SubcubicISInstance) :
    (normalizeSubcubicIS G).IsValid ∧ 1 ≤ (normalizeSubcubicIS G).numNodes ∧
      1 ≤ (normalizeSubcubicIS G).edges.length := by
  unfold normalizeSubcubicIS
  split_ifs with hv h0 ht
  · exact ⟨subcubicIS_yes_valid.1, by decide, by decide⟩
  · exact ⟨subcubicIS_no_valid.1, by decide, by decide⟩
  · have hval := (subcubicISValidBool_eq_true_iff G).mp hv
    have hd0 := (hval.2.2 0 (by omega)).1
    have hne : 1 ≤ G.edges.length := by
      have hle : (G.edges.filter fun e => decide (e.1 = 0 ∨ e.2 = 0)).length ≤ G.edges.length :=
        List.length_filter_le _ _
      dsimp only [SubcubicISInstance.degree_eq] at hd0; omega
    exact ⟨hval, by omega, hne⟩
  · exact ⟨subcubicIS_no_valid.1, by decide, by decide⟩

theorem normalizeSubcubicIS_mem_iff (G : SubcubicISInstance) :
    normalizeSubcubicIS G ∈ SubcubicIndependentSet ↔ G ∈ SubcubicIndependentSet := by
  unfold normalizeSubcubicIS
  split_ifs with hv h0 ht
  · have hval := (subcubicISValidBool_eq_true_iff G).mp hv
    simp only [subcubicIS_yes_valid, true_iff]
    exact ⟨hval, ∅, fun v h => by simp at h, by omega, fun _ _ h => by simp at h⟩
  · simp only [subcubicIS_no_valid.2, false_iff]
    rintro ⟨_, S, hSlt, hScard, _⟩
    have hS0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
      have := hSlt v hv; omega
    subst hS0; simp at hScard; omega
  · rfl
  · simp only [subcubicIS_no_valid.2, false_iff]
    intro h; exact hv ((subcubicISValidBool_eq_true_iff G).mpr h.1)

theorem computableInPolyTime_normalizeSubcubicIS :
    ComputableInPolyTime normalizeSubcubicIS encSubcubicIS encSubcubicIS := by
  have hnumU : ComputableInPolyTime (fun G : SubcubicISInstance => G.numNodes)
      encSubcubicIS encUnary := encSubcubicIS_numNodes_polyTime (by fun_prop)
  have hnumB : ComputableInPolyTime (fun G : SubcubicISInstance => G.numNodes)
      encSubcubicIS encNat := unary_to_binary.comp hnumU
  have hedges : ComputableInPolyTime (fun G : SubcubicISInstance => G.edges)
      encSubcubicIS (encList (encPair encNat encNat)) := encSubcubicIS_edges_polyTime (by fun_prop)
  have htar : ComputableInPolyTime (fun G : SubcubicISInstance => G.target)
      encSubcubicIS encNat := encSubcubicIS_target_polyTime (by fun_prop)
  have hand : ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
      (encPair encBool encBool) encBool := by fun_prop
  have hval : ComputableInPolyTime subcubicISValidBool encSubcubicIS encBool := by
    unfold subcubicISValidBool
    have h1 : ComputableInPolyTime
        (fun G : SubcubicISInstance =>
          G.edges.all fun e => decide ((G.edges.filter fun e' => e' == e).length = 1))
        encSubcubicIS encBool := by
      refine ComputableInPolyTime.allWithInput hedges ?_
      have hflt : ComputableInPolyTime
          (fun p : SubcubicISInstance × (ℕ × ℕ) => p.1.edges.filter fun e' => e' == p.2)
          (encPair encSubcubicIS (encPair encNat encNat)) (encList (encPair encNat encNat)) := by
        refine ComputableInPolyTime.filterWithInput (hedges.comp (fst _ _)) ?_
        have ha : ComputableInPolyTime (fun q : (SubcubicISInstance × (ℕ × ℕ)) × (ℕ × ℕ) => q.2)
            (encPair (encPair encSubcubicIS (encPair encNat encNat)) (encPair encNat encNat))
            (encPair encNat encNat) := snd _ _
        have hb : ComputableInPolyTime (fun q : (SubcubicISInstance × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2)
            (encPair (encPair encSubcubicIS (encPair encNat encNat)) (encPair encNat encNat))
            (encPair encNat encNat) := (snd _ _).comp (fst _ _)
        exact (show ComputableInPolyTime (fun s : (ℕ × ℕ) × (ℕ × ℕ) => s.1 == s.2)
          (encPair (encPair encNat encNat) (encPair encNat encNat)) encBool by fun_prop).comp
            (ha.prod hb)
      exact (show ComputableInPolyTime (fun n : ℕ => decide (n = 1))
        encUnary encBool by fun_prop).comp
          ((ComputableInPolyTime.length_list (encPair encNat encNat)).comp hflt)
    have h2 : ComputableInPolyTime
        (fun G : SubcubicISInstance =>
          G.edges.all fun e => decide (e.1 < e.2 ∧ e.2 < G.numNodes)) encSubcubicIS encBool := by
      refine ComputableInPolyTime.allWithInput hedges ?_
      have he1 : ComputableInPolyTime (fun p : SubcubicISInstance × (ℕ × ℕ) => p.2.1)
          (encPair encSubcubicIS (encPair encNat encNat)) encNat := (fst _ _).comp (snd _ _)
      have he2 : ComputableInPolyTime (fun p : SubcubicISInstance × (ℕ × ℕ) => p.2.2)
          (encPair encSubcubicIS (encPair encNat encNat)) encNat := (snd _ _).comp (snd _ _)
      have hn := hnumB.comp (fst encSubcubicIS (encPair encNat encNat))
      have c1 := (show ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 < s.2))
        (encPair encNat encNat) encBool by fun_prop).comp (he1.prod he2)
      have c2 := (show ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 < s.2))
        (encPair encNat encNat) encBool by fun_prop).comp (he2.prod hn)
      have hc := (c1.prod c2).trans hand
      dsimp only [Function.comp_def] at hc
      rwa [show (fun p : SubcubicISInstance × (ℕ × ℕ) =>
            decide (p.2.1 < p.2.2) && decide (p.2.2 < p.1.numNodes)) =
          (fun p => decide (p.2.1 < p.2.2 ∧ p.2.2 < p.1.numNodes)) from
        funext fun p => by simp] at hc
    have h3 : ComputableInPolyTime
        (fun G : SubcubicISInstance =>
          (List.range G.numNodes).all fun v => decide (1 ≤ G.degree v ∧ G.degree v ≤ 3))
        encSubcubicIS encBool := by
      have hr := (show ComputableInPolyTime List.range encUnary (encList encUnary) by
        fun_prop).comp hnumU
      refine ComputableInPolyTime.allWithInput hr ?_
      have hdeg : ComputableInPolyTime (fun p : SubcubicISInstance × ℕ => p.1.degree p.2)
          (encPair encSubcubicIS encUnary) encUnary := by
        dsimp only [SubcubicISInstance.degree_eq]
        have hflt : ComputableInPolyTime
            (fun p : SubcubicISInstance × ℕ =>
              p.1.edges.filter fun e => decide (e.1 = p.2 ∨ e.2 = p.2))
            (encPair encSubcubicIS encUnary) (encList (encPair encNat encNat)) := by
          refine ComputableInPolyTime.filterWithInput (hedges.comp (fst encSubcubicIS encUnary)) ?_
          have hv := unary_to_binary.comp
            ((snd encSubcubicIS encUnary).comp
              (fst (encPair encSubcubicIS encUnary) (encPair encNat encNat)))
          have he1 := (fst encNat encNat).comp (snd (encPair encSubcubicIS encUnary)
            (encPair encNat encNat))
          have he2 := (snd encNat encNat).comp (snd (encPair encSubcubicIS encUnary)
            (encPair encNat encNat))
          have c1 := (show ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 = s.2))
            (encPair encNat encNat) encBool by fun_prop).comp (he1.prod hv)
          have c2 := (show ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 = s.2))
            (encPair encNat encNat) encBool by fun_prop).comp (he2.prod hv)
          have hor := (c1.prod c2).trans
            (show ComputableInPolyTime (fun s : Bool × Bool => s.1 || s.2)
              (encPair encBool encBool) encBool by fun_prop)
          dsimp only [Function.comp_def] at hor
          rwa [show (fun q : (SubcubicISInstance × ℕ) × (ℕ × ℕ) =>
                decide (q.2.1 = q.1.2) || decide (q.2.2 = q.1.2)) =
              (fun q => decide (q.2.1 = q.1.2 ∨ q.2.2 = q.1.2)) from
            funext fun q => by simp] at hor
        exact (ComputableInPolyTime.length_list (encPair encNat encNat)).comp hflt
      have c1 := (show ComputableInPolyTime (fun n : ℕ => decide (1 ≤ n))
        encUnary encBool by fun_prop).comp hdeg
      have c2 := (show ComputableInPolyTime (fun n : ℕ => decide (n ≤ 3))
        encUnary encBool by fun_prop).comp hdeg
      have hc := (c1.prod c2).trans hand
      dsimp only [Function.comp_def] at hc
      rwa [show (fun p : SubcubicISInstance × ℕ =>
            decide (1 ≤ p.1.degree p.2) && decide (p.1.degree p.2 ≤ 3)) =
          (fun p => decide (1 ≤ p.1.degree p.2 ∧ p.1.degree p.2 ≤ 3)) from
        funext fun p => by simp] at hc
    exact ((h1.prod h2).trans hand).prod h3 |>.trans hand
  unfold normalizeSubcubicIS
  have h0 : ComputableInPolyTime (fun G : SubcubicISInstance => decide (G.numNodes = 0))
      encSubcubicIS encBool :=
    (show ComputableInPolyTime (fun n : ℕ => decide (n = 0))
      encUnary encBool by fun_prop).comp hnumU
  have ht0 : ComputableInPolyTime (fun G : SubcubicISInstance => decide (G.target = 0))
      encSubcubicIS encBool :=
    (show ComputableInPolyTime (fun n : ℕ => decide (n = 0)) encNat encBool by fun_prop).comp htar
  have hinner := ComputableInPolyTime.ite ht0
    (const (encOut := encSubcubicIS) (⟨2, [(0, 1)], 1⟩ : SubcubicISInstance))
    (const (encOut := encSubcubicIS) (⟨2, [(0, 1)], 2⟩ : SubcubicISInstance))
  have hid :
      ComputableInPolyTime (fun G : SubcubicISInstance => G) encSubcubicIS encSubcubicIS := by
    fun_prop
  have hmid := ComputableInPolyTime.ite h0 hinner hid
  have hout := ComputableInPolyTime.ite hval hmid
    (const (encOut := encSubcubicIS) (⟨2, [(0, 1)], 2⟩ : SubcubicISInstance))
  rwa [show (fun G : SubcubicISInstance =>
        if subcubicISValidBool G = true then
          if decide (G.numNodes = 0) = true then
            if decide (G.target = 0) = true then (⟨2, [(0, 1)], 1⟩ : SubcubicISInstance)
            else ⟨2, [(0, 1)], 2⟩
          else G
        else ⟨2, [(0, 1)], 2⟩) =
      (fun G => if subcubicISValidBool G = true then
        if G.numNodes = 0 then
          if G.target = 0 then ⟨2, [(0, 1)], 1⟩ else ⟨2, [(0, 1)], 2⟩
        else G
      else ⟨2, [(0, 1)], 2⟩) from funext fun G => by simp] at hout

/-! #### Core Reduction `SubcubicIndependentSet` → `BankruptcyMaximization` (All 3 Variants) -/

/-- Core Theorem 7 reduction from a valid nonempty `SubcubicISInstance` `G` to `(I, m + K)`:
- edge nodes `0 ≤ j < m` with initial asset `2` and two debts `2@1` to `m + u` and `m + w`;
- vertex nodes `m ≤ m + v < m + n` with initial asset `0` and one debt `1@2` to sink `m + n + v`;
- sink nodes `m + n ≤ m + n + v < m + 2 * n` with initial asset `0` and no outgoing debts. -/
@[expose] def thm7RedCore (G : SubcubicISInstance) : IDMInstance × ℕ :=
  let n := G.numNodes
  let m := G.edges.length
  let edgeDebts : List Debt :=
    (List.range m).flatMap fun j =>
      let e := G.edges.getD j (0, 0)
      [⟨j, m + e.1, 2, 1, 1⟩, ⟨j, m + e.2, 2, 1, 1⟩]
  let vertDebts : List Debt :=
    (List.range n).map fun v => ⟨m + v, m + n + v, 1, 2, 2⟩
  let assets : List ℕ := List.replicate m 2 ++ List.replicate (2 * n) 0
  (⟨m + 2 * n, edgeDebts ++ vertDebts, assets⟩, m + G.target)

/-- Total Theorem 7 reduction `SubcubicISInstance → IDMInstance × ℕ`. -/
@[expose] def thm7Reduction (G : SubcubicISInstance) : IDMInstance × ℕ :=
  thm7RedCore (normalizeSubcubicIS G)

theorem thm7RedCore_eq (G : SubcubicISInstance) :
    thm7RedCore G =
      let n := G.numNodes; let m := G.edges.length
      (⟨m + 2 * n,
        ((List.range m).flatMap fun j =>
          let e := G.edges.getD j (0, 0)
          [⟨j, m + e.1, 2, 1, 1⟩, ⟨j, m + e.2, 2, 1, 1⟩]) ++
        ((List.range n).map fun v => ⟨m + v, m + n + v, 1, 2, 2⟩),
        List.replicate m 2 ++ List.replicate (2 * n) 0⟩, m + G.target) := rfl

theorem thm7Reduction_eq (G : SubcubicISInstance) :
    thm7Reduction G = thm7RedCore (normalizeSubcubicIS G) := rfl

theorem thm7RedCore_isWellFormed {G : SubcubicISInstance} (hG : G.IsValid) :
    (thm7RedCore G).1.IsWellFormed := by
  dsimp only [thm7RedCore, IDMInstance.IsWellFormed_eq]
  refine ⟨by simp, fun d hd => ?_⟩
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map] at hd
  rcases hd with ⟨j, hj, rfl | rfl⟩ | ⟨v, hv, rfl⟩
  · have he := hG.2.1 (G.edges.getD j (0, 0))
      (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
    dsimp only; omega
  · have he := hG.2.1 (G.edges.getD j (0, 0))
      (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
    dsimp only; omega
  · dsimp only; omega

theorem thm7RedCore_restriction {G : SubcubicISInstance} (hG : G.IsValid)
    (hn : 1 ≤ G.numNodes) : BankruptcyMaxDAGRestriction (thm7RedCore G).1 := by
  set I := (thm7RedCore G).1
  set n := G.numNodes
  set m := G.edges.length
  have hwf := thm7RedCore_isWellFormed hG
  have hlife : I.lifetime = 2 := by
    rw [lifetime_eq_two_iff]
    refine ⟨⟨⟨m + 0, m + n + 0, 1, 2, 2⟩, ?_, rfl⟩, fun d hd => ?_⟩
    · simp only [I, thm7RedCore, List.mem_append, List.mem_map, List.mem_range]
      right; exact ⟨0, by omega, rfl⟩
    · simp only [I, thm7RedCore, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_map] at hd
      rcases hd with ⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl⟩ <;> dsimp only <;> omega
  have hdag : I.IsDAG := by
    refine ⟨fun v => if v < m then 0 else if v < m + n then 1 else 2, fun d hd => ?_⟩
    simp only [I, thm7RedCore, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map] at hd
    rcases hd with ⟨j, hj, rfl | rfl⟩ | ⟨v, hv, rfl⟩
    · have he := hG.2.1 (G.edges.getD j (0, 0))
        (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
      dsimp only; split_ifs <;> omega
    · have he := hG.2.1 (G.edges.getD j (0, 0))
        (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
      dsimp only; split_ifs <;> omega
    · dsimp only; split_ifs <;> omega
  have hflat_len : ∀ {α : Type} (l : List α) (f : α → List Debt) (p : Debt → Bool),
      ((l.flatMap f).filter p).length = (l.map fun x => ((f x).filter p).length).sum := by
    intro α l f p; induction l with | nil => simp | cons a as ih => simp [List.filter_append, ih]
  have hsum_ind : ∀ (k : ℕ) (f : ℕ → ℕ) (v0 : ℕ),
      (∀ i < k, i ≠ v0 → f i = 0) → (∀ i < k, f i ≤ 2) → ((List.range k).map f).sum ≤ 2 := by
    intro k f v0 h0 hbd; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      by_cases hk : k = v0
      · subst hk
        have hz : ((List.range k).map f).sum = 0 := List.sum_eq_zero fun x hx => by
          rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
          have hi' := List.mem_range.mp hi
          exact h0 i (by omega) (by omega)
        rw [hz, zero_add]; exact hbd k (by omega)
      · rw [h0 k (by omega) hk, add_zero]
        exact ih (fun i hi => h0 i (by omega)) (fun i hi => hbd i (by omega))
  have hout : ∀ v < I.numNodes, I.outDegree v ≤ 2 := by
    intro v hv
    dsimp only [IDMInstance.outDegree_eq]
    simp only [I, thm7RedCore, List.filter_append, List.length_append, hflat_len]
    by_cases hvm : v < m
    · have hv2 : (((List.range n).map fun w => (⟨m + w, m + n + w, 1, 2, 2⟩ : Debt)).filter
          fun d => decide (d.debtor = v)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro d hd; rcases List.mem_map.mp hd with ⟨w, _, rfl⟩; simp; omega
      rw [hv2, add_zero]
      exact hsum_ind m _ v (fun j _ hne => by simp [hne]) (fun j _ => by
        simp only [List.filter_cons, List.filter_nil]; split_ifs <;> simp)
    · have hv1 : ((List.range m).map fun j =>
          (([⟨j, m + (G.edges.getD j (0, 0)).1, 2, 1, 1⟩,
             ⟨j, m + (G.edges.getD j (0, 0)).2, 2, 1, 1⟩] : List Debt).filter
            fun d => decide (d.debtor = v)).length).sum = 0 :=
        List.sum_eq_zero fun x hx => by
          rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
          have := List.mem_range.mp hj; simp [show j ≠ v by omega]
      rw [hv1, zero_add]
      have hmap_len : (((List.range n).map fun w => (⟨m + w, m + n + w, 1, 2, 2⟩ : Debt)).filter
          fun d => decide (d.debtor = v)).length =
          ((List.range n).map fun w => if m + w = v then 1 else 0).sum := by
        have : ∀ l : List ℕ,
            ((l.map fun w => (⟨m + w, m + n + w, 1, 2, 2⟩ : Debt)).filter
              fun d => decide (d.debtor = v)).length = (l.map fun w => if m + w =
                v then 1 else 0).sum := by
          intro l; induction l with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.filter_cons, List.sum_cons]
            by_cases h : m + a = v <;> simp [h, ih] ; omega
        exact this (List.range n)
      rw [hmap_len]
      exact hsum_ind n _ (v - m) (fun w _ hne => by split_ifs <;> omega)
        (fun w _ => by split_ifs <;> omega)
  have hin : ∀ v < I.numNodes, I.inDegree v ≤ 3 := by
    intro v hv
    dsimp only [IDMInstance.inDegree_eq]
    simp only [I, thm7RedCore, List.filter_append, List.length_append, hflat_len]
    by_cases hvm : v < m
    · have h1 : ((List.range m).map fun j =>
          (([⟨j, m + (G.edges.getD j (0, 0)).1, 2, 1, 1⟩,
             ⟨j, m + (G.edges.getD j (0, 0)).2, 2, 1, 1⟩] : List Debt).filter
            fun d => decide (d.creditor = v)).length).sum = 0 :=
        List.sum_eq_zero fun x hx => by
          rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
          simp only [List.filter_cons, List.filter_nil, List.length_nil, decide_eq_true_eq,
            show m + (G.edges.getD j (0, 0)).1 ≠ v by omega,
            show m + (G.edges.getD j (0, 0)).2 ≠ v by omega, ↓reduceIte]
      have h2 : (((List.range n).map fun w => (⟨m + w, m + n + w, 1, 2, 2⟩ : Debt)).filter
          fun d => decide (d.creditor = v)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro d hd; rcases List.mem_map.mp hd with ⟨w, _, rfl⟩; simp; omega
      change _ + _ ≤ 3
      rw [show ((List.range G.edges.length).map _).sum = 0 from h1, h2]
      decide
    · by_cases hvn : v < m + n
      · have h2 : (((List.range n).map fun w => (⟨m + w, m + n + w, 1, 2, 2⟩ : Debt)).filter
            fun d => decide (d.creditor = v)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro d hd; rcases List.mem_map.mp hd with ⟨w, _, rfl⟩; simp; omega
        rw [h2, add_zero]
        set v0 := v - m
        have hv0 : v0 < n := by omega
        have hdeg_le := (hG.2.2 v0 hv0).2
        dsimp only [SubcubicISInstance.degree_eq] at hdeg_le
        have hsum_eq : ((List.range m).map fun j =>
            (([⟨j, m + (G.edges.getD j (0, 0)).1, 2, 1, 1⟩,
               ⟨j, m + (G.edges.getD j (0, 0)).2, 2, 1, 1⟩] : List Debt).filter
              fun d => decide (d.creditor = v)).length).sum =
            (G.edges.filter fun e => decide (e.1 = v0 ∨ e.2 = v0)).length := by
          have hfin : ∀ (L : List (ℕ × ℕ)),
              ((List.range L.length).map fun j =>
                if (L.getD j (0, 0)).1 = v0 ∨ (L.getD j (0, 0)).2 = v0 then 1 else 0).sum =
              (L.filter fun e => decide (e.1 = v0 ∨ e.2 = v0)).length := by
            intro L; induction L with
            | nil => simp
            | cons a as ih =>
              rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
                List.map_map]
              have htail : ((List.range as.length).map
                  ((fun j => if ((a :: as).getD j (0, 0)).1 = v0 ∨
                      ((a :: as).getD j (0, 0)).2 = v0 then 1 else 0) ∘ Nat.succ)).sum =
                  ((List.range as.length).map fun j =>
                    if (as.getD j (0, 0)).1 = v0 ∨
                      (as.getD j (0, 0)).2 = v0 then 1 else 0).sum := rfl
              rw [htail, ih]
              simp only [List.getD_cons_zero, List.filter_cons]
              by_cases h : a.1 = v0 ∨ a.2 = v0 <;> simp [h] ; omega
          rw [← hfin G.edges]
          congr 1; apply List.map_congr_left; intro j hj
          have hj' := List.mem_range.mp hj
          have hlt :=
            (hG.2.1 (G.edges.getD j (0, 0))
              (by rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj')).1
          simp only [List.filter_cons, List.filter_nil]
          have hmv : m + v0 = v := by omega
          by_cases h1 : (G.edges.getD j (0, 0)).1 = v0
          · have h2 : m + (G.edges.getD j (0, 0)).2 ≠ v := by omega
            simp only [h1, hmv, h2, true_or, decide_true, decide_false, Bool.false_eq_true,
              ↓reduceIte, List.length_cons, List.length_nil]
          · by_cases h2 : (G.edges.getD j (0, 0)).2 = v0
            · have h1' : m + (G.edges.getD j (0, 0)).1 ≠ v := by omega
              simp only [h1, h2, hmv, h1', or_true, decide_true, decide_false, Bool.false_eq_true,
                ↓reduceIte, List.length_cons, List.length_nil]
            · have h1' : m + (G.edges.getD j (0, 0)).1 ≠ v := by omega
              have h2' : m + (G.edges.getD j (0, 0)).2 ≠ v := by omega
              simp only [h1, h2, h1', h2', or_self, decide_false, Bool.false_eq_true,
                ↓reduceIte, List.length_nil]
        exact (show ((List.range G.edges.length).map _).sum = _ from hsum_eq) ▸ hdeg_le
      · have h1 : ((List.range m).map fun j =>
            (([⟨j, m + (G.edges.getD j (0, 0)).1, 2, 1, 1⟩,
               ⟨j, m + (G.edges.getD j (0, 0)).2, 2, 1, 1⟩] : List Debt).filter
              fun d => decide (d.creditor = v)).length).sum = 0 :=
          List.sum_eq_zero fun x hx => by
            rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
            have hj' := List.mem_range.mp hj
            have he := hG.2.1 (G.edges.getD j (0, 0))
              (by rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj')
            simp only [List.filter_cons, List.filter_nil, List.length_nil, decide_eq_true_eq,
              show m + (G.edges.getD j (0, 0)).1 ≠ v by omega,
              show m + (G.edges.getD j (0, 0)).2 ≠ v by omega, ↓reduceIte]
        rw [show ((List.range G.edges.length).map _).sum = 0 from h1, zero_add]
        have hmap_len : (((List.range n).map fun w => (⟨m + w, m + n + w, 1, 2, 2⟩ : Debt)).filter
            fun d => decide (d.creditor = v)).length =
            ((List.range n).map fun w => if m + n + w = v then 1 else 0).sum := by
          have : ∀ l : List ℕ,
              ((l.map fun w => (⟨m + w, m + n + w, 1, 2, 2⟩ : Debt)).filter
                fun d => decide (d.creditor = v)).length =
                (l.map fun w => if m + n + w = v then 1 else 0).sum := by
            intro l; induction l with
            | nil => simp
            | cons a as ih =>
              simp only [List.map_cons, List.filter_cons, List.sum_cons]
              by_cases h : m + n + a = v <;> simp [h, ih] ; omega
          exact this (List.range n)
        rw [hmap_len]
        exact (hsum_ind n _ (v - (m + n)) (fun w _ hne => by split_ifs <;> omega)
          (fun w _ => by split_ifs <;> omega)).trans (by decide)
  have hamt : ∀ d ∈ I.debts, d.amount ≤ 2 := by
    intro d hd
    simp only [I, thm7RedCore, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map] at hd
    rcases hd with ⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl⟩ <;> dsimp only <;> omega
  have hass : ∀ a ∈ I.initAssets, a ≤ 3 := by
    intro a ha; simp only [I, thm7RedCore, List.mem_append, List.mem_replicate] at ha
    rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  exact ⟨hlife, hdag, hout, hin, hamt, hass⟩

theorem thm7RedCore_debts_length (G : SubcubicISInstance) :
    (thm7RedCore G).1.debts.length = 2 * G.edges.length + G.numNodes := by
  unfold thm7RedCore
  have hfl : ∀ k (f : ℕ → List Debt), (∀ i, (f i).length = 2) →
      ((List.range k).flatMap f).length = 2 * k := by
    intro k f hf; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp [hf]; omega
  rw [List.length_append, hfl G.edges.length _ (fun _ => rfl), List.length_map, List.length_range]

theorem thm7RedCore_getElem_edge (G : SubcubicISInstance) (j : ℕ) (hj : j < G.edges.length) :
    (thm7RedCore G).1.debts[2 * j]'(by rw [thm7RedCore_debts_length]; omega) =
      ⟨j, G.edges.length + (G.edges.getD j (0, 0)).1, 2, 1, 1⟩ ∧
    (thm7RedCore G).1.debts[2 * j + 1]'(by rw [thm7RedCore_debts_length]; omega) =
      ⟨j, G.edges.length + (G.edges.getD j (0, 0)).2, 2, 1, 1⟩ := by
  have hfl : ∀ (k : ℕ) (f : ℕ → Debt × Debt),
      ((List.range k).flatMap fun i => [(f i).1, (f i).2]).length = 2 * k := by
    intro k f; induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega
  have hget : ∀ (k : ℕ) (f : ℕ → Debt × Debt) (i : ℕ) (hi : i < k),
      ((List.range k).flatMap fun r => [(f r).1, (f r).2])[2 * i]'(by rw [hfl]; omega) = (f i).1 ∧
      ((List.range k).flatMap fun r => [(f r).1, (f r).2])[2 * i + 1]'(by rw [hfl]; omega) =
        (f i).2 := by
    intro k f; induction k with
    | zero => intro _ hi; omega
    | succ k ih =>
      intro i hi
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      by_cases hik : i < k
      · constructor
        · rw [List.getElem_append_left (by rw [hfl]; omega)]; exact (ih i hik).1
        · rw [List.getElem_append_left (by rw [hfl]; omega)]; exact (ih i hik).2
      · have hieq : i = k := by omega
        subst hieq
        constructor
        · rw [List.getElem_append_right (by rw [hfl])]; simp [hfl]
        · rw [List.getElem_append_right (by rw [hfl]; omega)]
          have : 2 * i + 1 - 2 * i = 1 := by omega
          simp [hfl, this]
  set f : ℕ → Debt × Debt := fun r =>
    (⟨r, G.edges.length + (G.edges.getD r (0, 0)).1, 2, 1, 1⟩,
     ⟨r, G.edges.length + (G.edges.getD r (0, 0)).2, 2, 1, 1⟩)
  have hfl0 : ((List.range G.edges.length).flatMap fun r => [(f r).1, (f r).2]).length =
      2 * G.edges.length := hfl G.edges.length f
  constructor
  · simp only [thm7RedCore]
    rw [List.getElem_append_left (by rw [hfl0]; omega)]
    exact (hget G.edges.length f j hj).1
  · simp only [thm7RedCore]
    rw [List.getElem_append_left (by rw [hfl0]; omega)]
    exact (hget G.edges.length f j hj).2

theorem thm7RedCore_getElem_vert (G : SubcubicISInstance) (v : ℕ) (hv : v < G.numNodes) :
    (thm7RedCore G).1.debts[2 * G.edges.length + v]'(by rw [thm7RedCore_debts_length]; omega) =
      ⟨G.edges.length + v, G.edges.length + G.numNodes + v, 1, 2, 2⟩ := by
  have hfl_aux : ∀ (k : ℕ) (f : ℕ → Debt × Debt),
      ((List.range k).flatMap fun r => [(f r).1, (f r).2]).length = 2 * k := by
    intro k f; induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega
  have hfl := hfl_aux G.edges.length fun r =>
    (⟨r, G.edges.length + (G.edges.getD r (0, 0)).1, 2, 1, 1⟩,
     ⟨r, G.edges.length + (G.edges.getD r (0, 0)).2, 2, 1, 1⟩)
  simp only [thm7RedCore]
  rw [List.getElem_append_right (by rw [hfl]; omega)]
  simp only [List.getElem_map, List.getElem_range]
  congr 1 <;> rw [hfl] <;> omega

theorem thm7RedCore_initAsset (G : SubcubicISInstance) (v : ℕ) :
    (thm7RedCore G).1.initAsset v = if v < G.edges.length then 2 else 0 := by
  dsimp only [thm7RedCore, IDMInstance.initAsset_eq]
  by_cases h1 : v < G.edges.length
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega)]
    simp [h1]
  · by_cases h2 : v < G.edges.length + 2 * G.numNodes
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp [h1]
    · rw [List.getD_eq_default _ _ (by simp; omega)]; simp [h1]


end Papers.arxiv_2403_02198
