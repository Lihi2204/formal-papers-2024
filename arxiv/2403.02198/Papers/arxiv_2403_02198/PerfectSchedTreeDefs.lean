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

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.List.GetD

/-!
# Theorem 4 Definitions, Recognizer, and Structural Properties

Definitions and graph/restriction proofs for **Theorem 4** (`thm:perfsched multiditree`,
`tcs_idm.tex:1182-1343`, Figure 9): `PerfectScheduling` in the AoN and PP variants is
NP-complete even when restricted to multiditrees of diameter 6 with all debts equal to €1 and
at most 6 debts between any pair of nodes.
-/

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Theorem 4 Restriction & Polytime Recognizer -/

/-- Exact diameter `D` of the undirected footprint graph `I.footprint`: every pair of vertices is
joined by a walk of length `≤ D`, and some pair has no walk of length `< D`. -/
@[expose] def IDMInstance.HasFootprintDiameter (I : IDMInstance) (D : ℕ) : Prop :=
  (∀ u v : Fin I.numNodes, ∃ p : I.footprint.Walk u v, p.length ≤ D) ∧
  (∃ u v : Fin I.numNodes, ∀ p : I.footprint.Walk u v, D ≤ p.length)

/-- Structural restriction of Theorem 4 (`tcs_idm.tex:1182-1184`):
- `I` is a multiditree (loopless, undirected footprint is a tree),
- `I.footprint` has diameter 6,
- every debt has monetary amount `1`,
- every unordered pair of nodes has at most 6 debts between them. -/
@[expose] def PerfectSchedTreeRestriction (I : IDMInstance) : Prop :=
  I.IsMultiditree ∧ I.HasFootprintDiameter 6 ∧
  (∀ d ∈ I.debts, d.amount = 1) ∧
  (∀ u v : ℕ, I.pairDebtCount u v ≤ 6)

/-- Boolean test for whether `{u, v}` is an undirected footprint edge of `I`. -/
@[expose] def hasFootprintEdgeBool (I : IDMInstance) (u v : ℕ) : Bool :=
  decide (u ≠ v) &&
    I.debts.any fun d =>
      (decide (d.debtor = u) && decide (d.creditor = v)) ||
      (decide (d.debtor = v) && decide (d.creditor = u))

/-- One undirected BFS step on `I.footprint` starting from reachability vector `vec`. -/
@[expose] def footReachStep (I : IDMInstance) (vec : List Bool) : List Bool :=
  let n := I.initAssets.length
  (List.range n).map fun w =>
    vec.getD w false ||
      I.debts.any fun d =>
        decide (d.debtor ≠ d.creditor) &&
        ((decide (d.debtor = w) && vec.getD (min d.creditor n) false) ||
         (decide (d.creditor = w) && vec.getD (min d.debtor n) false))

/-- Initial reachability vector containing only vertex `u`. -/
@[expose] def footReachInit (n u : ℕ) : List Bool :=
  (List.range n).map fun w => decide (w = u)

/-- Undirected reachability vector from `u` in at most `k` steps. -/
@[expose] def footReachK (I : IDMInstance) (u : ℕ) : ℕ → List Bool
  | 0 => footReachInit I.initAssets.length u
  | k + 1 => footReachStep I (footReachK I u k)

/-- Count of unordered footprint edges `{(u, v) | u < v < n ∧ hasFootprintEdgeBool I u v}`. -/
@[expose] def footprintEdgeCount (I : IDMInstance) : ℕ :=
  let n := I.initAssets.length
  ((List.range n).flatMap fun u =>
    (List.range n).filter fun v =>
      decide (u < v) && hasFootprintEdgeBool I u v).length

/-- Polynomial-time Boolean recognizer for `PerfectSchedTreeRestriction`. -/
@[expose] def perfectSchedTreeRestrictionBool (I : IDMInstance) : Bool :=
  let n := I.initAssets.length
  decide (1 ≤ I.numNodes) &&
  I.debts.all (fun d => decide (d.debtor ≠ d.creditor) && decide (d.amount = 1)) &&
  ((List.range n).all fun u => (footReachK I u 6).all id) &&
  ((List.range n).any fun u => (footReachK I u 5).any fun b => !b) &&
  decide (footprintEdgeCount I + 1 = I.numNodes) &&
  ((List.range n).all fun u =>
    (List.range n).all fun v => decide (I.pairDebtCount u v ≤ 6))

private lemma hasFootprintEdgeBool_eq_true_iff {I : IDMInstance} {u v : Fin I.numNodes} :
    hasFootprintEdgeBool I u.1 v.1 = true ↔ I.footprint.Adj u v := by
  simp only [hasFootprintEdgeBool, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.or_eq_true, IDMInstance.footprint_adj_eq, ne_eq, Fin.ext_iff]

private lemma footReachK_length {I : IDMInstance} (hI : I.IsWellFormed) (u k : ℕ) :
    (footReachK I u k).length = I.numNodes := by
  cases k <;> simp [footReachK, footReachInit, footReachStep, hI.1]

private lemma footReachK_getD_iff {I : IDMInstance} (hI : I.IsWellFormed)
    (u : Fin I.numNodes) : ∀ (k : ℕ) (w : Fin I.numNodes),
    (footReachK I u.1 k).getD w.1 false = true ↔
      ∃ p : I.footprint.Walk u w, p.length ≤ k
  | 0, w => by
    simp only [footReachK, footReachInit, hI.1]
    rw [List.getD_eq_getElem _ _ (by simp [w.2]), List.getElem_map, List.getElem_range]
    simp only [decide_eq_true_eq]
    constructor
    · intro h; have heq : w = u := Fin.ext h; subst heq; exact ⟨.nil, le_rfl⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp
  | k + 1, w => by
    simp only [footReachK, footReachStep, hI.1]
    rw [List.getD_eq_getElem _ _ (by simp [w.2]), List.getElem_map, List.getElem_range]
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rw [footReachK_getD_iff hI u k w]
    constructor
    · rintro (⟨p, hp⟩ | ⟨d, hd, hne, ⟨heq, hget⟩ | ⟨heq, hget⟩⟩)
      · exact ⟨p, Nat.le_succ_of_le hp⟩
      · have hcr : d.creditor < I.numNodes := (hI.2 d hd).2.1
        rw [Nat.min_eq_left (Nat.le_of_lt hcr)] at hget
        obtain ⟨p, hp⟩ := (footReachK_getD_iff hI u k ⟨d.creditor, hcr⟩).mp hget
        have hadj : I.footprint.Adj ⟨d.creditor, hcr⟩ w :=
          ⟨fun he => hne (by have := congrArg Fin.val he; dsimp only at this; omega),
            d, hd, Or.inr ⟨heq, rfl⟩⟩
        exact ⟨p.concat hadj, by simp; omega⟩
      · have hdb : d.debtor < I.numNodes := (hI.2 d hd).1
        rw [Nat.min_eq_left (Nat.le_of_lt hdb)] at hget
        obtain ⟨p, hp⟩ := (footReachK_getD_iff hI u k ⟨d.debtor, hdb⟩).mp hget
        have hadj : I.footprint.Adj ⟨d.debtor, hdb⟩ w :=
          ⟨fun he => hne (by have := congrArg Fin.val he; dsimp only at this; omega),
            d, hd, Or.inl ⟨rfl, heq⟩⟩
        exact ⟨p.concat hadj, by simp; omega⟩
    · rintro ⟨p, hp⟩
      by_cases hle : p.length ≤ k
      · exact Or.inl ⟨p, hle⟩
      · cases hr : p.reverse with
        | nil =>
          have h0 : p.length = 0 := by
            have := congrArg SimpleGraph.Walk.length hr
            simpa using this
          omega
        | @cons _ z _ hadj q =>
          right
          have hqlen : q.length ≤ k := by
            have := congrArg SimpleGraph.Walk.length hr
            simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
            omega
          have hreach_z : ∃ p' : I.footprint.Walk u z, p'.length ≤ k :=
            ⟨q.reverse, by simpa using hqlen⟩
          have hget_z : (footReachK I u.1 k).getD z.1 false = true :=
            (footReachK_getD_iff hI u k z).mpr hreach_z
          rcases hadj with ⟨hne, d, hd, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · have hdb : d.debtor < I.numNodes := (hI.2 d hd).1
            have hcr : d.creditor < I.numNodes := (hI.2 d hd).2.1
            refine ⟨d, hd, fun he => hne (Fin.ext (by omega)), Or.inl ⟨h1, ?_⟩⟩
            rw [Nat.min_eq_left (Nat.le_of_lt hcr)]
            simpa [h2] using hget_z
          · have hdb : d.debtor < I.numNodes := (hI.2 d hd).1
            refine ⟨d, hd, fun he => hne (Fin.ext (by omega)), Or.inr ⟨h2, ?_⟩⟩
            rw [Nat.min_eq_left (Nat.le_of_lt hdb)]
            simpa [h1] using hget_z

private lemma footprintEdgeCount_eq_card_edgeSet {I : IDMInstance} (hI : I.IsWellFormed) :
    footprintEdgeCount I = Nat.card I.footprint.edgeSet := by
  classical
  let S : Finset (Fin I.numNodes × Fin I.numNodes) :=
    Finset.univ.filter fun p => p.1.1 < p.2.1 ∧ I.footprint.Adj p.1 p.2
  have hcount_S : footprintEdgeCount I = S.card := by
    unfold footprintEdgeCount
    rw [hI.1, List.length_flatMap]
    have hsum_r : ∀ (n : ℕ) (g : ℕ → ℕ),
        ((List.range n).map g).sum = ∑ u : Fin n, g u.1 := by
      intro n g
      have h1 : ((List.range n).map g).sum = ∑ u ∈ Finset.range n, g u := by
        induction n with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, ih, Finset.sum_range_succ]
      rw [h1, Fin.sum_univ_eq_sum_range]
    rw [hsum_r]
    have hcard_S : S.card = ∑ u : Fin I.numNodes,
        (Finset.univ.filter fun v : Fin I.numNodes => u.1 < v.1 ∧ I.footprint.Adj u v).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hcard_S]
    apply Finset.sum_congr rfl; intro u _
    have hlen : ∀ (n : ℕ) (p : ℕ → Bool),
        ((List.range n).filter p).length =
          (Finset.univ.filter fun v : Fin n => p v.1 = true).card := by
      intro n p
      have h1 : ((List.range n).filter p).length =
          ((Finset.range n).filter fun v => p v = true).card := by
        induction n with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.filter_append, List.length_append, Finset.range_add_one,
            Finset.filter_insert]
          by_cases hm : p m = true
          · simp [hm, ih, Finset.card_insert_of_notMem]
          · simp [hm, ih]
      rw [h1]
      apply Finset.card_bij (fun x hx => ⟨x, Finset.mem_range.mp (Finset.mem_filter.mp hx).1⟩)
      · intro x hx; simp [(Finset.mem_filter.mp hx).2]
      · intro a _ b _ h; exact congrArg Fin.val h
      · intro v hv; exact ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr v.2,
          (Finset.mem_filter.mp hv).2⟩, rfl⟩
    rw [hlen]
    congr 1; ext v
    simp [hasFootprintEdgeBool_eq_true_iff]
  rw [hcount_S, Nat.card_eq_fintype_card, ← Set.toFinset_card]
  apply Finset.card_bij (fun p _ => s(p.1, p.2))
  · intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [hp.2]
  · intro p1 hp1 p2 hp2 heq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso; have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega
  · intro e he
    simp only [Set.mem_toFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hne : u ≠ v := I.footprint.ne_of_adj he
      by_cases hlt : u.1 < v.1
      · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, he⟩, rfl⟩
      · have hgt : v.1 < u.1 := by
          have : u.1 ≠ v.1 := fun h => hne (Fin.ext h); omega
        exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, he.symm⟩, Sym2.eq_swap⟩

/-- Soundness & completeness of `perfectSchedTreeRestrictionBool` on well-formed instances. -/
theorem perfectSchedTreeRestrictionBool_eq_true_iff {I : IDMInstance} (hI : I.IsWellFormed) :
    perfectSchedTreeRestrictionBool I = true ↔ PerfectSchedTreeRestriction I := by
  unfold perfectSchedTreeRestrictionBool PerfectSchedTreeRestriction
    IDMInstance.IsMultiditree IDMInstance.IsLoopless IDMInstance.HasFootprintDiameter
  rw [hI.1]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range, Bool.not_eq_true', id_eq]
  have hall6 : (∀ u < I.numNodes, ∀ b ∈ footReachK I u 6, b = true) ↔
      (∀ u v : Fin I.numNodes, ∃ p : I.footprint.Walk u v, p.length ≤ 6) := by
    constructor
    · intro h u v
      rw [← footReachK_getD_iff hI u 6 v]
      have hlen := footReachK_length hI u.1 6
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact h u.1 u.2 _ (List.getElem_mem (by omega))
    · intro h u hu b hb
      obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hb
      have hlen := footReachK_length hI u 6
      have hv' : v < I.numNodes := by omega
      rw [← List.getD_eq_getElem _ false hv]
      exact (footReachK_getD_iff hI ⟨u, hu⟩ 6 ⟨v, hv'⟩).mpr (h ⟨u, hu⟩ ⟨v, hv'⟩)
  have hex5 : (∃ u < I.numNodes, ∃ b ∈ footReachK I u 5, b = false) ↔
      (∃ u v : Fin I.numNodes, ∀ p : I.footprint.Walk u v, 6 ≤ p.length) := by
    constructor
    · rintro ⟨u, hu, b, hb, rfl⟩
      obtain ⟨v, hv, hget⟩ := List.getElem_of_mem hb
      have hlen := footReachK_length hI u 5
      have hv' : v < I.numNodes := by omega
      refine ⟨⟨u, hu⟩, ⟨v, hv'⟩, fun p => ?_⟩
      by_contra hlt
      have h5 : p.length ≤ 5 := by omega
      have ht := (footReachK_getD_iff hI ⟨u, hu⟩ 5 ⟨v, hv'⟩).mpr ⟨p, h5⟩
      rw [List.getD_eq_getElem _ _ hv, hget] at ht
      exact Bool.false_ne_true ht
    · rintro ⟨u, v, hge⟩
      have hlen := footReachK_length hI u.1 5
      refine ⟨u.1, u.2, (footReachK I u.1 5)[v.1]'(by omega), List.getElem_mem (by omega), ?_⟩
      cases hval : (footReachK I u.1 5)[v.1]'(by omega)
      · rfl
      · exfalso
        have hget : (footReachK I u.1 5).getD v.1 false = true := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact hval
        obtain ⟨p, hp⟩ := (footReachK_getD_iff hI u 5 v).mp hget
        have := hge p; omega
  have hpair_all : (∀ u < I.numNodes, ∀ v < I.numNodes, I.pairDebtCount u v ≤ 6) ↔
      (∀ u v : ℕ, I.pairDebtCount u v ≤ 6) := by
    constructor
    · intro h u v
      by_cases hu : u < I.numNodes
      · by_cases hv : v < I.numNodes
        · exact h u hu v hv
        · have h0 : I.pairDebtCount u v = 0 := by
            dsimp only [IDMInstance.pairDebtCount_eq]
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro d hd; simp only [decide_eq_true_eq]
            have := hI.2 d hd; omega
          omega
      · have h0 : I.pairDebtCount u v = 0 := by
          dsimp only [IDMInstance.pairDebtCount_eq]
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro d hd; simp only [decide_eq_true_eq]
          have := hI.2 d hd; omega
        omega
    · intro h u _ v _; exact h u v
  rw [hall6, hex5, hpair_all, footprintEdgeCount_eq_card_edgeSet hI]
  constructor
  · rintro ⟨⟨⟨⟨⟨hn1, hdebts⟩, hdiam_le⟩, hdiam_ge⟩, hcard⟩, hpair⟩
    have hconn : I.footprint.Connected :=
      { preconnected := fun u v => by rcases hdiam_le u v with ⟨p, _⟩; exact ⟨p⟩
        nonempty := ⟨⟨0, hn1⟩⟩ }
    have htree : I.footprint.IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_fin]
      exact ⟨hconn, hcard⟩
    exact ⟨⟨fun d hd => (hdebts d hd).1, htree⟩, ⟨hdiam_le, hdiam_ge⟩,
      fun d hd => (hdebts d hd).2, hpair⟩
  · rintro ⟨⟨hloop, htree⟩, ⟨hdiam_le, hdiam_ge⟩, hunit, hpair⟩
    have hn1 : 1 ≤ I.numNodes := by
      rcases hdiam_ge with ⟨u, _, _⟩; have := u.2; omega
    have hcard : Nat.card I.footprint.edgeSet + 1 = I.numNodes := by
      have h := (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
      rwa [Nat.card_fin] at h
    exact ⟨⟨⟨⟨⟨hn1, fun d hd => ⟨hloop d hd, hunit d hd⟩⟩, hdiam_le⟩, hdiam_ge⟩, hcard⟩, hpair⟩

/-! ### Polytime Computability of `perfectSchedTreeRestrictionBool` -/

private lemma computableInPolyTime_range_initAssets :
    ComputableInPolyTime (fun I : IDMInstance => List.range I.initAssets.length)
      encIDM (encList encUnary) := by
  have hnU : ComputableInPolyTime (fun I : IDMInstance => I.initAssets.length) encIDM encUnary :=
    (ComputableInPolyTime.length_list encNat).comp (encIDM_initAssets_polyTime (by fun_prop))
  exact (show ComputableInPolyTime List.range encUnary (encList encUnary) by fun_prop).comp hnU

private lemma computableInPolyTime_hasFootprintEdgeBool :
    ComputableInPolyTime (fun p : IDMInstance × ℕ × ℕ => hasFootprintEdgeBool p.1 p.2.1 p.2.2)
      (encPair encIDM (encPair encNat encNat)) encBool := by
  unfold hasFootprintEdgeBool
  let encIn := encPair encIDM (encPair encNat encNat)
  have hdebts : ComputableInPolyTime (fun p : IDMInstance × ℕ × ℕ => p.1.debts)
      encIn (encList encDebt) := encIDM_debts_polyTime (fst _ _)
  have hu : ComputableInPolyTime (fun p : IDMInstance × ℕ × ℕ => p.2.1) encIn encNat :=
    (fst encNat encNat).comp (snd _ _)
  have hv : ComputableInPolyTime (fun p : IDMInstance × ℕ × ℕ => p.2.2) encIn encNat :=
    (snd encNat encNat).comp (snd _ _)
  have hne : ComputableInPolyTime (fun p : IDMInstance × ℕ × ℕ => decide (p.2.1 ≠ p.2.2))
      encIn encBool := by
    have heq : ComputableInPolyTime (fun p : IDMInstance × ℕ × ℕ => decide (p.2.1 = p.2.2))
        encIn encBool :=
      (show ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 = s.2))
        (encPair encNat encNat) encBool by fun_prop).comp (hu.prod hv)
    have hnot := (show ComputableInPolyTime (fun b : Bool => !b) encBool encBool by fun_prop).comp
      heq
    change ComputableInPolyTime (fun p : IDMInstance × ℕ × ℕ => !decide (p.2.1 = p.2.2)) _ _ at hnot
    rwa [show (fun p : IDMInstance × ℕ × ℕ => !decide (p.2.1 = p.2.2)) =
        (fun p => decide (p.2.1 ≠ p.2.2)) from funext fun p => by simp] at hnot
  have hany : ComputableInPolyTime
      (fun p : IDMInstance × ℕ × ℕ =>
        p.1.debts.any fun d =>
          (decide (d.debtor = p.2.1) && decide (d.creditor = p.2.2)) ||
          (decide (d.debtor = p.2.2) && decide (d.creditor = p.2.1)))
      encIn encBool := by
    refine ComputableInPolyTime.anyWithInput hdebts ?_
    let encD := encPair encIn encDebt
    have hdb := encDebt_debtor_polyTime (snd encIn encDebt)
    have hcr := encDebt_creditor_polyTime (snd encIn encDebt)
    have hu' := hu.comp (fst encIn encDebt)
    have hv' := hv.comp (fst encIn encDebt)
    have heqB : ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 = s.2))
        (encPair encNat encNat) encBool := by fun_prop
    have hand : ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
        (encPair encBool encBool) encBool := by fun_prop
    have hor : ComputableInPolyTime (fun s : Bool × Bool => s.1 || s.2)
        (encPair encBool encBool) encBool := by fun_prop
    exact hor.comp
      ((hand.comp ((heqB.comp (hdb.prod hu')).prod (heqB.comp (hcr.prod hv')))).prod
       (hand.comp ((heqB.comp (hdb.prod hv')).prod (heqB.comp (hcr.prod hu')))))
  exact (show ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
    (encPair encBool encBool) encBool by fun_prop).comp (hne.prod hany)

private lemma computableInPolyTime_footReachStep :
    ComputableInPolyTime (fun p : IDMInstance × List Bool => footReachStep p.1 p.2)
      (encPair encIDM (encList encBool)) (encList encBool) := by
  unfold footReachStep
  let encIn := encPair encIDM (encList encBool)
  have hI : ComputableInPolyTime (fun p : IDMInstance × List Bool => p.1) encIn encIDM :=
    fst encIDM (encList encBool)
  have hA : ComputableInPolyTime (fun p : IDMInstance × List Bool => p.2) encIn (encList encBool) :=
    snd encIDM (encList encBool)
  have hnU : ComputableInPolyTime (fun p : IDMInstance × List Bool => p.1.initAssets.length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list encNat).comp (encIDM_initAssets_polyTime hI)
  have hr : ComputableInPolyTime
      (fun p : IDMInstance × List Bool => List.range p.1.initAssets.length)
      encIn (encList encUnary) :=
    computableInPolyTime_range_initAssets.comp hI
  refine ComputableInPolyTime.mapWithInput hr ?_
  let encU := encPair encIn encUnary
  have hget : ComputableInPolyTime
      (fun q : (IDMInstance × List Bool) × ℕ => q.1.2.getD q.2 false) encU encBool :=
    ((hA.comp (fst _ _)).prod (snd _ _)).trans (ComputableInPolyTime.listGetD false)
  have hdebts : ComputableInPolyTime (fun q : (IDMInstance × List Bool) × ℕ => q.1.1.debts)
      encU (encList encDebt) := encIDM_debts_polyTime (hI.comp (fst _ _))
  have hany : ComputableInPolyTime
      (fun q : (IDMInstance × List Bool) × ℕ =>
        q.1.1.debts.any fun d =>
          decide (d.debtor ≠ d.creditor) &&
          ((decide (d.debtor = q.2) && q.1.2.getD (min d.creditor q.1.1.initAssets.length) false) ||
           (decide (d.creditor = q.2) &&
              q.1.2.getD (min d.debtor q.1.1.initAssets.length) false)))
      encU encBool := by
    refine ComputableInPolyTime.anyWithInput hdebts ?_
    let encD := encPair encU encDebt
    have hdb := encDebt_debtor_polyTime (snd encU encDebt)
    have hcr := encDebt_creditor_polyTime (snd encU encDebt)
    have hwB : ComputableInPolyTime (fun r : ((IDMInstance × List Bool) × ℕ) × Debt => r.1.2)
        encD encNat := unary_to_binary.comp ((snd encIn encUnary).comp (fst encU encDebt))
    have hnU' : ComputableInPolyTime
        (fun r : ((IDMInstance × List Bool) × ℕ) × Debt => r.1.1.1.initAssets.length)
        encD encUnary := hnU.comp ((fst encIn encUnary).comp (fst encU encDebt))
    have hnB' : ComputableInPolyTime
        (fun r : ((IDMInstance × List Bool) × ℕ) × Debt => r.1.1.1.initAssets.length)
        encD encNat := unary_to_binary.comp hnU'
    have hact : ComputableInPolyTime
        (fun r : ((IDMInstance × List Bool) × ℕ) × Debt => r.1.1.2)
        encD (encList encBool) := hA.comp ((fst encIn encUnary).comp (fst encU encDebt))
    have hmkMin : ∀ (f : ((IDMInstance × List Bool) × ℕ) × Debt → ℕ),
        ComputableInPolyTime f encD encNat →
        ComputableInPolyTime (fun r => min (f r) r.1.1.1.initAssets.length) encD encUnary := by
      intro f hf
      have hle : ComputableInPolyTime
          (fun r => decide (f r ≤ r.1.1.1.initAssets.length)) encD encBool :=
        (show ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 ≤ s.2))
          (encPair encNat encNat) encBool by fun_prop).comp (hf.prod hnB')
      have hminB : ComputableInPolyTime
          (fun r => min (f r) r.1.1.1.initAssets.length) encD encNat := by
        have hite := ComputableInPolyTime.ite hle hf hnB'
        rwa [show (fun r => if decide (f r ≤ r.1.1.1.initAssets.length) = true then f r
              else r.1.1.1.initAssets.length) =
            (fun r => min (f r) r.1.1.1.initAssets.length) from
          funext fun r => by simp [Nat.min_def]] at hite
      exact binary_to_unary_bounded hminB hnU' (fun _ => Nat.min_le_right _ _)
    have hg1 : ComputableInPolyTime
        (fun r : ((IDMInstance × List Bool) × ℕ) × Debt =>
          r.1.1.2.getD (min r.2.creditor r.1.1.1.initAssets.length) false) encD encBool :=
      (hact.prod (hmkMin _ hcr)).trans (ComputableInPolyTime.listGetD false)
    have hg2 : ComputableInPolyTime
        (fun r : ((IDMInstance × List Bool) × ℕ) × Debt =>
          r.1.1.2.getD (min r.2.debtor r.1.1.1.initAssets.length) false) encD encBool :=
      (hact.prod (hmkMin _ hdb)).trans (ComputableInPolyTime.listGetD false)
    have heqB : ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 = s.2))
        (encPair encNat encNat) encBool := by fun_prop
    have hne : ComputableInPolyTime
        (fun r : ((IDMInstance × List Bool) × ℕ) × Debt => decide (r.2.debtor ≠ r.2.creditor))
        encD encBool := by
      have hnot := (show ComputableInPolyTime (fun b : Bool => !b) encBool encBool by fun_prop).comp
        (heqB.comp (hdb.prod hcr))
      change ComputableInPolyTime
        (fun r : ((IDMInstance × List Bool) × ℕ) × Debt => !decide (r.2.debtor = r.2.creditor))
        _ _ at hnot
      rwa [show (fun r : ((IDMInstance × List Bool) × ℕ) × Debt =>
            !decide (r.2.debtor = r.2.creditor)) =
          (fun r => decide (r.2.debtor ≠ r.2.creditor)) from funext fun r => by simp] at hnot
    have hand : ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
        (encPair encBool encBool) encBool := by fun_prop
    have hor : ComputableInPolyTime (fun s : Bool × Bool => s.1 || s.2)
        (encPair encBool encBool) encBool := by fun_prop
    exact hand.comp (hne.prod (hor.comp
      ((hand.comp ((heqB.comp (hdb.prod hwB)).prod hg1)).prod
       (hand.comp ((heqB.comp (hcr.prod hwB)).prod hg2)))))
  exact (show ComputableInPolyTime (fun s : Bool × Bool => s.1 || s.2)
    (encPair encBool encBool) encBool by fun_prop).comp (hget.prod hany)

private lemma computableInPolyTime_footReachK (k : ℕ) :
    ComputableInPolyTime (fun p : IDMInstance × ℕ => footReachK p.1 p.2 k)
      (encPair encIDM encUnary) (encList encBool) := by
  induction k with
  | zero =>
    unfold footReachK footReachInit
    have hr : ComputableInPolyTime (fun p : IDMInstance × ℕ => List.range p.1.initAssets.length)
        (encPair encIDM encUnary) (encList encUnary) :=
      computableInPolyTime_range_initAssets.comp (fst encIDM encUnary)
    refine ComputableInPolyTime.mapWithInput hr ?_
    have hwB : ComputableInPolyTime (fun q : (IDMInstance × ℕ) × ℕ => q.2)
        (encPair (encPair encIDM encUnary) encUnary) encNat := unary_to_binary.comp (snd _ _)
    have huB : ComputableInPolyTime (fun q : (IDMInstance × ℕ) × ℕ => q.1.2)
        (encPair (encPair encIDM encUnary) encUnary) encNat :=
      unary_to_binary.comp ((snd encIDM encUnary).comp (fst _ _))
    exact (show ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 = s.2))
      (encPair encNat encNat) encBool by fun_prop).comp (hwB.prod huB)
  | succ k ih =>
    unfold footReachK
    exact computableInPolyTime_footReachStep.comp ((fst encIDM encUnary).prod ih)

private lemma computableInPolyTime_pairDebtCount :
    ComputableInPolyTime (fun p : IDMInstance × ℕ × ℕ => p.1.pairDebtCount p.2.1 p.2.2)
      (encPair encIDM (encPair encNat encNat)) encNat := by
  let encIn := encPair encIDM (encPair encNat encNat)
  have heq : (fun p : IDMInstance × ℕ × ℕ => p.1.pairDebtCount p.2.1 p.2.2) =
      fun p => (p.1.debts.filter fun d =>
        (decide (d.debtor = p.2.1) && decide (d.creditor = p.2.2)) ||
        (decide (d.debtor = p.2.2) && decide (d.creditor = p.2.1))).length := by
    funext ⟨I, u, v⟩; dsimp only [IDMInstance.pairDebtCount_eq]; congr 1
  rw [heq]
  have hdebts : ComputableInPolyTime (fun p : IDMInstance × ℕ × ℕ => p.1.debts)
      encIn (encList encDebt) := encIDM_debts_polyTime (fst _ _)
  have hu : ComputableInPolyTime (fun p : IDMInstance × ℕ × ℕ => p.2.1) encIn encNat :=
    (fst encNat encNat).comp (snd _ _)
  have hv : ComputableInPolyTime (fun p : IDMInstance × ℕ × ℕ => p.2.2) encIn encNat :=
    (snd encNat encNat).comp (snd _ _)
  have hfilt : ComputableInPolyTime
      (fun p : IDMInstance × ℕ × ℕ => p.1.debts.filter fun d =>
        (decide (d.debtor = p.2.1) && decide (d.creditor = p.2.2)) ||
        (decide (d.debtor = p.2.2) && decide (d.creditor = p.2.1)))
      encIn (encList encDebt) := by
    refine ComputableInPolyTime.filterWithInput hdebts ?_
    have hdb := encDebt_debtor_polyTime (snd encIn encDebt)
    have hcr := encDebt_creditor_polyTime (snd encIn encDebt)
    have hu' := hu.comp (fst encIn encDebt)
    have hv' := hv.comp (fst encIn encDebt)
    have heqB : ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 = s.2))
        (encPair encNat encNat) encBool := by fun_prop
    have hand : ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
        (encPair encBool encBool) encBool := by fun_prop
    have hor : ComputableInPolyTime (fun s : Bool × Bool => s.1 || s.2)
        (encPair encBool encBool) encBool := by fun_prop
    exact hor.comp
      ((hand.comp ((heqB.comp (hdb.prod hu')).prod (heqB.comp (hcr.prod hv')))).prod
       (hand.comp ((heqB.comp (hdb.prod hv')).prod (heqB.comp (hcr.prod hu')))))
  exact unary_to_binary.comp ((ComputableInPolyTime.length_list encDebt).comp hfilt)

/-- `perfectSchedTreeRestrictionBool` is computable in polynomial time. -/
theorem computableInPolyTime_perfectSchedTreeRestrictionBool :
    ComputableInPolyTime perfectSchedTreeRestrictionBool encIDM encBool := by
  unfold perfectSchedTreeRestrictionBool
  have hnum : ComputableInPolyTime (fun I : IDMInstance => I.numNodes) encIDM encNat :=
    encIDM_numNodes_polyTime (by fun_prop)
  have hdebts : ComputableInPolyTime (fun I : IDMInstance => I.debts) encIDM (encList encDebt) :=
    encIDM_debts_polyTime (by fun_prop)
  have hr := computableInPolyTime_range_initAssets
  have hand : ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
      (encPair encBool encBool) encBool := by fun_prop
  have hleB : ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 ≤ s.2))
      (encPair encNat encNat) encBool := by fun_prop
  have heqB : ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 = s.2))
      (encPair encNat encNat) encBool := by fun_prop
  have h1 : ComputableInPolyTime (fun I : IDMInstance => decide (1 ≤ I.numNodes)) encIDM encBool :=
    hleB.comp ((const 1).prod hnum)
  have h2 : ComputableInPolyTime
      (fun I : IDMInstance => I.debts.all fun d => decide (d.debtor ≠ d.creditor) &&
        decide (d.amount = 1)) encIDM encBool := by
    refine ComputableInPolyTime.allWithInput hdebts ?_
    have hdb := encDebt_debtor_polyTime (snd encIDM encDebt)
    have hcr := encDebt_creditor_polyTime (snd encIDM encDebt)
    have hamt := encDebt_amount_polyTime (snd encIDM encDebt)
    have hne : ComputableInPolyTime
        (fun p : IDMInstance × Debt => decide (p.2.debtor ≠ p.2.creditor))
        (encPair encIDM encDebt) encBool := by
      have hnot := (show ComputableInPolyTime (fun b : Bool => !b) encBool encBool by fun_prop).comp
        (heqB.comp (hdb.prod hcr))
      change ComputableInPolyTime
        (fun p : IDMInstance × Debt => !decide (p.2.debtor = p.2.creditor)) _ _ at hnot
      rwa [show (fun p : IDMInstance × Debt => !decide (p.2.debtor = p.2.creditor)) =
          (fun p => decide (p.2.debtor ≠ p.2.creditor)) from funext fun p => by simp] at hnot
    exact hand.comp (hne.prod (heqB.comp (hamt.prod (const 1))))
  have h3 : ComputableInPolyTime
      (fun I : IDMInstance => (List.range I.initAssets.length).all fun u =>
        (footReachK I u 6).all id) encIDM encBool := by
    refine ComputableInPolyTime.allWithInput hr ?_
    exact ComputableInPolyTime.allWithInput (computableInPolyTime_footReachK 6) (snd _ _)
  have h4 : ComputableInPolyTime
      (fun I : IDMInstance => (List.range I.initAssets.length).any fun u =>
        (footReachK I u 5).any fun b => !b) encIDM encBool := by
    refine ComputableInPolyTime.anyWithInput hr ?_
    refine ComputableInPolyTime.anyWithInput (computableInPolyTime_footReachK 5) ?_
    exact (show ComputableInPolyTime (fun b : Bool => !b) encBool encBool by fun_prop).comp
      (snd _ _)
  have hcnt : ComputableInPolyTime footprintEdgeCount encIDM encNat := by
    unfold footprintEdgeCount
    have hflat : ComputableInPolyTime
        (fun I : IDMInstance => (List.range I.initAssets.length).flatMap fun u =>
          (List.range I.initAssets.length).filter fun v =>
            decide (u < v) && hasFootprintEdgeBool I u v)
        encIDM (encList encUnary) := by
      refine ComputableInPolyTime.flatMapWithInput hr ?_
      have hr' : ComputableInPolyTime
          (fun p : IDMInstance × ℕ => List.range p.1.initAssets.length)
          (encPair encIDM encUnary) (encList encUnary) := hr.comp (fst encIDM encUnary)
      refine ComputableInPolyTime.filterWithInput hr' ?_
      let encQ := encPair (encPair encIDM encUnary) encUnary
      have hI' : ComputableInPolyTime (fun q : (IDMInstance × ℕ) × ℕ => q.1.1) encQ encIDM :=
        (fst encIDM encUnary).comp (fst _ _)
      have huB : ComputableInPolyTime (fun q : (IDMInstance × ℕ) × ℕ => q.1.2) encQ encNat :=
        unary_to_binary.comp ((snd encIDM encUnary).comp (fst _ _))
      have hvB : ComputableInPolyTime (fun q : (IDMInstance × ℕ) × ℕ => q.2) encQ encNat :=
        unary_to_binary.comp (snd _ _)
      have hlt : ComputableInPolyTime (fun q : (IDMInstance × ℕ) × ℕ => decide (q.1.2 < q.2))
          encQ encBool :=
        (show ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 < s.2))
          (encPair encNat encNat) encBool by fun_prop).comp (huB.prod hvB)
      have hedge : ComputableInPolyTime
          (fun q : (IDMInstance × ℕ) × ℕ => hasFootprintEdgeBool q.1.1 q.1.2 q.2)
          encQ encBool :=
        computableInPolyTime_hasFootprintEdgeBool.comp (hI'.prod (huB.prod hvB))
      exact hand.comp (hlt.prod hedge)
    exact unary_to_binary.comp ((ComputableInPolyTime.length_list encUnary).comp hflat)
  have h5 : ComputableInPolyTime
      (fun I : IDMInstance => decide (footprintEdgeCount I + 1 = I.numNodes)) encIDM encBool := by
    have hadd : ComputableInPolyTime (fun I : IDMInstance => footprintEdgeCount I + 1)
        encIDM encNat := by fun_prop
    exact heqB.comp (hadd.prod hnum)
  have h6 : ComputableInPolyTime
      (fun I : IDMInstance => (List.range I.initAssets.length).all fun u =>
        (List.range I.initAssets.length).all fun v => decide (I.pairDebtCount u v ≤ 6))
      encIDM encBool := by
    refine ComputableInPolyTime.allWithInput hr ?_
    have hr' : ComputableInPolyTime
        (fun p : IDMInstance × ℕ => List.range p.1.initAssets.length)
        (encPair encIDM encUnary) (encList encUnary) := hr.comp (fst encIDM encUnary)
    refine ComputableInPolyTime.allWithInput hr' ?_
    let encQ := encPair (encPair encIDM encUnary) encUnary
    have hI' : ComputableInPolyTime (fun q : (IDMInstance × ℕ) × ℕ => q.1.1) encQ encIDM :=
      (fst encIDM encUnary).comp (fst _ _)
    have huB : ComputableInPolyTime (fun q : (IDMInstance × ℕ) × ℕ => q.1.2) encQ encNat :=
      unary_to_binary.comp ((snd encIDM encUnary).comp (fst _ _))
    have hvB : ComputableInPolyTime (fun q : (IDMInstance × ℕ) × ℕ => q.2) encQ encNat :=
      unary_to_binary.comp (snd _ _)
    have hp : ComputableInPolyTime
        (fun q : (IDMInstance × ℕ) × ℕ => q.1.1.pairDebtCount q.1.2 q.2) encQ encNat :=
      computableInPolyTime_pairDebtCount.comp (hI'.prod (huB.prod hvB))
    exact hleB.comp (hp.prod (const 6))
  exact hand.comp ((hand.comp ((hand.comp ((hand.comp ((hand.comp (h1.prod h2)).prod h3)).prod
    h4)).prod h5)).prod h6)

/-! ### Theorem 4 Reduction Core (`thm4RedCore`) -/

/-- Number of occurrences of literal `l` in clauses strictly before index `j`. -/
@[expose] def occBefore (Φ : CNF3Reg) (j : ℕ) (l : Literal ℕ) : ℕ :=
  ((Φ.clauses.take j).flatten.filter fun l' => l' == l).length

/-- Exact active timestamp of literal `l` in clause `j` (Figure 9 legend):
- `l = (i, true)`: `10 * i + 1` (1st occ) or `10 * i + 3` (2nd occ);
- `l = (i, false)`: `10 * i + 6` (1st occ) or `10 * i + 8` (2nd occ). -/
@[expose] def thm4LitTime (Φ : CNF3Reg) (j : ℕ) (l : Literal ℕ) : ℕ :=
  10 * l.1 + (if l.2 then 1 else 6) + 2 * occBefore Φ j l

/-- Debts of variable gadget `i` (8 unit debts connecting `u_i = 1+3i`, `y_i = 2+3i`,
`w_i = 3+3i`, and root `0`). -/
@[expose] def thm4VarDebts (i : ℕ) : List Debt :=
  let u := 1 + 3 * i
  let y := 1 + 3 * i + 1
  let w := 1 + 3 * i + 2
  [ ⟨u, y, 1, 10 * i + 1, 10 * i + 1⟩,
    ⟨u, y, 1, 10 * i + 6, 10 * i + 6⟩,
    ⟨y, u, 1, 10 * i + 4, 10 * i + 4⟩,
    ⟨y, u, 1, 10 * i + 9, 10 * i + 9⟩,
    ⟨y, w, 1, 10 * i + 1, 10 * i + 9⟩,
    ⟨w, y, 1, 10 * i + 1, 10 * i + 9⟩,
    ⟨w, 0, 1, 10 * i + 1, 10 * i + 9⟩,
    ⟨0, w, 1, 10 * i + 1, 10 * i + 9⟩ ]

/-- Debts of clause gadget `j` (`b_j = 1+3n+4j`, `a_j = b_j+1`, `e_j = b_j+2`, `d_j = b_j+3`). -/
@[expose] def thm4ClauseDebts (Φ : CNF3Reg) (j : ℕ) : List Debt :=
  let n := Φ.numVars
  let T := 10 * n
  let b := 1 + 3 * n + 4 * j
  let a := b + 1
  let e := b + 2
  let d := b + 3
  let c := Φ.clauses.getD j []
  [⟨0, e, 1, 1, T⟩, ⟨e, 0, 1, 1, T⟩] ++
  List.replicate (c.length - 1) ⟨a, e, 1, 1, T⟩ ++
  List.replicate (c.length - 1) ⟨e, a, 1, 1, T⟩ ++
  c.flatMap fun l =>
    let s := thm4LitTime Φ j l
    [⟨b, a, 1, s, s⟩, ⟨a, b, 1, s + 1, s + 1⟩,
     ⟨e, d, 1, s, s⟩, ⟨d, e, 1, s + 1, s + 1⟩]

/-- Core reduction of Theorem 4 (`tcs_idm.tex:1189-1289`, Figure 9). -/
@[expose] def thm4RedCore (Φ : CNF3Reg) : IDMInstance :=
  let n := Φ.numVars
  let m := Φ.clauses.length
  { numNodes := 1 + 3 * n + 4 * m
    initAssets :=
      [0] ++
      ((List.range n).flatMap fun _ => [1, 0, 0]) ++
      ((List.range m).flatMap fun _ => [1, 0, 0, 0])
    debts :=
      ((List.range n).flatMap thm4VarDebts) ++
      ((List.range m).flatMap (thm4ClauseDebts Φ)) }

theorem occBefore_eq (Φ : CNF3Reg) (j : ℕ) (l : Literal ℕ) :
    occBefore Φ j l = ((Φ.clauses.take j).flatten.filter fun l' => l' == l).length := rfl

theorem thm4LitTime_eq (Φ : CNF3Reg) (j : ℕ) (l : Literal ℕ) :
    thm4LitTime Φ j l = 10 * l.1 + (if l.2 then 1 else 6) + 2 * occBefore Φ j l := rfl

theorem thm4VarDebts_eq (i : ℕ) :
    thm4VarDebts i =
      let u := 1 + 3 * i; let y := 1 + 3 * i + 1; let w := 1 + 3 * i + 2
      [ ⟨u, y, 1, 10 * i + 1, 10 * i + 1⟩, ⟨u, y, 1, 10 * i + 6, 10 * i + 6⟩,
        ⟨y, u, 1, 10 * i + 4, 10 * i + 4⟩, ⟨y, u, 1, 10 * i + 9, 10 * i + 9⟩,
        ⟨y, w, 1, 10 * i + 1, 10 * i + 9⟩, ⟨w, y, 1, 10 * i + 1, 10 * i + 9⟩,
        ⟨w, 0, 1, 10 * i + 1, 10 * i + 9⟩, ⟨0, w, 1, 10 * i + 1, 10 * i + 9⟩ ] := rfl

theorem thm4ClauseDebts_eq (Φ : CNF3Reg) (j : ℕ) :
    thm4ClauseDebts Φ j =
      let n := Φ.numVars; let T := 10 * n; let b := 1 + 3 * n + 4 * j
      let a := b + 1; let e := b + 2; let d := b + 3; let c := Φ.clauses.getD j []
      [⟨0, e, 1, 1, T⟩, ⟨e, 0, 1, 1, T⟩] ++ List.replicate (c.length - 1) ⟨a, e, 1, 1, T⟩ ++
      List.replicate (c.length - 1) ⟨e, a, 1, 1, T⟩ ++
      c.flatMap fun l =>
        let s := thm4LitTime Φ j l
        [⟨b, a, 1, s, s⟩, ⟨a, b, 1, s + 1, s + 1⟩,
         ⟨e, d, 1, s, s⟩, ⟨d, e, 1, s + 1, s + 1⟩] := rfl

theorem thm4RedCore_eq (Φ : CNF3Reg) :
    thm4RedCore Φ =
      let n := Φ.numVars; let m := Φ.clauses.length
      { numNodes := 1 + 3 * n + 4 * m
        initAssets := [0] ++ ((List.range n).flatMap fun _ => [1, 0, 0]) ++
          ((List.range m).flatMap fun _ => [1, 0, 0, 0])
        debts := ((List.range n).flatMap thm4VarDebts) ++
          ((List.range m).flatMap (thm4ClauseDebts Φ)) } := rfl

/-! ### Basic Properties of `occBefore` and `thm4LitTime` -/

lemma occBefore_le_one {Φ : CNF3Reg} (hΦ : Φ.IsValid) {j : ℕ} (hj : j < Φ.clauses.length)
    {l : Literal ℕ} (hl : l ∈ Φ.clauses[j]) : occBefore Φ j l ≤ 1 := by
  have hlt : l.1 < Φ.numVars := (hΦ.2.2.1 _ (List.getElem_mem hj)).2.2 l hl
  have hcnt := hΦ.2.2.2 l.1 hlt
  have hsplit : Φ.clauses = Φ.clauses.take j ++ Φ.clauses[j] :: Φ.clauses.drop (j + 1) := by
    have h1 := (List.take_append_drop j Φ.clauses).symm
    have h2 : Φ.clauses.drop j = Φ.clauses[j] :: Φ.clauses.drop (j + 1) :=
      List.drop_eq_getElem_cons hj
    rw [h2] at h1; exact h1
  have hflat : (Φ.clauses.flatten.filter fun l' => l' == l).length =
      occBefore Φ j l + (Φ.clauses[j].filter fun l' => l' == l).length +
      ((Φ.clauses.drop (j + 1)).flatten.filter fun l' => l' == l).length := by
    conv_lhs => rw [hsplit]
    simp only [occBefore, List.flatten_append, List.flatten_cons, List.filter_append,
      List.length_append, Nat.add_assoc]
  have hpos_j : 1 ≤ (Φ.clauses[j].filter fun l' => l' == l).length := by
    have hmem : l ∈ Φ.clauses[j].filter fun l' => l' == l :=
      List.mem_filter.mpr ⟨hl, beq_self_eq_true l⟩
    exact List.length_pos_of_mem hmem
  have htot_le : (Φ.clauses.flatten.filter fun l' => l' == l).length ≤ 2 := by
    rcases l with ⟨v, pol⟩
    dsimp only at hcnt
    cases pol
    · change CNF3Reg.negCount Φ.clauses v ≤ 2; omega
    · change CNF3Reg.posCount Φ.clauses v ≤ 2; omega
  omega

lemma occBefore_lt_of_lt {Φ : CNF3Reg} {j1 j2 : ℕ} (h12 : j1 < j2) (hj2 : j2 < Φ.clauses.length)
    {l : Literal ℕ} (hl1 : l ∈ Φ.clauses[j1]) : occBefore Φ j1 l < occBefore Φ j2 l := by
  have hsplit : Φ.clauses.take j2 =
      Φ.clauses.take j1 ++ Φ.clauses[j1] :: (Φ.clauses.drop (j1 + 1)).take (j2 - (j1 + 1)) := by
    have h1 : Φ.clauses.take j2 = Φ.clauses.take j1 ++ (Φ.clauses.drop j1).take (j2 - j1) := by
      have := List.take_add (l := Φ.clauses) (i := j1) (j := j2 - j1)
      rw [show j1 + (j2 - j1) = j2 by omega] at this
      exact this
    rw [h1, List.drop_eq_getElem_cons (by omega)]
    have hsub : j2 - j1 = (j2 - (j1 + 1)) + 1 := by omega
    rw [hsub, List.take_succ_cons]
  unfold occBefore
  rw [hsplit, List.flatten_append, List.flatten_cons, List.filter_append, List.filter_append,
    List.length_append, List.length_append]
  have hpos : 1 ≤ (Φ.clauses[j1].filter fun l' => l' == l).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hl1, beq_self_eq_true l⟩)
  omega

lemma thm4LitTime_bounds {Φ : CNF3Reg} (hΦ : Φ.IsValid) {j : ℕ} (hj : j < Φ.clauses.length)
    {l : Literal ℕ} (hl : l ∈ Φ.clauses[j]) :
    1 ≤ thm4LitTime Φ j l ∧ thm4LitTime Φ j l + 1 < 10 * Φ.numVars := by
  have hlt : l.1 < Φ.numVars := (hΦ.2.2.1 _ (List.getElem_mem hj)).2.2 l hl
  have hocc := occBefore_le_one hΦ hj hl
  unfold thm4LitTime
  cases l.2 <;> simp <;> omega

/-- Any two distinct literal occurrences `(j1, l1) ≠ (j2, l2)` receive timestamps separated by at
least 2. -/
lemma thm4LitTime_sep {Φ : CNF3Reg} (hΦ : Φ.IsValid)
    {j1 j2 : ℕ} (hj1 : j1 < Φ.clauses.length) (hj2 : j2 < Φ.clauses.length)
    {l1 l2 : Literal ℕ} (hl1 : l1 ∈ Φ.clauses[j1]) (hl2 : l2 ∈ Φ.clauses[j2])
    (hne : j1 ≠ j2 ∨ l1 ≠ l2) :
    thm4LitTime Φ j1 l1 + 2 ≤ thm4LitTime Φ j2 l2 ∨
    thm4LitTime Φ j2 l2 + 2 ≤ thm4LitTime Φ j1 l1 := by
  have ho1 := occBefore_le_one hΦ hj1 hl1
  have ho2 := occBefore_le_one hΦ hj2 hl2
  by_cases hv : l1.1 = l2.1
  · by_cases hp : l1.2 = l2.2
    · have hl_eq : l1 = l2 := Prod.ext hv hp
      subst hl_eq
      have hjne : j1 ≠ j2 := by
        rcases hne with h | h
        · exact h
        · exact absurd rfl h
      rcases lt_or_gt_of_ne hjne with hlt | hgt
      · have := occBefore_lt_of_lt hlt hj2 hl1
        left; unfold thm4LitTime; omega
      · have := occBefore_lt_of_lt hgt hj1 hl2
        right; unfold thm4LitTime; omega
    · unfold thm4LitTime; cases h1 : l1.2 <;> cases h2 : l2.2 <;> simp_all <;> omega
  · unfold thm4LitTime; cases h1 : l1.2 <;> cases h2 : l2.2 <;> simp_all <;> omega

/-! ### Structural Properties of `thm4RedCore Φ` -/

lemma thm4RedCore_debt_cases (Φ : CNF3Reg) (d : Debt) (hd : d ∈ (thm4RedCore Φ).debts) :
    (∃ i < Φ.numVars, d ∈ thm4VarDebts i) ∨
    (∃ j < Φ.clauses.length, d ∈ thm4ClauseDebts Φ j) := by
  simpa only [thm4RedCore, List.mem_append, List.mem_flatMap, List.mem_range] using
    (hd : d ∈ (thm4RedCore Φ).debts)

lemma thm4RedCore_isWellFormed {Φ : CNF3Reg} (hΦ : Φ.IsValid) :
    (thm4RedCore Φ).IsWellFormed := by
  set n := Φ.numVars
  set m := Φ.clauses.length
  refine ⟨?_, ?_⟩
  · simp only [thm4RedCore, List.length_append, List.length_singleton]
    have h1 : ((List.range n).flatMap fun _ => ([1, 0, 0] : List ℕ)).length = 3 * n := by
      have : ∀ k, ((List.range k).flatMap fun _ => ([1, 0, 0] : List ℕ)).length = 3 * k := by
        intro k; induction k with
        | zero => simp
        | succ k ih => simp [List.range_succ, List.flatMap_append, ih]; omega
      exact this n
    have h2 : ((List.range m).flatMap fun _ => ([1, 0, 0, 0] : List ℕ)).length = 4 * m := by
      have : ∀ k, ((List.range k).flatMap fun _ => ([1, 0, 0, 0] : List ℕ)).length = 4 * k := by
        intro k; induction k with
        | zero => simp
        | succ k ih => simp [List.range_succ, List.flatMap_append, ih]; omega
      exact this m
    rw [h1, h2]
  · intro d hd
    have hn1 : 1 ≤ n := hΦ.2.1
    rcases thm4RedCore_debt_cases Φ d hd with ⟨i, hi, hvd⟩ | ⟨j, hj, hcd⟩
    · simp only [thm4VarDebts, List.mem_cons, List.not_mem_nil, or_false] at hvd
      rcases hvd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by dsimp only [thm4RedCore]; omega, by dsimp only [thm4RedCore]; omega,
          by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    · simp only [thm4ClauseDebts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_replicate, List.mem_flatMap] at hcd
      rcases hcd with (((rfl | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨l, hl, hld⟩
      · exact ⟨by dsimp only [thm4RedCore]; omega, by dsimp only [thm4RedCore]; omega,
          by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
      · exact ⟨by dsimp only [thm4RedCore]; omega, by dsimp only [thm4RedCore]; omega,
          by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
      · exact ⟨by dsimp only [thm4RedCore]; omega, by dsimp only [thm4RedCore]; omega,
          by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
      · exact ⟨by dsimp only [thm4RedCore]; omega, by dsimp only [thm4RedCore]; omega,
          by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
      · rw [List.getD_eq_getElem _ _ hj] at hl
        have htb := thm4LitTime_bounds hΦ hj hl
        rcases hld with rfl | rfl | rfl | rfl <;>
          exact ⟨by dsimp only [thm4RedCore]; omega, by dsimp only [thm4RedCore]; omega,
            by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩

lemma thm4RedCore_lifetime {Φ : CNF3Reg} (hΦ : Φ.IsValid) :
    (thm4RedCore Φ).lifetime = 10 * Φ.numVars := by
  have hm_pos : 0 < Φ.clauses.length := List.length_pos_of_ne_nil hΦ.1
  have hmem : (⟨0, 1 + 3 * Φ.numVars + 2, 1, 1, 10 * Φ.numVars⟩ : Debt) ∈
      (thm4RedCore Φ).debts := by
    simp only [thm4RedCore, List.mem_append]; right
    rw [List.mem_flatMap]
    exact ⟨0, List.mem_range.mpr hm_pos, by simp [thm4ClauseDebts]⟩
  have hge := (thm4RedCore Φ).le_lifetime_of_mem hmem
  have hle : (thm4RedCore Φ).lifetime ≤ 10 * Φ.numVars := by
    dsimp only [IDMInstance.lifetime_eq]
    have hfold : ∀ (ds : List Debt) (acc : ℕ), acc ≤ 10 * Φ.numVars →
        (∀ d ∈ ds, d.deadline ≤ 10 * Φ.numVars) →
        ds.foldl (fun acc d => max acc d.deadline) acc ≤ 10 * Φ.numVars := by
      intro ds; induction ds with
      | nil => intro acc h _; exact h
      | cons d ds ih =>
        intro acc h hall
        exact ih _ (max_le h (hall d (by simp))) (fun d' hd' => hall d' (by simp [hd']))
    apply hfold _ 0 (Nat.zero_le _)
    intro d hd
    rcases thm4RedCore_debt_cases Φ d hd with ⟨i, hi, hvd⟩ | ⟨j, hj, hcd⟩
    · simp only [thm4VarDebts, List.mem_cons, List.not_mem_nil, or_false] at hvd
      rcases hvd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
    · simp only [thm4ClauseDebts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_replicate, List.mem_flatMap] at hcd
      rcases hcd with (((rfl | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨l, hl, hld⟩
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · rw [List.getD_eq_getElem _ _ hj] at hl
        have htb := thm4LitTime_bounds hΦ hj hl
        rcases hld with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  dsimp only at hge; omega

lemma thm4RedCore_initAsset (Φ : CNF3Reg) (v : ℕ) :
    (thm4RedCore Φ).initAsset v =
      if v = 0 then 0
      else if v < 1 + 3 * Φ.numVars then (if (v - 1) % 3 = 0 then 1 else 0)
      else if v < 1 + 3 * Φ.numVars + 4 * Φ.clauses.length then
        (if (v - (1 + 3 * Φ.numVars)) % 4 = 0 then 1 else 0)
      else 0 := by
  dsimp only [IDMInstance.initAsset_eq, thm4RedCore]
  have hget3 : ∀ (k x : ℕ), x < 3 * k →
      ((List.range k).flatMap fun _ => ([1, 0, 0] : List ℕ)).getD x 0 =
        if x % 3 = 0 then 1 else 0 := by
    intro k; induction k with
    | zero => intro x hx; omega
    | succ k ih =>
      intro x hx
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      have hlen : ((List.range k).flatMap fun _ => ([1, 0, 0] : List ℕ)).length = 3 * k := by
        induction k with
        | zero => simp
        | succ j _ => simp [List.range_succ, List.flatMap_append]; omega
      by_cases hlt : x < 3 * k
      · rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
          List.getElem_append_left (by omega), ← List.getD_eq_getElem _ 0 (by omega)]
        exact ih x hlt
      · rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
          List.getElem_append_right (by omega)]
        have hr : x - 3 * k < 3 := by omega
        have hm : x % 3 = x - 3 * k := by omega
        have hidx : ([1, 0, 0] : List ℕ)[x - ((List.range k).flatMap fun _ =>
            ([1, 0, 0] : List ℕ)).length]'(by rw [hlen]; omega) =
              ([1, 0, 0] : List ℕ)[x - 3 * k]'hr := by
          congr 1; omega
        rw [hidx, hm]
        rcases (show x - 3 * k = 0 ∨ x - 3 * k = 1 ∨ x - 3 * k = 2 by omega) with h | h | h <;>
          simp [h]
  have hget4 : ∀ (k x : ℕ), x < 4 * k →
      ((List.range k).flatMap fun _ => ([1, 0, 0, 0] : List ℕ)).getD x 0 =
        if x % 4 = 0 then 1 else 0 := by
    intro k; induction k with
    | zero => intro x hx; omega
    | succ k ih =>
      intro x hx
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      have hlen : ((List.range k).flatMap fun _ => ([1, 0, 0, 0] : List ℕ)).length = 4 * k := by
        induction k with
        | zero => simp
        | succ j _ => simp [List.range_succ, List.flatMap_append]; omega
      by_cases hlt : x < 4 * k
      · rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
          List.getElem_append_left (by omega), ← List.getD_eq_getElem _ 0 (by omega)]
        exact ih x hlt
      · rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
          List.getElem_append_right (by omega)]
        have hr : x - 4 * k < 4 := by omega
        have hm : x % 4 = x - 4 * k := by omega
        have hidx : ([1, 0, 0, 0] : List ℕ)[x - ((List.range k).flatMap fun _ =>
            ([1, 0, 0, 0] : List ℕ)).length]'(by rw [hlen]; omega) =
            ([1, 0, 0, 0] : List ℕ)[x - 4 * k]'hr := by
          congr 1; omega
        rw [hidx, hm]
        rcases (show x - 4 * k = 0 ∨ x - 4 * k = 1 ∨ x - 4 * k = 2 ∨
            x - 4 * k = 3 by omega) with h | h | h | h <;> simp [h]
  have hl3 : ((List.range Φ.numVars).flatMap fun _ => ([1, 0, 0] : List ℕ)).length =
      3 * Φ.numVars := by
    induction Φ.numVars with
    | zero => simp
    | succ j ih => simp [List.range_succ, List.flatMap_append, ih]; omega
  have hl4 : ((List.range Φ.clauses.length).flatMap fun _ => ([1, 0, 0, 0] : List ℕ)).length =
      4 * Φ.clauses.length := by
    induction Φ.clauses.length with
    | zero => simp
    | succ j ih => simp [List.range_succ, List.flatMap_append, ih]; omega
  by_cases h0 : v = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    by_cases h1 : v < 1 + 3 * Φ.numVars
    · simp only [h1, ↓reduceIte]
      have hv_tot : v < ([0] ++ ((List.range Φ.numVars).flatMap fun _ => [1, 0, 0]) ++
          ((List.range Φ.clauses.length).flatMap fun _ => [1, 0, 0, 0])).length := by
        simp only [List.length_append, List.length_singleton, hl3, hl4]; omega
      have hv_l : v < ([0] ++ ((List.range Φ.numVars).flatMap fun _ => [1, 0, 0])).length := by
        simp only [List.length_append, List.length_singleton, hl3]; omega
      rw [List.getD_eq_getElem _ _ hv_tot, List.getElem_append_left hv_l,
        List.getElem_append_right (by simp; omega)]
      simp only [List.length_singleton]
      rw [← List.getD_eq_getElem _ 0 (by rw [hl3]; omega)]
      exact hget3 Φ.numVars (v - 1) (by omega)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : v < 1 + 3 * Φ.numVars + 4 * Φ.clauses.length
      · simp only [h2, ↓reduceIte]
        have hv_tot : v < ([0] ++ ((List.range Φ.numVars).flatMap fun _ => [1, 0, 0]) ++
            ((List.range Φ.clauses.length).flatMap fun _ => [1, 0, 0, 0])).length := by
          simp only [List.length_append, List.length_singleton, hl3, hl4]; omega
        have hv_ge : ([0] ++ ((List.range Φ.numVars).flatMap fun _ => [1, 0, 0])).length ≤ v := by
          simp only [List.length_append, List.length_singleton, hl3]; omega
        rw [List.getD_eq_getElem _ _ hv_tot, List.getElem_append_right hv_ge]
        have hlen_l : ([0] ++ ((List.range Φ.numVars).flatMap fun _ => [1, 0, 0])).length =
            1 + 3 * Φ.numVars := by
          simp only [List.length_append, List.length_singleton, hl3]
        have hidx : ((List.range Φ.clauses.length).flatMap fun _ => ([1, 0, 0, 0] : List ℕ))[v -
            ([0] ++ ((List.range Φ.numVars).flatMap fun _ => [1, 0, 0])).length]'(by omega) =
            ((List.range Φ.clauses.length).flatMap fun _ => ([1, 0, 0, 0] : List ℕ)).getD
              (v - (1 + 3 * Φ.numVars)) 0 := by
          rw [List.getD_eq_getElem _ _ (by rw [hl4]; omega)]
          congr 1; rw [hlen_l]
        rw [hidx]
        exact hget4 Φ.clauses.length (v - (1 + 3 * Φ.numVars)) (by omega)
      · simp only [h2, ↓reduceIte]
        rw [List.getD_eq_default _ _ (by
          simp only [List.length_append, List.length_singleton, hl3, hl4]; omega)]

/-- Exact parent function of the rooted tree `thm4RedCore Φ` rooted at `0`. -/
private def thm4Parent (n : ℕ) (v : ℕ) : ℕ :=
  if v = 0 then 0
  else if v < 1 + 3 * n then
    if (v - 1) % 3 = 2 then 0 else v + 1
  else if (v - (1 + 3 * n)) % 4 = 2 then 0
  else if (v - (1 + 3 * n)) % 4 = 3 then v - 1
  else v + 1

private lemma thm4RedCore_adj_iff {Φ : CNF3Reg} (hΦ : Φ.IsValid)
    (u v : Fin (thm4RedCore Φ).numNodes) :
    (thm4RedCore Φ).footprint.Adj u v ↔
      (u.1 ≠ 0 ∧ thm4Parent Φ.numVars u.1 = v.1) ∨
      (v.1 ≠ 0 ∧ thm4Parent Φ.numVars v.1 = u.1) := by
  let n := Φ.numVars
  let m := Φ.clauses.length
  constructor
  · rintro ⟨hne, d, hd, hdir⟩
    have hpair : (d.debtor ≠ 0 ∧ thm4Parent n d.debtor = d.creditor) ∨
        (d.creditor ≠ 0 ∧ thm4Parent n d.creditor = d.debtor) := by
      rcases thm4RedCore_debt_cases Φ d hd with ⟨i, hi, hvd⟩ | ⟨j, hj, hcd⟩
      · simp only [thm4VarDebts, List.mem_cons, List.not_mem_nil, or_false] at hvd
        rcases hvd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
          | (left; refine ⟨by dsimp only; omega, ?_⟩; dsimp only [n]; unfold thm4Parent
             split_ifs <;> omega)
          | (right; refine ⟨by dsimp only; omega, ?_⟩; dsimp only [n]; unfold thm4Parent
             split_ifs <;> omega)
      · simp only [thm4ClauseDebts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_replicate, List.mem_flatMap] at hcd
        rcases hcd with (((rfl | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨l, _, rfl | rfl | rfl | rfl⟩ <;>
          first
          | (left; refine ⟨by dsimp only; omega, ?_⟩; dsimp only [n]; unfold thm4Parent
             split_ifs <;> omega)
          | (right; refine ⟨by dsimp only; omega, ?_⟩; dsimp only [n]; unfold thm4Parent
             split_ifs <;> omega)
    rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      first | (left; exact ⟨by omega, by rw [← h1, ← h2]; exact hb⟩)
            | (right; exact ⟨by omega, by rw [← h1, ← h2]; exact hb⟩)
  · have hparent_adj : ∀ (x y : Fin (thm4RedCore Φ).numNodes),
        x.1 ≠ 0 → thm4Parent n x.1 = y.1 → (thm4RedCore Φ).footprint.Adj x y := by
      intro x y hx0 hpx
      have hxlt : x.1 < 1 + 3 * n + 4 * m := x.2
      by_cases hx1 : x.1 < 1 + 3 * n
      · let i := (x.1 - 1) / 3
        have hi : i < n := by omega
        have hrem : (x.1 - 1) % 3 = 0 ∨ (x.1 - 1) % 3 = 1 ∨ (x.1 - 1) % 3 = 2 := by omega
        rcases hrem with hr | hr | hr
        · have hx_eq : x.1 = 1 + 3 * i := by omega
          have hy_eq : y.1 = 1 + 3 * i + 1 := by
            unfold thm4Parent at hpx; split_ifs at hpx <;> omega
          refine ⟨fun h => by have := congrArg Fin.val h; omega,
            ⟨1 + 3 * i, 1 + 3 * i + 1, 1, 10 * i + 1, 10 * i + 1⟩, ?_,
            Or.inl ⟨hx_eq.symm, hy_eq.symm⟩⟩
          simp only [thm4RedCore, List.mem_append]; left
          exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp [thm4VarDebts]⟩
        · have hx_eq : x.1 = 1 + 3 * i + 1 := by omega
          have hy_eq : y.1 = 1 + 3 * i + 2 := by
            unfold thm4Parent at hpx; split_ifs at hpx <;> omega
          refine ⟨fun h => by have := congrArg Fin.val h; omega,
            ⟨1 + 3 * i + 1, 1 + 3 * i + 2, 1, 10 * i + 1, 10 * i + 9⟩, ?_,
            Or.inl ⟨hx_eq.symm, hy_eq.symm⟩⟩
          simp only [thm4RedCore, List.mem_append]; left
          exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp [thm4VarDebts]⟩
        · have hx_eq : x.1 = 1 + 3 * i + 2 := by omega
          have hy_eq : y.1 = 0 := by
            unfold thm4Parent at hpx; split_ifs at hpx <;> omega
          refine ⟨fun h => by have := congrArg Fin.val h; omega,
            ⟨1 + 3 * i + 2, 0, 1, 10 * i + 1, 10 * i + 9⟩, ?_, Or.inl ⟨hx_eq.symm, hy_eq.symm⟩⟩
          simp only [thm4RedCore, List.mem_append]; left
          exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp [thm4VarDebts]⟩
      · let j := (x.1 - (1 + 3 * n)) / 4
        have hj : j < m := by omega
        have hcj : Φ.clauses.getD j [] ∈ Φ.clauses := by
          rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
        have hclen : 2 ≤ (Φ.clauses.getD j []).length := by
          have := (hΦ.2.2.1 _ hcj).1; omega
        obtain ⟨l0, hl0⟩ : ∃ l, l ∈ Φ.clauses.getD j [] := by
          cases hc : Φ.clauses.getD j [] with
          | nil => rw [hc] at hclen; simp at hclen
          | cons l _ => exact ⟨l, by simp⟩
        have hrem : (x.1 - (1 + 3 * n)) % 4 = 0 ∨ (x.1 - (1 + 3 * n)) % 4 = 1 ∨
            (x.1 - (1 + 3 * n)) % 4 = 2 ∨ (x.1 - (1 + 3 * n)) % 4 = 3 := by omega
        rcases hrem with hr | hr | hr | hr
        · have hx_eq : x.1 = 1 + 3 * n + 4 * j := by omega
          have hy_eq : y.1 = 1 + 3 * n + 4 * j + 1 := by
            unfold thm4Parent at hpx; split_ifs at hpx <;> omega
          refine ⟨fun h => by have := congrArg Fin.val h; omega,
            ⟨1 + 3 * n + 4 * j, 1 + 3 * n + 4 * j + 1, 1, thm4LitTime Φ j l0, thm4LitTime Φ j l0⟩,
            ?_, Or.inl ⟨hx_eq.symm, hy_eq.symm⟩⟩
          simp only [thm4RedCore, List.mem_append]; right
          refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
          simp only [thm4ClauseDebts, List.mem_append]; right
          exact List.mem_flatMap.mpr ⟨l0, hl0, by simp [n]⟩
        · have hx_eq : x.1 = 1 + 3 * n + 4 * j + 1 := by omega
          have hy_eq : y.1 = 1 + 3 * n + 4 * j + 2 := by
            unfold thm4Parent at hpx; split_ifs at hpx <;> omega
          refine ⟨fun h => by have := congrArg Fin.val h; omega,
            ⟨1 + 3 * n + 4 * j + 1, 1 + 3 * n + 4 * j + 2, 1, 1, 10 * n⟩,
            ?_, Or.inl ⟨hx_eq.symm, hy_eq.symm⟩⟩
          simp only [thm4RedCore, List.mem_append]; right
          refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
          simp only [thm4ClauseDebts, List.mem_append]; left; left; right
          exact List.mem_replicate.mpr ⟨by omega, rfl⟩
        · have hx_eq : x.1 = 1 + 3 * n + 4 * j + 2 := by omega
          have hy_eq : y.1 = 0 := by
            unfold thm4Parent at hpx; split_ifs at hpx <;> omega
          refine ⟨fun h => by have := congrArg Fin.val h; omega,
            ⟨1 + 3 * n + 4 * j + 2, 0, 1, 1, 10 * n⟩,
            ?_, Or.inl ⟨hx_eq.symm, hy_eq.symm⟩⟩
          simp only [thm4RedCore, List.mem_append]; right
          exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by simp [thm4ClauseDebts, n]⟩
        · have hx_eq : x.1 = 1 + 3 * n + 4 * j + 3 := by omega
          have hy_eq : y.1 = 1 + 3 * n + 4 * j + 2 := by
            unfold thm4Parent at hpx; split_ifs at hpx <;> omega
          refine ⟨fun h => by have := congrArg Fin.val h; omega,
            ⟨1 + 3 * n + 4 * j + 2, 1 + 3 * n + 4 * j +
              3, 1, thm4LitTime Φ j l0, thm4LitTime Φ j l0⟩,
            ?_, Or.inr ⟨hy_eq.symm, hx_eq.symm⟩⟩
          simp only [thm4RedCore, List.mem_append]; right
          refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
          simp only [thm4ClauseDebts, List.mem_append]; right
          exact List.mem_flatMap.mpr ⟨l0, hl0, by simp [n]⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hparent_adj u v h1 h2
    · exact (hparent_adj v u h1 h2).symm

private lemma thm4RedCore_pair_le {Φ : CNF3Reg} (hΦ : Φ.IsValid) :
    ∀ u v : ℕ, (thm4RedCore Φ).pairDebtCount u v ≤ 6 := by
  set I := thm4RedCore Φ; let n := Φ.numVars; let m := Φ.clauses.length
  intro u v; dsimp only [IDMInstance.pairDebtCount_eq]
  let pred : Debt → Bool := fun d =>
    decide ((d.debtor = u ∧ d.creditor = v) ∨ (d.debtor = v ∧ d.creditor = u))
  let ind : ℕ → ℕ → ℕ := fun a b => if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then 1 else 0
  have hind_symm : ∀ a b, ind a b = ind b a := fun a b => by
    simp only [ind]; by_cases h : (a = u ∧ b = v) ∨ (a = v ∧ b = u) <;> simp [h] <;> omega
  have hfilt_cons : ∀ (d : Debt) (l : List Debt),
      ((d :: l).filter pred).length = ind d.debtor d.creditor + (l.filter pred).length := by
    intro d l; simp only [List.filter_cons, pred, ind]
    by_cases h : (d.debtor = u ∧ d.creditor = v) ∨ (d.debtor = v ∧ d.creditor = u) <;>
      simp [h, Nat.add_comm]
  have hflat_len : ∀ {α : Type} (l : List α) (f : α → List Debt),
      ((l.flatMap f).filter pred).length = (l.map fun x => ((f x).filter pred).length).sum := by
    intro α l f; induction l with | nil => simp | cons a as ih => simp [List.filter_append, ih]
  have hind_le1 : ∀ a b, ind a b ≤ 1 := fun a b => by simp only [ind]; split_ifs <;> omega
  have hind_disj : ∀ a b c d, (a ≠ c ∧ a ≠ d) ∨ (b ≠ c ∧ b ≠ d) → ind a b = 1 → ind c d = 0 := by
    intro a b c d h h1; simp only [ind] at h1 ⊢; split_ifs at h1 ⊢ <;> omega
  have hvar_each : ∀ i, ((thm4VarDebts i).filter pred).length ≤ 4 := by
    intro i; unfold thm4VarDebts; simp only [hfilt_cons, List.filter_nil, List.length_nil]
    rw [hind_symm (1 + 3 * i + 1) (1 + 3 * i), hind_symm (1 + 3 * i + 2) (1 + 3 * i + 1),
      hind_symm 0 (1 + 3 * i + 2)]
    set p0 := ind (1 + 3 * i) (1 + 3 * i + 1); set p1 := ind (1 + 3 * i + 1) (1 + 3 * i + 2)
    set p2 := ind (1 + 3 * i + 2) 0
    have hp : p0 + p1 + p2 ≤ 1 := by
      have := hind_le1 (1 + 3 * i) (1 + 3 * i + 1)
      have := hind_le1 (1 + 3 * i + 1) (1 + 3 * i + 2); have := hind_le1 (1 + 3 * i + 2) 0
      by_cases c0 : p0 = 1
      · have := hind_disj _ _ (1 + 3 * i + 1) (1 + 3 * i + 2) (Or.inl ⟨by omega, by omega⟩) c0
        have := hind_disj _ _ (1 + 3 * i + 2) 0 (Or.inl ⟨by omega, by omega⟩) c0; omega
      · by_cases c1 : p1 = 1
        · have := hind_disj _ _ (1 + 3 * i + 2) 0 (Or.inl ⟨by omega, by omega⟩) c1; omega
        · omega
    omega
  have hcl_each : ∀ j < m, ((thm4ClauseDebts Φ j).filter pred).length ≤ 6 := by
    intro j hj
    have hcj : Φ.clauses.getD j [] ∈ Φ.clauses := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    have hclen : (Φ.clauses.getD j []).length ≤ 3 := by have := (hΦ.2.2.1 _ hcj).1; omega
    unfold thm4ClauseDebts
    simp only [List.filter_append, List.length_append, hflat_len, hfilt_cons, List.filter_nil,
      List.length_nil]
    have hrep_eq : ∀ (k : ℕ) (d0 : Debt),
        ((List.replicate k d0).filter pred).length = k * ind d0.debtor d0.creditor := by
      intro k d0; induction k with
      | zero => simp
      | succ k ih => rw [List.replicate_succ, hfilt_cons, ih, Nat.succ_mul]; omega
    rw [hrep_eq, hrep_eq]; dsimp only; set base := 1 + 3 * n + 4 * j
    have hmap_const : ∀ (ls : List (Literal ℕ)) (w : ℕ),
        (ls.map fun _ => w).sum = ls.length * w := by
      intro ls w; induction ls with | nil => simp | cons _ _ _ => simp [Nat.succ_mul, Nat.add_comm]
    rw [hmap_const, hind_symm (base + 2) 0, hind_symm (base + 2) (base + 1),
      hind_symm (base + 1) base, hind_symm (base + 3) (base + 2)]
    set p0 := ind 0 (base + 2); set p1 := ind (base + 1) (base + 2)
    set p2 := ind base (base + 1); set p3 := ind (base + 2) (base + 3)
    have hp : p0 + p1 + p2 + p3 ≤ 1 := by
      have := hind_le1 0 (base + 2); have := hind_le1 (base + 1) (base + 2)
      have := hind_le1 base (base + 1); have := hind_le1 (base + 2) (base + 3)
      by_cases c0 : p0 = 1
      · have := hind_disj _ _ (base + 1) (base + 2) (Or.inl ⟨by omega, by omega⟩) c0
        have := hind_disj _ _ base (base + 1) (Or.inl ⟨by omega, by omega⟩) c0
        have := hind_disj _ _ (base + 2) (base + 3) (Or.inl ⟨by omega, by omega⟩) c0; omega
      · by_cases c1 : p1 = 1
        · have := hind_disj _ _ base (base + 1) (Or.inr ⟨by omega, by omega⟩) c1
          have := hind_disj _ _ (base + 2) (base + 3) (Or.inl ⟨by omega, by omega⟩) c1; omega
        · by_cases c2 : p2 = 1
          · have := hind_disj _ _ (base + 2) (base + 3) (Or.inl ⟨by omega, by omega⟩) c2; omega
          · omega
    have hcl_bd : (Φ.clauses.getD j []).length * (p2 + (p2 + (p3 + (p3 + 0)))) ≤ 6 * (p2 + p3) := by
      calc (Φ.clauses.getD j []).length * (p2 + (p2 + (p3 + (p3 + 0))))
          ≤ 3 * (p2 + (p2 + (p3 + (p3 + 0)))) := Nat.mul_le_mul_right _ hclen
        _ = 6 * (p2 + p3) := by omega
    have hrep_bd : ((Φ.clauses.getD j []).length - 1) * p1 ≤ 2 * p1 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hvar_range : ∀ i d, d ∈ thm4VarDebts i →
      (d.debtor = 0 ∨ (1 + 3 * i ≤ d.debtor ∧ d.debtor < 1 + 3 * i + 3)) ∧
      (d.creditor = 0 ∨ (1 + 3 * i ≤ d.creditor ∧ d.creditor < 1 + 3 * i + 3)) ∧
      ((1 + 3 * i ≤ d.debtor ∧ d.debtor < 1 + 3 * i + 3) ∨
       (1 + 3 * i ≤ d.creditor ∧ d.creditor < 1 + 3 * i + 3)) := by
    intro i d hd; simp only [thm4VarDebts, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  have hdisj_var : ∀ i1 i2, i1 < n → i2 < n → 0 < ((thm4VarDebts i1).filter pred).length →
      0 < ((thm4VarDebts i2).filter pred).length → i1 = i2 := by
    intro i1 i2 _ _ hp1 hp2
    obtain ⟨d1, hd1⟩ := List.exists_mem_of_length_pos hp1
    obtain ⟨d2, hd2⟩ := List.exists_mem_of_length_pos hp2
    rw [List.mem_filter] at hd1 hd2
    have h1 := of_decide_eq_true hd1.2; have h2 := of_decide_eq_true hd2.2
    obtain ⟨a1, b1, c1⟩ := hvar_range i1 d1 hd1.1; obtain ⟨a2, b2, c2⟩ := hvar_range i2 d2 hd2.1
    omega
  have hcl_range : ∀ j d, d ∈ thm4ClauseDebts Φ j →
      (d.debtor = 0 ∨ (1 + 3 * n + 4 * j ≤ d.debtor ∧ d.debtor < 1 + 3 * n + 4 * j + 4)) ∧
      (d.creditor = 0 ∨ (1 + 3 * n + 4 * j ≤ d.creditor ∧ d.creditor < 1 + 3 * n + 4 * j + 4)) ∧
      ((1 + 3 * n + 4 * j ≤ d.debtor ∧ d.debtor < 1 + 3 * n + 4 * j + 4) ∨
       (1 + 3 * n + 4 * j ≤ d.creditor ∧ d.creditor < 1 + 3 * n + 4 * j + 4)) := by
    intro j d hd
    simp only [thm4ClauseDebts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate, List.mem_flatMap] at hd
    rcases hd with (((rfl | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, _, hld⟩
    · exact ⟨Or.inl rfl, Or.inr ⟨by dsimp; omega, by dsimp; omega⟩,
        Or.inr ⟨by dsimp; omega, by dsimp; omega⟩⟩
    · exact ⟨Or.inr ⟨by dsimp; omega, by dsimp; omega⟩, Or.inl rfl,
        Or.inl ⟨by dsimp; omega, by dsimp; omega⟩⟩
    · exact ⟨Or.inr ⟨by dsimp; omega, by dsimp; omega⟩, Or.inr ⟨by dsimp; omega, by dsimp; omega⟩,
        Or.inl ⟨by dsimp; omega, by dsimp; omega⟩⟩
    · exact ⟨Or.inr ⟨by dsimp; omega, by dsimp; omega⟩, Or.inr ⟨by dsimp; omega, by dsimp; omega⟩,
        Or.inl ⟨by dsimp; omega, by dsimp; omega⟩⟩
    · rcases hld with rfl | rfl | rfl | rfl <;>
        exact ⟨Or.inr ⟨by dsimp; omega, by dsimp; omega⟩,
          Or.inr ⟨by dsimp; omega, by dsimp; omega⟩, Or.inl ⟨by dsimp; omega, by dsimp; omega⟩⟩
  have hdisj_cl : ∀ j1 j2, j1 < m → j2 < m → 0 < ((thm4ClauseDebts Φ j1).filter pred).length →
      0 < ((thm4ClauseDebts Φ j2).filter pred).length → j1 = j2 := by
    intro j1 j2 _ _ hp1 hp2
    obtain ⟨d1, hd1⟩ := List.exists_mem_of_length_pos hp1
    obtain ⟨d2, hd2⟩ := List.exists_mem_of_length_pos hp2
    rw [List.mem_filter] at hd1 hd2
    have h1 := of_decide_eq_true hd1.2; have h2 := of_decide_eq_true hd2.2
    obtain ⟨a1, b1, c1⟩ := hcl_range j1 d1 hd1.1; obtain ⟨a2, b2, c2⟩ := hcl_range j2 d2 hd2.1
    omega
  have hdisj_vc : ∀ i < n, ∀ j < m, 0 < ((thm4VarDebts i).filter pred).length →
      0 < ((thm4ClauseDebts Φ j).filter pred).length → False := by
    intro i hi j _ hp1 hp2
    obtain ⟨d1, hd1⟩ := List.exists_mem_of_length_pos hp1
    obtain ⟨d2, hd2⟩ := List.exists_mem_of_length_pos hp2
    rw [List.mem_filter] at hd1 hd2
    have h1 := of_decide_eq_true hd1.2; have h2 := of_decide_eq_true hd2.2
    obtain ⟨a1, b1, c1⟩ := hvar_range i d1 hd1.1; obtain ⟨hc1, hc2, hc3⟩ := hcl_range j d2 hd2.1
    omega
  have hsum_atmost1 : ∀ (k B : ℕ) (f : ℕ → ℕ),
      (∀ x < k, ∀ y < k, 0 < f x → 0 < f y → x = y) → (∀ x < k, f x ≤ B) →
      ((List.range k).map f).sum ≤ B := by
    intro k B f huniq hbd; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      by_cases hfk : f k = 0
      · rw [hfk, add_zero]
        exact ih (fun x hx y hy => huniq x (by omega) y (by omega)) (fun x hx => hbd x (by omega))
      · have hprev0 : ((List.range k).map f).sum = 0 := List.sum_eq_zero fun y hy => by
          rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; have hxk := List.mem_range.mp hx
          by_contra hne; have := huniq x (by omega) k (by omega) (by omega) (by omega); omega
        rw [hprev0, zero_add]; exact hbd k (by omega)
  change (I.debts.filter pred).length ≤ 6
  simp only [I, thm4RedCore, List.filter_append, List.length_append, hflat_len]
  by_cases hvpos : 0 < ((List.range n).map fun i => ((thm4VarDebts i).filter pred).length).sum
  · have hex_i : ∃ i < n, 0 < ((thm4VarDebts i).filter pred).length := by
      by_contra hno; push Not at hno
      have hz : ((List.range n).map fun i => ((thm4VarDebts i).filter pred).length).sum = 0 :=
        List.sum_eq_zero fun x hx => by
          rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
          exact Nat.eq_zero_of_le_zero (hno i (List.mem_range.mp hi))
      omega
    obtain ⟨i0, hi0, hpi0⟩ := hex_i
    have hcl0 : ((List.range m).map fun j => ((thm4ClauseDebts Φ j).filter pred).length).sum = 0 :=
      List.sum_eq_zero fun x hx => by
        rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
        by_contra hne; exact hdisj_vc i0 hi0 j (List.mem_range.mp hj) hpi0 (by omega)
    rw [hcl0, add_zero]
    exact (hsum_atmost1 n 4 _ (fun x hx y hy => hdisj_var x y hx hy)
      (fun i _ => hvar_each i)).trans (by decide)
  · rw [show ((List.range n).map fun i => ((thm4VarDebts i).filter pred).length).sum = 0 by omega,
      zero_add]
    exact hsum_atmost1 m 6 _ (fun x hx y hy => hdisj_cl x y hx hy) hcl_each

/-- `thm4RedCore Φ` satisfies all structural restrictions of Theorem 4
(`PerfectSchedTreeRestriction`). -/
theorem thm4RedCore_restriction {Φ : CNF3Reg} (hΦ : Φ.IsValid) :
    PerfectSchedTreeRestriction (thm4RedCore Φ) := by
  set I := thm4RedCore Φ
  let n := Φ.numVars; let m := Φ.clauses.length
  have hn1 : 1 ≤ n := hΦ.2.1
  have hm1 : 1 ≤ m := List.length_pos_of_ne_nil hΦ.1
  have hN : I.numNodes = 1 + 3 * n + 4 * m := rfl
  let root : Fin I.numNodes := ⟨0, by omega⟩
  have hwalk_root : ∀ u : Fin I.numNodes, ∃ p : I.footprint.Walk u root, p.length ≤ 3 := by
    intro u
    by_cases hu0 : u.1 = 0
    · have : u = root := Fin.ext hu0; subst this; exact ⟨.nil, by simp⟩
    · have hstep : ∀ x : Fin I.numNodes, x.1 ≠ 0 →
          ∃ y : Fin I.numNodes, y.1 = thm4Parent n x.1 ∧ I.footprint.Adj x y := by
        intro x hx0
        have hy_lt : thm4Parent n x.1 < I.numNodes := by
          unfold thm4Parent; have := x.2; split_ifs <;> omega
        refine ⟨⟨thm4Parent n x.1, hy_lt⟩, rfl,
          (thm4RedCore_adj_iff hΦ _ _).mpr (Or.inl ⟨hx0, rfl⟩)⟩
      obtain ⟨u1, hu1, ha1⟩ := hstep u hu0
      by_cases h10 : u1.1 = 0
      · have : u1 = root := Fin.ext h10; subst this; exact ⟨.cons ha1 .nil, by simp⟩
      · obtain ⟨u2, hu2, ha2⟩ := hstep u1 h10
        by_cases h20 : u2.1 = 0
        · have : u2 = root := Fin.ext h20; subst this
          exact ⟨.cons ha1 (.cons ha2 .nil), by simp⟩
        · obtain ⟨u3, hu3, ha3⟩ := hstep u2 h20
          have h30 : u3.1 = 0 := by
            by_cases hlt : u.1 < 1 + 3 * n
            · have h1 : u1.1 = u.1 + 1 ∧ u1.1 < 1 + 3 * n ∧ (u.1 - 1) % 3 ≠ 2 := by
                unfold thm4Parent at hu1; split_ifs at hu1 <;> omega
              have h2 : u2.1 = u1.1 + 1 ∧ u2.1 < 1 + 3 * n ∧ (u1.1 - 1) % 3 ≠ 2 := by
                unfold thm4Parent at hu2; split_ifs at hu2 <;> omega
              unfold thm4Parent at hu3; split_ifs at hu3 <;> omega
            · have h1 : ¬ u1.1 < 1 + 3 * n ∧
                  ((u.1 - (1 + 3 * n)) % 4 = 0 ∧ u1.1 = u.1 + 1 ∨
                   (u.1 - (1 + 3 * n)) % 4 = 1 ∧ u1.1 = u.1 + 1 ∨
                   (u.1 - (1 + 3 * n)) % 4 = 3 ∧ u1.1 = u.1 - 1) := by
                unfold thm4Parent at hu1; split_ifs at hu1 <;> omega
              have h2 : ¬ u2.1 < 1 + 3 * n ∧ u2.1 = u1.1 + 1 ∧
                  (u1.1 - (1 + 3 * n)) % 4 = 1 := by
                unfold thm4Parent at hu2; split_ifs at hu2 <;> omega
              unfold thm4Parent at hu3; split_ifs at hu3 <;> omega
          have : u3 = root := Fin.ext h30; subst this
          exact ⟨.cons ha1 (.cons ha2 (.cons ha3 .nil)), by simp⟩
  have hdiam_le : ∀ u v : Fin I.numNodes, ∃ p : I.footprint.Walk u v, p.length ≤ 6 := by
    intro u v; obtain ⟨p1, hp1⟩ := hwalk_root u; obtain ⟨p2, hp2⟩ := hwalk_root v
    exact ⟨p1.append p2.reverse, by simp; omega⟩
  have hdiam_ge : ∃ u v : Fin I.numNodes, ∀ p : I.footprint.Walk u v, 6 ≤ p.length := by
    let u0 : Fin I.numNodes := ⟨1, by omega⟩; let b0 : Fin I.numNodes := ⟨1 + 3 * n, by omega⟩
    let pot : ℕ → ℤ := fun v =>
      if v = 1 then -3 else if v = 2 then -2 else if v = 3 then -1
      else if v = 1 + 3 * n then 3 else if v = 1 + 3 * n + 1 then 2
      else if v = 1 + 3 * n + 2 then 1 else 0
    have hpot_adj : ∀ x y : Fin I.numNodes, I.footprint.Adj x y → |pot x.1 - pot y.1| ≤ 1 := by
      have hpar : ∀ x : Fin I.numNodes, x.1 ≠ 0 → |pot x.1 - pot (thm4Parent n x.1)| ≤ 1 := by
        intro x hx0
        have hpz : ∀ k, k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 1 + 3 * n → k ≠ 1 + 3 * n + 1 →
            k ≠ 1 + 3 * n + 2 → pot k = 0 := fun k h1 h2 h3 h4 h5 h6 => by
          simp [pot, h1, h2, h3, h4, h5, h6]
        by_cases h1 : x.1 ≤ 3
        · interval_cases hx : x.1
          · exact absurd rfl hx0
          · have hp : thm4Parent n 1 = 2 := by unfold thm4Parent; split_ifs <;> omega
            rw [hp]; simp [pot]
          · have hp : thm4Parent n 2 = 3 := by unfold thm4Parent; split_ifs <;> omega
            rw [hp]; simp [pot]
          · have hp : thm4Parent n 3 = 0 := by unfold thm4Parent; split_ifs <;> omega
            rw [hp, hpz 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
            simp [pot]
        · by_cases h2 : 1 + 3 * n ≤ x.1 ∧ x.1 ≤ 1 + 3 * n + 3
          · have hp0 : pot (1 + 3 * n) = 3 := by unfold pot; split_ifs <;> omega
            have hp1 : pot (1 + 3 * n + 1) = 2 := by unfold pot; split_ifs <;> omega
            have hp2 : pot (1 + 3 * n + 2) = 1 := by unfold pot; split_ifs <;> omega
            have hp3 : pot (1 + 3 * n + 3) = 0 := by unfold pot; split_ifs <;> omega
            have hpz0 : pot 0 = 0 := by unfold pot; split_ifs <;> omega
            have hpar_c : ∀ c < 4, thm4Parent n (1 + 3 * n + c) =
                if c = 2 then 0 else if c = 3 then 1 + 3 * n + 2 else 1 + 3 * n + (c + 1) := by
              intro c hc; unfold thm4Parent; interval_cases c <;> (split_ifs <;> omega)
            rcases (show x.1 = 1 + 3 * n ∨ x.1 = 1 + 3 * n + 1 ∨ x.1 = 1 + 3 * n + 2 ∨
                x.1 = 1 + 3 * n + 3 by omega) with h | h | h | h
            · have h0 := hpar_c 0 (by decide); simp only [add_zero] at h0
              rw [h, h0]; simp [hp0, hp1]
            · rw [h, hpar_c 1 (by decide)]; simp [hp1, hp2]
            · rw [h, hpar_c 2 (by decide)]; simp [hp2, hpz0]
            · rw [h, hpar_c 3 (by decide)]; simp [hp3, hp2]
          · have hpx : pot x.1 = 0 :=
              hpz _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            have hpn : pot (thm4Parent n x.1) = 0 := by
              apply hpz <;> (unfold thm4Parent; split_ifs <;> omega)
            rw [hpx, hpn]; norm_num
      intro x y hxy
      rcases (thm4RedCore_adj_iff hΦ x y).mp hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h2]; exact hpar x h1
      · rw [← h2, abs_sub_comm]; exact hpar y h1
    have hpot_walk : ∀ {x y : Fin I.numNodes} (p : I.footprint.Walk x y),
        |pot x.1 - pot y.1| ≤ (p.length : ℤ) := by
      intro x y p; induction p with
      | nil => simp
      | @cons a b c hab q ih =>
        have h1 := hpot_adj a b hab
        have htri : |pot a.1 - pot c.1| ≤ |pot a.1 - pot b.1| + |pot b.1 - pot c.1| := by
          simpa using abs_add_le (pot a.1 - pot b.1) (pot b.1 - pot c.1)
        simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]; linarith
    refine ⟨u0, b0, fun p => ?_⟩
    have h := hpot_walk p
    have hp1 : pot u0.1 = -3 := by simp [pot, u0]
    have hp2 : pot b0.1 = 3 := by simp [pot, b0]; split_ifs <;> omega
    rw [hp1, hp2] at h; norm_num at h; exact_mod_cast h
  -- Edge count = `N - 1` (bijection `v ∈ Fin N \ {0} ↔ s(v, parent v)`).
  have hcard : Nat.card I.footprint.edgeSet + 1 = I.numNodes := by
    classical
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    let nonroot : Finset (Fin I.numNodes) := Finset.univ.erase root
    have hnr_card : nonroot.card + 1 = I.numNodes := by
      simp [nonroot, Finset.card_erase_of_mem (Finset.mem_univ root)]; omega
    suffices I.footprint.edgeSet.toFinset.card = nonroot.card by omega
    have hpar_lt : ∀ x : Fin I.numNodes, thm4Parent n x.1 < I.numNodes := fun x => by
      have := x.2; unfold thm4Parent; split_ifs <;> omega
    let dep : ℕ → ℕ := fun v =>
      if v = 0 then 0 else if v < 1 + 3 * n then 3 - (v - 1) % 3
      else if (v - (1 + 3 * n)) % 4 = 0 then 3 else if (v - (1 + 3 * n)) % 4 = 2 then 1 else 2
    have hdep_par : ∀ x : Fin I.numNodes, x.1 ≠ 0 → dep (thm4Parent n x.1) < dep x.1 := by
      intro x hx0
      by_cases hlt : x.1 < 1 + 3 * n
      · have hp : thm4Parent n x.1 = if (x.1 - 1) % 3 = 2 then 0 else x.1 + 1 := by
          unfold thm4Parent; simp only [hx0, hlt, ↓reduceIte]
        rw [hp]; by_cases h2 : (x.1 - 1) % 3 = 2
        · simp only [h2, ↓reduceIte, dep, hx0, hlt]; omega
        · have hlt' : x.1 + 1 < 1 + 3 * n := by omega
          simp only [h2, ↓reduceIte, dep, hx0, hlt, hlt', show x.1 + 1 ≠ 0 by omega]; omega
      · have hp : thm4Parent n x.1 =
            if (x.1 - (1 + 3 * n)) % 4 = 2 then 0
            else if (x.1 - (1 + 3 * n)) % 4 = 3 then x.1 - 1 else x.1 + 1 := by
          unfold thm4Parent; simp only [hx0, hlt, ↓reduceIte]
        have hmod : (x.1 - (1 + 3 * n)) % 4 = 0 ∨ (x.1 - (1 + 3 * n)) % 4 = 1 ∨
            (x.1 - (1 + 3 * n)) % 4 = 2 ∨ (x.1 - (1 + 3 * n)) % 4 = 3 := by omega
        have hgt : ∀ y, 1 + 3 * n ≤ y → y ≠ 0 ∧ ¬(y < 1 + 3 * n) := fun y _ => by omega
        rcases hmod with hr | hr | hr | hr
        · have h := hgt (x.1 + 1) (by omega); have hm : (x.1 + 1 - (1 + 3 * n)) % 4 = 1 := by omega
          rw [hp, hr]; norm_num; simp only [dep, hx0, hlt, hr, h.1, h.2, hm]; norm_num
        · have h := hgt (x.1 + 1) (by omega); have hm : (x.1 + 1 - (1 + 3 * n)) % 4 = 2 := by omega
          rw [hp, hr]; norm_num; simp only [dep, hx0, hlt, hr, h.1, h.2, hm]; norm_num
        · rw [hp, hr]; norm_num; simp only [dep, hx0, hlt, hr]; norm_num
        · have h := hgt (x.1 - 1) (by omega); have hm : (x.1 - 1 - (1 + 3 * n)) % 4 = 2 := by omega
          rw [hp, hr]; norm_num; simp only [dep, hx0, hlt, hr, h.1, h.2, hm]; norm_num
    symm
    apply Finset.card_bij (fun x _ => s(x, (⟨thm4Parent n x.1, hpar_lt x⟩ : Fin I.numNodes)))
    · intro x hx
      have hx0 : x.1 ≠ 0 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
      simp only [Set.mem_toFinset, SimpleGraph.mem_edgeSet]
      exact (thm4RedCore_adj_iff hΦ _ _).mpr (Or.inl ⟨hx0, rfl⟩)
    · intro x hx y hy heq
      have hx0 : x.1 ≠ 0 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
      have hy0 : y.1 ≠ 0 := fun h => (Finset.mem_erase.mp hy).1 (Fin.ext h)
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · exfalso
        have d1 := hdep_par x hx0; have d2 := hdep_par y hy0
        have e1 : x.1 = thm4Parent n y.1 := congrArg Fin.val h1
        have e2 : thm4Parent n x.1 = y.1 := congrArg Fin.val h2
        rw [← e1] at d2; rw [e2] at d1; omega
    · intro e he
      simp only [Set.mem_toFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        rcases (thm4RedCore_adj_iff hΦ u v).mp he with ⟨hu0, hpu⟩ | ⟨hv0, hpv⟩
        · refine ⟨u, Finset.mem_erase.mpr ⟨fun h => hu0 (congrArg Fin.val h), Finset.mem_univ _⟩,
            by congr 1; exact Fin.ext hpu⟩
        · refine ⟨v, Finset.mem_erase.mpr ⟨fun h => hv0 (congrArg Fin.val h), Finset.mem_univ _⟩,
            by rw [Sym2.eq_swap]; congr 1; exact Fin.ext hpv⟩
  have htree : I.footprint.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_fin]
    exact ⟨{ preconnected := fun u v => by rcases hdiam_le u v with ⟨p, _⟩; exact ⟨p⟩
             nonempty := ⟨root⟩ }, hcard⟩
  have hloop_unit : ∀ d ∈ I.debts, d.debtor ≠ d.creditor ∧ d.amount = 1 := by
    intro d hd
    rcases thm4RedCore_debt_cases Φ d hd with ⟨i, _, hvd⟩ | ⟨j, _, hcd⟩
    · simp only [thm4VarDebts, List.mem_cons, List.not_mem_nil, or_false] at hvd
      rcases hvd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by dsimp only; omega, rfl⟩
    · simp only [thm4ClauseDebts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_replicate, List.mem_flatMap] at hcd
      rcases hcd with (((rfl | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, _, rfl | rfl | rfl | rfl⟩ <;>
        exact ⟨by dsimp only; omega, rfl⟩
  exact ⟨⟨fun d hd => (hloop_unit d hd).1, htree⟩, ⟨hdiam_le, hdiam_ge⟩,
    fun d hd => (hloop_unit d hd).2, thm4RedCore_pair_le hΦ⟩
end Papers.arxiv_2403_02198
