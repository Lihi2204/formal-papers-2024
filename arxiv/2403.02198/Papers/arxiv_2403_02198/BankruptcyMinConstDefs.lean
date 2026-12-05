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
# Theorem 2 Definitions, Restriction Recognizer, and AoN Reduction

Defines the fixed 32-node digraph `thm2Digraph` of Figure 6 (`tcs_idm.tex:759-943`) for
**Theorem 2** (`thm:bankminconstant`, `tcs_idm.tex:743-1030`), proves NP membership for
`BankruptcyMinimization` restricted to `(thm2Digraph, k = 16)`, proves the complete AoN
NP-hardness reduction on `(thm2Digraph, k = 16)`, and defines the Figure 6 reduction for PP and FP
with well-formedness, restriction, and polynomial-time computability.
-/

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Fixed 32-Node Digraph of Figure 6 -/

/-- Node indices for the fixed 32-node digraph of Figure 6:
`0 = s`, `1 = p` (sink), `2 = m1`, `3 = m2`, `4 = m3`, `31 = d`;
Branch A (`5..17`): `5 = m4A, 6 = m5A, 7 = m6A, 8 = m7A, 9 = m8A, 10 = m9A, 11 = m10A,
12 = m11A, 13 = m12A, 14 = m13A, 15 = m14A, 16 = m15A, 17 = m16A`;
Branch B (`18..30`): `base + j` for `base = 18` and `0 ≤ j ≤ 12`. -/
@[expose] def thm2BranchArcs (base : ℕ) : List (ℕ × ℕ) :=
  [ (base, 1), (base, base + 1), (base + 1, base + 2), (base + 2, base), (base + 2, base + 3),
    (base + 3, base + 4), (base + 4, 1), (base + 4, base + 5), (base + 5, base + 6),
    (base + 6, base + 7), (base + 7, base + 4), (base + 7, base + 8), (base + 8, base + 3),
    (base + 3, base + 9), (base + 9, 1), (base + 9, base + 10), (base + 10, base + 11),
    (base + 11, base + 9), (base + 11, base + 12), (base + 12, 31) ]

/-- The fixed 32-node digraph of Figure 6 (47 directed arcs on vertices `{0, …, 31}`). -/
@[expose] def thm2Digraph : List (ℕ × ℕ) :=
  [(0, 2), (2, 1), (2, 3), (3, 4), (4, 2), (4, 5), (4, 18)] ++
    thm2BranchArcs 5 ++ thm2BranchArcs 18

/-- Theorem 2 restriction: fixed 32-node digraph `thm2Digraph` and bankruptcy threshold `k = 16`. -/
@[expose] def Thm2Restriction (p : IDMInstance × ℕ) : Prop :=
  p.1.numNodes = 32 ∧
    (∀ d ∈ p.1.debts, (d.debtor, d.creditor) ∈ thm2Digraph) ∧
    p.2 = 16

/-- Polynomial-time Boolean recognizer for `Thm2Restriction`. -/
@[expose] def thm2RestrictionBool (p : IDMInstance × ℕ) : Bool :=
  decide (p.1.numNodes = 32) &&
    (p.1.debts.all fun d => thm2Digraph.any fun e => decide (d.debtor = e.1 ∧ d.creditor = e.2)) &&
    decide (p.2 = 16)

theorem thm2RestrictionBool_eq_true_iff (p : IDMInstance × ℕ) :
    thm2RestrictionBool p = true ↔ Thm2Restriction p := by
  unfold thm2RestrictionBool Thm2Restriction
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hn, hdeb⟩, hk⟩
    refine ⟨hn, fun d hd => ?_, hk⟩
    obtain ⟨e, he, h1, h2⟩ := hdeb d hd
    rwa [h1, h2]
  · rintro ⟨hn, hdeb, hk⟩
    exact ⟨⟨hn, fun d hd => ⟨(d.debtor, d.creditor), hdeb d hd, rfl, rfl⟩⟩, hk⟩

theorem computableInPolyTime_thm2RestrictionBool :
    ComputableInPolyTime thm2RestrictionBool encIDMBound encBool := by
  unfold thm2RestrictionBool
  have hI : ComputableInPolyTime (fun p : IDMInstance × ℕ => p.1) encIDMBound encIDM :=
    fst encIDM encNat
  have hk : ComputableInPolyTime (fun p : IDMInstance × ℕ => p.2) encIDMBound encNat :=
    snd encIDM encNat
  have h1 : ComputableInPolyTime (fun p : IDMInstance × ℕ => decide (p.1.numNodes = 32))
      encIDMBound encBool :=
    (show ComputableInPolyTime (fun n : ℕ => decide (n = 32)) encNat encBool by fun_prop).comp
      (encIDM_numNodes_polyTime hI)
  have h2 : ComputableInPolyTime
      (fun p : IDMInstance × ℕ =>
        p.1.debts.all fun d => thm2Digraph.any fun e => decide (d.debtor = e.1 ∧ d.creditor = e.2))
      encIDMBound encBool := by
    refine ComputableInPolyTime.allWithInput (encIDM_debts_polyTime hI) ?_
    have hconst : ComputableInPolyTime (fun _ : (IDMInstance × ℕ) × Debt => thm2Digraph)
        (encPair encIDMBound encDebt) (encList (encPair encNat encNat)) := const thm2Digraph
    refine ComputableInPolyTime.anyWithInput hconst ?_
    let encQ := encPair (encPair encIDMBound encDebt) (encPair encNat encNat)
    have hd : ComputableInPolyTime (fun q : ((IDMInstance × ℕ) × Debt) × (ℕ × ℕ) => q.1.2)
        encQ encDebt := (snd encIDMBound encDebt).comp (fst _ _)
    have he1 : ComputableInPolyTime (fun q : ((IDMInstance × ℕ) × Debt) × (ℕ × ℕ) => q.2.1)
        encQ encNat := (fst encNat encNat).comp (snd _ _)
    have he2 : ComputableInPolyTime (fun q : ((IDMInstance × ℕ) × Debt) × (ℕ × ℕ) => q.2.2)
        encQ encNat := (snd encNat encNat).comp (snd _ _)
    have hc1 : ComputableInPolyTime
        (fun q : ((IDMInstance × ℕ) × Debt) × (ℕ × ℕ) => decide (q.1.2.debtor = q.2.1))
        encQ encBool :=
      (show ComputableInPolyTime (fun r : ℕ × ℕ => decide (r.1 = r.2))
        (encPair encNat encNat) encBool by fun_prop).comp ((encDebt_debtor_polyTime hd).prod he1)
    have hc2 : ComputableInPolyTime
        (fun q : ((IDMInstance × ℕ) × Debt) × (ℕ × ℕ) => decide (q.1.2.creditor = q.2.2))
        encQ encBool :=
      (show ComputableInPolyTime (fun r : ℕ × ℕ => decide (r.1 = r.2))
        (encPair encNat encNat) encBool by fun_prop).comp ((encDebt_creditor_polyTime hd).prod he2)
    have hboth := (hc1.prod hc2).trans
      (show ComputableInPolyTime (fun r : Bool × Bool => r.1 && r.2)
        (encPair encBool encBool) encBool by fun_prop)
    rwa [show (fun q : ((IDMInstance × ℕ) × Debt) × (ℕ × ℕ) =>
          decide (q.1.2.debtor = q.2.1) && decide (q.1.2.creditor = q.2.2)) =
        (fun q => decide (q.1.2.debtor = q.2.1 ∧ q.1.2.creditor = q.2.2)) from
      funext fun q => by simp] at hboth
  have h3 : ComputableInPolyTime (fun p : IDMInstance × ℕ => decide (p.2 = 16))
      encIDMBound encBool :=
    (show ComputableInPolyTime (fun n : ℕ => decide (n = 16)) encNat encBool by fun_prop).comp hk
  have hand : ComputableInPolyTime (fun r : Bool × Bool => r.1 && r.2)
      (encPair encBool encBool) encBool := by fun_prop
  exact (((h1.prod h2).trans hand).prod h3).trans hand

theorem thm2_mem_NP (variant : PaymentVariant) :
    BankruptcyMinimization variant ∩ {p | Thm2Restriction p} ∈ NP encIDMBound := by
  obtain ⟨p, V, hV, hmem⟩ := bankruptcyMinimization_mem_NP variant
  have hV' : ComputableInPolyTime
      (fun x : (IDMInstance × ℕ) × List Bool => thm2RestrictionBool x.1 && V x)
      (encPair encIDMBound encBits) encBool :=
    ((computableInPolyTime_thm2RestrictionBool.comp (fst encIDMBound encBits)).prod hV).trans
      (show ComputableInPolyTime (fun r : Bool × Bool => r.1 && r.2)
        (encPair encBool encBool) encBool by fun_prop)
  refine ⟨p, _, hV', ?_⟩
  intro a
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Bool.and_eq_true,
    thm2RestrictionBool_eq_true_iff,
    hmem a]
  constructor
  · rintro ⟨⟨w, hwl, hVw⟩, hR⟩; exact ⟨w, hwl, hR, hVw⟩
  · rintro ⟨w, hwl, hR, hVw⟩; exact ⟨⟨w, hwl, hVw⟩, hR⟩

/-! ### AoN Reduction on `(thm2Digraph, k = 16)` via Partition Path + 16 Acyclic Bankrupt Nodes -/

/-- The 16 acyclic forced-bankrupt unit debts in `thm2Digraph` disjoint from `{0, 2, 3, 4}`.
Every debtor has initial asset `0` and all 16 arcs strictly increase rank into `{1, 31}`. -/
@[expose] def thm2AoNForcedDebts : List Debt :=
  [ ⟨5, 1, 1, 1, 1⟩, ⟨9, 1, 1, 1, 1⟩, ⟨14, 1, 1, 1, 1⟩, ⟨8, 14, 1, 1, 1⟩,
    ⟨7, 8, 1, 1, 1⟩, ⟨6, 7, 1, 1, 1⟩, ⟨13, 8, 1, 1, 1⟩, ⟨17, 31, 1, 1, 1⟩,
    ⟨16, 17, 1, 1, 1⟩, ⟨15, 16, 1, 1, 1⟩, ⟨18, 1, 1, 1, 1⟩, ⟨22, 1, 1, 1, 1⟩,
    ⟨27, 1, 1, 1, 1⟩, ⟨21, 27, 1, 1, 1⟩, ⟨30, 31, 1, 1, 1⟩, ⟨29, 30, 1, 1, 1⟩ ]

/-- The 16 debtors of `thm2AoNForcedDebts`. -/
@[expose] def thm2AoNForcedDebtors : List ℕ :=
  [5, 9, 14, 8, 7, 6, 13, 17, 16, 15, 18, 22, 27, 21, 30, 29]

/-- Normalize a `Partition` instance `ds` to a nonempty list of positive integers with even sum
(preserving membership in `Partition`). -/
@[expose] def normalizePartition (ds : List ℕ) : List ℕ :=
  let ds₀ := ds.filter fun x => decide (x ≠ 0)
  if ds₀.isEmpty then [1, 1]
  else if ds₀.sum % 2 = 0 then ds₀
  else [1, 3]

private lemma sum_filter_ne_zero' (ds : List ℕ) :
    (ds.filter fun x => decide (x ≠ 0)).sum = ds.sum := by
  induction ds with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons]
    by_cases ha : a = 0
    · subst ha; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.sum_cons, zero_add, ih]
    · simp only [ha, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.sum_cons, ih]

theorem normalizePartition_mem_iff (ds : List ℕ) :
    normalizePartition ds ∈ Partition ↔ ds ∈ Partition := by
  have hfilt : (ds.filter fun x => decide (x ≠ 0)) ∈ Partition ↔ ds ∈ Partition := by
    rw [mem_Partition_iff_sublist, mem_Partition_iff_sublist, sum_filter_ne_zero']
    constructor
    · rintro ⟨s, hs, h2⟩; exact ⟨s, hs.trans (List.filter_sublist), h2⟩
    · rintro ⟨s, hs, h2⟩
      exact ⟨s.filter fun x => decide (x ≠ 0), hs.filter _, by rw [sum_filter_ne_zero', h2]⟩
  rw [← hfilt]
  set ds₀ := ds.filter fun x => decide (x ≠ 0)
  unfold normalizePartition
  change (if ds₀.isEmpty then [1, 1] else if ds₀.sum % 2 = 0 then ds₀ else [1, 3]) ∈ Partition ↔
    ds₀ ∈ Partition
  split_ifs with h0 hev
  · have hnil : ds₀ = [] := by simpa using h0
    rw [hnil]
    constructor <;> intro _ <;> rw [mem_Partition_iff_sublist]
    · exact ⟨[], List.Sublist.slnil, by simp⟩
    · exact ⟨[1], List.Sublist.cons_cons 1 (List.Sublist.cons 1 List.Sublist.slnil), by simp⟩
  · rfl
  · constructor
    · intro h13
      rw [mem_Partition_iff_sublist] at h13
      rcases h13 with ⟨s, hs, h2⟩
      cases hs with
      | cons _ hs1 =>
        cases hs1 with
        | cons _ hs2 => cases hs2; simp at h2
        | cons_cons _ hs2 => cases hs2; simp at h2
      | cons_cons _ hs1 =>
        cases hs1 with
        | cons _ hs2 => cases hs2; simp at h2
        | cons_cons _ hs2 => cases hs2; simp at h2
    · intro hp
      rw [mem_Partition_iff_sublist] at hp
      rcases hp with ⟨s, _, h2⟩
      omega

theorem normalizePartition_valid (ds : List ℕ) :
    (normalizePartition ds) ≠ [] ∧ (normalizePartition ds).sum % 2 = 0 ∧
      ∀ a ∈ normalizePartition ds, 1 ≤ a := by
  unfold normalizePartition
  dsimp only
  split_ifs with h0 hev
  · exact ⟨by decide, by decide, by decide⟩
  · refine ⟨by simpa using h0, hev, fun a ha => ?_⟩
    have := (List.mem_filter.mp ha).2
    simp only [decide_eq_true_eq] at this
    omega
  · exact ⟨by decide, by decide, by decide⟩

/-- Reduction from `Partition` to `BankruptcyMinimization .AoN` restricted to
`(thm2Digraph, k = 16)`: embeds the Figure 12 4-node Partition path on `0 → 2 → 3 → 4` together
with the 16 acyclic forced-bankrupt edges `thm2AoNForcedDebts`. -/
@[expose] def thm2AoNRed (ds : List ℕ) : IDMInstance × ℕ :=
  let ds' := normalizePartition ds
  let K := ds'.sum / 2
  let pathDebts : List Debt :=
    [⟨0, 2, K, 1, 1⟩, ⟨0, 2, K, 2, 2⟩] ++
    (ds'.map fun a => (⟨2, 3, a, 1, 2⟩ : Debt)) ++
    [⟨3, 4, K, 1, 1⟩, ⟨3, 4, K, 2, 2⟩]
  (⟨32, pathDebts ++ thm2AoNForcedDebts, (2 * K) :: List.replicate 31 0⟩, 16)

theorem thm2AoNRed_isWellFormed (ds : List ℕ) : (thm2AoNRed ds).1.IsWellFormed := by
  obtain ⟨hne, hev, hpos⟩ := normalizePartition_valid ds
  set ds' := normalizePartition ds
  have hKpos : 1 ≤ ds'.sum / 2 := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil ds' hne
    have ha1 := hpos a ha
    have hsum : a ≤ ds'.sum := List.le_sum_of_mem ha
    omega
  refine ⟨by simp [thm2AoNRed], ?_⟩
  intro d hd
  simp only [thm2AoNRed, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hd
  rcases hd with (((rfl | rfl) | ⟨a, ha, rfl⟩) | (rfl | rfl)) | hf
  · exact ⟨by simp [thm2AoNRed], by simp [thm2AoNRed], hKpos, by simp, by simp⟩
  · exact ⟨by simp [thm2AoNRed], by simp [thm2AoNRed], hKpos, by simp, by simp⟩
  · exact ⟨by simp [thm2AoNRed], by simp [thm2AoNRed], hpos a ha, by simp, by simp⟩
  · exact ⟨by simp [thm2AoNRed], by simp [thm2AoNRed], hKpos, by simp, by simp⟩
  · exact ⟨by simp [thm2AoNRed], by simp [thm2AoNRed], hKpos, by simp, by simp⟩
  · simp only [thm2AoNForcedDebts, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;>
      exact ⟨by simp [thm2AoNRed], by simp [thm2AoNRed], by simp, by simp, by simp⟩

theorem thm2AoNRed_restriction (ds : List ℕ) : Thm2Restriction (thm2AoNRed ds) := by
  refine ⟨rfl, fun d hd => ?_, rfl⟩
  simp only [thm2AoNRed, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hd
  rcases hd with (((rfl | rfl) | ⟨_, _, rfl⟩) | (rfl | rfl)) | hf
  · change (0, 2) ∈ thm2Digraph; decide
  · change (0, 2) ∈ thm2Digraph; decide
  · change (2, 3) ∈ thm2Digraph; decide
  · change (3, 4) ∈ thm2Digraph; decide
  · change (3, 4) ∈ thm2Digraph; decide
  · simp only [thm2AoNForcedDebts, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> decide

private lemma thm2AoNRed_lifetime (ds : List ℕ) : (thm2AoNRed ds).1.lifetime = 2 := by
  set I := (thm2AoNRed ds).1
  have hge : 2 ≤ I.lifetime := by
    have hmem : (⟨0, 2, (normalizePartition ds).sum / 2, 2, 2⟩ : Debt) ∈ I.debts := by
      simp [I, thm2AoNRed]
    exact I.le_lifetime_of_mem hmem
  have hle : I.lifetime ≤ 2 := by
    dsimp only [IDMInstance.lifetime_eq]
    suffices ∀ (L : List Debt) (acc : ℕ), acc ≤ 2 → (∀ d ∈ L, d.deadline ≤ 2) →
        L.foldl (fun a d => max a d.deadline) acc ≤ 2 by
      refine this I.debts 0 (by omega) fun d hd => ?_
      simp only [I, thm2AoNRed, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at hd
      rcases hd with (((rfl | rfl) | ⟨_, _, rfl⟩) | (rfl | rfl)) | hf
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · simp only [thm2AoNForcedDebts, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl <;> (dsimp only; omega)
    intro L
    induction L with
    | nil => intro acc h _; exact h
    | cons d l ih =>
      intro acc hacc hd
      exact ih (max acc d.deadline) (max_le hacc (hd d List.mem_cons_self))
        fun x hx => hd x (List.mem_cons_of_mem _ hx)
  omega

private lemma thm2AoN_forced_rank_lt :
    let rk : ℕ → ℕ := fun v =>
      if v = 6 then 0 else if v = 7 ∨ v = 13 then 1 else if v = 8 ∨ v = 21 ∨ v = 15 then 2
      else if v = 5 ∨ v = 9 ∨ v = 14 ∨ v = 18 ∨ v = 22 ∨ v = 27 ∨ v = 16 ∨ v = 29 then 3
      else if v = 17 ∨ v = 30 then 4 else 5
    ∀ d ∈ thm2AoNForcedDebts, rk d.debtor < rk d.creditor := by
  decide

private lemma thm2AoN_forced_all_bankrupt (ds : List ℕ) {σ : Schedule}
    (hval : (thm2AoNRed ds).1.IsValidSchedule .AoN σ) :
    ∀ v ∈ thm2AoNForcedDebtors, (thm2AoNRed ds).1.IsBankrupt σ v := by
  set I := (thm2AoNRed ds).1
  have hlife : I.lifetime = 2 := thm2AoNRed_lifetime ds
  let rk : ℕ → ℕ := fun v =>
    if v = 6 then 0 else if v = 7 ∨ v = 13 then 1 else if v = 8 ∨ v = 21 ∨ v = 15 then 2
    else if v = 5 ∨ v = 9 ∨ v = 14 ∨ v = 18 ∨ v = 22 ∨ v = 27 ∨ v = 16 ∨ v = 29 then 3
    else if v = 17 ∨ v = 30 then 4 else 5
  have hno_path_into : ∀ d ∈ I.debts, d.creditor ∈ thm2AoNForcedDebtors →
      d ∈ thm2AoNForcedDebts ∧ d.debtor ∈ thm2AoNForcedDebtors := by
    intro d hd hcr
    simp only [I, thm2AoNRed, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hd
    rcases hd with (((rfl | rfl) | ⟨_, _, rfl⟩) | (rfl | rfl)) | hf
    · simp [thm2AoNForcedDebtors] at hcr
    · simp [thm2AoNForcedDebtors] at hcr
    · simp [thm2AoNForcedDebtors] at hcr
    · simp [thm2AoNForcedDebtors] at hcr
    · simp [thm2AoNForcedDebtors] at hcr
    · refine ⟨hf, ?_⟩
      simp only [thm2AoNForcedDebts, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> decide
  have hstep_out0 : ∀ v ∈ thm2AoNForcedDebtors, I.incoming σ v 1 = 0 →
      ∀ e : Fin I.debts.length, I.debts[e].debtor = v → σ e.1 1 = 0 := by
    intro v hv hin0 e hdeb
    have hv_lt : v < I.numNodes := by
      simp only [thm2AoNForcedDebtors, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> simp [I, thm2AoNRed]
    have hinit0 : I.initAsset v = 0 := by
      simp only [thm2AoNForcedDebtors, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> simp [IDMInstance.initAsset_eq, I, thm2AoNRed]
    have hcash := hval.2.1 v hv_lt 1 (by omega)
    dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq] at hcash
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    rw [hIcc1, Finset.sum_singleton, add_zero, hinit0, hin0] at hcash
    have hle : σ e.1 1 ≤ I.outgoing σ v 1 := by
      dsimp only [IDMInstance.outgoing_eq]
      have hterm : (if I.debts[e].debtor = v then σ e.1 1 else 0) = σ e.1 1 := by
        simp only [hdeb, ↓reduceIte]
      rw [← hterm]
      exact Finset.single_le_sum (f := fun e' : Fin I.debts.length =>
        if I.debts[e'].debtor = v then σ e'.1 1 else 0) (fun e' _ => by
        split_ifs
        · exact hval.1.nonneg e' le_rfl (by omega)
        · exact le_rfl) (Finset.mem_univ e)
    have hnn := hval.1.nonneg e le_rfl (by omega)
    norm_num at hcash; linarith
  have hout0 : ∀ k, ∀ v ∈ thm2AoNForcedDebtors, rk v ≤ k →
      ∀ e : Fin I.debts.length, I.debts[e].debtor = v → σ e.1 1 = 0 := by
    intro k
    induction k with
    | zero =>
      intro v hv hrk
      apply hstep_out0 v hv
      dsimp only [IDMInstance.incoming_eq]
      apply Finset.sum_eq_zero; intro e _
      split_ifs with hcr
      · exfalso
        obtain ⟨hf, _⟩ := hno_path_into _ (List.getElem_mem e.2) (hcr ▸ hv)
        have hlt : rk I.debts[e].debtor < rk v := hcr ▸ thm2AoN_forced_rank_lt _ hf
        omega
      · rfl
    | succ k ih =>
      intro v hv hrk
      apply hstep_out0 v hv
      dsimp only [IDMInstance.incoming_eq]
      apply Finset.sum_eq_zero; intro e _
      split_ifs with hcr
      · obtain ⟨hf, hdeb_mem⟩ := hno_path_into _ (List.getElem_mem e.2) (hcr ▸ hv)
        have hlt : rk I.debts[e].debtor < rk v := hcr ▸ thm2AoN_forced_rank_lt _ hf
        exact ih I.debts[e].debtor hdeb_mem (by omega) e rfl
      · rfl
  intro v hv
  have hex_all : ∀ u ∈ thm2AoNForcedDebtors,
      ∃ d ∈ thm2AoNForcedDebts, d.debtor = u ∧ d.amount = 1 ∧ d.deadline = 1 := by decide
  obtain ⟨d, hd, hdeb, hamt, hdl⟩ := hex_all v hv
  have hdI : d ∈ I.debts := by simp only [I, thm2AoNRed, List.mem_append]; right; exact hd
  obtain ⟨e, he⟩ := List.mem_iff_getElem.mp hdI
  have hzero := hout0 5 v hv (by dsimp only [rk]; split_ifs <;> omega) ⟨e, he.1⟩
    (by simp [he.2, hdeb])
  refine ⟨1, ⟨e, he.1⟩, by simp [he.2, hdeb], by simp [he.2, hdl], by omega, ?_⟩
  dsimp only [IDMInstance.paidBy_eq]
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  rw [hIcc1, Finset.sum_singleton, hzero]
  simp [he.2, hamt]

private lemma thm2AoNRed_debt_at (ds : List ℕ) {ds' : List ℕ} {K : ℕ} {I : IDMInstance}
    (hds' : ds' = normalizePartition ds := by rfl)
    (hK : K = ds'.sum / 2 := by rfl)
    (hI : I = (thm2AoNRed ds).1 := by rfl) :
    ∀ e : Fin I.debts.length,
      (e.1 = 0 → I.debts[e] = ⟨0, 2, K, 1, 1⟩) ∧
      (e.1 = 1 → I.debts[e] = ⟨0, 2, K, 2, 2⟩) ∧
      (∀ h1 : 2 ≤ e.1, ∀ h2 : e.1 < 2 + ds'.length,
        I.debts[e] = ⟨2, 3, ds'[e.1 - 2]'(by omega), 1, 2⟩) ∧
      (e.1 = 2 + ds'.length → I.debts[e] = ⟨3, 4, K, 1, 1⟩) ∧
      (e.1 = 3 + ds'.length → I.debts[e] = ⟨3, 4, K, 2, 2⟩) ∧
      (4 + ds'.length ≤ e.1 → I.debts[e] ∈ thm2AoNForcedDebts) := by
  subst hI; subst hK; subst hds'
  set ds' := normalizePartition ds
  set K := ds'.sum / 2
  set I := (thm2AoNRed ds).1
  intro e
  have hsplit : I.debts = ([⟨0, 2, K, 1, 1⟩, ⟨0, 2, K, 2, 2⟩] ++
      (ds'.map fun a => (⟨2, 3, a, 1, 2⟩ : Debt))) ++
      ([⟨3, 4, K, 1, 1⟩, ⟨3, 4, K, 2, 2⟩] ++ thm2AoNForcedDebts) := by
    simp [I, thm2AoNRed, List.append_assoc, ds', K]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; rw [Fin.getElem_fin]; simp only [hsplit, h0]; rfl
  · intro h1; rw [Fin.getElem_fin]; simp only [hsplit, h1]; rfl
  · intro h1 h2; rw [Fin.getElem_fin]; simp only [hsplit]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp
  · intro h3; rw [Fin.getElem_fin]; simp only [hsplit]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, h3]
    simp
  · intro h4; rw [Fin.getElem_fin]; simp only [hsplit]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, h4]
    have h1 : 3 + ds'.length - (0 + 1 + 1 + ds'.length) = 1 := by omega
    simp [h1]
  · intro hge
    have hsplit2 : I.debts = ([⟨0, 2, K, 1, 1⟩, ⟨0, 2, K, 2, 2⟩] ++
        (ds'.map fun a => (⟨2, 3, a, 1, 2⟩ : Debt)) ++
        [⟨3, 4, K, 1, 1⟩, ⟨3, 4, K, 2, 2⟩]) ++ thm2AoNForcedDebts := by
      simp [I, thm2AoNRed, List.append_assoc, ds', K]
    rw [Fin.getElem_fin]; simp only [hsplit2]
    rw [List.getElem_append_right (by simp; omega)]
    have he2 := e.2
    simp only [I, thm2AoNRed, thm2AoNForcedDebts, List.length_append, List.length_cons,
      List.length_nil, List.length_map] at he2
    have hlen_ds : (normalizePartition ds).length = ds'.length := rfl
    exact List.getElem_mem (by
      simp only [thm2AoNForcedDebts, List.length_append, List.length_cons, List.length_nil,
        List.length_map]; omega)

private lemma thm2AoNRed_sound (ds : List ℕ) :
    thm2AoNRed ds ∈ BankruptcyMinimization .AoN → normalizePartition ds ∈ Partition := by
  obtain ⟨hne, hev, hpos⟩ := normalizePartition_valid ds
  set ds' := normalizePartition ds
  set K := ds'.sum / 2
  have h2K : 2 * K = ds'.sum := by omega
  have hKpos : 1 ≤ K := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil ds' hne
    have := hpos a ha
    have := List.le_sum_of_mem ha
    omega
  set I := (thm2AoNRed ds).1
  have hwf := thm2AoNRed_isWellFormed ds
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hlife : I.lifetime = 2 := thm2AoNRed_lifetime ds
  have hlen_I : I.debts.length = 4 + ds'.length + 16 := by
    simp [I, thm2AoNRed, thm2AoNForcedDebts, ds']; omega
  have hdebt_at := thm2AoNRed_debt_at ds (ds' := ds') (K := K) (I := I)
  -- Soundness: `≤ 16` bankruptcies means none of `{0, 2, 3, 4}` is bankrupt,
  -- forcing `ds' ∈ Partition`.
  · rintro ⟨_, σ, hval, hcnt⟩
    have hforced := thm2AoN_forced_all_bankrupt ds hval
    change I.IsValidSchedule .AoN σ at hval
    classical
    rw [IDMInstance.bankruptcyCount_eq_card] at hcnt
    have hcnt' : ((Finset.range I.numNodes).filter (I.IsBankrupt σ)).card ≤ 16 := hcnt
    have hF_sub : thm2AoNForcedDebtors.toFinset ⊆ (Finset.range I.numNodes).filter (I.IsBankrupt σ)
      := by
      intro v hv
      have hv' := List.mem_toFinset.mp hv
      have hv32 : v < 32 := by
        simp only [thm2AoNForcedDebtors, List.mem_cons, List.not_mem_nil, or_false] at hv'
        rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl <;> omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv32, hforced v hv'⟩
    have hF_card : thm2AoNForcedDebtors.toFinset.card = 16 := by decide
    have hB_eq : thm2AoNForcedDebtors.toFinset =
      (Finset.range I.numNodes).filter (I.IsBankrupt σ) :=
      Finset.eq_of_subset_of_card_le hF_sub (by omega)
    have hnb : ∀ v ∈ ([0, 2, 3] : List ℕ), ¬ I.IsBankrupt σ v := by
      intro v hv hb
      have hv32 : v < I.numNodes := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl <;> simp [I, thm2AoNRed]
      have hmem : v ∈ thm2AoNForcedDebtors.toFinset := by
        rw [hB_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv32, hb⟩
      have hmem' := List.mem_toFinset.mp hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> simp [thm2AoNForcedDebtors] at hmem'
    -- Node 3 (`w`) is not bankrupt, so its `K@1` debt to 4 is paid at `t = 1`!
    have h3_in_ge : (K : ℚ) ≤ I.incoming σ 3 1 := by
      let e3 : Fin I.debts.length := ⟨2 + ds'.length, by omega⟩
      have he3 : I.debts[e3] = ⟨3, 4, K, 1, 1⟩ := (hdebt_at e3).2.2.2.1 rfl
      have hpay : (K : ℚ) ≤ σ e3.1 1 := by
        by_contra hlt; push Not at hlt
        apply hnb 3 (by simp)
        refine ⟨1, e3, by simp [he3], by simp [he3], by omega, ?_⟩
        dsimp only [IDMInstance.paidBy_eq]; rw [hIcc1, Finset.sum_singleton]; simpa [he3] using hlt
      have hcash := hval.2.1 3 (by simp [I, thm2AoNRed]) 1 (by omega)
      dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq] at hcash
      rw [hIcc1, Finset.sum_singleton, add_zero] at hcash
      have hinit : I.initAsset 3 = 0 := by simp [IDMInstance.initAsset_eq, I, thm2AoNRed]
      have hout : (K : ℚ) ≤ I.outgoing σ 3 1 := by
        dsimp only [IDMInstance.outgoing_eq]
        have hterm : (if I.debts[e3].debtor = 3 then σ e3.1 1 else 0) = σ e3.1 1 := by simp [he3]
        calc (K : ℚ) ≤ σ e3.1 1 := hpay
          _ = (if I.debts[e3].debtor = 3 then σ e3.1 1 else 0) := hterm.symm
          _ ≤ ∑ e' : Fin I.debts.length, if I.debts[e'].debtor = 3 then σ e'.1 1 else 0 :=
            Finset.single_le_sum (f := fun e' : Fin I.debts.length =>
              if I.debts[e'].debtor = 3 then σ e'.1 1 else 0) (fun e' _ => by
              split_ifs
              · exact hval.1.nonneg e' le_rfl (by omega)
              · exact le_rfl) (Finset.mem_univ e3)
      rw [hinit] at hcash; norm_num at hcash; linarith
    -- Node 2 (`v`) only receives `K@1` from 0 at `t = 1`!
    have h2_in_le : I.incoming σ 2 1 ≤ (K : ℚ) := by
      dsimp only [IDMInstance.incoming_eq]
      let e0 : Fin I.debts.length := ⟨0, by omega⟩
      have he0 : I.debts[e0] = ⟨0, 2, K, 1, 1⟩ := (hdebt_at e0).1 rfl
      have hother : ∀ e : Fin I.debts.length, e ≠ e0 →
          (if I.debts[e].creditor = 2 then σ e.1 1 else 0) = 0 := by
        intro e hne
        split_ifs with hcr
        · have hne0 : e.1 ≠ 0 := fun h0 => hne (Fin.ext h0)
          by_cases h1 : e.1 = 1
          · have hd := (hdebt_at e).2.1 h1
            exact hval.2.2.2.1 e 1 le_rfl (by rw [hd]; dsimp only; omega)
          · exfalso
            by_cases h2 : e.1 < 2 + ds'.length
            · have hd := (hdebt_at e).2.2.1 (by omega) h2; rw [hd] at hcr; simp at hcr
            · by_cases h3 : e.1 = 2 + ds'.length
              · have hd := (hdebt_at e).2.2.2.1 h3; rw [hd] at hcr; simp at hcr
              · by_cases h4 : e.1 = 3 + ds'.length
                · have hd := (hdebt_at e).2.2.2.2.1 h4; rw [hd] at hcr; simp at hcr
                · have hf := (hdebt_at e).2.2.2.2.2 (by omega)
                  have : ∀ d ∈ thm2AoNForcedDebts, d.creditor ≠ 2 := by decide
                  exact this _ hf hcr
        · rfl
      rw [Finset.sum_eq_single e0 (fun e _ hne => hother e hne) (by simp)]
      simp only [he0, ↓reduceIte]
      have htp := hval.2.2.1 e0
      dsimp only [IDMInstance.totalPaid_eq, IDMInstance.paidBy_eq] at htp
      rw [hlife, hIcc2, Finset.sum_pair (by omega)] at htp
      have hnn2 : 0 ≤ σ e0.1 2 := hval.1.nonneg e0 (by omega) (by omega)
      rw [he0] at htp; dsimp only at htp
      linarith
    -- Every edge entering 3 is one of `ds'.map (fun a => ⟨2, 3, a, 1, 2⟩)`, so `incoming σ 3 1 =
    -- outgoing σ 2 1`!
    have h3_in_eq_2_out : I.incoming σ 3 1 = I.outgoing σ 2 1 := by
      dsimp only [IDMInstance.incoming_eq, IDMInstance.outgoing_eq]
      apply Finset.sum_congr rfl; intro e _
      by_cases h0 : e.1 = 0
      · rw [(hdebt_at e).1 h0]; simp
      · by_cases h1 : e.1 = 1
        · rw [(hdebt_at e).2.1 h1]; simp
        · by_cases h2 : e.1 < 2 + ds'.length
          · rw [(hdebt_at e).2.2.1 (by omega) h2]; simp
          · by_cases h3 : e.1 = 2 + ds'.length
            · rw [(hdebt_at e).2.2.2.1 h3]; simp
            · by_cases h4 : e.1 = 3 + ds'.length
              · rw [(hdebt_at e).2.2.2.2.1 h4]; simp
              · have hf := (hdebt_at e).2.2.2.2.2 (by omega)
                have hne2 : I.debts[e].debtor ≠ 2 :=
                  (show ∀ d ∈ thm2AoNForcedDebts, d.debtor ≠ 2 by decide) _ hf
                have hne3 : I.debts[e].creditor ≠ 3 :=
                  (show ∀ d ∈ thm2AoNForcedDebts, d.creditor ≠ 3 by decide) _ hf
                simp only [hne2, hne3, ↓reduceIte]
    have h2_out_le : I.outgoing σ 2 1 ≤ (K : ℚ) := by
      have hcash := hval.2.1 2 (by simp [I, thm2AoNRed]) 1 (by omega)
      dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq] at hcash
      rw [hIcc1, Finset.sum_singleton, add_zero] at hcash
      have hinit : I.initAsset 2 = 0 := by simp [IDMInstance.initAsset_eq, I, thm2AoNRed]
      rw [hinit] at hcash; norm_num at hcash; linarith
    have hsum_K : I.outgoing σ 2 1 = (K : ℚ) := by linarith
    let pick : Fin ds'.length → Bool := fun i => decide (σ (2 + i.1) 1 = (ds'[i] : ℚ))
    have hsum_pick : (∑ i : Fin ds'.length, if pick i then ds'[i] else 0) = K := by
      have hq : ((∑ i : Fin ds'.length, if pick i then ds'[i] else 0 : ℕ) : ℚ) = (K : ℚ) := by
        rw [← hsum_K]
        dsimp only [IDMInstance.outgoing_eq]
        rw [Nat.cast_sum]
        have hpart :
            (∑ e : Fin I.debts.length, if I.debts[e].debtor = 2 then σ e.1 1 else 0) =
              ∑ i : Fin ds'.length, σ (2 + i.1) 1 := by
          let emb : Fin ds'.length ↪ Fin I.debts.length :=
            ⟨fun i => ⟨2 + i.1, by omega⟩, fun i j hij => Fin.ext (by
              have := congrArg Fin.val hij; dsimp only at this; omega)⟩
          have hemb : ∀ i, (emb i).1 = 2 + i.1 := fun _ => rfl
          have hsub : ∀ e : Fin I.debts.length, e ∉ Finset.univ.map emb →
              (if I.debts[e].debtor = 2 then σ e.1 1 else 0) = 0 := by
            intro e hne
            split_ifs with hdeb
            · exfalso
              by_cases h0 : e.1 = 0
              · rw [(hdebt_at e).1 h0] at hdeb; simp at hdeb
              · by_cases h1 : e.1 = 1
                · rw [(hdebt_at e).2.1 h1] at hdeb; simp at hdeb
                · by_cases h2 : e.1 < 2 + ds'.length
                  · apply hne
                    have hge2 : 2 ≤ e.1 := by omega
                    exact Finset.mem_map.mpr ⟨⟨e.1 - 2, by omega⟩, Finset.mem_univ _,
                      Fin.ext (by rw [hemb]; dsimp only; omega)⟩
                  · by_cases h3 : e.1 = 2 + ds'.length
                    · rw [(hdebt_at e).2.2.2.1 h3] at hdeb; simp at hdeb
                    · by_cases h4 : e.1 = 3 + ds'.length
                      · rw [(hdebt_at e).2.2.2.2.1 h4] at hdeb; simp at hdeb
                      · exact (show ∀ d ∈ thm2AoNForcedDebts, d.debtor ≠ 2 by decide) _
                          ((hdebt_at e).2.2.2.2.2 (by omega)) hdeb
            · rfl
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))
            (fun e _ hne => hsub e hne), Finset.sum_map]
          apply Finset.sum_congr rfl; intro i _
          have hd := (hdebt_at (emb i)).2.2.1 (by rw [hemb]; omega) (by rw [hemb]; omega)
          have hdeb2 : I.debts[emb i].debtor = 2 := by rw [hd]
          simp only [hdeb2, ↓reduceIte, hemb]
        rw [hpart]
        apply Finset.sum_congr rfl; intro i _
        let ei : Fin I.debts.length := ⟨2 + i.1, by omega⟩
        have hmv := hval.1 ei 1 le_rfl (by omega)
        have hd := (hdebt_at ei).2.2.1 (by dsimp [ei]; omega) (by dsimp [ei]; omega)
        have hamt : (I.debts[ei].amount : ℚ) = (ds'[i] : ℚ) := by
          rw [hd]; simp [ei]
        rw [hamt] at hmv
        dsimp only [ei] at hmv
        rcases hmv with h0 | ha
        · have hne : σ (2 + i.1) 1 ≠ (ds'[i] : ℚ) := by
            have h1 : 1 ≤ ds'[i] := hpos _ (List.getElem_mem i.2)
            have hq1 : (1 : ℚ) ≤ (ds'[i] : ℚ) := by exact_mod_cast h1
            linarith
          have hpf : pick i = false := by simpa [pick] using hne
          simp [hpf, h0]
        · simp only [pick, decide_eq_true_eq, ha, ↓reduceIte]
      exact_mod_cast hq
    -- Convert `pick : Fin ds'.length → Bool` into a sublist `s <+ ds'` with `2 * s.sum = ds'.sum`!
    rw [mem_Partition_iff_sublist]
    suffices ∀ (L : List ℕ) (p : Fin L.length → Bool),
        ∃ s, List.Sublist s L ∧ s.sum = ∑ i : Fin L.length, if p i then L[i] else 0 by
      obtain ⟨s, hs, hsum⟩ := this ds' pick
      exact ⟨s, hs, by omega⟩
    intro L
    induction L with
    | nil => intro _; exact ⟨[], List.Sublist.slnil, by simp⟩
    | cons a as ih =>
      intro p
      obtain ⟨s, hs, hsum⟩ := ih fun i => p i.succ
      have hstep : (∑ i : Fin (a :: as).length, if p i then (a :: as)[i] else 0) =
          (if p 0 then a else 0) + ∑ i : Fin as.length, if p i.succ then as[i] else 0 := by
        simpa using Fin.sum_univ_succ (fun i : Fin (as.length + 1) =>
          if p i then (a :: as)[i] else 0)
      rw [hstep]
      cases hp0 : p 0
      · exact ⟨s, List.Sublist.cons a hs, by simp [hsum]⟩
      · exact ⟨a :: s, List.Sublist.cons_cons a hs, by simp [hsum]⟩

private lemma thm2AoNRed_complete (ds : List ℕ) :
    normalizePartition ds ∈ Partition → thm2AoNRed ds ∈ BankruptcyMinimization .AoN := by
  obtain ⟨hne, hev, hpos⟩ := normalizePartition_valid ds
  set ds' := normalizePartition ds
  set K := ds'.sum / 2
  have h2K : 2 * K = ds'.sum := by omega
  have hKpos : 1 ≤ K := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil ds' hne
    have := hpos a ha
    have := List.le_sum_of_mem ha
    omega
  set I := (thm2AoNRed ds).1
  have hwf := thm2AoNRed_isWellFormed ds
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hlife : I.lifetime = 2 := thm2AoNRed_lifetime ds
  have hlen_I : I.debts.length = 4 + ds'.length + 16 := by
    simp [I, thm2AoNRed, thm2AoNForcedDebts, ds']; omega
  have hdebt_at := thm2AoNRed_debt_at ds (ds' := ds') (K := K) (I := I)
  -- Completeness: sublist `List.Sublist s ds'` with `2 * s.sum = ds'.sum` gives a valid AoN
  -- schedule with exactly 16 bankruptcies (`thm2AoNForcedDebtors`).
  · rw [mem_Partition_iff_sublist]
    rintro ⟨s, hs, h2s⟩
    have hex_pick : ∀ {L s : List ℕ}, List.Sublist s L →
        ∃ p : Fin L.length → Bool, (∑ i : Fin L.length, if p i then L[i] else 0) = s.sum := by
      intro L s hs
      induction hs with
      | slnil => exact ⟨fun i => i.elim0, by simp⟩
      | cons a _ ih =>
        obtain ⟨p, hp⟩ := ih
        refine ⟨Fin.cons false p, ?_⟩
        simpa [Fin.sum_univ_succ] using hp
      | cons_cons a _ ih =>
        obtain ⟨p, hp⟩ := ih
        refine ⟨Fin.cons true p, ?_⟩
        simpa [Fin.sum_univ_succ] using hp
    obtain ⟨pick, hpick⟩ := hex_pick hs
    have hpick_sum : (∑ i : Fin ds'.length, if pick i then ds'[i] else 0) = K := by omega
    have hpick_compl : (∑ i : Fin ds'.length, if !pick i then ds'[i] else 0) = K := by
      have htot : (∑ i : Fin ds'.length, ds'[i]) = ds'.sum := by
        rw [Fin.sum_univ_def]
        conv_rhs => rw [← List.map_getElem_finRange (l := ds')]
        rfl
      have hsplit : (∑ i : Fin ds'.length, if pick i then ds'[i] else 0) +
          (∑ i : Fin ds'.length, if !pick i then ds'[i] else 0) = ∑ i : Fin ds'.length, ds'[i] := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _; cases pick i <;> simp
      omega
    have hlen_pos : 1 ≤ ds'.length := List.length_pos_of_ne_nil hne
    let σ : Schedule := fun e t =>
      if e = 0 then if t = 1 then (K : ℚ) else 0
      else if e = 1 then if t = 2 then (K : ℚ) else 0
      else if h : e < 2 + ds'.length then
        let i : Fin ds'.length := ⟨e - 2, by omega⟩
        if (pick i ∧ t = 1) ∨ (!pick i ∧ t = 2) then (ds'[i] : ℚ) else 0
      else if e = 2 + ds'.length then if t = 1 then (K : ℚ) else 0
      else if e = 3 + ds'.length then if t = 2 then (K : ℚ) else 0
      else 0
    have hσ0 : ∀ t, σ 0 t = if t = 1 then (K : ℚ) else 0 := fun t => by simp [σ]
    have hσ1 : ∀ t, σ 1 t = if t = 2 then (K : ℚ) else 0 := fun t => by simp [σ]
    have hσ3 : ∀ t, σ (2 + ds'.length) t = if t = 1 then (K : ℚ) else 0 := fun t => by
      simp [σ, show 2 + ds'.length ≠ 1 by omega]
    have hσ4 : ∀ t, σ (3 + ds'.length) t = if t = 2 then (K : ℚ) else 0 := fun t => by
      simp [σ, show 3 + ds'.length ≠ 1 by omega,
        show ¬ (3 + ds'.length < 2 + ds'.length) by omega]
    have hmv : I.MeetsVariant .AoN σ := by
      intro e t _ _
      by_cases h0 : e.1 = 0
      · have hd := (hdebt_at e).1 h0
        rw [hd, h0, hσ0]; split_ifs <;> simp
      · by_cases h1 : e.1 = 1
        · have hd := (hdebt_at e).2.1 h1
          rw [hd, h1, hσ1]; split_ifs <;> simp
        · by_cases h2 : e.1 < 2 + ds'.length
          · have hd := (hdebt_at e).2.2.1 (by omega) h2
            rw [hd]; simp only [σ, h0, h1, h2, ↓reduceIte, ↓reduceDIte]; split_ifs <;> simp
          · by_cases h3 : e.1 = 2 + ds'.length
            · have hd := (hdebt_at e).2.2.2.1 h3
              rw [hd, h3, hσ3]; split_ifs <;> simp
            · by_cases h4 : e.1 = 3 + ds'.length
              · have hd := (hdebt_at e).2.2.2.2.1 h4
                rw [hd, h4, hσ4]; split_ifs <;> simp
              · left; simp only [σ, h0, h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte]
    -- Compute incoming/outgoing for all nodes at t = 1 and t = 2!
    have hlen_ge : 4 + ds'.length ≤ I.debts.length := by omega
    have h23_sum1 : (∑ e : Fin I.debts.length,
        if 2 ≤ e.1 ∧ e.1 < 2 + ds'.length then σ e.1 1 else 0) = (K : ℚ) := by
      let emb : Fin ds'.length ↪ Fin I.debts.length :=
        ⟨fun i => ⟨2 + i.1, by omega⟩, fun i j hij => Fin.ext (by
          have := congrArg Fin.val hij; dsimp only at this; omega)⟩
      have hemb : ∀ i, (emb i).1 = 2 + i.1 := fun _ => rfl
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) (fun e _ hne => by
        split_ifs with hr
        · exfalso; apply hne
          have hge2 : 2 ≤ e.1 := hr.1
          have hlt2 : e.1 < 2 + ds'.length := hr.2
          exact Finset.mem_map.mpr ⟨⟨e.1 - 2, by omega⟩, Finset.mem_univ _,
            Fin.ext (by rw [hemb]; dsimp only; omega)⟩
        · rfl), Finset.sum_map]
      have : (∑ i : Fin ds'.length, if 2 ≤ (emb i).1 ∧
        (emb i).1 < 2 + ds'.length then σ (emb i).1 1 else 0) =
          ((∑ i : Fin ds'.length, if pick i then ds'[i] else 0 : ℕ) : ℚ) := by
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hlt : 2 + i.1 < 2 + ds'.length := by omega
        have hne0 : 2 + i.1 ≠ 0 := by omega
        have hne1 : 2 + i.1 ≠ 1 := by omega
        rw [hemb]
        simp only [le_add_iff_nonneg_right, zero_le, hlt, and_self, ↓reduceIte, σ, hne0, hne1,
          ↓reduceDIte, Nat.add_sub_cancel_left]
        cases pick i <;> simp
      rw [this, hpick_sum]
    have h23_sum2 : (∑ e : Fin I.debts.length,
        if 2 ≤ e.1 ∧ e.1 < 2 + ds'.length then σ e.1 2 else 0) = (K : ℚ) := by
      let emb : Fin ds'.length ↪ Fin I.debts.length :=
        ⟨fun i => ⟨2 + i.1, by omega⟩, fun i j hij => Fin.ext (by
          have := congrArg Fin.val hij; dsimp only at this; omega)⟩
      have hemb : ∀ i, (emb i).1 = 2 + i.1 := fun _ => rfl
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) (fun e _ hne => by
        split_ifs with hr
        · exfalso; apply hne
          have hge2 : 2 ≤ e.1 := hr.1
          have hlt2 : e.1 < 2 + ds'.length := hr.2
          exact Finset.mem_map.mpr ⟨⟨e.1 - 2, by omega⟩, Finset.mem_univ _,
            Fin.ext (by rw [hemb]; dsimp only; omega)⟩
        · rfl), Finset.sum_map]
      have : (∑ i : Fin ds'.length, if 2 ≤ (emb i).1 ∧
        (emb i).1 < 2 + ds'.length then σ (emb i).1 2 else 0) =
          ((∑ i : Fin ds'.length, if !pick i then ds'[i] else 0 : ℕ) : ℚ) := by
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hlt : 2 + i.1 < 2 + ds'.length := by omega
        have hne0 : 2 + i.1 ≠ 0 := by omega
        have hne1 : 2 + i.1 ≠ 1 := by omega
        rw [hemb]
        simp only [le_add_iff_nonneg_right, zero_le, hlt, and_self, ↓reduceIte, σ, hne0, hne1,
          ↓reduceDIte, Nat.add_sub_cancel_left]
        cases pick i <;> simp
      rw [this, hpick_compl]
    have hσ_forced0 : ∀ e : Fin I.debts.length, 4 + ds'.length ≤ e.1 → ∀ t, σ e.1 t = 0 := by
      intro e hge t
      have h0 : e.1 ≠ 0 := by omega
      have h1 : e.1 ≠ 1 := by omega
      have h2 : ¬ e.1 < 2 + ds'.length := by omega
      have h3 : e.1 ≠ 2 + ds'.length := by omega
      have h4 : e.1 ≠ 3 + ds'.length := by omega
      simp [σ, h0, h1, h2, h3, h4]
    have hflow : ∀ v < 32, ∀ t ∈ ({1, 2} : Finset ℕ),
        (v = 0 → I.incoming σ v t = 0 ∧ I.outgoing σ v t = (K : ℚ)) ∧
        (v = 2 → I.incoming σ v t = (K : ℚ) ∧ I.outgoing σ v t = (K : ℚ)) ∧
        (v = 3 → I.incoming σ v t = (K : ℚ) ∧ I.outgoing σ v t = (K : ℚ)) ∧
        (v = 4 → I.incoming σ v t = (K : ℚ) ∧ I.outgoing σ v t = 0) ∧
        (v ≠ 0 ∧ v ≠ 2 ∧ v ≠ 3 ∧ v ≠ 4 → I.incoming σ v t = 0 ∧ I.outgoing σ v t = 0) := by
      intro v _ t ht
      have ht12 : t = 1 ∨ t = 2 := by simpa using ht
      have h0_out : I.outgoing σ 0 t = (K : ℚ) := by
        dsimp only [IDMInstance.outgoing_eq]
        rcases ht12 with rfl | rfl
        · rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · have hd := (hdebt_at ⟨0, by omega⟩).1 rfl; simp [hd, σ]
          · intro e _ hne
            have hne0 : e.1 ≠ 0 := fun h => hne (Fin.ext h)
            by_cases h1 : e.1 = 1
            · simp [σ, h1]
            · by_cases h2 : e.1 < 2 + ds'.length
              · have hd := (hdebt_at e).2.2.1 (by omega) h2
                simp [hd]
              · by_cases h3 : e.1 = 2 + ds'.length
                · have hd := (hdebt_at e).2.2.2.1 h3; simp [hd]
                · by_cases h4 : e.1 = 3 + ds'.length
                  · have hd := (hdebt_at e).2.2.2.2.1 h4; simp [hd]
                  · rw [hσ_forced0 e (by omega)]; simp
          · simp
        · rw [Finset.sum_eq_single ⟨1, by omega⟩]
          · have hd := (hdebt_at ⟨1, by omega⟩).2.1 rfl; simp [hd, σ]
          · intro e _ hne
            have hne1 : e.1 ≠ 1 := fun h => hne (Fin.ext h)
            by_cases h0 : e.1 = 0
            · simp [σ, h0]
            · by_cases h2 : e.1 < 2 + ds'.length
              · have hd := (hdebt_at e).2.2.1 (by omega) h2
                simp [hd]
              · by_cases h3 : e.1 = 2 + ds'.length
                · have hd := (hdebt_at e).2.2.2.1 h3; simp [hd]
                · by_cases h4 : e.1 = 3 + ds'.length
                  · have hd := (hdebt_at e).2.2.2.2.1 h4; simp [hd]
                  · rw [hσ_forced0 e (by omega)]; simp
          · simp
      have h2_in : I.incoming σ 2 t = (K : ℚ) := by
        dsimp only [IDMInstance.incoming_eq]
        rcases ht12 with rfl | rfl
        · rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · have hd := (hdebt_at ⟨0, by omega⟩).1 rfl; simp [hd, σ]
          · intro e _ hne
            have hne0 : e.1 ≠ 0 := fun h => hne (Fin.ext h)
            by_cases h1 : e.1 = 1
            · simp [σ, h1]
            · by_cases h2 : e.1 < 2 + ds'.length
              · have hd := (hdebt_at e).2.2.1 (by omega) h2
                simp [hd]
              · by_cases h3 : e.1 = 2 + ds'.length
                · have hd := (hdebt_at e).2.2.2.1 h3; simp [hd]
                · by_cases h4 : e.1 = 3 + ds'.length
                  · have hd := (hdebt_at e).2.2.2.2.1 h4; simp [hd]
                  · rw [hσ_forced0 e (by omega)]; simp
          · simp
        · rw [Finset.sum_eq_single ⟨1, by omega⟩]
          · have hd := (hdebt_at ⟨1, by omega⟩).2.1 rfl; simp [hd, σ]
          · intro e _ hne
            have hne1 : e.1 ≠ 1 := fun h => hne (Fin.ext h)
            by_cases h0 : e.1 = 0
            · simp [σ, h0]
            · by_cases h2 : e.1 < 2 + ds'.length
              · have hd := (hdebt_at e).2.2.1 (by omega) h2
                simp [hd]
              · by_cases h3 : e.1 = 2 + ds'.length
                · have hd := (hdebt_at e).2.2.2.1 h3; simp [hd]
                · by_cases h4 : e.1 = 3 + ds'.length
                  · have hd := (hdebt_at e).2.2.2.2.1 h4; simp [hd]
                  · rw [hσ_forced0 e (by omega)]; simp
          · simp
      have h2_out : I.outgoing σ 2 t = (K : ℚ) := by
        dsimp only [IDMInstance.outgoing_eq]
        have heq : ∀ e : Fin I.debts.length,
            (if I.debts[e].debtor = 2 then σ e.1 t else 0) =
              if 2 ≤ e.1 ∧ e.1 < 2 + ds'.length then σ e.1 t else 0 := by
          intro e
          by_cases h0 : e.1 = 0
          · have hd := (hdebt_at e).1 h0; simp [hd, h0]
          · by_cases h1 : e.1 = 1
            · have hd := (hdebt_at e).2.1 h1; simp [hd, h1]
            · by_cases h2 : e.1 < 2 + ds'.length
              · have hd := (hdebt_at e).2.2.1 (by omega) h2
                simp [hd, show 2 ≤ e.1 by omega, h2]
              · by_cases h3 : e.1 = 2 + ds'.length
                · have hd := (hdebt_at e).2.2.2.1 h3; simp [hd, h2]
                · by_cases h4 : e.1 = 3 + ds'.length
                  · have hd := (hdebt_at e).2.2.2.2.1 h4; simp [hd, h2]
                  · rw [hσ_forced0 e (by omega)]; simp [h2]
        rw [Finset.sum_congr rfl fun e _ => heq e]
        rcases ht12 with rfl | rfl
        · exact h23_sum1
        · exact h23_sum2
      have h3_in : I.incoming σ 3 t = (K : ℚ) := by
        dsimp only [IDMInstance.incoming_eq]
        have heq : ∀ e : Fin I.debts.length,
            (if I.debts[e].creditor = 3 then σ e.1 t else 0) =
              if 2 ≤ e.1 ∧ e.1 < 2 + ds'.length then σ e.1 t else 0 := by
          intro e
          by_cases h0 : e.1 = 0
          · have hd := (hdebt_at e).1 h0; simp [hd, h0]
          · by_cases h1 : e.1 = 1
            · have hd := (hdebt_at e).2.1 h1; simp [hd, h1]
            · by_cases h2 : e.1 < 2 + ds'.length
              · have hd := (hdebt_at e).2.2.1 (by omega) h2
                simp [hd, show 2 ≤ e.1 by omega, h2]
              · by_cases h3 : e.1 = 2 + ds'.length
                · have hd := (hdebt_at e).2.2.2.1 h3; simp [hd, h2]
                · by_cases h4 : e.1 = 3 + ds'.length
                  · have hd := (hdebt_at e).2.2.2.2.1 h4; simp [hd, h2]
                  · rw [hσ_forced0 e (by omega)]; simp [h2]
        rw [Finset.sum_congr rfl fun e _ => heq e]
        rcases ht12 with rfl | rfl
        · exact h23_sum1
        · exact h23_sum2
      have h3_out : I.outgoing σ 3 t = (K : ℚ) := by
        dsimp only [IDMInstance.outgoing_eq]
        rcases ht12 with rfl | rfl
        · rw [Finset.sum_eq_single ⟨2 + ds'.length, by omega⟩]
          · have hd := (hdebt_at ⟨2 + ds'.length, by omega⟩).2.2.2.1 rfl
            simp only [hd, ↓reduceIte, hσ3]
          · intro e _ hne
            by_cases h0 : e.1 = 0
            · have hd := (hdebt_at e).1 h0; simp [hd]
            · by_cases h1 : e.1 = 1
              · have hd := (hdebt_at e).2.1 h1; simp [hd]
              · by_cases h2 : e.1 < 2 + ds'.length
                · have hd := (hdebt_at e).2.2.1 (by omega) h2; simp [hd]
                · by_cases h3 : e.1 = 2 + ds'.length
                  · exact (hne (Fin.ext h3)).elim
                  · by_cases h4 : e.1 = 3 + ds'.length
                    · rw [h4, hσ4]; simp
                    · rw [hσ_forced0 e (by omega)]; simp
          · simp
        · rw [Finset.sum_eq_single ⟨3 + ds'.length, by omega⟩]
          · have hd := (hdebt_at ⟨3 + ds'.length, by omega⟩).2.2.2.2.1 rfl
            simp only [hd, ↓reduceIte, hσ4]
          · intro e _ hne
            by_cases h0 : e.1 = 0
            · have hd := (hdebt_at e).1 h0; simp [hd]
            · by_cases h1 : e.1 = 1
              · have hd := (hdebt_at e).2.1 h1; simp [hd]
              · by_cases h2 : e.1 < 2 + ds'.length
                · have hd := (hdebt_at e).2.2.1 (by omega) h2; simp [hd]
                · by_cases h3 : e.1 = 2 + ds'.length
                  · rw [h3, hσ3]; simp
                  · by_cases h4 : e.1 = 3 + ds'.length
                    · exact (hne (Fin.ext h4)).elim
                    · rw [hσ_forced0 e (by omega)]; simp
          · simp
      have h4_in : I.incoming σ 4 t = (K : ℚ) := by
        dsimp only [IDMInstance.incoming_eq]
        rcases ht12 with rfl | rfl
        · rw [Finset.sum_eq_single ⟨2 + ds'.length, by omega⟩]
          · have hd := (hdebt_at ⟨2 + ds'.length, by omega⟩).2.2.2.1 rfl
            simp only [hd, ↓reduceIte, hσ3]
          · intro e _ hne
            by_cases h0 : e.1 = 0
            · have hd := (hdebt_at e).1 h0; simp [hd]
            · by_cases h1 : e.1 = 1
              · have hd := (hdebt_at e).2.1 h1; simp [hd]
              · by_cases h2 : e.1 < 2 + ds'.length
                · have hd := (hdebt_at e).2.2.1 (by omega) h2; simp [hd]
                · by_cases h3 : e.1 = 2 + ds'.length
                  · exact (hne (Fin.ext h3)).elim
                  · by_cases h4 : e.1 = 3 + ds'.length
                    · rw [h4, hσ4]; simp
                    · rw [hσ_forced0 e (by omega)]; simp
          · simp
        · rw [Finset.sum_eq_single ⟨3 + ds'.length, by omega⟩]
          · have hd := (hdebt_at ⟨3 + ds'.length, by omega⟩).2.2.2.2.1 rfl
            simp only [hd, ↓reduceIte, hσ4]
          · intro e _ hne
            by_cases h0 : e.1 = 0
            · have hd := (hdebt_at e).1 h0; simp [hd]
            · by_cases h1 : e.1 = 1
              · have hd := (hdebt_at e).2.1 h1; simp [hd]
              · by_cases h2 : e.1 < 2 + ds'.length
                · have hd := (hdebt_at e).2.2.1 (by omega) h2; simp [hd]
                · by_cases h3 : e.1 = 2 + ds'.length
                  · rw [h3, hσ3]; simp
                  · by_cases h4 : e.1 = 3 + ds'.length
                    · exact (hne (Fin.ext h4)).elim
                    · rw [hσ_forced0 e (by omega)]; simp
          · simp
      have hzero_in : ∀ u, u ≠ 2 → u ≠ 3 → u ≠ 4 → I.incoming σ u t = 0 := by
        intro u h2u h3u h4u
        dsimp only [IDMInstance.incoming_eq]
        apply Finset.sum_eq_zero; intro e _
        by_cases h0 : e.1 = 0
        · have hd := (hdebt_at e).1 h0; simp [hd, Ne.symm h2u]
        · by_cases h1 : e.1 = 1
          · have hd := (hdebt_at e).2.1 h1; simp [hd, Ne.symm h2u]
          · by_cases h2 : e.1 < 2 + ds'.length
            · have hd := (hdebt_at e).2.2.1 (by omega) h2; simp [hd, Ne.symm h3u]
            · by_cases h3 : e.1 = 2 + ds'.length
              · have hd := (hdebt_at e).2.2.2.1 h3; simp [hd, Ne.symm h4u]
              · by_cases h4 : e.1 = 3 + ds'.length
                · have hd := (hdebt_at e).2.2.2.2.1 h4; simp [hd, Ne.symm h4u]
                · rw [hσ_forced0 e (by omega)]; simp
      have hzero_out : ∀ u, u ≠ 0 → u ≠ 2 → u ≠ 3 → I.outgoing σ u t = 0 := by
        intro u h0u h2u h3u
        dsimp only [IDMInstance.outgoing_eq]
        apply Finset.sum_eq_zero; intro e _
        by_cases h0 : e.1 = 0
        · have hd := (hdebt_at e).1 h0; simp [hd, Ne.symm h0u]
        · by_cases h1 : e.1 = 1
          · have hd := (hdebt_at e).2.1 h1; simp [hd, Ne.symm h0u]
          · by_cases h2 : e.1 < 2 + ds'.length
            · have hd := (hdebt_at e).2.2.1 (by omega) h2; simp [hd, Ne.symm h2u]
            · by_cases h3 : e.1 = 2 + ds'.length
              · have hd := (hdebt_at e).2.2.2.1 h3; simp [hd, Ne.symm h3u]
              · by_cases h4 : e.1 = 3 + ds'.length
                · have hd := (hdebt_at e).2.2.2.2.1 h4; simp [hd, Ne.symm h3u]
                · rw [hσ_forced0 e (by omega)]; simp
      refine ⟨fun h => h ▸ ⟨hzero_in 0 (by omega) (by omega) (by omega), h0_out⟩,
        fun h => h ▸ ⟨h2_in, h2_out⟩, fun h => h ▸ ⟨h3_in, h3_out⟩,
        fun h => h ▸ ⟨h4_in, hzero_out 4 (by omega) (by omega) (by omega)⟩,
        fun ⟨h0, h2, h3, h4⟩ => ⟨hzero_in v h2 h3 h4, hzero_out v h0 h2 h3⟩⟩
    have hbank_sub : ∀ v < 32, I.IsBankrupt σ v → v ∈ thm2AoNForcedDebtors := by
      intro v _ ⟨t, e, hdeb, hdl, htT, hlt⟩
      rw [hlife] at htT
      by_cases h0 : e.1 = 0
      · have hd := (hdebt_at e).1 h0
        rw [hd] at hdl hlt; dsimp only at hdl hlt
        have ht12 : t = 1 ∨ t = 2 := by omega
        dsimp only [IDMInstance.paidBy_eq] at hlt
        rcases ht12 with rfl | rfl
        · rw [hIcc1, Finset.sum_singleton, h0, hσ0] at hlt; simp at hlt
        · rw [hIcc2, Finset.sum_pair (by omega), h0, hσ0, hσ0] at hlt; simp at hlt
      · by_cases h1 : e.1 = 1
        · have hd := (hdebt_at e).2.1 h1
          rw [hd] at hdl hlt; dsimp only at hdl hlt
          have ht2 : t = 2 := by omega
          subst ht2
          dsimp only [IDMInstance.paidBy_eq] at hlt
          rw [hIcc2, Finset.sum_pair (by omega), h1, hσ1, hσ1] at hlt; simp at hlt
        · by_cases h2 : e.1 < 2 + ds'.length
          · have hd := (hdebt_at e).2.2.1 (by omega) h2
            rw [hd] at hdl hlt; dsimp only at hdl hlt
            have ht2 : t = 2 := by omega
            subst ht2
            dsimp only [IDMInstance.paidBy_eq] at hlt
            rw [hIcc2, Finset.sum_pair (by omega)] at hlt
            simp only [σ, h0, h1, h2, ↓reduceIte, ↓reduceDIte] at hlt
            generalize pick ⟨e.1 - 2, by omega⟩ = pb at hlt
            cases pb <;> simp at hlt
          · by_cases h3 : e.1 = 2 + ds'.length
            · have hd := (hdebt_at e).2.2.2.1 h3
              rw [hd] at hdl hlt; dsimp only at hdl hlt
              have ht12 : t = 1 ∨ t = 2 := by omega
              dsimp only [IDMInstance.paidBy_eq] at hlt
              rcases ht12 with rfl | rfl
              · rw [hIcc1, Finset.sum_singleton, h3, hσ3] at hlt; simp at hlt
              · rw [hIcc2, Finset.sum_pair (by omega), h3, hσ3, hσ3] at hlt; simp at hlt
            · by_cases h4 : e.1 = 3 + ds'.length
              · have hd := (hdebt_at e).2.2.2.2.1 h4
                rw [hd] at hdl hlt; dsimp only at hdl hlt
                have ht2 : t = 2 := by omega
                subst ht2
                dsimp only [IDMInstance.paidBy_eq] at hlt
                rw [hIcc2, Finset.sum_pair (by omega), h4, hσ4, hσ4] at hlt; simp at hlt
              · have hf := (hdebt_at e).2.2.2.2.2 (by omega)
                simp only [thm2AoNForcedDebts, List.mem_cons, List.not_mem_nil, or_false] at hf
                rcases hf with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
                  (rw [h] at hdeb; rw [← hdeb]; decide)
    have hinit_pos : ∀ v < 32, v ≠ 0 → I.initAsset v = 0 := by
      intro v hv32 hne0
      dsimp only [IDMInstance.initAsset_eq]; simp only [I, thm2AoNRed]
      cases v with
      | zero => exact (hne0 rfl).elim
      | succ v' =>
        rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp; omega)]
        have hv31 : v' < 31 := by omega
        interval_cases v' <;> rfl
    have hvalid : I.IsValidSchedule .AoN σ := by
      refine ⟨hmv, ?_, ?_, ?_, ?_⟩
      · intro v hv t ht
        rw [hlife] at ht
        have hv32 : v < 32 := hv
        interval_cases t
        · simp [IDMInstance.cashWithBailout_eq]
        · dsimp only [IDMInstance.cashWithBailout_eq]
          rw [hIcc1, Finset.sum_singleton, add_zero]
          have hf1 := hflow v hv32 1 (by simp)
          by_cases h0 : v = 0
          · subst h0; obtain ⟨h1, h2⟩ := hf1.1 rfl
            have hi : I.initAsset 0 = 2 * K := by
              simp [IDMInstance.initAsset_eq, I, thm2AoNRed, K, ds']
            rw [hi, h1, h2]; push_cast; linarith
          · have hi : I.initAsset v = 0 := hinit_pos v hv32 h0
            by_cases h2 : v = 2
            · subst h2; obtain ⟨a, b⟩ := hf1.2.1 rfl; rw [hi, a, b]; norm_num
            · by_cases h3 : v = 3
              · subst h3; obtain ⟨a, b⟩ := hf1.2.2.1 rfl; rw [hi, a, b]; norm_num
              · by_cases h4 : v = 4
                · subst h4; obtain ⟨a, b⟩ := hf1.2.2.2.1 rfl; rw [hi, a, b]; norm_num
                · obtain ⟨a, b⟩ := hf1.2.2.2.2 ⟨h0, h2, h3, h4⟩; rw [hi, a, b]; norm_num
        · dsimp only [IDMInstance.cashWithBailout_eq]
          rw [hIcc2, Finset.sum_pair (by omega), add_zero]
          have hf1 := hflow v hv32 1 (by simp)
          have hf2 := hflow v hv32 2 (by simp)
          by_cases h0 : v = 0
          · subst h0; obtain ⟨a1, b1⟩ := hf1.1 rfl; obtain ⟨a2, b2⟩ := hf2.1 rfl
            have hi : I.initAsset 0 = 2 * K := by
              simp [IDMInstance.initAsset_eq, I, thm2AoNRed, K, ds']
            rw [hi, a1, b1, a2, b2]; push_cast; linarith
          · have hi : I.initAsset v = 0 := hinit_pos v hv32 h0
            by_cases h2 : v = 2
            · subst h2; obtain ⟨a1, b1⟩ := hf1.2.1 rfl; obtain ⟨a2, b2⟩ := hf2.2.1 rfl
              rw [hi, a1, b1, a2, b2]; norm_num
            · by_cases h3 : v = 3
              · subst h3; obtain ⟨a1, b1⟩ := hf1.2.2.1 rfl; obtain ⟨a2, b2⟩ := hf2.2.2.1 rfl
                rw [hi, a1, b1, a2, b2]; norm_num
              · by_cases h4 : v = 4
                · subst h4; obtain ⟨a1, b1⟩ := hf1.2.2.2.1 rfl; obtain ⟨a2, b2⟩ := hf2.2.2.2.1 rfl
                  rw [hi, a1, b1, a2, b2]; norm_num
                · obtain ⟨a1, b1⟩ := hf1.2.2.2.2 ⟨h0, h2, h3, h4⟩
                  obtain ⟨a2, b2⟩ := hf2.2.2.2.2 ⟨h0, h2, h3, h4⟩
                  rw [hi, a1, b1, a2, b2]; norm_num
      · intro e
        dsimp only [IDMInstance.totalPaid_eq, IDMInstance.paidBy_eq]
        rw [hlife, hIcc2, Finset.sum_pair (by omega)]
        by_cases h0 : e.1 = 0
        · rw [(hdebt_at e).1 h0, h0, hσ0, hσ0]; simp
        · by_cases h1 : e.1 = 1
          · rw [(hdebt_at e).2.1 h1, h1, hσ1, hσ1]; simp
          · by_cases h2 : e.1 < 2 + ds'.length
            · rw [(hdebt_at e).2.2.1 (by omega) h2]
              simp only [σ, h0, h1, h2, ↓reduceIte, ↓reduceDIte]
              cases pick ⟨e.1 - 2, by omega⟩ <;> simp
            · by_cases h3 : e.1 = 2 + ds'.length
              · rw [(hdebt_at e).2.2.2.1 h3, h3, hσ3, hσ3]; simp
              · by_cases h4 : e.1 = 3 + ds'.length
                · rw [(hdebt_at e).2.2.2.2.1 h4, h4, hσ4, hσ4]; simp
                · rw [hσ_forced0 e (by omega), hσ_forced0 e (by omega)]
                  simp
      · intro e t ht1 hlt
        by_cases h0 : e.1 = 0
        · rw [(hdebt_at e).1 h0] at hlt; simp at hlt; omega
        · by_cases h1 : e.1 = 1
          · rw [(hdebt_at e).2.1 h1] at hlt; simp at hlt
            have : t = 1 := by omega
            subst this; rw [h1, hσ1]; simp
          · by_cases h2 : e.1 < 2 + ds'.length
            · rw [(hdebt_at e).2.2.1 (by omega) h2] at hlt; simp at hlt; omega
            · by_cases h3 : e.1 = 2 + ds'.length
              · rw [(hdebt_at e).2.2.2.1 h3] at hlt; simp at hlt; omega
              · by_cases h4 : e.1 = 3 + ds'.length
                · rw [(hdebt_at e).2.2.2.2.1 h4] at hlt; simp at hlt
                  have : t = 1 := by omega
                  subst this; rw [h4, hσ4]; simp
                · exact hσ_forced0 e (by omega) t
      · intro v hv t ⟨ht1, htT, e, hdeb, hov, hcas⟩
        have hbank : I.IsBankrupt σ v := ⟨t, e, hdeb, hov⟩
        have hvF := hbank_sub v hv hbank
        have hne : v ≠ 0 ∧ v ≠ 2 ∧ v ≠ 3 ∧ v ≠ 4 := by
          simp only [thm2AoNForcedDebtors, List.mem_cons, List.not_mem_nil, or_false] at hvF
          rcases hvF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl <;> omega
        have hi : I.initAsset v = 0 := hinit_pos v hv hne.1
        have hcash0 : I.cashWithBailout (fun _ => 0) σ v t = 0 := by
          dsimp only [IDMInstance.cashWithBailout_eq]
          simp only [hi, Nat.cast_zero, zero_add]
          apply Finset.sum_eq_zero; intro τ hτ
          have hτ' := Finset.mem_Icc.mp hτ
          have hτ12 : τ ∈ ({1, 2} : Finset ℕ) := by rw [hlife] at htT; simp; omega
          obtain ⟨a, b⟩ := (hflow v hv τ hτ12).2.2.2.2 hne
          rw [a, b, sub_self]
        have hge1 : (1 : ℚ) ≤ (I.debts[e].amount : ℚ) := by
          exact_mod_cast (hwf.2 _ (List.getElem_mem e.2)).2.2.1
        rw [hcash0] at hcas; linarith
    refine ⟨hwf, σ, hvalid, ?_⟩
    classical
    rw [IDMInstance.bankruptcyCount_eq_card]
    have hsub : (Finset.range I.numNodes).filter (I.IsBankrupt σ) ⊆
        thm2AoNForcedDebtors.toFinset := by
      intro v hv
      obtain ⟨hvr, hvb⟩ := Finset.mem_filter.mp hv
      exact List.mem_toFinset.mpr (hbank_sub v (Finset.mem_range.mp hvr) hvb)
    have hcard16 : thm2AoNForcedDebtors.toFinset.card = 16 := by decide
    exact (Finset.card_le_card hsub).trans (le_of_eq hcard16)

theorem thm2AoNRed_mem_iff (ds : List ℕ) :
    thm2AoNRed ds ∈ BankruptcyMinimization .AoN ↔ ds ∈ Partition := by
  rw [← normalizePartition_mem_iff ds]
  exact ⟨thm2AoNRed_sound ds, thm2AoNRed_complete ds⟩

theorem computableInPolyTime_thm2AoNRed :
    ComputableInPolyTime thm2AoNRed (encList encNat) encIDMBound := by
  have hnorm : ComputableInPolyTime normalizePartition (encList encNat) (encList encNat) := by
    unfold normalizePartition
    have hfilt : ComputableInPolyTime (fun ds : List ℕ => ds.filter fun x => decide (x ≠ 0))
        (encList encNat) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
      exact (show ComputableInPolyTime (fun n : ℕ => decide (n ≠ 0)) encNat encBool by
        fun_prop).comp (snd (encList encNat) encNat)
    have hsum : ComputableInPolyTime (fun ds : List ℕ => ds.sum) (encList encNat) encNat :=
      ComputableInPolyTime.binary_sum
    have hemp : ComputableInPolyTime
        (fun ds : List ℕ => (ds.filter fun x => decide (x ≠ 0)).isEmpty)
        (encList encNat) encBool :=
      (show ComputableInPolyTime (fun l : List ℕ => l.isEmpty) (encList encNat) encBool by
        fun_prop).comp hfilt
    have hidNat : ComputableInPolyTime (fun n : ℕ => n) encNat encNat := by fun_prop
    have hmod2 : ComputableInPolyTime (fun n : ℕ => decide (n % 2 = 0)) encNat encBool := by
      have h1 : ComputableInPolyTime (fun n : ℕ => decide ((n &&& 1) = 0)) encNat encBool :=
        (show ComputableInPolyTime (fun m : ℕ => decide (m = 0)) encNat encBool by fun_prop).comp
          (ComputableInPolyTime.binary_and.comp (hidNat.prod (const 1)))
      convert h1 using 1
      ext n
      rw [Nat.and_one_is_mod]
    have hev : ComputableInPolyTime
        (fun ds : List ℕ => decide ((ds.filter fun x => decide (x ≠ 0)).sum % 2 = 0))
        (encList encNat) encBool :=
      hmod2.comp (hsum.comp hfilt)
    have hite := ComputableInPolyTime.ite hemp (const [1, 1])
      (ComputableInPolyTime.ite hev hfilt (const [1, 3]))
    convert hite using 1
    ext ds
    simp only [decide_eq_true_eq]
  have hcore : ComputableInPolyTime
      (fun ds' : List ℕ =>
        let K := ds'.sum / 2
        let pathDebts : List Debt :=
          [⟨0, 2, K, 1, 1⟩, ⟨0, 2, K, 2, 2⟩] ++
          (ds'.map fun a => (⟨2, 3, a, 1, 2⟩ : Debt)) ++
          [⟨3, 4, K, 1, 1⟩, ⟨3, 4, K, 2, 2⟩]
        (⟨32, pathDebts ++ thm2AoNForcedDebts, (2 * K) :: List.replicate 31 0⟩, 16))
      (encList encNat) encIDMBound := by
    have hidNat : ComputableInPolyTime (fun n : ℕ => n) encNat encNat := by fun_prop
    have hdiv2 : ComputableInPolyTime (fun n : ℕ => n / 2) encNat encNat := by
      have hsr := ComputableInPolyTime.binary_shiftRight.comp (hidNat.prod (const 1))
      convert hsr using 1
      ext n
      simp [Nat.shiftRight_eq_div_pow]
    have hK : ComputableInPolyTime (fun ds' : List ℕ => ds'.sum / 2) (encList encNat) encNat :=
      hdiv2.comp ComputableInPolyTime.binary_sum
    have hd1 : ComputableInPolyTime
        (fun ds' : List ℕ => ([⟨0, 2, ds'.sum / 2, 1, 1⟩, ⟨0, 2, ds'.sum / 2, 2, 2⟩] : List Debt))
        (encList encNat) (encList encDebt) :=
      ((encDebt_mk_polyTime (const 0) (const 2) hK (const 1) (const 1)).prod
        (encDebt_mk_polyTime (const 0) (const 2) hK (const 2) (const 2))).trans
        (show ComputableInPolyTime (fun r : Debt × Debt => [r.1, r.2])
          (encPair encDebt encDebt) (encList encDebt) by fun_prop)
    have hd2 : ComputableInPolyTime
        (fun ds' : List ℕ => ds'.map fun a => (⟨2, 3, a, 1, 2⟩ : Debt))
        (encList encNat) (encList encDebt) := by
      refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
      exact encDebt_mk_polyTime (const 2) (const 3) (snd _ _) (const 1) (const 2)
    have hd3 : ComputableInPolyTime
        (fun ds' : List ℕ => ([⟨3, 4, ds'.sum / 2, 1, 1⟩, ⟨3, 4, ds'.sum / 2, 2, 2⟩] : List Debt))
        (encList encNat) (encList encDebt) :=
      ((encDebt_mk_polyTime (const 3) (const 4) hK (const 1) (const 1)).prod
        (encDebt_mk_polyTime (const 3) (const 4) hK (const 2) (const 2))).trans
        (show ComputableInPolyTime (fun r : Debt × Debt => [r.1, r.2])
          (encPair encDebt encDebt) (encList encDebt) by fun_prop)
    have hdebts := ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hd1 hd2) hd3)
      (const thm2AoNForcedDebts)
    have hassets : ComputableInPolyTime
        (fun ds' : List ℕ => (2 * (ds'.sum / 2)) :: List.replicate 31 0)
        (encList encNat) (encList encNat) :=
      (((show ComputableInPolyTime (fun n : ℕ => 2 * n) encNat encNat by fun_prop).comp hK).prod
        (const (List.replicate 31 0))).trans
        (show ComputableInPolyTime (fun r : ℕ × List ℕ => r.1 :: r.2)
          (encPair encNat (encList encNat)) (encList encNat) by fun_prop)
    exact (encIDM_mk_polyTime (const 32) hdebts hassets).prod (const 16)
  exact hcore.comp hnorm

theorem thm2_bankruptcyMinimization_aon_npComplete :
    NPComplete encIDMBound (BankruptcyMinimization .AoN ∩ {p | Thm2Restriction p}) := by
  refine ⟨thm2_mem_NP .AoN, Partition_npHard.trans ⟨thm2AoNRed, computableInPolyTime_thm2AoNRed,
    ?_⟩⟩
  intro ds
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, thm2AoNRed_restriction ds, and_true]
  exact (thm2AoNRed_mem_iff ds).symm

/-! ### Figure 6 Reduction for PP and FP (from `EqualCardPartition`) -/

/-- Normalize any `List ℕ` to a valid `EqualCardPartition` instance of even length `≥ 2`, even
sum, and all positive entries (mapping invalid inputs to the no-instance `[1, 3]`). -/
@[expose] def normalizeECP (ds : List ℕ) : List ℕ :=
  if decide (2 ≤ ds.length) && decide (ds.length % 2 = 0) &&
     decide (ds.sum % 2 = 0) && (ds.all fun d => decide (1 ≤ d)) then
    ds
  else [1, 3]

theorem normalizeECP_valid (ds : List ℕ) :
    2 ≤ (normalizeECP ds).length ∧ (normalizeECP ds).length % 2 = 0 ∧
      (normalizeECP ds).sum % 2 = 0 ∧ ∀ a ∈ normalizeECP ds, 1 ≤ a := by
  unfold normalizeECP
  split_ifs with h
  · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩

theorem normalizeECP_mem_iff (ds : List ℕ) :
    normalizeECP ds ∈ EqualCardPartition ↔ ds ∈ EqualCardPartition := by
  unfold normalizeECP
  split_ifs with h
  · rfl
  · constructor
    · rintro ⟨_, _, _, m, hml, hct, hmeq⟩
      rcases m with _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩ <;> simp at hml
      cases b₁ <;> cases b₂ <;> simp [maskedSum_nil_right, maskedSum_cons] at hct hmeq
    · intro hmem
      exfalso; apply h
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      obtain ⟨h2, hev, hpos, m, hml, _, hmeq⟩ := hmem
      have hsum_eq : ∀ (L : List ℕ) (ms : List Bool), ms.length = L.length →
          maskedSum L ms true + maskedSum L ms false = L.sum := by
        intro L; induction L with
        | nil => intro ms hm; cases ms <;> simp [maskedSum_nil_right] at hm ⊢
        | cons a as ih =>
          intro ms hm; cases ms with
          | nil => simp at hm
          | cons b bs =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hm
            have := ih bs hm
            cases b <;> simp [maskedSum_cons] <;> omega
      have htot := hsum_eq ds m hml
      exact ⟨⟨⟨h2, hev⟩, by omega⟩, hpos⟩

/-- Branch debt builder for Figure 6 (`base = 5, off = 0` for Branch A; `base = 18, off = 5` for
Branch B), with scaled item amounts `A_i = 2 * a_i`, half-sum `K = ds.sum`, and `M = 6*K + 2*n + 1`.
Time horizon is `T = 10 * n + 7`. -/
@[expose] def thm2BranchDebts (ds : List ℕ) (base off K M T : ℕ) : List Debt :=
  let n := ds.length
  let redDebts : List Debt :=
    [ ⟨base, 1, M, 1, 1⟩, ⟨base + 2, base, M, 1, 1⟩, ⟨base + 2, base + 3, M, 1, 1⟩,
      ⟨base + 4, 1, M, 1, 1⟩, ⟨base + 7, base + 4, M, 1, 1⟩, ⟨base + 7, base + 8, M, 1, 1⟩,
      ⟨base + 9, 1, M, 1, 1⟩, ⟨base + 11, base + 9, M, 1, 1⟩, ⟨base + 11, base + 12, M, 1, 1⟩ ]
  let itemDebts : List Debt :=
    (List.range n).flatMap fun i =>
      let A := 2 * ds.getD i 0
      let t0 := 10 * (i + 1) + off
      [ ⟨base, base + 1, A, t0, t0⟩,
        ⟨base + 1, base + 2, A, t0, t0⟩,
        ⟨base + 3, base + 4, 1, t0, t0⟩,
        ⟨base + 4, base + 5, 1, t0 + 1, t0 + 1⟩,
        ⟨base + 5, base + 6, 1, t0 + 1, t0 + 1⟩,
        ⟨base + 6, base + 7, 1, t0 + 1, t0 + 1⟩,
        ⟨base + 8, base + 3, 1, t0 + 1, t0 + 1⟩,
        ⟨base + 9, base + 10, A, t0 + 2, t0 + 2⟩,
        ⟨base + 10, base + 11, A, t0 + 2, t0 + 2⟩ ]
  redDebts ++ itemDebts ++ [⟨base + 3, base + 9, K, 1, T⟩, ⟨base + 12, 31, K, T, T⟩]

/-- Core Figure 6 reduction from a normalized `EqualCardPartition` instance `ds` to an IDM instance
on `thm2Digraph` with target `k = 16`. -/
@[expose] def thm2PPFPRedCore (ds : List ℕ) : IDMInstance × ℕ :=
  let n := ds.length
  let h := n / 2
  let K := ds.sum
  let M := 6 * K + 2 * n + 1
  let T := 10 * n + 7
  let topRed : List Debt :=
    [⟨2, 1, M, 1, 1⟩, ⟨4, 2, M, 1, 1⟩, ⟨4, 5, M, 1, 1⟩, ⟨4, 18, M, 1, 1⟩]
  let topItems : List Debt :=
    (List.range n).flatMap fun i =>
      let A := 2 * ds.getD i 0
      let tA := 10 * (i + 1)
      let tB := 10 * (i + 1) + 5
      [ ⟨0, 2, A, tA, tB⟩,
        ⟨2, 3, A, tA, tA⟩, ⟨2, 3, A, tB, tB⟩,
        ⟨3, 4, A, tA, tA⟩, ⟨3, 4, A, tB, tB⟩ ]
  let debts := topRed ++ topItems ++
    thm2BranchDebts ds 5 0 K M T ++ thm2BranchDebts ds 18 5 K M T
  let assets : List ℕ :=
    (List.range 32).map fun v => if v = 0 then 2 * K else if v = 13 ∨ v = 26 then h else 0
  (⟨32, debts, assets⟩, 16)

/-- Total Figure 6 reduction `List ℕ → IDMInstance × ℕ` for Theorem 2 (PP and FP). -/
@[expose] def thm2PPFPRed (ds : List ℕ) : IDMInstance × ℕ :=
  thm2PPFPRedCore (normalizeECP ds)

theorem normalizeECP_eq (ds : List ℕ) :
    normalizeECP ds =
      if decide (2 ≤ ds.length) && decide (ds.length % 2 = 0) &&
         decide (ds.sum % 2 = 0) && (ds.all fun d => decide (1 ≤ d)) then ds
      else [1, 3] := rfl

theorem thm2BranchDebts_eq (ds : List ℕ) (base off K M T : ℕ) :
    thm2BranchDebts ds base off K M T =
      [ ⟨base, 1, M, 1, 1⟩, ⟨base + 2, base, M, 1, 1⟩, ⟨base + 2, base + 3, M, 1, 1⟩,
        ⟨base + 4, 1, M, 1, 1⟩, ⟨base + 7, base + 4, M, 1, 1⟩, ⟨base + 7, base + 8, M, 1, 1⟩,
        ⟨base + 9, 1, M, 1, 1⟩, ⟨base + 11, base + 9, M, 1, 1⟩, ⟨base + 11, base + 12, M, 1, 1⟩ ] ++
      ((List.range ds.length).flatMap fun i =>
        let A := 2 * ds.getD i 0; let t0 := 10 * (i + 1) + off
        [ ⟨base, base + 1, A, t0, t0⟩, ⟨base + 1, base + 2, A, t0, t0⟩,
          ⟨base + 3, base + 4, 1, t0, t0⟩, ⟨base + 4, base + 5, 1, t0 + 1, t0 + 1⟩,
          ⟨base + 5, base + 6, 1, t0 + 1, t0 + 1⟩, ⟨base + 6, base + 7, 1, t0 + 1, t0 + 1⟩,
          ⟨base + 8, base + 3, 1, t0 + 1, t0 + 1⟩, ⟨base + 9, base + 10, A, t0 + 2, t0 + 2⟩,
          ⟨base + 10, base + 11, A, t0 + 2, t0 + 2⟩ ]) ++
      [⟨base + 3, base + 9, K, 1, T⟩, ⟨base + 12, 31, K, T, T⟩] := rfl

theorem thm2PPFPRedCore_eq (ds : List ℕ) :
    thm2PPFPRedCore ds =
      let n := ds.length; let h := n / 2; let K := ds.sum
      let M := 6 * K + 2 * n + 1; let T := 10 * n + 7
      (⟨32,
        ([⟨2, 1, M, 1, 1⟩, ⟨4, 2, M, 1, 1⟩, ⟨4, 5, M, 1, 1⟩, ⟨4, 18, M, 1, 1⟩] : List Debt) ++
        ((List.range n).flatMap fun i =>
          let A := 2 * ds.getD i 0; let tA := 10 * (i + 1); let tB := 10 * (i + 1) + 5
          [⟨0, 2, A, tA, tB⟩, ⟨2, 3, A, tA, tA⟩, ⟨2, 3, A, tB, tB⟩,
           ⟨3, 4, A, tA, tA⟩, ⟨3, 4, A, tB, tB⟩]) ++
        thm2BranchDebts ds 5 0 K M T ++ thm2BranchDebts ds 18 5 K M T,
        (List.range 32).map fun v =>
          if v = 0 then 2 * K else if v = 13 ∨ v = 26 then h else 0⟩, 16) := rfl

theorem thm2PPFPRed_eq (ds : List ℕ) :
    thm2PPFPRed ds = thm2PPFPRedCore (normalizeECP ds) := rfl

end Papers.arxiv_2403_02198
