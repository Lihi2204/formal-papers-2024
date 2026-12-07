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

public import Papers.arxiv_2403_02198.BankruptcyMinConstDefs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Theorem 2 (`thm:bankminconstant`): AoN Reduction on Full 47-Arc `thm2Digraph`

Constructs and verifies the polynomial-time reduction `thm2AoNRed` from `Partition` to
`BankruptcyMinimization .AoN` restricted to the full 32-node, 47-arc digraph `thm2Digraph`
with `k = 16` (`Thm2Restriction`).
-/

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Full 47-Arc AoN Construction and Partition Normalization -/

/-- Blocking bridge debts at time `t = 3` of amount `M = 2 * K + 1` on `(2,1), (4,2), (4,5),
(4,18)`. -/
@[expose] def thm2AoNBridgeDebts (M : ℕ) : List Debt :=
  [⟨2, 1, M, 3, 3⟩, ⟨4, 2, M, 3, 3⟩, ⟨4, 5, M, 3, 3⟩, ⟨4, 18, M, 3, 3⟩]

/-- Unit `[1, 1]` debts on the 20 arcs of branch `base` (`5` or `18`). -/
@[expose] def thm2AoNBranchDebts (base : ℕ) : List Debt :=
  (thm2BranchArcs base).map fun e => (⟨e.1, e.2, 1, 1, 1⟩ : Debt)

/-- All 40 unit `[1, 1]` branch debts across Branch A (`5..17`) and Branch B (`18..30`). -/
@[expose] def thm2AoNAllBranchDebts : List Debt :=
  thm2AoNBranchDebts 5 ++ thm2AoNBranchDebts 18

/-- Initial assets: `2 * K` at `0`, `1` at `17` and `30`, and `0` elsewhere on `{0, ..., 31}`. -/
@[expose] def thm2AoNInitAssets (K : ℕ) : List ℕ :=
  (2 * K) :: (List.replicate 16 0 ++ [1] ++ List.replicate 12 0 ++ [1, 0])

/-- The 16 forced-bankrupt nodes of `thm2AoNRed`. -/
@[expose] def thm2AoNForcedDebtors : List ℕ :=
  [2, 4, 5, 7, 8, 9, 12, 14, 16, 18, 20, 21, 22, 25, 27, 29]

/-- Normalize a `Partition` instance `ds` to a nonempty list of positive integers with even sum
(preserving membership in `Partition`). -/
@[expose] def normalizePartition (ds : List ℕ) : List ℕ :=
  let ds₀ := ds.filter fun x => decide (x ≠ 0)
  if ds₀.isEmpty then [1, 1]
  else if ds₀.sum % 2 = 0 then ds₀
  else [1, 3]

theorem normalizePartition_eq (ds : List ℕ) :
    normalizePartition ds =
      let ds₀ := ds.filter fun x => decide (x ≠ 0)
      if ds₀.isEmpty then [1, 1]
      else if ds₀.sum % 2 = 0 then ds₀
      else [1, 3] := rfl

private lemma sum_filter_ne_zero' (ds : List ℕ) :
    (ds.filter fun x => decide (x ≠ 0)).sum = ds.sum := by
  induction ds with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons]
    by_cases ha : a = 0
    · subst ha
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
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

/-- Reduction from `Partition` to `BankruptcyMinimization .AoN` restricted to the full 47-arc
32-node digraph `(thm2Digraph, k = 16)`. -/
@[expose] def thm2AoNRed (ds : List ℕ) : IDMInstance × ℕ :=
  let ds' := normalizePartition ds
  let K := ds'.sum / 2
  let M := 2 * K + 1
  let pathDebts : List Debt :=
    [⟨0, 2, K, 1, 1⟩, ⟨0, 2, K, 2, 2⟩] ++
    (ds'.map fun a => (⟨2, 3, a, 1, 2⟩ : Debt)) ++
    [⟨3, 4, K, 1, 1⟩, ⟨3, 4, K, 2, 2⟩]
  (⟨32, pathDebts ++ thm2AoNBridgeDebts M ++ thm2AoNAllBranchDebts, thm2AoNInitAssets K⟩, 16)

lemma thm2AoNAllBranchDebts_len : thm2AoNAllBranchDebts.length = 40 := rfl

private lemma thm2AoNInitAssets_len (K : ℕ) : (thm2AoNInitAssets K).length = 32 := by
  simp [thm2AoNInitAssets]

lemma thm2AoNRed_initAsset {D : List Debt} (K v : ℕ) (hv : v < 32) :
    ((⟨32, D, thm2AoNInitAssets K⟩ : IDMInstance).initAsset v) =
      if v = 0 then 2 * K else if v = 17 ∨ v = 30 then 1 else 0 := by
  dsimp only [IDMInstance.initAsset_eq, thm2AoNInitAssets]
  interval_cases v <;> rfl

theorem thm2AoNRed_isWellFormed (ds : List ℕ) : (thm2AoNRed ds).1.IsWellFormed := by
  obtain ⟨hne, _, hpos⟩ := normalizePartition_valid ds
  set ds' := normalizePartition ds
  have hKpos : 1 ≤ ds'.sum / 2 := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil ds' hne
    have := hpos a ha
    have := List.le_sum_of_mem ha
    omega
  refine ⟨by simp [thm2AoNRed, thm2AoNInitAssets_len], ?_⟩
  intro d hd
  simp only [thm2AoNRed, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hd
  have hbr : ∀ x ∈ thm2AoNAllBranchDebts,
      x.debtor < 32 ∧ x.creditor < 32 ∧ 1 ≤ x.amount ∧ 1 ≤ x.start ∧ x.start ≤ x.deadline := by
    decide
  rcases hd with ((((rfl | rfl) | ⟨a, ha, rfl⟩) | (rfl | rfl)) | hbg) | hbd
  · exact ⟨by simp [thm2AoNRed], by simp [thm2AoNRed], hKpos, by simp, by simp⟩
  · exact ⟨by simp [thm2AoNRed], by simp [thm2AoNRed], hKpos, by simp, by simp⟩
  · exact ⟨by simp [thm2AoNRed], by simp [thm2AoNRed], hpos a ha, by simp, by simp⟩
  · exact ⟨by simp [thm2AoNRed], by simp [thm2AoNRed], hKpos, by simp, by simp⟩
  · exact ⟨by simp [thm2AoNRed], by simp [thm2AoNRed], hKpos, by simp, by simp⟩
  · simp only [thm2AoNBridgeDebts, List.mem_cons, List.not_mem_nil, or_false] at hbg
    rcases hbg with rfl | rfl | rfl | rfl <;>
      exact ⟨by simp [thm2AoNRed], by simp [thm2AoNRed], by dsimp; omega, by simp, by simp⟩
  · simpa [thm2AoNRed] using hbr d hbd

theorem thm2AoNRed_restriction (ds : List ℕ) : Thm2Restriction (thm2AoNRed ds) := by
  obtain ⟨hne, _, _⟩ := normalizePartition_valid ds
  refine ⟨rfl, fun d hd => ?_, fun e he => ?_, rfl⟩
  · simp only [thm2AoNRed, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hd
    have hbr : ∀ x ∈ thm2AoNAllBranchDebts, (x.debtor, x.creditor) ∈ thm2Digraph := by decide
    rcases hd with ((((rfl | rfl) | ⟨_, _, rfl⟩) | (rfl | rfl)) | hbg) | hbd
    · change (0, 2) ∈ thm2Digraph; decide
    · change (0, 2) ∈ thm2Digraph; decide
    · change (2, 3) ∈ thm2Digraph; decide
    · change (3, 4) ∈ thm2Digraph; decide
    · change (3, 4) ∈ thm2Digraph; decide
    · simp only [thm2AoNBridgeDebts, List.mem_cons, List.not_mem_nil, or_false] at hbg
      rcases hbg with rfl | rfl | rfl | rfl
      · change (2, 1) ∈ thm2Digraph; decide
      · change (4, 2) ∈ thm2Digraph; decide
      · change (4, 5) ∈ thm2Digraph; decide
      · change (4, 18) ∈ thm2Digraph; decide
    · exact hbr d hbd
  · have htop : ∀ p ∈ thm2Digraph,
        p = (0, 2) ∨ p = (2, 1) ∨ p = (2, 3) ∨ p = (3, 4) ∨ p = (4, 2) ∨ p = (4, 5) ∨
          p = (4, 18) ∨ p ∈ thm2BranchArcs 5 ∨ p ∈ thm2BranchArcs 18 := by
      intro p hp
      rw [thm2Digraph_eq] at hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ((h1 | h5) | h18)
      · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h18)))))))
    have hbr_mem : ∀ p, p ∈ thm2BranchArcs 5 ∨ p ∈ thm2BranchArcs 18 →
        (⟨p.1, p.2, 1, 1, 1⟩ : Debt) ∈ thm2AoNAllBranchDebts := by
      rintro p (h5 | h18)
      · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨p, h5, rfl⟩))
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨p, h18, rfl⟩))
    rcases htop e he with h | h | h | h | h | h | h | h5 | h18
    · exact ⟨⟨0, 2, (normalizePartition ds).sum / 2, 1, 1⟩, by simp [thm2AoNRed], h.symm⟩
    · exact ⟨⟨2, 1, 2 * ((normalizePartition ds).sum / 2) + 1, 3, 3⟩,
        by simp [thm2AoNRed, thm2AoNBridgeDebts], h.symm⟩
    · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil (normalizePartition ds) hne
      exact ⟨⟨2, 3, a, 1, 2⟩, by simp [thm2AoNRed, ha], h.symm⟩
    · exact ⟨⟨3, 4, (normalizePartition ds).sum / 2, 1, 1⟩, by simp [thm2AoNRed], h.symm⟩
    · exact ⟨⟨4, 2, 2 * ((normalizePartition ds).sum / 2) + 1, 3, 3⟩,
        by simp [thm2AoNRed, thm2AoNBridgeDebts], h.symm⟩
    · exact ⟨⟨4, 5, 2 * ((normalizePartition ds).sum / 2) + 1, 3, 3⟩,
        by simp [thm2AoNRed, thm2AoNBridgeDebts], h.symm⟩
    · exact ⟨⟨4, 18, 2 * ((normalizePartition ds).sum / 2) + 1, 3, 3⟩,
        by simp [thm2AoNRed, thm2AoNBridgeDebts], h.symm⟩
    · exact ⟨⟨e.1, e.2, 1, 1, 1⟩, by
        simp only [thm2AoNRed, List.mem_append]; exact Or.inr (hbr_mem e (Or.inl h5)), rfl⟩
    · exact ⟨⟨e.1, e.2, 1, 1, 1⟩, by
        simp only [thm2AoNRed, List.mem_append]; exact Or.inr (hbr_mem e (Or.inr h18)), rfl⟩

lemma thm2AoNRed_lifetime (ds : List ℕ) : (thm2AoNRed ds).1.lifetime = 3 := by
  set I := (thm2AoNRed ds).1
  have hge : 3 ≤ I.lifetime := by
    have hmem : (⟨2, 1, 2 * ((normalizePartition ds).sum / 2) + 1, 3, 3⟩ : Debt) ∈ I.debts := by
      simp [I, thm2AoNRed, thm2AoNBridgeDebts]
    exact I.le_lifetime_of_mem hmem
  have hle : I.lifetime ≤ 3 := by
    dsimp only [IDMInstance.lifetime_eq]
    suffices ∀ (L : List Debt) (acc : ℕ), acc ≤ 3 → (∀ d ∈ L, d.deadline ≤ 3) →
        L.foldl (fun a d => max a d.deadline) acc ≤ 3 by
      refine this I.debts 0 (by omega) fun d hd => ?_
      simp only [I, thm2AoNRed, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at hd
      have hbr : ∀ x ∈ thm2AoNAllBranchDebts, x.deadline ≤ 3 := by decide
      rcases hd with ((((rfl | rfl) | ⟨_, _, rfl⟩) | (rfl | rfl)) | hbg) | hbd
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · simp only [thm2AoNBridgeDebts, List.mem_cons, List.not_mem_nil, or_false] at hbg
        rcases hbg with rfl | rfl | rfl | rfl <;> (dsimp only; omega)
      · exact hbr d hbd
    intro L
    induction L with
    | nil => intro acc h _; exact h
    | cons d l ih =>
      intro acc hacc hd
      exact ih (max acc d.deadline) (max_le hacc (hd d List.mem_cons_self))
        fun x hx => hd x (List.mem_cons_of_mem _ hx)
  omega

lemma thm2AoNRed_debts_length (ds : List ℕ) :
    (thm2AoNRed ds).1.debts.length = 48 + (normalizePartition ds).length := by
  simp [thm2AoNRed, thm2AoNBridgeDebts, thm2AoNAllBranchDebts_len]
  omega

lemma thm2AoNRed_debt_at (ds : List ℕ) {ds' : List ℕ} {K M : ℕ} {I : IDMInstance}
    (hds' : ds' = normalizePartition ds := by rfl)
    (hK : K = ds'.sum / 2 := by rfl)
    (hM : M = 2 * K + 1 := by rfl)
    (hI : I = (thm2AoNRed ds).1 := by rfl) :
    ∀ e : Fin I.debts.length,
      (e.1 = 0 → I.debts[e] = ⟨0, 2, K, 1, 1⟩) ∧
      (e.1 = 1 → I.debts[e] = ⟨0, 2, K, 2, 2⟩) ∧
      (∀ h1 : 2 ≤ e.1, ∀ h2 : e.1 < 2 + ds'.length,
        I.debts[e] = ⟨2, 3, ds'[e.1 - 2]'(by omega), 1, 2⟩) ∧
      (e.1 = 2 + ds'.length → I.debts[e] = ⟨3, 4, K, 1, 1⟩) ∧
      (e.1 = 3 + ds'.length → I.debts[e] = ⟨3, 4, K, 2, 2⟩) ∧
      (e.1 = 4 + ds'.length → I.debts[e] = ⟨2, 1, M, 3, 3⟩) ∧
      (e.1 = 5 + ds'.length → I.debts[e] = ⟨4, 2, M, 3, 3⟩) ∧
      (e.1 = 6 + ds'.length → I.debts[e] = ⟨4, 5, M, 3, 3⟩) ∧
      (e.1 = 7 + ds'.length → I.debts[e] = ⟨4, 18, M, 3, 3⟩) ∧
      (8 + ds'.length ≤ e.1 → ∃ j : Fin 40,
        e.1 = 8 + ds'.length + j.1 ∧
        I.debts[e] = thm2AoNAllBranchDebts[j.1]'(by
          rw [thm2AoNAllBranchDebts_len]; exact j.2)) := by
  subst hI; subst hM; subst hK; subst hds'
  set ds' := normalizePartition ds
  set K := ds'.sum / 2
  set M := 2 * K + 1
  set I := (thm2AoNRed ds).1
  have hlen_I : I.debts.length = 48 + ds'.length := thm2AoNRed_debts_length ds
  have hsplit : I.debts =
      ((([⟨0, 2, K, 1, 1⟩, ⟨0, 2, K, 2, 2⟩] : List Debt) ++
        (ds'.map fun a => (⟨2, 3, a, 1, 2⟩ : Debt))) ++
        ([⟨3, 4, K, 1, 1⟩, ⟨3, 4, K, 2, 2⟩] : List Debt)) ++
      (thm2AoNBridgeDebts M ++ thm2AoNAllBranchDebts) := by
    simp [I, thm2AoNRed, List.append_assoc, ds', K, M]
  have hlen_pre : ((([⟨0, 2, K, 1, 1⟩, ⟨0, 2, K, 2, 2⟩] : List Debt) ++
      (ds'.map fun a => (⟨2, 3, a, 1, 2⟩ : Debt))) ++
      ([⟨3, 4, K, 1, 1⟩, ⟨3, 4, K, 2, 2⟩] : List Debt)).length = 4 + ds'.length := by
    simp; omega
  refine fun e => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; rw [Fin.getElem_fin]; simp only [hsplit, h0]; rfl
  · intro h1; rw [Fin.getElem_fin]; simp only [hsplit, h1]; rfl
  · intro h1 h2; rw [Fin.getElem_fin]; simp only [hsplit]
    rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp; omega)]
    simp
  · intro h3; rw [Fin.getElem_fin]; simp only [hsplit]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, h3]
    simp
  · intro h4; rw [Fin.getElem_fin]; simp only [hsplit]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, h4]
    have hsub1 : 3 + ds'.length - (0 + 1 + 1 + ds'.length) = 1 := by omega
    simp [hsub1]
  · intro h5; rw [Fin.getElem_fin]; simp only [hsplit]
    rw [List.getElem_append_right (by rw [hlen_pre]; omega)]
    rw [List.getElem_append_left (by rw [hlen_pre]; simp [thm2AoNBridgeDebts]; omega)]
    have hidx : e.1 - ((([⟨0, 2, K, 1, 1⟩, ⟨0, 2, K, 2, 2⟩] : List Debt) ++
        (ds'.map fun a => (⟨2, 3, a, 1, 2⟩ : Debt))) ++
        ([⟨3, 4, K, 1, 1⟩, ⟨3, 4, K, 2, 2⟩] : List Debt)).length = 0 := by
      rw [hlen_pre, h5, Nat.sub_self]
    simp only [hidx]; rfl
  · intro h6; rw [Fin.getElem_fin]; simp only [hsplit]
    rw [List.getElem_append_right (by rw [hlen_pre]; omega)]
    rw [List.getElem_append_left (by rw [hlen_pre]; simp [thm2AoNBridgeDebts]; omega)]
    have hidx : e.1 - ((([⟨0, 2, K, 1, 1⟩, ⟨0, 2, K, 2, 2⟩] : List Debt) ++
        (ds'.map fun a => (⟨2, 3, a, 1, 2⟩ : Debt))) ++
        ([⟨3, 4, K, 1, 1⟩, ⟨3, 4, K, 2, 2⟩] : List Debt)).length = 1 := by
      rw [hlen_pre, h6]; omega
    simp only [hidx]; rfl
  · intro h7; rw [Fin.getElem_fin]; simp only [hsplit]
    rw [List.getElem_append_right (by rw [hlen_pre]; omega)]
    rw [List.getElem_append_left (by rw [hlen_pre]; simp [thm2AoNBridgeDebts]; omega)]
    have hidx : e.1 - ((([⟨0, 2, K, 1, 1⟩, ⟨0, 2, K, 2, 2⟩] : List Debt) ++
        (ds'.map fun a => (⟨2, 3, a, 1, 2⟩ : Debt))) ++
        ([⟨3, 4, K, 1, 1⟩, ⟨3, 4, K, 2, 2⟩] : List Debt)).length = 2 := by
      rw [hlen_pre, h7]; omega
    simp only [hidx]; rfl
  · intro h8; rw [Fin.getElem_fin]; simp only [hsplit]
    rw [List.getElem_append_right (by rw [hlen_pre]; omega)]
    rw [List.getElem_append_left (by rw [hlen_pre]; simp [thm2AoNBridgeDebts]; omega)]
    have hidx : e.1 - ((([⟨0, 2, K, 1, 1⟩, ⟨0, 2, K, 2, 2⟩] : List Debt) ++
        (ds'.map fun a => (⟨2, 3, a, 1, 2⟩ : Debt))) ++
        ([⟨3, 4, K, 1, 1⟩, ⟨3, 4, K, 2, 2⟩] : List Debt)).length = 3 := by
      rw [hlen_pre, h8]; omega
    simp only [hidx]; rfl
  · intro hge
    have he_lt : e.1 < 48 + ds'.length := hlen_I ▸ e.2
    let j : Fin 40 := ⟨e.1 - (8 + ds'.length), by omega⟩
    refine ⟨j, by dsimp [j]; omega, ?_⟩
    rw [Fin.getElem_fin]; simp only [hsplit]
    rw [List.getElem_append_right (by rw [hlen_pre]; omega)]
    rw [List.getElem_append_right (by rw [hlen_pre]; simp [thm2AoNBridgeDebts]; omega)]
    have hidx : e.1 - ((([⟨0, 2, K, 1, 1⟩, ⟨0, 2, K, 2, 2⟩] : List Debt) ++
        (ds'.map fun a => (⟨2, 3, a, 1, 2⟩ : Debt))) ++
        ([⟨3, 4, K, 1, 1⟩, ⟨3, 4, K, 2, 2⟩] : List Debt)).length -
        (thm2AoNBridgeDebts M).length = j.1 := by
      rw [hlen_pre]; simp [thm2AoNBridgeDebts, j]; omega
    simp only [hidx]

/-! ### Cut-Flow Helpers and Soundness -/

private lemma sum_cash_eq_cut (I : IDMInstance) (σ : Schedule) (S : Finset ℕ) (t : ℕ) :
    ∑ v ∈ S, I.cash σ v t =
      (∑ v ∈ S, (I.initAsset v : ℚ)) +
        ∑ e : Fin I.debts.length,
          ((if I.debts[e].creditor ∈ S then IDMInstance.paidBy σ e.1 t else 0) -
           (if I.debts[e].debtor ∈ S then IDMInstance.paidBy σ e.1 t else 0)) := by
  have hcash : ∀ v, I.cash σ v t = (I.initAsset v : ℚ) +
      ∑ τ ∈ Finset.Icc 1 t, (I.incoming σ v τ - I.outgoing σ v τ) := fun v => by
    simp [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq]
  simp_rw [hcash, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  have hsum_τ : ∀ τ ∈ Finset.Icc 1 t,
      ∑ v ∈ S, (I.incoming σ v τ - I.outgoing σ v τ) =
        ∑ e : Fin I.debts.length,
          ((if I.debts[e].creditor ∈ S then σ e.1 τ else 0) -
           (if I.debts[e].debtor ∈ S then σ e.1 τ else 0)) := by
    intro τ _
    simp only [Finset.sum_sub_distrib, IDMInstance.incoming_eq, IDMInstance.outgoing_eq]
    rw [Finset.sum_comm]
    have h1 : (∑ x : Fin I.debts.length, ∑ y ∈ S,
          if I.debts[x].creditor = y then σ x.1 τ else 0) =
        ∑ x : Fin I.debts.length, if I.debts[x].creditor ∈ S then σ x.1 τ else 0 := by
      apply Finset.sum_congr rfl; intro e _
      simp
    have h2 : (∑ y ∈ S, ∑ x : Fin I.debts.length,
          if I.debts[x].debtor = y then σ x.1 τ else 0) =
        ∑ x : Fin I.debts.length, if I.debts[x].debtor ∈ S then σ x.1 τ else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro e _
      simp
    rw [h1, h2]
  rw [Finset.sum_congr rfl hsum_τ, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e _
  simp only [IDMInstance.paidBy_eq, Finset.sum_sub_distrib]
  congr 1 <;> split_ifs <;> simp

private lemma paidBy_nonneg_of_valid {I : IDMInstance} {variant : PaymentVariant} {σ : Schedule}
    (hval : I.IsValidSchedule variant σ) (e : Fin I.debts.length) {t : ℕ}
    (ht : t ≤ I.lifetime) : 0 ≤ IDMInstance.paidBy σ e.1 t := by
  dsimp only [IDMInstance.paidBy_eq]
  apply Finset.sum_nonneg
  intro τ hτ
  have hτ' := Finset.mem_Icc.mp hτ
  exact hval.1.nonneg e hτ'.1 (le_trans hτ'.2 ht)

private lemma sum_cash_one_cut (I : IDMInstance) (σ : Schedule) (S : Finset ℕ)
    (hS : ∀ v ∈ S, v < I.numNodes) (hval : I.IsValidSchedule .AoN σ) (hT : 1 ≤ I.lifetime)
    (hinit : ∀ v ∈ S, I.initAsset v = 0)
    (hin : ∀ e : Fin I.debts.length,
      I.debts[e].debtor ∉ S → I.debts[e].creditor ∈ S → σ e.1 1 = 0) :
    ∀ e : Fin I.debts.length, I.debts[e].debtor ∈ S → I.debts[e].creditor ∉ S → σ e.1 1 = 0 := by
  have hnonneg : 0 ≤ ∑ v ∈ S, I.cash σ v 1 :=
    Finset.sum_nonneg fun v hv => hval.2.1 v (hS v hv) 1 hT
  have hcut := sum_cash_eq_cut I σ S 1
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hinit0 : (∑ v ∈ S, (I.initAsset v : ℚ)) = 0 :=
    Finset.sum_eq_zero fun v hv => by simp [hinit v hv]
  rw [hinit0, zero_add] at hcut
  have hterm : ∀ e : Fin I.debts.length,
      (if I.debts[e].creditor ∈ S then IDMInstance.paidBy σ e.1 1 else 0) -
        (if I.debts[e].debtor ∈ S then IDMInstance.paidBy σ e.1 1 else 0) =
      -(if I.debts[e].debtor ∈ S ∧ I.debts[e].creditor ∉ S then σ e.1 1 else 0) := by
    intro e
    have hp : IDMInstance.paidBy σ e.1 1 = σ e.1 1 := by
      dsimp only [IDMInstance.paidBy_eq]; rw [hIcc1, Finset.sum_singleton]
    rw [hp]
    by_cases hc : I.debts[e].creditor ∈ S <;> by_cases hd : I.debts[e].debtor ∈ S
    · simp only [hc, hd, ite_true, not_true_eq_false, and_false, ite_false, sub_self, neg_zero]
    · simp only [hc, hd, ite_true, ite_false, false_and, sub_zero, neg_zero, hin e hd hc]
    · simp only [hc, hd, ite_false, ite_true, not_false_eq_true, and_self, zero_sub]
    · simp only [hc, hd, ite_false, false_and, sub_self, neg_zero]
  simp_rw [hterm, Finset.sum_neg_distrib] at hcut
  have hsum_le : (∑ e : Fin I.debts.length,
      if I.debts[e].debtor ∈ S ∧ I.debts[e].creditor ∉ S then σ e.1 1 else 0) ≤ 0 := by
    linarith
  have hsum_zero : (∑ e : Fin I.debts.length,
      if I.debts[e].debtor ∈ S ∧ I.debts[e].creditor ∉ S then σ e.1 1 else 0) = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun e _ => by
      split_ifs
      · exact hval.1.nonneg e le_rfl hT
      · exact le_rfl)
  intro e hd hc
  have he := Finset.sum_eq_zero_iff_of_nonneg (fun e _ => by
    split_ifs
    · exact hval.1.nonneg e le_rfl hT
    · exact le_rfl) |>.mp hsum_zero e (Finset.mem_univ e)
  simp only [hd, hc, not_false_eq_true, and_self, ite_true] at he
  exact he

private lemma thm2AoN_branch_bankrupt (ds : List ℕ) {σ : Schedule}
    (hval : (thm2AoNRed ds).1.IsValidSchedule .AoN σ) (b off : ℕ)
    (hb : (b = 5 ∧ off = 0) ∨ (b = 18 ∧ off = 20)) :
    ∀ v ∈ ([b, b + 2, b + 3, b + 4, b + 7, b + 9, b + 11] : List ℕ),
      (thm2AoNRed ds).1.IsBankrupt σ v := by
  set ds' := normalizePartition ds
  set K := ds'.sum / 2
  set M := 2 * K + 1
  set I := (thm2AoNRed ds).1
  have hlife : I.lifetime = 3 := thm2AoNRed_lifetime ds
  have hlen_I : I.debts.length = 48 + ds'.length := thm2AoNRed_debts_length ds
  have hdebt_at := thm2AoNRed_debt_at ds (ds' := ds') (K := K) (M := M) (I := I)
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  let brIdx : Fin 20 → Fin I.debts.length := fun k => ⟨8 + ds'.length + off + k.1, by
    rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega⟩
  have hbr_eq : ∀ k : Fin 20, I.debts[brIdx k] =
      ⟨(thm2BranchArcs b)[k.1].1, (thm2BranchArcs b)[k.1].2, 1, 1, 1⟩ := by
    intro k
    have hge : 8 + ds'.length ≤ (brIdx k).1 := by dsimp [brIdx]; omega
    obtain ⟨j, hj_eq, hj_d⟩ := (hdebt_at (brIdx k)).2.2.2.2.2.2.2.2.2 hge
    have hj_val : j.1 = off + k.1 := by dsimp [brIdx] at hj_eq; omega
    rw [hj_d]
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · fin_cases k <;> simp [hj_val, thm2AoNAllBranchDebts, thm2AoNBranchDebts, thm2BranchArcs_eq]
    · fin_cases k <;> simp [hj_val, thm2AoNAllBranchDebts, thm2AoNBranchDebts, thm2BranchArcs_eq]
  have hnot_path : ∀ e : Fin I.debts.length, e.1 < 4 + ds'.length →
      I.debts[e].creditor ≤ 4 := by
    intro e he
    by_cases h0 : e.1 = 0
    · rw [(hdebt_at e).1 h0]; dsimp only; omega
    · by_cases h1 : e.1 = 1
      · rw [(hdebt_at e).2.1 h1]; dsimp only; omega
      · by_cases h2 : e.1 < 2 + ds'.length
        · rw [(hdebt_at e).2.2.1 (by omega) h2]; dsimp only; omega
        · by_cases h3 : e.1 = 2 + ds'.length
          · rw [(hdebt_at e).2.2.2.1 h3]
          · have h4 : e.1 = 3 + ds'.length := by omega
            rw [(hdebt_at e).2.2.2.2.1 h4]
  have hbridge_start : ∀ e : Fin I.debts.length,
      4 + ds'.length ≤ e.1 → e.1 < 8 + ds'.length → σ e.1 1 = 0 := by
    intro e hge hlt
    apply hval.2.2.2.1 e 1 le_rfl
    have hcases : e.1 = 4 + ds'.length ∨ e.1 = 5 + ds'.length ∨
        e.1 = 6 + ds'.length ∨ e.1 = 7 + ds'.length := by omega
    rcases hcases with h | h | h | h
    · rw [(hdebt_at e).2.2.2.2.2.1 h]; dsimp only; omega
    · rw [(hdebt_at e).2.2.2.2.2.2.1 h]; dsimp only; omega
    · rw [(hdebt_at e).2.2.2.2.2.2.2.1 h]; dsimp only; omega
    · rw [(hdebt_at e).2.2.2.2.2.2.2.2.1 h]; dsimp only; omega
  have hinit0_le11 : ∀ v, b ≤ v → v ≤ b + 11 → I.initAsset v = 0 := by
    intro v hv1 hv2
    have hv32 : v < 32 := by rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    change ((⟨32, _, thm2AoNInitAssets K⟩ : IDMInstance).initAsset v) = 0
    rw [thm2AoNRed_initAsset K v hv32]
    rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (split_ifs <;> omega)
  let S1 : Finset ℕ := {b, b + 1, b + 2}
  have hS1_cut : ∀ e : Fin I.debts.length,
      I.debts[e].debtor ∈ S1 → I.debts[e].creditor ∉ S1 → σ e.1 1 = 0 := by
    refine sum_cash_one_cut I σ S1 ?_ hval (by omega) ?_ ?_
    · intro v hv; simp only [S1, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        (rcases hv with rfl | rfl | rfl <;> simp [I, thm2AoNRed])
    · intro v hv; simp only [S1, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> exact hinit0_le11 _ (by omega) (by omega)
    · intro e hdeb hcr
      by_cases hlt4 : e.1 < 4 + ds'.length
      · have := hnot_path e hlt4
        simp only [S1, Finset.mem_insert, Finset.mem_singleton] at hcr
        rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      · by_cases hlt8 : e.1 < 8 + ds'.length
        · exact hbridge_start e (by omega) hlt8
        · obtain ⟨j, _, hj⟩ := (hdebt_at e).2.2.2.2.2.2.2.2.2 (by omega)
          exfalso; rw [hj] at hdeb hcr
          have h5 : ∀ j : Fin 40,
              let d := thm2AoNAllBranchDebts[j.1]'(by rw [thm2AoNAllBranchDebts_len]; exact j.2)
              d.debtor ∉ ({5, 6, 7} : Finset ℕ) →
                d.creditor ∈ ({5, 6, 7} : Finset ℕ) → False := by decide
          have h18 : ∀ j : Fin 40,
              let d := thm2AoNAllBranchDebts[j.1]'(by rw [thm2AoNAllBranchDebts_len]; exact j.2)
              d.debtor ∉ ({18, 19, 20} : Finset ℕ) →
                d.creditor ∈ ({18, 19, 20} : Finset ℕ) → False := by decide
          rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact h5 j hdeb hcr
          · exact h18 j hdeb hcr
  have hσ_0 : σ (brIdx 0).1 1 = 0 := by
    apply hS1_cut (brIdx 0) <;> rw [hbr_eq 0] <;>
      rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hσ_4 : σ (brIdx 4).1 1 = 0 := by
    apply hS1_cut (brIdx 4) <;> rw [hbr_eq 4] <;>
      rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  let S2 : Finset ℕ := {b + 3, b + 4, b + 5, b + 6, b + 7, b + 8}
  have hS2_cut : ∀ e : Fin I.debts.length,
      I.debts[e].debtor ∈ S2 → I.debts[e].creditor ∉ S2 → σ e.1 1 = 0 := by
    refine sum_cash_one_cut I σ S2 ?_ hval (by omega) ?_ ?_
    · intro v hv; simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        (rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [I, thm2AoNRed])
    · intro v hv; simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hinit0_le11 _ (by omega) (by omega)
    · intro e hdeb hcr
      by_cases hlt4 : e.1 < 4 + ds'.length
      · have := hnot_path e hlt4
        simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hcr
        rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      · by_cases hlt8 : e.1 < 8 + ds'.length
        · exact hbridge_start e (by omega) hlt8
        · obtain ⟨j, hje, hj⟩ := (hdebt_at e).2.2.2.2.2.2.2.2.2 (by omega)
          rw [hj] at hdeb hcr
          have hj_eq : j.1 = off + 4 := by
            have h5 : ∀ j : Fin 40,
                let d := thm2AoNAllBranchDebts[j.1]'(by rw [thm2AoNAllBranchDebts_len]; exact j.2)
                d.debtor ∉ ({8, 9, 10, 11, 12, 13} : Finset ℕ) →
                  d.creditor ∈ ({8, 9, 10, 11, 12, 13} : Finset ℕ) → j.1 = 4 := by decide
            have h18 : ∀ j : Fin 40,
                let d := thm2AoNAllBranchDebts[j.1]'(by rw [thm2AoNAllBranchDebts_len]; exact j.2)
                d.debtor ∉ ({21, 22, 23, 24, 25, 26} : Finset ℕ) →
                  d.creditor ∈ ({21, 22, 23, 24, 25, 26} : Finset ℕ) → j.1 = 24 := by decide
            rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h5 j hdeb hcr
            · exact h18 j hdeb hcr
          have he_br : e = brIdx 4 := Fin.ext (by dsimp [brIdx]; omega)
          rw [he_br]; exact hσ_4
  have hσ_6 : σ (brIdx 6).1 1 = 0 := by
    apply hS2_cut (brIdx 6) <;> rw [hbr_eq 6] <;>
      rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hσ_13 : σ (brIdx 13).1 1 = 0 := by
    apply hS2_cut (brIdx 13) <;> rw [hbr_eq 13] <;>
      rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  let S3 : Finset ℕ := {b + 9, b + 10, b + 11}
  have hS3_cut : ∀ e : Fin I.debts.length,
      I.debts[e].debtor ∈ S3 → I.debts[e].creditor ∉ S3 → σ e.1 1 = 0 := by
    refine sum_cash_one_cut I σ S3 ?_ hval (by omega) ?_ ?_
    · intro v hv; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        (rcases hv with rfl | rfl | rfl <;> simp [I, thm2AoNRed])
    · intro v hv; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> exact hinit0_le11 _ (by omega) (by omega)
    · intro e hdeb hcr
      by_cases hlt4 : e.1 < 4 + ds'.length
      · have := hnot_path e hlt4
        simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hcr
        rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      · by_cases hlt8 : e.1 < 8 + ds'.length
        · exact hbridge_start e (by omega) hlt8
        · obtain ⟨j, hje, hj⟩ := (hdebt_at e).2.2.2.2.2.2.2.2.2 (by omega)
          rw [hj] at hdeb hcr
          have hj_eq : j.1 = off + 13 := by
            have h5 : ∀ j : Fin 40,
                let d := thm2AoNAllBranchDebts[j.1]'(by rw [thm2AoNAllBranchDebts_len]; exact j.2)
                d.debtor ∉ ({14, 15, 16} : Finset ℕ) →
                  d.creditor ∈ ({14, 15, 16} : Finset ℕ) → j.1 = 13 := by decide
            have h18 : ∀ j : Fin 40,
                let d := thm2AoNAllBranchDebts[j.1]'(by rw [thm2AoNAllBranchDebts_len]; exact j.2)
                d.debtor ∉ ({27, 28, 29} : Finset ℕ) →
                  d.creditor ∈ ({27, 28, 29} : Finset ℕ) → j.1 = 33 := by decide
            rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h5 j hdeb hcr
            · exact h18 j hdeb hcr
          have he_br : e = brIdx 13 := Fin.ext (by dsimp [brIdx]; omega)
          rw [he_br]; exact hσ_13
  have hσ_14 : σ (brIdx 14).1 1 = 0 := by
    apply hS3_cut (brIdx 14) <;> rw [hbr_eq 14] <;>
      rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hσ_18 : σ (brIdx 18).1 1 = 0 := by
    apply hS3_cut (brIdx 18) <;> rw [hbr_eq 18] <;>
      rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hb7_bank : I.IsBankrupt σ (b + 7) := by
    have hin_le : I.incoming σ (b + 7) 1 ≤ 1 := by
      dsimp only [IDMInstance.incoming_eq]
      have honly : ∀ e : Fin I.debts.length, e ≠ brIdx 9 →
          (if I.debts[e].creditor = b + 7 then σ e.1 1 else 0) = 0 := by
        intro e hne
        split_ifs with hcr
        · by_cases hlt4 : e.1 < 4 + ds'.length
          · exfalso; have := hnot_path e hlt4
            rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
          · by_cases hlt8 : e.1 < 8 + ds'.length
            · exact hbridge_start e (by omega) hlt8
            · exfalso
              obtain ⟨j, hje, hj⟩ := (hdebt_at e).2.2.2.2.2.2.2.2.2 (by omega)
              rw [hj] at hcr
              have h5 : ∀ j : Fin 40,
                  (thm2AoNAllBranchDebts[j.1]'(by
                    rw [thm2AoNAllBranchDebts_len]; exact j.2)).creditor = 12 → j.1 = 9 := by
                decide
              have h18 : ∀ j : Fin 40,
                  (thm2AoNAllBranchDebts[j.1]'(by
                    rw [thm2AoNAllBranchDebts_len]; exact j.2)).creditor = 25 → j.1 = 29 := by
                decide
              have hj_eq : j.1 = off + 9 := by
                rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact h5 j hcr
                · exact h18 j hcr
              exact hne (Fin.ext (by dsimp [brIdx]; omega))
        · rfl
      rw [Finset.sum_eq_single (brIdx 9) (fun e _ hne => honly e hne) (by simp)]
      have hc9 : I.debts[brIdx 9].creditor = b + 7 := by
        rw [hbr_eq 9]; rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
      simp only [hc9, ↓reduceIte]
      have htp := hval.2.2.1 (brIdx 9)
      dsimp only [IDMInstance.totalPaid_eq, IDMInstance.paidBy_eq] at htp
      have hle_sum : σ (brIdx 9).1 1 ≤ ∑ τ ∈ Finset.Icc 1 I.lifetime, σ (brIdx 9).1 τ :=
        Finset.single_le_sum (f := fun τ => σ (brIdx 9).1 τ)
          (fun τ hτ => hval.1.nonneg (brIdx 9) (Finset.mem_Icc.mp hτ).1 (Finset.mem_Icc.mp hτ).2)
          (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      have hamt : I.debts[brIdx 9].amount = 1 := by rw [hbr_eq 9]
      rw [hamt] at htp; norm_num at htp; linarith
    have hv32 : b + 7 < I.numNodes := by
      rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [I, thm2AoNRed]
    have hcash := hval.2.1 (b + 7) hv32 1 (by omega)
    dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq] at hcash
    rw [hIcc1, Finset.sum_singleton, add_zero, hinit0_le11 (b + 7) (by omega) (by omega)] at hcash
    have hne_br : brIdx 10 ≠ brIdx 11 := by
      intro h; have := congrArg Fin.val h; dsimp [brIdx] at this; omega
    have hdeb10 : I.debts[brIdx 10].debtor = b + 7 := by
      rw [hbr_eq 10]; rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hdeb11 : I.debts[brIdx 11].debtor = b + 7 := by
      rw [hbr_eq 11]; rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hout_ge : σ (brIdx 10).1 1 + σ (brIdx 11).1 1 ≤ I.outgoing σ (b + 7) 1 := by
      dsimp only [IDMInstance.outgoing_eq]
      have hsub : ({brIdx 10, brIdx 11} : Finset (Fin I.debts.length)) ⊆ Finset.univ :=
        Finset.subset_univ _
      calc σ (brIdx 10).1 1 + σ (brIdx 11).1 1
          = ∑ e ∈ ({brIdx 10, brIdx 11} : Finset (Fin I.debts.length)),
              (if I.debts[e].debtor = b + 7 then σ e.1 1 else 0) := by
            rw [Finset.sum_pair hne_br, hdeb10, hdeb11]; simp
        _ ≤ ∑ e : Fin I.debts.length, if I.debts[e].debtor = b + 7 then σ e.1 1 else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => by
              split_ifs
              · exact hval.1.nonneg e le_rfl (by omega)
              · exact le_rfl
    have hmv10 := hval.1 (brIdx 10) 1 le_rfl (by omega)
    have hmv11 := hval.1 (brIdx 11) 1 le_rfl (by omega)
    have ha10 : I.debts[brIdx 10].amount = 1 := by rw [hbr_eq 10]
    have ha11 : I.debts[brIdx 11].amount = 1 := by rw [hbr_eq 11]
    rw [ha10] at hmv10; rw [ha11] at hmv11
    norm_num at hcash
    rcases hmv10 with h0 | h1
    · refine ⟨1, brIdx 10, hdeb10, by rw [hbr_eq 10], by omega, ?_⟩
      dsimp only [IDMInstance.paidBy_eq]; rw [hIcc1, Finset.sum_singleton, h0, ha10]; norm_num
    · norm_num at h1
      have h0' : σ (brIdx 11).1 1 = 0 := by
        rcases hmv11 with h | h
        · exact h
        · norm_num at h; linarith
      refine ⟨1, brIdx 11, hdeb11, by rw [hbr_eq 11], by omega, ?_⟩
      dsimp only [IDMInstance.paidBy_eq]; rw [hIcc1, Finset.sum_singleton, h0', ha11]; norm_num
  have hmk_bank : ∀ k : Fin 20, ∀ u, I.debts[brIdx k].debtor = u → σ (brIdx k).1 1 = 0 →
      I.IsBankrupt σ u := by
    intro k u hdeb hzero
    refine ⟨1, brIdx k, hdeb, by rw [hbr_eq k], by omega, ?_⟩
    dsimp only [IDMInstance.paidBy_eq]; rw [hIcc1, Finset.sum_singleton, hzero, hbr_eq k]
    norm_num
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with hveq | hveq | hveq | hveq | hveq | hveq | hveq
  · rw [hveq]
    exact hmk_bank 0 b (by rw [hbr_eq 0]; rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide) hσ_0
  · rw [hveq]
    exact hmk_bank 4 (b + 2)
      (by rw [hbr_eq 4]; rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide) hσ_4
  · rw [hveq]
    exact hmk_bank 13 (b + 3)
      (by rw [hbr_eq 13]; rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide) hσ_13
  · rw [hveq]
    exact hmk_bank 6 (b + 4)
      (by rw [hbr_eq 6]; rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide) hσ_6
  · rw [hveq]; exact hb7_bank
  · rw [hveq]
    exact hmk_bank 14 (b + 9)
      (by rw [hbr_eq 14]; rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide) hσ_14
  · rw [hveq]
    exact hmk_bank 18 (b + 11)
      (by rw [hbr_eq 18]; rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide) hσ_18

private lemma thm2AoN_forced_all_bankrupt (ds : List ℕ) {σ : Schedule}
    (hval : (thm2AoNRed ds).1.IsValidSchedule .AoN σ) :
    ∀ v ∈ thm2AoNForcedDebtors, (thm2AoNRed ds).1.IsBankrupt σ v := by
  set ds' := normalizePartition ds
  set K := ds'.sum / 2
  set M := 2 * K + 1
  set I := (thm2AoNRed ds).1
  have hlife : I.lifetime = 3 := thm2AoNRed_lifetime ds
  have hlen_I : I.debts.length = 48 + ds'.length := thm2AoNRed_debts_length ds
  have hdebt_at := thm2AoNRed_debt_at ds (ds' := ds') (K := K) (M := M) (I := I)
  have hA := thm2AoN_branch_bankrupt ds hval 5 0 (Or.inl ⟨rfl, rfl⟩)
  have hB := thm2AoN_branch_bankrupt ds hval 18 20 (Or.inr ⟨rfl, rfl⟩)
  let S_top : Finset ℕ := {0, 2, 3, 4}
  have htop_nonneg : 0 ≤ ∑ v ∈ S_top, I.cash σ v 3 := by
    refine Finset.sum_nonneg fun v hv => hval.2.1 v ?_ 3 (by omega)
    simp only [S_top, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [I, thm2AoNRed]
  have hcut := sum_cash_eq_cut I σ S_top 3
  have hinit_top : (∑ v ∈ S_top, (I.initAsset v : ℚ)) = (2 * K : ℚ) := by
    have h0 : I.initAsset 0 = 2 * K := by
      change ((⟨32, _, thm2AoNInitAssets K⟩ : IDMInstance).initAsset 0) = 2 * K
      rw [thm2AoNRed_initAsset K 0 (by omega)]; simp
    have h2 : I.initAsset 2 = 0 := by
      change ((⟨32, _, thm2AoNInitAssets K⟩ : IDMInstance).initAsset 2) = 0
      rw [thm2AoNRed_initAsset K 2 (by omega)]; simp
    have h3 : I.initAsset 3 = 0 := by
      change ((⟨32, _, thm2AoNInitAssets K⟩ : IDMInstance).initAsset 3) = 0
      rw [thm2AoNRed_initAsset K 3 (by omega)]; simp
    have h4 : I.initAsset 4 = 0 := by
      change ((⟨32, _, thm2AoNInitAssets K⟩ : IDMInstance).initAsset 4) = 0
      rw [thm2AoNRed_initAsset K 4 (by omega)]; simp
    have h0' : (0 : ℕ) ∉ ({2, 3, 4} : Finset ℕ) := by decide
    have h2' : (2 : ℕ) ∉ ({3, 4} : Finset ℕ) := by decide
    have h3' : (3 : ℕ) ∉ ({4} : Finset ℕ) := by decide
    dsimp [S_top]
    rw [Finset.sum_insert h0', Finset.sum_insert h2', Finset.sum_insert h3', Finset.sum_singleton,
      h0, h2, h3, h4]
    norm_num
  have hno_enter_top : ∀ e : Fin I.debts.length,
      I.debts[e].creditor ∈ S_top → I.debts[e].debtor ∈ S_top := by
    intro e hcr
    by_cases h0 : e.1 = 0
    · rw [(hdebt_at e).1 h0]; simp [S_top]
    · by_cases h1 : e.1 = 1
      · rw [(hdebt_at e).2.1 h1]; simp [S_top]
      · by_cases h2 : e.1 < 2 + ds'.length
        · rw [(hdebt_at e).2.2.1 (by omega) h2]; simp [S_top]
        · by_cases h3 : e.1 = 2 + ds'.length
          · rw [(hdebt_at e).2.2.2.1 h3]; simp [S_top]
          · by_cases h4 : e.1 = 3 + ds'.length
            · rw [(hdebt_at e).2.2.2.2.1 h4]; simp [S_top]
            · by_cases h5 : e.1 = 4 + ds'.length
              · rw [(hdebt_at e).2.2.2.2.2.1 h5]; simp [S_top]
              · by_cases h6 : e.1 = 5 + ds'.length
                · rw [(hdebt_at e).2.2.2.2.2.2.1 h6]; simp [S_top]
                · by_cases h7 : e.1 = 6 + ds'.length
                  · rw [(hdebt_at e).2.2.2.2.2.2.2.1 h7]; simp [S_top]
                  · by_cases h8 : e.1 = 7 + ds'.length
                    · rw [(hdebt_at e).2.2.2.2.2.2.2.2.1 h8]; simp [S_top]
                    · obtain ⟨j, _, hj⟩ := (hdebt_at e).2.2.2.2.2.2.2.2.2 (by omega)
                      exfalso; rw [hj] at hcr
                      have hbr : ∀ j : Fin 40,
                          (thm2AoNAllBranchDebts[j.1]'(by
                            rw [thm2AoNAllBranchDebts_len]; exact j.2)).creditor
                              ∉ ({0, 2, 3, 4} : Finset ℕ) := by decide
                      exact hbr j hcr
  have hterm_le : ∀ e : Fin I.debts.length,
      (if I.debts[e].creditor ∈ S_top then IDMInstance.paidBy σ e.1 3 else 0) -
        (if I.debts[e].debtor ∈ S_top then IDMInstance.paidBy σ e.1 3 else 0) ≤ 0 := by
    intro e
    have hp := paidBy_nonneg_of_valid hval e (t := 3) (by omega)
    by_cases hc : I.debts[e].creditor ∈ S_top
    · have hd := hno_enter_top e hc
      simp only [hc, hd, ite_true, sub_self, le_rfl]
    · by_cases hd : I.debts[e].debtor ∈ S_top
      · simp only [hc, hd, ite_false, ite_true, zero_sub, neg_nonpos]; exact hp
      · simp only [hc, hd, ite_false, sub_self, le_rfl]
  have htop_out_le : ∀ e₀ : Fin I.debts.length,
      I.debts[e₀].debtor ∈ S_top → I.debts[e₀].creditor ∉ S_top →
      IDMInstance.paidBy σ e₀.1 3 ≤ (2 * K : ℚ) := by
    intro e₀ hd hc
    have hsum_le : (∑ e : Fin I.debts.length,
        ((if I.debts[e].creditor ∈ S_top then IDMInstance.paidBy σ e.1 3 else 0) -
         (if I.debts[e].debtor ∈ S_top then IDMInstance.paidBy σ e.1 3 else 0))) ≤
        -IDMInstance.paidBy σ e₀.1 3 := by
      have hsingle : (if I.debts[e₀].creditor ∈ S_top then IDMInstance.paidBy σ e₀.1 3 else 0) -
          (if I.debts[e₀].debtor ∈ S_top then IDMInstance.paidBy σ e₀.1 3 else 0) =
          -IDMInstance.paidBy σ e₀.1 3 := by
        simp only [hc, hd, ite_false, ite_true, zero_sub]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₀), hsingle]
      have hrest : (∑ e ∈ Finset.univ.erase e₀,
          ((if I.debts[e].creditor ∈ S_top then IDMInstance.paidBy σ e.1 3 else 0) -
           (if I.debts[e].debtor ∈ S_top then IDMInstance.paidBy σ e.1 3 else 0))) ≤ 0 :=
        Finset.sum_nonpos fun e _ => hterm_le e
      linarith
    linarith
  have h2_bank : I.IsBankrupt σ 2 := by
    let e21 : Fin I.debts.length := ⟨4 + ds'.length, by omega⟩
    have he21 : I.debts[e21] = ⟨2, 1, M, 3, 3⟩ := (hdebt_at e21).2.2.2.2.2.1 rfl
    have hp := htop_out_le e21 (by simp [he21, S_top]) (by simp [he21, S_top])
    refine ⟨3, e21, by simp [he21], by simp [he21], by omega, ?_⟩
    rw [he21]; dsimp only
    have hlt : (2 * K : ℚ) < ((2 * K + 1 : ℕ) : ℚ) := by push_cast; linarith
    exact lt_of_le_of_lt hp hlt
  have h4_bank : I.IsBankrupt σ 4 := by
    let e45 : Fin I.debts.length := ⟨6 + ds'.length, by omega⟩
    have he45 : I.debts[e45] = ⟨4, 5, M, 3, 3⟩ := (hdebt_at e45).2.2.2.2.2.2.2.1 rfl
    have hp := htop_out_le e45 (by simp [he45, S_top]) (by simp [he45, S_top])
    refine ⟨3, e45, by simp [he45], by simp [he45], by omega, ?_⟩
    rw [he45]; dsimp only
    have hlt : (2 * K : ℚ) < ((2 * K + 1 : ℕ) : ℚ) := by push_cast; linarith
    exact lt_of_le_of_lt hp hlt
  intro v hv
  simp only [thm2AoNForcedDebtors, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | hv'
  · exact h2_bank
  · exact h4_bank
  · rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · exact hA 5 (by decide)
    · exact hA 7 (by decide)
    · exact hA 8 (by decide)
    · exact hA 9 (by decide)
    · exact hA 12 (by decide)
    · exact hA 14 (by decide)
    · exact hA 16 (by decide)
    · exact hB 18 (by decide)
    · exact hB 20 (by decide)
    · exact hB 21 (by decide)
    · exact hB 22 (by decide)
    · exact hB 25 (by decide)
    · exact hB 27 (by decide)
    · exact hB 29 (by decide)

theorem thm2AoNRed_sound (ds : List ℕ) :
    thm2AoNRed ds ∈ BankruptcyMinimization .AoN → normalizePartition ds ∈ Partition := by
  obtain ⟨hne, _, hpos⟩ := normalizePartition_valid ds
  set ds' := normalizePartition ds
  set K := ds'.sum / 2
  set M := 2 * K + 1
  set I := (thm2AoNRed ds).1
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hlife : I.lifetime = 3 := thm2AoNRed_lifetime ds
  have hlen_I : I.debts.length = 48 + ds'.length := thm2AoNRed_debts_length ds
  have hdebt_at := thm2AoNRed_debt_at ds (ds' := ds') (K := K) (M := M) (I := I)
  rintro ⟨_, σ, hval, hcnt⟩
  have hforced := thm2AoN_forced_all_bankrupt ds hval
  change I.IsValidSchedule .AoN σ at hval
  classical
  rw [IDMInstance.bankruptcyCount_eq_card] at hcnt
  have hcnt' : ((Finset.range I.numNodes).filter (I.IsBankrupt σ)).card ≤ 16 := hcnt
  have hF_sub :
      thm2AoNForcedDebtors.toFinset ⊆ (Finset.range I.numNodes).filter (I.IsBankrupt σ) := by
    intro v hv
    have hv' := List.mem_toFinset.mp hv
    have hv32 : v < 32 := by
      simp only [thm2AoNForcedDebtors, List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv32, hforced v hv'⟩
  have hF_card : thm2AoNForcedDebtors.toFinset.card = 16 := by decide
  have hB_eq : thm2AoNForcedDebtors.toFinset = (Finset.range I.numNodes).filter (I.IsBankrupt σ) :=
    Finset.eq_of_subset_of_card_le hF_sub (by omega)
  have hnb3 : ¬ I.IsBankrupt σ 3 := by
    intro hb
    have hmem : 3 ∈ thm2AoNForcedDebtors.toFinset := by
      rw [hB_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp [I, thm2AoNRed]), hb⟩
    have := List.mem_toFinset.mp hmem
    revert this; decide
  have h3_in_ge : (K : ℚ) ≤ I.incoming σ 3 1 := by
    let e3 : Fin I.debts.length := ⟨2 + ds'.length, by omega⟩
    have he3 : I.debts[e3] = ⟨3, 4, K, 1, 1⟩ := (hdebt_at e3).2.2.2.1 rfl
    have hpay : (K : ℚ) ≤ σ e3.1 1 := by
      by_contra hlt; push Not at hlt
      apply hnb3
      refine ⟨1, e3, by simp [he3], by simp [he3], by omega, ?_⟩
      dsimp only [IDMInstance.paidBy_eq]; rw [hIcc1, Finset.sum_singleton]; simpa [he3] using hlt
    have hcash := hval.2.1 3 (by simp [I, thm2AoNRed]) 1 (by omega)
    dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq] at hcash
    rw [hIcc1, Finset.sum_singleton, add_zero] at hcash
    have hinit : I.initAsset 3 = 0 := by
      change ((⟨32, _, thm2AoNInitAssets K⟩ : IDMInstance).initAsset 3) = 0
      rw [thm2AoNRed_initAsset K 3 (by omega)]; simp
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
        · by_cases h2 : e.1 < 2 + ds'.length
          · exfalso; have hd := (hdebt_at e).2.2.1 (by omega) h2; rw [hd] at hcr; simp at hcr
          · by_cases h3 : e.1 = 2 + ds'.length
            · exfalso; have hd := (hdebt_at e).2.2.2.1 h3; rw [hd] at hcr; simp at hcr
            · by_cases h4 : e.1 = 3 + ds'.length
              · exfalso; have hd := (hdebt_at e).2.2.2.2.1 h4; rw [hd] at hcr; simp at hcr
              · by_cases h5 : e.1 = 4 + ds'.length
                · exfalso; have hd := (hdebt_at e).2.2.2.2.2.1 h5; rw [hd] at hcr; simp at hcr
                · by_cases h6 : e.1 = 5 + ds'.length
                  · have hd := (hdebt_at e).2.2.2.2.2.2.1 h6
                    exact hval.2.2.2.1 e 1 le_rfl (by rw [hd]; dsimp only; omega)
                  · by_cases h7 : e.1 = 6 + ds'.length
                    · exfalso; have hd := (hdebt_at e).2.2.2.2.2.2.2.1 h7
                      rw [hd] at hcr; simp at hcr
                    · by_cases h8 : e.1 = 7 + ds'.length
                      · exfalso; have hd := (hdebt_at e).2.2.2.2.2.2.2.2.1 h8
                        rw [hd] at hcr; simp at hcr
                      · exfalso
                        obtain ⟨j, _, hj⟩ := (hdebt_at e).2.2.2.2.2.2.2.2.2 (by omega)
                        rw [hj] at hcr
                        have hbr : ∀ j : Fin 40,
                            (thm2AoNAllBranchDebts[j.1]'(by
                              rw [thm2AoNAllBranchDebts_len]; exact j.2)).creditor ≠ 2 := by decide
                        exact hbr j hcr
      · rfl
    rw [Finset.sum_eq_single e0 (fun e _ hne => hother e hne) (by simp)]
    simp only [he0, ↓reduceIte]
    have htp := hval.2.2.1 e0
    dsimp only [IDMInstance.totalPaid_eq, IDMInstance.paidBy_eq] at htp
    rw [hlife] at htp
    have hle_sum : σ e0.1 1 ≤ ∑ τ ∈ Finset.Icc 1 3, σ e0.1 τ :=
      Finset.single_le_sum (f := fun τ => σ e0.1 τ)
        (fun τ hτ => hval.1.nonneg e0 (Finset.mem_Icc.mp hτ).1
          (by rw [hlife]; exact (Finset.mem_Icc.mp hτ).2))
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rw [he0] at htp; dsimp only at htp
    linarith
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
            · by_cases h5 : e.1 = 4 + ds'.length
              · rw [(hdebt_at e).2.2.2.2.2.1 h5]
                simp only [Nat.reduceEqDiff, ↓reduceIte]
                exact (show 0 = σ e.1 1 from (hval.2.2.2.1 e 1 le_rfl
                  (by rw [(hdebt_at e).2.2.2.2.2.1 h5]; dsimp only; omega)).symm)
              · by_cases h6 : e.1 = 5 + ds'.length
                · rw [(hdebt_at e).2.2.2.2.2.2.1 h6]; simp
                · by_cases h7 : e.1 = 6 + ds'.length
                  · rw [(hdebt_at e).2.2.2.2.2.2.2.1 h7]; simp
                  · by_cases h8 : e.1 = 7 + ds'.length
                    · rw [(hdebt_at e).2.2.2.2.2.2.2.2.1 h8]; simp
                    · obtain ⟨j, _, hj⟩ := (hdebt_at e).2.2.2.2.2.2.2.2.2 (by omega)
                      rw [hj]
                      have hne2 : ∀ j : Fin 40, (thm2AoNAllBranchDebts[j.1]'(by
                          rw [thm2AoNAllBranchDebts_len]; exact j.2)).debtor ≠ 2 := by
                        decide
                      have hne3 : ∀ j : Fin 40, (thm2AoNAllBranchDebts[j.1]'(by
                          rw [thm2AoNAllBranchDebts_len]; exact j.2)).creditor ≠ 3 := by
                        decide
                      simp [hne2 j, hne3 j]
  have h2_out_le : I.outgoing σ 2 1 ≤ (K : ℚ) := by
    have hcash := hval.2.1 2 (by simp [I, thm2AoNRed]) 1 (by omega)
    dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq] at hcash
    rw [hIcc1, Finset.sum_singleton, add_zero] at hcash
    have hinit : I.initAsset 2 = 0 := by
      change ((⟨32, _, thm2AoNInitAssets K⟩ : IDMInstance).initAsset 2) = 0
      rw [thm2AoNRed_initAsset K 2 (by omega)]; simp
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
          · by_cases h0 : e.1 = 0
            · exfalso; rw [(hdebt_at e).1 h0] at hdeb; simp at hdeb
            · by_cases h1 : e.1 = 1
              · exfalso; rw [(hdebt_at e).2.1 h1] at hdeb; simp at hdeb
              · by_cases h2 : e.1 < 2 + ds'.length
                · exfalso; apply hne
                  exact Finset.mem_map.mpr ⟨⟨e.1 - 2, by omega⟩, Finset.mem_univ _,
                    Fin.ext (by rw [hemb]; dsimp only; omega)⟩
                · by_cases h3 : e.1 = 2 + ds'.length
                  · exfalso; rw [(hdebt_at e).2.2.2.1 h3] at hdeb; simp at hdeb
                  · by_cases h4 : e.1 = 3 + ds'.length
                    · exfalso; rw [(hdebt_at e).2.2.2.2.1 h4] at hdeb; simp at hdeb
                    · by_cases h5 : e.1 = 4 + ds'.length
                      · exact hval.2.2.2.1 e 1 le_rfl
                          (by rw [(hdebt_at e).2.2.2.2.2.1 h5]; dsimp only; omega)
                      · by_cases h6 : e.1 = 5 + ds'.length
                        · exfalso; rw [(hdebt_at e).2.2.2.2.2.2.1 h6] at hdeb; simp at hdeb
                        · by_cases h7 : e.1 = 6 + ds'.length
                          · exfalso; rw [(hdebt_at e).2.2.2.2.2.2.2.1 h7] at hdeb; simp at hdeb
                          · by_cases h8 : e.1 = 7 + ds'.length
                            · exfalso; rw [(hdebt_at e).2.2.2.2.2.2.2.2.1 h8] at hdeb; simp at hdeb
                            · exfalso
                              obtain ⟨j, _, hj⟩ := (hdebt_at e).2.2.2.2.2.2.2.2.2 (by omega)
                              rw [hj] at hdeb
                              have hbr : ∀ j : Fin 40,
                                  (thm2AoNAllBranchDebts[j.1]'(by
                                    rw [thm2AoNAllBranchDebts_len]; exact j.2)).debtor ≠ 2 := by
                                decide
                              exact hbr j hdeb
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
      have hamt : (I.debts[ei].amount : ℚ) = (ds'[i] : ℚ) := by rw [hd]; simp [ei]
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

end Papers.arxiv_2403_02198
