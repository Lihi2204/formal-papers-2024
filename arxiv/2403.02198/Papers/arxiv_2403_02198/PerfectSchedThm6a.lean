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

public import CslibFrontier.Computability.Complexity.Problems.Partition
public import Papers.arxiv_2403_02198.CanonicalAndNP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Finset Turing.MultiTapeTM ComputableInPolyTime

/-! ### Theorem 6(a): Weak NP-Completeness of AoN `PerfectScheduling` on Path of Length 3 (`T=2`) -/

/-- Fixed YES-instance for Theorem 6(a) (`IsDirectedPath 3`, `lifetime = 2`, AoN-perfect). -/
@[expose] def thm6aYesInstance : IDMInstance :=
  ⟨4, [⟨0, 1, 1, 1, 1⟩, ⟨0, 1, 1, 2, 2⟩, ⟨1, 2, 1, 1, 2⟩, ⟨1, 2, 1, 1, 2⟩,
       ⟨2, 3, 1, 1, 1⟩, ⟨2, 3, 1, 2, 2⟩], [2, 0, 0, 0]⟩

/-- Fixed NO-instance for Theorem 6(a) and 6(b) (`IsDirectedPath 3`, `lifetime = 2`, not
AoN-perfect). -/
@[expose] def thm6NoInstance : IDMInstance :=
  ⟨4, [⟨0, 1, 1, 1, 1⟩, ⟨0, 1, 1, 2, 2⟩, ⟨1, 2, 2, 1, 2⟩,
       ⟨2, 3, 1, 1, 1⟩, ⟨2, 3, 1, 2, 2⟩], [2, 0, 0, 0]⟩

lemma thm6aYesInstance_props :
    thm6aYesInstance ∈ PerfectScheduling .AoN ∧ thm6aYesInstance.IsDirectedPath 3 ∧
      thm6aYesInstance.lifetime = 2 := by
  refine ⟨⟨by decide, fun e t =>
      if (e = 0 ∨ e = 2 ∨ e = 4) ∧ t = 1 then 1
      else if (e = 1 ∨ e = 3 ∨ e = 5) ∧ t = 2 then 1 else 0, ?_⟩,
    ⟨rfl, by decide, by decide⟩, by decide⟩
  rw [IDMInstance.IsPerfectSchedule_eq, IDMInstance.isPerfectScheduleWithBailout_iff]
  have hlife : thm6aYesInstance.lifetime = 2 := by decide
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro e t _ _
    fin_cases e <;> (simp only [thm6aYesInstance, Fin.getElem_fin]; split_ifs <;> norm_num)
  · intro v hv t ht
    rw [hlife] at ht; dsimp only [thm6aYesInstance] at hv
    have hIcc0 : Finset.Icc 1 0 = ∅ := by decide
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    interval_cases t <;> interval_cases v
    all_goals
      simp only [IDMInstance.cashWithBailout_eq, IDMInstance.initAsset_eq, IDMInstance.incoming_eq,
        IDMInstance.outgoing_eq, hIcc0, hIcc1, hIcc2, Fin.sum_univ_def]
      simp [thm6aYesInstance, List.finRange_succ, Fin.getElem_fin]
    norm_num
  · intro e; rw [IDMInstance.totalPaid_eq, hlife]
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    fin_cases e <;> simp [thm6aYesInstance, IDMInstance.paidBy_eq, hIcc2]
  · intro e t _ hlt; fin_cases e <;> simp [thm6aYesInstance] at hlt ⊢ <;> omega
  · intro v _ t ⟨_, htT, e, _, ⟨hdt, _, hov⟩, _⟩
    rw [hlife] at htT
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    fin_cases e <;> (simp [thm6aYesInstance] at hdt; interval_cases t <;>
      simp [thm6aYesInstance, IDMInstance.paidBy_eq, hIcc2] at hov)
  · intro e
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    fin_cases e <;> simp [thm6aYesInstance, IDMInstance.paidBy_eq, hIcc2]

lemma thm6NoInstance_props :
    thm6NoInstance ∉ PerfectScheduling .AoN ∧ thm6NoInstance.IsDirectedPath 3 ∧
      thm6NoInstance.lifetime = 2 := by
  refine ⟨?_, ⟨rfl, by decide, by decide⟩, by decide⟩
  rintro ⟨_, σ, hperf⟩
  have hval := hperf.1
  have hfull := (IDMInstance.isPerfectScheduleWithBailout_iff.mp hperf).2
  have hlife : thm6NoInstance.lifetime = 2 := by decide
  have h0 : σ 0 1 = 1 := by
    have := hfull ⟨0, by decide⟩; simpa [thm6NoInstance, IDMInstance.paidBy_eq] using this
  have h1 : σ 1 1 = 0 := hval.2.2.2.1 ⟨1, by decide⟩ 1 le_rfl (by decide)
  have h3 : σ 3 1 = 1 := by
    have := hfull ⟨3, by decide⟩; simpa [thm6NoInstance, IDMInstance.paidBy_eq] using this
  have h4 : σ 4 1 = 0 := hval.2.2.2.1 ⟨4, by decide⟩ 1 le_rfl (by decide)
  have hc1 := hval.2.1 1 (by decide) 1 (by rw [hlife]; decide)
  have hc2 := hval.2.1 2 (by decide) 1 (by rw [hlife]; decide)
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  simp only [IDMInstance.cashWithBailout_eq, IDMInstance.initAsset_eq, IDMInstance.incoming_eq,
    IDMInstance.outgoing_eq, hIcc1, Finset.sum_singleton, Fin.sum_univ_def] at hc1 hc2
  have hc1' : σ 2 1 ≤ 1 := by
    simpa [thm6NoInstance, List.finRange_succ, Fin.getElem_fin, h0, h1, h3, h4] using hc1
  have hc2' : 1 ≤ σ 2 1 := by
    simpa [thm6NoInstance, List.finRange_succ, Fin.getElem_fin, h0, h1, h3, h4] using hc2
  have haon : σ 2 1 = 0 ∨ σ 2 1 = 2 := by
    have := hval.1 ⟨2, by decide⟩ 1 le_rfl (by rw [hlife]; decide)
    simpa [thm6NoInstance] using this
  rcases haon with h2 | h2 <;> (rw [h2] at hc1' hc2'; linarith)

/-- Reduction from `Cslib.Complexity.Partition` to `AoN PerfectScheduling` on a directed path of
length 3 with `T = 2` (Figure 14, `tcs_idm.tex:1576-1618`). -/
@[expose] def thm6aRed (L : List ℕ) : IDMInstance :=
  let L' := L.filter fun a => decide (a ≠ 0)
  let s := L'.sum
  if L'.isEmpty then thm6aYesInstance
  else if s % 2 = 1 then thm6NoInstance
  else
    let k := s / 2
    ⟨4, [⟨0, 1, k, 1, 1⟩, ⟨0, 1, k, 2, 2⟩] ++ (L'.map fun a => ⟨1, 2, a, 1, 2⟩) ++
        [⟨2, 3, k, 1, 1⟩, ⟨2, 3, k, 2, 2⟩],
      [2 * k, 0, 0, 0]⟩

private lemma filter_ne_zero_sum (L : List ℕ) :
    (L.filter fun a => decide (a ≠ 0)).sum = L.sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.filter_cons]
    by_cases h : a = 0
    · subst h
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.sum_cons, zero_add, ih]
    · simp only [ne_eq, h, not_false_eq_true, decide_true, ↓reduceIte, List.sum_cons, ih]

private lemma partition_filter_ne_zero (L : List ℕ) :
    L ∈ Partition ↔ (L.filter fun a => decide (a ≠ 0)) ∈ Partition := by
  rw [mem_Partition_iff_sublist, mem_Partition_iff_sublist, filter_ne_zero_sum]
  constructor
  · rintro ⟨s, hs, hsum⟩
    exact ⟨s.filter fun a => decide (a ≠ 0), hs.filter _, by rw [filter_ne_zero_sum, hsum]⟩
  · rintro ⟨s, hs, hsum⟩
    exact ⟨s, hs.trans (List.filter_sublist), hsum⟩

private lemma thm6aRed_mem_iff (L : List ℕ) :
    thm6aRed L ∈ (PerfectScheduling .AoN ∩ {I | I.IsDirectedPath 3 ∧ I.lifetime = 2}) ↔
      L ∈ Partition := by
  rw [partition_filter_ne_zero L]
  set L' := L.filter fun a => decide (a ≠ 0)
  set s := L'.sum
  unfold thm6aRed
  dsimp only
  split_ifs with hemp hodd
  · have hnil : L' = [] := List.isEmpty_iff.mp hemp
    rw [hnil]
    exact ⟨fun _ => (mem_Partition_iff_sublist).mpr ⟨[], List.Sublist.slnil, by simp⟩,
      fun _ => ⟨thm6aYesInstance_props.1, thm6aYesInstance_props.2⟩⟩
  · refine ⟨fun h => absurd h.1 thm6NoInstance_props.1, fun h => ?_⟩
    obtain ⟨t, _, ht⟩ := mem_Partition_iff_sublist.mp h
    have hodd' : s % 2 = 1 := hodd
    have : 2 * t.sum = s := ht; omega
  · set k := s / 2
    have hpos : ∀ a ∈ L', 1 ≤ a := fun a ha => by
      have := (List.mem_filter.mp ha).2; simp at this; omega
    have hne : L' ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hemp)
    obtain ⟨a0, ha0⟩ := List.exists_mem_of_ne_nil L' hne
    have hs_pos : 1 ≤ s :=
      (hpos a0 ha0).trans (List.single_le_sum (fun _ _ => Nat.zero_le _) a0 ha0)
    have h2k : 2 * k = s := by
      have : s % 2 ≠ 1 := hodd
      omega
    have hk1 : 1 ≤ k := by omega
    set I : IDMInstance :=
      ⟨4, [⟨0, 1, k, 1, 1⟩, ⟨0, 1, k, 2, 2⟩] ++ (L'.map fun a => ⟨1, 2, a, 1, 2⟩) ++
          [⟨2, 3, k, 1, 1⟩, ⟨2, 3, k, 2, 2⟩],
        [2 * k, 0, 0, 0]⟩
    have hwf : I.IsWellFormed := by
      refine ⟨rfl, fun d hd => ?_⟩
      simp only [I, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hd
      rcases hd with ((rfl | rfl) | ⟨a, ha, rfl⟩) | (rfl | rfl)
      · exact ⟨by dsimp only [I]; omega, by dsimp only [I]; omega, by dsimp only; omega,
          by dsimp only; omega, by dsimp only; omega⟩
      · exact ⟨by dsimp only [I]; omega, by dsimp only [I]; omega, by dsimp only; omega,
          by dsimp only; omega, by dsimp only; omega⟩
      · have := hpos a ha
        exact ⟨by dsimp only [I]; omega, by dsimp only [I]; omega, by dsimp only; omega,
          by dsimp only; omega, by dsimp only; omega⟩
      · exact ⟨by dsimp only [I]; omega, by dsimp only [I]; omega, by dsimp only; omega,
          by dsimp only; omega, by dsimp only; omega⟩
      · exact ⟨by dsimp only [I]; omega, by dsimp only [I]; omega, by dsimp only; omega,
          by dsimp only; omega, by dsimp only; omega⟩
    have hpath : I.IsDirectedPath 3 := by
      refine ⟨rfl, fun d hd => ?_, fun i hi => ?_⟩
      · simp only [I, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map] at hd
        rcases hd with ((rfl | rfl) | ⟨a, _, rfl⟩) | (rfl | rfl) <;> rfl
      · interval_cases i
        · exact ⟨⟨0, 1, k, 1, 1⟩, by simp [I], rfl, rfl⟩
        · exact ⟨⟨1, 2, a0, 1, 2⟩,
            by simp only [I, List.mem_append, List.mem_map]; left; right; exact ⟨a0, ha0, rfl⟩,
            rfl, rfl⟩
        · exact ⟨⟨2, 3, k, 1, 1⟩, by simp [I], rfl, rfl⟩
    have hlife : I.lifetime = 2 := by
      apply le_antisymm
      · apply IDMInstance.lifetime_le_of_forall; intro d hd
        simp only [I, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map] at hd
        rcases hd with ((rfl | rfl) | ⟨a, _, rfl⟩) | (rfl | rfl) <;> dsimp only <;> omega
      · exact I.le_lifetime_of_mem (d := ⟨0, 1, k, 2, 2⟩) (by simp [I])
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hpath, hlife, and_self, and_true]
    rw [mem_Partition_iff_sublist]
    have hlen : I.debts.length = L'.length + 4 := by simp [I]
    have hmid_debt : ∀ i : Fin L'.length,
        I.debts[i.1 + 2]'(by omega) = ⟨1, 2, L'[i], 1, 2⟩ := by
      intro i
      have hg : (([⟨0, 1, k, 1, 1⟩, ⟨0, 1, k, 2, 2⟩] : List Debt) ++
          (L'.map fun a => ⟨1, 2, a, 1, 2⟩) ++
          [⟨2, 3, k, 1, 1⟩, ⟨2, 3, k, 2, 2⟩])[i.1 + 2]'(by simp; omega) =
          ⟨1, 2, L'[i], 1, 2⟩ := by
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      exact hg
    constructor
    · rintro ⟨_, σ, hperf⟩
      have hval := hperf.1
      have hfull := (IDMInstance.isPerfectScheduleWithBailout_iff.mp hperf).2
      have h0 : σ 0 1 = (k : ℚ) := by
        have h := hfull ⟨0, by omega⟩
        simpa [I, IDMInstance.paidBy_eq] using h
      have h1 : σ 1 1 = 0 := hval.2.2.2.1 ⟨1, by omega⟩ 1 le_rfl (by simp [I])
      have hl1 : σ (L'.length + 2) 1 = (k : ℚ) := by
        have h := hfull ⟨L'.length + 2, by omega⟩
        simp only [Fin.getElem_fin] at h
        have hg : I.debts[L'.length + 2]'(by omega) = ⟨2, 3, k, 1, 1⟩ := by
          simp [I, List.getElem_cons]
        rw [hg] at h; simpa [IDMInstance.paidBy_eq] using h
      have hl2 : σ (L'.length + 3) 1 = 0 := by
        apply hval.2.2.2.1 ⟨L'.length + 3, by omega⟩ 1 le_rfl
        simp only [Fin.getElem_fin]
        have hg : I.debts[L'.length + 3]'(by omega) = ⟨2, 3, k, 2, 2⟩ := by
          simp [I, List.getElem_cons]
        rw [hg]; dsimp only; omega
      have hin1 : I.incoming σ 1 1 = (k : ℚ) := by
        dsimp only [IDMInstance.incoming_eq]
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [I, h0]
        · intro e _ hne
          have he0 : e.1 ≠ 0 := fun h => hne (Fin.ext h)
          by_cases he1 : e.1 = 1
          · rw [he1, h1]; simp
          · by_cases he2 : e.1 < L'.length + 2
            · have hi : e.1 - 2 < L'.length := by omega
              have hge : I.debts[e.1]'e.2 = ⟨1, 2, L'[e.1 - 2]'hi, 1, 2⟩ := by
                have := hmid_debt ⟨e.1 - 2, hi⟩
                convert this using 2; dsimp only; omega
              change (if (I.debts[e.1]'e.2).creditor = 1 then _ else 0) = 0; rw [hge]; simp
            · by_cases he3 : e.1 = L'.length + 2
              · have hg : I.debts[e.1]'e.2 = ⟨2, 3, k, 1, 1⟩ := by
                  simp [I, he3, List.getElem_cons]
                change (if (I.debts[e.1]'e.2).creditor = 1 then _ else 0) = 0; rw [hg]; simp
              · have he4 : e.1 = L'.length + 3 := by omega
                have hg : I.debts[e.1]'e.2 = ⟨2, 3, k, 2, 2⟩ := by
                  simp [I, he4, List.getElem_cons]
                change (if (I.debts[e.1]'e.2).creditor = 1 then _ else 0) = 0; rw [hg]; simp
        · intro hnm; exact absurd (Finset.mem_univ _) hnm
      have hout2 : I.outgoing σ 2 1 = (k : ℚ) := by
        dsimp only [IDMInstance.outgoing_eq]
        rw [Finset.sum_eq_single ⟨L'.length + 2, by omega⟩]
        · have hg : I.debts[L'.length + 2]'(by omega) = ⟨2, 3, k, 1, 1⟩ := by
            simp [I, List.getElem_cons]
          change (if (I.debts[L'.length + 2]'(by omega)).debtor = 2 then _ else 0) = (k : ℚ)
          rw [hg]; simp [hl1]
        · intro e _ hne
          by_cases he0 : e.1 < 2
          · interval_cases he : e.1 <;>
              (change (if (I.debts[e.1]'e.2).debtor = 2 then _ else 0) = 0; simp [I, he])
          · by_cases he2 : e.1 < L'.length + 2
            · have hi : e.1 - 2 < L'.length := by omega
              have hge : I.debts[e.1]'e.2 = ⟨1, 2, L'[e.1 - 2]'hi, 1, 2⟩ := by
                have := hmid_debt ⟨e.1 - 2, hi⟩
                convert this using 2; dsimp only; omega
              change (if (I.debts[e.1]'e.2).debtor = 2 then _ else 0) = 0; rw [hge]; simp
            · have he4 : e.1 = L'.length + 3 := by
                have : e.1 ≠ L'.length + 2 := fun h => hne (Fin.ext h); omega
              rw [he4, hl2]; simp
        · intro hnm; exact absurd (Finset.mem_univ _) hnm
      have hmid_out1 : I.outgoing σ 1 1 = ∑ i : Fin L'.length, σ (i.1 + 2) 1 := by
        dsimp only [IDMInstance.outgoing_eq]
        let f : Fin L'.length → Fin I.debts.length := fun i => ⟨i.1 + 2, by omega⟩
        rw [← Finset.sum_subset (s₁ := Finset.univ.image f) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun x _ y _ hxy =>
            Fin.ext (by have := congrArg Fin.val hxy; dsimp only [f] at this; omega))]
          apply Finset.sum_congr rfl; intro i _
          dsimp only [f]
          change (if (I.debts[i.1 + 2]'(by omega)).debtor = 1 then _ else 0) = _
          rw [hmid_debt i]; simp
        · intro e _ hne
          by_cases he0 : e.1 < 2
          · interval_cases he : e.1 <;>
              (change (if (I.debts[e.1]'e.2).debtor = 1 then _ else 0) = 0; simp [I, he])
          · by_cases he2 : e.1 < L'.length + 2
            · exfalso; exact hne (Finset.mem_image.mpr ⟨⟨e.1 - 2, by omega⟩, Finset.mem_univ _,
                Fin.ext (by dsimp only [f]; omega)⟩)
            · have he34 : e.1 = L'.length + 2 ∨ e.1 = L'.length + 3 := by omega
              rcases he34 with he3 | he4
              · have hg : I.debts[e.1]'e.2 = ⟨2, 3, k, 1, 1⟩ := by
                  simp [I, he3, List.getElem_cons]
                change (if (I.debts[e.1]'e.2).debtor = 1 then _ else 0) = 0; rw [hg]; simp
              · have hg : I.debts[e.1]'e.2 = ⟨2, 3, k, 2, 2⟩ := by
                  simp [I, he4, List.getElem_cons]
                change (if (I.debts[e.1]'e.2).debtor = 1 then _ else 0) = 0; rw [hg]; simp
      have hmid_in2 : I.incoming σ 2 1 = ∑ i : Fin L'.length, σ (i.1 + 2) 1 := by
        dsimp only [IDMInstance.incoming_eq]
        let f : Fin L'.length → Fin I.debts.length := fun i => ⟨i.1 + 2, by omega⟩
        rw [← Finset.sum_subset (s₁ := Finset.univ.image f) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun x _ y _ hxy =>
            Fin.ext (by have := congrArg Fin.val hxy; dsimp only [f] at this; omega))]
          apply Finset.sum_congr rfl; intro i _
          dsimp only [f]
          change (if (I.debts[i.1 + 2]'(by omega)).creditor = 2 then _ else 0) = _
          rw [hmid_debt i]; simp
        · intro e _ hne
          by_cases he0 : e.1 < 2
          · interval_cases he : e.1 <;>
              (change (if (I.debts[e.1]'e.2).creditor = 2 then _ else 0) = 0; simp [I, he])
          · by_cases he2 : e.1 < L'.length + 2
            · exfalso; exact hne (Finset.mem_image.mpr ⟨⟨e.1 - 2, by omega⟩, Finset.mem_univ _,
                Fin.ext (by dsimp only [f]; omega)⟩)
            · have he34 : e.1 = L'.length + 2 ∨ e.1 = L'.length + 3 := by omega
              rcases he34 with he3 | he4
              · have hg : I.debts[e.1]'e.2 = ⟨2, 3, k, 1, 1⟩ := by
                  simp [I, he3, List.getElem_cons]
                change (if (I.debts[e.1]'e.2).creditor = 2 then _ else 0) = 0; rw [hg]; simp
              · have hg : I.debts[e.1]'e.2 = ⟨2, 3, k, 2, 2⟩ := by
                  simp [I, he4, List.getElem_cons]
                change (if (I.debts[e.1]'e.2).creditor = 2 then _ else 0) = 0; rw [hg]; simp
      have hc1 := hval.2.1 1 (by dsimp only [I]; omega) 1 (by rw [hlife]; decide)
      have hc2 := hval.2.1 2 (by dsimp only [I]; omega) 1 (by rw [hlife]; decide)
      simp only [IDMInstance.cashWithBailout_eq, Finset.Icc_self, Finset.sum_singleton, add_zero,
        show I.initAsset 1 = 0 from rfl, show I.initAsset 2 = 0 from rfl, Nat.cast_zero,
        zero_add, hin1, hout2, hmid_out1, hmid_in2] at hc1 hc2
      have hsum_k : (∑ i : Fin L'.length, σ (i.1 + 2) 1) = (k : ℚ) := by linarith
      let sub : List ℕ :=
        ((List.finRange L'.length).filter fun i => decide (σ (i.1 + 2) 1 ≠ 0)).map
          fun i : Fin L'.length => L'[i.1]
      refine ⟨sub, ?_, ?_⟩
      · have : L' = (List.finRange L'.length).map fun i : Fin L'.length => L'[i.1] :=
          (List.map_getElem_finRange L').symm
        conv_rhs => rw [this]
        exact List.Sublist.map _ List.filter_sublist
      · have hsub_q : (sub.sum : ℚ) = (k : ℚ) := by
          rw [← hsum_k]
          dsimp only [sub]
          have haux : ∀ (R : List (Fin L'.length)),
              (((R.filter fun i => decide (σ (i.1 + 2) 1 ≠ 0)).map
                  fun i : Fin L'.length => L'[i.1]).sum : ℚ) =
              (R.map fun i => σ (i.1 + 2) 1).sum := by
            intro R; induction R with
            | nil => simp
            | cons i rs ih =>
              have haon := hval.1 ⟨i.1 + 2, by omega⟩ 1 le_rfl (by rw [hlife]; decide)
              change σ (i.1 + 2) 1 = 0 ∨
                σ (i.1 + 2) 1 = ((I.debts[i.1 + 2]'(by omega)).amount : ℚ) at haon
              rw [hmid_debt i] at haon
              rw [List.filter_cons]
              rcases haon with h0 | ha
              · simp only [h0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
                  ↓reduceIte, ih, List.map_cons, List.sum_cons, zero_add]
              · have hne : (L'[i] : ℚ) ≠ 0 := by
                  exact_mod_cast (show L'[i] ≠ 0 by
                    have := hpos L'[i] (List.getElem_mem i.2); omega)
                dsimp only at ha
                rw [List.map_cons, List.sum_cons, ha]
                simp only [Fin.getElem_fin] at hne ⊢
                simp only [ne_eq, hne, not_false_eq_true, decide_true, ↓reduceIte,
                  List.map_cons, List.sum_cons, Nat.cast_add, ih]
          rw [haux (List.finRange L'.length), Fin.sum_univ_def]
        have hsub_nat : sub.sum = k := by exact_mod_cast hsub_q
        omega
    · rintro ⟨sub, hsub, hsum⟩
      have hex_mask : ∀ {A B : List ℕ}, List.Sublist A B →
          ∃ mask : Fin B.length → Bool,
            ((List.finRange B.length).filter fun i => mask i).map
              (fun i : Fin B.length => B[i.1]) = A := by
        intro A B h
        induction h with
        | slnil => exact ⟨fun i => Fin.elim0 i, by simp⟩
        | @cons a l₁ l₂ _ ih =>
          rcases ih with ⟨m, hm⟩
          refine ⟨fun i => Fin.cases false m i, ?_⟩
          simp only [List.length_cons, List.finRange_succ, List.filter_cons]
          simp [List.filter_map, List.map_map, Function.comp_def, hm]
        | @cons_cons a l₁ l₂ _ ih =>
          rcases ih with ⟨m, hm⟩
          refine ⟨fun i => Fin.cases true m i, ?_⟩
          simp only [List.length_cons, List.finRange_succ, List.filter_cons]
          simp [List.filter_map, List.map_map, Function.comp_def, hm]
      obtain ⟨mask, hmask⟩ := hex_mask hsub
      have hsum_t1 : (∑ i : Fin L'.length, if mask i then (L'[i] : ℚ) else 0) = (k : ℚ) := by
        have h1 : (∑ i : Fin L'.length, if mask i then L'[i] else 0) = sub.sum := by
          rw [← hmask]
          have haux : ∀ (R : List (Fin L'.length)),
              ((R.filter fun i => mask i).map fun i : Fin L'.length => L'[i.1]).sum =
              (R.map fun i => if mask i then L'[i] else 0).sum := by
            intro R; induction R with
            | nil => simp
            | cons i rs ih => cases h : mask i <;> simp [h, ih]
          rw [haux (List.finRange L'.length), Fin.sum_univ_def]
        have : (∑ i : Fin L'.length, if mask i then (L'[i] : ℚ) else 0) =
            ((∑ i : Fin L'.length, if mask i then L'[i] else 0 : ℕ) : ℚ) := by
          rw [Nat.cast_sum]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
        rw [this, h1]; exact_mod_cast (show sub.sum = k by omega)
      have hsum_t2 : (∑ i : Fin L'.length, if !mask i then (L'[i] : ℚ) else 0) = (k : ℚ) := by
        have htot : (∑ i : Fin L'.length, (L'[i] : ℚ)) = (2 * k : ℚ) := by
          have h1 : (∑ i : Fin L'.length, L'[i]) = L'.sum := by
            rw [Fin.sum_univ_def]
            change ((List.finRange L'.length).map fun i : Fin L'.length => L'[i.1]).sum = L'.sum
            rw [List.map_getElem_finRange]
          have : (∑ i : Fin L'.length, (L'[i] : ℚ)) = ((∑ i : Fin L'.length, L'[i] : ℕ) : ℚ) := by
            rw [Nat.cast_sum]
          rw [this, h1]; exact_mod_cast h2k.symm
        have hsplit : (∑ i : Fin L'.length, if mask i then (L'[i] : ℚ) else 0) +
            (∑ i : Fin L'.length, if !mask i then (L'[i] : ℚ) else 0) =
            ∑ i : Fin L'.length, (L'[i] : ℚ) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
          cases mask i <;> simp
        linarith
      let payT : ℕ → ℕ := fun e =>
        if e = 0 then 1
        else if e = 1 then 2
        else if h : e - 2 < L'.length then if mask ⟨e - 2, h⟩ then 1 else 2
        else if e = L'.length + 2 then 1 else 2
      let σ : Schedule := fun e t =>
        if h : e < I.debts.length then if t = payT e then (I.debts[e].amount : ℚ) else 0 else 0
      have htb : ∀ e : Fin I.debts.length,
          I.debts[e].start ≤ payT e.1 ∧ payT e.1 ≤ I.debts[e].deadline := by
        intro e
        by_cases he0 : e.1 = 0
        · have : I.debts[e.1]'e.2 = ⟨0, 1, k, 1, 1⟩ := by simp [I, he0]
          change (I.debts[e.1]'e.2).start ≤ payT e.1 ∧ payT e.1 ≤ (I.debts[e.1]'e.2).deadline
          rw [this]; simp [payT, he0]
        · by_cases he1 : e.1 = 1
          · have : I.debts[e.1]'e.2 = ⟨0, 1, k, 2, 2⟩ := by simp [I, he1]
            change (I.debts[e.1]'e.2).start ≤ payT e.1 ∧ payT e.1 ≤ (I.debts[e.1]'e.2).deadline
            rw [this]; simp [payT, he1]
          · by_cases hem : e.1 < L'.length + 2
            · have hi : e.1 - 2 < L'.length := by omega
              have hge : I.debts[e.1]'e.2 = ⟨1, 2, L'[e.1 - 2]'hi, 1, 2⟩ := by
                have := hmid_debt ⟨e.1 - 2, hi⟩
                convert this using 2; dsimp only; omega
              change (I.debts[e.1]'e.2).start ≤ payT e.1 ∧ payT e.1 ≤ (I.debts[e.1]'e.2).deadline
              rw [hge]; simp only [payT, he0, he1, ↓reduceIte, hi, ↓reduceDIte]
              split_ifs <;> decide
            · by_cases he3 : e.1 = L'.length + 2
              · have : I.debts[e.1]'e.2 = ⟨2, 3, k, 1, 1⟩ := by
                  simp [I, he3, List.getElem_cons]
                change (I.debts[e.1]'e.2).start ≤ payT e.1 ∧ payT e.1 ≤ (I.debts[e.1]'e.2).deadline
                rw [this]; simp [payT, he3]
              · have he4 : e.1 = L'.length + 3 := by omega
                have : I.debts[e.1]'e.2 = ⟨2, 3, k, 2, 2⟩ := by
                  simp [I, he4, List.getElem_cons]
                change (I.debts[e.1]'e.2).start ≤ payT e.1 ∧ payT e.1 ≤ (I.debts[e.1]'e.2).deadline
                rw [this]; simp [payT, he0, he1, show ¬ (e.1 - 2 < L'.length) by omega, he3]
      have hio_mid : ∀ t ∈ ({1, 2} : Finset ℕ),
          (∑ i : Fin L'.length, σ (i.1 + 2) t) = (k : ℚ) := by
        intro t ht
        have htc : t = 1 ∨ t = 2 := by simpa using ht
        rcases htc with rfl | rfl
        · rw [← hsum_t1]; apply Finset.sum_congr rfl; intro i _
          have hge := hmid_debt i
          simp only [σ, show i.1 + 2 < I.debts.length by omega, ↓reduceDIte, hge, payT,
            show i.1 + 2 ≠ 0 by omega, show i.1 + 2 ≠ 1 by omega, ↓reduceIte,
            Nat.add_sub_cancel, i.2]
          cases mask i <;> simp
        · rw [← hsum_t2]; apply Finset.sum_congr rfl; intro i _
          have hge := hmid_debt i
          simp only [σ, show i.1 + 2 < I.debts.length by omega, ↓reduceDIte, hge, payT,
            show i.1 + 2 ≠ 0 by omega, show i.1 + 2 ≠ 1 by omega, ↓reduceIte,
            Nat.add_sub_cancel, i.2]
          cases mask i <;> simp
      have hsplit_sum : ∀ f : Fin I.debts.length → ℚ,
          (∑ e : Fin I.debts.length, f e) =
            f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
              (∑ i : Fin L'.length, f ⟨i.1 + 2, by omega⟩) +
              f ⟨L'.length + 2, by omega⟩ + f ⟨L'.length + 3, by omega⟩ := by
        intro f
        let emb : Fin L'.length → Fin I.debts.length := fun i => ⟨i.1 + 2, by omega⟩
        let M : Finset (Fin I.debts.length) := Finset.univ.image emb
        have hM : ∑ e ∈ M, f e = ∑ i : Fin L'.length, f ⟨i.1 + 2, by omega⟩ :=
          Finset.sum_image fun x _ y _ h =>
            Fin.ext (by have := congrArg Fin.val h; dsimp only [emb] at this; omega)
        have hpart : (Finset.univ : Finset (Fin I.debts.length)) =
            insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩
              (insert ⟨L'.length + 2, by omega⟩ (insert ⟨L'.length + 3, by omega⟩ M))) := by
          ext e; simp only [Finset.mem_univ, Finset.mem_insert, M, Finset.mem_image, true_and,
            Fin.ext_iff, emb, true_iff]
          by_cases h0 : e.1 = 0
          · left; exact h0
          · by_cases h1 : e.1 = 1
            · right; left; exact h1
            · by_cases hm : e.1 < L'.length + 2
              · right; right; right; right; exact ⟨⟨e.1 - 2, by omega⟩, by dsimp only; omega⟩
              · by_cases h2 : e.1 = L'.length + 2
                · right; right; left; exact h2
                · right; right; right; left; omega
        rw [hpart]
        rw [Finset.sum_insert (by simp [M, emb, Fin.ext_iff]),
          Finset.sum_insert (by
            intro h; simp only [Finset.mem_insert, M, Finset.mem_image, Finset.mem_univ,
              true_and, Fin.ext_iff, emb] at h
            rcases h with h | h | ⟨i, hi⟩ <;> omega),
          Finset.sum_insert (by
            intro h; simp only [Finset.mem_insert, M, Finset.mem_image, Finset.mem_univ,
              true_and, Fin.ext_iff, emb] at h
            rcases h with h | ⟨i, hi⟩ <;> omega),
          Finset.sum_insert (by
            intro h; simp only [M, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff,
              emb] at h
            rcases h with ⟨i, hi⟩; omega), hM]
        ring
      have hd0 : I.debts[0]'(by omega) = ⟨0, 1, k, 1, 1⟩ := by simp [I]
      have hd1 : I.debts[1]'(by omega) = ⟨0, 1, k, 2, 2⟩ := by simp [I]
      have hdL2 : I.debts[L'.length + 2]'(by omega) = ⟨2, 3, k, 1, 1⟩ := by
        simp [I, List.getElem_cons]
      have hdL3 : I.debts[L'.length + 3]'(by omega) = ⟨2, 3, k, 2, 2⟩ := by
        simp [I, List.getElem_cons]
      have hnet : ∀ v < 4, ∀ t ∈ ({1, 2} : Finset ℕ),
          I.incoming σ v t - I.outgoing σ v t =
            if v = 0 then -(k : ℚ) else if v = 3 then (k : ℚ) else 0 := by
        intro v hv t ht
        have htc : t = 1 ∨ t = 2 := by simpa using ht
        dsimp only [IDMInstance.incoming_eq, IDMInstance.outgoing_eq]
        rw [hsplit_sum, hsplit_sum]
        have hm1 : (∑ i : Fin L'.length,
            if (I.debts[i.1 + 2]'(by omega)).creditor = v then σ (i.1 + 2) t else 0) =
            if v = 2 then (k : ℚ) else 0 := by
          by_cases hv2 : v = 2
          · subst hv2; simp only [↓reduceIte]; rw [← hio_mid t ht]
            apply Finset.sum_congr rfl; intro i _; rw [hmid_debt i]; simp
          · simp only [hv2, ↓reduceIte]; apply Finset.sum_eq_zero; intro i _; rw [hmid_debt i]
            simp [show (2 : ℕ) ≠ v by omega]
        have hm2 : (∑ i : Fin L'.length,
            if (I.debts[i.1 + 2]'(by omega)).debtor = v then σ (i.1 + 2) t else 0) =
            if v = 1 then (k : ℚ) else 0 := by
          by_cases hv1 : v = 1
          · subst hv1; simp only [↓reduceIte]; rw [← hio_mid t ht]
            apply Finset.sum_congr rfl; intro i _; rw [hmid_debt i]; simp
          · simp only [hv1, ↓reduceIte]; apply Finset.sum_eq_zero; intro i _; rw [hmid_debt i]
            simp [show (1 : ℕ) ≠ v by omega]
        simp only [Fin.getElem_fin, hd0, hd1, hdL2, hdL3, hm1, hm2]
        have hs0 : σ 0 t = if t = 1 then (k : ℚ) else 0 := by
          simp [σ, show 0 < I.debts.length by omega, hd0, payT]
        have hs1 : σ 1 t = if t = 2 then (k : ℚ) else 0 := by
          simp [σ, show 1 < I.debts.length by omega, hd1, payT]
        have hsL2 : σ (L'.length + 2) t = if t = 1 then (k : ℚ) else 0 := by
          simp [σ, show L'.length + 2 < I.debts.length by omega, hdL2, payT,
            show L'.length + 2 ≠ 1 by omega]
        have hsL3 : σ (L'.length + 3) t = if t = 2 then (k : ℚ) else 0 := by
          simp [σ, show L'.length + 3 < I.debts.length by omega, hdL3, payT,
            show L'.length + 3 ≠ 1 by omega]
        rw [hs0, hs1, hsL2, hsL3]
        rcases htc with rfl | rfl <;> interval_cases v <;> norm_num
      refine ⟨hwf, σ, ?_⟩
      rw [IDMInstance.IsPerfectSchedule_eq, IDMInstance.isPerfectScheduleWithBailout_iff]
      have hpaid : ∀ e : Fin I.debts.length, ∀ t ≤ 2,
          IDMInstance.paidBy σ e.1 t = if payT e.1 ≤ t then (I.debts[e].amount : ℚ) else 0 := by
        intro e t ht
        have hb := htb e
        have hst : 1 ≤ I.debts[e].start := (hwf.2 _ (List.getElem_mem e.2)).2.2.2.1
        have hdl : I.debts[e].deadline ≤ 2 :=
          (I.le_lifetime_of_mem (List.getElem_mem e.2)).trans_eq hlife
        dsimp only [IDMInstance.paidBy_eq]
        by_cases hle : payT e.1 ≤ t
        · simp only [hle, ↓reduceIte]; rw [Finset.sum_eq_single (payT e.1)]
          · simp [σ, e.2]
          · intro τ _ hne; simp [σ, e.2, hne]
          · intro hnm; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hle⟩) hnm
        · simp only [hle, ↓reduceIte]; apply Finset.sum_eq_zero; intro τ hτ
          have := (Finset.mem_Icc.mp hτ).2; simp [σ, e.2, show τ ≠ payT e.1 by omega]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro e t _ _; dsimp only [σ]; simp only [e.2, ↓reduceDIte]; split_ifs <;> simp
      · intro v hv t ht
        rw [hlife] at ht; dsimp only [I] at hv
        change 0 ≤ I.cash σ v t
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
        interval_cases t
        · rw [IDMInstance.cash_zero]; exact Nat.cast_nonneg _
        · rw [IDMInstance.cash_succ, IDMInstance.cash_zero]
          have h1 := hnet v hv 1 (by simp)
          interval_cases v <;> simp [I, IDMInstance.initAsset_eq] at h1 ⊢ <;> linarith
        · rw [IDMInstance.cash_succ, IDMInstance.cash_succ, IDMInstance.cash_zero]
          have h1 := hnet v hv 1 (by simp)
          have h2 := hnet v hv 2 (by simp)
          interval_cases v <;> simp [I, IDMInstance.initAsset_eq] at h1 h2 ⊢ <;> linarith
      · intro e; rw [IDMInstance.totalPaid_eq, hlife, hpaid e 2 le_rfl]
        split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg _]
      · intro e t _ hlt; have hb := htb e; dsimp only [σ]
        simp only [e.2, ↓reduceDIte, show t ≠ payT e.1 by omega, ↓reduceIte]
      · intro v _ t ⟨_, htT, e, _, ⟨hdt, _, hov⟩, _⟩
        rw [hlife] at htT; rw [hpaid e t htT] at hov
        have hb := htb e; simp only [show payT e.1 ≤ t by omega, ↓reduceIte] at hov; linarith
      · intro e
        have hdl : I.debts[e].deadline ≤ 2 :=
          (I.le_lifetime_of_mem (List.getElem_mem e.2)).trans_eq hlife
        rw [hpaid e _ hdl]; simp only [(htb e).2, ↓reduceIte]

private lemma computableInPolyTime_div2_binary :
    ComputableInPolyTime (fun n : ℕ => n / 2) encNat encNat := by
  have hsh : ComputableInPolyTime (fun n : ℕ => n >>> 1) encNat encNat :=
    ComputableInPolyTime.binary_shiftRight.comp
      ((show ComputableInPolyTime (fun n : ℕ => n) encNat encNat by fun_prop).prod (const 1))
  have heq : (fun n : ℕ => n >>> 1) = (fun n : ℕ => n / 2) := by
    funext n; simp [Nat.shiftRight_eq_div_pow]
  rwa [heq] at hsh

private lemma computableInPolyTime_mod2_eq1_binary :
    ComputableInPolyTime (fun n : ℕ => decide (n % 2 = 1)) encNat encBool := by
  have h1 : ComputableInPolyTime (fun n : ℕ => n - 2 * (n / 2)) encNat encNat := by
    have h2d : ComputableInPolyTime (fun n : ℕ => 2 * (n / 2)) encNat encNat :=
      (show ComputableInPolyTime (fun x : ℕ => 2 * x) encNat encNat by fun_prop).comp
        computableInPolyTime_div2_binary
    exact (show ComputableInPolyTime (fun s : ℕ × ℕ => s.1 - s.2)
      (encPair encNat encNat) encNat by fun_prop).comp
      ((show ComputableInPolyTime (fun n : ℕ => n) encNat encNat by fun_prop).prod h2d)
  have h2 : ComputableInPolyTime (fun n : ℕ => decide (n - 2 * (n / 2) = 1)) encNat encBool :=
    (show ComputableInPolyTime (fun x : ℕ => decide (x = 1)) encNat encBool by fun_prop).comp h1
  have heq : (fun n : ℕ => decide (n - 2 * (n / 2) = 1)) = (fun n : ℕ => decide (n % 2 = 1)) := by
    funext n; simp only [decide_eq_decide]; omega
  rwa [heq] at h2

private theorem computableInPolyTime_thm6aRed :
    ComputableInPolyTime thm6aRed (encList encNat) encIDM := by
  unfold thm6aRed
  have hL' : ComputableInPolyTime (fun L : List ℕ => L.filter fun a => decide (a ≠ 0))
      (encList encNat) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
    exact (show ComputableInPolyTime (fun a : ℕ => decide (a ≠ 0)) encNat encBool by fun_prop).comp
      (snd _ _)
  have hs : ComputableInPolyTime (fun L : List ℕ => (L.filter fun a => decide (a ≠ 0)).sum)
      (encList encNat) encNat :=
    (show ComputableInPolyTime List.sum (encList encNat) encNat by fun_prop).comp hL'
  have hk : ComputableInPolyTime (fun L : List ℕ => (L.filter fun a => decide (a ≠ 0)).sum / 2)
      (encList encNat) encNat := computableInPolyTime_div2_binary.comp hs
  have hmid : ComputableInPolyTime
      (fun L : List ℕ => (L.filter fun a => decide (a ≠ 0)).map fun a => (⟨1, 2, a, 1, 2⟩ : Debt))
      (encList encNat) (encList encDebt) := by
    refine ComputableInPolyTime.mapWithInput hL' ?_
    exact encDebt_mk_polyTime (const 1) (const 2) (snd _ _) (const 1) (const 2)
  have hd01_1 := encDebt_mk_polyTime (const 0) (const 1) hk (const 1) (const 1)
  have hd01_2 := encDebt_mk_polyTime (const 0) (const 1) hk (const 2) (const 2)
  have hd23_1 := encDebt_mk_polyTime (const 2) (const 3) hk (const 1) (const 1)
  have hd23_2 := encDebt_mk_polyTime (const 2) (const 3) hk (const 2) (const 2)
  have hpre : ComputableInPolyTime
      (fun L : List ℕ =>
        let k := (L.filter fun a => decide (a ≠ 0)).sum / 2
        ([⟨0, 1, k, 1, 1⟩, ⟨0, 1, k, 2, 2⟩] : List Debt))
      (encList encNat) (encList encDebt) := by
    have h2 := (ComputableInPolyTime.cons encDebt).comp (hd01_2.prod (const ([] : List Debt)))
    dsimp only [Function.comp_def] at h2
    have h1 := (ComputableInPolyTime.cons encDebt).comp (hd01_1.prod h2)
    dsimp only [Function.comp_def] at h1; exact h1
  have hsuf : ComputableInPolyTime
      (fun L : List ℕ =>
        let k := (L.filter fun a => decide (a ≠ 0)).sum / 2
        ([⟨2, 3, k, 1, 1⟩, ⟨2, 3, k, 2, 2⟩] : List Debt))
      (encList encNat) (encList encDebt) := by
    have h2 := (ComputableInPolyTime.cons encDebt).comp (hd23_2.prod (const ([] : List Debt)))
    dsimp only [Function.comp_def] at h2
    have h1 := (ComputableInPolyTime.cons encDebt).comp (hd23_1.prod h2)
    dsimp only [Function.comp_def] at h1; exact h1
  have hdebts := (hpre.listAppend' hmid).listAppend' hsuf
  have h2k : ComputableInPolyTime
      (fun L : List ℕ => 2 * ((L.filter fun a => decide (a ≠ 0)).sum / 2))
      (encList encNat) encNat :=
    (show ComputableInPolyTime (fun x : ℕ => 2 * x) encNat encNat by fun_prop).comp hk
  have hassets : ComputableInPolyTime
      (fun L : List ℕ => [2 * ((L.filter fun a => decide (a ≠ 0)).sum / 2), 0, 0, 0])
      (encList encNat) (encList encNat) := by
    have h := (ComputableInPolyTime.cons encNat).comp (h2k.prod (const ([0, 0, 0] : List ℕ)))
    dsimp only [Function.comp_def] at h; exact h
  have hinst : ComputableInPolyTime
      (fun L : List ℕ =>
        let L' := L.filter fun a => decide (a ≠ 0)
        let k := L'.sum / 2
        (⟨4, [⟨0, 1, k, 1, 1⟩, ⟨0, 1, k, 2, 2⟩] ++ (L'.map fun a => ⟨1, 2, a, 1, 2⟩) ++
            [⟨2, 3, k, 1, 1⟩, ⟨2, 3, k, 2, 2⟩],
          [2 * k, 0, 0, 0]⟩ : IDMInstance))
      (encList encNat) encIDM :=
    encIDM_mk_polyTime (const 4) hdebts hassets
  have hemp : ComputableInPolyTime (fun L : List ℕ => (L.filter fun a => decide (a ≠ 0)).isEmpty)
      (encList encNat) encBool :=
    (show ComputableInPolyTime (List.isEmpty : List ℕ → Bool) (encList encNat) encBool by
      fun_prop).comp hL'
  have hodd : ComputableInPolyTime
      (fun L : List ℕ => decide ((L.filter fun a => decide (a ≠ 0)).sum % 2 = 1))
      (encList encNat) encBool := computableInPolyTime_mod2_eq1_binary.comp hs
  dsimp only
  have hinner := ComputableInPolyTime.ite hodd (const thm6NoInstance) hinst
  have houter := ComputableInPolyTime.ite hemp (const thm6aYesInstance) hinner
  convert houter using 1; funext L; simp

/-- Decidable polynomial-time recognizer for `I.IsDirectedPath L`. -/
@[expose] def isDirectedPathBool (L : ℕ) (I : IDMInstance) : Bool :=
  decide (I.numNodes = L + 1) &&
    (I.debts.all fun d => decide (d.creditor = d.debtor + 1)) &&
    ((List.range L).all fun i =>
      I.debts.any fun d => decide (d.debtor = i ∧ d.creditor = i + 1))

theorem isDirectedPathBool_eq_true_iff (L : ℕ) (I : IDMInstance) :
    isDirectedPathBool L I = true ↔ I.IsDirectedPath L := by
  change (decide (I.numNodes = L + 1) &&
      (I.debts.all fun d => decide (d.creditor = d.debtor + 1)) &&
      ((List.range L).all fun i =>
        I.debts.any fun d => decide (d.debtor = i ∧ d.creditor = i + 1))) = true ↔
    I.numNodes = L + 1 ∧ (∀ d ∈ I.debts, d.creditor = d.debtor + 1) ∧
      (∀ i < L, ∃ d ∈ I.debts, d.debtor = i ∧ d.creditor = i + 1)
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq]
  tauto

theorem computableInPolyTime_isDirectedPathBool (L : ℕ) :
    ComputableInPolyTime (isDirectedPathBool L) encIDM encBool := by
  unfold isDirectedPathBool
  have hall : ComputableInPolyTime
      (fun I : IDMInstance => I.debts.all fun d => decide (d.creditor = d.debtor + 1))
      encIDM encBool := by
    refine ComputableInPolyTime.allWithInput (encIDM_debts_polyTime (by fun_prop)) ?_
    have hcr : ComputableInPolyTime (fun p : IDMInstance × Debt => p.2.creditor)
        (encPair encIDM encDebt) encNat := encDebt_creditor_polyTime (snd _ _)
    have hdb : ComputableInPolyTime (fun p : IDMInstance × Debt => p.2.debtor)
        (encPair encIDM encDebt) encNat := encDebt_debtor_polyTime (snd _ _)
    exact (show ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 = s.2 + 1))
      (encPair encNat encNat) encBool by fun_prop).comp (hcr.prod hdb)
  have hcov : ComputableInPolyTime
      (fun I : IDMInstance => (List.range L).all fun i =>
        I.debts.any fun d => decide (d.debtor = i ∧ d.creditor = i + 1))
      encIDM encBool := by
    have hconst : ComputableInPolyTime (fun _ : IDMInstance => List.range L)
        encIDM (encList encNat) := const (List.range L)
    refine ComputableInPolyTime.allWithInput hconst ?_
    refine ComputableInPolyTime.anyWithInput (encIDM_debts_polyTime (fst encIDM encNat)) ?_
    have hdb := encDebt_debtor_polyTime (snd (encPair encIDM encNat) encDebt)
    have hcr := encDebt_creditor_polyTime (snd (encPair encIDM encNat) encDebt)
    have hi := (snd encIDM encNat).comp (fst (encPair encIDM encNat) encDebt)
    have hi1 := (show ComputableInPolyTime (fun n : ℕ => n + 1) encNat encNat by fun_prop).comp hi
    have hdec : ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 = s.2))
        (encPair encNat encNat) encBool := by fun_prop
    exact ((hdec.comp (hdb.prod hi)).prod (hdec.comp (hcr.prod hi1))).trans
      (show ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
        (encPair encBool encBool) encBool by fun_prop)
      |>.of_enc_eq fun q => congrArg encBool (by
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Function.comp_apply])
  have hnum : ComputableInPolyTime (fun I : IDMInstance => decide (I.numNodes = L + 1))
      encIDM encBool :=
    (show ComputableInPolyTime (fun n : ℕ => decide (n = L + 1)) encNat encBool by fun_prop).comp
      (encIDM_numNodes_polyTime (by fun_prop))
  have hand : ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
      (encPair encBool encBool) encBool := by fun_prop
  exact ((hnum.prod hall).trans hand).prod hcov |>.trans hand

/-- Decidable polynomial-time recognizer for `I.lifetime = T` (when `T ≥ 1`). -/
@[expose] def lifetimeEqBool (T : ℕ) (I : IDMInstance) : Bool :=
  (I.debts.all fun d => decide (d.deadline ≤ T)) &&
    (I.debts.any fun d => decide (d.deadline = T))

theorem lifetimeEqBool_eq_true_iff {T : ℕ} (hT : 1 ≤ T) (I : IDMInstance) :
    lifetimeEqBool T I = true ↔ I.lifetime = T := by
  unfold lifetimeEqBool
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hle, d, hd, hdeq⟩
    apply le_antisymm
    · exact I.lifetime_le_of_forall hle
    · rw [← hdeq]; exact I.le_lifetime_of_mem hd
  · intro hlife
    refine ⟨fun d hd => by rw [← hlife]; exact I.le_lifetime_of_mem hd, ?_⟩
    by_contra hnone; push Not at hnone
    have hlt : ∀ d ∈ I.debts, d.deadline ≤ T - 1 := fun d hd => by
      have h1 : d.deadline ≤ T := by rw [← hlife]; exact I.le_lifetime_of_mem hd
      have h2 : d.deadline ≠ T := hnone d hd
      omega
    have hle := I.lifetime_le_of_forall hlt
    omega

theorem computableInPolyTime_lifetimeEqBool (T : ℕ) :
    ComputableInPolyTime (lifetimeEqBool T) encIDM encBool := by
  unfold lifetimeEqBool
  have hall : ComputableInPolyTime
      (fun I : IDMInstance => I.debts.all fun d => decide (d.deadline ≤ T)) encIDM encBool := by
    refine ComputableInPolyTime.allWithInput (encIDM_debts_polyTime (by fun_prop)) ?_
    exact (show ComputableInPolyTime (fun n : ℕ => decide (n ≤ T)) encNat encBool by fun_prop).comp
      (encDebt_deadline_polyTime (snd encIDM encDebt))
  have hany : ComputableInPolyTime
      (fun I : IDMInstance => I.debts.any fun d => decide (d.deadline = T)) encIDM encBool := by
    refine ComputableInPolyTime.anyWithInput (encIDM_debts_polyTime (by fun_prop)) ?_
    exact (show ComputableInPolyTime (fun n : ℕ => decide (n = T)) encNat encBool by fun_prop).comp
      (encDebt_deadline_polyTime (snd encIDM encDebt))
  exact (show ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
    (encPair encBool encBool) encBool by fun_prop).comp (hall.prod hany)

/-- **Theorem 6(a)** (`thm:AoN3path`, `tcs_idm.tex:1559-1618`):
`PerfectScheduling .AoN` restricted to directed paths of length 3 with lifetime `T = 2` is weakly
NP-complete (under binary encoding `encIDM`). -/
theorem theorem6a_perfectScheduling_AoN_path3_T2_npComplete :
    NPComplete encIDM
      (PerfectScheduling .AoN ∩ {I | I.IsDirectedPath 3 ∧ I.lifetime = 2}) := by
  constructor
  · obtain ⟨p, V, hV, hmem⟩ := perfectScheduling_mem_NP .AoN
    have hc : ComputableInPolyTime
        (fun I : IDMInstance => isDirectedPathBool 3 I && lifetimeEqBool 2 I) encIDM encBool :=
      (show ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
        (encPair encBool encBool) encBool by fun_prop).comp
        ((computableInPolyTime_isDirectedPathBool 3).prod (computableInPolyTime_lifetimeEqBool 2))
    have hV' : ComputableInPolyTime
        (fun x : IDMInstance × List Bool =>
          (isDirectedPathBool 3 x.1 && lifetimeEqBool 2 x.1) && V x)
        (encPair encIDM encBits) encBool :=
      ((hc.comp (fst encIDM encBits)).prod hV).trans
        (show ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
          (encPair encBool encBool) encBool by fun_prop)
    refine ⟨p, _, hV', ?_⟩
    intro I
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Bool.and_eq_true,
      isDirectedPathBool_eq_true_iff, lifetimeEqBool_eq_true_iff (by decide : 1 ≤ 2), hmem I]
    constructor
    · rintro ⟨⟨w, hwl, hVw⟩, hrest⟩; exact ⟨w, hwl, hrest, hVw⟩
    · rintro ⟨w, hwl, hrest, hVw⟩; exact ⟨⟨w, hwl, hVw⟩, hrest⟩
  · exact Partition_npHard.trans
      ⟨thm6aRed, computableInPolyTime_thm6aRed, fun L => (thm6aRed_mem_iff L).symm⟩

end Papers.arxiv_2403_02198
