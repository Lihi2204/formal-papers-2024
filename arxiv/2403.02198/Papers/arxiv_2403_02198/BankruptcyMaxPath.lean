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

public import CslibFrontier.Computability.Complexity.Problems.SubsetSum
public import Papers.arxiv_2403_02198.BankruptcyMaxDAGDefs
public import Papers.arxiv_2403_02198.CanonicalAndNP
public import Papers.arxiv_2403_02198.RestrictionRecognizers

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 2: Theorem 8 — `BankruptcyMaximization .AoN` on Directed Paths with `T = 2` -/

/-- Structural restriction of Theorem 8 (`thm:AoN3pathBankMax`, `tcs_idm.tex:1798`): `T = 2` and
directed path of length `L` (`L = 2` in Figure 16; `L = 3` in the literal theorem statement). -/
@[expose] def PathBankMaxRestriction (L : ℕ) (I : IDMInstance) : Prop :=
  I.lifetime = 2 ∧ I.IsDirectedPath L

/-- Polynomial-time Boolean recognizer for `PathBankMaxRestriction L` (on well-formed `I`). -/
@[expose] def pathBankMaxRestrictionBool (L : ℕ) (I : IDMInstance) : Bool :=
  (I.debts.any fun d => decide (d.deadline = 2)) &&
  (I.debts.all fun d => decide (d.deadline ≤ 2) && decide (d.creditor = d.debtor + 1)) &&
  ((List.range L).all fun i =>
    I.debts.any fun d => decide (d.debtor = i ∧ d.creditor = i + 1)) &&
  decide (I.initAssets.length = L + 1)

private lemma pathBankMaxRestrictionBool_eq_true_iff {L : ℕ} {I : IDMInstance}
    (hI : I.IsWellFormed) :
    pathBankMaxRestrictionBool L I = true ↔ PathBankMaxRestriction L I := by
  dsimp only [pathBankMaxRestrictionBool, PathBankMaxRestriction, IDMInstance.IsDirectedPath_eq]
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, hI.1, lifetime_eq_two_iff]
  constructor
  · rintro ⟨⟨⟨hex, hall⟩, hcov⟩, hnum⟩
    exact ⟨⟨hex, fun d hd => (hall d hd).1⟩, hnum, fun d hd => (hall d hd).2, hcov⟩
  · rintro ⟨⟨hex, hdl⟩, hnum, hpath, hcov⟩
    exact ⟨⟨⟨hex, fun d hd => ⟨hdl d hd, hpath d hd⟩⟩, hcov⟩, hnum⟩

private lemma computableInPolyTime_pathBankMaxRestrictionBool (L : ℕ) :
    ComputableInPolyTime (pathBankMaxRestrictionBool L) encIDM encBool := by
  unfold pathBankMaxRestrictionBool
  have hid : ComputableInPolyTime (fun I : IDMInstance => I) encIDM encIDM := by fun_prop
  have hdebts := encIDM_debts_polyTime hid
  have hassets := encIDM_initAssets_polyTime hid
  have hand : ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
      (encPair encBool encBool) encBool := by fun_prop
  have h1 : ComputableInPolyTime
      (fun I : IDMInstance => I.debts.any fun d => decide (d.deadline = 2)) encIDM encBool :=
    ComputableInPolyTime.anyWithInput hdebts
      ((show ComputableInPolyTime (fun n : ℕ => decide (n = 2)) encNat encBool by fun_prop).comp
        (encDebt_deadline_polyTime (snd encIDM encDebt)))
  have h2 : ComputableInPolyTime
      (fun I : IDMInstance =>
        I.debts.all fun d => decide (d.deadline ≤ 2) && decide (d.creditor = d.debtor + 1))
      encIDM encBool := by
    refine ComputableInPolyTime.allWithInput hdebts ?_
    have hdl := (show ComputableInPolyTime (fun n : ℕ => decide (n ≤ 2))
      encNat encBool by fun_prop).comp (encDebt_deadline_polyTime (snd encIDM encDebt))
    have hdeb := encDebt_debtor_polyTime (snd encIDM encDebt)
    have hcred := encDebt_creditor_polyTime (snd encIDM encDebt)
    have hsucc := (show ComputableInPolyTime (fun n : ℕ => n + 1) encNat encNat by fun_prop).comp
      hdeb
    have hp := (show ComputableInPolyTime (fun s : ℕ × ℕ => decide (s.1 = s.2))
      (encPair encNat encNat) encBool by fun_prop).comp (hcred.prod hsucc)
    exact (hdl.prod hp).trans hand
  have hcov : ComputableInPolyTime
      (fun I : IDMInstance => (List.range L).all fun i =>
        I.debts.any fun d => decide (d.debtor = i ∧ d.creditor = i + 1))
      encIDM encBool := by
    have hconst : ComputableInPolyTime (fun _ : IDMInstance => List.range L)
        encIDM (encList encNat) := const (List.range L)
    refine ComputableInPolyTime.allWithInput hconst ?_
    refine ComputableInPolyTime.anyWithInput (hdebts.comp (fst encIDM encNat)) ?_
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
  have h3 := (show ComputableInPolyTime (fun n : ℕ => decide (n = L + 1))
    encUnary encBool by fun_prop).comp ((ComputableInPolyTime.length_list encNat).comp hassets)
  exact (((h1.prod h2).trans hand).prod hcov |>.trans hand).prod h3 |>.trans hand

/-- Figure 16 reduction `SubsetSumInstance → IDMInstance × ℕ` on a directed path of length 2
(`0 → 1 → 2`, `T = 2`). -/
@[expose] def thm8RedPath2 (x : SubsetSumInstance) : IDMInstance × ℕ :=
  if x.target = 0 then
    (⟨3, [⟨0, 1, 2, 2, 2⟩, ⟨1, 2, 1, 1, 1⟩, ⟨1, 2, 2, 1, 2⟩], [2, 2, 0]⟩, 1)
  else
    let pos := x.numbers.filter fun a => decide (a ≠ 0)
    let A := pos.sum
    if A = 0 then
      (⟨3, [⟨0, 1, 2, 2, 2⟩, ⟨1, 2, 1, 1, 1⟩], [2, 1, 0]⟩, 1)
    else
      (⟨3,
        ⟨0, 1, 2 * A, 2, 2⟩ :: ⟨1, 2, 1, 1, 1⟩ :: pos.map fun a => ⟨1, 2, 2 * a, 1, 2⟩,
        [2 * A, 2 * x.target, 0]⟩, 1)

/-- Literal Theorem 8 reduction `SubsetSumInstance → IDMInstance × ℕ` on a directed path of length 3
(`0 → 1 → 2 → 3`, `T = 2`), obtained by prepending a single relay edge `0 → 1 (A'@2)`. -/
@[expose] def thm8RedPath3 (x : SubsetSumInstance) : IDMInstance × ℕ :=
  if x.target = 0 then
    (⟨4, [⟨0, 1, 2, 2, 2⟩, ⟨1, 2, 2, 2, 2⟩, ⟨2, 3, 1, 1, 1⟩, ⟨2, 3, 2, 1, 2⟩], [2, 0, 2, 0]⟩, 1)
  else
    let pos := x.numbers.filter fun a => decide (a ≠ 0)
    let A := pos.sum
    if A = 0 then
      (⟨4, [⟨0, 1, 2, 2, 2⟩, ⟨1, 2, 2, 2, 2⟩, ⟨2, 3, 1, 1, 1⟩], [2, 0, 1, 0]⟩, 1)
    else
      (⟨4,
        ⟨0, 1, 2 * A, 2, 2⟩ :: ⟨1, 2, 2 * A, 2, 2⟩ :: ⟨2, 3, 1, 1, 1⟩ ::
          pos.map fun a => ⟨2, 3, 2 * a, 1, 2⟩,
        [2 * A, 0, 2 * x.target, 0]⟩, 1)

private lemma subsetSum_filter_pos_iff (nums : List ℕ) (k : ℕ) :
    (⟨nums, k⟩ : SubsetSumInstance) ∈ SubsetSum ↔
      (⟨nums.filter fun a => decide (a ≠ 0), k⟩ : SubsetSumInstance) ∈ SubsetSum := by
  rw [mem_SubsetSum_iff_sublist, mem_SubsetSum_iff_sublist]
  constructor
  · rintro ⟨s, hs, hsum⟩
    refine ⟨s.filter fun a => decide (a ≠ 0), hs.filter _, ?_⟩
    have hfilt_sum : ∀ l : List ℕ, (l.filter fun a => decide (a ≠ 0)).sum = l.sum := by
      intro l; induction l with
      | nil => simp
      | cons a as ih =>
        rw [List.filter_cons]
        by_cases ha : a = 0
        · subst ha
          simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.sum_cons, zero_add, ih]
        · simp only [ne_eq, ha, not_false_eq_true, decide_true, ↓reduceIte, List.sum_cons, ih]
    rw [hfilt_sum, hsum]
  · rintro ⟨s, hs, hsum⟩
    exact ⟨s, hs.trans (List.filter_sublist), hsum⟩

private lemma sublist_iff_exists_finset (L : List ℕ) (k : ℕ) :
    (∃ s, List.Sublist s L ∧ s.sum = k) ↔
      ∃ F : Finset (Fin L.length), (∑ i ∈ F, L[i.1]'i.2) = k := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    induction hs with
    | slnil => exact ⟨∅, by simp⟩
    | @cons l₁ l₂ a _ ih =>
      obtain ⟨F, hF⟩ := ih
      refine ⟨F.map ⟨Fin.succ, Fin.succ_injective _⟩, ?_⟩
      simpa [Finset.sum_map] using hF
    | @cons_cons l₁ l₂ a _ ih =>
      obtain ⟨F, hF⟩ := ih
      refine ⟨insert 0 (F.map ⟨Fin.succ, Fin.succ_injective _⟩), ?_⟩
      rw [Finset.sum_insert (by simp), Finset.sum_map]
      simpa using congrArg (a + ·) hF
  · rintro ⟨F, hF⟩
    induction L generalizing k with
    | nil =>
      have hF0 : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i _ => Fin.elim0 i
      subst hF0; simp only [Finset.sum_empty] at hF; exact ⟨[], List.Sublist.slnil, hF⟩
    | cons a as ih =>
      let F' : Finset (Fin as.length) :=
        Finset.univ.filter fun i => Fin.succ i ∈ F
      have hsum_split : (∑ i ∈ F, (a :: as)[i.1]'i.2) =
          (if (0 : Fin (a :: as).length) ∈ F then a else 0) + ∑ i ∈ F', as[i.1]'i.2 := by
        have heq : (Finset.univ.filter (· ∈ F)) = F := by ext x; simp
        conv_lhs => rw [← heq, Finset.sum_filter]
        change (∑ i : Fin (as.length + 1), if i ∈ F then (a :: as)[i.1]'i.2 else 0) = _
        rw [Fin.sum_univ_succ]
        congr 1
        rw [show (∑ i ∈ F', as[i.1]'i.2) =
            ∑ i : Fin as.length, if Fin.succ i ∈ F then as[i.1]'i.2 else 0 by
          dsimp only [F']; rw [Finset.sum_filter]]
        simp only [Fin.val_succ, List.getElem_cons_succ]
      rw [hsum_split] at hF
      obtain ⟨s, hs, hssum⟩ := ih (∑ i ∈ F', as[i.1]'i.2) F' rfl
      by_cases h0 : (0 : Fin (a :: as).length) ∈ F
      · simp only [h0, ↓reduceIte] at hF
        exact ⟨a :: s, List.Sublist.cons_cons a hs, by simp [hssum, hF]⟩
      · simp only [h0, ↓reduceIte, zero_add] at hF
        exact ⟨s, List.Sublist.cons a hs, by simp [hssum, hF]⟩

private lemma thm8_core_mp (pad : Bool) (pos : List ℕ) (k : ℕ)
    (hpos : ∀ a ∈ pos, 1 ≤ a) (hk : 1 ≤ k) (hA : 1 ≤ pos.sum) :
    let A := pos.sum
    let I : IDMInstance :=
      if pad then
        ⟨4, ⟨0, 1, 2 * A, 2, 2⟩ :: ⟨1, 2, 2 * A, 2, 2⟩ :: ⟨2, 3, 1, 1, 1⟩ ::
          pos.map fun a => ⟨2, 3, 2 * a, 1, 2⟩, [2 * A, 0, 2 * k, 0]⟩
      else
        ⟨3, ⟨0, 1, 2 * A, 2, 2⟩ :: ⟨1, 2, 1, 1, 1⟩ :: pos.map fun a => ⟨1, 2, 2 * a, 1, 2⟩,
          [2 * A, 2 * k, 0]⟩
    (I, 1) ∈ BankruptcyMaximization .AoN → (⟨pos, k⟩ : SubsetSumInstance) ∈ SubsetSum := by
  intro A I
  set p : ℕ := if pad then 1 else 0
  have hnum : I.numNodes = p + 3 := by cases pad <;> rfl
  have hlife : I.lifetime = 2 := by
    rw [lifetime_eq_two_iff]
    cases pad
    · refine ⟨⟨⟨0, 1, 2 * A, 2, 2⟩, by simp [I], rfl⟩, fun d hd => ?_⟩
      simp only [I, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_map] at hd
      rcases hd with rfl | rfl | ⟨_, _, rfl⟩ <;> dsimp only <;> omega
    · refine ⟨⟨⟨0, 1, 2 * A, 2, 2⟩, by simp [I], rfl⟩, fun d hd => ?_⟩
      simp only [I, ↓reduceIte, List.mem_cons, List.mem_map] at hd
      rcases hd with rfl | rfl | rfl | ⟨_, _, rfl⟩ <;> dsimp only <;> omega
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hlen : I.debts.length = p + 2 + pos.length := by cases pad <;> simp [I, p] <;> omega
  have hget_eq : ∀ (e : Fin I.debts.length) (idx : ℕ) (hidx : idx < I.debts.length),
      e.1 = idx → I.debts[e] = I.debts[idx]'hidx := by
    intro e idx hidx heq; simp only [Fin.getElem_fin]; congr 1
  have hget_item : ∀ (i : Fin pos.length),
      I.debts[p + 2 + i.1]'(by omega) = ⟨p + 1, p + 2, 2 * pos[i.1]'i.2, 1, 2⟩ := by
    intro i; cases pad
    · have h1 : p + 2 + i.1 = i.1 + 1 + 1 := by simp [p]; omega
      simp only [h1]; simp [I, p]
    · have h1 : p + 2 + i.1 = i.1 + 1 + 1 + 1 := by simp [p]; omega
      simp only [h1]; simp [I, p]
  have hget_1 : I.debts[p + 1]'(by omega) = ⟨p + 1, p + 2, 1, 1, 1⟩ := by cases pad <;> rfl
  have hget_relay : I.debts[p]'(by omega) = ⟨p, p + 1, 2 * A, 2, 2⟩ := by cases pad <;> rfl
  have hsum_items : ∀ (f : Fin I.debts.length → ℚ),
      (∑ e : Fin I.debts.length, if p + 1 ≤ e.1 then f e else 0) =
      f ⟨p + 1, by omega⟩ + ∑ i : Fin pos.length, f ⟨p + 2 + i.1, by omega⟩ := by
    intro f
    let S1 : Finset (Fin I.debts.length) := Finset.univ.filter fun e => p + 1 ≤ e.1
    rw [← Finset.sum_filter]
    let e1 : Fin I.debts.length := ⟨p + 1, by omega⟩
    have he1 : e1 ∈ S1 := by simp [S1, e1]
    rw [← Finset.add_sum_erase _ _ he1]
    congr 1
    refine Finset.sum_bij (fun e he => ⟨e.1 - (p + 2), by
      have he' := Finset.mem_erase.mp he
      have hge : p + 1 ≤ e.1 := (Finset.mem_filter.mp he'.2).2
      have hne : e.1 ≠ p + 1 := fun h => he'.1 (Fin.ext h)
      have hlt := e.2
      omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb heq
      have ha' := Finset.mem_erase.mp ha; have hb' := Finset.mem_erase.mp hb
      have ha2 : p + 1 ≤ a.1 := (Finset.mem_filter.mp ha'.2).2
      have hb2 : p + 1 ≤ b.1 := (Finset.mem_filter.mp hb'.2).2
      have ha3 : a.1 ≠ p + 1 := fun h => ha'.1 (Fin.ext h)
      have hb3 : b.1 ≠ p + 1 := fun h => hb'.1 (Fin.ext h)
      have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega)
    · intro i _
      refine ⟨⟨p + 2 + i.1, by have := i.2; omega⟩,
        Finset.mem_erase.mpr ⟨fun h => by
          have := congrArg Fin.val h; dsimp only [e1] at this; omega,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩,
        Fin.ext (by dsimp only; omega)⟩
    · intro a ha
      have ha' := Finset.mem_erase.mp ha
      have ha2 : p + 1 ≤ a.1 := (Finset.mem_filter.mp ha'.2).2
      have ha3 : a.1 ≠ p + 1 := fun h => ha'.1 (Fin.ext h)
      congr 1; apply Fin.ext; dsimp only; omega
  rw [mem_SubsetSum_iff_sublist, sublist_iff_exists_finset]
  · -- Soundness
    rintro ⟨hwf, σ, hval, hcnt⟩
    dsimp only at hval hcnt
    have hrelay0 : σ 0 2 = (2 * A : ℚ) ∧ ¬ I.IsBankrupt σ 0 := by
      have hd0 : I.debts[0]'(by omega) = ⟨0, 1, 2 * A, 2, 2⟩ := by cases pad <;> rfl
      have h0_only : ∀ e : Fin I.debts.length, I.debts[e].debtor = 0 ↔ e.1 = 0 := by
        intro e; constructor
        · intro hd; by_contra hne
          cases pad
          · have hp0 : p = 0 := rfl
            rcases (show e.1 = 1 ∨ 2 ≤ e.1 by omega) with h1 | h2
            · rw [hget_eq e 1 (by omega) h1] at hd; simp [I] at hd
            · have hget := hget_item ⟨e.1 - 2, by omega⟩
              rw [hget_eq e (p + 2 + (e.1 - 2)) (by omega) (by omega), hget] at hd
              dsimp only at hd; omega
          · have hp1 : p = 1 := rfl
            rcases (show e.1 = 1 ∨ e.1 = 2 ∨ 3 ≤ e.1 by omega) with h1 | h2 | h3
            · rw [hget_eq e 1 (by omega) h1] at hd; simp [I] at hd
            · rw [hget_eq e 2 (by omega) h2] at hd; simp [I] at hd
            · have hget := hget_item ⟨e.1 - 3, by omega⟩
              rw [hget_eq e (p + 2 + (e.1 - 3)) (by omega) (by omega), hget] at hd
              dsimp only at hd; omega
        · intro h0; rw [hget_eq e 0 (by omega) h0, hd0]
      have hin0 : ∀ t, I.incoming σ 0 t = 0 := fun t => by
        dsimp only [IDMInstance.incoming_eq]; apply Finset.sum_eq_zero; intro e _
        have hcr : I.debts[e].creditor ≠ 0 := by
          have hm : I.debts[e] ∈ I.debts := List.getElem_mem e.2
          generalize I.debts[e] = d at hm ⊢
          cases pad
          · simp only [I, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_map] at hm
            rcases hm with rfl | rfl | ⟨_, _, rfl⟩ <;> dsimp only <;> omega
          · simp only [I, ↓reduceIte, List.mem_cons, List.mem_map] at hm
            rcases hm with rfl | rfl | rfl | ⟨_, _, rfl⟩ <;> dsimp only <;> omega
        simp only [hcr, ↓reduceIte]
      have hσ01 : σ 0 1 = 0 := hval.2.2.2.1 ⟨0, by omega⟩ 1 le_rfl (by
        change 1 < (I.debts[0]'(by omega)).start; rw [hd0]; dsimp only; omega)
      have hout0 : ∀ t, I.outgoing σ 0 t = σ 0 t := fun t => by
        dsimp only [IDMInstance.outgoing_eq]
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin I.debts.length)]
        · simp only [(h0_only ⟨0, by omega⟩).mpr rfl, ↓reduceIte]
        · intro e _ hne
          have hnd : I.debts[e].debtor ≠ 0 := fun h => hne (Fin.ext ((h0_only e).mp h))
          simp only [hnd, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hpay : σ 0 2 = (2 * A : ℚ) := by
        have haon := hval.1 ⟨0, by omega⟩ 2 (by decide) (by rw [hlife])
        change σ 0 2 = 0 ∨ σ 0 2 = ((I.debts[0]'(by omega)).amount : ℚ) at haon
        rw [hd0] at haon; dsimp only at haon
        rcases haon with h0 | h2A
        · exfalso
          apply hval.2.2.2.2 0 (by omega) 2
          refine ⟨by decide, by rw [hlife], ⟨0, by omega⟩, (h0_only ⟨0, by omega⟩).mpr rfl,
            ⟨by change (I.debts[0]'(by omega)).deadline ≤ 2; rw [hd0], by rw [hlife], ?_⟩, ?_⟩
          · dsimp only [IDMInstance.paidBy_eq]; rw [hIcc2, Finset.sum_pair (by decide), hσ01, h0]
            change 0 + 0 < ((I.debts[0]'(by omega)).amount : ℚ); rw [hd0]; dsimp only
            have : (1 : ℚ) ≤ (A : ℚ) := by exact_mod_cast hA
            push_cast; linarith
          · dsimp only [IDMInstance.cashWithBailout_eq]
            rw [hIcc2, Finset.sum_pair (by decide), hin0 1, hin0 2, hout0 1, hout0 2, hσ01, h0]
            have hi0 : I.initAsset 0 = 2 * A := by cases pad <;> rfl
            rw [hi0]; change ((I.debts[0]'(by omega)).amount : ℚ) ≤ _; rw [hd0]; dsimp only
            push_cast; linarith
        · simpa using h2A
      refine ⟨hpay, fun ⟨t, e, hdeb, hdl, htT, hlt⟩ => ?_⟩
      have he0 : e.1 = 0 := (h0_only e).mp hdeb
      have hde : I.debts[e] = ⟨0, 1, 2 * A, 2, 2⟩ := by rw [hget_eq e 0 (by omega) he0, hd0]
      have ht2 : t = 2 := by rw [hde] at hdl; rw [hlife] at htT; dsimp only at hdl; omega
      subst ht2
      dsimp only [IDMInstance.paidBy_eq] at hlt
      rw [hIcc2, Finset.sum_pair (by decide), he0, hσ01, hpay, hde] at hlt
      dsimp only at hlt; push_cast at hlt; linarith
    have hrelay_p : σ p 2 = (2 * A : ℚ) ∧ (∀ u < p + 1, ¬ I.IsBankrupt σ u) := by
      cases pad
      · have hp0 : p = 0 := rfl
        rw [hp0]
        exact ⟨hrelay0.1, fun u hu => by rw [show u = 0 by omega]; exact hrelay0.2⟩
      · have hp1 : p = 1 := rfl
        have hget_r1 : I.debts[1]'(by omega) = ⟨1, 2, 2 * A, 2, 2⟩ := rfl
        have h1_only : ∀ e : Fin I.debts.length, I.debts[e].debtor = 1 ↔ e.1 = 1 := by
          intro e; constructor
          · intro hd; by_contra hne
            rcases (show e.1 = 0 ∨ e.1 = 2 ∨ 3 ≤ e.1 by omega) with h0 | h2 | h3
            · rw [hget_eq e 0 (by omega) h0] at hd; simp [I] at hd
            · rw [hget_eq e 2 (by omega) h2] at hd; simp [I] at hd
            · have hget := hget_item ⟨e.1 - 3, by omega⟩
              rw [hget_eq e (p + 2 + (e.1 - 3)) (by omega) (by omega), hget] at hd
              dsimp only at hd; omega
          · intro h1; rw [hget_eq e 1 (by omega) h1, hget_r1]
        have hin1_only : ∀ e : Fin I.debts.length, I.debts[e].creditor = 1 ↔ e.1 = 0 := by
          intro e; constructor
          · intro hc; by_contra hne
            rcases (show e.1 = 1 ∨ e.1 = 2 ∨ 3 ≤ e.1 by omega) with h1 | h2 | h3
            · rw [hget_eq e 1 (by omega) h1] at hc; simp [I] at hc
            · rw [hget_eq e 2 (by omega) h2] at hc; simp [I] at hc
            · have hget := hget_item ⟨e.1 - 3, by omega⟩
              rw [hget_eq e (p + 2 + (e.1 - 3)) (by omega) (by omega), hget] at hc
              dsimp only at hc; omega
          · intro h0; rw [hget_eq e 0 (by omega) h0]; rfl
        have hin1 : ∀ t, I.incoming σ 1 t = σ 0 t := fun t => by
          dsimp only [IDMInstance.incoming_eq]
          rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin I.debts.length)]
          · simp only [(hin1_only ⟨0, by omega⟩).mpr rfl, ↓reduceIte]
          · intro e _ hne
            have hnc : I.debts[e].creditor ≠ 1 := fun h => hne (Fin.ext ((hin1_only e).mp h))
            simp only [hnc, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hout1 : ∀ t, I.outgoing σ 1 t = σ 1 t := fun t => by
          dsimp only [IDMInstance.outgoing_eq]
          rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin I.debts.length)]
          · simp only [(h1_only ⟨1, by omega⟩).mpr rfl, ↓reduceIte]
          · intro e _ hne
            have hnd : I.debts[e].debtor ≠ 1 := fun h => hne (Fin.ext ((h1_only e).mp h))
            simp only [hnd, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hσ01 : σ 0 1 = 0 := hval.2.2.2.1 ⟨0, by omega⟩ 1 le_rfl (by
          change 1 < (I.debts[0]'(by omega)).start; simp [I])
        have hσ11 : σ 1 1 = 0 := hval.2.2.2.1 ⟨1, by omega⟩ 1 le_rfl (by
          change 1 < (I.debts[1]'(by omega)).start; simp [I])
        have hpay1 : σ 1 2 = (2 * A : ℚ) := by
          have haon := hval.1 ⟨1, by omega⟩ 2 (by decide) (by rw [hlife])
          change σ 1 2 = 0 ∨ σ 1 2 = ((I.debts[1]'(by omega)).amount : ℚ) at haon
          rw [hget_r1] at haon
          dsimp only at haon
          rcases haon with h0 | h2A
          · exfalso; apply hval.2.2.2.2 1 (by omega) 2
            refine ⟨by decide, by rw [hlife], ⟨1, by omega⟩, (h1_only ⟨1, by omega⟩).mpr rfl,
              ⟨by change (I.debts[1]'(by omega)).deadline ≤ 2; rw [hget_r1], by rw [hlife], ?_⟩,
              ?_⟩
            · dsimp only [IDMInstance.paidBy_eq]; rw [hIcc2, Finset.sum_pair (by decide), hσ11, h0]
              change 0 + 0 < ((I.debts[1]'(by omega)).amount : ℚ); rw [hget_r1]; dsimp only
              have : (1 : ℚ) ≤ (A : ℚ) := by exact_mod_cast hA
              push_cast; linarith
            · dsimp only [IDMInstance.cashWithBailout_eq]
              rw [hIcc2, Finset.sum_pair (by decide), hin1 1, hin1 2, hout1 1, hout1 2, hσ01, hσ11,
                hrelay0.1, h0]
              have hi1 : I.initAsset 1 = 0 := rfl
              rw [hi1]; change ((I.debts[1]'(by omega)).amount : ℚ) ≤ _; rw [hget_r1]
              dsimp only; push_cast; linarith
          · simpa using h2A
        rw [hp1]
        refine ⟨hpay1, fun u hu => ?_⟩
        rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
        · exact hrelay0.2
        · rintro ⟨t, e, hdeb, hdl, htT, hlt⟩
          have he1 : e.1 = 1 := (h1_only e).mp hdeb
          have hde : I.debts[e] = ⟨1, 2, 2 * A, 2, 2⟩ := by
            rw [hget_eq e 1 (by omega) he1, hget_r1]
          have ht2 : t = 2 := by rw [hde] at hdl; rw [hlife] at htT; dsimp only at hdl; omega
          subst ht2
          dsimp only [IDMInstance.paidBy_eq] at hlt
          rw [hIcc2, Finset.sum_pair (by decide), he1, hσ11, hpay1, hde] at hlt
          dsimp only at hlt; push_cast at hlt; linarith
    -- Sink `p + 2` has no outgoing debts.
    have hsink_nb : ¬ I.IsBankrupt σ (p + 2) := by
      rintro ⟨_, e, hdeb, _⟩
      have hm : I.debts[e] ∈ I.debts := List.getElem_mem e.2
      generalize I.debts[e] = d at hm hdeb
      cases pad
      · simp only [I, p, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_map] at hm hdeb
        rcases hm with rfl | rfl | ⟨_, _, rfl⟩ <;> dsimp only at hdeb <;> omega
      · simp only [I, p, ↓reduceIte, List.mem_cons, List.mem_map] at hm hdeb
        rcases hm with rfl | rfl | rfl | ⟨_, _, rfl⟩ <;> dsimp only at hdeb <;> omega
    -- Therefore node `v := p + 1` MUST be bankrupt!
    have hv_bank : I.IsBankrupt σ (p + 1) := by
      classical
      rw [IDMInstance.bankruptcyCount_eq_card] at hcnt
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcnt)
      simp only [Finset.mem_filter, Finset.mem_range] at hu
      have hu_eq : u = p + 1 := by
        by_contra hne
        by_cases hlt : u < p + 1
        · exact hrelay_p.2 u hlt hu.2
        · have : u = p + 2 := by omega
          subst this; exact hsink_nb hu.2
      exact hu_eq ▸ hu.2
    -- Total incoming to `v = p + 1` is `0` at `t = 1` and `2*A` at `t = 2`.
    have hvin_only : ∀ e : Fin I.debts.length, I.debts[e].creditor = p + 1 ↔ e.1 = p := by
      intro e; constructor
      · intro hc; by_contra hne
        cases pad
        · have hp0 : p = 0 := rfl
          rcases (show e.1 = 1 ∨ 2 ≤ e.1 by omega) with h1 | h2
          · rw [hget_eq e 1 (by omega) h1] at hc; simp [I, p] at hc
          · have hget := hget_item ⟨e.1 - 2, by omega⟩
            rw [hget_eq e (p + 2 + (e.1 - 2)) (by omega) (by omega), hget] at hc
            dsimp only at hc; omega
        · have hp1 : p = 1 := rfl
          rcases (show e.1 = 0 ∨ e.1 = 2 ∨ 3 ≤ e.1 by omega) with h0 | h2 | h3
          · rw [hget_eq e 0 (by omega) h0] at hc; simp [I, p] at hc
          · rw [hget_eq e 2 (by omega) h2] at hc; simp [I, p] at hc
          · have hget := hget_item ⟨e.1 - 3, by omega⟩
            rw [hget_eq e (p + 2 + (e.1 - 3)) (by omega) (by omega), hget] at hc
            dsimp only at hc; omega
      · intro hp; rw [hget_eq e p (by omega) hp, hget_relay]
    have hvin : ∀ t, I.incoming σ (p + 1) t = σ p t := fun t => by
      dsimp only [IDMInstance.incoming_eq]
      rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin I.debts.length)]
      · simp only [(hvin_only ⟨p, by omega⟩).mpr rfl, ↓reduceIte]
      · intro e _ hne
        have hnc : I.debts[e].creditor ≠ p + 1 := fun h => hne (Fin.ext ((hvin_only e).mp h))
        simp only [hnc, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hσp1 : σ p 1 = 0 := hval.2.2.2.1 ⟨p, by omega⟩ 1 le_rfl (by
      change 1 < (I.debts[p]'(by omega)).start; rw [hget_relay]; dsimp only; omega)
    -- Sum of amounts of all outgoing debts of `v = p + 1` is `1 + 2 * A`.
    have hvout_iff : ∀ e : Fin I.debts.length, I.debts[e].debtor = p + 1 ↔ p + 1 ≤ e.1 := by
      intro e; constructor
      · intro hd; by_contra hlt; push Not at hlt
        cases pad
        · have hp0 : p = 0 := rfl
          have h0 : e.1 = 0 := by omega
          rw [hget_eq e 0 (by omega) h0] at hd; simp [I, p] at hd
        · have hp1 : p = 1 := rfl
          rcases (show e.1 = 0 ∨ e.1 = 1 by omega) with h0 | h1
          · rw [hget_eq e 0 (by omega) h0] at hd; simp [I, p] at hd
          · rw [hget_eq e 1 (by omega) h1] at hd; simp [I, p] at hd
      · intro hge
        by_cases h1 : e.1 = p + 1
        · rw [hget_eq e (p + 1) (by omega) h1, hget_1]
        · have hget := hget_item ⟨e.1 - (p + 2), by omega⟩
          rw [hget_eq e (p + 2 + (e.1 - (p + 2))) (by omega) (by omega), hget]
    have hv_sum_amt : (∑ e : Fin I.debts.length,
        if p + 1 ≤ e.1 then (I.debts[e].amount : ℚ) else 0) = 1 + 2 * (A : ℚ) := by
      rw [hsum_items (fun e => (I.debts[e].amount : ℚ))]
      simp only [Fin.getElem_fin, hget_1]
      have hitems : (∑ i : Fin pos.length, ((I.debts[p + 2 + i.1]'(by omega)).amount : ℚ)) =
          2 * (A : ℚ) := by
        have : ∀ i : Fin pos.length,
            ((I.debts[p + 2 + i.1]'(by omega)).amount : ℚ) = 2 * (pos[i.1]'i.2 : ℚ) := fun i => by
          rw [hget_item i]; push_cast; ring
        simp_rw [this, ← Finset.mul_sum]
        have hsum_pos : (∑ i : Fin pos.length, (pos[i.1]'i.2 : ℚ)) = (A : ℚ) := by
          rw [← Nat.cast_sum]; congr 1
          rw [Fin.sum_univ_def, List.map_getElem_finRange]
        rw [hsum_pos]
      rw [hitems]; norm_num
    -- Node `v = p + 1` CANNOT have any overdue debt at `t = 2`!
    have hno_ov2 : ∀ e : Fin I.debts.length, I.debts[e].debtor = p + 1 → ¬ I.IsOverdue σ e 2 := by
      intro e hdeb hov
      -- Since `AoN` and `paidBy σ e 2 < amount`, `paidBy σ e 2 = 0`!
      have hpaid0 : IDMInstance.paidBy σ e.1 2 = 0 := by
        have h1 := hval.1 e 1 le_rfl (by rw [hlife]; decide)
        have h2 := hval.1 e 2 (by decide) (by rw [hlife])
        have hlt := hov.2.2
        dsimp only [IDMInstance.paidBy_eq] at hlt ⊢
        rw [hIcc2, Finset.sum_pair (by decide)] at hlt ⊢
        rcases h1 with h10 | h1a <;> rcases h2 with h20 | h2a
        · linarith
        · linarith
        · linarith
        · have hpos' : (1 : ℚ) ≤ (I.debts[e].amount : ℚ) := by
            exact_mod_cast (hwf.2 _ (List.getElem_mem e.2)).2.2.1
          linarith
      -- Total paid by `v` over `t = 1, 2` is `≤ (1 + 2*A) - amount(e)`!
      have htot_out : I.outgoing σ (p + 1) 1 + I.outgoing σ (p + 1) 2 ≤
          1 + 2 * (A : ℚ) - (I.debts[e].amount : ℚ) := by
        dsimp only [IDMInstance.outgoing_eq]
        rw [← Finset.sum_add_distrib]
        have heq_sum : (∑ e' : Fin I.debts.length,
            ((if I.debts[e'].debtor = p + 1 then σ e'.1 1 else 0) +
             (if I.debts[e'].debtor = p + 1 then σ e'.1 2 else 0))) =
            ∑ e' : Fin I.debts.length,
              if p + 1 ≤ e'.1 then IDMInstance.paidBy σ e'.1 2 else 0 := by
          apply Finset.sum_congr rfl; intro e' _
          simp_rw [hvout_iff e']; dsimp only [IDMInstance.paidBy_eq]
          rw [hIcc2, Finset.sum_pair (by decide)]
          split_ifs <;> ring
        rw [heq_sum]
        have hbound : ∀ e' : Fin I.debts.length,
            (if p + 1 ≤ e'.1 then IDMInstance.paidBy σ e'.1 2 else 0) ≤
            (if p + 1 ≤ e'.1 then (I.debts[e'].amount : ℚ) else 0) -
              (if e' = e then (I.debts[e].amount : ℚ) else 0) := by
          intro e'
          by_cases heq : e' = e
          · subst e'
            simp only [(hvout_iff e).mp hdeb, ↓reduceIte, hpaid0]
            linarith
          · simp only [heq, ↓reduceIte, sub_zero]
            by_cases hge : p + 1 ≤ e'.1
            · simp only [hge, ↓reduceIte]
              have := hval.2.2.1 e'; dsimp only [IDMInstance.totalPaid_eq] at this;
                rwa [hlife] at this
            · simp only [hge, ↓reduceIte, le_rfl]
        have hsum_le := Finset.sum_le_sum fun e' (_ : e' ∈ Finset.univ) => hbound e'
        rw [Finset.sum_sub_distrib, hv_sum_amt, Finset.sum_ite_eq'] at hsum_le
        simpa using hsum_le
      have hcash2 : (I.debts[e].amount : ℚ) ≤ I.cashWithBailout (fun _ => 0) σ (p + 1) 2 := by
        dsimp only [IDMInstance.cashWithBailout_eq]
        rw [hIcc2, Finset.sum_pair (by decide), hvin 1, hvin 2, hσp1, hrelay_p.1]
        have hi : I.initAsset (p + 1) = 2 * k := by cases pad <;> rfl
        rw [hi]
        have hk1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
        push_cast; linarith
      exact hval.2.2.2.2 (p + 1) (by omega) 2 ⟨by decide, by rw [hlife], e, hdeb, hov, hcash2⟩
    -- So `v = p + 1` MUST be bankrupt at `t = 1` (on debt `p + 1`, i.e., `1@1`)!
    obtain ⟨t0, e0, hdeb0, hdl0, ht0T, hlt0⟩ := hv_bank
    have ht0 : t0 = 1 := by
      have hge1 : 1 ≤ t0 := by
        have h1 := (hwf.2 _ (List.getElem_mem e0.2)).2.2.2.1
        have h2 := (hwf.2 _ (List.getElem_mem e0.2)).2.2.2.2
        simp only [Fin.getElem_fin] at hdl0
        omega
      by_contra hne
      have ht2 : t0 = 2 := by rw [hlife] at ht0T; omega
      subst ht2; exact hno_ov2 e0 hdeb0 ⟨hdl0, ht0T, hlt0⟩
    subst ht0
    -- By non-withholding at `t = 1`, `cash(p + 1, 1) < amount(e0) = 1`, and since `AoN` is
    -- integer-valued, `cash(p + 1, 1) = 0`, so `outgoing(p + 1, 1) = 2 * k`!
    have he0_eq : e0.1 = p + 1 := by
      have hge := (hvout_iff e0).mp hdeb0
      by_contra hne
      have hget := hget_item ⟨e0.1 - (p + 2), by omega⟩
      rw [hget_eq e0 (p + 2 + (e0.1 - (p + 2))) (by omega) (by omega), hget] at hdl0
      dsimp only at hdl0; omega
    have hde0 : I.debts[e0] = ⟨p + 1, p + 2, 1, 1, 1⟩ := by
      rw [hget_eq e0 (p + 1) (by omega) he0_eq, hget_1]
    have hσ1_zero : σ (p + 1) 1 = 0 := by
      have haon := hval.1 e0 1 le_rfl (by rw [hlife]; decide)
      rw [hde0] at haon; dsimp only at haon
      dsimp only [IDMInstance.paidBy_eq] at hlt0; rw [hIcc1, Finset.sum_singleton, hde0] at hlt0
      dsimp only at hlt0; rw [he0_eq] at haon hlt0
      rcases haon with h0 | h1
      · exact h0
      · norm_num at h1 hlt0; linarith
    have hcash1_lt1 : I.cashWithBailout (fun _ => 0) σ (p + 1) 1 < 1 := by
      by_contra hge1; push Not at hge1
      apply hval.2.2.2.2 (p + 1) (by omega) 1
      refine ⟨le_rfl, by rw [hlife]; decide, e0, hdeb0, ⟨hdl0, ht0T, hlt0⟩, ?_⟩
      rw [hde0]; simpa using hge1
    have hcash1_nn := hval.2.1 (p + 1) (by omega) 1 (by rw [hlife]; decide)
    have hcash1_eq : I.cashWithBailout (fun _ => 0) σ (p + 1) 1 =
        (2 * k : ℚ) - ∑ i : Fin pos.length, σ (p + 2 + i.1) 1 := by
      dsimp only [IDMInstance.cashWithBailout_eq]
      rw [hIcc1, Finset.sum_singleton, hvin 1, hσp1]
      have hi : I.initAsset (p + 1) = 2 * k := by cases pad <;> rfl
      rw [hi]
      have hout1 : I.outgoing σ (p + 1) 1 = ∑ i : Fin pos.length, σ (p + 2 + i.1) 1 := by
        dsimp only [IDMInstance.outgoing_eq]
        have heq1 : (∑ e : Fin I.debts.length,
            if I.debts[e].debtor = p + 1 then σ e.1 1 else 0) =
            ∑ e : Fin I.debts.length, if p + 1 ≤ e.1 then σ e.1 1 else 0 := by
          apply Finset.sum_congr rfl; intro e _; simp_rw [hvout_iff e]
        rw [heq1, hsum_items (fun e => σ e.1 1)]
        dsimp only
        rw [hσ1_zero, zero_add]
      rw [hout1]; push_cast; ring
    classical
    let F : Finset (Fin pos.length) := Finset.univ.filter fun i => σ (p + 2 + i.1) 1 ≠ 0
    have hsum_F : (∑ i : Fin pos.length, σ (p + 2 + i.1) 1) =
        2 * ((∑ i ∈ F, pos[i.1]'i.2 : ℕ) : ℚ) := by
      rw [Nat.cast_sum, Finset.mul_sum]; dsimp only [F]; rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro i _
      have haon := hval.1 ⟨p + 2 + i.1, by omega⟩ 1 le_rfl (by rw [hlife]; decide)
      change σ (p + 2 + i.1) 1 = 0 ∨
        σ (p + 2 + i.1) 1 = ((I.debts[p + 2 + i.1]'(by omega)).amount : ℚ) at haon
      rw [hget_item i] at haon; dsimp only at haon
      rcases haon with h0 | ha
      · simp [h0]
      · have hpos' : (1 : ℚ) ≤ (pos[i.1]'i.2 : ℚ) := by
          exact_mod_cast hpos _ (List.getElem_mem i.2)
        have hne : σ (p + 2 + i.1) 1 ≠ 0 := by push_cast at ha; linarith
        rw [ite_eq_left_iff.mpr (fun h => absurd hne h), ha]; push_cast; ring
    rw [hcash1_eq, hsum_F] at hcash1_lt1 hcash1_nn
    have hnat_le : 2 * (∑ i ∈ F, pos[i.1]'i.2) ≤ 2 * k := by
      have : (2 * ((∑ i ∈ F, pos[i.1]'i.2 : ℕ) : ℚ)) ≤ (2 * k : ℚ) := by linarith
      exact_mod_cast this
    have hnat_gt : 2 * k < 2 * (∑ i ∈ F, pos[i.1]'i.2) + 1 := by
      have : (2 * k : ℚ) < 2 * ((∑ i ∈ F, pos[i.1]'i.2 : ℕ) : ℚ) + 1 := by linarith
      exact_mod_cast this
    exact ⟨F, by dsimp only; omega⟩

private lemma thm8_core_mpr (pad : Bool) (pos : List ℕ) (k : ℕ)
    (hpos : ∀ a ∈ pos, 1 ≤ a) (hk : 1 ≤ k) (hA : 1 ≤ pos.sum) :
    let A := pos.sum
    let I : IDMInstance :=
      if pad then
        ⟨4, ⟨0, 1, 2 * A, 2, 2⟩ :: ⟨1, 2, 2 * A, 2, 2⟩ :: ⟨2, 3, 1, 1, 1⟩ ::
          pos.map fun a => ⟨2, 3, 2 * a, 1, 2⟩, [2 * A, 0, 2 * k, 0]⟩
      else
        ⟨3, ⟨0, 1, 2 * A, 2, 2⟩ :: ⟨1, 2, 1, 1, 1⟩ :: pos.map fun a => ⟨1, 2, 2 * a, 1, 2⟩,
          [2 * A, 2 * k, 0]⟩
    (⟨pos, k⟩ : SubsetSumInstance) ∈ SubsetSum → (I, 1) ∈ BankruptcyMaximization .AoN := by
  intro A I
  set p : ℕ := if pad then 1 else 0
  have hnum : I.numNodes = p + 3 := by cases pad <;> rfl
  have hwf : I.IsWellFormed := by
    cases pad <;> refine ⟨by rfl, fun d hd => ?_⟩
    · simp only [I, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_map] at hd ⊢
      rcases hd with rfl | rfl | ⟨a, ha, rfl⟩
      · dsimp only; omega
      · dsimp only; omega
      · have := hpos a ha; dsimp only; omega
    · simp only [I, ↓reduceIte, List.mem_cons, List.mem_map] at hd ⊢
      rcases hd with rfl | rfl | rfl | ⟨a, ha, rfl⟩
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · have := hpos a ha; dsimp only; omega
  have hlife : I.lifetime = 2 := by
    rw [lifetime_eq_two_iff]
    cases pad
    · refine ⟨⟨⟨0, 1, 2 * A, 2, 2⟩, by simp [I], rfl⟩, fun d hd => ?_⟩
      simp only [I, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_map] at hd
      rcases hd with rfl | rfl | ⟨_, _, rfl⟩ <;> dsimp only <;> omega
    · refine ⟨⟨⟨0, 1, 2 * A, 2, 2⟩, by simp [I], rfl⟩, fun d hd => ?_⟩
      simp only [I, ↓reduceIte, List.mem_cons, List.mem_map] at hd
      rcases hd with rfl | rfl | rfl | ⟨_, _, rfl⟩ <;> dsimp only <;> omega
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hlen : I.debts.length = p + 2 + pos.length := by cases pad <;> simp [I, p] <;> omega
  have hget_eq : ∀ (e : Fin I.debts.length) (idx : ℕ) (hidx : idx < I.debts.length),
      e.1 = idx → I.debts[e] = I.debts[idx]'hidx := by
    intro e idx hidx heq; simp only [Fin.getElem_fin]; congr 1
  have hget_item : ∀ (i : Fin pos.length),
      I.debts[p + 2 + i.1]'(by omega) = ⟨p + 1, p + 2, 2 * pos[i.1]'i.2, 1, 2⟩ := by
    intro i; cases pad
    · have h1 : p + 2 + i.1 = i.1 + 1 + 1 := by simp [p]; omega
      simp only [h1]; simp [I, p]
    · have h1 : p + 2 + i.1 = i.1 + 1 + 1 + 1 := by simp [p]; omega
      simp only [h1]; simp [I, p]
  have hget_1 : I.debts[p + 1]'(by omega) = ⟨p + 1, p + 2, 1, 1, 1⟩ := by cases pad <;> rfl
  have hget_relay : I.debts[p]'(by omega) = ⟨p, p + 1, 2 * A, 2, 2⟩ := by cases pad <;> rfl
  have hsum_items : ∀ (f : Fin I.debts.length → ℚ),
      (∑ e : Fin I.debts.length, if p + 1 ≤ e.1 then f e else 0) =
      f ⟨p + 1, by omega⟩ + ∑ i : Fin pos.length, f ⟨p + 2 + i.1, by omega⟩ := by
    intro f
    let S1 : Finset (Fin I.debts.length) := Finset.univ.filter fun e => p + 1 ≤ e.1
    rw [← Finset.sum_filter]
    let e1 : Fin I.debts.length := ⟨p + 1, by omega⟩
    have he1 : e1 ∈ S1 := by simp [S1, e1]
    rw [← Finset.add_sum_erase _ _ he1]
    congr 1
    refine Finset.sum_bij (fun e he => ⟨e.1 - (p + 2), by
      have he' := Finset.mem_erase.mp he
      have hge : p + 1 ≤ e.1 := (Finset.mem_filter.mp he'.2).2
      have hne : e.1 ≠ p + 1 := fun h => he'.1 (Fin.ext h)
      have hlt := e.2
      omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb heq
      have ha' := Finset.mem_erase.mp ha; have hb' := Finset.mem_erase.mp hb
      have ha2 : p + 1 ≤ a.1 := (Finset.mem_filter.mp ha'.2).2
      have hb2 : p + 1 ≤ b.1 := (Finset.mem_filter.mp hb'.2).2
      have ha3 : a.1 ≠ p + 1 := fun h => ha'.1 (Fin.ext h)
      have hb3 : b.1 ≠ p + 1 := fun h => hb'.1 (Fin.ext h)
      have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega)
    · intro i _
      refine ⟨⟨p + 2 + i.1, by have := i.2; omega⟩,
        Finset.mem_erase.mpr ⟨fun h => by
          have := congrArg Fin.val h; dsimp only [e1] at this; omega,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩,
        Fin.ext (by dsimp only; omega)⟩
    · intro a ha
      have ha' := Finset.mem_erase.mp ha
      have ha2 : p + 1 ≤ a.1 := (Finset.mem_filter.mp ha'.2).2
      have ha3 : a.1 ≠ p + 1 := fun h => ha'.1 (Fin.ext h)
      congr 1; apply Fin.ext; dsimp only; omega
  rw [mem_SubsetSum_iff_sublist, sublist_iff_exists_finset]
  · -- Completeness: subset `F` summing to `k` gives a valid `AoN` schedule with `v = p + 1`
    -- bankrupt at `t = 1` (and paying the overdue `1@1` debt at `t = 2` so `v` is
    -- non-withholding!).
    classical
    rintro ⟨F, hF⟩
    let σ : Schedule := fun e t =>
      if e < p + 1 then if t = 2 then (2 * A : ℚ) else 0
      else if e = p + 1 then if t = 2 then 1 else 0
      else if h : e - (p + 2) < pos.length then
        let i : Fin pos.length := ⟨e - (p + 2), h⟩
        if (t = 1 ∧ i ∈ F) ∨ (t = 2 ∧ i ∉ F) then (2 * pos[i.1]'i.2 : ℚ) else 0
      else 0
    have hamt_relay : ∀ e : Fin I.debts.length, e.1 < p + 1 → (I.debts[e].amount : ℚ) = 2 * A := by
      intro e h1
      cases pad
      · have hp0 : p = 0 := rfl
        have h0 : e.1 = 0 := by omega
        rw [hget_eq e 0 (by omega) h0]; simp [I]
      · have hp1 : p = 1 := rfl
        rcases (show e.1 = 0 ∨ e.1 = 1 by omega) with h0 | h1'
        · rw [hget_eq e 0 (by omega) h0]; simp [I]
        · rw [hget_eq e 1 (by omega) h1']; simp [I]
    have hmv : I.MeetsVariant .AoN σ := by
      intro e t _ _
      by_cases h1 : e.1 < p + 1
      · rw [hamt_relay e h1]; dsimp only [σ]; simp only [h1, ↓reduceIte]; split_ifs <;> simp
      · by_cases h2 : e.1 = p + 1
        · rw [hget_eq e (p + 1) (by omega) h2, hget_1]
          dsimp only [σ]; simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; split_ifs <;> simp
        · have hlt : e.1 - (p + 2) < pos.length := by have := e.2; omega
          have he_eq : e.1 = p + 2 + (e.1 - (p + 2)) := by omega
          have he_lt : p + 2 + (e.1 - (p + 2)) < I.debts.length := by omega
          rw [hget_eq e (p + 2 + (e.1 - (p + 2))) he_lt he_eq, hget_item ⟨e.1 - (p + 2), hlt⟩]
          dsimp only [σ]; simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]
          simp only [hlt, ↓reduceDIte]; split_ifs <;> simp
    have hpaid2_all : ∀ e : Fin I.debts.length, IDMInstance.paidBy σ e.1 2 =
      (I.debts[e].amount : ℚ) := by
      intro e; dsimp only [IDMInstance.paidBy_eq]; rw [hIcc2,
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      by_cases h1 : e.1 < p + 1
      · rw [hamt_relay e h1]; dsimp only [σ]; simp only [h1, ↓reduceIte]; norm_num
      · by_cases h2 : e.1 = p + 1
        · rw [hget_eq e (p + 1) (by omega) h2, hget_1]
          dsimp only [σ]; simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; norm_num
        · have hlt : e.1 - (p + 2) < pos.length := by have := e.2; omega
          have he_eq : e.1 = p + 2 + (e.1 - (p + 2)) := by omega
          have he_lt : p + 2 + (e.1 - (p + 2)) < I.debts.length := by omega
          rw [hget_eq e (p + 2 + (e.1 - (p + 2))) he_lt he_eq, hget_item ⟨e.1 - (p + 2), hlt⟩]
          have hsum_σ : ∀ i : Fin pos.length,
              σ (p + 2 + i.1) 1 + σ (p + 2 + i.1) 2 = ((2 * pos[i.1]'i.2 : ℕ) : ℚ) := by
            intro i
            have h1' : ¬(p + 2 + i.1 < p + 1) := by omega
            have h2' : ¬(p + 2 + i.1 = p + 1) := by omega
            have hsub : p + 2 + i.1 - (p + 2) = i.1 := by omega
            dsimp only [σ]
            simp only [h1', h2', ↓reduceIte, hsub, i.2, ↓reduceDIte]
            by_cases hmem : i ∈ F
            · simp only [hmem, not_true_eq_false, true_and, false_and,
                show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 1 by decide, or_false,
                ↓reduceIte, add_zero, Nat.cast_mul, Nat.cast_ofNat]
            · simp only [hmem, not_false_eq_true, true_and, false_and,
                show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 1 by decide, or_false, false_or,
                ↓reduceIte, zero_add, Nat.cast_mul, Nat.cast_ofNat]
          have hs := hsum_σ ⟨e.1 - (p + 2), hlt⟩
          dsimp only at hs
          rwa [← he_eq] at hs
    -- Compute `outgoing(p + 1, 1) = 2*k` and `outgoing(p + 1, 2) = 1 + 2*(A - k)`.
    have hvout_iff : ∀ e : Fin I.debts.length, I.debts[e].debtor = p + 1 ↔ p + 1 ≤ e.1 := by
      intro e; constructor
      · intro hd; by_contra hlt; push Not at hlt
        cases pad
        · have hp0 : p = 0 := rfl
          have h0 : e.1 = 0 := by omega
          rw [hget_eq e 0 (by omega) h0] at hd; simp [I, p] at hd
        · have hp1 : p = 1 := rfl
          rcases (show e.1 = 0 ∨ e.1 = 1 by omega) with h0 | h1
          · rw [hget_eq e 0 (by omega) h0] at hd; simp [I, p] at hd
          · rw [hget_eq e 1 (by omega) h1] at hd; simp [I, p] at hd
      · intro hge
        by_cases h1 : e.1 = p + 1
        · rw [hget_eq e (p + 1) (by omega) h1, hget_1]
        · have hget := hget_item ⟨e.1 - (p + 2), by omega⟩
          rw [hget_eq e (p + 2 + (e.1 - (p + 2))) (by omega) (by omega), hget]
    have hvout1 : I.outgoing σ (p + 1) 1 = (2 * k : ℚ) := by
      dsimp only [IDMInstance.outgoing_eq]
      have heq1 : (∑ e : Fin I.debts.length,
          if I.debts[e].debtor = p + 1 then σ e.1 1 else 0) =
          ∑ e : Fin I.debts.length, if p + 1 ≤ e.1 then σ e.1 1 else 0 := by
        apply Finset.sum_congr rfl; intro e _; simp_rw [hvout_iff e]
      rw [heq1, hsum_items (fun e => σ e.1 1)]
      have hz : σ (p + 1) 1 = 0 := by dsimp only [σ]; simp
      dsimp only; rw [hz, zero_add]
      have hterm : ∀ i : Fin pos.length, σ (p + 2 + i.1) 1 =
          if i ∈ F then (2 * pos[i.1]'i.2 : ℚ) else 0 := fun i => by
        dsimp only [σ]
        have hlt1 : ¬ (p + 2 + i.1 < p + 1) := by omega
        have hne1 : p + 2 + i.1 ≠ p + 1 := by omega
        have hsub : p + 2 + i.1 - (p + 2) = i.1 := by omega
        simp only [hlt1, hne1, ↓reduceIte, hsub, i.2, ↓reduceDIte, show (1 : ℕ) ≠ 2 by decide,
          true_and, false_and, or_false]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      have hff : (Finset.univ.filter fun i : Fin pos.length => i ∈ F) = F := by ext i; simp
      rw [hff, ← Finset.mul_sum, ← Nat.cast_sum, hF]
    have hvout_tot : I.outgoing σ (p + 1) 1 + I.outgoing σ (p + 1) 2 = 1 + 2 * (A : ℚ) := by
      dsimp only [IDMInstance.outgoing_eq]; rw [← Finset.sum_add_distrib]
      have heq : (∑ e : Fin I.debts.length,
          ((if I.debts[e].debtor = p + 1 then σ e.1 1 else 0) +
           (if I.debts[e].debtor = p + 1 then σ e.1 2 else 0))) =
          ∑ e : Fin I.debts.length, if p + 1 ≤ e.1 then (I.debts[e].amount : ℚ) else 0 := by
        apply Finset.sum_congr rfl; intro e _
        simp only [hvout_iff e]
        by_cases h : p + 1 ≤ e.1
        · simp only [h, ↓reduceIte]
          have hp2 := hpaid2_all e; dsimp only [IDMInstance.paidBy_eq] at hp2
          rw [hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at hp2; exact hp2
        · simp only [h, ↓reduceIte, add_zero]
      rw [heq, hsum_items (fun e => (I.debts[e].amount : ℚ))]
      simp only [Fin.getElem_fin, hget_1]
      have hitems : (∑ i : Fin pos.length, ((I.debts[p + 2 + i.1]'(by omega)).amount : ℚ)) =
          2 * (A : ℚ) := by
        have : ∀ i : Fin pos.length,
            ((I.debts[p + 2 + i.1]'(by omega)).amount : ℚ) = 2 * (pos[i.1]'i.2 : ℚ) := fun i => by
          rw [hget_item i]; push_cast; ring
        simp_rw [this, ← Finset.mul_sum, ← Nat.cast_sum]
        congr 2; rw [Fin.sum_univ_def, List.map_getElem_finRange]
      rw [hitems]; norm_num
    have hvin_v : ∀ t, I.incoming σ (p + 1) t = if t = 2 then (2 * A : ℚ) else 0 := fun t => by
      dsimp only [IDMInstance.incoming_eq]
      rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin I.debts.length)]
      · have hcr : (I.debts[p]'(by omega)).creditor = p + 1 := by rw [hget_relay]
        simp only [Fin.getElem_fin, hcr, ↓reduceIte, σ, show p < p + 1 by omega]
      · intro e _ hne
        have hcr : (I.debts[e.1]'e.2).creditor ≠ p + 1 := by
          intro hc; apply hne; apply Fin.ext
          rw [← Fin.getElem_fin] at hc
          cases pad
          · have hp0 : p = 0 := rfl
            rcases (show e.1 = 0 ∨ e.1 = 1 ∨ 2 ≤ e.1 by omega) with h0 | h1 | h2
            · exact h0
            · rw [hget_eq e 1 (by omega) h1] at hc; simp [I, p] at hc
            · rw [hget_eq e (p + 2 + (e.1 - 2)) (by omega) (by omega),
                hget_item ⟨e.1 - 2, by omega⟩] at hc; dsimp only at hc; omega
          · have hp1 : p = 1 := rfl
            rcases (show e.1 = 0 ∨ e.1 = 1 ∨ e.1 = 2 ∨ 3 ≤ e.1 by omega) with h0 | h1 | h2 | h3
            · rw [hget_eq e 0 (by omega) h0] at hc; simp [I, p] at hc
            · exact h1
            · rw [hget_eq e 2 (by omega) h2] at hc; simp [I, p] at hc
            · rw [hget_eq e (p + 2 + (e.1 - 3)) (by omega) (by omega),
                hget_item ⟨e.1 - 3, by omega⟩] at hc; dsimp only at hc; omega
        simp only [Fin.getElem_fin, hcr, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcash_v1 : I.cashWithBailout (fun _ => 0) σ (p + 1) 1 = 0 := by
      dsimp only [IDMInstance.cashWithBailout_eq]
      rw [hIcc1, Finset.sum_singleton, hvin_v 1, hvout1]
      have hi : I.initAsset (p + 1) = 2 * k := by cases pad <;> rfl
      rw [hi]; push_cast; norm_num
    have hvalid : I.IsValidSchedule .AoN σ := by
      refine ⟨hmv, ?_, ?_, ?_, ?_⟩
      · -- Cash non-negativity
        intro v hv t ht; rw [hlife] at ht
        by_cases hv_v : v = p + 1
        · subst hv_v
          interval_cases t
          · rw [I.cashWithBailout_zero]; have hi : I.initAsset (p + 1) = 2 * k := by
              cases pad <;> rfl
            rw [hi]; positivity
          · linarith
          · dsimp only [IDMInstance.cashWithBailout_eq]
            rw [hIcc2, Finset.sum_pair (by decide), hvin_v 1, hvin_v 2]
            have hi : I.initAsset (p + 1) = 2 * k := by cases pad <;> rfl
            rw [hi]
            have hk1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
            push_cast; linarith
        · by_cases hv_s : v = p + 2
          · subst hv_s
            dsimp only [IDMInstance.cashWithBailout_eq]
            have hout0 : ∀ τ, I.outgoing σ (p + 2) τ = 0 := fun τ => by
              dsimp only [IDMInstance.outgoing_eq]; apply Finset.sum_eq_zero; intro e _
              have hd : (I.debts[e.1]'e.2).debtor ≠ p + 2 := by
                have hm : I.debts[e.1]'e.2 ∈ I.debts := List.getElem_mem e.2
                generalize I.debts[e.1]'e.2 = d at hm ⊢
                cases pad
                · simp only [I, p, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
                    List.mem_map] at hm ⊢
                  rcases hm with rfl | rfl | ⟨_, _, rfl⟩ <;> dsimp only <;> omega
                · simp only [I, p, ↓reduceIte, List.mem_cons, List.mem_map] at hm ⊢
                  rcases hm with rfl | rfl | rfl | ⟨_, _, rfl⟩ <;> dsimp only <;> omega
              simp only [Fin.getElem_fin, hd, ↓reduceIte]
            have hnn : 0 ≤
              ∑ τ ∈ Finset.Icc 1 t, (I.incoming σ (p + 2) τ - I.outgoing σ (p + 2) τ) :=
              Finset.sum_nonneg fun τ hτ => by
                rw [hout0 τ, sub_zero]
                exact Finset.sum_nonneg fun e _ => by
                  split_ifs
                  · exact hmv.nonneg e (Finset.mem_Icc.mp hτ).1
                      (by rw [hlife]; exact (Finset.mem_Icc.mp hτ).2.trans ht)
                  · exact le_rfl
            have ha := Nat.cast_nonneg (α := ℚ) (I.initAsset (p + 2))
            linarith
          · -- Relay node `v < p + 1`: either `v = 0` or (`pad = true` and `v = 1`)
            have hv_lt : v < p + 1 := by omega
            have hout_r : ∀ τ, I.outgoing σ v τ = if τ = 2 then (2 * A : ℚ) else 0 := fun τ => by
              dsimp only [IDMInstance.outgoing_eq]
              rw [Finset.sum_eq_single (⟨v, by omega⟩ : Fin I.debts.length)]
              · have hd : (I.debts[v]'(by omega)).debtor = v := by
                  cases pad
                  · have hp0 : p = 0 := rfl; have : v = 0 := by omega
                    subst this; rfl
                  · have hp1 : p = 1 := rfl
                    rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> rfl
                simp only [Fin.getElem_fin, hd, ↓reduceIte, σ, hv_lt]
              · intro e _ hne
                have hd : (I.debts[e.1]'e.2).debtor ≠ v := by
                  intro h; apply hne; apply Fin.ext
                  rw [← Fin.getElem_fin] at h
                  cases pad
                  · have hp0 : p = 0 := rfl; have hv0 : v = 0 := by omega
                    subst hv0
                    rcases (show e.1 = 0 ∨ e.1 = 1 ∨ 2 ≤ e.1 by omega) with h0 | h1 | h2
                    · exact h0
                    · rw [hget_eq e 1 (by omega) h1] at h; simp [I] at h
                    · rw [hget_eq e (p + 2 + (e.1 - 2)) (by omega) (by omega),
                        hget_item ⟨e.1 - 2, by omega⟩] at h; dsimp only at h; omega
                  · have hp1 : p = 1 := rfl
                    rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;>
                      rcases (show e.1 = 0 ∨ e.1 = 1 ∨ e.1 = 2 ∨
                        3 ≤ e.1 by omega) with h0 | h1 | h2 | h3
                    · exact h0
                    · rw [hget_eq e 1 (by omega) h1] at h; simp [I] at h
                    · rw [hget_eq e 2 (by omega) h2] at h; simp [I] at h
                    · rw [hget_eq e (p + 2 + (e.1 - 3)) (by omega) (by omega),
                        hget_item ⟨e.1 - 3, by omega⟩] at h; dsimp only at h; omega
                    · rw [hget_eq e 0 (by omega) h0] at h; simp [I] at h
                    · exact h1
                    · rw [hget_eq e 2 (by omega) h2] at h; simp [I] at h
                    · rw [hget_eq e (p + 2 + (e.1 - 3)) (by omega) (by omega),
                        hget_item ⟨e.1 - 3, by omega⟩] at h; dsimp only at h; omega
                simp only [Fin.getElem_fin, hd, ↓reduceIte]
              · intro h; exact absurd (Finset.mem_univ _) h
            rcases (show v = 0 ∨ (pad = true ∧ v = 1) by
                cases pad <;> simp only [p, Bool.false_eq_true, ↓reduceIte, true_and] at hv_lt ⊢ <;>
                  omega)
              with rfl | ⟨rfl, rfl⟩
            · have hi0 : I.initAsset 0 = 2 * A := by cases pad <;> rfl
              have hin0 : ∀ τ, 0 ≤ I.incoming σ 0 τ := fun τ => by
                dsimp only [IDMInstance.incoming_eq]
                apply Finset.sum_nonneg; intro e _
                split_ifs
                · by_cases hτ : 1 ≤ τ ∧ τ ≤ 2
                  · exact hmv.nonneg e hτ.1 (by rw [hlife]; exact hτ.2)
                  · simp [σ]; split_ifs <;> norm_num
                · exact le_rfl
              interval_cases t
              · rw [I.cashWithBailout_zero, hi0]; positivity
              · dsimp only [IDMInstance.cashWithBailout_eq]
                rw [hIcc1, Finset.sum_singleton, hi0, hout_r 1]; have := hin0 1; norm_num; linarith
              · dsimp only [IDMInstance.cashWithBailout_eq]
                rw [hIcc2, Finset.sum_pair (by decide), hi0, hout_r 1, hout_r 2]
                have := hin0 1; have := hin0 2; push_cast; linarith
            · have hin1 : ∀ τ, I.incoming σ 1 τ = if τ = 2 then (2 * A : ℚ) else 0 := fun τ => by
                dsimp only [IDMInstance.incoming_eq]
                rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin I.debts.length)]
                · simp [I, σ, p]
                · intro e _ hne
                  have hp1 : p = 1 := rfl
                  have hcr : (I.debts[e.1]'e.2).creditor ≠ 1 := by
                    rw [← Fin.getElem_fin]
                    rcases (show e.1 = 1 ∨ e.1 = 2 ∨ 3 ≤ e.1 by
                      have : e.1 ≠ 0 := fun h => hne (Fin.ext h); omega) with h1 | h2 | h3
                    · rw [hget_eq e 1 (by omega) h1]; simp [I]
                    · rw [hget_eq e 2 (by omega) h2]; simp [I]
                    · rw [hget_eq e (p + 2 + (e.1 - 3)) (by omega) (by omega),
                        hget_item ⟨e.1 - 3, by omega⟩]; dsimp only; omega
                  simp only [Fin.getElem_fin, hcr, ↓reduceIte]
                · intro h; exact absurd (Finset.mem_univ _) h
              interval_cases t
              · rw [I.cashWithBailout_zero]; simp [I, IDMInstance.initAsset_eq]
              · dsimp only [IDMInstance.cashWithBailout_eq]
                rw [hIcc1, Finset.sum_singleton, hin1 1, hout_r 1]; simp [I,
                  IDMInstance.initAsset_eq]
              · dsimp only [IDMInstance.cashWithBailout_eq]
                rw [hIcc2, Finset.sum_pair (by decide), hin1 1, hin1 2, hout_r 1, hout_r 2]
                simp [I, IDMInstance.initAsset_eq]
      · -- `totalPaid ≤ amount`
        intro e; dsimp only [IDMInstance.totalPaid_eq]; rw [hlife, hpaid2_all e]
      · -- No payment before `start`
        intro e t ht1 hlt
        by_cases h1 : e.1 < p + 1
        · have hst : I.debts[e].start = 2 := by
            cases pad
            · have hp0 : p = 0 := rfl; have h0 : e.1 = 0 := by omega
              rw [hget_eq e 0 (by omega) h0]; rfl
            · have hp1 : p = 1 := rfl
              rcases (show e.1 = 0 ∨ e.1 = 1 by omega) with h0 | h1'
              · rw [hget_eq e 0 (by omega) h0]; rfl
              · rw [hget_eq e 1 (by omega) h1']; rfl
          have ht1' : t = 1 := by omega
          subst ht1'; dsimp only [σ]; simp only [h1, ↓reduceIte, show (1 : ℕ) ≠ 2 by decide]
        · have hst : I.debts[e].start = 1 := by
            by_cases h2 : e.1 = p + 1
            · rw [hget_eq e (p + 1) (by omega) h2, hget_1]
            · rw [hget_eq e (p + 2 + (e.1 - (p + 2))) (by omega) (by omega),
                hget_item ⟨e.1 - (p + 2), by omega⟩]
          omega
      · -- Non-withholding: at `t = 2` NO debt is overdue; at `t = 1` only `e = p + 1` is overdue
        -- and `cash(p + 1, 1) = 0 < 1`!
        intro v _ t ⟨ht1, htT, e, hdeb, ⟨hdl, _, hlt⟩, hcash⟩
        rw [hlife] at htT
        interval_cases t
        · -- `t = 1`: only debt with `deadline ≤ 1` is `e = p + 1`!
          have he1 : e.1 = p + 1 := by
            by_contra hne
            by_cases h1 : e.1 < p + 1
            · cases pad
              · have hp0 : p = 0 := rfl; have h0 : e.1 = 0 := by omega
                rw [hget_eq e 0 (by omega) h0] at hdl; simp [I] at hdl
              · have hp1 : p = 1 := rfl
                rcases (show e.1 = 0 ∨ e.1 = 1 by omega) with h0 | h1'
                · rw [hget_eq e 0 (by omega) h0] at hdl; simp [I] at hdl
                · rw [hget_eq e 1 (by omega) h1'] at hdl; simp [I] at hdl
            · rw [hget_eq e (p + 2 + (e.1 - (p + 2))) (by omega) (by omega),
                hget_item ⟨e.1 - (p + 2), by omega⟩] at hdl; dsimp only at hdl; omega
          have hde : I.debts[e] = ⟨p + 1, p + 2, 1, 1, 1⟩ := by
            rw [hget_eq e (p + 1) (by omega) he1, hget_1]
          rw [hde] at hdeb hcash; dsimp only at hdeb hcash; subst hdeb
          rw [hcash_v1] at hcash; norm_num at hcash
        · -- `t = 2`: `paidBy σ e 2 = amount`, contradicting `hlt`!
          rw [hpaid2_all e] at hlt; linarith
    refine ⟨hwf, σ, hvalid, ?_⟩
    rw [IDMInstance.bankruptcyCount_eq_card]
    have hmem : p + 1 ∈ (Finset.range I.numNodes).filter (fun v => I.IsBankrupt σ v) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, 1, ⟨p + 1, by omega⟩, ?_, ?_, by rw [hlife]; decide, ?_⟩
      · change (I.debts[p + 1]'(by omega)).debtor = p + 1; rw [hget_1]
      · change (I.debts[p + 1]'(by omega)).deadline ≤ 1; rw [hget_1]
      · dsimp only [IDMInstance.paidBy_eq]; rw [hIcc1, Finset.sum_singleton]
        change σ (p + 1) 1 < ((I.debts[p + 1]'(by omega)).amount : ℚ)
        rw [hget_1]; simp [σ]
    exact Finset.one_le_card.mpr ⟨p + 1, hmem⟩

private def thm8CoreInst (pad : Bool) (pos : List ℕ) (k : ℕ) : IDMInstance :=
  let A := pos.sum
  if pad then
    ⟨4, ⟨0, 1, 2 * A, 2, 2⟩ :: ⟨1, 2, 2 * A, 2, 2⟩ :: ⟨2, 3, 1, 1, 1⟩ ::
      pos.map fun a => ⟨2, 3, 2 * a, 1, 2⟩, [2 * A, 0, 2 * k, 0]⟩
  else
    ⟨3, ⟨0, 1, 2 * A, 2, 2⟩ :: ⟨1, 2, 1, 1, 1⟩ :: pos.map fun a => ⟨1, 2, 2 * a, 1, 2⟩,
      [2 * A, 2 * k, 0]⟩

private lemma thm8_core_mem_iff (pad : Bool) (pos : List ℕ) (k : ℕ)
    (hpos : ∀ a ∈ pos, 1 ≤ a) (hk : 1 ≤ k) (hA : 1 ≤ pos.sum) :
    (thm8CoreInst pad pos k, 1) ∈ BankruptcyMaximization .AoN ↔
      (⟨pos, k⟩ : SubsetSumInstance) ∈ SubsetSum :=
  ⟨thm8_core_mp pad pos k hpos hk hA, thm8_core_mpr pad pos k hpos hk hA⟩

private lemma thm8_base_no_not_mem (pad : Bool) :
    let I : IDMInstance :=
      if pad then ⟨4, [⟨0, 1, 2, 2, 2⟩, ⟨1, 2, 2, 2, 2⟩, ⟨2, 3, 1, 1, 1⟩], [2, 0, 1, 0]⟩
      else ⟨3, [⟨0, 1, 2, 2, 2⟩, ⟨1, 2, 1, 1, 1⟩], [2, 1, 0]⟩
    (I, 1) ∉ BankruptcyMaximization .AoN := by
  intro I ⟨_, σ, hval, hcnt⟩
  dsimp only at hval hcnt
  have hlife : I.lifetime = 2 := by cases pad <;> decide
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  -- Every debt on `I` must be paid on time: `1@1` has `initAsset = 1` and no other debt at `t=1`!
  have hno_bank : ∀ v < I.numNodes, ¬ I.IsBankrupt σ v := by
    cases pad
    · intro v hv ⟨t, e, hdeb, hdl, htT, hlt⟩
      rw [hlife] at htT
      fin_cases e
      · simp only [I, Bool.false_eq_true, ↓reduceIte, Fin.getElem_fin,
          List.getElem_cons_zero] at hdeb hdl
        subst hdeb
        have ht2 : t = 2 := by omega
        subst ht2
        have hσ01 : σ 0 1 = 0 := hval.2.2.2.1 ⟨0, by decide⟩ 1 le_rfl (by decide)
        have haon : σ 0 2 = 0 ∨ σ 0 2 = 2 := by
          have := hval.1 ⟨0, by decide⟩ 2 (by decide) (by rw [hlife])
          simpa [I] using this
        dsimp only [IDMInstance.paidBy_eq] at hlt
        rw [hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hσ01] at hlt
        simp only [I, Bool.false_eq_true, ↓reduceIte] at hlt
        rcases haon with h0 | h2
        · apply hval.2.2.2.2 0 (by decide) 2
          refine ⟨by decide, by rw [hlife], ⟨0, by decide⟩, rfl, ⟨by decide, by rw [hlife], by
            dsimp only [IDMInstance.paidBy_eq]
            rw [hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hσ01, h0]
            norm_num [I]⟩, ?_⟩
          simp only [IDMInstance.cashWithBailout_eq, IDMInstance.incoming_eq,
            IDMInstance.outgoing_eq,
            IDMInstance.initAsset_eq, Fin.sum_univ_def, hIcc2,
            Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
          simp [I, List.finRange_succ, Fin.getElem_fin, hσ01, h0]
        · norm_num at h2 hlt; linarith
      · simp only [I, Bool.false_eq_true, ↓reduceIte, Fin.getElem_fin,
          List.getElem_cons_succ, List.getElem_cons_zero] at hdeb hdl
        subst hdeb
        have h11 : σ 1 1 = 1 := by
          have haon : σ 1 1 = 0 ∨ σ 1 1 = 1 := by
            have := hval.1 ⟨1, by decide⟩ 1 le_rfl (by rw [hlife]; decide)
            simpa [I] using this
          rcases haon with h0 | h1
          · exfalso; apply hval.2.2.2.2 1 (by decide) 1
            refine ⟨le_rfl, by rw [hlife]; decide, ⟨1, by decide⟩, rfl,
              ⟨by decide, by rw [hlife]; decide, by
                dsimp only [IDMInstance.paidBy_eq]; rw [hIcc1, Finset.sum_singleton, h0];
                  norm_num [I]⟩,
              ?_⟩
            have hσ01 : σ 0 1 = 0 := hval.2.2.2.1 ⟨0, by decide⟩ 1 le_rfl (by decide)
            simp only [IDMInstance.cashWithBailout_eq, IDMInstance.incoming_eq,
              IDMInstance.outgoing_eq,
              IDMInstance.initAsset_eq, Fin.sum_univ_def, hIcc1, Finset.sum_singleton]
            simp [I, List.finRange_succ, Fin.getElem_fin, hσ01, h0]
          · exact h1
        have h12_nn := hval.1.nonneg ⟨1, by decide⟩ (t := 2) (by decide) (by rw [hlife])
        dsimp only at h12_nn
        dsimp only [IDMInstance.paidBy_eq] at hlt
        have ht1 : 1 ≤ t := hdl
        interval_cases t
        · rw [hIcc1, Finset.sum_singleton, h11] at hlt; norm_num [I] at hlt
        · rw [hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), h11] at hlt
          norm_num [I] at hlt; linarith
    · -- `pad = true`
      have hσ01 : σ 0 1 = 0 := hval.2.2.2.1 ⟨0, by decide⟩ 1 le_rfl (by decide)
      have hσ11 : σ 1 1 = 0 := hval.2.2.2.1 ⟨1, by decide⟩ 1 le_rfl (by decide)
      have h02 : σ 0 2 = 2 := by
        have haon : σ 0 2 = 0 ∨ σ 0 2 = 2 := by
          have := hval.1 ⟨0, by decide⟩ 2 (by decide) (by rw [hlife])
          simpa [I] using this
        rcases haon with h0 | h2
        · exfalso; apply hval.2.2.2.2 0 (by decide) 2
          refine ⟨by decide, by rw [hlife], ⟨0, by decide⟩, rfl, ⟨by decide, by rw [hlife], by
            dsimp only [IDMInstance.paidBy_eq]
            rw [hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hσ01, h0]
            norm_num [I]⟩, ?_⟩
          simp only [IDMInstance.cashWithBailout_eq, IDMInstance.incoming_eq,
            IDMInstance.outgoing_eq,
            IDMInstance.initAsset_eq, Fin.sum_univ_def, hIcc2,
            Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
          simp [I, List.finRange_succ, Fin.getElem_fin, hσ01, h0]
        · exact h2
      have h12 : σ 1 2 = 2 := by
        have haon : σ 1 2 = 0 ∨ σ 1 2 = 2 := by
          have := hval.1 ⟨1, by decide⟩ 2 (by decide) (by rw [hlife])
          simpa [I] using this
        rcases haon with h0 | h2
        · exfalso; apply hval.2.2.2.2 1 (by decide) 2
          refine ⟨by decide, by rw [hlife], ⟨1, by decide⟩, rfl, ⟨by decide, by rw [hlife], by
            dsimp only [IDMInstance.paidBy_eq]
            rw [hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hσ11, h0]
            norm_num [I]⟩, ?_⟩
          simp only [IDMInstance.cashWithBailout_eq, IDMInstance.incoming_eq,
            IDMInstance.outgoing_eq,
            IDMInstance.initAsset_eq, Fin.sum_univ_def, hIcc2,
            Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
          simp [I, List.finRange_succ, Fin.getElem_fin, hσ01, hσ11, h02, h0]
        · exact h2
      have h21 : σ 2 1 = 1 := by
        have haon : σ 2 1 = 0 ∨ σ 2 1 = 1 := by
          have := hval.1 ⟨2, by decide⟩ 1 le_rfl (by rw [hlife]; decide)
          simpa [I] using this
        rcases haon with h0 | h1
        · exfalso; apply hval.2.2.2.2 2 (by decide) 1
          refine ⟨le_rfl, by rw [hlife]; decide, ⟨2, by decide⟩, rfl,
            ⟨by decide, by rw [hlife]; decide, by
              dsimp only [IDMInstance.paidBy_eq]; rw [hIcc1, Finset.sum_singleton, h0];
                norm_num [I]⟩, ?_⟩
          simp only [IDMInstance.cashWithBailout_eq, IDMInstance.incoming_eq,
            IDMInstance.outgoing_eq,
            IDMInstance.initAsset_eq, Fin.sum_univ_def, hIcc1, Finset.sum_singleton]
          simp [I, List.finRange_succ, Fin.getElem_fin, hσ11, h0]
        · exact h1
      intro v _ ⟨t, e, _, hdl, htT, hlt⟩
      rw [hlife] at htT
      fin_cases e
      · simp only [I, ↓reduceIte, Fin.getElem_fin, List.getElem_cons_zero] at hdl
        have ht2 : t = 2 := by omega
        subst ht2; dsimp only [IDMInstance.paidBy_eq] at hlt
        rw [hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hσ01, h02] at hlt; norm_num [I] at hlt
      · simp only [I, ↓reduceIte, Fin.getElem_fin, List.getElem_cons_succ,
          List.getElem_cons_zero] at hdl
        have ht2 : t = 2 := by omega
        subst ht2; dsimp only [IDMInstance.paidBy_eq] at hlt
        rw [hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hσ11, h12] at hlt; norm_num [I] at hlt
      · simp only [I, ↓reduceIte, Fin.getElem_fin, List.getElem_cons_succ,
          List.getElem_cons_zero] at hdl
        have h22_nn := hval.1.nonneg ⟨2, by decide⟩ (t := 2) (by decide) (by rw [hlife])
        dsimp only at h22_nn
        dsimp only [IDMInstance.paidBy_eq] at hlt
        have ht1 : 1 ≤ t := hdl
        interval_cases t
        · rw [hIcc1, Finset.sum_singleton, h21] at hlt; norm_num [I] at hlt
        · rw [hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), h21] at hlt
          norm_num [I] at hlt; linarith
  classical
  rw [IDMInstance.bankruptcyCount_eq_card] at hcnt
  have h0 : ((Finset.range I.numNodes).filter fun v => I.IsBankrupt σ v).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv; exact hno_bank v (Finset.mem_range.mp hv)
  omega

private lemma thm8RedPath2_mem_iff (x : SubsetSumInstance) :
    thm8RedPath2 x ∈ BankruptcyMaximization .AoN ∧ PathBankMaxRestriction 2 (thm8RedPath2 x).1 ↔
      x ∈ SubsetSum := by
  have hrest : PathBankMaxRestriction 2 (thm8RedPath2 x).1 := by
    dsimp only [thm8RedPath2, PathBankMaxRestriction, IDMInstance.IsDirectedPath_eq]
    split_ifs with h0 hA
    · exact ⟨by decide, rfl, by decide, by decide⟩
    · exact ⟨by decide, rfl, by decide, by decide⟩
    · refine ⟨lifetime_eq_two_iff.mpr ⟨⟨_, List.mem_cons_self, rfl⟩, fun d hd => ?_⟩, rfl,
        fun d hd => ?_, fun i hi => ?_⟩
      · simp only [List.mem_cons, List.mem_map] at hd
        rcases hd with rfl | rfl | ⟨_, _, rfl⟩ <;> dsimp only <;> omega
      · simp only [List.mem_cons, List.mem_map] at hd
        rcases hd with rfl | rfl | ⟨_, _, rfl⟩ <;> rfl
      · interval_cases i
        · exact ⟨_, List.mem_cons_self, rfl, rfl⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl⟩
  simp only [hrest, and_true]
  unfold thm8RedPath2
  dsimp only
  split_ifs with h0 hA
  · have hyes : (⟨3, [⟨0, 1, 2, 2, 2⟩, ⟨1, 2, 1, 1, 1⟩, ⟨1, 2, 2, 1, 2⟩], [2, 2, 0]⟩, 1) ∈
        BankruptcyMaximization .AoN :=
      (thm8_core_mem_iff false [1] 1 (by simp) le_rfl (by decide)).mpr
        (mem_SubsetSum_iff_sublist.mpr ⟨[1], List.Sublist.refl _, by simp⟩)
    simp only [hyes, true_iff]
    rw [mem_SubsetSum_iff_sublist]; exact ⟨[], List.nil_sublist _, by simp [h0]⟩
  · have hno := thm8_base_no_not_mem false
    dsimp only at hno; simp only [Bool.false_eq_true, ↓reduceIte] at hno
    simp only [hno, false_iff]
    rw [subsetSum_filter_pos_iff, mem_SubsetSum_iff_sublist]
    rintro ⟨s, hs, hsum⟩
    have hle := hs.sum_le_sum (fun _ _ => Nat.zero_le _); dsimp only at hsum hle hA; omega
  · rw [subsetSum_filter_pos_iff]
    exact thm8_core_mem_iff false _ x.target
      (fun a ha => by have := of_decide_eq_true (List.mem_filter.mp ha).2; omega)
      (by omega) (by omega)

private lemma thm8RedPath3_mem_iff (x : SubsetSumInstance) :
    thm8RedPath3 x ∈ BankruptcyMaximization .AoN ∧ PathBankMaxRestriction 3 (thm8RedPath3 x).1 ↔
      x ∈ SubsetSum := by
  have hrest : PathBankMaxRestriction 3 (thm8RedPath3 x).1 := by
    dsimp only [thm8RedPath3, PathBankMaxRestriction, IDMInstance.IsDirectedPath_eq]
    split_ifs with h0 hA
    · exact ⟨by decide, rfl, by decide, by decide⟩
    · exact ⟨by decide, rfl, by decide, by decide⟩
    · refine ⟨lifetime_eq_two_iff.mpr ⟨⟨_, List.mem_cons_self, rfl⟩, fun d hd => ?_⟩, rfl,
        fun d hd => ?_, fun i hi => ?_⟩
      · simp only [List.mem_cons, List.mem_map] at hd
        rcases hd with rfl | rfl | rfl | ⟨_, _, rfl⟩ <;> dsimp only <;> omega
      · simp only [List.mem_cons, List.mem_map] at hd
        rcases hd with rfl | rfl | rfl | ⟨_, _, rfl⟩ <;> rfl
      · interval_cases i
        · exact ⟨_, List.mem_cons_self, rfl, rfl⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, rfl⟩
  simp only [hrest, and_true]
  unfold thm8RedPath3
  dsimp only
  split_ifs with h0 hA
  · have hyes : (⟨4, [⟨0, 1, 2, 2, 2⟩, ⟨1, 2, 2, 2, 2⟩, ⟨2, 3, 1, 1, 1⟩, ⟨2, 3, 2, 1, 2⟩],
        [2, 0, 2, 0]⟩, 1) ∈ BankruptcyMaximization .AoN :=
      (thm8_core_mem_iff true [1] 1 (by simp) le_rfl (by decide)).mpr
        (mem_SubsetSum_iff_sublist.mpr ⟨[1], List.Sublist.refl _, by simp⟩)
    simp only [hyes, true_iff]
    rw [mem_SubsetSum_iff_sublist]; exact ⟨[], List.nil_sublist _, by simp [h0]⟩
  · have hno := thm8_base_no_not_mem true
    dsimp only at hno; simp only [↓reduceIte] at hno
    simp only [hno, false_iff]
    rw [subsetSum_filter_pos_iff, mem_SubsetSum_iff_sublist]
    rintro ⟨s, hs, hsum⟩
    have hle := hs.sum_le_sum (fun _ _ => Nat.zero_le _); dsimp only at hsum hle hA; omega
  · rw [subsetSum_filter_pos_iff]
    exact thm8_core_mem_iff true _ x.target
      (fun a ha => by have := of_decide_eq_true (List.mem_filter.mp ha).2; omega)
      (by omega) (by omega)

private lemma poly_cons {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} {g : α → List β}
    (hf : ComputableInPolyTime f encA encB)
    (hg : ComputableInPolyTime g encA (encList encB)) :
    ComputableInPolyTime (fun x => f x :: g x) encA (encList encB) := by
  have h := (ComputableInPolyTime.cons encB).comp (hf.prod hg)
  dsimp only [Function.comp_def] at h
  exact h

private lemma computableInPolyTime_thm8Red (pad : Bool) :
    ComputableInPolyTime (if pad then thm8RedPath3 else thm8RedPath2) encSubsetSum encIDMBound := by
  have hnums : ComputableInPolyTime (fun x : SubsetSumInstance => x.numbers)
      encSubsetSum (encList encNat) := encSubsetSum_numbers_polyTime (by fun_prop)
  have htar : ComputableInPolyTime (fun x : SubsetSumInstance => x.target)
      encSubsetSum encNat := encSubsetSum_target_polyTime (by fun_prop)
  have hpos : ComputableInPolyTime
      (fun x : SubsetSumInstance => x.numbers.filter fun a => decide (a ≠ 0))
      encSubsetSum (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hnums ?_
    exact (show ComputableInPolyTime (fun a : ℕ => decide (a ≠ 0)) encNat encBool by fun_prop).comp
      (snd _ _)
  have hsum : ComputableInPolyTime
      (fun x : SubsetSumInstance => (x.numbers.filter fun a => decide (a ≠ 0)).sum)
      encSubsetSum encNat :=
    (show ComputableInPolyTime List.sum (encList encNat) encNat by fun_prop).comp hpos
  have h2A : ComputableInPolyTime
      (fun x : SubsetSumInstance => 2 * (x.numbers.filter fun a => decide (a ≠ 0)).sum)
      encSubsetSum encNat :=
    (show ComputableInPolyTime (fun n : ℕ => 2 * n) encNat encNat by fun_prop).comp hsum
  have h2k : ComputableInPolyTime (fun x : SubsetSumInstance => 2 * x.target)
      encSubsetSum encNat :=
    (show ComputableInPolyTime (fun n : ℕ => 2 * n) encNat encNat by fun_prop).comp htar
  have ht0 : ComputableInPolyTime (fun x : SubsetSumInstance => decide (x.target = 0))
      encSubsetSum encBool :=
    (show ComputableInPolyTime (fun n : ℕ => decide (n = 0)) encNat encBool by fun_prop).comp htar
  have hA0 : ComputableInPolyTime
      (fun x : SubsetSumInstance => decide ((x.numbers.filter fun a => decide (a ≠ 0)).sum = 0))
      encSubsetSum encBool :=
    (show ComputableInPolyTime (fun n : ℕ => decide (n = 0)) encNat encBool by fun_prop).comp hsum
  cases pad
  · simp only [Bool.false_eq_true, ↓reduceIte]; unfold thm8RedPath2
    have hitems : ComputableInPolyTime
        (fun x : SubsetSumInstance =>
          (x.numbers.filter fun a => decide (a ≠ 0)).map fun a => (⟨1, 2, 2 * a, 1, 2⟩ : Debt))
        encSubsetSum (encList encDebt) := by
      refine ComputableInPolyTime.mapWithInput hpos ?_
      have h2a := (show ComputableInPolyTime (fun n : ℕ => 2 * n) encNat encNat by fun_prop).comp
        (snd encSubsetSum encNat)
      exact encDebt_mk_polyTime (const 1) (const 2) h2a (const 1) (const 2)
    have hd0 := encDebt_mk_polyTime (const 0) (const 1) h2A (const 2) (const 2)
    have hdebts := poly_cons hd0 (poly_cons (const (⟨1, 2, 1, 1, 1⟩ : Debt)) hitems)
    have hassets := poly_cons h2A (poly_cons h2k (poly_cons (const 0) (const [])))
    have hmain := (encIDM_mk_polyTime (const 3) hdebts hassets).prod (const (encOut := encNat) 1)
    have hres := ComputableInPolyTime.ite ht0
      (const (encOut := encIDMBound)
        (⟨3, [⟨0, 1, 2, 2, 2⟩, ⟨1, 2, 1, 1, 1⟩, ⟨1, 2, 2, 1, 2⟩], [2, 2, 0]⟩, 1))
      (ComputableInPolyTime.ite hA0
        (const (encOut := encIDMBound)
          (⟨3, [⟨0, 1, 2, 2, 2⟩, ⟨1, 2, 1, 1, 1⟩], [2, 1, 0]⟩, 1)) hmain)
    exact hres.of_enc_eq fun x => congrArg encIDMBound (by simp)
  · simp only [↓reduceIte]; unfold thm8RedPath3
    have hitems : ComputableInPolyTime
        (fun x : SubsetSumInstance =>
          (x.numbers.filter fun a => decide (a ≠ 0)).map fun a => (⟨2, 3, 2 * a, 1, 2⟩ : Debt))
        encSubsetSum (encList encDebt) := by
      refine ComputableInPolyTime.mapWithInput hpos ?_
      have h2a := (show ComputableInPolyTime (fun n : ℕ => 2 * n) encNat encNat by fun_prop).comp
        (snd encSubsetSum encNat)
      exact encDebt_mk_polyTime (const 2) (const 3) h2a (const 1) (const 2)
    have hd0 := encDebt_mk_polyTime (const 0) (const 1) h2A (const 2) (const 2)
    have hd1 := encDebt_mk_polyTime (const 1) (const 2) h2A (const 2) (const 2)
    have hdebts := poly_cons hd0 (poly_cons hd1 (poly_cons (const (⟨2, 3, 1, 1, 1⟩ : Debt)) hitems))
    have hassets := poly_cons h2A (poly_cons (const 0)
      (poly_cons h2k (poly_cons (const 0) (const []))))
    have hmain := (encIDM_mk_polyTime (const 4) hdebts hassets).prod (const (encOut := encNat) 1)
    have hres := ComputableInPolyTime.ite ht0
      (const (encOut := encIDMBound)
        (⟨4, [⟨0, 1, 2, 2, 2⟩, ⟨1, 2, 2, 2, 2⟩, ⟨2, 3, 1, 1, 1⟩, ⟨2, 3, 2, 1, 2⟩],
          [2, 0, 2, 0]⟩, 1))
      (ComputableInPolyTime.ite hA0
        (const (encOut := encIDMBound)
          (⟨4, [⟨0, 1, 2, 2, 2⟩, ⟨1, 2, 2, 2, 2⟩, ⟨2, 3, 1, 1, 1⟩], [2, 0, 1, 0]⟩, 1)) hmain)
    exact hres.of_enc_eq fun x => congrArg encIDMBound (by simp)

private lemma pathBankMax_mem_NP (L : ℕ) :
    BankruptcyMaximization .AoN ∩ {p | PathBankMaxRestriction L p.1} ∈ NP encIDMBound := by
  obtain ⟨p, V, hV, hmem⟩ := bankruptcyMaximization_mem_NP .AoN
  have hc : ComputableInPolyTime (fun x : IDMInstance × ℕ => pathBankMaxRestrictionBool L x.1)
      encIDMBound encBool :=
    (computableInPolyTime_pathBankMaxRestrictionBool L).comp (fst encIDM encNat)
  have hV' : ComputableInPolyTime
      (fun x : (IDMInstance × ℕ) × List Bool => pathBankMaxRestrictionBool L x.1.1 && V x)
      (encPair encIDMBound encBits) encBool :=
    ((hc.comp (fst encIDMBound encBits)).prod hV).trans
      (show ComputableInPolyTime (fun s : Bool × Bool => s.1 && s.2)
        (encPair encBool encBool) encBool by fun_prop)
  refine ⟨p, _, hV', ?_⟩
  intro ⟨I, k⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Bool.and_eq_true, hmem (I, k)]
  constructor
  · rintro ⟨⟨w, hwl, hVw⟩, hrest⟩
    have hI : I.IsWellFormed := ((hmem (I, k)).mpr ⟨w, hwl, hVw⟩).1
    exact ⟨w, hwl, (pathBankMaxRestrictionBool_eq_true_iff hI).mpr hrest, hVw⟩
  · rintro ⟨w, hwl, hbool, hVw⟩
    have hbm : (I, k) ∈ BankruptcyMaximization .AoN := (hmem (I, k)).mpr ⟨w, hwl, hVw⟩
    exact ⟨⟨w, hwl, hVw⟩, (pathBankMaxRestrictionBool_eq_true_iff hbm.1).mp hbool⟩

/-- **Theorem 8 (Figure 16, length-2 path, `tcs_idm.tex:1796, 1814-1830`)**:
`BankruptcyMaximization .AoN` is weakly NP-complete even when restricted to `T = 2` on a directed
path of length 2. -/
theorem thm8_bankruptcyMaximization_path2_npComplete :
    NPComplete encIDMBound
      (BankruptcyMaximization .AoN ∩ {p | PathBankMaxRestriction 2 p.1}) := by
  refine ⟨pathBankMax_mem_NP 2, SubsetSum_npHard.trans ⟨thm8RedPath2, ?_, ?_⟩⟩
  · simpa using computableInPolyTime_thm8Red false
  · intro x; exact (thm8RedPath2_mem_iff x).symm

/-- **Theorem 8 (`thm:AoN3pathBankMax`, `tcs_idm.tex:1798-1800`)**:
`BankruptcyMaximization .AoN` is weakly NP-complete even when restricted to `T = 2` on a directed
path of length 3. -/
theorem thm8_bankruptcyMaximization_path3_npComplete :
    NPComplete encIDMBound
      (BankruptcyMaximization .AoN ∩ {p | PathBankMaxRestriction 3 p.1}) := by
  refine ⟨pathBankMax_mem_NP 3, SubsetSum_npHard.trans ⟨thm8RedPath3, ?_, ?_⟩⟩
  · simpa using computableInPolyTime_thm8Red true
  · intro x; exact (thm8RedPath3_mem_iff x).symm

/-- Non-vacuity yes-witness for Theorem 8 (length-2 path). -/
theorem thm8_path2_nonvacuous_yes :
    thm8RedPath2 ⟨[1], 1⟩ ∈
      BankruptcyMaximization .AoN ∩ {p | PathBankMaxRestriction 2 p.1} :=
  (thm8RedPath2_mem_iff ⟨[1], 1⟩).mpr
    (mem_SubsetSum_iff_sublist.mpr ⟨[1], List.Sublist.refl _, by simp⟩)

/-- Non-vacuity no-witness for Theorem 8 (length-2 path). -/
theorem thm8_path2_nonvacuous_no :
    PathBankMaxRestriction 2 (thm8RedPath2 ⟨[2], 1⟩).1 ∧
      thm8RedPath2 ⟨[2], 1⟩ ∉ BankruptcyMaximization .AoN := by
  have hrest : PathBankMaxRestriction 2 (thm8RedPath2 ⟨[2], 1⟩).1 := by
    dsimp only [thm8RedPath2, PathBankMaxRestriction, IDMInstance.IsDirectedPath_eq]
    refine ⟨by decide, rfl, by decide, by decide⟩
  refine ⟨hrest, fun h => ?_⟩
  have hss := (thm8RedPath2_mem_iff ⟨[2], 1⟩).mp ⟨h, hrest⟩
  rw [mem_SubsetSum_iff_sublist] at hss
  rcases hss with ⟨s, hs, hsum⟩
  rcases List.sublist_singleton.mp hs with rfl | rfl <;> simp at hsum

/-- Non-vacuity yes-witness for Theorem 8 (length-3 path). -/
theorem thm8_path3_nonvacuous_yes :
    thm8RedPath3 ⟨[1], 1⟩ ∈
      BankruptcyMaximization .AoN ∩ {p | PathBankMaxRestriction 3 p.1} :=
  (thm8RedPath3_mem_iff ⟨[1], 1⟩).mpr
    (mem_SubsetSum_iff_sublist.mpr ⟨[1], List.Sublist.refl _, by simp⟩)

/-- Non-vacuity no-witness for Theorem 8 (length-3 path). -/
theorem thm8_path3_nonvacuous_no :
    PathBankMaxRestriction 3 (thm8RedPath3 ⟨[2], 1⟩).1 ∧
      thm8RedPath3 ⟨[2], 1⟩ ∉ BankruptcyMaximization .AoN := by
  have hrest : PathBankMaxRestriction 3 (thm8RedPath3 ⟨[2], 1⟩).1 := by
    dsimp only [thm8RedPath3, PathBankMaxRestriction, IDMInstance.IsDirectedPath_eq]
    refine ⟨by decide, rfl, by decide, by decide⟩
  refine ⟨hrest, fun h => ?_⟩
  have hss := (thm8RedPath3_mem_iff ⟨[2], 1⟩).mp ⟨h, hrest⟩
  rw [mem_SubsetSum_iff_sublist] at hss
  rcases hss with ⟨s, hs, hsum⟩
  rcases List.sublist_singleton.mp hs with rfl | rfl <;> simp at hsum

end Papers.arxiv_2403_02198
