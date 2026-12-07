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
# Theorem 2 Definitions, Restriction Recognizer, and PP/FP Reduction Builder

Defines the fixed 32-node digraph `thm2Digraph` of Figure 6 (`tcs_idm.tex:759-943`) for
**Theorem 2** (`thm:bankminconstant`, `tcs_idm.tex:743-1030`), proves NP membership for
`BankruptcyMinimization` restricted to `(thm2Digraph, k = 16)`, and defines the Figure 6 reduction
for PP and FP. (The AoN reduction on the full 47-arc `thm2Digraph` lives in
`BankruptcyMinConstAoN.lean`.)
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
    (∀ e ∈ thm2Digraph, ∃ d ∈ p.1.debts, (d.debtor, d.creditor) = e) ∧
    p.2 = 16

/-- Polynomial-time Boolean recognizer for `Thm2Restriction`. -/
@[expose] def thm2RestrictionBool (p : IDMInstance × ℕ) : Bool :=
  decide (p.1.numNodes = 32) &&
    (p.1.debts.all fun d => thm2Digraph.any fun e => decide (d.debtor = e.1 ∧ d.creditor = e.2)) &&
    (thm2Digraph.all fun e => p.1.debts.any fun d => decide (d.debtor = e.1 ∧ d.creditor = e.2)) &&
    decide (p.2 = 16)

theorem thm2RestrictionBool_eq_true_iff (p : IDMInstance × ℕ) :
    thm2RestrictionBool p = true ↔ Thm2Restriction p := by
  unfold thm2RestrictionBool Thm2Restriction
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hn, hdeb⟩, hcov⟩, hk⟩
    refine ⟨hn, fun d hd => ?_, fun e he => ?_, hk⟩
    · obtain ⟨e, he, h1, h2⟩ := hdeb d hd
      rwa [h1, h2]
    · obtain ⟨d, hd, h1, h2⟩ := hcov e he
      exact ⟨d, hd, Prod.ext h1 h2⟩
  · rintro ⟨hn, hdeb, hcov, hk⟩
    refine ⟨⟨⟨hn, fun d hd => ⟨(d.debtor, d.creditor), hdeb d hd, rfl, rfl⟩⟩, fun e he => ?_⟩, hk⟩
    obtain ⟨d, hd, hde⟩ := hcov e he
    exact ⟨d, hd, congrArg Prod.fst hde, congrArg Prod.snd hde⟩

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
  have h2b : ComputableInPolyTime
      (fun p : IDMInstance × ℕ =>
        thm2Digraph.all fun e => p.1.debts.any fun d => decide (d.debtor = e.1 ∧ d.creditor = e.2))
      encIDMBound encBool := by
    have hconst : ComputableInPolyTime (fun _ : IDMInstance × ℕ => thm2Digraph)
        encIDMBound (encList (encPair encNat encNat)) := const thm2Digraph
    refine ComputableInPolyTime.allWithInput hconst ?_
    refine ComputableInPolyTime.anyWithInput
      ((encIDM_debts_polyTime hI).comp (fst encIDMBound (encPair encNat encNat))) ?_
    let encQ := encPair (encPair encIDMBound (encPair encNat encNat)) encDebt
    have hd : ComputableInPolyTime
        (fun q : ((IDMInstance × ℕ) × (ℕ × ℕ)) × Debt => q.2) encQ encDebt := snd _ _
    have he1 : ComputableInPolyTime
        (fun q : ((IDMInstance × ℕ) × (ℕ × ℕ)) × Debt => q.1.2.1) encQ encNat :=
      (fst encNat encNat).comp ((snd encIDMBound (encPair encNat encNat)).comp (fst _ _))
    have he2 : ComputableInPolyTime
        (fun q : ((IDMInstance × ℕ) × (ℕ × ℕ)) × Debt => q.1.2.2) encQ encNat :=
      (snd encNat encNat).comp ((snd encIDMBound (encPair encNat encNat)).comp (fst _ _))
    have hc1 : ComputableInPolyTime
        (fun q : ((IDMInstance × ℕ) × (ℕ × ℕ)) × Debt => decide (q.2.debtor = q.1.2.1))
        encQ encBool :=
      (show ComputableInPolyTime (fun r : ℕ × ℕ => decide (r.1 = r.2))
        (encPair encNat encNat) encBool by fun_prop).comp ((encDebt_debtor_polyTime hd).prod he1)
    have hc2 : ComputableInPolyTime
        (fun q : ((IDMInstance × ℕ) × (ℕ × ℕ)) × Debt => decide (q.2.creditor = q.1.2.2))
        encQ encBool :=
      (show ComputableInPolyTime (fun r : ℕ × ℕ => decide (r.1 = r.2))
        (encPair encNat encNat) encBool by fun_prop).comp ((encDebt_creditor_polyTime hd).prod he2)
    have hboth := (hc1.prod hc2).trans
      (show ComputableInPolyTime (fun r : Bool × Bool => r.1 && r.2)
        (encPair encBool encBool) encBool by fun_prop)
    rwa [show (fun q : ((IDMInstance × ℕ) × (ℕ × ℕ)) × Debt =>
          decide (q.2.debtor = q.1.2.1) && decide (q.2.creditor = q.1.2.2)) =
        (fun q => decide (q.2.debtor = q.1.2.1 ∧ q.2.creditor = q.1.2.2)) from
      funext fun q => by simp] at hboth
  have h3 : ComputableInPolyTime (fun p : IDMInstance × ℕ => decide (p.2 = 16))
      encIDMBound encBool :=
    (show ComputableInPolyTime (fun n : ℕ => decide (n = 16)) encNat encBool by fun_prop).comp hk
  have hand : ComputableInPolyTime (fun r : Bool × Bool => r.1 && r.2)
      (encPair encBool encBool) encBool := by fun_prop
  exact ((((h1.prod h2).trans hand).prod h2b).trans hand).prod h3 |>.trans hand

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

theorem thm2BranchArcs_eq (base : ℕ) :
    thm2BranchArcs base =
      [ (base, 1), (base, base + 1), (base + 1, base + 2), (base + 2, base), (base + 2, base + 3),
        (base + 3, base + 4), (base + 4, 1), (base + 4, base + 5), (base + 5, base + 6),
        (base + 6, base + 7), (base + 7, base + 4), (base + 7, base + 8), (base + 8, base + 3),
        (base + 3, base + 9), (base + 9, 1), (base + 9, base + 10), (base + 10, base + 11),
        (base + 11, base + 9), (base + 11, base + 12), (base + 12, 31) ] := rfl

theorem thm2Digraph_eq :
    thm2Digraph =
      [(0, 2), (2, 1), (2, 3), (3, 4), (4, 2), (4, 5), (4, 18)] ++
        thm2BranchArcs 5 ++ thm2BranchArcs 18 := rfl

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
