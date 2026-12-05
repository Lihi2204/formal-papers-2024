module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Nidhi Rathi, "Achieving
   Maximin Share and EFX/EF1 Guarantees Simultaneously", arXiv:2409.01963,
   https://arxiv.org/abs/2409.01963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01963.WoegingerPack
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Woeginger's PTAS for Maximin Share (Machine Covering)

This module completes the formalization of Proposition `prop:ptas` (`main.tex:486-491`) of
Hannaneh Akrami and Nidhi Rathi, *Achieving Maximin Share and EFX/EF1 Guarantees Simultaneously*
(`arXiv:2409.01963`), proving unconditionally under standard Lean axioms that Woeginger's (1997)
algorithm gives a `Cslib.Complexity.NPOptimizationProblem.PTAS` for `maxMinPartitionProblem` and
bridges it to `mmsValue` in `Defs.lean`.

## Main definitions

* `Papers.arxiv_2409_01963.ptasMMSPartition`: executable Woeginger PTAS solver parameterized by
  inverse accuracy `k : ℕ`.

## Main results

* `Papers.arxiv_2409_01963.computableInPolyTime_ptasMMSPartition`: native multitape
  polynomial-time certificate for `ptasMMSPartition k` on binary-encoded inputs.
* `Papers.arxiv_2409_01963.maxMinPartitionProblem_ptas`: Proposition `prop:ptas` —
  `maxMinPartitionProblem.PTAS`.
* `Papers.arxiv_2409_01963.ptasMMSPartition_mms_guarantee`: for any integer-valued additive
  valuation, `ptasMMSPartition k` produces a `(1 - 1 / k)`-`MMS` partition.
-/

public section

namespace Papers.arxiv_2409_01963

open Cslib.Complexity Cslib.GameTheory.FairDivision.Indivisible
open Turing.MultiTapeTM ComputableInPolyTime


section BinarySearchAndPTAS

private def binarySearchStep (K n : ℕ) (w : List ℕ) (st : (ℕ × ℕ) × List ℕ) :
    (ℕ × ℕ) × List ℕ :=
  let lo := st.1.1
  let hi := st.1.2
  if hi ≤ lo + 1 then st
  else
    let mid := (lo + hi) / 2
    let cand := packForTarget K n mid w
    if (K - 2) * mid ≤ K * minBinLoad n w cand then
      ((mid, hi), cand)
    else
      ((lo, mid), st.2)

private def ptasMMSPartitionCore (K : ℕ) (p : ℕ × List ℕ) : List ℕ :=
  let n := p.1
  let w := p.2
  let init : (ℕ × ℕ) × List ℕ := ((0, w.sum + 1), List.replicate w.length 0)
  ((binarySearchStep K n w)^[Nat.log 2 (w.sum + 1) + 2] init).2

/-- Executable Woeginger PTAS solver for max-min fair allocation (`maxMinPartitionProblem`),
parameterized by inverse accuracy `k : ℕ` (guaranteeing `(k - 1) * OPT ≤ k * minBinLoad`). -/
def ptasMMSPartition (k : ℕ) (a : ℕ × List ℕ) : List ℕ :=
  if a.1 == 0 then []
  else if decide (k ≤ 1) || decide (a.2.length < a.1) then List.replicate a.2.length 0
  else ptasMMSPartitionCore (2 * k) (min a.1 a.2.length, a.2)

private theorem binarySearchStep_inv {K n : ℕ} (hK : 4 ≤ K) (hn : 0 < n) (w : List ℕ)
    (r : ℕ) :
    let init : (ℕ × ℕ) × List ℕ := ((0, w.sum + 1), List.replicate w.length 0)
    let st := (binarySearchStep K n w)^[r] init
    st.1.1 ≤ st.1.2 ∧ st.1.2 ≤ w.sum + 1 ∧
      st.2.length = w.length ∧ (∀ b ∈ st.2, b < n) ∧
      (K - 2) * st.1.1 ≤ K * minBinLoad n w st.2 ∧
      (∀ s, s.length = w.length → (∀ b ∈ s, b < n) → minBinLoad n w s < st.1.2) ∧
      (st.1.2 - st.1.1 ≤ 1 ∨ (st.1.2 - st.1.1) * 2 ^ r ≤ w.sum + 1 + 2 ^ r) := by
  induction r with
  | zero =>
    refine ⟨Nat.zero_le _, le_rfl, List.length_replicate,
      fun b hb => by rw [(List.mem_replicate.1 hb).2]; exact hn, by simp,
      fun s _ _ => Nat.lt_succ_of_le (minBinLoad_le_sum n w s), Or.inr (by simp)⟩
  | succ r ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    set st := (binarySearchStep K n w)^[r] ((0, w.sum + 1), List.replicate w.length 0)
    have hle : st.1.1 ≤ st.1.2 := ih.1
    have hhi : st.1.2 ≤ w.sum + 1 := ih.2.1
    have hlen : st.2.length = w.length := ih.2.2.1
    have hbd : ∀ b ∈ st.2, b < n := ih.2.2.2.1
    have hgood : (K - 2) * st.1.1 ≤ K * minBinLoad n w st.2 := ih.2.2.2.2.1
    have hopt : ∀ s, s.length = w.length → (∀ b ∈ s, b < n) → minBinLoad n w s < st.1.2 :=
      ih.2.2.2.2.2.1
    have hgap : st.1.2 - st.1.1 ≤ 1 ∨ (st.1.2 - st.1.1) * 2 ^ r ≤ w.sum + 1 + 2 ^ r :=
      ih.2.2.2.2.2.2
    unfold binarySearchStep
    dsimp only
    by_cases hdone : st.1.2 ≤ st.1.1 + 1
    · rw [ite_eq_left hdone]
      exact ⟨hle, hhi, hlen, hbd, hgood, hopt, Or.inl (by omega)⟩
    · rw [ite_eq_right hdone]
      set mid := (st.1.1 + st.1.2) / 2
      set cand := packForTarget K n mid w
      have hmid_gt : st.1.1 < mid := by omega
      have hmid_lt : mid < st.1.2 := by omega
      have hmid_pos : 0 < mid := by omega
      have hcand_feas := packForTarget_feasible hK hn w (T := mid)
      have hgap_half : ∀ d', 2 * d' ≤ st.1.2 - st.1.1 + 1 →
          d' ≤ 1 ∨ d' * 2 ^ (r + 1) ≤ w.sum + 1 + 2 ^ (r + 1) := fun d' hd' => by
        rcases hgap with h1 | hpow
        · omega
        · right
          rw [Nat.pow_succ]
          have h1 : d' * (2 ^ r * 2) = (2 * d') * 2 ^ r := by ring
          rw [h1]
          have h2 : (2 * d') * 2 ^ r ≤ (st.1.2 - st.1.1 + 1) * 2 ^ r :=
            Nat.mul_le_mul_right (2 ^ r) hd'
          have h3 : (st.1.2 - st.1.1 + 1) * 2 ^ r = (st.1.2 - st.1.1) * 2 ^ r + 2 ^ r := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
      by_cases hok : (K - 2) * mid ≤ K * minBinLoad n w cand
      · rw [ite_eq_left hok]
        exact ⟨Nat.le_of_lt hmid_lt, hhi, hcand_feas.1, hcand_feas.2, hok, hopt,
          hgap_half (st.1.2 - mid) (by omega)⟩
      · rw [ite_eq_right hok]
        refine ⟨Nat.le_of_lt hmid_gt, (Nat.le_of_lt hmid_lt).trans hhi, hlen, hbd, hgood, ?_,
          hgap_half (mid - st.1.1) (by omega)⟩
        intro s hslen hsbd
        by_contra hge
        push Not at hge
        have hpack := packForTarget_approx hK hn hmid_pos w s hslen hsbd
          fun j hj => hge.trans (minBinLoad_le hn w s hj)
        exact hok hpack

theorem ptasMMSPartition_spec (k : ℕ) (hk : 0 < k) (a : ℕ × List ℕ) :
    maxMinPartitionProblem.IsApproximate k a (ptasMMSPartition k a) := by
  unfold ptasMMSPartition
  rcases a with ⟨n, w⟩
  by_cases hn0 : n = 0
  · subst hn0
    simp only [beq_self_eq_true, ↓reduceIte]
    refine ⟨Or.inl ⟨rfl, rfl⟩, fun other hother => ?_⟩
    rcases hother with ⟨_, rfl⟩ | ⟨hpos, _⟩
    · change (k - 1) * minBinLoad 0 w [] ≤ k * minBinLoad 0 w []
      rw [minBinLoad_zero]
      exact le_rfl
    · omega
  · have hn_pos : 0 < n := by omega
    have hnne : (n == 0) = false := beq_false_of_ne hn0
    simp only [hnne, Bool.false_eq_true, ↓reduceIte]
    by_cases htriv : k ≤ 1 ∨ w.length < n
    · have hcond : (decide (k ≤ 1) || decide (w.length < n)) = true := by
        rcases htriv with h | h <;> simp [h]
      simp only [hcond, ↓reduceIte]
      refine ⟨Or.inr ⟨hn_pos, List.length_replicate,
        fun b hb => by rw [(List.mem_replicate.1 hb).2]; exact hn_pos⟩, fun other _ => ?_⟩
      change (k - 1) * minBinLoad n w other ≤ k * minBinLoad n w (List.replicate w.length 0)
      rcases htriv with hk1 | hlt
      · have : k - 1 = 0 := by omega
        rw [this, Nat.zero_mul]
        exact Nat.zero_le _
      · rw [minBinLoad_of_length_lt hlt, minBinLoad_of_length_lt hlt]
        simp
    · push Not at htriv
      have hk2 : 2 ≤ k := by omega
      have hK : 4 ≤ 2 * k := by omega
      have hcond : (decide (k ≤ 1) || decide (w.length < n)) = false := by
        simp [show ¬ k ≤ 1 by omega, show ¬ w.length < n by omega]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_left htriv.2]
      unfold ptasMMSPartitionCore
      set R := Nat.log 2 (w.sum + 1) + 2
      obtain ⟨hle, _, hlen, hbd, hgood, hopt, hgap⟩ := binarySearchStep_inv hK hn_pos w R
      have hgap1 : ((binarySearchStep (2 * k) n w)^[R]
          ((0, w.sum + 1), List.replicate w.length 0)).1.2 -
          ((binarySearchStep (2 * k) n w)^[R]
          ((0, w.sum + 1), List.replicate w.length 0)).1.1 ≤ 1 := by
        rcases hgap with h1 | hpow
        · exact h1
        · have hlog : w.sum + 1 < 2 ^ (Nat.log 2 (w.sum + 1) + 1) :=
            Nat.lt_pow_succ_log_self (by decide) (w.sum + 1)
          have h2R : 2 * 2 ^ (Nat.log 2 (w.sum + 1) + 1) = 2 ^ R := by
            dsimp only [R]; rw [Nat.pow_succ]; ring
          by_contra hgt
          push Not at hgt
          have h2le : 2 * 2 ^ R ≤ _ * 2 ^ R := Nat.mul_le_mul_right (2 ^ R) hgt
          omega
      refine ⟨Or.inr ⟨hn_pos, hlen, hbd⟩, fun other hother => ?_⟩
      rcases hother with ⟨h0, _⟩ | ⟨_, holen, hobd⟩
      · omega
      · have hlt := hopt other holen hobd
        have hle_lo : minBinLoad n w other ≤ ((binarySearchStep (2 * k) n w)^[R]
            ((0, w.sum + 1), List.replicate w.length 0)).1.1 := by omega
        have hmul : (2 * k - 2) * minBinLoad n w other ≤
            (2 * k) * minBinLoad n w ((binarySearchStep (2 * k) n w)^[R]
              ((0, w.sum + 1), List.replicate w.length 0)).2 :=
          (Nat.mul_le_mul_left (2 * k - 2) hle_lo).trans hgood
        have h2k : 2 * k - 2 = 2 * (k - 1) := by omega
        rw [h2k, Nat.mul_assoc, Nat.mul_assoc] at hmul
        exact Nat.le_of_mul_le_mul_left hmul (by decide)

end BinarySearchAndPTAS

section PTASPolyTime

private theorem computableInPolyTime_buildClassQueues (K : ℕ) :
    ComputableInPolyTime (buildClassQueues K)
      (encList (encList encUnary)) (encList (encList encUnary)) := by
  have h : ComputableInPolyTime
      (fun cs : List (List ℕ) =>
        (List.range (classCount K)).map fun c =>
          cs.zipIdx.flatMap fun p => List.replicate (p.1.getD c 0) p.2)
      (encList (encList encUnary)) (encList (encList encUnary)) := by
    apply mapConst (List.range (classCount K))
    intro c _
    have hzi := (zipIdx (encList encUnary))
    apply flatMapWithInput hzi
    have hcnt : ComputableInPolyTime
        (fun q : List (List ℕ) × (List ℕ × ℕ) => q.2.1.getD c 0)
        (encPair (encList (encList encUnary)) (encPair (encList encUnary) encUnary)) encUnary :=
      listGetDWithInput ((snd _ _).fst') (const c) 0
    exact replicate hcnt ((snd _ _).snd')
  exact h.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_listSet {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun p : (List α × ℕ) × α => listSet p.1.1 p.1.2 p.2)
      (encPair (encPair (encList enc) encUnary) enc) (encList enc) := by
  let encIn := encPair (encPair (encList enc) encUnary) enc
  have h : ComputableInPolyTime
      (fun p : (List α × ℕ) × α =>
        p.1.1.zipIdx.map fun q => if q.2 == p.1.2 then p.2 else q.1)
      encIn (encList enc) := by
    have hzi : ComputableInPolyTime (fun p : (List α × ℕ) × α => p.1.1.zipIdx)
        encIn (encList (encPair enc encUnary)) :=
      (zipIdx enc).comp ((fst (encPair (encList enc) encUnary) enc).fst')
    apply mapWithInput hzi
    have hcond := ((snd encIn (encPair enc encUnary)).snd').beq
      ((fst encIn (encPair enc encUnary)).fst'.snd')
    exact hcond.ite ((fst encIn (encPair enc encUnary)).snd')
      ((snd encIn (encPair enc encUnary)).fst')
  exact h.of_enc_eq fun _ => rfl

private abbrev encLargeSt : List (Option ℕ) × List (List ℕ) ↪ List Bool :=
  encPair (encList (encOption encUnary)) (encList (encList encUnary))

private abbrev encLargeStepIn :
    (ℕ × (List (Option ℕ) × List (List ℕ))) × ℕ ↪ List Bool :=
  encPair (encPair encNat encLargeSt) encNat

private theorem computableInPolyTime_assignLargeStep (K : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × (List (Option ℕ) × List (List ℕ))) × ℕ =>
        assignLargeStep K p.1.1 p.1.2 p.2)
      encLargeStepIn encLargeSt := by
  have hcls : ComputableInPolyTime
      (fun p : (ℕ × (List (Option ℕ) × List (List ℕ))) × ℕ => itemClass K p.1.1 p.2)
      encLargeStepIn (encOption encUnary) :=
    (computableInPolyTime_itemClass K).comp
      (((fst (encPair encNat encLargeSt) encNat).fst').prod
        (snd (encPair encNat encLargeSt) encNat))
  have hacc : ComputableInPolyTime
      (fun p : (ℕ × (List (Option ℕ) × List (List ℕ))) × ℕ => p.1.2.1)
      encLargeStepIn (encList (encOption encUnary)) :=
    (fst (encPair encNat encLargeSt) encNat).snd'.fst'
  have hqs : ComputableInPolyTime
      (fun p : (ℕ × (List (Option ℕ) × List (List ℕ))) × ℕ => p.1.2.2)
      encLargeStepIn (encList (encList encUnary)) :=
    (fst (encPair encNat encLargeSt) encNat).snd'.snd'
  have hnone : ComputableInPolyTime
      (fun p : (ℕ × (List (Option ℕ) × List (List ℕ))) × ℕ => (none :: p.1.2.1, p.1.2.2))
      encLargeStepIn encLargeSt :=
    ((cons (encOption encUnary)).comp ((const none).prod hacc)).prod hqs
  have hq_acc := hacc.comp (fst encLargeStepIn encUnary)
  have hq_qs := hqs.comp (fst encLargeStepIn encUnary)
  have hq_c := snd encLargeStepIn encUnary
  have hq_list := listGetDWithInput hq_qs hq_c []
  have hemp := (listIsEmpty' encUnary).comp hq_list
  have hnil := ((cons (encOption encUnary)).comp ((const (some 0)).prod hq_acc)).prod hq_qs
  have hhd := (headD (encA := encUnary) (encL := encList encUnary) 0).comp hq_list
  have htl := (listTail encUnary).comp hq_list
  have hcons := ((cons (encOption encUnary)).comp
    (((optionSome encUnary).comp hhd).prod hq_acc)).prod
    ((computableInPolyTime_listSet (encList encUnary)).comp ((hq_qs.prod hq_c).prod htl))
  have hsome_raw := hemp.ite hnil hcons
  have helim := optionElimWithInput
    (value := fun p : (ℕ × (List (Option ℕ) × List (List ℕ))) × ℕ => itemClass K p.1.1 p.2)
    (fallback := fun p => (none :: p.1.2.1, p.1.2.2))
    (body := fun p c =>
      if (p.1.2.2.getD c []).isEmpty then (some 0 :: p.1.2.1, p.1.2.2)
      else (some ((p.1.2.2.getD c []).headD 0) :: p.1.2.1,
        listSet p.1.2.2 c (p.1.2.2.getD c []).tail))
    hcls hnone (hsome_raw.of_enc_eq fun _ => rfl)
  refine helim.of_enc_eq fun p => congrArg encLargeSt ?_
  cases hcls : itemClass K p.1.1 p.2 with
  | none => exact assignLargeStep_none K p.1.1 p.1.2.1 p.1.2.2 p.2 hcls
  | some c =>
    dsimp only [Option.elim]
    cases hq : p.1.2.2.getD c [] with
    | nil =>
      rw [assignLargeStep_some_nil K p.1.1 c p.1.2.1 p.1.2.2 p.2 hcls hq]
      simp
    | cons j rest =>
      rw [assignLargeStep_some_cons K p.1.1 c j rest p.1.2.1 p.1.2.2 p.2 hcls hq]
      simp

private theorem length_encList_listSet_le {α : Type} (enc : α ↪ List Bool) (l : List α)
    (idx : ℕ) (val : α) (h : idx < l.length → (enc val).length ≤ (enc (l.getD idx val)).length) :
    (encList enc (listSet l idx val)).length ≤ (encList enc l).length := by
  have hgen : ∀ (xs : List α) (k : ℕ),
      (∀ i (hi : i < xs.length), k + i = idx → (enc val).length ≤ (enc xs[i]).length) →
      (encList enc ((xs.zipIdx k).map fun p => if p.2 == idx then val else p.1)).length ≤
        (encList enc xs).length := by
    intro xs; induction xs with
    | nil => intro _ _; simp
    | cons a xs ih =>
      intro k hk
      simp only [List.zipIdx_cons, List.map_cons, encList_cons, List.length_append, length_frame]
      have htail := ih (k + 1) fun i hi heq => hk (i + 1) (by simpa using hi) (by omega)
      by_cases hki : k = idx
      · subst hki
        have ha := hk 0 (by simp) (by omega)
        simp only [beq_self_eq_true, ↓reduceIte, List.getElem_cons_zero] at ha ⊢
        omega
      · simp only [beq_false_of_ne hki, Bool.false_eq_true, ↓reduceIte]
        omega
  exact hgen l 0 fun i hi heq => by
    have hi_eq : i = idx := by omega
    subst hi_eq
    have h1 := h hi
    rwa [List.getD_eq_getElem _ _ hi] at h1

private theorem computableInPolyTime_assignLarge (K : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List (List ℕ) => assignLarge K p.1.1 p.1.2 p.2)
      (encPair (encPair encNat (encList encNat)) (encList (encList encUnary)))
      (encList (encOption encUnary)) := by
  let encIn := encPair (encPair encNat (encList encNat)) (encList (encList encUnary))
  let encSt := encPair (encList (encOption encUnary)) (encList (encList encUnary))
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List (List ℕ) => ([], buildClassQueues K p.2)) encIn encSt :=
    (const []).prod
      ((computableInPolyTime_buildClassQueues K).comp (snd (encPair encNat (encList encNat)) _))
  have hqs_dec : ∀ (T : ℕ) (acc : List (Option ℕ)) (qs : List (List ℕ)) (wg : ℕ),
      (encList (encList encUnary) (assignLargeStep K T (acc, qs) wg).2).length ≤
        (encList (encList encUnary) qs).length := by
    intro T acc qs wg
    cases hcls : itemClass K T wg with
    | none => rw [assignLargeStep_none K T acc qs wg hcls]
    | some c =>
      cases hq : qs.getD c [] with
      | nil => rw [assignLargeStep_some_nil K T c acc qs wg hcls hq]
      | cons j rest =>
        rw [assignLargeStep_some_cons K T c j rest acc qs wg hcls hq]
        dsimp only
        apply length_encList_listSet_le (encList encUnary) qs c rest
        intro hlt
        have heq : qs.getD c rest = j :: rest := by
          rw [List.getD_eq_getElem _ _ hlt]
          rw [List.getD_eq_getElem _ _ hlt] at hq
          exact hq
        rw [heq, encList_cons, List.length_append]
        omega
  have hmax_elem : ∀ (T : ℕ) (acc : List (Option ℕ)) (qs : List (List ℕ)) (wg : ℕ),
      (encList (encOption encUnary) (assignLargeStep K T (acc, qs) wg).1).length ≤
        (encList (encOption encUnary) acc).length +
          2 * ((encList (encList encUnary) qs).length + 2) + 1 := by
    intro T acc qs wg
    cases hcls : itemClass K T wg with
    | none =>
      rw [assignLargeStep_none K T acc qs wg hcls]
      dsimp only
      simp only [encList_cons, List.length_append, length_frame, encOption_none, List.length_nil]
      omega
    | some c =>
      cases hq : qs.getD c [] with
      | nil =>
        rw [assignLargeStep_some_nil K T c acc qs wg hcls hq]
        dsimp only
        simp only [encList_cons, List.length_append, length_frame, encOption_some, encUnary_apply,
          List.length_cons, List.length_replicate]
        omega
      | cons j rest =>
        rw [assignLargeStep_some_cons K T c j rest acc qs wg hcls hq]
        dsimp only
        have hj_le : j ≤ (encList (encList encUnary) qs).length := by
          by_cases hlt : c < qs.length
          · have hmem_q : qs.getD c [] ∈ qs := by
              rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
            have hmem_j : j ∈ qs.getD c [] := hq.symm ▸ List.mem_cons_self ..
            have h1 := length_le_encList_of_mem encUnary hmem_j
            have h2 := length_le_encList_of_mem (encList encUnary) hmem_q
            simp only [encUnary_apply, List.length_replicate] at h1
            exact h1.trans h2
          · rw [List.getD_eq_default _ _ (by omega)] at hq; cases hq
        simp only [encList_cons, List.length_append, length_frame, encOption_some, encUnary_apply,
          List.length_cons, List.length_replicate]
        omega
  have hgrowth_step : ∀ (p : (ℕ × List ℕ) × List (List ℕ)) (i : ℕ),
      let st := (p.1.2.take i).foldl (assignLargeStep K p.1.1) ([], buildClassQueues K p.2)
      (encList (encList encUnary) st.2).length ≤
        (encList (encList encUnary) (buildClassQueues K p.2)).length ∧
      (encList (encOption encUnary) st.1).length ≤
        i * (2 * ((encList (encList encUnary) (buildClassQueues K p.2)).length + 2) + 1) := by
    intro p i
    induction i with
    | zero => simp
    | succ i ih =>
      by_cases hi : i < p.1.2.length
      · dsimp only at ih ⊢
        rw [List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set st := (p.1.2.take i).foldl (assignLargeStep K p.1.1) ([], buildClassQueues K p.2)
        have h1 := (hqs_dec p.1.1 st.1 st.2 p.1.2[i]).trans ih.1
        have h2 : (encList (encOption encUnary) (assignLargeStep K p.1.1 st p.1.2[i]).1).length ≤
            (encList (encOption encUnary) st.1).length +
              2 * ((encList (encList encUnary) st.2).length + 2) + 1 :=
          hmax_elem p.1.1 st.1 st.2 p.1.2[i]
        have h3 : (encList (encList encUnary) st.2).length ≤
            (encList (encList encUnary) (buildClassQueues K p.2)).length := ih.1
        have h4 : (encList (encOption encUnary) st.1).length ≤
            i * (2 * ((encList (encList encUnary) (buildClassQueues K p.2)).length + 2) + 1) := ih.2
        refine ⟨h1, ?_⟩
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · dsimp only at ih ⊢
        rw [List.take_of_length_le (by omega : p.1.2.length ≤ i)] at ih
        rw [List.take_of_length_le (by omega : p.1.2.length ≤ i + 1)]
        exact ⟨ih.1, ih.2.trans (Nat.mul_le_mul_right _ (by omega))⟩
  have hB : PolyBounded (fun p : (ℕ × List ℕ) × List (List ℕ) => (encIn p).length)
      (fun p => 2 * (p.1.2.length * (2 * ((encList (encList encUnary)
          (buildClassQueues K p.2)).length + 2) + 1)) + 1 +
        (encList (encList encUnary) (buildClassQueues K p.2)).length) := by
    have hq_poly := ((computableInPolyTime_buildClassQueues K).comp
      (snd (encPair encNat (encList encNat)) (encList (encList encUnary)))).polyBounded_length
    have hlen_poly : PolyBounded (fun p : (ℕ × List ℕ) × List (List ℕ) => (encIn p).length)
        (fun p => p.1.2.length) :=
      ((length_list encNat).comp ((fst (encPair encNat (encList encNat)) _).snd')).polyBounded
    have h1 := ((PolyBounded.const 2).mul (hq_poly.add (.const 2))).add (.const 1)
    exact (((PolyBounded.const 2).mul (hlen_poly.mul h1)).add (.const 1)).add hq_poly
  have hfold := foldlWith (encP := encNat) (encA := encNat) (encL := encList encNat)
    (encB := encSt) (par := fun p : (ℕ × List ℕ) × List (List ℕ) => p.1.1)
    (list := fun p => p.1.2) (init := fun p => ([], buildClassQueues K p.2))
    (step := assignLargeStep K) ((fst _ _).fst') ((fst _ _).snd') hinit
    (computableInPolyTime_assignLargeStep K) hB fun p i hi => by
      obtain ⟨hq, ha⟩ := hgrowth_step p i
      dsimp only [encSt]
      rw [length_encPair]
      have hmul := Nat.mul_le_mul_right
        (2 * ((encList (encList encUnary) (buildClassQueues K p.2)).length + 2) + 1) hi
      omega
  exact (listReverse (encOption encUnary)).comp hfold.fst'

private theorem computableInPolyTime_binLoadOpt :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List (Option ℕ) => binLoadOpt p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encNat)) (encList (encOption encUnary))) encNat := by
  let encP := encPair (encPair encUnary (encList encNat)) (encList (encOption encUnary))
  have hzip := (zip encNat (encOption encUnary)).comp
    (((fst (encPair encUnary (encList encNat)) _).snd').prod (snd _ _))
  have hfilt : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List (Option ℕ) =>
        (p.1.2.zip p.2).filter fun q => q.2 == some p.1.1)
      encP (encList (encPair encNat (encOption encUnary))) := by
    apply filterWithInput hzip
    have hq2 := (snd encP (encPair encNat (encOption encUnary))).snd'
    have hsj := (optionSome encUnary).comp
      ((fst encP (encPair encNat (encOption encUnary))).fst'.fst')
    exact hq2.beq hsj
  exact (binary_sum.comp
    (mapWithInput hfilt (snd encP (encPair encNat (encOption encUnary))).fst')).of_enc_eq
      fun _ => rfl

private abbrev encSmallSt : List ℕ × List ℕ ↪ List Bool :=
  encPair (encList encNat) (encList encNat)

private abbrev encSmallItem : ℕ × Option ℕ ↪ List Bool :=
  encPair encNat (encOption encUnary)

private abbrev encSmallStepIn :
    (ℕ × (List ℕ × List ℕ)) × (ℕ × Option ℕ) ↪ List Bool :=
  encPair (encPair encNat encSmallSt) encSmallItem

private theorem computableInPolyTime_assignSmallStep (K : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × (List ℕ × List ℕ)) × (ℕ × Option ℕ) => assignSmallStep K p.1.1 p.1.2 p.2)
      encSmallStepIn encSmallSt := by
  have hT := (fst (encPair encNat encSmallSt) encSmallItem).fst'
  have hacc := (fst (encPair encNat encSmallSt) encSmallItem).snd'.fst'
  have hloads := (fst (encPair encNat encSmallSt) encSmallItem).snd'.snd'
  have hwg := (snd (encPair encNat encSmallSt) encSmallItem).fst'
  have hopt := (snd (encPair encNat encSmallSt) encSmallItem).snd'
  have hpred_raw := binary_lt'
    (binary_mul' (const K) (snd encSmallStepIn (encPair encNat encUnary)).fst')
    (binary_mul' (const (K - 2)) (hT.comp (fst encSmallStepIn (encPair encNat encUnary))))
  have hfind := findWithInput
    (list := fun p : (ℕ × (List ℕ × List ℕ)) × (ℕ × Option ℕ) => p.1.2.2.zipIdx)
    (test := fun p q => decide (K * q.1 < (K - 2) * p.1.1))
    ((zipIdx encNat).comp hloads) (hpred_raw.of_enc_eq fun _ => rfl)
  have hjU := optionElimWithInput
    (value := fun p : (ℕ × (List ℕ × List ℕ)) × (ℕ × Option ℕ) =>
      p.1.2.2.zipIdx.find? fun q => decide (K * q.1 < (K - 2) * p.1.1))
    (fallback := fun _ => 0) (body := fun _ q => q.2)
    hfind (const (encOut := encUnary) 0) (snd encSmallStepIn (encPair encNat encUnary)).snd'
  have hjBin := unary_to_binary.comp hjU
  have hupd_step_raw :=
    (((snd encSmallStepIn (encPair encNat encUnary)).snd').beq
      (hjU.comp (fst encSmallStepIn (encPair encNat encUnary)))).ite
      (binary_add' (snd encSmallStepIn (encPair encNat encUnary)).fst'
        (hwg.comp (fst encSmallStepIn (encPair encNat encUnary))))
      (snd encSmallStepIn (encPair encNat encUnary)).fst'
  have hupd := mapWithInput
    (list := fun p : (ℕ × (List ℕ × List ℕ)) × (ℕ × Option ℕ) => p.1.2.2.zipIdx)
    (f := fun p q =>
      if q.2 == ((p.1.2.2.zipIdx.find? fun r => decide (K * r.1 < (K - 2) * p.1.1)).elim 0 Prod.snd)
      then q.1 + p.2.1 else q.1)
    ((zipIdx encNat).comp hloads) (hupd_step_raw.of_enc_eq fun _ => rfl)
  have hnone := ((cons encNat).comp (hjBin.prod hacc)).prod hupd
  have hsome_raw := ((cons encNat).comp
    ((unary_to_binary.comp (snd encSmallStepIn encUnary)).prod
      (hacc.comp (fst encSmallStepIn encUnary)))).prod (hloads.comp (fst encSmallStepIn encUnary))
  have helim := optionElimWithInput
    (value := fun p : (ℕ × (List ℕ × List ℕ)) × (ℕ × Option ℕ) => p.2.2)
    (fallback := fun p =>
      (((p.1.2.2.zipIdx.find? fun q => decide (K * q.1 < (K - 2) * p.1.1)).elim 0 Prod.snd) ::
          p.1.2.1,
        p.1.2.2.zipIdx.map fun q =>
          if q.2 ==
              ((p.1.2.2.zipIdx.find? fun r => decide (K * r.1 < (K - 2) * p.1.1)).elim 0 Prod.snd)
          then q.1 + p.2.1 else q.1))
    (body := fun p j => (j :: p.1.2.1, p.1.2.2))
    hopt (hnone.of_enc_eq fun _ => rfl) (hsome_raw.of_enc_eq fun _ => rfl)
  refine helim.of_enc_eq fun p => congrArg encSmallSt ?_
  rcases p with ⟨⟨T, acc, ls⟩, wg, opt⟩
  cases opt with
  | some j => exact assignSmallStep_some K T j acc ls wg
  | none => exact assignSmallStep_none K T acc ls wg

private abbrev encPackIn : (ℕ × ℕ) × List ℕ ↪ List Bool :=
  encPair (encPair encUnary encNat) (encList encNat)

private abbrev encPackVal : ℕ × List (List ℕ) ↪ List Bool :=
  encPair encUnary (encList (encList encUnary))

private abbrev encPackInV : (((ℕ × ℕ) × List ℕ) × (ℕ × List (List ℕ))) ↪ List Bool :=
  encPair encPackIn encPackVal

private theorem computableInPolyTime_packForTarget (K : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ => packForTarget K p.1.1 p.1.2 p.2)
      encPackIn (encList encNat) := by
  have hn := (fst (encPair encUnary encNat) (encList encNat)).fst'
  have hT := (fst (encPair encUnary encNat) (encList encNat)).snd'
  have hw := snd (encPair encUnary encNat) (encList encNat)
  have hrep0 : ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => List.replicate p.2.length 0)
      encPackIn (encList encNat) := replicate ((length_list encNat).comp hw) (const 0)
  have hsome : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List ℕ) × (ℕ × List (List ℕ))) =>
        let la := assignLarge K q.1.1.2 q.1.2 q.2.2
        let initLoads := (List.range q.1.1.1).map fun j => binLoadOpt j q.1.2 la
        ((q.1.2.zip la).foldl (assignSmallStep K q.1.1.2) ([], initLoads)).1.reverse)
      encPackInV (encList encNat) := by
    have hq_n := hn.comp (fst encPackIn encPackVal)
    have hq_T := hT.comp (fst encPackIn encPackVal)
    have hq_w := hw.comp (fst encPackIn encPackVal)
    have hq_cs := (snd encPackIn encPackVal).snd'
    have hla : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List ℕ) × (ℕ × List (List ℕ))) => assignLarge K q.1.1.2 q.1.2 q.2.2)
        encPackInV (encList (encOption encUnary)) :=
      (computableInPolyTime_assignLarge K).comp ((hq_T.prod hq_w).prod hq_cs)
    have hinitLoads : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List ℕ) × (ℕ × List (List ℕ))) =>
          (List.range q.1.1.1).map fun j => binLoadOpt j q.1.2 (assignLarge K q.1.1.2 q.1.2 q.2.2))
        encPackInV (encList encNat) := by
      apply mapWithInput (range.comp hq_n)
      exact computableInPolyTime_binLoadOpt.comp
        (((snd encPackInV encUnary).prod (hq_w.comp (fst encPackInV encUnary))).prod
          (hla.comp (fst encPackInV encUnary)))
    have hzip := (zip encNat (encOption encUnary)).comp (hq_w.prod hla)
    have hinit : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List ℕ) × (ℕ × List (List ℕ))) =>
          (([] : List ℕ),
            (List.range q.1.1.1).map fun j =>
              binLoadOpt j q.1.2 (assignLarge K q.1.1.2 q.1.2 q.2.2)))
        encPackInV encSmallSt :=
      (const (encOut := encList encNat) []).prod hinitLoads
    have hB : PolyBounded
        (fun q : (((ℕ × ℕ) × List ℕ) × (ℕ × List (List ℕ))) => (encPackInV q).length)
        (fun q =>
          2 * (q.1.2.length * (2 * ((encPackInV q).length + 1) + 1)) + 1 +
            q.1.1.1 * (2 * (4 * (encPackInV q).length + 1) + 1)) := by
      let sz : (((ℕ × ℕ) × List ℕ) × (ℕ × List (List ℕ))) → ℕ := fun q => (encPackInV q).length
      have hlen_w : PolyBounded sz (fun q => q.1.2.length) :=
        ((length_list encNat).comp hq_w).polyBounded
      have hlen_n : PolyBounded sz (fun q => q.1.1.1) := hq_n.polyBounded
      have hself : PolyBounded sz sz := PolyBounded.self
      have h1 : PolyBounded sz (fun q => 2 * (sz q + 1) + 1) :=
        ((PolyBounded.const 2).mul (hself.add (.const 1))).add (.const 1)
      have h2 : PolyBounded sz (fun q => 2 * (4 * sz q + 1) + 1) :=
        ((PolyBounded.const 2).mul
          (((PolyBounded.const 4).mul hself).add (.const 1))).add (.const 1)
      exact (((PolyBounded.const 2).mul (hlen_w.mul h1)).add (.const 1)).add (hlen_n.mul h2)
    have hfold := foldlWith (encP := encNat) (encA := encSmallItem)
      (encL := encList encSmallItem) (encB := encSmallSt)
      (par := fun q => q.1.1.2) (list := fun q => q.1.2.zip (assignLarge K q.1.1.2 q.1.2 q.2.2))
      (init := fun q => ([], (List.range q.1.1.1).map fun j =>
        binLoadOpt j q.1.2 (assignLarge K q.1.1.2 q.1.2 q.2.2)))
      (step := assignSmallStep K) hq_T hzip hinit (computableInPolyTime_assignSmallStep K) hB
      fun q i _ => by
        set la := assignLarge K q.1.1.2 q.1.2 q.2.2
        set initL := (List.range q.1.1.1).map fun j => binLoadOpt j q.1.2 la
        have hstep_bd : ∀ (l : List (ℕ × Option ℕ)) (acc ls : List ℕ),
            (∀ x ∈ l, ∀ b, x.2 = some b → b ≤ (encPackInV q).length) →
            (∀ x ∈ l, x.1 ≤ q.1.2.sum) →
            (∀ b ∈ acc, b ≤ (encPackInV q).length) →
            ls.length = q.1.1.1 →
            ls.sum + (l.map Prod.fst).sum ≤ 2 * q.1.2.sum →
            let r := l.foldl (assignSmallStep K q.1.1.2) (acc, ls)
            r.1.length = acc.length + l.length ∧
              (∀ b ∈ r.1, b ≤ (encPackInV q).length) ∧
              r.2.length = q.1.1.1 ∧
              r.2.sum ≤ 2 * q.1.2.sum := by
          intro l; induction l with
          | nil =>
            intro acc ls _ _ hacc hls hsum
            exact ⟨by simp, hacc, hls, by simp only [List.foldl_nil]; simp at hsum; omega⟩
          | cons x l ihl =>
            intro acc ls hl1 hl2 hacc hls hsum
            simp only [List.foldl_cons]
            cases hx : x.2 with
            | some j =>
              have hj : j ≤ (encPackInV q).length := hl1 x (List.mem_cons_self ..) j hx
              have hst : assignSmallStep K q.1.1.2 (acc, ls) x = (j :: acc, ls) := by
                rcases x with ⟨xw, xo⟩
                dsimp only at hx; subst hx
                exact assignSmallStep_some K q.1.1.2 j acc ls xw
              rw [hst]
              have hr := ihl (j :: acc) ls
                (fun y hy => hl1 y (List.mem_cons_of_mem _ hy))
                (fun y hy => hl2 y (List.mem_cons_of_mem _ hy))
                (fun b hb => by
                  rcases List.mem_cons.1 hb with rfl | hb'
                  · exact hj
                  · exact hacc b hb')
                hls (by simp at hsum; omega)
              exact ⟨by simp [List.length_cons] at hr ⊢; omega, hr.2.1, hr.2.2.1, hr.2.2.2⟩
            | none =>
              let found := ls.zipIdx.find? fun r => decide (K * r.1 < (K - 2) * q.1.1.2)
              let j := match found with | some r => r.2 | none => 0
              let ls' := ls.zipIdx.map fun r => if r.2 == j then r.1 + x.1 else r.1
              have hj_le : j ≤ (encPackInV q).length := by
                have hn_le : q.1.1.1 ≤ (encPackInV q).length := by
                  calc
                    q.1.1.1 = (encUnary q.1.1.1).length := by simp [encUnary_apply]
                    _ ≤ (encPair encUnary encNat q.1.1).length := length_le_encPair_left _ _ _
                    _ ≤ (encPackIn q.1).length := length_le_encPair_left _ _ _
                    _ ≤ (encPackInV q).length := length_le_encPair_left _ _ _
                cases hf : found with
                | none => simp only [j, hf]; exact Nat.zero_le _
                | some r =>
                  have hrlt : r.2 < ls.length :=
                    (List.getElem?_eq_some_iff.1
                      (List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some hf))).1
                  simp only [j, hf]; omega
              have hls'_sum : ls'.sum ≤ ls.sum + x.1 := by
                by_cases hjlt : j < ls.length
                · exact le_of_eq (sum_zipIdx_add ls j x.1 hjlt)
                · have hmap : ls' = ls := by
                    apply List.ext_getElem (by simp [ls'])
                    intro idx hidx _
                    simp only [ls', List.length_map, List.length_zipIdx] at hidx
                    simp only [ls', List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
                    have hne : (idx == j) = false := beq_false_of_ne (by omega)
                    simp [hne]
                  rw [hmap]; omega
              have hst : assignSmallStep K q.1.1.2 (acc, ls) x = (j :: acc, ls') := by
                rw [show x = (x.1, none) from Prod.ext rfl hx, assignSmallStep_none]
                have hj_eq : found.elim 0 Prod.snd = j := by dsimp only [j]; cases found <;> rfl
                change (found.elim 0 Prod.snd :: acc,
                    ls.zipIdx.map fun q =>
                      if q.2 == found.elim 0 Prod.snd then q.1 + x.1 else q.1) =
                  (j :: acc, ls')
                rw [hj_eq]
              rw [hst]
              have hr := ihl (j :: acc) ls'
                (fun y hy => hl1 y (List.mem_cons_of_mem _ hy))
                (fun y hy => hl2 y (List.mem_cons_of_mem _ hy))
                (fun b hb => by
                  rcases List.mem_cons.1 hb with rfl | hb'
                  · exact hj_le
                  · exact hacc b hb')
                (by simp [ls', hls]) (by simp at hsum; omega)
              exact ⟨by simp [List.length_cons] at hr ⊢; omega, hr.2.1, hr.2.2.1, hr.2.2.2⟩
        have hla_le_len : ∀ o ∈ la, ∀ b, o = some b → b ≤ (encPackInV q).length := by
          intro o ho b hb
          have hmem_fold : o ∈ (q.1.2.foldl (assignLargeStep K q.1.1.2)
              ([], buildClassQueues K q.2.2)).1 := List.mem_reverse.1 ho
          have hstep_b : ∀ (l : List ℕ) (acc : List (Option ℕ)) (qs : List (List ℕ)),
              (∀ o' ∈ acc, ∀ b', o' = some b' → b' ≤ (encPackInV q).length) →
              (∀ qq ∈ qs, ∀ b' ∈ qq, b' ≤ (encPackInV q).length) →
              ∀ o' ∈ (l.foldl (assignLargeStep K q.1.1.2) (acc, qs)).1,
                ∀ b', o' = some b' → b' ≤ (encPackInV q).length := by
            intro l; induction l with
            | nil => intro acc _ hacc _; exact hacc
            | cons wg ws ihw =>
              intro acc qs hacc hqs
              simp only [List.foldl_cons]
              cases hcls : itemClass K q.1.1.2 wg with
              | none =>
                rw [assignLargeStep_none K q.1.1.2 acc qs wg hcls]
                exact ihw (none :: acc) qs
                  (fun o' ho' b' hb' => by
                    rcases List.mem_cons.1 ho' with rfl | hm
                    · cases hb'
                    · exact hacc o' hm b' hb') hqs
              | some c =>
                cases hqc : qs.getD c [] with
                | nil =>
                  rw [assignLargeStep_some_nil K q.1.1.2 c acc qs wg hcls hqc]
                  exact ihw (some 0 :: acc) qs
                    (fun o' ho' b' hb' => by
                      rcases List.mem_cons.1 ho' with rfl | hm
                      · injection hb' with hb0; subst hb0; exact Nat.zero_le _
                      · exact hacc o' hm b' hb') hqs
                | cons j₀ rest =>
                  rw [assignLargeStep_some_cons K q.1.1.2 c j₀ rest acc qs wg hcls hqc]
                  have hj₀ : j₀ ≤ (encPackInV q).length := by
                    by_cases hlt : c < qs.length
                    · have hmq : qs.getD c [] ∈ qs := by
                        rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
                      exact hqs _ hmq j₀ (hqc.symm ▸ List.mem_cons_self ..)
                    · rw [List.getD_eq_default _ _ (by omega)] at hqc; cases hqc
                  exact ihw (some j₀ :: acc) (listSet qs c rest)
                    (fun o' ho' b' hb' => by
                      rcases List.mem_cons.1 ho' with rfl | hm
                      · injection hb' with hbj; subst hbj; exact hj₀
                      · exact hacc o' hm b' hb')
                    (fun qq hqq b' hb' => by
                      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hqq
                      split_ifs at hb'
                      · by_cases hlt : c < qs.length
                        · have hmq : qs.getD c [] ∈ qs := by
                            rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
                          exact hqs _ hmq b' (hqc.symm ▸ List.mem_cons_of_mem _ hb')
                        · rw [List.getD_eq_default _ _ (by omega)] at hqc; cases hqc
                      · exact hqs r.1
                          (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hr)) b' hb')
          refine hstep_b q.1.2 [] (buildClassQueues K q.2.2)
            (fun _ h => by cases h) ?_ o hmem_fold b hb
          intro qq hqq b' hb'
          obtain ⟨c, _, rfl⟩ := List.mem_map.1 hqq
          obtain ⟨r, hr, hrep⟩ := List.mem_flatMap.1 hb'
          have hbEq := (List.mem_replicate.1 hrep).2
          have hr2 : r.2 < q.2.2.length :=
            (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hr)).1
          have hcs_le : q.2.2.length ≤ (encPackInV q).length := by
            calc
              q.2.2.length ≤ (encList (encList encUnary) q.2.2).length :=
                length_le_length_encList _ _
              _ ≤ (encPackVal q.2).length := length_le_encPair_right _ _ _
              _ ≤ (encPackInV q).length := length_le_encPair_right _ _ _
          omega
        have hzip_fst_sum : ∀ (l₁ : List ℕ) (l₂ : List (Option ℕ)),
            ((l₁.zip l₂).map Prod.fst).sum ≤ l₁.sum := by
          intro l₁; induction l₁ with
          | nil => intro l₂; simp
          | cons a l₁ ih1 =>
            intro l₂; cases l₂ with
            | nil => simp
            | cons b l₂ =>
              simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
              exact Nat.add_le_add_left (ih1 l₂) a
        have htake_sum_le : ∀ (l : List ℕ) (k : ℕ), (l.take k).sum ≤ l.sum := by
          intro l; induction l with
          | nil => intro k; simp
          | cons a l ih =>
            intro k; cases k with
            | zero => simp
            | succ k =>
              simp only [List.take_succ_cons, List.sum_cons]
              exact Nat.add_le_add_left (ih k) a
        have hinitL_sum : initL.sum ≤ q.1.2.sum := by
          have hgen : ∀ l : List (ℕ × Option ℕ),
              ((List.range q.1.1.1).map fun j =>
                ((l.filter fun x => x.2 == some j).map Prod.fst).sum).sum ≤
              (l.map Prod.fst).sum := by
            intro l; induction l with
            | nil => simp
            | cons x l ihl =>
              have hstep : ∀ xs : List ℕ,
                  (xs.map fun j =>
                    (((x :: l).filter fun y => y.2 == some j).map Prod.fst).sum).sum =
                  (xs.map fun j => if x.2 == some j then x.1 else 0).sum +
                  (xs.map fun j => ((l.filter fun y => y.2 == some j).map Prod.fst).sum).sum := by
                intro xs; induction xs with
                | nil => simp
                | cons j xs ixs =>
                  simp only [List.map_cons, List.sum_cons]
                  rw [ixs, List.filter_cons]
                  cases (x.2 == some j) <;> simp <;> omega
              rw [hstep (List.range q.1.1.1), List.map_cons, List.sum_cons]
              have hhead : ((List.range q.1.1.1).map fun j =>
                  if x.2 == some j then x.1 else 0).sum ≤ x.1 := by
                cases hx2 : x.2 with
                | none => simp
                | some b =>
                  have hgen2 : ∀ m : ℕ,
                      ((List.range m).map fun j =>
                        if (some b : Option ℕ) == some j then x.1 else 0).sum ≤ x.1 := by
                    intro m; induction m with
                    | zero => simp
                    | succ m ihm =>
                      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                        List.sum_singleton]
                      by_cases hbm : b = m
                      · subst hbm
                        have hz : ((List.range b).map fun j =>
                            if (some b : Option ℕ) == some j then x.1 else 0).sum = 0 := by
                          rw [List.sum_eq_zero_iff]
                          intro y hy
                          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
                          have := List.mem_range.1 hj
                          simp [beq_false_of_ne (by omega : b ≠ j)]
                        rw [hz]; simp
                      · have hne : ((some b : Option ℕ) == some m) = false := by
                          simp [beq_false_of_ne hbm]
                        rw [hne]
                        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                        exact ihm
                  exact hgen2 q.1.1.1
              omega
          exact (hgen (q.1.2.zip la)).trans (hzip_fst_sum q.1.2 la)
        have htake_sum : (((q.1.2.zip la).take i).map Prod.fst).sum ≤ q.1.2.sum := by
          rw [List.map_take]
          exact (htake_sum_le _ i).trans (hzip_fst_sum q.1.2 la)
        obtain ⟨hr1len, hr1bd, hr2len, hr2sum⟩ := hstep_bd ((q.1.2.zip la).take i) [] initL
          (fun x hx b hb => hla_le_len x.2 (List.of_mem_zip (List.mem_of_mem_take hx)).2 b hb)
          (fun x hx => List.le_sum_of_mem (List.of_mem_zip (List.mem_of_mem_take hx)).1)
          (fun _ h => by cases h) (by simp [initL]) (by omega)
        have hsum_size : (encNat (2 * q.1.2.sum)).length ≤ 4 * (encPackInV q).length + 1 := by
          have hw_enc_le : (encList encNat q.1.2).length ≤ (encPackInV q).length :=
            (length_le_encPair_right (encPair encUnary encNat) (encList encNat) q.1).trans
              (length_le_encPair_left encPackIn encPackVal q)
          have hwb : ∀ x ∈ q.1.2, x.size ≤ (encPackInV q).length := fun x hx => by
            have h1 := length_le_encList_of_mem encNat hx
            simp only [encNat_apply, Nat.size_eq_bits_len] at h1
            omega
          have hsz := Nat.size_sum_le hwb
          have hlen_sz : q.1.2.length.size ≤ (encPackInV q).length := by
            have h1 := Nat.size_le_self q.1.2.length
            have h2 := length_le_length_encList encNat q.1.2
            omega
          have h2sz : (2 * q.1.2.sum).size ≤ 2 * q.1.2.sum.size + 1 := by
            rw [Nat.two_mul]
            have := Nat.size_add_le q.1.2.sum q.1.2.sum
            omega
          simp only [encNat_apply, Nat.size_eq_bits_len]
          omega
        have hlen_r1 : (((q.1.2.zip la).take i).foldl (assignSmallStep K q.1.1.2) ([],
            initL)).1.length ≤ q.1.2.length := by
          rw [hr1len, List.length_nil, Nat.zero_add]
          simp only [List.length_take, List.length_zip]
          omega
        have henc1 := (length_encList_le encNat _ fun b hb =>
          (length_encNat_le_of_le (hr1bd b hb)).trans (by
            simp only [encNat_apply, Nat.size_eq_bits_len]
            exact (Nat.size_le_self (encPackInV q).length).trans (Nat.le_add_right _ 1))).trans
          (Nat.mul_le_mul_right _ hlen_r1)
        have henc2 := (length_encList_le encNat _ fun x hx =>
          (length_encNat_le_of_le ((List.le_sum_of_mem hx).trans hr2sum)).trans hsum_size).trans
          (by rw [hr2len])
        change (encPair (encList encNat) (encList encNat) _).length ≤ _
        rw [length_encPair]
        omega
    exact (listReverse encNat).comp hfold.fst'
  have hdp := computableInPolyTime_bestDPConfigs K
  have hmain := optionElimWithInput
    (value := fun p : (ℕ × ℕ) × List ℕ => bestDPConfigs K p.1.1 p.1.2 p.2)
    (fallback := fun p => List.replicate p.2.length 0)
    (body := fun p v =>
      let la := assignLarge K p.1.2 p.2 v.2
      let initLoads := (List.range p.1.1).map fun j => binLoadOpt j p.2 la
      ((p.2.zip la).foldl (assignSmallStep K p.1.2) ([], initLoads)).1.reverse)
    hdp hrep0 hsome
  have hT0 := hT.beq (const 0)
  refine (hT0.ite hrep0 hmain).of_enc_eq fun p => congrArg (encList encNat) ?_
  by_cases hz : p.1.2 = 0
  · rw [hz]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact packForTarget_zero_threshold K p.1.1 p.2
  · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
    cases hdp' : bestDPConfigs K p.1.1 p.1.2 p.2 with
    | none =>
      exact packForTarget_none K p.1.1 p.1.2 p.2 hdp'
    | some v =>
      rcases v with ⟨sc, cs⟩
      exact packForTarget_some K p.1.1 p.1.2 sc p.2 cs hz hdp'

private theorem computableInPolyTime_ptasMMSPartitionCore (K : ℕ) (hK : 4 ≤ K) :
    ComputableInPolyTime (ptasMMSPartitionCore K)
      (encPair encUnary (encList encNat)) (encList encNat) := by
  let encPar := encPair encUnary (encList encNat)
  let encSt := encPair (encPair encNat encNat) (encList encNat)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ((ℕ × ℕ) × List ℕ) => binarySearchStep K q.1.1 q.1.2 q.2)
      (encPair encPar encSt) encSt := by
    have hn := (fst encPar encSt).fst'
    have hw := (fst encPar encSt).snd'
    have hlo := (snd encPar encSt).fst'.fst'
    have hhi := (snd encPar encSt).fst'.snd'
    have hbest := (snd encPar encSt).snd'
    have hdone := binary_le' hhi (binary_add' hlo (const 1))
    have hmid := binary_div.comp ((binary_add' hlo hhi).prod (const 2))
    have hcand := (computableInPolyTime_packForTarget K).comp ((hn.prod hmid).prod hw)
    have hval := computableInPolyTime_minBinLoad.comp
      (((unary_to_binary.comp hn).prod hw).prod hcand)
    have hok := binary_le' (binary_mul' (const (K - 2)) hmid) (binary_mul' (const K) hval)
    have hbranch := hok.ite ((hmid.prod hhi).prod hcand) ((hlo.prod hmid).prod hbest)
    refine (hdone.ite (snd encPar encSt) hbranch).of_enc_eq fun q => congrArg encSt ?_
    unfold binarySearchStep
    dsimp only [Function.comp_apply]
    by_cases h1 : q.2.1.2 ≤ q.2.1.1 + 1
    · simp [h1]
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (K - 2) * ((q.2.1.1 + q.2.1.2) / 2) ≤
          K * minBinLoad q.1.1 q.1.2 (packForTarget K q.1.1 ((q.2.1.1 + q.2.1.2) / 2) q.1.2)
      · simp [h2]
      · simp [h2]
  have hcount : ComputableInPolyTime (fun p : ℕ × List ℕ => Nat.log 2 (p.2.sum + 1) + 2)
      encPar encUnary :=
    unary_add.comp
      ((binary_log_two.comp
        (binary_add' (binary_sum.comp (snd encUnary (encList encNat))) (const 1))).prod (const 2))
  have hinit : ComputableInPolyTime
      (fun p : ℕ × List ℕ => ((0, p.2.sum + 1), List.replicate p.2.length 0)) encPar encSt :=
    ((const 0).prod (binary_add' (binary_sum.comp (snd encUnary (encList encNat))) (const 1))).prod
      (replicate ((length_list encNat).comp (snd encUnary (encList encNat))) (const 0))
  have hB : PolyBounded (fun p : ℕ × List ℕ => (encPar p).length)
      (fun p =>
        2 * (2 * (2 * (encPar p).length + 2) + 1 + (2 * (encPar p).length + 2)) + 1 +
          p.2.length * (2 * ((encPar p).length + 1) + 1)) := by
    let sz : ℕ × List ℕ → ℕ := fun p => (encPar p).length
    have hlen_w : PolyBounded sz (fun p => p.2.length) :=
      ((length_list encNat).comp (snd encUnary (encList encNat))).polyBounded
    have hself : PolyBounded sz sz := PolyBounded.self
    have h1 : PolyBounded sz (fun p => 2 * sz p + 2) :=
      ((PolyBounded.const 2).mul hself).add (.const 2)
    have h2 : PolyBounded sz (fun p => 2 * (2 * sz p + 2) + 1 + (2 * sz p + 2)) :=
      (((PolyBounded.const 2).mul h1).add (.const 1)).add h1
    have h3 : PolyBounded sz (fun p => 2 * (sz p + 1) + 1) :=
      ((PolyBounded.const 2).mul (hself.add (.const 1))).add (.const 1)
    exact (((PolyBounded.const 2).mul h2).add (.const 1)).add (hlen_w.mul h3)
  have hiter := iterateWith (encIn := encPar) (encState := encSt) (encPar := encPar)
    (par := id) (count := fun p => Nat.log 2 (p.2.sum + 1) + 2)
    (init := fun p => ((0, p.2.sum + 1), List.replicate p.2.length 0))
    (step := fun p => binarySearchStep K p.1 p.2) id' hcount hinit hstep hB fun ⟨n, w⟩ i _ => by
      have hsum_sz : (encNat (w.sum + 1)).length ≤ 2 * (encPar (n, w)).length + 2 := by
        have hwb : ∀ x ∈ w, x.size ≤ (encPar (n, w)).length := fun x hx => by
          have h1 := length_le_encList_of_mem encNat hx
          have h2 : (encList encNat w).length ≤ (encPar (n, w)).length :=
            length_le_encPair_right encUnary (encList encNat) (n, w)
          simp only [encNat_apply, Nat.size_eq_bits_len] at h1
          omega
        have hsz := Nat.size_sum_le hwb
        have hlen_sz : w.length.size ≤ (encPar (n, w)).length := by
          have h1 := Nat.size_le_self w.length
          have h2 := length_le_length_encList encNat w
          have h3 : (encList encNat w).length ≤ (encPar (n, w)).length :=
            length_le_encPair_right encUnary (encList encNat) (n, w)
          omega
        have hadd := Nat.size_add_le w.sum 1
        simp only [encNat_apply, Nat.size_eq_bits_len]
        have : (1 : ℕ).size = 1 := by decide
        omega
      have hn_le : n ≤ (encPar (n, w)).length := by
        have h := length_le_encPair_left encUnary (encList encNat) (n, w)
        simpa only [encUnary_apply, List.length_replicate] using h
      have hst_inv : ∀ r,
          let st := (binarySearchStep K n w)^[r] ((0, w.sum + 1), List.replicate w.length 0)
          st.1.1 ≤ w.sum + 1 ∧ st.1.2 ≤ w.sum + 1 ∧
            st.2.length = w.length ∧ ∀ b ∈ st.2, b ≤ n := by
        intro r
        by_cases hp0 : n = 0
        · subst hp0
          induction r with
          | zero =>
            exact ⟨Nat.zero_le _, le_rfl, List.length_replicate,
              fun b hb => by rw [(List.mem_replicate.1 hb).2]⟩
          | succ r ihr =>
            dsimp only
            rw [Function.iterate_succ_apply']
            set st := (binarySearchStep K 0 w)^[r] ((0, w.sum + 1), List.replicate w.length 0)
            unfold binarySearchStep; dsimp only
            split_ifs with hd hok
            · exact ihr
            · have hmid_le : (st.1.1 + st.1.2) / 2 ≤ w.sum + 1 := by omega
              have hcand0 : (packForTarget K 0 ((st.1.1 + st.1.2) / 2) w).length = w.length ∧
                  ∀ b ∈ packForTarget K 0 ((st.1.1 + st.1.2) / 2) w, b ≤ 0 := by
                by_cases hm0 : (st.1.1 + st.1.2) / 2 = 0
                · rw [hm0, packForTarget_zero_threshold]; simp
                · cases hbp : bestDPConfigs K 0 ((st.1.1 + st.1.2) / 2) w with
                  | none => rw [packForTarget_none K 0 _ w hbp]; simp
                  | some q =>
                    rcases q with ⟨sc, cs⟩
                    rw [packForTarget_some K 0 _ sc w cs hm0 hbp]
                    obtain ⟨hqlen, _, _, _⟩ := bestDPConfigs_sound hbp
                    have hcsnil : cs = [] := List.eq_nil_of_length_eq_zero hqlen
                    subst hcsnil
                    have hqs : buildClassQueues K [] = List.replicate (classCount K) [] :=
                      buildClassQueues_nil K
                    have hla : ∀ (l : List ℕ) (acc : List (Option ℕ)),
                        (∀ o ∈ acc, o = none ∨ o = some 0) →
                        (l.foldl (assignLargeStep K ((st.1.1 + st.1.2) / 2))
                          (acc, List.replicate (classCount K) [])).1.length =
                            acc.length + l.length ∧
                        (∀ o ∈ (l.foldl (assignLargeStep K ((st.1.1 + st.1.2) / 2))
                          (acc, List.replicate (classCount K) [])).1, o = none ∨ o = some 0) := by
                      intro l; induction l with
                      | nil => intro acc hacc; exact ⟨by simp, hacc⟩
                      | cons x xs ihx =>
                        intro acc hacc
                        simp only [List.foldl_cons]
                        have hstep0 : assignLargeStep K ((st.1.1 + st.1.2) / 2)
                            (acc, List.replicate (classCount K) []) x =
                            ((match itemClass K ((st.1.1 + st.1.2) / 2) x with
                              | none => none | some _ => some 0) :: acc,
                             List.replicate (classCount K) []) := by
                          cases hcls : itemClass K ((st.1.1 + st.1.2) / 2) x with
                          | none => exact assignLargeStep_none K _ acc _ x hcls
                          | some c =>
                            have hget : (List.replicate (classCount K) ([] : List ℕ)).getD c [] =
                              [] := by
                              by_cases hc : c < classCount K
                              · simp [hc]
                              · exact List.getD_eq_default _ _ (by simp; omega)
                            exact assignLargeStep_some_nil K _ c acc _ x hcls hget
                        rw [hstep0]
                        have hres := ihx
                          ((match itemClass K ((st.1.1 + st.1.2) / 2) x with
                            | none => none | some _ => some 0) :: acc)
                          fun o ho => by
                            rcases List.mem_cons.1 ho with rfl | hm
                            · cases itemClass K ((st.1.1 + st.1.2) / 2) x with
                              | none => exact Or.inl rfl
                              | some _ => exact Or.inr rfl
                            · exact hacc o hm
                        exact ⟨by simp [List.length_cons] at hres ⊢; omega, hres.2⟩
                    obtain ⟨hlalen, hlabd⟩ := hla w [] (fun _ h => by cases h)
                    have hsm0 : ∀ (l : List (ℕ × Option ℕ)) (acc : List ℕ),
                        (∀ x ∈ l, x.2 = none ∨ x.2 = some 0) →
                        (∀ b ∈ acc, b = 0) →
                        (l.foldl (assignSmallStep K ((st.1.1 + st.1.2) / 2)) (acc, [])).1.length =
                          acc.length + l.length ∧
                        ∀ b ∈ (l.foldl (assignSmallStep K ((st.1.1 + st.1.2) / 2)) (acc, [])).1,
                          b = 0 := by
                      intro l; induction l with
                      | nil => intro acc _ hacc; exact ⟨by simp, hacc⟩
                      | cons x xs ihx =>
                        intro acc hl hacc
                        simp only [List.foldl_cons]
                        have hx := hl x (List.mem_cons_self ..)
                        have hstep0 : assignSmallStep K ((st.1.1 + st.1.2) / 2) (acc, []) x =
                            (0 :: acc, []) := by
                          rcases x with ⟨xw, xo⟩
                          dsimp only at hx
                          rcases hx with rfl | rfl
                          · rw [assignSmallStep_none]; simp
                          · exact assignSmallStep_some K _ 0 acc [] xw
                        rw [hstep0]
                        have hres := ihx (0 :: acc) (fun y hy => hl y (List.mem_cons_of_mem _ hy))
                          (fun b hb => by
                            rcases List.mem_cons.1 hb with rfl | hm
                            · rfl
                            · exact hacc b hm)
                        exact ⟨by simp [List.length_cons] at hres ⊢; omega, hres.2⟩
                    have hla_len' : (assignLarge K ((st.1.1 + st.1.2) / 2) w []).length =
                      w.length := by
                      rw [assignLarge_eq_foldl, hqs]
                      simpa using hlalen
                    obtain ⟨hsmlen, hsmbd⟩ :=
                      hsm0 (w.zip (assignLarge K ((st.1.1 + st.1.2) / 2) w []))
                      [] (fun x hx => hlabd x.2 (by
                        have hm := (List.of_mem_zip hx).2
                        rw [assignLarge_eq_foldl, hqs] at hm
                        exact List.mem_reverse.1 hm))
                      (fun _ h => by cases h)
                    simp only [List.range_zero, List.map_nil]
                    refine ⟨by simpa [hla_len'] using hsmlen, fun b hb => ?_⟩
                    have := hsmbd b (List.mem_reverse.1 hb); omega
              exact ⟨hmid_le, ihr.2.1, hcand0.1, hcand0.2⟩
            · dsimp only
              exact ⟨ihr.1, by omega, ihr.2.2.1, ihr.2.2.2⟩
        · obtain ⟨hle, hhi, hlen, hbd, _, _, _⟩ :=
          binarySearchStep_inv hK (by omega : 0 < n) w r
          exact ⟨hle.trans hhi, hhi, hlen, fun b hb => Nat.le_of_lt (hbd b hb)⟩
      obtain ⟨hlo_le, hhi_le, hblen, hbbd⟩ := hst_inv i
      set cur := (binarySearchStep K n w)^[i] ((0, w.sum + 1), List.replicate w.length 0)
      have hlo_sz := (length_encNat_le_of_le hlo_le).trans hsum_sz
      have hhi_sz := (length_encNat_le_of_le hhi_le).trans hsum_sz
      have hbest_sz : (encList encNat cur.2).length ≤
          w.length * (2 * ((encPar (n, w)).length + 1) + 1) := by
        have hElem : ∀ b ∈ cur.2, (encNat b).length ≤ (encPar (n, w)).length + 1 := fun b hb => by
          have h1 := length_encNat_le_of_le ((hbbd b hb).trans hn_le)
          simp only [encNat_apply, Nat.size_eq_bits_len] at h1 ⊢
          exact h1.trans ((Nat.size_le_self (encPar (n, w)).length).trans (Nat.le_add_right _ 1))
        simpa [hblen] using length_encList_le encNat cur.2 hElem
      change (encPair (encPair encNat encNat) (encList encNat) cur).length ≤ _
      simp only [length_encPair]
      omega
  exact (snd (encPair encNat encNat) (encList encNat)).comp hiter

/-- **Polynomial-time certificate for `ptasMMSPartition k`** on binary-encoded inputs for each
fixed accuracy parameter `k : ℕ`. -/
theorem computableInPolyTime_ptasMMSPartition (k : ℕ) :
    ComputableInPolyTime (ptasMMSPartition k) encMMSInput encMMSOutput := by
  have hn := fst encNat (encList encNat)
  have hw := snd encNat (encList encNat)
  have hlen := (length_list encNat).comp hw
  have hlenBin := unary_to_binary.comp hlen
  have hcond0 := hn.beq (const 0)
  have hcondTriv := bool_or' (const (decide (k ≤ 1))) (binary_lt' hlenBin hn)
  have hrep0 : ComputableInPolyTime (fun a : ℕ × List ℕ => List.replicate a.2.length 0)
      encMMSInput encMMSOutput := replicate hlen (const 0)
  by_cases hk : k ≤ 1
  · have htriv_eq : ∀ a : ℕ × List ℕ, ptasMMSPartition k a =
        if a.1 == 0 then [] else List.replicate a.2.length 0 := fun a => by
      unfold ptasMMSPartition
      by_cases h0 : (a.1 == 0) = true
      · rw [ite_eq_left h0, ite_eq_left h0]
      · rw [ite_eq_right h0, ite_eq_right h0]
        simp [hk]
    refine (hcond0.ite (const []) hrep0).of_enc_eq fun a => congrArg encMMSOutput (htriv_eq a)
  · have hK : 4 ≤ 2 * k := by omega
    have hminU : ComputableInPolyTime (fun a : ℕ × List ℕ => min a.1 a.2.length)
        encMMSInput encUnary := by
      have h := binary_min_unary' hlen hn
      exact h.of_enc_eq fun a => congrArg encUnary (Nat.min_comm _ _)
    have hcore := (computableInPolyTime_ptasMMSPartitionCore (2 * k) hK).comp (hminU.prod hw)
    unfold ptasMMSPartition
    exact hcond0.ite (const []) (hcondTriv.ite hrep0 hcore)

/-- **Proposition `prop:ptas` (`main.tex:486-491`, Woeginger 1997)**: the max-min fair allocation
(identical machine covering) problem admits a genuine `Cslib` polynomial-time approximation
scheme. -/
theorem maxMinPartitionProblem_ptas : maxMinPartitionProblem.PTAS := fun k hk =>
  ⟨ptasMMSPartition k, computableInPolyTime_ptasMMSPartition k, ptasMMSPartition_spec k hk⟩

end PTASPolyTime

section MMSBridge

/-- Bridge from `ptasMMSPartition` to `mmsValue` in `Defs.lean`: for any integer-valued additive
valuation `W` of agent `i` represented by `w : List ℕ`, `ptasMMSPartition k (n, w)` yields a
complete `(1 - 1 / k)`-`MMS` partition for agent `i`. -/
theorem ptasMMSPartition_mms_guarantee {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (w : List ℕ) (W : AdditiveValuation n w.length ℝ) (i : Fin n)
    (hW : ∀ g : Fin w.length, W.weight i g = (w[g.val] : ℝ)) :
    let s := ptasMMSPartition k (n, w)
    ∃ (hs_len : s.length = w.length) (hs_bd : ∀ b ∈ s, b < n),
      let assign : Fin w.length → Fin n := fun g =>
        ⟨s[g.val]'(hs_len.symm ▸ g.isLt), hs_bd _ (List.getElem_mem _)⟩
      IsApproxMMSPartition W hn (1 - 1 / (k : ℝ)) i (BundleAllocation.ofAssignment assign) := by
  intro s
  have hspec := ptasMMSPartition_spec k hk (n, w)
  rcases hspec.1 with ⟨h0, _⟩ | ⟨_, hs_len, hs_bd⟩
  · omega
  refine ⟨hs_len, hs_bd, ?_⟩
  let assign : Fin w.length → Fin n := fun g =>
    ⟨s[g.val]'(hs_len.symm ▸ g.isLt), hs_bd _ (List.getElem_mem _)⟩
  rw [isApproxMMSPartition_iff]
  refine ⟨BundleAllocation.isComplete_ofAssignment assign, fun j => ?_⟩
  rw [bundleVal_ofAssignment_eq_binLoad w s hs_len hs_bd W i hW j]
  obtain ⟨P, hP⟩ := exists_isMMSPartition W hn i
  obtain ⟨hPcomp, hPmms⟩ := (isMMSPartition_iff W hn i P).1 hP
  -- Convert the exact MMS partition `P` into a feasible list assignment `sP`.
  let owner (g : Fin w.length) : Fin n := (hPcomp g).choose
  have howner : ∀ g : Fin w.length, g ∈ P.bundle (owner g) := fun g => (hPcomp g).choose_spec
  let sP : List ℕ := (List.range w.length).map fun idx =>
    if h : idx < w.length then (owner ⟨idx, h⟩).val else 0
  have hsP_len : sP.length = w.length := by simp [sP]
  have hsP_bd : ∀ b ∈ sP, b < n := by
    intro b hb
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.1 hb
    have hlt := List.mem_range.1 hidx
    simp only [dite_eq_left hlt]
    exact (owner ⟨idx, hlt⟩).isLt
  have hP_eq : BundleAllocation.ofAssignment (fun g : Fin w.length =>
      ⟨sP[g.val]'(hsP_len.symm ▸ g.isLt), hsP_bd _ (List.getElem_mem _)⟩) = P := by
    ext r g
    simp only [BundleAllocation.mem_ofAssignment, Fin.ext_iff, sP, List.getElem_map,
      List.getElem_range, dite_eq_left g.isLt]
    constructor
    · intro heq
      have hfin : owner g = r := Fin.ext heq
      exact hfin ▸ howner g
    · intro hmem
      exact congrArg Fin.val (P.eq_of_mem_bundle (howner g) hmem)
  have hval_P : ∀ r : Fin n, W.bundleVal i (P.bundle r) = (binLoad r.val w sP : ℝ) := fun r => by
    rw [← hP_eq]
    exact bundleVal_ofAssignment_eq_binLoad w sP hsP_len hsP_bd W i hW r
  -- `mmsValue W hn i ≤ minBinLoad n w sP` (as reals).
  have hmms_le_sP : mmsValue W hn i ≤ (minBinLoad n w sP : ℝ) := by
    by_cases hlt : w.length < n
    · -- Fewer items than bins: some bin of `P` is empty, so `mmsValue = 0`.
      have hex_emp : ∃ r : Fin n, P.bundle r = ∅ := by
        by_contra hall
        push Not at hall
        have hge1 : ∀ r : Fin n, 1 ≤ (P.bundle r).card := fun r =>
          Finset.card_pos.2 (hall r)
        have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n)) P.bundle :=
          fun a _ b _ hab => P.pairwiseDisjoint hab
        have hsum : ∑ r : Fin n, (P.bundle r).card = w.length := by
          rw [← Finset.card_biUnion hdisj]
          have huniv := BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.1 hPcomp
          simpa [BundleAllocation.allocatedGoods] using congrArg Finset.card huniv
        have hsum_ge : n ≤ ∑ r : Fin n, (P.bundle r).card := by
          calc
            n = ∑ _r : Fin n, 1 := by simp
            _ ≤ ∑ r : Fin n, (P.bundle r).card := Finset.sum_le_sum fun r _ => hge1 r
        omega
      obtain ⟨r₀, hr₀⟩ := hex_emp
      have h0 := hPmms r₀
      rw [hr₀, W.bundleVal_empty] at h0
      exact h0.trans (Nat.cast_nonneg _)
    · obtain ⟨r₀, hr₀lt, hr₀⟩ := minBinLoad_exists_bin hn (by omega : n ≤ w.length) sP
      rw [hr₀, ← hval_P ⟨r₀, hr₀lt⟩]
      exact hPmms ⟨r₀, hr₀lt⟩
  have happrox := hspec.2 sP (Or.inr ⟨hn, hsP_len, hsP_bd⟩)
  change (k - 1) * minBinLoad n w sP ≤ k * minBinLoad n w s at happrox
  have hmin_le_j : minBinLoad n w s ≤ binLoad j.val w s := minBinLoad_le hn w s j.isLt
  have happrox_real : ((k - 1 : ℕ) : ℝ) * (minBinLoad n w sP : ℝ) ≤
      (k : ℝ) * (binLoad j.val w s : ℝ) := by
    exact_mod_cast happrox.trans (Nat.mul_le_mul_left k hmin_le_j)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsub_eq : (1 - 1 / (k : ℝ)) * (k : ℝ) = ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    field_simp [hk_pos.ne']
  have h1 : ((k - 1 : ℕ) : ℝ) * mmsValue W hn i ≤ (k : ℝ) * (binLoad j.val w s : ℝ) :=
    (mul_le_mul_of_nonneg_left hmms_le_sP (Nat.cast_nonneg _)).trans happrox_real
  have h2 : (1 - 1 / (k : ℝ)) * mmsValue W hn i * (k : ℝ) ≤
      (binLoad j.val w s : ℝ) * (k : ℝ) := by
    calc
      (1 - 1 / (k : ℝ)) * mmsValue W hn i * (k : ℝ)
          = ((1 - 1 / (k : ℝ)) * (k : ℝ)) * mmsValue W hn i := by ring
      _ = ((k - 1 : ℕ) : ℝ) * mmsValue W hn i := by rw [hsub_eq]
      _ ≤ (k : ℝ) * (binLoad j.val w s : ℝ) := h1
      _ = (binLoad j.val w s : ℝ) * (k : ℝ) := by ring
  exact le_of_mul_le_mul_right h2 hk_pos

end MMSBridge

end Papers.arxiv_2409_01963
