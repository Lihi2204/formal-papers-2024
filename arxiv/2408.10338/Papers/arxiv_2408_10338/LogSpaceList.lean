module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Samir Datta, Salman Faris, Asif
   Khan, "Revisiting Tree Canonization using polynomials", arXiv:2408.10338,
   https://arxiv.org/abs/2408.10338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph.VertexColors
public import Papers.arxiv_2408_10338.LogSpaceStream

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# LogSpace Random Access for Framed Lists and Encoded Graphs

This module builds on `LogSpaceStream` to provide:

1. **Framed-list random access in logarithmic space**:
   `listLength_inSpace`, `listFrameOffset_inSpace`, `listElemEncLen_inSpace`, and
   `listGetD_computableInLogSpace` (streaming `(l a).getD idx d` directly onto the output tape
   without buffering the element).
2. **LogSpace graph and colored-graph accessors on `Cslib.Complexity.Graph` and
   `encColoredGraph`**:
   `graphVertices_computableInLogSpace`, `graphEdges_computableInLogSpace`,
   `graphVertsLen_inSpace`, `graphEdgesLen_inSpace`, `graphVertGetD_computableInLogSpace`,
   `graphEdgeGetD_computableInLogSpace`, `graphSameVert_inSpace`, `graphIsFirstVert_inSpace`,
   `graphFirstVertIdx_inSpace`, `graphAdjIdx_inSpace`, and
   `coloredGraphColorAtIdx_computableInLogSpace`.
-/

public section

namespace Papers.arxiv_2408_10338

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.Complexity

/-- Log-length bound for `encPair`: `log₂ |encPair a b| ≤ 2 |a| + log₂ |b| + 2`. -/
theorem log2_encPair_le {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) (p : α × β) :
    Nat.log2 (encPair encA encB p).length ≤
      2 * (encA p.1).length + Nat.log2 (encB p.2).length + 2 := by
  rw [length_encPair]
  have := log2_add_le_aux (2 * (encA p.1).length + 1) (encB p.2).length
  omega

/-- Any `ComputableInLogSpace` function whose input log-length and output length are both dominated
by `S` belongs to `ComputableInSpace` with budget `S`. -/
theorem computableInLogSpace_to_inSpace {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} {S : α → ℕ}
    (hf : ComputableInLogSpace f encA encB)
    (hlog : (fun a => Nat.log2 (encA a).length) ≼ S)
    (hout : (fun a => (encB (f a)).length) ≼ S) :
    ComputableInSpace f encA encB S := by
  obtain ⟨t, c, htm⟩ := hf
  obtain ⟨c1, hc1⟩ := hlog
  obtain ⟨c2, hc2⟩ := hout
  exact ⟨t, c * (c1 + 1) + c2,
    htm.mono (fun _ => le_rfl) fun a => by
      have h1 : Nat.log2 (encA a).length ≤ c1 * (S a + 1) := hc1 a
      have hmul : c * (Nat.log2 (encA a).length + 1) ≤ c * (c1 * (S a + 1) + 1) :=
        Nat.mul_le_mul_left c (by omega)
      nlinarith,
    fun a => by
      have h2 : (encB (f a)).length ≤ c2 * (S a + 1) := hc2 a
      exact h2.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))⟩

/-! ### Part 1: LogSpace Framed-List Random Access -/

/-- Starting bit offset of frame `idx` in an `encList`-encoded list `l`. -/
def listFrameOffset {α : Type*} (enc : α ↪ List Bool) (l : List α) (idx : ℕ) : ℕ :=
  ((l.take idx).map fun x => 2 * (enc x).length + 1).sum

private theorem listFrameOffset_eq_length_take {α : Type} (enc : α ↪ List Bool)
    (l : List α) (idx : ℕ) :
    listFrameOffset enc l idx = (encList enc (l.take idx)).length := by
  simp [listFrameOffset, encList, Function.comp_def]

private theorem listFrameOffset_length {α : Type} (enc : α ↪ List Bool) (l : List α) :
    listFrameOffset enc l l.length = (encList enc l).length := by
  rw [listFrameOffset_eq_length_take, List.take_length]

private theorem listFrameOffset_le_length {α : Type} (enc : α ↪ List Bool)
    (l : List α) (idx : ℕ) :
    listFrameOffset enc l idx ≤ (encList enc l).length := by
  rw [listFrameOffset_eq_length_take]
  exact length_encList_take_le enc l idx

private theorem listFrameOffset_succ {α : Type} (enc : α ↪ List Bool)
    (l : List α) {k : ℕ} (hk : k < l.length) :
    listFrameOffset enc l (k + 1) = listFrameOffset enc l k + (2 * (enc l[k]).length + 1) := by
  simp only [listFrameOffset, List.take_succ_eq_append_getElem hk, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]

private theorem encList_split_at {α : Type} (enc : α ↪ List Bool)
    (l : List α) {k : ℕ} (hk : k < l.length) :
    encList enc l =
      encList enc (l.take k) ++ frame (enc l[k]) ++ encList enc (l.drop (k + 1)) := by
  have h := List.take_append_drop k l
  rw [List.drop_eq_getElem_cons hk] at h
  conv_lhs => rw [← h]
  rw [encList_append, encList_cons, List.append_assoc]

private theorem encList_getElem?_two_mul {α : Type} (enc : α ↪ List Bool)
    (l : List α) {k j : ℕ} (hk : k < l.length) (hj : j < (enc l[k]).length) :
    (encList enc l)[listFrameOffset enc l k + 2 * j]? = some true := by
  rw [encList_split_at enc l hk, List.append_assoc,
    List.getElem?_append_right (by rw [← listFrameOffset_eq_length_take]; omega),
    ← listFrameOffset_eq_length_take, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [length_frame]; omega), getElem?_frame_two_mul hj]

private theorem encList_getElem?_two_mul_add_one {α : Type} (enc : α ↪ List Bool)
    (l : List α) {k j : ℕ} (hk : k < l.length) (hj : j < (enc l[k]).length) :
    (encList enc l)[listFrameOffset enc l k + 2 * j + 1]? = (enc l[k])[j]? := by
  rw [encList_split_at enc l hk, List.append_assoc,
    List.getElem?_append_right (by rw [← listFrameOffset_eq_length_take]; omega),
    ← listFrameOffset_eq_length_take,
    show listFrameOffset enc l k + 2 * j + 1 - listFrameOffset enc l k = 2 * j + 1 by omega,
    List.getElem?_append_left (by rw [length_frame]; omega), getElem?_frame_two_mul_add_one hj]

private theorem encList_getElem?_end {α : Type} (enc : α ↪ List Bool)
    (l : List α) {k : ℕ} (hk : k < l.length) :
    (encList enc l)[listFrameOffset enc l k + 2 * (enc l[k]).length]? = some false := by
  rw [encList_split_at enc l hk, List.append_assoc,
    List.getElem?_append_right (by rw [← listFrameOffset_eq_length_take]; omega),
    ← listFrameOffset_eq_length_take, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [length_frame]; omega), getElem?_frame_two_mul_length]

private def scanFrameStep (w : List Bool) (st : ℕ × ℕ) : Option (ℕ × ℕ) :=
  match w[st.1]? with
  | some true => some (st.1 + 2, st.2)
  | some false => some (st.1 + 1, st.2 + 1)
  | none => none

private def scanFrameTargetStep (w : List Bool) (target : ℕ) (st : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if st.2 < target then scanFrameStep w st else none

private def scanFrameInv {α : Type} (enc : α ↪ List Bool) (l : List α) (target : ℕ)
    (m : ℕ) (st : ℕ × ℕ) : Prop :=
  ∃ k ≤ min target l.length,
    if hk : k < min target l.length then
      ∃ j ≤ (enc (l[k]'(by omega))).length,
        st = (listFrameOffset enc l k + 2 * j, k) ∧ m = (encList enc l).length + 1 - st.1
    else
      st = (listFrameOffset enc l k, k) ∧ m = (encList enc l).length + 1 - st.1

private theorem scanFrameInv_zero {α : Type} (enc : α ↪ List Bool) (l : List α) (target : ℕ) :
    ∃ m, scanFrameInv enc l target m (0, 0) := by
  refine ⟨(encList enc l).length + 1, 0, Nat.zero_le _, ?_⟩
  split_ifs with h0
  · exact ⟨0, Nat.zero_le _, by simp [listFrameOffset], rfl⟩
  · exact ⟨by simp [listFrameOffset], rfl⟩

private theorem scanFrameInv_bounds {α : Type} (enc : α ↪ List Bool) (l : List α)
    (target m : ℕ) {st : ℕ × ℕ} (h : scanFrameInv enc l target m st) :
    st.1 ≤ (encList enc l).length ∧ st.2 ≤ (encList enc l).length := by
  obtain ⟨k, hk_le, hcase⟩ := h
  have hk_len : k ≤ l.length := hk_le.trans (Nat.min_le_right _ _)
  have hl_le : l.length ≤ (encList enc l).length := length_le_length_encList enc l
  split_ifs at hcase with hk_lt
  · obtain ⟨j, hj_le, rfl, _⟩ := hcase
    have hk' : k < l.length := by omega
    have hsucc := listFrameOffset_succ enc l hk'
    have hle := listFrameOffset_le_length enc l (k + 1)
    omega
  · obtain ⟨rfl, _⟩ := hcase
    exact ⟨listFrameOffset_le_length enc l k, hk_len.trans hl_le⟩

private theorem scanFrameInv_round {α : Type} (enc : α ↪ List Bool) (l : List α)
    (target m : ℕ) {st st' : ℕ × ℕ} (h : scanFrameInv enc l target m st)
    (hstep : scanFrameTargetStep (encList enc l) target st = some st') :
    ∃ m' < m, scanFrameInv enc l target m' st' := by
  obtain ⟨k, hk_le, hcase⟩ := h
  split_ifs at hcase with hk_lt
  · obtain ⟨j, hj_le, rfl, hm⟩ := hcase
    have hk' : k < l.length := by omega
    have hkt : k < target := by omega
    have hsucc := listFrameOffset_succ enc l hk'
    have hle_next := listFrameOffset_le_length enc l (k + 1)
    rcases lt_or_eq_of_le hj_le with hj_lt | rfl
    · have hbit := encList_getElem?_two_mul enc l hk' hj_lt
      simp only [scanFrameTargetStep, hkt, ↓reduceIte, scanFrameStep, hbit,
        Option.some.injEq] at hstep
      subst hstep
      refine ⟨(encList enc l).length + 1 - (listFrameOffset enc l k + 2 * j + 2), by omega,
        k, hk_le, ?_⟩
      rw [dite_eq_left_of_eq_true (eq_true hk_lt)]
      exact ⟨j + 1, by omega, Prod.ext (by omega) rfl, rfl⟩
    · have hbit := encList_getElem?_end enc l hk'
      simp only [scanFrameTargetStep, hkt, ↓reduceIte, scanFrameStep, hbit,
        Option.some.injEq] at hstep
      subst hstep
      refine ⟨(encList enc l).length + 1 - (listFrameOffset enc l k + 2 * (enc l[k]).length + 1),
        by omega, k + 1, by omega, ?_⟩
      split_ifs with hlt2
      · refine ⟨0, Nat.zero_le _, ?_, rfl⟩
        simp [hsucc, Nat.add_assoc]
      · exact ⟨by simp [hsucc, Nat.add_assoc], rfl⟩
  · obtain ⟨rfl, _⟩ := hcase
    have hkeq : k = min target l.length := by omega
    by_cases hkt : k < target
    · have hkl : k = l.length := by omega
      have hnone : (encList enc l)[listFrameOffset enc l k]? = none := by
        rw [hkl, listFrameOffset_length]
        exact List.getElem?_eq_none le_rfl
      simp [scanFrameTargetStep, hkt, scanFrameStep, hnone] at hstep
    · simp [scanFrameTargetStep, hkt] at hstep

private theorem scanFrameInv_stop {α : Type} (enc : α ↪ List Bool) (l : List α)
    (target m : ℕ) {st : ℕ × ℕ} (h : scanFrameInv enc l target m st)
    (hstop : scanFrameTargetStep (encList enc l) target st = none) :
    st = (listFrameOffset enc l (min target l.length), min target l.length) := by
  obtain ⟨k, hk_le, hcase⟩ := h
  split_ifs at hcase with hk_lt
  · obtain ⟨j, hj_le, rfl, _⟩ := hcase
    have hk' : k < l.length := by omega
    have hkt : k < target := by omega
    rcases lt_or_eq_of_le hj_le with hj_lt | rfl
    · have hbit := encList_getElem?_two_mul enc l hk' hj_lt
      simp [scanFrameTargetStep, hkt, scanFrameStep, hbit] at hstop
    · have hbit := encList_getElem?_end enc l hk'
      simp [scanFrameTargetStep, hkt, scanFrameStep, hbit] at hstop
  · obtain ⟨rfl, _⟩ := hcase
    have hkeq : k = min target l.length := by omega
    rw [hkeq]

/-- Computing `(listFrameOffset encB (l a) (min idx (l a).length), min idx (l a).length)` for a
logspace-computable framed list `l` uses space `O(|idx| + log |a|)`. -/
theorem listScanFrames_inSpace {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {l : α → List β} (hl : ComputableInLogSpace l encA (encList encB)) :
    ComputableInSpace
      (fun p : ℕ × α =>
        (listFrameOffset encB (l p.2) (min p.1 (l p.2).length), min p.1 (l p.2).length))
      (encPair encNat encA) (encPair encNat encNat)
      fun p => (encNat p.1).length + Nat.log2 (encA p.2).length := by
  have hbits : ComputableInLogSpace (fun p : ℕ × α => encList encB (l p.2))
      (encPair encNat encA) encBits :=
    hl.encoding_comp.comp' (ComputableInLogSpace.snd encNat encA)
  have hget := bitsGetElem_inSpace hbits
  let step : (ℕ × ℕ) × (ℕ × α) → Option (ℕ × ℕ) := fun q =>
    scanFrameTargetStep (encList encB (l q.2.2)) q.2.1 q.1
  have hstep : ComputableInSpace step (encPair (encPair encNat encNat) (encPair encNat encA))
      (encOption (encPair encNat encNat))
      fun q => (encPair encNat encNat q.1).length +
        ((encNat q.2.1).length + Nat.log2 (encA q.2.2).length) := by
    have hlogQ : (fun q : (ℕ × ℕ) × (ℕ × α) =>
        Nat.log2 (encPair (encPair encNat encNat) (encPair encNat encA) q).length) ≼
        fun q => (encPair encNat encNat q.1).length +
          ((encNat q.2.1).length + Nat.log2 (encA q.2.2).length) :=
      ⟨4, fun q => by
        have h1 := log2_encPair_le (encPair encNat encNat) (encPair encNat encA) q
        have h2 := log2_encPair_le encNat encA q.2
        dsimp only; omega⟩
    have hreg : ComputableInSpace (fun q : (ℕ × ℕ) × (ℕ × α) => q.1)
        (encPair (encPair encNat encNat) (encPair encNat encA)) (encPair encNat encNat)
        fun q => (encPair encNat encNat q.1).length +
          ((encNat q.2.1).length + Nat.log2 (encA q.2.2).length) :=
      computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogQ
        ⟨1, fun _ => by dsimp only; omega⟩
    have hpos := fst' hreg
    have hcur := snd' hreg
    have htarget : ComputableInSpace (fun q : (ℕ × ℕ) × (ℕ × α) => q.2.1)
        (encPair (encPair encNat encNat) (encPair encNat encA)) encNat
        fun q => (encPair encNat encNat q.1).length +
          ((encNat q.2.1).length + Nat.log2 (encA q.2.2).length) :=
      computableInLogSpace_to_inSpace
        ((ComputableInLogSpace.fst encNat encA).comp' (ComputableInLogSpace.snd _ _)) hlogQ
        ⟨1, fun _ => by dsimp only; omega⟩
    have hbit : ComputableInSpace
        (fun q : (ℕ × ℕ) × (ℕ × α) => (encList encB (l q.2.2))[q.1.1]?)
        (encPair (encPair encNat encNat) (encPair encNat encA)) (encOption encBool)
        fun q => (encPair encNat encNat q.1).length +
          ((encNat q.2.1).length + Nat.log2 (encA q.2.2).length) :=
      (hget.comp_logSpace_context
        (f := fun q : (ℕ × ℕ) × (ℕ × α) => (q.1.1, q.2))
        (S := fun p => 3 * ((encNat p.1).length + Nat.log2 (encA p.2).length) + 2)
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.fst encNat encNat).comp' (ComputableInLogSpace.fst _ _))
          (ComputableInLogSpace.snd _ _))
        ⟨1, fun q => by
          have h2 := log2_encPair_le encNat encA q.2
          dsimp only
          simp only [length_encPair] at h2 ⊢
          omega⟩
        (fun p => by have h2 := log2_encPair_le encNat encA p; omega)).weaken
        ⟨4, fun _ => by dsimp only; omega⟩
    have hcaseBit : ComputableInSpace (fun q : (ℕ × ℕ) × (ℕ × α) =>
          match (encList encB (l q.2.2))[q.1.1]? with
          | some true => some (q.1.1 + 2, q.1.2)
          | some false => some (q.1.1 + 1, q.1.2 + 1)
          | none => none)
        (encPair (encPair encNat encNat) (encPair encNat encA)) (encOption (encPair encNat encNat))
        fun q => (encPair encNat encNat q.1).length +
          ((encNat q.2.1).length + Nat.log2 (encA q.2.2).length) := by
      have hisSome := budget_optionIsSome hbit
      have hval := budget_optionGetD false hbit
      refine (budget_ite hisSome
        (budget_ite hval
          (budget_optionSome (budget_prod (budget_natSucc (budget_natSucc hpos)) hcur))
          (budget_optionSome (budget_prod (budget_natSucc hpos) (budget_natSucc hcur))))
        (budget_const none)).of_enc_eq fun q => ?_
      cases (encList encB (l q.2.2))[q.1.1]? with
      | none => simp
      | some b => cases b <;> simp
    refine (budget_ite (budget_natLt hcur htarget) hcaseBit (budget_const none)).of_enc_eq
      fun q => ?_
    simp only [step, scanFrameTargetStep, scanFrameStep]
    by_cases h : q.1.2 < q.2.1 <;> simp [h]
  obtain ⟨C, hC⟩ := log2_enc_length_le_of_logSpace hl
  have hloop := ComputableInSpace.loopWith_of_invariant
    (Inv := fun (p : ℕ × α) m st => scanFrameInv encB (l p.2) p.1 m st)
    (step := step)
    (init := fun _ : ℕ × α => (0, 0))
    (f := fun p : ℕ × α =>
      (listFrameOffset encB (l p.2) (min p.1 (l p.2).length), min p.1 (l p.2).length))
    (S := fun p => (encNat p.1).length + Nat.log2 (encA p.2).length)
    (B := fun p => (4 * C + 4) * ((encNat p.1).length + Nat.log2 (encA p.2).length + 1))
    (budget_const (0, 0)) hstep
    (fun p => scanFrameInv_zero encB (l p.2) p.1)
    (fun p m st st' hinv hst => scanFrameInv_round encB (l p.2) p.1 m hinv hst)
    (fun p m st hinv hstop => scanFrameInv_stop encB (l p.2) p.1 m hinv hstop)
    (fun p m st hinv => by
      obtain ⟨h1, h2⟩ := scanFrameInv_bounds encB (l p.2) p.1 m hinv
      have hlen1 : (encNat st.1).length ≤ (encNat (encList encB (l p.2)).length).length :=
        length_encNat_mono h1
      have hlen2 : (encNat st.2).length ≤ (encNat (encList encB (l p.2)).length).length :=
        length_encNat_mono h2
      have hbd := hC p.2
      simp only [length_encPair]
      nlinarith)
  exact hloop.weaken ⟨4 * C + 12, fun p => by
    have hlog : Nat.log2 (encPair encNat encA p).length ≤
        2 * (encNat p.1).length + 1 + Nat.log2 (encA p.2).length + 1 := by
      rw [length_encPair]
      exact log2_add_le_aux _ _
    dsimp only
    nlinarith⟩

/-- The length `(l a).length` of a logspace-computable framed list is computable in logarithmic
space. -/
theorem listLength_inSpace {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {l : α → List β} (hl : ComputableInLogSpace l encA (encList encB)) :
    ComputableInSpace (fun a => (l a).length) encA encNat
      fun a => Nat.log2 (encA a).length := by
  have hlenBits : ComputableInSpace (fun a => (encList encB (l a)).length) encA encNat
      fun a => Nat.log2 (encA a).length := by
    have hlog := computableInLogSpace_bitsLength.comp' hl.encoding_comp
    obtain ⟨C, hC⟩ := log2_enc_length_le_of_logSpace hl
    exact hlog.inSpace_of_length_log ⟨C, hC⟩
  have hscan : ComputableInSpace
      (fun p : ℕ × α => min p.1 (l p.2).length) (encPair encNat encA) encNat
      fun p => (encNat p.1).length + Nat.log2 (encA p.2).length :=
    snd' (listScanFrames_inSpace hl)
  have hbind := ComputableInSpace.bindWith (Sg := fun a => Nat.log2 (encA a).length) hlenBits hscan
  refine (hbind.of_enc_eq fun a => ?_).weaken ⟨4, fun a => by dsimp only; omega⟩
  have hle : (l a).length ≤ (encList encB (l a)).length := length_le_length_encList encB (l a)
  simp [Nat.min_eq_right hle]

/-- Starting bit offset `listFrameOffset encB (l a) (min idx (l a).length)` in context form. -/
theorem listFrameOffset_inSpace {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {l : α → List β} (hl : ComputableInLogSpace l encA (encList encB)) :
    ComputableInSpace (fun p : ℕ × α => listFrameOffset encB (l p.2) (min p.1 (l p.2).length))
      (encPair encNat encA) encNat
      fun p => (encNat p.1).length + Nat.log2 (encA p.2).length :=
  fst' (listScanFrames_inSpace hl)

/-- Encoded bit-length of the `idx`-th element of `l a` (`0` if `idx ≥ (l a).length`), in
context form. -/
theorem listElemEncLen_inSpace {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {l : α → List β} (hl : ComputableInLogSpace l encA (encList encB)) :
    ComputableInSpace
      (fun p : ℕ × α => if h : p.1 < (l p.2).length then (encB (l p.2)[p.1]).length else 0)
      (encPair encNat encA) encNat
      fun p => (encNat p.1).length + Nat.log2 (encA p.2).length := by
  have hbits : ComputableInLogSpace (fun p : ℕ × α => encList encB (l p.2))
      (encPair encNat encA) encBits :=
    hl.encoding_comp.comp' (ComputableInLogSpace.snd encNat encA)
  have hget := bitsGetElem_inSpace hbits
  let step : (ℕ × ℕ) × (ℕ × α) → Option (ℕ × ℕ) := fun q =>
    if (encList encB (l q.2.2))[q.1.1 + 2 * q.1.2]? == some true then
      some (q.1.1, q.1.2 + 1)
    else none
  have hstep : ComputableInSpace step (encPair (encPair encNat encNat) (encPair encNat encA))
      (encOption (encPair encNat encNat))
      fun q => (encPair encNat encNat q.1).length +
        ((encNat q.2.1).length + Nat.log2 (encA q.2.2).length) := by
    have hlogQ : (fun q : (ℕ × ℕ) × (ℕ × α) =>
        Nat.log2 (encPair (encPair encNat encNat) (encPair encNat encA) q).length) ≼
        fun q => (encPair encNat encNat q.1).length +
          ((encNat q.2.1).length + Nat.log2 (encA q.2.2).length) :=
      ⟨4, fun q => by
        have h1 := log2_encPair_le (encPair encNat encNat) (encPair encNat encA) q
        have h2 := log2_encPair_le encNat encA q.2
        dsimp only; omega⟩
    have hreg : ComputableInSpace (fun q : (ℕ × ℕ) × (ℕ × α) => q.1)
        (encPair (encPair encNat encNat) (encPair encNat encA)) (encPair encNat encNat)
        fun q => (encPair encNat encNat q.1).length +
          ((encNat q.2.1).length + Nat.log2 (encA q.2.2).length) :=
      computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogQ
        ⟨1, fun _ => by dsimp only; omega⟩
    have hpos := fst' hreg
    have hj := snd' hreg
    have hidxBit := budget_natAdd hpos (budget_natMul (budget_const 2) hj)
    have hbit : ComputableInSpace
        (fun q : (ℕ × ℕ) × (ℕ × α) => (encList encB (l q.2.2))[q.1.1 + 2 * q.1.2]?)
        (encPair (encPair encNat encNat) (encPair encNat encA)) (encOption encBool)
        fun q => (encPair encNat encNat q.1).length +
          ((encNat q.2.1).length + Nat.log2 (encA q.2.2).length) :=
      (ComputableInSpace.bindWith
        (Sg := fun q => (encPair encNat encNat q.1).length +
          ((encNat q.2.1).length + Nat.log2 (encA q.2.2).length)) hidxBit
        ((hget.comp_logSpace_context
          (f := fun r : ℕ × ((ℕ × ℕ) × (ℕ × α)) => (r.1, r.2.2))
          (S := fun q => 4 * ((encPair encNat encNat q.1).length +
            ((encNat q.2.1).length + Nat.log2 (encA q.2.2).length)) + 4)
          (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
            ((ComputableInLogSpace.snd _ _).comp' (ComputableInLogSpace.snd _ _)))
          ⟨1, fun r => by
            have h2 := log2_encPair_le encNat encA r.2.2
            dsimp only; omega⟩
          (fun q => by
            have h1 := log2_encPair_le (encPair encNat encNat) (encPair encNat encA) q
            have h2 := log2_encPair_le encNat encA q.2
            omega)).weaken ⟨5, fun _ => by dsimp only; omega⟩)).weaken
        ⟨12, fun q => by
          have h1 := log2_encPair_le (encPair encNat encNat) (encPair encNat encA) q
          have h2 := log2_encPair_le encNat encA q.2
          dsimp only; omega⟩
    have hisTrue : ComputableInSpace
        (fun q : (ℕ × ℕ) × (ℕ × α) =>
          (encList encB (l q.2.2))[q.1.1 + 2 * q.1.2]? == some true)
        (encPair (encPair encNat encNat) (encPair encNat encA)) encBool
        fun q => (encPair encNat encNat q.1).length +
          ((encNat q.2.1).length + Nat.log2 (encA q.2.2).length) :=
      budget_finite (encC := encBool) (fun o : Option Bool => o == some true) hbit
    refine (budget_ite hisTrue
      (budget_optionSome (budget_prod hpos (budget_natSucc hj)))
      (budget_const none)).of_enc_eq fun _ => rfl
  obtain ⟨C, hC⟩ := log2_enc_length_le_of_logSpace hl
  let targetLen (p : ℕ × α) : ℕ :=
    if h : p.1 < (l p.2).length then (encB (l p.2)[p.1]).length else 0
  let initPos (p : ℕ × α) : ℕ := listFrameOffset encB (l p.2) (min p.1 (l p.2).length)
  have hloop := ComputableInSpace.loopWith
    (fun (p : ℕ × α) j => (initPos p, j)) targetLen
    (budget_prod (listFrameOffset_inSpace hl) (budget_const 0)) hstep
    (fun _ => rfl)
    (fun p j hj => by
      dsimp only [targetLen, initPos, step] at hj ⊢
      by_cases hp : p.1 < (l p.2).length
      · simp only [hp, ↓reduceDIte] at hj
        have hmin : min p.1 (l p.2).length = p.1 := Nat.min_eq_left hp.le
        rw [hmin, encList_getElem?_two_mul encB (l p.2) hp hj]
        simp
      · simp only [hp, ↓reduceDIte] at hj
        omega)
    (fun p => by
      dsimp only [targetLen, initPos, step]
      by_cases hp : p.1 < (l p.2).length
      · simp only [hp, ↓reduceDIte]
        have hmin : min p.1 (l p.2).length = p.1 := Nat.min_eq_left hp.le
        rw [hmin, encList_getElem?_end encB (l p.2) hp]
        simp
      · simp only [hp, ↓reduceDIte]
        have hmin : min p.1 (l p.2).length = (l p.2).length := Nat.min_eq_right (by omega)
        rw [hmin, listFrameOffset_length, Nat.mul_zero, Nat.add_zero, List.getElem?_eq_none le_rfl]
        rfl)
    (B := fun p => (4 * C + 4) * ((encNat p.1).length + Nat.log2 (encA p.2).length + 1))
    (fun p j hj => by
      have hpos_le : initPos p ≤ (encList encB (l p.2)).length :=
        listFrameOffset_le_length encB (l p.2) _
      have hj_le : j ≤ (encList encB (l p.2)).length := by
        refine hj.trans ?_
        dsimp only [targetLen]
        split_ifs with hp
        · have h1 := length_le_encList_of_mem encB (List.getElem_mem hp)
          omega
        · exact Nat.zero_le _
      have hlen1 := length_encNat_mono hpos_le
      have hlen2 := length_encNat_mono hj_le
      have hbd := hC p.2
      simp only [length_encPair]
      nlinarith)
  exact (snd' hloop).weaken ⟨4 * C + 12, fun p => by
    have hlog : Nat.log2 (encPair encNat encA p).length ≤
        2 * (encNat p.1).length + 1 + Nat.log2 (encA p.2).length + 1 := by
      rw [length_encPair]
      exact log2_add_le_aux _ _
    dsimp only
    nlinarith⟩

/-- **Random access into a logspace-computable framed list**: `(l a).getD idx d` is computable in
logarithmic space (streaming its bits directly without buffering the element). -/
theorem listGetD_computableInLogSpace {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {l : α → List β} (d : β)
    (hl : ComputableInLogSpace l encA (encList encB)) :
    ComputableInLogSpace (fun p : ℕ × α => (l p.2).getD p.1 d)
      (encPair encNat encA) encB := by
  have hlenL := listLength_inSpace hl
  have hlt := natLt_bound_computableInLogSpace hlenL
  let P : ℕ × α → Prop := fun p => decide (p.1 < (l p.2).length) = true
  let encSub : Subtype P ↪ List Bool :=
    (Function.Embedding.subtype P).trans (encPair encNat encA)
  have hP_le : ∀ p, P p → (encNat p.1).length ≤ (encNat (l p.2).length).length := fun p hp =>
    length_encNat_mono (Nat.le_of_lt (of_decide_eq_true hp))
  have hposSub : ComputableInSpace
      (fun x : Subtype P => listFrameOffset encB (l x.1.2) (min x.1.1 (l x.1.2).length))
      encSub encNat fun x => Nat.log2 (encSub x).length :=
    inSpace_restrict_of_encNat_le hlenL (listFrameOffset_inSpace hl) hP_le
  have hlenSub : ComputableInSpace
      (fun x : Subtype P =>
        if h : x.1.1 < (l x.1.2).length then (encB (l x.1.2)[x.1.1]).length else 0)
      encSub encNat fun x => Nat.log2 (encSub x).length :=
    inSpace_restrict_of_encNat_le hlenL (listElemEncLen_inSpace hl) hP_le
  have hbitsSub : ComputableInLogSpace (fun x : Subtype P => encList encB (l x.1.2))
      encSub encBits :=
    (hl.encoding_comp.comp' (ComputableInLogSpace.snd encNat encA)).restrict P
  obtain ⟨cpos, hcpos⟩ := hposSub.length_le
  obtain ⟨clen, hclen⟩ := hlenSub.length_le
  let elLen (x : Subtype P) : ℕ :=
    if h : x.1.1 < (l x.1.2).length then (encB (l x.1.2)[x.1.1]).length else 0
  have hbitAt : ComputableInLogSpace
      (fun q : ℕ × Subtype P =>
        let pos := listFrameOffset encB (l q.2.1.2) (min q.2.1.1 (l q.2.1.2).length)
        let idx := if q.1 < elLen q.2 then pos + 2 * q.1 + 1 else 0
        match (encList encB (l q.2.1.2))[idx]? with
        | some b => [b]
        | none => [])
      (encPair encNat encSub) encBits := by
    have hidxQ : ComputableInLogSpace
        (fun q : ℕ × Subtype P =>
          let pos := listFrameOffset encB (l q.2.1.2) (min q.2.1.1 (l q.2.1.2).length)
          if q.1 < elLen q.2 then pos + 2 * q.1 + 1 else 0)
        (encPair encNat encSub) encNat := by
      let Q : ℕ × Subtype P → Bool := fun q => decide (q.1 < elLen q.2)
      have hQ : ComputableInLogSpace Q (encPair encNat encSub) encBool :=
        natLt_bound_computableInLogSpace hlenSub
      have hpos_sp : ComputableInSpace
          (fun q : ℕ × Subtype P =>
            listFrameOffset encB (l q.2.1.2) (min q.2.1.1 (l q.2.1.2).length))
          (encPair encNat encSub) encNat
          fun q => (encNat q.1).length + Nat.log2 (encSub q.2).length :=
        (hposSub.computableInLogSpace.comp'
          (ComputableInLogSpace.snd encNat encSub)).inSpace_context
          ⟨cpos, fun q => by have := hcpos q.2; dsimp only; nlinarith⟩
      have hk_sp : ComputableInSpace (fun q : ℕ × Subtype P => q.1)
          (encPair encNat encSub) encNat
          fun q => (encNat q.1).length + Nat.log2 (encSub q.2).length :=
        (ComputableInLogSpace.fst encNat encSub).inSpace_context
          ⟨1, fun _ => by dsimp only; omega⟩
      have hraw := budget_natSucc (budget_natAdd hpos_sp (budget_natMul (budget_const 2) hk_sp))
      have htrue : ComputableInLogSpace
          ((fun q : ℕ × Subtype P =>
            listFrameOffset encB (l q.2.1.2) (min q.2.1.1 (l q.2.1.2).length) + 2 * q.1 + 1) ∘
            Subtype.val)
          ((Function.Embedding.subtype (fun q => Q q = true)).trans (encPair encNat encSub))
          encNat :=
        (inSpace_restrict_of_encNat_le hlenSub hraw (pred := fun q => Q q = true)
          fun q hq => length_encNat_mono (of_decide_eq_true hq).le).computableInLogSpace
      refine (ComputableInLogSpace.ite_subtype hQ htrue
        ((ComputableInLogSpace.const 0).restrict _)).congr_fun fun q => ?_
      by_cases h : q.1 < elLen q.2 <;> simp [Q, h]
    have hgetBit : ComputableInLogSpace
        (fun q : ℕ × Subtype P =>
          let pos := listFrameOffset encB (l q.2.1.2) (min q.2.1.1 (l q.2.1.2).length)
          (encList encB (l q.2.1.2))[if q.1 < elLen q.2 then pos + 2 * q.1 + 1 else 0]?)
        (encPair encNat encSub) (encOption encBool) :=
      computableInLogSpace_bitsGetElem?.comp'
        (ComputableInLogSpace.pair
          (hbitsSub.comp' (ComputableInLogSpace.snd encNat encSub)) hidxQ)
    exact (ComputableInLogSpace.of_tail
      (f := fun o : Option Bool => match o with | some b => [b] | none => [])
      (encIn := encOption encBool) (encOut := encBits) fun o => by cases o <;> simp).comp' hgetBit
  have hstream : ComputableInLogSpace
      ((fun p : ℕ × α => (l p.2).getD p.1 d) ∘ Subtype.val) encSub encB := by
    refine (flatMapRange_computableInLogSpace hlenSub hbitAt).congr fun x => ?_
    have hx : x.1.1 < (l x.1.2).length := of_decide_eq_true x.2
    have hmin : min x.1.1 (l x.1.2).length = x.1.1 := Nat.min_eq_left hx.le
    simp only [Function.comp_apply, elLen, hx, ↓reduceDIte, hmin, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hx, Option.getD_some]
    set w := encB (l x.1.2)[x.1.1]
    have htake : ∀ m (hm : m ≤ w.length),
        (List.range m).flatMap (fun k =>
          match (encList encB (l x.1.2))[
              if k < w.length then listFrameOffset encB (l x.1.2) x.1.1 + 2 * k + 1 else 0]? with
          | some b => [b]
          | none => []) = w.take m := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [List.range_succ, List.flatMap_append, ih (by omega), List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
        have hlt : m < w.length := by omega
        simp only [hlt, ↓reduceIte]
        rw [encList_getElem?_two_mul_add_one encB (l x.1.2) hx hlt,
          List.getElem?_eq_getElem hlt, List.take_succ_eq_append_getElem hlt]
    exact ((htake w.length le_rfl).trans List.take_length).symm
  refine (ComputableInLogSpace.ite_subtype hlt hstream
    ((ComputableInLogSpace.const d).restrict _)).congr_fun fun p => ?_
  by_cases hp : p.1 < (l p.2).length
  · simp [hp]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hp)]

/-! ### Part 2: LogSpace Accessors for `Cslib.Complexity.Graph` and `encColoredGraph` -/

/-- Extracting `G.vertices` from `encGraph G` is computable in logarithmic space. -/
theorem graphVertices_computableInLogSpace :
    ComputableInLogSpace Graph.vertices encGraph (encList encNat) :=
  ComputableInLogSpace.of_unframe fun G => by
    simp [encGraph_apply, encGraphFields, encPair_apply]

/-- Extracting `G.edges` from `encGraph G` is computable in logarithmic space. -/
theorem graphEdges_computableInLogSpace :
    ComputableInLogSpace Graph.edges encGraph (encList (encPair encNat encNat)) :=
  ComputableInLogSpace.of_dropFrame fun G => by
    simp [encGraph_apply, encGraphFields, encPair_apply]

/-- The number of declared vertices `G.vertices.length` is computable in logarithmic space. -/
theorem graphVertsLen_inSpace :
    ComputableInSpace (fun G : Graph => G.vertices.length) encGraph encNat
      fun G => Nat.log2 (encGraph G).length :=
  listLength_inSpace graphVertices_computableInLogSpace

/-- The number of declared edges `G.edges.length` is computable in logarithmic space. -/
theorem graphEdgesLen_inSpace :
    ComputableInSpace (fun G : Graph => G.edges.length) encGraph encNat
      fun G => Nat.log2 (encGraph G).length :=
  listLength_inSpace graphEdges_computableInLogSpace

/-- Reading the `i`-th vertex identifier `G.vertices.getD i 0` is computable in logarithmic
space. -/
theorem graphVertGetD_computableInLogSpace :
    ComputableInLogSpace (fun p : ℕ × Graph => p.2.vertices.getD p.1 0)
      (encPair encNat encGraph) encNat :=
  listGetD_computableInLogSpace 0 graphVertices_computableInLogSpace

/-- Reading the `e`-th edge `G.edges.getD e (0, 0)` is computable in logarithmic space. -/
theorem graphEdgeGetD_computableInLogSpace :
    ComputableInLogSpace (fun p : ℕ × Graph => p.2.edges.getD p.1 (0, 0))
      (encPair encNat encGraph) (encPair encNat encNat) :=
  listGetD_computableInLogSpace (0, 0) graphEdges_computableInLogSpace

/-- Comparing two vertex identifiers `G.vertices.getD i 0 = G.vertices.getD j 0` in context form
uses space `O(|(i, j)| + log |G|)` regardless of the bit-width of the vertex identifiers. -/
theorem graphSameVert_inSpace :
    ComputableInSpace (fun p : (ℕ × ℕ) × Graph =>
        decide (p.2.vertices.getD p.1.1 0 = p.2.vertices.getD p.1.2 0))
      (encPair (encPair encNat encNat) encGraph) encBool
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length := by
  have h1 : ComputableInLogSpace (fun p : (ℕ × ℕ) × Graph => encNat (p.2.vertices.getD p.1.1 0))
      (encPair (encPair encNat encNat) encGraph) encBits :=
    graphVertGetD_computableInLogSpace.encoding_comp.comp'
      (ComputableInLogSpace.pair
        ((ComputableInLogSpace.fst encNat encNat).comp' (ComputableInLogSpace.fst _ encGraph))
        (ComputableInLogSpace.snd _ encGraph))
  have h2 : ComputableInLogSpace (fun p : (ℕ × ℕ) × Graph => encNat (p.2.vertices.getD p.1.2 0))
      (encPair (encPair encNat encNat) encGraph) encBits :=
    graphVertGetD_computableInLogSpace.encoding_comp.comp'
      (ComputableInLogSpace.pair
        ((ComputableInLogSpace.snd encNat encNat).comp' (ComputableInLogSpace.fst _ encGraph))
        (ComputableInLogSpace.snd _ encGraph))
  have heq : ComputableInLogSpace
      (fun p : (ℕ × ℕ) × Graph => decide (p.2.vertices.getD p.1.1 0 = p.2.vertices.getD p.1.2 0))
      (encPair (encPair encNat encNat) encGraph) encBool :=
    (eqBits_computableInLogSpace h1 h2).congr_fun fun p => by
      simp only [encNat.injective.eq_iff]
  exact heq.inSpace_context ⟨1, fun _ => by simp⟩

/-- Whether `i` is the first occurrence of `G.vertices[i]` in `G.vertices`. -/
def graphIsFirstVert (G : Graph) (i : ℕ) : Bool :=
  decide (i < G.vertices.length) &&
    !(List.range i).any fun j => decide (G.vertices.getD j 0 = G.vertices.getD i 0)

theorem graphIsFirstVert_eq_true_iff (G : Graph) (i : ℕ) :
    graphIsFirstVert G i = true ↔
      ∃ hi : i < G.vertices.length, ∀ j < i, G.vertices.getD j 0 ≠ G.vertices[i] := by
  simp only [graphIsFirstVert, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.any_eq_false, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hi, hall⟩
    exact ⟨hi, fun j hj => by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hall j hj⟩
  · rintro ⟨hi, hall⟩
    exact ⟨hi, fun j hj => by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hall j hj⟩

/-- Testing `graphIsFirstVert G i` in context form uses space `O(|i| + log |G|)`. -/
theorem graphIsFirstVert_inSpace :
    ComputableInSpace (fun p : ℕ × Graph => graphIsFirstVert p.2 p.1)
      (encPair encNat encGraph) encBool
      fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length := by
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hi : ComputableInSpace (fun p : ℕ × Graph => p.1) (encPair encNat encGraph) encNat
      fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length :=
    (ComputableInLogSpace.fst encNat encGraph).inSpace_context ⟨1, fun _ => by dsimp only; omega⟩
  have hvlen : ComputableInSpace (fun p : ℕ × Graph => p.2.vertices.length)
      (encPair encNat encGraph) encNat
      fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length :=
    (graphVertsLen_inSpace.computableInLogSpace.comp'
      (ComputableInLogSpace.snd encNat encGraph)).inSpace_context
      ⟨cv, fun p => by have := hcv p.2; dsimp only; nlinarith⟩
  have hpred : ComputableInSpace
      (fun q : ℕ × (ℕ × Graph) =>
        decide (q.2.2.vertices.getD q.1 0 = q.2.2.vertices.getD q.2.1 0))
      (encPair encNat (encPair encNat encGraph)) encBool
      fun q => (encNat q.1).length + ((encNat q.2.1).length + Nat.log2 (encGraph q.2.2).length) :=
    (graphSameVert_inSpace.comp_logSpace_context
      (f := fun q : ℕ × (ℕ × Graph) => ((q.1, q.2.1), q.2.2))
      (S := fun p => 2 * (encNat p.1).length + Nat.log2 (encGraph p.2).length + 2)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.fst encNat encGraph).comp' (ComputableInLogSpace.snd _ _)))
        ((ComputableInLogSpace.snd encNat encGraph).comp' (ComputableInLogSpace.snd _ _)))
      ⟨3, fun q => by simp only [length_encPair]; omega⟩
      (fun p => by
        rw [length_encPair]
        have := log2_add_le_aux (2 * (encNat p.1).length + 1) (encGraph p.2).length
        omega)).weaken ⟨4, fun _ => by dsimp only; omega⟩
  have hany : ComputableInSpace
      (fun p : ℕ × Graph =>
        (List.range p.1).any fun j => decide (p.2.vertices.getD j 0 = p.2.vertices.getD p.1 0))
      (encPair encNat encGraph) encBool
      fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length :=
    (ComputableInSpace.anyWith hi hpred).weaken ⟨4, fun p => by
      have hlog := log2_encPair_le encNat encGraph p
      dsimp only; omega⟩
  exact (budget_boolAnd (budget_natLt hi hvlen)
    (budget_finite (encC := encBool) Bool.not hany)).of_enc_eq fun p => by
      simp [graphIsFirstVert]

/-- Smallest index `j ≤ i` with `G.vertices.getD j 0 = G.vertices.getD i 0`. -/
def graphFirstVertIdx (G : Graph) (i : ℕ) : ℕ :=
  ((List.range (i + 1)).find? fun j => decide (G.vertices.getD j 0 = G.vertices.getD i 0)).getD i

private theorem idxOf_getElem_le {α : Type*} [BEq α] [LawfulBEq α] (l : List α) {i : ℕ}
    (hi : i < l.length) : l.idxOf l[i] ≤ i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp [List.idxOf_cons_self]
    | succ i =>
      simp only [List.getElem_cons_succ, List.idxOf_cons]
      split_ifs
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (ih (by simpa using hi))

theorem graphFirstVertIdx_eq_idxOf (G : Graph) {i : ℕ} (hi : i < G.vertices.length) :
    graphFirstVertIdx G i = G.vertices.idxOf G.vertices[i] := by
  have hmem : G.vertices[i] ∈ G.vertices := List.getElem_mem hi
  have hidx_lt : G.vertices.idxOf G.vertices[i] < G.vertices.length :=
    List.idxOf_lt_length_of_mem hmem
  have hidx_le : G.vertices.idxOf G.vertices[i] ≤ i := idxOf_getElem_le G.vertices hi
  have hfind : ((List.range (i + 1)).find? fun j =>
      decide (G.vertices.getD j 0 = G.vertices.getD i 0)) =
      some (G.vertices.idxOf G.vertices[i]) := by
    refine List.find?_eq_some_iff_getElem.mpr ⟨?_, G.vertices.idxOf G.vertices[i], by simp; omega,
      by simp, fun k hk => ?_⟩
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hidx_lt, List.getElem_idxOf hidx_lt]
    · have hk_lt : k < G.vertices.length := by omega
      have hne : G.vertices[k] ≠ G.vertices[i] := fun heq => by
        have hle := idxOf_getElem_le G.vertices hk_lt
        rw [heq] at hle
        omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hk_lt, hne]
  simp only [graphFirstVertIdx, hfind, Option.getD_some]

private def graphFirstVertIdxStep (q : ℕ × (ℕ × Graph)) : Option ℕ :=
  if decide (q.1 < q.2.1) &&
      !decide (q.2.2.vertices.getD q.1 0 = q.2.2.vertices.getD q.2.1 0) then
    some (q.1 + 1)
  else none

private theorem graphFirstVertIdxStep_inSpace :
    ComputableInSpace graphFirstVertIdxStep (encPair encNat (encPair encNat encGraph))
      (encOption encNat)
      fun q => (encNat q.1).length + ((encNat q.2.1).length +
        Nat.log2 (encGraph q.2.2).length) := by
  have hlogQ : (fun q : ℕ × (ℕ × Graph) =>
      Nat.log2 (encPair encNat (encPair encNat encGraph) q).length) ≼
      fun q => (encNat q.1).length + ((encNat q.2.1).length + Nat.log2 (encGraph q.2.2).length) :=
    ⟨4, fun q => by
      have h1 := log2_encPair_le encNat (encPair encNat encGraph) q
      have h2 := log2_encPair_le encNat encGraph q.2
      dsimp only; omega⟩
  have hj : ComputableInSpace (fun q : ℕ × (ℕ × Graph) => q.1)
      (encPair encNat (encPair encNat encGraph)) encNat
      fun q => (encNat q.1).length + ((encNat q.2.1).length + Nat.log2 (encGraph q.2.2).length) :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogQ
      ⟨1, fun _ => by dsimp only; omega⟩
  have hi : ComputableInSpace (fun q : ℕ × (ℕ × Graph) => q.2.1)
      (encPair encNat (encPair encNat encGraph)) encNat
      fun q => (encNat q.1).length + ((encNat q.2.1).length + Nat.log2 (encGraph q.2.2).length) :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.fst encNat encGraph).comp' (ComputableInLogSpace.snd _ _)) hlogQ
      ⟨1, fun _ => by dsimp only; omega⟩
  have hsame : ComputableInSpace
      (fun q : ℕ × (ℕ × Graph) =>
        decide (q.2.2.vertices.getD q.1 0 = q.2.2.vertices.getD q.2.1 0))
      (encPair encNat (encPair encNat encGraph)) encBool
      fun q => (encNat q.1).length + ((encNat q.2.1).length + Nat.log2 (encGraph q.2.2).length) :=
    (graphSameVert_inSpace.comp_logSpace_context
      (f := fun q : ℕ × (ℕ × Graph) => ((q.1, q.2.1), q.2.2))
      (S := fun p => 2 * (encNat p.1).length + Nat.log2 (encGraph p.2).length + 2)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.fst encNat encGraph).comp' (ComputableInLogSpace.snd _ _)))
        ((ComputableInLogSpace.snd encNat encGraph).comp' (ComputableInLogSpace.snd _ _)))
      ⟨3, fun q => by simp only [length_encPair]; omega⟩
      (fun p => log2_encPair_le encNat encGraph p)).weaken ⟨4, fun _ => by dsimp only; omega⟩
  have hcond := budget_boolAnd (budget_natLt hj hi)
    (budget_finite (encC := encBool) Bool.not hsame)
  refine (budget_ite hcond (budget_optionSome (budget_natSucc hj))
    (budget_const none)).of_enc_eq fun q => ?_
  unfold graphFirstVertIdxStep
  by_cases h1 : q.1 < q.2.1 <;> simp [h1]

private theorem graphFirstVertIdx_spec (p : ℕ × Graph) :
    graphFirstVertIdx p.2 p.1 ≤ p.1 ∧
    (∀ j < graphFirstVertIdx p.2 p.1,
      p.2.vertices.getD j 0 ≠ p.2.vertices.getD p.1 0) ∧
    p.2.vertices.getD (graphFirstVertIdx p.2 p.1) 0 = p.2.vertices.getD p.1 0 := by
  have hex : ∃ j ∈ List.range (p.1 + 1),
      decide (p.2.vertices.getD j 0 = p.2.vertices.getD p.1 0) = true :=
    ⟨p.1, List.mem_range.mpr (Nat.lt_succ_self _), decide_eq_true rfl⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hval : graphFirstVertIdx p.2 p.1 = k := by
    simp only [graphFirstVertIdx, hk, Option.getD_some]
  rw [hval]
  obtain ⟨hpred, idx, hidx, hget, hmin⟩ := List.find?_eq_some_iff_getElem.mp hk
  simp only [List.length_range, List.getElem_range] at hidx hget hmin
  subst hget
  exact ⟨by omega, fun j hj => by simpa using hmin j hj, of_decide_eq_true hpred⟩

/-- Computing `graphFirstVertIdx G i` in context form uses space `O(|i| + log |G|)`. -/
theorem graphFirstVertIdx_inSpace :
    ComputableInSpace (fun p : ℕ × Graph => graphFirstVertIdx p.2 p.1)
      (encPair encNat encGraph) encNat
      fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length := by
  have hinit : ComputableInSpace (fun _ : ℕ × Graph => (0 : ℕ))
      (encPair encNat encGraph) encNat
      fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length :=
    budget_const 0
  have hloop := ComputableInSpace.loopWith
    (encA := encPair encNat encGraph) (encR := encNat)
    (S := fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length)
    (fun (_ : ℕ × Graph) j => j)
    (fun p => graphFirstVertIdx p.2 p.1)
    hinit graphFirstVertIdxStep_inSpace (fun _ => rfl)
    (fun p j hj => by
      have hs := graphFirstVertIdx_spec p
      have hlt : j < p.1 := lt_of_lt_of_le hj hs.1
      have hne := hs.2.1 j hj
      simp only [graphFirstVertIdxStep, decide_eq_true hlt, decide_eq_false hne, Bool.not_false,
        Bool.and_true, ↓reduceIte])
    (fun p => by
      have hs := graphFirstVertIdx_spec p
      simp only [graphFirstVertIdxStep, hs.2.2, decide_true, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte])
    (B := fun p => 2 * (encNat p.1).length + Nat.log2 (encGraph p.2).length)
    (fun p j hj => by
      have hle : j ≤ p.1 := hj.trans (graphFirstVertIdx_spec p).1
      have hlen := length_encNat_mono hle
      dsimp only
      omega)
  exact hloop.weaken ⟨6, fun p => by
    have hlog := log2_encPair_le encNat encGraph p
    dsimp only
    omega⟩

/-- Adjacency predicate on vertex-list indices `i, j` of `G : Cslib.Complexity.Graph`. -/
def graphAdjIdx (G : Graph) (i j : ℕ) : Bool :=
  decide (i < G.vertices.length) && decide (j < G.vertices.length) &&
    decide (G.vertices.getD i 0 ≠ G.vertices.getD j 0) &&
    (List.range G.edges.length).any fun e =>
      let p := G.edges.getD e (0, 0)
      (decide (p.1 = G.vertices.getD i 0) && decide (p.2 = G.vertices.getD j 0)) ||
      (decide (p.1 = G.vertices.getD j 0) && decide (p.2 = G.vertices.getD i 0))

theorem graphAdjIdx_eq_true_iff (G : Graph) {i j : ℕ}
    (hi : i < G.vertices.length) (hj : j < G.vertices.length) :
    graphAdjIdx G i j = true ↔ G.toSimpleGraph.Adj G.vertices[i] G.vertices[j] := by
  rw [Graph.toSimpleGraph_adj]
  simp only [graphAdjIdx, hi, hj, decide_true, Bool.true_and, Bool.and_eq_true,
    decide_eq_true_eq, List.any_eq_true, List.mem_range, Bool.or_eq_true,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some]
  constructor
  · rintro ⟨hne, e, he, hpair⟩
    refine ⟨hne, ?_⟩
    rw [List.getElem?_eq_getElem he, Option.getD_some] at hpair
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      have : (G.vertices[i], G.vertices[j]) = G.edges[e] := Prod.ext h1.symm h2.symm
      rw [this]
      exact List.getElem_mem he
    · right
      have : (G.vertices[j], G.vertices[i]) = G.edges[e] := Prod.ext h1.symm h2.symm
      rw [this]
      exact List.getElem_mem he
  · rintro ⟨hne, hmem | hmem⟩
    · obtain ⟨e, he, hget⟩ := List.getElem_of_mem hmem
      refine ⟨hne, e, he, Or.inl ?_⟩
      rw [List.getElem?_eq_getElem he, Option.getD_some, hget]
      exact ⟨rfl, rfl⟩
    · obtain ⟨e, he, hget⟩ := List.getElem_of_mem hmem
      refine ⟨hne, e, he, Or.inr ?_⟩
      rw [List.getElem?_eq_getElem he, Option.getD_some, hget]
      exact ⟨rfl, rfl⟩

/-- Testing adjacency `graphAdjIdx G i j` in context form uses space `O(|(i, j)| + log |G|)`. -/
theorem graphAdjIdx_inSpace :
    ComputableInSpace (fun p : (ℕ × ℕ) × Graph => graphAdjIdx p.2 p.1.1 p.1.2)
      (encPair (encPair encNat encNat) encGraph) encBool
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length := by
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  obtain ⟨ce, hce⟩ := graphEdgesLen_inSpace.length_le
  have hij := (ComputableInLogSpace.fst (encPair encNat encNat) encGraph).inSpace_context
    ⟨1, fun _ => by dsimp only; omega⟩
  have hi := fst' hij
  have hj := snd' hij
  have hvlen : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => p.2.vertices.length)
      (encPair (encPair encNat encNat) encGraph) encNat
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length :=
    (graphVertsLen_inSpace.computableInLogSpace.comp'
      (ComputableInLogSpace.snd _ encGraph)).inSpace_context
      ⟨cv, fun p => by have := hcv p.2; dsimp only; nlinarith⟩
  have helen : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => p.2.edges.length)
      (encPair (encPair encNat encNat) encGraph) encNat
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length :=
    (graphEdgesLen_inSpace.computableInLogSpace.comp'
      (ComputableInLogSpace.snd _ encGraph)).inSpace_context
      ⟨ce, fun p => by have := hce p.2; dsimp only; nlinarith⟩
  let encQ := encPair encNat (encPair (encPair encNat encNat) encGraph)
  have hedge1 : ComputableInLogSpace
      (fun q : ℕ × ((ℕ × ℕ) × Graph) => encNat (q.2.2.edges.getD q.1 (0, 0)).1) encQ encBits :=
    ((ComputableInLogSpace.fst encNat encNat).comp'
      (graphEdgeGetD_computableInLogSpace.comp'
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.snd _ encGraph).comp' (ComputableInLogSpace.snd _ _))))
    ).encoding_comp
  have hedge2 : ComputableInLogSpace
      (fun q : ℕ × ((ℕ × ℕ) × Graph) => encNat (q.2.2.edges.getD q.1 (0, 0)).2) encQ encBits :=
    ((ComputableInLogSpace.snd encNat encNat).comp'
      (graphEdgeGetD_computableInLogSpace.comp'
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.snd _ encGraph).comp' (ComputableInLogSpace.snd _ _))))
    ).encoding_comp
  have hvi : ComputableInLogSpace
      (fun q : ℕ × ((ℕ × ℕ) × Graph) => encNat (q.2.2.vertices.getD q.2.1.1 0)) encQ encBits :=
    (graphVertGetD_computableInLogSpace.comp'
      (ComputableInLogSpace.pair
        ((ComputableInLogSpace.fst encNat encNat).comp'
          ((ComputableInLogSpace.fst _ encGraph).comp' (ComputableInLogSpace.snd _ _)))
        ((ComputableInLogSpace.snd _ encGraph).comp' (ComputableInLogSpace.snd _ _)))
    ).encoding_comp
  have hvj : ComputableInLogSpace
      (fun q : ℕ × ((ℕ × ℕ) × Graph) => encNat (q.2.2.vertices.getD q.2.1.2 0)) encQ encBits :=
    (graphVertGetD_computableInLogSpace.comp'
      (ComputableInLogSpace.pair
        ((ComputableInLogSpace.snd encNat encNat).comp'
          ((ComputableInLogSpace.fst _ encGraph).comp' (ComputableInLogSpace.snd _ _)))
        ((ComputableInLogSpace.snd _ encGraph).comp' (ComputableInLogSpace.snd _ _)))
    ).encoding_comp
  have hweakenLog : ∀ {f : ℕ × ((ℕ × ℕ) × Graph) → Bool},
      ComputableInLogSpace f encQ encBool →
      ComputableInSpace f encQ encBool fun q => (encNat q.1).length +
        ((encPair encNat encNat q.2.1).length + Nat.log2 (encGraph q.2.2).length) := by
    intro f hf
    exact computableInLogSpace_to_inSpace hf
      ⟨4, fun q => by
        have h1 := log2_encPair_le encNat (encPair (encPair encNat encNat) encGraph) q
        have h2 := log2_encPair_le (encPair encNat encNat) encGraph q.2
        dsimp only [encQ]; omega⟩
      ⟨1, fun _ => by simp⟩
  have heq1i := hweakenLog (eqBits_computableInLogSpace hedge1 hvi)
  have heq2j := hweakenLog (eqBits_computableInLogSpace hedge2 hvj)
  have heq1j := hweakenLog (eqBits_computableInLogSpace hedge1 hvj)
  have heq2i := hweakenLog (eqBits_computableInLogSpace hedge2 hvi)
  have hedgeMatch : ComputableInSpace
      (fun q : ℕ × ((ℕ × ℕ) × Graph) =>
        let p := q.2.2.edges.getD q.1 (0, 0)
        (decide (p.1 = q.2.2.vertices.getD q.2.1.1 0) &&
          decide (p.2 = q.2.2.vertices.getD q.2.1.2 0)) ||
        (decide (p.1 = q.2.2.vertices.getD q.2.1.2 0) &&
          decide (p.2 = q.2.2.vertices.getD q.2.1.1 0)))
      encQ encBool
      fun q => (encNat q.1).length +
        ((encPair encNat encNat q.2.1).length + Nat.log2 (encGraph q.2.2).length) :=
    (budget_boolOr (budget_boolAnd heq1i heq2j) (budget_boolAnd heq1j heq2i)).of_enc_eq fun q => by
      simp only [encNat.injective.eq_iff]
  have hany : ComputableInSpace
      (fun p : (ℕ × ℕ) × Graph =>
        (List.range p.2.edges.length).any fun e =>
          let ed := p.2.edges.getD e (0, 0)
          (decide (ed.1 = p.2.vertices.getD p.1.1 0) &&
            decide (ed.2 = p.2.vertices.getD p.1.2 0)) ||
          (decide (ed.1 = p.2.vertices.getD p.1.2 0) &&
            decide (ed.2 = p.2.vertices.getD p.1.1 0)))
      (encPair (encPair encNat encNat) encGraph) encBool
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length :=
    (ComputableInSpace.anyWith helen hedgeMatch).weaken ⟨4, fun p => by
      have hlog := log2_encPair_le (encPair encNat encNat) encGraph p
      dsimp only; omega⟩
  have hne : ComputableInSpace
      (fun p : (ℕ × ℕ) × Graph => decide (p.2.vertices.getD p.1.1 0 ≠ p.2.vertices.getD p.1.2 0))
      (encPair (encPair encNat encNat) encGraph) encBool
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length :=
    (budget_finite (encC := encBool) Bool.not graphSameVert_inSpace).of_enc_eq fun _ => rfl
  exact (budget_boolAnd (budget_boolAnd (budget_boolAnd (budget_natLt hi hvlen)
    (budget_natLt hj hvlen)) hne) hany).of_enc_eq fun _ => rfl

/-- Reading `colorOf G cs G.vertices[i]` (returned as `cs.getD (graphFirstVertIdx G i) 0` when
`i < G.vertices.length`, and `0` otherwise) is computable in logarithmic space on
`encColoredGraph`. -/
theorem coloredGraphColorAtIdx_computableInLogSpace :
    ComputableInLogSpace
      (fun p : ℕ × (Graph × List ℕ) =>
        if p.1 < p.2.1.vertices.length then p.2.2.getD (graphFirstVertIdx p.2.1 p.1) 0 else 0)
      (encPair encNat encColoredGraph) encNat := by
  have hcs : ComputableInLogSpace (fun c : Graph × List ℕ => c.2) encColoredGraph (encList encNat)
    :=
    ComputableInLogSpace.snd encGraph (encList encNat)
  have hget := listGetD_computableInLogSpace 0 hcs
  have hlogG (c : Graph × List ℕ) :
      Nat.log2 (encGraph c.1).length ≤ Nat.log2 (encColoredGraph c).length :=
    nat_log2_mono (by simp [encColoredGraph]; omega)
  have hvlen : ComputableInSpace (fun c : Graph × List ℕ => c.1.vertices.length)
      encColoredGraph encNat fun c => Nat.log2 (encColoredGraph c).length := by
    have h := (graphVertsLen_inSpace.computableInLogSpace.comp'
      (ComputableInLogSpace.fst encGraph (encList encNat)))
    obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
    exact h.inSpace_of_length_log ⟨cv, fun c => by
      have h1 := hcv c.1
      have h2 := hlogG c
      nlinarith⟩
  let P : ℕ × (Graph × List ℕ) → Bool := fun p => decide (p.1 < p.2.1.vertices.length)
  have hP : ComputableInLogSpace P (encPair encNat encColoredGraph) encBool :=
    natLt_bound_computableInLogSpace hvlen
  have hfirst_sp : ComputableInSpace
      (fun p : ℕ × (Graph × List ℕ) => graphFirstVertIdx p.2.1 p.1)
      (encPair encNat encColoredGraph) encNat
      fun p => (encNat p.1).length + Nat.log2 (encColoredGraph p.2).length :=
    (graphFirstVertIdx_inSpace.comp_logSpace_context
      (f := fun p : ℕ × (Graph × List ℕ) => (p.1, p.2.1))
      (S := fun c => Nat.log2 (encColoredGraph c).length)
      (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
        ((ComputableInLogSpace.fst encGraph (encList encNat)).comp'
          (ComputableInLogSpace.snd _ _)))
      ⟨1, fun p => by have := hlogG p.2; dsimp only; omega⟩
      (fun _ => le_rfl)).weaken ⟨2, fun _ => by dsimp only; omega⟩
  have hfirstSub : ComputableInLogSpace
      ((fun p : ℕ × (Graph × List ℕ) => graphFirstVertIdx p.2.1 p.1) ∘ Subtype.val)
      ((Function.Embedding.subtype (fun p => P p = true)).trans (encPair encNat encColoredGraph))
      encNat :=
    (inSpace_restrict_of_encNat_le hvlen hfirst_sp (pred := fun p => P p = true)
      fun p hp => length_encNat_mono (of_decide_eq_true hp).le).computableInLogSpace
  have htrue : ComputableInLogSpace
      ((fun p : ℕ × (Graph × List ℕ) => p.2.2.getD (graphFirstVertIdx p.2.1 p.1) 0) ∘ Subtype.val)
      ((Function.Embedding.subtype (fun p => P p = true)).trans (encPair encNat encColoredGraph))
      encNat :=
    hget.comp' (ComputableInLogSpace.pair hfirstSub
      ((ComputableInLogSpace.snd encNat encColoredGraph).restrict _))
  refine (ComputableInLogSpace.ite_subtype hP htrue
    ((ComputableInLogSpace.const 0).restrict _)).congr_fun fun p => ?_
  by_cases h : p.1 < p.2.1.vertices.length <;> simp [P, h]

end Papers.arxiv_2408_10338
