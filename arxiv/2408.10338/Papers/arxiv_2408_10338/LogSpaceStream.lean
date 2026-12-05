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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

import CslibFrontier.Computability.Machines.ReadMachine.VirtualWord.Native
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.InputBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.HaltsAt
import CslibFrontier.Tactic.EncLen

/-!
# LogSpace Streaming Combinators, Lexicographic Minimization, and Graph Accessors

This module provides reusable deterministic logarithmic-space (`ComputableInLogSpace` and
`ComputableInSpace`) infrastructure built directly on `CslibFrontier`'s multi-tape Turing machines,
`QueryMachine`, `VirtualWord.Native`, and `StoredLoop`:

1. **Streaming range concatenation (`flatMapRange_computableInLogSpace`,
   `mapRange_computableInLogSpace`, `filterMapRange_computableInLogSpace`)**:
   streams `(List.range (m a)).flatMap (fun i => g (i, a))` directly onto the write-only output
   tape in logarithmic space without buffering the polynomial-length output.
2. **Bitstream comparison and lexicographic minimization (`lexLtBits_inSpace`,
   `eqBits_computableInLogSpace`, `lexMinIdx_inSpace`, `lexMinBits_computableInLogSpace`)**:
   compares two logspace-computed bitstreams bit-by-bit in logarithmic space and selects the
   lexicographically minimum bitstream over a polynomially bounded range.
3. **LogSpace random-access primitives on framed lists and `Cslib.Complexity.Graph`**:
   computes vertex/edge counts, vertex identity, first-occurrence masks, adjacency, and color
   bits on arbitrary `Cslib.Complexity.Graph` and `encColoredGraph` instances in logarithmic space.
-/

public section

namespace Papers.arxiv_2408_10338

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open Turing.MultiTapeTM.Universal

/-! ### Part 1: Streaming `flatMap` / `map` / `filterMap` over a LogSpace Range -/

private structure StreamState where
  idx : ℕ
  bound : ℕ
  pre : List Bool
  cfg : SCfg

private enc_structure encStreamState : StreamState where
  idx : encNat, bound : encNat, pre : encBits, cfg : eCfg

private def streamVpos (s : StreamState) : ℕ := s.cfg.inputPos - 1

private def streamQuery (s : StreamState) : ℕ := streamVpos s - s.pre.length

private def streamSymbol (s : StreamState) (b : Option Bool) : Option Bool :=
  if streamVpos s < s.pre.length then some (s.pre.getD (streamVpos s) false) else b

private def streamMachine (d : Desc) : QueryMachine StreamState where
  init := ⟨0, 0, frame (encNat 0), Universal.init d⟩
  query := streamQuery
  next := fun p =>
    if p.1.cfg.state.isNone then
      ⟨p.1.idx + 1, p.1.bound, frame (encNat (p.1.idx + 1)), Universal.init d⟩
    else
      ⟨p.1.idx, p.1.bound, p.1.pre,
        (VirtualWord.Native.machine d).next (p.1.cfg, streamSymbol p.1 p.2)⟩
  emit := fun p =>
    if p.1.cfg.state.isNone then []
    else (VirtualWord.Native.machine d).emit (p.1.cfg, streamSymbol p.1 p.2)
  halted := fun s => decide (s.bound ≤ s.idx)
  finish := fun _ => []

private theorem bitsLength_inSpace :
    ComputableInSpace (fun l : List Bool => l.length) encBits encNat
      fun l => (encBits l).length :=
  of_inO ComputableInO.lengthNat

private theorem encNat_toBits_inSpace :
    ComputableInSpace (fun n : ℕ => encNat n) encNat encBits
      fun n => (encNat n).length :=
  of_inO (ComputableInO.of_eq fun _ => rfl)

private theorem streamMachine_components_inSpace (d : Desc) :
    ComputableInSpace (streamMachine d).query encStreamState encNat
      (fun s => (encStreamState s).length) ∧
    ComputableInSpace (streamMachine d).next (QueryMachine.encStateRead encStreamState)
      encStreamState (fun p => (QueryMachine.encStateRead encStreamState p).length) ∧
    ComputableInSpace (streamMachine d).emit (QueryMachine.encStateRead encStreamState)
      encBits (fun p => (QueryMachine.encStateRead encStreamState p).length) ∧
    ComputableInSpace (streamMachine d).halted encStreamState encBool
      (fun s => (encStreamState s).length) ∧
    ComputableInSpace (streamMachine d).finish encStreamState encBits
      (fun s => (encStreamState s).length) := by
  obtain ⟨-, hn, he, hh, -⟩ := VirtualWord.Native.components_inSpace d
  have hid := budget_id (enc := encStreamState) (.refl _)
  have hquery : ComputableInSpace (streamMachine d).query encStreamState encNat
      (fun s => (encStreamState s).length) :=
    budget_natSub (budget_natPred (eCfg_inputPos_budget (encStreamState_cfg_budget hid)))
      (budget_comp_linear bitsLength_inSpace (encStreamState_pre_budget hid))
  have hp := fst encStreamState (encOption encBool)
  have hb := snd encStreamState (encOption encBool)
  have hidx := encStreamState_idx_budget hp
  have hbound := encStreamState_bound_budget hp
  have hpre := encStreamState_pre_budget hp
  have hcfg := encStreamState_cfg_budget hp
  have hvpos := budget_natPred (eCfg_inputPos_budget hcfg)
  have hlt := budget_natLt hvpos (budget_comp_linear bitsLength_inSpace hpre)
  have hsym : ComputableInSpace (fun p : StreamState × Option Bool => streamSymbol p.1 p.2)
      (QueryMachine.encStateRead encStreamState) (encOption encBool)
      (fun p => (QueryMachine.encStateRead encStreamState p).length) :=
    (budget_ite hlt (budget_optionSome (budget_comp_linear (bitsGetD false)
      (budget_prod hpre hvpos))) hb).of_enc_eq fun p => by
        unfold streamSymbol streamVpos
        by_cases h : p.1.cfg.inputPos - 1 < p.1.pre.length <;> simp [h]
  have hin := budget_prod hcfg hsym
  have hsucc := budget_natSucc hidx
  have hframeSucc := budget_comp_linear (ComputableInSpace.frame encBits)
    (budget_comp_linear encNat_toBits_inSpace hsucc)
  have hadv := encStreamState_mk_budget hsucc hbound hframeSucc
    (budget_const (Universal.init d))
  have hrun := encStreamState_mk_budget hidx hbound hpre (budget_comp_linear hn hin)
  have hnext := (budget_ite (budget_comp_linear hh hcfg) hadv hrun).of_enc_eq fun _ => rfl
  have hemit := (budget_ite (budget_comp_linear hh hcfg)
    (budget_const ([] : List Bool)) (budget_comp_linear he hin)).of_enc_eq fun _ => rfl
  have hhalted : ComputableInSpace (streamMachine d).halted encStreamState encBool
      (fun s => (encStreamState s).length) := by
    have hlt' := budget_natLt (encStreamState_idx_budget hid) (encStreamState_bound_budget hid)
    exact (budget_finite (encC := encBool) Bool.not hlt').of_enc_eq fun s => by
      change encBool (decide (s.bound ≤ s.idx)) = encBool (!decide (s.idx < s.bound))
      by_cases h : s.idx < s.bound <;> simp [h, show s.bound ≤ s.idx ↔ ¬s.idx < s.bound by omega]
  exact ⟨hquery, hnext, hemit, hhalted, budget_const []⟩

private theorem streamSymbol_read (s : StreamState) (w : List Bool) :
    streamSymbol s (w[streamQuery s]?) = (s.pre ++ w)[streamVpos s]? := by
  unfold streamSymbol streamQuery
  split_ifs with h
  · rw [List.getElem?_append_left h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    rfl
  · rw [List.getElem?_append_right (Nat.le_of_not_gt h)]

private theorem stream_run_inner (d : Desc) (w : List Bool) (i B : ℕ) (hi : i < B)
    (T : ℕ)
    (hpre : ∀ t < T, ((VirtualWord.Native.machine d).run (frame (encNat i) ++ w) t).state.isNone =
      false)
    (hhalt : ((VirtualWord.Native.machine d).run (frame (encNat i) ++ w) T).state.isNone = true) :
    (∀ t ≤ T, (streamMachine d).runFrom w ⟨i, B, frame (encNat i), Universal.init d⟩ t =
      ⟨i, B, frame (encNat i), (VirtualWord.Native.machine d).run (frame (encNat i) ++ w) t⟩) ∧
    (streamMachine d).runFrom w ⟨i, B, frame (encNat i), Universal.init d⟩ (T + 1) =
      ⟨i + 1, B, frame (encNat (i + 1)), Universal.init d⟩ ∧
    (∀ t ≤ T, (streamMachine d).halted
      ((streamMachine d).runFrom w ⟨i, B, frame (encNat i), Universal.init d⟩ t) = false) ∧
    ((List.range (T + 1)).map fun t =>
      let s := (streamMachine d).runFrom w ⟨i, B, frame (encNat i), Universal.init d⟩ t
      if (streamMachine d).halted s then []
      else (streamMachine d).emit (s, (streamMachine d).read w s)
    ).flatten = (VirtualWord.Native.machine d).output (frame (encNat i) ++ w) T := by
  have hrun : ∀ t ≤ T,
      (streamMachine d).runFrom w ⟨i, B, frame (encNat i), Universal.init d⟩ t =
        ⟨i, B, frame (encNat i), (VirtualWord.Native.machine d).run (frame (encNat i) ++ w) t⟩ := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [QueryMachine.runFrom_succ, ih (by omega), QueryMachine.step]
      have hnh : (streamMachine d).halted
          ⟨i, B, frame (encNat i),
            (VirtualWord.Native.machine d).run (frame (encNat i) ++ w) t⟩ = false := by
        simp [streamMachine, show ¬B ≤ i by omega]
      have hns := hpre t (by omega)
      rw [hnh]
      simp only [Bool.false_eq_true, ↓reduceIte, streamMachine, QueryMachine.read,
        streamSymbol_read, hns]
      rw [QueryMachine.run_succ, QueryMachine.step]
      have hnh' : (VirtualWord.Native.machine d).halted
          ((VirtualWord.Native.machine d).run (frame (encNat i) ++ w) t) = false := hns
      rw [hnh']
      simp only [Bool.false_eq_true, ↓reduceIte, QueryMachine.read, streamVpos]
      rfl
  have hstep_end :
      (streamMachine d).runFrom w ⟨i, B, frame (encNat i), Universal.init d⟩ (T + 1) =
        ⟨i + 1, B, frame (encNat (i + 1)), Universal.init d⟩ := by
    rw [QueryMachine.runFrom_succ, hrun T le_rfl, QueryMachine.step]
    have hnh : (streamMachine d).halted
        ⟨i, B, frame (encNat i),
          (VirtualWord.Native.machine d).run (frame (encNat i) ++ w) T⟩ = false := by
      simp [streamMachine, show ¬B ≤ i by omega]
    rw [hnh]
    simp only [Bool.false_eq_true, ↓reduceIte, streamMachine, hhalt]
  have hnh_all : ∀ t ≤ T, (streamMachine d).halted
      ((streamMachine d).runFrom w ⟨i, B, frame (encNat i), Universal.init d⟩ t) = false := by
    intro t ht
    rw [hrun t ht]
    simp [streamMachine, show ¬B ≤ i by omega]
  have hout : ((List.range (T + 1)).map fun t =>
      let s := (streamMachine d).runFrom w ⟨i, B, frame (encNat i), Universal.init d⟩ t
      if (streamMachine d).halted s then [] else
        (streamMachine d).emit (s, (streamMachine d).read w s)).flatten =
      (VirtualWord.Native.machine d).output (frame (encNat i) ++ w) T := by
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton]
    have hlast : (let s := (streamMachine d).runFrom w ⟨i, B, frame (encNat i), Universal.init d⟩ T
        if (streamMachine d).halted s then [] else
          (streamMachine d).emit (s, (streamMachine d).read w s)) = [] := by
      dsimp only
      rw [hnh_all T le_rfl, hrun T le_rfl]
      simp only [Bool.false_eq_true, ↓reduceIte, streamMachine, hhalt]
    rw [hlast, List.append_nil, QueryMachine.output,
      show (VirtualWord.Native.machine d).finish _ = [] from rfl, List.append_nil]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    have htlt : t < T := List.mem_range.mp ht
    dsimp only
    rw [hnh_all t htlt.le, hrun t htlt.le]
    have hns := hpre t htlt
    have hnh' : (VirtualWord.Native.machine d).halted
        ((VirtualWord.Native.machine d).run (frame (encNat i) ++ w) t) = false := hns
    rw [hnh']
    simp only [Bool.false_eq_true, ↓reduceIte, streamMachine, hns, QueryMachine.read,
      streamSymbol_read, streamVpos]
    rfl
  exact ⟨hrun, hstep_end, hnh_all, hout⟩

/-- Upper bound `Nat.log2 (u + v) ≤ u + Nat.log2 v + 1`. -/
theorem log2_add_le_aux (u v : ℕ) : Nat.log2 (u + v) ≤ u + Nat.log2 v + 1 := by
  rcases Nat.eq_zero_or_pos (u + v) with h | h
  · simp [h]
  · refine Nat.le_of_lt_succ ((Nat.log2_lt h.ne').mpr ?_)
    calc u + v < 2 ^ u + 2 ^ (Nat.log2 v + 1) :=
          Nat.add_lt_add Nat.lt_two_pow_self Nat.lt_log2_self
      _ ≤ 2 ^ (u + Nat.log2 v + 1) + 2 ^ (u + Nat.log2 v + 1) :=
          Nat.add_le_add (Nat.pow_le_pow_right (by norm_num) (by omega))
            (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 2 ^ (u + Nat.log2 v + 1 + 1) := by rw [pow_succ]; ring

/-- **Streaming `flatMap` over a logspace range.** If `m a` is computable within logarithmic space
(hence polynomially bounded) and `g (i, a)` is computable in logarithmic space with arbitrary
bit-word output, then `(List.range (m a)).flatMap (fun i => g (i, a))` is computable in
logarithmic space. -/
theorem flatMapRange_computableInLogSpace {α : Type} {encA : α ↪ List Bool}
    {m : α → ℕ} {g : ℕ × α → List Bool}
    (hm : ComputableInSpace m encA encNat fun a => Nat.log2 (encA a).length)
    (hg : ComputableInLogSpace g (encPair encNat encA) encBits) :
    ComputableInLogSpace (fun a => (List.range (m a)).flatMap fun i => g (i, a))
      encA encBits := by
  classical
  obtain ⟨cm, hcm⟩ := hm.length_le
  obtain ⟨_, cg, k, Q, _, tm, htm⟩ := hg
  let : Fintype Q := Fintype.ofFinite Q
  let eS : Q ↪ ℕ := (Fintype.equivFin Q).toEmbedding.trans Fin.valEmbedding
  let d : Desc := desc eS eBit tm
  obtain ⟨C, hC⟩ := VirtualWord.Native.budget_le eS tm
  choose τ _ hτ using fun a i => exists_haltsAt_of_runsInTime (htm (i, a)).2.1
  have hpre_tm (a : α) (i t : ℕ) (ht : t < τ a i) :
      ((VirtualWord.Native.machine d).run (frame (encNat i) ++ encA a) t).state.isNone = false :=
    (VirtualWord.Native.halted_native eS tm _ t).trans
      (Bool.eq_false_iff.mpr (Option.isNone_iff_eq_none.not.mpr ((hτ a i).not_halted ht)))
  have hhalt_tm (a : α) (i : ℕ) :
      ((VirtualWord.Native.machine d).run (frame (encNat i) ++ encA a) (τ a i)).state.isNone =
        true :=
    (VirtualWord.Native.halted_native eS tm _ (τ a i)).trans
      (Option.isNone_iff_eq_none.mpr (hτ a i).halted)
  have hout_tm (a : α) (i : ℕ) :
      (VirtualWord.Native.machine d).output (frame (encNat i) ++ encA a) (τ a i) = g (i, a) := by
    rw [VirtualWord.Native.output_native]
    exact output_haltsAt (htm (i, a)).1 (hτ a i)
  let start : α → StreamState := fun a => ⟨0, m a, frame (encNat 0), Universal.init d⟩
  let segTime (a : α) (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, (τ a i + 1)
  have hseg : ∀ (a : α) (j : ℕ), j ≤ m a →
      (streamMachine d).runFrom (encA a) (start a) (segTime a j) =
        ⟨j, m a, frame (encNat j), Universal.init d⟩ ∧
      (∀ t < segTime a j, (streamMachine d).halted
        ((streamMachine d).runFrom (encA a) (start a) t) = false) ∧
      (streamMachine d).outputFrom (encA a) (start a) (segTime a j) =
        (List.range j).flatMap (fun i => g (i, a)) ∧
      (∀ t < segTime a j, ∃ i < j, ∃ u ≤ τ a i,
        (streamMachine d).runFrom (encA a) (start a) t =
          ⟨i, m a, frame (encNat i),
            (VirtualWord.Native.machine d).run (frame (encNat i) ++ encA a) u⟩) := by
    intro a j
    induction j with
    | zero =>
      intro _
      refine ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), ?_,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
      simp [segTime, QueryMachine.outputFrom, QueryMachine.output, streamMachine]
    | succ j ih =>
      intro hj
      obtain ⟨hrun_j, hpre_j, hout_j, hst_j⟩ := ih (by omega)
      obtain ⟨hinner, hend, hnh_in, hout_in⟩ :=
        stream_run_inner d (encA a) j (m a) (by omega) (τ a j) (hpre_tm a j) (hhalt_tm a j)
      have hseg_eq : segTime a (j + 1) = segTime a j + (τ a j + 1) := by
        simp [segTime, Finset.sum_range_succ]
      have hrun_add (u : ℕ) :
          (streamMachine d).runFrom (encA a) (start a) (segTime a j + u) =
            (streamMachine d).runFrom (encA a) ⟨j, m a, frame (encNat j), Universal.init d⟩ u := by
        rw [← hrun_j]
        simp only [QueryMachine.runFrom, Nat.add_comm (segTime a j) u, Function.iterate_add_apply]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hseg_eq, hrun_add, hend]
      · intro t ht
        rw [hseg_eq] at ht
        rcases lt_or_ge t (segTime a j) with hlt | hge
        · exact hpre_j t hlt
        · have hsub : t = segTime a j + (t - segTime a j) := by omega
          conv_lhs => rw [hsub]
          rw [hrun_add]
          exact hnh_in (t - segTime a j) (by omega)
      · change ((List.range (segTime a (j + 1))).map fun t =>
            let s := (streamMachine d).runFrom (encA a) (start a) t
            if (streamMachine d).halted s then [] else
              (streamMachine d).emit (s, (streamMachine d).read (encA a) s)).flatten ++ [] = _
        rw [List.append_nil, hseg_eq, List.range_add, List.map_append, List.flatten_append,
          List.map_map]
        have h1 : ((List.range (segTime a j)).map fun t =>
            let s := (streamMachine d).runFrom (encA a) (start a) t
            if (streamMachine d).halted s then [] else
              (streamMachine d).emit (s, (streamMachine d).read (encA a) s)).flatten =
            (List.range j).flatMap (fun i => g (i, a)) := by
          change ((List.range (segTime a j)).map fun t =>
              let s := (streamMachine d).runFrom (encA a) (start a) t
              if (streamMachine d).halted s then [] else
                (streamMachine d).emit (s, (streamMachine d).read (encA a) s)).flatten ++ [] =
              (List.range j).flatMap (fun i => g (i, a)) at hout_j
          rwa [List.append_nil] at hout_j
        have h2 : ((List.range (τ a j + 1)).map (fun x =>
            let s := (streamMachine d).runFrom (encA a) (start a) (segTime a j + x)
            if (streamMachine d).halted s then [] else
              (streamMachine d).emit (s, (streamMachine d).read (encA a) s))).flatten =
            g (j, a) := by
          have hcongr : List.map (fun x =>
              let s := (streamMachine d).runFrom (encA a) (start a) (segTime a j + x)
              if (streamMachine d).halted s then [] else
                (streamMachine d).emit (s, (streamMachine d).read (encA a) s))
              (List.range (τ a j + 1)) =
            List.map (fun x =>
              let s := (streamMachine d).runFrom (encA a)
                ⟨j, m a, frame (encNat j), Universal.init d⟩ x
              if (streamMachine d).halted s then [] else
                (streamMachine d).emit (s, (streamMachine d).read (encA a) s))
              (List.range (τ a j + 1)) :=
            List.map_congr_left fun x _ => by simp only [hrun_add]
          rw [hcongr, hout_in, hout_tm]
        rw [h1, show ((List.range (τ a j + 1)).map ((fun t =>
            let s := (streamMachine d).runFrom (encA a) (start a) t
            if (streamMachine d).halted s then [] else
              (streamMachine d).emit (s, (streamMachine d).read (encA a) s)) ∘
            (segTime a j + ·))).flatten = g (j, a) from h2,
          List.range_succ, List.flatMap_append, List.flatMap_singleton]
      · intro t ht
        rw [hseg_eq] at ht
        rcases lt_or_ge t (segTime a j) with hlt | hge
        · obtain ⟨i, hi, u, hu, hs⟩ := hst_j t hlt
          exact ⟨i, by omega, u, hu, hs⟩
        · refine ⟨j, by omega, t - segTime a j, by omega, ?_⟩
          have hsub : t = segTime a j + (t - segTime a j) := by omega
          conv_lhs => rw [hsub]
          rw [hrun_add, hinner (t - segTime a j) (by omega)]
  obtain ⟨hq, hn, he, hh, hf⟩ := streamMachine_components_inSpace d
  have hstart : ComputableInSpace start encA encStreamState
      fun a => Nat.log2 (encA a).length + 1 :=
    encStreamState_mk_budget (budget_const 0)
      (hm.mono_le fun _ => Nat.le_succ _)
      (budget_const (frame (encNat 0)))
      (budget_const (Universal.init d))
  obtain ⟨t, c, hcomp⟩ := (streamMachine d).computableInSpaceFrom hq hn he hh hf
    (start := start) (encOut := encBits)
    (f := fun a => (List.range (m a)).flatMap fun i => g (i, a))
    (fun a => segTime a (m a)) (fun a => Nat.log2 (encA a).length + 1)
    hstart
    (fun a => by rw [(hseg a (m a) le_rfl).1]; simp [streamMachine])
    (fun a t ht => (hseg a (m a) le_rfl).2.1 t ht)
    (fun a => ((hseg a (m a) le_rfl).2.2.1).symm)
    (fun _ => le_rfl)
    ⟨10 * cm + 10 + (eCfg (Universal.init d)).length + C * ((cg + 1) * (2 * cm + 3) + 2),
      fun a t ht => by
        have hm_len : (encNat (m a)).length ≤ cm * (Nat.log2 (encA a).length + 1) := hcm a
        rcases lt_or_eq_of_le ht with hlt | rfl
        · obtain ⟨i, hi, u, _, hs⟩ := (hseg a (m a) le_rfl).2.2.2 t hlt
          rw [hs]
          have hi_len : (encNat i).length ≤ (encNat (m a)).length := length_encNat_mono hi.le
          have hcfg_le : (eCfg ((VirtualWord.Native.machine d).run
              (frame (encNat i) ++ encA a) u)).length ≤
              C * (cg * (Nat.log2 (frame (encNat i) ++ encA a).length + 1) +
                Nat.log2 (frame (encNat i) ++ encA a).length + 1) := by
            have h1 := VirtualWord.Native.length_native_run_le_of_space eS tm
              (frame (encNat i) ++ encA a) u _ (htm (i, a)).2.2
            exact h1.trans (hC _ _)
          have hlog_in : Nat.log2 (frame (encNat i) ++ encA a).length ≤
              2 * (encNat i).length + Nat.log2 (encA a).length + 2 := by
            rw [List.length_append, length_frame]
            exact (log2_add_le_aux _ _).trans (by omega)
          have hcfg_bd : (eCfg ((VirtualWord.Native.machine d).run
              (frame (encNat i) ++ encA a) u)).length ≤
              C * ((cg + 1) * (2 * cm + 3) + 2) * (Nat.log2 (encA a).length + 1) := by
            have hstep1 : cg * (Nat.log2 (frame (encNat i) ++ encA a).length + 1) +
                Nat.log2 (frame (encNat i) ++ encA a).length + 1 ≤
                ((cg + 1) * (2 * cm + 3) + 2) * (Nat.log2 (encA a).length + 1) := by
              nlinarith
            calc _ ≤ C * (cg * (Nat.log2 (frame (encNat i) ++ encA a).length + 1) +
                    Nat.log2 (frame (encNat i) ++ encA a).length + 1) := hcfg_le
              _ ≤ C * (((cg + 1) * (2 * cm + 3) + 2) * (Nat.log2 (encA a).length + 1)) :=
                    Nat.mul_le_mul_left C hstep1
              _ = _ := by ring
          simp only [encStreamState_apply, encStreamStateFields, length_encPair, encBits_apply,
            length_frame]
          nlinarith
        · rw [(hseg a (m a) le_rfl).1]
          simp only [encStreamState_apply, encStreamStateFields, length_encPair, encBits_apply,
            length_frame]
          have hpos : 0 ≤ C * ((cg + 1) * (2 * cm + 3) + 2) * (Nat.log2 (encA a).length + 1) :=
            Nat.zero_le _
          have hexp :
              (10 * cm + 10 + (eCfg (Universal.init d)).length +
                C * ((cg + 1) * (2 * cm + 3) + 2)) * (Nat.log2 (encA a).length + 1) =
              10 * (cm * (Nat.log2 (encA a).length + 1)) + 10 * (Nat.log2 (encA a).length + 1) +
              (eCfg (Universal.init d)).length * (Nat.log2 (encA a).length + 1) +
              C * ((cg + 1) * (2 * cm + 3) + 2) * (Nat.log2 (encA a).length + 1) := by ring
          have hecfg_le : (eCfg (Universal.init d)).length ≤
              (eCfg (Universal.init d)).length * (Nat.log2 (encA a).length + 1) :=
            Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          omega⟩
  exact ⟨t, c, hcomp⟩

/-- **Streaming `map` over a logspace range** producing an `encList`-encoded list. -/
theorem mapRange_computableInLogSpace {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {m : α → ℕ} {g : ℕ × α → β}
    (hm : ComputableInSpace m encA encNat fun a => Nat.log2 (encA a).length)
    (hg : ComputableInLogSpace g (encPair encNat encA) encB) :
    ComputableInLogSpace (fun a => (List.range (m a)).map fun i => g (i, a))
      encA (encList encB) := by
  have hflat := flatMapRange_computableInLogSpace hm
    (ComputableInLogSpace.frame.comp hg.encoding_comp)
  refine hflat.congr fun a => ?_
  simp [encList, List.flatMap_map, Function.comp_def]

/-- **Streaming `filterMap` over a logspace range** producing an `encList`-encoded list. -/
theorem filterMapRange_computableInLogSpace {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {m : α → ℕ} {g : ℕ × α → Option β}
    (hm : ComputableInSpace m encA encNat fun a => Nat.log2 (encA a).length)
    (hg : ComputableInLogSpace g (encPair encNat encA) (encOption encB)) :
    ComputableInLogSpace (fun a => (List.range (m a)).filterMap fun i => g (i, a))
      encA (encList encB) := by
  have hstep : ComputableInLogSpace
      (fun p : ℕ × α => match g p with | none => ([] : List Bool) | some b => frame (encB b))
      (encPair encNat encA) encBits := by
    have hnone : ComputableInLogSpace (fun p : ℕ × α => (g p).isNone)
        (encPair encNat encA) encBool :=
      (ComputableInLogSpace.of_isEmpty (f := Option.isNone) (encIn := encOption encB) fun o => by
        cases o <;> rfl).comp hg
    have hpayload : ComputableInLogSpace
        (fun p : ℕ × α => frame ((encOption encB (g p)).tail))
        (encPair encNat encA) encBits :=
      ComputableInLogSpace.frame.comp
        ((ComputableInLogSpace.of_tail (encIn := encBits) (encOut := encBits) fun _ => rfl).comp
          hg.encoding_comp)
    refine (ComputableInLogSpace.ite hnone (ComputableInLogSpace.const []) hpayload).congr_fun
      fun p => ?_
    cases g p <;> simp
  have hflat := flatMapRange_computableInLogSpace hm hstep
  refine hflat.congr fun a => ?_
  have hrec : ∀ l : List ℕ,
      encList encB (l.filterMap fun i => g (i, a)) =
        l.flatMap fun i => match g (i, a) with | none => [] | some b => frame (encB b) := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      cases h : g (i, a) with
      | none => simp [h, ih]
      | some b => simp [h, encList_cons, ih]
  exact hrec (List.range (m a))

/-! ### Part 2: Lexicographic Comparison and Equality of LogSpace Bitstreams -/

/-- Lexicographic strict order on bit words (`false < true`, shorter prefix `<` longer). -/
def bitsLexLt : List Bool → List Bool → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: u, b :: v => if a = b then bitsLexLt u v else !a && b

theorem bitsLexLt_irrefl (w : List Bool) : bitsLexLt w w = false := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [bitsLexLt, ih]

theorem bitsLexLt_trans {u v w : List Bool} (h₁ : bitsLexLt u v = true)
    (h₂ : bitsLexLt v w = true) : bitsLexLt u w = true := by
  induction u generalizing v w with
  | nil =>
    cases v with
    | nil => simp [bitsLexLt] at h₁
    | cons _ _ =>
      cases w with
      | nil => simp [bitsLexLt] at h₂
      | cons _ _ => rfl
  | cons a u ih =>
    cases v with
    | nil => simp [bitsLexLt] at h₁
    | cons b v =>
      cases w with
      | nil => simp [bitsLexLt] at h₂
      | cons c w =>
        simp only [bitsLexLt] at h₁ h₂ ⊢
        cases a <;> cases b <;> cases c
        · exact ih (by simpa using h₁) (by simpa using h₂)
        · simp
        · simp at h₂
        · simp
        · simp at h₁
        · simp at h₁
        · simp at h₂
        · exact ih (by simpa using h₁) (by simpa using h₂)

theorem bitsLexLt_total {u v : List Bool} (hne : u ≠ v) :
    bitsLexLt u v = true ∨ bitsLexLt v u = true := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact absurd rfl hne
    | cons _ _ => exact Or.inl rfl
  | cons a u ih =>
    cases v with
    | nil => exact Or.inr rfl
    | cons b v =>
      by_cases hab : a = b
      · subst hab
        have huv : u ≠ v := fun h => hne (by rw [h])
        simpa [bitsLexLt] using ih huv
      · cases a <;> cases b <;> simp_all [bitsLexLt]

/-- Compare two `Option Bool` entries at position `k`: returns `0` if equal and `some`,
`1` if strictly less (`none < some false < some true`), `2` if strictly greater,
and `3` if both `none`. -/
private def cmpOptBit : Option Bool × Option Bool → ℕ
  | (none, none) => 3
  | (none, some _) => 1
  | (some _, none) => 2
  | (some false, some true) => 1
  | (some true, some false) => 2
  | (some false, some false) => 0
  | (some true, some true) => 0

private theorem bitsLexLt_eq_drop (u v : List Bool) (k : ℕ)
    (heq : ∀ j < k, u[j]? = v[j]?) (hk : k ≤ u.length ∧ k ≤ v.length) :
    bitsLexLt u v = bitsLexLt (u.drop k) (v.drop k) := by
  induction k generalizing u v with
  | zero => simp
  | succ k ih =>
    cases u with
    | nil => simp at hk
    | cons a u =>
      cases v with
      | nil => simp at hk
      | cons b v =>
        have h0 : a = b := by
          have := heq 0 (Nat.zero_lt_succ k)
          simpa using this
        subst h0
        simp only [bitsLexLt, ↓reduceIte, List.drop_succ_cons]
        exact ih u v (fun j hj => by simpa using heq (j + 1) (by omega))
          ⟨by simpa using hk.1, by simpa using hk.2⟩

/-- Querying bit `k` of a logspace-computed bit word `f a` uses space `O(|k| + log |a|)`. -/
theorem bitsGetElem_inSpace {α : Type} {encA : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInLogSpace f encA encBits) :
    ComputableInSpace (fun p : ℕ × α => (f p.2)[p.1]?) (encPair encNat encA) (encOption encBool)
      fun p => (encNat p.1).length + Nat.log2 (encA p.2).length :=
  (computableInLogSpace_bitsGetElem?.comp'
    (ComputableInLogSpace.pair (hf.comp' (ComputableInLogSpace.snd encNat encA))
      (ComputableInLogSpace.fst encNat encA))).inSpace_context
    ⟨2, fun p => by
      have hlen : (encOption encBool ((f p.2)[p.1]?)).length ≤ 2 := by
        cases (f p.2)[p.1]? <;> simp
      dsimp only
      omega⟩

/-- Comparing two bitstreams `g₁ a` and `g₂ a` computed in logarithmic space (returns `1` for `<`,
`2` for `>`, `3` for `=`) uses logarithmic space. -/
theorem cmpBits_inSpace {α : Type} {encA : α ↪ List Bool}
    {g₁ g₂ : α → List Bool}
    (hg₁ : ComputableInLogSpace g₁ encA encBits)
    (hg₂ : ComputableInLogSpace g₂ encA encBits) :
    ComputableInSpace
      (fun a => if bitsLexLt (g₁ a) (g₂ a) then (1 : ℕ) else if g₁ a = g₂ a then 3 else 2)
      encA encNat fun a => Nat.log2 (encA a).length := by
  classical
  have hbit₁ := bitsGetElem_inSpace hg₁
  have hbit₂ := bitsGetElem_inSpace hg₂
  -- State is (k, status) where status = 0 means still equal so far, 1/2/3 means finished
  let step : (ℕ × ℕ) × α → Option (ℕ × ℕ) := fun p =>
    if p.1.2 ≠ 0 then none
    else
      let c := cmpOptBit ((g₁ p.2)[p.1.1]?, (g₂ p.2)[p.1.1]?)
      if c = 0 then some (p.1.1 + 1, 0) else some (p.1.1, c)
  have hstep : ComputableInSpace step (encPair (encPair encNat encNat) encA)
      (encOption (encPair encNat encNat))
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encA p.2).length := by
    have hreg : ComputableInSpace (fun p : (ℕ × ℕ) × α => p.1)
        (encPair (encPair encNat encNat) encA) (encPair encNat encNat)
        fun p => (encPair encNat encNat p.1).length + Nat.log2 (encA p.2).length :=
      (ComputableInLogSpace.fst _ encA).inSpace_context (.of_le fun _ => Nat.le_add_right _ _)
    have hk := fst' hreg
    have hst := snd' hreg
    have hb₁ := hbit₁.comp_logSpace_context
      (f := fun p : (ℕ × ℕ) × α => (p.1.1, p.2)) (S := fun a => Nat.log2 (encA a).length)
      (ComputableInLogSpace.pair
        ((ComputableInLogSpace.fst encNat encNat).comp' (ComputableInLogSpace.fst _ encA))
        (ComputableInLogSpace.snd _ encA))
      (.of_le fun p => by simp only [length_encPair]; omega) (fun _ => le_rfl)
    have hb₂ := hbit₂.comp_logSpace_context
      (f := fun p : (ℕ × ℕ) × α => (p.1.1, p.2)) (S := fun a => Nat.log2 (encA a).length)
      (ComputableInLogSpace.pair
        ((ComputableInLogSpace.fst encNat encNat).comp' (ComputableInLogSpace.fst _ encA))
        (ComputableInLogSpace.snd _ encA))
      (.of_le fun p => by simp only [length_encPair]; omega) (fun _ => le_rfl)
    have hc :
        ComputableInSpace (fun p : (ℕ × ℕ) × α => cmpOptBit ((g₁ p.2)[p.1.1]?, (g₂ p.2)[p.1.1]?))
        (encPair (encPair encNat encNat) encA) encNat
        fun p => (encPair encNat encNat p.1).length + Nat.log2 (encA p.2).length :=
      budget_finite (encC := encNat) cmpOptBit (budget_prod hb₁ hb₂)
    refine (budget_ite (budget_natIsZero hst)
      (budget_ite (budget_natIsZero hc)
        (budget_optionSome (budget_prod (budget_natSucc hk) (budget_const 0)))
        (budget_optionSome (budget_prod hk hc)))
      (budget_const none)).of_enc_eq fun p => ?_
    simp only [step]
    by_cases hs : p.1.2 = 0 <;> simp [hs]
  obtain ⟨A₁, d₁, hlen₁⟩ := hg₁.polyBounded_length.exists_le
  have hfirst : ∀ a, ∃ k ≤ (g₁ a).length,
      (∀ j < k, cmpOptBit ((g₁ a)[j]?, (g₂ a)[j]?) = 0) ∧
      cmpOptBit ((g₁ a)[k]?, (g₂ a)[k]?) ≠ 0 := by
    intro a
    have hex : ∃ k : ℕ, cmpOptBit ((g₁ a)[k]?, (g₂ a)[k]?) ≠ 0 := by
      refine ⟨(g₁ a).length, ?_⟩
      have h1 : (g₁ a)[(g₁ a).length]? = none := List.getElem?_eq_none le_rfl
      rw [h1]
      cases (g₂ a)[(g₁ a).length]? with
      | none => decide
      | some b => cases b <;> decide
    refine ⟨Nat.find hex, ?_, fun j hj => by
      have := Nat.find_min hex hj
      omega, Nat.find_spec hex⟩
    refine Nat.find_min' hex ?_
    have h1 : (g₁ a)[(g₁ a).length]? = none := List.getElem?_eq_none le_rfl
    rw [h1]
    cases (g₂ a)[(g₁ a).length]? with
    | none => decide
    | some b => cases b <;> decide
  choose k₀ hk₀_le hk₀_eq hk₀_ne using hfirst
  have hres : ∀ a,
      cmpOptBit ((g₁ a)[k₀ a]?, (g₂ a)[k₀ a]?) =
        if bitsLexLt (g₁ a) (g₂ a) then 1 else if g₁ a = g₂ a then 3 else 2 := by
    intro a
    have hpref : ∀ j < k₀ a, (g₁ a)[j]? = (g₂ a)[j]? ∧ j < (g₁ a).length ∧ j < (g₂ a).length := by
      intro j hj
      have h0 := hk₀_eq a j hj
      cases h1 : (g₁ a)[j]? with
      | none =>
        cases h2 : (g₂ a)[j]? <;> rw [h1, h2] at h0 <;> simp [cmpOptBit] at h0
      | some b1 =>
        cases h2 : (g₂ a)[j]? with
        | none => rw [h1, h2] at h0; simp [cmpOptBit] at h0
        | some b2 =>
          rw [h1, h2] at h0
          have hb : b1 = b2 := by cases b1 <;> cases b2 <;> simp_all [cmpOptBit]
          subst hb
          refine ⟨rfl, ?_, ?_⟩
          · exact (List.getElem?_eq_some_iff.mp h1).1
          · exact (List.getElem?_eq_some_iff.mp h2).1
    have hk_le₂ : k₀ a ≤ (g₂ a).length := by
      rcases Nat.eq_zero_or_pos (k₀ a) with h | h
      · omega
      · have := (hpref (k₀ a - 1) (by omega)).2.2
        omega
    have hdrop := bitsLexLt_eq_drop (g₁ a) (g₂ a) (k₀ a)
      (fun j hj => (hpref j hj).1) ⟨hk₀_le a, hk_le₂⟩
    have hdrop_eq : (g₁ a = g₂ a) ↔ (g₁ a).drop (k₀ a) = (g₂ a).drop (k₀ a) := by
      constructor
      · intro h; rw [h]
      · intro h
        rw [← List.take_append_drop (k₀ a) (g₁ a), ← List.take_append_drop (k₀ a) (g₂ a), h]
        congr 1
        refine List.ext_getElem (by simp [hk₀_le a, hk_le₂]) fun j h1 h2 => ?_
        have hj : j < k₀ a := by
          simp only [List.length_take, Nat.min_eq_left (hk₀_le a)] at h1
          exact h1
        have h12 : some ((g₁ a)[j]'(hpref j hj).2.1) = some ((g₂ a)[j]'(hpref j hj).2.2) := by
          rw [← List.getElem?_eq_getElem (hpref j hj).2.1,
            ← List.getElem?_eq_getElem (hpref j hj).2.2]
          exact (hpref j hj).1
        simpa using Option.some.inj h12
    simp only [hdrop, hdrop_eq]
    have hd1 : (g₁ a)[k₀ a]? = ((g₁ a).drop (k₀ a)).head? := by
      rw [List.head?_drop]
    have hd2 : (g₂ a)[k₀ a]? = ((g₂ a).drop (k₀ a)).head? := by
      rw [List.head?_drop]
    have hk_ne := hk₀_ne a
    rw [hd1, hd2] at hk_ne ⊢
    cases hu : (g₁ a).drop (k₀ a) with
    | nil =>
      cases hv : (g₂ a).drop (k₀ a) with
      | nil => simp [cmpOptBit, bitsLexLt]
      | cons b v => simp [cmpOptBit, bitsLexLt]
    | cons b₁ u =>
      cases hv : (g₂ a).drop (k₀ a) with
      | nil => simp [cmpOptBit, bitsLexLt]
      | cons b₂ v =>
        rw [hu, hv] at hk_ne
        cases b₁ <;> cases b₂ <;> simp_all [cmpOptBit, bitsLexLt]
  let traj (a : α) (j : ℕ) : ℕ × ℕ :=
    if j ≤ k₀ a then (j, 0) else (k₀ a, cmpOptBit ((g₁ a)[k₀ a]?, (g₂ a)[k₀ a]?))
  have hloop := ComputableInSpace.loopWith (S := fun a => Nat.log2 (encA a).length)
    traj (fun a => k₀ a + 1)
    (budget_const (Bs := fun a => Nat.log2 (encA a).length) (0, 0)) hstep
    (fun _ => rfl)
    (fun a j hj => by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · simp [traj, step, hlt.le, hlt, hk₀_eq a j hlt]
      · simp [traj, step, hk₀_ne a])
    (fun a => by simp [traj, step, hk₀_ne a])
    (B := fun a => (2 * (Nat.size (A₁ + 1) + 2 * d₁ + 1) + 10) * (Nat.log2 (encA a).length + 1))
    (fun a j hj => by
      have hk_bd : k₀ a ≤ (A₁ + 1) * ((encA a).length + 1) ^ d₁ := by
        have h1 : (g₁ a).length ≤ A₁ * ((encA a).length + 1) ^ d₁ := by
          simpa [encBits_apply] using hlen₁ a
        have h2 : 1 ≤ ((encA a).length + 1) ^ d₁ := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have h3 := hk₀_le a
        nlinarith
      have hlen_k : (encNat (k₀ a)).length ≤
          (Nat.size (A₁ + 1) + 2 * d₁ + 1) * (Nat.log2 (encA a).length + 1) :=
        length_encNat_le_of_le_mul_pow hk_bd
      simp only [traj, length_encPair]
      split_ifs with hle
      · have hj_len : (encNat j).length ≤ (encNat (k₀ a)).length := length_encNat_mono hle
        have h0 : (encNat 0).length = 0 := rfl
        rw [h0]
        nlinarith
      · have hc_le : (encNat (cmpOptBit ((g₁ a)[k₀ a]?, (g₂ a)[k₀ a]?))).length ≤ 2 := by
          have hle3 : cmpOptBit ((g₁ a)[k₀ a]?, (g₂ a)[k₀ a]?) ≤ 3 := by
            cases (g₁ a)[k₀ a]? with
            | none =>
              cases (g₂ a)[k₀ a]? with
              | none => decide
              | some b2 => cases b2 <;> decide
            | some b1 =>
              cases b1 <;> cases (g₂ a)[k₀ a]? with
              | none => decide
              | some b2 => cases b2 <;> decide
          exact (length_encNat_mono hle3).trans (by decide)
        nlinarith)
  refine (snd' hloop).of_enc_eq (fun a => by
    simp only [traj, Nat.not_le.mpr (Nat.lt_succ_self (k₀ a)), ↓reduceIte, hres a]) |>.weaken
    ⟨2 * (Nat.size (A₁ + 1) + 2 * d₁ + 1) + 15, fun a => by dsimp only; nlinarith⟩

/-- Testing equality of two logspace-computed bitstreams is computable in logarithmic space. -/
theorem eqBits_computableInLogSpace {α : Type} {encA : α ↪ List Bool}
    {g₁ g₂ : α → List Bool}
    (hg₁ : ComputableInLogSpace g₁ encA encBits)
    (hg₂ : ComputableInLogSpace g₂ encA encBits) :
    ComputableInLogSpace (fun a => decide (g₁ a = g₂ a)) encA encBool := by
  have hcmp := cmpBits_inSpace hg₁ hg₂
  have htest := budget_natEq hcmp (budget_const 3)
  refine (htest.of_enc_eq fun a => ?_).computableInLogSpace
  congr 1
  by_cases h1 : bitsLexLt (g₁ a) (g₂ a) = true
  · have hne : g₁ a ≠ g₂ a := fun h => by
      rw [h, bitsLexLt_irrefl] at h1
      exact Bool.false_ne_true h1
    simp [h1, hne]
  · by_cases h2 : g₁ a = g₂ a <;> simp [h1, h2, bitsLexLt_irrefl]

/-- Testing lexicographic `<` between two logspace-computed bitstreams in context form. -/
theorem lexLtBits_inSpace {α : Type} {encA : α ↪ List Bool}
    {g : ℕ × α → List Bool}
    (hg : ComputableInLogSpace g (encPair encNat encA) encBits) :
    ComputableInSpace (fun p : (ℕ × ℕ) × α => bitsLexLt (g (p.1.1, p.2)) (g (p.1.2, p.2)))
      (encPair (encPair encNat encNat) encA) encBool
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encA p.2).length := by
  have hg₁ : ComputableInLogSpace (fun p : (ℕ × ℕ) × α => g (p.1.1, p.2))
      (encPair (encPair encNat encNat) encA) encBits :=
    hg.comp' (ComputableInLogSpace.pair
      ((ComputableInLogSpace.fst encNat encNat).comp' (ComputableInLogSpace.fst _ encA))
      (ComputableInLogSpace.snd _ encA))
  have hg₂ : ComputableInLogSpace (fun p : (ℕ × ℕ) × α => g (p.1.2, p.2))
      (encPair (encPair encNat encNat) encA) encBits :=
    hg.comp' (ComputableInLogSpace.pair
      ((ComputableInLogSpace.snd encNat encNat).comp' (ComputableInLogSpace.fst _ encA))
      (ComputableInLogSpace.snd _ encA))
  have hcmp : ComputableInSpace
      (fun p : (ℕ × ℕ) × α => bitsLexLt (g (p.1.1, p.2)) (g (p.1.2, p.2)))
      (encPair (encPair encNat encNat) encA) encBool
      fun p => Nat.log2 (encPair (encPair encNat encNat) encA p).length :=
    (budget_natEq (cmpBits_inSpace hg₁ hg₂) (budget_const 1)).of_enc_eq fun p => by
      congr 1
      by_cases h1 : bitsLexLt (g (p.1.1, p.2)) (g (p.1.2, p.2)) = true <;>
        by_cases h2 : g (p.1.1, p.2) = g (p.1.2, p.2) <;> simp [h1, h2, bitsLexLt_irrefl]
  exact hcmp.weaken ⟨4, fun p => by
    have hlog : Nat.log2 (encPair (encPair encNat encNat) encA p).length ≤
        2 * (encPair encNat encNat p.1).length + 1 + Nat.log2 (encA p.2).length + 1 := by
      rw [length_encPair]
      exact log2_add_le_aux _ _
    dsimp only
    omega⟩

/-- Index of the lexicographically smallest bitstream among `g (0, a), …, g (m a - 1, a)`,
returning `0` when `m a = 0`. -/
def lexMinIdx {α : Type*} (g : ℕ × α → List Bool) (m : α → ℕ) (a : α) : ℕ :=
  (List.range (m a)).foldl
    (fun best i => if bitsLexLt (g (i, a)) (g (best, a)) then i else best) 0

/-- Specification of `lexMinIdx`: when `0 < m a`, it returns an index `< m a` whose bitstream is
lexicographically minimal among all `i < m a`. -/
theorem lexMinIdx_spec {α : Type*} (g : ℕ × α → List Bool) (m : α → ℕ) (a : α)
    (hm : 0 < m a) :
    lexMinIdx g m a < m a ∧
      ∀ i < m a, g (lexMinIdx g m a, a) = g (i, a) ∨
        bitsLexLt (g (lexMinIdx g m a, a)) (g (i, a)) = true := by
  have hgen : ∀ k, 0 < k →
      let b := (List.range k).foldl
        (fun best i => if bitsLexLt (g (i, a)) (g (best, a)) then i else best) 0
      b < k ∧ ∀ i < k, g (b, a) = g (i, a) ∨ bitsLexLt (g (b, a)) (g (i, a)) = true := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · obtain ⟨hb_lt, hb_min⟩ := ih hk
        set b := (List.range k).foldl
          (fun best i => if bitsLexLt (g (i, a)) (g (best, a)) then i else best) 0
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only
        split_ifs with hlt
        · refine ⟨Nat.lt_succ_self k, fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
          · rcases hb_min i hik with heq | hbi
            · exact Or.inr (heq ▸ hlt)
            · exact Or.inr (bitsLexLt_trans hlt hbi)
          · exact Or.inl rfl
        · refine ⟨Nat.lt_succ_of_lt hb_lt, fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
          · exact hb_min i hik
          · by_cases heq : g (b, a) = g (i, a)
            · exact Or.inl heq
            · rcases bitsLexLt_total heq with h1 | h2
              · exact Or.inr h1
              · exact absurd h2 hlt
  exact hgen (m a) hm

/-- Uniqueness of the minimum bitstream value: if two instances have the same set of candidate
bitstreams (nonempty), their lexicographic minima are equal. -/
theorem lexMinBits_eq_of_same_image {α β : Type*}
    {g₁ : ℕ × α → List Bool} {g₂ : ℕ × β → List Bool}
    {m₁ : α → ℕ} {m₂ : β → ℕ} {a : α} {b : β}
    (hm₁ : 0 < m₁ a) (hm₂ : 0 < m₂ b)
    (h12 : ∀ i < m₁ a, ∃ j < m₂ b, g₁ (i, a) = g₂ (j, b))
    (h21 : ∀ j < m₂ b, ∃ i < m₁ a, g₂ (j, b) = g₁ (i, a)) :
    g₁ (lexMinIdx g₁ m₁ a, a) = g₂ (lexMinIdx g₂ m₂ b, b) := by
  obtain ⟨hi₁, hmin₁⟩ := lexMinIdx_spec g₁ m₁ a hm₁
  obtain ⟨hi₂, hmin₂⟩ := lexMinIdx_spec g₂ m₂ b hm₂
  obtain ⟨j, hj, hgj⟩ := h12 (lexMinIdx g₁ m₁ a) hi₁
  obtain ⟨i, hi, hgi⟩ := h21 (lexMinIdx g₂ m₂ b) hi₂
  rcases hmin₁ i hi with heq | hlt₁
  · exact heq.trans hgi.symm
  · rcases hmin₂ j hj with heq2 | hlt₂
    · exact hgj.trans heq2.symm
    · exfalso
      rw [← hgi] at hlt₁
      rw [← hgj] at hlt₂
      have hloop := bitsLexLt_trans hlt₁ hlt₂
      rw [bitsLexLt_irrefl] at hloop
      simp at hloop

/-- Computing `lexMinIdx g m` uses logarithmic space. -/
theorem lexMinIdx_inSpace {α : Type} {encA : α ↪ List Bool}
    {m : α → ℕ} {g : ℕ × α → List Bool}
    (hm : ComputableInSpace m encA encNat fun a => Nat.log2 (encA a).length)
    (hg : ComputableInLogSpace g (encPair encNat encA) encBits) :
    ComputableInSpace (lexMinIdx g m) encA encNat fun a => Nat.log2 (encA a).length := by
  have hlt := lexLtBits_inSpace hg
  -- State: (bound, idx, best)
  let step : (ℕ × ℕ × ℕ) × α → Option (ℕ × ℕ × ℕ) := fun p =>
    if p.1.2.1 < p.1.1 then
      let best' := if bitsLexLt (g (p.1.2.1, p.2)) (g (p.1.2.2, p.2)) then p.1.2.1 else p.1.2.2
      some (p.1.1, p.1.2.1 + 1, best')
    else none
  have hstep : ComputableInSpace step (encPair (encPair encNat (encPair encNat encNat)) encA)
      (encOption (encPair encNat (encPair encNat encNat)))
      fun p =>
        (encPair encNat (encPair encNat encNat) p.1).length + Nat.log2 (encA p.2).length := by
    have hreg : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × α => p.1)
        (encPair (encPair encNat (encPair encNat encNat)) encA)
        (encPair encNat (encPair encNat encNat))
        fun p => (encPair encNat (encPair encNat encNat) p.1).length + Nat.log2 (encA p.2).length :=
      (ComputableInLogSpace.fst _ encA).inSpace_context (.of_le fun _ => Nat.le_add_right _ _)
    have hbnd := fst' hreg
    have hi := fst' (snd' hreg)
    have hbest := snd' (snd' hreg)
    have hcmp := hlt.comp_logSpace_context
      (f := fun p : (ℕ × ℕ × ℕ) × α => ((p.1.2.1, p.1.2.2), p.2))
      (S := fun a => Nat.log2 (encA a).length)
      (ComputableInLogSpace.pair
        ((ComputableInLogSpace.snd encNat (encPair encNat encNat)).comp'
          (ComputableInLogSpace.fst _ encA))
        (ComputableInLogSpace.snd _ encA))
      (.of_le fun p => by simp only [length_encPair]; omega) (fun _ => le_rfl)
    refine (budget_ite (budget_natLt hi hbnd)
      (budget_optionSome (budget_prod hbnd (budget_prod (budget_natSucc hi)
        (budget_ite hcmp hi hbest))))
      (budget_const none)).of_enc_eq fun p => by
        simp only [step]
        by_cases h : p.1.2.1 < p.1.1 <;> simp [h]
  obtain ⟨cm, hcm⟩ := hm.length_le
  let traj (a : α) (j : ℕ) : ℕ × ℕ × ℕ :=
    (m a, j, (List.range j).foldl
      (fun best i => if bitsLexLt (g (i, a)) (g (best, a)) then i else best) 0)
  have hbest_le : ∀ a j, (traj a j).2.2 ≤ j := by
    intro a j
    induction j with
    | zero => simp [traj]
    | succ j ih =>
      simp only [traj, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
      split_ifs <;> omega
  have hloop := ComputableInSpace.loopWith traj m
    (budget_prod hm (budget_prod (budget_const 0) (budget_const 0)))
    hstep (fun _ => rfl)
    (fun a j hj => by
      simp [traj, step, hj, List.range_succ, List.foldl_append])
    (fun a => by simp [traj, step])
    (B := fun a => (10 * cm + 10) * (Nat.log2 (encA a).length + 1))
    (fun a j hj => by
      have hm_len := hcm a
      have hj_len : (encNat j).length ≤ (encNat (m a)).length := length_encNat_mono hj
      have hb_len : (encNat (traj a j).2.2).length ≤ (encNat (m a)).length :=
        length_encNat_mono ((hbest_le a j).trans hj)
      simp only [traj, length_encPair] at hb_len ⊢
      nlinarith)
  exact (snd' (snd' hloop)).weaken ⟨10 * cm + 15, fun a => by
    dsimp only
    have h1 := hcm a
    nlinarith⟩

/-- Computing the lexicographically smallest bitstream among `g (0, a), …, g (m a - 1, a)` is
computable in logarithmic space. -/
theorem lexMinBits_computableInLogSpace {α : Type} {encA : α ↪ List Bool}
    {m : α → ℕ} {g : ℕ × α → List Bool}
    (hm : ComputableInSpace m encA encNat fun a => Nat.log2 (encA a).length)
    (hg : ComputableInLogSpace g (encPair encNat encA) encBits) :
    ComputableInLogSpace (fun a => g (lexMinIdx g m a, a)) encA encBits :=
  hg.comp' (ComputableInLogSpace.pair (lexMinIdx_inSpace hm hg).computableInLogSpace .id)

/-! ### Part 3: Space-Bound Restriction and Polynomial Output Length Utilities -/

/-- Monotonicity of `Nat.log2`. -/
theorem nat_log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · have hb : 0 < b := lt_of_lt_of_le ha h
    exact (Nat.le_log2 hb.ne').mpr ((Nat.log2_self_le ha.ne').trans h)

/-- Logarithmic bound on the binary length of the output length of any `ComputableInLogSpace`
function. -/
theorem log2_enc_length_le_of_logSpace {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → β} (hf : ComputableInLogSpace f encA encB) :
    ∃ C : ℕ, ∀ a : α, (encNat (encB (f a)).length).length ≤ C * (Nat.log2 (encA a).length + 1) := by
  obtain ⟨A, d, hlen⟩ := hf.polyBounded_length.exists_le
  refine ⟨Nat.size (A + 1) + 2 * d + 1, fun a => ?_⟩
  have hbd : (encB (f a)).length ≤ (A + 1) * ((encA a).length + 1) ^ d := by
    have h1 := hlen a
    have h2 : 1 ≤ ((encA a).length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith
  exact length_encNat_le_of_le_mul_pow hbd

/-- Restricting a `ComputableInSpace` function to a subtype preserves its space bound. -/
theorem computableInSpace_restrict {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} {S : α → ℕ} (hf : ComputableInSpace f encA encB S) (p : α → Prop) :
    ComputableInSpace (f ∘ Subtype.val) ((Function.Embedding.subtype p).trans encA) encB
      (S ∘ Subtype.val) :=
  let ⟨t, c, ⟨k, Q, hQ, tm, htm⟩, hl⟩ := hf
  ⟨t ∘ Subtype.val, c, ⟨k, Q, hQ, tm, fun x => htm x.1⟩, fun x => hl x.1⟩

/-- Any context-form logspace function `f : ℕ × α → β` becomes pure logspace on a subtype where
`(encNat p.1).length ≤ (encNat (m p.2)).length` for a logspace-computable bound `m`. -/
theorem inSpace_restrict_of_encNat_le {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {m : α → ℕ} {f : ℕ × α → β} {pred : ℕ × α → Prop}
    (hm : ComputableInSpace m encA encNat fun a => Nat.log2 (encA a).length)
    (hf : ComputableInSpace f (encPair encNat encA) encB
      fun p => (encNat p.1).length + Nat.log2 (encA p.2).length)
    (hpred : ∀ p, pred p → (encNat p.1).length ≤ (encNat (m p.2)).length) :
    ComputableInSpace (f ∘ Subtype.val)
      ((Function.Embedding.subtype pred).trans (encPair encNat encA)) encB
      fun p => Nat.log2 (encPair encNat encA p.1).length := by
  obtain ⟨cm, hcm⟩ := hm.length_le
  refine (computableInSpace_restrict hf pred).weaken ⟨cm + 2, fun x => ?_⟩
  have h1 : (encNat x.1.1).length ≤ cm * (Nat.log2 (encA x.1.2).length + 1) :=
    (hpred x.1 x.2).trans (hcm x.1.2)
  have h2 : Nat.log2 (encA x.1.2).length ≤ Nat.log2 (encPair encNat encA x.1).length :=
    nat_log2_mono (by simp only [length_encPair]; omega)
  have h3 : cm * (Nat.log2 (encA x.1.2).length + 1) ≤
      cm * (Nat.log2 (encPair encNat encA x.1).length + 1) :=
    Nat.mul_le_mul_left cm (by omega)
  dsimp only [Function.comp_apply]
  nlinarith

/-- Testing `idx < m a` in pure logarithmic space when `m` is computable in logarithmic space
(even for arbitrarily large binary `idx`). -/
theorem natLt_bound_computableInLogSpace {α : Type} {encA : α ↪ List Bool} {m : α → ℕ}
    (hm : ComputableInSpace m encA encNat fun a => Nat.log2 (encA a).length) :
    ComputableInLogSpace (fun p : ℕ × α => decide (p.1 < m p.2))
      (encPair encNat encA) encBool := by
  have hidxLen : ComputableInSpace (fun p : ℕ × α => (encNat p.1).length)
      (encPair encNat encA) encNat fun p => Nat.log2 (encPair encNat encA p).length :=
    (computableInLogSpace_bitsLength.comp'
      ((ComputableInLogSpace.fst encNat encA).encoding_comp)).inSpace_of_length_log
      ⟨2, fun p => by
        have hle : (encNat p.1).length ≤ (encPair encNat encA p).length := by
          simp only [length_encPair]; omega
        have := length_encNat_le_log2 hle
        omega⟩
  obtain ⟨cm, hcm⟩ := hm.length_le
  have hmLen : ComputableInSpace (fun p : ℕ × α => (encNat (m p.2)).length)
      (encPair encNat encA) encNat fun p => Nat.log2 (encPair encNat encA p).length :=
    (computableInLogSpace_bitsLength.comp'
      ((hm.computableInLogSpace.comp' (ComputableInLogSpace.snd encNat encA)).encoding_comp)
    ).inSpace_of_length_log
      ⟨cm + 2, fun p => by
        have h1 : (encNat (m p.2)).length ≤ cm * (Nat.log2 (encA p.2).length + 1) := hcm p.2
        have h2 : (encNat (encNat (m p.2)).length).length ≤ (encNat (m p.2)).length :=
          length_encNat_le_self _
        have h3 : Nat.log2 (encA p.2).length ≤ Nat.log2 (encPair encNat encA p).length :=
          nat_log2_mono (by simp only [length_encPair]; omega)
        have h4 : cm * (Nat.log2 (encA p.2).length + 1) ≤
            cm * (Nat.log2 (encPair encNat encA p).length + 1) :=
          Nat.mul_le_mul_left cm (by omega)
        nlinarith⟩
  have hshort : ComputableInLogSpace
      (fun p : ℕ × α => decide ((encNat p.1).length ≤ (encNat (m p.2)).length))
      (encPair encNat encA) encBool :=
    ((budget_finite (encC := encBool) Bool.not (budget_natLt hmLen hidxLen)).of_enc_eq fun p => by
      congr 1
      change decide (p.1.bits.length ≤ (m p.2).bits.length) =
        !decide ((m p.2).bits.length < p.1.bits.length)
      by_cases h : (m p.2).bits.length < p.1.bits.length
      · have hle : ¬p.1.bits.length ≤ (m p.2).bits.length := by omega
        simp [h, hle]
      · have hle : p.1.bits.length ≤ (m p.2).bits.length := by omega
        simp [h, hle]
    ).computableInLogSpace
  have hlt_ctx : ComputableInSpace (fun p : ℕ × α => decide (p.1 < m p.2))
      (encPair encNat encA) encBool
      fun p => (encNat p.1).length + Nat.log2 (encA p.2).length := by
    have hidx := (ComputableInLogSpace.fst encNat encA).inSpace_context
      ⟨1, fun _ => by dsimp only; omega⟩
    have hm' : ComputableInSpace (fun p : ℕ × α => m p.2)
        (encPair encNat encA) encNat
        fun p => (encNat p.1).length + Nat.log2 (encA p.2).length :=
      (hm.computableInLogSpace.comp' (ComputableInLogSpace.snd encNat encA)).inSpace_context
        ⟨cm, fun p => by have := hcm p.2; dsimp only; nlinarith⟩
    exact budget_natLt hidx hm'
  have htrueBranch := (inSpace_restrict_of_encNat_le hm hlt_ctx
    (pred := fun p => decide ((encNat p.1).length ≤ (encNat (m p.2)).length) = true)
    (fun _ h => of_decide_eq_true h)).computableInLogSpace
  refine (ComputableInLogSpace.ite_subtype hshort htrueBranch
    ((ComputableInLogSpace.const false).restrict _)).congr_fun fun p => ?_
  by_cases h : (encNat p.1).length ≤ (encNat (m p.2)).length
  · simp only [decide_eq_true h, ↓reduceIte]
  · have hge : m p.2 ≤ p.1 := by
      by_contra hlt
      exact h (length_encNat_mono (Nat.le_of_lt (Nat.lt_of_not_ge hlt)))
    simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    exact decide_eq_false (show ¬p.1 < m p.2 by omega)

end Papers.arxiv_2408_10338
