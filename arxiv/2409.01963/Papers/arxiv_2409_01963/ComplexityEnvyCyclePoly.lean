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

public import Papers.arxiv_2409_01963.ComplexityEnvyCycle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Complexity Certificate for Envy-Cycle Elimination (Lemma `lem:envy-cycle`)

This module certifies that `envyCycleEliminationRaw` (defined and proven correct in
`Papers.arxiv_2409_01963.ComplexityEnvyCycle`) runs in polynomial time in
`ComputableInPolyTime`, establishing the full polynomial-time version of Lemma `lem:envy-cycle`
(`main.tex:691-705`) for Hannaneh Akrami and Nidhi Rathi,
*Achieving Maximin Share and EFX/EF1 Guarantees Simultaneously* (`arXiv:2409.01963`).

## Main results

* `Papers.arxiv_2409_01963.computableInPolyTime_envyCycleEliminationRaw`: polynomial-time
  certificate for `envyCycleEliminationRaw`.
* `Papers.arxiv_2409_01963.lemma_envy_cycle_poly`: Lemma `lem:envy-cycle` — polynomial-time
  algorithm turning any valid `α`-`EF1` partial allocation (`α ≤ 1`) into a complete `α`-`EF1`
  allocation without decreasing any agent's valuation.
-/

public section

namespace Papers.arxiv_2409_01963

open Cslib.GameTheory.FairDivision.Indivisible
open Turing.MultiTapeTM ComputableInPolyTime

section EnvyCyclePolyTimeCert

private theorem length_le_encList_len {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_cons, List.length_append, length_frame]
    omega

/-- Input encoding for `envyCycleEliminationRaw`: `(V, pa)` with binary weights and unary
partial allocation. -/
abbrev encEnvyCycleIn : RawInstance × List (Option ℕ) ↪ List Bool :=
  encPair encInstanceBin encPartialAllocU

private abbrev encEC_I : (RawInstance × List (Option ℕ)) × ℕ ↪ List Bool :=
  encPair encEnvyCycleIn encUnary

private abbrev encEC_IJ : ((RawInstance × List (Option ℕ)) × ℕ) × ℕ ↪ List Bool :=
  encPair encEC_I encUnary

private theorem computableInPolyTime_enviesRaw :
    ComputableInPolyTime
      (fun q : ((RawInstance × List (Option ℕ)) × ℕ) × ℕ => enviesRaw q.1.1.1 q.1.1.2 q.1.2 q.2)
      encEC_IJ encBool := by
  have hV := ((fst encEC_I encUnary).fst').fst'
  have hpa := ((fst encEC_I encUnary).fst').snd'
  have hi := (fst encEC_I encUnary).snd'
  have hj := snd encEC_I encUnary
  have hrow := listGetDWithInput hV hi []
  have hvi := computableInPolyTime_rawAllocVal.comp ((hrow.prod hpa).prod hi)
  have hvj := computableInPolyTime_rawAllocVal.comp ((hrow.prod hpa).prod hj)
  exact binary_lt' hvi hvj

private theorem computableInPolyTime_isEnvySourceRaw :
    ComputableInPolyTime
      (fun p : (RawInstance × List (Option ℕ)) × ℕ => isEnvySourceRaw p.1.1 p.1.2 p.2)
      encEC_I encBool := by
  have hV := (fst encEnvyCycleIn encUnary).fst'
  have hn := (length_list (encList encNat)).comp hV
  have htest : ComputableInPolyTime
      (fun q : ((RawInstance × List (Option ℕ)) × ℕ) × ℕ => !enviesRaw q.1.1.1 q.1.1.2 q.2 q.1.2)
      encEC_IJ encBool :=
    bool_not.comp (computableInPolyTime_enviesRaw.comp
      ((((fst encEC_I encUnary).fst').prod (snd encEC_I encUnary)).prod
        ((fst encEC_I encUnary).snd')))
  exact allWith (encA := encUnary) (encP := encEC_I) (par := id)
    (list := fun p : (RawInstance × List (Option ℕ)) × ℕ => List.range p.1.1.length)
    (test := fun q : ((RawInstance × List (Option ℕ)) × ℕ) × ℕ =>
      !enviesRaw q.1.1.1 q.1.1.2 q.2 q.1.2)
    htest id' (range.comp hn)

private theorem computableInPolyTime_envyPrevRaw :
    ComputableInPolyTime
      (fun p : (RawInstance × List (Option ℕ)) × ℕ => envyPrevRaw p.1.1 p.1.2 p.2)
      encEC_I encUnary := by
  have hV := (fst encEnvyCycleIn encUnary).fst'
  have hn := (length_list (encList encNat)).comp hV
  have htest : ComputableInPolyTime
      (fun q : ((RawInstance × List (Option ℕ)) × ℕ) × ℕ => enviesRaw q.1.1.1 q.1.1.2 q.2 q.1.2)
      encEC_IJ encBool :=
    computableInPolyTime_enviesRaw.comp
      ((((fst encEC_I encUnary).fst').prod (snd encEC_I encUnary)).prod
        ((fst encEC_I encUnary).snd'))
  have hfind := findWithInput
    (list := fun p : (RawInstance × List (Option ℕ)) × ℕ => List.range p.1.1.length)
    (test := fun p i => enviesRaw p.1.1 p.1.2 i p.2)
    (range.comp hn) htest
  exact optionGetDWithInput hfind (const 0)

private theorem computableInPolyTime_envyWalkRaw :
    ComputableInPolyTime (fun p : RawInstance × List (Option ℕ) => envyWalkRaw p.1 p.2)
      encEnvyCycleIn (encList encUnary) := by
  have hV := fst encInstanceBin encPartialAllocU
  have hn := (length_list (encList encNat)).comp hV
  let sz : RawInstance × List (Option ℕ) → ℕ := fun p => (encEnvyCycleIn p).length
  have hself : PolyBounded sz sz := PolyBounded.self
  have hBnd : PolyBounded sz (fun p => (sz p + 1) * (2 * sz p + 1)) :=
    (hself.add (.const 1)).mul (((PolyBounded.const 2).mul hself).add (.const 1))
  have hstep : ComputableInPolyTime
      (fun q : ((RawInstance × List (Option ℕ)) × List ℕ) × ℕ =>
        envyPrevRaw q.1.1.1 q.1.1.2 (q.1.2.headD 0) :: q.1.2)
      (encPair (encPair encEnvyCycleIn (encList encUnary)) encUnary) (encList encUnary) := by
    have hp := (fst (encPair encEnvyCycleIn (encList encUnary)) encUnary).fst'
    have hacc := (fst (encPair encEnvyCycleIn (encList encUnary)) encUnary).snd'
    have hhd := (headD (encA := encUnary) (encL := encList encUnary) 0).comp hacc
    exact (cons encUnary).comp ((computableInPolyTime_envyPrevRaw.comp (hp.prod hhd)).prod hacc)
  have hfold : ComputableInPolyTime
      (fun p : RawInstance × List (Option ℕ) =>
        (List.range p.1.length).foldl
          (fun acc _ => envyPrevRaw p.1 p.2 (acc.headD 0) :: acc) [0])
      encEnvyCycleIn (encList encUnary) := by
    refine foldlWith (encP := encEnvyCycleIn) (encA := encUnary) (encL := encList encUnary)
      (encB := encList encUnary)
      (par := id) (list := fun p => List.range p.1.length) (init := fun _ => [0])
      (step := fun p acc _ => envyPrevRaw p.1 p.2 (acc.headD 0) :: acc)
      id' (range.comp hn) (const [0]) hstep hBnd fun p i _ => ?_
    have hinv : ∀ (xs acc : List ℕ), (∀ x ∈ acc, x ≤ p.1.length) →
        let r := xs.foldl (fun a _ => envyPrevRaw p.1 p.2 (a.headD 0) :: a) acc
        r.length = acc.length + xs.length ∧ ∀ x ∈ r, x ≤ p.1.length := by
      intro xs; induction xs with
      | nil => intro acc hacc; exact ⟨by simp, hacc⟩
      | cons _ xs ih =>
        intro acc hacc
        simp only [List.foldl_cons, List.length_cons]
        have hp_le : envyPrevRaw p.1 p.2 (acc.headD 0) ≤ p.1.length :=
          envyPrevRaw_le p.1 p.2 (acc.headD 0)
        have h1 := ih (envyPrevRaw p.1 p.2 (acc.headD 0) :: acc) fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx'
          · exact hp_le
          · exact hacc x hx'
        exact ⟨by simp only [List.length_cons] at h1; omega, h1.2⟩
    obtain ⟨hw_len, hw_bd⟩ := hinv ((List.range p.1.length).take i) [0] fun x hx => by
      rcases List.mem_singleton.1 hx with rfl; exact Nat.zero_le _
    have hV_len : p.1.length ≤ sz p := by
      have h1 := length_le_encInstanceBin p.1
      dsimp only [sz, encEnvyCycleIn]
      rw [length_encPair]
      omega
    have htake_le : ((List.range p.1.length).take i).length ≤ p.1.length :=
      (List.length_take_le' i _).trans (by simp)
    have hlist := length_encList_le encUnary
      (((List.range p.1.length).take i).foldl
        (fun acc _ => envyPrevRaw p.1 p.2 (acc.headD 0) :: acc) [0]) (b := sz p)
      fun x hx => by
        change (List.replicate x true).length ≤ sz p
        rw [List.length_replicate]
        exact (hw_bd x hx).trans hV_len
    simp only [List.length_singleton] at hw_len
    exact hlist.trans (Nat.mul_le_mul_right _ (by omega))
  exact hfold.of_enc_eq fun _ => rfl

private abbrev encExK2 : List ℕ × ℕ ↪ List Bool := encPair (encList encUnary) encUnary

private theorem computableInPolyTime_extractCycleRaw :
    ComputableInPolyTime extractCycleRaw (encList encUnary) (encList encUnary) := by
  have hlen := length_list encUnary
  have htest2 : ComputableInPolyTime
      (fun p : List ℕ × ℕ => (p.1.take p.2).any fun x => x == p.1.getD p.2 0) encExK2 encBool := by
    have htake := listTakeWithInput (fst (encList encUnary) encUnary)
      (snd (encList encUnary) encUnary)
    have htarget := listGetDWithInput (fst (encList encUnary) encUnary)
      (snd (encList encUnary) encUnary) 0
    exact anyWithInput (list := fun p : List ℕ × ℕ => p.1.take p.2)
      (test := fun p x => x == p.1.getD p.2 0) htake
      ((snd encExK2 encUnary).beq (htarget.comp (fst encExK2 encUnary)))
  have hfk2 : ComputableInPolyTime
      (fun w : List ℕ => (List.range w.length).find? fun k₂ =>
        (w.take k₂).any fun x => x == w.getD k₂ 0)
      (encList encUnary) (encOption encUnary) :=
    findWithInput (list := fun w : List ℕ => List.range w.length)
      (test := fun w k₂ => (w.take k₂).any fun x => x == w.getD k₂ 0)
      (range.comp hlen) htest2
  have hbody2 : ComputableInPolyTime
      (fun p : List ℕ × ℕ =>
        match (List.range p.2).find? fun k₁ => p.1.getD k₁ 0 == p.1.getD p.2 0 with
        | none => []
        | some k₁ => (p.1.take p.2).drop k₁)
      encExK2 (encList encUnary) := by
    have htarget := listGetDWithInput (fst (encList encUnary) encUnary)
      (snd (encList encUnary) encUnary) 0
    have hfk1 : ComputableInPolyTime
        (fun p : List ℕ × ℕ =>
          (List.range p.2).find? fun k₁ => p.1.getD k₁ 0 == p.1.getD p.2 0)
        encExK2 (encOption encUnary) :=
      findWithInput (list := fun p : List ℕ × ℕ => List.range p.2)
        (test := fun p k₁ => p.1.getD k₁ 0 == p.1.getD p.2 0)
        (range.comp (snd (encList encUnary) encUnary))
        ((listGetDWithInput ((fst (encList encUnary) encUnary).comp (fst encExK2 encUnary))
          (snd encExK2 encUnary) 0).beq (htarget.comp (fst encExK2 encUnary)))
    have hdrop : ComputableInPolyTime
        (fun q : (List ℕ × ℕ) × ℕ => (q.1.1.take q.1.2).drop q.2)
        (encPair encExK2 encUnary) (encList encUnary) :=
      listDropWithInput
        (listTakeWithInput ((fst (encList encUnary) encUnary).comp (fst encExK2 encUnary))
          ((snd (encList encUnary) encUnary).comp (fst encExK2 encUnary)))
        (snd encExK2 encUnary)
    have helim := optionElimWithInput
      (value := fun p : List ℕ × ℕ =>
        (List.range p.2).find? fun k₁ => p.1.getD k₁ 0 == p.1.getD p.2 0)
      (fallback := fun _ => ([] : List ℕ))
      (body := fun p k₁ => (p.1.take p.2).drop k₁)
      hfk1 (const []) hdrop
    exact helim.of_enc_eq fun p => congrArg (encList encUnary) (by
      suffices ∀ (o : Option ℕ) (g : ℕ → List ℕ),
          (match o with | none => [] | some k₁ => g k₁) = o.elim [] g by
        exact this _ _
      intro o g; cases o <;> rfl)
  have hfinal := optionElimWithInput
    (value := fun w : List ℕ => (List.range w.length).find? fun k₂ =>
      (w.take k₂).any fun x => x == w.getD k₂ 0)
    (fallback := fun _ => ([] : List ℕ))
    (body := fun w k₂ =>
      match (List.range k₂).find? fun k₁ => w.getD k₁ 0 == w.getD k₂ 0 with
      | none => []
      | some k₁ => (w.take k₂).drop k₁)
    hfk2 (const []) hbody2
  exact hfinal.of_enc_eq fun w => congrArg (encList encUnary) (by
    rw [extractCycleRaw_eq_match]
    suffices ∀ (o : Option ℕ) (g : ℕ → List ℕ),
        (match o with | none => [] | some k₂ => g k₂) = o.elim [] g by
      exact this _ _
    intro o g; cases o <;> rfl)

private abbrev encRotIn : List ℕ × List (Option ℕ) ↪ List Bool :=
  encPair (encList encUnary) encPartialAllocU

private abbrev encRotE : (List ℕ × List (Option ℕ)) × ℕ ↪ List Bool :=
  encPair encRotIn encUnary

private theorem computableInPolyTime_rotateAlongCycleRaw :
    ComputableInPolyTime
      (fun p : List ℕ × List (Option ℕ) => rotateAlongCycleRaw p.1 p.2)
      encRotIn encPartialAllocU := by
  have hcyc := fst (encList encUnary) encPartialAllocU
  have hpa := snd (encList encUnary) encPartialAllocU
  have hedges : ComputableInPolyTime
      (fun p : List ℕ × List (Option ℕ) => p.1.zip (p.1.tail ++ [p.1.headD 0]))
      encRotIn (encList (encPair encUnary encUnary)) :=
    (zip encUnary encUnary).comp
      (hcyc.prod ((listAppend encUnary).comp
        (((listTail encUnary).comp hcyc).prod
          ((cons encUnary).comp
            (((headD (encA := encUnary) (encL := encList encUnary) 0).comp hcyc).prod
              (const []))))))
  have hbodyB : ComputableInPolyTime
      (fun q : (List ℕ × List (Option ℕ)) × ℕ =>
        match (q.1.1.zip (q.1.1.tail ++ [q.1.1.headD 0])).find? fun e => e.2 == q.2 with
        | none => some q.2
        | some e => some e.1)
      encRotE (encOption encUnary) := by
    have hfind := findWithInput
      (list := fun q : (List ℕ × List (Option ℕ)) × ℕ =>
        q.1.1.zip (q.1.1.tail ++ [q.1.1.headD 0]))
      (test := fun q e => e.2 == q.2)
      (hedges.comp (fst encRotIn encUnary))
      (((snd encRotE (encPair encUnary encUnary)).snd').beq
        ((snd encRotIn encUnary).comp (fst encRotE (encPair encUnary encUnary))))
    have helim := optionElimWithInput
      (value := fun q : (List ℕ × List (Option ℕ)) × ℕ =>
        (q.1.1.zip (q.1.1.tail ++ [q.1.1.headD 0])).find? fun e => e.2 == q.2)
      (fallback := fun q : (List ℕ × List (Option ℕ)) × ℕ => some q.2)
      (body := fun _ e => some e.1)
      hfind ((optionSome encUnary).comp (snd encRotIn encUnary))
      ((optionSome encUnary).comp ((snd encRotE (encPair encUnary encUnary)).fst'))
    exact helim.of_enc_eq fun q => congrArg (encOption encUnary) (by
      suffices ∀ (o : Option (ℕ × ℕ)) (d : Option ℕ) (g : ℕ × ℕ → Option ℕ),
          (match o with | none => d | some e => g e) = o.elim d g by
        exact this _ _ _
      intro o d g; cases o <;> rfl)
  have hmapBody : ComputableInPolyTime
      (fun r : (List ℕ × List (Option ℕ)) × Option ℕ =>
        match r.2 with
        | none => none
        | some b =>
          match (r.1.1.zip (r.1.1.tail ++ [r.1.1.headD 0])).find? fun e => e.2 == b with
          | none => some b
          | some e => some e.1)
      (encPair encRotIn (encOption encUnary)) (encOption encUnary) := by
    have helim := optionElimWithInput
      (value := fun r : (List ℕ × List (Option ℕ)) × Option ℕ => r.2)
      (fallback := fun _ => (none : Option ℕ))
      (body := fun r b =>
        match (r.1.1.zip (r.1.1.tail ++ [r.1.1.headD 0])).find? fun e => e.2 == b with
        | none => some b
        | some e => some e.1)
      (snd encRotIn (encOption encUnary)) (const none)
      (hbodyB.comp (((fst encRotIn (encOption encUnary)).comp
        (fst (encPair encRotIn (encOption encUnary)) encUnary)).prod
        (snd (encPair encRotIn (encOption encUnary)) encUnary)))
    exact helim.of_enc_eq fun r => congrArg (encOption encUnary) (by
      suffices ∀ (o : Option ℕ) (g : ℕ → Option ℕ),
          (match o with | none => none | some b => g b) = o.elim none g by
        exact this _ _
      intro o g; cases o <;> rfl)
  exact mapWithInput (list := fun p : List ℕ × List (Option ℕ) => p.2)
    (f := fun (p : List ℕ × List (Option ℕ)) (o : Option ℕ) => match o with
      | none => none
      | some b =>
        match (p.1.zip (p.1.tail ++ [p.1.headD 0])).find? fun (e : ℕ × ℕ) => e.2 == b with
        | none => some b
        | some e => some e.1)
    hpa hmapBody

private theorem computableInPolyTime_envyCycleStepRaw :
    ComputableInPolyTime (fun p : RawInstance × List (Option ℕ) => envyCycleStepRaw p.1 p.2)
      encEnvyCycleIn encPartialAllocU := by
  have hV := fst encInstanceBin encPartialAllocU
  have hpa := snd encInstanceBin encPartialAllocU
  have hlen_pa := (length_list (encOption encUnary)).comp hpa
  have hlen_V := (length_list (encList encNat)).comp hV
  have hisNone_g : ComputableInPolyTime
      (fun q : (RawInstance × List (Option ℕ)) × ℕ => (q.1.2.getD q.2 none).isNone)
      encEC_I encBool := by
    have hbeq := (listGetDWithInput (hpa.comp (fst encEnvyCycleIn encUnary))
      (snd encEnvyCycleIn encUnary) none).beq (const (encOut := encOption encUnary) none)
    exact hbeq.of_enc_eq fun q => congrArg encBool (by
      dsimp only [Function.comp_apply]
      cases q.1.2.getD q.2 none <;> rfl)
  have hfg : ComputableInPolyTime
      (fun p : RawInstance × List (Option ℕ) =>
        (List.range p.2.length).find? fun g => (p.2.getD g none).isNone)
      encEnvyCycleIn (encOption encUnary) :=
    findWithInput
      (list := fun p : RawInstance × List (Option ℕ) => List.range p.2.length)
      (test := fun p g => (p.2.getD g none).isNone)
      (range.comp hlen_pa) hisNone_g
  have hfs : ComputableInPolyTime
      (fun p : RawInstance × List (Option ℕ) =>
        (List.range p.1.length).find? fun s => isEnvySourceRaw p.1 p.2 s)
      encEnvyCycleIn (encOption encUnary) :=
    findWithInput
      (list := fun p : RawInstance × List (Option ℕ) => List.range p.1.length)
      (test := fun p s => isEnvySourceRaw p.1 p.2 s)
      (range.comp hlen_V) computableInPolyTime_isEnvySourceRaw
  have hrot : ComputableInPolyTime
      (fun p : RawInstance × List (Option ℕ) =>
        rotateAlongCycleRaw (extractCycleRaw (envyWalkRaw p.1 p.2)) p.2)
      encEnvyCycleIn encPartialAllocU :=
    computableInPolyTime_rotateAlongCycleRaw.comp
      ((computableInPolyTime_extractCycleRaw.comp computableInPolyTime_envyWalkRaw).prod hpa)
  have hassign : ComputableInPolyTime
      (fun q : ((RawInstance × List (Option ℕ)) × ℕ) × ℕ =>
        (List.range q.1.1.2.length).map fun idx =>
          if idx == q.1.2 then some q.2 else q.1.1.2.getD idx none)
      encEC_IJ encPartialAllocU := by
    have hrange := range.comp (hlen_pa.comp ((fst encEC_I encUnary).fst'))
    have hcond := (snd encEC_IJ encUnary).beq
      (((fst encEC_I encUnary).snd').comp (fst encEC_IJ encUnary))
    have hthen := (optionSome encUnary).comp
      ((snd encEC_I encUnary).comp (fst encEC_IJ encUnary))
    have helse := listGetDWithInput
      (hpa.comp (((fst encEC_I encUnary).fst').comp (fst encEC_IJ encUnary)))
      (snd encEC_IJ encUnary) none
    exact mapWithInput
      (list := fun q : ((RawInstance × List (Option ℕ)) × ℕ) × ℕ => List.range q.1.1.2.length)
      (f := fun q idx => if idx == q.1.2 then some q.2 else q.1.1.2.getD idx none)
      hrange (hcond.ite hthen helse)
  have hbodyG : ComputableInPolyTime
      (fun r : (RawInstance × List (Option ℕ)) × ℕ =>
        match (List.range r.1.1.length).find? fun s => isEnvySourceRaw r.1.1 r.1.2 s with
        | some s =>
          (List.range r.1.2.length).map fun idx =>
            if idx == r.2 then some s else r.1.2.getD idx none
        | none =>
          rotateAlongCycleRaw (extractCycleRaw (envyWalkRaw r.1.1 r.1.2)) r.1.2)
      encEC_I encPartialAllocU := by
    have helim := optionElimWithInput
      (value := fun r : (RawInstance × List (Option ℕ)) × ℕ =>
        (List.range r.1.1.length).find? fun s => isEnvySourceRaw r.1.1 r.1.2 s)
      (fallback := fun r => rotateAlongCycleRaw (extractCycleRaw (envyWalkRaw r.1.1 r.1.2)) r.1.2)
      (body := fun r s =>
        (List.range r.1.2.length).map fun idx =>
          if idx == r.2 then some s else r.1.2.getD idx none)
      (hfs.comp (fst encEnvyCycleIn encUnary))
      (hrot.comp (fst encEnvyCycleIn encUnary))
      hassign
    exact helim.of_enc_eq fun r => congrArg encPartialAllocU (by
      suffices ∀ (o : Option ℕ) (d : List (Option ℕ)) (g : ℕ → List (Option ℕ)),
          (match o with | some s => g s | none => d) = o.elim d g by
        exact this _ _ _
      intro o d g; cases o <;> rfl)
  have hfinal := optionElimWithInput
    (value := fun p : RawInstance × List (Option ℕ) =>
      (List.range p.2.length).find? fun g => (p.2.getD g none).isNone)
    (fallback := fun p => p.2)
    (body := fun p g =>
      match (List.range p.1.length).find? fun s => isEnvySourceRaw p.1 p.2 s with
      | some s =>
        (List.range p.2.length).map fun idx =>
          if idx == g then some s else p.2.getD idx none
      | none =>
        rotateAlongCycleRaw (extractCycleRaw (envyWalkRaw p.1 p.2)) p.2)
    hfg hpa hbodyG
  exact hfinal.of_enc_eq fun p => congrArg encPartialAllocU (by
    rw [envyCycleStepRaw_eq_match]
    suffices ∀ (o : Option ℕ) (d : List (Option ℕ)) (g : ℕ → List (Option ℕ)),
        (match o with | none => d | some idx => g idx) = o.elim d g by
      exact this _ _ _
    intro o d g; cases o <;> rfl)

/-- **Polynomial-time certificate for `envyCycleEliminationRaw`** (Algorithm 3 &
Lemma `lem:envy-cycle`). -/
theorem computableInPolyTime_envyCycleEliminationRaw :
    ComputableInPolyTime (fun p : RawInstance × List (Option ℕ) => envyCycleEliminationRaw p.1 p.2)
      encEnvyCycleIn encPartialAllocU := by
  have hV := fst encInstanceBin encPartialAllocU
  have hpa := snd encInstanceBin encPartialAllocU
  have hn := (length_list (encList encNat)).comp hV
  have hm := (length_list (encOption encUnary)).comp hpa
  have hsteps : ComputableInPolyTime
      (fun p : RawInstance × List (Option ℕ) => (p.2.length + 1) * (p.1.length * p.1.length + 1))
      encEnvyCycleIn encUnary :=
    unary_mul.comp
      ((unary_add.comp (hm.prod (const 1))).prod
        (unary_add.comp ((unary_mul.comp (hn.prod hn)).prod (const 1))))
  let sz : RawInstance × List (Option ℕ) → ℕ := fun p => (encEnvyCycleIn p).length
  have hself : PolyBounded sz sz := PolyBounded.self
  have hBnd : PolyBounded sz (fun p => sz p * (2 * (sz p + 1) + 1)) :=
    hself.mul (((PolyBounded.const 2).mul (hself.add (.const 1))).add (.const 1))
  have hiter : ComputableInPolyTime
      (fun p : RawInstance × List (Option ℕ) =>
        (envyCycleStepRaw p.1)^[(p.2.length + 1) * (p.1.length * p.1.length + 1)] p.2)
      encEnvyCycleIn encPartialAllocU := by
    refine iterateWith (encIn := encEnvyCycleIn) (encState := encPartialAllocU)
      (encPar := encInstanceBin)
      (par := fun p => p.1)
      (count := fun p => (p.2.length + 1) * (p.1.length * p.1.length + 1))
      (init := fun p => p.2) (step := fun V st => envyCycleStepRaw V st)
      hV hsteps hpa computableInPolyTime_envyCycleStepRaw hBnd fun p k _ => ?_
    have hinv : ∀ t : ℕ,
        let st := (envyCycleStepRaw p.1)^[t] p.2
        st.length = p.2.length ∧ ∀ o ∈ st, (encOption encUnary o).length ≤ sz p + 1 := by
      intro t; induction t with
      | zero =>
        refine ⟨rfl, fun o ho => ?_⟩
        simp only [Function.iterate_zero_apply] at ho
        have h1 := length_le_encPartialAllocU_of_mem ho
        dsimp only [sz, encEnvyCycleIn]
        rw [length_encPair]
        omega
      | succ t ih =>
        obtain ⟨hlen, hbd⟩ := ih
        set st := (envyCycleStepRaw p.1)^[t] p.2
        rw [Function.iterate_succ_apply']
        change (envyCycleStepRaw p.1 st).length = p.2.length ∧
          ∀ o ∈ envyCycleStepRaw p.1 st, (encOption encUnary o).length ≤ sz p + 1
        rw [envyCycleStepRaw_eq_match]
        cases hfg : (List.range st.length).find? (fun g => (st.getD g none).isNone) with
        | none => exact ⟨hlen, hbd⟩
        | some g =>
          cases hfs : (List.range p.1.length).find? (fun s => isEnvySourceRaw p.1 st s) with
          | some s =>
            have hs_lt : s < p.1.length := List.mem_range.1 (List.mem_of_find?_eq_some hfs)
            have hV_le : p.1.length ≤ sz p := by
              have h1 := length_le_encInstanceBin p.1
              dsimp only [sz, encEnvyCycleIn]
              rw [length_encPair]
              omega
            refine ⟨by simp [hlen], fun o ho => ?_⟩
            obtain ⟨idx, hidx, rfl⟩ := List.mem_map.1 ho
            have hidx_lt : idx < st.length := List.mem_range.1 hidx
            by_cases h : idx = g
            · subst h
              simp only [beq_self_eq_true, ↓reduceIte, encOption_some, List.length_cons]
              have hlen_s : (encUnary s).length = s := List.length_replicate
              omega
            · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte,
                List.getD_eq_getElem _ _ hidx_lt]
              exact hbd _ (List.getElem_mem hidx_lt)
          | none =>
            set cyc := extractCycleRaw (envyWalkRaw p.1 st)
            have hcyc_le : ∀ x ∈ cyc, x ≤ p.1.length := by
              intro x hx
              have hx_w : x ∈ envyWalkRaw p.1 st := mem_extractCycleRaw_mem _ hx
              have hgen : ∀ (xs acc : List ℕ), (∀ a ∈ acc, a ≤ p.1.length) →
                  ∀ a ∈ xs.foldl (fun b _ => envyPrevRaw p.1 st (b.headD 0) :: b) acc,
                    a ≤ p.1.length := by
                intro xs; induction xs with
                | nil => intro acc hacc; exact hacc
                | cons _ xs ihx =>
                  intro acc hacc
                  refine ihx _ fun a ha => ?_
                  rcases List.mem_cons.1 ha with rfl | ha'
                  · exact envyPrevRaw_le p.1 st _
                  · exact hacc a ha'
              exact hgen (List.range p.1.length) [0]
                (fun a ha => by rcases List.mem_singleton.1 ha with rfl; exact Nat.zero_le _) x hx_w
            have hV_le : p.1.length ≤ sz p := by
              have h1 := length_le_encInstanceBin p.1
              dsimp only [sz, encEnvyCycleIn]
              rw [length_encPair]
              omega
            refine ⟨by rw [rotateAlongCycleRaw_length, hlen], fun o ho => ?_⟩
            rcases mem_rotateAlongCycleRaw_cases cyc st ho with rfl | ho_in | ⟨a, ha_cyc, rfl⟩
            · simp [encOption_none]
            · exact hbd o ho_in
            · simp only [encOption_some, List.length_cons]
              have hlen_a : (encUnary a).length = a := List.length_replicate
              have := hcyc_le a ha_cyc
              omega
    obtain ⟨hlen, hbd⟩ := hinv k
    have hm_le : p.2.length ≤ sz p := by
      have h1 := length_le_encPartialAllocU p.2
      dsimp only [sz, encEnvyCycleIn]
      rw [length_encPair]
      omega
    have hlist := length_encList_le (encOption encUnary) ((envyCycleStepRaw p.1)^[k] p.2)
      (b := sz p + 1) hbd
    rw [hlen] at hlist
    exact hlist.trans (Nat.mul_le_mul_right _ hm_le)
  exact hiter.of_enc_eq fun _ => rfl

private abbrev encECBin : RawInstance × List (Option ℕ) ↪ List Bool :=
  encPair encInstanceBin encPartialAlloc

private abbrev encECBinN : (RawInstance × List (Option ℕ)) × ℕ ↪ List Bool :=
  encPair encECBin encNat

/-- **Lemma `lem:envy-cycle` (`main.tex:691-705`, polynomial-time version)**: there exists a
polynomial-time algorithm (in `ComputableInPolyTime`) that turns any valid `α`-`EF1` partial
allocation (`α ≤ 1`) into a complete `α`-`EF1` allocation without decreasing any agent's
valuation. -/
theorem lemma_envy_cycle_poly :
    ∃ f : RawInstance × List (Option ℕ) → List (Option ℕ),
      ComputableInPolyTime f (encPair encInstanceBin encPartialAlloc) encPartialAlloc ∧
      ∀ {n m : ℕ}, 0 < n → ∀ (V : RawInstance) (hV : IsValidInstance n m V)
        (pa : List (Option ℕ)) (hpa : IsValidPartialAlloc n m pa) {α : ℝ},
        α ≤ 1 →
        IsApproxEF1 (toAdditiveValuation V hV) α (toBundleAllocation pa hpa) →
        ∃ hpa' : IsValidPartialAlloc n m (f (V, pa)),
          (toBundleAllocation (f (V, pa)) hpa').IsComplete ∧
          IsApproxEF1 (toAdditiveValuation V hV) α (toBundleAllocation (f (V, pa)) hpa') ∧
          ∀ i : Fin n,
            (toAdditiveValuation V hV).bundleVal i ((toBundleAllocation pa hpa).bundle i) ≤
            (toAdditiveValuation V hV).bundleVal i ((toBundleAllocation (f (V, pa)) hpa').bundle i)
    := by
  let toUnaryClamped : RawInstance × List (Option ℕ) → List (Option ℕ) := fun p =>
    p.2.map fun o =>
      match o with
      | none => none
      | some i => (List.range p.1.length).find? fun a => a == i
  let f : RawInstance × List (Option ℕ) → List (Option ℕ) := fun p =>
    envyCycleEliminationRaw p.1 (toUnaryClamped p)
  have hclamp_eq : ∀ {n m : ℕ} (V : RawInstance) (hV : IsValidInstance n m V)
      (pa : List (Option ℕ)), IsValidPartialAlloc n m pa → toUnaryClamped (V, pa) = pa := by
    intro n m V hV pa hpa
    dsimp only [toUnaryClamped]
    have hgen : ∀ l : List (Option ℕ), (∀ a, some a ∈ l → a < n) →
        (l.map fun o => match o with
          | none => none
          | some i => (List.range V.length).find? fun a => a == i) = l := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons o l ih =>
        intro hl
        rw [List.map_cons, ih fun a ha => hl a (List.mem_cons_of_mem _ ha)]
        cases o with
        | none => rfl
        | some i =>
          have hi : i < V.length := hV.1.symm ▸ hl i (List.mem_cons_self ..)
          cases hf : (List.range V.length).find? (fun a => a == i) with
          | none =>
            exfalso
            exact List.find?_eq_none.1 hf i (List.mem_range.2 hi) (beq_self_eq_true i)
          | some a =>
            have hf0 := List.find?_some hf
            have ha : a = i := beq_iff_eq.1 hf0
            subst ha
            dsimp only
            rw [hf]
    exact hgen pa fun a ha => hpa.2 (some a) ha a rfl
  have hclamp_poly : ComputableInPolyTime toUnaryClamped encECBin encPartialAllocU := by
    have hV := fst encInstanceBin encPartialAlloc
    have hpa := snd encInstanceBin encPartialAlloc
    have hrange := range.comp ((length_list (encList encNat)).comp hV)
    have hbodyI : ComputableInPolyTime
        (fun q : (RawInstance × List (Option ℕ)) × ℕ =>
          (List.range q.1.1.length).find? fun a => a == q.2)
        encECBinN (encOption encUnary) :=
      findWithInput
        (list := fun q : (RawInstance × List (Option ℕ)) × ℕ => List.range q.1.1.length)
        (test := fun q a => a == q.2)
        (hrange.comp (fst encECBin encNat))
        ((unary_to_binary.comp (snd encECBinN encUnary)).beq
          ((snd encECBin encNat).comp (fst encECBinN encUnary)))
    have hmapBody : ComputableInPolyTime
        (fun r : (RawInstance × List (Option ℕ)) × Option ℕ =>
          match r.2 with
          | none => none
          | some i => (List.range r.1.1.length).find? fun a => a == i)
        (encPair encECBin (encOption encNat)) (encOption encUnary) := by
      have helim := optionElimWithInput
        (value := fun r : (RawInstance × List (Option ℕ)) × Option ℕ => r.2)
        (fallback := fun _ => (none : Option ℕ))
        (body := fun r i => (List.range r.1.1.length).find? fun a => a == i)
        (snd encECBin (encOption encNat)) (const none)
        (hbodyI.comp (((fst encECBin (encOption encNat)).comp
          (fst (encPair encECBin (encOption encNat)) encNat)).prod
          (snd (encPair encECBin (encOption encNat)) encNat)))
      exact helim.of_enc_eq fun r => congrArg (encOption encUnary) (by
        suffices ∀ (o : Option ℕ) (g : ℕ → Option ℕ),
            (match o with | none => none | some i => g i) = o.elim none g by
          exact this _ _
        intro o g; cases o <;> rfl)
    exact mapWithInput (list := fun p : RawInstance × List (Option ℕ) => p.2)
      (f := fun p o => match o with
        | none => none
        | some i => (List.range p.1.length).find? fun a => a == i)
      hpa hmapBody
  have hf_poly : ComputableInPolyTime f (encPair encInstanceBin encPartialAlloc) encPartialAlloc :=
    computableInPolyTime_encPartialAllocU_to_bin.comp
      (computableInPolyTime_envyCycleEliminationRaw.comp
        ((fst encInstanceBin encPartialAlloc).prod hclamp_poly))
  refine ⟨f, hf_poly, fun hn V hV pa hpa α hα hef1 => ?_⟩
  have hfeq : f (V, pa) = envyCycleEliminationRaw V pa := by
    dsimp only [f]; rw [hclamp_eq V hV pa hpa]
  obtain ⟨hpa', hcomp, hef1', hmono⟩ := envyCycleEliminationRaw_spec hn V hV pa hpa hα hef1
  have halloc_eq : toBundleAllocation (f (V, pa)) (hfeq.symm ▸ hpa') =
      toBundleAllocation (envyCycleEliminationRaw V pa) hpa' := by
    ext a g
    rw [mem_toBundleAllocation, mem_toBundleAllocation, hfeq]
  refine ⟨hfeq.symm ▸ hpa', ?_, ?_, fun i => ?_⟩
  · rw [halloc_eq]; exact hcomp
  · rw [halloc_eq]; exact hef1'
  · rw [bundleVal_toBundleAllocation_eq_rawAllocVal V hV pa hpa i i,
      bundleVal_toBundleAllocation_eq_rawAllocVal V hV (f (V, pa)) (hfeq.symm ▸ hpa') i i, hfeq]
    exact_mod_cast hmono i.val i.isLt

end EnvyCyclePolyTimeCert

end Papers.arxiv_2409_01963
