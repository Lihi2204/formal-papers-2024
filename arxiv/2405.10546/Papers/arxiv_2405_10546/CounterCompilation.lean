module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MIT Hardness Group, Erik D. Demaine, Lilly
   Hall, Hayashi Layers, Ricardo Ruiz, Naveen Venkat, "You Can't Solve These Super Mario Bros.
   Levels: Undecidable Mario Games", arXiv:2405.10546, https://arxiv.org/abs/2405.10546, DOI:
   https://doi.org/10.1016/j.tcs.2025.115549. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10546.CounterMachines
public import CslibFrontier.Computability.Machines.Turing.TM2.PartrecToTM2
import CslibFrontier.Foundations.Computability.ComputablePred
import Mathlib.Computability.PartrecBasis
import Mathlib.Tactic.FinCases

/-!
# Compilation of Universal TM2 Stack Machines to Counter Machines

This module compiles Mathlib's finite-support universal `TM2` stack machine
(`Turing.PartrecToTM2.finProgram`) into a 6-counter machine using base-5 stack encoding, and
proves unconditionally under standard Lean axioms that `CounterHalts` is `REHard` and
`REComplete` (`counterHalts_reHard`, `counterHalts_reComplete`).
-/

public section

namespace Papers.arxiv_2405_10546

section Compiler

open Turing Turing.PartrecToTM2 Turing.ToPartrec

/-- Map stack symbol `Γ'` to `1..4` for base-5 stack encoding. -/
@[expose] def gammaCode : Γ' → ℕ
  | .consₗ => 1
  | .cons => 2
  | .bit0 => 3
  | .bit1 => 4

/-- Inverse map from `Fin 5` to `Option Γ'`. -/
@[expose] def codeToOptionGamma (i : Fin 5) : Option Γ' :=
  match i.1 with
  | 0 => none
  | 1 => some .consₗ
  | 2 => some .cons
  | 3 => some .bit0
  | _ => some .bit1

/-- Index of `Option Γ'` in `Fin 5`. -/
@[expose] def optionGammaIdx : Option Γ' → Fin 5
  | none => 0
  | some .consₗ => 1
  | some .cons => 2
  | some .bit0 => 3
  | some .bit1 => 4

private theorem codeToOptionGamma_optionGammaIdx (o : Option Γ') :
    codeToOptionGamma (optionGammaIdx o) = o := by
  rcases o with _ | x
  · rfl
  · cases x <;> rfl

/-- Counter index for each of the four TM2 stacks (`0..3`), reserving `4` for scratch and `5` as
a permanent zero counter. -/
@[expose] def stackReg : K' → ℕ
  | .main => 0
  | .rev => 1
  | .aux => 2
  | .stack => 3

/-- Base-5 encoding of a stack `List Γ'` as a natural number (`[] ↦ 0`,
`x :: xs ↦ gammaCode x + 5 * encStack xs`). -/
@[expose] def encStack : List Γ' → ℕ
  | [] => 0
  | x :: xs => gammaCode x + 5 * encStack xs

/-- Encode all four TM2 stacks together with `scratch = 0` and `zero = 0` as a 6-counter
register list. -/
@[expose] def encRegs (S : ∀ _ : K', List Γ') : List ℕ :=
  [encStack (S .main), encStack (S .rev), encStack (S .aux), encStack (S .stack), 0, 0]

private theorem encRegs_length (S : ∀ _ : K', List Γ') : (encRegs S).length = 6 := rfl

private theorem encRegs_getD_stack (S : ∀ _ : K', List Γ') (k : K') :
    (encRegs S).getD (stackReg k) 0 = encStack (S k) := by
  cases k <;> rfl

private theorem encRegs_getD_scratch (S : ∀ _ : K', List Γ') :
    (encRegs S).getD 4 0 = 0 := rfl

private theorem encRegs_getD_zero (S : ∀ _ : K', List Γ') :
    (encRegs S).getD 5 0 = 0 := rfl

private theorem encRegs_set_stack (S : ∀ _ : K', List Γ') (k : K') (l : List Γ') :
    (encRegs S).set (stackReg k) (encStack l) = encRegs (Function.update S k l) := by
  cases k <;> rfl

private theorem gammaCode_bounds (x : Γ') : 1 ≤ gammaCode x ∧ gammaCode x ≤ 4 := by
  cases x <;> simp [gammaCode]

/-- Compile a TM2 `Stmt` at known local variable `v : Option Γ'` starting at `basePC`, returning
`(code, entryPC)` where `code` occupies `[basePC .. basePC + code.length - 1]`. -/
def compileStmt {Λ : Type} (entry : Λ → Option Γ' → ℕ) :
    TM2.Stmt (fun _ : K' => Γ') Λ (Option Γ') → Option Γ' → ℕ →
      List CounterInstr × ℕ
  | .push k f q, v, base =>
      let d := gammaCode (f v)
      let pb := pushBlock base (stackReg k) d
      let (qCode, qEntry) := compileStmt entry q v (base + pb.length + 1)
      (pb ++ [.jz 5 qEntry] ++ qCode, base)
  | .pop k f q, v, base =>
      let (c0, t0) := compileStmt entry q (f v none) base
      let p1 := base + c0.length
      let (c1, t1) := compileStmt entry q (f v (some .consₗ)) p1
      let p2 := p1 + c1.length
      let (c2, t2) := compileStmt entry q (f v (some .cons)) p2
      let p3 := p2 + c2.length
      let (c3, t3) := compileStmt entry q (f v (some .bit0)) p3
      let p4 := p3 + c3.length
      let (c4, t4) := compileStmt entry q (f v (some .bit1)) p4
      let popPC := p4 + c4.length
      let pBlk := popBlock popPC (stackReg k) t0 t1 t2 t3 t4
      (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ pBlk, popPC)
  | .peek k f q, v, base =>
      let (c0, t0) := compileStmt entry q (f v none) base
      let p1 := base + c0.length
      let (c1, t1) := compileStmt entry q (f v (some .consₗ)) p1
      let p2 := p1 + c1.length
      let (c2, t2) := compileStmt entry q (f v (some .cons)) p2
      let p3 := p2 + c2.length
      let (c3, t3) := compileStmt entry q (f v (some .bit0)) p3
      let p4 := p3 + c3.length
      let (c4, t4) := compileStmt entry q (f v (some .bit1)) p4
      let r1 := p4 + c4.length
      let pb1 := pushBlock r1 (stackReg k) 1 ++ [.jz 5 t1]
      let r2 := r1 + pb1.length
      let pb2 := pushBlock r2 (stackReg k) 2 ++ [.jz 5 t2]
      let r3 := r2 + pb2.length
      let pb3 := pushBlock r3 (stackReg k) 3 ++ [.jz 5 t3]
      let r4 := r3 + pb3.length
      let pb4 := pushBlock r4 (stackReg k) 4 ++ [.jz 5 t4]
      let popPC := r4 + pb4.length
      let pBlk := popBlock popPC (stackReg k) t0 r1 r2 r3 r4
      (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ pb1 ++ pb2 ++ pb3 ++ pb4 ++ pBlk, popPC)
  | .load a q, v, base => compileStmt entry q (a v) base
  | .branch p q₁ q₂, v, base =>
      if p v then compileStmt entry q₁ v base else compileStmt entry q₂ v base
  | .goto f, v, base => ([.jz 5 (entry (f v) v)], base)
  | .halt, _, base => ([.halt], base)

private theorem stackReg_lt (k : K') : stackReg k < 4 := by
  cases k <;> decide

private theorem reaches_compileStmt {Λ : Type} {entry : Λ → Option Γ' → ℕ}
    {instrs : List CounterInstr}
    (stmt : TM2.Stmt (fun _ : K' => Γ') Λ (Option Γ')) (v : Option Γ') (base : ℕ)
    (hcode : CodeAt instrs base (compileStmt entry stmt v base).1)
    (S : ∀ _ : K', List Γ') :
    let res := TM2.stepAux stmt v S
    match res.l with
    | some l' =>
        CounterReaches instrs ⟨(compileStmt entry stmt v base).2, encRegs S⟩
          ⟨entry l' res.var, encRegs res.stk⟩
    | none =>
        ∃ hpc, CounterReaches instrs ⟨(compileStmt entry stmt v base).2, encRegs S⟩
          ⟨hpc, encRegs res.stk⟩ ∧ instrs[hpc]? = some .halt := by
  induction stmt generalizing v base S with
  | push k f q ih =>
    simp only [compileStmt, TM2.stepAux]
    set d := gammaCode (f v)
    set pb := pushBlock base (stackReg k) d
    have hc1 : CodeAt instrs base pb :=
      codeAt_append_left (codeAt_append_left hcode)
    have hj : instrs[base + pb.length]? =
        some (.jz 5 (compileStmt entry q v (base + pb.length + 1)).2) := by
      have hmid := codeAt_append_right (codeAt_append_left hcode)
      simpa using hmid 0 (by simp)
    have hcq : CodeAt instrs (base + pb.length + 1)
        (compileStmt entry q v (base + pb.length + 1)).1 :=
      codeAt_append_right_of_eq hcode
        (by simp only [pb, d, List.length_append, List.length_singleton, Nat.add_assoc])
    have hpush := reaches_pushBlock (stackReg_lt k) hc1 (encRegs S) (encRegs_length S)
      (encRegs_getD_scratch S) (encRegs_getD_zero S)
    have hpbl : base + 12 + d = base + pb.length := by
      rw [pushBlock_length]; omega
    have hreg : (encRegs S).set (stackReg k) (d + 5 * (encRegs S).getD (stackReg k) 0) =
        encRegs (Function.update S k (f v :: S k)) := by
      rw [← encRegs_set_stack, encRegs_getD_stack]
      rfl
    rw [hpbl, hreg] at hpush
    have hstepj : stepCounter instrs
        ⟨base + pb.length, encRegs (Function.update S k (f v :: S k))⟩ =
        some ⟨(compileStmt entry q v (base + pb.length + 1)).2,
          encRegs (Function.update S k (f v :: S k))⟩ := by
      rw [stepCounter_eq, hj]; dsimp only; simp only [encRegs_getD_zero, ↓reduceIte]
    have hih := ih v (base + pb.length + 1) hcq (Function.update S k (f v :: S k))
    dsimp at hih ⊢
    cases hres : (TM2.stepAux q v (Function.update S k (f v :: S k))).l with
    | some l' =>
      rw [hres] at hih
      exact Relation.ReflTransGen.trans hpush
        (Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstepj) hih)
    | none =>
      rw [hres] at hih
      obtain ⟨hpc, hr, hh⟩ := hih
      exact ⟨hpc, Relation.ReflTransGen.trans hpush
        (Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstepj) hr), hh⟩
  | pop k f q ih =>
    simp only [compileStmt, TM2.stepAux]
    set r0 := compileStmt entry q (f v none) base
    set p1 := base + r0.1.length
    set r1 := compileStmt entry q (f v (some .consₗ)) p1
    set p2 := p1 + r1.1.length
    set r2 := compileStmt entry q (f v (some .cons)) p2
    set p3 := p2 + r2.1.length
    set r3 := compileStmt entry q (f v (some .bit0)) p3
    set p4 := p3 + r3.1.length
    set r4 := compileStmt entry q (f v (some .bit1)) p4
    set popPC := p4 + r4.1.length
    set pBlk := popBlock popPC (stackReg k) r0.2 r1.2 r2.2 r3.2 r4.2
    have hcode4 : CodeAt instrs base (r0.1 ++ r1.1 ++ r2.1 ++ r3.1 ++ r4.1) :=
      codeAt_append_left hcode
    have hcode3 : CodeAt instrs base (r0.1 ++ r1.1 ++ r2.1 ++ r3.1) :=
      codeAt_append_left hcode4
    have hcode2 : CodeAt instrs base (r0.1 ++ r1.1 ++ r2.1) :=
      codeAt_append_left hcode3
    have hcode1 : CodeAt instrs base (r0.1 ++ r1.1) :=
      codeAt_append_left hcode2
    have hc0 : CodeAt instrs base r0.1 := codeAt_append_left hcode1
    have hc1 : CodeAt instrs p1 r1.1 := codeAt_append_right hcode1
    have hc2 : CodeAt instrs p2 r2.1 :=
      codeAt_append_right_of_eq hcode2
        (by dsimp only [p2, p1, r0, r1]; simp only [List.length_append, Nat.add_assoc])
    have hc3 : CodeAt instrs p3 r3.1 :=
      codeAt_append_right_of_eq hcode3
        (by dsimp only [p3, p2, p1, r0, r1, r2]; simp only [List.length_append, Nat.add_assoc])
    have hc4 : CodeAt instrs p4 r4.1 :=
      codeAt_append_right_of_eq hcode4
        (by
          dsimp only [p4, p3, p2, p1, r0, r1, r2, r3]
          simp only [List.length_append, Nat.add_assoc])
    have hblk : CodeAt instrs popPC pBlk :=
      codeAt_append_right_of_eq hcode
        (by
          dsimp only [popPC, p4, p3, p2, p1, r0, r1, r2, r3, r4]
          simp only [List.length_append, Nat.add_assoc])
    cases hk : S k with
    | nil =>
      have hk0 : (encRegs S).getD (stackReg k) 0 = 0 := by
        rw [encRegs_getD_stack, hk]; rfl
      have hpop := reaches_popBlock_empty hblk (encRegs S) hk0
      have hreg : encRegs (Function.update S k ([] : List Γ')) = encRegs S := by
        rw [← encRegs_set_stack]
        exact list_set_getD_eq
          (by rw [encRegs_length]; exact Nat.lt_trans (stackReg_lt k) (by decide))
          (by simp only [encStack]; exact hk0)
      have hih := ih (f v none) base hc0 (Function.update S k ([] : List Γ'))
      simp only [List.head?_nil, List.tail_nil]
      rw [hreg] at hih
      dsimp only at hih ⊢
      cases hres : (TM2.stepAux q (f v none) (Function.update S k [])).l with
      | some l' => rw [hres] at hih; exact Relation.ReflTransGen.trans hpop hih
      | none =>
        rw [hres] at hih
        obtain ⟨hpc, hr, hh⟩ := hih
        exact ⟨hpc, Relation.ReflTransGen.trans hpop hr, hh⟩
    | cons x xs =>
      have hxb := gammaCode_bounds x
      have hrk : (encRegs S).getD (stackReg k) 0 = gammaCode x + 5 * encStack xs := by
        rw [encRegs_getD_stack, hk]; rfl
      have hpop := reaches_popBlock_cons (stackReg_lt k) hblk hxb.1 hxb.2
        (encRegs S) (encRegs_length S) (encRegs_getD_scratch S) (encRegs_getD_zero S) hrk
      rw [encRegs_set_stack] at hpop
      simp only [List.head?_cons, List.tail_cons]
      cases x with
      | consₗ =>
        have hih := ih (f v (some .consₗ)) p1 hc1 (Function.update S k xs)
        dsimp at hih ⊢
        cases hres : (TM2.stepAux q (f v (some .consₗ)) (Function.update S k xs)).l with
        | some l' => rw [hres] at hih; exact Relation.ReflTransGen.trans hpop hih
        | none =>
          rw [hres] at hih
          obtain ⟨hpc, hr, hh⟩ := hih
          exact ⟨hpc, Relation.ReflTransGen.trans hpop hr, hh⟩
      | cons =>
        have hih := ih (f v (some .cons)) p2 hc2 (Function.update S k xs)
        dsimp at hih ⊢
        cases hres : (TM2.stepAux q (f v (some .cons)) (Function.update S k xs)).l with
        | some l' => rw [hres] at hih; exact Relation.ReflTransGen.trans hpop hih
        | none =>
          rw [hres] at hih
          obtain ⟨hpc, hr, hh⟩ := hih
          exact ⟨hpc, Relation.ReflTransGen.trans hpop hr, hh⟩
      | bit0 =>
        have hih := ih (f v (some .bit0)) p3 hc3 (Function.update S k xs)
        dsimp at hih ⊢
        cases hres : (TM2.stepAux q (f v (some .bit0)) (Function.update S k xs)).l with
        | some l' => rw [hres] at hih; exact Relation.ReflTransGen.trans hpop hih
        | none =>
          rw [hres] at hih
          obtain ⟨hpc, hr, hh⟩ := hih
          exact ⟨hpc, Relation.ReflTransGen.trans hpop hr, hh⟩
      | bit1 =>
        have hih := ih (f v (some .bit1)) p4 hc4 (Function.update S k xs)
        dsimp at hih ⊢
        cases hres : (TM2.stepAux q (f v (some .bit1)) (Function.update S k xs)).l with
        | some l' => rw [hres] at hih; exact Relation.ReflTransGen.trans hpop hih
        | none =>
          rw [hres] at hih
          obtain ⟨hpc, hr, hh⟩ := hih
          exact ⟨hpc, Relation.ReflTransGen.trans hpop hr, hh⟩
  | peek k f q ih =>
    simp only [compileStmt, TM2.stepAux]
    set r0 := compileStmt entry q (f v none) base
    set p1 := base + r0.1.length
    set r1 := compileStmt entry q (f v (some .consₗ)) p1
    set p2 := p1 + r1.1.length
    set r2 := compileStmt entry q (f v (some .cons)) p2
    set p3 := p2 + r2.1.length
    set r3 := compileStmt entry q (f v (some .bit0)) p3
    set p4 := p3 + r3.1.length
    set r4 := compileStmt entry q (f v (some .bit1)) p4
    set q1 := p4 + r4.1.length
    set pb1 := pushBlock q1 (stackReg k) 1 ++ [.jz 5 r1.2]
    set q2 := q1 + pb1.length
    set pb2 := pushBlock q2 (stackReg k) 2 ++ [.jz 5 r2.2]
    set q3 := q2 + pb2.length
    set pb3 := pushBlock q3 (stackReg k) 3 ++ [.jz 5 r3.2]
    set q4 := q3 + pb3.length
    set pb4 := pushBlock q4 (stackReg k) 4 ++ [.jz 5 r4.2]
    set popPC := q4 + pb4.length
    set pBlk := popBlock popPC (stackReg k) r0.2 q1 q2 q3 q4
    have hpb4c :
        CodeAt instrs base (r0.1 ++ r1.1 ++ r2.1 ++ r3.1 ++ r4.1 ++ pb1 ++ pb2 ++ pb3 ++ pb4) :=
      codeAt_append_left hcode
    have hpb3c : CodeAt instrs base (r0.1 ++ r1.1 ++ r2.1 ++ r3.1 ++ r4.1 ++ pb1 ++ pb2 ++ pb3) :=
      codeAt_append_left hpb4c
    have hpb2c : CodeAt instrs base (r0.1 ++ r1.1 ++ r2.1 ++ r3.1 ++ r4.1 ++ pb1 ++ pb2) :=
      codeAt_append_left hpb3c
    have hpb1c : CodeAt instrs base (r0.1 ++ r1.1 ++ r2.1 ++ r3.1 ++ r4.1 ++ pb1) :=
      codeAt_append_left hpb2c
    have hc4c : CodeAt instrs base (r0.1 ++ r1.1 ++ r2.1 ++ r3.1 ++ r4.1) :=
      codeAt_append_left hpb1c
    have hc3c : CodeAt instrs base (r0.1 ++ r1.1 ++ r2.1 ++ r3.1) := codeAt_append_left hc4c
    have hc2c : CodeAt instrs base (r0.1 ++ r1.1 ++ r2.1) := codeAt_append_left hc3c
    have hc1c : CodeAt instrs base (r0.1 ++ r1.1) := codeAt_append_left hc2c
    have hc0 : CodeAt instrs base r0.1 := codeAt_append_left hc1c
    have hc1 : CodeAt instrs p1 r1.1 := codeAt_append_right hc1c
    have hc2 : CodeAt instrs p2 r2.1 :=
      codeAt_append_right_of_eq hc2c
        (by dsimp only [p2, p1, r0, r1]; simp only [List.length_append, Nat.add_assoc])
    have hc3 : CodeAt instrs p3 r3.1 :=
      codeAt_append_right_of_eq hc3c
        (by dsimp only [p3, p2, p1, r0, r1, r2]; simp only [List.length_append, Nat.add_assoc])
    have hc4 : CodeAt instrs p4 r4.1 :=
      codeAt_append_right_of_eq hc4c
        (by
          dsimp only [p4, p3, p2, p1, r0, r1, r2, r3]
          simp only [List.length_append, Nat.add_assoc])
    have hpb1 : CodeAt instrs q1 pb1 :=
      codeAt_append_right_of_eq hpb1c
        (by
          dsimp only [q1, p4, p3, p2, p1, r0, r1, r2, r3, r4]
          simp only [List.length_append, Nat.add_assoc])
    have hpb2 : CodeAt instrs q2 pb2 :=
      codeAt_append_right_of_eq hpb2c
        (by
          dsimp only [q2, q1, p4, p3, p2, p1, r0, r1, r2, r3, r4, pb1]
          simp only [List.length_append, Nat.add_assoc])
    have hpb3 : CodeAt instrs q3 pb3 :=
      codeAt_append_right_of_eq hpb3c
        (by
          dsimp only [q3, q2, q1, p4, p3, p2, p1, r0, r1, r2, r3, r4, pb1, pb2]
          simp only [List.length_append, Nat.add_assoc])
    have hpb4 : CodeAt instrs q4 pb4 :=
      codeAt_append_right_of_eq hpb4c
        (by
          dsimp only [q4, q3, q2, q1, p4, p3, p2, p1, r0, r1, r2, r3, r4, pb1, pb2, pb3]
          simp only [List.length_append, Nat.add_assoc])
    have hblk : CodeAt instrs popPC pBlk :=
      codeAt_append_right_of_eq hcode
        (by
          dsimp only [popPC, q4, q3, q2, q1, p4, p3, p2, p1, r0, r1, r2, r3, r4, pb1, pb2, pb3, pb4]
          simp only [List.length_append, Nat.add_assoc])
    have restore_push : ∀ qj d tj
        (hcj : CodeAt instrs qj (pushBlock qj (stackReg k) d ++ [.jz 5 tj]))
        (xs : List Γ'),
        CounterReaches instrs ⟨qj, encRegs (Function.update S k xs)⟩
          ⟨tj, (encRegs (Function.update S k xs)).set (stackReg k) (d + 5 * encStack xs)⟩ := by
      intro qj d tj hcj xs
      have hp := reaches_pushBlock (stackReg_lt k) (codeAt_append_left hcj)
        (encRegs (Function.update S k xs)) (encRegs_length _)
        (encRegs_getD_scratch _) (encRegs_getD_zero _)
      rw [encRegs_getD_stack, Function.update_self] at hp
      have hj : instrs[qj + (pushBlock qj (stackReg k) d).length]? = some (.jz 5 tj) := by
        have hmid := codeAt_append_right hcj
        simpa using hmid 0 (by simp)
      have hj' : instrs[qj + 12 + d]? = some (.jz 5 tj) := by
        rw [show qj + 12 + d = qj + (pushBlock qj (stackReg k) d).length by
          rw [pushBlock_length]; omega]
        exact hj
      have hst : stepCounter instrs
          ⟨qj + 12 + d, (encRegs (Function.update S k xs)).set (stackReg k)
            (d + 5 * encStack xs)⟩ =
          some ⟨tj, (encRegs (Function.update S k xs)).set (stackReg k)
            (d + 5 * encStack xs)⟩ := by
        rw [stepCounter_eq, hj']; dsimp only
        simp only [list_getD_set_ne (by have := stackReg_lt k; omega : stackReg k ≠ 5),
          encRegs_getD_zero, ↓reduceIte]
      exact Relation.ReflTransGen.trans hp (Relation.ReflTransGen.single hst)
    cases hk : S k with
    | nil =>
      have hk0 : (encRegs S).getD (stackReg k) 0 = 0 := by
        rw [encRegs_getD_stack, hk]; rfl
      have hpop := reaches_popBlock_empty hblk (encRegs S) hk0
      have hih := ih (f v none) base hc0 S
      simp only [List.head?_nil]
      dsimp only at hih ⊢
      cases hres : (TM2.stepAux q (f v none) S).l with
      | some l' => rw [hres] at hih; exact Relation.ReflTransGen.trans hpop hih
      | none =>
        rw [hres] at hih
        obtain ⟨hpc, hr, hh⟩ := hih
        exact ⟨hpc, Relation.ReflTransGen.trans hpop hr, hh⟩
    | cons x xs =>
      have hxb := gammaCode_bounds x
      have hrk : (encRegs S).getD (stackReg k) 0 = gammaCode x + 5 * encStack xs := by
        rw [encRegs_getD_stack, hk]; rfl
      have hpop := reaches_popBlock_cons (stackReg_lt k) hblk hxb.1 hxb.2
        (encRegs S) (encRegs_length S) (encRegs_getD_scratch S) (encRegs_getD_zero S) hrk
      rw [encRegs_set_stack] at hpop
      have hrestore : ∀ d (hd : d = gammaCode x),
          (encRegs (Function.update S k xs)).set (stackReg k) (d + 5 * encStack xs) =
            encRegs S := by
        intro d hd
        rw [← encRegs_set_stack, List.set_set]
        exact list_set_getD_eq
          (by rw [encRegs_length]; exact Nat.lt_trans (stackReg_lt k) (by decide))
          (by rw [encRegs_getD_stack, hk, hd]; rfl)
      simp only [List.head?_cons]
      cases x with
      | consₗ =>
        have hrp := restore_push q1 1 r1.2 hpb1 xs
        rw [hrestore 1 rfl] at hrp
        have hih := ih (f v (some .consₗ)) p1 hc1 S
        dsimp at hih ⊢
        cases hres : (TM2.stepAux q (f v (some .consₗ)) S).l with
        | some l' =>
          rw [hres] at hih
          exact Relation.ReflTransGen.trans hpop (Relation.ReflTransGen.trans hrp hih)
        | none =>
          rw [hres] at hih
          obtain ⟨hpc, hr, hh⟩ := hih
          exact ⟨hpc, Relation.ReflTransGen.trans hpop (Relation.ReflTransGen.trans hrp hr), hh⟩
      | cons =>
        have hrp := restore_push q2 2 r2.2 hpb2 xs
        rw [hrestore 2 rfl] at hrp
        have hih := ih (f v (some .cons)) p2 hc2 S
        dsimp at hih ⊢
        cases hres : (TM2.stepAux q (f v (some .cons)) S).l with
        | some l' =>
          rw [hres] at hih
          exact Relation.ReflTransGen.trans hpop (Relation.ReflTransGen.trans hrp hih)
        | none =>
          rw [hres] at hih
          obtain ⟨hpc, hr, hh⟩ := hih
          exact ⟨hpc, Relation.ReflTransGen.trans hpop (Relation.ReflTransGen.trans hrp hr), hh⟩
      | bit0 =>
        have hrp := restore_push q3 3 r3.2 hpb3 xs
        rw [hrestore 3 rfl] at hrp
        have hih := ih (f v (some .bit0)) p3 hc3 S
        dsimp at hih ⊢
        cases hres : (TM2.stepAux q (f v (some .bit0)) S).l with
        | some l' =>
          rw [hres] at hih
          exact Relation.ReflTransGen.trans hpop (Relation.ReflTransGen.trans hrp hih)
        | none =>
          rw [hres] at hih
          obtain ⟨hpc, hr, hh⟩ := hih
          exact ⟨hpc, Relation.ReflTransGen.trans hpop (Relation.ReflTransGen.trans hrp hr), hh⟩
      | bit1 =>
        have hrp := restore_push q4 4 r4.2 hpb4 xs
        rw [hrestore 4 rfl] at hrp
        have hih := ih (f v (some .bit1)) p4 hc4 S
        dsimp at hih ⊢
        cases hres : (TM2.stepAux q (f v (some .bit1)) S).l with
        | some l' =>
          rw [hres] at hih
          exact Relation.ReflTransGen.trans hpop (Relation.ReflTransGen.trans hrp hih)
        | none =>
          rw [hres] at hih
          obtain ⟨hpc, hr, hh⟩ := hih
          exact ⟨hpc, Relation.ReflTransGen.trans hpop (Relation.ReflTransGen.trans hrp hr), hh⟩
  | load a q ih =>
    exact ih (a v) base hcode S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [compileStmt, TM2.stepAux]
    cases hpv : p v
    · simp only [compileStmt, hpv, Bool.false_eq_true, ↓reduceIte] at hcode
      simp only [Bool.cond_false]
      exact ih₂ v base hcode S
    · simp only [compileStmt, hpv, ↓reduceIte] at hcode
      simp only [Bool.cond_true]
      exact ih₁ v base hcode S
  | goto f =>
    simp only [compileStmt, TM2.stepAux]
    simp only [compileStmt] at hcode
    have h0 := stepCounter_at hcode (i := 0) (by simp) (encRegs S)
    simp only [List.getElem_cons_zero, encRegs_getD_zero, ↓reduceIte, Nat.add_zero] at h0
    exact Relation.ReflTransGen.single h0
  | halt =>
    simp only [compileStmt, TM2.stepAux]
    simp only [compileStmt] at hcode
    refine ⟨base, Relation.ReflTransGen.refl, ?_⟩
    simpa using hcode 0 (by simp)

/-- Build the compiled bodies and jump table sequentially for all `(l, v)` pairs. -/
noncomputable def compileBodiesAux (c : ToPartrec.Code)
    (tableEntry : Label c → Option Γ' → ℕ) :
    List (Label c × Option Γ') → ℕ → List CounterInstr × List ℕ
  | [], _ => ([], [])
  | (l, v) :: rest, base =>
      let (body, epc) := compileStmt tableEntry (finProgram c l) v base
      let (restCode, restEntries) := compileBodiesAux c tableEntry rest (base + body.length)
      (body ++ restCode, epc :: restEntries)

/-- Complete compiled counter machine for `finProgram c`.
PC `0` jumps to the start state `(Label.start c, none)`. PCs `1 .. 5 * |Label c|` form the
jump table for all `(l, v)` pairs. -/
noncomputable def compileTM2Machine (c : ToPartrec.Code) : CounterMachine :=
  let eΛ : Label c ≃ Fin (Fintype.card (Label c)) := Fintype.equivFin (Label c)
  let N := Fintype.card (Label c)
  let tableEntry (l : Label c) (v : Option Γ') : ℕ := 1 + 5 * (eΛ l).1 + (optionGammaIdx v).1
  let pairs : List (Label c × Option Γ') :=
    (List.range (5 * N)).map fun idx =>
      if h : idx / 5 < N then
        (eΛ.symm ⟨idx / 5, h⟩, codeToOptionGamma ⟨idx % 5, Nat.mod_lt _ (by decide)⟩)
      else (Label.start c, none)
  let (bodies, entries) := compileBodiesAux c tableEntry pairs (1 + 5 * N)
  let jmpTable : List CounterInstr := entries.map (fun epc => CounterInstr.jz 5 epc)
  let startJmp : CounterInstr := .jz 5 (tableEntry (Label.start c) none)
  ⟨startJmp :: jmpTable ++ bodies, 6⟩

private theorem compileBodiesAux_spec (c : ToPartrec.Code)
    (tableEntry : Label c → Option Γ' → ℕ)
    (instrs : List CounterInstr) (pairs : List (Label c × Option Γ')) (base : ℕ)
    (hcode : CodeAt instrs base (compileBodiesAux c tableEntry pairs base).1) :
    (compileBodiesAux c tableEntry pairs base).2.length = pairs.length ∧
      ∀ idx (hi : idx < pairs.length),
        ∃ epc b,
          (compileBodiesAux c tableEntry pairs base).2[idx]? = some epc ∧
          epc = (compileStmt tableEntry (finProgram c pairs[idx].1) pairs[idx].2 b).2 ∧
          CodeAt instrs b
            (compileStmt tableEntry (finProgram c pairs[idx].1) pairs[idx].2 b).1 := by
  induction pairs generalizing base with
  | nil =>
    simp [compileBodiesAux]
  | cons p rest ih =>
    rcases p with ⟨l, v⟩
    simp only [compileBodiesAux] at hcode ⊢
    set st := compileStmt tableEntry (finProgram c l) v base
    have hc_head : CodeAt instrs base st.1 := codeAt_append_left hcode
    have hc_tail : CodeAt instrs (base + st.1.length)
        (compileBodiesAux c tableEntry rest (base + st.1.length)).1 :=
      codeAt_append_right hcode
    obtain ⟨hlen, hrest⟩ := ih (base + st.1.length) hc_tail
    refine ⟨by simp [hlen], fun idx hi => ?_⟩
    cases idx with
    | zero => exact ⟨st.2, base, rfl, rfl, hc_head⟩
    | succ idx =>
      have hi' : idx < rest.length := by simpa using hi
      exact hrest idx hi'

/-- Initial 6-counter registers for running `finInit c [n]`. -/
@[expose] def encInitRegs (n : ℕ) : List ℕ :=
  [encStack (trList [n]), 0, 0, 0, 0, 0]

private theorem encInitRegs_eq (c : ToPartrec.Code) (n : ℕ) :
    encInitRegs n = encRegs (finInit c [n]).stk := rfl

private theorem step_compileTM2Machine (c : ToPartrec.Code) (l : Label c) (v : Option Γ')
    (S : ∀ _ : K', List Γ') :
    let M := compileTM2Machine c
    let eΛ := Fintype.equivFin (Label c)
    let tableEntry (l : Label c) (v : Option Γ') : ℕ := 1 + 5 * (eΛ l).1 + (optionGammaIdx v).1
    let res := TM2.stepAux (finProgram c l) v S
    match res.l with
    | some l' =>
        ∃ d ≥ 1, execCounterN M.instrs ⟨tableEntry l v, encRegs S⟩ d =
          some ⟨tableEntry l' res.var, encRegs res.stk⟩
    | none =>
        ∃ hpc, CounterReaches M.instrs ⟨tableEntry l v, encRegs S⟩ ⟨hpc, encRegs res.stk⟩ ∧
          M.instrs[hpc]? = some .halt := by
  dsimp only [compileTM2Machine]
  let N := Fintype.card (Label c)
  let eΛ : Label c ≃ Fin N := Fintype.equivFin (Label c)
  let tableEntry (l : Label c) (v : Option Γ') : ℕ := 1 + 5 * (eΛ l).1 + (optionGammaIdx v).1
  let pairs : List (Label c × Option Γ') :=
    (List.range (5 * N)).map fun idx =>
      if h : idx / 5 < N then
        (eΛ.symm ⟨idx / 5, h⟩, codeToOptionGamma ⟨idx % 5, Nat.mod_lt _ (by decide)⟩)
      else (Label.start c, none)
  set resAux := compileBodiesAux c tableEntry pairs (1 + 5 * N)
  set jmpTable := resAux.2.map (fun epc => CounterInstr.jz 5 epc)
  set startJmp : CounterInstr := .jz 5 (tableEntry (Label.start c) none)
  set instrs := startJmp :: jmpTable ++ resAux.1
  have hbodiesCode : CodeAt instrs (1 + 5 * N) resAux.1 := by
    have hs := codeAt_self (startJmp :: jmpTable) resAux.1 []
    rw [List.append_nil] at hs
    have hplen : (startJmp :: jmpTable).length = 1 + 5 * N := by
      have hl : resAux.2.length = pairs.length := by
        have aux : ∀ ps bs, (compileBodiesAux c tableEntry ps bs).2.length = ps.length := by
          intro ps; induction ps with
          | nil => intro bs; rfl
          | cons p ps ih => intro bs; simp [compileBodiesAux, ih]
        exact aux pairs (1 + 5 * N)
      simp only [jmpTable, hl, pairs, List.length_map, List.length_range, List.length_cons]
      omega
    exact hplen ▸ hs
  obtain ⟨hlenPairs, hspec⟩ :=
    compileBodiesAux_spec c tableEntry instrs pairs (1 + 5 * N) hbodiesCode
  let idx := 5 * (eΛ l).1 + (optionGammaIdx v).1
  have hidx_lt : idx < pairs.length := by
    have hv : (optionGammaIdx v).1 < 5 := (optionGammaIdx v).2
    have hl : (eΛ l).1 < N := (eΛ l).2
    simp only [pairs, List.length_map, List.length_range]
    omega
  have hp_idx : pairs[idx] = (l, v) := by
    have hv : (optionGammaIdx v).1 < 5 := (optionGammaIdx v).2
    have hdiv : idx / 5 = (eΛ l).1 := by
      rw [show idx = (optionGammaIdx v).1 + 5 * (eΛ l).1 by omega]
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hv, Nat.zero_add]
    have hmod : idx % 5 = (optionGammaIdx v).1 := by
      rw [show idx = (optionGammaIdx v).1 + 5 * (eΛ l).1 by omega]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
    have hdiv_lt : idx / 5 < N := by rw [hdiv]; exact (eΛ l).2
    simp only [pairs, List.getElem_map, List.getElem_range]
    simp only [hdiv_lt, ↓reduceDIte]
    ext1
    · have heq : (⟨idx / 5, hdiv_lt⟩ : Fin N) = eΛ l := Fin.ext hdiv
      dsimp only
      rw [heq, Equiv.symm_apply_apply]
    · have heq : (⟨idx % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = optionGammaIdx v := Fin.ext hmod
      dsimp only
      rw [heq, codeToOptionGamma_optionGammaIdx]
  obtain ⟨epc, b, hepc, heb, hcb⟩ := hspec idx hidx_lt
  rw [hp_idx] at heb hcb
  have hjmp : instrs[1 + idx]? = some (.jz 5 epc) := by
    rw [show (1 + idx : ℕ) = idx + 1 by omega]
    change (startJmp :: (jmpTable ++ resAux.1))[idx + 1]? = some (.jz 5 epc)
    rw [List.getElem?_cons_succ, List.getElem?_append_left (by
      simp only [jmpTable, resAux, List.length_map, hlenPairs]
      exact hidx_lt)]
    simp [jmpTable, resAux, List.getElem?_map, hepc]
  have hfirst : stepCounter instrs ⟨1 + idx, encRegs S⟩ = some ⟨epc, encRegs S⟩ := by
    rw [stepCounter_eq, hjmp]; dsimp only; simp only [encRegs_getD_zero, ↓reduceIte]
  have hstmt := reaches_compileStmt (finProgram c l) v b hcb S
  rw [← heb] at hstmt
  have hte : 1 + 5 * (eΛ l).1 + (optionGammaIdx v).1 = 1 + idx := by
    simp only [idx, Nat.add_assoc]
  change match (TM2.stepAux (finProgram c l) v S).l with
    | some l' =>
        ∃ d ≥ 1, execCounterN instrs ⟨1 + 5 * (eΛ l).1 + (optionGammaIdx v).1, encRegs S⟩ d =
          some ⟨1 + 5 * (eΛ l').1 + (optionGammaIdx (TM2.stepAux (finProgram c l) v S).var).1,
            encRegs (TM2.stepAux (finProgram c l) v S).stk⟩
    | none =>
        ∃ hpc, CounterReaches instrs ⟨1 + 5 * (eΛ l).1 + (optionGammaIdx v).1, encRegs S⟩
          ⟨hpc, encRegs (TM2.stepAux (finProgram c l) v S).stk⟩ ∧ instrs[hpc]? = some .halt
  dsimp only at hstmt
  rw [hte]
  cases hres : (TM2.stepAux (finProgram c l) v S).l with
  | some l' =>
    rw [hres] at hstmt
    obtain ⟨d0, hd0⟩ := (execCounterN_iff_reaches _ _ _).2 hstmt
    refine ⟨d0 + 1, by omega, ?_⟩
    rw [show (d0 + 1 : ℕ) = 1 + d0 by omega, execCounterN_add]
    simp [execCounterN_zero, execCounterN_succ, hfirst, hd0, tableEntry]
  | none =>
    rw [hres] at hstmt
    obtain ⟨hpc, hr, hh⟩ := hstmt
    exact ⟨hpc, Relation.ReflTransGen.head hfirst hr, hh⟩

private theorem execCounterN_halt_none {instrs : List CounterInstr} {c0 h : CounterConfig}
    {m T : ℕ} (hm : execCounterN instrs c0 m = some h) (hh : instrs[h.pc]? = some .halt)
    (hk : m < T) : execCounterN instrs c0 T = none := by
  have hdiff : T = m + (T - m) := by omega
  rw [hdiff, execCounterN_add, hm, Option.bind_some]
  cases hd : T - m with
  | zero => omega
  | succ k =>
    cases k with
    | zero => simp [execCounterN_zero, execCounterN_succ, stepCounter_eq, hh]
    | succ k' =>
      rw [show (k' + 1 + 1 : ℕ) = 1 + (k' + 1) by omega, execCounterN_add]
      simp [execCounterN_zero, execCounterN_succ, stepCounter_eq, hh]

private theorem compiles_iff_tm2_halts (c : ToPartrec.Code) (n : ℕ) :
    CounterHalts ⟨compileTM2Machine c, encInitRegs n⟩ ↔
      ∃ cfg : TM2.Cfg (fun _ : K' => Γ') (Label c) (Option Γ'),
        TM2.Reaches (finProgram c) (finInit c [n]) cfg ∧ cfg.l = none := by
  set M := compileTM2Machine c
  set eΛ : Label c ≃ Fin (Fintype.card (Label c)) := Fintype.equivFin (Label c)
  let tableEntry (l : Label c) (v : Option Γ') : ℕ := 1 + 5 * (eΛ l).1 + (optionGammaIdx v).1
  have hinit_pc0 : M.instrs[0]? = some (.jz 5 (tableEntry (Label.start c) none)) := rfl
  have hinit_step : stepCounter M.instrs ⟨0, encRegs (finInit c [n]).stk⟩ =
      some ⟨tableEntry (Label.start c) none, encRegs (finInit c [n]).stk⟩ := by
    rw [stepCounter_eq, hinit_pc0]; dsimp only; simp only [encRegs_getD_zero, ↓reduceIte]
  have hinit_cfg : (⟨M, encInitRegs n⟩ : CounterProblem).initConfig =
      ⟨0, encRegs (finInit c [n]).stk⟩ := by
    ext1
    · rfl
    · simp only [CounterProblem.initConfig_eq, M, compileTM2Machine, encInitRegs_eq c n]
      simp only [List.ofFn_succ, List.ofFn_zero]
      rfl
  constructor
  · rintro ⟨haltCfg, hreach, hhalt⟩
    have hreach0 : CounterReaches M.instrs (⟨M, encInitRegs n⟩ : CounterProblem).initConfig
        haltCfg := hreach
    rw [hinit_cfg] at hreach0
    obtain ⟨T, hT⟩ := (execCounterN_iff_reaches _ _ _).2 hreach0
    have hTm : ∃ m ≤ T, execCounterN M.instrs ⟨0, encRegs (finInit c [n]).stk⟩ m =
        some ⟨tableEntry (Label.start c) none, encRegs (finInit c [n]).stk⟩ := by
      cases T with
      | zero =>
        simp only [execCounterN_zero, Option.some.injEq] at hT
        rw [← hT] at hhalt
        change M.instrs[0]? = some .halt at hhalt
        rw [hinit_pc0] at hhalt
        cases hhalt
      | succ T' =>
        exact ⟨1, by omega, by simp [execCounterN_zero, execCounterN_succ, hinit_step]⟩
    obtain ⟨m, hmT, hm⟩ := hTm
    have go : ∀ diff (m : ℕ) (cfg : TM2.Cfg (fun _ : K' => Γ') (Label c) (Option Γ')),
        ∀ (l : Label c), cfg.l = some l →
        T - m = diff → m ≤ T →
        execCounterN M.instrs ⟨0, encRegs (finInit c [n]).stk⟩ m =
          some ⟨tableEntry l cfg.var, encRegs cfg.stk⟩ →
        TM2.Reaches (finProgram c) (finInit c [n]) cfg →
        ∃ finCfg, TM2.Reaches (finProgram c) (finInit c [n]) finCfg ∧ finCfg.l = none := by
      intro diff
      induction diff using Nat.strong_induction_on with
      | _ diff ih =>
        intro m cfg l hcl hdiff hmT hmEq htmReach
        have hstep := step_compileTM2Machine c l cfg.var cfg.stk
        dsimp only at hstep
        cases hnxt : (TM2.stepAux (finProgram c l) cfg.var cfg.stk).l with
        | none =>
          have htm1 : TM2.step (finProgram c) cfg =
              some (TM2.stepAux (finProgram c l) cfg.var cfg.stk) := by
            rcases cfg with ⟨_ | _, _, _⟩
            · cases hcl
            · cases hcl; rfl
          exact ⟨_, .tail htmReach htm1, hnxt⟩
        | some l' =>
          rw [hnxt] at hstep
          obtain ⟨d, hd1, hdd⟩ := hstep
          have hm' : execCounterN M.instrs ⟨0, encRegs (finInit c [n]).stk⟩ (m + d) =
              some ⟨tableEntry l' (TM2.stepAux (finProgram c l) cfg.var cfg.stk).var,
                encRegs (TM2.stepAux (finProgram c l) cfg.var cfg.stk).stk⟩ := by
            rw [execCounterN_add, hmEq, Option.bind_some]
            exact hdd
          have hm'_le : m + d ≤ T := by
            by_contra hgt
            have hlt : T < m + d := by omega
            have hnone := execCounterN_halt_none hT hhalt hlt
            rw [hm'] at hnone
            cases hnone
          have htm1 : TM2.step (finProgram c) cfg =
              some (TM2.stepAux (finProgram c l) cfg.var cfg.stk) := by
            rcases cfg with ⟨_ | _, _, _⟩
            · cases hcl
            · cases hcl; rfl
          exact ih (T - (m + d)) (by omega) (m + d) _ l' hnxt rfl hm'_le hm'
            (.tail htmReach htm1)
    exact go (T - m) m (finInit c [n]) (Label.start c) rfl rfl hmT hm .refl
  · rintro ⟨finCfg, htmReach, hfinL⟩
    change ∃ cfg : CounterConfig,
      CounterReaches M.instrs (⟨M, encInitRegs n⟩ : CounterProblem).initConfig cfg ∧
        M.instrs[cfg.pc]? = some .halt
    rw [hinit_cfg]
    have aux : ∀ cfg : TM2.Cfg (fun _ : K' => Γ') (Label c) (Option Γ'),
        TM2.Reaches (finProgram c) (finInit c [n]) cfg →
        match cfg.l with
        | some l => CounterReaches M.instrs ⟨0, encRegs (finInit c [n]).stk⟩
            ⟨tableEntry l cfg.var, encRegs cfg.stk⟩
        | none => ∃ hpc, CounterReaches M.instrs ⟨0, encRegs (finInit c [n]).stk⟩
            ⟨hpc, encRegs cfg.stk⟩ ∧ M.instrs[hpc]? = some .halt := by
      intro cfg hr
      induction hr with
      | refl =>
        change CounterReaches M.instrs ⟨0, encRegs (finInit c [n]).stk⟩
          ⟨tableEntry (Label.start c) none, encRegs (finInit c [n]).stk⟩
        exact Relation.ReflTransGen.single hinit_step
      | @tail b d _ hbd ih =>
        rcases b with ⟨_ | lb, vb, Sb⟩
        · simp [TM2.step] at hbd
        · simp only [TM2.step, Option.mem_def, Option.some.injEq] at hbd
          subst hbd
          have hstep := step_compileTM2Machine c lb vb Sb
          dsimp only at hstep
          cases hnxt : (TM2.stepAux (finProgram c lb) vb Sb).l with
          | some l' =>
            rw [hnxt] at hstep
            obtain ⟨t, _, ht⟩ := hstep
            exact Relation.ReflTransGen.trans ih ((execCounterN_iff_reaches _ _ _).1 ⟨t, ht⟩)
          | none =>
            rw [hnxt] at hstep
            obtain ⟨hpc, hr, hh⟩ := hstep
            exact ⟨hpc, Relation.ReflTransGen.trans ih hr, hh⟩
    have haux := aux finCfg htmReach
    rw [hfinL] at haux
    obtain ⟨hpc, hr, hh⟩ := haux
    exact ⟨⟨hpc, encRegs finCfg.stk⟩, hr, hh⟩

private theorem primrec_encStack : Primrec encStack := by
  have h0 : Primrec (fun g : Γ' => gammaCode g) := Primrec.dom_finite _
  have hstep : Primrec₂ fun (_ : List Γ') (p : Γ' × ℕ) => gammaCode p.1 + 5 * p.2 :=
    (Primrec.nat_add.comp (h0.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.const 5) (Primrec.snd.comp Primrec.snd))).to₂
  refine (Primrec.list_foldr Primrec.id (Primrec.const 0) hstep).of_eq fun xs => ?_
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [id_eq, List.foldr_cons, encStack] at ih ⊢
    rw [ih]

private theorem primrec_encInitRegs : Primrec encInitRegs := by
  have htr : Primrec (fun n : ℕ => trList [n]) := by
    have htrNat : Primrec trNat := Turing.PartrecToTM2.primrec_trNat
    refine (Primrec.list_append.comp htrNat (Primrec.const [Γ'.cons])).of_eq fun n => by
      simp [trList]
  have henc : Primrec (fun n : ℕ => encStack (trList [n])) := primrec_encStack.comp htr
  exact Primrec.list_cons.comp henc (Primrec.const [0, 0, 0, 0, 0])

/-- Counter-machine halting is RE-hard (`REHard CounterHalts`). -/
theorem counterHalts_reHard : REHard CounterHalts := by
  intro β _ q hq
  let g : ℕ →. ℕ := fun m =>
    Part.bind ((Encodable.decode (α := β) m : Option β) : Part β) fun b =>
      (Part.assert (q b) fun _ => Part.some ()).bind fun _ => Part.some 0
  have hg : Partrec g := by
    have hdec : Partrec fun m : ℕ => ((Encodable.decode (α := β) m : Option β) : Part β) :=
      Computable.decode.ofOption
    have hconst0 : Partrec (fun _ : β × Unit => Part.some (0 : ℕ)) :=
      (Computable.const (0 : ℕ)).partrec
    have hq' : Partrec fun b : β =>
        (Part.assert (q b) fun _ => Part.some ()).bind fun _ => Part.some 0 :=
      hq.bind hconst0.to₂
    exact hdec.bind (hq'.comp Computable.snd).to₂
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 hg)
  let M := compileTM2Machine c
  refine ⟨fun b => ⟨M, encInitRegs (Encodable.encode b)⟩, ?_, fun b => ?_⟩
  · exact Computable.pair (Computable.const M) (primrec_encInitRegs.to_comp.comp Computable.encode)
  · have hq_dom : q b ↔ (c.eval [Encodable.encode b]).Dom := by
      have hce := hc ⟨[Encodable.encode b], rfl⟩
      simp only [List.Vector.head] at hce
      rw [hce, Part.dom_iff_mem]
      constructor
      · intro hqb
        refine ⟨pure 0, Part.mem_map pure ?_⟩
        simp only [g, Part.mem_coe, Part.mem_bind_iff, Option.mem_def, Encodable.encodek,
          Part.mem_assert_iff]
        exact ⟨b, rfl, (), ⟨hqb, Part.mem_some ()⟩, Part.mem_some 0⟩
      · rintro ⟨_, hx⟩
        change _ ∈ Part.map pure (g (Encodable.encode b)) at hx
        rw [Part.mem_map_iff] at hx
        obtain ⟨y, hy, _⟩ := hx
        simp only [g, Part.mem_coe, Part.mem_bind_iff, Option.mem_def, Encodable.encodek,
          Part.mem_assert_iff] at hy
        obtain ⟨b', hb', _, ⟨hqb', _⟩, _⟩ := hy
        cases hb'
        exact hqb'
    have htm_dom : (c.eval [Encodable.encode b]).Dom ↔
        ∃ cfg : TM2.Cfg (fun _ : K' => Γ') (Label c) (Option Γ'),
          TM2.Reaches (finProgram c) (finInit c [Encodable.encode b]) cfg ∧ cfg.l = none := by
      have hev := eval_finProgram c [Encodable.encode b]
      constructor
      · intro hdom
        obtain ⟨out, hout⟩ := Part.dom_iff_mem.1 hdom
        have hmem : halt out ∈ TM2.Cfg.mapLabel Subtype.val <$>
            StateTransition.eval (TM2.step (finProgram c)) (finInit c [Encodable.encode b]) :=
          hev ▸ Part.mem_map halt hout
        obtain ⟨cfg, hcfg, hce⟩ := (Part.mem_map_iff _).1 hmem
        obtain ⟨hreach, hterm⟩ := StateTransition.mem_eval.1 hcfg
        have hl : cfg.l = none := by
          have := congrArg TM2.Cfg.l hce
          simpa [TM2.Cfg.mapLabel, halt] using this
        exact ⟨cfg, hreach, hl⟩
      · rintro ⟨cfg, hreach, hl⟩
        have hterm : TM2.step (finProgram c) cfg = none := by
          rcases cfg with ⟨_ | _, _, _⟩
          · rfl
          · cases hl
        have hmem : cfg ∈ StateTransition.eval (TM2.step (finProgram c))
            (finInit c [Encodable.encode b]) := StateTransition.mem_eval.2 ⟨hreach, hterm⟩
        have hm2 : TM2.Cfg.mapLabel Subtype.val cfg ∈ halt <$> c.eval [Encodable.encode b] :=
          hev ▸ Part.mem_map _ hmem
        obtain ⟨out, hout, _⟩ := (Part.mem_map_iff _).1 hm2
        exact Part.dom_iff_mem.2 ⟨out, hout⟩
    exact hq_dom.trans (htm_dom.trans (compiles_iff_tm2_halts c (Encodable.encode b)).symm)

/-- **Counter-machine halting is RE-complete** under standard Lean axioms. -/
theorem counterHalts_reComplete : REComplete CounterHalts :=
  ⟨counterHalts_rePred, counterHalts_reHard⟩

end Compiler

end Papers.arxiv_2405_10546
