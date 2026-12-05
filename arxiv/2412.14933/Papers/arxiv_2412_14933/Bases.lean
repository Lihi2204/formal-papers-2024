module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Averkov, Tatiana Belova, Gregory
   Emdin, Mikhail Goncharov, Viktoriia Krivogornitsyna, Alexander S. Kulikov, Fedor Kurmazov,
   Daniil Levtsov, Georgie Levtsov, Vsevolod Vaskin, Aleksey Vorobiev, "Cirbo: A New Tool for
   Boolean Circuit Analysis and Synthesis", arXiv:2412.14933, https://arxiv.org/abs/2412.14933.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Full
public import Papers.arxiv_2412_14933.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Basis Equivalences, Completeness, Signed-Edge AIGs, and Full Adder Circuits

This module formalizes Section 2.2 ("Boolean Circuits") of `arXiv:2412.14933` (`main.tex:292-431`).

## Main definitions

* `fullBinComplexity`, `xaigComplexity`, `nonXorBinComplexity`, `aigComplexity` (and support
  versions `*On`): minimum binary-gate complexity over the four bases.
* `AIGGraph.toCircuit`, `aigCircuitToGraph`: exact size-preserving translations between
  signed-edge AIG graphs (`main.tex:367-370`) and `aigSignature` circuits.
* `aigToXAIG`: embedding of AIG circuits into XAIG circuits preserving binary-gate size.
* `fullAdderXAIG`, `halfAdderXAIG`: Figure 1 size-5 XAIG Full Adder (`main.tex:305-348`) and
  size-2 XAIG Half Adder.
* `fullAdderNonXor`, `fullAdderAIGGraph`, `fullAdderAIG`, `halfAdderAIG`: Figure 2 size-7 Full
  Adders over `B₂ \ {⊕, ≡}` and AIG (`main.tex:372-430`), plus size-3 AIG Half Adder.

## Main results

* `fullBinComplexity_eq_xaigComplexity`: minimum binary-gate size over `B₁ ∪ B₂` equals minimum
  XAIG size (`main.tex:351-357`).
* `nonXorBinComplexity_eq_aigComplexity`: minimum binary-gate size over `B₁ ∪ (B₂ \ {⊕, ≡})`
  equals minimum AIG size (`main.tex:364-376`).
* `aigComplexity_le_iff_exists_aigGraph`: exact characterization of AIG complexity via
  signed-edge AND-inverter graphs (`main.tex:367-370`).
* `fullAdderXAIG_computes`, `fullAdderNonXor_computes`, `fullAdderAIGGraph_computes`,
  `fullAdderAIG_computes`: correctness and exact sizes (`5` and `7`) of Figures 1 and 2.
-/

public section

namespace Papers.arxiv_2412_14933

open Cslib Cslib.BitString Cslib.Circuits

/-! ### Binary-Gate-Cost Simulation -/

/-- Binary-gate-cost simulation: every primitive operation of `I` is computed by a `J`-circuit
whose binary-gate size is at most `binaryCost σ op`. -/
def SimulatesWithBinaryCost {σ τ : Signature} (J : Interpretation τ Bool)
    (I : Interpretation σ Bool) : Prop :=
  ∀ op : σ.Op, ∃ c : Circuit τ (σ.Arity op) 1,
    c.Computes J (single (I op)) ∧ binarySize c ≤ binaryCost σ op

/-- Replacing each gate of `p` by `impl` has binary-gate cost equal to the sum of the
binary-gate sizes of the replacement circuits. -/
theorem program_binaryCost_simulateProgram {σ τ : Signature} {n g : ℕ}
    (p : Program σ n g) (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1) :
    (p.simulateProgram impl).cost (binaryCost τ) = p.cost (fun op => binarySize (impl op)) := by
  induction p with
  | empty => rfl
  | gate q line ih =>
    change ((q.simulateProgram impl).append _ (impl line.op).program).cost (binaryCost τ) =
      q.cost (fun op => binarySize (impl op)) + binarySize (impl line.op)
    rw [program_cost_append, ih, binarySize_eq_cost]

/-- If `J` simulates `I` within binary-gate cost, every `I`-circuit translates to an equivalent
`J`-circuit without increasing binary-gate size. -/
theorem exists_circuit_of_simulatesWithBinaryCost {σ τ : Signature} {n m : ℕ}
    {I : Interpretation σ Bool} {J : Interpretation τ Bool}
    (h : SimulatesWithBinaryCost J I) (c : Circuit σ n m) :
    ∃ d : Circuit τ n m, d.eval J = c.eval I ∧ binarySize d ≤ binarySize c := by
  choose impl himpl hcost using h
  refine ⟨⟨c.program.simulateProgram impl, c.program.simulateRenaming impl ∘ c.outputs⟩, ?_, ?_⟩
  · funext x
    exact congrArg (· ∘ c.outputs) (c.program.trace_simulate impl himpl x)
  · rw [binarySize_eq_cost, binarySize_eq_cost, program_binaryCost_simulateProgram]
    exact c.program.cost_mono hcost

/-- Binary-gate-cost simulation implies `eBinaryComplexityOn J S f ≤ eBinaryComplexityOn I S f`. -/
theorem eBinaryComplexityOn_le_of_simulatesWithBinaryCost {σ τ : Signature} {n m : ℕ}
    {I : Interpretation σ Bool} {J : Interpretation τ Bool}
    (h : SimulatesWithBinaryCost J I) (S : Set (BitString n)) (f : BitString n → BitString m) :
    eBinaryComplexityOn J S f ≤ eBinaryComplexityOn I S f := by
  rw [le_eBinaryComplexityOn_iff]
  intro c hc
  obtain ⟨d, hdeval, hdsize⟩ := exists_circuit_of_simulatesWithBinaryCost h c
  have hd : d.ComputesOn J S f := fun x hx => (congrFun hdeval x).trans (hc hx)
  exact (eBinaryComplexityOn_le_of_computesOn d hd).trans (by exact_mod_cast hdsize)

/-- Binary-gate-cost simulation yields `Interpretation.Simulates`. -/
theorem simulates_of_simulatesWithBinaryCost {σ τ : Signature}
    {I : Interpretation σ Bool} {J : Interpretation τ Bool}
    (h : SimulatesWithBinaryCost J I) : J.Simulates I :=
  Interpretation.simulates_iff.mpr fun op => (h op).imp fun _ hc => hc.1

/-! ### Small Gadget Circuits in XAIG and AIG -/

/-- A 0-binary-gate circuit negating wire `i` in XAIG. -/
def xaigNotWire {n : ℕ} (i : Fin n) : Circuit xaigSignature n 1 :=
  Circuit.oneGate (σ := xaigSignature) .not (fun _ => i)

/-- Evaluation of `xaigNotWire`. -/
@[simp] theorem eval_xaigNotWire {n : ℕ} (i : Fin n) (x : BitString n) (j : Fin 1) :
    (xaigNotWire i).eval xaigInterpretation x j = !x i := by
  simp [xaigNotWire]

/-- Binary-gate size of `xaigNotWire` is `0`. -/
@[simp] theorem binarySize_xaigNotWire {n : ℕ} (i : Fin n) :
    binarySize (xaigNotWire i) = 0 := by
  simp [xaigNotWire]

/-- A 0-binary-gate circuit computing `x i ^^ neg` in XAIG. -/
def xaigLit {n : ℕ} (i : Fin n) (neg : Bool) : Circuit xaigSignature n 1 :=
  if neg then xaigNotWire i else Circuit.wiring xaigSignature (fun _ => i)

/-- Evaluation of `xaigLit`. -/
@[simp] theorem eval_xaigLit {n : ℕ} (i : Fin n) (neg : Bool) (x : BitString n) (j : Fin 1) :
    (xaigLit i neg).eval xaigInterpretation x j = (x i ^^ neg) := by
  cases neg <;> simp [xaigLit]

/-- Binary-gate size of `xaigLit` is `0`. -/
@[simp] theorem binarySize_xaigLit {n : ℕ} (i : Fin n) (neg : Bool) :
    binarySize (xaigLit i neg) = 0 := by
  cases neg <;> simp [xaigLit]

/-- A 1-binary-gate XAIG circuit computing `((x 0 ^^ c₁) && (x 1 ^^ c₂)) ^^ c₃`. -/
def xaigAndSigned (c₁ c₂ c₃ : Bool) : Circuit xaigSignature 2 1 :=
  let core : Circuit xaigSignature 2 1 :=
    (Circuit.oneGate (σ := xaigSignature) .and id).comp ((xaigLit 0 c₁).append (xaigLit 1 c₂))
  if c₃ then (xaigNotWire 0).comp core else core

/-- Evaluation of `xaigAndSigned`. -/
@[simp] theorem eval_xaigAndSigned (c₁ c₂ c₃ : Bool) (x : BitString 2) (j : Fin 1) :
    (xaigAndSigned c₁ c₂ c₃).eval xaigInterpretation x j =
      (((x 0 ^^ c₁) && (x 1 ^^ c₂)) ^^ c₃) := by
  fin_cases j
  cases c₃ <;> simp [xaigAndSigned, Fin.append, Fin.addCases]

/-- Binary-gate size of `xaigAndSigned` is `1`. -/
@[simp] theorem binarySize_xaigAndSigned (c₁ c₂ c₃ : Bool) :
    binarySize (xaigAndSigned c₁ c₂ c₃) = 1 := by
  cases c₃ <;> simp [xaigAndSigned]

/-- A 1-binary-gate XAIG circuit computing `(x 0 ^^ x 1) ^^ c₃`. -/
def xaigXorSigned (c₃ : Bool) : Circuit xaigSignature 2 1 :=
  let core : Circuit xaigSignature 2 1 := Circuit.oneGate (σ := xaigSignature) .xor id
  if c₃ then (xaigNotWire 0).comp core else core

/-- Evaluation of `xaigXorSigned`. -/
@[simp] theorem eval_xaigXorSigned (c₃ : Bool) (x : BitString 2) (j : Fin 1) :
    (xaigXorSigned c₃).eval xaigInterpretation x j = ((x 0 ^^ x 1) ^^ c₃) := by
  fin_cases j
  cases c₃ <;> simp [xaigXorSigned]

/-- Binary-gate size of `xaigXorSigned` is `1`. -/
@[simp] theorem binarySize_xaigXorSigned (c₃ : Bool) :
    binarySize (xaigXorSigned c₃) = 1 := by
  cases c₃ <;> simp [xaigXorSigned]

/-- A 0-binary-gate circuit negating wire `i` in AIG. -/
def aigNotWire {n : ℕ} (i : Fin n) : Circuit aigSignature n 1 :=
  Circuit.oneGate (σ := aigSignature) .not (fun _ => i)

/-- Evaluation of `aigNotWire`. -/
@[simp] theorem eval_aigNotWire {n : ℕ} (i : Fin n) (x : BitString n) (j : Fin 1) :
    (aigNotWire i).eval aigInterpretation x j = !x i := by
  simp [aigNotWire]

/-- Binary-gate size of `aigNotWire` is `0`. -/
@[simp] theorem binarySize_aigNotWire {n : ℕ} (i : Fin n) :
    binarySize (aigNotWire i) = 0 := by
  simp [aigNotWire]

/-- A 0-binary-gate circuit computing `x i ^^ neg` in AIG. -/
def aigLit {n : ℕ} (i : Fin n) (neg : Bool) : Circuit aigSignature n 1 :=
  if neg then aigNotWire i else Circuit.wiring aigSignature (fun _ => i)

/-- Evaluation of `aigLit`. -/
@[simp] theorem eval_aigLit {n : ℕ} (i : Fin n) (neg : Bool) (x : BitString n) (j : Fin 1) :
    (aigLit i neg).eval aigInterpretation x j = (x i ^^ neg) := by
  cases neg <;> simp [aigLit]

/-- Binary-gate size of `aigLit` is `0`. -/
@[simp] theorem binarySize_aigLit {n : ℕ} (i : Fin n) (neg : Bool) :
    binarySize (aigLit i neg) = 0 := by
  cases neg <;> simp [aigLit]

/-- A 1-binary-gate AIG circuit computing `((x 0 ^^ c₁) && (x 1 ^^ c₂)) ^^ c₃`. -/
def aigAndSigned (c₁ c₂ c₃ : Bool) : Circuit aigSignature 2 1 :=
  let core : Circuit aigSignature 2 1 :=
    (Circuit.oneGate (σ := aigSignature) .and id).comp ((aigLit 0 c₁).append (aigLit 1 c₂))
  if c₃ then (aigNotWire 0).comp core else core

/-- Evaluation of `aigAndSigned`. -/
@[simp] theorem eval_aigAndSigned (c₁ c₂ c₃ : Bool) (x : BitString 2) (j : Fin 1) :
    (aigAndSigned c₁ c₂ c₃).eval aigInterpretation x j =
      (((x 0 ^^ c₁) && (x 1 ^^ c₂)) ^^ c₃) := by
  fin_cases j
  cases c₃ <;> simp [aigAndSigned, Fin.append, Fin.addCases]

/-- Binary-gate size of `aigAndSigned` is `1`. -/
@[simp] theorem binarySize_aigAndSigned (c₁ c₂ c₃ : Bool) :
    binarySize (aigAndSigned c₁ c₂ c₃) = 1 := by
  cases c₃ <;> simp [aigAndSigned]

/-- A 3-binary-gate AIG circuit computing binary XOR `x 0 ^^ x 1`. -/
def aigXorGate : Circuit aigSignature 2 1 :=
  (aigAndSigned false false false).comp
    ((aigAndSigned true true true).append (aigAndSigned false false true))

/-- Evaluation of `aigXorGate`. -/
@[simp] theorem eval_aigXorGate (x : BitString 2) (j : Fin 1) :
    aigXorGate.eval aigInterpretation x j = (x 0 ^^ x 1) := by
  fin_cases j
  simp only [aigXorGate, Circuit.eval_comp, eval_aigAndSigned, Circuit.eval_append]
  have h0 : Fin.append ((aigAndSigned true true true).eval aigInterpretation x)
      ((aigAndSigned false false true).eval aigInterpretation x) 0 =
      (((x 0 ^^ true) && (x 1 ^^ true)) ^^ true) := by
    change Fin.append _ _ (Fin.castAdd 1 (0 : Fin 1)) = _
    rw [Fin.append_left, eval_aigAndSigned]
  have h1 : Fin.append ((aigAndSigned true true true).eval aigInterpretation x)
      ((aigAndSigned false false true).eval aigInterpretation x) 1 =
      (((x 0 ^^ false) && (x 1 ^^ false)) ^^ true) := by
    change Fin.append _ _ (Fin.natAdd 1 (0 : Fin 1)) = _
    rw [Fin.append_right, eval_aigAndSigned]
  rw [h0, h1]
  cases x 0 <;> cases x 1 <;> rfl

/-- Binary-gate size of `aigXorGate` is `3`. -/
@[simp] theorem binarySize_aigXorGate : binarySize aigXorGate = 3 := by
  simp [aigXorGate]

/-! ### Classification of All 16 Binary Boolean Operations (`main.tex:355-357`) -/

/-- Every binary Boolean operation is either constant, a literal in one input, an AND-type
operation `((a ^^ c₁) && (b ^^ c₂)) ^^ c₃`, or an XOR-type operation `(a ^^ b) ^^ c₃`. -/
theorem binary_bool_op_classification (f : Bool → Bool → Bool) :
    (∃ b : Bool, ∀ x y, f x y = b) ∨
    (∃ c : Bool, ∀ x y, f x y = (x ^^ c)) ∨
    (∃ c : Bool, ∀ x y, f x y = (y ^^ c)) ∨
    (∃ c₁ c₂ c₃ : Bool, ∀ x y, f x y = (((x ^^ c₁) && (y ^^ c₂)) ^^ c₃)) ∨
    (∃ c₃ : Bool, ∀ x y, f x y = ((x ^^ y) ^^ c₃)) := by
  rcases h00 : f false false with _ | _ <;>
  rcases h01 : f false true with _ | _ <;>
  rcases h10 : f true false with _ | _ <;>
  rcases h11 : f true true with _ | _
  · left; exact ⟨false, fun x y => by cases x <;> cases y <;> assumption⟩
  · right; right; right; left
    exact ⟨false, false, false, fun x y => by cases x <;> cases y <;> simp_all⟩
  · right; right; right; left
    exact ⟨false, true, false, fun x y => by cases x <;> cases y <;> simp_all⟩
  · right; left; exact ⟨false, fun x y => by cases x <;> cases y <;> simp_all⟩
  · right; right; right; left
    exact ⟨true, false, false, fun x y => by cases x <;> cases y <;> simp_all⟩
  · right; right; left; exact ⟨false, fun x y => by cases x <;> cases y <;> simp_all⟩
  · right; right; right; right
    exact ⟨false, fun x y => by cases x <;> cases y <;> simp_all⟩
  · right; right; right; left
    exact ⟨true, true, true, fun x y => by cases x <;> cases y <;> simp_all⟩
  · right; right; right; left
    exact ⟨true, true, false, fun x y => by cases x <;> cases y <;> simp_all⟩
  · right; right; right; right
    exact ⟨true, fun x y => by cases x <;> cases y <;> simp_all⟩
  · right; right; left; exact ⟨true, fun x y => by cases x <;> cases y <;> simp_all⟩
  · right; right; right; left
    exact ⟨true, false, true, fun x y => by cases x <;> cases y <;> simp_all⟩
  · right; left; exact ⟨true, fun x y => by cases x <;> cases y <;> simp_all⟩
  · right; right; right; left
    exact ⟨false, true, true, fun x y => by cases x <;> cases y <;> simp_all⟩
  · right; right; right; left
    exact ⟨false, false, true, fun x y => by cases x <;> cases y <;> simp_all⟩
  · left; exact ⟨true, fun x y => by cases x <;> cases y <;> assumption⟩

/-! ### Completeness and Basis Size-Equivalence Theorems (`main.tex:350-376`) -/

/-- `fullBinInterpretation` simulates `Cslib.Circuits.fullInterpretation (k := 2)`. -/
theorem fullBin_simulates_fullTwo :
    fullBinInterpretation.Simulates (fullInterpretation (k := 2) (Carrier := Bool)) := by
  rw [Interpretation.simulates_iff]
  intro op
  cases op with
  | con b =>
    refine ⟨Circuit.oneGate (σ := fullBinSignature) (.const b) Fin.elim0,
      fun x => funext fun j => ?_⟩
    simp [fullInterpretation]
  | fn f =>
    refine ⟨Circuit.oneGate (σ := fullBinSignature) (.binary fun a b => f ![a, b]) id,
      fun (x : Fin 2 → Bool) => funext fun j => ?_⟩
    change f ![x 0, x 1] = f x
    congr 1
    funext i
    fin_cases i <;> rfl

/-- `fullBinInterpretation` (`B₁ ∪ B₂`) is functionally complete. -/
instance instFullBinIsComplete : fullBinInterpretation.IsComplete :=
  fullBin_simulates_fullTwo.isComplete

/-- `xaigInterpretation` simulates `fullBinInterpretation` within binary-gate cost. -/
theorem xaig_simulatesWithBinaryCost_fullBin :
    SimulatesWithBinaryCost xaigInterpretation fullBinInterpretation := by
  intro op
  cases op with
  | const b =>
    exact ⟨Circuit.oneGate (σ := xaigSignature) (.const b) Fin.elim0,
      fun x => funext fun j => by simp, by simp⟩
  | unary f =>
    rcases h0 : f false with _ | _ <;> rcases h1 : f true with _ | _
    · refine ⟨Circuit.oneGate (σ := xaigSignature) (.const false) Fin.elim0,
        fun x => funext fun j => ?_, by simp⟩
      simp only [Circuit.eval_oneGate, xaigInterpretation_const, single_apply,
        fullBinInterpretation_unary]
      cases x 0 <;> simp [h0, h1]
    · refine ⟨Circuit.wiring xaigSignature (fun _ => 0), fun x => funext fun j => ?_, by simp⟩
      simp only [Circuit.eval_wiring, Function.comp_apply, single_apply,
        fullBinInterpretation_unary]
      cases x 0 <;> simp [h0, h1]
    · refine ⟨xaigNotWire 0, fun x => funext fun j => ?_, by simp⟩
      simp only [eval_xaigNotWire, single_apply, fullBinInterpretation_unary]
      cases x 0 <;> simp [h0, h1]
    · refine ⟨Circuit.oneGate (σ := xaigSignature) (.const true) Fin.elim0,
        fun x => funext fun j => ?_, by simp⟩
      simp only [Circuit.eval_oneGate, xaigInterpretation_const, single_apply,
        fullBinInterpretation_unary]
      cases x 0 <;> simp [h0, h1]
  | binary f =>
    rcases binary_bool_op_classification f with
      ⟨b, hb⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c₁, c₂, c₃, h⟩ | ⟨c₃, h⟩
    · refine ⟨Circuit.oneGate (σ := xaigSignature) (.const b) Fin.elim0,
        fun x => funext fun j => ?_, by simp⟩
      simp [hb]
    · refine ⟨xaigLit 0 c, fun x => funext fun j => ?_, by simp⟩
      simp [hc]
    · refine ⟨xaigLit 1 c, fun x => funext fun j => ?_, by simp⟩
      simp [hc]
    · refine ⟨xaigAndSigned c₁ c₂ c₃, fun x => funext fun j => ?_, by simp⟩
      simp [h]
    · refine ⟨xaigXorSigned c₃, fun x => funext fun j => ?_, by simp⟩
      simp [h]

/-- `fullBinInterpretation` simulates `xaigInterpretation` within binary-gate cost. -/
theorem fullBin_simulatesWithBinaryCost_xaig :
    SimulatesWithBinaryCost fullBinInterpretation xaigInterpretation := by
  intro op
  cases op with
  | const b =>
    exact ⟨Circuit.oneGate (σ := fullBinSignature) (.const b) Fin.elim0,
      fun x => funext fun j => by simp, by simp⟩
  | not =>
    exact ⟨Circuit.oneGate (σ := fullBinSignature) (.unary (!·)) id,
      fun x => funext fun j => by simp, by simp⟩
  | and =>
    exact ⟨Circuit.oneGate (σ := fullBinSignature) (.binary (· && ·)) id,
      fun x => funext fun j => by simp, by simp⟩
  | xor =>
    exact ⟨Circuit.oneGate (σ := fullBinSignature) (.binary (· ^^ ·)) id,
      fun x => funext fun j => by simp, by simp⟩

/-- `xaigInterpretation` is functionally complete. -/
instance instXAIGIsComplete : xaigInterpretation.IsComplete :=
  (simulates_of_simulatesWithBinaryCost xaig_simulatesWithBinaryCost_fullBin).isComplete

/-- `aigInterpretation` simulates `xaigInterpretation` (so AIG is functionally complete,
`main.tex:364-365`). -/
theorem aig_simulates_xaig : aigInterpretation.Simulates xaigInterpretation := by
  rw [Interpretation.simulates_iff]
  intro op
  cases op with
  | const b =>
    exact ⟨Circuit.oneGate (σ := aigSignature) (.const b) Fin.elim0,
      fun x => funext fun j => by simp⟩
  | not =>
    exact ⟨aigNotWire 0,
      fun x => funext fun j => by simp⟩
  | and =>
    exact ⟨Circuit.oneGate (σ := aigSignature) .and id,
      fun x => funext fun j => by simp⟩
  | xor =>
    exact ⟨aigXorGate,
      fun x => funext fun j => by simp⟩

/-- `aigInterpretation` is functionally complete (`main.tex:364-365`). -/
instance instAIGIsComplete : aigInterpretation.IsComplete :=
  aig_simulates_xaig.isComplete

/-- `aigInterpretation` simulates `nonXorBinInterpretation` within binary-gate cost. -/
theorem aig_simulatesWithBinaryCost_nonXorBin :
    SimulatesWithBinaryCost aigInterpretation nonXorBinInterpretation := by
  intro op
  cases op with
  | const b =>
    exact ⟨Circuit.oneGate (σ := aigSignature) (.const b) Fin.elim0,
      fun x => funext fun j => by simp, by simp⟩
  | unary f =>
    rcases h0 : f false with _ | _ <;> rcases h1 : f true with _ | _
    · refine ⟨Circuit.oneGate (σ := aigSignature) (.const false) Fin.elim0,
        fun x => funext fun j => ?_, by simp⟩
      simp only [Circuit.eval_oneGate, aigInterpretation_const, single_apply,
        nonXorBinInterpretation_unary]
      cases x 0 <;> simp [h0, h1]
    · refine ⟨Circuit.wiring aigSignature (fun _ => 0), fun x => funext fun j => ?_, by simp⟩
      simp only [Circuit.eval_wiring, Function.comp_apply, single_apply,
        nonXorBinInterpretation_unary]
      cases x 0 <;> simp [h0, h1]
    · refine ⟨aigNotWire 0, fun x => funext fun j => ?_, by simp⟩
      simp only [eval_aigNotWire, single_apply, nonXorBinInterpretation_unary]
      cases x 0 <;> simp [h0, h1]
    · refine ⟨Circuit.oneGate (σ := aigSignature) (.const true) Fin.elim0,
        fun x => funext fun j => ?_, by simp⟩
      simp only [Circuit.eval_oneGate, aigInterpretation_const, single_apply,
        nonXorBinInterpretation_unary]
      cases x 0 <;> simp [h0, h1]
  | binary f hNotXor hNotXnor =>
    rcases binary_bool_op_classification f with
      ⟨b, hb⟩ | ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c₁, c₂, c₃, h⟩ | ⟨c₃, h⟩
    · refine ⟨Circuit.oneGate (σ := aigSignature) (.const b) Fin.elim0,
        fun x => funext fun j => ?_, by simp⟩
      simp [hb]
    · refine ⟨aigLit 0 c, fun x => funext fun j => ?_, by simp⟩
      simp [hc]
    · refine ⟨aigLit 1 c, fun x => funext fun j => ?_, by simp⟩
      simp [hc]
    · refine ⟨aigAndSigned c₁ c₂ c₃, fun x => funext fun j => ?_, by simp⟩
      simp [h]
    · cases c₃
      · exfalso
        apply hNotXor
        funext a b
        simpa using h a b
      · exfalso
        apply hNotXnor
        funext a b
        simpa using h a b

/-- `nonXorBinInterpretation` simulates `aigInterpretation` within binary-gate cost. -/
theorem nonXorBin_simulatesWithBinaryCost_aig :
    SimulatesWithBinaryCost nonXorBinInterpretation aigInterpretation := by
  intro op
  cases op with
  | const b =>
    exact ⟨Circuit.oneGate (σ := nonXorBinSignature) (.const b) Fin.elim0,
      fun x => funext fun j => by simp, by simp⟩
  | not =>
    exact ⟨Circuit.oneGate (σ := nonXorBinSignature) (.unary (!·)) id,
      fun x => funext fun j => by simp, by simp⟩
  | and =>
    have h1 : (fun a b : Bool => a && b) ≠ xor := by
      intro h
      have := congrFun (congrFun h true) true
      exact absurd this (by decide)
    have h2 : (fun a b : Bool => a && b) ≠ fun a b => !(xor a b) := by
      intro h
      have := congrFun (congrFun h false) false
      exact absurd this (by decide)
    exact ⟨Circuit.oneGate (σ := nonXorBinSignature) (.binary (· && ·) h1 h2) id,
      fun x => funext fun j => by simp, by simp⟩

/-- `nonXorBinInterpretation` is functionally complete. -/
instance instNonXorBinIsComplete : nonXorBinInterpretation.IsComplete :=
  (simulates_of_simulatesWithBinaryCost nonXorBin_simulatesWithBinaryCost_aig).isComplete

/-- `xaigInterpretation` simulates `aigInterpretation` within binary-gate cost. -/
theorem xaig_simulatesWithBinaryCost_aig :
    SimulatesWithBinaryCost xaigInterpretation aigInterpretation := by
  intro op
  cases op with
  | const b =>
    exact ⟨Circuit.oneGate (σ := xaigSignature) (.const b) Fin.elim0,
      fun x => funext fun j => by simp, by simp⟩
  | not =>
    exact ⟨xaigNotWire 0,
      fun x => funext fun j => by simp,
      by simp⟩
  | and =>
    exact ⟨Circuit.oneGate (σ := xaigSignature) .and id,
      fun x => funext fun j => by simp, by simp⟩

/-- Minimum binary-gate complexity over `B₁ ∪ B₂` on support `S`. -/
noncomputable abbrev fullBinComplexityOn {n m : ℕ} (S : Set (BitString n))
    (f : BitString n → BitString m) : ℕ :=
  binaryComplexityOn fullBinInterpretation S f

/-- Minimum binary-gate complexity over `B₁ ∪ B₂`. -/
noncomputable abbrev fullBinComplexity {n m : ℕ} (f : BitString n → BitString m) : ℕ :=
  binaryComplexity fullBinInterpretation f

/-- Minimum binary-gate complexity in the XAIG basis on support `S`. -/
noncomputable abbrev xaigComplexityOn {n m : ℕ} (S : Set (BitString n))
    (f : BitString n → BitString m) : ℕ :=
  binaryComplexityOn xaigInterpretation S f

/-- Minimum binary-gate complexity in the XAIG basis (`size_XAIG`). -/
noncomputable abbrev xaigComplexity {n m : ℕ} (f : BitString n → BitString m) : ℕ :=
  binaryComplexity xaigInterpretation f

/-- Subadditivity of XAIG complexity under function composition on `Set.range f`. -/
theorem xaigComplexity_comp_le {n m p : ℕ} (f : BitString n → BitString m)
    (g : BitString m → BitString p) :
    xaigComplexity (g ∘ f) ≤ xaigComplexity f + xaigComplexityOn (Set.range f) g := by
  rw [xaigComplexity, binaryComplexity_eq_binaryComplexityOn_univ,
    xaigComplexity, binaryComplexity_eq_binaryComplexityOn_univ]
  have hrange : f '' Set.univ = Set.range f := Set.image_univ
  simpa only [hrange] using binaryComplexityOn_comp_le xaigInterpretation Set.univ f g

/-- Minimum binary-gate complexity over `B₁ ∪ (B₂ \ {⊕, ≡})` on support `S`. -/
noncomputable abbrev nonXorBinComplexityOn {n m : ℕ} (S : Set (BitString n))
    (f : BitString n → BitString m) : ℕ :=
  binaryComplexityOn nonXorBinInterpretation S f

/-- Minimum binary-gate complexity over `B₁ ∪ (B₂ \ {⊕, ≡})`. -/
noncomputable abbrev nonXorBinComplexity {n m : ℕ} (f : BitString n → BitString m) : ℕ :=
  binaryComplexity nonXorBinInterpretation f

/-- Minimum binary-gate complexity in the AIG basis on support `S`. -/
noncomputable abbrev aigComplexityOn {n m : ℕ} (S : Set (BitString n))
    (f : BitString n → BitString m) : ℕ :=
  binaryComplexityOn aigInterpretation S f

/-- Minimum binary-gate complexity in the AIG basis (`size_AIG`). -/
noncomputable abbrev aigComplexity {n m : ℕ} (f : BitString n → BitString m) : ℕ :=
  binaryComplexity aigInterpretation f

/-- **Full-basis / XAIG complexity equivalence (`main.tex:351-357`)**: on any support `S`, the
minimum binary-gate size over `B₁ ∪ B₂` equals the minimum XAIG size. -/
theorem fullBinComplexityOn_eq_xaigComplexityOn {n m : ℕ} (S : Set (BitString n))
    (f : BitString n → BitString m) :
    fullBinComplexityOn S f = xaigComplexityOn S f := by
  have h1 := eBinaryComplexityOn_le_of_simulatesWithBinaryCost
    xaig_simulatesWithBinaryCost_fullBin S f
  have h2 := eBinaryComplexityOn_le_of_simulatesWithBinaryCost
    fullBin_simulatesWithBinaryCost_xaig S f
  have heq : eBinaryComplexityOn fullBinInterpretation S f =
      eBinaryComplexityOn xaigInterpretation S f := le_antisymm h2 h1
  rw [← natCast_binaryComplexityOn, ← natCast_binaryComplexityOn] at heq
  exact_mod_cast heq

/-- **Full-basis / XAIG complexity equivalence (`main.tex:351-357`)**: for every Boolean function
`f ∈ B_{n,m}`, the minimum circuit size over `B₁ ∪ B₂` equals `size_XAIG(f)`. -/
theorem fullBinComplexity_eq_xaigComplexity {n m : ℕ} (f : BitString n → BitString m) :
    fullBinComplexity f = xaigComplexity f := by
  rw [fullBinComplexity, xaigComplexity, binaryComplexity_eq_binaryComplexityOn_univ,
    binaryComplexity_eq_binaryComplexityOn_univ]
  exact fullBinComplexityOn_eq_xaigComplexityOn Set.univ f

/-- **Non-XOR / AIG complexity equivalence (`main.tex:364-376`)**: on any support `S`, the minimum
binary-gate size over `B₁ ∪ (B₂ \ {⊕, ≡})` equals the minimum AIG size. -/
theorem nonXorBinComplexityOn_eq_aigComplexityOn {n m : ℕ} (S : Set (BitString n))
    (f : BitString n → BitString m) :
    nonXorBinComplexityOn S f = aigComplexityOn S f := by
  have h1 := eBinaryComplexityOn_le_of_simulatesWithBinaryCost
    aig_simulatesWithBinaryCost_nonXorBin S f
  have h2 := eBinaryComplexityOn_le_of_simulatesWithBinaryCost
    nonXorBin_simulatesWithBinaryCost_aig S f
  have heq : eBinaryComplexityOn nonXorBinInterpretation S f =
      eBinaryComplexityOn aigInterpretation S f := le_antisymm h2 h1
  rw [← natCast_binaryComplexityOn, ← natCast_binaryComplexityOn] at heq
  exact_mod_cast heq

/-- **Non-XOR / AIG complexity equivalence (`main.tex:364-376`)**: for every Boolean function
`f ∈ B_{n,m}`, the minimum circuit size over `B₁ ∪ (B₂ \ {⊕, ≡})` equals `size_AIG(f)`. -/
theorem nonXorBinComplexity_eq_aigComplexity {n m : ℕ} (f : BitString n → BitString m) :
    nonXorBinComplexity f = aigComplexity f := by
  rw [nonXorBinComplexity, aigComplexity, binaryComplexity_eq_binaryComplexityOn_univ,
    binaryComplexity_eq_binaryComplexityOn_univ]
  exact nonXorBinComplexityOn_eq_aigComplexityOn Set.univ f

/-- XAIG complexity is at most AIG complexity on every support. -/
theorem xaigComplexityOn_le_aigComplexityOn {n m : ℕ} (S : Set (BitString n))
    (f : BitString n → BitString m) :
    xaigComplexityOn S f ≤ aigComplexityOn S f := by
  have h := eBinaryComplexityOn_le_of_simulatesWithBinaryCost
    xaig_simulatesWithBinaryCost_aig S f
  rw [← natCast_binaryComplexityOn, ← natCast_binaryComplexityOn] at h
  exact_mod_cast h

/-- XAIG complexity is at most AIG complexity. -/
theorem xaigComplexity_le_aigComplexity {n m : ℕ} (f : BitString n → BitString m) :
    xaigComplexity f ≤ aigComplexity f := by
  rw [xaigComplexity, aigComplexity, binaryComplexity_eq_binaryComplexityOn_univ,
    binaryComplexity_eq_binaryComplexityOn_univ]
  exact xaigComplexityOn_le_aigComplexityOn Set.univ f

/-- Embed an AIG operation into XAIG. -/
def aigOpToXAIG : AIGOp → XAIGOp
  | .const b => .const b
  | .not => .not
  | .and => .and

/-- Map an AIG line into an XAIG line. -/
def aigLineToXAIG {n g : ℕ} (line : Line aigSignature n g) : Line xaigSignature n g where
  op := aigOpToXAIG line.op
  wires := match line.op, line.wires with
    | .const _, w => w
    | .not, w => w
    | .and, w => w

/-- Map an AIG program into an XAIG program. -/
def aigProgramToXAIG {n g : ℕ} : Program aigSignature n g → Program xaigSignature n g
  | .empty => .empty
  | .gate p line => .gate (aigProgramToXAIG p) (aigLineToXAIG line)

/-- Embed an AIG circuit into an XAIG circuit without changing its gate structure. -/
def aigToXAIG {n m : ℕ} (c : Circuit aigSignature n m) : Circuit xaigSignature n m where
  size := c.size
  program := aigProgramToXAIG c.program
  outputs := c.outputs

/-- `aigProgramToXAIG` preserves evaluation. -/
theorem eval_aigProgramToXAIG {n g : ℕ} (p : Program aigSignature n g) (x : BitString n) :
    (aigProgramToXAIG p).eval xaigInterpretation x = p.eval aigInterpretation x := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    rcases line with ⟨op, wires⟩
    funext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [aigProgramToXAIG, Program.eval_gate_last, Program.eval_gate_last, ih]
      cases op <;>
        simp [Line.eval, aigLineToXAIG, aigOpToXAIG]
    · simp only [aigProgramToXAIG, Program.eval_gate_castSucc]
      exact congrFun ih j

/-- `aigToXAIG` preserves circuit evaluation. -/
@[simp] theorem eval_aigToXAIG {n m : ℕ} (c : Circuit aigSignature n m) (x : BitString n) :
    (aigToXAIG c).eval xaigInterpretation x = c.eval aigInterpretation x := by
  funext j
  simp only [circuit_eval_apply, aigToXAIG, Program.trace]
  cases c.outputs j with
  | input i => rfl
  | gate g => exact congrFun (eval_aigProgramToXAIG c.program x) g

private theorem binaryCost_aigProgramToXAIG {n g : ℕ} (p : Program aigSignature n g) :
    (aigProgramToXAIG p).cost (binaryCost xaigSignature) = p.cost (binaryCost aigSignature) := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    rcases line with ⟨op, wires⟩
    simp only [aigProgramToXAIG, Program.cost_gate, ih]
    cases op <;> simp [aigLineToXAIG, aigOpToXAIG]

/-- `aigToXAIG` preserves binary-gate size. -/
@[simp] theorem binarySize_aigToXAIG {n m : ℕ} (c : Circuit aigSignature n m) :
    binarySize (aigToXAIG c) = binarySize c :=
  binaryCost_aigProgramToXAIG c.program

/-! ### Signed-Edge `AIGGraph` ↔ `aigSignature` Equivalence (`main.tex:367-370`) -/

private def aigProgramToCircuitAux {n g : ℕ} :
    AIGProgram n g →
      Σ k : ℕ, Program aigSignature n k × (Fin g → Wire n k)
  | .empty => ⟨0, .empty, Fin.elim0⟩
  | .gate p node =>
    let ⟨k, prog, wireOf⟩ := aigProgramToCircuitAux p
    let mapW : Wire n _ → Wire n k
      | .input i => .input i
      | .gate j => wireOf j
    let lw := mapW node.leftWire
    let rw_ := mapW node.rightWire
    let prog1 := prog.gate ⟨.not, fun _ => lw⟩
    let l1 : Wire n (k + 1) := if node.leftNeg then .gate (Fin.last k) else lw.castSucc
    let prog2 := prog1.gate ⟨.not, fun _ => rw_.castSucc⟩
    let r2 : Wire n (k + 2) :=
      if node.rightNeg then .gate (Fin.last (k + 1)) else rw_.castSucc.castSucc
    let l2 : Wire n (k + 2) := l1.castSucc
    let prog3 := prog2.gate ⟨.and, fun i => if i.val = 0 then l2 else r2⟩
    ⟨k + 3, prog3, Fin.lastCases (.gate (Fin.last (k + 2)))
      (fun j => ((wireOf j).castSucc.castSucc.castSucc))⟩

private theorem aigProgramToCircuitAux_cost {n g : ℕ} (p : AIGProgram n g) :
    (aigProgramToCircuitAux p).2.1.cost (binaryCost aigSignature) = g := by
  induction p with
  | empty => rfl
  | gate p node ih =>
    simp only [aigProgramToCircuitAux, Program.cost_gate, binaryCost_aig, add_zero]
    exact congrArg (· + 1) ih

private theorem aigProgramToCircuitAux_eval {n g : ℕ} (p : AIGProgram n g) (x : BitString n)
    (j : Fin g) :
    (aigProgramToCircuitAux p).2.1.trace aigInterpretation x ((aigProgramToCircuitAux p).2.2 j) =
      p.eval x j := by
  induction p with
  | empty => exact Fin.elim0 j
  | @gate g p node ih =>
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [AIGProgram.eval_gate_last]
      dsimp only [aigProgramToCircuitAux]
      simp only [Fin.lastCases_last, Program.trace_gateWire, Program.gateFunction_apply,
        Program.eval_gate_last, Line.eval, aigInterpretation_and, Function.comp_apply,
        Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
      let mapW : Wire n g → Wire n (aigProgramToCircuitAux p).1 := fun w =>
        match w with
        | Wire.input i => Wire.input i
        | Wire.gate j => (aigProgramToCircuitAux p).2.2 j
      have hmap (w : Wire n g) :
          (aigProgramToCircuitAux p).2.1.trace aigInterpretation x (mapW w) =
            Wire.elim x (p.eval x) w := by
        cases w with
        | input i => rfl
        | gate j' => exact ih j'
      have hl :
          (((aigProgramToCircuitAux p).2.1.gate ⟨.not, fun _ => mapW node.leftWire⟩).gate
              ⟨.not, fun _ => (mapW node.rightWire).castSucc⟩).trace
            aigInterpretation x
            ((if node.leftNeg then Wire.gate (Fin.last (aigProgramToCircuitAux p).1)
              else (mapW node.leftWire).castSucc).castSucc) =
          (Wire.elim x (p.eval x) node.leftWire ^^ node.leftNeg) := by
        rw [Program.trace_gate_castSucc]
        cases node.leftNeg
        · simp only [Bool.false_eq_true, ↓reduceIte, Program.trace_gate_castSucc, hmap,
            Bool.xor_false]
        · simp only [↓reduceIte, Program.trace_gateWire, Program.gateFunction_apply,
            Program.eval_gate_last, Line.eval, aigInterpretation_not, Function.comp_apply,
            Bool.xor_true]
          exact congrArg (!·) (hmap node.leftWire)
      have hr :
          (((aigProgramToCircuitAux p).2.1.gate ⟨.not, fun _ => mapW node.leftWire⟩).gate
              ⟨.not, fun _ => (mapW node.rightWire).castSucc⟩).trace
            aigInterpretation x
            (if node.rightNeg then Wire.gate (Fin.last ((aigProgramToCircuitAux p).1 + 1))
              else (mapW node.rightWire).castSucc.castSucc) =
          (Wire.elim x (p.eval x) node.rightWire ^^ node.rightNeg) := by
        cases node.rightNeg
        · simp only [Bool.false_eq_true, ↓reduceIte, Program.trace_gate_castSucc, hmap,
            Bool.xor_false]
        · simp only [↓reduceIte, Program.trace_gateWire, Program.gateFunction_apply,
            Program.eval_gate_last, Line.eval, aigInterpretation_not, Function.comp_apply,
            Bool.xor_true]
          have h1 :
              ((aigProgramToCircuitAux p).2.1.gate ⟨.not, fun _ => mapW node.leftWire⟩).trace
                aigInterpretation x (mapW node.rightWire).castSucc =
              Wire.elim x (p.eval x) node.rightWire := by
            rw [Program.trace_gate_castSucc, hmap]
          exact congrArg (!·) h1
      change (((_ : Program aigSignature n _).trace aigInterpretation x _) &&
          ((_ : Program aigSignature n _).trace aigInterpretation x _)) = _
      rw [hl, hr]
    · rw [AIGProgram.eval_gate_castSucc]
      dsimp only [aigProgramToCircuitAux]
      simp only [Fin.lastCases_castSucc, Program.trace_gate_castSucc]
      exact ih j'

/-- Convert a signed-edge `AIGGraph` to an `aigSignature` circuit of identical binary-gate size. -/
def AIGGraph.toCircuit {n m : ℕ} (G : AIGGraph n m) : Circuit aigSignature n m :=
  let ⟨_, prog, wireOf⟩ := aigProgramToCircuitAux G.program
  let base : Circuit aigSignature n (n + G.size) :=
    ⟨prog, Fin.addCases Wire.input wireOf⟩
  let outCirc (j : Fin m) : Circuit aigSignature (n + G.size) 1 :=
    match G.outputs j with
    | .const b => Circuit.oneGate (σ := aigSignature) (.const b) Fin.elim0
    | .wire (.input i) neg => aigLit (Fin.castAdd G.size i) neg
    | .wire (.gate g) neg => aigLit (Fin.natAdd n g) neg
  (Circuit.pi outCirc).comp base

/-- `AIGGraph.toCircuit` preserves evaluation. -/
@[simp] theorem AIGGraph.eval_toCircuit {n m : ℕ} (G : AIGGraph n m) (x : BitString n) :
    G.toCircuit.eval aigInterpretation x = G.eval x := by
  funext j
  simp only [AIGGraph.toCircuit, Circuit.eval_comp, Circuit.eval_pi, AIGGraph.eval_apply]
  cases ho : G.outputs j with
  | const b => simp
  | wire w neg =>
    cases w with
    | input i =>
      simp only [eval_aigLit, AIGEdge.eval_wire, Wire.elim_input]
      have h : (Circuit.eval ⟨(aigProgramToCircuitAux G.program).2.1,
          Fin.addCases Wire.input (aigProgramToCircuitAux G.program).2.2⟩
          aigInterpretation x (Fin.castAdd G.size i)) = x i := by
        simp [circuit_eval_apply, Fin.addCases_left]
      rw [h]
    | gate g =>
      simp only [eval_aigLit, AIGEdge.eval_wire, Wire.elim_gate]
      have h : (Circuit.eval ⟨(aigProgramToCircuitAux G.program).2.1,
          Fin.addCases Wire.input (aigProgramToCircuitAux G.program).2.2⟩
          aigInterpretation x (Fin.natAdd n g)) = G.program.eval x g := by
        simp only [circuit_eval_apply, Fin.addCases_right]
        exact aigProgramToCircuitAux_eval G.program x g
      rw [h]

/-- `AIGGraph.toCircuit` has exact binary-gate size `G.size`. -/
@[simp] theorem AIGGraph.binarySize_toCircuit {n m : ℕ} (G : AIGGraph n m) :
    binarySize G.toCircuit = G.size := by
  have hzero : ∀ j : Fin m, binarySize (match G.outputs j with
      | .const b => Circuit.oneGate (σ := aigSignature) (.const b) Fin.elim0
      | .wire (.input i) neg => aigLit (Fin.castAdd G.size i) neg
      | .wire (.gate g) neg => aigLit (Fin.natAdd n g) neg) = 0 := by
    intro j
    cases G.outputs j with
    | const b => simp
    | wire w neg => cases w <;> simp
  have hsum : (∑ j : Fin m, binarySize (match G.outputs j with
      | .const b => Circuit.oneGate (σ := aigSignature) (.const b) Fin.elim0
      | .wire (.input i) neg => aigLit (Fin.castAdd G.size i) neg
      | .wire (.gate g) neg => aigLit (Fin.natAdd n g) neg)) = 0 := by
    simp [hzero]
  rw [AIGGraph.toCircuit, binarySize_comp, binarySize_pi, hsum, add_zero]
  exact aigProgramToCircuitAux_cost G.program

private def aigProgramToGraphAux {n g : ℕ} :
    Program aigSignature n g →
      Σ k : ℕ, AIGProgram n k × (Fin g → AIGEdge n k)
  | .empty => ⟨0, .empty, Fin.elim0⟩
  | .gate p line =>
    let ⟨k, prog, edgeOf⟩ := aigProgramToGraphAux p
    let evalW : Wire n _ → AIGEdge n k
      | .input i => .wire (.input i) false
      | .gate j => edgeOf j
    match line.op, line.wires with
    | .const b, _ => ⟨k, prog, Fin.lastCases (.const b) edgeOf⟩
    | .not, w => ⟨k, prog, Fin.lastCases (evalW (w 0)).negate edgeOf⟩
    | .and, w =>
      match evalW (w 0), evalW (w 1) with
      | .const false, _ => ⟨k, prog, Fin.lastCases (.const false) edgeOf⟩
      | _, .const false => ⟨k, prog, Fin.lastCases (.const false) edgeOf⟩
      | .const true, e₂ => ⟨k, prog, Fin.lastCases e₂ edgeOf⟩
      | e₁, .const true => ⟨k, prog, Fin.lastCases e₁ edgeOf⟩
      | .wire w₁ n₁, .wire w₂ n₂ =>
        ⟨k + 1, prog.gate ⟨w₁, n₁, w₂, n₂⟩,
          Fin.lastCases (.wire (.gate (Fin.last k)) false) (fun j => (edgeOf j).castSucc)⟩

private theorem aigProgramToGraphAux_size_le {n g : ℕ} (p : Program aigSignature n g) :
    (aigProgramToGraphAux p).1 ≤ p.cost (binaryCost aigSignature) := by
  induction p with
  | empty => exact le_rfl
  | gate p line ih =>
    rcases line with ⟨op, wires⟩
    cases op with
    | const b =>
      simpa [aigProgramToGraphAux, Program.cost_gate] using ih
    | not =>
      simpa [aigProgramToGraphAux, Program.cost_gate] using ih
    | and =>
      dsimp only [aigProgramToGraphAux]
      simp only [Program.cost_gate, binaryCost_aig]
      cases (match wires 0 with
        | .input i => AIGEdge.wire (.input i) false
        | .gate j => (aigProgramToGraphAux p).2.2 j) with
      | const b₀ =>
        cases b₀
        · dsimp; omega
        · cases (match wires 1 with
            | .input i => AIGEdge.wire (.input i) false
            | .gate j => (aigProgramToGraphAux p).2.2 j) with
          | const b₁ => cases b₁ <;> dsimp <;> omega
          | wire w₁ n₁ => dsimp; omega
      | wire w₀ n₀ =>
        cases (match wires 1 with
          | .input i => AIGEdge.wire (.input i) false
          | .gate j => (aigProgramToGraphAux p).2.2 j) with
        | const b₁ => cases b₁ <;> dsimp <;> omega
        | wire w₁ n₁ => dsimp; omega

private theorem aigProgramToGraphAux_eval {n g : ℕ} (p : Program aigSignature n g)
    (x : BitString n) (j : Fin g) :
    ((aigProgramToGraphAux p).2.2 j).eval x ((aigProgramToGraphAux p).2.1.eval x) =
      p.eval aigInterpretation x j := by
  induction p with
  | empty => exact Fin.elim0 j
  | @gate g p line ih =>
    rcases line with ⟨op, wires⟩
    have hmap (w : Wire n g) :
        (match w with
          | .input i => AIGEdge.wire (.input i) false
          | .gate j => (aigProgramToGraphAux p).2.2 j).eval x
            ((aigProgramToGraphAux p).2.1.eval x) =
          Wire.elim x (p.eval aigInterpretation x) w := by
      cases w with
      | input i => simp
      | gate j' => exact ih j'
    cases op with
    | const b =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [aigProgramToGraphAux, Line.eval]
      · simp only [aigProgramToGraphAux, Fin.lastCases_castSucc, Program.eval_gate_castSucc]
        exact ih j'
    | not =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [aigProgramToGraphAux, Fin.lastCases_last, AIGEdge.eval_negate,
          Program.eval_gate_last, Line.eval, aigInterpretation_not, Function.comp_apply]
        exact congrArg (!·) (hmap (wires 0))
      · simp only [aigProgramToGraphAux, Fin.lastCases_castSucc, Program.eval_gate_castSucc]
        exact ih j'
    | and =>
      have h0 := hmap (wires 0)
      have h1 := hmap (wires 1)
      dsimp only [aigProgramToGraphAux]
      generalize he0 : (match wires 0 with
        | .input i => AIGEdge.wire (.input i) false
        | .gate j => (aigProgramToGraphAux p).2.2 j) = e0 at h0 ⊢
      generalize he1 : (match wires 1 with
        | .input i => AIGEdge.wire (.input i) false
        | .gate j => (aigProgramToGraphAux p).2.2 j) = e1 at h1 ⊢
      cases e0 with
      | const b₀ =>
        cases b₀
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [Fin.lastCases_last, AIGEdge.eval_const, Program.eval_gate_last, Line.eval,
              aigInterpretation_and, Function.comp_apply]
            rw [← h0]; simp
          · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]
            exact ih j'
        · cases e1 with
          | const b₁ =>
            cases b₁
            · refine Fin.lastCases ?_ (fun j' => ?_) j
              · simp only [Fin.lastCases_last, AIGEdge.eval_const, Program.eval_gate_last,
                  Line.eval, aigInterpretation_and, Function.comp_apply]
                rw [← h0, ← h1]; simp
              · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]
                exact ih j'
            · refine Fin.lastCases ?_ (fun j' => ?_) j
              · simp only [Fin.lastCases_last, AIGEdge.eval_const, Program.eval_gate_last,
                  Line.eval, aigInterpretation_and, Function.comp_apply]
                rw [← h0, ← h1]; simp
              · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]
                exact ih j'
          | wire w₁ n₁ =>
            refine Fin.lastCases ?_ (fun j' => ?_) j
            · simp only [Fin.lastCases_last, Program.eval_gate_last, Line.eval,
                aigInterpretation_and, Function.comp_apply]
              rw [← h0, ← h1]; simp
            · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]
              exact ih j'
      | wire w₀ n₀ =>
        cases e1 with
        | const b₁ =>
          cases b₁
          · refine Fin.lastCases ?_ (fun j' => ?_) j
            · simp only [Fin.lastCases_last, AIGEdge.eval_const, Program.eval_gate_last,
                Line.eval, aigInterpretation_and, Function.comp_apply]
              rw [← h1]; simp
            · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]
              exact ih j'
          · refine Fin.lastCases ?_ (fun j' => ?_) j
            · simp only [Fin.lastCases_last, Program.eval_gate_last, Line.eval,
                aigInterpretation_and, Function.comp_apply]
              rw [← h0, ← h1]; simp
            · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]
              exact ih j'
        | wire w₁ n₁ =>
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [Fin.lastCases_last, AIGEdge.eval_wire, Wire.elim_gate,
              AIGProgram.eval_gate_last, Bool.xor_false, Program.eval_gate_last, Line.eval,
              aigInterpretation_and, Function.comp_apply]
            rw [← h0, ← h1]
            simp
          · simp only [Fin.lastCases_castSucc, AIGEdge.eval_castSucc_gate,
              Program.eval_gate_castSucc]
            exact ih j'

/-- Translate any `aigSignature` circuit into an equivalent signed-edge `AIGGraph` by pushing
inverters and constants onto edges, without increasing the number of AND gates
(`main.tex:367-370`). -/
def aigCircuitToGraph {n m : ℕ} (c : Circuit aigSignature n m) : AIGGraph n m :=
  let ⟨k, prog, edgeOf⟩ := aigProgramToGraphAux c.program
  { size := k
    program := prog
    outputs := fun j => match c.outputs j with
      | .input i => .wire (.input i) false
      | .gate g => edgeOf g }

/-- `aigCircuitToGraph` preserves circuit evaluation. -/
@[simp] theorem eval_aigCircuitToGraph {n m : ℕ} (c : Circuit aigSignature n m)
    (x : BitString n) : (aigCircuitToGraph c).eval x = c.eval aigInterpretation x := by
  funext j
  simp only [aigCircuitToGraph, AIGGraph.eval_apply, circuit_eval_apply]
  cases c.outputs j with
  | input i => simp
  | gate g => exact aigProgramToGraphAux_eval c.program x g

/-- `aigCircuitToGraph` uses at most `binarySize c` AND gates. -/
theorem size_aigCircuitToGraph_le {n m : ℕ} (c : Circuit aigSignature n m) :
    (aigCircuitToGraph c).size ≤ binarySize c :=
  aigProgramToGraphAux_size_le c.program

/-- **Signed-edge AIG complexity characterization (`main.tex:367-370`)**: `size_AIG(f) ≤ k` if
and only if `f` is computed by a signed-edge `AIGGraph` with at most `k` internal AND gates. -/
theorem aigComplexity_le_iff_exists_aigGraph {n m k : ℕ} (f : BitString n → BitString m) :
    aigComplexity f ≤ k ↔ ∃ G : AIGGraph n m, G.Computes f ∧ G.size ≤ k := by
  rw [binaryComplexity_le_iff]
  constructor
  · rintro ⟨c, hc, hsize⟩
    exact ⟨aigCircuitToGraph c, fun x => (eval_aigCircuitToGraph c x).trans (hc x),
      (size_aigCircuitToGraph_le c).trans hsize⟩
  · rintro ⟨G, hG, hsize⟩
    exact ⟨G.toCircuit, fun x => (G.eval_toCircuit x).trans (hG x), by simpa using hsize⟩

/-! ### Figure 1 (`main.tex:305-348`): Size-5 XAIG Full Adder and Size-2 Half Adder -/

/-- Exact 5-gate XAIG Full Adder from Figure 1 (`main.tex:312-348`):
`a = x₁ ⊕ x₂`, `b = x₂ ⊕ x₃`, `c = a ∨ b = ¬(¬a ∧ ¬b)`, `w₀ = a ⊕ x₃`, `w₁ = c ⊕ w₀`. -/
def fullAdderXAIG : Circuit xaigSignature 3 2 :=
  let p1 : Program xaigSignature 3 1 :=
    Program.empty.gate ⟨.xor, ![.input 0, .input 1]⟩
  let p2 : Program xaigSignature 3 2 :=
    p1.gate ⟨.xor, ![.input 1, .input 2]⟩
  let p3 : Program xaigSignature 3 3 :=
    p2.gate ⟨.not, ![.gate 0]⟩
  let p4 : Program xaigSignature 3 4 :=
    p3.gate ⟨.not, ![.gate 1]⟩
  let p5 : Program xaigSignature 3 5 :=
    p4.gate ⟨.and, ![.gate 2, .gate 3]⟩
  let p6 : Program xaigSignature 3 6 :=
    p5.gate ⟨.not, ![.gate 4]⟩
  let p7 : Program xaigSignature 3 7 :=
    p6.gate ⟨.xor, ![.gate 0, .input 2]⟩
  let p8 : Program xaigSignature 3 8 :=
    p7.gate ⟨.xor, ![.gate 5, .gate 6]⟩
  ⟨p8, ![.gate 6, .gate 7]⟩

/-- Figure 1's Full Adder has binary-gate size exactly `5` (`main.tex:305`). -/
@[simp] theorem binarySize_fullAdderXAIG : binarySize fullAdderXAIG = 5 := by
  rfl

private lemma bitString3_eq_vec (x : BitString 3) : x = ![x 0, x 1, x 2] := by
  funext i
  fin_cases i <;> rfl

private lemma eq_of_bool3 {α : Type*} (f g : BitString 3 → α)
    (h : ∀ b0 b1 b2 : Bool, f ![b0, b1, b2] = g ![b0, b1, b2]) (x : BitString 3) :
    f x = g x := by
  rw [bitString3_eq_vec x]
  exact h (x 0) (x 1) (x 2)

/-- Figure 1's Full Adder computes `SUM₃` (`main.tex:305-348`). -/
theorem fullAdderXAIG_computes : fullAdderXAIG.Computes xaigInterpretation (sumFun 3) :=
  eq_of_bool3 _ _ fun b0 b1 b2 => by
    funext j; fin_cases j <;> cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- Corollary: `size_XAIG(SUM₃) ≤ 5` (Table 3, `main.tex:773`). -/
theorem xaigComplexity_sumFun_three_le : xaigComplexity (sumFun 3) ≤ 5 :=
  (binaryComplexity_le_of_computes fullAdderXAIG fullAdderXAIG_computes).trans_eq
    binarySize_fullAdderXAIG

/-- Size-2 XAIG Half Adder computing `SUM₂`: `w₀ = x₁ ⊕ x₂`, `w₁ = x₁ ∧ x₂`. -/
def halfAdderXAIG : Circuit xaigSignature 2 2 :=
  let p1 : Program xaigSignature 2 1 := Program.empty.gate ⟨.xor, ![.input 0, .input 1]⟩
  let p2 : Program xaigSignature 2 2 := p1.gate ⟨.and, ![.input 0, .input 1]⟩
  ⟨p2, ![.gate 0, .gate 1]⟩

/-- `halfAdderXAIG` has binary-gate size `2`. -/
@[simp] theorem binarySize_halfAdderXAIG : binarySize halfAdderXAIG = 2 := by
  rfl

/-- `halfAdderXAIG` computes `SUM₂`. -/
theorem halfAdderXAIG_computes : halfAdderXAIG.Computes xaigInterpretation (sumFun 2) := by
  intro x
  have hx : x = ![x 0, x 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  funext j
  generalize x 0 = b0
  generalize x 1 = b1
  fin_cases j <;> cases b0 <;> cases b1 <;> decide

/-! ### Figure 2 (`main.tex:372-430`): Size-7 Non-XOR and Signed-Edge AIG Full Adders -/

private def nonXorAnd : NonXorBinOp :=
  .binary (· && ·)
    (fun h => absurd (congrFun (congrFun h true) true) (by decide))
    (fun h => absurd (congrFun (congrFun h false) false) (by decide))

private def nonXorOr : NonXorBinOp :=
  .binary (· || ·)
    (fun h => absurd (congrFun (congrFun h true) true) (by decide))
    (fun h => absurd (congrFun (congrFun h false) false) (by decide))

private def nonXorGt : NonXorBinOp :=
  .binary (fun a b => a && !b)
    (fun h => absurd (congrFun (congrFun h false) true) (by decide))
    (fun h => absurd (congrFun (congrFun h false) false) (by decide))

/-- Exact 7-gate circuit over `B₂ \ {⊕, ≡}` computing `SUM₃` from Figure 2 left
(`main.tex:373-397`), using the binary operation `a > b = a ∧ ¬b`:
`g₁ = x₂ ∧ x₃`, `g₂ = x₂ ∨ x₃`, `g₃ = g₂ > g₁`, `g₄ = x₁ ∨ g₃`, `g₅ = x₁ ∧ g₃`,
`g₆ = g₄ > g₅`, `g₇ = g₁ ∨ g₅`. -/
def fullAdderNonXor : Circuit nonXorBinSignature 3 2 :=
  let p1 : Program nonXorBinSignature 3 1 :=
    Program.empty.gate ⟨nonXorAnd, ![.input 1, .input 2]⟩
  let p2 : Program nonXorBinSignature 3 2 :=
    p1.gate ⟨nonXorOr, ![.input 1, .input 2]⟩
  let p3 : Program nonXorBinSignature 3 3 :=
    p2.gate ⟨nonXorGt, ![.gate 1, .gate 0]⟩
  let p4 : Program nonXorBinSignature 3 4 :=
    p3.gate ⟨nonXorOr, ![.input 0, .gate 2]⟩
  let p5 : Program nonXorBinSignature 3 5 :=
    p4.gate ⟨nonXorAnd, ![.input 0, .gate 2]⟩
  let p6 : Program nonXorBinSignature 3 6 :=
    p5.gate ⟨nonXorGt, ![.gate 3, .gate 4]⟩
  let p7 : Program nonXorBinSignature 3 7 :=
    p6.gate ⟨nonXorOr, ![.gate 0, .gate 4]⟩
  ⟨p7, ![.gate 5, .gate 6]⟩

/-- Figure 2 left has binary-gate size `7`. -/
@[simp] theorem binarySize_fullAdderNonXor : binarySize fullAdderNonXor = 7 := by
  rfl

/-- Figure 2 left computes `SUM₃` (`main.tex:373-397`). -/
theorem fullAdderNonXor_computes :
    fullAdderNonXor.Computes nonXorBinInterpretation (sumFun 3) :=
  eq_of_bool3 _ _ fun b0 b1 b2 => by
    funext j; fin_cases j <;> cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- Exact 7-gate signed-edge AIG graph computing `SUM₃` from Figure 2 right (`main.tex:399-428`),
preserving every solid (`false`) and dashed (`true`) wire inversion flag verbatim. -/
def fullAdderAIGGraph : AIGGraph 3 2 :=
  let p1 : AIGProgram 3 1 := AIGProgram.empty.gate ⟨.input 1, false, .input 2, false⟩
  let p2 : AIGProgram 3 2 := p1.gate ⟨.input 1, true, .input 2, true⟩
  let p3 : AIGProgram 3 3 := p2.gate ⟨.gate 0, true, .gate 1, true⟩
  let p4 : AIGProgram 3 4 := p3.gate ⟨.input 0, true, .gate 2, true⟩
  let p5 : AIGProgram 3 5 := p4.gate ⟨.input 0, false, .gate 2, false⟩
  let p6 : AIGProgram 3 6 := p5.gate ⟨.gate 3, true, .gate 4, true⟩
  let p7 : AIGProgram 3 7 := p6.gate ⟨.gate 0, true, .gate 4, true⟩
  ⟨7, p7, ![.wire (.gate 5) false, .wire (.gate 6) true]⟩

/-- Figure 2 right has size `7`. -/
@[simp] theorem size_fullAdderAIGGraph : fullAdderAIGGraph.size = 7 := by
  rfl

/-- Figure 2 right computes `SUM₃` (`main.tex:399-428`). -/
theorem fullAdderAIGGraph_computes : fullAdderAIGGraph.Computes (sumFun 3) :=
  eq_of_bool3 _ _ fun b0 b1 b2 => by
    funext j; fin_cases j <;> cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- The Figure 2 right AIG Full Adder as a `Circuit aigSignature 3 2`. -/
def fullAdderAIG : Circuit aigSignature 3 2 :=
  fullAdderAIGGraph.toCircuit

/-- `fullAdderAIG` has binary-gate size `7`. -/
@[simp] theorem binarySize_fullAdderAIG : binarySize fullAdderAIG = 7 :=
  fullAdderAIGGraph.binarySize_toCircuit

/-- `fullAdderAIG` computes `SUM₃`. -/
theorem fullAdderAIG_computes : fullAdderAIG.Computes aigInterpretation (sumFun 3) :=
  fun x => (fullAdderAIGGraph.eval_toCircuit x).trans (fullAdderAIGGraph_computes x)

/-- Corollary: `size_AIG(SUM₃) ≤ 7` (Table 3, `main.tex:774`). -/
theorem aigComplexity_sumFun_three_le : aigComplexity (sumFun 3) ≤ 7 :=
  (binaryComplexity_le_of_computes fullAdderAIG fullAdderAIG_computes).trans_eq
    binarySize_fullAdderAIG

/-- Size-3 signed-edge AIG Half Adder computing `SUM₂`. -/
def halfAdderAIGGraph : AIGGraph 2 2 :=
  let p1 : AIGProgram 2 1 := AIGProgram.empty.gate ⟨.input 0, false, .input 1, false⟩
  let p2 : AIGProgram 2 2 := p1.gate ⟨.input 0, true, .input 1, true⟩
  let p3 : AIGProgram 2 3 := p2.gate ⟨.gate 0, true, .gate 1, true⟩
  ⟨3, p3, ![.wire (.gate 2) false, .wire (.gate 0) false]⟩

/-- Size-3 AIG Half Adder circuit computing `SUM₂`. -/
def halfAdderAIG : Circuit aigSignature 2 2 :=
  halfAdderAIGGraph.toCircuit

/-- `halfAdderAIG` has binary-gate size `3`. -/
@[simp] theorem binarySize_halfAdderAIG : binarySize halfAdderAIG = 3 :=
  halfAdderAIGGraph.binarySize_toCircuit

/-- `halfAdderAIG` computes `SUM₂`. -/
theorem halfAdderAIG_computes : halfAdderAIG.Computes aigInterpretation (sumFun 2) := by
  intro x
  rw [halfAdderAIG, halfAdderAIGGraph.eval_toCircuit]
  have hx : x = ![x 0, x 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  funext j
  generalize x 0 = b0
  generalize x 1 = b1
  fin_cases j <;> cases b0 <;> cases b1 <;> decide

/-- Arithmetic identity for `fullAdderXAIG`: `sum + 2 * carry = a + b + c`. -/
theorem fullAdderXAIG_arith (a b c : Bool) :
    (fullAdderXAIG.eval xaigInterpretation ![a, b, c] 0).toNat +
      2 * (fullAdderXAIG.eval xaigInterpretation ![a, b, c] 1).toNat =
    a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

/-- Arithmetic identity for `halfAdderXAIG`: `sum + 2 * carry = a + b`. -/
theorem halfAdderXAIG_arith (a b : Bool) :
    (halfAdderXAIG.eval xaigInterpretation ![a, b] 0).toNat +
      2 * (halfAdderXAIG.eval xaigInterpretation ![a, b] 1).toNat =
    a.toNat + b.toNat := by
  cases a <;> cases b <;> decide

/-- Arithmetic identity for `fullAdderAIG`: `sum + 2 * carry = a + b + c`. -/
theorem fullAdderAIG_arith (a b c : Bool) :
    (fullAdderAIG.eval aigInterpretation ![a, b, c] 0).toNat +
      2 * (fullAdderAIG.eval aigInterpretation ![a, b, c] 1).toNat =
    a.toNat + b.toNat + c.toNat := by
  rw [fullAdderAIG, fullAdderAIGGraph.eval_toCircuit]
  cases a <;> cases b <;> cases c <;> decide

/-- Arithmetic identity for `halfAdderAIG`: `sum + 2 * carry = a + b`. -/
theorem halfAdderAIG_arith (a b : Bool) :
    (halfAdderAIG.eval aigInterpretation ![a, b] 0).toNat +
      2 * (halfAdderAIG.eval aigInterpretation ![a, b] 1).toNat =
    a.toNat + b.toNat := by
  rw [halfAdderAIG, halfAdderAIGGraph.eval_toCircuit]
  cases a <;> cases b <;> decide

end Papers.arxiv_2412_14933
