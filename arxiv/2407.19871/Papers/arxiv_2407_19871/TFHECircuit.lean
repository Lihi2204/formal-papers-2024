module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joon Soo Yoo, Mi Yeon Hong, Ji Won Heo,
   Kang Hoon Lee, Ji Won Yoon, "Fast Private Location-based Information Retrieval Over the
   Torus", arXiv:2407.19871, https://arxiv.org/abs/2407.19871. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Composition
public import Cslib.Computability.Circuit.Depth
public import Cslib.Computability.Circuit.Homomorphism
public import CslibFrontier.Computability.Circuit.CompositionDepth
public import Papers.arxiv_2407_19871.TLWE

import Mathlib.Tactic.FinCases

/-!
# TFHE Circuit Signature, Homomorphism Soundness, and Gate Cost

Connects TLWE homomorphic gate evaluation (`TLWE.lean`) to `Cslib.Circuits.Circuit`, establishing
universal circuit-level homomorphic soundness via `Cslib.Circuits.Circuit.map_eval` and exact
bootstrapped gate cost accounting matching Section 5.2 (`main.tex:522`) of `arXiv:2407.19871`.

## Main definitions

* `TFHEOp`, `tfheSignature`: `Cslib.Circuits.Signature` for TFHE gates
  (`const`, `not`, `and`, `xor`, `xnor`, `mux`).
* `tfheBoolInterp`, `tfheHomInterp`, `FreshTLWE`, `tfheFreshInterp`: Boolean and homomorphic
  TLWE interpretations of `tfheSignature`.
* `sampleHom`, `decryptHom`: `Cslib.Circuits.Homomorphism` witnesses from `tfheFreshInterp`
  to `tfheHomInterp` and `tfheBoolInterp`.
* `opBootCost`, `programBootCost`, `circuitBootCost`: exact TFHE bootstrapping evaluation cost
  (`const, not ↦ 0`, `and, xor, xnor ↦ 1`, `mux ↦ 2`, `main.tex:522`).
* Primitive gate circuits `constCircuit`, `notCircuit`, `andCircuit`, `xorCircuit`, `xnorCircuit`,
  `muxCircuit`.

## Main results

* `eval_tfheHomInterp_encrypts`, `decrypt_eval_tfheHomInterp`: every `tfheSignature` circuit
  evaluated homomorphically over `UnitAddCircle` preserves the `< 1/16` noise invariant and
  decrypts to the exact plaintext Boolean circuit evaluation.
* `circuitBootCost_comp`, `circuitBootCost_append`: additivity of bootstrapped gate cost under
  circuit composition and parallel concatenation.
-/

public section

namespace Papers.arxiv_2407_19871

/-- Gate operations in the TFHE circuit basis of `arXiv:2407.19871`
(`main.tex:217-225,287-298,356-367,387,430`). -/
inductive TFHEOp : Type
  /-- Constant noiseless Boolean bit. -/
  | const (b : Bool)
  /-- Noise-free homomorphic negation (`HomNOT`). -/
  | not
  /-- Bootstrapped homomorphic conjunction (`HomAND`). -/
  | and
  /-- Bootstrapped homomorphic exclusive-or (`HomXOR`). -/
  | xor
  /-- Bootstrapped homomorphic equivalence (`HomXNOR`). -/
  | xnor
  /-- Two-bootstrap homomorphic multiplexer (`HomMUX(c, d₁, d₀) = if c then d₁ else d₀`). -/
  | mux
  deriving DecidableEq

/-- The TFHE gate signature as a `Cslib.Circuits.Signature`. -/
abbrev tfheSignature : Cslib.Circuits.Signature where
  Op := TFHEOp
  Arity
    | .const _ => 0
    | .not => 1
    | .and => 2
    | .xor => 2
    | .xnor => 2
    | .mux => 3

/-- Standard plaintext Boolean interpretation of `tfheSignature`. -/
def tfheBoolInterp : Cslib.Circuits.Interpretation tfheSignature Bool
  | .const b, _ => b
  | .not, x => !(x 0)
  | .and, x => x 0 && x 1
  | .xor, x => xor (x 0) (x 1)
  | .xnor, x => !(xor (x 0) (x 1))
  | .mux, x => if x 0 then x 1 else x 2

/-- Homomorphic TLWE interpretation of `tfheSignature` over `UnitAddCircle`. -/
noncomputable def tfheHomInterp {n : ℕ} {K : Cslib.BitString n} (boot : GateBootstrap n K) :
    Cslib.Circuits.Interpretation tfheSignature (TLWESample n)
  | .const b, _ => trivialPlaintext b
  | .not, x => homNot (x 0)
  | .and, x => homAnd boot (x 0) (x 1)
  | .xor, x => homXor boot (x 0) (x 1)
  | .xnor, x => homXnor boot (x 0) (x 1)
  | .mux, x => homMux boot (x 0) (x 1) (x 2)

/-- A valid TLWE ciphertext carrying a proof that it encrypts some bit with error `< 1/16`. -/
@[ext]
structure FreshTLWE (n : ℕ) (K : Cslib.BitString n) where
  /-- The underlying TLWE sample over `UnitAddCircle`. -/
  sample : TLWESample n
  /-- Proof that `sample` is a valid `< 1/16`-noise encryption of some Boolean bit. -/
  valid : ∃ m : Bool, Encrypts K m (1 / 16) sample

/-- Any `FreshTLWE` encrypts its own decryption with noise bound `1/16`. -/
theorem FreshTLWE.encrypts_decrypt {n : ℕ} {K : Cslib.BitString n} (ct : FreshTLWE n K) :
    Encrypts K (decrypt K ct.sample) (1 / 16) ct.sample := by
  rcases ct.valid with ⟨m, hm⟩
  rwa [decrypt_eq_of_encrypts_sixteenth hm]

/-- Package a TLWE sample together with an `Encrypts K m (1/16)` proof as a `FreshTLWE`. -/
def FreshTLWE.ofEncrypts {n : ℕ} {K : Cslib.BitString n} {m : Bool} {ct : TLWESample n}
    (h : Encrypts K m (1 / 16) ct) : FreshTLWE n K :=
  ⟨ct, ⟨m, h⟩⟩

/-- Homomorphic interpretation restricted to `FreshTLWE n K`, certifying `< 1/16` noise
preservation at every gate. -/
noncomputable def tfheFreshInterp {n : ℕ} {K : Cslib.BitString n} (boot : GateBootstrap n K) :
    Cslib.Circuits.Interpretation tfheSignature (FreshTLWE n K)
  | .const b, _ => ⟨trivialPlaintext b, ⟨b, trivialPlaintext_encrypts K b (by norm_num)⟩⟩
  | .not, x => ⟨homNot (x 0).sample, ⟨!(decrypt K (x 0).sample),
      homNot_encrypts (x 0).encrypts_decrypt⟩⟩
  | .and, x => ⟨homAnd boot (x 0).sample (x 1).sample,
      ⟨decrypt K (x 0).sample && decrypt K (x 1).sample,
        homAnd_encrypts boot (x 0).encrypts_decrypt (x 1).encrypts_decrypt⟩⟩
  | .xor, x => ⟨homXor boot (x 0).sample (x 1).sample,
      ⟨xor (decrypt K (x 0).sample) (decrypt K (x 1).sample),
        homXor_encrypts boot (x 0).encrypts_decrypt (x 1).encrypts_decrypt⟩⟩
  | .xnor, x => ⟨homXnor boot (x 0).sample (x 1).sample,
      ⟨!(xor (decrypt K (x 0).sample) (decrypt K (x 1).sample)),
        homXnor_encrypts boot (x 0).encrypts_decrypt (x 1).encrypts_decrypt⟩⟩
  | .mux, x => ⟨homMux boot (x 0).sample (x 1).sample (x 2).sample,
      ⟨if decrypt K (x 0).sample then decrypt K (x 1).sample else decrypt K (x 2).sample,
        homMux_encrypts boot (x 0).encrypts_decrypt (x 1).encrypts_decrypt
          (x 2).encrypts_decrypt⟩⟩

/-- Forgetful homomorphism from `tfheFreshInterp boot` to `tfheHomInterp boot`. -/
noncomputable def sampleHom {n : ℕ} {K : Cslib.BitString n} (boot : GateBootstrap n K) :
    Cslib.Circuits.Homomorphism (tfheFreshInterp boot) (tfheHomInterp boot) where
  map ct := ct.sample
  homomorphic op input := by
    cases op <;> rfl

/-- Decryption homomorphism from `tfheFreshInterp boot` to `tfheBoolInterp`. -/
noncomputable def decryptHom {n : ℕ} {K : Cslib.BitString n} (boot : GateBootstrap n K) :
    Cslib.Circuits.Homomorphism (tfheFreshInterp boot) tfheBoolInterp where
  map ct := decrypt K ct.sample
  homomorphic op input := by
    cases op with
    | const b =>
      exact decrypt_eq_of_encrypts_sixteenth (trivialPlaintext_encrypts K b (by norm_num))
    | not =>
      exact decrypt_eq_of_encrypts_sixteenth (homNot_encrypts (input 0).encrypts_decrypt)
    | and =>
      exact decrypt_eq_of_encrypts_sixteenth
        (homAnd_encrypts boot (input 0).encrypts_decrypt (input 1).encrypts_decrypt)
    | xor =>
      exact decrypt_eq_of_encrypts_sixteenth
        (homXor_encrypts boot (input 0).encrypts_decrypt (input 1).encrypts_decrypt)
    | xnor =>
      exact decrypt_eq_of_encrypts_sixteenth
        (homXnor_encrypts boot (input 0).encrypts_decrypt (input 1).encrypts_decrypt)
    | mux =>
      exact decrypt_eq_of_encrypts_sixteenth
        (homMux_encrypts boot (input 0).encrypts_decrypt (input 1).encrypts_decrypt
          (input 2).encrypts_decrypt)

/-- Universal TFHE circuit soundness theorem: evaluating any `tfheSignature` circuit under
`tfheHomInterp boot` on `< 1/16`-noise encryptions of `m` yields `< 1/16`-noise encryptions of
`c.eval tfheBoolInterp m`. -/
theorem eval_tfheHomInterp_encrypts {n p q : ℕ} {K : Cslib.BitString n}
    (boot : GateBootstrap n K) (c : Cslib.Circuits.Circuit tfheSignature p q)
    (m : Cslib.BitString p) (xs : Fin p → TLWESample n)
    (hxs : ∀ i, Encrypts K (m i) (1 / 16) (xs i)) :
    ∀ j, Encrypts K ((c.eval tfheBoolInterp m) j) (1 / 16)
      ((c.eval (tfheHomInterp boot) xs) j) := by
  let fx : Fin p → FreshTLWE n K := fun i ↦ FreshTLWE.ofEncrypts (hxs i)
  have hsample : (sampleHom boot).map ∘ c.eval (tfheFreshInterp boot) fx =
      c.eval (tfheHomInterp boot) xs := by
    have h := c.map_eval (sampleHom boot) fx
    have hcomp : (sampleHom boot).map ∘ fx = xs := rfl
    rwa [hcomp] at h
  have hdec : (decryptHom boot).map ∘ c.eval (tfheFreshInterp boot) fx =
      c.eval tfheBoolInterp m := by
    have h := c.map_eval (decryptHom boot) fx
    have hcomp : (decryptHom boot).map ∘ fx = m := by
      funext i
      exact decrypt_eq_of_encrypts_sixteenth (hxs i)
    rwa [hcomp] at h
  intro j
  have hvalid := ((c.eval (tfheFreshInterp boot) fx) j).encrypts_decrypt
  have hval_eq : ((c.eval (tfheFreshInterp boot) fx) j).sample =
      (c.eval (tfheHomInterp boot) xs) j := congrFun hsample j
  have hdec_eq : decrypt K ((c.eval (tfheFreshInterp boot) fx) j).sample =
      (c.eval tfheBoolInterp m) j := congrFun hdec j
  rw [hdec_eq, hval_eq] at hvalid
  exact hvalid

/-- End-to-end decryption correctness for any `tfheSignature` circuit over `UnitAddCircle`. -/
theorem decrypt_eval_tfheHomInterp {n p q : ℕ} {K : Cslib.BitString n}
    (boot : GateBootstrap n K) (c : Cslib.Circuits.Circuit tfheSignature p q)
    (m : Cslib.BitString p) (xs : Fin p → TLWESample n)
    (hxs : ∀ i, Encrypts K (m i) (1 / 16) (xs i)) :
    ∀ j, decrypt K ((c.eval (tfheHomInterp boot) xs) j) = (c.eval tfheBoolInterp m) j :=
  fun j ↦ decrypt_eq_of_encrypts_sixteenth (eval_tfheHomInterp_encrypts boot c m xs hxs j)

/-! ### Exact TFHE Bootstrapped Gate Cost (`main.tex:522`) -/

/-- Number of TFHE gate bootstrappings required by each gate (`main.tex:522`):
`const` and `not` require `0`, `and`/`xor`/`xnor` require `1`, and `mux` requires `2`. -/
def opBootCost : TFHEOp → ℕ
  | .const _ => 0
  | .not => 0
  | .and => 1
  | .xor => 1
  | .xnor => 1
  | .mux => 2

@[simp]
theorem opBootCost_const (b : Bool) : opBootCost (.const b) = 0 := by rfl

@[simp]
theorem opBootCost_not : opBootCost .not = 0 := by rfl

@[simp]
theorem opBootCost_and : opBootCost .and = 1 := by rfl

@[simp]
theorem opBootCost_xor : opBootCost .xor = 1 := by rfl

@[simp]
theorem opBootCost_xnor : opBootCost .xnor = 1 := by rfl

@[simp]
theorem opBootCost_mux : opBootCost .mux = 2 := by rfl

/-- Total bootstrapped gate evaluations across a `Cslib.Circuits.Program`. -/
def programBootCost {p g : ℕ} (prog : Cslib.Circuits.Program tfheSignature p g) : ℕ :=
  prog.foldl (fun acc line ↦ acc + opBootCost line.op) 0

/-- Total bootstrapped gate evaluations across a `Cslib.Circuits.Circuit`. -/
def circuitBootCost {p q : ℕ} (c : Cslib.Circuits.Circuit tfheSignature p q) : ℕ :=
  programBootCost c.program

@[simp]
theorem programBootCost_empty {p : ℕ} :
    programBootCost (Cslib.Circuits.Program.empty : Cslib.Circuits.Program tfheSignature p 0) =
      0 := by
  rfl

@[simp]
theorem programBootCost_gate {p g : ℕ} (prog : Cslib.Circuits.Program tfheSignature p g)
    (line : Cslib.Circuits.Line tfheSignature p g) :
    programBootCost (prog.gate line) = programBootCost prog + opBootCost line.op := by
  rfl

@[simp]
theorem programBootCost_mapInputs {p p' g : ℕ} (f : Fin p → Fin p')
    (prog : Cslib.Circuits.Program tfheSignature p g) :
    programBootCost (prog.mapInputs f) = programBootCost prog := by
  induction prog with
  | empty => simp [Cslib.Circuits.Program.mapInputs_empty]
  | gate prev line ih =>
    simp [Cslib.Circuits.Program.mapInputs_gate, ih, Cslib.Circuits.Line.mapInputs]

@[simp]
theorem programBootCost_append {n k g₁ g₂ : ℕ}
    (prog₁ : Cslib.Circuits.Program tfheSignature n g₁)
    (feed : Fin k → Cslib.Circuits.Wire n g₁)
    (prog₂ : Cslib.Circuits.Program tfheSignature k g₂) :
    programBootCost (prog₁.append feed prog₂) =
      programBootCost prog₁ + programBootCost prog₂ := by
  induction prog₂ with
  | empty =>
    change programBootCost prog₁ = programBootCost prog₁ + 0
    omega
  | gate prev line ih =>
    change programBootCost ((prog₁.append feed prev).gate (line.mapWires _)) =
      programBootCost prog₁ + programBootCost (prev.gate line)
    rw [programBootCost_gate, programBootCost_gate, ih, Cslib.Circuits.Line.mapWires_op]
    omega

@[simp]
theorem circuitBootCost_wiring {p q : ℕ} (select : Fin q → Fin p) :
    circuitBootCost (Cslib.Circuits.Circuit.wiring tfheSignature select) = 0 := by
  simp [circuitBootCost]

@[simp]
theorem circuitBootCost_mapInputs {p p' q : ℕ} (f : Fin p → Fin p')
    (c : Cslib.Circuits.Circuit tfheSignature p q) :
    circuitBootCost (c.mapInputs f) = circuitBootCost c := by
  change programBootCost (c.program.mapInputs f) = programBootCost c.program
  exact programBootCost_mapInputs f c.program

@[simp]
theorem circuitBootCost_comapOutputs {p q q' : ℕ} (f : Fin q' → Fin q)
    (c : Cslib.Circuits.Circuit tfheSignature p q) :
    circuitBootCost (c.comapOutputs f) = circuitBootCost c := by
  rfl

@[simp]
theorem circuitBootCost_comp {p r q : ℕ}
    (d : Cslib.Circuits.Circuit tfheSignature r q)
    (c : Cslib.Circuits.Circuit tfheSignature p r) :
    circuitBootCost (d.comp c) = circuitBootCost c + circuitBootCost d := by
  simp [circuitBootCost, Cslib.Circuits.Circuit.program_comp]

@[simp]
theorem circuitBootCost_append {p q₁ q₂ : ℕ}
    (c : Cslib.Circuits.Circuit tfheSignature p q₁)
    (d : Cslib.Circuits.Circuit tfheSignature p q₂) :
    circuitBootCost (c.append d) = circuitBootCost c + circuitBootCost d := by
  change programBootCost (c.program.append Cslib.Circuits.Wire.input d.program) =
    programBootCost c.program + programBootCost d.program
  exact programBootCost_append c.program Cslib.Circuits.Wire.input d.program

/-- Weighted parallel depth is invariant under input relabeling. -/
theorem depthWith_mapInputs {p p' q : ℕ} (cost : TFHEOp → ℕ)
    (f : Fin p → Fin p') (c : Cslib.Circuits.Circuit tfheSignature p q) :
    (c.mapInputs f).depthWith cost = c.depthWith cost := by
  have hwire : ∀ {g : ℕ} (prog : Cslib.Circuits.Program tfheSignature p g)
      (w : Cslib.Circuits.Wire p g),
      (prog.mapInputs f).wireDepthsWith cost (w.mapInputs f) =
        prog.wireDepthsWith cost w := by
    intro g prog
    induction prog with
    | empty =>
      intro w
      cases w with
      | input i => simp [Cslib.Circuits.Wire.mapInputs]
      | gate j => exact j.elim0
    | gate prev line ih =>
      intro w
      cases w using Cslib.Circuits.Wire.lastCases with
      | last =>
        simp only [Cslib.Circuits.Wire.mapInputs, Cslib.Circuits.Program.mapInputs_gate,
          Cslib.Circuits.Program.wireDepthsWith_gateWire,
          Cslib.Circuits.Program.depthsWith_gate_last, Cslib.Circuits.Line.depthWith_eq_sup,
          Cslib.Circuits.Line.mapInputs]
        congr 1
        refine Finset.sup_congr rfl fun a _ ↦ ?_
        exact ih (line.wires a)
      | castSucc w' =>
        have hcast : w'.castSucc.mapInputs f = (w'.mapInputs f).castSucc := by
          cases w' <;> rfl
        simp only [hcast, Cslib.Circuits.Program.mapInputs_gate,
          Cslib.Circuits.Program.wireDepthsWith_gate_castSucc]
        exact ih w'
  rw [Cslib.Circuits.Circuit.depthWith_eq_sup, Cslib.Circuits.Circuit.depthWith_eq_sup]
  refine Finset.sup_congr rfl fun j _ ↦ ?_
  exact hwire c.program (c.outputs j)

/-- Output projection cannot increase weighted parallel depth. -/
theorem depthWith_comapOutputs_le {p q q' : ℕ} (cost : TFHEOp → ℕ)
    (f : Fin q' → Fin q) (c : Cslib.Circuits.Circuit tfheSignature p q) :
    (c.comapOutputs f).depthWith cost ≤ c.depthWith cost := by
  rw [Cslib.Circuits.Circuit.depthWith_le_iff]
  intro j
  exact c.wireDepthsWith_outputs_le_depthWith cost (f j)

/-! ### Primitive Single-Gate `tfheSignature` Circuits -/

/-- Single-gate circuit executing operation `op` on `tfheSignature.Arity op` inputs. -/
def gateCircuit (op : TFHEOp) :
    Cslib.Circuits.Circuit tfheSignature (tfheSignature.Arity op) 1 where
  size := 1
  program := Cslib.Circuits.Program.empty.gate ⟨op, fun i ↦ .input i⟩
  outputs := fun _ ↦ .gate ⟨0, by decide⟩

/-- Evaluation of a single-gate circuit equals the interpretation of `op`. -/
@[simp]
theorem eval_gateCircuit {U : Type*} (op : TFHEOp)
    (I : Cslib.Circuits.Interpretation tfheSignature U)
    (x : Fin (tfheSignature.Arity op) → U) (j : Fin 1) :
    (gateCircuit op).eval I x j = I op x := by
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  change ((Cslib.Circuits.Program.empty (σ := tfheSignature)).gate
    ⟨op, fun i ↦ .input i⟩).trace I x (.gate ⟨0, by decide⟩) = I op x
  simp only [Cslib.Circuits.Program.trace, Cslib.Circuits.Program.eval, Cslib.Circuits.Line.eval]
  change Fin.lastCases (I op (Cslib.Circuits.Wire.elim x Fin.elim0 ∘
    fun i ↦ Cslib.Circuits.Wire.input i)) Fin.elim0 (Fin.last 0) = I op x
  rw [Fin.lastCases_last]
  congr 1

/-- Bootstrapped gate cost of a single-gate circuit equals `opBootCost op`. -/
@[simp]
theorem circuitBootCost_gateCircuit (op : TFHEOp) :
    circuitBootCost (gateCircuit op) = opBootCost op := by
  simp [circuitBootCost, gateCircuit]

/-- Weighted depth of a single-gate circuit equals `cost op`. -/
@[simp]
theorem depthWith_gateCircuit (cost : TFHEOp → ℕ) (op : TFHEOp) :
    (gateCircuit op).depthWith cost = cost op := by
  rw [Cslib.Circuits.Circuit.depthWith_eq_sup]
  have h1 : ∀ j : Fin 1,
      (gateCircuit op).program.wireDepthsWith cost ((gateCircuit op).outputs j) = cost op := by
    intro j
    change ((Cslib.Circuits.Program.empty (σ := tfheSignature)).gate
      ⟨op, fun i ↦ .input i⟩).depthsWith cost (Fin.last 0) = cost op
    rw [Cslib.Circuits.Program.depthsWith_gate_last, Cslib.Circuits.Line.depthWith_eq_sup]
    simp
  simp [h1]

/-- Constant-bit circuit (`0` inputs, `1` output). -/
def constCircuit (b : Bool) : Cslib.Circuits.Circuit tfheSignature 0 1 :=
  gateCircuit (.const b)

/-- `HomNOT` circuit (`1` input, `1` output). -/
def notCircuit : Cslib.Circuits.Circuit tfheSignature 1 1 :=
  gateCircuit .not

/-- `HomAND` circuit (`2` inputs, `1` output). -/
def andCircuit : Cslib.Circuits.Circuit tfheSignature 2 1 :=
  gateCircuit .and

/-- `HomXOR` circuit (`2` inputs, `1` output). -/
def xorCircuit : Cslib.Circuits.Circuit tfheSignature 2 1 :=
  gateCircuit .xor

/-- `HomXNOR` circuit (`2` inputs, `1` output). -/
def xnorCircuit : Cslib.Circuits.Circuit tfheSignature 2 1 :=
  gateCircuit .xnor

/-- `HomMUX` circuit (`3` inputs `(c, d₁, d₀)`, `1` output `if c then d₁ else d₀`). -/
def muxCircuit : Cslib.Circuits.Circuit tfheSignature 3 1 :=
  gateCircuit .mux

@[simp]
theorem eval_constCircuit_bool (b : Bool) (x : Fin 0 → Bool) (j : Fin 1) :
    (constCircuit b).eval tfheBoolInterp x j = b := by
  simp [constCircuit, tfheBoolInterp]

@[simp]
theorem eval_notCircuit_bool (x : Fin 1 → Bool) (j : Fin 1) :
    notCircuit.eval tfheBoolInterp x j = !(x 0) := by
  simp [notCircuit, tfheBoolInterp]

@[simp]
theorem eval_andCircuit_bool (x : Fin 2 → Bool) (j : Fin 1) :
    andCircuit.eval tfheBoolInterp x j = (x 0 && x 1) := by
  simp [andCircuit, tfheBoolInterp]

@[simp]
theorem eval_xorCircuit_bool (x : Fin 2 → Bool) (j : Fin 1) :
    xorCircuit.eval tfheBoolInterp x j = xor (x 0) (x 1) := by
  simp [xorCircuit, tfheBoolInterp]

@[simp]
theorem eval_xnorCircuit_bool (x : Fin 2 → Bool) (j : Fin 1) :
    xnorCircuit.eval tfheBoolInterp x j = !(xor (x 0) (x 1)) := by
  simp [xnorCircuit, tfheBoolInterp]

@[simp]
theorem eval_muxCircuit_bool (x : Fin 3 → Bool) (j : Fin 1) :
    muxCircuit.eval tfheBoolInterp x j = (if x 0 then x 1 else x 2) := by
  simp [muxCircuit, tfheBoolInterp]

@[simp]
theorem circuitBootCost_constCircuit (b : Bool) : circuitBootCost (constCircuit b) = 0 := by
  simp [constCircuit]

@[simp]
theorem circuitBootCost_notCircuit : circuitBootCost notCircuit = 0 := by
  simp [notCircuit]

@[simp]
theorem circuitBootCost_andCircuit : circuitBootCost andCircuit = 1 := by
  simp [andCircuit]

@[simp]
theorem circuitBootCost_xorCircuit : circuitBootCost xorCircuit = 1 := by
  simp [xorCircuit]

@[simp]
theorem circuitBootCost_xnorCircuit : circuitBootCost xnorCircuit = 1 := by
  simp [xnorCircuit]

@[simp]
theorem circuitBootCost_muxCircuit : circuitBootCost muxCircuit = 2 := by
  simp [muxCircuit]

@[simp]
theorem depthWith_constCircuit (cost : TFHEOp → ℕ) (b : Bool) :
    (constCircuit b).depthWith cost = cost (.const b) := by
  simp [constCircuit]

@[simp]
theorem depthWith_notCircuit (cost : TFHEOp → ℕ) :
    notCircuit.depthWith cost = cost .not := by
  simp [notCircuit]

@[simp]
theorem depthWith_andCircuit (cost : TFHEOp → ℕ) :
    andCircuit.depthWith cost = cost .and := by
  simp [andCircuit]

@[simp]
theorem depthWith_xorCircuit (cost : TFHEOp → ℕ) :
    xorCircuit.depthWith cost = cost .xor := by
  simp [xorCircuit]

@[simp]
theorem depthWith_xnorCircuit (cost : TFHEOp → ℕ) :
    xnorCircuit.depthWith cost = cost .xnor := by
  simp [xnorCircuit]

@[simp]
theorem depthWith_muxCircuit (cost : TFHEOp → ℕ) :
    muxCircuit.depthWith cost = cost .mux := by
  simp [muxCircuit]

end Papers.arxiv_2407_19871
