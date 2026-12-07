module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Ozgur Cildiroglu, Oguz Yayla, "Qubit
   Optimized Quantum Implementation of SLIM", arXiv:2412.10835,
   https://arxiv.org/abs/2412.10835, DOI: https://doi.org/10.1088/1402-4896/ae1336. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10835.ClassicalSLIM
public import Papers.arxiv_2412_10835.QuantumGates
import Mathlib.Tactic.FinCases

/-!
# 112-Qubit Ancilla-Free Quantum Implementation of SLIM

This module constructs and verifies the explicit 112-qubit, zero-ancilla quantum circuit for
32-round SLIM from Section 3 (`main.tex:246-340`) of H. O. Cildiroglu and O. Yayla, *Qubit
Optimized Quantum Implementation of SLIM* (`arXiv:2412.10835`), compiling directly to
`Cslib.Quantum.Circuit 112` on `Cslib.Quantum.Qubits 112`.

## Main definitions

* `sBoxCircuit`, `sBoxInvCircuit`: ancilla-free 4-qubit NCT quantum circuits for the PRESENT
  S-box (`2` NOT, `5` CNOT, `4` CCNOT, cost `27`, depth `33`) and its gate-reversed inverse.
* `pBoxCircuit`, `pBoxInvCircuit`: 16-qubit zero-cost SWAP circuits implementing
  `(0 7 5 14 9 10 15 12 3 8 4 11)(1 13 6 2)` and its inverse (`main.tex:324-325`).
* `parallelSboxCircuit`, `subLayerCircuit`, `subLayerInvCircuit`: parallel 4-bit S-box layers.
* `keyScheduleStepCircuit`, `keyScheduleStepInvCircuit`: 80-qubit ancilla-free quantum circuit
  for one round `i > 5` of the SLIM key schedule (`20` NOT, `130` CNOT, `40` CCNOT, cost `350`,
  depth `≤ 35`; `main.tex:263, 359, 371`).
* `kspForwardWithFeistel`, `kspInverse`, `kspFeistelRoundCircuit`: 112-qubit ancilla-free KSP,
  KSP⁻¹, and full Feistel round circuits (`main.tex:250, 328-339`).
* `slimQuantumCircuit`: complete 32-round, 112-qubit, zero-ancilla quantum circuit for SLIM.

## Main results

* `evalBit_sBoxCircuit`, `evalBit_sBoxInvCircuit`: exact basis-state verification of the
  4-qubit S-box and `S⁻¹`-box quantum circuits against `presentSbox` and `presentSboxInv`.
* `evalBit_pBoxCircuit`, `evalBit_pBoxInvCircuit`: exact verification of the 16-qubit SWAP
  P-box and `P⁻¹`-box circuits.
* `evalBit_keyScheduleStepCircuit`: exact verification of the 80-qubit key-schedule circuit
  with `20` NOT, `130` CNOT, `40` CCNOT, cost `350`, and depth `≤ 35`.
* `slimQuantumCircuit_eval_ket`: for every 32-bit plaintext `(U, D)` and 80-bit key `K`,
  `slimQuantumCircuit.toQuantumCircuit.eval |U, D, K⟩ = |SLIM_K(U, D), K₃₂⟩` on `112` qubits
  with zero ancillas.
* `slimQuantumDecrypt_eval_encrypt`: the gate-reversed 112-qubit circuit is the exact unitary
  inverse of `slimQuantumCircuit` on arbitrary quantum superpositions `ψ : Qubits 112`.
* `notCount_slimQuantumCircuit`, `cnotCount_slimQuantumCircuit`,
  `ccnotCount_slimQuantumCircuit`, `quantumCost_slimQuantumCircuit`,
  `quantumDepth_slimQuantumCircuit_le`: exact verified gate counts (`1052` NOT, `6326` CNOT,
  `2104` CCNOT, `9482` NCT gates, cost `17898`, depth `≤ 3153`) of the compiled 112-qubit
  circuit.
-/

public section

namespace Papers.arxiv_2412_10835

open Cslib
open Cslib.BitString
open Cslib.Crypto.LubyRackoff
open Cslib.Quantum

private theorem forall_bitString4' {P : BitString 4 → Prop}
    (h : ∀ b0 b1 b2 b3 : Bool, P ![b0, b1, b2, b3]) (x : BitString 4) : P x := by
  have hx : x = ![x 0, x 1, x 2, x 3] := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  exact h (x 0) (x 1) (x 2) (x 3)

/-! ### 4-qubit ancilla-free PRESENT S-box and `S⁻¹`-box quantum circuits (`main.tex:270-307`) -/

/-- Explicit 4-qubit ancilla-free NCT quantum circuit implementing the PRESENT / SLIM S-box with
exactly `2` NOT, `5` CNOT, and `4` CCNOT gates (total `11`, quantum cost `27`, ASAP depth `33`,
matching Table 2 and Section 4 at `main.tex:357, 371`). -/
def sBoxCircuit : RevCircuit 4 :=
  [ .x 0,
    .ccx 1 2 3 (by decide) (by decide) (by decide),
    .cx 3 1 (by decide),
    .cx 3 2 (by decide),
    .ccx 1 2 3 (by decide) (by decide) (by decide),
    .ccx 0 3 1 (by decide) (by decide) (by decide),
    .cx 1 3 (by decide),
    .cx 0 3 (by decide),
    .x 2,
    .cx 2 0 (by decide),
    .ccx 1 3 2 (by decide) (by decide) (by decide) ]

/-- Explicit 4-qubit ancilla-free NCT quantum circuit implementing `S⁻¹` as the exact gate-by-gate
reverse of `sBoxCircuit` (`2` NOT, `5` CNOT, `4` CCNOT, `11` gates, cost `27`, depth `33`).
Table 2 (`main.tex:358, 371`) tabulates a `10`-gate `(4, 2, 4)` `S⁻¹` circuit of cost `26` and
depth `32` (with `FIGURE11b.png` absent from `.source/`); `Resources.lean` verifies a depth-`32`,
`11`-gate cost-`27` variant (`sBoxInvDepth32Circuit`) and proves `(4, 2, 4)` cannot realize
`presentSboxInv` (`not_exists_revCircuit_table2SBoxInvProfile`), establishing tight `RevCircuit 4`
lower bounds (`NOT ≥ 1`, `CCNOT ≥ 4`, `CNOT ≥ 3` at `CCNOT ≤ 4`, `quantumCost ≥ 24`). -/
def sBoxInvCircuit : RevCircuit 4 :=
  sBoxCircuit.reverse

/-- `sBoxCircuit` computes the exact 4-bit PRESENT / SLIM S-box on every basis string. -/
theorem evalBit_sBoxCircuit (x : BitString 4) :
    RevCircuit.evalBit sBoxCircuit x = presentSbox x := by
  refine forall_bitString4' (P := fun y ↦ RevCircuit.evalBit sBoxCircuit y = presentSbox y) ?_ x
  intro b0 b1 b2 b3
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> funext i <;> fin_cases i <;> decide

/-- `sBoxInvCircuit` computes the exact inverse 4-bit PRESENT / SLIM S-box on every basis string. -/
theorem evalBit_sBoxInvCircuit (x : BitString 4) :
    RevCircuit.evalBit sBoxInvCircuit x = presentSboxInv x := by
  have h := RevCircuit.evalBit_reverse_evalBit sBoxCircuit (presentSboxInv x)
  rw [evalBit_sBoxCircuit, presentSbox_presentSboxInv] at h
  exact h

/-- `sBoxCircuit` implements `presentSbox` on `Cslib.Quantum.Qubits 4`. -/
theorem toQuantumCircuit_sBoxCircuit_eval_ket (x : BitString 4) :
    (RevCircuit.toQuantumCircuit sBoxCircuit).eval (ket x) = ket (presentSbox x) := by
  rw [RevCircuit.toQuantumCircuit_eval_ket, evalBit_sBoxCircuit]

/-- `sBoxInvCircuit` implements `presentSboxInv` on `Cslib.Quantum.Qubits 4`. -/
theorem toQuantumCircuit_sBoxInvCircuit_eval_ket (x : BitString 4) :
    (RevCircuit.toQuantumCircuit sBoxInvCircuit).eval (ket x) = ket (presentSboxInv x) := by
  rw [RevCircuit.toQuantumCircuit_eval_ket, evalBit_sBoxInvCircuit]

/-- `sBoxCircuit` uses `2` NOT gates (`main.tex:357`). -/
@[simp]
theorem notCount_sBoxCircuit : RevCircuit.notCount sBoxCircuit = 2 := by
  simp [sBoxCircuit]

/-- `sBoxCircuit` uses `5` CNOT gates (`main.tex:357`). -/
@[simp]
theorem cnotCount_sBoxCircuit : RevCircuit.cnotCount sBoxCircuit = 5 := by
  simp [sBoxCircuit]

/-- `sBoxCircuit` uses `4` CCNOT gates (`main.tex:357`). -/
@[simp]
theorem ccnotCount_sBoxCircuit : RevCircuit.ccnotCount sBoxCircuit = 4 := by
  simp [sBoxCircuit]

/-- `sBoxCircuit` has `11` total NCT gates (`main.tex:357`). -/
@[simp]
theorem nctGateCount_sBoxCircuit : RevCircuit.nctGateCount sBoxCircuit = 11 := by
  rw [RevCircuit.nctGateCount_eq_sum]
  simp

/-- `sBoxCircuit` has quantum cost `27` (`main.tex:357`). -/
@[simp]
theorem quantumCost_sBoxCircuit : RevCircuit.quantumCost sBoxCircuit = 27 := by
  rw [RevCircuit.quantumCost_eq_weighted_sum]
  simp

/-- `sBoxCircuit` has exact ASAP quantum depth `33` (`main.tex:371`). -/
@[simp]
theorem quantumDepth_sBoxCircuit : RevCircuit.quantumDepth sBoxCircuit = 33 := by
  decide

/-- `sBoxInvCircuit` uses `2` NOT gates. -/
@[simp]
theorem notCount_sBoxInvCircuit : RevCircuit.notCount sBoxInvCircuit = 2 := by
  simp [sBoxInvCircuit]

/-- `sBoxInvCircuit` uses `5` CNOT gates. -/
@[simp]
theorem cnotCount_sBoxInvCircuit : RevCircuit.cnotCount sBoxInvCircuit = 5 := by
  simp [sBoxInvCircuit]

/-- `sBoxInvCircuit` uses `4` CCNOT gates. -/
@[simp]
theorem ccnotCount_sBoxInvCircuit : RevCircuit.ccnotCount sBoxInvCircuit = 4 := by
  simp [sBoxInvCircuit]

/-- `sBoxInvCircuit` has quantum cost `27`. -/
@[simp]
theorem quantumCost_sBoxInvCircuit : RevCircuit.quantumCost sBoxInvCircuit = 27 := by
  simp [sBoxInvCircuit]

/-- `sBoxInvCircuit` has exact ASAP quantum depth `33`. -/
@[simp]
theorem quantumDepth_sBoxInvCircuit : RevCircuit.quantumDepth sBoxInvCircuit = 33 := by
  decide

/-! ### 16-qubit zero-cost SWAP P-box and `P⁻¹`-box circuits (`main.tex:308-326`) -/

/-- Transposition sequence of length `14` implementing the 16-bit P-box cycles
`(0 7 5 14 9 10 15 12 3 8 4 11)(1 13 6 2)` (`main.tex:324`). -/
def pBoxSwaps : List { p : Fin 16 × Fin 16 // p.1 ≠ p.2 } :=
  [ ⟨(0, 7), by decide⟩, ⟨(0, 5), by decide⟩, ⟨(0, 14), by decide⟩,
    ⟨(0, 9), by decide⟩, ⟨(0, 10), by decide⟩, ⟨(0, 15), by decide⟩,
    ⟨(0, 12), by decide⟩, ⟨(0, 3), by decide⟩, ⟨(0, 8), by decide⟩,
    ⟨(0, 4), by decide⟩, ⟨(0, 11), by decide⟩,
    ⟨(1, 13), by decide⟩, ⟨(1, 6), by decide⟩, ⟨(1, 2), by decide⟩ ]

/-- Transposition sequence of length `14` implementing the inverse 16-bit P-box cycles
`(0 11 4 8 3 12 15 10 9 14 5 7)(1 2 6 13)` (`main.tex:325`). -/
def pBoxInvSwaps : List { p : Fin 16 × Fin 16 // p.1 ≠ p.2 } :=
  [ ⟨(0, 11), by decide⟩, ⟨(0, 4), by decide⟩, ⟨(0, 8), by decide⟩,
    ⟨(0, 3), by decide⟩, ⟨(0, 12), by decide⟩, ⟨(0, 15), by decide⟩,
    ⟨(0, 10), by decide⟩, ⟨(0, 9), by decide⟩, ⟨(0, 14), by decide⟩,
    ⟨(0, 5), by decide⟩, ⟨(0, 7), by decide⟩,
    ⟨(1, 2), by decide⟩, ⟨(1, 6), by decide⟩, ⟨(1, 13), by decide⟩ ]

/-- 16-qubit SWAP quantum circuit for the SLIM P-box (`14` SWAPs, cost `0`, depth `0`). -/
def pBoxCircuit : RevCircuit 16 :=
  RevCircuit.swapSeq pBoxSwaps

/-- 16-qubit SWAP quantum circuit for the inverse SLIM `P⁻¹`-box (`14` SWAPs, cost `0`,
depth `0`). -/
def pBoxInvCircuit : RevCircuit 16 :=
  RevCircuit.swapSeq pBoxInvSwaps

/-- `pBoxSwaps` realizes `pBoxPerm.symm` on wire indices. -/
theorem swapSeqPerm_pBoxSwaps : RevCircuit.swapSeqPerm pBoxSwaps = pBoxPerm.symm := by
  ext i
  fin_cases i <;> rfl

/-- `pBoxInvSwaps` realizes `pBoxPerm` on wire indices. -/
theorem swapSeqPerm_pBoxInvSwaps : RevCircuit.swapSeqPerm pBoxInvSwaps = pBoxPerm := by
  ext i
  fin_cases i <;> rfl

/-- `pBoxCircuit` computes `pBoxEquiv` on every 16-bit basis string. -/
theorem evalBit_pBoxCircuit (x : BitString 16) :
    RevCircuit.evalBit pBoxCircuit x = pBoxEquiv x := by
  rw [pBoxCircuit, RevCircuit.evalBit_swapSeq, swapSeqPerm_pBoxSwaps]
  funext i
  exact (pBoxEquiv_apply x i).symm

/-- `pBoxInvCircuit` computes `pBoxEquiv.symm` on every 16-bit basis string. -/
theorem evalBit_pBoxInvCircuit (x : BitString 16) :
    RevCircuit.evalBit pBoxInvCircuit x = pBoxEquiv.symm x := by
  rw [pBoxInvCircuit, RevCircuit.evalBit_swapSeq, swapSeqPerm_pBoxInvSwaps]
  funext i
  exact (pBoxEquiv_symm_apply x i).symm

/-- `pBoxCircuit` has zero quantum cost (`main.tex:324`). -/
@[simp]
theorem quantumCost_pBoxCircuit : RevCircuit.quantumCost pBoxCircuit = 0 :=
  RevCircuit.quantumCost_swapSeq pBoxSwaps

/-- `pBoxInvCircuit` has zero quantum cost (`main.tex:324`). -/
@[simp]
theorem quantumCost_pBoxInvCircuit : RevCircuit.quantumCost pBoxInvCircuit = 0 :=
  RevCircuit.quantumCost_swapSeq pBoxInvSwaps

/-- `pBoxCircuit` has zero quantum depth. -/
@[simp]
theorem quantumDepth_pBoxCircuit : RevCircuit.quantumDepth pBoxCircuit = 0 :=
  RevCircuit.quantumDepth_swapSeq pBoxSwaps

/-- `pBoxInvCircuit` has zero quantum depth. -/
@[simp]
theorem quantumDepth_pBoxInvCircuit : RevCircuit.quantumDepth pBoxInvCircuit = 0 :=
  RevCircuit.quantumDepth_swapSeq pBoxInvSwaps

/-! ### Parallel 4-bit S-box layer on `4 * m` qubits -/

/-- Embedding of the `k`-th 4-qubit nibble into a `4 * m`-qubit register. -/
def nibbleEmb (m : ℕ) (k : Fin m) : Fin 4 ↪ Fin (4 * m) where
  toFun j := ⟨4 * k.val + j.val, by omega⟩
  inj' j₁ j₂ h := by
    apply Fin.ext
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega

/-- Evaluating `nibbleEmb m k` at `j` yields index `4 * k + j`. -/
@[simp]
theorem nibbleEmb_apply (m : ℕ) (k : Fin m) (j : Fin 4) :
    nibbleEmb m k j = ⟨4 * k.val + j.val, by omega⟩ := by
  rfl

/-- Distinct nibbles occupy disjoint wires in `Fin (4 * m)`. -/
theorem nibbleEmb_disjoint {m : ℕ} {k₁ k₂ : Fin m} (hne : k₁ ≠ k₂) (j₁ j₂ : Fin 4) :
    nibbleEmb m k₁ j₁ ≠ nibbleEmb m k₂ j₂ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [nibbleEmb_apply] at hv
  have hlt1 := j₁.isLt
  have hlt2 := j₂.isLt
  apply hne
  apply Fin.ext
  omega

/-- Parallel layer of `m` identical 4-qubit circuits acting on disjoint 4-qubit nibbles of a
`4 * m`-qubit register. -/
def parallelSboxCircuit (m : ℕ) (box : RevCircuit 4) : RevCircuit (4 * m) :=
  (List.finRange m).flatMap fun k ↦ RevCircuit.embed (nibbleEmb m k) box

private theorem evalBit_parallelSboxCircuit_aux (m : ℕ) (box : RevCircuit 4)
    (l : List (Fin m)) (hl : l.Nodup) (x : BitString (4 * m)) :
    (∀ k ∈ l, ∀ j : Fin 4,
      RevCircuit.evalBit (l.flatMap fun r ↦ RevCircuit.embed (nibbleEmb m r) box) x
        (nibbleEmb m k j) = RevCircuit.evalBit box (x ∘ nibbleEmb m k) j) ∧
    (∀ k : Fin m, k ∉ l → ∀ j : Fin 4,
      RevCircuit.evalBit (l.flatMap fun r ↦ RevCircuit.embed (nibbleEmb m r) box) x
        (nibbleEmb m k j) = x (nibbleEmb m k j)) := by
  induction l generalizing x with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hl
    have hstep := ih hrest (RevCircuit.evalBit (RevCircuit.embed (nibbleEmb m a) box) x)
    constructor
    · intro k hk j
      rw [List.flatMap_cons, RevCircuit.evalBit_append]
      rcases List.mem_cons.mp hk with rfl | hmem
      · rw [hstep.2 k ha j, RevCircuit.evalBit_embed_on]
      · rw [hstep.1 k hmem j]
        have hcomp : RevCircuit.evalBit (RevCircuit.embed (nibbleEmb m a) box) x ∘
            nibbleEmb m k = x ∘ nibbleEmb m k := by
          funext b
          have hne : a ≠ k := fun h ↦ ha (h ▸ hmem)
          exact RevCircuit.evalBit_embed_off (nibbleEmb m a) box x (nibbleEmb m k b)
            (fun r ↦ nibbleEmb_disjoint hne r b)
        rw [hcomp]
    · intro k hk j
      rw [List.flatMap_cons, RevCircuit.evalBit_append]
      have hne : a ≠ k := fun h ↦ hk (h ▸ List.mem_cons_self ..)
      have hkrest : k ∉ rest := fun h ↦ hk (List.mem_cons_of_mem a h)
      rw [hstep.2 k hkrest j,
        RevCircuit.evalBit_embed_off (nibbleEmb m a) box x (nibbleEmb m k j)
          (fun r ↦ nibbleEmb_disjoint hne r j)]

/-- `parallelSboxCircuit m sBoxCircuit` computes `parallelSboxEquiv m` on every basis string. -/
theorem evalBit_parallelSboxCircuit (m : ℕ) (x : BitString (4 * m)) :
    RevCircuit.evalBit (parallelSboxCircuit m sBoxCircuit) x = parallelSboxEquiv m x := by
  funext i
  have hi : i = nibbleEmb m ⟨i.val / 4, by omega⟩ ⟨i.val % 4, Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext
    simp only [nibbleEmb_apply]
    exact (Nat.div_add_mod i.val 4).symm
  conv_lhs => rw [hi]
  dsimp only [parallelSboxCircuit]
  rw [(evalBit_parallelSboxCircuit_aux m sBoxCircuit (List.finRange m)
    (List.nodup_finRange m) x).1 _ (List.mem_finRange _), evalBit_sBoxCircuit]
  conv_rhs => rw [hi]
  simpa [Function.comp_def, nibbleEmb_apply] using
    (parallelSboxEquiv_nibble m x ⟨i.val / 4, by omega⟩
      ⟨i.val % 4, Nat.mod_lt _ (by omega)⟩).symm

/-- `parallelSboxCircuit m sBoxInvCircuit` computes `(parallelSboxEquiv m).symm`. -/
theorem evalBit_parallelSboxInvCircuit (m : ℕ) (x : BitString (4 * m)) :
    RevCircuit.evalBit (parallelSboxCircuit m sBoxInvCircuit) x = (parallelSboxEquiv m).symm x := by
  funext i
  have hi : i = nibbleEmb m ⟨i.val / 4, by omega⟩ ⟨i.val % 4, Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext
    simp only [nibbleEmb_apply]
    exact (Nat.div_add_mod i.val 4).symm
  conv_lhs => rw [hi]
  dsimp only [parallelSboxCircuit]
  rw [(evalBit_parallelSboxCircuit_aux m sBoxInvCircuit (List.finRange m)
    (List.nodup_finRange m) x).1 _ (List.mem_finRange _), evalBit_sBoxInvCircuit]
  conv_rhs => rw [hi]
  simpa [Function.comp_def, nibbleEmb_apply] using
    (parallelSboxEquiv_symm_nibble m x ⟨i.val / 4, by omega⟩
      ⟨i.val % 4, Nat.mod_lt _ (by omega)⟩).symm

private theorem notCount_flatMap {α : Type*} {n : ℕ} (l : List α) (f : α → RevCircuit n)
    (c : ℕ) (hc : ∀ a ∈ l, RevCircuit.notCount (f a) = c) :
    RevCircuit.notCount (l.flatMap f) = l.length * c := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons, RevCircuit.notCount_append, hc a (List.mem_cons_self ..),
      ih (fun b hb ↦ hc b (List.mem_cons_of_mem a hb)), List.length_cons, Nat.add_mul,
      Nat.one_mul, Nat.add_comm]

private theorem cnotCount_flatMap {α : Type*} {n : ℕ} (l : List α) (f : α → RevCircuit n)
    (c : ℕ) (hc : ∀ a ∈ l, RevCircuit.cnotCount (f a) = c) :
    RevCircuit.cnotCount (l.flatMap f) = l.length * c := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons, RevCircuit.cnotCount_append, hc a (List.mem_cons_self ..),
      ih (fun b hb ↦ hc b (List.mem_cons_of_mem a hb)), List.length_cons, Nat.add_mul,
      Nat.one_mul, Nat.add_comm]

private theorem ccnotCount_flatMap {α : Type*} {n : ℕ} (l : List α) (f : α → RevCircuit n)
    (c : ℕ) (hc : ∀ a ∈ l, RevCircuit.ccnotCount (f a) = c) :
    RevCircuit.ccnotCount (l.flatMap f) = l.length * c := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons, RevCircuit.ccnotCount_append, hc a (List.mem_cons_self ..),
      ih (fun b hb ↦ hc b (List.mem_cons_of_mem a hb)), List.length_cons, Nat.add_mul,
      Nat.one_mul, Nat.add_comm]

/-- Gate counts of `parallelSboxCircuit m box`: NOT count scales by `m`. -/
@[simp]
theorem notCount_parallelSboxCircuit (m : ℕ) (box : RevCircuit 4) :
    RevCircuit.notCount (parallelSboxCircuit m box) = m * RevCircuit.notCount box := by
  simpa [parallelSboxCircuit] using
    notCount_flatMap (List.finRange m) (fun k ↦ RevCircuit.embed (nibbleEmb m k) box)
      (RevCircuit.notCount box) (fun _ _ ↦ RevCircuit.notCount_embed _ _)

/-- Gate counts of `parallelSboxCircuit m box`: CNOT count scales by `m`. -/
@[simp]
theorem cnotCount_parallelSboxCircuit (m : ℕ) (box : RevCircuit 4) :
    RevCircuit.cnotCount (parallelSboxCircuit m box) = m * RevCircuit.cnotCount box := by
  simpa [parallelSboxCircuit] using
    cnotCount_flatMap (List.finRange m) (fun k ↦ RevCircuit.embed (nibbleEmb m k) box)
      (RevCircuit.cnotCount box) (fun _ _ ↦ RevCircuit.cnotCount_embed _ _)

/-- Gate counts of `parallelSboxCircuit m box`: CCNOT count scales by `m`. -/
@[simp]
theorem ccnotCount_parallelSboxCircuit (m : ℕ) (box : RevCircuit 4) :
    RevCircuit.ccnotCount (parallelSboxCircuit m box) = m * RevCircuit.ccnotCount box := by
  simpa [parallelSboxCircuit] using
    ccnotCount_flatMap (List.finRange m) (fun k ↦ RevCircuit.embed (nibbleEmb m k) box)
      (RevCircuit.ccnotCount box) (fun _ _ ↦ RevCircuit.ccnotCount_embed _ _)

/-- Parallel S-boxes on disjoint 4-qubit nibbles do not increase ASAP quantum depth. -/
theorem quantumDepth_parallelSboxCircuit_le (m : ℕ) (box : RevCircuit 4) :
    RevCircuit.quantumDepth (parallelSboxCircuit m box) ≤ RevCircuit.quantumDepth box := by
  refine RevCircuit.quantumDepth_flatMap_disjoint_le (List.finRange m) (nibbleEmb m) box ?_
  exact (List.nodup_finRange m).imp fun hne i j ↦ nibbleEmb_disjoint hne i j

/-- 16-qubit substitution layer circuit (`4` parallel PRESENT S-boxes). -/
def subLayerCircuit : RevCircuit 16 := parallelSboxCircuit 4 sBoxCircuit

/-- 16-qubit inverse substitution layer circuit (`4` parallel inverse PRESENT S-boxes). -/
def subLayerInvCircuit : RevCircuit 16 := parallelSboxCircuit 4 sBoxInvCircuit

/-! ### 80-qubit ancilla-free Key Schedule Step Circuit (`main.tex:263, 359, 371`) -/

/-- Embedding of the 40-qubit LSB half into the 80-qubit key register (`wires 0..39`). -/
def lsbEmb80 : Fin 40 ↪ Fin 80 where
  toFun i := ⟨i.val, by omega⟩
  inj' i j h := by
    apply Fin.ext
    have hv := congrArg Fin.val h
    exact hv

private theorem lsbEmb80_apply (i : Fin 40) : lsbEmb80 i = ⟨i.val, by omega⟩ := rfl

/-- Embedding of the 40-qubit MSB half into the 80-qubit key register (`wires 40..79`). -/
def msbEmb80 : Fin 40 ↪ Fin 80 where
  toFun i := ⟨40 + i.val, by omega⟩
  inj' i j h := by
    apply Fin.ext
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega

private theorem msbEmb80_apply (i : Fin 40) : msbEmb80 i = ⟨40 + i.val, by omega⟩ := rfl

/-- The 40-qubit MSB and LSB registers are disjoint inside `Fin 80`. -/
theorem msbEmb80_ne_lsbEmb80 (i j : Fin 40) : msbEmb80 i ≠ lsbEmb80 j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [msbEmb80_apply, lsbEmb80_apply] at hv
  omega

/-- 38-SWAP decomposition of the 2-bit left cyclic shift `ROTL₂` on `Fin 40` (two disjoint
20-cycles on even and odd positions). -/
def rotL2Swaps40 : List { p : Fin 40 × Fin 40 // p.1 ≠ p.2 } :=
  (List.finRange 19).map (fun j ↦
    ⟨(⟨0, by omega⟩, ⟨2 * (j.val + 1), by omega⟩), by
      intro h
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega⟩) ++
  (List.finRange 19).map (fun j ↦
    ⟨(⟨1, by omega⟩, ⟨2 * (j.val + 1) + 1, by omega⟩), by
      intro h
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega⟩)

/-- 39-SWAP decomposition of the 3-bit left cyclic shift `ROTL₃` on `Fin 40` (one 40-cycle). -/
def rotL3Swaps40 : List { p : Fin 40 × Fin 40 // p.1 ≠ p.2 } :=
  (List.finRange 39).map fun j ↦
    ⟨(⟨0, by omega⟩, ⟨(3 * (j.val + 1)) % 40, Nat.mod_lt _ (by omega)⟩), by
      intro h
      have hv := congrArg Fin.val h
      dsimp only at hv
      have hj := j.isLt
      omega⟩

private def swapSeqFun {n : ℕ} : List { p : Fin n × Fin n // p.1 ≠ p.2 } → Fin n → Fin n
  | [], i => i
  | p :: ps, i =>
    let j := swapSeqFun ps i
    if j = p.1.1 then p.1.2 else if j = p.1.2 then p.1.1 else j

private theorem swapSeqPerm_eq_swapSeqFun {n : ℕ}
    (ps : List { p : Fin n × Fin n // p.1 ≠ p.2 }) (i : Fin n) :
    RevCircuit.swapSeqPerm ps i = swapSeqFun ps i := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    change Equiv.swap p.1.1 p.1.2 (RevCircuit.swapSeqPerm rest i) = _
    rw [ih]
    simp only [swapSeqFun, Equiv.swap_apply_def]

/-- `rotL2Swaps40` implements `(rotLPerm40 2).symm` on `Fin 40`. -/
theorem swapSeqPerm_rotL2Swaps40 :
    RevCircuit.swapSeqPerm rotL2Swaps40 = (rotLPerm40 2).symm := by
  apply Equiv.ext
  intro i
  rw [swapSeqPerm_eq_swapSeqFun]
  fin_cases i <;> decide

/-- `rotL3Swaps40` implements `(rotLPerm40 3).symm` on `Fin 40`. -/
theorem swapSeqPerm_rotL3Swaps40 :
    RevCircuit.swapSeqPerm rotL3Swaps40 = (rotLPerm40 3).symm := by
  apply Equiv.ext
  intro i
  rw [swapSeqPerm_eq_swapSeqFun]
  fin_cases i <;> decide

/-- 80-qubit ancilla-free quantum circuit implementing one round `i > 5` of the SLIM key schedule
(`main.tex:263, 359, 371`):
1. `ROTL₂` on LSB (38 SWAPs, cost 0, depth 0),
2. `40` CNOTs from MSB into LSB (depth 1),
3. `10` parallel PRESENT S-boxes on LSB (`20` NOT, `50` CNOT, `40` CCNOT, depth 33),
4. `ROTL₃` on MSB (39 SWAPs, cost 0, depth 0),
5. `40` CNOTs from MSB into LSB (depth 1). -/
def keyScheduleStepCircuit : RevCircuit 80 :=
  RevCircuit.embed lsbEmb80 (RevCircuit.swapSeq rotL2Swaps40) ++
  RevCircuit.xorLayer msbEmb80 lsbEmb80 msbEmb80_ne_lsbEmb80 ++
  RevCircuit.embed lsbEmb80 (parallelSboxCircuit 10 sBoxCircuit) ++
  RevCircuit.embed msbEmb80 (RevCircuit.swapSeq rotL3Swaps40) ++
  RevCircuit.xorLayer msbEmb80 lsbEmb80 msbEmb80_ne_lsbEmb80

/-- 80-qubit ancilla-free true inverse of `keyScheduleStepCircuit` (obtained by reversing the
gate list, replacing `S` with `S⁻¹` and reversing step order). -/
def keyScheduleStepInvCircuit : RevCircuit 80 :=
  keyScheduleStepCircuit.reverse

private theorem splitKey80_ext {x y : BitString 80}
    (hL : x ∘ lsbEmb80 = y ∘ lsbEmb80) (hM : x ∘ msbEmb80 = y ∘ msbEmb80) : x = y := by
  funext i
  by_cases hi : i.val < 40
  · have h := congrFun hL ⟨i.val, hi⟩
    have heq : lsbEmb80 ⟨i.val, hi⟩ = i := Fin.ext (by simp [lsbEmb80_apply])
    simpa [Function.comp_apply, heq] using h
  · have h := congrFun hM ⟨i.val - 40, by omega⟩
    have heq : msbEmb80 ⟨i.val - 40, by omega⟩ = i := Fin.ext (by simp [msbEmb80_apply]; omega)
    simpa [Function.comp_apply, heq] using h

/-- `keyScheduleStepCircuit` computes `keyScheduleStep` identically on all `2⁸⁰` basis keys. -/
theorem evalBit_keyScheduleStepCircuit (k : BitString 80) :
    RevCircuit.evalBit keyScheduleStepCircuit k = keyScheduleStep k := by
  have hM3 : RevCircuit.evalBit (RevCircuit.embed lsbEmb80 (parallelSboxCircuit 10 sBoxCircuit))
      (RevCircuit.evalBit (RevCircuit.xorLayer msbEmb80 lsbEmb80 msbEmb80_ne_lsbEmb80)
        (RevCircuit.evalBit (RevCircuit.embed lsbEmb80 (RevCircuit.swapSeq rotL2Swaps40)) k))
      ∘ msbEmb80 = k ∘ msbEmb80 := by
    funext r
    simp only [Function.comp_apply]
    rw [RevCircuit.evalBit_embed_off lsbEmb80 _ _ (msbEmb80 r)
      (fun s ↦ (msbEmb80_ne_lsbEmb80 r s).symm),
      RevCircuit.evalBit_xorLayer_other _ _ _ _ (msbEmb80 r)
        (fun s ↦ (msbEmb80_ne_lsbEmb80 r s).symm)]
    exact RevCircuit.evalBit_embed_off lsbEmb80 _ _ (msbEmb80 r)
      (fun s ↦ (msbEmb80_ne_lsbEmb80 r s).symm)
  have hsplitK : splitKey80Equiv k = (k ∘ lsbEmb80, k ∘ msbEmb80) :=
    Prod.ext (by rw [splitKey80Equiv_fst]; rfl) (by rw [splitKey80Equiv_snd]; rfl)
  apply splitKey80_ext
  · funext i
    simp only [keyScheduleStepCircuit, RevCircuit.evalBit_append, Function.comp_apply]
    rw [RevCircuit.evalBit_xorLayer_dst]
    have h4L : RevCircuit.evalBit (RevCircuit.embed msbEmb80 (RevCircuit.swapSeq rotL3Swaps40))
        (RevCircuit.evalBit (RevCircuit.embed lsbEmb80 (parallelSboxCircuit 10 sBoxCircuit))
          (RevCircuit.evalBit (RevCircuit.xorLayer msbEmb80 lsbEmb80 msbEmb80_ne_lsbEmb80)
            (RevCircuit.evalBit (RevCircuit.embed lsbEmb80 (RevCircuit.swapSeq rotL2Swaps40)) k)))
        (lsbEmb80 i) =
      RevCircuit.evalBit (RevCircuit.embed lsbEmb80 (parallelSboxCircuit 10 sBoxCircuit))
        (RevCircuit.evalBit (RevCircuit.xorLayer msbEmb80 lsbEmb80 msbEmb80_ne_lsbEmb80)
          (RevCircuit.evalBit (RevCircuit.embed lsbEmb80 (RevCircuit.swapSeq rotL2Swaps40)) k))
        (lsbEmb80 i) :=
      RevCircuit.evalBit_embed_off msbEmb80 _ _ (lsbEmb80 i) (fun r ↦ msbEmb80_ne_lsbEmb80 r i)
    have h4M : RevCircuit.evalBit (RevCircuit.embed msbEmb80 (RevCircuit.swapSeq rotL3Swaps40))
        (RevCircuit.evalBit (RevCircuit.embed lsbEmb80 (parallelSboxCircuit 10 sBoxCircuit))
          (RevCircuit.evalBit (RevCircuit.xorLayer msbEmb80 lsbEmb80 msbEmb80_ne_lsbEmb80)
            (RevCircuit.evalBit (RevCircuit.embed lsbEmb80 (RevCircuit.swapSeq rotL2Swaps40)) k)))
        (msbEmb80 i) = rotL40 3 (k ∘ msbEmb80) i := by
      rw [RevCircuit.evalBit_embed_on, RevCircuit.evalBit_swapSeq, swapSeqPerm_rotL3Swaps40, hM3]
      exact (rotL40_apply 3 (k ∘ msbEmb80) i).symm
    rw [h4L, h4M, RevCircuit.evalBit_embed_on, evalBit_parallelSboxCircuit]
    have h2L : RevCircuit.evalBit (RevCircuit.xorLayer msbEmb80 lsbEmb80 msbEmb80_ne_lsbEmb80)
        (RevCircuit.evalBit (RevCircuit.embed lsbEmb80 (RevCircuit.swapSeq rotL2Swaps40)) k) ∘
        lsbEmb80 = rotL40 2 (k ∘ lsbEmb80) + (k ∘ msbEmb80) := by
      funext r
      simp only [Function.comp_apply, Pi.add_apply]
      rw [RevCircuit.evalBit_xorLayer_dst, RevCircuit.evalBit_embed_on, RevCircuit.evalBit_swapSeq,
        swapSeqPerm_rotL2Swaps40,
        RevCircuit.evalBit_embed_off lsbEmb80 _ _ (msbEmb80 r)
          (fun s ↦ (msbEmb80_ne_lsbEmb80 r s).symm),
        rotL40_apply]
      rfl
    rw [h2L]
    have hsplit : (splitKey80Equiv (keyScheduleStep k)).1 i = keyScheduleStep k (lsbEmb80 i) := by
      rw [splitKey80Equiv_fst]
      rfl
    rw [← hsplit, splitKey80Equiv_keyScheduleStep, hsplitK, keySchedulePairEquiv_apply,
      keySubLayerEquiv_eq]
    rfl
  · funext i
    simp only [keyScheduleStepCircuit, RevCircuit.evalBit_append, Function.comp_apply]
    rw [RevCircuit.evalBit_xorLayer_other _ _ _ _ (msbEmb80 i)
      (fun s ↦ (msbEmb80_ne_lsbEmb80 i s).symm),
      RevCircuit.evalBit_embed_on, RevCircuit.evalBit_swapSeq, swapSeqPerm_rotL3Swaps40, hM3]
    have hsplit : (splitKey80Equiv (keyScheduleStep k)).2 i = keyScheduleStep k (msbEmb80 i) := by
      rw [splitKey80Equiv_snd]
      rfl
    rw [← hsplit, splitKey80Equiv_keyScheduleStep, hsplitK, keySchedulePairEquiv_apply]
    dsimp only
    rw [rotL40_apply]
    rfl

/-- `keyScheduleStepInvCircuit` computes `keyScheduleStep.symm` on all `2⁸⁰` basis keys. -/
theorem evalBit_keyScheduleStepInvCircuit (k : BitString 80) :
    RevCircuit.evalBit keyScheduleStepInvCircuit k = keyScheduleStep.symm k := by
  have h := RevCircuit.evalBit_reverse_evalBit keyScheduleStepCircuit (keyScheduleStep.symm k)
  rw [evalBit_keyScheduleStepCircuit, Equiv.apply_symm_apply] at h
  exact h

/-- `keyScheduleStepCircuit` uses `20` NOT gates (`main.tex:359`). -/
@[simp]
theorem notCount_keyScheduleStepCircuit : RevCircuit.notCount keyScheduleStepCircuit = 20 := by
  simp [keyScheduleStepCircuit]

/-- `keyScheduleStepCircuit` uses `130` CNOT gates (`main.tex:359`). -/
@[simp]
theorem cnotCount_keyScheduleStepCircuit : RevCircuit.cnotCount keyScheduleStepCircuit = 130 := by
  simp [keyScheduleStepCircuit]

/-- `keyScheduleStepCircuit` uses `40` CCNOT gates (`main.tex:359`). -/
@[simp]
theorem ccnotCount_keyScheduleStepCircuit :
    RevCircuit.ccnotCount keyScheduleStepCircuit = 40 := by
  simp [keyScheduleStepCircuit]

/-- `keyScheduleStepCircuit` has `190` total NCT gates (`27 × 190 = 5130`; `main.tex:359`). -/
@[simp]
theorem nctGateCount_keyScheduleStepCircuit :
    RevCircuit.nctGateCount keyScheduleStepCircuit = 190 := by
  rw [RevCircuit.nctGateCount_eq_sum]
  simp

/-- `keyScheduleStepCircuit` has quantum cost `350` (`27 × 350 = 9450`; `main.tex:359`). -/
@[simp]
theorem quantumCost_keyScheduleStepCircuit :
    RevCircuit.quantumCost keyScheduleStepCircuit = 350 := by
  rw [RevCircuit.quantumCost_eq_weighted_sum]
  simp

/-- `keyScheduleStepCircuit` has ASAP quantum depth at most `35` (`main.tex:371`). -/
theorem quantumDepth_keyScheduleStepCircuit_le :
    RevCircuit.quantumDepth keyScheduleStepCircuit ≤ 35 := by
  have h1 := RevCircuit.quantumDepth_append_le
    (RevCircuit.embed lsbEmb80 (RevCircuit.swapSeq rotL2Swaps40) ++
      RevCircuit.xorLayer msbEmb80 lsbEmb80 msbEmb80_ne_lsbEmb80 ++
      RevCircuit.embed lsbEmb80 (parallelSboxCircuit 10 sBoxCircuit) ++
      RevCircuit.embed msbEmb80 (RevCircuit.swapSeq rotL3Swaps40))
    (RevCircuit.xorLayer msbEmb80 lsbEmb80 msbEmb80_ne_lsbEmb80)
  have h2 := RevCircuit.quantumDepth_append_le
    (RevCircuit.embed lsbEmb80 (RevCircuit.swapSeq rotL2Swaps40) ++
      RevCircuit.xorLayer msbEmb80 lsbEmb80 msbEmb80_ne_lsbEmb80 ++
      RevCircuit.embed lsbEmb80 (parallelSboxCircuit 10 sBoxCircuit))
    (RevCircuit.embed msbEmb80 (RevCircuit.swapSeq rotL3Swaps40))
  have h3 := RevCircuit.quantumDepth_append_le
    (RevCircuit.embed lsbEmb80 (RevCircuit.swapSeq rotL2Swaps40) ++
      RevCircuit.xorLayer msbEmb80 lsbEmb80 msbEmb80_ne_lsbEmb80)
    (RevCircuit.embed lsbEmb80 (parallelSboxCircuit 10 sBoxCircuit))
  have h4 := RevCircuit.quantumDepth_append_le
    (RevCircuit.embed lsbEmb80 (RevCircuit.swapSeq rotL2Swaps40))
    (RevCircuit.xorLayer msbEmb80 lsbEmb80 msbEmb80_ne_lsbEmb80)
  have hx := RevCircuit.quantumDepth_xorLayer_le_one msbEmb80 lsbEmb80 msbEmb80_ne_lsbEmb80
  have hs := quantumDepth_parallelSboxCircuit_le 10 sBoxCircuit
  rw [quantumDepth_sBoxCircuit] at hs
  rw [RevCircuit.quantumDepth_embed, RevCircuit.quantumDepth_swapSeq] at h2 h4
  rw [RevCircuit.quantumDepth_embed] at h3
  change RevCircuit.quantumDepth
    (RevCircuit.embed lsbEmb80 (RevCircuit.swapSeq rotL2Swaps40) ++
      RevCircuit.xorLayer msbEmb80 lsbEmb80 msbEmb80_ne_lsbEmb80 ++
      RevCircuit.embed lsbEmb80 (parallelSboxCircuit 10 sBoxCircuit) ++
      RevCircuit.embed msbEmb80 (RevCircuit.swapSeq rotL3Swaps40) ++
      RevCircuit.xorLayer msbEmb80 lsbEmb80 msbEmb80_ne_lsbEmb80) ≤ 35
  omega

/-! ### 112-qubit wire layout (`32` data + `80` key, `0` ancillas; `main.tex:155, 246-259`) -/

/-- Embedding of the 16-qubit upper half `U` into `Fin 112` (`wires 0..15`). -/
def uEmb : Fin 16 ↪ Fin 112 where
  toFun i := ⟨i.val, by omega⟩
  inj' i j h := by
    apply Fin.ext
    have hv := congrArg Fin.val h
    exact hv

private theorem uEmb_apply (i : Fin 16) : uEmb i = ⟨i.val, by omega⟩ := rfl

/-- Embedding of the 16-qubit lower half `D` into `Fin 112` (`wires 16..31`). -/
def dEmb : Fin 16 ↪ Fin 112 where
  toFun i := ⟨16 + i.val, by omega⟩
  inj' i j h := by
    apply Fin.ext
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega

private theorem dEmb_apply (i : Fin 16) : dEmb i = ⟨16 + i.val, by omega⟩ := rfl

/-- Embedding of the 80-qubit key register `K` into `Fin 112` (`wires 32..111`). -/
def keyEmb : Fin 80 ↪ Fin 112 where
  toFun i := ⟨32 + i.val, by omega⟩
  inj' i j h := by
    apply Fin.ext
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega

private theorem keyEmb_apply (i : Fin 80) : keyEmb i = ⟨32 + i.val, by omega⟩ := rfl

/-- Embedding of the `r`-th initial 16-qubit round subkey (`r : Fin 5`, rounds `1..5`) inside the
80-qubit key register of `Fin 112`. -/
def initialSubkeyEmb (r : Fin 5) : Fin 16 ↪ Fin 112 where
  toFun j := ⟨32 + 16 * r.val + j.val, by omega⟩
  inj' j₁ j₂ h := by
    apply Fin.ext
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega

private theorem initialSubkeyEmb_apply (r : Fin 5) (j : Fin 16) :
    initialSubkeyEmb r j = ⟨32 + 16 * r.val + j.val, by omega⟩ := rfl

/-- Embedding of the first 16 LSB qubits of the 80-qubit key register (`wires 32..47`), used as the
round subkey for rounds `6..32` (`main.tex:263`). -/
def lowSubkeyEmb : Fin 16 ↪ Fin 112 where
  toFun j := ⟨32 + j.val, by omega⟩
  inj' j₁ j₂ h := by
    apply Fin.ext
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega

private theorem lowSubkeyEmb_apply (j : Fin 16) : lowSubkeyEmb j = ⟨32 + j.val, by omega⟩ := rfl

/-- `uEmb` and `dEmb` are disjoint. -/
theorem uEmb_ne_dEmb (i j : Fin 16) : uEmb i ≠ dEmb j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [uEmb_apply, dEmb_apply] at hv
  omega

/-- `dEmb` and `uEmb` are disjoint. -/
theorem dEmb_ne_uEmb (i j : Fin 16) : dEmb i ≠ uEmb j :=
  (uEmb_ne_dEmb j i).symm

/-- `keyEmb` is disjoint from `uEmb`. -/
theorem keyEmb_ne_uEmb (i : Fin 80) (j : Fin 16) : keyEmb i ≠ uEmb j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [keyEmb_apply, uEmb_apply] at hv
  omega

/-- `keyEmb` is disjoint from `dEmb`. -/
theorem keyEmb_ne_dEmb (i : Fin 80) (j : Fin 16) : keyEmb i ≠ dEmb j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [keyEmb_apply, dEmb_apply] at hv
  omega

/-- Every `initialSubkeyEmb r` is disjoint from `dEmb`. -/
theorem initialSubkeyEmb_ne_dEmb (r : Fin 5) (i j : Fin 16) : initialSubkeyEmb r i ≠ dEmb j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [initialSubkeyEmb_apply, dEmb_apply] at hv
  omega

/-- `lowSubkeyEmb` is disjoint from `dEmb`. -/
theorem lowSubkeyEmb_ne_dEmb (i j : Fin 16) : lowSubkeyEmb i ≠ dEmb j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [lowSubkeyEmb_apply, dEmb_apply] at hv
  omega

/-- Pack `(U, D, K) : BitString 16 × BitString 16 × BitString 80` into the 112-qubit register
`BitString 112`. -/
def packSlimState (u d : BitString 16) (k : BitString 80) : BitString 112 :=
  fun i ↦
    if h1 : i.val < 16 then u ⟨i.val, h1⟩
    else if h2 : i.val < 32 then d ⟨i.val - 16, by omega⟩
    else k ⟨i.val - 32, by omega⟩

/-- Reading `uEmb` from `packSlimState u d k` recovers `u`. -/
@[simp]
theorem packSlimState_uEmb (u d : BitString 16) (k : BitString 80) (i : Fin 16) :
    packSlimState u d k (uEmb i) = u i := by
  simp [packSlimState, uEmb_apply, i.isLt]

/-- Reading `dEmb` from `packSlimState u d k` recovers `d`. -/
@[simp]
theorem packSlimState_dEmb (u d : BitString 16) (k : BitString 80) (i : Fin 16) :
    packSlimState u d k (dEmb i) = d i := by
  have h1 : ¬ 16 + i.val < 16 := by omega
  have h2 : 16 + i.val < 32 := by omega
  simp [packSlimState, dEmb_apply, h1, h2]

/-- Reading `keyEmb` from `packSlimState u d k` recovers `k`. -/
@[simp]
theorem packSlimState_keyEmb (u d : BitString 16) (k : BitString 80) (i : Fin 80) :
    packSlimState u d k (keyEmb i) = k i := by
  have h1 : ¬ 32 + i.val < 16 := by omega
  have h2 : ¬ 32 + i.val < 32 := by omega
  simp [packSlimState, keyEmb_apply, h1, h2]

/-- Reading `initialSubkeyEmb r` from `packSlimState u d k` recovers `initialSubkey k r`. -/
@[simp]
theorem packSlimState_initialSubkeyEmb (u d : BitString 16) (k : BitString 80) (r : Fin 5)
    (j : Fin 16) : packSlimState u d k (initialSubkeyEmb r j) = initialSubkey k r j := by
  have h1 : ¬ 32 + 16 * r.val + j.val < 16 := by omega
  have h2 : ¬ 32 + 16 * r.val + j.val < 32 := by omega
  have hsub : 32 + 16 * r.val + j.val - 32 = 16 * r.val + j.val := by omega
  rw [initialSubkey_apply]
  simp only [packSlimState, initialSubkeyEmb_apply, h1, h2, ↓reduceDIte]
  congr 1
  exact Fin.ext hsub

/-- Reading `lowSubkeyEmb` from `packSlimState u d k` recovers `extractLowSubkey k`. -/
@[simp]
theorem packSlimState_lowSubkeyEmb (u d : BitString 16) (k : BitString 80) (j : Fin 16) :
    packSlimState u d k (lowSubkeyEmb j) = extractLowSubkey k j := by
  have h1 : ¬ 32 + j.val < 16 := by omega
  have h2 : ¬ 32 + j.val < 32 := by omega
  rw [extractLowSubkey_apply]
  simp [packSlimState, lowSubkeyEmb_apply, h1, h2]

/-- Extensionality for `BitString 112` along the `(U, D, K)` register decomposition. -/
theorem slimState_ext {x y : BitString 112}
    (hu : ∀ i, x (uEmb i) = y (uEmb i))
    (hd : ∀ i, x (dEmb i) = y (dEmb i))
    (hk : ∀ i, x (keyEmb i) = y (keyEmb i)) : x = y := by
  funext i
  by_cases h1 : i.val < 16
  · have h := hu ⟨i.val, h1⟩
    have heq : uEmb ⟨i.val, h1⟩ = i := Fin.ext (by simp [uEmb_apply])
    simpa [heq] using h
  · by_cases h2 : i.val < 32
    · have h := hd ⟨i.val - 16, by omega⟩
      have heq : dEmb ⟨i.val - 16, by omega⟩ = i := Fin.ext (by simp [dEmb_apply]; omega)
      simpa [heq] using h
    · have h := hk ⟨i.val - 32, by omega⟩
      have heq : keyEmb ⟨i.val - 32, by omega⟩ = i := Fin.ext (by simp [keyEmb_apply]; omega)
      simpa [heq] using h

/-! ### Ancilla-free KSP, KSP⁻¹, and Feistel round on 112 qubits (`main.tex:250, 328-339`) -/

/-- Forward `KSP` + Feistel-CNOT circuit on 112 qubits (`main.tex:328-339, 347`):
1. Key addition (`16` CNOTs from `subkeyWires` into `D`),
2. `4` parallel PRESENT S-boxes on `D`,
3. P-box on `D` (`14` SWAPs),
4. Feistel XOR (`16` CNOTs from `D` into `U`).
Gate counts: `8` NOT, `52` CNOT, `16` CCNOT, total `76`, cost `140`, depth `≤ 35`
(exact match to `KSP_{i≤5}` in Table 2, `main.tex:360`). -/
def kspForwardWithFeistel (subkeyWires : Fin 16 ↪ Fin 112)
    (hdisj : ∀ i j, subkeyWires i ≠ dEmb j) : RevCircuit 112 :=
  RevCircuit.xorLayer subkeyWires dEmb hdisj ++
  RevCircuit.embed dEmb subLayerCircuit ++
  RevCircuit.embed dEmb pBoxCircuit ++
  RevCircuit.xorLayer dEmb uEmb dEmb_ne_uEmb

/-- Inverse `KSP⁻¹` uncomputation circuit on 112 qubits (`main.tex:250, 339`):
1. `P⁻¹`-box on `D` (`14` SWAPs),
2. `4` parallel inverse PRESENT S-boxes on `D`,
3. Involutive key-addition uncomputation (`16` CNOTs from `subkeyWires` into `D`).
Gate counts: `8` NOT, `36` CNOT, `16` CCNOT, total `60`, cost `124`, depth `≤ 34`. -/
def kspInverse (subkeyWires : Fin 16 ↪ Fin 112)
    (hdisj : ∀ i j, subkeyWires i ≠ dEmb j) : RevCircuit 112 :=
  RevCircuit.embed dEmb pBoxInvCircuit ++
  RevCircuit.embed dEmb subLayerInvCircuit ++
  RevCircuit.xorLayer subkeyWires dEmb hdisj

/-- One complete ancilla-free SLIM Feistel round on 112 qubits: `KSP + Feistel CNOT`, followed by
`KSP⁻¹` to uncompute `D`, followed by a zero-cost 16-SWAP exchange of `U` and `D`. -/
def kspFeistelRoundCircuit (subkeyWires : Fin 16 ↪ Fin 112)
    (hdisj : ∀ i j, subkeyWires i ≠ dEmb j) : RevCircuit 112 :=
  kspForwardWithFeistel subkeyWires hdisj ++
  kspInverse subkeyWires hdisj ++
  RevCircuit.swapLayer uEmb dEmb uEmb_ne_dEmb

/-- Exact basis-state verification of one ancilla-free SLIM Feistel round on 112 qubits:
`|U, D, K⟩ ↦ |D, U ⊕ KSP(subkey, D), K⟩` with zero ancillas (`main.tex:195, 250`). -/
theorem evalBit_kspFeistelRoundCircuit (subkeyWires : Fin 16 ↪ Fin 112)
    (hdisj : ∀ i j, subkeyWires i ≠ dEmb j)
    (hsub_u : ∀ i j, subkeyWires i ≠ uEmb j)
    (u d : BitString 16) (k : BitString 80) :
    let subkey : BitString 16 := fun j ↦ packSlimState u d k (subkeyWires j)
    RevCircuit.evalBit (kspFeistelRoundCircuit subkeyWires hdisj) (packSlimState u d k) =
      packSlimState d (u + kspEquiv subkey d) k := by
  intro subkey
  set s0 : BitString 112 := packSlimState u d k
  -- Trace intermediate states through the 7 layers + final U/D swap
  set s1 := RevCircuit.evalBit (RevCircuit.xorLayer subkeyWires dEmb hdisj) s0
  set s2 := RevCircuit.evalBit (RevCircuit.embed dEmb subLayerCircuit) s1
  set s3 := RevCircuit.evalBit (RevCircuit.embed dEmb pBoxCircuit) s2
  set s4 := RevCircuit.evalBit (RevCircuit.xorLayer dEmb uEmb dEmb_ne_uEmb) s3
  set s5 := RevCircuit.evalBit (RevCircuit.embed dEmb pBoxInvCircuit) s4
  set s6 := RevCircuit.evalBit (RevCircuit.embed dEmb subLayerInvCircuit) s5
  set s7 := RevCircuit.evalBit (RevCircuit.xorLayer subkeyWires dEmb hdisj) s6
  -- Step 1: s1
  have hs1_d : s1 ∘ dEmb = d + subkey := by
    funext i
    simp only [s1, Function.comp_apply, RevCircuit.evalBit_xorLayer_dst, s0, packSlimState_dEmb,
      subkey, Pi.add_apply]
    rfl
  have hs1_u : ∀ i, s1 (uEmb i) = u i := fun i ↦ by
    dsimp only [s1]
    rw [RevCircuit.evalBit_xorLayer_other _ _ _ _ (uEmb i) (fun j ↦ dEmb_ne_uEmb j i)]
    exact packSlimState_uEmb u d k i
  have hs1_k : ∀ i, s1 (keyEmb i) = k i := fun i ↦ by
    dsimp only [s1]
    rw [RevCircuit.evalBit_xorLayer_other _ _ _ _ (keyEmb i) (fun j ↦ (keyEmb_ne_dEmb i j).symm)]
    exact packSlimState_keyEmb u d k i
  -- Step 2: s2
  have hs2_d : s2 ∘ dEmb = subLayerEquiv (d + subkey) := by
    funext i
    simp only [s2, Function.comp_apply, RevCircuit.evalBit_embed_on, subLayerCircuit,
      evalBit_parallelSboxCircuit, hs1_d]
    rw [subLayerEquiv_eq]
  have hs2_u : ∀ i, s2 (uEmb i) = u i := fun i ↦ by
    dsimp only [s2]
    rw [RevCircuit.evalBit_embed_off dEmb _ _ (uEmb i) (fun j ↦ dEmb_ne_uEmb j i)]
    exact hs1_u i
  have hs2_k : ∀ i, s2 (keyEmb i) = k i := fun i ↦ by
    dsimp only [s2]
    rw [RevCircuit.evalBit_embed_off dEmb _ _ (keyEmb i) (fun j ↦ (keyEmb_ne_dEmb i j).symm)]
    exact hs1_k i
  -- Step 3: s3
  have hs3_d : s3 ∘ dEmb = kspEquiv subkey d := by
    funext i
    simp only [s3, Function.comp_apply, RevCircuit.evalBit_embed_on, evalBit_pBoxCircuit, hs2_d,
      kspEquiv_apply]
  have hs3_u : ∀ i, s3 (uEmb i) = u i := fun i ↦ by
    dsimp only [s3]
    rw [RevCircuit.evalBit_embed_off dEmb _ _ (uEmb i) (fun j ↦ dEmb_ne_uEmb j i)]
    exact hs2_u i
  have hs3_k : ∀ i, s3 (keyEmb i) = k i := fun i ↦ by
    dsimp only [s3]
    rw [RevCircuit.evalBit_embed_off dEmb _ _ (keyEmb i) (fun j ↦ (keyEmb_ne_dEmb i j).symm)]
    exact hs2_k i
  -- Step 4: s4 (Feistel XOR into U)
  have hs4_u : ∀ i, s4 (uEmb i) = (u + kspEquiv subkey d) i := fun i ↦ by
    dsimp only [s4]
    rw [RevCircuit.evalBit_xorLayer_dst, hs3_u i]
    have hd3 : s3 (dEmb i) = kspEquiv subkey d i := congrFun hs3_d i
    rw [hd3]
    rfl
  have hs4_d : s4 ∘ dEmb = kspEquiv subkey d := by
    funext i
    simp only [s4, Function.comp_apply]
    rw [RevCircuit.evalBit_xorLayer_other _ _ _ _ (dEmb i) (fun j ↦ uEmb_ne_dEmb j i)]
    exact congrFun hs3_d i
  have hs4_k : ∀ i, s4 (keyEmb i) = k i := fun i ↦ by
    dsimp only [s4]
    rw [RevCircuit.evalBit_xorLayer_other _ _ _ _ (keyEmb i) (fun j ↦ (keyEmb_ne_uEmb i j).symm)]
    exact hs3_k i
  have hs4_sub : ∀ i, s4 (subkeyWires i) = subkey i := fun i ↦ by
    dsimp only [s4, s3, s2, s1]
    rw [RevCircuit.evalBit_xorLayer_other _ _ _ _ (subkeyWires i) (fun j ↦ (hsub_u i j).symm),
      RevCircuit.evalBit_embed_off dEmb _ _ (subkeyWires i) (fun j ↦ (hdisj i j).symm),
      RevCircuit.evalBit_embed_off dEmb _ _ (subkeyWires i) (fun j ↦ (hdisj i j).symm)]
    exact RevCircuit.evalBit_xorLayer_other _ _ _ _ (subkeyWires i) (fun j ↦ (hdisj i j).symm)
  -- Step 5: s5 (P⁻¹ on D)
  have hs5_d : s5 ∘ dEmb = subLayerEquiv (d + subkey) := by
    funext i
    simp only [s5, Function.comp_apply, RevCircuit.evalBit_embed_on, evalBit_pBoxInvCircuit, hs4_d,
      kspEquiv_apply, Equiv.symm_apply_apply]
  have hs5_u : ∀ i, s5 (uEmb i) = (u + kspEquiv subkey d) i := fun i ↦ by
    dsimp only [s5]
    rw [RevCircuit.evalBit_embed_off dEmb _ _ (uEmb i) (fun j ↦ dEmb_ne_uEmb j i)]
    exact hs4_u i
  have hs5_k : ∀ i, s5 (keyEmb i) = k i := fun i ↦ by
    dsimp only [s5]
    rw [RevCircuit.evalBit_embed_off dEmb _ _ (keyEmb i) (fun j ↦ (keyEmb_ne_dEmb i j).symm)]
    exact hs4_k i
  have hs5_sub : ∀ i, s5 (subkeyWires i) = subkey i := fun i ↦ by
    dsimp only [s5]
    rw [RevCircuit.evalBit_embed_off dEmb _ _ (subkeyWires i) (fun j ↦ (hdisj i j).symm)]
    exact hs4_sub i
  -- Step 6: s6 (S⁻¹ on D)
  have hs6_d : s6 ∘ dEmb = d + subkey := by
    funext i
    simp only [s6, Function.comp_apply, RevCircuit.evalBit_embed_on, subLayerInvCircuit,
      evalBit_parallelSboxInvCircuit, hs5_d]
    rw [subLayerEquiv_eq]
    exact congrFun ((parallelSboxEquiv 4).symm_apply_apply (d + subkey)) i
  have hs6_u : ∀ i, s6 (uEmb i) = (u + kspEquiv subkey d) i := fun i ↦ by
    dsimp only [s6]
    rw [RevCircuit.evalBit_embed_off dEmb _ _ (uEmb i) (fun j ↦ dEmb_ne_uEmb j i)]
    exact hs5_u i
  have hs6_k : ∀ i, s6 (keyEmb i) = k i := fun i ↦ by
    dsimp only [s6]
    rw [RevCircuit.evalBit_embed_off dEmb _ _ (keyEmb i) (fun j ↦ (keyEmb_ne_dEmb i j).symm)]
    exact hs5_k i
  have hs6_sub : ∀ i, s6 (subkeyWires i) = subkey i := fun i ↦ by
    dsimp only [s6]
    rw [RevCircuit.evalBit_embed_off dEmb _ _ (subkeyWires i) (fun j ↦ (hdisj i j).symm)]
    exact hs5_sub i
  -- Step 7: s7 (uncompute key addition on D -> recovers D!)
  have hs7_d : ∀ i, s7 (dEmb i) = d i := fun i ↦ by
    dsimp only [s7]
    rw [RevCircuit.evalBit_xorLayer_dst, hs6_sub i]
    have hd6 := congrFun hs6_d i
    simp only [Function.comp_apply, Pi.add_apply] at hd6
    rw [hd6]
    exact congrFun (BitString.add_cancel_right d subkey) i
  have hs7_u : ∀ i, s7 (uEmb i) = (u + kspEquiv subkey d) i := fun i ↦ by
    dsimp only [s7]
    rw [RevCircuit.evalBit_xorLayer_other _ _ _ _ (uEmb i) (fun j ↦ dEmb_ne_uEmb j i)]
    exact hs6_u i
  have hs7_k : ∀ i, s7 (keyEmb i) = k i := fun i ↦ by
    dsimp only [s7]
    rw [RevCircuit.evalBit_xorLayer_other _ _ _ _ (keyEmb i) (fun j ↦ (keyEmb_ne_dEmb i j).symm)]
    exact hs6_k i
  -- Step 8: Feistel half-swap U <-> D
  apply slimState_ext
  · intro i
    simp only [kspFeistelRoundCircuit, kspForwardWithFeistel, kspInverse,
      RevCircuit.evalBit_append]
    rw [RevCircuit.evalBit_swapLayer_left, packSlimState_uEmb]
    exact hs7_d i
  · intro i
    simp only [kspFeistelRoundCircuit, kspForwardWithFeistel, kspInverse,
      RevCircuit.evalBit_append]
    rw [RevCircuit.evalBit_swapLayer_right, packSlimState_dEmb]
    exact hs7_u i
  · intro i
    simp only [kspFeistelRoundCircuit, kspForwardWithFeistel, kspInverse,
      RevCircuit.evalBit_append]
    rw [RevCircuit.evalBit_swapLayer_other _ _ _ _ (keyEmb i)
      (fun j ↦ (keyEmb_ne_uEmb i j).symm) (fun j ↦ (keyEmb_ne_dEmb i j).symm),
      packSlimState_keyEmb]
    exact hs7_k i

/-! ### Exact resource counts for `kspForwardWithFeistel` and `kspInverse` -/

/-- `kspForwardWithFeistel` uses `8` NOT gates (`main.tex:360`). -/
@[simp]
theorem notCount_kspForwardWithFeistel (subkeyWires : Fin 16 ↪ Fin 112)
    (hdisj : ∀ i j, subkeyWires i ≠ dEmb j) :
    RevCircuit.notCount (kspForwardWithFeistel subkeyWires hdisj) = 8 := by
  simp [kspForwardWithFeistel, subLayerCircuit, pBoxCircuit]

/-- `kspForwardWithFeistel` uses `52` CNOT gates (`16 + 20 + 16`; `main.tex:360`). -/
@[simp]
theorem cnotCount_kspForwardWithFeistel (subkeyWires : Fin 16 ↪ Fin 112)
    (hdisj : ∀ i j, subkeyWires i ≠ dEmb j) :
    RevCircuit.cnotCount (kspForwardWithFeistel subkeyWires hdisj) = 52 := by
  simp [kspForwardWithFeistel, subLayerCircuit, pBoxCircuit]

/-- `kspForwardWithFeistel` uses `16` CCNOT gates (`main.tex:360`). -/
@[simp]
theorem ccnotCount_kspForwardWithFeistel (subkeyWires : Fin 16 ↪ Fin 112)
    (hdisj : ∀ i j, subkeyWires i ≠ dEmb j) :
    RevCircuit.ccnotCount (kspForwardWithFeistel subkeyWires hdisj) = 16 := by
  simp [kspForwardWithFeistel, subLayerCircuit, pBoxCircuit]

/-- `kspForwardWithFeistel` has `76` NCT gates (`5 × 76 = 380`) and cost `140` (`5 × 140 = 700`;
`main.tex:360`). -/
@[simp]
theorem quantumCost_kspForwardWithFeistel (subkeyWires : Fin 16 ↪ Fin 112)
    (hdisj : ∀ i j, subkeyWires i ≠ dEmb j) :
    RevCircuit.quantumCost (kspForwardWithFeistel subkeyWires hdisj) = 140 := by
  rw [RevCircuit.quantumCost_eq_weighted_sum]
  simp

/-- `kspForwardWithFeistel` has ASAP quantum depth at most `35` (`1 + 33 + 1`). -/
theorem quantumDepth_kspForwardWithFeistel_le (subkeyWires : Fin 16 ↪ Fin 112)
    (hdisj : ∀ i j, subkeyWires i ≠ dEmb j) :
    RevCircuit.quantumDepth (kspForwardWithFeistel subkeyWires hdisj) ≤ 35 := by
  have h1 := RevCircuit.quantumDepth_append_le
    (RevCircuit.xorLayer subkeyWires dEmb hdisj ++ RevCircuit.embed dEmb subLayerCircuit ++
      RevCircuit.embed dEmb pBoxCircuit)
    (RevCircuit.xorLayer dEmb uEmb dEmb_ne_uEmb)
  have h2 := RevCircuit.quantumDepth_append_le
    (RevCircuit.xorLayer subkeyWires dEmb hdisj ++ RevCircuit.embed dEmb subLayerCircuit)
    (RevCircuit.embed dEmb pBoxCircuit)
  have h3 := RevCircuit.quantumDepth_append_le
    (RevCircuit.xorLayer subkeyWires dEmb hdisj)
    (RevCircuit.embed dEmb subLayerCircuit)
  have hx1 := RevCircuit.quantumDepth_xorLayer_le_one subkeyWires dEmb hdisj
  have hx2 := RevCircuit.quantumDepth_xorLayer_le_one dEmb uEmb dEmb_ne_uEmb
  have hs : RevCircuit.quantumDepth subLayerCircuit ≤ 33 := by
    simpa [subLayerCircuit, quantumDepth_sBoxCircuit] using
      quantumDepth_parallelSboxCircuit_le 4 sBoxCircuit
  rw [RevCircuit.quantumDepth_embed, quantumDepth_pBoxCircuit] at h2
  rw [RevCircuit.quantumDepth_embed] at h3
  change RevCircuit.quantumDepth
    (RevCircuit.xorLayer subkeyWires dEmb hdisj ++ RevCircuit.embed dEmb subLayerCircuit ++
      RevCircuit.embed dEmb pBoxCircuit ++ RevCircuit.xorLayer dEmb uEmb dEmb_ne_uEmb) ≤ 35
  omega

/-- `kspInverse` uses `8` NOT gates. -/
@[simp]
theorem notCount_kspInverse (subkeyWires : Fin 16 ↪ Fin 112)
    (hdisj : ∀ i j, subkeyWires i ≠ dEmb j) :
    RevCircuit.notCount (kspInverse subkeyWires hdisj) = 8 := by
  simp [kspInverse, subLayerInvCircuit, pBoxInvCircuit]

/-- `kspInverse` uses `36` CNOT gates (`20 + 16`). -/
@[simp]
theorem cnotCount_kspInverse (subkeyWires : Fin 16 ↪ Fin 112)
    (hdisj : ∀ i j, subkeyWires i ≠ dEmb j) :
    RevCircuit.cnotCount (kspInverse subkeyWires hdisj) = 36 := by
  simp [kspInverse, subLayerInvCircuit, pBoxInvCircuit]

/-- `kspInverse` uses `16` CCNOT gates. -/
@[simp]
theorem ccnotCount_kspInverse (subkeyWires : Fin 16 ↪ Fin 112)
    (hdisj : ∀ i j, subkeyWires i ≠ dEmb j) :
    RevCircuit.ccnotCount (kspInverse subkeyWires hdisj) = 16 := by
  simp [kspInverse, subLayerInvCircuit, pBoxInvCircuit]

/-- `kspInverse` has quantum cost `124`. -/
@[simp]
theorem quantumCost_kspInverse (subkeyWires : Fin 16 ↪ Fin 112)
    (hdisj : ∀ i j, subkeyWires i ≠ dEmb j) :
    RevCircuit.quantumCost (kspInverse subkeyWires hdisj) = 124 := by
  rw [RevCircuit.quantumCost_eq_weighted_sum]
  simp

/-- `kspInverse` has ASAP quantum depth at most `34` (`33 + 1`). -/
theorem quantumDepth_kspInverse_le (subkeyWires : Fin 16 ↪ Fin 112)
    (hdisj : ∀ i j, subkeyWires i ≠ dEmb j) :
    RevCircuit.quantumDepth (kspInverse subkeyWires hdisj) ≤ 34 := by
  have h1 := RevCircuit.quantumDepth_append_le
    (RevCircuit.embed dEmb pBoxInvCircuit ++ RevCircuit.embed dEmb subLayerInvCircuit)
    (RevCircuit.xorLayer subkeyWires dEmb hdisj)
  have h2 := RevCircuit.quantumDepth_append_le
    (RevCircuit.embed dEmb pBoxInvCircuit)
    (RevCircuit.embed dEmb subLayerInvCircuit)
  have hx := RevCircuit.quantumDepth_xorLayer_le_one subkeyWires dEmb hdisj
  have hs : RevCircuit.quantumDepth subLayerInvCircuit ≤ 33 := by
    simpa [subLayerInvCircuit, quantumDepth_sBoxInvCircuit] using
      quantumDepth_parallelSboxCircuit_le 4 sBoxInvCircuit
  rw [RevCircuit.quantumDepth_embed, quantumDepth_pBoxInvCircuit,
    RevCircuit.quantumDepth_embed] at h2
  change RevCircuit.quantumDepth
    (RevCircuit.embed dEmb pBoxInvCircuit ++ RevCircuit.embed dEmb subLayerInvCircuit ++
      RevCircuit.xorLayer subkeyWires dEmb hdisj) ≤ 34
  omega

/-- `kspFeistelRoundCircuit` has ASAP quantum depth at most `69` (`35 + 34`). -/
theorem quantumDepth_kspFeistelRoundCircuit_le (subkeyWires : Fin 16 ↪ Fin 112)
    (hdisj : ∀ i j, subkeyWires i ≠ dEmb j) :
    RevCircuit.quantumDepth (kspFeistelRoundCircuit subkeyWires hdisj) ≤ 69 := by
  have h1 := RevCircuit.quantumDepth_append_le
    (kspForwardWithFeistel subkeyWires hdisj ++ kspInverse subkeyWires hdisj)
    (RevCircuit.swapLayer uEmb dEmb uEmb_ne_dEmb)
  have h2 := RevCircuit.quantumDepth_append_le
    (kspForwardWithFeistel subkeyWires hdisj)
    (kspInverse subkeyWires hdisj)
  have hf := quantumDepth_kspForwardWithFeistel_le subkeyWires hdisj
  have hi := quantumDepth_kspInverse_le subkeyWires hdisj
  rw [RevCircuit.quantumDepth_swapLayer] at h1
  change RevCircuit.quantumDepth
    (kspForwardWithFeistel subkeyWires hdisj ++ kspInverse subkeyWires hdisj ++
      RevCircuit.swapLayer uEmb dEmb uEmb_ne_dEmb) ≤ 69
  omega

/-! ### Complete 32-round, 112-qubit, zero-ancilla Quantum SLIM Circuit -/

/-- Rounds `1..5` of the 112-qubit quantum SLIM circuit (using direct 16-bit slices of the
80-qubit key register without key-schedule gates). -/
def slimInitRoundsCircuit : RevCircuit 112 :=
  (List.finRange 5).flatMap fun r ↦
    kspFeistelRoundCircuit (initialSubkeyEmb r) (initialSubkeyEmb_ne_dEmb r)

/-- One scheduled round (`i > 5`) on 112 qubits: update the 80-qubit key register in place once
via `keyScheduleStepCircuit`, then execute the ancilla-free Feistel round using the updated
16-qubit LSB subkey (`lowSubkeyEmb`). -/
def slimScheduledRoundCircuit : RevCircuit 112 :=
  RevCircuit.embed keyEmb keyScheduleStepCircuit ++
  kspFeistelRoundCircuit lowSubkeyEmb lowSubkeyEmb_ne_dEmb

/-- Rounds `6..32` (`27` scheduled rounds) of the 112-qubit quantum SLIM circuit. -/
def slimScheduledRoundsCircuit : RevCircuit 112 :=
  (List.replicate 27 slimScheduledRoundCircuit).flatten

/-- Complete 32-round, 112-qubit, zero-ancilla quantum circuit implementing SLIM encryption
(`main.tex:155, 246-259`). -/
def slimQuantumCircuit : RevCircuit 112 :=
  slimInitRoundsCircuit ++ slimScheduledRoundsCircuit

/-- The compiled 112-qubit `Cslib.Quantum.Circuit 112` for 32-round SLIM encryption. -/
noncomputable def slimQuantumCircuitUnitary : Circuit 112 :=
  RevCircuit.toQuantumCircuit slimQuantumCircuit

/-- The 112-qubit, zero-ancilla quantum decryption circuit (exact gate-by-gate reverse of
`slimQuantumCircuit`). -/
def slimQuantumDecryptCircuit : RevCircuit 112 :=
  slimQuantumCircuit.reverse

private theorem initialSubkeyEmb_ne_uEmb (r : Fin 5) (i j : Fin 16) :
    initialSubkeyEmb r i ≠ uEmb j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [initialSubkeyEmb_apply, uEmb_apply] at hv
  omega

private theorem lowSubkeyEmb_ne_uEmb (i j : Fin 16) : lowSubkeyEmb i ≠ uEmb j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [lowSubkeyEmb_apply, uEmb_apply] at hv
  omega

private theorem evalBit_initRounds_aux (l : List (Fin 5)) (u d : BitString 16) (k : BitString 80) :
    RevCircuit.evalBit
      (l.flatMap fun r ↦ kspFeistelRoundCircuit (initialSubkeyEmb r) (initialSubkeyEmb_ne_dEmb r))
      (packSlimState u d k) =
      let p := feistelNetwork (l.map fun r ↦ (kspEquiv (initialSubkey k r) : BitString 16 → _))
        (u, d)
      packSlimState p.1 p.2 k := by
  induction l generalizing u d with
  | nil => simp
  | cons r rest ih =>
    rw [List.flatMap_cons, RevCircuit.evalBit_append]
    have hround := evalBit_kspFeistelRoundCircuit (initialSubkeyEmb r)
      (initialSubkeyEmb_ne_dEmb r) (initialSubkeyEmb_ne_uEmb r) u d k
    have hsub : (fun j ↦ packSlimState u d k (initialSubkeyEmb r j)) = initialSubkey k r :=
      funext (packSlimState_initialSubkeyEmb u d k r)
    rw [hsub] at hround
    rw [hround, ih]
    simp [feistelRoundEquiv_apply, feistelRound]

private theorem evalBit_embed_keyScheduleStep (u d : BitString 16) (k : BitString 80) :
    RevCircuit.evalBit (RevCircuit.embed keyEmb keyScheduleStepCircuit) (packSlimState u d k) =
      packSlimState u d (keyScheduleStep k) := by
  apply slimState_ext
  · intro i
    rw [RevCircuit.evalBit_embed_off keyEmb _ _ (uEmb i) (fun r ↦ keyEmb_ne_uEmb r i),
      packSlimState_uEmb, packSlimState_uEmb]
  · intro i
    rw [RevCircuit.evalBit_embed_off keyEmb _ _ (dEmb i) (fun r ↦ keyEmb_ne_dEmb r i),
      packSlimState_dEmb, packSlimState_dEmb]
  · intro i
    rw [RevCircuit.evalBit_embed_on, evalBit_keyScheduleStepCircuit, packSlimState_keyEmb]
    have hcomp : packSlimState u d k ∘ keyEmb = k := funext (packSlimState_keyEmb u d k)
    rw [hcomp]

private theorem evalBit_slimScheduledRound (u d : BitString 16) (k : BitString 80) :
    RevCircuit.evalBit slimScheduledRoundCircuit (packSlimState u d k) =
      let k' := keyScheduleStep k
      packSlimState d (u + kspEquiv (extractLowSubkey k') d) k' := by
  simp only [slimScheduledRoundCircuit, RevCircuit.evalBit_append]
  rw [evalBit_embed_keyScheduleStep]
  have hround := evalBit_kspFeistelRoundCircuit lowSubkeyEmb lowSubkeyEmb_ne_dEmb
    lowSubkeyEmb_ne_uEmb u d (keyScheduleStep k)
  have hsub : (fun j ↦ packSlimState u d (keyScheduleStep k) (lowSubkeyEmb j)) =
      extractLowSubkey (keyScheduleStep k) :=
    funext (packSlimState_lowSubkeyEmb u d (keyScheduleStep k))
  rw [hsub] at hround
  exact hround

private theorem evalBit_scheduledRounds_aux (n : ℕ) (u d : BitString 16) (k : BitString 80) :
    RevCircuit.evalBit (List.replicate n slimScheduledRoundCircuit).flatten (packSlimState u d k) =
      let fs := (List.finRange n).map fun r ↦
        (kspEquiv (extractLowSubkey (keyScheduleStep^[r.val + 1] k)) : BitString 16 → BitString 16)
      let p := feistelNetwork fs (u, d)
      packSlimState p.1 p.2 (keyScheduleStep^[n] k) := by
  induction n generalizing u d k with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, RevCircuit.evalBit_append,
      evalBit_slimScheduledRound, ih]
    simp only [List.finRange_succ, List.map_cons, List.map_map, Function.comp_def, Fin.val_zero,
      Fin.val_succ, Function.iterate_succ_apply, Function.iterate_zero_apply, feistelNetwork_cons,
      Equiv.trans_apply, feistelRoundEquiv_apply, feistelRound]

/-- Basis-state correctness of `slimQuantumCircuit`: on all `2¹¹²` computational basis inputs
`(U, D, K)`, the 112-qubit zero-ancilla circuit computes exact 32-round classical SLIM encryption
together with the final 80-bit key state. -/
theorem evalBit_slimQuantumCircuit (u d : BitString 16) (k : BitString 80) :
    RevCircuit.evalBit slimQuantumCircuit (packSlimState u d k) =
      packSlimState (slimEncryptEquiv k (u, d)).1 (slimEncryptEquiv k (u, d)).2
        (slimFinalKey k) := by
  rw [slimQuantumCircuit, RevCircuit.evalBit_append, slimInitRoundsCircuit,
    evalBit_initRounds_aux, slimScheduledRoundsCircuit, evalBit_scheduledRounds_aux,
    slimEncryptEquiv_eq_trans, slimFinalKey_eq_iterate]
  rfl

/-- **Main Quantum Correctness Theorem (`main.tex:155, 246-259`)**: on `Cslib.Quantum.Qubits 112`,
evaluating the compiled 112-qubit, zero-ancilla unitary `slimQuantumCircuitUnitary` on any
computational basis state `|U, D, K⟩` produces `|SLIM_K(U, D), K₃₂⟩`. -/
theorem slimQuantumCircuit_eval_ket (u d : BitString 16) (k : BitString 80) :
    slimQuantumCircuitUnitary.eval (ket (packSlimState u d k)) =
      ket (packSlimState (slimEncryptEquiv k (u, d)).1 (slimEncryptEquiv k (u, d)).2
        (slimFinalKey k)) := by
  rw [slimQuantumCircuitUnitary, RevCircuit.toQuantumCircuit_eval_ket, evalBit_slimQuantumCircuit]

/-- **Unitary Decryption Theorem**: the 112-qubit gate-reversed circuit `slimQuantumDecryptCircuit`
is the exact unitary inverse of `slimQuantumCircuitUnitary` on every quantum superposition
`ψ : Cslib.Quantum.Qubits 112`. -/
theorem slimQuantumDecrypt_eval_encrypt (ψ : Qubits 112) :
    (RevCircuit.toQuantumCircuit slimQuantumDecryptCircuit).eval
      (slimQuantumCircuitUnitary.eval ψ) = ψ :=
  RevCircuit.toQuantumCircuit_reverse_eval slimQuantumCircuit ψ

/-- Running `slimQuantumCircuitUnitary` after `slimQuantumDecryptCircuit` is the identity on
every `ψ : Cslib.Quantum.Qubits 112`. -/
theorem slimQuantumEncrypt_eval_decrypt (ψ : Qubits 112) :
    slimQuantumCircuitUnitary.eval
      ((RevCircuit.toQuantumCircuit slimQuantumDecryptCircuit).eval ψ) = ψ :=
  RevCircuit.toQuantumCircuit_eval_reverse slimQuantumCircuit ψ

/-! ### Exact verified resource counts and depth bound of `slimQuantumCircuit` -/

private theorem notCount_replicate_flatten {n : ℕ} (k : ℕ) (C : RevCircuit n) :
    RevCircuit.notCount (List.replicate k C).flatten = k * RevCircuit.notCount C := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, RevCircuit.notCount_append, ih, Nat.add_mul,
      Nat.one_mul, Nat.add_comm]

private theorem cnotCount_replicate_flatten {n : ℕ} (k : ℕ) (C : RevCircuit n) :
    RevCircuit.cnotCount (List.replicate k C).flatten = k * RevCircuit.cnotCount C := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, RevCircuit.cnotCount_append, ih, Nat.add_mul,
      Nat.one_mul, Nat.add_comm]

private theorem ccnotCount_replicate_flatten {n : ℕ} (k : ℕ) (C : RevCircuit n) :
    RevCircuit.ccnotCount (List.replicate k C).flatten = k * RevCircuit.ccnotCount C := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, RevCircuit.ccnotCount_append, ih, Nat.add_mul,
      Nat.one_mul, Nat.add_comm]

private theorem quantumDepth_flatMap_le {α : Type*} {n : ℕ} (l : List α) (f : α → RevCircuit n)
    (d : ℕ) (hd : ∀ a ∈ l, RevCircuit.quantumDepth (f a) ≤ d) :
    RevCircuit.quantumDepth (l.flatMap f) ≤ l.length * d := by
  induction l with
  | nil =>
    simp
  | cons a rest ih =>
    rw [List.flatMap_cons, List.length_cons]
    have h1 := RevCircuit.quantumDepth_append_le (f a) (rest.flatMap f)
    have h2 := hd a (List.mem_cons_self ..)
    have h3 := ih (fun b hb ↦ hd b (List.mem_cons_of_mem a hb))
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem quantumDepth_replicate_flatten_le {n : ℕ} (k : ℕ) (C : RevCircuit n) (d : ℕ)
    (hd : RevCircuit.quantumDepth C ≤ d) :
    RevCircuit.quantumDepth (List.replicate k C).flatten ≤ k * d := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, Nat.add_mul, Nat.one_mul]
    have h1 := RevCircuit.quantumDepth_append_le C (List.replicate k C).flatten
    omega

/-- Verified NOT gate count of `slimQuantumCircuit`: `5 × 16 + 27 × 36 = 1052`. -/
theorem notCount_slimQuantumCircuit : RevCircuit.notCount slimQuantumCircuit = 1052 := by
  have hinit : RevCircuit.notCount slimInitRoundsCircuit = 80 := by
    simpa [slimInitRoundsCircuit] using
      notCount_flatMap (List.finRange 5)
        (fun r ↦ kspFeistelRoundCircuit (initialSubkeyEmb r) (initialSubkeyEmb_ne_dEmb r))
        16 (fun r _ ↦ by simp [kspFeistelRoundCircuit])
  have hsched : RevCircuit.notCount slimScheduledRoundsCircuit = 972 := by
    rw [slimScheduledRoundsCircuit, notCount_replicate_flatten]
    simp [slimScheduledRoundCircuit, kspFeistelRoundCircuit]
  rw [slimQuantumCircuit, RevCircuit.notCount_append, hinit, hsched]

/-- Verified CNOT gate count of `slimQuantumCircuit`: `5 × 88 + 27 × 218 = 6326`. -/
theorem cnotCount_slimQuantumCircuit : RevCircuit.cnotCount slimQuantumCircuit = 6326 := by
  have hinit : RevCircuit.cnotCount slimInitRoundsCircuit = 440 := by
    simpa [slimInitRoundsCircuit] using
      cnotCount_flatMap (List.finRange 5)
        (fun r ↦ kspFeistelRoundCircuit (initialSubkeyEmb r) (initialSubkeyEmb_ne_dEmb r))
        88 (fun r _ ↦ by simp [kspFeistelRoundCircuit])
  have hsched : RevCircuit.cnotCount slimScheduledRoundsCircuit = 5886 := by
    rw [slimScheduledRoundsCircuit, cnotCount_replicate_flatten]
    simp [slimScheduledRoundCircuit, kspFeistelRoundCircuit]
  rw [slimQuantumCircuit, RevCircuit.cnotCount_append, hinit, hsched]

/-- Verified CCNOT (Toffoli) gate count of `slimQuantumCircuit`: `5 × 32 + 27 × 72 = 2104`. -/
theorem ccnotCount_slimQuantumCircuit : RevCircuit.ccnotCount slimQuantumCircuit = 2104 := by
  have hinit : RevCircuit.ccnotCount slimInitRoundsCircuit = 160 := by
    simpa [slimInitRoundsCircuit] using
      ccnotCount_flatMap (List.finRange 5)
        (fun r ↦ kspFeistelRoundCircuit (initialSubkeyEmb r) (initialSubkeyEmb_ne_dEmb r))
        32 (fun r _ ↦ by simp [kspFeistelRoundCircuit])
  have hsched : RevCircuit.ccnotCount slimScheduledRoundsCircuit = 1944 := by
    rw [slimScheduledRoundsCircuit, ccnotCount_replicate_flatten]
    simp [slimScheduledRoundCircuit, kspFeistelRoundCircuit]
  rw [slimQuantumCircuit, RevCircuit.ccnotCount_append, hinit, hsched]

/-- Verified total NCT gate count of `slimQuantumCircuit`: `9482`. -/
theorem nctGateCount_slimQuantumCircuit : RevCircuit.nctGateCount slimQuantumCircuit = 9482 := by
  rw [RevCircuit.nctGateCount_eq_sum, notCount_slimQuantumCircuit, cnotCount_slimQuantumCircuit,
    ccnotCount_slimQuantumCircuit]

/-- Verified Shende–Markov quantum cost of `slimQuantumCircuit`: `17898` (strictly below the
`27220` tabulated in Table 2 because `keyScheduleStepCircuit` is executed once per round `i > 5`
rather than twice). -/
theorem quantumCost_slimQuantumCircuit : RevCircuit.quantumCost slimQuantumCircuit = 17898 := by
  rw [RevCircuit.quantumCost_eq_weighted_sum, notCount_slimQuantumCircuit,
    cnotCount_slimQuantumCircuit, ccnotCount_slimQuantumCircuit]

/-- Verified ASAP quantum depth bound of `slimQuantumCircuit`: at most `3153`
(`5 × 69 + 27 × 104`), strictly below the `4066` tabulated in Section 4 (`main.tex:372`). -/
theorem quantumDepth_slimQuantumCircuit_le :
    RevCircuit.quantumDepth slimQuantumCircuit ≤ 3153 := by
  have hinit : RevCircuit.quantumDepth slimInitRoundsCircuit ≤ 345 := by
    simpa [slimInitRoundsCircuit] using
      quantumDepth_flatMap_le (List.finRange 5)
        (fun r ↦ kspFeistelRoundCircuit (initialSubkeyEmb r) (initialSubkeyEmb_ne_dEmb r))
        69 (fun r _ ↦ quantumDepth_kspFeistelRoundCircuit_le _ _)
  have hstep : RevCircuit.quantumDepth slimScheduledRoundCircuit ≤ 104 := by
    have h1 := RevCircuit.quantumDepth_append_le
      (RevCircuit.embed keyEmb keyScheduleStepCircuit)
      (kspFeistelRoundCircuit lowSubkeyEmb lowSubkeyEmb_ne_dEmb)
    rw [RevCircuit.quantumDepth_embed] at h1
    have hk := quantumDepth_keyScheduleStepCircuit_le
    have hr := quantumDepth_kspFeistelRoundCircuit_le lowSubkeyEmb lowSubkeyEmb_ne_dEmb
    change RevCircuit.quantumDepth
      (RevCircuit.embed keyEmb keyScheduleStepCircuit ++
        kspFeistelRoundCircuit lowSubkeyEmb lowSubkeyEmb_ne_dEmb) ≤ 104
    omega
  have hsched : RevCircuit.quantumDepth slimScheduledRoundsCircuit ≤ 2808 := by
    simpa [slimScheduledRoundsCircuit] using
      quantumDepth_replicate_flatten_le 27 slimScheduledRoundCircuit 104 hstep
  have htot := RevCircuit.quantumDepth_append_le slimInitRoundsCircuit slimScheduledRoundsCircuit
  rw [slimQuantumCircuit]
  omega

/-- Concrete non-degenerate joint witness: encrypting a non-zero 32-bit plaintext `(u0, d0)` under
a non-zero 80-bit key `k0` with `slimQuantumCircuitUnitary` produces the exact 112-qubit SLIM
ciphertext basis state `|SLIM_{k0}(u0, d0), K₃₂⟩` and restores `|u0, d0, k0⟩` under
`slimQuantumDecryptCircuit`. -/
theorem slimQuantumCircuit_nondegenerate_witness :
    let u0 : BitString 16 := fun i ↦ decide (i.val % 2 = 0)
    let d0 : BitString 16 := fun i ↦ decide (i.val < 8)
    let k0 : BitString 80 := fun i ↦ decide (i.val % 3 = 0)
    u0 ≠ 0 ∧ d0 ≠ 0 ∧ k0 ≠ 0 ∧
      slimQuantumCircuitUnitary.eval (ket (packSlimState u0 d0 k0)) =
        ket (packSlimState (slimEncryptEquiv k0 (u0, d0)).1 (slimEncryptEquiv k0 (u0, d0)).2
          (slimFinalKey k0)) ∧
      (RevCircuit.toQuantumCircuit slimQuantumDecryptCircuit).eval
        (slimQuantumCircuitUnitary.eval (ket (packSlimState u0 d0 k0))) =
        ket (packSlimState u0 d0 k0) := by
  refine ⟨?_, ?_, ?_, slimQuantumCircuit_eval_ket _ _ _, slimQuantumDecrypt_eval_encrypt _⟩
  · intro h
    have h0 := congrFun h (0 : Fin 16)
    simp at h0
  · intro h
    have h0 := congrFun h (0 : Fin 16)
    simp at h0
  · intro h
    have h0 := congrFun h (0 : Fin 80)
    simp at h0

end Papers.arxiv_2412_10835
