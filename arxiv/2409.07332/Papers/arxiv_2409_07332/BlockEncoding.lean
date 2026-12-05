module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver O'Brien, Christoph Sünderhauf,
   "Quantum state preparation via piecewise QSVT", arXiv:2409.07332,
   https://arxiv.org/abs/2409.07332, DOI: https://doi.org/10.22331/q-2025-07-03-1786. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Papers.arxiv_2409_07332.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Piecewise Exact Linear Block Encoding and Carry-Adder Circuit

Formalization of Section 2.1 (`section:linear_block`, Figures 1–3, lines 158–391),
Footnotes 1 and 3 (lines 464, 737), and Section 4.1 (`section:improve-be`, lines 736–741)
of O'Brien and Sünderhauf, "Quantum state preparation via piecewise QSVT" (`arXiv:2409.07332`).

## Main definitions

* `Papers.arxiv_2409_07332.computeCarriesCircuit`:
  exact `Cslib.Quantum.Circuit` implementing the ripple-carry adder of Fig. 3 (`fig:adder`,
  lines 345–389) using `l_max` Toffoli gates and CNOT gates.
* `Papers.arxiv_2409_07332.BEBasis`:
  computational basis `Bool × (Fin lMax → Bool) × (Fin n → Bool)` for the block-encoding
  registers `(flag1, flags, block)` of Fig. 1 (`fig:be_circuit`).
* `Papers.arxiv_2409_07332.linearBlockEncoding`:
  Hermitian involutive unitary `U` implementing Fig. 1 (`fig:be_circuit`, lines 190–262).
* `Papers.arxiv_2409_07332.linearBlockEncodingZeroOne`:
  modified `[0, 1)` linear block encoding from Footnotes 1 and 3 (lines 464, 737).

## Main results

* `Papers.arxiv_2409_07332.toffoliCount_computeCarries`:
  Fig. 3 uses exactly `l_max` Toffoli gates (line 391).
* `Papers.arxiv_2409_07332.computeCarries_eval_ket`:
  Fig. 3 computes all carry bits `[(k mod 2^{j+1}) + (x mod 2^{j+1}) ≥ 2^{j+1}]` while leaving
  the `x` register completely unaffected (Fig. 3 caption, line 388).
* `Papers.arxiv_2409_07332.linearBlockEncoding_topLeft_entry`:
  exact verification of the Section 2.1 proof (lines 253–262) that the top-left block of `U`
  is diagonal with `(x, x)`-entry `1 - 2 * (x mod 2^{l_{s_x}}) / 2^{l_{s_x}}`.
* `Papers.arxiv_2409_07332.linearBlockEncodingZeroOne_topLeft_entry`:
  verification of Footnotes 1 and 3 (lines 464, 737).
-/

public section

namespace Papers.arxiv_2409_07332

open Cslib.Quantum
open scoped Matrix

/-! ### Fig. 3: Ripple-carry circuit on `Cslib.Quantum.Circuit` -/

/-- Wire embedding for a CNOT gate with control `ctrl` and target `tgt`. -/
private def cnotWires {m : ℕ} (ctrl tgt : Fin m) (hne : ctrl ≠ tgt) : Fin 2 ↪ Fin m where
  toFun i := if i = 0 then ctrl else tgt
  inj' i j h := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne (by simpa using h)).elim
    · exact (hne (by simpa using h.symm)).elim
    · rfl

/-- Placed CNOT gate `|ctrl, tgt⟩ ↦ |ctrl, tgt ⊕ ctrl⟩`. -/
public noncomputable def mkCnot {m : ℕ} (ctrl tgt : Fin m) (hne : ctrl ≠ tgt) : PlacedGate m :=
  ⟨2, Gate.cnot, cnotWires ctrl tgt hne⟩

/-- Wire embedding for a Toffoli gate with controls `c1, c2` and target `tgt`. -/
private def toffoliWires {m : ℕ} (c1 c2 tgt : Fin m)
    (h12 : c1 ≠ c2) (h1t : c1 ≠ tgt) (h2t : c2 ≠ tgt) : Fin 3 ↪ Fin m where
  toFun i := if i = 0 then c1 else if i = 1 then c2 else tgt
  inj' i j h := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact (h12 (by simpa using h)).elim
    · exact (h1t (by simpa using h)).elim
    · exact (h12 (by simpa using h.symm)).elim
    · rfl
    · exact (h2t (by simpa using h)).elim
    · exact (h1t (by simpa using h.symm)).elim
    · exact (h2t (by simpa using h.symm)).elim
    · rfl

/-- Placed Toffoli gate `|c1, c2, tgt⟩ ↦ |c1, c2, tgt ⊕ (c1 ∧ c2)⟩`. -/
public noncomputable def mkToffoli {m : ℕ} (c1 c2 tgt : Fin m)
    (h12 : c1 ≠ c2) (h1t : c1 ≠ tgt) (h2t : c2 ≠ tgt) : PlacedGate m :=
  ⟨3, Gate.toffoli, toffoliWires c1 c2 tgt h12 h1t h2t⟩

private theorem splitEquiv_symm_wire_eq {k m : ℕ} (A : Fin k ↪ Fin m) (b : Fin k → Bool)
    (r : {j // ¬∃ i, A i = j} → Bool) (i : Fin k) (j : Fin m) (hj : j = A i) :
    (splitEquiv A).symm (b, r) j = b i := by
  subst hj
  exact splitEquiv_symm_apply_wire A b r i

private theorem eval_mkCnot_ket {m : ℕ} (ctrl tgt : Fin m) (hne : ctrl ≠ tgt)
    (s : Fin m → Bool) :
    (mkCnot ctrl tgt hne).eval (ket s) = ket (Function.update s tgt (s tgt ^^ s ctrl)) := by
  unfold mkCnot Gate.cnot Gate.ofInvolutive
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hj : j = tgt
  · rw [splitEquiv_symm_wire_eq (cnotWires ctrl tgt hne) _ _ 1 j hj]
    simp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, hj, Function.update_self,
      Function.comp_apply]
    rfl
  · by_cases hjc : j = ctrl
    · rw [splitEquiv_symm_wire_eq (cnotWires ctrl tgt hne) _ _ 0 j hjc]
      simp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, hjc, Function.update_of_ne hne,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.comp_apply]
      rfl
    · have hnot : ¬∃ i : Fin 2, cnotWires ctrl tgt hne i = j := by
        rintro ⟨i, hi⟩
        fin_cases i
        · exact hjc hi.symm
        · exact hj hi.symm
      rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, splitEquiv_apply_snd]
      simp [Function.update, hj]

private theorem eval_mkToffoli_ket {m : ℕ} (c1 c2 tgt : Fin m)
    (h12 : c1 ≠ c2) (h1t : c1 ≠ tgt) (h2t : c2 ≠ tgt) (s : Fin m → Bool) :
    (mkToffoli c1 c2 tgt h12 h1t h2t).eval (ket s) =
      ket (Function.update s tgt (s tgt ^^ (s c1 && s c2))) := by
  unfold mkToffoli Gate.toffoli Gate.ofInvolutive
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hj : j = tgt
  · rw [splitEquiv_symm_wire_eq (toffoliWires c1 c2 tgt h12 h1t h2t) _ _ 2 j hj]
    simp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, hj, Function.update_self,
      Function.comp_apply]
    rfl
  · by_cases hj1 : j = c1
    · rw [splitEquiv_symm_wire_eq (toffoliWires c1 c2 tgt h12 h1t h2t) _ _ 0 j hj1]
      simp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, hj1, Function.update_of_ne h1t,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2), Function.comp_apply]
      rfl
    · by_cases hj2 : j = c2
      · rw [splitEquiv_symm_wire_eq (toffoliWires c1 c2 tgt h12 h1t h2t) _ _ 1 j hj2]
        simp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, hj2, Function.update_of_ne h2t,
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Function.comp_apply]
        rfl
      · have hnot : ¬∃ i : Fin 3, toffoliWires c1 c2 tgt h12 h1t h2t i = j := by
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hj1 hi.symm
          · exact hj2 hi.symm
          · exact hj hi.symm
        rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, splitEquiv_apply_snd]
        simp [Function.update, hj]

/-- Wire index for the `j`-th qubit of register `k` in the Fig. 3 adder circuit. -/
public def kWire {lMax n : ℕ} (j : Fin lMax) : Fin (lMax + n + lMax) :=
  ⟨j.val, by omega⟩

/-- Wire index for the `i`-th qubit of register `x` in the Fig. 3 adder circuit. -/
public def xWire {lMax n : ℕ} (i : Fin n) : Fin (lMax + n + lMax) :=
  ⟨lMax + i.val, by omega⟩

/-- Wire index for the `j`-th carry ancilla `carry_{j+1}` in the Fig. 3 adder circuit. -/
public def cWire {lMax n : ℕ} (j : Fin lMax) : Fin (lMax + n + lMax) :=
  ⟨lMax + n + j.val, by omega⟩

/-- Arithmetic carry bit `[(k mod 2^j) + (x mod 2^j) ≥ 2^j]`. -/
public def arithCarry (k x j : ℕ) : Bool :=
  decide (k % 2 ^ j + x % 2 ^ j ≥ 2 ^ j)

private theorem arithCarry_zero (k x : ℕ) : arithCarry k x 0 = false := by
  simp [arithCarry, Nat.mod_one]

private theorem nat_mod_two_pow_succ (a j : ℕ) :
    a % 2 ^ (j + 1) = a % 2 ^ j + (if a.testBit j then 2 ^ j else 0) := by
  have htb : a.testBit j = decide (a / 2 ^ j % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  have hdm1 := Nat.div_add_mod a (2 ^ j)
  have hdm2 := Nat.div_add_mod (a / 2 ^ j) 2
  have hdiv : a / 2 ^ (j + 1) = (a / 2 ^ j) / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have hdm3 := Nat.div_add_mod a (2 ^ (j + 1))
  have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
  have hmul : 2 ^ (j + 1) * (a / 2 ^ (j + 1)) + 2 ^ j * (a / 2 ^ j % 2) =
      2 ^ j * (a / 2 ^ j) := by
    calc 2 ^ (j + 1) * (a / 2 ^ (j + 1)) + 2 ^ j * (a / 2 ^ j % 2)
        = 2 ^ j * (2 * (a / 2 ^ j / 2) + a / 2 ^ j % 2) := by rw [hdiv, hpow]; ring
      _ = 2 ^ j * (a / 2 ^ j) := by rw [hdm2]
  have hmod : a % 2 ^ (j + 1) = a % 2 ^ j + 2 ^ j * (a / 2 ^ j % 2) := by omega
  rw [hmod, htb]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ j) with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem arithCarry_succ (k x j : ℕ) :
    arithCarry k x (j + 1) =
      ((k.testBit j && x.testBit j) || (arithCarry k x j && (k.testBit j || x.testBit j))) := by
  have hk := nat_mod_two_pow_succ k j
  have hx := nat_mod_two_pow_succ x j
  have hklt : k % 2 ^ j < 2 ^ j := Nat.mod_lt k (Nat.two_pow_pos j)
  have hxlt : x % 2 ^ j < 2 ^ j := Nat.mod_lt x (Nat.two_pow_pos j)
  have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
  unfold arithCarry
  rw [hk, hx, hpow]
  cases k.testBit j <;> cases x.testBit j <;>
    by_cases hc : 2 ^ j ≤ k % 2 ^ j + x % 2 ^ j <;>
    simp [hc] <;> omega

/-- One stage of the Fig. 3 carry-computation ladder (`fig:adder`, lines 367–385):
stage `0` uses 1 Toffoli gate; stage `j + 1` uses 4 CNOT gates and 1 Toffoli gate. -/
public noncomputable def computeCarriesStage {lMax n : ℕ} (hln : lMax ≤ n) (j : ℕ)
    (hj : j < lMax) : Circuit (lMax + n + lMax) :=
  match j with
  | 0 =>
    [mkToffoli (xWire ⟨0, by omega⟩) (kWire ⟨0, hj⟩) (cWire ⟨0, hj⟩)
      (by simp [xWire, kWire, Fin.ext_iff]; omega)
      (by simp [xWire, cWire, Fin.ext_iff]; omega)
      (by simp [kWire, cWire, Fin.ext_iff]; omega)]
  | j' + 1 =>
    let cj : Fin (lMax + n + lMax) := cWire ⟨j', by omega⟩
    let kj1 : Fin (lMax + n + lMax) := kWire ⟨j' + 1, hj⟩
    let xj1 : Fin (lMax + n + lMax) := xWire ⟨j' + 1, by omega⟩
    let cj1 : Fin (lMax + n + lMax) := cWire ⟨j' + 1, hj⟩
    [ mkCnot cj kj1 (by simp [cj, kj1, cWire, kWire, Fin.ext_iff]; omega),
      mkCnot xj1 cj (by simp [xj1, cj, xWire, cWire, Fin.ext_iff]; omega),
      mkToffoli cj kj1 cj1
        (by simp [cj, kj1, cWire, kWire, Fin.ext_iff]; omega)
        (by simp [cj, cj1, cWire, Fin.ext_iff])
        (by simp [kj1, cj1, kWire, cWire, Fin.ext_iff]; omega),
      mkCnot xj1 cj (by simp [xj1, cj, xWire, cWire, Fin.ext_iff]; omega),
      mkCnot cj cj1 (by simp [cj, cj1, cWire, Fin.ext_iff]) ]

/-- Prefix of the Fig. 3 carry-computation circuit covering carry bits `0, ..., m - 1`. -/
public noncomputable def computeCarriesPrefix {lMax n : ℕ} (hln : lMax ≤ n) :
    (m : ℕ) → m ≤ lMax → Circuit (lMax + n + lMax)
  | 0, _ => []
  | m + 1, hm =>
    computeCarriesPrefix hln m (Nat.le_of_succ_le hm) ++ computeCarriesStage hln m hm

/-- The full Fig. 3 (`fig:adder`, lines 345–389) carry-computation circuit on
`lMax + n + lMax` qubits (registers `k`, `x`, and `carry_1 ... carry_{l_max}`). -/
public noncomputable def computeCarriesCircuit {lMax n : ℕ} (hln : lMax ≤ n) :
    Circuit (lMax + n + lMax) :=
  computeCarriesPrefix hln lMax le_rfl

/-- Number of 3-qubit (Toffoli) gates in a `Cslib.Quantum.Circuit`. -/
public def toffoliCount {m : ℕ} (C : Circuit m) : ℕ :=
  C.countP (fun g ↦ g.arity == 3)

private theorem toffoliCount_stage {lMax n : ℕ} (hln : lMax ≤ n) (j : ℕ) (hj : j < lMax) :
    toffoliCount (computeCarriesStage hln j hj) = 1 := by
  cases j <;> simp [computeCarriesStage, toffoliCount, mkCnot, mkToffoli]

private theorem toffoliCount_prefix {lMax n : ℕ} (hln : lMax ≤ n) (m : ℕ) (hm : m ≤ lMax) :
    toffoliCount (computeCarriesPrefix hln m hm) = m := by
  induction m with
  | zero => simp [computeCarriesPrefix, toffoliCount]
  | succ m ih =>
    simp only [computeCarriesPrefix, toffoliCount, List.countP_append]
    have h1 := ih (Nat.le_of_succ_le hm)
    have h2 := toffoliCount_stage hln m hm
    unfold toffoliCount at h1 h2
    omega

/-- The Fig. 3 adder circuit uses exactly `l_max` Toffoli gates (Section 2.1, line 391). -/
public theorem toffoliCount_computeCarries {lMax n : ℕ} (hln : lMax ≤ n) :
    toffoliCount (computeCarriesCircuit hln) = lMax :=
  toffoliCount_prefix hln lMax le_rfl

/-- Classical state after `m` stages of Fig. 3: `x` is untouched, carries `j < m` hold the
exact arithmetic carries `arithCarry (bitsToNat k) (bitsToNat x) (j + 1)`, carries `j ≥ m`
remain `false`, `k_0` is untouched, and `k_j` for `1 ≤ j < m` is XORed with `carry_{j-1}`. -/
private def adderState {lMax n : ℕ} (k : Fin lMax → Bool) (x : Fin n → Bool) (m : ℕ) :
    Fin (lMax + n + lMax) → Bool := fun w ↦
  if hw1 : w.val < lMax then
    if 0 < w.val ∧ w.val < m then
      k ⟨w.val, hw1⟩ ^^ arithCarry (bitsToNat k) (bitsToNat x) w.val
    else
      k ⟨w.val, hw1⟩
  else if hw2 : w.val < lMax + n then
    x ⟨w.val - lMax, by omega⟩
  else
    if w.val - (lMax + n) < m then
      arithCarry (bitsToNat k) (bitsToNat x) (w.val - (lMax + n) + 1)
    else
      false

private theorem adderState_kWire {lMax n : ℕ} (k : Fin lMax → Bool) (x : Fin n → Bool) (m : ℕ)
    (j : Fin lMax) :
    adderState k x m (kWire j) =
      if 0 < j.val ∧ j.val < m then k j ^^ arithCarry (bitsToNat k) (bitsToNat x) j.val
      else k j := by
  unfold adderState kWire
  simp [j.isLt]

private theorem adderState_xWire {lMax n : ℕ} (k : Fin lMax → Bool) (x : Fin n → Bool) (m : ℕ)
    (i : Fin n) :
    adderState k x m (xWire i) = x i := by
  have h1 : ¬(lMax + i.val < lMax) := by omega
  have h2 : lMax + i.val < lMax + n := by omega
  simp [adderState, xWire, h1, h2]

private theorem adderState_cWire {lMax n : ℕ} (k : Fin lMax → Bool) (x : Fin n → Bool) (m : ℕ)
    (j : Fin lMax) :
    adderState k x m (cWire j) =
      if j.val < m then arithCarry (bitsToNat k) (bitsToNat x) (j.val + 1) else false := by
  have h1 : ¬(lMax + n + j.val < lMax) := by omega
  have h2 : ¬(lMax + n + j.val < lMax + n) := by omega
  simp [adderState, cWire, h1, h2]

private theorem eval_computeCarriesStage {lMax n : ℕ} (hln : lMax ≤ n)
    (k : Fin lMax → Bool) (x : Fin n → Bool) (m : ℕ) (hm : m < lMax) :
    Circuit.eval (computeCarriesStage hln m hm) (ket (adderState k x m)) =
      ket (adderState k x (m + 1)) := by
  cases m with
  | zero =>
    simp only [computeCarriesStage, Circuit.eval_cons, Circuit.eval_nil]
    rw [eval_mkToffoli_ket]
    congr 1
    funext w
    have hcar : arithCarry (bitsToNat k) (bitsToNat x) 1 = (k ⟨0, hm⟩ && x ⟨0, by omega⟩) := by
      have hk0 : (bitsToNat k).testBit 0 = k ⟨0, hm⟩ := testBit_bitsToNat k ⟨0, hm⟩
      have hx0 : (bitsToNat x).testBit 0 = x ⟨0, by omega⟩ := testBit_bitsToNat x ⟨0, by omega⟩
      rw [arithCarry_succ, arithCarry_zero, hk0, hx0]
      simp
    by_cases hw : w = cWire ⟨0, hm⟩
    · subst w
      rw [Function.update_self, adderState_cWire, adderState_xWire, adderState_kWire]
      simp [adderState_cWire, hcar, Bool.and_comm]
    · rw [Function.update_of_ne hw]
      unfold adderState
      split_ifs with h1 h2 h3 h4 h5
      all_goals try rfl
      all_goals try omega
      · exfalso; apply hw; ext; simp [cWire]; omega
  | succ m' =>
    simp only [computeCarriesStage, Circuit.eval_cons, Circuit.eval_nil]
    rw [eval_mkCnot_ket, eval_mkCnot_ket, eval_mkToffoli_ket, eval_mkCnot_ket, eval_mkCnot_ket]
    congr 1
    funext w
    set cj : Fin (lMax + n + lMax) := cWire ⟨m', by omega⟩
    set kj1 : Fin (lMax + n + lMax) := kWire ⟨m' + 1, hm⟩
    set xj1 : Fin (lMax + n + lMax) := xWire ⟨m' + 1, by omega⟩
    set cj1 : Fin (lMax + n + lMax) := cWire ⟨m' + 1, hm⟩
    have hc_val : adderState k x (m' + 1) cj =
        arithCarry (bitsToNat k) (bitsToNat x) (m' + 1) := by
      simp [cj, adderState_cWire]
    have hk_val : adderState k x (m' + 1) kj1 = k ⟨m' + 1, hm⟩ := by
      simp [kj1, adderState_kWire]
    have hx_val : adderState k x (m' + 1) xj1 = x ⟨m' + 1, by omega⟩ := by
      simp [xj1, adderState_xWire]
    have hc1_val : adderState k x (m' + 1) cj1 = false := by
      simp [cj1, adderState_cWire]
    have hne_kj1_cj : kj1 ≠ cj := by simp [kj1, cj, kWire, cWire, Fin.ext_iff]; omega
    have hne_xj1_cj : xj1 ≠ cj := by simp [xj1, cj, xWire, cWire, Fin.ext_iff]; omega
    have hne_xj1_kj1 : xj1 ≠ kj1 := by simp [xj1, kj1, xWire, kWire, Fin.ext_iff]; omega
    have hne_cj1_cj : cj1 ≠ cj := by simp [cj1, cj, cWire, Fin.ext_iff]
    have hne_cj1_kj1 : cj1 ≠ kj1 := by simp [cj1, kj1, cWire, kWire, Fin.ext_iff]; omega
    have hne_xj1_cj1 : xj1 ≠ cj1 := by simp [xj1, cj1, xWire, cWire, Fin.ext_iff]; omega
    have hcar : arithCarry (bitsToNat k) (bitsToNat x) (m' + 2) =
        ((k ⟨m' + 1, hm⟩ && x ⟨m' + 1, by omega⟩) ||
          (arithCarry (bitsToNat k) (bitsToNat x) (m' + 1) &&
            (k ⟨m' + 1, hm⟩ || x ⟨m' + 1, by omega⟩))) := by
      have hk1 : (bitsToNat k).testBit (m' + 1) = k ⟨m' + 1, hm⟩ :=
        testBit_bitsToNat k ⟨m' + 1, hm⟩
      have hx1 : (bitsToNat x).testBit (m' + 1) = x ⟨m' + 1, by omega⟩ :=
        testBit_bitsToNat x ⟨m' + 1, by omega⟩
      rw [arithCarry_succ, hk1, hx1]
    by_cases hwc1 : w = cj1
    · subst w
      simp only [Function.update_self, Function.update_of_ne hne_cj1_cj,
        Function.update_of_ne hne_cj1_kj1, Function.update_of_ne hne_cj1_cj.symm,
        Function.update_of_ne hne_kj1_cj, Function.update_of_ne hne_kj1_cj.symm,
        Function.update_of_ne hne_xj1_cj, Function.update_of_ne hne_xj1_kj1,
        Function.update_of_ne hne_xj1_cj1, hc_val, hk_val, hx_val, hc1_val, Bool.false_xor]
      simp only [cj1, adderState_cWire, Nat.lt_add_one, ite_true]
      rw [show m' + 1 + 1 = m' + 2 from rfl, hcar]
      cases arithCarry (bitsToNat k) (bitsToNat x) (m' + 1) <;>
        cases k ⟨m' + 1, hm⟩ <;> cases x ⟨m' + 1, by omega⟩ <;> rfl
    · by_cases hwc : w = cj
      · subst w
        simp only [Function.update_of_ne hwc1, Function.update_self,
          Function.update_of_ne hne_kj1_cj.symm, Function.update_of_ne hne_xj1_cj,
          Function.update_of_ne hne_xj1_kj1, Function.update_of_ne hne_xj1_cj1, hc_val, hx_val]
        simp only [cj, adderState_cWire]
        have hlt : m' < m' + 1 + 1 := by omega
        simp only [hlt, ite_true]
        cases arithCarry (bitsToNat k) (bitsToNat x) (m' + 1) <;>
          cases x ⟨m' + 1, by omega⟩ <;> rfl
      · by_cases hwk : w = kj1
        · subst w
          simp only [Function.update_of_ne hwc1, Function.update_of_ne hwc, Function.update_self,
            hk_val, hc_val]
          simp [kj1, adderState_kWire]
        · simp only [Function.update_of_ne hwc1, Function.update_of_ne hwc,
            Function.update_of_ne hwk]
          unfold adderState
          split_ifs with h1 h2 h3 h4 h5
          all_goals try rfl
          all_goals try omega
          · exfalso; apply hwk; ext; simp [kj1, kWire]; omega
          · exfalso; apply hwc1; ext; simp [cj1, cWire]; omega

private theorem eval_computeCarriesPrefix {lMax n : ℕ} (hln : lMax ≤ n)
    (k : Fin lMax → Bool) (x : Fin n → Bool) (m : ℕ) (hm : m ≤ lMax) :
    Circuit.eval (computeCarriesPrefix hln m hm) (ket (adderState k x 0)) =
      ket (adderState k x m) := by
  induction m with
  | zero => simp [computeCarriesPrefix]
  | succ m ih =>
    rw [computeCarriesPrefix, Circuit.eval_append, ih (Nat.le_of_succ_le hm)]
    exact eval_computeCarriesStage hln k x m hm

/-- Initial basis state `|k, x, 0^{l_max}⟩` for the Fig. 3 carry-computation circuit. -/
public def computeCarriesInit {lMax n : ℕ} (k : Fin lMax → Bool) (x : Fin n → Bool) :
    Fin (lMax + n + lMax) → Bool :=
  adderState k x 0

public theorem computeCarriesInit_kWire {lMax n : ℕ} (k : Fin lMax → Bool) (x : Fin n → Bool)
    (j : Fin lMax) : computeCarriesInit k x (kWire j) = k j := by
  simp [computeCarriesInit, adderState_kWire]

public theorem computeCarriesInit_xWire {lMax n : ℕ} (k : Fin lMax → Bool) (x : Fin n → Bool)
    (i : Fin n) : computeCarriesInit k x (xWire i) = x i := by
  simp [computeCarriesInit, adderState_xWire]

public theorem computeCarriesInit_cWire {lMax n : ℕ} (k : Fin lMax → Bool) (x : Fin n → Bool)
    (j : Fin lMax) : computeCarriesInit k x (cWire j) = false := by
  simp [computeCarriesInit, adderState_cWire]

/-- Correctness of the Fig. 3 (`fig:adder`, lines 345–389) carry-computation circuit:
on input `|k, x, 0^{l_max}⟩`, it outputs a computational basis state `|s'⟩` in which
(1) every `x` qubit is untouched, and (2) every carry ancilla `carry_{j+1}` holds the exact
arithmetic carry bit `[(k mod 2^{j+1}) + (x mod 2^{j+1}) ≥ 2^{j+1}]`. -/
public theorem computeCarries_eval_ket {lMax n : ℕ} (hln : lMax ≤ n)
    (k : Fin lMax → Bool) (x : Fin n → Bool) :
    ∃ s' : Fin (lMax + n + lMax) → Bool,
      Circuit.eval (computeCarriesCircuit hln) (ket (computeCarriesInit k x)) = ket s' ∧
      (∀ i : Fin n, s' (xWire i) = x i) ∧
      (∀ j : Fin lMax,
        s' (cWire j) = decide (bitsToNat k % 2 ^ (j.val + 1) + bitsToNat x % 2 ^ (j.val + 1) ≥
          2 ^ (j.val + 1))) := by
  refine ⟨adderState k x lMax, eval_computeCarriesPrefix hln k x lMax le_rfl, ?_, ?_⟩
  · intro i
    exact adderState_xWire k x lMax i
  · intro j
    rw [adderState_cWire]
    simp [j.isLt, arithCarry]

/-! ### Fig. 1: Piecewise exact linear block encoding unitary `U` -/

/-- Basis indices `(a, k, x)` for the three registers `(flag1, flags, block)` of Fig. 1
(`fig:be_circuit`, lines 198–208). -/
public abbrev BEBasis (lMax n : ℕ) : Type :=
  Bool × (Fin lMax → Bool) × (Fin n → Bool)

/-- The carry bit `[(k mod 2^{l_{s_x}}) + (x mod 2^{l_{s_x}}) ≥ 2^{l_{s_x}}]` computed by
the `compute carry` subroutine of Figs. 1–2 (`fig:be_circuit`, `fig:compute_carry`). -/
public noncomputable def carryBit {n : ℕ} (P : DyadicPartition n)
    (k : Fin P.maxLogLen → Bool) (x : Fin n → Bool) : Bool :=
  arithCarry (bitsToNat k) (bitsToNat x) (P.logLenOf (bitsToNatEquiv n x))

/-- Single-qubit gate `H * X` applied to `flag1` on the left of Fig. 1 (lines 218–219). -/
public noncomputable def hxMatrix : Matrix Bool Bool ℂ :=
  Gate.hadamardMatrix * pauliX

public theorem hxMatrix_mem_unitaryGroup : hxMatrix ∈ Matrix.unitaryGroup Bool ℂ :=
  Submonoid.mul_mem _ Gate.hadamardMatrix_mem_unitaryGroup pauliX_mem_unitaryGroup

public theorem hxMatrix_apply_false (a : Bool) :
    hxMatrix a false = (if a then -1 else 1) * ((Real.sqrt 2)⁻¹ : ℝ) := by
  unfold hxMatrix
  rw [Matrix.mul_apply, Fintype.sum_bool]
  cases a <;> simp [Gate.hadamardMatrix, pauliX_apply]

/-- Tensor product of `l` Hadamard gates `H^{⊗ l}` acting on the `l`-qubit `flags` register. -/
public noncomputable def hadamardLayer (l : ℕ) : Matrix (Fin l → Bool) (Fin l → Bool) ℂ :=
  fun k' k ↦ ∏ i : Fin l, Gate.hadamardMatrix (k' i) (k i)

public theorem hadamardLayer_apply_zero (l : ℕ) (k : Fin l → Bool) :
    hadamardLayer l k (fun _ ↦ false) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ l := by
  simp [hadamardLayer, Gate.hadamardMatrix]

public theorem star_hadamardLayer (l : ℕ) :
    (hadamardLayer l)ᴴ = hadamardLayer l := by
  ext k' k
  rw [Matrix.conjTranspose_apply, hadamardLayer, hadamardLayer, star_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h := congr_fun (congr_fun Gate.star_hadamardMatrix (k' i)) (k i)
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using h

public theorem hadamardLayer_mul_self (l : ℕ) :
    hadamardLayer l * hadamardLayer l = 1 := by
  ext k' k
  rw [Matrix.mul_apply]
  have hprod :
      (∑ m : Fin l → Bool, hadamardLayer l k' m * hadamardLayer l m k) =
        ∏ i : Fin l, ∑ b : Bool, Gate.hadamardMatrix (k' i) b * Gate.hadamardMatrix b (k i) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [hadamardLayer, Finset.prod_mul_distrib]
  rw [hprod]
  have h1 : ∀ i : Fin l,
      ∑ b : Bool, Gate.hadamardMatrix (k' i) b * Gate.hadamardMatrix b (k i) =
        if k' i = k i then 1 else 0 := by
    intro i
    have hu := Gate.hadamardMatrix_mem_unitaryGroup.2
    rw [Gate.star_hadamardMatrix] at hu
    have hmul := congr_fun (congr_fun hu (k' i)) (k i)
    simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
  simp only [h1]
  by_cases hkk : k' = k
  · subst hkk
    simp
  · have hex : ∃ i : Fin l, k' i ≠ k i := by
      by_contra hall
      push Not at hall
      exact hkk (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    rw [Matrix.one_apply, ite_eq_right_iff.mpr (fun h ↦ (hkk h).elim)]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr (fun h ↦ (hi₀ h).elim))

public theorem hadamardLayer_mem_unitaryGroup (l : ℕ) :
    hadamardLayer l ∈ Matrix.unitaryGroup (Fin l → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, star_hadamardLayer]
  exact hadamardLayer_mul_self l

/-- Generic tensor-product layer `A ⊗ B ⊗ I_n` on `BEBasis l n`. -/
private noncomputable def tensorLayer {l n : ℕ} (A : Matrix Bool Bool ℂ)
    (B : Matrix (Fin l → Bool) (Fin l → Bool) ℂ) :
    Matrix (BEBasis l n) (BEBasis l n) ℂ :=
  fun y z ↦ A y.1 z.1 * B y.2.1 z.2.1 * (if y.2.2 = z.2.2 then 1 else 0)

private theorem tensorLayer_mem_unitaryGroup {l n : ℕ} {A : Matrix Bool Bool ℂ}
    {B : Matrix (Fin l → Bool) (Fin l → Bool) ℂ}
    (hA : A ∈ Matrix.unitaryGroup Bool ℂ)
    (hB : B ∈ Matrix.unitaryGroup (Fin l → Bool) ℂ) :
    tensorLayer (n := n) A B ∈ Matrix.unitaryGroup (BEBasis l n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨a', k', x'⟩ ⟨a, k, x⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ (aw : Bool) (kw : Fin l → Bool) (xw : Fin n → Bool),
      tensorLayer (n := n) A B (a', k', x') (aw, kw, xw) *
        (star (tensorLayer (n := n) A B)) (aw, kw, xw) (a, k, x) =
        (A a' aw * (star A) aw a) * (B k' kw * (star B) kw k) *
          (if x' = xw ∧ x = xw then 1 else 0) := by
    intro aw kw xw
    simp only [tensorLayer, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    by_cases hx1 : x' = xw <;> by_cases hx2 : x = xw
    · simp only [hx1, hx2, and_self, ite_true, mul_one, star_mul']; ring
    · simp [hx1, hx2]
    · simp [hx1, hx2]
    · simp [hx1, hx2]
  rw [Fintype.sum_prod_type]
  have hstep :
      (∑ aw : Bool, ∑ p : (Fin l → Bool) × (Fin n → Bool),
        tensorLayer (n := n) A B (a', k', x') (aw, p) *
          (star (tensorLayer (n := n) A B)) (aw, p) (a, k, x)) =
      ∑ aw : Bool, ∑ kw : Fin l → Bool, ∑ xw : Fin n → Bool,
        (A a' aw * (star A) aw a) * (B k' kw * (star B) kw k) *
          (if x' = xw ∧ x = xw then 1 else 0) := by
    refine Finset.sum_congr rfl fun aw _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun kw _ ↦ Finset.sum_congr rfl fun xw _ ↦ hterm aw kw xw
  rw [hstep]
  have hinner : ∀ aw kw,
      (∑ xw : Fin n → Bool,
        (A a' aw * (star A) aw a) * (B k' kw * (star B) kw k) *
          (if x' = xw ∧ x = xw then 1 else 0)) =
        (A a' aw * (star A) aw a) * (B k' kw * (star B) kw k) *
          (if x' = x then 1 else 0) := by
    intro aw kw
    by_cases hxx : x' = x
    · subst hxx
      rw [Finset.sum_eq_single x']
      · simp
      · intro xw _ hne; simp [Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hxx, ite_false, mul_zero]
      refine Finset.sum_eq_zero fun xw _ ↦ ?_
      have : ¬(x' = xw ∧ x = xw) := fun ⟨h1, h2⟩ ↦ hxx (h1.trans h2.symm)
      simp [this]
  simp_rw [hinner]
  have hfact :
      (∑ aw : Bool, ∑ kw : Fin l → Bool,
        (A a' aw * (star A) aw a) * (B k' kw * (star B) kw k) *
          (if x' = x then 1 else 0)) =
        (∑ aw : Bool, A a' aw * (star A) aw a) *
          (∑ kw : Fin l → Bool, B k' kw * (star B) kw k) *
          (if x' = x then 1 else 0) := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hfact]
  have hA' := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp hA) a') a
  have hB' := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp hB) k') k
  simp only [Matrix.mul_apply, Matrix.one_apply] at hA' hB'
  rw [hA', hB']
  by_cases ha : a' = a <;> by_cases hk : k' = k <;> by_cases hx : x' = x <;>
    simp [ha, hk, hx]

/-- The `compute carry` unitary `|a, k, x⟩ ↦ |a ⊕ carry(k, x), k, x⟩` of Fig. 1. -/
public noncomputable def computeCarryMatrix {n : ℕ} (P : DyadicPartition n) :
    Matrix (BEBasis P.maxLogLen n) (BEBasis P.maxLogLen n) ℂ :=
  fun y z ↦ if y = (z.1 ^^ carryBit P z.2.1 z.2.2, z.2.1, z.2.2) then 1 else 0

private theorem bool_xor_self_cancel (a c : Bool) : (a ^^ c) ^^ c = a := by
  cases a <;> cases c <;> rfl

private theorem computeCarry_involutive {n : ℕ} (P : DyadicPartition n)
    (y z : BEBasis P.maxLogLen n) :
    y = (z.1 ^^ carryBit P z.2.1 z.2.2, z.2.1, z.2.2) ↔
      z = (y.1 ^^ carryBit P y.2.1 y.2.2, y.2.1, y.2.2) := by
  rcases y with ⟨a', k', x'⟩
  rcases z with ⟨a, k, x⟩
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [h1, h2, h3]
    exact ⟨by cases a <;> cases carryBit P k x <;> rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    rw [h1, h2, h3]
    exact ⟨by cases a' <;> cases carryBit P k' x' <;> rfl, rfl, rfl⟩

public theorem computeCarryMatrix_isHermitian {n : ℕ} (P : DyadicPartition n) :
    (computeCarryMatrix P).IsHermitian := by
  ext y z
  rw [Matrix.conjTranspose_apply, computeCarryMatrix, computeCarryMatrix]
  by_cases h : y = (z.1 ^^ carryBit P z.2.1 z.2.2, z.2.1, z.2.2)
  · have h' := (computeCarry_involutive P y z).mp h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h), star_one]
  · have h' : ¬(z = (y.1 ^^ carryBit P y.2.1 y.2.2, y.2.1, y.2.2)) :=
      fun hc ↦ h ((computeCarry_involutive P y z).mpr hc)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h),
      star_zero]

public theorem computeCarryMatrix_mul_self {n : ℕ} (P : DyadicPartition n) :
    computeCarryMatrix P * computeCarryMatrix P = 1 := by
  ext y z
  rw [Matrix.mul_apply]
  have hsum :
      (∑ w : BEBasis P.maxLogLen n, computeCarryMatrix P y w * computeCarryMatrix P w z) =
        computeCarryMatrix P y (z.1 ^^ carryBit P z.2.1 z.2.2, z.2.1, z.2.2) := by
    rw [Finset.sum_eq_single (z.1 ^^ carryBit P z.2.1 z.2.2, z.2.1, z.2.2)]
    · simp [computeCarryMatrix]
    · intro w _ hw
      simp [computeCarryMatrix, hw]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum, computeCarryMatrix, Matrix.one_apply]
  have hcancel :
      ((z.1 ^^ carryBit P z.2.1 z.2.2) ^^ carryBit P z.2.1 z.2.2, z.2.1, z.2.2) = z := by
    rcases z with ⟨a, k, x⟩
    simp
  rw [hcancel]

public theorem computeCarryMatrix_mem_unitaryGroup {n : ℕ} (P : DyadicPartition n) :
    computeCarryMatrix P ∈ Matrix.unitaryGroup (BEBasis P.maxLogLen n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    (computeCarryMatrix_isHermitian P).eq]
  exact computeCarryMatrix_mul_self P

/-- Tensor-product preparation layer `H X ⊗ H^{⊗ l_max} ⊗ I_n` on `(flag1, flags, block)`. -/
public noncomputable def prepLayer (l n : ℕ) : Matrix (BEBasis l n) (BEBasis l n) ℂ :=
  tensorLayer hxMatrix (hadamardLayer l)

public theorem prepLayer_mem_unitaryGroup (l n : ℕ) :
    prepLayer l n ∈ Matrix.unitaryGroup (BEBasis l n) ℂ :=
  tensorLayer_mem_unitaryGroup hxMatrix_mem_unitaryGroup (hadamardLayer_mem_unitaryGroup l)

/-- The piecewise exact linear block-encoding matrix `U` of Fig. 1 (`fig:be_circuit`,
lines 190–262): `(H X ⊗ H^{⊗ l_max} ⊗ I)ᴴ · C_carry · (H X ⊗ H^{⊗ l_max} ⊗ I)`. -/
public noncomputable def linearBlockEncodingMatrix {n : ℕ} (P : DyadicPartition n) :
    Matrix (BEBasis P.maxLogLen n) (BEBasis P.maxLogLen n) ℂ :=
  (prepLayer P.maxLogLen n)ᴴ * computeCarryMatrix P * prepLayer P.maxLogLen n

/-- Unitarity of `linearBlockEncodingMatrix P`. -/
public theorem linearBlockEncodingMatrix_mem_unitaryGroup {n : ℕ} (P : DyadicPartition n) :
    linearBlockEncodingMatrix P ∈ Matrix.unitaryGroup (BEBasis P.maxLogLen n) ℂ := by
  unfold linearBlockEncodingMatrix
  have hp := prepLayer_mem_unitaryGroup P.maxLogLen n
  have hpH : (prepLayer P.maxLogLen n)ᴴ ∈ Matrix.unitaryGroup (BEBasis P.maxLogLen n) ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp hp)
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hpH (computeCarryMatrix_mem_unitaryGroup P)) hp

/-- The piecewise exact linear block encoding as a bundled unitary operator. -/
public noncomputable def linearBlockEncoding {n : ℕ} (P : DyadicPartition n) :
    Matrix.unitaryGroup (BEBasis P.maxLogLen n) ℂ :=
  ⟨linearBlockEncodingMatrix P, linearBlockEncodingMatrix_mem_unitaryGroup P⟩

/-- `U` is Hermitian (`Uᴴ = U`), matching Section 2.1 (line 185). -/
public theorem linearBlockEncoding_isHermitian {n : ℕ} (P : DyadicPartition n) :
    (linearBlockEncoding P).val.IsHermitian := by
  change ((prepLayer P.maxLogLen n)ᴴ * computeCarryMatrix P * prepLayer P.maxLogLen n)ᴴ =
    (prepLayer P.maxLogLen n)ᴴ * computeCarryMatrix P * prepLayer P.maxLogLen n
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (computeCarryMatrix_isHermitian P).eq, Matrix.mul_assoc]

/-- `U` is involutive (`U * U = 1`). -/
public theorem linearBlockEncoding_mul_self {n : ℕ} (P : DyadicPartition n) :
    linearBlockEncoding P * linearBlockEncoding P = 1 := by
  apply Subtype.ext
  change linearBlockEncodingMatrix P * linearBlockEncodingMatrix P = 1
  have h1 := Matrix.mem_unitaryGroup_iff.mp (linearBlockEncodingMatrix_mem_unitaryGroup P)
  have hH : (linearBlockEncodingMatrix P)ᴴ = linearBlockEncodingMatrix P :=
    (linearBlockEncoding_isHermitian P).eq
  rw [Matrix.star_eq_conjTranspose, hH] at h1
  exact h1

/-- `U` is block-diagonal in the computational basis `|x⟩` of the `n`-qubit block register. -/
public theorem linearBlockEncoding_blockDiagonal {n : ℕ} (P : DyadicPartition n)
    (a' a : Bool) (k' k : Fin P.maxLogLen → Bool) {y x : Fin n → Bool} (hyx : y ≠ x) :
    (linearBlockEncoding P).val (a', k', y) (a, k, x) = 0 := by
  change ((prepLayer P.maxLogLen n)ᴴ * computeCarryMatrix P * prepLayer P.maxLogLen n)
    (a', k', y) (a, k, x) = 0
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  by_cases hwx : w.2.2 = x
  · rw [Matrix.mul_apply]
    have hzero :
        (∑ u : BEBasis P.maxLogLen n,
          (prepLayer P.maxLogLen n)ᴴ (a', k', y) u * computeCarryMatrix P u w) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases huy : u.2.2 = y
      · have hne : u ≠ (w.1 ^^ carryBit P w.2.1 w.2.2, w.2.1, w.2.2) := by
          intro heq
          have : u.2.2 = w.2.2 := congrArg (fun p ↦ p.2.2) heq
          exact hyx (huy.symm.trans (this.trans hwx))
        simp [computeCarryMatrix, hne]
      · simp [prepLayer, tensorLayer, Matrix.conjTranspose_apply, huy]
    rw [hzero, zero_mul]
  · simp [prepLayer, tensorLayer, hwx]

/-- Counting lemma for the carry-bit sum in Section 2.1 (lines 259–261):
for `0 ≤ r < 2^l`, summing `(-1)^{[m + r ≥ 2^l]}` over `m ∈ {0, ..., 2^l - 1}` yields
`2^l - 2 * r`. -/
private theorem sum_carry_sign_mod (l r : ℕ) (hr : r < 2 ^ l) :
    (∑ m ∈ Finset.range (2 ^ l),
      if m + r ≥ 2 ^ l then (-1 : ℂ) else 1) = ((2 ^ l : ℂ) - 2 * (r : ℂ)) := by
  have hsplit : Finset.range (2 ^ l) =
      Finset.range (2 ^ l - r) ∪ Finset.Ico (2 ^ l - r) (2 ^ l) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (2 ^ l - r)) (Finset.Ico (2 ^ l - r) (2 ^ l)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_range, Finset.mem_Ico] at hm1 hm2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hs1 : (∑ m ∈ Finset.range (2 ^ l - r), if m + r ≥ 2 ^ l then (-1 : ℂ) else 1) =
      ((2 ^ l - r : ℕ) : ℂ) := by
    have : ∀ m ∈ Finset.range (2 ^ l - r), (if m + r ≥ 2 ^ l then (-1 : ℂ) else 1) = 1 := by
      intro m hm
      simp only [Finset.mem_range] at hm
      exact ite_eq_right_iff.mpr (fun h ↦ by omega)
    rw [Finset.sum_congr rfl this]
    simp
  have hs2 : (∑ m ∈ Finset.Ico (2 ^ l - r) (2 ^ l), if m + r ≥ 2 ^ l then (-1 : ℂ) else 1) =
      -(r : ℂ) := by
    have : ∀ m ∈ Finset.Ico (2 ^ l - r) (2 ^ l),
        (if m + r ≥ 2 ^ l then (-1 : ℂ) else 1) = -1 := by
      intro m hm
      simp only [Finset.mem_Ico] at hm
      exact ite_eq_left_iff.mpr (fun h ↦ by omega)
    rw [Finset.sum_congr rfl this]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_neg, mul_one]
    have hsub : 2 ^ l - (2 ^ l - r) = r := by omega
    rw [hsub]
  rw [hs1, hs2, Nat.cast_sub (le_of_lt hr)]
  push_cast
  ring

/-- Lifting a `2^l`-periodic sum from `Fin (2 ^ l)` to `Fin (2 ^ lMax)` when `l ≤ lMax`. -/
private theorem sum_mod_two_pow_eq {l lMax : ℕ} (hl : l ≤ lMax) (f : ℕ → ℂ) :
    (∑ k ∈ Finset.range (2 ^ lMax), f (k % 2 ^ l)) =
      ((2 ^ (lMax - l) : ℕ) : ℂ) * ∑ m ∈ Finset.range (2 ^ l), f m := by
  have hpow : 2 ^ lMax = 2 ^ (lMax - l) * 2 ^ l := by
    rw [← pow_add, Nat.sub_add_cancel hl]
  rw [hpow]
  generalize 2 ^ (lMax - l) = q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have hshift :
        (∑ x ∈ Finset.range (2 ^ l), f ((q * 2 ^ l + x) % 2 ^ l)) =
          ∑ m ∈ Finset.range (2 ^ l), f m := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hm]
    rw [hshift, Nat.cast_succ]
    ring

/-- **Section 2.1 Main Block-Encoding Identity** (lines 253–262):
the top-left block of `linearBlockEncoding P` (flag qubits `|0⟩ ⊗ |0⟩^{⊗ l_max}` mapping to
`|0⟩ ⊗ |0⟩^{⊗ l_max}`) is diagonal in the computational basis `|x⟩` with diagonal entries
`1 - 2 * (x mod 2^{l_{s_x}}) / 2^{l_{s_x}}`. -/
public theorem linearBlockEncoding_topLeft_entry {n : ℕ} (P : DyadicPartition n)
    (y x : Fin n → Bool) :
    (linearBlockEncoding P).val
        (false, fun _ ↦ false, y) (false, fun _ ↦ false, x) =
      if y = x then (P.samplePoint (bitsToNatEquiv n x) : ℂ) else 0 := by
  by_cases hyx : y = x
  · subst hyx
    simp only [ite_true]
    change ((prepLayer P.maxLogLen n)ᴴ * computeCarryMatrix P * prepLayer P.maxLogLen n)
      (false, fun _ ↦ false, y) (false, fun _ ↦ false, y) = _
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    have hreduce :
        (∑ w : BEBasis P.maxLogLen n,
          (∑ u : BEBasis P.maxLogLen n,
            (prepLayer P.maxLogLen n)ᴴ (false, fun _ ↦ false, y) u *
              computeCarryMatrix P u w) *
            prepLayer P.maxLogLen n w (false, fun _ ↦ false, y)) =
        ∑ w : BEBasis P.maxLogLen n,
          (star (prepLayer P.maxLogLen n
            (w.1 ^^ carryBit P w.2.1 w.2.2, w.2.1, w.2.2) (false, fun _ ↦ false, y))) *
            prepLayer P.maxLogLen n w (false, fun _ ↦ false, y) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      congr 1
      rw [Finset.sum_eq_single (w.1 ^^ carryBit P w.2.1 w.2.2, w.2.1, w.2.2)]
      · simp [computeCarryMatrix, Matrix.conjTranspose_apply]
      · intro u _ hu; simp [computeCarryMatrix, hu]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hreduce, Fintype.sum_prod_type]
    have hsplit_k :
        (∑ a : Bool, ∑ p : (Fin P.maxLogLen → Bool) × (Fin n → Bool),
          star (prepLayer P.maxLogLen n (a ^^ carryBit P p.1 p.2, p.1, p.2)
              (false, fun _ ↦ false, y)) *
            prepLayer P.maxLogLen n (a, p.1, p.2) (false, fun _ ↦ false, y)) =
        ∑ a : Bool, ∑ k : Fin P.maxLogLen → Bool, ∑ z : Fin n → Bool,
          star (prepLayer P.maxLogLen n (a ^^ carryBit P k z, k, z)
              (false, fun _ ↦ false, y)) *
            prepLayer P.maxLogLen n (a, k, z) (false, fun _ ↦ false, y) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact Fintype.sum_prod_type _
    rw [hsplit_k]
    have h_inner_x : ∀ (a : Bool) (k : Fin P.maxLogLen → Bool),
        (∑ z : Fin n → Bool,
          star (prepLayer P.maxLogLen n (a ^^ carryBit P k z, k, z) (false, fun _ ↦ false, y)) *
            prepLayer P.maxLogLen n (a, k, z) (false, fun _ ↦ false, y)) =
          star (hxMatrix (a ^^ carryBit P k y) false *
              hadamardLayer P.maxLogLen k (fun _ ↦ false)) *
            (hxMatrix a false * hadamardLayer P.maxLogLen k (fun _ ↦ false)) := by
      intro a k
      rw [Finset.sum_eq_single y]
      · simp [prepLayer, tensorLayer]
      · intro z _ hz; simp [prepLayer, tensorLayer, hz]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [h_inner_x]
    have hsqrt2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      simp
    have hterm : ∀ (a : Bool) (k : Fin P.maxLogLen → Bool),
        star (hxMatrix (a ^^ carryBit P k y) false *
            hadamardLayer P.maxLogLen k (fun _ ↦ false)) *
          (hxMatrix a false * hadamardLayer P.maxLogLen k (fun _ ↦ false)) =
          (2 : ℂ)⁻¹ * ((2 : ℂ) ^ P.maxLogLen)⁻¹ *
            (if carryBit P k y then (-1 : ℂ) else 1) := by
      intro a k
      rw [hxMatrix_apply_false, hxMatrix_apply_false, hadamardLayer_apply_zero]
      have hstar_pow :
          star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ P.maxLogLen) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ P.maxLogLen = ((2 : ℂ) ^ P.maxLogLen)⁻¹ := by
        rw [star_pow, Complex.star_def, Complex.conj_ofReal, ← mul_pow, hsqrt2, inv_pow]
      have hsign :
          star (if a ^^ carryBit P k y then (-1 : ℂ) else 1) *
            (if a then (-1 : ℂ) else 1) = if carryBit P k y then (-1 : ℂ) else 1 := by
        cases a <;> cases carryBit P k y <;> simp
      calc star (((if a ^^ carryBit P k y then (-1 : ℂ) else 1) *
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ P.maxLogLen) *
            (((if a then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ P.maxLogLen)
          = (star (if a ^^ carryBit P k y then (-1 : ℂ) else 1) *
              (if a then (-1 : ℂ) else 1)) *
            (star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ P.maxLogLen) *
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ P.maxLogLen) := by
              simp only [star_mul]; ring
        _ = (if carryBit P k y then (-1 : ℂ) else 1) * (2 : ℂ)⁻¹ *
              ((2 : ℂ) ^ P.maxLogLen)⁻¹ := by
              rw [hsign, hstar_pow, Complex.star_def, Complex.conj_ofReal, hsqrt2]
        _ = (2 : ℂ)⁻¹ * ((2 : ℂ) ^ P.maxLogLen)⁻¹ *
              (if carryBit P k y then (-1 : ℂ) else 1) := by ring
    simp_rw [hterm]
    rw [Fintype.sum_bool, ← two_mul, ← Finset.mul_sum]
    have h2cancel : (2 : ℂ) * ((2 : ℂ)⁻¹ * ((2 : ℂ) ^ P.maxLogLen)⁻¹) =
        ((2 : ℂ) ^ P.maxLogLen)⁻¹ := by
      rw [← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
    rw [← mul_assoc, h2cancel]
    let l := P.logLenOf (bitsToNatEquiv n y)
    let r := bitsToNat y % 2 ^ l
    have hle : l ≤ P.maxLogLen := P.logLenOf_le_maxLogLen (bitsToNatEquiv n y)
    have hr : r < 2 ^ l := Nat.mod_lt _ (Nat.two_pow_pos l)
    have hsum_k :
        (∑ k : Fin P.maxLogLen → Bool, if carryBit P k y then (-1 : ℂ) else 1) =
          ∑ k ∈ Finset.range (2 ^ P.maxLogLen),
            if k % 2 ^ l + r ≥ 2 ^ l then (-1 : ℂ) else 1 := by
      rw [← Equiv.sum_comp (bitsToNatEquiv P.maxLogLen).symm]
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ if k % 2 ^ l + r ≥ 2 ^ l then (-1 : ℂ) else 1)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [carryBit, arithCarry, bitsToNatEquiv_symm_apply, bitsToNat_natToBits k.isLt, l, r]
    rw [hsum_k]
    have hlift := sum_mod_two_pow_eq hle (fun m ↦ if m + r ≥ 2 ^ l then (-1 : ℂ) else 1)
    rw [hlift, sum_carry_sign_mod l r hr, DyadicPartition.samplePoint_eq]
    simp only [bitsToNatEquiv_apply_val]
    have hpow_c : (2 : ℂ) ^ P.maxLogLen = (2 : ℂ) ^ (P.maxLogLen - l) * (2 : ℂ) ^ l := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have h2l_ne : ((2 : ℂ) ^ l) ≠ 0 := pow_ne_zero l (by norm_num)
    have h2sub_ne : ((2 : ℂ) ^ (P.maxLogLen - l)) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hpow_c]
    push_cast
    change (((2 : ℂ) ^ (P.maxLogLen - l) * (2 : ℂ) ^ l)⁻¹) *
        ((2 : ℂ) ^ (P.maxLogLen - l) * ((2 : ℂ) ^ l - 2 * (r : ℂ))) =
        1 - 2 * (r : ℂ) / (2 : ℂ) ^ l
    field_simp [h2l_ne, h2sub_ne]
  · simp only [hyx, ite_false]
    exact linearBlockEncoding_blockDiagonal P false false (fun _ ↦ false) (fun _ ↦ false) hyx

/-! ### Footnotes 1 & 3: Modified `[0, 1)` linear block encoding -/

/-- Right preparation layer `I ⊗ H^{⊗ l_max} ⊗ I` (removing leftmost `X` and `H` on `flag1`,
per Footnotes 1 and 3, lines 464 and 737). -/
public noncomputable def prepLayerRightZeroOne (l n : ℕ) :
    Matrix (BEBasis l n) (BEBasis l n) ℂ :=
  tensorLayer (1 : Matrix Bool Bool ℂ) (hadamardLayer l)

/-- Left unpreparation layer `X ⊗ H^{⊗ l_max} ⊗ I` (removing both `H` gates and leftmost `X`
on `flag1`, keeping the rightmost `X`, per Footnotes 1 and 3, lines 464 and 737). -/
public noncomputable def prepLayerLeftZeroOne (l n : ℕ) :
    Matrix (BEBasis l n) (BEBasis l n) ℂ :=
  tensorLayer pauliX (hadamardLayer l)

/-- The modified `[0, 1)` linear block-encoding matrix of Footnotes 1 and 3 (lines 464, 737). -/
public noncomputable def linearBlockEncodingZeroOneMatrix {n : ℕ} (P : DyadicPartition n) :
    Matrix (BEBasis P.maxLogLen n) (BEBasis P.maxLogLen n) ℂ :=
  prepLayerLeftZeroOne P.maxLogLen n * computeCarryMatrix P *
    prepLayerRightZeroOne P.maxLogLen n

/-- The modified `[0, 1)` linear block encoding as a bundled unitary (Footnotes 1 and 3). -/
public noncomputable def linearBlockEncodingZeroOne {n : ℕ} (P : DyadicPartition n) :
    Matrix.unitaryGroup (BEBasis P.maxLogLen n) ℂ :=
  ⟨linearBlockEncodingZeroOneMatrix P,
    Submonoid.mul_mem _
      (Submonoid.mul_mem _
        (tensorLayer_mem_unitaryGroup pauliX_mem_unitaryGroup
          (hadamardLayer_mem_unitaryGroup P.maxLogLen))
        (computeCarryMatrix_mem_unitaryGroup P))
      (tensorLayer_mem_unitaryGroup (Submonoid.one_mem _)
        (hadamardLayer_mem_unitaryGroup P.maxLogLen))⟩

private theorem sum_carry_indicator_mod (l r : ℕ) (hr : r < 2 ^ l) :
    (∑ m ∈ Finset.range (2 ^ l), if m + r ≥ 2 ^ l then (1 : ℂ) else 0) = (r : ℂ) := by
  have hsplit : Finset.range (2 ^ l) =
      Finset.range (2 ^ l - r) ∪ Finset.Ico (2 ^ l - r) (2 ^ l) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (2 ^ l - r)) (Finset.Ico (2 ^ l - r) (2 ^ l)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_range, Finset.mem_Ico] at hm1 hm2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hs1 : (∑ m ∈ Finset.range (2 ^ l - r), if m + r ≥ 2 ^ l then (1 : ℂ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    exact ite_eq_right_iff.mpr (fun h ↦ by omega)
  have hs2 : (∑ m ∈ Finset.Ico (2 ^ l - r) (2 ^ l), if m + r ≥ 2 ^ l then (1 : ℂ) else 0) =
      (r : ℂ) := by
    have : ∀ m ∈ Finset.Ico (2 ^ l - r) (2 ^ l),
        (if m + r ≥ 2 ^ l then (1 : ℂ) else 0) = 1 := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      exact ite_eq_left_iff.mpr (fun h ↦ by omega)
    rw [Finset.sum_congr rfl this]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    have hsub : 2 ^ l - (2 ^ l - r) = r := by omega
    rw [hsub]
  rw [hs1, hs2, zero_add]

/-- **Footnotes 1 and 3** (lines 464, 737): removing both Hadamard gates and the leftmost `X`
gate on `flag1` produces a diagonal block encoding with entries
`(x mod 2^{l_{s_x}}) / 2^{l_{s_x}} ∈ [0, 1)`. -/
public theorem linearBlockEncodingZeroOne_topLeft_entry {n : ℕ} (P : DyadicPartition n)
    (y x : Fin n → Bool) :
    (linearBlockEncodingZeroOne P).val
        (false, fun _ ↦ false, y) (false, fun _ ↦ false, x) =
      if y = x then
        ((((bitsToNat x % 2 ^ P.logLenOf (bitsToNatEquiv n x) : ℕ) : ℝ) /
          (2 ^ P.logLenOf (bitsToNatEquiv n x) : ℝ) : ℝ) : ℂ)
      else 0 := by
  change (prepLayerLeftZeroOne P.maxLogLen n * computeCarryMatrix P *
    prepLayerRightZeroOne P.maxLogLen n) (false, fun _ ↦ false, y) (false, fun _ ↦ false, x) = _
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  have hreduce :
      (∑ w : BEBasis P.maxLogLen n,
        (∑ u : BEBasis P.maxLogLen n,
          prepLayerLeftZeroOne P.maxLogLen n (false, fun _ ↦ false, y) u *
            computeCarryMatrix P u w) *
          prepLayerRightZeroOne P.maxLogLen n w (false, fun _ ↦ false, x)) =
      ∑ w : BEBasis P.maxLogLen n,
        prepLayerLeftZeroOne P.maxLogLen n (false, fun _ ↦ false, y)
          (w.1 ^^ carryBit P w.2.1 w.2.2, w.2.1, w.2.2) *
          prepLayerRightZeroOne P.maxLogLen n w (false, fun _ ↦ false, x) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single (w.1 ^^ carryBit P w.2.1 w.2.2, w.2.1, w.2.2)]
    · simp [computeCarryMatrix]
    · intro u _ hu; simp [computeCarryMatrix, hu]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hreduce]
  by_cases hyx : y = x
  · subst hyx
    simp only [ite_true]
    rw [Fintype.sum_prod_type]
    have hsplit_k :
        (∑ a : Bool, ∑ p : (Fin P.maxLogLen → Bool) × (Fin n → Bool),
          prepLayerLeftZeroOne P.maxLogLen n (false, fun _ ↦ false, y)
            (a ^^ carryBit P p.1 p.2, p.1, p.2) *
            prepLayerRightZeroOne P.maxLogLen n (a, p.1, p.2) (false, fun _ ↦ false, y)) =
        ∑ a : Bool, ∑ k : Fin P.maxLogLen → Bool, ∑ z : Fin n → Bool,
          prepLayerLeftZeroOne P.maxLogLen n (false, fun _ ↦ false, y)
            (a ^^ carryBit P k z, k, z) *
            prepLayerRightZeroOne P.maxLogLen n (a, k, z) (false, fun _ ↦ false, y) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact Fintype.sum_prod_type _
    rw [hsplit_k]
    have h_inner_x : ∀ (a : Bool) (k : Fin P.maxLogLen → Bool),
        (∑ z : Fin n → Bool,
          prepLayerLeftZeroOne P.maxLogLen n (false, fun _ ↦ false, y)
            (a ^^ carryBit P k z, k, z) *
            prepLayerRightZeroOne P.maxLogLen n (a, k, z) (false, fun _ ↦ false, y)) =
          (if a = false then 1 else 0) *
            (if carryBit P k y then 1 else 0) *
            (hadamardLayer P.maxLogLen (fun _ ↦ false) k *
              hadamardLayer P.maxLogLen k (fun _ ↦ false)) := by
      intro a k
      rw [Finset.sum_eq_single y]
      · simp only [prepLayerLeftZeroOne, prepLayerRightZeroOne, tensorLayer, Matrix.one_apply,
          ite_true, mul_one, pauliX_apply]
        cases a <;> cases carryBit P k y <;> simp
      · intro z _ hz; simp [prepLayerRightZeroOne, tensorLayer, hz]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [h_inner_x]
    rw [Fintype.sum_bool]
    simp only [Bool.true_eq_false, ite_true, ite_false, one_mul, zero_mul, Finset.sum_const_zero,
      zero_add]
    have hhad_sq : ∀ k : Fin P.maxLogLen → Bool,
        hadamardLayer P.maxLogLen (fun _ ↦ false) k *
          hadamardLayer P.maxLogLen k (fun _ ↦ false) = ((2 : ℂ) ^ P.maxLogLen)⁻¹ := by
      intro k
      have hsym : hadamardLayer P.maxLogLen (fun _ ↦ false) k =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ P.maxLogLen := by
        simp [hadamardLayer, Gate.hadamardMatrix]
      rw [hsym, hadamardLayer_apply_zero, ← mul_pow, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num)]
      simp [inv_pow]
    simp_rw [hhad_sq]
    rw [← Finset.sum_mul, mul_comm]
    let l := P.logLenOf (bitsToNatEquiv n y)
    let r := bitsToNat y % 2 ^ l
    have hle : l ≤ P.maxLogLen := P.logLenOf_le_maxLogLen (bitsToNatEquiv n y)
    have hr : r < 2 ^ l := Nat.mod_lt _ (Nat.two_pow_pos l)
    have hsum_k :
        (∑ k : Fin P.maxLogLen → Bool, if carryBit P k y then (1 : ℂ) else 0) =
          ∑ k ∈ Finset.range (2 ^ P.maxLogLen),
            if k % 2 ^ l + r ≥ 2 ^ l then (1 : ℂ) else 0 := by
      rw [← Equiv.sum_comp (bitsToNatEquiv P.maxLogLen).symm]
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ if k % 2 ^ l + r ≥ 2 ^ l then (1 : ℂ) else 0)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [carryBit, arithCarry, bitsToNatEquiv_symm_apply, bitsToNat_natToBits k.isLt, l, r]
    rw [hsum_k, sum_mod_two_pow_eq hle (fun m ↦ if m + r ≥ 2 ^ l then (1 : ℂ) else 0),
      sum_carry_indicator_mod l r hr]
    have hpow_c : (2 : ℂ) ^ P.maxLogLen = (2 : ℂ) ^ (P.maxLogLen - l) * (2 : ℂ) ^ l := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have h2l_ne : ((2 : ℂ) ^ l) ≠ 0 := pow_ne_zero l (by norm_num)
    have h2sub_ne : ((2 : ℂ) ^ (P.maxLogLen - l)) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hpow_c]
    push_cast
    change (((2 : ℂ) ^ (P.maxLogLen - l) * (2 : ℂ) ^ l)⁻¹) *
        ((2 : ℂ) ^ (P.maxLogLen - l) * (r : ℂ)) = (r : ℂ) / (2 : ℂ) ^ l
    field_simp [h2l_ne, h2sub_ne]
  · simp only [hyx, ite_false]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hwx : w.2.2 = x
    · have hwy : y ≠ w.2.2 := fun h ↦ hyx (h.trans hwx)
      simp [prepLayerLeftZeroOne, tensorLayer, hwy]
    · simp [prepLayerRightZeroOne, tensorLayer, hwx]

/-! ### Block-encoding Toffoli costs (Section 2.1 line 391 & Section 4.1 lines 736–741) -/

/-- Toffoli cost of the controlled piecewise exact linear block encoding (Section 2.1, line 391):
`l_max` (adder) `+ (S - 1)` (controlled variable unary iteration) `+ S` (carry copies). -/
public def linearBlockEncodingToffoliCost (lMax S : ℕ) : ℕ :=
  lMax + (S - 1) + S

/-- For `S ≥ 1`, `linearBlockEncodingToffoliCost lMax S = lMax + 2 * S - 1` (line 391). -/
public theorem linearBlockEncodingToffoliCost_eq (lMax S : ℕ) (hS : 1 ≤ S) :
    linearBlockEncodingToffoliCost lMax S = lMax + 2 * S - 1 := by
  unfold linearBlockEncodingToffoliCost
  omega

/-- Improved block-encoding Toffoli cost when all segments have equal size or `S = 1`
(Section 4.1, line 737): `l_max + 1`. -/
public def equalSegmentBlockEncodingToffoliCost (lMax : ℕ) : ℕ :=
  lMax + 1

/-- Unfolding identity for `equalSegmentBlockEncodingToffoliCost`. -/
public theorem equalSegmentBlockEncodingToffoliCost_eq (lMax : ℕ) :
    equalSegmentBlockEncodingToffoliCost lMax = lMax + 1 := by
  rfl

/-- Improved block-encoding Toffoli cost when there are `k` distinct segment sizes
(Section 4.1, line 740): `l_max + 2 * k - 1`. -/
public def uniqueSizesBlockEncodingToffoliCost (lMax k : ℕ) : ℕ :=
  lMax + (k - 1) + k

/-- For `1 ≤ k ≤ S`, preloading labels for the `k` unique segment sizes costs
`l_max + 2 * k - 1 ≤ l_max + 2 * S - 1` (Section 4.1, line 740). -/
public theorem uniqueSizesBlockEncodingToffoliCost_le (lMax k S : ℕ) (hk : 1 ≤ k) (hks : k ≤ S) :
    uniqueSizesBlockEncodingToffoliCost lMax k = lMax + 2 * k - 1 ∧
      uniqueSizesBlockEncodingToffoliCost lMax k ≤ linearBlockEncodingToffoliCost lMax S := by
  unfold uniqueSizesBlockEncodingToffoliCost linearBlockEncodingToffoliCost
  omega

end Papers.arxiv_2409_07332
