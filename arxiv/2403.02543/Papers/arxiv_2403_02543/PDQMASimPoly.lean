module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2403_02543.Defs
public import Papers.arxiv_2403_02543.PDQMASimCore

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Integer Simulator for `PDQMA`

Fixed-point integer state-vector simulation of `{CNOT, R_y(π/8), Measure}` circuits on padded
inputs, exact correspondence with `evalSingleBranchApprox` and `branchAcceptWeight`, and
`ComputableInPolyTime` certificates for `pdqmaPaddedCheck`.

## Main definitions

* `Papers.arxiv_2403_02543.intVecToQubits`, `simBranch`, `branchScaledFloor`,
  `pdqmaPaddedCheck`.

## Main results

* `Papers.arxiv_2403_02543.intVecToQubits_foldl_simGateStep`: exact correspondence with
  `evalSingleBranchApprox`.
* `Papers.arxiv_2403_02543.branchScaledFloor_spec`: exact floor bounds for `branchAcceptWeight`.
* `Papers.arxiv_2403_02543.computableInPolyTime_pdqmaPaddedCheck`: polynomial-time verifier on
  exponentially padded inputs.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.Quantum Cslib.Complexity Cslib.BitString
open Turing.MultiTapeTM ComputableInPolyTime
open Finset Real
open scoped BigOperators

/-! ### Part 6: Fixed-Point Integer Quantum Simulator and `ComputableInPolyTime` -/

/-- Interpret a list of integer complex pairs `(re, im)` scaled by `1 / S` as an `m`-qubit state. -/
@[expose] noncomputable def intVecToQubits (m : ℕ) (S : ℝ) (v : List (ℤ × ℤ)) : Qubits m :=
  WithLp.toLp 2 fun x : Fin m → Bool =>
    let p := v.getD (BitString.equivFin m x).val (0, 0)
    ((p.1 : ℝ) / S : ℂ) + ((p.2 : ℝ) / S : ℂ) * Complex.I

theorem intVecToQubits_apply (m : ℕ) (S : ℝ) (v : List (ℤ × ℤ)) (x : Fin m → Bool) :
    (intVecToQubits m S v).ofLp x =
      let p := v.getD (BitString.equivFin m x).val (0, 0)
      ((p.1 : ℝ) / S : ℂ) + ((p.2 : ℝ) / S : ℂ) * Complex.I := rfl

/-- Exact squared Euclidean norm of a Gaussian integer `(a, b) : ℤ × ℤ`. -/
@[expose] def normSqInt (p : ℤ × ℤ) : ℕ :=
  p.1.natAbs * p.1.natAbs + p.2.natAbs * p.2.natAbs

theorem normSqInt_eq_norm_sq (p : ℤ × ℤ) {S : ℝ} (hS : 0 < S) :
    (normSqInt p : ℝ) / S ^ 2 = ‖((p.1 : ℝ) / S : ℂ) + ((p.2 : ℝ) / S : ℂ) * Complex.I‖ ^ 2 := by
  have h1 : (p.1.natAbs : ℝ) * (p.1.natAbs : ℝ) = (p.1 : ℝ) ^ 2 := by
    rw [← sq]
    simp
  have h2 : (p.2.natAbs : ℝ) * (p.2.natAbs : ℝ) = (p.2 : ℝ) ^ 2 := by
    rw [← sq]
    simp
  have hcast : (((p.1 : ℝ) / S : ℝ) : ℂ) + (((p.2 : ℝ) / S : ℝ) : ℂ) * Complex.I =
      ((p.1 : ℝ) / S : ℂ) + ((p.2 : ℝ) / S : ℂ) * Complex.I := by
    push_cast; rfl
  rw [← hcast, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, normSqInt]
  push_cast
  rw [h1, h2]
  field_simp
  ring

/-- One integer state-vector step for a `PDQPGate` on a length-`N` vector, tracking measurement
counter `k`. -/
@[expose] def simGateStep (N : ℕ) (cInt sInt : ℤ) (bIdx : ℕ) (st : List (ℤ × ℤ) × ℕ) (g : PDQPGate)
  :
    List (ℤ × ℤ) × ℕ :=
  let v := st.1
  let k := st.2
  match g with
  | .cnot c t =>
      ((List.range N).map fun y =>
        if 0 < (y &&& 2 ^ c) then v.getD (min N (y ^^^ 2 ^ t)) (0, 0) else v.getD y (0, 0), k)
  | .rotPi8 t =>
      ((List.range N).map fun y =>
        let p := v.getD y (0, 0)
        let p' := v.getD (min N (y ^^^ 2 ^ t)) (0, 0)
        if 0 < (y &&& 2 ^ t) then
          (sInt * p'.1 + cInt * p.1, sInt * p'.2 + cInt * p.2)
        else
          (cInt * p.1 - sInt * p'.1, cInt * p.2 - sInt * p'.2), k)
  | .measure t =>
      ((List.range N).map fun y =>
        if decide (0 < (y &&& 2 ^ t)) == decide (0 < (bIdx &&& 2 ^ k)) then
          v.getD y (0, 0)
        else (0, 0), k + 1)

theorem simGateStep_length (N : ℕ) (cInt sInt : ℤ) (bIdx : ℕ) (st : List (ℤ × ℤ) × ℕ)
    (g : PDQPGate) : (simGateStep N cInt sInt bIdx st g).1.length = N := by
  cases g <;> simp [simGateStep]

private theorem intVecToQubits_simGateStep {m : ℕ} {S : ℝ} (hS : 0 < S) {D : ℕ} (hD : 0 < D)
    (cInt sInt : ℤ) (bIdx k : ℕ) (v : List (ℤ × ℤ)) (_hv : v.length = 2 ^ m)
    (g : PDQPGate) (hg : g.WellFormed m) :
    let st' := simGateStep (2 ^ m) cInt sInt bIdx (v, k) g
    match g with
    | .cnot c t =>
        intVecToQubits m S st'.1 = applyCNOT m c t (intVecToQubits m S v) ∧ st'.2 = k
    | .rotPi8 t =>
        intVecToQubits m (S * D) st'.1 =
          applyApproxRot m ((cInt : ℝ) / D) ((sInt : ℝ) / D) t (intVecToQubits m S v) ∧
        st'.2 = k
    | .measure t =>
        intVecToQubits m S st'.1 =
          projBit m t (bIdx.testBit k) (intVecToQubits m S v) ∧
        st'.2 = k + 1 := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  cases g with
  | cnot c t =>
    refine ⟨?_, rfl⟩
    ext x
    rw [applyCNOT_apply hg]
    simp only [intVecToQubits, simGateStep]
    have hxlt : (BitString.equivFin m x).val < 2 ^ m := (BitString.equivFin m x).isLt
    rw [List.getD_eq_getElem _ _ (by simp [hxlt])]
    simp only [List.getElem_map, List.getElem_range]
    have hbitc : (0 < ((BitString.equivFin m x).val &&& 2 ^ c)) ↔ x ⟨c, hg.1⟩ = true := by
      rw [nat_and_two_pow_pos_iff, testBit_equivFin m x hg.1]
    have hflip : (BitString.equivFin m (Function.update x ⟨t, hg.2.1⟩ (!x ⟨t, hg.2.1⟩))).val =
        (BitString.equivFin m x).val ^^^ 2 ^ t := equivFin_update_not m x hg.2.1
    have hflt : (BitString.equivFin m x).val ^^^ 2 ^ t < 2 ^ m := xor_two_pow_lt hxlt hg.2.1
    rw [Nat.min_eq_right (le_of_lt hflt), ← hflip]
    by_cases hxc : x ⟨c, hg.1⟩ = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hbitc.mpr hxc)),
      ite_eq_left_of_eq_true _ _ (eq_true hxc)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hxc (hbitc.mp h))),
        ite_eq_right_of_eq_false _ _ (eq_false hxc)]
  | rotPi8 t =>
    refine ⟨?_, rfl⟩
    ext x
    have ht : t < m := hg
    simp only [intVecToQubits, simGateStep, applyApproxRot_apply, ht, ↓reduceDIte]
    have hxlt : (BitString.equivFin m x).val < 2 ^ m := (BitString.equivFin m x).isLt
    rw [List.getD_eq_getElem _ _ (by simp [hxlt])]
    simp only [List.getElem_map, List.getElem_range]
    have hflip : (BitString.equivFin m (Function.update x ⟨t, hg⟩ (!x ⟨t, hg⟩))).val =
        (BitString.equivFin m x).val ^^^ 2 ^ t := equivFin_update_not m x hg
    have hflt : (BitString.equivFin m x).val ^^^ 2 ^ t < 2 ^ m := xor_two_pow_lt hxlt hg
    rw [Nat.min_eq_right (le_of_lt hflt), ← hflip]
    have hbitt : (0 < ((BitString.equivFin m x).val &&& 2 ^ t)) ↔ x ⟨t, hg⟩ = true := by
      rw [nat_and_two_pow_pos_iff, testBit_equivFin m x hg]
    set p := v.getD (BitString.equivFin m x).val (0, 0)
    set p' := v.getD (BitString.equivFin m (Function.update x ⟨t, hg⟩ (!x ⟨t, hg⟩))).val (0, 0)
    cases hxt : x ⟨t, hg⟩
    · have hneg : ¬ (0 < ((BitString.equivFin m x).val &&& 2 ^ t)) := by
        rw [hbitt, hxt]; decide
      rw [ite_eq_right_of_eq_false _ _ (eq_false hneg)]
      simp only [↓reduceIte, Int.cast_sub, Int.cast_mul, Complex.ofReal_div, Complex.ofReal_sub,
        Complex.ofReal_mul]
      have hSc : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hS)
      have hDc : ((D : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hDr)
      field_simp; ring
    · have hpos : 0 < ((BitString.equivFin m x).val &&& 2 ^ t) := hbitt.mpr hxt
      rw [ite_eq_left_of_eq_true _ _ (eq_true hpos)]
      simp only [Bool.true_eq_false, ↓reduceIte, Int.cast_add, Int.cast_mul, Complex.ofReal_div,
        Complex.ofReal_add, Complex.ofReal_mul]
      have hSc : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hS)
      have hDc : ((D : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hDr)
      field_simp; ring
  | measure t =>
    refine ⟨?_, rfl⟩
    ext x
    have ht : t < m := hg
    simp only [intVecToQubits, simGateStep, projBit_apply, ht, ↓reduceDIte]
    have hxlt : (BitString.equivFin m x).val < 2 ^ m := (BitString.equivFin m x).isLt
    rw [List.getD_eq_getElem _ _ (by simp [hxlt])]
    simp only [List.getElem_map, List.getElem_range]
    have hbt : decide (0 < ((BitString.equivFin m x).val &&& 2 ^ t)) = x ⟨t, hg⟩ := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, nat_and_two_pow_pos_iff, testBit_equivFin m x hg]
    have hbk : decide (0 < (bIdx &&& 2 ^ k)) = bIdx.testBit k := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, nat_and_two_pow_pos_iff]
    rw [hbt, hbk]
    by_cases heq : x ⟨t, hg⟩ = bIdx.testBit k
    · simp [heq]
    · simp [heq]

/-- Full branch simulation via `List.foldl`. -/
@[expose] def simBranch (N : ℕ) (cInt sInt : ℤ) (bIdx : ℕ) (gs : List PDQPGate) (v₀ : List (ℤ × ℤ))
  :
    List (ℤ × ℤ) :=
  (gs.foldl (simGateStep N cInt sInt bIdx) (v₀, 0)).1

theorem intVecToQubits_foldl_simGateStep {m : ℕ} {S : ℝ} (hS : 0 < S) {D : ℕ} (hD : 0 < D)
    (cInt sInt : ℤ) (bIdx k : ℕ) (gs : List PDQPGate) (hgs : ∀ g ∈ gs, g.WellFormed m)
    (v : List (ℤ × ℤ)) (hv : v.length = 2 ^ m) :
    intVecToQubits m (S * (D : ℝ) ^ countRots gs)
        (gs.foldl (simGateStep (2 ^ m) cInt sInt bIdx) (v, k)).1 =
      evalSingleBranchApprox m ((cInt : ℝ) / D) ((sInt : ℝ) / D) gs bIdx k
        (intVecToQubits m S v) := by
  induction gs generalizing S k v with
  | nil => simp
  | cons g gs ih =>
    have hg := hgs g List.mem_cons_self
    have hrest : ∀ g' ∈ gs, g'.WellFormed m := fun g' h' => hgs g' (List.mem_cons_of_mem _ h')
    have hlen' : (simGateStep (2 ^ m) cInt sInt bIdx (v, k) g).1.length = 2 ^ m :=
      simGateStep_length _ _ _ _ _ _
    have hstep := intVecToQubits_simGateStep hS hD cInt sInt bIdx k v hv g hg
    cases g with
    | cnot c t =>
      rcases hstep with ⟨h1, h2⟩
      simp only [List.foldl_cons, countRots_cnot, evalSingleBranchApprox_cnot]
      have hst : simGateStep (2 ^ m) cInt sInt bIdx (v, k) (.cnot c t) =
          ((simGateStep (2 ^ m) cInt sInt bIdx (v, k) (.cnot c t)).1, k) :=
        Prod.ext rfl h2
      rw [hst, ih hS k hrest _ hlen', h1]
    | rotPi8 t =>
      rcases hstep with ⟨h1, h2⟩
      simp only [List.foldl_cons, countRots_rotPi8, evalSingleBranchApprox_rotPi8]
      have hst : simGateStep (2 ^ m) cInt sInt bIdx (v, k) (.rotPi8 t) =
          ((simGateStep (2 ^ m) cInt sInt bIdx (v, k) (.rotPi8 t)).1, k) :=
        Prod.ext rfl h2
      have hSD : 0 < S * (D : ℝ) := mul_pos hS (by exact_mod_cast hD)
      have hpow : S * (D : ℝ) ^ (countRots gs + 1) = (S * (D : ℝ)) * (D : ℝ) ^ countRots gs := by
        rw [pow_succ']; ring
      rw [hst, hpow, ih hSD k hrest _ hlen', h1]
    | measure t =>
      rcases hstep with ⟨h1, h2⟩
      simp only [List.foldl_cons, countRots_measure, evalSingleBranchApprox_measure]
      have hst : simGateStep (2 ^ m) cInt sInt bIdx (v, k) (.measure t) =
          ((simGateStep (2 ^ m) cInt sInt bIdx (v, k) (.measure t)).1, k + 1) :=
        Prod.ext rfl h2
      rw [hst, ih hS (k + 1) hrest _ hlen', h1]

/-! ### Part 7: Exact Integer Evaluation of `branchAcceptWeight` -/

/-- Base-`N` decoding of an integer `idx` into a list of `q` indices in `0 .. N - 1`. -/
@[expose] def decodeTuple (N q idx : ℕ) : List ℕ :=
  (List.range q).map fun j => (idx / N ^ j) % N

theorem decodeTuple_eq (N q idx : ℕ) :
    decodeTuple N q idx = (List.range q).map fun j => (idx / N ^ j) % N := rfl

private theorem decodeTuple_length (N q idx : ℕ) : (decodeTuple N q idx).length = q := by
  simp [decodeTuple]

private theorem decodeTuple_lt {N q idx : ℕ} (hN : 0 < N) {j : ℕ} (hj : j < q) :
    (decodeTuple N q idx)[j]'(by simp [decodeTuple, hj]) < N := by
  simp only [decodeTuple, List.getElem_map, List.getElem_range]
  exact Nat.mod_lt _ hN

private def tupleEquiv (N q : ℕ) (hN : 0 < N) : Fin (N ^ q) ≃ (Fin q → Fin N) where
  toFun idx j := ⟨(idx.val / N ^ j.val) % N, Nat.mod_lt _ hN⟩
  invFun f := ⟨∑ j : Fin q, (f j).val * N ^ j.val, by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Fin.sum_univ_castSucc, pow_succ]
      have h1 := ih (fun j => f j.castSucc)
      have h2 := (f (Fin.last q)).isLt
      have h3 : (f (Fin.last q)).val * N ^ q ≤ (N - 1) * N ^ q :=
        Nat.mul_le_mul_right _ (by omega)
      have hsum_eq : N ^ q + (N - 1) * N ^ q = N ^ q * N := by
        cases N with
        | zero => omega
        | succ N' => simp; ring
      exact (Nat.add_lt_add_of_lt_of_le h1 h3).trans_eq hsum_eq⟩
  left_inv idx := by
    apply Fin.ext
    dsimp only
    suffices ∀ (q a : ℕ), a < N ^ q → (∑ j : Fin q, (a / N ^ j.val % N) * N ^ j.val) = a from
      this q idx.val idx.isLt
    intro q
    induction q with
    | zero => intro a ha; simp at ha ⊢; omega
    | succ q ih =>
      intro a ha
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.mul_one, Fin.val_succ, pow_succ']
      have hdiv : ∀ j : Fin q, a / (N * N ^ j.val) = (a / N) / N ^ j.val := fun j => by
        rw [Nat.div_div_eq_div_mul]
      have hmul : (∑ j : Fin q, (a / (N * N ^ j.val) % N) * (N * N ^ j.val)) =
          N * ∑ j : Fin q, ((a / N) / N ^ j.val % N) * N ^ j.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hdiv]; ring
      rw [hmul, ih (a / N) (by rw [Nat.div_lt_iff_lt_mul hN]; rw [pow_succ] at ha; exact ha)]
      have := Nat.div_add_mod a N
      omega
  right_inv f := by
    funext j
    apply Fin.ext
    dsimp only
    suffices ∀ (q : ℕ) (f : Fin q → Fin N) (j : Fin q),
        (∑ i : Fin q, (f i).val * N ^ i.val) / N ^ j.val % N = (f j).val from
      this q f j
    intro q
    induction q with
    | zero => intro f j; exact Fin.elim0 j
    | succ q ih =>
      intro f j
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Nat.mul_one, Fin.val_succ, pow_succ']
      have hsum : (∑ i : Fin q, (f i.succ).val * (N * N ^ i.val)) =
          N * ∑ i : Fin q, (f i.succ).val * N ^ i.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [Fin.val_zero, pow_zero, Nat.div_one]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
      · simp only [Fin.val_succ, pow_succ']
        rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hN,
          Nat.div_eq_of_lt (f 0).isLt, zero_add]
        exact ih (fun i => f i.succ) j'

/-- Convert a natural number `y` to its `m`-bit little-endian `List Bool`. -/
@[expose] def natToBits (m y : ℕ) : List Bool :=
  (List.range m).map fun i => decide (0 < (y &&& 2 ^ i))

/-- Integer numerator term for one branch `v` (length `N`), scaled by `2 ^ P_div`:
computes `⌊2 ^ P_div * branchAcceptWeight A x (intVecToQubits m S v)⌋`. -/
@[expose] def branchScaledFloor (A : List Bool × List (List Bool) → Bool) (x : List Bool)
    (m N q Nq D_branch P_div : ℕ) (v : List (ℤ × ℤ)) : ℕ :=
  let weights := v.map normSqInt
  let Nb := weights.sum
  if Nb = 0 then 0
  else
    let num := ((List.range Nq).map fun idx =>
      let tup := decodeTuple N q idx
      let sampleBits := tup.map (natToBits m)
      if A (x, sampleBits) then
        ((tup.map fun y => ((weights.getD y 0 : ℕ) : ℤ)).prod).natAbs
      else 0).sum
    let den := D_branch * D_branch * Nb ^ q
    (2 ^ P_div * (Nb * num)) / den

theorem branchScaledFloor_spec (A : List Bool × List (List Bool) → Bool) (x : List Bool)
    {m q D_branch P_div : ℕ} (hD : 0 < D_branch) (v : List (ℤ × ℤ)) (hv : v.length = 2 ^ m) :
    let φ := intVecToQubits m (D_branch : ℝ) v
    let floorVal := branchScaledFloor A x m (2 ^ m) q ((2 ^ m) ^ q) D_branch P_div v
    (floorVal : ℝ) / (2 ^ P_div : ℝ) ≤ branchAcceptWeight (q := q) A x φ ∧
      branchAcceptWeight (q := q) A x φ < ((floorVal : ℝ) + 1) / (2 ^ P_div : ℝ) := by
  have hDr : (0 : ℝ) < D_branch := by exact_mod_cast hD
  have h2m : 0 < 2 ^ m := Nat.pow_pos (by norm_num)
  set φ := intVecToQubits m (D_branch : ℝ) v
  set weights := v.map normSqInt
  set Nb := weights.sum
  have hnorm_sq : ‖φ‖ ^ 2 = (Nb : ℝ) / (D_branch : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : (∑ y : Fin m → Bool, ‖φ.ofLp y‖ ^ 2) =
        ∑ i : Fin (2 ^ m), (normSqInt (v.getD i.val (0, 0)) : ℝ) / (D_branch : ℝ) ^ 2 := by
      refine Fintype.sum_equiv (BitString.equivFin m) _ _ fun y => ?_
      exact (normSqInt_eq_norm_sq _ hDr).symm
    rw [h1, ← Finset.sum_div]
    congr 1
    have hsum : (∑ i : Fin (2 ^ m), normSqInt (v.getD i.val (0, 0))) = Nb := by
      have hwlen : weights.length = 2 ^ m := by simp [weights, hv]
      have hfn : weights = List.ofFn (fun i : Fin (2 ^ m) => normSqInt (v.getD i.val (0, 0))) := by
        apply List.ext_getElem (by simp [hwlen])
        intro i hi _
        rw [hwlen] at hi
        simp only [weights, List.getElem_map, List.getElem_ofFn,
          List.getD_eq_getElem _ _ (by omega : i < v.length)]
      rw [show Nb = weights.sum from rfl, hfn, List.sum_ofFn]
    exact_mod_cast hsum
  by_cases hNb : Nb = 0
  · have hφ0 : ‖φ‖ = 0 := by
      have h0 : ‖φ‖ ^ 2 = 0 := by rw [hnorm_sq, hNb]; simp
      exact sq_eq_zero_iff.mp h0
    have hbf0 : branchScaledFloor A x m (2 ^ m) q ((2 ^ m) ^ q) D_branch P_div v = 0 := by
      simp [branchScaledFloor, weights, Nb, hNb]
    have hbw0 : branchAcceptWeight (q := q) A x φ = 0 := by simp [branchAcceptWeight_eq, hφ0]
    dsimp only
    rw [hbf0, hbw0]
    exact ⟨by norm_num, by positivity⟩
  · have hNb_pos : 0 < Nb := Nat.pos_of_ne_zero hNb
    have hφ_ne : ‖φ‖ ≠ 0 := by
      intro h0
      have : (Nb : ℝ) / (D_branch : ℝ) ^ 2 = 0 := by rw [← hnorm_sq, h0]; simp
      have : (Nb : ℝ) = 0 := (div_eq_zero_iff.mp this).resolve_right (ne_of_gt (sq_pos_of_pos hDr))
      exact hNb (by exact_mod_cast this)
    set num : ℕ := ((List.range ((2 ^ m) ^ q)).map fun idx =>
      let tup := decodeTuple (2 ^ m) q idx
      let sampleBits := tup.map (natToBits m)
      if A (x, sampleBits) then
        ((tup.map fun y => ((weights.getD y 0 : ℕ) : ℤ)).prod).natAbs
      else 0).sum
    set den : ℕ := D_branch * D_branch * Nb ^ q
    have hden_pos : 0 < den := Nat.mul_pos (Nat.mul_pos hD hD) (Nat.pow_pos hNb_pos)
    have hbf_eq : branchScaledFloor A x m (2 ^ m) q ((2 ^ m) ^ q) D_branch P_div v =
        (2 ^ P_div * (Nb * num)) / den := by
      simp [branchScaledFloor, weights, Nb, hNb, num, den]
    have hbw_eq : branchAcceptWeight (q := q) A x φ = ((Nb * num : ℕ) : ℝ) / (den : ℝ) := by
      simp only [branchAcceptWeight_eq, hφ_ne, ↓reduceIte]
      have hterm (s : Fin q → (Fin m → Bool)) :
          (∏ j : Fin q, ‖φ.ofLp (s j)‖ ^ 2 / ‖φ‖ ^ 2) =
            ((∏ j : Fin q, normSqInt (v.getD (BitString.equivFin m (s j)).val (0, 0)) : ℕ) : ℝ) /
              (Nb : ℝ) ^ q := by
        have h1 (j : Fin q) : ‖φ.ofLp (s j)‖ ^ 2 / ‖φ‖ ^ 2 =
            (normSqInt (v.getD (BitString.equivFin m (s j)).val (0, 0)) : ℝ) / (Nb : ℝ) := by
          have hφj : ‖φ.ofLp (s j)‖ ^ 2 =
              (normSqInt (v.getD (BitString.equivFin m (s j)).val (0,
                0)) : ℝ) / (D_branch : ℝ) ^ 2 :=
            (normSqInt_eq_norm_sq _ hDr).symm
          rw [hφj, hnorm_sq]
          have hD2 : (D_branch : ℝ) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hDr)
          field_simp
        simp_rw [h1, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        push_cast; rfl
      simp_rw [hterm, ← mul_div_assoc, ← Finset.sum_div]
      rw [hnorm_sq]
      have hnum_eq :
          (∑ s : Fin q → (Fin m → Bool),
            (if A (x, List.ofFn fun j => List.ofFn (s j)) then (1 : ℝ) else 0) *
              ((∏ j : Fin q, normSqInt (v.getD (BitString.equivFin m (s j)).val (0, 0)) : ℕ) : ℝ)) =
            (num : ℝ) := by
        have hlist : num = ∑ idx : Fin ((2 ^ m) ^ q),
            let tup := decodeTuple (2 ^ m) q idx.val
            if A (x, tup.map (natToBits m)) then
              ∏ j : Fin q, weights.getD (tup[j.val]'(by rw [decodeTuple_length]; exact j.isLt)) 0
            else 0 := by
          have hfn : ((List.range ((2 ^ m) ^ q)).map fun idx =>
              let tup := decodeTuple (2 ^ m) q idx
              if A (x, tup.map (natToBits m)) then
                ((tup.map fun y => ((weights.getD y 0 : ℕ) : ℤ)).prod).natAbs
              else 0) =
              List.ofFn fun idx : Fin ((2 ^ m) ^ q) =>
                let tup := decodeTuple (2 ^ m) q idx.val
                if A (x, tup.map (natToBits m)) then
                  ∏ j : Fin q, weights.getD
                    (tup[j.val]'(by rw [decodeTuple_length]; exact j.isLt)) 0
                else 0 := by
            apply List.ext_getElem (by simp)
            intro i hi _
            simp only [List.length_map, List.length_range] at hi
            simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
            split_ifs
            · set tup := decodeTuple (2 ^ m) q i
              have hprod : ((tup.map fun y => ((weights.getD y 0 : ℕ) : ℤ)).prod).natAbs =
                  (tup.map fun y => weights.getD y 0).prod := by
                have hcast : ∀ l : List ℕ,
                    (l.map fun y => ((weights.getD y 0 : ℕ) : ℤ)).prod =
                    (((l.map fun y => weights.getD y 0).prod : ℕ) : ℤ) := by
                  intro l
                  induction l with
                  | nil => simp
                  | cons y ys ih =>
                    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih,
                      Nat.cast_mul]
                rw [hcast tup, Int.natAbs_natCast]
              rw [hprod]
              have hof : (tup.map fun y => weights.getD y 0) =
                  List.ofFn fun j : Fin q => weights.getD
                    (tup[j.val]'(by rw [decodeTuple_length]; exact j.isLt)) 0 := by
                apply List.ext_getElem (by simp [tup, decodeTuple])
                intro j hj _
                simp [tup, decodeTuple]
              rw [hof, List.prod_ofFn]
            · rfl
          dsimp only [num]
          rw [hfn, List.sum_ofFn]
        rw [hlist, Nat.cast_sum]
        let eqv : Fin ((2 ^ m) ^ q) ≃ (Fin q → (Fin m → Bool)) :=
          (tupleEquiv (2 ^ m) q h2m).trans
            (Equiv.piCongrRight fun _ => (BitString.equivFin m).symm)
        refine (Fintype.sum_equiv eqv _ _ fun idx => ?_).symm
        have hbits : (decodeTuple (2 ^ m) q idx.val).map (natToBits m) =
            List.ofFn fun j : Fin q => List.ofFn (eqv idx j) := by
          apply List.ext_getElem (by simp [decodeTuple])
          intro j hj _
          simp only [List.length_map, decodeTuple_length] at hj
          simp only [List.getElem_map, List.getElem_ofFn, decodeTuple, List.getElem_range]
          have hlt : idx.val / (2 ^ m) ^ j % 2 ^ m < 2 ^ m := Nat.mod_lt _ h2m
          exact (list_ofFn_equivFin_symm hlt).symm
        have hprod_eq : (∏ j : Fin q,
            weights.getD ((decodeTuple (2 ^ m) q idx.val)[j.val]'(by
              rw [decodeTuple_length]; exact j.isLt)) 0) =
            ∏ j : Fin q, normSqInt (v.getD (BitString.equivFin m (eqv idx j)).val (0, 0)) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          have hidx : (BitString.equivFin m (eqv idx j)).val =
              (decodeTuple (2 ^ m) q idx.val)[j.val]'(by
                rw [decodeTuple_length]; exact j.isLt) := by
            simp [eqv, tupleEquiv, decodeTuple]
          rw [hidx]
          have hlt : (decodeTuple (2 ^ m) q idx.val)[j.val]'(by
              rw [decodeTuple_length]; exact j.isLt) < 2 ^ m :=
            decodeTuple_lt h2m j.isLt
          rw [List.getD_eq_getElem _ _ (by simp [weights, hv, hlt]),
            List.getD_eq_getElem _ _ (by omega : _ < v.length)]
          simp [weights]
        dsimp only
        rw [hbits, hprod_eq]
        split_ifs <;> simp
      rw [hnum_eq]
      dsimp only [den]
      push_cast
      have hD2 : (D_branch : ℝ) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hDr)
      have hNq : (Nb : ℝ) ^ q ≠ 0 := pow_ne_zero q (by exact_mod_cast hNb)
      field_simp
    dsimp only
    rw [hbf_eq, hbw_eq]
    have h2P : (0 : ℝ) < (2 ^ P_div : ℝ) := by positivity
    have hdenr : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
    have hlo : (2 ^ P_div * (Nb * num)) / den * den ≤ 2 ^ P_div * (Nb * num) :=
      Nat.div_mul_le_self _ _
    have hhi : 2 ^ P_div * (Nb * num) < ((2 ^ P_div * (Nb * num)) / den + 1) * den := by
      have := Nat.div_add_mod (2 ^ P_div * (Nb * num)) den
      have := Nat.mod_lt (2 ^ P_div * (Nb * num)) hden_pos
      nlinarith
    have hlor : (((2 ^ P_div * (Nb * num)) / den : ℕ) : ℝ) * (den : ℝ) ≤
        (2 ^ P_div : ℝ) * ((Nb * num : ℕ) : ℝ) := by exact_mod_cast hlo
    have hhir : (2 ^ P_div : ℝ) * ((Nb * num : ℕ) : ℝ) <
        ((((2 ^ P_div * (Nb * num)) / den : ℕ) : ℝ) + 1) * (den : ℝ) := by exact_mod_cast hhi
    constructor
    · rw [div_le_div_iff₀ h2P hdenr]; linarith
    · rw [div_lt_div_iff₀ hdenr h2P]; linarith

/-! ### Part 8: `PDQMA ⊆ NEXP` via Exponential Padding and `NP` Verification -/

/-- Witness type for the padded `NP` simulation of `PDQMA`:
`(cNat, sNat)` certifying `(cos(π/8), sin(π/8))` and `2^w` sign-magnitude complex amplitudes. -/
abbrev PDQMAWitness : Type := (ℕ × ℕ) × List ((Bool × ℕ) × (Bool × ℕ))

/-- Binary encoding of `PDQMAWitness`. -/
@[expose] def encPDQMAWitness : PDQMAWitness ↪ List Bool :=
  encPair (encPair encNat encNat)
    (encList (encPair (encPair encBool encNat) (encPair encBool encNat)))

theorem encPDQMAWitness_apply (w : PDQMAWitness) :
    encPDQMAWitness w =
      encPair (encPair encNat encNat)
        (encList (encPair (encPair encBool encNat) (encPair encBool encNat))) w := rfl

/-- Decoder inverse to `encPDQMAWitness`. -/
@[expose] def pdqmaWitnessDecoder : Decoder encPDQMAWitness :=
  Decoder.pair (Decoder.pair Decoder.nat Decoder.nat)
    (Decoder.list (Decoder.pair (Decoder.pair Decoder.bool Decoder.nat)
      (Decoder.pair Decoder.bool Decoder.nat)))

/-- Decode a sign-magnitude pair `(isNeg, mag)` into `ℤ`. -/
@[expose] def decodeSigned (p : Bool × ℕ) : ℤ :=
  if p.1 then -(p.2 : ℤ) else (p.2 : ℤ)

theorem decodeSigned_eq (p : Bool × ℕ) :
    decodeSigned p = if p.1 then -(p.2 : ℤ) else (p.2 : ℤ) := rfl

/-- Decode a pair of sign-magnitude coordinates into `ℤ × ℤ`. -/
@[expose] def decodeIntPair (p : (Bool × ℕ) × (Bool × ℕ)) : ℤ × ℤ :=
  (decodeSigned p.1, decodeSigned p.2)

theorem decodeIntPair_eq (p : (Bool × ℕ) × (Bool × ℕ)) :
    decodeIntPair p = (decodeSigned p.1, decodeSigned p.2) := rfl

/-- Embed a `2^w`-entry integer witness vector into `2^(w + anc)` entries (padded by `(0, 0)`). -/
@[expose] def initStateVec (N Nw : ℕ) (φVec : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  (List.range N).map fun y => if y < Nw then φVec.getD y (0, 0) else (0, 0)

theorem initStateVec_eq (N Nw : ℕ) (φVec : List (ℤ × ℤ)) :
    initStateVec N Nw φVec =
      (List.range N).map fun y => if y < Nw then φVec.getD y (0, 0) else (0, 0) := rfl

theorem length_initStateVec (N Nw : ℕ) (φVec : List (ℤ × ℤ)) :
    (initStateVec N Nw φVec).length = N := by simp [initStateVec]

theorem intVecToQubits_initStateVec {w anc : ℕ} {S : ℝ} (_hS : 0 < S)
    (φVec : List (ℤ × ℤ)) :
    intVecToQubits (w + anc) S (initStateVec (2 ^ (w + anc)) (2 ^ w) φVec) =
      witnessInitState (anc := anc) (intVecToQubits w S φVec) := by
  ext x
  simp only [intVecToQubits, initStateVec, witnessInitState_eq, embedState_apply]
  have hxlt : (BitString.equivFin (w + anc) x).val < 2 ^ (w + anc) :=
    (BitString.equivFin (w + anc) x).isLt
  rw [List.getD_eq_getElem _ _ (by simp [hxlt])]
  simp only [List.getElem_map, List.getElem_range]
  have hlow : ∀ j : Fin (w + anc),
      (∀ i : Fin w, Fin.castLEEmb (Nat.le_add_right w anc) i ≠ j) ↔ w ≤ j.val := fun j => by
    constructor
    · intro h; by_contra hlt; push Not at hlt
      exact h ⟨j.val, hlt⟩ (Fin.ext rfl)
    · intro h i hi
      subst hi
      have hi' := i.isLt
      simp only [Fin.castLEEmb_apply, Fin.val_castLE] at h
      omega
  have hlt_iff : (BitString.equivFin (w + anc) x).val < 2 ^ w ↔
      ∀ j : Fin (w + anc), w ≤ j.val → x j = false := by
    constructor
    · intro hlt j hj
      have htb := testBit_equivFin (w + anc) x j.isLt
      have h0 : (BitString.equivFin (w + anc) x).val < 2 ^ j.val :=
        lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hj)
      rw [Nat.testBit_lt_two_pow h0] at htb
      exact htb.symm
    · intro hall
      rw [BitString.val_equivFin_eq_sum]
      have hsplit : (∑ j : Fin (w + anc), (x j).toNat * 2 ^ j.val) =
          ∑ i : Fin w, (x (Fin.castLEEmb (Nat.le_add_right w anc) i)).toNat * 2 ^ i.val := by
        rw [Fin.sum_univ_add]
        have hzero : (∑ j : Fin anc, (x (Fin.natAdd w j)).toNat * 2 ^ (Fin.natAdd w j).val) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have := hall (Fin.natAdd w j) (by simp)
            simp [this]
        rw [hzero, add_zero]
        rfl
      rw [hsplit, ← BitString.val_equivFin_eq_sum]
      exact (BitString.equivFin w _).isLt
  by_cases hcond : AgreeOff (Fin.castLEEmb (Nat.le_add_right w anc)) x (fun _ => false)
  · have hlt : (BitString.equivFin (w + anc) x).val < 2 ^ w :=
      hlt_iff.mpr fun j hj => hcond j ((hlow j).mpr hj)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    have heqv : (BitString.equivFin (w + anc) x).val =
        (BitString.equivFin w (x ∘ Fin.castLEEmb (Nat.le_add_right w anc))).val := by
      rw [BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum, Fin.sum_univ_add]
      have hzero : (∑ j : Fin anc, (x (Fin.natAdd w j)).toNat * 2 ^ (Fin.natAdd w j).val) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have hnj : w ≤ (Fin.natAdd w j).val := by simp
          have := hcond (Fin.natAdd w j) ((hlow (Fin.natAdd w j)).mpr hnj)
          simp [this]
      rw [hzero, add_zero]; rfl
    rw [heqv]
  · have hge : ¬ (BitString.equivFin (w + anc) x).val < 2 ^ w := fun hlt =>
      hcond fun j hj => hlt_iff.mp hlt j ((hlow j).mp hj)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hge), ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    simp

/-- Polynomial-time check on a padded instance `u` and witness `b` for a `PDQPVerifier`. -/
@[expose] def pdqmaPaddedCheck (V : PDQPVerifier) (p : List Bool × PDQMAWitness) : Bool :=
  let u := p.1
  let b := p.2
  let x := unframe u
  let n := x.length
  let w := V.witnessLength n
  let m := V.width n
  let q := V.samples n
  let gs := V.gates x
  let T := gs.length
  let M := countMeasures gs
  let R := countRots gs
  let P := m + T + q + 30
  let P_div := T + 10
  let D := 2 ^ P
  let N_pow := 2 ^ m
  let Nw_pow := 2 ^ w
  let Nm_pow := 2 ^ M
  let Nq_pow := N_pow ^ q
  if decide (N_pow ≤ u.length) && decide (Nm_pow ≤ u.length) && decide (Nq_pow ≤ u.length) then
    let N := min u.length N_pow
    let Nw := min u.length Nw_pow
    let Nm := min u.length Nm_pow
    let Nq := min u.length Nq_pow
    let cNat := b.1.1
    let sNat := b.1.2
    let rawVec := b.2
    let φVec := rawVec.map decodeIntPair
    let N0 := (φVec.map normSqInt).sum
    let D2 := D * D
    let maxCoord := 2 * D
    let coordsOk := φVec.all fun z => decide (z.1.natAbs ≤ maxCoord ∧ z.2.natAbs ≤ maxCoord)
    let normOk := decide (N0 ≤ D2 + 8 * Nw_pow * D) && decide (D2 ≤ N0 + 8 * Nw_pow * D)
    if checkTrigCert D cNat sNat && decide (rawVec.length = Nw) && coordsOk && normOk then
      let v0 := initStateVec N Nw φVec
      let D_branch := 2 ^ (P * (1 + R))
      let totalScaled := ((List.range Nm).map fun bIdx =>
        let vFinal := simBranch N (cNat : ℤ) (sNat : ℤ) bIdx gs v0
        branchScaledFloor V.accept x m N q Nq D_branch P_div vFinal).sum
      decide (2 ^ P_div ≤ 2 * totalScaled)
    else false
  else false

/-! #### Polynomial-Time Certificates for `pdqmaPaddedCheck` -/

private theorem computableInPolyTime_decodeSigned :
    ComputableInPolyTime decodeSigned (encPair encBool encNat) encIntBin :=
  intBin_signMagnitude

private theorem computableInPolyTime_decodeIntPair :
    ComputableInPolyTime decodeIntPair
      (encPair (encPair encBool encNat) (encPair encBool encNat))
      (encPair encIntBin encIntBin) :=
  (computableInPolyTime_decodeSigned.comp (fst _ _)).prod
    (computableInPolyTime_decodeSigned.comp (snd _ _))

private theorem computableInPolyTime_normSqInt :
    ComputableInPolyTime normSqInt (encPair encIntBin encIntBin) encNat := by
  have ha : ComputableInPolyTime (fun p : ℤ × ℤ => p.1.natAbs)
      (encPair encIntBin encIntBin) encNat := intBin_natAbs.comp (fst _ _)
  have hb : ComputableInPolyTime (fun p : ℤ × ℤ => p.2.natAbs)
      (encPair encIntBin encIntBin) encNat := intBin_natAbs.comp (snd _ _)
  exact binary_add' (binary_mul.comp (ha.prod ha)) (binary_mul.comp (hb.prod hb))

private theorem computableInPolyTime_pdqpgate_aux :
    ComputableInPolyTime encPDQPGateAux encPDQPGate
      (encPair encUnary (encPair encUnary encUnary)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_pdqpgate_tag :
    ComputableInPolyTime (fun g : PDQPGate => (encPDQPGateAux g).1) encPDQPGate encUnary :=
  (fst encUnary (encPair encUnary encUnary)).comp computableInPolyTime_pdqpgate_aux

private theorem computableInPolyTime_pdqpgate_arg1 :
    ComputableInPolyTime (fun g : PDQPGate => (encPDQPGateAux g).2.1) encPDQPGate encUnary :=
  ((fst encUnary encUnary).comp (snd encUnary (encPair encUnary encUnary))).comp
    computableInPolyTime_pdqpgate_aux

private theorem computableInPolyTime_pdqpgate_arg2 :
    ComputableInPolyTime (fun g : PDQPGate => (encPDQPGateAux g).2.2) encPDQPGate encUnary :=
  ((snd encUnary encUnary).comp (snd encUnary (encPair encUnary encUnary))).comp
    computableInPolyTime_pdqpgate_aux

theorem computableInPolyTime_countMeasures :
    ComputableInPolyTime countMeasures (encList encPDQPGate) encUnary := by
  have heq (gs : List PDQPGate) :
      countMeasures gs = gs.countP (fun g => decide ((encPDQPGateAux g).1 = 2)) := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      cases g <;> simp [encPDQPGateAux_cnot, encPDQPGateAux_rotPi8, encPDQPGateAux_measure, ih]
  have htest : ComputableInPolyTime
      (fun p : List PDQPGate × PDQPGate => decide ((encPDQPGateAux p.2).1 = 2))
      (encPair (encList encPDQPGate) encPDQPGate) encBool := by
    have h1 := computableInPolyTime_pdqpgate_tag.comp (snd (encList encPDQPGate) encPDQPGate)
    exact decide_eq' h1 (const 2)
  have hc := countPWithInput (test := fun (_ : List PDQPGate) (g : PDQPGate) =>
    decide ((encPDQPGateAux g).1 = 2)) id' htest
  exact hc.of_enc_eq fun gs => congrArg encUnary (heq gs)

theorem computableInPolyTime_countRots :
    ComputableInPolyTime countRots (encList encPDQPGate) encUnary := by
  have heq (gs : List PDQPGate) :
      countRots gs = gs.countP (fun g => decide ((encPDQPGateAux g).1 = 1)) := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      cases g <;> simp [encPDQPGateAux_cnot, encPDQPGateAux_rotPi8, encPDQPGateAux_measure, ih]
  have htest : ComputableInPolyTime
      (fun p : List PDQPGate × PDQPGate => decide ((encPDQPGateAux p.2).1 = 1))
      (encPair (encList encPDQPGate) encPDQPGate) encBool := by
    have h1 := computableInPolyTime_pdqpgate_tag.comp (snd (encList encPDQPGate) encPDQPGate)
    exact decide_eq' h1 (const 1)
  have hc := countPWithInput (test := fun (_ : List PDQPGate) (g : PDQPGate) =>
    decide ((encPDQPGateAux g).1 = 1)) id' htest
  exact hc.of_enc_eq fun gs => congrArg encUnary (heq gs)

private theorem computableInPolyTime_checkTrigCert :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => checkTrigCert p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encNat) encBool := by
  have hD : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1)
      (encPair (encPair encNat encNat) encNat) encNat := (fst encNat encNat).comp (fst _ _)
  have hc : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2)
      (encPair (encPair encNat encNat) encNat) encNat := (snd encNat encNat).comp (fst _ _)
  have hs : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2)
      (encPair (encPair encNat encNat) encNat) encNat := snd _ _
  have hD2 := binary_mul.comp (hD.prod hD)
  have hD3 := binary_mul.comp (hD2.prod hD)
  have hD4 := binary_mul.comp (hD2.prod hD2)
  have hc2 := binary_mul.comp (hc.prod hc)
  have hs2 := binary_mul.comp (hs.prod hs)
  have h2c2 := binary_mul.comp ((const 2).prod hc2)
  have hdiff := binary_sub' h2c2 hD2
  have hlhs := binary_mul.comp ((const 2).prod (binary_mul.comp (hdiff.prod hdiff)))
  have h16D3 := binary_mul.comp ((const 16).prod hD3)
  have h4D := binary_mul.comp ((const 4).prod hD)
  have hcs2 := binary_add' hc2 hs2
  rw [show (fun p : (ℕ × ℕ) × ℕ => checkTrigCert p.1.1 p.1.2 p.2) = fun p =>
    let D := p.1.1; let cNat := p.1.2; let sNat := p.2
    let D2 := D * D; let D3 := D2 * D; let D4 := D2 * D2
    let c2 := cNat * cNat; let s2 := sNat * sNat; let lhs := 2 * ((2 * c2 - D2) * (2 * c2 - D2))
    decide (0 < sNat) && decide (sNat < cNat) && decide (cNat < D) && decide (D2 < 2 * c2) &&
      decide (lhs ≤ D4 + 16 * D3) && decide (D4 ≤ lhs + 16 * D3) &&
      decide (c2 + s2 ≤ D2 + 4 * D) && decide (D2 ≤ c2 + s2 + 4 * D) from
    funext fun p => checkTrigCert_eq p.1.1 p.1.2 p.2]
  exact bool_and'
    (bool_and'
      (bool_and'
        (bool_and'
          (bool_and'
            (bool_and'
              (bool_and' (binary_lt' (const 0) hs) (binary_lt' hs hc))
              (binary_lt' hc hD))
            (binary_lt' hD2 h2c2))
          (binary_le' hlhs (binary_add' hD4 h16D3)))
        (binary_le' hD4 (binary_add' hlhs h16D3)))
      (binary_le' hcs2 (binary_add' hD2 h4D)))
    (binary_le' hD2 (binary_add' hcs2 h4D))

private abbrev SimPar : Type := (ℕ × (ℤ × ℤ)) × ℕ

private def encSimPar : SimPar ↪ List Bool :=
  encPair (encPair encUnary (encPair encIntBin encIntBin)) encNat

private abbrev SimState : Type := List (ℤ × ℤ) × ℕ

private def encSimState : SimState ↪ List Bool :=
  encPair (encList (encPair encIntBin encIntBin)) encUnary

private theorem computableInPolyTime_simGateStep :
    ComputableInPolyTime
      (fun p : (SimPar × SimState) × PDQPGate =>
        simGateStep p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair encSimPar encSimState) encPDQPGate) encSimState := by
  let encAll := encPair (encPair encSimPar encSimState) encPDQPGate
  have hN : ComputableInPolyTime (fun p : (SimPar × SimState) × PDQPGate => p.1.1.1.1)
      encAll encUnary := (fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hcInt : ComputableInPolyTime (fun p : (SimPar × SimState) × PDQPGate => p.1.1.1.2.1)
      encAll encIntBin :=
    (fst _ _).comp ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  have hsInt : ComputableInPolyTime (fun p : (SimPar × SimState) × PDQPGate => p.1.1.1.2.2)
      encAll encIntBin :=
    (snd _ _).comp ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  have hbIdx : ComputableInPolyTime (fun p : (SimPar × SimState) × PDQPGate => p.1.1.2)
      encAll encNat := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hv : ComputableInPolyTime (fun p : (SimPar × SimState) × PDQPGate => p.1.2.1)
      encAll (encList (encPair encIntBin encIntBin)) := (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hk : ComputableInPolyTime (fun p : (SimPar × SimState) × PDQPGate => p.1.2.2)
      encAll encUnary := (snd _ _).comp ((snd _ _).comp (fst _ _))
  have htag : ComputableInPolyTime
      (fun p : (SimPar × SimState) × PDQPGate => (encPDQPGateAux p.2).1) encAll encUnary :=
    computableInPolyTime_pdqpgate_tag.comp (snd _ _)
  have harg1 : ComputableInPolyTime
      (fun p : (SimPar × SimState) × PDQPGate => (encPDQPGateAux p.2).2.1) encAll encUnary :=
    computableInPolyTime_pdqpgate_arg1.comp (snd _ _)
  have harg2 : ComputableInPolyTime
      (fun p : (SimPar × SimState) × PDQPGate => (encPDQPGateAux p.2).2.2) encAll encUnary :=
    computableInPolyTime_pdqpgate_arg2.comp (snd _ _)
  have hyU : ComputableInPolyTime (fun q : ((SimPar × SimState) × PDQPGate) × ℕ => q.2)
      (encPair encAll encUnary) encUnary := snd encAll encUnary
  have hyB : ComputableInPolyTime (fun q : ((SimPar × SimState) × PDQPGate) × ℕ => q.2)
      (encPair encAll encUnary) encNat := unary_to_binary.comp hyU
  have hN' := hN.comp (fst encAll encUnary)
  have hcInt' := hcInt.comp (fst encAll encUnary)
  have hsInt' := hsInt.comp (fst encAll encUnary)
  have hbIdx' := hbIdx.comp (fst encAll encUnary)
  have hv' := hv.comp (fst encAll encUnary)
  have hk' := hk.comp (fst encAll encUnary)
  have harg1' := harg1.comp (fst encAll encUnary)
  have harg2' := harg2.comp (fst encAll encUnary)
  have hbit1 : ComputableInPolyTime
      (fun q : ((SimPar × SimState) × PDQPGate) × ℕ =>
        decide (0 < (q.2 &&& 2 ^ (encPDQPGateAux q.1.2).2.1)))
      (encPair encAll encUnary) encBool :=
    binary_pos.comp (binary_and' hyB (binary_two_pow.comp harg1'))
  have hflip1 : ComputableInPolyTime
      (fun q : ((SimPar × SimState) × PDQPGate) × ℕ =>
        min q.1.1.1.1.1 (q.2 ^^^ 2 ^ (encPDQPGateAux q.1.2).2.1))
      (encPair encAll encUnary) encUnary :=
    binary_min_unary' hN' (binary_xor' hyB (binary_two_pow.comp harg1'))
  have hflip2 : ComputableInPolyTime
      (fun q : ((SimPar × SimState) × PDQPGate) × ℕ =>
        min q.1.1.1.1.1 (q.2 ^^^ 2 ^ (encPDQPGateAux q.1.2).2.2))
      (encPair encAll encUnary) encUnary :=
    binary_min_unary' hN' (binary_xor' hyB (binary_two_pow.comp harg2'))
  have hvy := listGetDWithInput hv' hyU (0, 0)
  have hvf1 := listGetDWithInput hv' hflip1 (0, 0)
  have hvf2 := listGetDWithInput hv' hflip2 (0, 0)
  have hstepCNOT : ComputableInPolyTime
      (fun p : (SimPar × SimState) × PDQPGate =>
        ((List.range p.1.1.1.1).map fun y =>
          if 0 < (y &&& 2 ^ (encPDQPGateAux p.2).2.1) then
            p.1.2.1.getD (min p.1.1.1.1 (y ^^^ 2 ^ (encPDQPGateAux p.2).2.2)) (0, 0)
          else p.1.2.1.getD y (0, 0), p.1.2.2)) encAll encSimState := by
    have hbody := hbit1.ite' hvf2 hvy
    have hmap := mapWithInput
      (f := fun p y =>
        if decide (0 < (y &&& 2 ^ (encPDQPGateAux p.2).2.1)) = true then
          p.1.2.1.getD (min p.1.1.1.1 (y ^^^ 2 ^ (encPDQPGateAux p.2).2.2)) (0, 0)
        else p.1.2.1.getD y (0, 0)) (range.comp hN) hbody
    exact (hmap.prod hk).of_enc_eq fun p =>
      congrArg encSimState (Prod.ext (List.map_congr_left fun y _ => by simp) rfl)
  have hp1 := (fst encIntBin encIntBin).comp hvy
  have hp2 := (snd encIntBin encIntBin).comp hvy
  have hp1' := (fst encIntBin encIntBin).comp hvf1
  have hp2' := (snd encIntBin encIntBin).comp hvf1
  have hrotTrue := (intBin_add' (intBin_mul' hsInt' hp1') (intBin_mul' hcInt' hp1)).prod
    (intBin_add' (intBin_mul' hsInt' hp2') (intBin_mul' hcInt' hp2))
  have hrotFalse := (intBin_sub' (intBin_mul' hcInt' hp1) (intBin_mul' hsInt' hp1')).prod
    (intBin_sub' (intBin_mul' hcInt' hp2) (intBin_mul' hsInt' hp2'))
  have hstepRot : ComputableInPolyTime
      (fun p : (SimPar × SimState) × PDQPGate =>
        ((List.range p.1.1.1.1).map fun y =>
          let z := p.1.2.1.getD y (0, 0)
          let z' := p.1.2.1.getD (min p.1.1.1.1 (y ^^^ 2 ^ (encPDQPGateAux p.2).2.1)) (0, 0)
          if 0 < (y &&& 2 ^ (encPDQPGateAux p.2).2.1) then
            (p.1.1.1.2.2 * z'.1 + p.1.1.1.2.1 * z.1, p.1.1.1.2.2 * z'.2 + p.1.1.1.2.1 * z.2)
          else
            (p.1.1.1.2.1 * z.1 - p.1.1.1.2.2 * z'.1, p.1.1.1.2.1 * z.2 - p.1.1.1.2.2 * z'.2),
          p.1.2.2)) encAll encSimState := by
    have hbody := hbit1.ite' hrotTrue hrotFalse
    have hmap := mapWithInput
      (f := fun p y =>
        let z := p.1.2.1.getD y (0, 0)
        let z' := p.1.2.1.getD (min p.1.1.1.1 (y ^^^ 2 ^ (encPDQPGateAux p.2).2.1)) (0, 0)
        if decide (0 < (y &&& 2 ^ (encPDQPGateAux p.2).2.1)) = true then
          (p.1.1.1.2.2 * z'.1 + p.1.1.1.2.1 * z.1, p.1.1.1.2.2 * z'.2 + p.1.1.1.2.1 * z.2)
        else
          (p.1.1.1.2.1 * z.1 - p.1.1.1.2.2 * z'.1, p.1.1.1.2.1 * z.2 - p.1.1.1.2.2 * z'.2))
      (range.comp hN) hbody
    exact (hmap.prod hk).of_enc_eq fun p =>
      congrArg encSimState (Prod.ext (List.map_congr_left fun y _ => by simp) rfl)
  have hbitk : ComputableInPolyTime
      (fun q : ((SimPar × SimState) × PDQPGate) × ℕ =>
        decide (0 < (q.1.1.1.2 &&& 2 ^ q.1.1.2.2))) (encPair encAll encUnary) encBool :=
    binary_pos.comp (binary_and' hbIdx' (binary_two_pow.comp hk'))
  have hstepMeas : ComputableInPolyTime
      (fun p : (SimPar × SimState) × PDQPGate =>
        ((List.range p.1.1.1.1).map fun y =>
          if decide (0 < (y &&& 2 ^ (encPDQPGateAux p.2).2.1)) ==
              decide (0 < (p.1.1.2 &&& 2 ^ p.1.2.2)) then
            p.1.2.1.getD y (0, 0)
          else (0, 0), p.1.2.2 + 1)) encAll encSimState := by
    have hk1 : ComputableInPolyTime (fun p : (SimPar × SimState) × PDQPGate => p.1.2.2 + 1)
        encAll encUnary := unary_add' hk (const 1)
    exact (mapWithInput (range.comp hN) ((hbit1.beq hbitk).ite' hvy (const (0, 0)))).prod hk1
  have hcomb := (decide_eq' htag (const 0)).ite' hstepCNOT
    ((decide_eq' htag (const 1)).ite' hstepRot hstepMeas)
  refine hcomb.of_enc_eq fun ⟨⟨par, st⟩, g⟩ => congrArg encSimState ?_
  cases g with
  | cnot c t => simp [simGateStep, encPDQPGateAux_cnot]
  | rotPi8 t => simp [simGateStep, encPDQPGateAux_rotPi8]
  | measure t =>
    apply Prod.ext _ rfl
    simp only [simGateStep]

private theorem length_encPair_intBin_le (z : ℤ × ℤ) {B : ℕ}
    (h1 : z.1.natAbs.size ≤ B) (h2 : z.2.natAbs.size ≤ B) :
    (encPair encIntBin encIntBin z).length ≤ 3 * B + 4 := by
  simp only [encPair_apply, List.length_append, length_frame, length_encIntBin]
  omega

private theorem simGateStep_size_bound (N : ℕ) (cInt sInt : ℤ) (bIdx : ℕ)
    (st : List (ℤ × ℤ) × ℕ) (g : PDQPGate) {B Bc : ℕ}
    (hB : ∀ z ∈ st.1, z.1.natAbs.size ≤ B ∧ z.2.natAbs.size ≤ B)
    (hc : cInt.natAbs.size ≤ Bc) (hs : sInt.natAbs.size ≤ Bc) :
    ∀ z ∈ (simGateStep N cInt sInt bIdx st g).1,
      z.1.natAbs.size ≤ B + Bc + 1 ∧ z.2.natAbs.size ≤ B + Bc + 1 := by
  have hgetD (i : ℕ) : (st.1.getD i (0, 0)).1.natAbs.size ≤ B ∧
      (st.1.getD i (0, 0)).2.natAbs.size ≤ B := by
    by_cases hi : i < st.1.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact hB _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
      simp
  cases g with
  | cnot c t =>
    intro z hz
    simp only [simGateStep, List.mem_map, List.mem_range] at hz
    rcases hz with ⟨y, -, rfl⟩
    split_ifs
    · have := hgetD (min N (y ^^^ 2 ^ t)); omega
    · have := hgetD y; omega
  | measure t =>
    intro z hz
    simp only [simGateStep, List.mem_map, List.mem_range] at hz
    rcases hz with ⟨y, -, rfl⟩
    split_ifs
    · have := hgetD y; omega
    · simp
  | rotPi8 t =>
    intro z hz
    simp only [simGateStep, List.mem_map, List.mem_range] at hz
    rcases hz with ⟨y, -, rfl⟩
    have hp := hgetD y
    have hp' := hgetD (min N (y ^^^ 2 ^ t))
    split_ifs
    · constructor
      · have h1 := Int.size_natAbs_add_le (sInt * (st.1.getD (min N (y ^^^ 2 ^ t)) (0, 0)).1)
          (cInt * (st.1.getD y (0, 0)).1)
        have h2 := Int.size_natAbs_mul_le sInt (st.1.getD (min N (y ^^^ 2 ^ t)) (0, 0)).1
        have h3 := Int.size_natAbs_mul_le cInt (st.1.getD y (0, 0)).1
        have hle1 : (sInt * (st.1.getD (min N (y ^^^ 2 ^ t)) (0, 0)).1).natAbs.size ≤ B + Bc := by
          have := hp'.1; omega
        have hle2 : (cInt * (st.1.getD y (0, 0)).1).natAbs.size ≤ B + Bc := by
          have := hp.1; omega
        exact h1.trans (Nat.add_le_add_right (max_le hle1 hle2) 1)
      · have h1 := Int.size_natAbs_add_le (sInt * (st.1.getD (min N (y ^^^ 2 ^ t)) (0, 0)).2)
          (cInt * (st.1.getD y (0, 0)).2)
        have h2 := Int.size_natAbs_mul_le sInt (st.1.getD (min N (y ^^^ 2 ^ t)) (0, 0)).2
        have h3 := Int.size_natAbs_mul_le cInt (st.1.getD y (0, 0)).2
        have hle1 : (sInt * (st.1.getD (min N (y ^^^ 2 ^ t)) (0, 0)).2).natAbs.size ≤ B + Bc := by
          have := hp'.2; omega
        have hle2 : (cInt * (st.1.getD y (0, 0)).2).natAbs.size ≤ B + Bc := by
          have := hp.2; omega
        exact h1.trans (Nat.add_le_add_right (max_le hle1 hle2) 1)
    · constructor
      · have h1 := Int.size_natAbs_sub_le (cInt * (st.1.getD y (0, 0)).1)
          (sInt * (st.1.getD (min N (y ^^^ 2 ^ t)) (0, 0)).1)
        have h2 := Int.size_natAbs_mul_le cInt (st.1.getD y (0, 0)).1
        have h3 := Int.size_natAbs_mul_le sInt (st.1.getD (min N (y ^^^ 2 ^ t)) (0, 0)).1
        have hle1 : (cInt * (st.1.getD y (0, 0)).1).natAbs.size ≤ B + Bc := by
          have := hp.1; omega
        have hle2 : (sInt * (st.1.getD (min N (y ^^^ 2 ^ t)) (0, 0)).1).natAbs.size ≤ B + Bc := by
          have := hp'.1; omega
        exact h1.trans (Nat.add_le_add_right (max_le hle1 hle2) 1)
      · have h1 := Int.size_natAbs_sub_le (cInt * (st.1.getD y (0, 0)).2)
          (sInt * (st.1.getD (min N (y ^^^ 2 ^ t)) (0, 0)).2)
        have h2 := Int.size_natAbs_mul_le cInt (st.1.getD y (0, 0)).2
        have h3 := Int.size_natAbs_mul_le sInt (st.1.getD (min N (y ^^^ 2 ^ t)) (0, 0)).2
        have hle1 : (cInt * (st.1.getD y (0, 0)).2).natAbs.size ≤ B + Bc := by
          have := hp.2; omega
        have hle2 : (sInt * (st.1.getD (min N (y ^^^ 2 ^ t)) (0, 0)).2).natAbs.size ≤ B + Bc := by
          have := hp'.2; omega
        exact h1.trans (Nat.add_le_add_right (max_le hle1 hle2) 1)

private abbrev BranchInput : Type :=
  ((ℕ × (ℤ × ℤ)) × (List PDQPGate × List (ℤ × ℤ))) × ℕ

private def encBranchInput : BranchInput ↪ List Bool :=
  encPair
    (encPair (encPair encUnary (encPair encIntBin encIntBin))
      (encPair (encList encPDQPGate) (encList (encPair encIntBin encIntBin))))
    encNat

private theorem computableInPolyTime_simBranch :
    ComputableInPolyTime
      (fun inp : BranchInput =>
        simBranch inp.1.1.1 inp.1.1.2.1 inp.1.1.2.2 inp.2 inp.1.2.1 inp.1.2.2)
      encBranchInput (encList (encPair encIntBin encIntBin)) := by
  let par : BranchInput → SimPar := fun inp => (inp.1.1, inp.2)
  let list : BranchInput → List PDQPGate := fun inp => inp.1.2.1
  let init : BranchInput → SimState := fun inp => (inp.1.2.2, 0)
  have hpar : ComputableInPolyTime par encBranchInput encSimPar :=
    ((fst _ _).comp (fst _ _)).prod (snd _ _)
  have hlist : ComputableInPolyTime list encBranchInput (encList encPDQPGate) :=
    (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hinit : ComputableInPolyTime init encBranchInput encSimState :=
    ((snd _ _).comp ((snd _ _).comp (fst _ _))).prod (const 0)
  let inv : BranchInput → List PDQPGate → SimState → Prop := fun inp consumed st =>
    let L := (encBranchInput inp).length
    st.1.length ≤ L ∧ st.2 ≤ consumed.length ∧
      ∀ z ∈ st.1, z.1.natAbs.size ≤ L + consumed.length * (L + 1) ∧
        z.2.natAbs.size ≤ L + consumed.length * (L + 1)
  let encIn1 := encPair (encPair encUnary (encPair encIntBin encIntBin))
    (encPair (encList encPDQPGate) (encList (encPair encIntBin encIntBin)))
  let encIn11 := encPair encUnary (encPair encIntBin encIntBin)
  let encIn12 := encPair (encList encPDQPGate) (encList (encPair encIntBin encIntBin))
  have hlen_c (inp : BranchInput) :
      inp.1.1.2.1.natAbs.size ≤ (encBranchInput inp).length := by
    have h1 := length_le_encPair_left encIn1 encNat inp
    have h2 := length_le_encPair_left encIn11 encIn12 inp.1
    have h3 := length_le_encPair_right encUnary (encPair encIntBin encIntBin) inp.1.1
    have h4 := length_le_encPair_left encIntBin encIntBin inp.1.1.2
    rw [length_encIntBin] at h4; exact le_trans (by omega)
      (le_trans h4 (le_trans h3 (le_trans h2 h1)))
  have hlen_s (inp : BranchInput) :
      inp.1.1.2.2.natAbs.size ≤ (encBranchInput inp).length := by
    have h1 := length_le_encPair_left encIn1 encNat inp
    have h2 := length_le_encPair_left encIn11 encIn12 inp.1
    have h3 := length_le_encPair_right encUnary (encPair encIntBin encIntBin) inp.1.1
    have h4 := length_le_encPair_right encIntBin encIntBin inp.1.1.2
    rw [length_encIntBin] at h4; exact le_trans (by omega)
      (le_trans h4 (le_trans h3 (le_trans h2 h1)))
  have hlen_N (inp : BranchInput) : inp.1.1.1 ≤ (encBranchInput inp).length := by
    have h1 := length_le_encPair_left encIn1 encNat inp
    have h2 := length_le_encPair_left encIn11 encIn12 inp.1
    have h3 := length_le_encPair_left encUnary (encPair encIntBin encIntBin) inp.1.1
    simp only [encUnary_apply, List.length_replicate] at h3
    exact le_trans h3 (le_trans h2 h1)
  have hlen_gs (inp : BranchInput) : inp.1.2.1.length ≤ (encBranchInput inp).length := by
    have h1 := length_le_encPair_left encIn1 encNat inp
    have h2 := length_le_encPair_right encIn11 encIn12 inp.1
    have h3 := length_le_encPair_left (encList encPDQPGate)
      (encList (encPair encIntBin encIntBin)) inp.1.2
    have h4 := length_le_length_encList encPDQPGate inp.1.2.1
    exact le_trans h4 (le_trans h3 (le_trans h2 h1))
  have hbase : ∀ inp, inv inp [] (init inp) := by
    intro inp
    refine ⟨?_, by simp [init], ?_⟩
    · have h1 := length_le_encPair_left encIn1 encNat inp
      have h2 := length_le_encPair_right encIn11 encIn12 inp.1
      have h3 := length_le_encPair_right (encList encPDQPGate)
        (encList (encPair encIntBin encIntBin)) inp.1.2
      have h4 := length_le_length_encList (encPair encIntBin encIntBin) inp.1.2.2
      exact le_trans h4 (le_trans h3 (le_trans h2 h1))
    · intro z hz
      dsimp only [init] at hz
      have h1 := length_le_encPair_left encIn1 encNat inp
      have h2 := length_le_encPair_right encIn11 encIn12 inp.1
      have h3 := length_le_encPair_right (encList encPDQPGate)
        (encList (encPair encIntBin encIntBin)) inp.1.2
      have h4 := length_le_encList_of_mem (encPair encIntBin encIntBin) hz
      have h5 := length_le_encPair_left encIntBin encIntBin z
      have h6 := length_le_encPair_right encIntBin encIntBin z
      rw [length_encIntBin] at h5 h6
      simp only [List.length_nil, zero_mul, add_zero]
      have h321 : (encList (encPair encIntBin encIntBin) inp.1.2.2).length ≤
          (encBranchInput inp).length := le_trans h3 (le_trans h2 h1)
      omega
  have hpreserve : ∀ inp consumed st g, consumed ++ [g] <+: list inp →
      inv inp consumed st →
      inv inp (consumed ++ [g]) (simGateStep inp.1.1.1 inp.1.1.2.1 inp.1.1.2.2 inp.2 st g) := by
    intro inp consumed st g _ ⟨_, hk, hz⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [simGateStep_length]; exact hlen_N inp
    · cases g <;> simp [simGateStep] <;> omega
    · intro z hzm
      have hstep := simGateStep_size_bound inp.1.1.1 inp.1.1.2.1 inp.1.1.2.2 inp.2 st g hz
        (hlen_c inp) (hlen_s inp) z hzm
      simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
      omega
  let size : BranchInput → ℕ := fun inp =>
    let L := (encBranchInput inp).length
    2 * (L * (2 * (3 * (L + L * (L + 1)) + 4) + 1)) + 1 + L
  have hsize : PolyBounded (fun inp => (encBranchInput inp).length) size := by
    have hL : PolyBounded (fun inp : BranchInput => (encBranchInput inp).length)
        (fun inp => (encBranchInput inp).length) := .self
    have hinner := (((PolyBounded.const 3).mul (hL.add (hL.mul (hL.add (.const 1))))).add
      (.const 4))
    exact (((PolyBounded.const 2).mul (hL.mul (((PolyBounded.const 2).mul hinner).add
      (.const 1)))).add (.const 1)).add hL
  have hbound : ∀ inp consumed st, consumed <+: list inp → inv inp consumed st →
      (encSimState st).length ≤ size inp := by
    intro inp consumed st hpre ⟨hlen, hk, hz⟩
    set L := (encBranchInput inp).length
    have hcL : consumed.length ≤ L := hpre.length_le.trans (hlen_gs inp)
    have hlist_len : (encList (encPair encIntBin encIntBin) st.1).length ≤
        L * (2 * (3 * (L + L * (L + 1)) + 4) + 1) := by
      have hle := length_encList_le (encPair encIntBin encIntBin) st.1
        (b := 3 * (L + L * (L + 1)) + 4) (fun z hzm => by
          have ⟨h1, h2⟩ := hz z hzm
          have hc1 : consumed.length * (L + 1) ≤ L * (L + 1) :=
            Nat.mul_le_mul_right _ hcL
          exact length_encPair_intBin_le z (by omega) (by omega))
      exact hle.trans (Nat.mul_le_mul_right _ hlen)
    have hst2 : st.2 ≤ L := hk.trans hcL
    simp only [encSimState, encPair_apply, List.length_append, length_frame, encUnary_apply,
      List.length_replicate, size]
    dsimp only [L] at hlist_len hst2
    omega
  have hfold := (foldlWith_spec (encA := encPDQPGate)
    (step := fun (par : SimPar) (st : SimState) (g : PDQPGate) =>
      simGateStep par.1.1 par.1.2.1 par.1.2.2 par.2 st g)
    hpar hlist hinit computableInPolyTime_simGateStep inv hbase hpreserve hsize hbound).1
  exact (fst _ _).comp hfold

private theorem computableInPolyTime_decodeTuple :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decodeTuple p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encUnary) encNat) (encList encNat) := by
  let encIn := encPair (encPair encNat encUnary) encNat
  have hN : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encIn encNat :=
    (fst _ _).comp (fst _ _)
  have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encIn encUnary :=
    (snd _ _).comp (fst _ _)
  have hidx : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encIn encNat := snd _ _
  have hstep : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × ℕ => (r.1.2 / r.1.1.1 ^ r.2) % r.1.1.1)
      (encPair encIn encUnary) encNat :=
    binary_mod'
      (binary_div' (hidx.comp (fst encIn encUnary))
        (binary_pow' (hN.comp (fst encIn encUnary)) (snd encIn encUnary)))
      (hN.comp (fst encIn encUnary))
  exact mapWithInput (range.comp hq) hstep

private theorem computableInPolyTime_natToBits :
    ComputableInPolyTime (fun p : ℕ × ℕ => natToBits p.1 p.2)
      (encPair encUnary encNat) encBits := by
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encNat) encUnary :=
    fst _ _
  have hy : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encNat) encNat :=
    snd _ _
  have hlist : ComputableInPolyTime (fun p : ℕ × ℕ => natToBits p.1 p.2)
      (encPair encUnary encNat) (encList encBool) :=
    mapWithInput (range.comp hm)
      (binary_pos.comp (binary_and' (hy.comp (fst _ _)) (binary_two_pow.comp (snd _ _))))
  exact (bits_encList_polyTime encBool).2.comp hlist

private theorem computableInPolyTime_branchScaledFloor
    (A : List Bool × List (List Bool) → Bool)
    (hA : ComputableInPolyTime A (encPair encBits (encList encBits)) encBool) :
    ComputableInPolyTime
      (fun p : ((List Bool × (ℕ × ℕ × ℕ × ℕ)) × (ℕ × ℕ)) × List (ℤ × ℤ) =>
        branchScaledFloor A p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2.1 p.1.1.2.2.2.2
          p.1.2.1 p.1.2.2 p.2)
      (encPair
        (encPair
          (encPair encBits (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
          (encPair encNat encUnary))
        (encList (encPair encIntBin encIntBin))) encNat := by
  let encTuple := encPair encUnary (encPair encUnary (encPair encUnary encUnary))
  let encCore := encPair encBits encTuple
  let encMeta := encPair encCore (encPair encNat encUnary)
  let encVec := encList (encPair encIntBin encIntBin)
  let encP := encPair encMeta encVec
  have hMeta := fst encMeta encVec
  have hCore := (fst encCore (encPair encNat encUnary)).comp hMeta
  have hx := (fst encBits encTuple).comp hCore
  have hTup := (snd encBits encTuple).comp hCore
  have hm := (fst encUnary (encPair encUnary (encPair encUnary encUnary))).comp hTup
  have hTup1 := (snd encUnary (encPair encUnary (encPair encUnary encUnary))).comp hTup
  have hN := (fst encUnary (encPair encUnary encUnary)).comp hTup1
  have hTup2 := (snd encUnary (encPair encUnary encUnary)).comp hTup1
  have hq := (fst encUnary encUnary).comp hTup2
  have hNq := (snd encUnary encUnary).comp hTup2
  have hDP := (snd encCore (encPair encNat encUnary)).comp hMeta
  have hDb := (fst encNat encUnary).comp hDP
  have hPd := (snd encNat encUnary).comp hDP
  have hv := snd encMeta encVec
  have hweights := mapWithInput (f := fun _ z => normSqInt z) hv
    (computableInPolyTime_normSqInt.comp (snd encP _))
  have hNb := binary_sum.comp hweights
  let encPIdx := encPair encP encUnary
  have htup := computableInPolyTime_decodeTuple.comp
    (((unary_to_binary.comp (hN.comp (fst encP encUnary))).prod
      (hq.comp (fst encP encUnary))).prod (unary_to_binary.comp (snd encP encUnary)))
  have hbits := mapWithInput (f := fun s y => natToBits s.1.1.1.2.1 y) htup
    ((computableInPolyTime_natToBits.comp
      ((hm.comp ((fst encP encUnary).comp (fst encPIdx encNat))).prod
        (snd encPIdx encNat))).of_enc_eq fun _ => rfl)
  have hAcc := hA.comp ((hx.comp (fst encP encUnary)).prod hbits)
  have hweightLookup := by
    have hget : ComputableInPolyTime
        (fun s : ((((List Bool × (ℕ × ℕ × ℕ × ℕ)) × (ℕ × ℕ)) × List (ℤ × ℤ)) × ℕ) × ℕ =>
          (((s.1.1.2.map normSqInt).getD s.2 0 : ℕ) : ℤ))
        (encPair encPIdx encNat) encIntBin := by
      have hwS := hweights.comp ((fst encP encUnary).comp (fst encPIdx encNat))
      have hlenW := (length_list encNat).comp hwS
      have hidxU := binary_min_unary' hlenW (snd encPIdx encNat)
      have hval := intBin_natCast.comp (listGetDWithInput hwS hidxU 0)
      refine hval.of_enc_eq fun s => congrArg encIntBin ?_
      dsimp only [Function.comp_apply]
      by_cases hlt : s.2 < (s.1.1.2.map normSqInt).length
      · rw [Nat.min_eq_right (le_of_lt hlt)]
      · rw [Nat.min_eq_left (Nat.le_of_not_lt hlt),
          List.getD_eq_default _ _ le_rfl, List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
    exact mapWithInput (f := fun s y => (((s.1.2.map normSqInt).getD y 0 : ℕ) : ℤ)) htup hget
  have hprod := intBin_natAbs.comp (intBin_prod.comp hweightLookup)
  have hnum := binary_sum.comp (mapWithInput (f := fun p idx =>
    if A (p.1.1.1, (decodeTuple p.1.1.2.2.1 p.1.1.2.2.2.1 idx).map (natToBits p.1.1.2.1)) then
      (((decodeTuple p.1.1.2.2.1 p.1.1.2.2.2.1 idx).map fun y =>
        (((p.2.map normSqInt).getD y 0 : ℕ) : ℤ)).prod).natAbs
    else 0) (range.comp hNq) ((hAcc.ite' hprod (const 0)).of_enc_eq fun _ => rfl))
  have hden := binary_mul.comp ((binary_mul.comp (hDb.prod hDb)).prod (binary_pow' hNb hq))
  have hquot := binary_div'
    (binary_mul.comp ((binary_two_pow.comp hPd).prod (binary_mul.comp (hNb.prod hnum)))) hden
  exact ((decide_eq' hNb (const 0)).ite' (const 0) hquot).of_enc_eq fun p => congrArg encNat <| by
    unfold branchScaledFloor; simp [decide_eq_true_eq]

private def pdqmaInitVec (V : PDQPVerifier) (p : List Bool × PDQMAWitness) : List (ℤ × ℤ) :=
  initStateVec (min p.1.length (2 ^ V.width (unframe p.1).length))
    (min p.1.length (2 ^ V.witnessLength (unframe p.1).length))
    (p.2.2.map decodeIntPair)

private def pdqmaBranchFinal (V : PDQPVerifier) (q : (List Bool × PDQMAWitness) × ℕ) :
    List (ℤ × ℤ) :=
  simBranch (min q.1.1.length (2 ^ V.width (unframe q.1.1).length))
    (q.1.2.1.1 : ℤ) (q.1.2.1.2 : ℤ) q.2 (V.gates (unframe q.1.1)) (pdqmaInitVec V q.1)

private def pdqmaBranchVal (V : PDQPVerifier) (q : (List Bool × PDQMAWitness) × ℕ) : ℕ :=
  let p := q.1
  let x := unframe p.1
  let n := x.length
  let m := V.width n
  let qSamp := V.samples n
  let gs := V.gates x
  let N := min p.1.length (2 ^ m)
  let Nq := min p.1.length ((2 ^ m) ^ qSamp)
  let D_branch := 2 ^ ((m + gs.length + qSamp + 30) * (1 + countRots gs))
  branchScaledFloor V.accept x m N qSamp Nq D_branch (gs.length + 10) (pdqmaBranchFinal V q)

private def pdqmaGuard1 (V : PDQPVerifier) (p : List Bool × PDQMAWitness) : Bool :=
  let x := unframe p.1
  let n := x.length
  let m := V.width n
  let q := V.samples n
  let M := countMeasures (V.gates x)
  decide (2 ^ m ≤ p.1.length) && decide (2 ^ M ≤ p.1.length) &&
    decide ((2 ^ m) ^ q ≤ p.1.length)

private def pdqmaGuard2 (V : PDQPVerifier) (p : List Bool × PDQMAWitness) : Bool :=
  let x := unframe p.1
  let n := x.length
  let w := V.witnessLength n
  let m := V.width n
  let q := V.samples n
  let gs := V.gates x
  let D := 2 ^ (m + gs.length + q + 30)
  let Nw_pow := 2 ^ w
  let Nw := min p.1.length Nw_pow
  let φVec := p.2.2.map decodeIntPair
  let N0 := (φVec.map normSqInt).sum
  let D2 := D * D
  let maxCoord := 2 * D
  let coordsOk := φVec.all fun z => decide (z.1.natAbs ≤ maxCoord ∧ z.2.natAbs ≤ maxCoord)
  let normOk := decide (N0 ≤ D2 + 8 * Nw_pow * D) && decide (D2 ≤ N0 + 8 * Nw_pow * D)
  checkTrigCert D p.2.1.1 p.2.1.2 && decide (p.2.2.length = Nw) && coordsOk && normOk

private def pdqmaTotalOk (V : PDQPVerifier) (p : List Bool × PDQMAWitness) : Bool :=
  let x := unframe p.1
  let gs := V.gates x
  let Nm := min p.1.length (2 ^ countMeasures gs)
  let totalScaled := ((List.range Nm).map fun bIdx => pdqmaBranchVal V (p, bIdx)).sum
  decide (2 ^ (gs.length + 10) ≤ 2 * totalScaled)

private theorem computableInPolyTime_pdqmaBranchFinal (V : PDQPVerifier) :
    ComputableInPolyTime (pdqmaBranchFinal V)
      (encPair (encPair encBits encPDQMAWitness) encUnary)
      (encList (encPair encIntBin encIntBin)) := by
  let encIn := encPair encBits encPDQMAWitness
  let encQ := encPair encIn encUnary
  have hp := fst encIn encUnary; have hbIdx := snd encIn encUnary
  have hu := fst encBits encPDQMAWitness; have hb := snd encBits encPDQMAWitness
  have hx := unframe.comp hu; have huLen := length_bits.comp hu; have hn := length_bits.comp hx
  have hw := V.computableInPolyTime_witnessLength.comp hn
  have hanc := V.computableInPolyTime_ancillaLength.comp hn
  have hm := unary_add' hw hanc; have hgs := V.computableInPolyTime_gates.comp hx
  have hN := binary_min_unary' huLen (binary_two_pow.comp hm)
  have hNw := binary_min_unary' huLen (binary_two_pow.comp hw)
  have hcNat := (fst encNat encNat).comp ((fst _ _).comp hb)
  have hsNat := (snd encNat encNat).comp ((fst _ _).comp hb)
  have hrawVec := (snd _ _).comp hb
  have hφVec := mapWithInput (f := fun _ z => decodeIntPair z) hrawVec
    (computableInPolyTime_decodeIntPair.comp (snd encIn _))
  have hv0 : ComputableInPolyTime (pdqmaInitVec V) encIn (encList (encPair encIntBin encIntBin))
    := by
    have hlt := binary_lt' (unary_to_binary.comp hbIdx) (unary_to_binary.comp (hNw.comp hp))
    have hstep : ComputableInPolyTime
        (fun q : (List Bool × PDQMAWitness) × ℕ =>
          if q.2 < min q.1.1.length (2 ^ V.witnessLength (unframe q.1.1).length) then
            (q.1.2.2.map decodeIntPair).getD q.2 (0, 0)
          else (0, 0)) encQ (encPair encIntBin encIntBin) :=
      (hlt.ite' (listGetDWithInput (hφVec.comp hp) hbIdx (0, 0)) (const (0, 0))).of_enc_eq
        fun q => congrArg (encPair encIntBin encIntBin) <| by
          dsimp only [Function.comp_apply]
          by_cases h : q.2 < min q.1.1.length (2 ^ V.witnessLength (unframe q.1.1).length) <;>
            simp [h]
    exact (mapWithInput (range.comp hN) hstep).of_enc_eq fun _ => rfl
  have hN' := hN.comp hp; have hc' := intBin_natCast.comp (hcNat.comp hp)
  have hs' := intBin_natCast.comp (hsNat.comp hp); have hgs' := hgs.comp hp
  have hv0' := hv0.comp hp; have hb' := unary_to_binary.comp hbIdx
  have harg := ((hN'.prod (hc'.prod hs')).prod (hgs'.prod hv0')).prod hb'
  exact (computableInPolyTime_simBranch.comp harg).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_pdqmaBranchVal (V : PDQPVerifier) :
    ComputableInPolyTime (pdqmaBranchVal V)
      (encPair (encPair encBits encPDQMAWitness) encUnary) encNat := by
  let encIn := encPair encBits encPDQMAWitness
  have hp := fst encIn encUnary
  have hu : ComputableInPolyTime (fun p : List Bool × PDQMAWitness => p.1) encIn encBits :=
    fst encBits encPDQMAWitness
  have hx := unframe.comp hu
  have huLen := length_bits.comp hu
  have hn := length_bits.comp hx
  have hm := unary_add' (V.computableInPolyTime_witnessLength.comp hn)
    (V.computableInPolyTime_ancillaLength.comp hn)
  have hq := V.computableInPolyTime_samples.comp hn
  have hgs := V.computableInPolyTime_gates.comp hx
  have hT := (length_list encPDQPGate).comp hgs
  have hR := computableInPolyTime_countRots.comp hgs
  have hP := unary_add' (unary_add' (unary_add' hm hT) hq) (const 30)
  have hPdiv := unary_add' hT (const 10)
  have hNpow := binary_two_pow.comp hm
  have hN := binary_min_unary' huLen hNpow
  have hNq := binary_min_unary' huLen (binary_pow' hNpow hq)
  have hDbranch := binary_two_pow.comp (unary_mul' hP (unary_add' (const 1) hR))
  have hfloor1 := (hx.comp hp).prod
    ((hm.comp hp).prod ((hN.comp hp).prod ((hq.comp hp).prod (hNq.comp hp))))
  have hfloor2 := (hDbranch.comp hp).prod (hPdiv.comp hp)
  have hfloorArg := (hfloor1.prod hfloor2).prod (computableInPolyTime_pdqmaBranchFinal V)
  exact ((computableInPolyTime_branchScaledFloor V.accept V.computableInPolyTime_accept).comp
    hfloorArg).of_enc_eq fun _ => rfl

theorem computableInPolyTime_pdqmaPaddedCheck (V : PDQPVerifier) :
    ComputableInPolyTime (pdqmaPaddedCheck V) (encPair encBits encPDQMAWitness) encBool := by
  let encIn := encPair encBits encPDQMAWitness
  have hu := fst encBits encPDQMAWitness; have hb := snd encBits encPDQMAWitness
  have hx := unframe.comp hu; have huLen := length_bits.comp hu
  have huLenB := unary_to_binary.comp huLen; have hn := length_bits.comp hx
  have hw := V.computableInPolyTime_witnessLength.comp hn
  have hanc := V.computableInPolyTime_ancillaLength.comp hn
  have hm := unary_add' hw hanc; have hq := V.computableInPolyTime_samples.comp hn
  have hgs := V.computableInPolyTime_gates.comp hx
  have hT := (length_list encPDQPGate).comp hgs; have hM :=
    computableInPolyTime_countMeasures.comp hgs
  have hP := unary_add' (unary_add' (unary_add' hm hT) hq) (const 30)
  have hPdiv := unary_add' hT (const 10); have hD := binary_two_pow.comp hP
  have hNpow := binary_two_pow.comp hm; have hNwpow := binary_two_pow.comp hw
  have hNmpow := binary_two_pow.comp hM; have hNqpow := binary_pow' hNpow hq
  have hguard1 : ComputableInPolyTime (pdqmaGuard1 V) encIn encBool :=
    (bool_and' (bool_and' (binary_le' hNpow huLenB) (binary_le' hNmpow huLenB))
      (binary_le' hNqpow huLenB)).of_enc_eq fun _ => rfl
  have hNw := binary_min_unary' huLen hNwpow; have hNm := binary_min_unary' huLen hNmpow
  have hcNat := (fst encNat encNat).comp ((fst _ _).comp hb)
  have hsNat := (snd encNat encNat).comp ((fst _ _).comp hb)
  have hrawVec := (snd _ _).comp hb
  have hφVec := mapWithInput (f := fun _ z => decodeIntPair z) hrawVec
    (computableInPolyTime_decodeIntPair.comp (snd encIn _))
  have hN0 := binary_sum.comp (mapWithInput (f := fun _ z => normSqInt z) hφVec
    (computableInPolyTime_normSqInt.comp (snd encIn _)))
  have hD2 := binary_mul.comp (hD.prod hD); have hmaxCoord := binary_mul.comp ((const 2).prod hD)
  have hcoordsOk : ComputableInPolyTime
      (fun p : List Bool × PDQMAWitness => (p.2.2.map decodeIntPair).all fun z =>
        decide (z.1.natAbs ≤ 2 * 2 ^ (V.width (unframe p.1).length +
          (V.gates (unframe p.1)).length + V.samples (unframe p.1).length + 30) ∧
          z.2.natAbs ≤ 2 * 2 ^ (V.width (unframe p.1).length +
          (V.gates (unframe p.1)).length + V.samples (unframe p.1).length + 30)))
      encIn encBool := by
    have htest := bool_and'
      (binary_le' (intBin_natAbs.comp ((fst encIntBin encIntBin).comp
        (snd encIn (encPair encIntBin encIntBin))))
        (hmaxCoord.comp (fst encIn (encPair encIntBin encIntBin))))
      (binary_le' (intBin_natAbs.comp ((snd encIntBin encIntBin).comp
        (snd encIn (encPair encIntBin encIntBin))))
        (hmaxCoord.comp (fst encIn (encPair encIntBin encIntBin))))
    exact (allWith htest id' hφVec).of_enc_eq fun p => congrArg encBool <| by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact forall_congr' fun z => imp_congr_right fun _ => by simp [Function.comp_apply]
  have h8NwD := binary_mul.comp ((binary_mul.comp ((const 8).prod hNwpow)).prod hD)
  have hnormOk := bool_and' (binary_le' hN0 (binary_add' hD2 h8NwD))
    (binary_le' hD2 (binary_add' hN0 h8NwD))
  have htrig := computableInPolyTime_checkTrigCert.comp ((hD.prod hcNat).prod hsNat)
  have hlenEq := decide_eq' ((length_list _).comp hrawVec) hNw
  have hguard2 : ComputableInPolyTime (pdqmaGuard2 V) encIn encBool :=
    (bool_and' (bool_and' (bool_and' htrig hlenEq) hcoordsOk) hnormOk).of_enc_eq fun _ => rfl
  have htotal := binary_sum.comp (mapWithInput (f := fun p bIdx => pdqmaBranchVal V (p, bIdx))
    (range.comp hNm) (computableInPolyTime_pdqmaBranchVal V))
  have hfinal : ComputableInPolyTime (pdqmaTotalOk V) encIn encBool :=
    (binary_le' (binary_two_pow.comp hPdiv) (binary_mul.comp ((const 2).prod htotal))).of_enc_eq
      fun _ => rfl
  exact (hguard1.ite' (hguard2.ite' hfinal (const false)) (const false)).of_enc_eq fun _ => rfl

theorem pdqmaPaddedCheck_true_bounds (V : PDQPVerifier) {u : List Bool} {b : PDQMAWitness}
    (hb : pdqmaPaddedCheck V (u, b) = true) :
    let x := unframe u
    let D := 2 ^ (V.width x.length + (V.gates x).length + V.samples x.length + 30)
    checkTrigCert D b.1.1 b.1.2 = true ∧
      b.2.length = min u.length (2 ^ V.witnessLength x.length) ∧
      ((b.2.map decodeIntPair).all fun z =>
        decide (z.1.natAbs ≤ 2 * D ∧ z.2.natAbs ≤ 2 * D)) = true := by
  simp only [pdqmaPaddedCheck] at hb
  split_ifs at hb with h1 h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2⟩

theorem pdqmaPaddedCheck_eq_true_of_padded (V : PDQPVerifier) {u x : List Bool} {b : PDQMAWitness}
    (hunf : unframe u = x)
    (hN : 2 ^ V.width x.length ≤ u.length)
    (hNw : 2 ^ V.witnessLength x.length ≤ u.length)
    (hNm : 2 ^ countMeasures (V.gates x) ≤ u.length)
    (hNq : (2 ^ V.width x.length) ^ V.samples x.length ≤ u.length) :
    pdqmaPaddedCheck V (u, b) = true ↔
      let m := V.width x.length; let w := V.witnessLength x.length; let q := V.samples x.length
      let gs := V.gates x; let D := 2 ^ (m + gs.length + q + 30); let P_div := gs.length + 10
      let φVec := b.2.map decodeIntPair; let N0 := (φVec.map normSqInt).sum
      let totalScaled := ((List.range (2 ^ countMeasures gs)).map fun bIdx =>
        branchScaledFloor V.accept x m (2 ^ m) q ((2 ^ m) ^ q)
          (2 ^ ((m + gs.length + q + 30) * (1 + countRots gs))) P_div
          (simBranch (2 ^ m) (b.1.1 : ℤ) (b.1.2 : ℤ) bIdx gs
            (initStateVec (2 ^ m) (2 ^ w) φVec))).sum
      checkTrigCert D b.1.1 b.1.2 = true ∧ b.2.length = 2 ^ w ∧
      (∀ z ∈ φVec, z.1.natAbs ≤ 2 * D ∧ z.2.natAbs ≤ 2 * D) ∧
      N0 ≤ D * D + 8 * 2 ^ w * D ∧ D * D ≤ N0 + 8 * 2 ^ w * D ∧
      2 ^ P_div ≤ 2 * totalScaled := by
  simp only [pdqmaPaddedCheck, hunf]
  have hg1 : (decide (2 ^ V.width x.length ≤ u.length) &&
      decide (2 ^ countMeasures (V.gates x) ≤ u.length) &&
      decide ((2 ^ V.width x.length) ^ V.samples x.length ≤ u.length)) = true := by
    simp [hN, hNm, hNq]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hg1), Nat.min_eq_right hN, Nat.min_eq_right hNw,
    Nat.min_eq_right hNm, Nat.min_eq_right hNq]
  split_ifs with hg2
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hg2 ⊢
    exact ⟨fun h => ⟨hg2.1.1.1, hg2.1.1.2, hg2.1.2, hg2.2.1, hg2.2.2, h⟩, fun h => h.2.2.2.2.2⟩
  · simp only [false_iff]
    intro h
    apply hg2
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1, h.2.2.2.2.1⟩

end Papers.arxiv_2403_02543
