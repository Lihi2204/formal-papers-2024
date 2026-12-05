module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason L. Rhodes, Sam Slezak, Anirban
   Chowdhury, Yiğit Subaşı, "Quantum Approximate Counting with Additive Error: Hardness and
   Optimality", arXiv:2411.02602, https://arxiv.org/abs/2411.02602. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2411_02602.AffineShift

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Log-Ancilla Affine Shift (`DQC₁`) and Lemma 1 (`#BQP_{(c,s)}` vs `#BQP`)

Constructs the log-ancilla-preserving affine eigenvalue-shift circuit `shiftAffineDQC1` and proves
Lemma 1 (`lem:equiv-sharp-QP-defs`, `main.tex:528-539`) together with the strict-subset
counterexample to literal interval equality under QSVT amplification.

## Main definitions

* `Papers.arxiv_2411_02602.shiftAffineDQC1`: log-ancilla-preserving affine eigenvalue-shift
  `InputGeneratedCircuitFamily` realizing `(1/2) • 𝒟_x + (i / (2 * 2^k)) • 1`.

## Main results

* `Papers.arxiv_2411_02602.shiftAffineDQC1_isLogAncilla`,
  `Papers.arxiv_2411_02602.countEigenvaluesGe_shiftAffineDQC1`: log-ancilla preservation and
  exact eigenvalue-count shift for `DQC₁` circuits.
* `Papers.arxiv_2411_02602.lemma1_sharpBQP_subset_inputGap`,
  `Papers.arxiv_2411_02602.lemma1_dyadic_shift_mem_sharpBQP`,
  `Papers.arxiv_2411_02602.lemma1_inputGap_refinement_sharpBQP`: Lemma 1.
* `Papers.arxiv_2411_02602.lemma1_qsvt_strict_subset_counterexample`: strict-subset counterexample
  for amplification/QSVT intervals on `diag(3/5, 2/5)`.

## References

* Mason L. Rhodes, Sam Slezak, Anirban Chowdhury, Yiğit Subaşı,
  *Quantum Approximate Counting with Additive Error: Hardness and Optimality*, `arXiv:2411.02602`,
  Lemma 1 (`lem:equiv-sharp-QP-defs`), Theorem 4.
-/

public section

namespace Papers.arxiv_2411_02602

open Cslib Cslib.Quantum Cslib.Complexity
open GateCode Turing.MultiTapeTM
open Finset Module
open scoped InnerProductSpace

/-! ### Part 5: `shiftAffineDQC1` (`InputGeneratedCircuitFamily`, log-ancilla preserving) -/

section ShiftAffineDQC1

/-- Polarization-based `InputGeneratedCircuitFamily.acceptMap` and `acceptOp` helpers. -/
theorem InputGeneratedCircuitFamily.acceptMap_eq (D : InputGeneratedCircuitFamily)
    (x : List Bool) (ψ : Qubits (D.witnessLength x)) :
    D.acceptMap x ψ =
      restrictOutcomes (accepting (D.width x))
        (Circuit.eval (Circuit.ofCodes (D.width x) (D.gates x))
          (embedState (D.witnessQubits x) (fun _ => false) ψ)) := by
  rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul, map_smul, map_smul, map_smul, D.acceptMap_ket, embedState_ket]
  rfl

theorem InputGeneratedCircuitFamily.inner_acceptOp (D : InputGeneratedCircuitFamily)
    (x : List Bool) (ψk ψi : Qubits (D.witnessLength x)) :
    inner ℂ ψk (D.acceptOp x ψi) = inner ℂ (D.acceptMap x ψk) (D.acceptMap x ψi) := by
  have hre (u : Qubits (D.witnessLength x)) :
      RCLike.re (inner ℂ u (D.acceptOp x u)) =
        RCLike.re (inner ℂ (D.acceptMap x u) (D.acceptMap x u)) := by
    rw [D.re_inner_acceptOp, inner_self_eq_norm_sq]
  have h1 := hre (ψk + ψi)
  have h2 := hre (ψk - ψi)
  have h3 := hre (ψk + Complex.I • ψi)
  have h4 := hre (ψk - Complex.I • ψi)
  have hsymm := (D.isPositive_acceptOp x).isSymmetric
  have hconj : inner ℂ ψi (D.acceptOp x ψk) = starRingEnd ℂ (inner ℂ ψk (D.acceptOp x ψi)) := by
    rw [← inner_conj_symm, hsymm]
  have hmk : inner ℂ (D.acceptMap x ψi) (D.acceptMap x ψk) =
      starRingEnd ℂ (inner ℂ (D.acceptMap x ψk) (D.acceptMap x ψi)) :=
    (inner_conj_symm _ _).symm
  have hre_eq : (inner ℂ ψk (D.acceptOp x ψi)).re =
      (inner ℂ (D.acceptMap x ψk) (D.acceptMap x ψi)).re := by
    simp only [RCLike.re_to_complex] at h1 h2
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      hconj, hmk, Complex.add_re, Complex.sub_re, Complex.conj_re] at h1 h2
    linarith
  have him_eq : (inner ℂ ψk (D.acceptOp x ψi)).im =
      (inner ℂ (D.acceptMap x ψk) (D.acceptMap x ψi)).im := by
    simp only [RCLike.re_to_complex] at h3 h4
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.add_re, Complex.sub_re,
      Complex.mul_re, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.conj_I,
      Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im, hconj, hmk, Complex.conj_re,
      Complex.conj_im] at h3 h4
    linarith
  exact Complex.ext hre_eq him_eq

/-- Classical X-gate sequence preparing a bitstring `bits` starting at wire `i_base`. -/
@[expose] def setBitsCodes (i_base : ℕ) (bits : List Bool) : List GateCode :=
  (List.range bits.length).flatMap fun t =>
    if bits.getD t false then [(false, i_base + t, [])] else []

private theorem isClassical_setBitsCodes {i_base N : ℕ} (bits : List Bool)
    (hiN : i_base + bits.length ≤ N) :
    IsClassical N (setBitsCodes i_base bits) := by
  unfold setBitsCodes
  refine IsClassical.flatMap fun t ht => ?_
  have ht := List.mem_range.mp ht
  split_ifs
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg
    refine ⟨rfl, by simp, by simp, ?_⟩; simp; omega
  · intro g hg; simp at hg

private theorem readBit_classicalRun_setBitsCodes {i_base N : ℕ} (bits : List Bool)
    (hiN : i_base + bits.length ≤ N) (Y : Fin N → Bool) (p : ℕ) :
    readBit (classicalRun (setBitsCodes i_base bits) Y) p =
      if i_base ≤ p ∧ p < i_base + bits.length then
        readBit Y p ^^ bits.getD (p - i_base) false
      else readBit Y p := by
  have haux : ∀ r ≤ bits.length, ∀ c,
      readBit (classicalRun ((List.range r).flatMap fun t =>
        if bits.getD t false then [(false, i_base + t, [])] else []) Y) c =
      if i_base ≤ c ∧ c < i_base + r then readBit Y c ^^ bits.getD (c - i_base) false
      else readBit Y c := by
    intro r hr
    induction r with
    | zero => intro c; simp
    | succ r ih =>
      intro c
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, classicalRun_append]
      set Z := classicalRun ((List.range r).flatMap fun t =>
        if bits.getD t false then [(false, i_base + t, [])] else []) Y
      have hZ := ih (by omega)
      by_cases hcr : c = i_base + r
      · subst c
        rw [ite_eq_left (by omega : i_base ≤ i_base + r ∧ i_base + r < i_base + (r + 1)),
          Nat.add_sub_cancel_left]
        have hZr : readBit Z (i_base + r) = readBit Y (i_base + r) := by
          rw [hZ, ite_eq_right (by omega)]
        cases hb : bits.getD r false
        · simp [hZr]
        · simp only [↓reduceIte, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
            GateCode.target_mk, GateCode.controls_mk, List.all_nil, Bool.and_true,
            show i_base + r < N by omega, and_self, decide_true, hZr]
      · have hstep : readBit (classicalRun
            (if bits.getD r false then [(false, i_base + r, [])] else []) Z) c = readBit Z c := by
          split_ifs
          · simp [classicalRun_cons, classicalRun_nil, readBit_classicalStep, hcr]
          · rfl
        rw [hstep, hZ c]
        by_cases h1 : i_base ≤ c ∧ c < i_base + r
        · rw [ite_eq_left h1, ite_eq_left (by omega)]
        · rw [ite_eq_right h1, ite_eq_right (by omega)]
  simpa [setBitsCodes] using haux bits.length le_rfl p

/-- **Log-ancilla-preserving affine-shift `InputGeneratedCircuitFamily`**: on input
`shiftAffineInput k x i`, adds only `5 * k(|x|) + 4 = O(log |x|)` pure ancilla qubits and
realizes acceptance operator `(1/2) • D.acceptOp x + (i / (2 * 2^{k(|x|)})) • 1`! -/
@[expose] def shiftAffineDQC1 (D : InputGeneratedCircuitFamily) (k : ℕ → ℕ)
    (hk : ComputableInPolyTime k encUnary encUnary) : InputGeneratedCircuitFamily where
  width x_i :=
    let n0 := decodeMonotoneLen k x_i.length
    let k_eff := if n0 + k n0 = x_i.length then k n0 else 0
    5 * k_eff + 4 + D.width (x_i.take n0)
  witnessLength x_i := D.witnessLength (x_i.take (decodeMonotoneLen k x_i.length))
  gates x_i :=
    let n0 := decodeMonotoneLen k x_i.length
    let k_eff := if n0 + k n0 = x_i.length then k n0 else 0
    let x := x_i.take n0
    let i_bits := (x_i.drop n0).take k_eff
    let coin := 1
    let i_base := 2 + k_eff
    let scratch_base := 2 + 2 * k_eff
    let out := 5 * k_eff + 3
    let v_base := 5 * k_eff + 4
    setBitsCodes i_base i_bits ++
      (D.gates x).map (GateCode.shift v_base) ++
      affineShiftTailCodes v_base coin i_base scratch_base out k_eff
  computableInPolyTime_width := by
    have hdec := (computableInPolyTime_decodeMonotoneLen hk).comp ComputableInPolyTime.length_bits
    have htake : ComputableInPolyTime (fun x_i => x_i.take (decodeMonotoneLen k x_i.length))
        encBits encBits :=
      ComputableInPolyTime.bitsTakeWithInput ComputableInPolyTime.id' hdec
    have hw := D.computableInPolyTime_width.comp htake
    let k_eff : List Bool → ℕ := fun x_i =>
      if decodeMonotoneLen k x_i.length + k (decodeMonotoneLen k x_i.length) = x_i.length then
        k (decodeMonotoneLen k x_i.length) else 0
    have hkeff : ComputableInPolyTime k_eff encBits encUnary := by
      have hcond : ComputableInPolyTime
          (fun x_i : List Bool => decide (decodeMonotoneLen k x_i.length +
            k (decodeMonotoneLen k x_i.length) = x_i.length)) encBits encBool :=
        ComputableInPolyTime.unary_beq
          (by fun_prop : ComputableInPolyTime
            (fun x_i : List Bool => decodeMonotoneLen k x_i.length +
              k (decodeMonotoneLen k x_i.length)) encBits encUnary)
          ComputableInPolyTime.length_bits
      have hite := ComputableInPolyTime.ite hcond (hk.comp hdec) (ComputableInPolyTime.const 0)
      simpa only [k_eff, Function.comp_apply, decide_eq_true_eq] using hite
    change ComputableInPolyTime
      (fun x_i => 5 * k_eff x_i + 4 + D.width (x_i.take (decodeMonotoneLen k x_i.length)))
      encBits encUnary
    have h5k : ComputableInPolyTime (fun x_i => 5 * k_eff x_i + 4) encBits encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.const 5).prod hkeff)).prod (ComputableInPolyTime.const 4))
    exact ComputableInPolyTime.unary_add.comp (h5k.prod hw)
  computableInPolyTime_witnessLength := by
    have hdec := (computableInPolyTime_decodeMonotoneLen hk).comp ComputableInPolyTime.length_bits
    have htake : ComputableInPolyTime (fun x_i => x_i.take (decodeMonotoneLen k x_i.length))
        encBits encBits :=
      ComputableInPolyTime.bitsTakeWithInput ComputableInPolyTime.id' hdec
    exact D.computableInPolyTime_witnessLength.comp htake
  computableInPolyTime_gates := by
    have hdec := (computableInPolyTime_decodeMonotoneLen hk).comp ComputableInPolyTime.length_bits
    have htake : ComputableInPolyTime (fun x_i => x_i.take (decodeMonotoneLen k x_i.length))
        encBits encBits :=
      ComputableInPolyTime.bitsTakeWithInput ComputableInPolyTime.id' hdec
    have hdrop : ComputableInPolyTime (fun x_i => x_i.drop (decodeMonotoneLen k x_i.length))
        encBits encBits :=
      ComputableInPolyTime.bitsDropWithInput ComputableInPolyTime.id' hdec
    let k_eff : List Bool → ℕ := fun x_i =>
      if decodeMonotoneLen k x_i.length + k (decodeMonotoneLen k x_i.length) = x_i.length then
        k (decodeMonotoneLen k x_i.length) else 0
    have hkeff : ComputableInPolyTime k_eff encBits encUnary := by
      have hcond : ComputableInPolyTime
          (fun x_i : List Bool => decide (decodeMonotoneLen k x_i.length +
            k (decodeMonotoneLen k x_i.length) = x_i.length)) encBits encBool :=
        ComputableInPolyTime.unary_beq
          (ComputableInPolyTime.unary_add.comp (hdec.prod (hk.comp hdec)))
          ComputableInPolyTime.length_bits
      have hite := ComputableInPolyTime.ite hcond (hk.comp hdec) (ComputableInPolyTime.const 0)
      simpa only [k_eff, Function.comp_apply, decide_eq_true_eq] using hite
    have h2k1 : ComputableInPolyTime (fun x_i => 2 + k_eff x_i) encBits encUnary :=
      ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.const 2).prod hkeff)
    have h2k2 : ComputableInPolyTime (fun x_i => 2 + 2 * k_eff x_i) encBits encUnary :=
      ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.const 2).prod
        (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hkeff)))
    have h5k3 : ComputableInPolyTime (fun x_i => 5 * k_eff x_i + 3) encBits encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.const 5).prod hkeff)).prod (ComputableInPolyTime.const 3))
    have h5k4 : ComputableInPolyTime (fun x_i => 5 * k_eff x_i + 4) encBits encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.const 5).prod hkeff)).prod (ComputableInPolyTime.const 4))
    have hibits : ComputableInPolyTime
        (fun x_i => (x_i.drop (decodeMonotoneLen k x_i.length)).take (k_eff x_i)) encBits encBits :=
      ComputableInPolyTime.bitsTakeWithInput hdrop hkeff
    have hset : ComputableInPolyTime
        (fun x_i => setBitsCodes (2 + k_eff x_i)
          ((x_i.drop (decodeMonotoneLen k x_i.length)).take (k_eff x_i)))
        encBits (encList encGateCode) := by
      have hbody : ComputableInPolyTime
          (fun p : List Bool × ℕ =>
            if ((p.1.drop (decodeMonotoneLen k p.1.length)).take (k_eff p.1)).getD p.2 false then
              [(false, 2 + k_eff p.1 + p.2, [])] else [])
          (encPair encBits encUnary) (encList encGateCode) := by
        have hbit : ComputableInPolyTime
            (fun p : List Bool × ℕ =>
              ((p.1.drop (decodeMonotoneLen k p.1.length)).take (k_eff p.1)).getD p.2 false)
            (encPair encBits encUnary) encBool :=
          ComputableInPolyTime.bitsGetDWithInput
            (hibits.comp (ComputableInPolyTime.fst encBits encUnary))
            (ComputableInPolyTime.snd encBits encUnary) false
        have htarget : ComputableInPolyTime (fun p : List Bool × ℕ => 2 + k_eff p.1 + p.2)
            (encPair encBits encUnary) encUnary :=
          ComputableInPolyTime.unary_add.comp
            ((h2k1.comp (ComputableInPolyTime.fst encBits encUnary)).prod
              (ComputableInPolyTime.snd encBits encUnary))
        have hgate : ComputableInPolyTime
            (fun p : List Bool × ℕ => [((false, 2 + k_eff p.1 + p.2, []) : GateCode)])
            (encPair encBits encUnary) (encList encGateCode) :=
          (ComputableInPolyTime.cons encGateCode).comp
            (((ComputableInPolyTime.const false).prod
              (htarget.prod (ComputableInPolyTime.const []))).prod (ComputableInPolyTime.const []))
        exact ComputableInPolyTime.ite hbit hgate (ComputableInPolyTime.const [])
      unfold setBitsCodes
      exact ComputableInPolyTime.flatMapWith hbody ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp (ComputableInPolyTime.length_bits.comp hibits))
    have hDshift := computableInPolyTime_map_shift_codes h5k4
      (D.computableInPolyTime_gates.comp htake)
    have htail := computableInPolyTime_affineShiftTailCodes h5k4
      (ComputableInPolyTime.const 1) h2k1 h2k2 h5k3 hkeff
    have h12 := (ComputableInPolyTime.listAppend encGateCode).comp (hset.prod hDshift)
    exact (ComputableInPolyTime.listAppend encGateCode).comp (h12.prod htail)
  width_pos x_i := by dsimp only; omega
  witnessLength_le_width x_i := by
    have := D.witnessLength_le_width (x_i.take (decodeMonotoneLen k x_i.length))
    dsimp only; omega
  wellFormed x_i g hg := by
    dsimp only at hg ⊢
    set n0 := decodeMonotoneLen k x_i.length
    set k_eff := if n0 + k n0 = x_i.length then k n0 else 0
    set x := x_i.take n0
    set i_bits := (x_i.drop n0).take k_eff
    let N := 5 * k_eff + 4 + D.width x
    have hm0 : 0 < D.width x := D.width_pos x
    have hilen : i_bits.length ≤ k_eff := List.length_take_le _ _
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · exact (isClassical_setBitsCodes (N := N) i_bits (by dsimp only [N]; omega) g hg).2
      · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
        exact (D.wellFormed x g' hg').shift (by omega)
    · have htail := affineShiftTailCodes_eq_append (5 * k_eff + 4) 1 (2 + k_eff) (2 + 2 * k_eff)
        (5 * k_eff + 3) k_eff
      rw [htail] at hg
      rcases List.mem_append.mp hg with hg | hg
      · exact wellFormed_hadamardCodes (by omega) g hg
      · exact (isClassical_affineShiftPostCodes (N := N) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) g hg).2

theorem shiftAffineDQC1_witnessLength (D : InputGeneratedCircuitFamily) {k : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary) (hmono : Monotone k)
    (x : List Bool) (i : ℕ) :
    (shiftAffineDQC1 D k hk).witnessLength (shiftAffineInput k x i) = D.witnessLength x := by
  have hdec : decodeMonotoneLen k (shiftAffineInput k x i).length = x.length := by
    rw [length_shiftAffineInput, decodeMonotoneLen_add hmono]
  change D.witnessLength ((shiftAffineInput k x i).take
      (decodeMonotoneLen k (shiftAffineInput k x i).length)) = D.witnessLength x
  rw [hdec]
  exact congrArg D.witnessLength List.take_left

theorem shiftAffineDQC1_isLogAncilla (D : InputGeneratedCircuitFamily) {k : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary) (hD : D.IsLogAncilla)
    (hk_log : ∃ B : ℕ, ∀ n, k n ≤ B * (Nat.log 2 (n + 1) + 1)) :
    (shiftAffineDQC1 D k hk).IsLogAncilla := by
  obtain ⟨C, hC⟩ := (InputGeneratedCircuitFamily.isLogAncilla_iff D).mp hD
  obtain ⟨B, hB⟩ := hk_log
  rw [InputGeneratedCircuitFamily.isLogAncilla_iff]
  refine ⟨C + 5 * B + 4, fun x_i => ?_⟩
  let n0 := decodeMonotoneLen k x_i.length
  let k_eff := if n0 + k n0 = x_i.length then k n0 else 0
  have hn0 : n0 ≤ x_i.length := decodeMonotoneLen_le k x_i.length
  have htake_len : (x_i.take n0).length ≤ x_i.length := (List.length_take_le _ _).trans hn0
  have hanc_D := hC (x_i.take n0)
  have hlog_take : Nat.log 2 ((x_i.take n0).length + 1) ≤ Nat.log 2 (x_i.length + 1) :=
    Nat.log_mono_right (by omega)
  have hlog_n0 : Nat.log 2 (n0 + 1) ≤ Nat.log 2 (x_i.length + 1) :=
    Nat.log_mono_right (by omega)
  have hkeff_le : k_eff ≤ B * (Nat.log 2 (x_i.length + 1) + 1) := by
    dsimp only [k_eff]
    split_ifs
    · exact (hB n0).trans (Nat.mul_le_mul_left B (by omega))
    · exact Nat.zero_le _
  have hwle := D.witnessLength_le_width (x_i.take n0)
  have hanc_eq : (shiftAffineDQC1 D k hk).ancillaLength x_i =
      5 * k_eff + 4 + D.ancillaLength (x_i.take n0) := by
    change 5 * k_eff + 4 + D.width (x_i.take n0) - D.witnessLength (x_i.take n0) =
      5 * k_eff + 4 + (D.width (x_i.take n0) - D.witnessLength (x_i.take n0))
    omega
  rw [hanc_eq]
  have hD_le : D.ancillaLength (x_i.take n0) ≤ C * (Nat.log 2 (x_i.length + 1) + 1) :=
    hanc_D.trans (Nat.mul_le_mul_left C (by omega))
  nlinarith

/-- **Exact eigenvalue-count shift for `shiftAffineDQC1`**: on `x_i = shiftAffineInput k x i`
with `i < 2^{k(|x|)}`, the acceptance operator equals `(1/2) • D.acceptOp x + (i / (2 * 2^k)) • 1`,
so its eigenvalue count at `(1/2) t + i / (2 * 2^k)` equals `N_{≥ t}(D.acceptOp x)`. -/
theorem countEigenvaluesGe_shiftAffineDQC1 (D : InputGeneratedCircuitFamily) {k : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary) (hmono : Monotone k)
    (x : List Bool) {i : ℕ} (hi : i < 2 ^ k x.length) (t : ℝ) :
    let x_i := shiftAffineInput k x i
    let D' := shiftAffineDQC1 D k hk
    countEigenvaluesGe (D'.acceptOp x_i) (D'.isPositive_acceptOp x_i).isSymmetric
        ((1 / 2 : ℝ) * t + (i : ℝ) / (2 * (2 : ℝ) ^ k x.length)) =
      countEigenvaluesGe (D.acceptOp x) (D.isPositive_acceptOp x).isSymmetric t := by
  dsimp only
  let x_i := shiftAffineInput k x i
  let D' := shiftAffineDQC1 D k hk
  let n := x.length
  let kn := k n
  have hNin : x_i.length = n + kn := length_shiftAffineInput k x i
  have hdec : decodeMonotoneLen k x_i.length = n := hNin ▸ decodeMonotoneLen_add hmono n
  have htake : x_i.take n = x := List.take_left
  have hdrop : (x_i.drop n).take kn = List.ofFn fun r : Fin kn => i.testBit r :=
    drop_shiftAffineInput k x i
  have hw_eq : D'.witnessLength x_i = D.witnessLength x :=
    shiftAffineDQC1_witnessLength D hk hmono x i
  let w := D.witnessLength x
  let m := D.width x
  have hwm : w ≤ m := D.witnessLength_le_width x
  have hm0 : 0 < m := D.width_pos x
  let v_base := 5 * kn + 4
  let N := D'.width x_i
  have hN_eq : N = v_base + m := by
    change 5 * (if decodeMonotoneLen k x_i.length + k (decodeMonotoneLen k x_i.length) =
        x_i.length then k (decodeMonotoneLen k x_i.length) else 0) + 4 +
        D.width (x_i.take (decodeMonotoneLen k x_i.length)) = _
    rw [hdec, ite_eq_left hNin.symm, htake]
  have hanc_eq : D'.ancillaLength x_i = v_base + D.ancillaLength x := by
    rw [D'.ancillaLength_eq_sub, D.ancillaLength_eq_sub, hw_eq]
    omega
  let α : ℝ := 1 / 2
  let β : ℝ := (i : ℝ) / (2 * (2 : ℝ) ^ kn)
  let A_rhs : Qubits w →ₗ[ℂ] Qubits w :=
    (α : ℂ) • D.acceptOp x + (β : ℂ) • LinearMap.id
  have hS_rhs : A_rhs.IsSymmetric := by
    intro u v
    simp only [A_rhs, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [(D.isPositive_acceptOp x).isSymmetric u v]
  let i_bits : List Bool := List.ofFn fun r : Fin kn => i.testBit r
  let baseRest : Fin N → Bool := fun q =>
    if 2 + kn ≤ (q : ℕ) ∧ (q : ℕ) < 2 + 2 * kn then i.testBit ((q : ℕ) - (2 + kn)) else false
  have hcl_set : IsClassical N (setBitsCodes (2 + kn) i_bits) :=
    isClassical_setBitsCodes i_bits (by simp only [i_bits, List.length_ofFn]; omega)
  have hstage1 (ψ : Qubits (D'.witnessLength x_i)) :
      Circuit.eval (Circuit.ofCodes N
        (setBitsCodes (2 + kn) i_bits ++ (D.gates x).map (GateCode.shift v_base)))
        (embedState (D'.witnessQubits x_i) (fun _ => false) ψ) =
      embedState (blockEmb v_base (by omega : v_base + m ≤ N)) baseRest
        (Circuit.eval (Circuit.ofCodes m (D.gates x))
          (embedState (D.witnessQubits x) (fun _ => false) (castQubitsEquiv hw_eq ψ))) := by
    rw [Circuit.ofCodes_append, Circuit.eval_append]
    have hset_state :
        Circuit.eval (Circuit.ofCodes N (setBitsCodes (2 + kn) i_bits))
          (embedState (D'.witnessQubits x_i) (fun _ => false) ψ) =
        embedState (blockEmb v_base (by omega : v_base + m ≤ N)) baseRest
          (embedState (D.witnessQubits x) (fun _ => false) (castQubitsEquiv hw_eq ψ)) := by
      rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_smul, map_smul, map_smul, map_smul, map_smul, embedState_ket,
        Circuit.eval_ofCodes_ket hcl_set, castQubitsEquiv_ket hw_eq, embedState_ket, embedState_ket]
      congr 2
      refine funext_readBit fun p => ?_
      rw [readBit_classicalRun_setBitsCodes i_bits (by simp only [i_bits, List.length_ofFn]; omega)]
      set lhsArr := glue (D'.witnessQubits x_i) z (fun _ => false)
      set rhsArr := glue (blockEmb v_base (by omega : v_base + m ≤ N))
        (glue (D.witnessQubits x) (fun j : Fin w => z ⟨j.1, hw_eq.symm ▸ j.2⟩) (fun _ => false))
        baseRest
      by_cases hpN : p < N
      · rw [readBit_of_lt lhsArr hpN, readBit_of_lt rhsArr hpN]
        dsimp only [lhsArr, rhsArr]
        rw [glue_blockEmb_apply]
        dsimp only
        by_cases hpi : 2 + kn ≤ p ∧ p < 2 + kn + i_bits.length
        · have hpi' : 2 + kn ≤ p ∧ p < 2 + 2 * kn := by
            simp only [i_bits, List.length_ofFn] at hpi; omega
          rw [ite_eq_left hpi, dite_eq_right (by omega)]
          have hz0 : glue (D'.witnessQubits x_i) z (fun _ => false) ⟨p, hpN⟩ = false := by
            rw [D'.glue_witnessQubits_apply, dite_eq_right (by dsimp only; omega)]
          rw [hz0, Bool.false_xor]
          simp only [baseRest, ite_eq_left hpi', i_bits, List.getD_eq_getElem?_getD,
            List.getElem?_ofFn, dite_eq_left (by omega : p - (2 + kn) < kn)]
          rfl
        · have hpi' : ¬ (2 + kn ≤ p ∧ p < 2 + 2 * kn) := by
            simp only [i_bits, List.length_ofFn] at hpi; omega
          rw [ite_eq_right hpi]
          by_cases hpv : v_base ≤ p ∧ p < v_base + m
          · rw [dite_eq_left hpv, D'.glue_witnessQubits_apply, D.glue_witnessQubits_apply]
            by_cases hpw : D.ancillaLength x ≤ p - v_base ∧ p - v_base < D.ancillaLength x + w
            · rw [dite_eq_left hpw, dite_eq_left (by omega : D'.ancillaLength x_i ≤ p ∧
                p < D'.ancillaLength x_i + D'.witnessLength x_i)]
              congr 1; ext; dsimp only; omega
            · rw [dite_eq_right hpw, dite_eq_right (by dsimp only; omega)]
          · rw [dite_eq_right hpv, D'.glue_witnessQubits_apply]
            simp only [baseRest, ite_eq_right hpi']
            rw [dite_eq_right (by omega)]
      · rw [readBit_of_le lhsArr (not_lt.mp hpN), readBit_of_le rhsArr (not_lt.mp hpN),
          ite_eq_right (by simp only [i_bits, List.length_ofFn]; omega)]
    rw [hset_state, Circuit.ofCodes_map_shift (by omega : v_base + m ≤ N) (D.wellFormed x),
      Circuit.eval_mapWires_embedState]
  have hinner (ψk ψi : Qubits (D'.witnessLength x_i)) :
      inner ℂ ψk (D'.acceptOp x_i ψi) =
        inner ℂ (castQubitsEquiv hw_eq ψk) (A_rhs (castQubitsEquiv hw_eq ψi)) := by
    rw [D'.inner_acceptOp, D'.acceptMap_eq, D'.acceptMap_eq]
    have hgates_eq : D'.gates x_i =
        (setBitsCodes (2 + kn) i_bits ++ (D.gates x).map (GateCode.shift v_base)) ++
          affineShiftTailCodes v_base 1 (2 + kn) (2 + 2 * kn) (5 * kn + 3) kn := by
      change (let n0 := decodeMonotoneLen k x_i.length
        let k_eff := if n0 + k n0 = x_i.length then k n0 else 0
        let x0 := x_i.take n0
        let ib := (x_i.drop n0).take k_eff
        setBitsCodes (2 + k_eff) ib ++
          (D.gates x0).map (GateCode.shift (5 * k_eff + 4)) ++
          affineShiftTailCodes (5 * k_eff + 4) 1 (2 + k_eff) (2 + 2 * k_eff)
            (5 * k_eff + 3) k_eff) = _
      dsimp only
      rw [hdec, ite_eq_left hNin.symm, htake, hdrop]
    change inner ℂ
        (restrictOutcomes (accepting N)
          (Circuit.eval (Circuit.ofCodes N (D'.gates x_i))
            (embedState (D'.witnessQubits x_i) (fun _ => false) ψk)))
        (restrictOutcomes (accepting N)
          (Circuit.eval (Circuit.ofCodes N (D'.gates x_i))
            (embedState (D'.witnessQubits x_i) (fun _ => false) ψi))) = _
    rw [hgates_eq, Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_append,
      hstage1 ψk, hstage1 ψi]
    have htail := inner_affineShiftTail (m := m) (k := kn) (N := N) (v_base := v_base)
      (coin := 1) (i_base := 2 + kn) (scratch_base := 2 + 2 * kn) (out := 5 * kn + 3)
      hm0 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
      (fun j u h => by
        have := congrArg Fin.val h; simp only [blockEmb_apply_val] at this; omega)
      (Or.inr (by omega))
      (by omega)
      (fun j u => by simp only [blockEmb_apply_val]; omega)
      (fun u r => by simp only [blockEmb_apply_val]; omega)
      baseRest
      (fun u => by
        simp only [baseRest, blockEmb_apply_val]
        exact ite_eq_right (by omega))
      (fun s hs => by
        rw [readBit_of_lt baseRest (by omega)]
        simp only [baseRest]
        exact ite_eq_right (by omega))
      (by rw [readBit_of_lt baseRest (by omega)]
          simp only [baseRest]
          exact ite_eq_right (by omega))
      (Circuit.eval (Circuit.ofCodes m (D.gates x))
        (embedState (D.witnessQubits x) (fun _ => false) (castQubitsEquiv hw_eq ψk)))
      (Circuit.eval (Circuit.ofCodes m (D.gates x))
        (embedState (D.witnessQubits x) (fun _ => false) (castQubitsEquiv hw_eq ψi)))
    have hiVal : bitNat (fun r => readBit baseRest (2 + kn + r)) kn = i := by
      have hcongr : bitNat (fun r => readBit baseRest (2 + kn + r)) kn =
          bitNat (fun r => i.testBit r) kn := by
        refine bitNat_congr fun r hr => ?_
        rw [readBit_of_lt baseRest (by omega)]
        simp only [baseRest, ite_eq_left (by omega : 2 + kn ≤ 2 + kn + r ∧ 2 + kn + r < 2 + 2 * kn),
          Nat.add_sub_cancel_left]
      rw [hcongr, bitNat_testBit i kn hi]
    rw [htail, hiVal]
    have hD_inner :
        inner ℂ
          (restrictOutcomes (accepting m)
            (Circuit.eval (Circuit.ofCodes m (D.gates x))
              (embedState (D.witnessQubits x) (fun _ => false) (castQubitsEquiv hw_eq ψk))))
          (restrictOutcomes (accepting m)
            (Circuit.eval (Circuit.ofCodes m (D.gates x))
              (embedState (D.witnessQubits x) (fun _ => false) (castQubitsEquiv hw_eq ψi)))) =
        inner ℂ (castQubitsEquiv hw_eq ψk) (D.acceptOp x (castQubitsEquiv hw_eq ψi)) := by
      rw [D.inner_acceptOp, D.acceptMap_eq, D.acceptMap_eq]
    have hU_inner :
        inner ℂ
          (Circuit.eval (Circuit.ofCodes m (D.gates x))
            (embedState (D.witnessQubits x) (fun _ => false) (castQubitsEquiv hw_eq ψk)))
          (Circuit.eval (Circuit.ofCodes m (D.gates x))
            (embedState (D.witnessQubits x) (fun _ => false) (castQubitsEquiv hw_eq ψi))) =
        inner ℂ (castQubitsEquiv hw_eq ψk) (castQubitsEquiv hw_eq ψi) := by
      rw [(Circuit.eval (Circuit.ofCodes m (D.gates x))).inner_map_map,
        (embedState (D.witnessQubits x) (fun _ => false)).inner_map_map]
    rw [hD_inner, hU_inner]
    simp only [A_rhs, α, β, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_add_right, inner_smul_right]
    push_cast
    rfl
  rw [countEigenvaluesGe_cast hw_eq (D'.acceptOp x_i) _ A_rhs hS_rhs hinner,
    countEigenvaluesGe_affine (D.acceptOp x) (D.isPositive_acceptOp x).isSymmetric
      (by norm_num : (0 : ℝ) < α) β _ hS_rhs]
  congr 1
  dsimp only [α, β]
  ring

end ShiftAffineDQC1

/-! ### Part 6: Lemma 1 (`lem:equiv-sharp-QP-defs`, `main.tex:528-539`) -/

section Lemma1

/-- **Lemma 1 (forward inclusion)**: `#BQP ⊆ #BQP_{(c,s)}`. Every length-dependent `#BQP` relation
is trivially an input-dependent `#BQP_{(c,s)}` relation. -/
theorem lemma1_sharpBQP_subset_inputGap : SharpBQP ⊆ SharpBQPInputGap := by
  intro r hr
  obtain ⟨V, c, s, hgap, hr⟩ := mem_SharpBQP.mp hr
  rw [mem_SharpBQPInputGap]
  refine ⟨V, fun x => c x.length, fun x => s x.length, ?_, fun x => ?_⟩
  · obtain ⟨q, hq⟩ := hgap.exists_gap
    refine ⟨hgap.computable_c.comp ComputableInPolyTime.length_bits,
      hgap.computable_s.comp ComputableInPolyTime.length_bits,
      fun x => hgap.nonneg_s x.length, fun x => hgap.le_one_c x.length,
      ⟨q + Polynomial.C 1, fun x => ?_⟩⟩
    have h1 := hq x.length
    have hlt : (1 : ℝ) / (((q.eval x.length + 1 : ℕ) : ℝ) + 1) <
        (1 : ℝ) / (((q.eval x.length : ℕ) : ℝ) + 1) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      push_cast; linarith
    simpa [Polynomial.eval_add] using hlt.trans_le h1
  · rw [hr x]
    ext y
    rw [mem_sharpBQPInterval, mem_sharpBQPInputInterval]

/-- **Lemma 1 (exact dyadic-shift membership)**: for any uniform verifier `V` and monotone
polynomially-bounded-exponent `k : ℕ → ℕ`, the dyadic-shift verifier `shiftAffineVerifier V k hk`
realizes the exact shifted intervals `[N_{≥ (M - i)/M}(𝒱_x) .. N_{≥ (M - i)/M - 1/(4M)}(𝒱_x)]`
with fixed length-dependent thresholds `c'(N_in) = 1/2`, `s'(N_in) = 1/2 - 1/(8 M)` and identical
witness length `V.witnessLength |x|`. -/
theorem lemma1_dyadic_shift_mem_sharpBQP (V : UniformVerifierFamily) {k : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary) (hmono : Monotone k)
    (hpow : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary) :
    let V' := shiftAffineVerifier V k hk
    let c' : ℕ → ℚ := fun _ => 1 / 2
    let s' : ℕ → ℚ := fun N_in =>
      1 / 2 - 1 / (8 * ((2 ^ k (decodeMonotoneLen k N_in) : ℕ) : ℚ))
    HasInversePolyGap c' s' ∧
    sharpBQPInterval V' c' s' ∈ SharpBQP ∧
    ∀ (x : List Bool) {i : ℕ} (_hi : i < 2 ^ k x.length),
      sharpBQPInterval V' c' s' (shiftAffineInput k x i) =
        Set.Icc
          (countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric
            (((2 ^ k x.length : ℝ) - (i : ℝ)) / (2 ^ k x.length : ℝ)))
          (countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric
            (((2 ^ k x.length : ℝ) - (i : ℝ)) / (2 ^ k x.length : ℝ) -
              1 / (4 * (2 ^ k x.length : ℝ)))) := by
  dsimp only
  let V' := shiftAffineVerifier V k hk
  let c' : ℕ → ℚ := fun _ => 1 / 2
  let s' : ℕ → ℚ := fun N_in =>
    1 / 2 - 1 / (8 * ((2 ^ k (decodeMonotoneLen k N_in) : ℕ) : ℚ))
  have hdec := computableInPolyTime_decodeMonotoneLen hk
  have hM_poly : ComputableInPolyTime (fun N_in => 2 ^ k (decodeMonotoneLen k N_in))
      encUnary encUnary := hpow.comp hdec
  have hgap : HasInversePolyGap c' s' := by
    obtain ⟨C, d, hbound⟩ := hM_poly.polyBounded_length.exists_le
    refine ⟨ComputableInPolyTime.const _, ?_, ?_, fun _ => by norm_num,
      ⟨Polynomial.C (8 * C) * (Polynomial.X + Polynomial.C 1) ^ d, fun N_in => ?_⟩⟩
    · have hM_rat : ComputableInPolyTime
          (fun N_in => ((2 ^ k (decodeMonotoneLen k N_in) : ℕ) : ℚ)) encUnary encRat :=
        ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hM_poly)
      dsimp only [s']
      fun_prop
    · intro N_in
      have hpos : (1 : ℚ) ≤ ((2 ^ k (decodeMonotoneLen k N_in) : ℕ) : ℚ) := by
        exact_mod_cast Nat.one_le_two_pow
      have h8 : (1 : ℚ) / (8 * ((2 ^ k (decodeMonotoneLen k N_in) : ℕ) : ℚ)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      dsimp only [s']; linarith
    · have hb := hbound N_in
      simp only [encUnary_apply, List.length_replicate] at hb
      have hM_pos : (0 : ℝ) < (2 ^ k (decodeMonotoneLen k N_in) : ℕ) := by positivity
      have hle : (8 : ℝ) * (2 ^ k (decodeMonotoneLen k N_in) : ℕ) ≤
          (((Polynomial.C (8 * C) *
            (Polynomial.X + Polynomial.C 1) ^ d).eval N_in : ℕ) : ℝ) + 1 := by
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_X]
        have hbR : ((2 ^ k (decodeMonotoneLen k N_in) : ℕ) : ℝ) ≤
            (C : ℝ) * ((N_in : ℝ) + 1) ^ d := by exact_mod_cast hb
        push_cast at hbR ⊢
        linarith
      simp only [c', s', Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat,
        Rat.cast_natCast, sub_sub_cancel]
      exact one_div_le_one_div_of_le (by positivity) hle
  refine ⟨hgap, mem_SharpBQP.mpr ⟨V', c', s', hgap, fun _ => rfl⟩, fun x {i} hi => ?_⟩
  have hdec_x : decodeMonotoneLen k (shiftAffineInput k x i).length = x.length := by
    rw [length_shiftAffineInput, decodeMonotoneLen_add hmono]
  have hM0 : (2 : ℝ) ^ k x.length ≠ 0 := by positivity
  have hc_eq : (c' (shiftAffineInput k x i).length : ℝ) =
      (1 / 2 : ℝ) * (((2 : ℝ) ^ k x.length - (i : ℝ)) / (2 : ℝ) ^ k x.length) +
        (i : ℝ) / (2 * (2 : ℝ) ^ k x.length) := by
    simp only [c', Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    field_simp [hM0]; ring
  have hs_eq : (s' (shiftAffineInput k x i).length : ℝ) =
      (1 / 2 : ℝ) * (((2 : ℝ) ^ k x.length - (i : ℝ)) / (2 : ℝ) ^ k x.length -
          1 / (4 * (2 : ℝ) ^ k x.length)) +
        (i : ℝ) / (2 * (2 : ℝ) ^ k x.length) := by
    simp only [s', hdec_x]
    push_cast
    field_simp [hM0]; ring
  ext y
  rw [mem_sharpBQPInterval, Set.mem_Icc, hc_eq, hs_eq,
    countEigenvaluesGe_shiftAffineVerifier V hk hmono x hi _,
    countEigenvaluesGe_shiftAffineVerifier V hk hmono x hi _]

/-- Polynomial-time agreement counter on a `List Bool` matching `mwMatchCount`. -/
private def mwMatchCountList (b : List Bool) : ℕ :=
  b.zipIdx.countP fun p => if p.2 = 0 then p.1 else (p.1 == b.getD (p.2 - 1) false)

private theorem mwMatchCountList_ofFn {L : ℕ} (b : Fin L → Bool) :
    mwMatchCountList (List.ofFn b) = mwMatchCount L b := by
  unfold mwMatchCountList
  rw [mwMatchCount_eq_card, List.countP_eq_length_filter]
  have hzip : (List.ofFn b).zipIdx =
      (List.finRange L).map fun t : Fin L => (b t, (t : ℕ)) := by
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    simp [List.getElem_zipIdx]
  rw [hzip, List.filter_map, List.length_map]
  have hcard :
      ((List.finRange L).filter fun t : Fin L =>
        if (t : ℕ) = 0 then b t else (b t == (List.ofFn b).getD ((t : ℕ) - 1) false)).length =
      ((Finset.univ : Finset (Fin L)).filter fun t => mwMatchBit b t = true).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange L).filter _)]
    congr 1
    ext t
    rw [List.mem_toFinset, List.mem_filter, Finset.mem_filter]
    simp only [List.mem_finRange, Finset.mem_univ, true_and]
    by_cases ht : (t : ℕ) = 0
    · have hLpos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) t.isLt
      have ht0 : t = ⟨0, hLpos⟩ := Fin.ext ht
      rw [ht0, mwMatchBit_zero]
      simp
    · have hpos : 0 < (t : ℕ) := Nat.pos_of_ne_zero ht
      rw [mwMatchBit_of_pos b t hpos]
      simp [ht, List.getD_eq_getElem?_getD, show (t : ℕ) - 1 < L by omega]
  exact hcard

private theorem computableInPolyTime_mwMatchCountList :
    ComputableInPolyTime mwMatchCountList encBits encUnary := by
  have hlist : ComputableInPolyTime (fun b : List Bool => b) encBits (encList encBool) :=
    (Turing.MultiTapeTM.bits_encList_polyTime encBool).1
  have hzip : ComputableInPolyTime (fun b : List Bool => b.zipIdx)
      encBits (encList (encPair encBool encUnary)) :=
    (ComputableInPolyTime.zipIdx encBool).comp hlist
  have hpred : ComputableInPolyTime
      (fun q : List Bool × (Bool × ℕ) =>
        if q.2.2 = 0 then q.2.1 else (q.2.1 == q.1.getD (q.2.2 - 1) false))
      (encPair encBits (encPair encBool encUnary)) encBool := by
    have hcond : ComputableInPolyTime
        (fun q : List Bool × (Bool × ℕ) => decide (q.2.2 = 0))
        (encPair encBits (encPair encBool encUnary)) encBool :=
      ComputableInPolyTime.unary_beq
        (by fun_prop : ComputableInPolyTime (fun q : List Bool × (Bool × ℕ) => q.2.2)
          (encPair encBits (encPair encBool encUnary)) encUnary)
        (ComputableInPolyTime.const 0)
    have hprev : ComputableInPolyTime
        (fun q : List Bool × (Bool × ℕ) => q.1.getD (q.2.2 - 1) false)
        (encPair encBits (encPair encBool encUnary)) encBool :=
      ComputableInPolyTime.bitsGetDWithInput
        (ComputableInPolyTime.fst encBits (encPair encBool encUnary))
        (by fun_prop : ComputableInPolyTime (fun q : List Bool × (Bool × ℕ) => q.2.2 - 1)
          (encPair encBits (encPair encBool encUnary)) encUnary)
        false
    have hbeq : ComputableInPolyTime
        (fun q : List Bool × (Bool × ℕ) => q.2.1 == q.1.getD (q.2.2 - 1) false)
        (encPair encBits (encPair encBool encUnary)) encBool := by fun_prop
    simpa only [decide_eq_true_eq] using
      ComputableInPolyTime.ite hcond (by fun_prop) hbeq
  unfold mwMatchCountList
  exact ComputableInPolyTime.countPWithInput hzip hpred

/-- **Lemma 1 (sound refinement direction)**: for EVERY input-dependent `#BQP_{(c,s)}` relation
`r ∈ SharpBQPInputGap`, there exists a standard constant-threshold `#BQP` relation `r' ∈ SharpBQP`
(with thresholds `(2/3, 1/3)` and identical witness length) refining `r`, i.e., `∀ x, r' x ⊆ r x`.
Consequently every exact output or additive-error approximation of `r'` is also one for `r`. -/
theorem lemma1_inputGap_refinement_sharpBQP {r : List Bool → Set ℕ} (hr : r ∈ SharpBQPInputGap) :
    ∃ r' ∈ SharpBQP, ∀ x, r' x ⊆ r x := by
  obtain ⟨V, c, s, hgap, hr_eq⟩ := mem_SharpBQPInputGap.mp hr
  obtain ⟨q, hq⟩ := hgap.exists_gap
  let L : ℕ → ℕ := fun n => 8 * (q.eval n + 1) ^ 2
  have hL : ComputableInPolyTime L encUnary encUnary := by dsimp only [L]; fun_prop
  have hL_mono : Monotone L := by
    intro a b hab
    dsimp only [L]
    have hq_mono : q.eval a ≤ q.eval b := by
      have hpoly : ∀ p : Polynomial ℕ, p.eval a ≤ p.eval b := fun p => by
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ =>
          simp only [Polynomial.eval_add]; exact Nat.add_le_add ih₁ ih₂
        | monomial k c =>
          simp only [Polynomial.eval_monomial]
          exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab k)
      exact hpoly q
    exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (Nat.add_le_add_right hq_mono 1) 2)
  -- Classical post-processing decision function: decode n from word.length = n + L n,
  -- split word = x ++ b, and accept iff mwMatchCountList b > ((c x + s x) / 2) * L n.
  let dec : List Bool → Bool := fun word =>
    let n := decodeMonotoneLen L word.length
    let x := word.take n
    let b := word.drop n
    decide (((c x + s x) / 2) * ((L n : ℕ) : ℚ) < ((mwMatchCountList b : ℕ) : ℚ))
  have hdec : ComputableInPolyTime dec encBits encBool := by
    have hdn := (computableInPolyTime_decodeMonotoneLen hL).comp ComputableInPolyTime.length_bits
    have hx : ComputableInPolyTime
        (fun word : List Bool => word.take (decodeMonotoneLen L word.length)) encBits encBits :=
      ComputableInPolyTime.bitsTakeWithInput ComputableInPolyTime.id' hdn
    have hb : ComputableInPolyTime
        (fun word : List Bool => word.drop (decodeMonotoneLen L word.length)) encBits encBits :=
      ComputableInPolyTime.bitsDropWithInput ComputableInPolyTime.id' hdn
    have hc : ComputableInPolyTime (fun word => c (word.take (decodeMonotoneLen L word.length)))
        encBits encRat := hgap.computable_c.comp hx
    have hs : ComputableInPolyTime (fun word => s (word.take (decodeMonotoneLen L word.length)))
        encBits encRat := hgap.computable_s.comp hx
    have hLn : ComputableInPolyTime
        (fun word : List Bool => ((L (decodeMonotoneLen L word.length) : ℕ) : ℚ))
        encBits encRat :=
      ComputableInPolyTime.rat_natCast.comp
        (ComputableInPolyTime.unary_to_binary.comp (hL.comp hdn))
    have hcnt : ComputableInPolyTime
        (fun word : List Bool =>
          ((mwMatchCountList (word.drop (decodeMonotoneLen L word.length)) : ℕ) : ℚ))
        encBits encRat :=
      ComputableInPolyTime.rat_natCast.comp
        (ComputableInPolyTime.unary_to_binary.comp (computableInPolyTime_mwMatchCountList.comp hb))
    have hlhs : ComputableInPolyTime
        (fun word : List Bool =>
          ((c (word.take (decodeMonotoneLen L word.length)) +
            s (word.take (decodeMonotoneLen L word.length))) / 2) *
          ((L (decodeMonotoneLen L word.length) : ℕ) : ℚ))
        encBits encRat :=
      ComputableInPolyTime.rat_mul'
        (ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_add' hc hs)
          (ComputableInPolyTime.const 2))
        hLn
    dsimp only [dec]
    exact ComputableInPolyTime.rat_lt' hlhs hcnt
  let V' := strongAmplifyPostproc V L hL dec hdec
  refine ⟨sharpBQPInterval V' (fun _ => 2 / 3) (fun _ => 1 / 3),
    mem_SharpBQP.mpr
      ⟨V', fun _ => 2 / 3, fun _ => 1 / 3, hasInversePolyGap_two_thirds_one_third, fun _ => rfl⟩,
    fun x y hy => ?_⟩
  rw [hr_eq x, mem_sharpBQPInputInterval]
  rw [mem_sharpBQPInterval] at hy
  let n := x.length
  let Ln := L n
  let mid : ℚ := (c x + s x) / 2
  have hmid_nonneg : (0 : ℚ) ≤ mid := by
    have hs0 : (0 : ℝ) ≤ s x := by exact_mod_cast hgap.nonneg_s x
    have hle := hgap.le x
    have hc0 : (0 : ℚ) ≤ c x := by exact_mod_cast (show (0 : ℝ) ≤ c x by linarith)
    have hs0q := hgap.nonneg_s x
    dsimp only [mid]; linarith
  let Tx : ℕ := ⌊(mid : ℝ) * (Ln : ℝ)⌋₊
  have hdec_iff (b : Fin Ln → Bool) :
      dec (x ++ List.ofFn b) = true ↔ Tx < mwMatchCount Ln b := by
    have hlen : (x ++ List.ofFn b).length = n + Ln := by simp [n, Ln]
    have hdn : decodeMonotoneLen L (x ++ List.ofFn b).length = n := by
      rw [hlen, decodeMonotoneLen_add hL_mono]
    have htake : (x ++ List.ofFn b).take n = x := List.take_left
    have hdrop : (x ++ List.ofFn b).drop n = List.ofFn b := by simp [n]
    simp only [dec, hdn, htake, hdrop, mwMatchCountList_ofFn, decide_eq_true_eq]
    have hcast : (mid * (Ln : ℚ) < (mwMatchCount Ln b : ℚ)) ↔
        (mid : ℝ) * (Ln : ℝ) < (mwMatchCount Ln b : ℝ) := by exact_mod_cast Iff.rfl
    rw [hcast]
    exact (Nat.floor_lt (mul_nonneg (by exact_mod_cast hmid_nonneg) (Nat.cast_nonneg _))).symm
  let hS := (V.isPositive_acceptOp x).isSymmetric
  let hS' := (V'.isPositive_acceptOp x).isSymmetric
  let f : ℝ → ℝ := fun lam =>
    ∑ j ∈ (Finset.range (Ln + 1)).filter (fun j : ℕ => Tx < j),
      (Ln.choose j : ℝ) * lam ^ j * (1 - lam) ^ (Ln - j)
  have hmap : ∀ i, V'.acceptOp x (hS.eigenvectorBasis rfl i) =
      (f (hS.eigenvalues rfl i) : ℂ) • hS.eigenvectorBasis rfl i := by
    intro i
    rw [strongAmplifyPostproc_acceptOp_eigenvector V L hL dec hdec x i]
    congr 2
    have hfilt :
        (Finset.univ : Finset (Fin Ln → Bool)).filter (fun b => dec (x ++ List.ofFn b) = true) =
        (Finset.univ : Finset (Fin Ln → Bool)).filter (fun b => Tx < mwMatchCount Ln b) := by
      ext b; simp [hdec_iff]
    rw [hfilt, sum_mwMatchCount_gt_eq_binomial_tail]
  have heig_bounds (i : Fin (Module.finrank ℂ (Qubits (V.witnessLength n)))) :
      0 ≤ hS.eigenvalues rfl i ∧ hS.eigenvalues rfl i ≤ 1 := by
    refine ⟨(V.isPositive_acceptOp x).nonneg_eigenvalues rfl i, ?_⟩
    rw [hS.eigenvalues_eq_re_inner rfl i, V.re_inner_acceptOp]
    have hle := V.acceptProb_le x (hS.eigenvectorBasis rfl i)
    rwa [(hS.eigenvectorBasis rfl).norm_eq_one i, one_pow] at hle
  let δ : ℝ := ((c x : ℝ) - (s x : ℝ)) / 2
  have hgap_x : (1 : ℝ) / (((q.eval n : ℕ) : ℝ) + 1) < (c x : ℝ) - (s x : ℝ) := hq x
  have hδ_pos : 0 < δ := by
    have : (0 : ℝ) < 1 / (((q.eval n : ℕ) : ℝ) + 1) := by positivity
    dsimp only [δ]; linarith
  have hexp_le : Real.exp (-2 * (Ln : ℝ) * δ ^ 2) < 1 / 3 := by
    set qn : ℝ := ((q.eval n : ℕ) : ℝ)
    have hqpos : (0 : ℝ) < qn + 1 := by positivity
    have h4 : (4 : ℝ) ≤ 2 * (Ln : ℝ) * δ ^ 2 := by
      have hδ_ge : (1 : ℝ) / (2 * (qn + 1)) < δ := by
        dsimp only [δ, qn] at hgap_x ⊢
        have : (1 : ℝ) / (2 * (qn + 1)) = (1 / (qn + 1)) / 2 := by
          field_simp [hqpos.ne']
        linarith
      have hpos_d : (0 : ℝ) < 1 / (2 * (qn + 1)) := by positivity
      have hsq : (1 / (2 * (qn + 1))) ^ 2 ≤ δ ^ 2 :=
        sq_le_sq' (by linarith) hδ_ge.le
      have hLn_cast : (Ln : ℝ) = 8 * (qn + 1) ^ 2 := by
        dsimp only [Ln, L, qn]; push_cast; ring
      rw [hLn_cast]
      have h1 : 2 * (8 * (qn + 1) ^ 2) * (1 / (2 * (qn + 1))) ^ 2 = 4 := by
        field_simp [hqpos.ne']; ring
      nlinarith
    have h5 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have hexp4 : Real.exp (-4 : ℝ) ≤ 1 / 5 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h5
    have hmono_exp : Real.exp (-2 * (Ln : ℝ) * δ ^ 2) ≤ Real.exp (-4 : ℝ) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hTx_le : (Tx : ℝ) ≤ (Ln : ℝ) * ((c x : ℝ) - δ) := by
    have hmid_eq : (mid : ℝ) = (c x : ℝ) - δ := by
      dsimp only [mid, δ]; push_cast; ring
    rw [← hmid_eq, mul_comm (Ln : ℝ)]
    exact Nat.floor_le (mul_nonneg (by exact_mod_cast hmid_nonneg) (Nat.cast_nonneg _))
  have hTx_ge : (Ln : ℝ) * ((s x : ℝ) + δ) ≤ (Tx : ℝ) + 1 := by
    have hmid_eq : (mid : ℝ) = (s x : ℝ) + δ := by
      dsimp only [mid, δ]; push_cast; ring
    rw [← hmid_eq, mul_comm (Ln : ℝ)]
    exact (Nat.lt_floor_add_one _).le
  have hcnt1 : countEigenvaluesGe (V'.acceptOp x) hS' ((2 / 3 : ℚ) : ℝ) =
      ((Finset.univ : Finset (Fin (Module.finrank ℂ (Qubits (V.witnessLength n))))).filter
        fun i => ((2 / 3 : ℚ) : ℝ) ≤ f (hS.eigenvalues rfl i)).card :=
    countEigenvaluesGe_of_same_eigenbasis (V.acceptOp x) (V'.acceptOp x) hS hS' f hmap _
  have hcnt2 : countEigenvaluesGe (V'.acceptOp x) hS' ((1 / 3 : ℚ) : ℝ) =
      ((Finset.univ : Finset (Fin (Module.finrank ℂ (Qubits (V.witnessLength n))))).filter
        fun i => ((1 / 3 : ℚ) : ℝ) ≤ f (hS.eigenvalues rfl i)).card :=
    countEigenvaluesGe_of_same_eigenbasis (V.acceptOp x) (V'.acceptOp x) hS hS' f hmap _
  have hlo : countEigenvaluesGe (V.acceptOp x) hS (c x) ≤
      countEigenvaluesGe (V'.acceptOp x) hS' ((2 / 3 : ℚ) : ℝ) := by
    rw [hcnt1, countEigenvaluesGe_eq_card]
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    obtain ⟨h0, h1⟩ := heig_bounds i
    have hge := strongAmplify_eigenvalue_ge (L := Ln) (T := Tx) h0 h1 hδ_pos.le (by nlinarith)
    norm_num at *
    linarith
  have hhi : countEigenvaluesGe (V'.acceptOp x) hS' ((1 / 3 : ℚ) : ℝ) ≤
      countEigenvaluesGe (V.acceptOp x) hS (s x) := by
    rw [hcnt2, countEigenvaluesGe_eq_card]
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hlt
    push Not at hlt
    obtain ⟨h0, h1⟩ := heig_bounds i
    have hle := strongAmplify_eigenvalue_le (L := Ln) (T := Tx) h0 h1 hδ_pos.le (by nlinarith)
    norm_num at *
    linarith
  exact ⟨hlo.trans hy.1, hy.2.trans hhi⟩

/-- **Counterexample to literal interval equality in the proof of Lemma 1 (`main.tex:534-538`)**:
on the 1-witness-qubit diagonal PSD operator `H = diag(3/5, 2/5)` with thresholds `c = 7/10` and
`s = 3/10`, the original interval is `[N_{≥ 7/10}(H) .. N_{≥ 3/10}(H)] = [0 .. 2] = {0, 1, 2}`.
For any amplified operator `H'` sharing the eigenbasis with eigenvalues `f(3/5) ≥ 2/3` and
`f(2/5) ≤ 1/3` (as produced by any threshold-`1/2` QSVT or Marriott–Watrous step amplifier),
`[N_{≥ 2/3}(H') .. N_{≥ 1/3}(H')] = {1}`, which is a **strict** subset of `{0, 1, 2}`:
`0` and `2` lie in the original `#BQP_{(c,s)}` interval but not in the amplified `#BQP` interval. -/
theorem lemma1_qsvt_strict_subset_counterexample :
    ∃ (H : Qubits 1 →ₗ[ℂ] Qubits 1) (hH : H.IsSymmetric)
      (H' : Qubits 1 →ₗ[ℂ] Qubits 1) (hH' : H'.IsSymmetric),
      let r_orig := Set.Icc (countEigenvaluesGe H hH (7 / 10 : ℝ))
        (countEigenvaluesGe H hH (3 / 10 : ℝ))
      let r_amp := Set.Icc (countEigenvaluesGe H' hH' (2 / 3 : ℝ))
        (countEigenvaluesGe H' hH' (1 / 3 : ℝ))
      r_orig = Set.Icc 0 2 ∧ r_amp = Set.Icc 1 1 ∧ r_amp ⊂ r_orig := by
  let b : OrthonormalBasis (Fin 1 → Bool) ℂ (Qubits 1) := EuclideanSpace.basisFun (Fin 1 → Bool) ℂ
  let μ : (Fin 1 → Bool) → ℝ := fun z => if z 0 then 3 / 5 else 2 / 5
  let μ' : (Fin 1 → Bool) → ℝ := fun z => if z 0 then 4 / 5 else 1 / 5
  let H : Qubits 1 →ₗ[ℂ] Qubits 1 :=
    { toFun := fun v => WithLp.toLp 2 (fun z => (μ z : ℂ) * v.ofLp z)
      map_add' := fun u v => by ext z; simp [mul_add]
      map_smul' := fun c v => by ext z; simp [mul_left_comm] }
  let H' : Qubits 1 →ₗ[ℂ] Qubits 1 :=
    { toFun := fun v => WithLp.toLp 2 (fun z => (μ' z : ℂ) * v.ofLp z)
      map_add' := fun u v => by ext z; simp [mul_add]
      map_smul' := fun c v => by ext z; simp [mul_left_comm] }
  have hH_apply (z : Fin 1 → Bool) : H (b z) = (μ z : ℂ) • b z := by
    ext w
    simp only [H, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      b, EuclideanSpace.basisFun_apply]
    by_cases hwz : w = z
    · subst hwz; rfl
    · simp [EuclideanSpace.single, hwz]
  have hH'_apply (z : Fin 1 → Bool) : H' (b z) = (μ' z : ℂ) • b z := by
    ext w
    simp only [H', LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      b, EuclideanSpace.basisFun_apply]
    by_cases hwz : w = z
    · subst hwz; rfl
    · simp [EuclideanSpace.single, hwz]
  have hH : H.IsSymmetric := by
    intro u v
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, H, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun z _ => by ring
  have hH' : H'.IsSymmetric := by
    intro u v
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, H', LinearMap.coe_mk,
      AddHom.coe_mk, Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun z _ => by ring
  refine ⟨H, hH, H', hH', ?_⟩
  have h0 : countEigenvaluesGe H hH (7 / 10 : ℝ) = 0 := by
    rw [countEigenvaluesGe_eq_card_eigenbasis H hH b μ hH_apply]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun z _ => ?_)
    dsimp only [μ]; cases z 0 <;> norm_num
  have h2 : countEigenvaluesGe H hH (3 / 10 : ℝ) = 2 := by
    rw [countEigenvaluesGe_eq_card_eigenbasis H hH b μ hH_apply]
    have hfilt : (Finset.univ.filter fun z : Fin 1 → Bool => (3 / 10 : ℝ) ≤ μ z) = Finset.univ := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      dsimp only [μ]; cases z 0 <;> norm_num
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    norm_num
  have h1a : countEigenvaluesGe H' hH' (2 / 3 : ℝ) = 1 := by
    rw [countEigenvaluesGe_eq_card_eigenbasis H' hH' b μ' hH'_apply]
    have hfilt : (Finset.univ.filter fun z : Fin 1 → Bool => (2 / 3 : ℝ) ≤ μ' z) =
        {fun _ => true} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hz; funext i; fin_cases i
        dsimp only [μ'] at hz; cases h : z 0 <;> simp [h] at hz ⊢; norm_num at hz
      · rintro rfl; dsimp only [μ']; norm_num
    rw [hfilt, Finset.card_singleton]
  have h1b : countEigenvaluesGe H' hH' (1 / 3 : ℝ) = 1 := by
    rw [countEigenvaluesGe_eq_card_eigenbasis H' hH' b μ' hH'_apply]
    have hfilt : (Finset.univ.filter fun z : Fin 1 → Bool => (1 / 3 : ℝ) ≤ μ' z) =
        {fun _ => true} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hz; funext i; fin_cases i
        dsimp only [μ'] at hz; cases h : z 0 <;> simp [h] at hz ⊢; norm_num at hz
      · rintro rfl; dsimp only [μ']; norm_num
    rw [hfilt, Finset.card_singleton]
  dsimp only
  rw [h0, h2, h1a, h1b]
  refine ⟨rfl, rfl, Set.ssubset_iff_subset_ne.mpr ⟨fun y hy => by simp at hy ⊢; omega, fun h => ?_⟩⟩
  have h0in : (0 : ℕ) ∈ Set.Icc (1 : ℕ) 1 := h.symm ▸ (by simp : (0 : ℕ) ∈ Set.Icc 0 2)
  simp at h0in

end Lemma1

end Papers.arxiv_2411_02602
