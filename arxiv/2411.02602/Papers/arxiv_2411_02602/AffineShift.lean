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


public import Papers.arxiv_2411_02602.MarriottWatrous
public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine Eigenvalue Shift Circuits for Uniform Quantum Verifiers

Constructs the `O(log M)`-ancilla reversible `k`-bit strict comparator `ltVarCodes`, the shared
affine-shift quantum gadget `(1/2) • H + (i / (2 * 2^k)) • 1` (`affineShiftTailCodes`,
`inner_affineShiftTail`), and the witness-preserving `UniformVerifierFamily` `shiftAffineVerifier`.

## Main definitions

* `Papers.arxiv_2411_02602.decodeMonotoneLen`: polynomial-time inverse of `n ↦ n + k(n)`.
* `Papers.arxiv_2411_02602.bitNat`, `Papers.arxiv_2411_02602.ltVarCodes`: reversible
  `k`-bit strict comparator using `7k` gates and `3k + 1` ancillas.
* `Papers.arxiv_2411_02602.shiftAffineInput`, `Papers.arxiv_2411_02602.shiftAffineVerifier`:
  witness-preserving affine eigenvalue-shift verifier realizing `(1/2) • H + (i / (2 * 2^k)) • 1`.

## Main results

* `Papers.arxiv_2411_02602.inner_affineShiftTail`: shared quantum core for affine eigenvalue
  shifts.
* `Papers.arxiv_2411_02602.countEigenvaluesGe_shiftAffineVerifier`: exact eigenvalue-count shift
  for `shiftAffineVerifier`.

## References

* Mason L. Rhodes, Sam Slezak, Anirban Chowdhury, Yiğit Subaşı,
  *Quantum Approximate Counting with Additive Error: Hardness and Optimality*, `arXiv:2411.02602`,
  Lemma 1 (`lem:equiv-sharp-QP-defs`), Theorems 1 & 4.
-/

public section

namespace Papers.arxiv_2411_02602

open Cslib Cslib.Quantum Cslib.Complexity
open GateCode Turing.MultiTapeTM
open Finset Module
open scoped InnerProductSpace

/-! ### Part 1: Inverting `n ↦ n + k(n)` for monotone `k` -/

section MonotoneLength

/-- Given `k : ℕ → ℕ`, recover `n ≤ m` with `n + k n = m` (or `0` if none exists). -/
@[expose] def decodeMonotoneLen (k : ℕ → ℕ) (m : ℕ) : ℕ :=
  ((List.range (m + 1)).find? fun n => decide (n + k n = m)).getD 0

theorem decodeMonotoneLen_le (k : ℕ → ℕ) (m : ℕ) : decodeMonotoneLen k m ≤ m := by
  unfold decodeMonotoneLen
  cases h : (List.range (m + 1)).find? (fun n => decide (n + k n = m)) with
  | none => simp
  | some n =>
    have hmem := List.mem_of_find?_eq_some h
    have hlt := List.mem_range.mp hmem
    simp; omega

theorem decodeMonotoneLen_add {k : ℕ → ℕ} (hk : Monotone k) (n : ℕ) :
    decodeMonotoneLen k (n + k n) = n := by
  unfold decodeMonotoneLen
  have huniq : ∀ a ∈ List.range (n + k n + 1), decide (a + k a = n + k n) = true → a = n := by
    intro a _ ha
    rw [decide_eq_true_eq] at ha
    rcases lt_trichotomy a n with hlt | rfl | hgt
    · have := hk hlt.le; omega
    · rfl
    · have := hk hgt.le; omega
  have hmem : n ∈ List.range (n + k n + 1) := List.mem_range.mpr (by omega)
  have hsome : ∃ a, (List.range (n + k n + 1)).find? (fun a => decide (a + k a = n + k n)) =
      some a := by
    rw [← Option.isSome_iff_exists, List.find?_isSome]
    exact ⟨n, hmem, by simp⟩
  obtain ⟨a, ha⟩ := hsome
  have ha_eq : a = n :=
    huniq a (List.mem_of_find?_eq_some ha)
      (List.find?_some (p := fun a => decide (a + k a = n + k n)) ha)
  rw [ha, ha_eq]
  rfl

theorem computableInPolyTime_decodeMonotoneLen {k : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary) :
    ComputableInPolyTime (decodeMonotoneLen k) encUnary encUnary := by
  have hpred : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 + k p.2 = p.1))
      (encPair encUnary encUnary) encBool := by
    have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 + k p.2)
        (encPair encUnary encUnary) encUnary := by fun_prop
    have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1)
        (encPair encUnary encUnary) encUnary := by fun_prop
    exact ComputableInPolyTime.unary_beq h1 h2
  have hfind : ComputableInPolyTime
      (fun m => (List.range (m + 1)).find? fun n => decide (n + k n = m))
      encUnary (encOption encUnary) :=
    ComputableInPolyTime.findWithInput
      (by fun_prop : ComputableInPolyTime (fun m : ℕ => List.range (m + 1)) encUnary
        (encList encUnary))
      hpred
  unfold decodeMonotoneLen
  exact (ComputableInPolyTime.optionGetD (enc := encUnary)).comp
    (hfind.prod (ComputableInPolyTime.const 0))

end MonotoneLength

/-! ### Part 2: Binary natural values and `O(log M)`-ancilla reversible comparator `ltVarCodes` -/

section BitComparator

/-- Unsigned little-endian value of the first `k` bits of `f : ℕ → Bool`. -/
@[expose] def bitNat (f : ℕ → Bool) (k : ℕ) : ℕ :=
  ∑ t ∈ Finset.range k, if f t then 2 ^ t else 0

@[simp] theorem bitNat_zero (f : ℕ → Bool) : bitNat f 0 = 0 := by
  simp [bitNat]

theorem bitNat_succ (f : ℕ → Bool) (k : ℕ) :
    bitNat f (k + 1) = bitNat f k + if f k then 2 ^ k else 0 := by
  simp [bitNat, Finset.sum_range_succ]

theorem bitNat_congr {f g : ℕ → Bool} {k : ℕ} (h : ∀ t < k, f t = g t) :
    bitNat f k = bitNat g k := by
  unfold bitNat
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [h t (Finset.mem_range.mp ht)]

theorem bitNat_lt_two_pow (f : ℕ → Bool) (k : ℕ) : bitNat f k < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [bitNat_succ, pow_succ]
    cases f k <;> simp <;> omega

theorem bitNat_testBit (m k : ℕ) (hm : m < 2 ^ k) :
    bitNat (fun t => m.testBit t) k = m := by
  induction k generalizing m with
  | zero => simp at hm; simp [hm]
  | succ k ih =>
    rw [bitNat_succ]
    have hmod_lt : m % 2 ^ k < 2 ^ k := Nat.mod_lt m (by positivity)
    have hcongr : bitNat (fun t => m.testBit t) k = bitNat (fun t => (m % 2 ^ k).testBit t) k := by
      refine bitNat_congr fun t ht => ?_
      rw [Nat.testBit_mod_two_pow]
      simp [ht]
    rw [hcongr, ih (m % 2 ^ k) hmod_lt]
    have hdiv_lt : m / 2 ^ k < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ, mul_comm] using hm
    have htb : m.testBit k = decide (m / 2 ^ k = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : m / 2 ^ k % 2 = m / 2 ^ k := Nat.mod_eq_of_lt hdiv_lt
      rw [this]
    rw [htb]
    have hdm := Nat.mod_add_div m (2 ^ k)
    have h01 : m / 2 ^ k = 0 ∨ m / 2 ^ k = 1 := by
      revert hdiv_lt; generalize m / 2 ^ k = d; omega
    rcases h01 with h0 | h1
    · simp only [h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      simp only [h0, mul_zero, add_zero] at hdm
      exact hdm
    · simp only [h1, decide_true, ↓reduceIte]
      simp only [h1, mul_one] at hdm
      exact hdm

theorem testBit_bitNat (f : ℕ → Bool) (k : ℕ) {t : ℕ} (ht : t < k) :
    (bitNat f k).testBit t = f t := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    rw [bitNat_succ]
    have hlt := bitNat_lt_two_pow f k
    by_cases htk : t < k
    · cases hfk : f k
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact ih htk
      · simp only [↓reduceIte]
        have hmod : (bitNat f k + 2 ^ k) % 2 ^ k = bitNat f k := by
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        have h1 : ((bitNat f k + 2 ^ k) % 2 ^ k).testBit t = (bitNat f k + 2 ^ k).testBit t := by
          rw [Nat.testBit_mod_two_pow]; simp [htk]
        rw [← h1, hmod]
        exact ih htk
    · have hteq : t = k := by omega
      subst t
      rw [Nat.testBit_eq_decide_div_mod_eq]
      cases hfk : f k
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.div_eq_of_lt hlt,
          Nat.zero_mod]
        rfl
      · simp only [↓reduceIte]
        have hdiv : (bitNat f k + 2 ^ k) / 2 ^ k = 1 := by
          rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlt]
        simp [hdiv]

theorem card_lt_bitNat (i k : ℕ) (hi : i ≤ 2 ^ k) :
    ((Finset.univ : Finset (Fin k → Bool)).filter fun r =>
      bitNat (fun t => if h : t < k then r ⟨t, h⟩ else false) k < i).card = i := by
  conv_rhs => rw [← Finset.card_range i]
  refine Finset.card_nbij'
    (fun r => bitNat (fun t => if h : t < k then r ⟨t, h⟩ else false) k)
    (fun m => fun t : Fin k => m.testBit t) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range] at hr ⊢
    exact hr
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and] at hm ⊢
    have hcongr : bitNat (fun t => if h : t < k then m.testBit t else false) k =
        bitNat (fun t => m.testBit t) k := bitNat_congr fun t ht => by simp [ht]
    rw [hcongr, bitNat_testBit m k (lt_of_lt_of_le hm hi)]
    exact hm
  · intro r _
    funext t
    have h := testBit_bitNat (fun j => if h : j < k then r ⟨j, h⟩ else false) k t.2
    simpa [t.2] using h
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_range] at hm
    dsimp only
    have hcongr : bitNat (fun t => if h : t < k then m.testBit t else false) k =
        bitNat (fun t => m.testBit t) k := bitNat_congr fun t ht => by simp [ht]
    rw [hcongr, bitNat_testBit m k (lt_of_lt_of_le hm hi)]

/-- Stage `t` of the reversible `k`-bit strict comparator `ltVarCodes`: uses `7` classical gates
to compute `c_{t+1} = (!r_t && i_t) ^^ ((r_t == i_t) && c_t)` at wire `scratch_base + 2*k + t + 1`.
-/
@[expose] def ltVarStage (r_base i_base scratch_base k t : ℕ) : List GateCode :=
  [(false, scratch_base + t, []),
   (false, scratch_base + t, [r_base + t]),
   (false, scratch_base + k + t, []),
   (false, scratch_base + k + t, [r_base + t]),
   (false, scratch_base + k + t, [i_base + t]),
   (false, scratch_base + 2 * k + t + 1, [scratch_base + t, i_base + t]),
   (false, scratch_base + 2 * k + t + 1, [scratch_base + k + t, scratch_base + 2 * k + t])]

/-- Reversible `k`-bit strict comparator: tests `bitNat r k < bitNat i k` into wire
`scratch_base + 3 * k`, using `7 * k` classical gates and `3 * k + 1` zero-initialized ancillas
`scratch_base .. scratch_base + 3 * k`. -/
@[expose] def ltVarCodes (r_base i_base scratch_base k : ℕ) : List GateCode :=
  (List.range k).flatMap (ltVarStage r_base i_base scratch_base k)

theorem isClassical_ltVarCodes {r_base i_base scratch_base k N : ℕ}
    (hr : r_base + k ≤ scratch_base) (hi : i_base + k ≤ scratch_base)
    (hs : scratch_base + 3 * k + 1 ≤ N) :
    IsClassical N (ltVarCodes r_base i_base scratch_base k) := by
  unfold ltVarCodes ltVarStage
  refine IsClassical.flatMap fun t ht => ?_
  have ht := List.mem_range.mp ht
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨rfl, by simp, ?_, ?_⟩ <;> simp <;> omega

theorem readBit_classicalRun_ltVarCodes {r_base i_base scratch_base k N : ℕ}
    (hr : r_base + k ≤ scratch_base) (hi : i_base + k ≤ scratch_base)
    (hs : scratch_base + 3 * k + 1 ≤ N) (Y : Fin N → Bool)
    (hzero : ∀ s < 3 * k + 1, readBit Y (scratch_base + s) = false) :
    (∀ p < scratch_base,
      readBit (classicalRun (ltVarCodes r_base i_base scratch_base k) Y) p = readBit Y p) ∧
    (∀ p, scratch_base + 3 * k + 1 ≤ p →
      readBit (classicalRun (ltVarCodes r_base i_base scratch_base k) Y) p = readBit Y p) ∧
    readBit (classicalRun (ltVarCodes r_base i_base scratch_base k) Y) (scratch_base + 3 * k) =
      decide (bitNat (fun t => readBit Y (r_base + t)) k <
        bitNat (fun t => readBit Y (i_base + t)) k) := by
  let rFun : ℕ → Bool := fun t => readBit Y (r_base + t)
  let iFun : ℕ → Bool := fun t => readBit Y (i_base + t)
  have haux : ∀ j ≤ k,
      let Z := classicalRun ((List.range j).flatMap (ltVarStage r_base i_base scratch_base k)) Y
      (∀ p < scratch_base, readBit Z p = readBit Y p) ∧
      (∀ p, scratch_base + 3 * k + 1 ≤ p → readBit Z p = readBit Y p) ∧
      (∀ t, j ≤ t → t < k → readBit Z (scratch_base + t) = false) ∧
      (∀ t, j ≤ t → t < k → readBit Z (scratch_base + k + t) = false) ∧
      (∀ t, j ≤ t → t < k → readBit Z (scratch_base + 2 * k + t + 1) = false) ∧
      readBit Z (scratch_base + 2 * k + j) = decide (bitNat rFun j < bitNat iFun j) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun t _ ht => hzero t (by omega),
        fun t _ ht => by simpa [Nat.add_assoc] using hzero (k + t) (by omega),
        fun t _ ht => by simpa [Nat.add_assoc] using hzero (2 * k + t + 1) (by omega), ?_⟩
      simpa [Nat.add_assoc] using hzero (2 * k) (by omega)
    | succ j ih =>
      obtain ⟨hlo, hhi, hnr, heq, hc0, hcj⟩ := ih (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, classicalRun_append]
      set Z := classicalRun ((List.range j).flatMap (ltVarStage r_base i_base scratch_base k)) Y
      have hstage_ne : ∀ p, p ≠ scratch_base + j → p ≠ scratch_base + k + j →
          p ≠ scratch_base + 2 * k + j + 1 →
          readBit (classicalRun (ltVarStage r_base i_base scratch_base k j) Z) p = readBit Z p := by
        intro p h1 h2 h3
        refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) Z
        simp only [ltVarStage, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [GateCode.target_mk] <;> omega
      refine ⟨fun p hp => (hstage_ne p (by omega) (by omega) (by omega)).trans (hlo p hp),
        fun p hp => (hstage_ne p (by omega) (by omega) (by omega)).trans (hhi p hp),
        fun t ht1 ht2 =>
          (hstage_ne _ (by omega) (by omega) (by omega)).trans (hnr t (by omega) ht2),
        fun t ht1 ht2 =>
          (hstage_ne _ (by omega) (by omega) (by omega)).trans (heq t (by omega) ht2),
        fun t ht1 ht2 =>
          (hstage_ne _ (by omega) (by omega) (by omega)).trans (hc0 t (by omega) ht2),
        ?_⟩
      -- Evaluate the 7 gates of stage j directly
      have hZ_r : readBit Z (r_base + j) = rFun j := hlo _ (by omega)
      have hZ_i : readBit Z (i_base + j) = iFun j := hlo _ (by omega)
      have hZ_nr : readBit Z (scratch_base + j) = false := hnr j le_rfl (by omega)
      have hZ_eq : readBit Z (scratch_base + k + j) = false := heq j le_rfl (by omega)
      have hZ_c1 : readBit Z (scratch_base + 2 * k + j + 1) = false := hc0 j le_rfl (by omega)
      have hlt_nr : scratch_base + j < N := by omega
      have hlt_eq : scratch_base + k + j < N := by omega
      have hlt_c1 : scratch_base + 2 * k + j + 1 < N := by omega
      have hne_nr_r : r_base + j ≠ scratch_base + j := by omega
      have hne_eq_r : r_base + j ≠ scratch_base + k + j := by omega
      have hne_eq_i : i_base + j ≠ scratch_base + k + j := by omega
      have hne_nr_eq : scratch_base + j ≠ scratch_base + k + j := by omega
      have hne_c1_nr : scratch_base + j ≠ scratch_base + 2 * k + j + 1 := by omega
      have hne_c1_eq : scratch_base + k + j ≠ scratch_base + 2 * k + j + 1 := by omega
      have hne_c1_i : i_base + j ≠ scratch_base + 2 * k + j + 1 := by omega
      have hne_c1_cj : scratch_base + 2 * k + j ≠ scratch_base + 2 * k + j + 1 := by omega
      have hne_cj_nr : scratch_base + 2 * k + j ≠ scratch_base + j := by omega
      have hne_cj_eq : scratch_base + 2 * k + j ≠ scratch_base + k + j := by omega
      have hne_i_nr : i_base + j ≠ scratch_base + j := by omega
      have hstep :
          readBit (classicalRun (ltVarStage r_base i_base scratch_base k j) Z)
            (scratch_base + 2 * k + j + 1) =
          ((!rFun j && iFun j) ^^
            ((!(rFun j ^^ iFun j)) && decide (bitNat rFun j < bitNat iFun j))) := by
        simp only [ltVarStage, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
          GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true,
          hlt_nr, hlt_eq, hlt_c1, and_self, decide_true,
          hne_nr_r, hne_eq_r, hne_eq_i, hne_nr_eq, hne_c1_eq, hne_c1_cj,
          hne_cj_nr, hne_cj_eq, hne_i_nr, Ne.symm hne_nr_eq, Ne.symm hne_c1_nr, Ne.symm hne_c1_eq,
          false_and, decide_false, Bool.false_and, Bool.xor_false, Bool.true_and,
          hZ_r, hZ_i, hZ_nr, hZ_eq, hZ_c1, hcj]
        cases rFun j <;> cases iFun j <;> cases decide (bitNat rFun j < bitNat iFun j) <;> rfl
      rw [show scratch_base + 2 * k + (j + 1) = scratch_base + 2 * k + j + 1 by omega, hstep,
        bitNat_succ, bitNat_succ]
      have hrlt := bitNat_lt_two_pow rFun j
      have hilt := bitNat_lt_two_pow iFun j
      cases hrj : rFun j <;> cases hij : iFun j
      · simp
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.not_false, Bool.true_and,
          Bool.false_xor, Bool.not_true, Bool.false_and, Bool.xor_false]
        exact (decide_eq_true (by omega)).symm
      · simp only [↓reduceIte, Bool.false_eq_true, add_zero, Bool.not_true, Bool.false_and,
          Bool.xor_false]
        exact (decide_eq_false (by omega)).symm
      · simp
  obtain ⟨hlo, hhi, _, _, _, hfin⟩ := haux k le_rfl
  refine ⟨hlo, hhi, ?_⟩
  simpa [ltVarCodes, show scratch_base + 3 * k = scratch_base + 2 * k + k by omega] using hfin

theorem computableInPolyTime_ltVarCodes {γ : Type} {enc : γ ↪ List Bool}
    {r_base i_base scratch_base k : γ → ℕ}
    (hr : ComputableInPolyTime r_base enc encUnary)
    (hi : ComputableInPolyTime i_base enc encUnary)
    (hs : ComputableInPolyTime scratch_base enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime
      (fun c => ltVarCodes (r_base c) (i_base c) (scratch_base c) (k c))
      enc (encList encGateCode) := by
  have hstage : ComputableInPolyTime
      (fun p : γ × ℕ => ltVarStage (r_base p.1) (i_base p.1) (scratch_base p.1) (k p.1) p.2)
      (encPair enc encUnary) (encList encGateCode) := by
    unfold ltVarStage
    fun_prop
  unfold ltVarCodes
  exact ComputableInPolyTime.flatMapWith hstage ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hk)

end BitComparator

/-! ### Part 3: Shared quantum core for affine eigenvalue shift `(1/2) • H + (i / (2 * 2^k)) • 1` -/

section AffineShiftCore

/-- Classical + Hadamard tail appending the coin & `k`-bit random register, `ltVarCodes`, 3-gate
multiplexer into `out`, and swap into wire `0`. Uses `r_base = coin + 1`. -/
@[expose] def affineShiftTailCodes (v_base coin i_base scratch_base out k : ℕ) : List GateCode :=
  hadamardCodes coin (k + 1) ++
    ltVarCodes (coin + 1) i_base scratch_base k ++
    [(false, out, [v_base]), (false, out, [coin, v_base]),
      (false, out, [coin, scratch_base + 3 * k])] ++
    swapCodes out

/-- Classical post-processing gates of the affine-shift circuit after Hadamard preparation. -/
@[expose] def affineShiftPostCodes (v_base coin i_base scratch_base out k : ℕ) : List GateCode :=
  ltVarCodes (coin + 1) i_base scratch_base k ++
    [(false, out, [v_base]), (false, out, [coin, v_base]),
      (false, out, [coin, scratch_base + 3 * k])] ++
    swapCodes out

theorem affineShiftTailCodes_eq_append (v_base coin i_base scratch_base out k : ℕ) :
    affineShiftTailCodes v_base coin i_base scratch_base out k =
      hadamardCodes coin (k + 1) ++
        affineShiftPostCodes v_base coin i_base scratch_base out k := by
  simp only [affineShiftTailCodes, affineShiftPostCodes, List.append_assoc]

theorem isClassical_affineShiftPostCodes {v_base coin i_base scratch_base out k N : ℕ}
    (hv_coin : v_base ≠ coin) (hv_out : v_base ≠ out) (hcoin_out : coin ≠ out)
    (hcoin_lt : coin < N) (hv_lt : v_base < N)
    (hcr : coin + 1 + k ≤ scratch_base) (his : i_base + k ≤ scratch_base)
    (hsout : scratch_base + 3 * k + 1 ≤ out) (houtN : out < N) (hout0 : 0 < out) :
    IsClassical N (affineShiftPostCodes v_base coin i_base scratch_base out k) := by
  unfold affineShiftPostCodes
  refine IsClassical.append.mpr ⟨IsClassical.append.mpr
    ⟨isClassical_ltVarCodes hcr his (by omega), ?_⟩, isClassical_swapCodes hout0 houtN⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> refine ⟨rfl, by simp, ?_, ?_⟩ <;> simp <;> omega

/-- **Shared affine-shift inner-product theorem**: given a shifted circuit block at `v_base` of
width `m`, followed by `affineShiftTailCodes`, the accepting inner product on any two states
`Φk, Φi : Qubits m` is `(1/2) ⟨Π_acc Φk | Π_acc Φi⟩ + (i / (2 * 2^k)) ⟨Φk | Φi⟩`. -/
theorem inner_affineShiftTail {m k N v_base coin i_base scratch_base out : ℕ}
    (hm : 0 < m) (hvmN : v_base + m ≤ N) (hcrN : coin + (k + 1) ≤ N)
    (hcr_s : coin + 1 + k ≤ scratch_base) (hi_s : i_base + k ≤ scratch_base)
    (hs_out : scratch_base + 3 * k + 1 ≤ out) (houtN : out < N) (hout0 : 0 < out)
    (hv_disj_cr : ∀ (j : Fin m) (t : Fin (k + 1)),
      blockEmb v_base hvmN j ≠ blockEmb coin hcrN t)
    (hv_lt_s : v_base + m ≤ scratch_base ∨ out < v_base)
    (hv_out : v_base ≠ out)
    (hi_disj_v : ∀ (j : Fin m) (t : Fin k), (blockEmb v_base hvmN j : ℕ) ≠ i_base + t)
    (hi_disj_cr : ∀ (t : Fin (k + 1)) (u : Fin k), (blockEmb coin hcrN t : ℕ) ≠ i_base + u)
    (baseRest : Fin N → Bool)
    (hbase_cr : ∀ t : Fin (k + 1), baseRest (blockEmb coin hcrN t) = false)
    (hbase_s : ∀ s < 3 * k + 1, readBit baseRest (scratch_base + s) = false)
    (hbase_out : readBit baseRest out = false)
    (Φk Φi : Qubits m) :
    let tail := affineShiftTailCodes v_base coin i_base scratch_base out k
    let iVal := bitNat (fun t => readBit baseRest (i_base + t)) k
    inner ℂ
      (restrictOutcomes (accepting N)
        (Circuit.eval (Circuit.ofCodes N tail) (embedState (blockEmb v_base hvmN) baseRest Φk)))
      (restrictOutcomes (accepting N)
        (Circuit.eval (Circuit.ofCodes N tail) (embedState (blockEmb v_base hvmN) baseRest Φi))) =
    ((1 / 2 : ℝ) : ℂ) *
      inner ℂ (restrictOutcomes (accepting m) Φk) (restrictOutcomes (accepting m) Φi) +
    (((iVal : ℝ) / (2 * (2 : ℝ) ^ k)) : ℂ) * inner ℂ Φk Φi := by
  dsimp only
  let post := affineShiftPostCodes v_base coin i_base scratch_base out k
  have hv_coin : v_base ≠ coin := by
    have := hv_disj_cr ⟨0, hm⟩ ⟨0, Nat.succ_pos k⟩
    intro h; apply this; ext; simp only [blockEmb_apply_val]; omega
  have hcl_post : IsClassical N post :=
    isClassical_affineShiftPostCodes hv_coin hv_out (by omega) (by omega) (by omega)
      hcr_s hi_s hs_out houtN hout0
  have htail_split : affineShiftTailCodes v_base coin i_base scratch_base out k =
      hadamardCodes coin (k + 1) ++ post := by
    simp only [affineShiftTailCodes, post, affineShiftPostCodes, List.append_assoc]
  let s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let Ψ : Qubits m → Qubits N := fun Φ =>
    ∑ cr : Fin (k + 1) → Bool,
      s ^ (k + 1) • embedState (blockEmb v_base hvmN) (glue (blockEmb coin hcrN) cr baseRest) Φ
  have hhad (Φ : Qubits m) :
      Circuit.eval (Circuit.ofCodes N (hadamardCodes coin (k + 1)))
        (embedState (blockEmb v_base hvmN) baseRest Φ) = Ψ Φ := by
    rw [← sum_smul_ket Φ, map_sum, map_sum]
    simp_rw [map_smul, embedState_ket]
    have hstep (u : Fin m → Bool) :
        Circuit.eval (Circuit.ofCodes N (hadamardCodes coin (k + 1)))
          (ket (glue (blockEmb v_base hvmN) u baseRest)) =
        ∑ cr : Fin (k + 1) → Bool,
          s ^ (k + 1) • ket (glue (blockEmb v_base hvmN) u
            (glue (blockEmb coin hcrN) cr baseRest)) := by
      rw [eval_hadamardCodes_ket hcrN _ (fun t => by
        rw [glue_of_not _ _ _ (fun j => hv_disj_cr j t), hbase_cr t])]
      refine Finset.sum_congr rfl fun cr _ => ?_
      congr 2
      funext p
      by_cases hp1 : ∃ t : Fin (k + 1), blockEmb coin hcrN t = p
      · obtain ⟨t, rfl⟩ := hp1
        rw [glue_apply_emb, glue_of_not _ _ _ (fun j => hv_disj_cr j t), glue_apply_emb]
      · rw [glue_of_not _ _ _ (fun t h => hp1 ⟨t, h⟩)]
        by_cases hp2 : ∃ j : Fin m, blockEmb v_base hvmN j = p
        · obtain ⟨j, rfl⟩ := hp2
          rw [glue_apply_emb, glue_apply_emb]
        · rw [glue_of_not _ _ _ (fun j h => hp2 ⟨j, h⟩),
            glue_of_not _ _ _ (fun j h => hp2 ⟨j, h⟩),
            glue_of_not _ _ _ (fun t h => hp1 ⟨t, h⟩)]
    simp_rw [hstep, smul_sum, smul_comm (_ : ℂ) (s ^ (k + 1))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun cr _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    rw [← sum_smul_ket Φ, map_sum]
    refine Finset.sum_congr rfl fun u _ => by rw [map_smul, embedState_ket]
  rw [htail_split, Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_append,
    hhad Φk, hhad Φi, inner_restrictOutcomes]
  simp_rw [Circuit.eval_ofCodes_apply hcl_post]
  have hbij :
      ∑ y ∈ accepting N,
        star ((Ψ Φk).ofLp (classicalUnrun post y)) * (Ψ Φi).ofLp (classicalUnrun post y) =
      ∑ y : Fin N → Bool,
        if classicalRun post y ∈ accepting N then
          star ((Ψ Φk).ofLp y) * (Ψ Φi).ofLp y else 0 := by
    rw [← Finset.univ_inter (accepting N), ← Finset.sum_ite_mem Finset.univ (accepting N)]
    let ePost : (Fin N → Bool) ≃ (Fin N → Bool) :=
      ⟨classicalRun post, classicalUnrun post,
        classicalUnrun_classicalRun hcl_post, classicalRun_classicalUnrun hcl_post⟩
    symm
    refine Fintype.sum_equiv ePost _ _ fun y => ?_
    simp only [Finset.mem_inter, Finset.mem_univ, true_and, ePost, Equiv.coe_fn_mk,
      classicalUnrun_classicalRun hcl_post]
  rw [hbij]
  have hΨ_apply (Φ : Qubits m) (y : Fin N → Bool) :
      (Ψ Φ).ofLp y =
      if AgreeOff (blockEmb v_base hvmN) y
          (glue (blockEmb coin hcrN) (y ∘ blockEmb coin hcrN) baseRest) then
        s ^ (k + 1) * Φ.ofLp (y ∘ blockEmb v_base hvmN)
      else 0 := by
    dsimp only [Ψ]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp_rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, embedState_apply, mul_ite, mul_zero]
    rw [Finset.sum_eq_single (y ∘ blockEmb coin hcrN)]
    · intro cr _ hne
      refine ite_eq_right fun hagree => hne ?_
      funext t
      have h := hagree (blockEmb coin hcrN t) (fun j => hv_disj_cr j t)
      simpa [glue_apply_emb] using h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  -- On any valid y, post accepts iff ((!y coin && y v_base) || (y coin && bitNat r < iVal))
  have hpost_acc (y : Fin N → Bool)
      (hy : AgreeOff (blockEmb v_base hvmN) y
        (glue (blockEmb coin hcrN) (y ∘ blockEmb coin hcrN) baseRest)) :
      classicalRun post y ∈ accepting N ↔
        if y (blockEmb coin hcrN ⟨0, Nat.succ_pos k⟩) = false then
          y ∘ blockEmb v_base hvmN ∈ accepting m
        else
          bitNat (fun t => if h : t < k then
            (y ∘ blockEmb coin hcrN) ⟨t + 1, by omega⟩ else false) k <
            bitNat (fun t => readBit baseRest (i_base + t)) k := by
    have hy_zero_s : ∀ q < 3 * k + 1, readBit y (scratch_base + q) = false := by
      intro q hq
      rw [readBit_of_lt _ (by omega)]
      have hnotv : ∀ j : Fin m, blockEmb v_base hvmN j ≠ ⟨scratch_base + q, by omega⟩ := by
        intro j hj; have := congrArg Fin.val hj; simp only [blockEmb_apply_val] at this; omega
      have hnotc : ∀ t : Fin (k + 1), blockEmb coin hcrN t ≠ ⟨scratch_base + q, by omega⟩ := by
        intro t ht; have := congrArg Fin.val ht; simp only [blockEmb_apply_val] at this; omega
      rw [hy _ hnotv, glue_of_not _ _ _ hnotc, ← readBit_of_lt baseRest (by omega)]
      exact hbase_s q hq
    have hy_out0 : readBit y out = false := by
      rw [readBit_of_lt _ houtN]
      have hnotv : ∀ j : Fin m, blockEmb v_base hvmN j ≠ ⟨out, houtN⟩ := by
        intro j hj; have := congrArg Fin.val hj; simp only [blockEmb_apply_val] at this; omega
      have hnotc : ∀ t : Fin (k + 1), blockEmb coin hcrN t ≠ ⟨out, houtN⟩ := by
        intro t ht; have := congrArg Fin.val ht; simp only [blockEmb_apply_val] at this; omega
      rw [hy _ hnotv, glue_of_not _ _ _ hnotc, ← readBit_of_lt baseRest houtN]
      exact hbase_out
    have hy_i : ∀ t < k, readBit y (i_base + t) = readBit baseRest (i_base + t) := by
      intro t ht
      rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)]
      have hnotv : ∀ j : Fin m, blockEmb v_base hvmN j ≠ ⟨i_base + t, by omega⟩ := by
        intro j hj; exact hi_disj_v j ⟨t, ht⟩ (congrArg Fin.val hj)
      have hnotc : ∀ u : Fin (k + 1), blockEmb coin hcrN u ≠ ⟨i_base + t, by omega⟩ := by
        intro u hu; exact hi_disj_cr u ⟨t, ht⟩ (congrArg Fin.val hu)
      rw [hy _ hnotv, glue_of_not _ _ _ hnotc]
    obtain ⟨hlt_lo, hlt_hi, hlt_res⟩ :=
      readBit_classicalRun_ltVarCodes hcr_s hi_s (by omega) y hy_zero_s
    let yl := classicalRun (ltVarCodes (coin + 1) i_base scratch_base k) y
    have hyl_out : readBit yl out = false := (hlt_hi out hs_out).trans hy_out0
    have hyl_coin : readBit yl coin = readBit y coin := hlt_lo coin (by omega)
    have hyl_v : readBit yl v_base = readBit y v_base := by
      rcases hv_lt_s with h1 | h2
      · exact hlt_lo v_base (by omega)
      · exact hlt_hi v_base (by omega)
    have hyl_res : readBit yl (scratch_base + 3 * k) =
        decide (bitNat (fun t => readBit y (coin + 1 + t)) k <
          bitNat (fun t => readBit y (i_base + t)) k) := hlt_res
    rw [mem_accepting (by omega : 0 < N),
      ← readBit_fin (classicalRun post y) ⟨0, by omega⟩]
    simp only [post, affineShiftPostCodes, classicalRun_append]
    rw [readBit_classicalRun_swapCodes hout0 houtN]
    change (readBit (classicalRun [(false, out, [v_base]), (false, out, [coin, v_base]),
      (false, out, [coin, scratch_base + 3 * k])] yl) out = true) ↔ _
    simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, GateCode.target_mk,
      GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true, houtN, and_self,
      decide_true, hv_out, show coin ≠ out by omega,
      show scratch_base + 3 * k ≠ out by omega, false_and, decide_false, Bool.false_and,
      Bool.xor_false, Bool.true_and, hyl_out, hyl_coin, hyl_v, hyl_res]
    have hy_coin_eq : readBit y coin = y (blockEmb coin hcrN ⟨0, Nat.succ_pos k⟩) := by
      rw [readBit_of_lt _ (by omega)]; congr 1; ext; simp only [blockEmb_apply_val]; omega
    have hy_v_eq : readBit y v_base = (y ∘ blockEmb v_base hvmN) ⟨0, hm⟩ := by
      rw [readBit_of_lt _ (by omega), Function.comp_apply]
      congr 1; ext; simp only [blockEmb_apply_val]; omega
    have hbit_r : bitNat (fun t => readBit y (coin + 1 + t)) k =
        bitNat (fun t =>
          if h : t < k then (y ∘ blockEmb coin hcrN) ⟨t + 1, by omega⟩ else false) k := by
      refine bitNat_congr fun t ht => ?_
      rw [dite_eq_left ht, readBit_of_lt _ (by omega), Function.comp_apply]
      congr 1; ext; simp only [blockEmb_apply_val]; omega
    have hbit_i : bitNat (fun t => readBit y (i_base + t)) k =
        bitNat (fun t => readBit baseRest (i_base + t)) k :=
      bitNat_congr hy_i
    rw [hy_coin_eq, hy_v_eq, hbit_r, hbit_i, mem_accepting hm]
    cases y (blockEmb coin hcrN ⟨0, Nat.succ_pos k⟩) <;> simp
  -- Split sum over y into sum over cr : Fin (k + 1) → Bool and u : Fin m → Bool
  have hterm (y : Fin N → Bool) :
      (if classicalRun post y ∈ accepting N then
        star ((Ψ Φk).ofLp y) * (Ψ Φi).ofLp y else 0) =
      ∑ cr : Fin (k + 1) → Bool,
        if AgreeOff (blockEmb v_base hvmN) y (glue (blockEmb coin hcrN) cr baseRest) then
          if (if cr ⟨0, Nat.succ_pos k⟩ = false then y ∘ blockEmb v_base hvmN ∈ accepting m
              else bitNat (fun t => if h : t < k then cr ⟨t + 1, by omega⟩ else false) k <
                bitNat (fun t => readBit baseRest (i_base + t)) k) then
            star (s ^ (k + 1)) * s ^ (k + 1) *
              (star (Φk.ofLp (y ∘ blockEmb v_base hvmN)) * Φi.ofLp (y ∘ blockEmb v_base hvmN))
          else 0
        else 0 := by
    rw [Finset.sum_eq_single (y ∘ blockEmb coin hcrN)]
    · by_cases hy : AgreeOff (blockEmb v_base hvmN) y
          (glue (blockEmb coin hcrN) (y ∘ blockEmb coin hcrN) baseRest)
      · rw [ite_eq_left hy]
        refine if_congr (hpost_acc y hy) ?_ rfl
        simp only [hΨ_apply, hy, ↓reduceIte, star_mul']
        ring
      · rw [ite_eq_right hy]
        split_ifs <;> simp [hΨ_apply, hy]
    · intro cr _ hne
      refine ite_eq_right fun hagree => hne ?_
      funext t
      have h := hagree (blockEmb coin hcrN t) (fun j => hv_disj_cr j t)
      simpa [glue_apply_emb] using h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hs_sq : star (s ^ (k + 1)) * s ^ (k + 1) = (((1 / (2 * (2 : ℝ) ^ k)) : ℝ) : ℂ) := by
    have hnorm : star s * s = (((1 / 2 : ℝ) : ℂ)) := by
      dsimp only [s]
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, inv_pow,
        Real.sq_sqrt (by norm_num), one_div]
    rw [star_pow, ← mul_pow, hnorm, ← Complex.ofReal_pow]
    congr 1
    rw [one_div, inv_pow, pow_succ, mul_comm ((2 : ℝ) ^ k) 2, one_div]
  simp_rw [hs_sq]
  have hsum_cr :
      ∑ cr : Fin (k + 1) → Bool,
        ∑ y : Fin N → Bool,
          (if AgreeOff (blockEmb v_base hvmN) y (glue (blockEmb coin hcrN) cr baseRest) then
            if (if cr ⟨0, Nat.succ_pos k⟩ = false then y ∘ blockEmb v_base hvmN ∈ accepting m
                else bitNat (fun t => if h : t < k then cr ⟨t + 1, by omega⟩ else false) k <
                  bitNat (fun t => readBit baseRest (i_base + t)) k) then
              (((1 / (2 * (2 : ℝ) ^ k)) : ℝ) : ℂ) *
                (star (Φk.ofLp (y ∘ blockEmb v_base hvmN)) * Φi.ofLp (y ∘ blockEmb v_base hvmN))
            else 0
          else 0) =
      ∑ cr : Fin (k + 1) → Bool,
        (((1 / (2 * (2 : ℝ) ^ k)) : ℝ) : ℂ) *
          if cr ⟨0, Nat.succ_pos k⟩ = false then
            inner ℂ (restrictOutcomes (accepting m) Φk) (restrictOutcomes (accepting m) Φi)
          else if bitNat (fun t => if h : t < k then cr ⟨t + 1, by omega⟩ else false) k <
              bitNat (fun t => readBit baseRest (i_base + t)) k then
            inner ℂ Φk Φi
          else 0 := by
    refine Finset.sum_congr rfl fun cr _ => ?_
    rw [sum_agreeOff_comp (F := fun u : Fin m → Bool =>
      if (if cr ⟨0, Nat.succ_pos k⟩ = false then u ∈ accepting m
          else bitNat (fun t => if h : t < k then cr ⟨t + 1, by omega⟩ else false) k <
            bitNat (fun t => readBit baseRest (i_base + t)) k) then
        (((1 / (2 * (2 : ℝ) ^ k)) : ℝ) : ℂ) * (star (Φk.ofLp u) * Φi.ofLp u)
      else 0)]
    cases hc : cr ⟨0, Nat.succ_pos k⟩
    · simp only [↓reduceIte, inner_restrictOutcomes, ← Finset.sum_filter, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_filter, ← Finset.univ_inter (accepting m),
        ← Finset.sum_ite_mem Finset.univ (accepting m)]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp
    · simp only [Bool.true_eq_false, ↓reduceIte]
      split_ifs with hlt
      · rw [← Finset.mul_sum, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        congr 1
        refine Finset.sum_congr rfl fun u _ => by rw [Pi.star_apply, mul_comm]
      · simp
  rw [hsum_cr, ← (Fin.consEquiv fun _ : Fin (k + 1) => Bool).sum_comp, Fintype.sum_prod_type]
  have hcons_eval (b : Bool) (r : Fin k → Bool) :
      ((Fin.consEquiv fun _ : Fin (k + 1) => Bool) (b, r)) ⟨0, Nat.succ_pos k⟩ = b ∧
      ∀ (t : ℕ) (ht : t < k),
        ((Fin.consEquiv fun _ : Fin (k + 1) => Bool) (b, r)) ⟨t + 1, by omega⟩ = r ⟨t, ht⟩ := by
    refine ⟨rfl, fun t ht => ?_⟩
    exact Fin.cons_succ (α := fun _ : Fin (k + 1) => Bool) b r ⟨t, ht⟩
  have hsplit_sum :
      ∑ b : Bool, ∑ r : Fin k → Bool,
        (((1 / (2 * (2 : ℝ) ^ k)) : ℝ) : ℂ) *
          (if ((Fin.consEquiv fun _ : Fin (k + 1) => Bool) (b, r)) ⟨0, Nat.succ_pos k⟩ = false then
            inner ℂ (restrictOutcomes (accepting m) Φk) (restrictOutcomes (accepting m) Φi)
          else if bitNat (fun t => if h : t < k then
              ((Fin.consEquiv fun _ : Fin (k + 1) => Bool) (b, r)) ⟨t + 1, by omega⟩ else false) k <
              bitNat (fun t => readBit baseRest (i_base + t)) k then
            inner ℂ Φk Φi
          else 0) =
      (∑ _r : Fin k → Bool, (((1 / (2 * (2 : ℝ) ^ k)) : ℝ) : ℂ) *
        inner ℂ (restrictOutcomes (accepting m) Φk) (restrictOutcomes (accepting m) Φi)) +
      (∑ r : Fin k → Bool, (((1 / (2 * (2 : ℝ) ^ k)) : ℝ) : ℂ) *
        if bitNat (fun t => if h : t < k then r ⟨t, h⟩ else false) k <
            bitNat (fun t => readBit baseRest (i_base + t)) k then
          inner ℂ Φk Φi else 0) := by
    rw [Fintype.sum_bool, add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [(hcons_eval false r).1]
      simp only [↓reduceIte]
    · refine Finset.sum_congr rfl fun r _ => ?_
      refine congrArg (_ * ·) ?_
      rw [(hcons_eval true r).1, ite_eq_right (by decide)]
      refine if_congr (Eq.to_iff (congrArg (· < _) (bitNat_congr fun t ht => ?_))) rfl rfl
      rw [dite_eq_left ht, dite_eq_left ht, (hcons_eval true r).2 t ht]
  rw [hsplit_sum]
  congr 1
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, ← mul_assoc]
    congr 1
    push_cast
    have h2 : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp [h2]
  · simp_rw [mul_ite, mul_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [card_lt_bitNat _ k (le_of_lt (bitNat_lt_two_pow _ k)), ← mul_assoc]
    congr 1
    push_cast
    ring

theorem computableInPolyTime_affineShiftTailCodes {γ : Type} {enc : γ ↪ List Bool}
    {v_base coin i_base scratch_base out k : γ → ℕ}
    (hv : ComputableInPolyTime v_base enc encUnary)
    (hc : ComputableInPolyTime coin enc encUnary)
    (hi : ComputableInPolyTime i_base enc encUnary)
    (hs : ComputableInPolyTime scratch_base enc encUnary)
    (ho : ComputableInPolyTime out enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime
      (fun c => affineShiftTailCodes (v_base c) (coin c) (i_base c) (scratch_base c) (out c) (k c))
      enc (encList encGateCode) := by
  have h1 := computableInPolyTime_hadamardCodes (enc := enc) hc
    (by fun_prop : ComputableInPolyTime (fun c => k c + 1) enc encUnary)
  have h2 := computableInPolyTime_ltVarCodes
    (by fun_prop : ComputableInPolyTime (fun c => coin c + 1) enc encUnary) hi hs hk
  have hg1 : ComputableInPolyTime (fun c => ((false, out c, [v_base c]) : GateCode))
      enc encGateCode := by fun_prop
  have hg2 : ComputableInPolyTime (fun c => ((false, out c, [coin c, v_base c]) : GateCode))
      enc encGateCode := by fun_prop
  have hscr3 : ComputableInPolyTime (fun c => scratch_base c + 3 * k c) enc encUnary := by
    fun_prop
  have hg3 : ComputableInPolyTime
      (fun c => ((false, out c, [coin c, scratch_base c + 3 * k c]) : GateCode))
      enc encGateCode := by
    exact (ComputableInPolyTime.const false).prod
      (ho.prod ((ComputableInPolyTime.cons encUnary).comp
        (hc.prod ((ComputableInPolyTime.cons encUnary).comp
          (hscr3.prod (ComputableInPolyTime.const []))))))
  have h3 : ComputableInPolyTime
      (fun c => [(false, out c, [v_base c]), (false, out c, [coin c, v_base c]),
        (false, out c, [coin c, scratch_base c + 3 * k c])])
      enc (encList encGateCode) :=
    (ComputableInPolyTime.cons encGateCode).comp (hg1.prod
      ((ComputableInPolyTime.cons encGateCode).comp (hg2.prod
        ((ComputableInPolyTime.cons encGateCode).comp (hg3.prod (ComputableInPolyTime.const []))))))
  have h4 : ComputableInPolyTime (fun c => swapCodes (out c)) enc (encList encGateCode) := by
    unfold swapCodes swapWireCodes; fun_prop
  have h12 := (ComputableInPolyTime.listAppend encGateCode).comp (h1.prod h2)
  have h123 := (ComputableInPolyTime.listAppend encGateCode).comp (h12.prod h3)
  exact (ComputableInPolyTime.listAppend encGateCode).comp (h123.prod h4)

end AffineShiftCore

/-! ### Part 4: `shiftAffineVerifier` (`UniformVerifierFamily`) -/

section ShiftAffineVerifier

/-- Encode `(x, i)` by appending the `k(|x|)`-bit little-endian binary representation of `i`. -/
@[expose] def shiftAffineInput (k : ℕ → ℕ) (x : List Bool) (i : ℕ) : List Bool :=
  x ++ List.ofFn fun t : Fin (k x.length) => i.testBit t

theorem length_shiftAffineInput (k : ℕ → ℕ) (x : List Bool) (i : ℕ) :
    (shiftAffineInput k x i).length = x.length + k x.length := by
  simp [shiftAffineInput]

theorem shiftAffineInput_eq_append (k : ℕ → ℕ) (x : List Bool) (i : ℕ) :
    shiftAffineInput k x i = x ++ List.ofFn fun t : Fin (k x.length) => i.testBit t := rfl

theorem drop_shiftAffineInput (k : ℕ → ℕ) (x : List Bool) (i : ℕ) :
    ((shiftAffineInput k x i).drop x.length).take (k x.length) =
      List.ofFn fun t : Fin (k x.length) => i.testBit t := by
  simp [shiftAffineInput]

/-- Gate sequence copying `len` wires from `src` to `dst` via CNOTs. -/
@[expose] def copyBlockCodes (src dst len : ℕ) : List GateCode :=
  (List.range len).map fun j => (false, dst + j, [src + j])

/-- Gate sequence swapping `len` pairs of wires starting at `a` and `b`. -/
@[expose] def swapBlockCodes (a b len : ℕ) : List GateCode :=
  (List.range len).flatMap fun j => swapWireCodes (a + j) (b + j)

private theorem isClassical_copyBlockCodes {src dst len N : ℕ}
    (hdisj : src + len ≤ dst ∨ dst + len ≤ src) (hsN : src + len ≤ N) (hdN : dst + len ≤ N) :
    IsClassical N (copyBlockCodes src dst len) := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  have hj := List.mem_range.mp hj
  refine ⟨rfl, by simp, ?_, ?_⟩ <;> simp <;> omega

private theorem isClassical_swapBlockCodes {a b len N : ℕ}
    (hdisj : a + len ≤ b ∨ b + len ≤ a) (haN : a + len ≤ N) (hbN : b + len ≤ N) :
    IsClassical N (swapBlockCodes a b len) := by
  unfold swapBlockCodes
  refine IsClassical.flatMap fun j hj => ?_
  have hj := List.mem_range.mp hj
  exact isClassical_swapWireCodes (by omega) (by omega) (by omega)

private theorem readBit_classicalRun_swapWireCodes_right {a b N : ℕ} (hne : a ≠ b)
    (ha : a < N) (hb : b < N) (Y : Fin N → Bool) :
    readBit (classicalRun (swapWireCodes a b) Y) b = readBit Y a := by
  simp only [swapWireCodes, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
    GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true,
    ha, hb, and_self, decide_true, Ne.symm hne, false_and, decide_false, Bool.false_and,
    Bool.xor_false, Bool.true_and]
  cases readBit Y a <;> cases readBit Y b <;> rfl

private theorem readBit_classicalRun_swapBlockCodes {a b len N : ℕ}
    (hab : a + len ≤ b) (hbN : b + len ≤ N) (Y : Fin N → Bool) (p : ℕ) :
    readBit (classicalRun (swapBlockCodes a b len) Y) p =
      if a ≤ p ∧ p < a + len then readBit Y (b + (p - a))
      else if b ≤ p ∧ p < b + len then readBit Y (a + (p - b))
      else readBit Y p := by
  have haux : ∀ r ≤ len, ∀ c,
      readBit (classicalRun ((List.range r).flatMap fun j => swapWireCodes (a + j) (b + j)) Y) c =
      if a ≤ c ∧ c < a + r then readBit Y (b + (c - a))
      else if b ≤ c ∧ c < b + r then readBit Y (a + (c - b))
      else readBit Y c := by
    intro r hr
    induction r with
    | zero =>
      intro c
      rw [List.range_zero, List.flatMap_nil, classicalRun_nil,
        ite_eq_right (by omega : ¬ (a ≤ c ∧ c < a + 0)),
        ite_eq_right (by omega : ¬ (b ≤ c ∧ c < b + 0))]
    | succ r ih =>
      intro c
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, classicalRun_append]
      set Z := classicalRun ((List.range r).flatMap fun j => swapWireCodes (a + j) (b + j)) Y
      have hZ := ih (by omega)
      by_cases hca : c = a + r
      · subst c
        rw [readBit_classicalRun_swapWireCodes (by omega) (by omega) (by omega),
          hZ (b + r), ite_eq_right (by omega : ¬ (a ≤ b + r ∧ b + r < a + r)),
          ite_eq_right (by omega : ¬ (b ≤ b + r ∧ b + r < b + r)),
          ite_eq_left (by omega : a ≤ a + r ∧ a + r < a + (r + 1)), Nat.add_sub_cancel_left]
      · by_cases hcb : c = b + r
        · subst c
          rw [readBit_classicalRun_swapWireCodes_right (by omega) (by omega) (by omega),
            hZ (a + r), ite_eq_right (by omega : ¬ (a ≤ a + r ∧ a + r < a + r)),
            ite_eq_right (by omega : ¬ (b ≤ a + r ∧ a + r < b + r)),
            ite_eq_right (by omega : ¬ (a ≤ b + r ∧ b + r < a + (r + 1))),
            ite_eq_left (by omega : b ≤ b + r ∧ b + r < b + (r + 1)), Nat.add_sub_cancel_left]
        · rw [readBit_classicalRun_swapWireCodes_of_ne hca hcb, hZ c]
          by_cases h1 : a ≤ c ∧ c < a + r
          · rw [ite_eq_left h1, ite_eq_left (by omega : a ≤ c ∧ c < a + (r + 1))]
          · rw [ite_eq_right h1, ite_eq_right (by omega : ¬ (a ≤ c ∧ c < a + (r + 1)))]
            by_cases h2 : b ≤ c ∧ c < b + r
            · rw [ite_eq_left h2, ite_eq_left (by omega : b ≤ c ∧ c < b + (r + 1))]
            · rw [ite_eq_right h2, ite_eq_right (by omega : ¬ (b ≤ c ∧ c < b + (r + 1)))]
  exact haux len le_rfl p

theorem computableInPolyTime_map_shift_codes {γ : Type} {enc : γ ↪ List Bool}
    {o : γ → ℕ} {gs : γ → List GateCode}
    (ho : ComputableInPolyTime o enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encGateCode)) :
    ComputableInPolyTime (fun c => (gs c).map (GateCode.shift (o c)))
      enc (encList encGateCode) := by
  have hstep : ComputableInPolyTime
      (fun p : ℕ × GateCode => GateCode.shift p.1 p.2)
      (encPair encUnary encGateCode) encGateCode := by
    have hshift : (fun p : ℕ × GateCode => GateCode.shift p.1 p.2) =
        fun p => (p.2.1, p.2.2.1 + p.1, p.2.2.2.map (· + p.1)) := rfl
    rw [hshift]
    have hctrl : ComputableInPolyTime
        (fun p : ℕ × GateCode => p.2.2.2.map (· + p.1))
        (encPair encUnary encGateCode) (encList encUnary) :=
      ComputableInPolyTime.mapWith
        (f := fun q : ℕ × ℕ => q.2 + q.1) (by fun_prop)
        (ComputableInPolyTime.fst encUnary encGateCode) (by fun_prop)
    fun_prop
  exact ComputableInPolyTime.mapWith hstep ho hgs

/-- **Witness-preserving affine-shift `UniformVerifierFamily`**: on input `shiftAffineInput k x i`
(length `n + k n`), realizes acceptance operator `(1/2) • V.acceptOp x + (i / (2 * 2^{k n})) • 1`
on the identical `V.witnessLength n`-qubit witness space! -/
@[expose] def shiftAffineVerifier (V : UniformVerifierFamily) (k : ℕ → ℕ)
    (hk : ComputableInPolyTime k encUnary encUnary) : UniformVerifierFamily where
  width N_in :=
    let n0 := decodeMonotoneLen k N_in
    let k_eff := if n0 + k n0 = N_in then k n0 else 0
    let w0 := V.witnessLength n0
    let m0 := V.width n0
    N_in + w0 + m0 + 4 * k_eff + 3
  witnessLength N_in := V.witnessLength (decodeMonotoneLen k N_in)
  gates N_in :=
    let n0 := decodeMonotoneLen k N_in
    let k_eff := if n0 + k n0 = N_in then k n0 else 0
    let w0 := V.witnessLength n0
    let m0 := V.width n0
    let v_base := N_in + w0
    let coin := v_base + m0
    let scratch_base := coin + 1 + k_eff
    let out := scratch_base + 3 * k_eff + 1
    copyBlockCodes 0 v_base n0 ++
      swapBlockCodes N_in (v_base + n0) w0 ++
      (V.gates n0).map (GateCode.shift v_base) ++
      affineShiftTailCodes v_base coin n0 scratch_base out k_eff
  computableInPolyTime_width := by
    have hdec := computableInPolyTime_decodeMonotoneLen hk
    have hw := V.computableInPolyTime_width
    have hwit := V.computableInPolyTime_witnessLength
    have hkeff : ComputableInPolyTime
        (fun N_in => if decodeMonotoneLen k N_in + k (decodeMonotoneLen k N_in) = N_in then
          k (decodeMonotoneLen k N_in) else 0) encUnary encUnary := by
      have hcond : ComputableInPolyTime
          (fun N_in => decide (decodeMonotoneLen k N_in + k (decodeMonotoneLen k N_in) = N_in))
          encUnary encBool :=
        ComputableInPolyTime.unary_beq
          (by fun_prop : ComputableInPolyTime
            (fun N_in => decodeMonotoneLen k N_in + k (decodeMonotoneLen k N_in))
            encUnary encUnary)
          ComputableInPolyTime.id'
      simpa only [decide_eq_true_eq] using
        ComputableInPolyTime.ite hcond (by fun_prop) (ComputableInPolyTime.const 0)
    fun_prop
  computableInPolyTime_witnessLength := by
    have hdec := computableInPolyTime_decodeMonotoneLen hk
    have hwit := V.computableInPolyTime_witnessLength
    fun_prop
  computableInPolyTime_gates := by
    have hdec := computableInPolyTime_decodeMonotoneLen hk
    have hw := V.computableInPolyTime_width
    have hwit := V.computableInPolyTime_witnessLength
    have hg := V.computableInPolyTime_gates
    let n0 : ℕ → ℕ := decodeMonotoneLen k
    let k_eff : ℕ → ℕ := fun N_in => if n0 N_in + k (n0 N_in) = N_in then k (n0 N_in) else 0
    let w0 : ℕ → ℕ := fun N_in => V.witnessLength (n0 N_in)
    let m0 : ℕ → ℕ := fun N_in => V.width (n0 N_in)
    let v_base : ℕ → ℕ := fun N_in => N_in + w0 N_in
    let coin : ℕ → ℕ := fun N_in => v_base N_in + m0 N_in
    let scratch_base : ℕ → ℕ := fun N_in => coin N_in + 1 + k_eff N_in
    let out : ℕ → ℕ := fun N_in => scratch_base N_in + 3 * k_eff N_in + 1
    have hkeff : ComputableInPolyTime k_eff encUnary encUnary := by
      have hcond : ComputableInPolyTime
          (fun N_in => decide (n0 N_in + k (n0 N_in) = N_in)) encUnary encBool :=
        ComputableInPolyTime.unary_beq
          (by dsimp only [n0]; fun_prop : ComputableInPolyTime
            (fun N_in => n0 N_in + k (n0 N_in)) encUnary encUnary)
          ComputableInPolyTime.id'
      simpa only [k_eff, decide_eq_true_eq] using
        ComputableInPolyTime.ite hcond (by dsimp only [n0]; fun_prop) (ComputableInPolyTime.const 0)
    have hw0 : ComputableInPolyTime w0 encUnary encUnary := by dsimp only [w0, n0]; fun_prop
    have hm0 : ComputableInPolyTime m0 encUnary encUnary := by dsimp only [m0, n0]; fun_prop
    have hvb : ComputableInPolyTime v_base encUnary encUnary := by dsimp only [v_base]; fun_prop
    have hcn : ComputableInPolyTime coin encUnary encUnary := by dsimp only [coin]; fun_prop
    have hsb : ComputableInPolyTime scratch_base encUnary encUnary := by
      dsimp only [scratch_base]; fun_prop
    have hout : ComputableInPolyTime out encUnary encUnary := by dsimp only [out]; fun_prop
    have h1 : ComputableInPolyTime (fun N_in => copyBlockCodes 0 (v_base N_in) (n0 N_in))
        encUnary (encList encGateCode) := by
      unfold copyBlockCodes
      exact ComputableInPolyTime.mapWith
        (f := fun p : ℕ × ℕ => ((false, p.1 + p.2, [0 + p.2]) : GateCode))
        (by fun_prop) hvb (ComputableInPolyTime.range.comp hdec)
    have h2 : ComputableInPolyTime
        (fun N_in => swapBlockCodes N_in (v_base N_in + n0 N_in) (w0 N_in))
        encUnary (encList encGateCode) := by
      unfold swapBlockCodes
      have hsw_step : ComputableInPolyTime
          (fun p : (ℕ × ℕ) × ℕ => swapWireCodes (p.1.1 + p.2) (p.1.2 + p.2))
          (encPair (encPair encUnary encUnary) encUnary) (encList encGateCode) := by
        unfold swapWireCodes; fun_prop
      exact ComputableInPolyTime.flatMapWith hsw_step
        (ComputableInPolyTime.id'.prod (by dsimp only [n0]; fun_prop))
        (ComputableInPolyTime.range.comp hw0)
    have h3 := computableInPolyTime_map_shift_codes hvb (hg.comp hdec)
    have h4 := computableInPolyTime_affineShiftTailCodes hvb hcn hdec hsb hout hkeff
    have h12 := (ComputableInPolyTime.listAppend encGateCode).comp (h1.prod h2)
    have h123 := (ComputableInPolyTime.listAppend encGateCode).comp (h12.prod h3)
    exact (ComputableInPolyTime.listAppend encGateCode).comp (h123.prod h4)
  le_width N_in := by dsimp only; omega
  width_pos N_in := by dsimp only; omega
  add_witnessLength_le N_in := by dsimp only; omega
  wellFormed N_in g hg := by
    dsimp only at hg ⊢
    set n0 := decodeMonotoneLen k N_in
    set k_eff := if n0 + k n0 = N_in then k n0 else 0
    set w0 := V.witnessLength n0
    set m0 := V.width n0
    set v_base := N_in + w0
    set coin := v_base + m0
    set scratch_base := coin + 1 + k_eff
    set out := scratch_base + 3 * k_eff + 1
    let N := N_in + w0 + m0 + 4 * k_eff + 3
    have hn0 : n0 ≤ N_in := decodeMonotoneLen_le k N_in
    have hkeff_le : n0 + k_eff ≤ N_in := by dsimp only [k_eff]; split_ifs <;> omega
    have hnm0 : n0 + w0 ≤ m0 := V.add_witnessLength_le n0
    have hm0 : 0 < m0 := V.width_pos n0
    have hN_eq : N = out + 1 := by omega
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · exact (isClassical_copyBlockCodes (N := N) (Or.inl (by omega))
            (by omega) (by omega) g hg).2
        · exact (isClassical_swapBlockCodes (N := N) (Or.inl (by omega))
            (by omega) (by omega) g hg).2
      · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
        exact (V.wellFormed n0 g' hg').shift (by omega)
    · have htail : affineShiftTailCodes v_base coin n0 scratch_base out k_eff =
          hadamardCodes coin (k_eff + 1) ++
            affineShiftPostCodes v_base coin n0 scratch_base out k_eff := by
        simp only [affineShiftTailCodes, affineShiftPostCodes, List.append_assoc]
      rw [htail] at hg
      rcases List.mem_append.mp hg with hg | hg
      · exact wellFormed_hadamardCodes (by omega) g hg
      · exact (isClassical_affineShiftPostCodes (N := N) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) g hg).2

theorem shiftAffineVerifier_witnessLength (V : UniformVerifierFamily) {k : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary) (hmono : Monotone k)
    (x : List Bool) (i : ℕ) :
    (shiftAffineVerifier V k hk).witnessLength (shiftAffineInput k x i).length =
      V.witnessLength x.length := by
  simp only [shiftAffineVerifier, length_shiftAffineInput, decodeMonotoneLen_add hmono]

/-- Canonical unitary identification `Qubits w₁ ≃ₗᵢ[ℂ] Qubits w₂` along an equality `w₁ = w₂`. -/
@[expose] noncomputable def castQubitsEquiv {w₁ w₂ : ℕ} (h : w₁ = w₂) :
    Qubits w₁ ≃ₗᵢ[ℂ] Qubits w₂ := by
  subst h
  exact LinearIsometryEquiv.refl ℂ (Qubits w₁)

theorem castQubitsEquiv_ket {w₁ w₂ : ℕ} (h : w₁ = w₂) (z : Fin w₁ → Bool) :
    castQubitsEquiv h (ket z) = ket (fun j : Fin w₂ => z ⟨j.1, h.symm ▸ j.2⟩) := by
  subst h; rfl

theorem countEigenvaluesGe_cast {w₁ w₂ : ℕ} (h : w₁ = w₂)
    (A₁ : Qubits w₁ →ₗ[ℂ] Qubits w₁) (hS₁ : A₁.IsSymmetric)
    (A₂ : Qubits w₂ →ₗ[ℂ] Qubits w₂) (hS₂ : A₂.IsSymmetric)
    (hA : ∀ ψk ψi : Qubits w₁,
      inner ℂ ψk (A₁ ψi) = inner ℂ (castQubitsEquiv h ψk) (A₂ (castQubitsEquiv h ψi)))
    (t : ℝ) :
    countEigenvaluesGe A₁ hS₁ t = countEigenvaluesGe A₂ hS₂ t := by
  subst h
  have hEq : A₁ = A₂ := LinearMap.ext fun ψi => ext_inner_left ℂ fun ψk => by
    simpa [castQubitsEquiv] using hA ψk ψi
  subst hEq
  rfl

private theorem classicalRun_copyBlock_swapBlock (x x_i : List Bool)
    (hprefix : ∀ j < x.length, x_i.getD j false = x.getD j false)
    (hxn : x.length ≤ x_i.length) {w w' m N : ℕ} (hw_eq : w' = w)
    (hnm : x.length + w ≤ m) (hN : x_i.length + w + m ≤ N) (z : Fin w' → Bool) :
    classicalRun (copyBlockCodes 0 (x_i.length + w) x.length ++
        swapBlockCodes x_i.length (x_i.length + w + x.length) w)
      (glue (blockEmb x_i.length (by omega : x_i.length + w' ≤ N)) z (inputState N x_i)) =
    glue (blockEmb (x_i.length + w) (by omega : x_i.length + w + m ≤ N))
      (glue (blockEmb x.length hnm) (fun j : Fin w => z ⟨j.1, hw_eq.symm ▸ j.2⟩) (inputState m x))
      (fun q : Fin N => if (q : ℕ) < x_i.length then x_i.getD q false else false) := by
  let n := x.length
  let N_in := x_i.length
  let v_base := N_in + w
  let baseRest : Fin N → Bool := fun q => if (q : ℕ) < N_in then x_i.getD q false else false
  set X0 := glue (blockEmb N_in (by omega : N_in + w' ≤ N)) z (inputState N x_i)
  have hX0_bit (p : ℕ) : readBit X0 p =
      if p < N_in then x_i.getD p false
      else if h : N_in ≤ p ∧ p < N_in + w' then z ⟨p - N_in, by omega⟩
      else false := by
    by_cases hpN : p < N
    · rw [readBit_of_lt X0 hpN]
      dsimp only [X0]
      rw [glue_blockEmb_apply]
      dsimp only
      by_cases h1 : p < N_in
      · rw [dite_eq_right (by omega), ite_eq_left h1, inputState]
      · rw [ite_eq_right h1]
        by_cases h2 : N_in ≤ p ∧ p < N_in + w'
        · rw [dite_eq_left h2, dite_eq_left h2]
        · rw [dite_eq_right h2, dite_eq_right h2, inputState, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by dsimp only; omega)]
          rfl
    · rw [readBit_of_le X0 (not_lt.mp hpN), ite_eq_right (by omega), dite_eq_right (by omega)]
  have hcopy_nodup : ((copyBlockCodes 0 v_base n).map fun g => g.2.1).Nodup := by
    simp only [copyBlockCodes, List.map_map, Function.comp_def]
    exact List.nodup_range.map fun a b h => by omega
  have hcopy_disj : ∀ g ∈ copyBlockCodes 0 v_base n, ∀ g' ∈ copyBlockCodes 0 v_base n,
      g.2.1 ∉ g'.2.2 := by
    intro g hg g' hg'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg'
    have ha := List.mem_range.mp ha; have hb := List.mem_range.mp hb
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hcopy_bit (p : ℕ) :
      readBit (classicalRun (copyBlockCodes 0 v_base n) X0) p =
      if v_base ≤ p ∧ p < v_base + n then x.getD (p - v_base) false
      else readBit X0 p := by
    by_cases hp : v_base ≤ p ∧ p < v_base + n
    · rw [ite_eq_left hp]
      have hmem : ((false, v_base + (p - v_base), [0 + (p - v_base)]) : GateCode) ∈
          copyBlockCodes 0 v_base n :=
        List.mem_map.mpr ⟨p - v_base, List.mem_range.mpr (by omega), rfl⟩
      have hrun := readBit_classicalRun_of_mem (fun g hg => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hj
        simp only [GateCode.target_mk]; omega)
        hcopy_nodup hcopy_disj X0 hmem
      have hp_eq : p = v_base + (p - v_base) := by omega
      conv_lhs => rw [hp_eq]
      rw [hrun]
      simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
        Bool.and_true, zero_add]
      rw [hX0_bit (v_base + (p - v_base)), ite_eq_right (by omega),
        dite_eq_right (by omega), Bool.false_xor,
        hX0_bit (p - v_base), ite_eq_left (by omega)]
      exact hprefix (p - v_base) (by omega)
    · rw [ite_eq_right hp]
      exact readBit_classicalRun_of_forall_ne (fun g hg => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hj
        simp only [GateCode.target_mk]; omega) X0
  refine funext_readBit fun p => ?_
  rw [classicalRun_append, readBit_classicalRun_swapBlockCodes (by omega) (by omega)]
  set rhsArr := glue (blockEmb v_base (by omega : v_base + m ≤ N))
    (glue (blockEmb n hnm) (fun j : Fin w => z ⟨j.1, hw_eq.symm ▸ j.2⟩) (inputState m x))
    baseRest
  by_cases hpN : p < N
  · rw [readBit_of_lt rhsArr hpN]
    dsimp only [rhsArr]
    rw [glue_blockEmb_apply]
    dsimp only
    by_cases hpv : v_base ≤ p ∧ p < v_base + m
    · rw [dite_eq_left hpv, glue_blockEmb_apply]
      dsimp only
      by_cases hpw : n ≤ p - v_base ∧ p - v_base < n + w
      · rw [dite_eq_left hpw, ite_eq_right (by omega),
          ite_eq_left (by omega : v_base + n ≤ p ∧ p < v_base + n + w),
          hcopy_bit, ite_eq_right (by omega),
          hX0_bit, ite_eq_right (by omega), dite_eq_left (by omega)]
        congr 1; ext; dsimp only; omega
      · rw [dite_eq_right hpw, ite_eq_right (by omega), ite_eq_right (by omega)]
        by_cases hpn : p < v_base + n
        · rw [hcopy_bit, ite_eq_left (by omega), inputState]
        · rw [hcopy_bit, ite_eq_right (by omega), hX0_bit,
            ite_eq_right (by omega), dite_eq_right (by omega), inputState,
            List.getD_eq_getElem?_getD, List.getElem?_eq_none (by dsimp only; omega)]
          rfl
    · rw [dite_eq_right hpv]
      by_cases hpa : N_in ≤ p ∧ p < N_in + w
      · rw [ite_eq_left hpa, hcopy_bit, ite_eq_right (by omega),
          hX0_bit, ite_eq_right (by omega), dite_eq_right (by omega)]
        change false = if p < N_in then x_i.getD p false else false
        rw [ite_eq_right (by omega)]
      · rw [ite_eq_right hpa, ite_eq_right (by omega), hcopy_bit, ite_eq_right (by omega), hX0_bit]
        change (if p < N_in then x_i.getD p false
          else if h : N_in ≤ p ∧ p < N_in + w' then z ⟨p - N_in, by omega⟩
          else false) = if p < N_in then x_i.getD p false else false
        by_cases h1 : p < N_in
        · rw [ite_eq_left h1, ite_eq_left h1]
        · rw [ite_eq_right h1, ite_eq_right h1, dite_eq_right (by omega)]
  · rw [readBit_of_le rhsArr (not_lt.mp hpN), ite_eq_right (by omega),
      ite_eq_right (by omega), hcopy_bit, ite_eq_right (by omega), hX0_bit,
      ite_eq_right (by omega), dite_eq_right (by omega)]

private theorem eval_copySwap_shift (V : UniformVerifierFamily) (x x_i : List Bool)
    (hprefix : ∀ j < x.length, x_i.getD j false = x.getD j false)
    (hxn : x.length ≤ x_i.length) {w' N : ℕ}
    (hw_eq : w' = V.witnessLength x.length)
    (hN : x_i.length + V.witnessLength x.length + V.width x.length ≤ N)
    (hNw' : x_i.length + w' ≤ N) (ψ : Qubits w') :
    let n := x.length
    let w := V.witnessLength n
    let m := V.width n
    let v_base := x_i.length + w
    let baseRest : Fin N → Bool := fun q => if (q : ℕ) < x_i.length then x_i.getD q false else false
    Circuit.eval (Circuit.ofCodes N
      (copyBlockCodes 0 v_base n ++ swapBlockCodes x_i.length (v_base + n) w ++
        (V.gates n).map (GateCode.shift v_base)))
      (embedState (blockEmb x_i.length hNw') (inputState N x_i) ψ) =
    embedState (blockEmb v_base hN) baseRest
      (Circuit.eval (Circuit.ofCodes m (V.gates n))
        (embedState (V.witnessQubits n) (inputState m x) (castQubitsEquiv hw_eq ψ))) := by
  dsimp only
  have hnm : x.length + V.witnessLength x.length ≤ V.width x.length :=
    V.add_witnessLength_le x.length
  let v_base := x_i.length + V.witnessLength x.length
  let baseRest : Fin N → Bool := fun q =>
    if (q : ℕ) < x_i.length then x_i.getD q false else false
  have hcl_prep : IsClassical N (copyBlockCodes 0 v_base x.length ++
      swapBlockCodes x_i.length (v_base + x.length) (V.witnessLength x.length)) :=
    IsClassical.append.mpr
      ⟨isClassical_copyBlockCodes (Or.inl (by dsimp only [v_base]; omega)) (by omega)
        (by dsimp only [v_base]; omega),
       isClassical_swapBlockCodes (Or.inl (by dsimp only [v_base]; omega)) (by omega)
        (by dsimp only [v_base]; omega)⟩
  rw [Circuit.ofCodes_append, Circuit.eval_append]
  have hprep_state :
      Circuit.eval (Circuit.ofCodes N
        (copyBlockCodes 0 v_base x.length ++
          swapBlockCodes x_i.length (v_base + x.length) (V.witnessLength x.length)))
        (embedState (blockEmb x_i.length hNw') (inputState N x_i) ψ) =
      embedState (blockEmb v_base hN) baseRest
        (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x)
          (castQubitsEquiv hw_eq ψ)) := by
    rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul, map_smul, map_smul, map_smul, map_smul, embedState_ket,
      Circuit.eval_ofCodes_ket hcl_prep, castQubitsEquiv_ket hw_eq, embedState_ket, embedState_ket]
    congr 2
    exact classicalRun_copyBlock_swapBlock (w := V.witnessLength x.length) (w' := w')
      (m := V.width x.length) (N := N) x x_i hprefix hxn hw_eq hnm hN z
  rw [hprep_state, Circuit.ofCodes_map_shift hN (V.wellFormed x.length),
    Circuit.eval_mapWires_embedState]

private theorem shiftAffineVerifier_width_eq (V : UniformVerifierFamily) {k : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary) (hmono : Monotone k)
    (x : List Bool) (i : ℕ) :
    (shiftAffineVerifier V k hk).width (shiftAffineInput k x i).length =
      (shiftAffineInput k x i).length + V.witnessLength x.length + V.width x.length +
        4 * k x.length + 3 := by
  have hNin : (shiftAffineInput k x i).length = x.length + k x.length :=
    length_shiftAffineInput k x i
  have hdec : decodeMonotoneLen k (shiftAffineInput k x i).length = x.length :=
    hNin ▸ decodeMonotoneLen_add hmono x.length
  change (shiftAffineInput k x i).length +
      V.witnessLength (decodeMonotoneLen k (shiftAffineInput k x i).length) +
      V.width (decodeMonotoneLen k (shiftAffineInput k x i).length) +
      4 * (if decodeMonotoneLen k (shiftAffineInput k x i).length +
          k (decodeMonotoneLen k (shiftAffineInput k x i).length) =
            (shiftAffineInput k x i).length then
        k (decodeMonotoneLen k (shiftAffineInput k x i).length) else 0) + 3 = _
  rw [hdec, ite_eq_left hNin.symm]

private theorem shiftAffineVerifier_gates_eq (V : UniformVerifierFamily) {k : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary) (hmono : Monotone k)
    (x : List Bool) (i : ℕ) :
    let x_i := shiftAffineInput k x i
    let n := x.length
    let kn := k n
    let w := V.witnessLength n
    let m := V.width n
    let v_base := x_i.length + w
    let coin := v_base + m
    let scratch_base := coin + 1 + kn
    let out := scratch_base + 3 * kn + 1
    (shiftAffineVerifier V k hk).gates x_i.length =
      (copyBlockCodes 0 v_base n ++ swapBlockCodes x_i.length (v_base + n) w ++
        (V.gates n).map (GateCode.shift v_base)) ++
        affineShiftTailCodes v_base coin n scratch_base out kn := by
  intro x_i n kn w m v_base coin scratch_base out
  have hNin : x_i.length = n + kn := length_shiftAffineInput k x i
  have hdec : decodeMonotoneLen k x_i.length = n := hNin ▸ decodeMonotoneLen_add hmono n
  change (let n0 := decodeMonotoneLen k x_i.length
    let k_eff := if n0 + k n0 = x_i.length then k n0 else 0
    let w0 := V.witnessLength n0
    let m0 := V.width n0
    let vb := x_i.length + w0
    let cn := vb + m0
    let sb := cn + 1 + k_eff
    let ot := sb + 3 * k_eff + 1
    copyBlockCodes 0 vb n0 ++ swapBlockCodes x_i.length (vb + n0) w0 ++
      (V.gates n0).map (GateCode.shift vb) ++
      affineShiftTailCodes vb cn n0 sb ot k_eff) = _
  dsimp only
  rw [hdec, ite_eq_left hNin.symm]

/-- **Exact eigenvalue-count shift for `shiftAffineVerifier`**: on `x_i = shiftAffineInput k x i`
with `i < 2^{k(|x|)}`, the acceptance operator equals `(1/2) • H + (i / (2 * 2^{k(|x|)})) • 1`
(up to the canonical witness-length equality), so its eigenvalue count at `(1/2) t + i / (2 * 2^k)`
equals `N_{≥ t}(V.acceptOp x)`. -/
theorem countEigenvaluesGe_shiftAffineVerifier (V : UniformVerifierFamily) {k : ℕ → ℕ}
    (hk : ComputableInPolyTime k encUnary encUnary) (hmono : Monotone k)
    (x : List Bool) {i : ℕ} (hi : i < 2 ^ k x.length) (t : ℝ) :
    let x_i := shiftAffineInput k x i
    let V' := shiftAffineVerifier V k hk
    countEigenvaluesGe (V'.acceptOp x_i) (V'.isPositive_acceptOp x_i).isSymmetric
        ((1 / 2 : ℝ) * t + (i : ℝ) / (2 * (2 : ℝ) ^ k x.length)) =
      countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric t := by
  dsimp only
  set x_i := shiftAffineInput k x i
  set V' := shiftAffineVerifier V k hk
  set n := x.length
  set kn := k n
  set N_in := x_i.length
  have hNin : N_in = n + kn := length_shiftAffineInput k x i
  have hw_eq : V'.witnessLength N_in = V.witnessLength n :=
    shiftAffineVerifier_witnessLength V hk hmono x i
  set w := V.witnessLength n
  set m := V.width n
  have hm0 : 0 < m := V.width_pos n
  set v_base := N_in + w
  set coin := v_base + m
  set scratch_base := coin + 1 + kn
  set out := scratch_base + 3 * kn + 1
  set N := V'.width N_in
  have hN_eq : N = N_in + w + m + 4 * kn + 3 := shiftAffineVerifier_width_eq V hk hmono x i
  have hN_out : N = out + 1 := by omega
  have hgates_eq : V'.gates N_in =
      (copyBlockCodes 0 v_base n ++ swapBlockCodes N_in (v_base + n) w ++
        (V.gates n).map (GateCode.shift v_base)) ++
        affineShiftTailCodes v_base coin n scratch_base out kn :=
    shiftAffineVerifier_gates_eq V hk hmono x i
  let α : ℝ := 1 / 2
  let β : ℝ := (i : ℝ) / (2 * (2 : ℝ) ^ kn)
  let A_rhs : Qubits w →ₗ[ℂ] Qubits w :=
    (α : ℂ) • V.acceptOp x + (β : ℂ) • LinearMap.id
  have hS_rhs : A_rhs.IsSymmetric := by
    intro u v
    simp only [A_rhs, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [(V.isPositive_acceptOp x).isSymmetric u v]
  let baseRest : Fin N → Bool := fun q => if (q : ℕ) < N_in then x_i.getD q false else false
  have hprefix : ∀ j < n, x_i.getD j false = x.getD j false := fun j hj => by
    simp only [List.getD_eq_getElem?_getD, x_i, shiftAffineInput]
    rw [List.getElem?_append_left hj]
  have hN_le : x_i.length + V.witnessLength x.length + V.width x.length ≤ N := by
    change N_in + w + m ≤ N; omega
  have hstage1 (ψ : Qubits (V'.witnessLength N_in)) :=
    eval_copySwap_shift V x x_i hprefix (by omega) hw_eq hN_le
      (V'.add_witnessLength_le N_in) ψ
  have hiVal : bitNat (fun r => readBit baseRest (n + r)) kn = i := by
    have hcongr : bitNat (fun r => readBit baseRest (n + r)) kn =
        bitNat (fun r => i.testBit r) kn := by
      refine bitNat_congr fun r hr => ?_
      rw [readBit_of_lt baseRest (by omega)]
      simp only [baseRest, ite_eq_left (by omega : n + r < N_in), List.getD_eq_getElem?_getD]
      dsimp only [x_i, shiftAffineInput]
      rw [List.getElem?_append_right (by omega)]
      simp only [n, Nat.add_sub_cancel_left, List.getElem?_ofFn]
      rw [dite_eq_left hr]
      rfl
    rw [hcongr, bitNat_testBit i kn hi]
  have hinner (ψk ψi : Qubits (V'.witnessLength N_in)) :
      inner ℂ ψk (V'.acceptOp x_i ψi) =
        inner ℂ (castQubitsEquiv hw_eq ψk) (A_rhs (castQubitsEquiv hw_eq ψi)) := by
    rw [acceptOp_eq_adjoint_comp_acceptMap, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
      acceptMap_eq, acceptMap_eq]
    change inner ℂ
        (restrictOutcomes (accepting N)
          (Circuit.eval (Circuit.ofCodes N (V'.gates N_in))
            (embedState (blockEmb N_in (V'.add_witnessLength_le N_in)) (inputState N x_i) ψk)))
        (restrictOutcomes (accepting N)
          (Circuit.eval (Circuit.ofCodes N (V'.gates N_in))
            (embedState (blockEmb N_in (V'.add_witnessLength_le N_in)) (inputState N x_i) ψi))) = _
    rw [hgates_eq, Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_append,
      hstage1 ψk, hstage1 ψi]
    have htail := inner_affineShiftTail (m := m) (k := kn) (N := N) (v_base := v_base)
      (coin := coin) (i_base := n) (scratch_base := scratch_base) (out := out)
      hm0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun j u h => by have := congrArg Fin.val h; simp only [blockEmb_apply_val] at this; omega)
      (Or.inl (by omega)) (by omega)
      (fun j u => by simp only [blockEmb_apply_val]; omega)
      (fun u r => by simp only [blockEmb_apply_val]; omega)
      baseRest
      (fun u => by simp only [baseRest, blockEmb_apply_val]; exact ite_eq_right (by omega))
      (fun s hs => by
        rw [readBit_of_lt baseRest (by omega)]
        simp only [baseRest]; exact ite_eq_right (by omega))
      (by
        rw [readBit_of_lt baseRest (by omega)]
        simp only [baseRest]; exact ite_eq_right (by omega))
      (Circuit.eval (Circuit.ofCodes m (V.gates n))
        (embedState (V.witnessQubits n) (inputState m x) (castQubitsEquiv hw_eq ψk)))
      (Circuit.eval (Circuit.ofCodes m (V.gates n))
        (embedState (V.witnessQubits n) (inputState m x) (castQubitsEquiv hw_eq ψi)))
    rw [htail, hiVal]
    have hV_inner :
        inner ℂ
          (restrictOutcomes (accepting m)
            (Circuit.eval (Circuit.ofCodes m (V.gates n))
              (embedState (V.witnessQubits n) (inputState m x) (castQubitsEquiv hw_eq ψk))))
          (restrictOutcomes (accepting m)
            (Circuit.eval (Circuit.ofCodes m (V.gates n))
              (embedState (V.witnessQubits n) (inputState m x) (castQubitsEquiv hw_eq ψi)))) =
        inner ℂ (castQubitsEquiv hw_eq ψk) (V.acceptOp x (castQubitsEquiv hw_eq ψi)) := by
      rw [acceptOp_eq_adjoint_comp_acceptMap, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
        acceptMap_eq, acceptMap_eq]
    have hU_inner :
        inner ℂ
          (Circuit.eval (Circuit.ofCodes m (V.gates n))
            (embedState (V.witnessQubits n) (inputState m x) (castQubitsEquiv hw_eq ψk)))
          (Circuit.eval (Circuit.ofCodes m (V.gates n))
            (embedState (V.witnessQubits n) (inputState m x) (castQubitsEquiv hw_eq ψi))) =
        inner ℂ (castQubitsEquiv hw_eq ψk) (castQubitsEquiv hw_eq ψi) := by
      rw [(Circuit.eval (Circuit.ofCodes m (V.gates n))).inner_map_map,
        (embedState (V.witnessQubits n) (inputState m x)).inner_map_map]
    rw [hV_inner, hU_inner]
    simp only [A_rhs, α, β, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_add_right, inner_smul_right]
    push_cast
    rfl
  rw [countEigenvaluesGe_cast hw_eq (V'.acceptOp x_i) _ A_rhs hS_rhs hinner,
    countEigenvaluesGe_affine (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric
      (by norm_num : (0 : ℝ) < α) β _ hS_rhs]
  congr 1
  dsimp only [α, β]
  ring

end ShiftAffineVerifier


end Papers.arxiv_2411_02602
