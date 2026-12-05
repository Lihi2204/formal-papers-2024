module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Sutcliffe, "Smarter k-Partitioning
   of ZX-Diagrams for Improved Quantum Circuit Simulation", arXiv:2409.00828,
   https://arxiv.org/abs/2409.00828. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00828.SegmentRegrouping
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Low-Level Bitwise CUDA Regrouping Kernel (`app:cudacode`, Listing 1)

This module formalizes Appendix A (`listing:regroupGPU`, `main.tex:409-477`) of Matthew Sutcliffe,
*"Smarter k-Partitioning of ZX-Diagrams for Improved Quantum Circuit Simulation"*
(`arXiv:2409.00828`), proving exact bit-level and complex-arithmetic equivalence between the
bitwise CUDA kernel `regroup_pair_gpu` and the high-level regrouping specification of Algorithm 1
(`SegmentRegrouping.lean`).

## Main definitions

* `Papers.arxiv_2409_00828.bitExtractLoop`, `Papers.arxiv_2409_00828.bitExtract`: exact
  functional translation of the bitwise `for (int i = 0; i < N_params; ++i)` index-extraction
  loop in `listing:regroupGPU` (`main.tex:433-450`).
* `Papers.arxiv_2409_00828.subsetBitmask`: integer bitmask encoding `paramsA`, `paramsB`,
  `paramsC` of a parameter subset relative to an ordered collective parameter list
  (`main.tex:470`).
* `Papers.arxiv_2409_00828.regroupPairGpuRe`, `Papers.arxiv_2409_00828.regroupPairGpuIm`:
  exact parallel thread-sum semantics of `atomicAdd` accumulation into `AB_re` and `AB_im`
  (`main.tex:455-462`).

## Main results

* `Papers.arxiv_2409_00828.bitExtract_succ`: closed-form recurrence for `bitExtract`.
* `Papers.arxiv_2409_00828.bitExtract_eq_binToDec_localiseBits`: exact bit-for-bit equality
  between the CUDA bitmask extraction loop and `bin_to_dec (localise_bits (dec_to_bin ...))`.
* `Papers.arxiv_2409_00828.regroupPairGpu_eq_contraction_sum` and
  `Papers.arxiv_2409_00828.regroupPairGpu_eq_regroupPair`: exact real and imaginary entry
  agreement between `regroup_pair_gpu` and Algorithm 1 (`regroupPair`).
* `Papers.arxiv_2409_00828.gpu_paper_bitmasks`,
  `Papers.arxiv_2409_00828.gpu_paper_index_five`,
  `Papers.arxiv_2409_00828.gpu_table1_witness`: verification of the worked example in
  `main.tex:470-472` and a concrete non-degenerate complex witness.
-/

public section

namespace Papers.arxiv_2409_00828

open scoped BigOperators Finset

/-! ### Bitwise index extraction loop (`listing:regroupGPU`, `main.tex:433-450`) -/

/-- Exact functional counterpart of the `for (int i = 0; i < N_params; ++i)` bitwise extraction
loop in `regroup_pair_gpu` (`listing:regroupGPU`, `main.tex:441-450`), updating `(out, shift)`
while shifting `mask` and `abc` right by `1` bit per iteration. -/
@[expose] def bitExtractLoop (out shift mask abc : ℕ) : ℕ → ℕ × ℕ
  | 0 => (out, shift)
  | rem + 1 =>
    let (out', shift') :=
      if (mask &&& 1) = 1 then
        ((((abc &&& 1) <<< shift) ||| out), shift + 1)
      else
        (out, shift)
    bitExtractLoop out' shift' (mask >>> 1) (abc >>> 1) rem

/-- Extract the localized parameter index from thread index `abc` using bitmask `mask` over
`nParams` parameters (`listing:regroupGPU`, `main.tex:433-450`). -/
@[expose] def bitExtract (mask abc nParams : ℕ) : ℕ :=
  (bitExtractLoop 0 0 mask abc nParams).1

/-- Encode `subset` as an MSB-first integer bitmask relative to `params` (`main.tex:470`):
e.g. `subsetBitmask [a, b, c] [a, b] = 0b110 = 6`. -/
@[expose] def subsetBitmask {V : Type*} [DecidableEq V] (params subset : List V) : ℕ :=
  binToDec (params.map fun v ↦ decide (v ∈ subset))

private lemma and_one_eq_mod_two (n : ℕ) : (n &&& 1) = n % 2 := by
  rw [Nat.and_one_is_mod]

private lemma shiftRight_one_eq_div_two (n : ℕ) : (n >>> 1) = n / 2 := by
  rw [Nat.shiftRight_eq_div_pow, pow_one]

private lemma bit_shiftLeft_or_eq_add {b x out : ℕ} (hb : b ≤ 1) (hout : out < 2 ^ x) :
    ((b <<< x) ||| out) = out + b * 2 ^ x := by
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases hb01 with rfl | rfl
  · simp
  · rw [Nat.shiftLeft_eq, one_mul, Nat.or_comm]
    refine Nat.eq_of_testBit_eq fun k ↦ ?_
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hkx : k < x
    · have hne : x ≠ k := by omega
      simp only [hne, decide_false, Bool.or_false]
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hsplit : 2 ^ x = 2 ^ k * 2 ^ (x - k) := by
        rw [← pow_add]; congr 1; omega
      have hdiv : (out + 2 ^ x) / 2 ^ k = out / 2 ^ k + 2 ^ (x - k) := by
        rw [hsplit, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
      have hmod_zero : 2 ^ (x - k) % 2 = 0 := by
        obtain ⟨m, hm⟩ : ∃ m, x - k = m + 1 := ⟨x - k - 1, by omega⟩
        rw [hm, pow_succ]; omega
      rw [hdiv, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod,
        Nat.add_mod, hmod_zero, add_zero, Nat.mod_mod]
    · by_cases hkeq : k = x
      · subst hkeq
        have hzero : out.testBit k = false := Nat.testBit_eq_false_of_lt hout
        simp only [hzero, decide_true, Bool.false_or]
        have hdiv : (out + 2 ^ k) / 2 ^ k = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hout, zero_add]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
        rfl
      · have hgt : x < k := by omega
        have hne : x ≠ k := by omega
        have hlt1 : out < 2 ^ k := lt_trans hout (Nat.pow_lt_pow_right (by decide) hgt)
        have hlt2 : out + 2 ^ x < 2 ^ k := by
          have hle : 2 ^ (x + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          rw [pow_succ] at hle
          omega
        simp [hne, Nat.testBit_eq_false_of_lt hlt1, Nat.testBit_eq_false_of_lt hlt2]

private lemma bitExtractLoop_fst_eq (rem : ℕ) :
    ∀ out shift mask abc : ℕ, out < 2 ^ shift →
      (bitExtractLoop out shift mask abc rem).1 =
        out + (bitExtractLoop 0 0 mask abc rem).1 * 2 ^ shift := by
  induction rem with
  | zero =>
    intro out shift mask abc _
    simp [bitExtractLoop]
  | succ rem ih =>
    intro out shift mask abc hout
    simp only [bitExtractLoop, and_one_eq_mod_two, shiftRight_one_eq_div_two]
    by_cases hmask : mask % 2 = 1
    · simp only [hmask, ↓reduceIte]
      have habc : abc % 2 ≤ 1 := by omega
      have hbit : (((abc % 2) <<< shift) ||| out) = out + (abc % 2) * 2 ^ shift :=
        bit_shiftLeft_or_eq_add habc hout
      have hbit0 : (((abc % 2) <<< 0) ||| 0) = abc % 2 := by
        simp
      have hout' : out + (abc % 2) * 2 ^ shift < 2 ^ (shift + 1) := by
        rw [pow_succ]
        have : (abc % 2) * 2 ^ shift ≤ 2 ^ shift := by
          rcases (show abc % 2 = 0 ∨ abc % 2 = 1 by omega) with h | h <;> simp [h]
        omega
      have hout0 : abc % 2 < 2 ^ 1 := by omega
      rw [hbit, hbit0, ih _ (shift + 1) _ _ hout', ih _ 1 _ _ hout0]
      rw [pow_succ, pow_one]
      ring
    · simp only [hmask, ↓reduceIte]
      exact ih out shift (mask / 2) (abc / 2) hout

@[simp]
theorem bitExtract_zero (mask abc : ℕ) : bitExtract mask abc 0 = 0 := rfl

/-- Closed-form LSB recurrence satisfied by the CUDA bitwise loop `bitExtract`. -/
theorem bitExtract_succ (mask abc n : ℕ) :
    bitExtract mask abc (n + 1) =
      if mask % 2 = 1 then
        abc % 2 + 2 * bitExtract (mask / 2) (abc / 2) n
      else
        bitExtract (mask / 2) (abc / 2) n := by
  simp only [bitExtract, bitExtractLoop, and_one_eq_mod_two, shiftRight_one_eq_div_two]
  by_cases hmask : mask % 2 = 1
  · simp only [hmask, ↓reduceIte]
    have hbit0 : (((abc % 2) <<< 0) ||| 0) = abc % 2 := by
      simp
    rw [hbit0, bitExtractLoop_fst_eq n (abc % 2) 1 (mask / 2) (abc / 2) (by omega), pow_one]
    ring
  · simp only [hmask, ↓reduceIte]

private lemma subsetBitmask_append_singleton {V : Type*} [DecidableEq V]
    (ps subset : List V) (p : V) :
    subsetBitmask (ps ++ [p]) subset =
      2 * subsetBitmask ps subset + (decide (p ∈ subset)).toNat := by
  simp only [subsetBitmask, List.map_append, List.map_singleton, binToDec_append_singleton]

private lemma sublist_append_singleton_iff {V : Type*} {ps subset : List V} {p : V}
    (hp : p ∉ ps) (hsub : subset.Sublist (ps ++ [p])) :
    (p ∉ subset ∧ subset.Sublist ps) ∨
      ∃ subset', subset = subset' ++ [p] ∧ p ∉ subset' ∧ subset'.Sublist ps := by
  rcases List.sublist_append_iff.mp hsub with ⟨s₁, s₂, rfl, hs₁, hs₂⟩
  have hp₁ : p ∉ s₁ := fun h ↦ hp (hs₁.subset h)
  cases s₂ with
  | nil =>
    left
    simpa using ⟨hp₁, hs₁⟩
  | cons x xs =>
    have hlen : (x :: xs).length ≤ ([p] : List V).length := hs₂.length_le
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hxs
    have hx : x = p := by
      have := hs₂.subset (List.mem_singleton.mpr rfl)
      simpa using this
    subst hx
    right
    exact ⟨s₁, rfl, hp₁, hs₁⟩

/-- **Bit-level equivalence of Appendix A (`listing:regroupGPU`) and Algorithm 1
(`alg:regroupPseudo`)**: for every duplicate-free parameter ordering `params`, every
order-preserving sublist `subset` of `params`, and every thread index `abc : ℕ`, the bitwise
loop `bitExtract` produces the exact same localized index as
`binToDec (localiseBits (decToBin abc params.length) params subset)`. -/
theorem bitExtract_eq_binToDec_localiseBits {V : Type*} [DecidableEq V]
    (params : List V) (hnd : params.Nodup) :
    ∀ (subset : List V), subset.Sublist params → ∀ abc : ℕ,
      bitExtract (subsetBitmask params subset) abc params.length =
        binToDec (localiseBits (decToBin abc params.length) params subset) := by
  induction params using List.reverseRecOn with
  | nil =>
    intro subset hsub abc
    have hnil : subset = [] := List.eq_nil_of_sublist_nil hsub
    subst hnil
    rfl
  | append_singleton ps p ih =>
    have hnd_split := List.nodup_append.mp hnd
    have hnd_ps : ps.Nodup := hnd_split.1
    have hp_not_ps : p ∉ ps := fun h ↦ hnd_split.2.2 p h p (by simp) rfl
    intro subset hsub abc
    rw [List.length_append, List.length_singleton, subsetBitmask_append_singleton,
      bitExtract_succ, decToBin_succ]
    rcases sublist_append_singleton_iff hp_not_ps hsub with
      ⟨hp_not, hsub_ps⟩ | ⟨subset', rfl, hp_not', hsub_ps⟩
    · have hmod : ¬ (2 * subsetBitmask ps subset + (decide (p ∈ subset)).toNat) % 2 = 1 := by
        simp [hp_not]
      have hdiv : (2 * subsetBitmask ps subset + (decide (p ∈ subset)).toNat) / 2 =
          subsetBitmask ps subset := by
        simp [hp_not]
      rw [ite_eq_right hmod, hdiv, ih hnd_ps subset hsub_ps (abc / 2),
        localiseBits_append_singleton_not_mem (length_decToBin _ _)
          (fun v hv ↦ hsub_ps.subset hv)]
    · have hmem : p ∈ subset' ++ [p] := by simp
      have hmod : (2 * subsetBitmask ps (subset' ++ [p]) +
          (decide (p ∈ subset' ++ [p])).toNat) % 2 = 1 := by
        simp [hmem]
      have hdiv : (2 * subsetBitmask ps (subset' ++ [p]) +
          (decide (p ∈ subset' ++ [p])).toNat) / 2 =
          subsetBitmask ps (subset' ++ [p]) := by
        simp only [hmem, decide_true, Bool.toNat_true]
        omega
      have hmask_eq : subsetBitmask ps (subset' ++ [p]) = subsetBitmask ps subset' := by
        simp only [subsetBitmask]
        congr 1
        refine List.map_congr_left fun v hv ↦ ?_
        have hvp : v ≠ p := fun h ↦ hp_not_ps (h ▸ hv)
        simp [hvp]
      rw [ite_eq_left hmod, hdiv, hmask_eq, ih hnd_ps subset' hsub_ps (abc / 2)]
      rw [localiseBits_append_singleton_mem (length_decToBin _ _) hp_not_ps
        (fun v hv ↦ hsub_ps.subset hv), binToDec_append_singleton]
      have hbit : (decide (abc % 2 = 1)).toNat = abc % 2 := by
        rcases (show abc % 2 = 0 ∨ abc % 2 = 1 by omega) with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hbit, add_comm]

/-! ### Split real/imaginary CUDA accumulation kernel (`listing:regroupGPU`, `main.tex:452-463`) -/

/-- Exact real-part output entry `AB_re[k]` produced by summing all `2 ^ nParams` parallel
threads of `regroup_pair_gpu` (`listing:regroupGPU`, `main.tex:455-461`). -/
@[expose] def regroupPairGpuRe (paramsA paramsB paramsC nParams : ℕ)
    (aRe aIm bRe bIm : Array ℝ) (k : ℕ) : ℝ :=
  ∑ idx : Fin (2 ^ nParams),
    if bitExtract paramsC idx.1 nParams = k then
      let ab := bitExtract paramsA idx.1 nParams
      let bc := bitExtract paramsB idx.1 nParams
      aRe.getD ab 0 * bRe.getD bc 0 - aIm.getD ab 0 * bIm.getD bc 0
    else 0

/-- Exact imaginary-part output entry `AB_im[k]` produced by summing all `2 ^ nParams` parallel
threads of `regroup_pair_gpu` (`listing:regroupGPU`, `main.tex:455-461`). -/
@[expose] def regroupPairGpuIm (paramsA paramsB paramsC nParams : ℕ)
    (aRe aIm bRe bIm : Array ℝ) (k : ℕ) : ℝ :=
  ∑ idx : Fin (2 ^ nParams),
    if bitExtract paramsC idx.1 nParams = k then
      let ab := bitExtract paramsA idx.1 nParams
      let bc := bitExtract paramsB idx.1 nParams
      aRe.getD ab 0 * bIm.getD bc 0 + aIm.getD ab 0 * bRe.getD bc 0
    else 0

private lemma array_map_getD_re (arr : Array ℂ) (i : ℕ) :
    (arr.map Complex.re).getD i 0 = (arr.getD i 0).re := by
  simp only [Array.getD, Array.size_map]
  split_ifs with h
  · simp
  · simp

private lemma array_map_getD_im (arr : Array ℂ) (i : ℕ) :
    (arr.map Complex.im).getD i 0 = (arr.getD i 0).im := by
  simp only [Array.getD, Array.size_map]
  split_ifs with h
  · simp
  · simp

/-- Exact complex-number reconstruction of the split `(AB_re[k], AB_im[k])` CUDA arrays:
`(AB_re[k] : ℂ) + (AB_im[k] : ℂ) * I` equals the complex sum over all `2 ^ nParams` threads. -/
theorem regroupPairGpu_complex_eq (paramsA paramsB paramsC nParams : ℕ)
    (entriesA entriesB : Array ℂ) (k : ℕ) :
    let aRe := entriesA.map Complex.re
    let aIm := entriesA.map Complex.im
    let bRe := entriesB.map Complex.re
    let bIm := entriesB.map Complex.im
    ((regroupPairGpuRe paramsA paramsB paramsC nParams aRe aIm bRe bIm k : ℂ) +
      (regroupPairGpuIm paramsA paramsB paramsC nParams aRe aIm bRe bIm k : ℂ) * Complex.I) =
      ∑ idx : Fin (2 ^ nParams),
        if bitExtract paramsC idx.1 nParams = k then
          entriesA.getD (bitExtract paramsA idx.1 nParams) 0 *
            entriesB.getD (bitExtract paramsB idx.1 nParams) 0
        else 0 := by
  intro aRe aIm bRe bIm
  have hco (f : Fin (2 ^ nParams) → ℝ) : ((∑ x, f x : ℝ) : ℂ) = ∑ x, (f x : ℂ) :=
    map_sum Complex.ofRealHom _ _
  rw [regroupPairGpuRe, regroupPairGpuIm, hco, hco, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  split_ifs with h
  · simp only [aRe, aIm, bRe, bIm, array_map_getD_re, array_map_getD_im]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  · simp

/-- **End-to-end equivalence of the CUDA kernel (`listing:regroupGPU`) and Algorithm 1
(`alg:regroupPseudo`)**: when `segA.scope` and `segB.scope` are sublists of
`common := commonParams segA.scope segB.scope`, the real and imaginary arrays computed by
`regroup_pair_gpu` equal entry-for-entry the real and imaginary parts of `regroupPair`. -/
theorem regroupPairGpu_eq_regroupPair {V : Type*} [DecidableEq V]
    (segA segB : Segment ℂ V) (restVars : List V)
    (hsubA : segA.scope.Sublist (commonParams segA.scope segB.scope))
    (hsubB : segB.scope.Sublist (commonParams segA.scope segB.scope))
    (k : ℕ) (hk : k < 2 ^ (exclusiveParams segA.scope segB.scope restVars).length) :
    let common := commonParams segA.scope segB.scope
    let excl := exclusiveParams segA.scope segB.scope restVars
    let pA := subsetBitmask common segA.scope
    let pB := subsetBitmask common segB.scope
    let pC := subsetBitmask common excl
    let aRe := segA.entries.map Complex.re
    let aIm := segA.entries.map Complex.im
    let bRe := segB.entries.map Complex.re
    let bIm := segB.entries.map Complex.im
    regroupPairGpuRe pA pB pC common.length aRe aIm bRe bIm k =
        ((regroupPair segA segB restVars).entries.getD k 0).re ∧
      regroupPairGpuIm pA pB pC common.length aRe aIm bRe bIm k =
        ((regroupPair segA segB restVars).entries.getD k 0).im := by
  intro common excl pA pB pC aRe aIm bRe bIm
  have hnd : common.Nodup := nodup_commonParams segA.scope segB.scope
  have hsubE : excl.Sublist common := exclusiveParams_sublist_commonParams _ _ _
  have hcomplex :
      ((regroupPairGpuRe pA pB pC common.length aRe aIm bRe bIm k : ℂ) +
        (regroupPairGpuIm pA pB pC common.length aRe aIm bRe bIm k : ℂ) * Complex.I) =
      (regroupPair segA segB restVars).entries.getD k 0 := by
    rw [regroupPairGpu_complex_eq, regroupPair_entry_eq_sum_fin segA segB restVars k hk]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [bitExtract_eq_binToDec_localiseBits common hnd segA.scope hsubA idx.1,
      bitExtract_eq_binToDec_localiseBits common hnd segB.scope hsubB idx.1,
      bitExtract_eq_binToDec_localiseBits common hnd excl hsubE idx.1]
  constructor
  · have hre := congrArg Complex.re hcomplex
    simpa using hre
  · have him := congrArg Complex.im hcomplex
    simpa using him

/-! ### Verification of the worked Appendix A example (`main.tex:470-472`) -/

/-- Exact bitmasks for `{a, b}`, `{b, c}`, `{a, c}` inside `{a, b, c}` (`main.tex:470`):
`paramsA = 6 (110₂)`, `paramsB = 3 (011₂)`, `paramsC = 5 (101₂)`. -/
theorem gpu_paper_bitmasks :
    subsetBitmask ([0, 1, 2] : List ℕ) [0, 1] = 6 ∧
      subsetBitmask ([0, 1, 2] : List ℕ) [1, 2] = 3 ∧
      subsetBitmask ([0, 1, 2] : List ℕ) [0, 2] = 5 := by
  decide

/-- Exact thread-5 trace from `main.tex:472`: for `index = 5 (101₂)`, `bitExtract` produces
`ab = 2 (10₂)`, `bc = 1 (01₂)`, and `ac = 3 (11₂)`. -/
theorem gpu_paper_index_five :
    bitExtract 6 5 3 = 2 ∧ bitExtract 3 5 3 = 1 ∧ bitExtract 5 5 3 = 3 := by
  decide

/-- Non-degenerate complex witness verifying that `regroupPairGpuRe` and `regroupPairGpuIm`
agree entry-for-entry with `regroupPair` (Table 1) on concrete nonzero complex amplitudes. -/
theorem gpu_table1_witness :
    let segA : Segment ℂ ℕ := { scope := [0, 1], entries := #[1, Complex.I, 2, 1 - Complex.I] }
    let segB : Segment ℂ ℕ := { scope := [1, 2], entries := #[3, -Complex.I, 1 + Complex.I, 2] }
    let common := commonParams segA.scope segB.scope
    let excl := exclusiveParams segA.scope segB.scope [0, 2]
    let pA := subsetBitmask common segA.scope
    let pB := subsetBitmask common segB.scope
    let pC := subsetBitmask common excl
    let aRe := segA.entries.map Complex.re
    let aIm := segA.entries.map Complex.im
    let bRe := segB.entries.map Complex.re
    let bIm := segB.entries.map Complex.im
    ∀ k < 4,
      regroupPairGpuRe pA pB pC common.length aRe aIm bRe bIm k =
          ((regroupPair segA segB [0, 2]).entries.getD k 0).re ∧
        regroupPairGpuIm pA pB pC common.length aRe aIm bRe bIm k =
          ((regroupPair segA segB [0, 2]).entries.getD k 0).im := by
  intro segA segB common excl pA pB pC aRe aIm bRe bIm k hk
  exact regroupPairGpu_eq_regroupPair segA segB [0, 2] (by decide) (by decide) k hk

end Papers.arxiv_2409_00828
