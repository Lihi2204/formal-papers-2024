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

public import Papers.arxiv_2412_14933.DivisionBlocks

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Binary Division and Remainder Circuits (`DIV_n`, `MOD_n`)

This module completes Section 4.1.4 of `arXiv:2412.14933` (`main.tex:856-900`) by assembling the
grade-school division circuit `divCircuitXAIG` (`size_XAIG ≤ 4n²`) and simultaneous
division-remainder circuit `divModCircuitXAIG` (`size_XAIG ≤ 4n² + 3n`), together with
non-degenerate intended-domain joint non-vacuity witnesses.

## Main definitions

* `divStepXAIG`, `divModStepsXAIG`: single-bit and `s`-step grade-school division iterations.
* `divCircuitXAIG`, `divModCircuitXAIG`: constructive XAIG circuits computing `DIV_n` and
  `(DIV_n, MOD_n)` on all `n`-bit inputs with `Y > 0`.

## Main results

* `divCircuitXAIG_computesOn`, `binarySize_divCircuitXAIG_le`, `xaigComplexityOn_divFun_le`:
  `size_XAIG(DIV_n) ≤ 4n²` for all `n : ℕ` (`main.tex:900`).
* `divModCircuitXAIG_computesOn`, `binarySize_divModCircuitXAIG_le`: simultaneous `DIV_n` and
  `MOD_n` computation in size `≤ 4n² + 3n`.
* `divMod_witness_13_3`, `factorization_witness_15_and_7`, `npnoEquiv_witness_and_or`,
  `hybrid_partial_synthesis_witness_maj6`: non-degenerate intended-domain joint witnesses.
-/

public section

namespace Papers.arxiv_2412_14933

open Cslib Cslib.BitString Cslib.Circuits

/-! ### Complete `DIV_n` (`≤ 4n²`) and `(DIV_n, MOD_n)` (`≤ 4n² + 3n`) (`main.tex:856-900`) -/

/-- One grade-school division iteration at bit position `i < n` (`k = n - i`):
takes `(x' : BitString n, y : BitString n, q : BitString (n - 1))` where
`q t = divOverflowFlag y (t + 1)`, and outputs `(x'_next : BitString n, z_i : Bool)`. -/
def divStepXAIG (n i : ℕ) (hi : i < n) :
    Circuit xaigSignature ((n + n) + (n - 1)) (n + 1) :=
  let k := n - i
  let cmpIn : Fin (k + k) → Fin ((n + n) + (n - 1)) :=
    Fin.addCases
      (fun j : Fin k => Fin.castAdd (n - 1) (Fin.castAdd n ⟨i + j.val, by omega⟩))
      (fun j : Fin k => Fin.castAdd (n - 1) (Fin.natAdd n ⟨j.val, by omega⟩))
  let cmp : Circuit xaigSignature ((n + n) + (n - 1)) (k + 1) :=
    (compareSubCircuitXAIG k).mapInputs cmpIn
  -- stage1 outputs: (x' : n, diff : k, c_i : 1, q : n - 1) bundled as `(n + (k + 1)) + (n - 1)`
  let xWire : Circuit xaigSignature ((n + n) + (n - 1)) n :=
    Circuit.wiring xaigSignature (fun j => Fin.castAdd (n - 1) (Fin.castAdd n j))
  let qWire : Circuit xaigSignature ((n + n) + (n - 1)) (n - 1) :=
    Circuit.wiring xaigSignature (Fin.natAdd (n + n))
  let stage1 : Circuit xaigSignature ((n + n) + (n - 1)) ((n + (k + 1)) + (n - 1)) :=
    (xWire.append cmp).append qWire
  -- Compute z_i: `!c_i` if `i = 0`, else `!c_i && !q_{n - i - 1}`
  let zCirc : Circuit xaigSignature ((n + (k + 1)) + (n - 1)) 1 :=
    if hz : i = 0 then
      xaigNotWire (Fin.castAdd (n - 1) (Fin.natAdd n (Fin.natAdd k 0)))
    else
      (xaigAndSigned true true false).mapInputs
        ![Fin.castAdd (n - 1) (Fin.natAdd n (Fin.natAdd k 0)),
          Fin.natAdd (n + (k + 1)) ⟨k - 1, by omega⟩]
  -- stage2 outputs: (x' : n, diff : k, z_i : 1) bundled as `(n + k) + 1`
  let keepXD : Circuit xaigSignature ((n + (k + 1)) + (n - 1)) (n + k) :=
    Circuit.wiring xaigSignature (Fin.addCases
      (fun j : Fin n => Fin.castAdd (n - 1) (Fin.castAdd (k + 1) j))
      (fun j : Fin k => Fin.castAdd (n - 1) (Fin.natAdd n (Fin.castAdd 1 j))))
  let stage2 : Circuit xaigSignature ((n + (k + 1)) + (n - 1)) ((n + k) + 1) :=
    keepXD.append zCirc
  -- stage3: ITE on the upper k bits of x' and diff controlled by z_i
  let iteIn : Fin (1 + (k + k)) → Fin ((n + k) + 1) :=
    Fin.addCases
      (fun _ => Fin.natAdd (n + k) 0)
      (Fin.addCases
        (fun j : Fin k => Fin.castAdd 1 (Fin.natAdd n j))
        (fun j : Fin k => Fin.castAdd 1 (Fin.castAdd k ⟨i + j.val, by omega⟩)))
  let hiUpd : Circuit xaigSignature ((n + k) + 1) k := (iteVecXAIG k).mapInputs iteIn
  let lowKeep : Circuit xaigSignature ((n + k) + 1) i :=
    Circuit.wiring xaigSignature (fun j => Fin.castAdd 1 (Fin.castAdd k ⟨j.val, by omega⟩))
  let zKeep : Circuit xaigSignature ((n + k) + 1) 1 :=
    Circuit.wiring xaigSignature (fun _ => Fin.natAdd (n + k) 0)
  let stage3 : Circuit xaigSignature ((n + k) + 1) ((i + k) + 1) :=
    (lowKeep.append hiUpd).append zKeep
  let reindex : Fin (n + 1) → Fin ((i + k) + 1) :=
    Fin.addCases
      (fun j : Fin n =>
        if hlt : j.val < i then Fin.castAdd 1 (Fin.castAdd k ⟨j.val, hlt⟩)
        else Fin.castAdd 1 (Fin.natAdd i ⟨j.val - i, by omega⟩))
      (fun _ => Fin.natAdd (i + k) 0)
  ((stage3.comapOutputs reindex).comp stage2).comp stage1

/-- Exact binary-gate size of `divStepXAIG n i hi` (`k = n - i ≥ 1`):
`8k - 3` at `i = 0`, and `8k - 2` for `i > 0`. -/
theorem binarySize_divStepXAIG (n i : ℕ) (hi : i < n) :
    binarySize (divStepXAIG n i hi) =
      8 * (n - i) - 3 + (if i = 0 then 0 else 1) := by
  have hkpos : n - i ≠ 0 := by omega
  dsimp only [divStepXAIG]
  by_cases hz : i = 0
  · subst hz
    have hn0 : n ≠ 0 := by omega
    simp only [↓reduceDIte, ↓reduceIte, Nat.sub_zero, binarySize_comp, binarySize_comapOutputs,
      binarySize_append, binarySize_mapInputs, binarySize_wiring, binarySize_xaigNotWire,
      binarySize_iteVecXAIG, binarySize_compareSubCircuitXAIG, hn0, zero_add, add_zero]
    omega
  · simp only [hz, ↓reduceDIte, ↓reduceIte, binarySize_comp, binarySize_comapOutputs,
      binarySize_append, binarySize_mapInputs, binarySize_wiring, binarySize_xaigAndSigned,
      binarySize_iteVecXAIG, binarySize_compareSubCircuitXAIG, hkpos, zero_add, add_zero]
    omega

/-- Exact semantic specification of `divStepXAIG n i hi`:
when `q t = divOverflowFlag y (t + 1)`, `divStepXAIG` sets `z_i = decide (2^i * int(y) ≤ int(x'))`
and updates `int(x'_next) = if z_i then int(x') - 2^i * int(y) else int(x')`. -/
theorem eval_divStepXAIG {n i : ℕ} (hi : i < n) (x' y : BitString n)
    (q : BitString (n - 1)) (hq : ∀ t : Fin (n - 1), q t = divOverflowFlag y (t.val + 1)) :
    let out := (divStepXAIG n i hi).eval xaigInterpretation (Fin.append (Fin.append x' y) q)
    let xNext : BitString n := fun j => out (Fin.castAdd 1 j)
    let zi : Bool := out (Fin.natAdd n 0)
    zi = decide (2 ^ i * natOfBits y ≤ natOfBits x') ∧
      natOfBits xNext =
        if zi then natOfBits x' - 2 ^ i * natOfBits y else natOfBits x' := by
  let k := n - i
  let inp := Fin.append (Fin.append x' y) q
  let aSlice : BitString k := highSlice x' i hi.le
  let bSlice : BitString k := lowSlice y k (Nat.sub_le n i)
  set cmpOut := (compareSubCircuitXAIG k).eval xaigInterpretation (Fin.append aSlice bSlice)
  let diff : BitString k := fun j => cmpOut (Fin.castAdd 1 j)
  let ci : Bool := cmpOut (Fin.natAdd k 0)
  have hcmpIn :
      inp ∘ Fin.addCases
          (fun j : Fin k => Fin.castAdd (n - 1) (Fin.castAdd n ⟨i + j.val, by omega⟩))
          (fun j : Fin k => Fin.castAdd (n - 1) (Fin.natAdd n ⟨j.val, by omega⟩)) =
        Fin.append aSlice bSlice := by
    funext t
    refine Fin.addCases (fun j => ?_) (fun j => ?_) t
    · simp only [Function.comp_apply, Fin.addCases_left, inp, Fin.append_left, aSlice,
        highSlice_apply]
    · simp only [Function.comp_apply, Fin.addCases_right, inp, Fin.append_left, Fin.append_right,
        bSlice, lowSlice_apply]
  let st1 : BitString ((n + (k + 1)) + (n - 1)) := Fin.append (Fin.append x' cmpOut) q
  have hst1 :
      (((Circuit.wiring xaigSignature
            (fun j : Fin n => Fin.castAdd (n - 1) (Fin.castAdd n j))).append
            ((compareSubCircuitXAIG k).mapInputs
              (Fin.addCases
                (fun j : Fin k => Fin.castAdd (n - 1) (Fin.castAdd n ⟨i + j.val, by omega⟩))
                (fun j : Fin k => Fin.castAdd (n - 1) (Fin.natAdd n ⟨j.val, by omega⟩))))).append
          (Circuit.wiring xaigSignature (Fin.natAdd (n + n)))).eval
            xaigInterpretation inp = st1 := by
    rw [Circuit.eval_append, Circuit.eval_append, Circuit.eval_wiring, Circuit.eval_mapInputs,
      Circuit.eval_wiring, hcmpIn]
    congr 1
    · congr 1
      funext j; simp [inp, Fin.append_left]
    · funext j; simp [inp, Fin.append_right]
  let zVal : Bool := decide (2 ^ i * natOfBits y ≤ natOfBits x')
  have hzVal :
      (if hz : i = 0 then
          (xaigNotWire (Fin.castAdd (n - 1) (Fin.natAdd n (Fin.natAdd k 0)))).eval
            xaigInterpretation st1
        else
          ((xaigAndSigned true true false).mapInputs
            ![Fin.castAdd (n - 1) (Fin.natAdd n (Fin.natAdd k 0)),
              Fin.natAdd (n + (k + 1)) ⟨k - 1, by omega⟩]).eval
                xaigInterpretation st1) = ![zVal] := by
    funext r; fin_cases r
    by_cases hz : i = 0
    · simp only [hz, ↓reduceDIte]
      change (xaigNotWire (Fin.castAdd (n - 1) (Fin.natAdd n (Fin.natAdd k 0)))).eval
          xaigInterpretation st1 0 = zVal
      rw [eval_xaigNotWire]
      have hci : st1 (Fin.castAdd (n - 1) (Fin.natAdd n (Fin.natAdd k 0))) = ci := by
        simp only [st1, Fin.append_left, Fin.append_right, ci]
      rw [hci]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true', zVal, decide_eq_true_eq, ci]
      rw [compareSubCircuitXAIG_borrow_eq_false_iff, div_step_ge_iff x' y i hi]
      have hylt : natOfBits y < 2 ^ (n - i) := by
        subst hz; simpa using natOfBits_lt y
      simp only [hylt, true_and, aSlice, bSlice, k]
    · simp only [hz, ↓reduceDIte, Circuit.eval_mapInputs, eval_xaigAndSigned]
      have hci : st1 (Fin.castAdd (n - 1) (Fin.natAdd n (Fin.natAdd k 0))) = ci := by
        simp only [st1, Fin.append_left, Fin.append_right, ci]
      have hqk : st1 (Fin.natAdd (n + (k + 1)) ⟨k - 1, by omega⟩) = divOverflowFlag y k := by
        simp only [st1, Fin.append_right]
        rw [hq ⟨k - 1, by omega⟩]
        congr 1; simp only [k]; omega
      change (((st1 (Fin.castAdd (n - 1) (Fin.natAdd n (Fin.natAdd k 0))) ^^ true) &&
          (st1 (Fin.natAdd (n + (k + 1)) ⟨k - 1, by omega⟩) ^^ true)) ^^ false) = zVal
      rw [hci, hqk]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.xor_false, Bool.and_eq_true, Bool.xor_true, Bool.not_eq_true',
        zVal, decide_eq_true_eq, ci]
      rw [compareSubCircuitXAIG_borrow_eq_false_iff,
        divOverflowFlag_eq_false_iff y k (Nat.sub_le n i), div_step_ge_iff x' y i hi]
      exact and_comm
  let st2 : BitString ((n + k) + 1) := Fin.append (Fin.append x' diff) ![zVal]
  have hst2 :
      ((Circuit.wiring xaigSignature (Fin.addCases
            (fun j : Fin n => Fin.castAdd (n - 1) (Fin.castAdd (k + 1) j))
            (fun j : Fin k => Fin.castAdd (n - 1) (Fin.natAdd n (Fin.castAdd 1 j))))).append
          (if hz : i = 0 then
            xaigNotWire (Fin.castAdd (n - 1) (Fin.natAdd n (Fin.natAdd k 0)))
          else
            (xaigAndSigned true true false).mapInputs
              ![Fin.castAdd (n - 1) (Fin.natAdd n (Fin.natAdd k 0)),
                Fin.natAdd (n + (k + 1)) ⟨k - 1, by omega⟩])).eval
                  xaigInterpretation st1 = st2 := by
    rw [Circuit.eval_append, Circuit.eval_wiring]
    congr 1
    · funext t
      refine Fin.addCases (fun j => ?_) (fun j => ?_) t
      · simp [st1, Fin.append_left]
      · simp [st1, Fin.append_left, Fin.append_right, diff]
    · by_cases hz : i = 0 <;> simpa [hz] using hzVal
  have hiteIn :
      st2 ∘ Fin.addCases
          (fun _ : Fin 1 => Fin.natAdd (n + k) 0)
          (Fin.addCases
            (fun j : Fin k => Fin.castAdd 1 (Fin.natAdd n j))
            (fun j : Fin k => Fin.castAdd 1 (Fin.castAdd k ⟨i + j.val, by omega⟩))) =
        Fin.append ![zVal] (Fin.append diff aSlice) := by
    funext t
    refine Fin.addCases (fun j => ?_) (fun j => ?_) t
    · fin_cases j
      simp only [Function.comp_apply, Fin.addCases_left, st2, Fin.append_right, Fin.append_left]
      rfl
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) j
      · simp only [Function.comp_apply, Fin.addCases_right, Fin.addCases_left, st2,
          Fin.append_left, Fin.append_right]
      · simp only [Function.comp_apply, Fin.addCases_right, st2, Fin.append_left,
          Fin.append_right, aSlice, highSlice_apply]
  set out := (divStepXAIG n i hi).eval xaigInterpretation inp
  have hout_z : out (Fin.natAdd n 0) = zVal := by
    dsimp only [out, divStepXAIG]
    rw [Circuit.eval_comp, Circuit.eval_comp, hst1, hst2, Circuit.eval_comapOutputs]
    simp only [Function.comp_apply, Fin.addCases_right, Circuit.eval_append, Fin.append_right,
      Circuit.eval_wiring, st2, k, Matrix.cons_val_zero]
  have hout_x : (fun j : Fin n => out (Fin.castAdd 1 j)) =
      replaceHigh x' i (if zVal then diff else aSlice) := by
    funext j
    dsimp only [out, divStepXAIG]
    rw [Circuit.eval_comp, Circuit.eval_comp, hst1, hst2, Circuit.eval_comapOutputs]
    simp only [Function.comp_apply, Fin.addCases_left, replaceHigh_apply]
    by_cases hlt : j.val < i
    · simp only [hlt, ↓reduceDIte, Circuit.eval_append, Fin.append_left, Circuit.eval_wiring,
        Function.comp_apply, st2, k]
    · simp only [hlt, ↓reduceDIte, Circuit.eval_append, Fin.append_left, Fin.append_right,
        Circuit.eval_mapInputs]
      change (iteVecXAIG k).eval xaigInterpretation
          (st2 ∘ Fin.addCases
            (fun _ : Fin 1 => Fin.natAdd (n + k) 0)
            (Fin.addCases
              (fun j : Fin k => Fin.castAdd 1 (Fin.natAdd n j))
              (fun j : Fin k => Fin.castAdd 1 (Fin.castAdd k ⟨i + j.val, by omega⟩))))
          ⟨j.val - i, by omega⟩ = _
      rw [hiteIn, eval_iteVecXAIG]
  refine ⟨hout_z, ?_⟩
  rw [hout_z, hout_x, natOfBits_replaceHigh x' i hi.le]
  by_cases hcond : 2 ^ i * natOfBits y ≤ natOfBits x'
  · have hzT : zVal = true := by simp [zVal, hcond]
    simp only [hzT, ↓reduceIte]
    have ⟨hylt, hle⟩ := (div_step_ge_iff x' y i hi).mp hcond
    have hdiff : natOfBits diff = natOfBits aSlice - natOfBits bSlice :=
      compareSubCircuitXAIG_diff_of_le aSlice bSlice hle
    have hyb : natOfBits y = natOfBits bSlice :=
      natOfBits_eq_lowSlice_of_lt y k (Nat.sub_le n i) hylt
    have hsplit := natOfBits_split_slice x' i hi.le
    rw [hdiff, hyb]
    change natOfBits (lowSlice x' i hi.le) + 2 ^ i * (natOfBits aSlice - natOfBits bSlice) =
      natOfBits x' - 2 ^ i * natOfBits bSlice
    rw [Nat.mul_sub_left_distrib]
    change natOfBits x' = natOfBits (lowSlice x' i hi.le) + 2 ^ i * natOfBits aSlice at hsplit
    have hmulLe : 2 ^ i * natOfBits bSlice ≤ 2 ^ i * natOfBits aSlice :=
      Nat.mul_le_mul_left (2 ^ i) hle
    omega
  · have hzF : zVal = false := by simp [zVal, hcond]
    simp only [hzF, Bool.false_eq_true, ↓reduceIte]
    exact (natOfBits_split_slice x' i hi.le).symm

/-- Iterated grade-school division circuit performing the top `s` steps (`i = n - 1, ..., n - s`),
taking `(x, y, q)` and outputting `(x'_rem : BitString n, z_top : BitString s)`. -/
def divModStepsXAIG (n : ℕ) : (s : ℕ) → (hs : s ≤ n) →
    Circuit xaigSignature ((n + n) + (n - 1)) (n + s)
  | 0, _ =>
    Circuit.wiring xaigSignature (Fin.addCases
      (fun j : Fin n => Fin.castAdd (n - 1) (Fin.castAdd n j))
      Fin.elim0)
  | s + 1, hs =>
    let prev : Circuit xaigSignature ((n + n) + (n - 1)) (n + s) :=
      divModStepsXAIG n s (by omega)
    let keepYQ : Circuit xaigSignature ((n + n) + (n - 1)) (n + (n - 1)) :=
      Circuit.wiring xaigSignature (Fin.addCases
        (fun j : Fin n => Fin.castAdd (n - 1) (Fin.natAdd n j))
        (fun j : Fin (n - 1) => Fin.natAdd (n + n) j))
    -- stage1 outputs: (x'_prev : n, z_top : s, y : n, q : n - 1)
    let stage1 : Circuit xaigSignature ((n + n) + (n - 1)) ((n + s) + (n + (n - 1))) :=
      prev.append keepYQ
    let stepIn : Fin ((n + n) + (n - 1)) → Fin ((n + s) + (n + (n - 1))) :=
      Fin.addCases
        (Fin.addCases
          (fun j : Fin n => Fin.castAdd (n + (n - 1)) (Fin.castAdd s j))
          (fun j : Fin n => Fin.natAdd (n + s) (Fin.castAdd (n - 1) j)))
        (fun j : Fin (n - 1) => Fin.natAdd (n + s) (Fin.natAdd n j))
    let step : Circuit xaigSignature ((n + s) + (n + (n - 1))) (n + 1) :=
      (divStepXAIG n (n - (s + 1)) (by omega)).mapInputs stepIn
    let keepZ : Circuit xaigSignature ((n + s) + (n + (n - 1))) s :=
      Circuit.wiring xaigSignature (fun j => Fin.castAdd (n + (n - 1)) (Fin.natAdd n j))
    -- stage2 outputs: (x'_new : n, z_i : 1, z_top : s)
    let stage2 : Circuit xaigSignature ((n + s) + (n + (n - 1))) ((n + 1) + s) :=
      step.append keepZ
    let reindex : Fin (n + (s + 1)) → Fin ((n + 1) + s) :=
      Fin.addCases
        (fun j : Fin n => Fin.castAdd s (Fin.castAdd 1 j))
        (Fin.cases (Fin.castAdd s (Fin.natAdd n 0)) (fun j : Fin s => Fin.natAdd (n + 1) j))
    (stage2.comapOutputs reindex).comp stage1

/-- Exact binary-gate size of `divModStepsXAIG n s`:
for `s < n` (only steps with `i ≥ 1`), `binarySize = 4 * s^2 + 2 * s`;
at `s = n` (for `n ≥ 1`), `binarySize = 4 * n^2 + 2 * n - 1`. -/
theorem binarySize_divModStepsXAIG (n : ℕ) :
    ∀ (s : ℕ) (hs : s ≤ n),
      binarySize (divModStepsXAIG n s hs) =
        if s < n then 4 * s ^ 2 + 2 * s else if n = 0 then 0 else 4 * n ^ 2 + 2 * n - 1
  | 0, _ => by
    simp only [divModStepsXAIG, binarySize_wiring]
    split_ifs <;> omega
  | s + 1, hs => by
    have ih := binarySize_divModStepsXAIG n s (by omega)
    have hltPrev : s < n := by omega
    simp only [hltPrev, ↓reduceIte] at ih
    dsimp only [divModStepsXAIG]
    simp only [binarySize_comp, binarySize_comapOutputs, binarySize_append, binarySize_mapInputs,
      binarySize_wiring, add_zero, ih, binarySize_divStepXAIG]
    have hsub : n - (n - (s + 1)) = s + 1 := by omega
    rw [hsub]
    by_cases hlt : s + 1 < n
    · have hne : n - (s + 1) ≠ 0 := by omega
      simp only [hlt, hne, ↓reduceIte]
      have hsq : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
      omega
    · have heq : s + 1 = n := by omega
      have h0 : n - (s + 1) = 0 := by omega
      have hn : n ≠ 0 := by omega
      simp only [hlt, h0, hn, ↓reduceIte]
      have hsq : n ^ 2 = s ^ 2 + 2 * s + 1 := by rw [← heq]; ring
      omega

/-- Loop invariant of `divModStepsXAIG n s hs`: whenever `0 < natOfBits y` and
`q t = divOverflowFlag y (t + 1)`, the output `(xRem, zTop)` satisfies
`int(x) = int(zTop) * (2^(n - s) * int(y)) + int(xRem)` and `int(xRem) < 2^(n - s) * int(y)`. -/
theorem divModStepsXAIG_invariant (n : ℕ) (x y : BitString n) (hy : 0 < natOfBits y)
    (q : BitString (n - 1)) (hq : ∀ t : Fin (n - 1), q t = divOverflowFlag y (t.val + 1)) :
    ∀ (s : ℕ) (hs : s ≤ n),
      let out := (divModStepsXAIG n s hs).eval xaigInterpretation (Fin.append (Fin.append x y) q)
      let xRem : BitString n := fun j => out (Fin.castAdd s j)
      let zTop : BitString s := fun j => out (Fin.natAdd n j)
      natOfBits x = natOfBits zTop * (2 ^ (n - s) * natOfBits y) + natOfBits xRem ∧
        natOfBits xRem < 2 ^ (n - s) * natOfBits y
  | 0, _ => by
    have hout : (fun j : Fin n =>
        (divModStepsXAIG n 0 (Nat.zero_le n)).eval xaigInterpretation
          (Fin.append (Fin.append x y) q) (Fin.castAdd 0 j)) = x := by
      funext j
      simp only [divModStepsXAIG, Circuit.eval_wiring, Function.comp_apply, Fin.addCases_left,
        Fin.append_left]
    have hz : natOfBits (fun j : Fin 0 =>
        (divModStepsXAIG n 0 (Nat.zero_le n)).eval xaigInterpretation
          (Fin.append (Fin.append x y) q) (Fin.natAdd n j)) = 0 := by
      rw [natOfBits_eq_sum]; simp
    dsimp only
    rw [hout, hz, zero_mul, zero_add, Nat.sub_zero]
    exact ⟨rfl, (natOfBits_lt x).trans_le (Nat.le_mul_of_pos_right (2 ^ n) hy)⟩
  | s + 1, hs => by
    have ih := divModStepsXAIG_invariant n x y hy q hq s (by omega)
    let inp := Fin.append (Fin.append x y) q
    set prevOut := (divModStepsXAIG n s (by omega)).eval xaigInterpretation inp
    let xPrev : BitString n := fun j => prevOut (Fin.castAdd s j)
    let zPrev : BitString s := fun j => prevOut (Fin.natAdd n j)
    let st1 : BitString ((n + s) + (n + (n - 1))) := Fin.append prevOut (Fin.append y q)
    have hst1 :
        ((divModStepsXAIG n s (by omega)).append
          (Circuit.wiring xaigSignature (Fin.addCases
            (fun j : Fin n => Fin.castAdd (n - 1) (Fin.natAdd n j))
            (fun j : Fin (n - 1) => Fin.natAdd (n + n) j)))).eval xaigInterpretation inp = st1 := by
      rw [Circuit.eval_append, Circuit.eval_wiring]
      congr 1
      funext t
      refine Fin.addCases (fun j => ?_) (fun j => ?_) t
      · simp only [Function.comp_apply, Fin.addCases_left, inp, Fin.append_left, Fin.append_right]
      · simp only [Function.comp_apply, Fin.addCases_right, inp, Fin.append_right]
    have hstepIn :
        st1 ∘ Fin.addCases
            (Fin.addCases
              (fun j : Fin n => Fin.castAdd (n + (n - 1)) (Fin.castAdd s j))
              (fun j : Fin n => Fin.natAdd (n + s) (Fin.castAdd (n - 1) j)))
            (fun j : Fin (n - 1) => Fin.natAdd (n + s) (Fin.natAdd n j)) =
          Fin.append (Fin.append xPrev y) q := by
      funext t
      refine Fin.addCases (fun u => ?_) (fun u => ?_) t
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) u
        · simp only [Function.comp_apply, Fin.addCases_left, st1, Fin.append_left, xPrev]
        · simp only [Function.comp_apply, Fin.addCases_left, Fin.addCases_right, st1,
            Fin.append_right, Fin.append_left]
      · simp only [Function.comp_apply, Fin.addCases_right, st1, Fin.append_right]
    let i := n - (s + 1)
    have hi : i < n := by omega
    have hstep := eval_divStepXAIG hi xPrev y q hq
    set stepOut := (divStepXAIG n i hi).eval xaigInterpretation (Fin.append (Fin.append xPrev y) q)
    let xNew : BitString n := fun j => stepOut (Fin.castAdd 1 j)
    let zi : Bool := stepOut (Fin.natAdd n 0)
    set out := (divModStepsXAIG n (s + 1) hs).eval xaigInterpretation inp
    have hout_x : (fun j : Fin n => out (Fin.castAdd (s + 1) j)) = xNew := by
      funext j
      dsimp only [out, divModStepsXAIG]
      rw [Circuit.eval_comp, hst1, Circuit.eval_comapOutputs]
      simp only [Function.comp_apply, Fin.addCases_left, Circuit.eval_append, Fin.append_left,
        Circuit.eval_mapInputs]
      change (divStepXAIG n i hi).eval xaigInterpretation
          (st1 ∘ Fin.addCases
            (Fin.addCases
              (fun j : Fin n => Fin.castAdd (n + (n - 1)) (Fin.castAdd s j))
              (fun j : Fin n => Fin.natAdd (n + s) (Fin.castAdd (n - 1) j)))
            (fun j : Fin (n - 1) => Fin.natAdd (n + s) (Fin.natAdd n j))) (Fin.castAdd 1 j) = _
      rw [hstepIn]
    have hout_z : (fun j : Fin (s + 1) => out (Fin.natAdd n j)) = Fin.cons zi zPrev := by
      funext j
      refine Fin.cases ?_ (fun m => ?_) j
      · dsimp only [out, divModStepsXAIG]
        rw [Circuit.eval_comp, hst1, Circuit.eval_comapOutputs]
        simp only [Function.comp_apply, Fin.addCases_right, Fin.cases_zero, Fin.cons_zero,
          Circuit.eval_append, Fin.append_left, Circuit.eval_mapInputs]
        change (divStepXAIG n i hi).eval xaigInterpretation
            (st1 ∘ Fin.addCases
              (Fin.addCases
                (fun j : Fin n => Fin.castAdd (n + (n - 1)) (Fin.castAdd s j))
                (fun j : Fin n => Fin.natAdd (n + s) (Fin.castAdd (n - 1) j)))
              (fun j : Fin (n - 1) => Fin.natAdd (n + s) (Fin.natAdd n j))) (Fin.natAdd n 0) = _
        rw [hstepIn]
      · dsimp only [out, divModStepsXAIG]
        rw [Circuit.eval_comp, hst1, Circuit.eval_comapOutputs]
        simp only [Function.comp_apply, Fin.addCases_right, Fin.cases_succ, Fin.cons_succ,
          Circuit.eval_append, Fin.append_right, Circuit.eval_wiring, st1, Fin.append_left, zPrev]
    change natOfBits x = natOfBits zPrev * (2 ^ (n - s) * natOfBits y) + natOfBits xPrev ∧
        natOfBits xPrev < 2 ^ (n - s) * natOfBits y at ih
    change zi = decide (2 ^ i * natOfBits y ≤ natOfBits xPrev) ∧
        natOfBits xNew = if zi then natOfBits xPrev - 2 ^ i * natOfBits y else natOfBits xPrev
      at hstep
    have hpow : 2 ^ (n - s) = 2 * 2 ^ i := by
      have hns : n - s = i + 1 := by omega
      rw [hns, pow_succ']
    dsimp only
    rw [hout_x, hout_z, natOfBits_cons]
    change natOfBits x = (zi.toNat + 2 * natOfBits zPrev) * (2 ^ i * natOfBits y) +
        natOfBits xNew ∧ natOfBits xNew < 2 ^ i * natOfBits y
    rcases ih with ⟨hinv, hlt⟩
    rcases hstep with ⟨hzi, hxnew⟩
    rw [hpow] at hinv hlt
    by_cases hcond : 2 ^ i * natOfBits y ≤ natOfBits xPrev
    · have hzT : zi = true := by simpa [hcond] using hzi
      simp only [hzT, ↓reduceIte] at hxnew
      rw [hzT, Bool.toNat_true, hxnew]
      constructor
      · have h1 : (1 + 2 * natOfBits zPrev) * (2 ^ i * natOfBits y) =
            natOfBits zPrev * (2 * 2 ^ i * natOfBits y) + 2 ^ i * natOfBits y := by ring
        rw [h1]
        omega
      · have h2 : 2 * 2 ^ i * natOfBits y = 2 ^ i * natOfBits y + 2 ^ i * natOfBits y := by ring
        omega
    · have hzF : zi = false := by simpa [hcond] using hzi
      simp only [hzF, Bool.false_eq_true, ↓reduceIte] at hxnew
      rw [hzF, Bool.toNat_false, zero_add, hxnew]
      constructor
      · have h1 : 2 * natOfBits zPrev * (2 ^ i * natOfBits y) =
            natOfBits zPrev * (2 * 2 ^ i * natOfBits y) := by ring
        rw [h1]
        exact hinv
      · omega

/-- Constructive XAIG circuit computing both `DIV_n` and `MOD_n` (`main.tex:856-900`):
outputs `Fin.append (divFun n xy) (modFun n xy)` on `{xy | 0 < natOfBits (sndBits xy)}`. -/
def divModCircuitXAIG (n : ℕ) : Circuit xaigSignature (n + n) (n + n) :=
  let qCirc : Circuit xaigSignature (n + n) (n - 1) :=
    (divSuffixOrXAIG (n - 1)).mapInputs (fun j => Fin.natAdd n ⟨j.val + 1, by omega⟩)
  let pre : Circuit xaigSignature (n + n) ((n + n) + (n - 1)) :=
    (Circuit.id xaigSignature (n + n)).append qCirc
  let steps : Circuit xaigSignature ((n + n) + (n - 1)) (n + n) :=
    divModStepsXAIG n n le_rfl
  let swap : Fin (n + n) → Fin (n + n) :=
    Fin.addCases (fun j : Fin n => Fin.natAdd n j) (fun j : Fin n => Fin.castAdd n j)
  (steps.comapOutputs swap).comp pre

/-- Binary-gate size of `divModCircuitXAIG n` is at most `4 * n ^ 2 + 3 * n`. -/
theorem binarySize_divModCircuitXAIG_le (n : ℕ) :
    binarySize (divModCircuitXAIG n) ≤ 4 * n ^ 2 + 3 * n := by
  simp only [divModCircuitXAIG, binarySize_comp, binarySize_comapOutputs, binarySize_append,
    binarySize_id, binarySize_mapInputs, zero_add, binarySize_divSuffixOrXAIG,
    binarySize_divModStepsXAIG, lt_irrefl, ↓reduceIte]
  split_ifs <;> omega

/-- `divModCircuitXAIG n` computes `(DIV_n, MOD_n)` on all inputs with `Y > 0`. -/
theorem divModCircuitXAIG_computesOn (n : ℕ) :
    (divModCircuitXAIG n).ComputesOn xaigInterpretation
      {xy : BitString (n + n) | 0 < natOfBits (sndBits xy)}
      (fun xy => Fin.append (divFun n xy) (modFun n xy)) := by
  intro xy hy
  let x := fstBits xy
  let y := sndBits xy
  have hxy : xy = Fin.append x y := (append_fstBits_sndBits xy).symm
  let q : BitString (n - 1) := fun t => divOverflowFlag y (t.val + 1)
  have hpre :
      ((Circuit.id xaigSignature (n + n)).append
        ((divSuffixOrXAIG (n - 1)).mapInputs
          (fun j : Fin (n - 1) => Fin.natAdd n ⟨j.val + 1, by omega⟩))).eval
        xaigInterpretation xy = Fin.append (Fin.append x y) q := by
    rw [Circuit.eval_append, Circuit.eval_wiring, Function.comp_id, Circuit.eval_mapInputs, ← hxy]
    congr 1
    funext t
    rw [eval_divSuffixOrXAIG]
    apply Bool.eq_iff_iff.mpr
    simp only [divOverflowFlag_eq_true_iff, Function.comp_apply, q, y, sndBits]
    constructor
    · rintro ⟨j, hj, hxj⟩
      exact ⟨⟨j.val + 1, by omega⟩, by simp; omega, hxj⟩
    · rintro ⟨j, hj, hxj⟩
      exact ⟨⟨j.val - 1, by omega⟩, by simp; omega, by
        have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := by ext; dsimp only; omega
        simpa [heq] using hxj⟩
  have hinv := divModStepsXAIG_invariant n x y hy q (fun _ => rfl) n le_rfl
  set stOut := (divModStepsXAIG n n le_rfl).eval xaigInterpretation (Fin.append (Fin.append x y) q)
  let xRem : BitString n := fun j => stOut (Fin.castAdd n j)
  let zAll : BitString n := fun j => stOut (Fin.natAdd n j)
  change natOfBits x = natOfBits zAll * (2 ^ (n - n) * natOfBits y) + natOfBits xRem ∧
      natOfBits xRem < 2 ^ (n - n) * natOfBits y at hinv
  simp only [Nat.sub_self, pow_zero, one_mul] at hinv
  rcases hinv with ⟨heq, hlt⟩
  have hdiv : natOfBits zAll = natOfBits x / natOfBits y := by
    have hmul : natOfBits x = natOfBits y * natOfBits zAll + natOfBits xRem := by
      rw [Nat.mul_comm]; exact heq
    rw [hmul, Nat.mul_add_div hy, Nat.div_eq_of_lt hlt, add_zero]
  have hmod : natOfBits xRem = natOfBits x % natOfBits y := by
    have hmul : natOfBits x = natOfBits y * natOfBits zAll + natOfBits xRem := by
      rw [Nat.mul_comm]; exact heq
    rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hzEq : zAll = divFun n xy := by
    apply natOfBits_injective
    rw [hdiv, hxy, natOfBits_divFun]
  have hrEq : xRem = modFun n xy := by
    apply natOfBits_injective
    rw [hmod, hxy, natOfBits_modFun]
  funext j
  dsimp only [divModCircuitXAIG]
  rw [Circuit.eval_comp, hpre, Circuit.eval_comapOutputs]
  refine Fin.addCases (fun m => ?_) (fun m => ?_) j
  · simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left]
    exact congrFun hzEq m
  · simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right]
    exact congrFun hrEq m

/-- Constructive XAIG circuit computing `DIV_n` (`main.tex:856-900`) with exact binary-gate size
`4n² - 3` (for `n ≥ 2`), skipping the unneeded ITE update on the final step `i = 0`. -/
def divCircuitXAIG : (n : ℕ) → Circuit xaigSignature (n + n) n
  | 0 => Circuit.wiring xaigSignature Fin.elim0
  | n + 1 =>
    let N := n + 1
    let qCirc : Circuit xaigSignature (N + N) n :=
      (divSuffixOrXAIG n).mapInputs (fun j => Fin.natAdd N ⟨j.val + 1, by omega⟩)
    let pre : Circuit xaigSignature (N + N) ((N + N) + n) :=
      (Circuit.id xaigSignature (N + N)).append qCirc
    let steps : Circuit xaigSignature ((N + N) + n) (N + n) :=
      divModStepsXAIG N n (Nat.le_succ n)
    let keepY : Circuit xaigSignature ((N + N) + n) N :=
      Circuit.wiring xaigSignature (fun j => Fin.castAdd n (Fin.natAdd N j))
    -- stage1 outputs: (x'_rem : N, z_top : n, y : N)
    let stage1 : Circuit xaigSignature ((N + N) + n) ((N + n) + N) := steps.append keepY
    let cmpIn : Fin (N + N) → Fin ((N + n) + N) :=
      Fin.addCases
        (fun j : Fin N => Fin.castAdd N (Fin.castAdd n j))
        (fun j : Fin N => Fin.natAdd (N + n) j)
    let cmp0 : Circuit xaigSignature ((N + n) + N) (N + 1) :=
      (compareSubCircuitXAIG N).mapInputs cmpIn
    let z0 : Circuit xaigSignature ((N + n) + N) 1 :=
      (xaigNotWire (Fin.natAdd N 0)).comp cmp0
    let zTop : Circuit xaigSignature ((N + n) + N) n :=
      Circuit.wiring xaigSignature (fun j => Fin.castAdd N (Fin.natAdd N j))
    let stage2 : Circuit xaigSignature ((N + n) + N) (1 + n) := z0.append zTop
    let reindex : Fin N → Fin (1 + n) :=
      Fin.cases (Fin.castAdd n 0) (fun j => Fin.natAdd 1 j)
    ((stage2.comapOutputs reindex).comp stage1).comp pre

/-- **Exact size bound (`main.tex:900`)**: `divCircuitXAIG n` has binary-gate size at most `4n²`
for every `n : ℕ` (in fact `4n² - 3` for `n ≥ 2`, `2` for `n = 1`, `0` for `n = 0`). -/
theorem binarySize_divCircuitXAIG_le : ∀ n : ℕ, binarySize (divCircuitXAIG n) ≤ 4 * n ^ 2
  | 0 => by simp [divCircuitXAIG]
  | n + 1 => by
    have hlt : n < n + 1 := Nat.lt_succ_self n
    have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
    simp only [divCircuitXAIG, binarySize_comp, binarySize_comapOutputs, binarySize_append,
      binarySize_mapInputs, binarySize_wiring, binarySize_xaigNotWire,
      binarySize_divSuffixOrXAIG, binarySize_divModStepsXAIG, binarySize_compareSubCircuitXAIG,
      hlt, hne, ↓reduceIte, zero_add, add_zero]
    have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    omega

/-- `divCircuitXAIG n` computes `DIV_n` on all inputs `(x, y)` with `int(y) > 0`
(`main.tex:856-900`). -/
theorem divCircuitXAIG_computesOn :
    ∀ n : ℕ, (divCircuitXAIG n).ComputesOn xaigInterpretation
      {xy : BitString (n + n) | 0 < natOfBits (sndBits xy)} (divFun n)
  | 0 => fun _ _ => funext fun j => Fin.elim0 j
  | n + 1 => fun xy hy => by
    let N := n + 1
    let x := fstBits xy
    let y := sndBits xy
    have hxy : xy = Fin.append x y := (append_fstBits_sndBits xy).symm
    let q : BitString n := fun t => divOverflowFlag y (t.val + 1)
    have hpre :
        ((Circuit.id xaigSignature (N + N)).append
          ((divSuffixOrXAIG n).mapInputs
            (fun j : Fin n => Fin.natAdd N ⟨j.val + 1, by omega⟩))).eval
          xaigInterpretation xy = Fin.append (Fin.append x y) q := by
      rw [Circuit.eval_append, Circuit.eval_wiring, Function.comp_id, Circuit.eval_mapInputs, ← hxy]
      congr 1
      funext t
      rw [eval_divSuffixOrXAIG]
      apply Bool.eq_iff_iff.mpr
      simp only [divOverflowFlag_eq_true_iff, Function.comp_apply, q, y, sndBits]
      constructor
      · rintro ⟨j, hj, hxj⟩
        exact ⟨⟨j.val + 1, by omega⟩, by simp; omega, hxj⟩
      · rintro ⟨j, hj, hxj⟩
        exact ⟨⟨j.val - 1, by omega⟩, by simp; omega, by
          have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin N) = j := by ext; dsimp only; omega
          simpa [heq] using hxj⟩
    have hinv := divModStepsXAIG_invariant N x y hy q (fun _ => rfl) n (Nat.le_succ n)
    set prevOut := (divModStepsXAIG N n (Nat.le_succ n)).eval xaigInterpretation
      (Fin.append (Fin.append x y) q)
    let xRem : BitString N := fun j => prevOut (Fin.castAdd n j)
    let zTop : BitString n := fun j => prevOut (Fin.natAdd N j)
    change natOfBits x = natOfBits zTop * (2 ^ (N - n) * natOfBits y) + natOfBits xRem ∧
        natOfBits xRem < 2 ^ (N - n) * natOfBits y at hinv
    have hsub : N - n = 1 := by omega
    rw [hsub, pow_one] at hinv
    rcases hinv with ⟨heq, hlt⟩
    let st1 : BitString ((N + n) + N) := Fin.append prevOut y
    have hst1 :
        ((divModStepsXAIG N n (Nat.le_succ n)).append
          (Circuit.wiring xaigSignature (fun j : Fin N => Fin.castAdd n (Fin.natAdd N j)))).eval
          xaigInterpretation (Fin.append (Fin.append x y) q) = st1 := by
      rw [Circuit.eval_append, Circuit.eval_wiring]
      congr 1
      funext j
      let j' : Fin (n + 1) := j
      change Fin.append (Fin.append x y) q (Fin.castAdd n (Fin.natAdd (n + 1) j')) = y j'
      rw [Fin.append_left, Fin.append_right]
    have hcmpIn :
        st1 ∘ Fin.addCases
            (fun j : Fin N => Fin.castAdd N (Fin.castAdd n j))
            (fun j : Fin N => Fin.natAdd (N + n) j) = Fin.append xRem y := by
      funext t
      refine Fin.addCases (fun j => ?_) (fun j => ?_) t
      · simp only [Function.comp_apply, Fin.addCases_left, st1, N, Fin.append_left, xRem]
      · simp only [Function.comp_apply, Fin.addCases_right, st1, N, Fin.append_right]
    let z0Bit : Bool := decide (natOfBits y ≤ natOfBits xRem)
    have hz0 :
        ((xaigNotWire (Fin.natAdd N 0)).comp
          ((compareSubCircuitXAIG N).mapInputs
            (Fin.addCases
              (fun j : Fin N => Fin.castAdd N (Fin.castAdd n j))
              (fun j : Fin N => Fin.natAdd (N + n) j)))).eval xaigInterpretation st1 0 = z0Bit := by
      rw [Circuit.eval_comp, eval_xaigNotWire, Circuit.eval_mapInputs, hcmpIn]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true', z0Bit, decide_eq_true_eq]
      exact compareSubCircuitXAIG_borrow_eq_false_iff xRem y
    have hEval : (divCircuitXAIG N).eval xaigInterpretation xy = Fin.cons z0Bit zTop := by
      funext j
      dsimp only [divCircuitXAIG]
      rw [Circuit.eval_comp, Circuit.eval_comp, hpre, hst1, Circuit.eval_comapOutputs]
      refine Fin.cases ?_ (fun m => ?_) j
      · simp only [Function.comp_apply, Fin.cases_zero, Fin.cons_zero, Circuit.eval_append,
          Fin.append_left]
        exact hz0
      · simp only [Function.comp_apply, Fin.cases_succ, Fin.cons_succ, Circuit.eval_append,
          Fin.append_right, Circuit.eval_wiring, st1, N, Fin.append_left, zTop]
    rw [hEval]
    apply natOfBits_injective
    rw [natOfBits_cons, hxy, natOfBits_divFun]
    by_cases hle : natOfBits y ≤ natOfBits xRem
    · have hzT : z0Bit = true := by simp [z0Bit, hle]
      rw [hzT, Bool.toNat_true]
      have hrem : natOfBits xRem - natOfBits y < natOfBits y := by omega
      have hmul : natOfBits x = natOfBits y * (1 + 2 * natOfBits zTop) +
          (natOfBits xRem - natOfBits y) := by
        have h1 : natOfBits y * (1 + 2 * natOfBits zTop) =
            natOfBits zTop * (2 * natOfBits y) + natOfBits y := by ring
        rw [h1]; omega
      rw [hmul, Nat.mul_add_div hy, Nat.div_eq_of_lt hrem, add_zero]
    · have hzF : z0Bit = false := by simp [z0Bit, hle]
      rw [hzF, Bool.toNat_false, zero_add]
      have hrem : natOfBits xRem < natOfBits y := by omega
      have hmul : natOfBits x = natOfBits y * (2 * natOfBits zTop) + natOfBits xRem := by
        have h1 : natOfBits y * (2 * natOfBits zTop) =
            natOfBits zTop * (2 * natOfBits y) := by ring
        rw [h1]; exact heq
      rw [hmul, Nat.mul_add_div hy, Nat.div_eq_of_lt hrem, add_zero]

/-- **XAIG `DIV_n` complexity upper bound (`main.tex:900`)**: for every `n : ℕ`,
`size_XAIG(DIV_n) ≤ 4n²` on inputs with nonzero divisor `Y > 0`. -/
theorem xaigComplexityOn_divFun_le (n : ℕ) :
    xaigComplexityOn {xy : BitString (n + n) | 0 < natOfBits (sndBits xy)} (divFun n) ≤
      4 * n ^ 2 :=
  (binaryComplexityOn_le_of_computesOn (divCircuitXAIG n) (divCircuitXAIG_computesOn n)).trans
    (binarySize_divCircuitXAIG_le n)

/-! ### Non-Degenerate Intended-Domain Joint Non-Vacuity Witnesses -/

/-- Non-degenerate division/remainder witness (`n = 4`, `X = 13`, `Y = 3`, `DIV = 4`, `MOD = 1`):
verifies joint non-vacuity of `divCircuitXAIG_computesOn` and `divModCircuitXAIG_computesOn`. -/
theorem divMod_witness_13_3 :
    let x : BitString 4 := binOfNat 4 13
    let y : BitString 4 := binOfNat 4 3
    let xy : BitString (4 + 4) := Fin.append x y
    0 < natOfBits (sndBits xy) ∧
      natOfBits ((divCircuitXAIG 4).eval xaigInterpretation xy) = 4 ∧
      natOfBits (sndBits ((divModCircuitXAIG 4).eval xaigInterpretation xy)) = 1 := by
  have hy : 0 < natOfBits (sndBits (Fin.append (binOfNat 4 13) (binOfNat 4 3))) := by
    rw [sndBits_append, natOfBits_binOfNat (by decide)]
    decide
  refine ⟨hy, ?_, ?_⟩
  · rw [divCircuitXAIG_computesOn 4 hy, natOfBits_divFun,
      natOfBits_binOfNat (by decide), natOfBits_binOfNat (by decide)]
  · rw [divModCircuitXAIG_computesOn 4 hy, sndBits_append, natOfBits_modFun,
      natOfBits_binOfNat (by decide), natOfBits_binOfNat (by decide)]

/-- Non-degenerate factorization SAT/UNSAT witness (`main.tex:555-571`):
`factorizationCircuitXAIG 15` is satisfiable (with nontrivial factors `3 * 5 = 15`), while
`factorizationCircuitXAIG 7` is unsatisfiable (`7` is prime). -/
theorem factorization_witness_15_and_7 :
    IsCircuitSat (factorizationCircuitXAIG 15) xaigInterpretation ∧
      ¬ IsCircuitSat (factorizationCircuitXAIG 7) xaigInterpretation := by
  constructor
  · rw [isCircuitSat_factorizationCircuitXAIG_iff_exists_mul 15]
    exact ⟨3, 5, by decide, by decide, rfl⟩
  · rw [isCircuitSat_factorizationCircuitXAIG_iff_not_prime (by decide : 2 ≤ 7)]
    exact not_not.mpr (by decide)

/-- Non-degenerate NPNO equivalence witness (`main.tex:687-696`): `x₀ ∧ x₁` and `x₁ ∨ ¬x₀` are
distinct 2-variable Boolean functions that are NPNO-equivalent and have equal XAIG complexity. -/
theorem npnoEquiv_witness_and_or :
    let f : BitString 2 → BitString 1 := fun x _ => x 0 && x 1
    let g : BitString 2 → BitString 1 := fun x _ => x 1 || !x 0
    f ≠ g ∧ NPNOEquiv f g ∧ xaigComplexity f = xaigComplexity g := by
  let f : BitString 2 → BitString 1 := fun x _ => x 0 && x 1
  let g : BitString 2 → BitString 1 := fun x _ => x 1 || !x 0
  have hne : f ≠ g := by
    intro h
    have := congrFun (congrFun h ![false, false]) 0
    simp [f, g] at this
  have hnpno : NPNOEquiv f g := by
    rw [npnoEquiv_iff]
    refine ⟨Equiv.refl _, ![false, true], Equiv.refl _, ![true], ?_⟩
    intro x j
    fin_cases j
    change (x 1 || !x 0) = (((x 0 ^^ false) && (x 1 ^^ true)) ^^ true)
    cases x 0 <;> cases x 1 <;> rfl
  exact ⟨hne, hnpno, xaigComplexity_eq_of_npnoEquiv hnpno⟩

/-- Non-degenerate hybrid partial-function synthesis witness (`main.tex:609-620`): synthesizing
`MAJ₆` via `SUM₆` with a genuine don't-care at the unreachable `(1, 1, 1)` entry. -/
theorem hybrid_partial_synthesis_witness_maj6 :
    let p : PartialBooleanFunction (sumWidth 6) 1 := fun b _ =>
      if b = fun _ => true then none else some (b ⟨2, by decide⟩)
    let c₂ : Circuit xaigSignature (sumWidth 6) 1 :=
      Circuit.wiring xaigSignature (fun _ => ⟨2, by decide⟩)
    p (fun _ => true) 0 = none ∧
      ((c₂.comp (sumCircuitXAIG 6)).Computes xaigInterpretation (single (majFun 6))) := by
  let p : PartialBooleanFunction (sumWidth 6) 1 := fun b _ =>
    if b = fun _ => true then none else some (b ⟨2, by decide⟩)
  let c₂ : Circuit xaigSignature (sumWidth 6) 1 :=
    Circuit.wiring xaigSignature (fun _ => ⟨2, by decide⟩)
  refine ⟨by simp, ?_⟩
  have hcomp := hybrid_partial_synthesis_sound (c₁ := sumCircuitXAIG 6) (c₂ := c₂)
    (f := sumFun 6) (g := fun b _ => b ⟨2, by decide⟩) (p := p)
    (sumCircuitXAIG_computes 6)
    (fun x j => by
      fin_cases j
      have hne : sumFun 6 x ≠ fun _ => true := by
        intro h
        apply sumFun_six_ne_all_ones x
        funext i
        exact congrFun h (Fin.cast (by decide : 3 = sumWidth 6) i)
      simp [p, hne])
    (by
      rw [circuitComputesPartial_iff]
      intro b j v hv
      fin_cases j
      simp only [p] at hv
      by_cases hb : b = fun _ => true
      · simp [hb] at hv
      · simp only [hb, ↓reduceIte, Option.some.injEq] at hv
        rw [← hv]
        simp only [c₂, Circuit.eval_wiring, Function.comp_apply])
  intro x
  funext j
  fin_cases j
  change (c₂.comp (sumCircuitXAIG 6)).eval xaigInterpretation x 0 = majFun 6 x
  have hx := congrFun (hcomp x) 0
  simpa only [Function.comp_apply, maj6_strict_eq_msb] using hx

end Papers.arxiv_2412_14933
