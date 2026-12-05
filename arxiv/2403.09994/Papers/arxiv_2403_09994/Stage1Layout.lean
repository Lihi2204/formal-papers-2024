module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Yirka, "Even quantum advice is
   unlikely to solve PP", arXiv:2403.09994 (v2), https://arxiv.org/abs/2403.09994, DOI:
   https://doi.org/10.4086/toc.2025.v021a007. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09994.EvalPerm

import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stage-1 Wire Layout, Reversible Control Primitives, and Structural Gate API

Defines the disjoint register layout `Stage1Layout` and classical reversible control layers
(`xorInCodes`, `passOrCodes`, `andChainCodes`, `roundMap`, `stage1StopCodes`) used by the
Fredkin-guarded random-stopping Stage-1 advice-testing circuit, together with their semantic
projection, evaluation-splitting, well-formedness, and wire-disjointness API lemmas, proved
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2403_09994

open Cslib Cslib.Complexity Cslib.Quantum Cslib.Quantum.GateCode Finset
open PaperLib PaperLib.Computability PaperLib.Computability.Complexity
  PaperLib.Computability.Quantum
open _root_.Turing.MultiTapeTM
  (ComputableInPolyTime encBits encBool encList encNat encPair encUnary ofBits ofBits_lowBits)

/-! ### 1. Shifted XOR-input, OR-pass, AND-chain, and round relabeling primitives -/

/-- Shifted XOR-input layer flipping wire `inBase + i` whenever `xIn.getD i false = true`. -/
@[expose] def xorInCodes (inBase : ℕ) (xIn : List Bool) : List GateCode :=
  (List.range xIn.length).flatMap fun i ↦
    if xIn.getD i false then [(false, inBase + i, [])] else []

theorem mem_xorInCodes {inBase : ℕ} {xIn : List Bool} {g : GateCode}
    (hg : g ∈ xorInCodes inBase xIn) :
    ∃ i < xIn.length, g = (false, inBase + i, []) := by
  simp only [xorInCodes, List.mem_flatMap, List.mem_range] at hg
  obtain ⟨i, hi, hgi⟩ := hg
  split_ifs at hgi
  · rw [List.mem_singleton] at hgi; exact ⟨i, hi, hgi⟩
  · cases hgi

theorem isClassical_xorInCodes {W inBase : ℕ} {xIn : List Bool} (h : inBase + xIn.length ≤ W) :
    IsClassical W (xorInCodes inBase xIn) := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := mem_xorInCodes hg
  exact ⟨rfl, by simp, by simp, by simp; omega⟩

theorem xorInCodes_add_eq_map_shift (hBase inBase : ℕ) (xIn : List Bool) :
    xorInCodes (hBase + inBase) xIn = (xorInCodes inBase xIn).map (GateCode.shift hBase) := by
  simp only [xorInCodes, List.map_flatMap]
  refine List.flatMap_congr fun i _ ↦ ?_
  split_ifs <;> simp [GateCode.shift]; omega

theorem readBit_classicalRun_xorInCodes {W inBase : ℕ} {xIn : List Bool}
    (h : inBase + xIn.length ≤ W) (z : Fin W → Bool) (c : ℕ) :
    readBit (classicalRun (xorInCodes inBase xIn) z) c =
      (readBit z c ^^
        (if inBase ≤ c ∧ c < inBase + xIn.length then xIn.getD (c - inBase) false else false)) := by
  have hgen : ∀ m ≤ xIn.length,
      readBit (classicalRun ((List.range m).flatMap fun i ↦
        if xIn.getD i false then [(false, inBase + i, [])] else []) z) c =
      (readBit z c ^^
        (if inBase ≤ c ∧ c < inBase + m then xIn.getD (c - inBase) false else false)) := by
    intro m hm; induction m with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, classicalRun_nil, Nat.add_zero,
        show ¬ (inBase ≤ c ∧ c < inBase) by omega, ↓reduceIte, Bool.xor_false]
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, classicalRun_append]
      set Y := classicalRun ((List.range m).flatMap fun i ↦
        if xIn.getD i false then [(false, inBase + i, [])] else []) z
      have hY := ih (by omega)
      by_cases hbit : xIn.getD m false = true
      · rw [ite_eq_left hbit, classicalRun_cons, classicalRun_nil, readBit_classicalStep, hY]
        simp only [target_mk, controls_mk, List.all_nil, Bool.and_true,
          show inBase + m < W by omega, and_true]
        by_cases hcm : c = inBase + m
        · subst hcm
          rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, hbit]
          simp
        · simp only [hcm, decide_false, Bool.xor_false]
          have hiff : (inBase ≤ c ∧ c < inBase + m) ↔ (inBase ≤ c ∧ c < inBase + (m + 1)) := by
            omega
          rw [if_congr hiff rfl rfl]
      · rw [ite_eq_right hbit, classicalRun_nil, hY]
        by_cases hcm : c = inBase + m
        · subst hcm
          rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
            Bool.eq_false_iff.mpr hbit]
        · have hiff : (inBase ≤ c ∧ c < inBase + m) ↔ (inBase ≤ c ∧ c < inBase + (m + 1)) := by
            omega
          rw [if_congr hiff rfl rfl]
  exact hgen xIn.length le_rfl

/-- Six-gate classical reversible OR XORing `inactW || okW` into `passW` while preserving `inactW`
and `okW`. -/
def passOrCodes (inactW okW passW : ℕ) : List GateCode :=
  [(false, inactW, []), (false, okW, []), (false, passW, [inactW, okW]),
    (false, passW, []), (false, inactW, []), (false, okW, [])]

theorem isClassical_passOrCodes {W inactW okW passW : ℕ}
    (hi : inactW < W) (ho : okW < W) (hp : passW < W)
    (hio : inactW ≠ okW) (hip : inactW ≠ passW) (hop : okW ≠ passW) :
    IsClassical W (passOrCodes inactW okW passW) := by
  simp only [passOrCodes, IsClassical, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, true_and]
  exact ⟨⟨by simp, by simp, by simp; omega⟩,
    ⟨by simp, by simp, by simp; omega⟩,
    ⟨by simp, by simp; omega, by simp; omega⟩,
    ⟨by simp, by simp, by simp; omega⟩,
    ⟨by simp, by simp, by simp; omega⟩,
    ⟨by simp, by simp, by simp; omega⟩⟩

theorem computableInPolyTime_passOrCodes {γ : Type} {enc : γ ↪ List Bool}
    {inactW okW passW : γ → ℕ}
    (hi : ComputableInPolyTime inactW enc encUnary)
    (ho : ComputableInPolyTime okW enc encUnary)
    (hp : ComputableInPolyTime passW enc encUnary) :
    ComputableInPolyTime (fun c ↦ passOrCodes (inactW c) (okW c) (passW c))
      enc (encList encGateCode) := by
  unfold passOrCodes; fun_prop

theorem readBit_classicalRun_passOrCodes {W inactW okW passW : ℕ}
    (hi : inactW < W) (ho : okW < W) (hp : passW < W)
    (hio : inactW ≠ okW) (hip : inactW ≠ passW) (hop : okW ≠ passW)
    (X : Fin W → Bool) (p : ℕ) :
    readBit (classicalRun (passOrCodes inactW okW passW) X) p =
      if p = passW then readBit X passW ^^ (readBit X inactW || readBit X okW)
      else readBit X p := by
  rw [passOrCodes, classicalRun_cons, classicalRun_cons, classicalRun_cons, classicalRun_cons,
    classicalRun_cons, classicalRun_cons, classicalRun_nil]
  simp only [readBit_classicalStep, target_mk, controls_mk, List.all_cons, List.all_nil,
    Bool.and_true, hi, ho, hp, and_true, hio, hio.symm, decide_false, Bool.xor_false, decide_true]
  by_cases hpp : p = passW
  · subst hpp
    simp only [↓reduceIte, hip.symm, hop.symm, decide_false, Bool.xor_false, decide_true,
      Bool.true_and]
    cases readBit X inactW <;> cases readBit X okW <;> cases readBit X p <;> rfl
  · by_cases hpi : p = inactW
    · subst hpi
      simp only [hpp, ↓reduceIte, hio, decide_false, Bool.false_and, Bool.xor_false, decide_true]
      cases readBit X p <;> rfl
    · by_cases hpo : p = okW
      · subst hpo
        simp only [hpp, hpi, ↓reduceIte, decide_false, Bool.false_and, Bool.xor_false, decide_true]
        cases readBit X p <;> rfl
      · simp [hpp, hpi, hpo]

/-- Classical AND-chain XORing `∀ t < T, passBase + t` into `advW` using clean scratch
`andBase .. andBase + T - 1`. -/
@[expose] def andChainCodes (passBase andBase advW : ℕ) : ℕ → List GateCode
  | 0 => [(false, advW, [])]
  | k + 1 =>
    [(false, andBase, [passBase])] ++
    ((List.range k).map fun t ↦ (false, andBase + t + 1, [andBase + t, passBase + t + 1])) ++
    [(false, advW, [andBase + k])]

theorem andChainCodes_zero (passBase andBase advW : ℕ) :
    andChainCodes passBase andBase advW 0 = [(false, advW, [])] := rfl

theorem andChainCodes_succ (passBase andBase advW k : ℕ) :
    andChainCodes passBase andBase advW (k + 1) =
      [(false, andBase, [passBase])] ++
      ((List.range k).map fun t ↦ (false, andBase + t + 1, [andBase + t, passBase + t + 1])) ++
      [(false, advW, [andBase + k])] := rfl

theorem isClassical_andChainCodes {W passBase andBase advW T : ℕ}
    (hpa : passBase + T ≤ andBase) (haa : andBase + T ≤ advW) (hadv : advW < W) :
    IsClassical W (andChainCodes passBase andBase advW T) := by
  cases T with
  | zero =>
    simp only [andChainCodes, IsClassical, List.mem_singleton, forall_eq, true_and]
    exact ⟨by simp, by simp, by simp; omega⟩
  | succ k =>
    rw [andChainCodes, IsClassical.append, IsClassical.append]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
      exact ⟨by simp, by simp; omega, by simp; omega⟩
    · intro g hg
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp ht
      exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩
    · simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
      exact ⟨by simp, by simp; omega, by simp; omega⟩

theorem computableInPolyTime_andChainCodes {γ : Type} {enc : γ ↪ List Bool}
    {passBase andBase advW T : γ → ℕ}
    (hp : ComputableInPolyTime passBase enc encUnary)
    (ha : ComputableInPolyTime andBase enc encUnary)
    (hadv : ComputableInPolyTime advW enc encUnary)
    (hT : ComputableInPolyTime T enc encUnary) :
    ComputableInPolyTime (fun c ↦ andChainCodes (passBase c) (andBase c) (advW c) (T c))
      enc (encList encGateCode) := by
  have hzero : ComputableInPolyTime (fun c ↦ [((false, advW c, []) : GateCode)])
      enc (encList encGateCode) := by fun_prop
  have hfirst : ComputableInPolyTime (fun c ↦ [((false, andBase c, [passBase c]) : GateCode)])
      enc (encList encGateCode) := by fun_prop
  have hchain : ComputableInPolyTime
      (fun c ↦ (List.range (T c - 1)).map fun t ↦
        ((false, andBase c + t + 1, [andBase c + t, passBase c + t + 1]) : GateCode))
      enc (encList encGateCode) := by fun_prop
  have hlast : ComputableInPolyTime
      (fun c ↦ [((false, advW c, [andBase c + (T c - 1)]) : GateCode)])
      enc (encList encGateCode) := by fun_prop
  have hsucc : ComputableInPolyTime
      (fun c ↦ [((false, andBase c, [passBase c]) : GateCode)] ++
        ((List.range (T c - 1)).map fun t ↦
          ((false, andBase c + t + 1, [andBase c + t, passBase c + t + 1]) : GateCode)) ++
        [((false, advW c, [andBase c + (T c - 1)]) : GateCode)])
      enc (encList encGateCode) :=
    (ComputableInPolyTime.listAppend encGateCode).comp
      (((ComputableInPolyTime.listAppend encGateCode).comp (hfirst.prod hchain)).prod hlast)
  have hcond : ComputableInPolyTime (fun c ↦ decide (T c = 0)) enc encBool := by fun_prop
  convert hcond.ite' hzero hsucc using 1
  funext c
  cases h : T c <;> simp [andChainCodes]

theorem readBit_classicalRun_andChainCodes_advW {W passBase andBase advW T : ℕ}
    (hpa : passBase + T ≤ andBase) (haa : andBase + T ≤ advW) (hadv : advW < W)
    {Y : Fin W → Bool} (hscr : ∀ w, andBase ≤ w → w ≤ advW → readBit Y w = false) :
    readBit (classicalRun (andChainCodes passBase andBase advW T) Y) advW =
      decide (∀ t < T, readBit Y (passBase + t) = true) := by
  cases T with
  | zero =>
    rw [andChainCodes, classicalRun_cons, classicalRun_nil, readBit_classicalStep]
    simp [hadv, hscr advW (by omega) le_rfl]
  | succ k =>
    let Y₁ := classicalStep (false, andBase, [passBase]) Y
    have hchain : ∀ s ≤ k,
        let Z := classicalRun ((List.range s).map fun t ↦
          ((false, andBase + t + 1, [andBase + t, passBase + t + 1]) : GateCode)) Y₁
        readBit Z (andBase + s) = decide (∀ t < s + 1, readBit Y (passBase + t) = true) ∧
        (∀ t < k + 1, readBit Z (passBase + t) = readBit Y (passBase + t)) ∧
        (∀ w, andBase + s < w → w ≤ advW → readBit Z w = false) := by
      intro s hs; induction s with
      | zero =>
        refine ⟨?_, fun t ht ↦ ?_, fun w hw1 hw2 ↦ ?_⟩
        · dsimp only [Y₁]
          rw [List.range_zero, List.map_nil, classicalRun_nil, Nat.add_zero, readBit_classicalStep]
          simp only [target_mk, show andBase < W by omega, and_self, decide_true, Bool.true_and,
            controls_mk, List.all_cons, List.all_nil, Bool.and_true,
            hscr andBase le_rfl (by omega), Bool.false_xor]
          rw [Bool.eq_iff_iff, decide_eq_true_iff]
          constructor
          · intro h t ht
            obtain rfl : t = 0 := by omega
            simpa using h
          · intro h; simpa using h 0 (by omega)
        · dsimp only [Y₁]
          rw [List.range_zero, List.map_nil, classicalRun_nil, readBit_classicalStep]
          simp [show passBase + t ≠ andBase by omega]
        · dsimp only [Y₁]
          rw [List.range_zero, List.map_nil, classicalRun_nil, readBit_classicalStep]
          simp [show w ≠ andBase by omega, hscr w (by omega) hw2]
      | succ s ih =>
        obtain ⟨ih_and, ih_pass, ih_scr⟩ := ih (by omega)
        dsimp only
        rw [List.range_succ, List.map_append, List.map_singleton, classicalRun_append,
          classicalRun_cons, classicalRun_nil]
        set Z := classicalRun ((List.range s).map fun t ↦
          ((false, andBase + t + 1, [andBase + t, passBase + t + 1]) : GateCode)) Y₁
        refine ⟨?_, fun t ht ↦ ?_, fun w hw1 hw2 ↦ ?_⟩
        · rw [readBit_classicalStep]
          simp only [target_mk, show andBase + s + 1 = andBase + (s + 1) by omega,
            show passBase + s + 1 = passBase + (s + 1) by omega,
            show andBase + (s + 1) < W by omega, and_self, decide_true, Bool.true_and,
            controls_mk, List.all_cons, List.all_nil, Bool.and_true,
            ih_scr (andBase + (s + 1)) (by omega) (by omega), Bool.false_xor, ih_and,
            ih_pass (s + 1) (by omega)]
          rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
          constructor
          · rintro ⟨h1, h2⟩ t ht
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | rfl
            · exact h1 t hlt
            · exact h2
          · intro h
            exact ⟨fun t ht ↦ h t (by omega), h (s + 1) (by omega)⟩
        · rw [readBit_classicalStep]
          simp [show passBase + t ≠ andBase + s + 1 by omega, ih_pass t ht]
        · rw [readBit_classicalStep]
          simp [show w ≠ andBase + s + 1 by omega, ih_scr w (by omega) hw2]
    obtain ⟨hfinal_and, -, hfinal_scr⟩ := hchain k le_rfl
    rw [andChainCodes, classicalRun_append, classicalRun_append, classicalRun_cons,
      classicalRun_nil]
    have hY₁_eq : classicalRun [(false, andBase, [passBase])] Y = Y₁ := by
      rw [classicalRun_cons, classicalRun_nil]
    change readBit (classicalStep (false, advW, [andBase + k])
      (classicalRun ((List.range k).map fun t ↦
        ((false, andBase + t + 1, [andBase + t, passBase + t + 1]) : GateCode))
        (classicalRun [(false, andBase, [passBase])] Y))) advW = _
    rw [hY₁_eq, readBit_classicalStep]
    simp only [target_mk, hadv, and_self, decide_true, Bool.true_and, controls_mk,
      List.all_cons, List.all_nil, Bool.and_true, hfinal_scr advW (by omega) le_rfl,
      Bool.false_xor, hfinal_and]

/-- Wire relabeling placing a `(W_H + W_aux)`-qubit test circuit onto `H` (`hBase`) and `aux_t`
(`auxBase + t * W_aux`). -/
@[expose] def roundMap (hBase auxBase W_H W_aux t w : ℕ) : ℕ :=
  if w < W_H then hBase + w else auxBase + t * W_aux + (w - W_H)

theorem roundMap_of_lt {hBase auxBase W_H W_aux t w : ℕ} (hw : w < W_H) :
    roundMap hBase auxBase W_H W_aux t w = hBase + w := by
  simp [roundMap, hw]

theorem roundMap_of_ge {hBase auxBase W_H W_aux t w : ℕ} (hw : W_H ≤ w) :
    roundMap hBase auxBase W_H W_aux t w = auxBase + t * W_aux + (w - W_H) := by
  simp [roundMap, Nat.not_lt.mpr hw]

theorem computableInPolyTime_roundMap {γ : Type} {enc : γ ↪ List Bool}
    {hBase auxBase W_H W_aux t w : γ → ℕ}
    (hh : ComputableInPolyTime hBase enc encUnary)
    (ha : ComputableInPolyTime auxBase enc encUnary)
    (hWH : ComputableInPolyTime W_H enc encUnary)
    (hWa : ComputableInPolyTime W_aux enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun c ↦ roundMap (hBase c) (auxBase c) (W_H c) (W_aux c) (t c) (w c))
      enc encUnary := by
  have hadd {f g : γ → ℕ} (hf : ComputableInPolyTime f enc encUnary)
      (hg : ComputableInPolyTime g enc encUnary) :=
    ComputableInPolyTime.unary_add.comp (hf.prod hg)
  have hmul {f g : γ → ℕ} (hf : ComputableInPolyTime f enc encUnary)
      (hg : ComputableInPolyTime g enc encUnary) :=
    ComputableInPolyTime.unary_mul.comp (hf.prod hg)
  have hsub {f g : γ → ℕ} (hf : ComputableInPolyTime f enc encUnary)
      (hg : ComputableInPolyTime g enc encUnary) :=
    ComputableInPolyTime.unary_sub.comp (hf.prod hg)
  have hlt := ComputableInPolyTime.unary_lt.comp (hw.prod hWH)
  convert hlt.ite' (hadd hh hw) (hadd (hadd ha (hmul ht hWa)) (hsub hw hWH)) using 1
  funext c; simp [roundMap]

/-- **Fredkin random-stopping Stage-1 circuit**: puts `t*` into uniform superposition over
`Fin (2 ^ L_T)`, computes `inact_t := decide (t* ≤ t)` via `inactRevGs`, runs `2 ^ L_T`
Fredkin-guarded rounds of `testLocalGs`, and ANDs all `pass_t` flags into `advW`. -/
@[expose] def stage1StopCodes (hBase dummyBase W_H tBase L_T inactBase auxBase W_aux okOff
    passBase andBase advW : ℕ) (inactRevGs testLocalGs : List GateCode) : List GateCode :=
  hadamardCodes tBase L_T ++
  inactRevGs ++
  ((List.range (2 ^ L_T)).flatMap fun t ↦
    fredkinBlockCodes (inactBase + t) hBase dummyBase W_H ++
    testLocalGs.map (relabelGate (roundMap hBase auxBase W_H W_aux t)) ++
    fredkinBlockCodes (inactBase + t) hBase dummyBase W_H ++
    passOrCodes (inactBase + t) (auxBase + t * W_aux + okOff) (passBase + t)) ++
  andChainCodes passBase andBase advW (2 ^ L_T)

/-! ### 2. `Stage1Layout` structure and semantic API -/

/-- Ordered disjoint wire layout for Fredkin random-stopping Stage-1 advice testing. -/
structure Stage1Layout where
  /-- Total number of qubits in the Stage-1 register layout. -/
  W_tot : ℕ
  /-- Base wire index of the tested quantum advice register `H`. -/
  hBase : ℕ
  /-- Base wire index of the zero-initialized dummy register `H_dummy`. -/
  dummyBase : ℕ
  /-- Qubit width of the advice register `H` (and of `H_dummy`). -/
  W_H : ℕ
  /-- Base wire index of the `L_T`-qubit stopping-time register `t`. -/
  tBase : ℕ
  /-- Bit-length `L_T` of the uniform stopping time `t* ∈ {0, ..., 2 ^ L_T - 1}`. -/
  L_T : ℕ
  /-- Base wire index of the `2 ^ L_T` unary inactivity indicator wires `inact_r`. -/
  inactBase : ℕ
  /-- Base wire index of the `2 ^ L_T` disjoint per-round auxiliary blocks `aux_r`. -/
  auxBase : ℕ
  /-- Qubit width of each single-round auxiliary register `aux_r`. -/
  W_aux : ℕ
  /-- Offset of the per-round acceptance flag wire inside `aux_r`. -/
  okOff : ℕ
  /-- Base wire index of the `2 ^ L_T` per-round pass wires `pass_r`. -/
  passBase : ℕ
  /-- Base wire index of the `2 ^ L_T` prefix-AND accumulator wires `and_r`. -/
  andBase : ℕ
  /-- Output wire index receiving the final conjunction of all `2 ^ L_T` pass flags. -/
  advW : ℕ
  h1 : hBase + W_H ≤ dummyBase
  h2 : dummyBase + W_H ≤ tBase
  h3 : tBase + L_T ≤ inactBase
  h4 : inactBase + 2 ^ L_T ≤ auxBase
  h5 : auxBase + 2 ^ L_T * W_aux ≤ passBase
  h6 : passBase + 2 ^ L_T ≤ andBase
  h7 : andBase + 2 ^ L_T ≤ advW
  h8 : advW < W_tot
  hok : okOff < W_aux

namespace Stage1Layout

variable (L : Stage1Layout)

/-- Total number of Stage-1 test rounds `T = 2 ^ L_T`. -/
@[expose] def T : ℕ := 2 ^ L.L_T

theorem T_pos : 0 < L.T := Nat.two_pow_pos L.L_T
theorem h4_T : L.inactBase + L.T ≤ L.auxBase := L.h4
theorem h5_T : L.auxBase + L.T * L.W_aux ≤ L.passBase := L.h5
theorem h6_T : L.passBase + L.T ≤ L.andBase := L.h6
theorem h7_T : L.andBase + L.T ≤ L.advW := L.h7

theorem hBase_le_auxBase : L.hBase + L.W_H ≤ L.auxBase :=
  L.h1.trans ((Nat.le_add_right _ _).trans (L.h2.trans ((Nat.le_add_right _ _).trans
    (L.h3.trans ((Nat.le_add_right _ _).trans L.h4)))))

theorem dummyBase_le_auxBase : L.dummyBase + L.W_H ≤ L.auxBase :=
  L.h2.trans ((Nat.le_add_right _ _).trans (L.h3.trans ((Nat.le_add_right _ _).trans L.h4)))

theorem auxBase_le_W_tot : L.auxBase + L.T * L.W_aux ≤ L.W_tot :=
  L.h5.trans ((Nat.le_add_right _ _).trans (L.h6.trans ((Nat.le_add_right _ _).trans
    (L.h7.trans L.h8.le))))

theorem auxBase_lt_W_tot : L.auxBase < L.W_tot :=
  Nat.lt_of_le_of_lt ((Nat.le_add_right _ _).trans
    (L.h5.trans ((Nat.le_add_right _ _).trans
      (L.h6.trans ((Nat.le_add_right _ _).trans L.h7))))) L.h8

theorem auxBase_le_passBase : L.auxBase ≤ L.passBase := (Nat.le_add_right _ _).trans L.h5
theorem dummyBase_le_W_tot : L.dummyBase + L.W_H ≤ L.W_tot :=
  L.dummyBase_le_auxBase.trans ((Nat.le_add_right _ _).trans L.auxBase_le_W_tot)
theorem dummyBase_le_passBase : L.dummyBase + L.W_H ≤ L.passBase :=
  L.dummyBase_le_auxBase.trans L.auxBase_le_passBase
theorem hBase_le_passBase : L.hBase + L.W_H ≤ L.passBase :=
  L.hBase_le_auxBase.trans L.auxBase_le_passBase
theorem tBase_le_auxBase : L.tBase + L.L_T ≤ L.auxBase :=
  L.h3.trans ((Nat.le_add_right _ _).trans L.h4)
theorem tBase_le_passBase : L.tBase + L.L_T ≤ L.passBase :=
  L.tBase_le_auxBase.trans L.auxBase_le_passBase
theorem inactBase_le_passBase : L.inactBase + L.T ≤ L.passBase := L.h4.trans L.auxBase_le_passBase
theorem passBase_le_advW : L.passBase + L.T ≤ L.advW :=
  L.h6.trans ((Nat.le_add_right _ _).trans L.h7)
theorem auxBase_le_advW : L.auxBase ≤ L.advW :=
  L.auxBase_le_passBase.trans ((Nat.le_add_right _ _).trans L.passBase_le_advW)
theorem tBase_le_W_tot : L.tBase + L.L_T ≤ L.W_tot :=
  L.tBase_le_auxBase.trans ((Nat.le_add_right _ _).trans L.auxBase_le_W_tot)
theorem inactBase_le_W_tot : L.inactBase + L.T ≤ L.W_tot :=
  L.h4.trans ((Nat.le_add_right _ _).trans L.auxBase_le_W_tot)
theorem passBase_le_W_tot : L.passBase + L.T ≤ L.W_tot := L.passBase_le_advW.trans L.h8.le

theorem aux_lt_passBase {r j : ℕ} (hr : r < L.T) (hj : j < L.W_aux) :
    L.auxBase + r * L.W_aux + j < L.passBase := by
  have hmul : (r + 1) * L.W_aux ≤ L.T * L.W_aux := Nat.mul_le_mul_right L.W_aux (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hmul; have h1 : L.auxBase + L.T * L.W_aux ≤ L.passBase := L.h5
  omega

theorem aux_lt {r j : ℕ} (hr : r < L.T) (hj : j < L.W_aux) :
    L.auxBase + r * L.W_aux + j < L.W_tot := by
  have := L.aux_lt_passBase hr hj; have := L.passBase_le_W_tot; omega

/-- Wire embedding of the advice register `H` into `Fin L.W_tot`. -/
@[expose] def eH : Fin L.W_H ↪ Fin L.W_tot :=
  blockEmb L.hBase (L.hBase_le_auxBase.trans ((Nat.le_add_right _ _).trans L.auxBase_le_W_tot))
/-- Wire embedding of the stopping-time register `t` into `Fin L.W_tot`. -/
@[expose] def eT : Fin L.L_T ↪ Fin L.W_tot := blockEmb L.tBase L.tBase_le_W_tot
/-- Wire embedding of the unary inactivity register `inact` into `Fin L.W_tot`. -/
@[expose] def eInact : Fin L.T ↪ Fin L.W_tot := blockEmb L.inactBase L.inactBase_le_W_tot

@[simp] theorem eH_apply_val (i : Fin L.W_H) : (L.eH i).val = L.hBase + i.val := by
  simp [eH, Nat.add_comm]
@[simp] theorem eT_apply_val (i : Fin L.L_T) : (L.eT i).val = L.tBase + i.val := by
  simp [eT, Nat.add_comm]
@[simp] theorem eInact_apply_val (i : Fin L.T) : (L.eInact i).val = L.inactBase + i.val := by
  simp [eInact, Nat.add_comm]

/-- Wire relabeling map routing local `H` wires to `H_dummy` and local `aux` wires to `aux_r`. -/
@[expose] def dummyMap (r w : ℕ) : ℕ :=
  if w < L.W_H then L.dummyBase + w else L.auxBase + r * L.W_aux + (w - L.W_H)

theorem dummyMap_of_lt {r w : ℕ} (hw : w < L.W_H) :
    L.dummyMap r w = L.dummyBase + w := by
  simp [dummyMap, hw]

theorem dummyMap_of_ge {r w : ℕ} (hw : L.W_H ≤ w) :
    L.dummyMap r w = L.auxBase + r * L.W_aux + (w - L.W_H) := by
  simp [dummyMap, Nat.not_lt.mpr hw]

/-- Wire embedding of the `r`-th active test block `(H, aux_r)` into `Fin L.W_tot`. -/
@[expose] def eRound (r : ℕ) (hr : r < L.T) : Fin (L.W_H + L.W_aux) ↪ Fin L.W_tot :=
  ⟨fun i ↦ ⟨roundMap L.hBase L.auxBase L.W_H L.W_aux r i.val, by
      dsimp only [roundMap]; split_ifs with hi
      · have hA := L.hBase_le_auxBase; have hP := L.auxBase_lt_W_tot; omega
      · exact L.aux_lt hr (by have := i.2; omega)⟩,
    fun a b hab ↦ by
      have hval := congrArg Fin.val hab; dsimp only [roundMap] at hval
      have hA := L.hBase_le_auxBase
      split_ifs at hval with ha hb <;> exact Fin.ext (by omega)⟩

theorem eRound_apply_val {r : ℕ} (hr : r < L.T) (i : Fin (L.W_H + L.W_aux)) :
    (L.eRound r hr i).val = roundMap L.hBase L.auxBase L.W_H L.W_aux r i.val := rfl

theorem eRound_apply_val_of_lt {r : ℕ} (hr : r < L.T) {i : Fin (L.W_H + L.W_aux)}
    (hi : i.val < L.W_H) : (L.eRound r hr i).val = L.hBase + i.val := by
  simp [eRound, roundMap, hi]

theorem eRound_apply_val_of_ge {r : ℕ} (hr : r < L.T) {i : Fin (L.W_H + L.W_aux)}
    (hi : L.W_H ≤ i.val) : (L.eRound r hr i).val = L.auxBase + r * L.W_aux + (i.val - L.W_H) := by
  simp [eRound, roundMap, Nat.not_lt.mpr hi]

/-- Wire embedding of the `r`-th stopped dummy block `(H_dummy, aux_r)` into `Fin L.W_tot`. -/
@[expose] def eDummyRound (r : ℕ) (hr : r < L.T) : Fin (L.W_H + L.W_aux) ↪ Fin L.W_tot :=
  ⟨fun i ↦ ⟨L.dummyMap r i.val, by
      dsimp only [dummyMap]; split_ifs with hi
      · have hA := L.dummyBase_le_auxBase; have hP := L.auxBase_lt_W_tot; omega
      · exact L.aux_lt hr (by have := i.2; omega)⟩,
    fun a b hab ↦ by
      have hval := congrArg Fin.val hab; dsimp only [dummyMap] at hval
      have hA := L.dummyBase_le_auxBase
      split_ifs at hval with ha hb <;> exact Fin.ext (by omega)⟩

theorem eDummyRound_apply_val {r : ℕ} (hr : r < L.T) (i : Fin (L.W_H + L.W_aux)) :
    (L.eDummyRound r hr i).val = L.dummyMap r i.val := rfl

theorem eDummyRound_apply_val_of_lt {r : ℕ} (hr : r < L.T) {i : Fin (L.W_H + L.W_aux)}
    (hi : i.val < L.W_H) : (L.eDummyRound r hr i).val = L.dummyBase + i.val := by
  simp [eDummyRound, dummyMap, hi]

theorem eDummyRound_apply_val_of_ge {r : ℕ} (hr : r < L.T) {i : Fin (L.W_H + L.W_aux)}
    (hi : L.W_H ≤ i.val) :
    (L.eDummyRound r hr i).val = L.auxBase + r * L.W_aux + (i.val - L.W_H) := by
  simp [eDummyRound, dummyMap, Nat.not_lt.mpr hi]

/-- Wire embedding of the `r`-th auxiliary register `aux_r` into `Fin L.W_tot`. -/
@[expose] def eAux (r : ℕ) (hr : r < L.T) : Fin L.W_aux ↪ Fin L.W_tot :=
  blockEmb (L.auxBase + r * L.W_aux) (by
    have hmul : (r + 1) * L.W_aux ≤ L.T * L.W_aux := Nat.mul_le_mul_right L.W_aux (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have := L.auxBase_le_W_tot; omega)

@[simp] theorem eAux_apply_val {r : ℕ} (hr : r < L.T) (j : Fin L.W_aux) :
    (L.eAux r hr j).val = L.auxBase + r * L.W_aux + j.val := by
  simp [eAux, Nat.add_comm]

/-- Full Stage-1 random-stopping circuit gate list for the layout `L`. -/
@[expose] def codes (inactRevGs testLocalGs : List GateCode) : List GateCode :=
  stage1StopCodes L.hBase L.dummyBase L.W_H L.tBase L.L_T L.inactBase L.auxBase L.W_aux L.okOff
    L.passBase L.andBase L.advW inactRevGs testLocalGs

/-- Gate list for round `r` of Stage 1: Fredkin-conjugated local test followed by `passOrCodes`. -/
@[expose] def roundCodes (testLocalGs : List GateCode) (r : ℕ) : List GateCode :=
  fredkinBlockCodes (L.inactBase + r) L.hBase L.dummyBase L.W_H ++
  testLocalGs.map (relabelGate (roundMap L.hBase L.auxBase L.W_H L.W_aux r)) ++
  fredkinBlockCodes (L.inactBase + r) L.hBase L.dummyBase L.W_H ++
  passOrCodes (L.inactBase + r) (L.auxBase + r * L.W_aux + L.okOff) (L.passBase + r)

/-- Simplified gate list for an active round (`inact_r = false`): test on `(H, aux_r)` + CNOT. -/
@[expose] def activeCodes (testLocalGs : List GateCode) (r : ℕ) : List GateCode :=
  testLocalGs.map (relabelGate (roundMap L.hBase L.auxBase L.W_H L.W_aux r)) ++
  [(false, L.passBase + r, [L.auxBase + r * L.W_aux + L.okOff])]

/-- Simplified gate list for a stopped round (`inact_r = true`): test on `(H_dummy, aux_r)` + X. -/
@[expose] def dummyCodes (testLocalGs : List GateCode) (r : ℕ) : List GateCode :=
  testLocalGs.map (relabelGate (L.dummyMap r)) ++ [(false, L.passBase + r, [])]

/-- `H`-disjoint unitary branch suffix on stopping branch `tBits` after `ofBits tBits` steps. -/
@[expose] def branchExtCodes (testLocalGs : List GateCode) (tBits : Fin L.L_T → Bool) :
    List GateCode :=
  let tStar := ofBits (List.ofFn tBits)
  ((List.range tStar).map fun r ↦
    ((false, L.passBase + r, [L.auxBase + r * L.W_aux + L.okOff]) : GateCode)) ++
  xorInCodes L.tBase (List.ofFn tBits) ++
  xorInCodes L.inactBase (List.ofFn fun t : Fin L.T ↦ decide (tStar ≤ t.val)) ++
  (((List.range (L.T - tStar)).map (tStar + ·)).flatMap (L.dummyCodes testLocalGs)) ++
  andChainCodes L.passBase L.andBase L.advW L.T

/-- Unitary action of `testLocalGs` relabeled onto `(H, aux_r)` inside `Qubits L.W_tot`. -/
@[expose] noncomputable def roundU (testLocalGs : List GateCode) (r : ℕ) :
    Qubits L.W_tot ≃ₗᵢ[ℂ] Qubits L.W_tot :=
  Circuit.eval (Circuit.ofCodes L.W_tot
    (testLocalGs.map (relabelGate (roundMap L.hBase L.auxBase L.W_H L.W_aux r))))

/-- Post-selected linear map applying active round `r` and projecting `aux_r.okOff = true`. -/
@[expose] noncomputable def stepOp (testLocalGs : List GateCode) (r : ℕ) (hr : r < L.T) :
    Qubits L.W_tot →ₗ[ℂ] Qubits L.W_tot :=
  projOutcomes (fun y : Fin L.W_tot → Bool ↦
      y ⟨L.auxBase + r * L.W_aux + L.okOff, L.aux_lt hr L.hok⟩ = true) ∘ₗ
    (L.roundU testLocalGs r).toLinearMap

/-- Unnormalized state after `r` post-selected active Stage-1 test rounds starting from `Φ₀`. -/
@[expose] noncomputable def stepState (testLocalGs : List GateCode) (bg₀ : Fin L.W_tot → Bool)
    (Φ₀ : Qubits L.W_H) : ℕ → Qubits L.W_tot
  | 0 => embedState L.eH bg₀ Φ₀
  | r + 1 =>
    if hr : r < L.T then L.stepOp testLocalGs r hr (stepState testLocalGs bg₀ Φ₀ r)
    else stepState testLocalGs bg₀ Φ₀ r

theorem stepState_zero (testLocalGs : List GateCode) (bg₀ : Fin L.W_tot → Bool)
    (Φ₀ : Qubits L.W_H) : L.stepState testLocalGs bg₀ Φ₀ 0 = embedState L.eH bg₀ Φ₀ := rfl

theorem stepState_succ (testLocalGs : List GateCode) (bg₀ : Fin L.W_tot → Bool) (Φ₀ : Qubits L.W_H)
    {r : ℕ} (hr : r < L.T) :
    L.stepState testLocalGs bg₀ Φ₀ (r + 1) =
      L.stepOp testLocalGs r hr (L.stepState testLocalGs bg₀ Φ₀ r) := by
  simp [stepState, hr]

theorem roundU_apply_embedState {testLocalGs : List GateCode}
    (htest : ∀ g ∈ testLocalGs, WellFormed (L.W_H + L.W_aux) g)
    {r : ℕ} (hr : r < L.T) (bg : Fin L.W_tot → Bool) (v : Qubits (L.W_H + L.W_aux)) :
    L.roundU testLocalGs r (embedState (L.eRound r hr) bg v) =
      embedState (L.eRound r hr) bg
        (Circuit.eval (Circuit.ofCodes (L.W_H + L.W_aux) testLocalGs) v) := by
  have hof : Circuit.ofCodes L.W_tot
        (testLocalGs.map (relabelGate (roundMap L.hBase L.auxBase L.W_H L.W_aux r))) =
      (Circuit.ofCodes (L.W_H + L.W_aux) testLocalGs).mapWires (L.eRound r hr) :=
    ofCodes_map_relabelGate (L.eRound r hr) (fun _ ↦ rfl) htest
  dsimp only [roundU]
  rw [hof, Circuit.eval_mapWires_embedState]

theorem stepOp_apply (testLocalGs : List GateCode) {r : ℕ} (hr : r < L.T) (v : Qubits L.W_tot) :
    L.stepOp testLocalGs r hr v =
      projOutcomes (fun y : Fin L.W_tot → Bool ↦
        y ⟨L.auxBase + r * L.W_aux + L.okOff, L.aux_lt hr L.hok⟩ = true)
        (L.roundU testLocalGs r v) := rfl

theorem eval_codes_eq (inactRevGs testLocalGs : List GateCode) (v : Qubits L.W_tot) :
    Circuit.eval (Circuit.ofCodes L.W_tot (L.codes inactRevGs testLocalGs)) v =
      Circuit.eval (Circuit.ofCodes L.W_tot (andChainCodes L.passBase L.andBase L.advW L.T))
        (Circuit.eval
          (Circuit.ofCodes L.W_tot ((List.range L.T).flatMap (L.roundCodes testLocalGs)))
          (Circuit.eval (Circuit.ofCodes L.W_tot inactRevGs)
            (Circuit.eval (Circuit.ofCodes L.W_tot (hadamardCodes L.tBase L.L_T)) v))) := by
  dsimp only [codes, stage1StopCodes, T]
  rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.ofCodes_append,
    Quantum.Circuit.eval_append, Quantum.Circuit.eval_append, Quantum.Circuit.eval_append]
  rfl

theorem eval_roundCodes_eq (testLocalGs : List GateCode) (r : ℕ) (v : Qubits L.W_tot) :
    Circuit.eval (Circuit.ofCodes L.W_tot (L.roundCodes testLocalGs r)) v =
      Circuit.eval (Circuit.ofCodes L.W_tot
          (passOrCodes (L.inactBase + r) (L.auxBase + r * L.W_aux + L.okOff) (L.passBase + r)))
        (Circuit.eval (Circuit.ofCodes L.W_tot
            (fredkinBlockCodes (L.inactBase + r) L.hBase L.dummyBase L.W_H ++
              testLocalGs.map (relabelGate (roundMap L.hBase L.auxBase L.W_H L.W_aux r)) ++
              fredkinBlockCodes (L.inactBase + r) L.hBase L.dummyBase L.W_H)) v) := by
  dsimp only [roundCodes]
  rw [Circuit.ofCodes_append, Quantum.Circuit.eval_append]

theorem eval_activeCodes_eq (testLocalGs : List GateCode) (r : ℕ) (v : Qubits L.W_tot) :
    Circuit.eval (Circuit.ofCodes L.W_tot (L.activeCodes testLocalGs r)) v =
      Circuit.eval (Circuit.ofCodes L.W_tot
          [(false, L.passBase + r, [L.auxBase + r * L.W_aux + L.okOff])])
        (L.roundU testLocalGs r v) := by
  dsimp only [activeCodes, roundU]
  rw [Circuit.ofCodes_append, Quantum.Circuit.eval_append]

theorem eval_dummyCodes_eq (testLocalGs : List GateCode) (r : ℕ) (v : Qubits L.W_tot) :
    Circuit.eval (Circuit.ofCodes L.W_tot (L.dummyCodes testLocalGs r)) v =
      Circuit.eval (Circuit.ofCodes L.W_tot [(false, L.passBase + r, [])])
        (Circuit.eval
          (Circuit.ofCodes L.W_tot (testLocalGs.map (relabelGate (L.dummyMap r)))) v) := by
  dsimp only [dummyCodes]
  rw [Circuit.ofCodes_append, Quantum.Circuit.eval_append]

theorem branchExtCodes_eq_split (testLocalGs : List GateCode) (tBits : Fin L.L_T → Bool) :
    let tStar := ofBits (List.ofFn tBits)
    L.branchExtCodes testLocalGs tBits =
      ((List.range tStar).map fun r ↦
        ((false, L.passBase + r, [L.auxBase + r * L.W_aux + L.okOff]) : GateCode)) ++
      xorInCodes L.tBase (List.ofFn tBits) ++
      (xorInCodes L.inactBase (List.ofFn fun t : Fin L.T ↦ decide (tStar ≤ t.val)) ++
        (((List.range (L.T - tStar)).map (tStar + ·)).flatMap (L.dummyCodes testLocalGs)) ++
        andChainCodes L.passBase L.andBase L.advW L.T) := by
  dsimp only [branchExtCodes]
  simp [List.append_assoc]

theorem eval_branchExtCodes_eq (testLocalGs : List GateCode) (tBits : Fin L.L_T → Bool)
    (v : Qubits L.W_tot) :
    let tStar := ofBits (List.ofFn tBits)
    Circuit.eval (Circuit.ofCodes L.W_tot (L.branchExtCodes testLocalGs tBits)) v =
      Circuit.eval (Circuit.ofCodes L.W_tot (andChainCodes L.passBase L.andBase L.advW L.T))
        (Circuit.eval (Circuit.ofCodes L.W_tot
            (((List.range (L.T - tStar)).map (tStar + ·)).flatMap (L.dummyCodes testLocalGs)))
          (Circuit.eval (Circuit.ofCodes L.W_tot
              (xorInCodes L.tBase (List.ofFn tBits) ++
                xorInCodes L.inactBase (List.ofFn fun t : Fin L.T ↦ decide (tStar ≤ t.val))))
            (Circuit.eval (Circuit.ofCodes L.W_tot ((List.range tStar).map fun r ↦
                ((false, L.passBase + r, [L.auxBase + r * L.W_aux + L.okOff]) : GateCode)))
              v))) := by
  dsimp only [branchExtCodes]
  simp only [List.append_assoc, Circuit.ofCodes_append, Quantum.Circuit.eval_append]

theorem wellFormed_round (testLocalGs : List GateCode)
    (htest : ∀ g ∈ testLocalGs, WellFormed (L.W_H + L.W_aux) g) {r : ℕ} (hr : r < L.T) :
    ∀ g ∈ testLocalGs.map (relabelGate (roundMap L.hBase L.auxBase L.W_H L.W_aux r)),
      WellFormed L.W_tot g := by
  intro g hg; obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
  have hA := L.hBase_le_auxBase
  have hP := L.auxBase_lt_W_tot
  refine wellFormed_relabelGate (W₁ := L.W_H + L.W_aux) (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_)
    (htest g₀ hg₀)
  · dsimp only [roundMap]; split_ifs with hlt
    · omega
    · exact L.aux_lt hr (by omega)
  · dsimp only [roundMap] at heq; split_ifs at heq <;> omega

theorem wellFormed_dummy (testLocalGs : List GateCode)
    (htest : ∀ g ∈ testLocalGs, WellFormed (L.W_H + L.W_aux) g) {r : ℕ} (hr : r < L.T) :
    ∀ g ∈ testLocalGs.map (relabelGate (L.dummyMap r)), WellFormed L.W_tot g := by
  intro g hg; obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
  have hA := L.dummyBase_le_auxBase
  have hP := L.auxBase_lt_W_tot
  refine wellFormed_relabelGate (W₁ := L.W_H + L.W_aux) (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_)
    (htest g₀ hg₀)
  · dsimp only [dummyMap]; split_ifs with hlt
    · omega
    · exact L.aux_lt hr (by omega)
  · dsimp only [dummyMap] at heq; split_ifs at heq <;> omega

theorem wellFormed_codes {inactRevGs testLocalGs : List GateCode}
    (hinact : ∀ g ∈ inactRevGs, WellFormed L.W_tot g)
    (htest : ∀ g ∈ testLocalGs, WellFormed (L.W_H + L.W_aux) g) :
    ∀ g ∈ L.codes inactRevGs testLocalGs, WellFormed L.W_tot g := by
  have h1 := L.h1; have h2 := L.h2; have h3 := L.h3; have h4 := L.h4
  have h5 := L.h5; have h6 := L.h6; have h7 := L.h7; have h8 := L.h8
  have hha := L.hBase_le_auxBase; have hda := L.dummyBase_le_auxBase
  have htW := L.tBase_le_W_tot; have hta := L.tBase_le_auxBase
  have hT_eq : L.T = 2 ^ L.L_T := rfl
  intro g hg
  dsimp only [codes, stage1StopCodes] at hg
  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hg
  rcases hg with (((hg | hg) | ⟨r, hr, hg⟩) | hg)
  · exact wellFormed_hadamardCodes (by omega) g hg
  · exact hinact g hg
  · rcases hg with ((hg | hg) | hg) | hg
    · exact (isClassical_fredkinBlockCodes (by omega) (by omega) (by omega) (Or.inl h1)
        (Or.inr (by omega)) (Or.inr (by omega)) g hg).2
    · exact L.wellFormed_round testLocalGs htest hr g hg
    · exact (isClassical_fredkinBlockCodes (by omega) (by omega) (by omega) (Or.inl h1)
        (Or.inr (by omega)) (Or.inr (by omega)) g hg).2
    · have haux_p := L.aux_lt_passBase hr L.hok
      exact (isClassical_passOrCodes (by omega) (L.aux_lt hr L.hok) (by omega)
        (by omega) (by omega) (by omega) g hg).2
  · exact (isClassical_andChainCodes h6 h7 h8 g hg).2

theorem wellFormed_branchExtCodes (testLocalGs : List GateCode)
    (htest : ∀ g ∈ testLocalGs, WellFormed (L.W_H + L.W_aux) g) (tBits : Fin L.L_T → Bool) :
    ∀ g ∈ L.branchExtCodes testLocalGs tBits, WellFormed L.W_tot g := by
  have h3 := L.h3; have h4 := L.h4; have h5 := L.h5; have h6 := L.h6
  have h7 := L.h7; have h8 := L.h8
  have htW := L.tBase_le_W_tot; have hiW := L.inactBase_le_W_tot; have hpW := L.passBase_le_W_tot
  have hT_eq : L.T = 2 ^ L.L_T := rfl
  have htStar : ofBits (List.ofFn tBits) < L.T := by
    rw [Turing.MultiTapeTM.ofBits_ofFn]; exact (BitString.equivFin L.L_T tBits).2
  intro g hg
  dsimp only [branchExtCodes] at hg
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hg
  rcases hg with ((((⟨r, hr, rfl⟩ | hg) | hg) | ⟨r, ⟨j, hj, rfl⟩, hg⟩) | hg)
  · have hap := L.aux_lt_passBase (r := r) (by omega) L.hok
    exact ⟨by simp, by simp; omega,
      by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
         exact ⟨by omega, L.aux_lt (r := r) (by omega) L.hok⟩⟩
  · exact (isClassical_xorInCodes (W := L.W_tot) (inBase := L.tBase) (by simp; omega) g hg).2
  · exact (isClassical_xorInCodes (W := L.W_tot) (inBase := L.inactBase)
      (by simp; omega) g hg).2
  · rcases List.mem_append.mp hg with hg | hg
    · exact L.wellFormed_dummy testLocalGs htest (by omega) g hg
    · rw [List.mem_singleton] at hg; subst hg; exact ⟨by simp, by simp, by simp; omega⟩
  · exact (isClassical_andChainCodes h6 h7 h8 g hg).2

theorem disjH_branchExtCodes (testLocalGs : List GateCode) (tBits : Fin L.L_T → Bool) :
    ∀ g ∈ L.branchExtCodes testLocalGs tBits, ∀ w ∈ g.2.1 :: g.2.2,
      ∀ i : Fin L.W_H, (L.eH i).val ≠ w := by
  have h1 := L.h1; have h2 := L.h2; have h3 := L.h3; have h4 := L.h4
  have h5 := L.h5; have h6 := L.h6; have h7 := L.h7
  have hda := L.dummyBase_le_auxBase; have hdp := L.dummyBase_le_passBase
  have hpa := L.passBase_le_advW; have haa := L.auxBase_le_advW
  have hap0 := L.auxBase_le_passBase
  intro g hg w hw i hEq
  have hi : (L.eH i).val < L.dummyBase := by have := i.2; simp [eH]; omega
  have hw_ge : L.dummyBase ≤ w := by
    dsimp only [branchExtCodes] at hg
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hg
    rcases hg with ((((⟨r, -, rfl⟩ | hg) | hg) | ⟨r, -, hg⟩) | hg)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> omega
    · obtain ⟨j, _, rfl⟩ := mem_xorInCodes hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; omega
    · obtain ⟨j, _, rfl⟩ := mem_xorInCodes hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; omega
    · rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨g₀, -, rfl⟩ := List.mem_map.mp hg
        simp only [relabelGate_target, relabelGate_controls, List.mem_cons, List.mem_map] at hw
        rcases hw with rfl | ⟨c, -, rfl⟩ <;> (dsimp only [dummyMap]; split_ifs <;> omega)
      · rw [List.mem_singleton] at hg; subst hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; omega
    · cases hT0 : L.T with
      | zero => have := L.T_pos; omega
      | succ k =>
        rw [hT0, andChainCodes] at hg
        have hda_and : L.dummyBase ≤ L.andBase := (Nat.le_add_right _ _).trans
          (hdp.trans ((Nat.le_add_right _ _).trans h6))
        have hda_adv : L.dummyBase ≤ L.advW := (Nat.le_add_right _ _).trans (hdp.trans
          ((Nat.le_add_right _ _).trans hpa))
        simp only [List.mem_append, List.mem_singleton, List.mem_map] at hg
        rcases hg with ((rfl | ⟨t, -, rfl⟩) | rfl) <;>
          (simp only [List.mem_cons, List.not_mem_nil, or_false] at hw;
            rcases hw with rfl | rfl | rfl <;> omega)
  omega

end Stage1Layout

end Papers.arxiv_2403_09994
