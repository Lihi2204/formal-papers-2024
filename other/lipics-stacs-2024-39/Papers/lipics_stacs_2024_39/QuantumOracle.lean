module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyi Guan, Yunqi Huang, Penghui Yao, and
   Zekun Ye, "Quantum and Classical Communication Complexity of Permutation-Invariant Functions",
   lipics-stacs-2024-39, DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.39. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Communication.Protocol
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.lipics_stacs_2024_39.Defs
public import Papers.lipics_stacs_2024_39.QuantumQAE
public import Papers.lipics_stacs_2024_39.QuantumStep

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coherent Classical-Protocol Phase Oracle Compilation

Compiles any `Fin M`-indexed family `Π` of deterministic classical protocols of depth at most `D`
into a coherent quantum phase-flip oracle (`protocolToPhaseOracleSteps`) with
`4 * Nat.clog 2 (max 2 M) + 6 * D + 5` steps and zero initial entanglement.
-/

public section

namespace Papers.lipics_stacs_2024_39

open Cslib Cslib.BitString Cslib.Communication Cslib.Probability Cslib.Quantum Finset

/-! ### Part 1: Coherent Compilation of Classical Protocols to Phase Oracles -/

/-- Flip bit `t` of natural number index `y : Fin (2 ^ m)`. -/
@[expose] def flipBitNat {m : ℕ} (t : Fin m) (y : Fin (2 ^ m)) : Fin (2 ^ m) :=
  ⟨y.val ^^^ 2 ^ t.val, Nat.xor_lt_two_pow y.isLt (Nat.pow_lt_pow_right one_lt_two t.isLt)⟩

theorem flipBitNat_involutive {m : ℕ} (t : Fin m) :
    Function.Involutive (flipBitNat t) := by
  intro y; ext; simp [flipBitNat, Nat.xor_assoc, Nat.xor_self]

theorem testBit_flipBitNat {m : ℕ} (t : Fin m) (y : Fin (2 ^ m)) (s : ℕ) :
    (flipBitNat t y).val.testBit s = if s = t.val then !y.val.testBit s else y.val.testBit s := by
  dsimp [flipBitNat]; rw [Nat.testBit_xor, Nat.testBit_two_pow]
  split_ifs with h <;> simp [eq_comm, h]

/-- Extract the lowest `t` bits of transcript index `tr : Fin (2 ^ D)` as a Boolean list. -/
@[expose] def prefixNatBits {D : ℕ} : ℕ → Fin (2 ^ D) → List Bool
  | 0, _ => []
  | t + 1, tr => prefixNatBits t tr ++ [tr.val.testBit t]

theorem prefixNatBits_flipBitNat_of_le {D : ℕ} {t r : ℕ} (hr : r < D) (hle : t ≤ r)
    (tr : Fin (2 ^ D)) :
    prefixNatBits t (flipBitNat ⟨r, hr⟩ tr) = prefixNatBits t tr := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp [prefixNatBits]
    have htr : t ≠ r := by omega
    rw [ih (Nat.le_of_lt hle), testBit_flipBitNat]
    simp [htr]

/-- Follow a deterministic `Protocol X Y o` along a partial transcript `List Bool`. -/
@[expose] def protoNodeAt {X Y o : Type*} : Protocol X Y o → List Bool → Protocol X Y o
  | p, [] => p
  | .output v, _ :: _ => .output v
  | .alice _ l r, b :: bs => protoNodeAt (if b then r else l) bs
  | .bob _ l r, b :: bs => protoNodeAt (if b then r else l) bs

private theorem protoNodeAt_append_singleton {X Y o : Type*} (p : Protocol X Y o)
    (bs : List Bool) (b : Bool) :
    protoNodeAt p (bs ++ [b]) = protoNodeAt (protoNodeAt p bs) [b] := by
  induction bs generalizing p with
  | nil => rfl
  | cons b₀ bs ih =>
    cases p with
    | output v => simp [protoNodeAt]
    | alice f l r => dsimp [protoNodeAt]; exact ih (if b₀ then r else l)
    | bob g l r => dsimp [protoNodeAt]; exact ih (if b₀ then r else l)

private def protoTraceBit {X Y o : Type*} (x : X) (y : Y) :
    Protocol X Y o → ℕ → Bool
  | .output _, _ => false
  | .alice f _ _, 0 => f x
  | .bob g _ _, 0 => g y
  | .alice f l r, t + 1 => protoTraceBit x y (if f x then r else l) t
  | .bob g l r, t + 1 => protoTraceBit x y (if g y then r else l) t

private def protoStepNode {X Y o : Type*} (x : X) (y : Y) :
    Protocol X Y o → ℕ → Protocol X Y o
  | p, 0 => p
  | .output v, _ + 1 => .output v
  | .alice f l r, t + 1 => protoStepNode x y (if f x then r else l) t
  | .bob g l r, t + 1 => protoStepNode x y (if g y then r else l) t

private def trPrefixBits {X Y o : Type*} (p : Protocol X Y o) (x : X) (y : Y) :
    ℕ → List Bool
  | 0 => []
  | t + 1 => trPrefixBits p x y t ++ [protoTraceBit x y p t]

private def trPrefixNat {X Y o : Type*} (p : Protocol X Y o) (x : X) (y : Y) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if protoTraceBit x y p t then trPrefixNat p x y t + 2 ^ t else trPrefixNat p x y t

private theorem trPrefixNat_lt {X Y o : Type*} (p : Protocol X Y o) (x : X) (y : Y) (t : ℕ) :
    trPrefixNat p x y t < 2 ^ t := by
  induction t with
  | zero => simp [trPrefixNat]
  | succ t ih =>
    dsimp [trPrefixNat]
    split_ifs <;> (rw [Nat.pow_succ]; omega)

private theorem testBit_add_two_pow_of_lt {a t s : ℕ} (ha : a < 2 ^ t) :
    (a + 2 ^ t).testBit s = if s = t then true else a.testBit s := by
  induction s generalizing a t with
  | zero =>
    cases t with
    | zero =>
      have : a = 0 := by omega
      subst this; simp
    | succ t =>
      simp only [show ¬((0 : ℕ) = t + 1) by omega, ↓reduceIte, Nat.testBit_zero]
      rw [Nat.pow_succ, Nat.mul_comm, Nat.add_mul_mod_self_left]
  | succ s ih =>
    cases t with
    | zero =>
      have : a = 0 := by omega
      subst this
      simp only [show ¬(s + 1 = 0) by omega, ↓reduceIte, Nat.testBit_succ]
      simp
    | succ t =>
      have ha' : a / 2 < 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm] at ha; omega
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.pow_succ, Nat.mul_comm (2 ^ t) 2,
        Nat.add_mul_div_left _ _ two_pos, ih ha']
      simp only [Nat.add_right_cancel_iff]

private theorem testBit_trPrefixNat {X Y o : Type*} (p : Protocol X Y o) (x : X) (y : Y)
    (t s : ℕ) :
    (trPrefixNat p x y t).testBit s = if s < t then protoTraceBit x y p s else false := by
  induction t with
  | zero => simp [trPrefixNat]
  | succ t ih =>
    dsimp [trPrefixNat]
    have hlt := trPrefixNat_lt p x y t
    cases hp : protoTraceBit x y p t
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hst : s = t
      · subst hst; simp [hp]
      · have hlt' : s < t + 1 ↔ s < t := by omega
        simp [hlt']
    · simp only [↓reduceIte, testBit_add_two_pow_of_lt hlt, ih]
      by_cases hst : s = t
      · subst hst; simp [hp]
      · have hlt' : s < t + 1 ↔ s < t := by omega
        simp [hst, hlt']

private theorem prefixNatBits_trPrefixNat {X Y o : Type*} {D : ℕ} (p : Protocol X Y o)
    (x : X) (y : Y) (t : ℕ) (htD : t ≤ D) :
    prefixNatBits t ⟨trPrefixNat p x y t,
      lt_of_lt_of_le (trPrefixNat_lt p x y t) (Nat.pow_le_pow_right two_pos htD)⟩ =
      trPrefixBits p x y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp [prefixNatBits, trPrefixBits]
    have hbit : (trPrefixNat p x y (t + 1)).testBit t = protoTraceBit x y p t := by
      rw [testBit_trPrefixNat]; simp
    rw [hbit]
    congr 1
    have hpre : ∀ k ≤ t, ∀ (h1 : trPrefixNat p x y (t + 1) < 2 ^ D)
        (h2 : trPrefixNat p x y t < 2 ^ D),
        prefixNatBits k ⟨trPrefixNat p x y (t + 1), h1⟩ =
          prefixNatBits k ⟨trPrefixNat p x y t, h2⟩ := by
      clear ih
      intro k hk
      induction k with
      | zero => intro _ _; rfl
      | succ k ihk =>
        intro h1 h2
        dsimp [prefixNatBits]
        rw [ihk (Nat.le_of_lt hk) h1 h2]
        congr 2
        rw [testBit_trPrefixNat, testBit_trPrefixNat]
        have hk1 : k < t := hk
        have hk2 : k < t + 1 := by omega
        simp [hk1, hk2]
    rw [hpre t le_rfl _ (lt_of_lt_of_le (trPrefixNat_lt p x y t)
      (Nat.pow_le_pow_right two_pos (Nat.le_of_lt htD))), ih (Nat.le_of_lt htD)]

private theorem protoNodeAt_trPrefixBits {X Y o : Type*} (p : Protocol X Y o) (x : X) (y : Y)
    (t : ℕ) :
    protoNodeAt p (trPrefixBits p x y t) = protoStepNode x y p t := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    dsimp [trPrefixBits]
    rw [protoNodeAt_append_singleton, ih p]
    clear ih
    induction t generalizing p with
    | zero =>
      cases p <;> simp [protoStepNode, protoTraceBit, protoNodeAt]
    | succ s ihs =>
      cases p with
      | output v => simp [protoStepNode, protoTraceBit, protoNodeAt]
      | alice f l r => exact ihs (if f x then r else l)
      | bob g l r => exact ihs (if g y then r else l)

private theorem protoStepNode_run_eq {X Y o : Type*} (p : Protocol X Y o) (x : X) (y : Y)
    (t : ℕ) (hdepth : p.depth ≤ t) :
    protoStepNode x y p t = .output (p.run x y) := by
  induction p generalizing t with
  | output v =>
    cases t <;> rfl
  | alice f l r ihl ihr =>
    cases t with
    | zero => simp [Protocol.depth] at hdepth
    | succ t =>
      simp only [Protocol.depth] at hdepth
      dsimp [protoStepNode, Protocol.run]
      cases hfx : f x
      · exact ihl t (le_trans (le_max_left _ _) (Nat.succ_le_succ_iff.mp hdepth))
      · exact ihr t (le_trans (le_max_right _ _) (Nat.succ_le_succ_iff.mp hdepth))
  | bob g l r ihl ihr =>
    cases t with
    | zero => simp [Protocol.depth] at hdepth
    | succ t =>
      simp only [Protocol.depth] at hdepth
      dsimp [protoStepNode, Protocol.run]
      cases hgy : g y
      · exact ihl t (le_trans (le_max_left _ _) (Nat.succ_le_succ_iff.mp hdepth))
      · exact ihr t (le_trans (le_max_right _ _) (Nat.succ_le_succ_iff.mp hdepth))

private theorem take_finRange_succ' (n r : ℕ) (hr : r < n) :
    (List.finRange n).take (r + 1) = (List.finRange n).take r ++ [⟨r, hr⟩] := by
  refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
  by_cases hir : i < r
  · have hlen : i < ((List.finRange n).take r).length := by simp; omega
    rw [List.getElem_take, List.getElem_append_left hlen, List.getElem_take]
  · have hieq : i = r := by simp at hi1; omega
    subst hieq
    have hlen : ((List.finRange n).take i).length ≤ i := by simp
    simp [List.getElem_append_right hlen]

private theorem aliceBaseEquiv_zero {M d : ℕ} (hM : 0 < M) (hd : 0 < d) :
    aliceBaseEquiv M d (false, ⟨0, hM⟩, ⟨0, hd⟩) = ⟨0, mul_pos two_pos (mul_pos hM hd)⟩ := by
  ext
  simp [aliceBaseEquiv_apply, boolFinTwoEquiv_apply]

/-- Embed an involutive permutation on Alice's oracle registers as a `QuantumStep`. -/
@[expose] noncomputable def aliceOraclePermStep {X Y : Type*} (M D mM : ℕ)
    (e : X → ((Bool × Fin M × Fin (2 ^ D)) × Bool ≃ (Bool × Fin M × Fin (2 ^ D)) × Bool)) :
    QuantumStep X Y (2 * (M * 2 ^ D)) (2 * (2 ^ mM * 2 ^ D)) :=
  .alice fun x ↦ conjUnitary ((aliceBaseEquiv M (2 ^ D)).prodCongr (Equiv.refl Bool))
    (permUnitary (e x))

/-- Embed an involutive permutation on Bob's oracle registers as a `QuantumStep`. -/
@[expose] noncomputable def bobOraclePermStep {X Y : Type*} (M D mM : ℕ)
    (e : Y → (Bool × (Bool × Fin (2 ^ mM) × Fin (2 ^ D)) ≃
      Bool × (Bool × Fin (2 ^ mM) × Fin (2 ^ D)))) :
    QuantumStep X Y (2 * (M * 2 ^ D)) (2 * (2 ^ mM * 2 ^ D)) :=
  .bob fun y ↦ conjUnitary ((Equiv.refl Bool).prodCongr (aliceBaseEquiv (2 ^ mM) (2 ^ D)))
    (permUnitary (e y))

private theorem step_aliceOraclePermStep {X Y : Type*} (M D mM : ℕ)
    (e : X → ((Bool × Fin M × Fin (2 ^ D)) × Bool ≃ (Bool × Fin M × Fin (2 ^ D)) × Bool))
    (x : X) (y : Y) (stA : Bool × Fin M × Fin (2 ^ D)) (ch : Bool)
    (b : Fin (2 * (2 ^ mM * 2 ^ D))) :
    stepEquiv x y (aliceOraclePermStep M D mM e)
        (ketBasis (aliceBaseEquiv M (2 ^ D) stA, ch, b)) =
      let res := e x (stA, ch)
      ketBasis (aliceBaseEquiv M (2 ^ D) res.1, res.2, b) := by
  ext ⟨a', ch', b'⟩
  have hlhs : (stepEquiv x y (aliceOraclePermStep M D mM e)
      (ketBasis (aliceBaseEquiv M (2 ^ D) stA, ch, b))).ofLp (a', ch', b') =
      if (aliceBaseEquiv M (2 ^ D) ((e x).symm ((aliceBaseEquiv M (2 ^ D)).symm a', ch')).1,
          ((e x).symm ((aliceBaseEquiv M (2 ^ D)).symm a', ch')).2, b') =
        (aliceBaseEquiv M (2 ^ D) stA, ch, b) then (1 : ℂ) else 0 := rfl
  rw [hlhs, ketBasis_apply]
  simp only [Prod.mk.injEq, Equiv.apply_eq_iff_eq]
  have hiff : (((e x).symm ((aliceBaseEquiv M (2 ^ D)).symm a', ch')).1 = stA ∧
        ((e x).symm ((aliceBaseEquiv M (2 ^ D)).symm a', ch')).2 = ch ∧ b' = b) ↔
      (a' = aliceBaseEquiv M (2 ^ D) (e x (stA, ch)).1 ∧
        ch' = (e x (stA, ch)).2 ∧ b' = b) := by
    have hpair : (((e x).symm ((aliceBaseEquiv M (2 ^ D)).symm a', ch')).1 = stA ∧
          ((e x).symm ((aliceBaseEquiv M (2 ^ D)).symm a', ch')).2 = ch) ↔
        (e x).symm ((aliceBaseEquiv M (2 ^ D)).symm a', ch') = (stA, ch) :=
      ⟨fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2, fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
    rw [← and_assoc, hpair, Equiv.symm_apply_eq, Prod.ext_iff, Equiv.symm_apply_eq, and_assoc]
  simp only [hiff]

private theorem step_bobOraclePermStep {X Y : Type*} (M D mM : ℕ)
    (e : Y → (Bool × (Bool × Fin (2 ^ mM) × Fin (2 ^ D)) ≃
      Bool × (Bool × Fin (2 ^ mM) × Fin (2 ^ D))))
    (x : X) (y : Y) (a : Fin (2 * (M * 2 ^ D))) (ch : Bool)
    (stB : Bool × Fin (2 ^ mM) × Fin (2 ^ D)) :
    stepEquiv x y (bobOraclePermStep M D mM e)
        (ketBasis (a, ch, aliceBaseEquiv (2 ^ mM) (2 ^ D) stB)) =
      let res := e y (ch, stB)
      ketBasis (a, res.1, aliceBaseEquiv (2 ^ mM) (2 ^ D) res.2) := by
  ext ⟨a', ch', b'⟩
  have hlhs : (stepEquiv x y (bobOraclePermStep M D mM e)
      (ketBasis (a, ch, aliceBaseEquiv (2 ^ mM) (2 ^ D) stB))).ofLp
        (a', ch', b') =
      if (a', ((e y).symm (ch', (aliceBaseEquiv (2 ^ mM) (2 ^ D)).symm b')).1,
          aliceBaseEquiv (2 ^ mM) (2 ^ D)
            ((e y).symm (ch', (aliceBaseEquiv (2 ^ mM) (2 ^ D)).symm b')).2) =
        (a, ch, aliceBaseEquiv (2 ^ mM) (2 ^ D) stB) then (1 : ℂ) else 0 := rfl
  rw [hlhs, ketBasis_apply]
  simp only [Prod.mk.injEq, Equiv.apply_eq_iff_eq]
  have hiff : (((e y).symm (ch', (aliceBaseEquiv (2 ^ mM) (2 ^ D)).symm b')).1 = ch ∧
        ((e y).symm (ch', (aliceBaseEquiv (2 ^ mM) (2 ^ D)).symm b')).2 = stB) ↔
      (ch' = (e y (ch, stB)).1 ∧
        b' = aliceBaseEquiv (2 ^ mM) (2 ^ D) (e y (ch, stB)).2) := by
    have hpair : ((e y).symm (ch', (aliceBaseEquiv (2 ^ mM) (2 ^ D)).symm b')).1 = ch ∧
          ((e y).symm (ch', (aliceBaseEquiv (2 ^ mM) (2 ^ D)).symm b')).2 = stB ↔
        (e y).symm (ch', (aliceBaseEquiv (2 ^ mM) (2 ^ D)).symm b') = (ch, stB) :=
      ⟨fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2, fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
    rw [hpair, Equiv.symm_apply_eq, Prod.ext_iff, Equiv.symm_apply_eq]
  simp only [hiff]

/-- Reversible control-bit transfer steps from Alice to Bob in the compiled oracle. -/
@[expose] noncomputable def oracleCtrlXferSteps {X Y : Type*} (M D mM : ℕ) :
    List (QuantumStep X Y (2 * (M * 2 ^ D)) (2 * (2 ^ mM * 2 ^ D))) :=
  [ aliceOraclePermStep M D mM (fun _ ↦
      { toFun := fun ((ctrl, j, trA), ch) ↦ ((ctrl, j, trA), Bool.xor ch ctrl)
        invFun := fun ((ctrl, j, trA), ch) ↦ ((ctrl, j, trA), Bool.xor ch ctrl)
        left_inv := fun ((ctrl, j, trA), ch) ↦ by cases ctrl <;> cases ch <;> rfl
        right_inv := fun ((ctrl, j, trA), ch) ↦ by cases ctrl <;> cases ch <;> rfl }),
    bobOraclePermStep M D mM (fun _ ↦
      { toFun := fun (ch, (ctrlB, jB, trB)) ↦ (ctrlB, (ch, jB, trB))
        invFun := fun (ch, (ctrlB, jB, trB)) ↦ (ctrlB, (ch, jB, trB))
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }) ]

/-- Reversible transfer of index bit `r` from Alice to Bob in the compiled oracle. -/
@[expose] noncomputable def oracleIdxBitSteps {X Y : Type*} (M D mM : ℕ) (r : Fin mM) :
    List (QuantumStep X Y (2 * (M * 2 ^ D)) (2 * (2 ^ mM * 2 ^ D))) :=
  [ aliceOraclePermStep M D mM (fun _ ↦
      { toFun := fun ((ctrl, j, trA), ch) ↦
          ((ctrl, j, trA), Bool.xor ch (j.val.testBit r.val))
        invFun := fun ((ctrl, j, trA), ch) ↦
          ((ctrl, j, trA), Bool.xor ch (j.val.testBit r.val))
        left_inv := fun ((ctrl, j, trA), ch) ↦ by
          cases h : j.val.testBit r.val <;> cases ch <;> simp [h]
        right_inv := fun ((ctrl, j, trA), ch) ↦ by
          cases h : j.val.testBit r.val <;> cases ch <;> simp [h] }),
    bobOraclePermStep M D mM (fun _ ↦
      { toFun := fun (ch, (ctrlB, jB, trB)) ↦
          (jB.val.testBit r.val,
            (ctrlB, if ch == jB.val.testBit r.val then jB else flipBitNat r jB, trB))
        invFun := fun (ch, (ctrlB, jB, trB)) ↦
          (jB.val.testBit r.val,
            (ctrlB, if ch == jB.val.testBit r.val then jB else flipBitNat r jB, trB))
        left_inv := fun (ch, (ctrlB, jB, trB)) ↦ by
          by_cases h : ch = jB.val.testBit r.val
          · simp [h]
          · simp [h, testBit_flipBitNat, flipBitNat_involutive r jB]
            cases ch <;> cases htb : jB.val.testBit r.val <;> simp_all
        right_inv := fun (ch, (ctrlB, jB, trB)) ↦ by
          by_cases h : ch = jB.val.testBit r.val
          · simp [h]
          · simp [h, testBit_flipBitNat, flipBitNat_involutive r jB]
            cases ch <;> cases htb : jB.val.testBit r.val <;> simp_all }) ]

/-- Bob's involutive transition map for round `t` of the coherently simulated protocol `ps`. -/
@[expose] def oracleBobStepMap {X Y : Type*} {M D mM : ℕ} (ps : Fin M → Protocol X Y Bool)
    (t : Fin D) (y : Y) :
    Bool × (Bool × Fin (2 ^ mM) × Fin (2 ^ D)) →
      Bool × (Bool × Fin (2 ^ mM) × Fin (2 ^ D))
  | (ch, (ctrlB, jB, trB)) =>
    if ctrlB then
      if hjt : jB.val < M then
        match protoNodeAt (ps ⟨jB.val, hjt⟩) (prefixNatBits t.val trB) with
        | .alice _ _ _ =>
            (trB.val.testBit t.val, (ctrlB, jB,
              if ch == trB.val.testBit t.val then trB else flipBitNat t trB))
        | .bob g _ _ =>
            (Bool.xor ch (g y), (ctrlB, jB, if g y then flipBitNat t trB else trB))
        | .output _ => (ch, (ctrlB, jB, trB))
      else (ch, (ctrlB, jB, trB))
    else (ch, (ctrlB, jB, trB))

theorem oracleBobStepMap_involutive {X Y : Type*} {M D mM : ℕ}
    (ps : Fin M → Protocol X Y Bool) (t : Fin D) (y : Y) :
    Function.Involutive (oracleBobStepMap (mM := mM) ps t y) := by
  intro ⟨ch, ctrlB, jB, trB⟩
  cases ctrlB
  · rfl
  · by_cases hjt : jB.val < M
    · have hnode : ∀ node : Protocol X Y Bool,
          protoNodeAt (ps ⟨jB.val, hjt⟩) (prefixNatBits t.val trB) = node →
          oracleBobStepMap (mM := mM) ps t y
            (oracleBobStepMap (mM := mM) ps t y (ch, (true, jB, trB))) =
            (ch, (true, jB, trB)) := fun node hnode ↦ by
        dsimp only [oracleBobStepMap]
        simp only [↓reduceIte, hjt, ↓reduceDIte, hnode]
        cases node with
        | output v => simp only [↓reduceIte, hjt, ↓reduceDIte, hnode]
        | alice f l r =>
          by_cases hch : ch = trB.val.testBit t.val
          · simp [hch, hjt, hnode]
          · simp [hch, hjt, prefixNatBits_flipBitNat_of_le t.isLt le_rfl trB, hnode,
              testBit_flipBitNat, flipBitNat_involutive t trB]
            cases ch <;> cases htb : trB.val.testBit t.val <;> simp_all
        | bob g l r =>
          cases hgy : g y
          · simp [hjt, hnode, hgy]
          · simp [hjt, prefixNatBits_flipBitNat_of_le t.isLt le_rfl trB, hnode, hgy,
              flipBitNat_involutive t trB]
      exact hnode _ rfl
    · simp [oracleBobStepMap, hjt]

/-- Equivalence packaging Bob's involutive round-`t` simulation map `oracleBobStepMap`. -/
@[expose] def oracleBobEquiv {X Y : Type*} {M D mM : ℕ}
    (ps : Fin M → Protocol X Y Bool) (t : Fin D) (y : Y) :
    Bool × (Bool × Fin (2 ^ mM) × Fin (2 ^ D)) ≃
      Bool × (Bool × Fin (2 ^ mM) × Fin (2 ^ D)) where
  toFun := oracleBobStepMap ps t y
  invFun := oracleBobStepMap ps t y
  left_inv := oracleBobStepMap_involutive ps t y
  right_inv := oracleBobStepMap_involutive ps t y

theorem oracleBobEquiv_apply {X Y : Type*} {M D mM : ℕ}
    (ps : Fin M → Protocol X Y Bool) (t : Fin D) (y : Y)
    (p : Bool × (Bool × Fin (2 ^ mM) × Fin (2 ^ D))) :
    oracleBobEquiv (mM := mM) ps t y p = oracleBobStepMap ps t y p := rfl

/-- Three-step coherent simulation of depth-`t` Alice/Bob protocol node in `oracleFwdSteps`. -/
@[expose] noncomputable def oracleRoundSteps {X Y : Type*} {M D : ℕ} (mM : ℕ)
    (ps : Fin M → Protocol X Y Bool) (t : Fin D) :
    List (QuantumStep X Y (2 * (M * 2 ^ D)) (2 * (2 ^ mM * 2 ^ D))) :=
  [ aliceOraclePermStep M D mM (fun x ↦
      let fMap : (Bool × Fin M × Fin (2 ^ D)) × Bool → (Bool × Fin M × Fin (2 ^ D)) × Bool :=
        fun ((ctrl, j, trA), ch) ↦
          if ctrl then
            match protoNodeAt (ps j) (prefixNatBits t.val trA) with
            | .alice f _ _ =>
                ((ctrl, j, if f x then flipBitNat t trA else trA), Bool.xor ch (f x))
            | _ => ((ctrl, j, trA), ch)
          else ((ctrl, j, trA), ch)
      have hinv : Function.Involutive fMap := fun ((ctrl, j, trA), ch) ↦ by
        dsimp [fMap]
        by_cases hctrl : ctrl = true
        · simp only [hctrl, ↓reduceIte]
          cases hp : protoNodeAt (ps j) (prefixNatBits t.val trA) with
          | output v => simp [hp]
          | bob g l r => simp [hp]
          | alice f l r =>
            cases hfx : f x
            · simp [hp, hfx]
            · simp [prefixNatBits_flipBitNat_of_le t.isLt le_rfl trA, hp, hfx,
                flipBitNat_involutive t trA]
        · simp [hctrl]
      { toFun := fMap, invFun := fMap, left_inv := hinv, right_inv := hinv }),
    bobOraclePermStep M D mM (oracleBobEquiv ps t),
    aliceOraclePermStep M D mM (fun _ ↦
      let hMap : (Bool × Fin M × Fin (2 ^ D)) × Bool → (Bool × Fin M × Fin (2 ^ D)) × Bool :=
        fun ((ctrl, j, trA), ch) ↦
          if ctrl then
            match protoNodeAt (ps j) (prefixNatBits t.val trA) with
            | .bob _ _ _ =>
                ((ctrl, j, if ch == trA.val.testBit t.val then trA else flipBitNat t trA),
                  trA.val.testBit t.val)
            | _ => ((ctrl, j, trA), ch)
          else ((ctrl, j, trA), ch)
      have hinv : Function.Involutive hMap := fun ((ctrl, j, trA), ch) ↦ by
        dsimp [hMap]
        by_cases hctrl : ctrl = true
        · simp only [hctrl, ↓reduceIte]
          cases hp : protoNodeAt (ps j) (prefixNatBits t.val trA) with
          | output v => simp [hp]
          | alice f l r => simp [hp]
          | bob g l r =>
            by_cases hch : ch = trA.val.testBit t.val
            · simp [hch, hp]
            · simp [hch, prefixNatBits_flipBitNat_of_le t.isLt le_rfl trA, hp,
                testBit_flipBitNat, flipBitNat_involutive t trA]
              cases ch <;> cases htb : trA.val.testBit t.val <;> simp_all
        · simp [hctrl]
      { toFun := hMap, invFun := hMap, left_inv := hinv, right_inv := hinv }) ]

/-- Phase-flip `QuantumStep` controlled on `ctrl` and output value `true` at leaf transcript. -/
@[expose] noncomputable def oraclePhaseStep {X Y : Type*} (M D : ℕ) (mM : ℕ)
    (ps : Fin M → Protocol X Y Bool) :
    QuantumStep X Y (2 * (M * 2 ^ D)) (2 * (2 ^ mM * 2 ^ D)) :=
  .alice fun _ ↦
    phaseUnitary (fun (a, _ch) ↦
      let (ctrl, j, trA) := (aliceBaseEquiv M (2 ^ D)).symm a
      if ctrl then
        match protoNodeAt (ps j) (prefixNatBits D trA) with
        | .output true => (-1 : ℂ)
        | _ => 1
      else 1)
      (by
        rintro ⟨a, _ch⟩
        dsimp only
        rcases (aliceBaseEquiv M (2 ^ D)).symm a with ⟨ctrl, j, trA⟩
        cases ctrl
        · norm_num
        · dsimp only
          cases protoNodeAt (ps j) (prefixNatBits D trA) with
          | output v => cases v <;> norm_num
          | alice _ _ _ => norm_num
          | bob _ _ _ => norm_num)

/-- Forward uncomputation-free simulation steps for `protocolToPhaseOracleSteps`. -/
@[expose] noncomputable def oracleFwdSteps {X Y : Type*} {M D : ℕ}
    (ps : Fin M → Protocol X Y Bool) :
    List (QuantumStep X Y (2 * (M * 2 ^ D)) (2 * (2 ^ Nat.clog 2 (max 2 M) * 2 ^ D))) :=
  let mM := Nat.clog 2 (max 2 M)
  oracleCtrlXferSteps M D mM ++
    ((List.finRange mM).flatMap (oracleIdxBitSteps M D mM)) ++
    ((List.finRange D).flatMap (oracleRoundSteps mM ps))

/-- Coherently compile any `Fin M`-indexed family of classical protocols `ps` of depth at most `D`
into a reversible phase-flip oracle step list for `qaeProtocol`. -/
@[expose] noncomputable def protocolToPhaseOracleSteps {X Y : Type*} {M D : ℕ}
    (ps : Fin M → Protocol X Y Bool) :
    List (QuantumStep X Y (2 * (M * 2 ^ D)) (2 * (2 ^ Nat.clog 2 (max 2 M) * 2 ^ D))) :=
  let mM := Nat.clog 2 (max 2 M)
  oracleFwdSteps ps ++ [oraclePhaseStep M D mM ps] ++
    (oracleFwdSteps ps).reverse.map quantumStepSymm

theorem protocolToPhaseOracleSteps_length {X Y : Type*} {M D : ℕ}
    (ps : Fin M → Protocol X Y Bool) :
    (protocolToPhaseOracleSteps (D := D) ps).length =
      4 * Nat.clog 2 (max 2 M) + 6 * D + 5 := by
  let mM := Nat.clog 2 (max 2 M)
  have h1 : ((List.finRange mM).flatMap (oracleIdxBitSteps (X := X) (Y := Y) M D mM)).length =
      2 * mM := by
    rw [List.length_flatMap]
    have hm : (List.finRange mM).map
        (fun r ↦ (oracleIdxBitSteps (X := X) (Y := Y) M D mM r).length) =
        List.replicate mM 2 := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      simp [oracleIdxBitSteps]
    rw [hm, List.sum_replicate, smul_eq_mul, mul_comm]
  have h2 : ((List.finRange D).flatMap (oracleRoundSteps mM ps)).length = 3 * D := by
    rw [List.length_flatMap]
    have hm : (List.finRange D).map (fun t ↦ (oracleRoundSteps mM ps t).length) =
        List.replicate D 3 := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      simp [oracleRoundSteps]
    rw [hm, List.sum_replicate, smul_eq_mul, mul_comm]
  have hfwd : (oracleFwdSteps (D := D) ps).length = 2 + 2 * mM + 3 * D := by
    dsimp [oracleFwdSteps]
    rw [List.length_append, List.length_append, h1, h2]
    rfl
  dsimp [protocolToPhaseOracleSteps]
  rw [List.length_append, List.length_append, List.length_map, List.length_reverse,
    List.length_cons, List.length_nil, hfwd]
  ring

private def copyIdxPrefix {mM : ℕ} : ℕ → ℕ → Fin (2 ^ mM)
  | 0, _ => 0
  | r + 1, j =>
    if h : r < mM then
      if j.testBit r then flipBitNat ⟨r, h⟩ (copyIdxPrefix r j) else copyIdxPrefix r j
    else copyIdxPrefix r j

private theorem testBit_copyIdxPrefix {mM : ℕ} (j : ℕ) :
    ∀ r ≤ mM, ∀ s : ℕ,
      (copyIdxPrefix r j : Fin (2 ^ mM)).val.testBit s = (decide (s < r) && j.testBit s) := by
  intro r hr
  induction r with
  | zero => intro s; simp [copyIdxPrefix]
  | succ r ih =>
    intro s
    dsimp [copyIdxPrefix]
    have hrm : r < mM := Nat.lt_of_succ_le hr
    simp only [hrm, ↓reduceDIte]
    split_ifs with hz
    · rw [testBit_flipBitNat, ih (Nat.le_of_lt hr) s]
      by_cases hsr : s = r
      · subst hsr; simp [hz]
      · have hlt : s < r + 1 ↔ s < r := by omega
        simp [hsr, hlt]
    · rw [ih (Nat.le_of_lt hr) s]
      by_cases hsr : s = r
      · subst hsr; simp [hz]
      · have hlt : s < r + 1 ↔ s < r := by omega
        simp [hlt]

private theorem copyIdxPrefix_eq_fin {M mM : ℕ} (hmM : M ≤ 2 ^ mM) (j : Fin M) :
    copyIdxPrefix mM j.val = ⟨j.val, lt_of_lt_of_le j.isLt hmM⟩ := by
  ext
  refine Nat.eq_of_testBit_eq fun s ↦ ?_
  rw [testBit_copyIdxPrefix j.val mM le_rfl s]
  by_cases hs : s < mM
  · simp [hs]
  · have hlt : j.val < 2 ^ mM := lt_of_lt_of_le j.isLt hmM
    have hfalse : j.val.testBit s = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right two_pos (le_of_not_gt hs)))
    simp [hs, hfalse]

private theorem trPrefixNat_succ_eq_flip {X Y o : Type*} {D : ℕ} (p : Protocol X Y o)
    (x : X) (y : Y) (t : Fin D) :
    let hpre : trPrefixNat p x y t.val < 2 ^ D :=
      lt_of_lt_of_le (trPrefixNat_lt p x y t.val)
        (Nat.pow_le_pow_right two_pos (Nat.le_of_lt t.isLt))
    let hsuc : trPrefixNat p x y (t.val + 1) < 2 ^ D :=
      lt_of_lt_of_le (trPrefixNat_lt p x y (t.val + 1)) (Nat.pow_le_pow_right two_pos t.isLt)
    ⟨trPrefixNat p x y (t.val + 1), hsuc⟩ =
      if protoTraceBit x y p t.val then flipBitNat t ⟨trPrefixNat p x y t.val, hpre⟩
      else ⟨trPrefixNat p x y t.val, hpre⟩ := by
  ext
  refine Nat.eq_of_testBit_eq fun s ↦ ?_
  rw [testBit_trPrefixNat]
  cases hbit : protoTraceBit x y p t.val
  · simp only [Bool.false_eq_true, ↓reduceIte, testBit_trPrefixNat]
    by_cases hst : s = t.val
    · subst hst; simp [hbit]
    · have : s < t.val + 1 ↔ s < t.val := by omega
      simp [this]
  · simp only [↓reduceIte, testBit_flipBitNat, testBit_trPrefixNat]
    by_cases hst : s = t.val
    · subst hst; simp [hbit]
    · have : s < t.val + 1 ↔ s < t.val := by omega
      simp [hst, this]

private theorem protoTraceBit_eq_of_step {X Y o : Type*} (p : Protocol X Y o) (x : X) (y : Y)
    (t : ℕ) :
    match protoStepNode x y p t with
    | .alice f _ _ => protoTraceBit x y p t = f x
    | .bob g _ _ => protoTraceBit x y p t = g y
    | .output _ => protoTraceBit x y p t = false := by
  induction t generalizing p with
  | zero =>
    cases p <;> simp [protoStepNode, protoTraceBit]
  | succ t ih =>
    cases p with
    | output v => simp [protoStepNode, protoTraceBit]
    | alice f l r => exact ih (if f x then r else l)
    | bob g l r => exact ih (if g y then r else l)

theorem protocolToPhaseOracleSteps_spec {X Y : Type*} {M D : ℕ} (_hM : 0 < M)
    (ps : Fin M → Protocol X Y Bool) (hD : ∀ j, (ps j).depth ≤ D)
    (x : X) (y : Y) (ctrl : Bool) (j : Fin M) :
    let mM := Nat.clog 2 (max 2 M)
    have hdA₀ : 0 < 2 ^ D := Nat.pow_pos two_pos
    have hdB₀ : 0 < 2 * (2 ^ mM * 2 ^ D) :=
      mul_pos two_pos (mul_pos (Nat.pow_pos two_pos) hdA₀)
    stepsUnitary x y (protocolToPhaseOracleSteps ps)
        (ketBasis (aliceBaseEquiv M (2 ^ D) (ctrl, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩)) =
      (if ctrl = true ∧ (ps j).run x y = true then (-1 : ℂ) else 1) •
        ketBasis (aliceBaseEquiv M (2 ^ D) (ctrl, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩) := by
  intro mM hdA₀ hdB₀
  have hmM_ge : M ≤ 2 ^ mM := (le_max_right 2 M).trans (Nat.le_pow_clog one_lt_two (max 2 M))
  have hmM_pos : 0 < 2 ^ mM := Nat.pow_pos two_pos
  have hj_lt : j.val < 2 ^ mM := lt_of_lt_of_le j.isLt hmM_ge
  let jBFin : Fin (2 ^ mM) := ⟨j.val, hj_lt⟩
  have htr_le : ∀ t ≤ D, trPrefixNat (ps j) x y t < 2 ^ D := fun t ht ↦
    lt_of_lt_of_le (trPrefixNat_lt (ps j) x y t) (Nat.pow_le_pow_right two_pos ht)
  let trEnd : Fin (2 ^ D) :=
    if ctrl then ⟨trPrefixNat (ps j) x y D, htr_le D le_rfl⟩ else ⟨0, hdA₀⟩
  have hfwd_ctrl :
      stepsUnitary x y (oracleCtrlXferSteps M D mM)
          (ketBasis (aliceBaseEquiv M (2 ^ D) (ctrl, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩)) =
        ketBasis (aliceBaseEquiv M (2 ^ D) (ctrl, j, ⟨0, hdA₀⟩), false,
          aliceBaseEquiv (2 ^ mM) (2 ^ D) (ctrl, ⟨0, hmM_pos⟩, ⟨0, hdA₀⟩)) := by
    rw [show (⟨0, hdB₀⟩ : Fin (2 * (2 ^ mM * 2 ^ D))) =
        aliceBaseEquiv (2 ^ mM) (2 ^ D) (false, ⟨0, hmM_pos⟩, ⟨0, hdA₀⟩) from
      (aliceBaseEquiv_zero hmM_pos hdA₀).symm]
    dsimp [oracleCtrlXferSteps]
    rw [stepsUnitary_cons, stepsUnitary_cons, stepsUnitary_nil]
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_refl, id_eq,
      step_aliceOraclePermStep, step_bobOraclePermStep]
    simp
  have hfwd_idx : ∀ r ≤ mM,
      stepsUnitary x y (((List.finRange mM).take r).flatMap (oracleIdxBitSteps M D mM))
          (ketBasis (aliceBaseEquiv M (2 ^ D) (ctrl, j, ⟨0, hdA₀⟩), false,
            aliceBaseEquiv (2 ^ mM) (2 ^ D) (ctrl, ⟨0, hmM_pos⟩, ⟨0, hdA₀⟩))) =
        ketBasis (aliceBaseEquiv M (2 ^ D) (ctrl, j, ⟨0, hdA₀⟩), false,
          aliceBaseEquiv (2 ^ mM) (2 ^ D) (ctrl, copyIdxPrefix r j.val, ⟨0, hdA₀⟩)) := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [take_finRange_succ' mM r hr, List.flatMap_append, List.flatMap_singleton,
        stepsUnitary_append, ih (Nat.le_of_lt hr)]
      dsimp [oracleIdxBitSteps]
      rw [stepsUnitary_cons, stepsUnitary_cons, stepsUnitary_nil]
      simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_refl, id_eq,
        step_aliceOraclePermStep, step_bobOraclePermStep]
      have htb_pre : (copyIdxPrefix r j.val : Fin (2 ^ mM)).val.testBit r = false := by
        rw [testBit_copyIdxPrefix j.val r (Nat.le_of_lt hr) r]; simp
      have hcopy : (copyIdxPrefix (r + 1) j.val : Fin (2 ^ mM)) =
          if j.val.testBit r then flipBitNat ⟨r, hr⟩ (copyIdxPrefix r j.val)
          else copyIdxPrefix r j.val := by
        have hr' : r < mM := hr
        dsimp [copyIdxPrefix]; simp only [hr', ↓reduceDIte]
      rw [hcopy]
      cases hjr : j.val.testBit r
      · simp [htb_pre, hjr]
      · simp [htb_pre, hjr]
  have hfwd_idx_full :
      stepsUnitary x y ((List.finRange mM).flatMap (oracleIdxBitSteps M D mM))
          (ketBasis (aliceBaseEquiv M (2 ^ D) (ctrl, j, ⟨0, hdA₀⟩), false,
            aliceBaseEquiv (2 ^ mM) (2 ^ D) (ctrl, ⟨0, hmM_pos⟩, ⟨0, hdA₀⟩))) =
        ketBasis (aliceBaseEquiv M (2 ^ D) (ctrl, j, ⟨0, hdA₀⟩), false,
          aliceBaseEquiv (2 ^ mM) (2 ^ D) (ctrl, jBFin, ⟨0, hdA₀⟩)) := by
    have h := hfwd_idx mM le_rfl
    rw [List.take_of_length_le (by simp), copyIdxPrefix_eq_fin hmM_ge j] at h
    exact h
  have hfwd_round : ∀ t (ht : t ≤ D),
      stepsUnitary x y (((List.finRange D).take t).flatMap (oracleRoundSteps mM ps))
          (ketBasis (aliceBaseEquiv M (2 ^ D) (ctrl, j, ⟨0, hdA₀⟩), false,
            aliceBaseEquiv (2 ^ mM) (2 ^ D) (ctrl, jBFin, ⟨0, hdA₀⟩))) =
        ketBasis (aliceBaseEquiv M (2 ^ D) (ctrl, j,
            if ctrl then ⟨trPrefixNat (ps j) x y t, htr_le t ht⟩ else ⟨0, hdA₀⟩),
          false,
          aliceBaseEquiv (2 ^ mM) (2 ^ D) (ctrl, jBFin,
            if ctrl then ⟨trPrefixNat (ps j) x y t, htr_le t ht⟩ else ⟨0, hdA₀⟩)) := by
    intro t ht
    induction t with
    | zero => cases ctrl <;> rfl
    | succ t ih =>
      rw [take_finRange_succ' D t ht, List.flatMap_append, List.flatMap_singleton,
        stepsUnitary_append, ih (Nat.le_of_lt ht)]
      dsimp [oracleRoundSteps]
      rw [stepsUnitary_cons, stepsUnitary_cons, stepsUnitary_cons, stepsUnitary_nil]
      simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_refl, id_eq]
      cases ctrl
      · simp [step_aliceOraclePermStep, step_bobOraclePermStep, oracleBobEquiv_apply,
          oracleBobStepMap]
      · simp only [step_aliceOraclePermStep, step_bobOraclePermStep, oracleBobEquiv_apply,
          Equiv.coe_fn_mk]
        dsimp only [oracleBobStepMap]
        have hjt : jBFin.val < M := j.isLt
        have hjfin : (⟨jBFin.val, hjt⟩ : Fin M) = j := Fin.ext rfl
        have hpre_tb : (trPrefixNat (ps j) x y t).testBit t = false := by
          rw [testBit_trPrefixNat]; simp
        have hprefix : prefixNatBits t ⟨trPrefixNat (ps j) x y t, htr_le t (Nat.le_of_lt ht)⟩ =
            trPrefixBits (ps j) x y t :=
          prefixNatBits_trPrefixNat (ps j) x y t (Nat.le_of_lt ht)
        have hnode : protoNodeAt (ps j) (trPrefixBits (ps j) x y t) =
            protoStepNode x y (ps j) t :=
          protoNodeAt_trPrefixBits (ps j) x y t
        have htr_bit := protoTraceBit_eq_of_step (ps j) x y t
        have hsuc_eq := trPrefixNat_succ_eq_flip (ps j) x y ⟨t, ht⟩
        simp only [↓reduceIte, hjt, ↓reduceDIte, hjfin, hprefix, hnode]
        cases hp : protoStepNode x y (ps j) t with
        | output v =>
          rw [hp] at htr_bit
          simp [htr_bit] at hsuc_eq
          simp [hprefix, hnode, hp, hsuc_eq]
        | alice f l r =>
          rw [hp] at htr_bit
          cases hfx : f x
          · simp [htr_bit, hfx] at hsuc_eq
            simp [hprefix, hnode, hp, hfx, hpre_tb, hsuc_eq]
          · have hpre_flip : prefixNatBits t
                (flipBitNat ⟨t, ht⟩ ⟨trPrefixNat (ps j) x y t, htr_le t (Nat.le_of_lt ht)⟩) =
                trPrefixBits (ps j) x y t := by
              rw [prefixNatBits_flipBitNat_of_le ht le_rfl, hprefix]
            simp [htr_bit, hfx] at hsuc_eq
            simp [hpre_tb, hpre_flip, hnode, hp, hfx, hsuc_eq]
        | bob g l r =>
          rw [hp] at htr_bit
          cases hgy : g y
          · simp [htr_bit, hgy] at hsuc_eq
            simp [hprefix, hnode, hp, hgy, hpre_tb, hsuc_eq]
          · simp [htr_bit, hgy] at hsuc_eq
            simp [hprefix, hnode, hp, hgy, hpre_tb, hsuc_eq]
  have hfwd_all :
      stepsUnitary x y (oracleFwdSteps ps)
          (ketBasis (aliceBaseEquiv M (2 ^ D) (ctrl, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩)) =
        ketBasis (aliceBaseEquiv M (2 ^ D) (ctrl, j, trEnd), false,
          aliceBaseEquiv (2 ^ mM) (2 ^ D) (ctrl, jBFin, trEnd)) := by
    change stepsUnitary x y
        (oracleCtrlXferSteps M D mM ++
          ((List.finRange mM).flatMap (oracleIdxBitSteps M D mM)) ++
          ((List.finRange D).flatMap (oracleRoundSteps mM ps)))
        (ketBasis (aliceBaseEquiv M (2 ^ D) (ctrl, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩)) = _
    rw [stepsUnitary_append, stepsUnitary_append, hfwd_ctrl, hfwd_idx_full]
    have h := hfwd_round D le_rfl
    rw [List.take_of_length_le (by simp)] at h
    exact h
  have hphase :
      stepsUnitary x y [oraclePhaseStep M D mM ps]
          (ketBasis (aliceBaseEquiv M (2 ^ D) (ctrl, j, trEnd), false,
            aliceBaseEquiv (2 ^ mM) (2 ^ D) (ctrl, jBFin, trEnd))) =
        (if ctrl = true ∧ (ps j).run x y = true then (-1 : ℂ) else 1) •
          ketBasis (aliceBaseEquiv M (2 ^ D) (ctrl, j, trEnd), false,
            aliceBaseEquiv (2 ^ mM) (2 ^ D) (ctrl, jBFin, trEnd)) := by
    rw [stepsUnitary_cons, stepsUnitary_nil, LinearIsometryEquiv.trans_refl]
    ext ⟨a', ch', b'⟩
    have hlhs : (stepEquiv x y (oraclePhaseStep M D mM ps)
        (ketBasis (aliceBaseEquiv M (2 ^ D) (ctrl, j, trEnd), false,
          aliceBaseEquiv (2 ^ mM) (2 ^ D) (ctrl, jBFin, trEnd)))).ofLp (a', ch', b') =
        (let (c', j', trA') := (aliceBaseEquiv M (2 ^ D)).symm a'
        if c' then
          match protoNodeAt (ps j') (prefixNatBits D trA') with
          | .output true => (-1 : ℂ)
          | _ => 1
        else 1) *
          (ketBasis (aliceBaseEquiv M (2 ^ D) (ctrl, j, trEnd), false,
            aliceBaseEquiv (2 ^ mM) (2 ^ D) (ctrl, jBFin, trEnd))).ofLp (a', ch', b') := rfl
    change (stepEquiv x y (oraclePhaseStep M D mM ps) _).ofLp (a', ch', b') = _
    rw [hlhs]
    simp only [PiLp.smul_apply, smul_eq_mul, ketBasis_apply, Prod.mk.injEq]
    by_cases heq : a' = aliceBaseEquiv M (2 ^ D) (ctrl, j, trEnd) ∧ ch' = false ∧
        b' = aliceBaseEquiv (2 ^ mM) (2 ^ D) (ctrl, jBFin, trEnd)
    · rcases heq with ⟨ha, hch, hb⟩
      subst ha hch hb
      rw [Equiv.symm_apply_apply]
      dsimp only
      cases ctrl
      · simp
      · have hrun : protoNodeAt (ps j) (prefixNatBits D trEnd) = .output ((ps j).run x y) := by
          dsimp [trEnd]
          rw [prefixNatBits_trPrefixNat (ps j) x y D le_rfl,
            protoNodeAt_trPrefixBits, protoStepNode_run_eq (ps j) x y D (hD j)]
        cases hres : (ps j).run x y <;> simp [hrun, hres]
    · simp [heq]
  rw [protocolToPhaseOracleSteps, stepsUnitary_append, stepsUnitary_append, hfwd_all, hphase,
    map_smul, ← hfwd_all, stepsUnitary_reverse_symm]

end Papers.lipics_stacs_2024_39
