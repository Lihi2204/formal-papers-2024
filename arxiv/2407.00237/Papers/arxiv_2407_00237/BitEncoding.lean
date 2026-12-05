module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Chauhan, Samir Datta, Chetan Gupta,
   Vimal Raj Sharma, "The Even-Path Problem in Directed Single-Crossing-Minor-Free Graphs",
   arXiv:2407.00237, https://arxiv.org/abs/2407.00237. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00237.SymmetryGroup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Lossless 12-Bit Encoding of 3-Terminal Parity Configurations

This module defines the lossless 12-bit encoding `(dirCode P, viaCode P) ∈ Fin 4096 × Fin 4096`
of 3-terminal parity configurations together with pure-`Nat` bit-level mirrors of the `Sym96`
action (`actBits`), algebraic validity (`isAlgValidBits`), allowed via masks (`allowedViaMask`),
and repaired closures (`closureRepairedBits`), proving exact equivalence with `ParityConfig`.

## Main definitions

* `Papers.arxiv_2407_00237.dirCode`, `Papers.arxiv_2407_00237.viaCode`: 12-bit encodings.
* `Papers.arxiv_2407_00237.actBits`, `Papers.arxiv_2407_00237.isAlgValidBits`,
  `Papers.arxiv_2407_00237.allowedViaMask`, `Papers.arxiv_2407_00237.closureRepairedBits`.

## Main results

* `Papers.arxiv_2407_00237.eq_of_codes_eq`: injectivity of `(dirCode, viaCode)`.
* `Papers.arxiv_2407_00237.dirCode_actConfig`, `Papers.arxiv_2407_00237.viaCode_actConfig`.
* `Papers.arxiv_2407_00237.isAlgValidBits_of_isAlgebraicallyValid`,
  `Papers.arxiv_2407_00237.closureRepairedBits_eq`.
-/

public section

namespace Papers.arxiv_2407_00237

open SimpleGraph

section BitEncoding

/-- Index `0..5` for off-diagonal ordered pairs `(i, j)` of `Fin 3`. -/
@[expose] def pairIdx (i j : Fin 3) : ℕ :=
  match i, j with
  | 0, 1 => 0
  | 0, 2 => 1
  | 1, 0 => 2
  | 1, 2 => 3
  | 2, 0 => 4
  | 2, 1 => 5
  | _, _ => 0

/-- Bit offset `0` for `0 : ZMod 2` and `1` for `1 : ZMod 2`. -/
@[expose] def parityBit (p : ZMod 2) : ℕ :=
  if p = 0 then 0 else 1

theorem parityBit_zero : parityBit 0 = 0 := rfl

theorem parityBit_one : parityBit 1 = 1 := by decide

/-- Bit position `0..11` for `(i, j, p)`. -/
@[expose] def bitPos (i j : Fin 3) (p : ZMod 2) : ℕ :=
  2 * pairIdx i j + parityBit p

/-- Single-bit mask helper. -/
@[expose] def encodeBit (b : Bool) (pos : ℕ) : ℕ :=
  if b then 1 <<< pos else 0

/-- Pack a 12-bit Boolean table indexed by off-diagonal `(i, j) : Fin 3 × Fin 3` and `p : ZMod 2`
into a natural number `< 4096`. -/
@[expose] def packBits (f : Fin 3 → Fin 3 → ZMod 2 → Bool) : ℕ :=
  encodeBit (f 0 1 0) 0 ||| encodeBit (f 0 1 1) 1 |||
  encodeBit (f 0 2 0) 2 ||| encodeBit (f 0 2 1) 3 |||
  encodeBit (f 1 0 0) 4 ||| encodeBit (f 1 0 1) 5 |||
  encodeBit (f 1 2 0) 6 ||| encodeBit (f 1 2 1) 7 |||
  encodeBit (f 2 0 0) 8 ||| encodeBit (f 2 0 1) 9 |||
  encodeBit (f 2 1 0) 10 ||| encodeBit (f 2 1 1) 11

/-- 12-bit encoding of `P.dir`. -/
@[expose] def dirCode (P : ParityConfig) : ℕ :=
  packBits (fun i j p ↦ decide (p ∈ P.dir i j))

theorem dirCode_eq_packBits (P : ParityConfig) :
    dirCode P = packBits (fun i j p ↦ decide (p ∈ P.dir i j)) := rfl

/-- 12-bit encoding of `P.via` (with `k = thirdFin3 i j`). -/
@[expose] def viaCode (P : ParityConfig) : ℕ :=
  packBits (fun i j p ↦ decide (p ∈ P.via i (thirdFin3 i j) j))

theorem viaCode_eq_packBits (P : ParityConfig) :
    viaCode P = packBits (fun i j p ↦ decide (p ∈ P.via i (thirdFin3 i j) j)) := rfl

/-- Bit test on `1 <<< pos`. -/
theorem testBit_one_shift (pos k : ℕ) : (1 <<< pos).testBit k = decide (pos = k) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : k < pos
  · have hne : pos ≠ k := by omega
    have hge : ¬ pos ≤ k := by omega
    simp [hge, hne]
  · have hge : pos ≤ k := Nat.le_of_not_lt h
    simp only [hge, decide_true, Bool.true_and]
    by_cases heq : pos = k
    · subst heq; simp
    · have hpos : k - pos ≠ 0 := by omega
      have htb : Nat.testBit 1 (k - pos) = false := by
        cases hkp : k - pos with
        | zero => exact absurd hkp hpos
        | succ m => simp [Nat.testBit_succ]
      simp [heq, htb]

/-- Any bit at index `k` of a natural number `< 2 ^ k` is `false`. -/
private theorem testBit_eq_false_of_lt_two_pow {x k : ℕ} (h : x < 2 ^ k) :
    x.testBit k = false := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

private lemma testBit_encodeBit (b : Bool) (pos k : ℕ) :
    (encodeBit b pos).testBit k = (b && decide (pos = k)) := by
  cases b with
  | false => simp [encodeBit]
  | true => simpa [encodeBit] using testBit_one_shift pos k

/-- Bit test on `packBits` at off-diagonal positions. -/
theorem testBit_packBits (f : Fin 3 → Fin 3 → ZMod 2 → Bool)
    {i j : Fin 3} (hij : i ≠ j) (p : ZMod 2) :
    (packBits f).testBit (bitPos i j p) = f i j p := by
  have hp0 : parityBit (0 : ZMod 2) = 0 := rfl
  have hp1 : parityBit (1 : ZMod 2) = 1 := by decide
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · rcases zmod2_cases p with rfl | rfl <;>
      (simp only [packBits, bitPos, pairIdx, hp0, hp1, Nat.testBit_or, testBit_encodeBit]; simp)
  · rcases zmod2_cases p with rfl | rfl <;>
      (simp only [packBits, bitPos, pairIdx, hp0, hp1, Nat.testBit_or, testBit_encodeBit]; simp)
  · rcases zmod2_cases p with rfl | rfl <;>
      (simp only [packBits, bitPos, pairIdx, hp0, hp1, Nat.testBit_or, testBit_encodeBit]; simp)
  · exact absurd rfl hij
  · rcases zmod2_cases p with rfl | rfl <;>
      (simp only [packBits, bitPos, pairIdx, hp0, hp1, Nat.testBit_or, testBit_encodeBit]; simp)
  · rcases zmod2_cases p with rfl | rfl <;>
      (simp only [packBits, bitPos, pairIdx, hp0, hp1, Nat.testBit_or, testBit_encodeBit]; simp)
  · rcases zmod2_cases p with rfl | rfl <;>
      (simp only [packBits, bitPos, pairIdx, hp0, hp1, Nat.testBit_or, testBit_encodeBit]; simp)
  · exact absurd rfl hij

/-- `packBits` depends only on off-diagonal `(i, j)`. -/
theorem packBits_eq_of_offDiag {f g : Fin 3 → Fin 3 → ZMod 2 → Bool}
    (h : ∀ i j, i ≠ j → ∀ p, f i j p = g i j p) : packBits f = packBits g := by
  simp only [packBits]
  rw [h 0 1 (by decide) 0, h 0 1 (by decide) 1,
      h 0 2 (by decide) 0, h 0 2 (by decide) 1,
      h 1 0 (by decide) 0, h 1 0 (by decide) 1,
      h 1 2 (by decide) 0, h 1 2 (by decide) 1,
      h 2 0 (by decide) 0, h 2 0 (by decide) 1,
      h 2 1 (by decide) 0, h 2 1 (by decide) 1]

private lemma encodeBit_lt (b : Bool) {pos : ℕ} (hp : pos < 12) : encodeBit b pos < 2 ^ 12 := by
  cases b with
  | false => simp [encodeBit]
  | true =>
    simp only [encodeBit, ↓reduceIte, Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) hp

private lemma packBits_lt (f : Fin 3 → Fin 3 → ZMod 2 → Bool) : packBits f < 4096 := by
  change packBits f < 2 ^ 12
  simp only [packBits]
  repeat' apply Nat.or_lt_two_pow
  all_goals exact encodeBit_lt _ (by decide)

/-- Every `dirCode P` is strictly less than `4096`. -/
theorem dirCode_lt (P : ParityConfig) : dirCode P < 4096 := packBits_lt _

/-- Every `viaCode P` is strictly less than `4096`. -/
theorem viaCode_lt (P : ParityConfig) : viaCode P < 4096 := packBits_lt _

/-- `dirCode` and `viaCode` uniquely determine a `ParityConfig`. -/
theorem eq_of_codes_eq {P Q : ParityConfig} (hd : dirCode P = dirCode Q)
    (hv : viaCode P = viaCode Q) : P = Q := by
  refine ParityConfig.ext ?_ ?_
  · funext i j; ext p
    by_cases hij : i = j
    · subst hij; simp [P.dir_diag, Q.dir_diag]
    · have h := congrArg (fun x ↦ x.testBit (bitPos i j p)) hd
      simp only [dirCode, testBit_packBits _ hij p, decide_eq_decide] at h
      exact h
  · funext i k j; ext p
    by_cases hnd : i = j ∨ i = k ∨ j = k
    · simp [P.via_non_distinct i k j hnd, Q.via_non_distinct i k j hnd]
    · push Not at hnd
      have hk : k = thirdFin3 i j := by
        fin_cases i <;> fin_cases k <;> fin_cases j <;> simp_all [thirdFin3_eq_ite]
      subst hk
      have h := congrArg (fun x ↦ x.testBit (bitPos i j p)) hv
      simp only [viaCode, testBit_packBits _ hnd.1 p, decide_eq_decide] at h
      exact h

/-- `ParityConfig` is finite (embeds into `Fin 4096 × Fin 4096`). -/
instance : Finite ParityConfig :=
  Finite.of_injective (fun P : ParityConfig ↦
      ((⟨dirCode P, dirCode_lt P⟩ : Fin 4096), (⟨viaCode P, viaCode_lt P⟩ : Fin 4096)))
    (fun _ _ h ↦ eq_of_codes_eq (congrArg (fun t ↦ t.1.val) h) (congrArg (fun t ↦ t.2.val) h))

/-- Pure-`Nat` permutation action on `{0, 1, 2}` matching `permOfNat`. -/
@[expose] def permNat (k i : ℕ) : ℕ :=
  match k % 6, i with
  | 0, x => x
  | 1, 0 => 0 | 1, 1 => 2 | 1, _ => 1
  | 2, 0 => 1 | 2, 1 => 0 | 2, _ => 2
  | 3, 0 => 1 | 3, 1 => 2 | 3, _ => 0
  | 4, 0 => 2 | 4, 1 => 0 | 4, _ => 1
  | _, 0 => 2 | _, 1 => 1 | _, _ => 0

/-- Pure-`Nat` pair index matching `pairIdx`. -/
@[expose] def pairIdxNat (i j : ℕ) : ℕ :=
  match i, j with
  | 0, 1 => 0 | 0, 2 => 1 | 1, 0 => 2
  | 1, 2 => 3 | 2, 0 => 4 | 2, 1 => 5
  | _, _ => 0

/-- Pure-`Nat` bit-level `Sym96` action on a 12-bit code (`dir` or `via`). -/
@[expose] def actBits (sidx b : ℕ) : ℕ :=
  let pk := sidx / 16
  let rev := ((sidx / 8) % 2) == 1
  let g0 := (sidx / 4) % 2
  let g1 := (sidx / 2) % 2
  let g2 := sidx % 2
  let g (i : ℕ) : ℕ := match i with | 0 => g0 | 1 => g1 | _ => g2
  let get (i j p : ℕ) : Bool :=
    let oi := if rev then permNat pk j else permNat pk i
    let oj := if rev then permNat pk i else permNat pk j
    let op := (p + g i + g j) % 2
    b.testBit (2 * pairIdxNat oi oj + op)
  encodeBit (get 0 1 0) 0 ||| encodeBit (get 0 1 1) 1 |||
  encodeBit (get 0 2 0) 2 ||| encodeBit (get 0 2 1) 3 |||
  encodeBit (get 1 0 0) 4 ||| encodeBit (get 1 0 1) 5 |||
  encodeBit (get 1 2 0) 6 ||| encodeBit (get 1 2 1) 7 |||
  encodeBit (get 2 0 0) 8 ||| encodeBit (get 2 0 1) 9 |||
  encodeBit (get 2 1 0) 10 ||| encodeBit (get 2 1 1) 11

private lemma actBits_eq_packBits (sidx b : ℕ) :
    actBits sidx b =
      packBits (fun i j p ↦
        let s := symOfNat sidx
        let oi := if s.rev then s.perm j else s.perm i
        let oj := if s.rev then s.perm i else s.perm j
        b.testBit (bitPos oi oj (p + s.gauge i + s.gauge j))) := by
  have hperm : ∀ (k : Fin 6) (i : Fin 3), permNat k.val i.val = (permOfNat k.val i).val := by
    decide
  have hmod : ∀ (idx : ℕ) (i : Fin 3), permNat (idx / 16) i.val = ((symOfNat idx).perm i).val := by
    intro idx i
    have h1 : permNat (idx / 16) i.val = permNat ((idx / 16) % 6) i.val := by
      simp [permNat]
    have h2 : (symOfNat idx).perm = permOfNat ((idx / 16) % 6) := by
      rw [symOfNat_perm, permOfNat_mod]
    rw [h1, h2]
    exact hperm ⟨(idx / 16) % 6, Nat.mod_lt _ (by decide)⟩ i
  have hbit : ∀ (i j : Fin 3) (p : ZMod 2),
      let pk := sidx / 16
      let rev := ((sidx / 8) % 2) == 1
      let g : ℕ → ℕ := fun x ↦ match x with
        | 0 => (sidx / 4) % 2 | 1 => (sidx / 2) % 2 | _ => sidx % 2
      let oi := if rev then permNat pk j.val else permNat pk i.val
      let oj := if rev then permNat pk i.val else permNat pk j.val
      let op := (parityBit p + g i.val + g j.val) % 2
      let s := symOfNat sidx
      let oi' := if s.rev then s.perm j else s.perm i
      let oj' := if s.rev then s.perm i else s.perm j
      2 * pairIdxNat oi oj + op = bitPos oi' oj' (p + s.gauge i + s.gauge j) := by
    intro i j p
    have hpi := hmod sidx i
    have hpj := hmod sidx j
    have hpair : ∀ (a b : Fin 3), pairIdxNat a.val b.val = pairIdx a b := by decide
    have hrev : (((sidx / 8) % 2) == 1) = (symOfNat sidx).rev := rfl
    have hmod2 : ∀ m : ℕ, m % 2 = parityBit (if (m % 2 == 1) then (1 : ZMod 2) else 0) := by
      intro m
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;>
        simp [h, parityBit, show ¬ ((1 : ZMod 2) = 0) by decide]
    have hgi : (match i.val with | 0 => (sidx / 4) % 2 | 1 => (sidx / 2) % 2 | _ => sidx % 2) =
        parityBit ((symOfNat sidx).gauge i) := by
      fin_cases i <;> exact hmod2 _
    have hgj : (match j.val with | 0 => (sidx / 4) % 2 | 1 => (sidx / 2) % 2 | _ => sidx % 2) =
        parityBit ((symOfNat sidx).gauge j) := by
      fin_cases j <;> exact hmod2 _
    have hop : ∀ a b c : ZMod 2,
        (parityBit a + parityBit b + parityBit c) % 2 = parityBit (a + b + c) := by
      decide
    dsimp only
    rw [hpi, hpj, hrev, hgi, hgj, hop p ((symOfNat sidx).gauge i) ((symOfNat sidx).gauge j)]
    cases (symOfNat sidx).rev <;> simp only [Bool.false_eq_true, ↓reduceIte, bitPos, hpair]
  simp only [actBits, packBits]
  have h010 := congrArg (fun x ↦ encodeBit (b.testBit x) 0) (hbit 0 1 0)
  have h011 := congrArg (fun x ↦ encodeBit (b.testBit x) 1) (hbit 0 1 1)
  have h020 := congrArg (fun x ↦ encodeBit (b.testBit x) 2) (hbit 0 2 0)
  have h021 := congrArg (fun x ↦ encodeBit (b.testBit x) 3) (hbit 0 2 1)
  have h100 := congrArg (fun x ↦ encodeBit (b.testBit x) 4) (hbit 1 0 0)
  have h101 := congrArg (fun x ↦ encodeBit (b.testBit x) 5) (hbit 1 0 1)
  have h120 := congrArg (fun x ↦ encodeBit (b.testBit x) 6) (hbit 1 2 0)
  have h121 := congrArg (fun x ↦ encodeBit (b.testBit x) 7) (hbit 1 2 1)
  have h200 := congrArg (fun x ↦ encodeBit (b.testBit x) 8) (hbit 2 0 0)
  have h201 := congrArg (fun x ↦ encodeBit (b.testBit x) 9) (hbit 2 0 1)
  have h210 := congrArg (fun x ↦ encodeBit (b.testBit x) 10) (hbit 2 1 0)
  have h211 := congrArg (fun x ↦ encodeBit (b.testBit x) 11) (hbit 2 1 1)
  have h0v : (0 : Fin 3).val = 0 := rfl
  have h1v : (1 : Fin 3).val = 1 := rfl
  have h2v : (2 : Fin 3).val = 2 := rfl
  have hp0 : parityBit (0 : ZMod 2) = 0 := rfl
  have hp1 : parityBit (1 : ZMod 2) = 1 := by decide
  simp only [h0v, h1v, h2v, hp0, hp1]
    at h010 h011 h020 h021 h100 h101 h120 h121 h200 h201 h210 h211
  rw [h010, h011, h020, h021, h100, h101, h120, h121, h200, h201, h210, h211]

/-- `actBits` matches `actConfig` on `dirCode`. -/
theorem dirCode_actConfig (sidx : ℕ) (P : ParityConfig) :
    dirCode (actConfig (symOfNat sidx) P) = actBits sidx (dirCode P) := by
  rw [actBits_eq_packBits]
  refine packBits_eq_of_offDiag (fun i j hij p ↦ ?_)
  set s := symOfNat sidx
  have hne : (if s.rev then s.perm j else s.perm i) ≠ (if s.rev then s.perm i else s.perm j) := by
    cases s.rev <;> simp [s.perm.injective.ne hij, s.perm.injective.ne (Ne.symm hij)]
  dsimp only [dirCode]
  rw [testBit_packBits _ hne, decide_eq_decide]
  exact mem_actConfig_dir s P i j p

/-- `actBits` matches `actConfig` on `viaCode`. -/
theorem viaCode_actConfig (sidx : ℕ) (P : ParityConfig) :
    viaCode (actConfig (symOfNat sidx) P) = actBits sidx (viaCode P) := by
  rw [actBits_eq_packBits]
  refine packBits_eq_of_offDiag (fun i j hij p ↦ ?_)
  set s := symOfNat sidx
  have hne : (if s.rev then s.perm j else s.perm i) ≠ (if s.rev then s.perm i else s.perm j) := by
    cases s.rev <;> simp [s.perm.injective.ne hij, s.perm.injective.ne (Ne.symm hij)]
  have hthird : thirdFin3 (if s.rev then s.perm j else s.perm i)
      (if s.rev then s.perm i else s.perm j) = s.perm (thirdFin3 i j) := by
    have h1 := thirdFin3_ne hij
    have h4 : s.perm (thirdFin3 i j) ≠ (if s.rev then s.perm j else s.perm i) ∧
        s.perm (thirdFin3 i j) ≠ (if s.rev then s.perm i else s.perm j) := by
      cases s.rev <;> simp [s.perm.injective.ne h1.1, s.perm.injective.ne h1.2]
    generalize (if s.rev then s.perm j else s.perm i) = a at hne h4 ⊢
    generalize (if s.rev then s.perm i else s.perm j) = b at hne h4 ⊢
    generalize s.perm (thirdFin3 i j) = c at h4 ⊢
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [thirdFin3_eq_ite]
  dsimp only [viaCode]
  rw [testBit_packBits _ hne, hthird, decide_eq_decide]
  exact mem_actConfig_via s P i (thirdFin3 i j) j p

/-- The 6 ordered triples `(i, j, k)` of distinct elements of `Fin 3` as `(i, j, k) : ℕ × ℕ × ℕ`. -/
@[expose] def sixTriplesNat : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

/-- Bit-level bad-pair test for distinct `(i, j, k)` and `(x, y) ∈ {0, 1}²`. -/
@[expose] def isBadPairBits (d v i j k x y : ℕ) : Bool :=
  d.testBit (2 * pairIdxNat i j + x) &&
  d.testBit (2 * pairIdxNat j k + y) &&
  !(d.testBit (2 * pairIdxNat i k + ((x + y) % 2))) &&
  !(v.testBit (2 * pairIdxNat i k + ((x + y) % 2)))

/-- Bit-level algebraic validity test matching `IsAlgebraicallyValid`. -/
@[expose] def isAlgValidBits (d v : ℕ) : Bool :=
  ((d &&& v) == 0) &&
  sixTriplesNat.all (fun t ↦
    let i := t.1; let k := t.2.1; let j := t.2.2
    let p0 := !(v.testBit (2 * pairIdxNat i j)) ||
      (d.testBit (2 * pairIdxNat i k) && d.testBit (2 * pairIdxNat k j)) ||
      (d.testBit (2 * pairIdxNat i k + 1) && d.testBit (2 * pairIdxNat k j + 1))
    let p1 := !(v.testBit (2 * pairIdxNat i j + 1)) ||
      (d.testBit (2 * pairIdxNat i k) && d.testBit (2 * pairIdxNat k j + 1)) ||
      (d.testBit (2 * pairIdxNat i k + 1) && d.testBit (2 * pairIdxNat k j))
    let b00 := !(isBadPairBits d v i k j 0 0) || d.testBit (2 * pairIdxNat i j + 1)
    let b01 := !(isBadPairBits d v i k j 0 1) || d.testBit (2 * pairIdxNat i j)
    let b10 := !(isBadPairBits d v i k j 1 0) || d.testBit (2 * pairIdxNat i j)
    let b11 := !(isBadPairBits d v i k j 1 1) || d.testBit (2 * pairIdxNat i j + 1)
    p0 && p1 && b00 && b01 && b10 && b11)

/-- Bitmask of all `via` bits allowed by a given `dir` code `d` (disjoint from `d` and factorable
as `dir(i, k) ⊞ dir(k, j)`). -/
@[expose] def allowedViaMask (d : ℕ) : ℕ :=
  let ok (i k j p : ℕ) : Bool :=
    !(d.testBit (2 * pairIdxNat i j + p)) &&
    ((d.testBit (2 * pairIdxNat i k) && d.testBit (2 * pairIdxNat k j + p)) ||
     (d.testBit (2 * pairIdxNat i k + 1) && d.testBit (2 * pairIdxNat k j + (1 - p))))
  encodeBit (ok 0 2 1 0) 0 ||| encodeBit (ok 0 2 1 1) 1 |||
  encodeBit (ok 0 1 2 0) 2 ||| encodeBit (ok 0 1 2 1) 3 |||
  encodeBit (ok 1 2 0 0) 4 ||| encodeBit (ok 1 2 0 1) 5 |||
  encodeBit (ok 1 0 2 0) 6 ||| encodeBit (ok 1 0 2 1) 7 |||
  encodeBit (ok 2 1 0 0) 8 ||| encodeBit (ok 2 1 0 1) 9 |||
  encodeBit (ok 2 0 1 0) 10 ||| encodeBit (ok 2 0 1 1) 11

/-- Bit-level `closureRepaired` computation matching `closureRepaired` on `(dirCode, viaCode)`. -/
@[expose] def closureRepairedBits (d v : ℕ) : ℕ × ℕ :=
  let dir1Bit (i j p : ℕ) : Bool :=
    let k := 3 - i - j
    (d.testBit (2 * pairIdxNat i j + p) &&
      (isBadPairBits d v i j k p 0 || isBadPairBits d v i j k p 1 ||
       isBadPairBits d v k i j 0 p || isBadPairBits d v k i j 1 p)) ||
    (isBadPairBits d v i k j 0 0 && (p == 1)) ||
    (isBadPairBits d v i k j 0 1 && (p == 0)) ||
    (isBadPairBits d v i k j 1 0 && (p == 0)) ||
    (isBadPairBits d v i k j 1 1 && (p == 1))
  let d1 : ℕ :=
    encodeBit (dir1Bit 0 1 0) 0 ||| encodeBit (dir1Bit 0 1 1) 1 |||
    encodeBit (dir1Bit 0 2 0) 2 ||| encodeBit (dir1Bit 0 2 1) 3 |||
    encodeBit (dir1Bit 1 0 0) 4 ||| encodeBit (dir1Bit 1 0 1) 5 |||
    encodeBit (dir1Bit 1 2 0) 6 ||| encodeBit (dir1Bit 1 2 1) 7 |||
    encodeBit (dir1Bit 2 0 0) 8 ||| encodeBit (dir1Bit 2 0 1) 9 |||
    encodeBit (dir1Bit 2 1 0) 10 ||| encodeBit (dir1Bit 2 1 1) 11
  let via1Bit (i k p : ℕ) : Bool :=
    let j := 3 - i - k
    !(d1.testBit (2 * pairIdxNat i k + p)) &&
    ((d1.testBit (2 * pairIdxNat i j) && d1.testBit (2 * pairIdxNat j k + p) &&
        !(isBadPairBits d v i j k 0 p)) ||
     (d1.testBit (2 * pairIdxNat i j + 1) && d1.testBit (2 * pairIdxNat j k + (1 - p)) &&
        !(isBadPairBits d v i j k 1 (1 - p))))
  let v1 : ℕ :=
    encodeBit (via1Bit 0 1 0) 0 ||| encodeBit (via1Bit 0 1 1) 1 |||
    encodeBit (via1Bit 0 2 0) 2 ||| encodeBit (via1Bit 0 2 1) 3 |||
    encodeBit (via1Bit 1 0 0) 4 ||| encodeBit (via1Bit 1 0 1) 5 |||
    encodeBit (via1Bit 1 2 0) 6 ||| encodeBit (via1Bit 1 2 1) 7 |||
    encodeBit (via1Bit 2 0 0) 8 ||| encodeBit (via1Bit 2 0 1) 9 |||
    encodeBit (via1Bit 2 1 0) 10 ||| encodeBit (via1Bit 2 1 1) 11
  (d1, v1)

private lemma isBadPairBits_eq (P : ParityConfig) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (x y : ZMod 2) :
    isBadPairBits (dirCode P) (viaCode P) i.val j.val k.val (parityBit x) (parityBit y) =
      decide (IsBadPair P i j k x y) := by
  have hj_third : thirdFin3 i k = j := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [thirdFin3_eq_ite]
  have hpair : ∀ a b : Fin 3, pairIdxNat a.val b.val = pairIdx a b := by decide
  have hxy : (parityBit x + parityBit y) % 2 = parityBit (x + y) := by
    revert x y; decide
  simp only [isBadPairBits, hpair, hxy]
  change ((dirCode P).testBit (bitPos i j x) && (dirCode P).testBit (bitPos j k y) &&
    !(dirCode P).testBit (bitPos i k (x + y)) &&
    !(viaCode P).testBit (bitPos i k (x + y))) = decide (IsBadPair P i j k x y)
  simp only [dirCode, viaCode, testBit_packBits _ hij, testBit_packBits _ hjk,
    testBit_packBits _ hik, hj_third, isBadPair_iff]
  by_cases h1 : x ∈ P.dir i j <;> by_cases h2 : y ∈ P.dir j k <;>
    by_cases h3 : x + y ∈ P.dir i k <;> by_cases h4 : x + y ∈ P.via i j k <;>
    simp [h1, h2, h3, h4, hij, hjk, hik]

/-- Every algebraically valid `ParityConfig` satisfies `isAlgValidBits` and `allowedViaMask`. -/
theorem isAlgValidBits_of_isAlgebraicallyValid {P : ParityConfig}
    (hP : IsAlgebraicallyValid P) :
    isAlgValidBits (dirCode P) (viaCode P) = true ∧
    ∀ k : ℕ, (viaCode P).testBit k = true → (allowedViaMask (dirCode P)).testBit k = true := by
  have hpair : ∀ a b : Fin 3, pairIdxNat a.val b.val = pairIdx a b := by decide
  have hdv0 : (dirCode P &&& viaCode P) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hk : k < 12
    · have hex : ∃ i j : Fin 3, ∃ p : ZMod 2, i ≠ j ∧ bitPos i j p = k := by
        interval_cases k
        · exact ⟨0, 1, 0, by decide, rfl⟩
        · exact ⟨0, 1, 1, by decide, rfl⟩
        · exact ⟨0, 2, 0, by decide, rfl⟩
        · exact ⟨0, 2, 1, by decide, rfl⟩
        · exact ⟨1, 0, 0, by decide, rfl⟩
        · exact ⟨1, 0, 1, by decide, rfl⟩
        · exact ⟨1, 2, 0, by decide, rfl⟩
        · exact ⟨1, 2, 1, by decide, rfl⟩
        · exact ⟨2, 0, 0, by decide, rfl⟩
        · exact ⟨2, 0, 1, by decide, rfl⟩
        · exact ⟨2, 1, 0, by decide, rfl⟩
        · exact ⟨2, 1, 1, by decide, rfl⟩
      obtain ⟨i, j, p, hij, rfl⟩ := hex
      simp only [dirCode, viaCode, testBit_packBits _ hij]
      by_cases hd : p ∈ P.dir i j
      · have hnv : p ∉ P.via i (thirdFin3 i j) j :=
          Finset.disjoint_right.mp (hP.1 i (thirdFin3 i j) j hij
            (thirdFin3_ne hij).1.symm (thirdFin3_ne hij).2.symm) hd
        simp [hd, hnv]
      · simp [hd]
    · have hge : 12 ≤ k := Nat.le_of_not_lt hk
      have hd0 : (dirCode P).testBit k = false := by
        apply testBit_eq_false_of_lt_two_pow
        exact lt_of_lt_of_le (dirCode_lt P) (Nat.pow_le_pow_right (show 0 < 2 by decide) hge)
      simp [hd0]
  have htriple : ∀ i k j : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      let d := dirCode P; let v := viaCode P
      ((!(v.testBit (2 * pairIdxNat i.val j.val)) ||
        (d.testBit (2 * pairIdxNat i.val k.val) && d.testBit (2 * pairIdxNat k.val j.val)) ||
        (d.testBit (2 * pairIdxNat i.val k.val + 1) &&
          d.testBit (2 * pairIdxNat k.val j.val + 1))) &&
      (!(v.testBit (2 * pairIdxNat i.val j.val + 1)) ||
        (d.testBit (2 * pairIdxNat i.val k.val) && d.testBit (2 * pairIdxNat k.val j.val + 1)) ||
        (d.testBit (2 * pairIdxNat i.val k.val + 1) && d.testBit (2 * pairIdxNat k.val j.val))) &&
      (!(isBadPairBits d v i.val k.val j.val 0 0) ||
        d.testBit (2 * pairIdxNat i.val j.val + 1)) &&
      (!(isBadPairBits d v i.val k.val j.val 0 1) || d.testBit (2 * pairIdxNat i.val j.val)) &&
      (!(isBadPairBits d v i.val k.val j.val 1 0) || d.testBit (2 * pairIdxNat i.val j.val)) &&
      (!(isBadPairBits d v i.val k.val j.val 1 1) ||
        d.testBit (2 * pairIdxNat i.val j.val + 1))) = true := by
    intro i k j hij hik hjk
    have hk_third : thirdFin3 i j = k := by
      fin_cases i <;> fin_cases k <;> fin_cases j <;> simp_all [thirdFin3_eq_ite]
    have hbp00 := isBadPairBits_eq P hik hjk.symm hij 0 0
    have hbp01 := isBadPairBits_eq P hik hjk.symm hij 0 1
    have hbp10 := isBadPairBits_eq P hik hjk.symm hij 1 0
    have hbp11 := isBadPairBits_eq P hik hjk.symm hij 1 1
    simp only [parityBit, ↓reduceIte, show ¬ ((1 : ZMod 2) = 0) by decide]
      at hbp00 hbp01 hbp10 hbp11
    have hdt : ∀ a b : Fin 3, a ≠ b → ∀ p : ZMod 2,
        (dirCode P).testBit (2 * pairIdxNat a.val b.val + parityBit p) =
          decide (p ∈ P.dir a b) := by
      intro a b hab p
      rw [hpair]; exact testBit_packBits _ hab p
    have hvt : ∀ p : ZMod 2,
        (viaCode P).testBit (2 * pairIdxNat i.val j.val + parityBit p) =
          decide (p ∈ P.via i k j) := by
      intro p
      rw [hpair, ← hk_third]; exact testBit_packBits _ hij p
    have hd0_ik := hdt i k hik 0; have hd1_ik := hdt i k hik 1
    have hd0_kj := hdt k j hjk.symm 0; have hd1_kj := hdt k j hjk.symm 1
    have hd0_ij := hdt i j hij 0; have hd1_ij := hdt i j hij 1
    have hv0 := hvt 0; have hv1 := hvt 1
    simp only [parityBit, ↓reduceIte, add_zero, show ¬ ((1 : ZMod 2) = 0) by decide]
      at hd0_ik hd1_ik hd0_kj hd1_kj hd0_ij hd1_ij hv0 hv1
    dsimp only
    rw [hbp00, hbp01, hbp10, hbp11, hd0_ik, hd1_ik, hd0_kj, hd1_kj, hd0_ij, hd1_ij, hv0, hv1]
    have hp0 : (!(decide ((0 : ZMod 2) ∈ P.via i k j)) ||
        (decide ((0 : ZMod 2) ∈ P.dir i k) && decide ((0 : ZMod 2) ∈ P.dir k j)) ||
        (decide ((1 : ZMod 2) ∈ P.dir i k) && decide ((1 : ZMod 2) ∈ P.dir k j))) = true := by
      by_cases hv : (0 : ZMod 2) ∈ P.via i k j
      · have hb := hP.2.1 i k j hij hik hjk hv
        rw [mem_parityBoxplus] at hb
        obtain ⟨a, ha, b, hb', hab⟩ := hb
        rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
        · simp [hv, ha, hb']
        · exfalso; exact absurd hab (by decide)
        · exfalso; exact absurd hab (by decide)
        · simp [hv, ha, hb']
      · simp [hv]
    have hp1 : (!(decide ((1 : ZMod 2) ∈ P.via i k j)) ||
        (decide ((0 : ZMod 2) ∈ P.dir i k) && decide ((1 : ZMod 2) ∈ P.dir k j)) ||
        (decide ((1 : ZMod 2) ∈ P.dir i k) && decide ((0 : ZMod 2) ∈ P.dir k j))) = true := by
      by_cases hv : (1 : ZMod 2) ∈ P.via i k j
      · have hb := hP.2.1 i k j hij hik hjk hv
        rw [mem_parityBoxplus] at hb
        obtain ⟨a, ha, b, hb', hab⟩ := hb
        rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
        · exfalso; exact absurd hab (by decide)
        · simp [hv, ha, hb']
        · simp [hv, ha, hb']
        · exfalso; exact absurd hab (by decide)
      · simp [hv]
    have hb00 : (!(decide (IsBadPair P i k j 0 0)) ||
        decide ((1 : ZMod 2) ∈ P.dir i j)) = true := by
      by_cases h : IsBadPair P i k j 0 0
      · have hd := hP.2.2 i k j 0 0 h
        simpa using Or.inr hd
      · simp [h]
    have hb01 : (!(decide (IsBadPair P i k j 0 1)) ||
        decide ((0 : ZMod 2) ∈ P.dir i j)) = true := by
      by_cases h : IsBadPair P i k j 0 1
      · have hd := hP.2.2 i k j 0 1 h
        have h1 : (0 : ZMod 2) + 1 + 1 = 0 := by decide
        rw [h1] at hd; simp [hd]
      · simp [h]
    have hb10 : (!(decide (IsBadPair P i k j 1 0)) ||
        decide ((0 : ZMod 2) ∈ P.dir i j)) = true := by
      by_cases h : IsBadPair P i k j 1 0
      · have hd := hP.2.2 i k j 1 0 h
        have h1 : (1 : ZMod 2) + 0 + 1 = 0 := by decide
        rw [h1] at hd; simp [hd]
      · simp [h]
    have hb11 : (!(decide (IsBadPair P i k j 1 1)) ||
        decide ((1 : ZMod 2) ∈ P.dir i j)) = true := by
      by_cases h : IsBadPair P i k j 1 1
      · have hd := hP.2.2 i k j 1 1 h
        have h1 : (1 : ZMod 2) + 1 + 1 = 1 := by decide
        rw [h1] at hd; simp [hd]
      · simp [h]
    simp [hp0, hp1, hb00, hb01, hb10, hb11]
  constructor
  · simp only [isAlgValidBits, hdv0, beq_self_eq_true, Bool.true_and, sixTriplesNat,
      List.all_cons, List.all_nil, Bool.and_true]
    have ht012 := htriple 0 1 2 (by decide) (by decide) (by decide)
    have ht021 := htriple 0 2 1 (by decide) (by decide) (by decide)
    have ht102 := htriple 1 0 2 (by decide) (by decide) (by decide)
    have ht120 := htriple 1 2 0 (by decide) (by decide) (by decide)
    have ht201 := htriple 2 0 1 (by decide) (by decide) (by decide)
    have ht210 := htriple 2 1 0 (by decide) (by decide) (by decide)
    have h0v : (0 : Fin 3).val = 0 := rfl
    have h1v : (1 : Fin 3).val = 1 := rfl
    have h2v : (2 : Fin 3).val = 2 := rfl
    simp only [h0v, h1v, h2v] at ht012 ht021 ht102 ht120 ht201 ht210
    rw [ht012, ht021, ht102, ht120, ht201, ht210]
    rfl
  · intro k hk
    have hlt : k < 12 := by
      by_contra hge
      have hf : (viaCode P).testBit k = false :=
        testBit_eq_false_of_lt_two_pow (lt_of_lt_of_le (viaCode_lt P)
          (Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_of_not_lt hge)))
      rw [hf] at hk; cases hk
    have hallow_eq : allowedViaMask (dirCode P) =
        packBits (fun i j p ↦
          let k' := (thirdFin3 i j).val
          let pb := parityBit p
          !((dirCode P).testBit (2 * pairIdxNat i.val j.val + pb)) &&
          (((dirCode P).testBit (2 * pairIdxNat i.val k') &&
              (dirCode P).testBit (2 * pairIdxNat k' j.val + pb)) ||
           ((dirCode P).testBit (2 * pairIdxNat i.val k' + 1) &&
              (dirCode P).testBit (2 * pairIdxNat k' j.val + (1 - pb))))) := by
      have hp0 : parityBit (0 : ZMod 2) = 0 := rfl
      have hp1 : parityBit (1 : ZMod 2) = 1 := by decide
      simp [allowedViaMask, packBits, thirdFin3_eq_ite, hp0, hp1]
    have hcheck : ∀ i j : Fin 3, i ≠ j → ∀ p : ZMod 2,
        (viaCode P).testBit (bitPos i j p) = true →
        (allowedViaMask (dirCode P)).testBit (bitPos i j p) = true := by
      intro i j hij p hvp
      simp only [viaCode, testBit_packBits _ hij, decide_eq_true_eq] at hvp
      let k' := thirdFin3 i j
      have hne := thirdFin3_ne hij
      have hnd : p ∉ P.dir i j :=
        Finset.disjoint_left.mp (hP.1 i k' j hij hne.1.symm hne.2.symm) hvp
      have hbox := hP.2.1 i k' j hij hne.1.symm hne.2.symm hvp
      rw [mem_parityBoxplus] at hbox
      obtain ⟨a, ha, b, hb, hab⟩ := hbox
      rw [hallow_eq, testBit_packBits _ hij p]
      dsimp only
      have hdt : ∀ x y : Fin 3, x ≠ y → ∀ q : ZMod 2,
          (dirCode P).testBit (2 * pairIdxNat x.val y.val + parityBit q) =
            decide (q ∈ P.dir x y) := by
        intro x y hxy q; rw [hpair]; exact testBit_packBits _ hxy q
      have h0pb : parityBit (0 : ZMod 2) = 0 := rfl
      have h1pb : parityBit (1 : ZMod 2) = 1 := by decide
      have h1sub : ∀ q : ZMod 2, 1 - parityBit q = parityBit (q + 1) := by decide
      have hd_ij := hdt i j hij p
      have hd_ik0 := hdt i k' hne.1.symm 0
      have hd_ik1 := hdt i k' hne.1.symm 1
      have hd_kjp := hdt k' j hne.2 p
      have hd_kjp1 := hdt k' j hne.2 (p + 1)
      simp only [h0pb, add_zero] at hd_ik0
      simp only [h1pb] at hd_ik1
      rw [h1sub p, hd_ij, hd_ik0, hd_ik1, hd_kjp, hd_kjp1]
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq]
      refine ⟨hnd, ?_⟩
      rcases zmod2_cases a with rfl | rfl
      · rw [zero_add] at hab; subst hab
        exact Or.inl ⟨ha, hb⟩
      · have hb_eq : b = p + 1 := by
          rw [← hab]; exact (show ∀ q : ZMod 2, q = 1 + q + 1 by decide) b
        subst hb_eq
        exact Or.inr ⟨ha, hb⟩
    interval_cases k
    · exact hcheck 0 1 (by decide) 0 hk
    · exact hcheck 0 1 (by decide) 1 hk
    · exact hcheck 0 2 (by decide) 0 hk
    · exact hcheck 0 2 (by decide) 1 hk
    · exact hcheck 1 0 (by decide) 0 hk
    · exact hcheck 1 0 (by decide) 1 hk
    · exact hcheck 1 2 (by decide) 0 hk
    · exact hcheck 1 2 (by decide) 1 hk
    · exact hcheck 2 0 (by decide) 0 hk
    · exact hcheck 2 0 (by decide) 1 hk
    · exact hcheck 2 1 (by decide) 0 hk
    · exact hcheck 2 1 (by decide) 1 hk

/-- `closureRepairedBits` agrees with `closureRepaired` on `(dirCode, viaCode)`. -/
theorem closureRepairedBits_eq (P : ParityConfig) :
    dirCode (closureRepaired P) = (closureRepairedBits (dirCode P) (viaCode P)).1 ∧
    viaCode (closureRepaired P) = (closureRepairedBits (dirCode P) (viaCode P)).2 := by
  have hpair : ∀ a b : Fin 3, pairIdxNat a.val b.val = pairIdx a b := by decide
  have hd_eq : dirCode (closureRepaired P) = (closureRepairedBits (dirCode P) (viaCode P)).1 := by
    change packBits _ = packBits (fun i j p ↦
      let k := 3 - i.val - j.val
      let pb := parityBit p
      ((dirCode P).testBit (2 * pairIdxNat i.val j.val + pb) &&
        (isBadPairBits (dirCode P) (viaCode P) i.val j.val k pb 0 ||
         isBadPairBits (dirCode P) (viaCode P) i.val j.val k pb 1 ||
         isBadPairBits (dirCode P) (viaCode P) k i.val j.val 0 pb ||
         isBadPairBits (dirCode P) (viaCode P) k i.val j.val 1 pb)) ||
      (isBadPairBits (dirCode P) (viaCode P) i.val k j.val 0 0 && (pb == 1)) ||
      (isBadPairBits (dirCode P) (viaCode P) i.val k j.val 0 1 && (pb == 0)) ||
      (isBadPairBits (dirCode P) (viaCode P) i.val k j.val 1 0 && (pb == 0)) ||
      (isBadPairBits (dirCode P) (viaCode P) i.val k j.val 1 1 && (pb == 1)))
    refine packBits_eq_of_offDiag (fun i j hij p ↦ ?_)
    let k := thirdFin3 i j
    have hk_ne := thirdFin3_ne hij
    have hk_val : 3 - i.val - j.val = k.val := by
      fin_cases i <;> fin_cases j <;> simp_all [k, thirdFin3_eq_ite]
    rw [hk_val]
    have hdt : (dirCode P).testBit (2 * pairIdxNat i.val j.val + parityBit p) =
        decide (p ∈ P.dir i j) := by
      rw [hpair]; exact testBit_packBits _ hij p
    have hbp_ijk0 := isBadPairBits_eq P hij hk_ne.2.symm hk_ne.1.symm p 0
    have hbp_ijk1 := isBadPairBits_eq P hij hk_ne.2.symm hk_ne.1.symm p 1
    have hbp_kij0 := isBadPairBits_eq P hk_ne.1 hij hk_ne.2 0 p
    have hbp_kij1 := isBadPairBits_eq P hk_ne.1 hij hk_ne.2 1 p
    have hbp_ikj00 := isBadPairBits_eq P hk_ne.1.symm hk_ne.2 hij 0 0
    have hbp_ikj01 := isBadPairBits_eq P hk_ne.1.symm hk_ne.2 hij 0 1
    have hbp_ikj10 := isBadPairBits_eq P hk_ne.1.symm hk_ne.2 hij 1 0
    have hbp_ikj11 := isBadPairBits_eq P hk_ne.1.symm hk_ne.2 hij 1 1
    have h0pb : parityBit (0 : ZMod 2) = 0 := rfl
    have h1pb : parityBit (1 : ZMod 2) = 1 := by decide
    simp only [h0pb, h1pb]
      at hbp_ijk0 hbp_ijk1 hbp_kij0 hbp_kij1 hbp_ikj00 hbp_ikj01 hbp_ikj10 hbp_ikj11
    dsimp only
    rw [hdt, hbp_ijk0, hbp_ijk1, hbp_kij0, hbp_kij1, hbp_ikj00, hbp_ikj01, hbp_ikj10, hbp_ikj11]
    have hmem : p ∈ (closureRepaired P).dir i j ↔
        (p ∈ P.dir i j ∧ ((∃ m y, IsBadPair P i j m p y) ∨ (∃ m y, IsBadPair P m i j y p))) ∨
        ∃ m x y, IsBadPair P i m j x y ∧ p = x + y + 1 := by
      change p ∈ (P.dir i j).filter (fun x ↦ IsBadEntry P i j x) ∪
        Finset.univ.filter (fun q ↦ ∃ m x y, IsBadPair P i m j x y ∧ q = x + y + 1) ↔ _
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      simp [isBadEntry_iff]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    rw [hmem]
    have hfin3 : ∀ x : Fin 3, x = i ∨ x = j ∨ x = k := by
      intro x; fin_cases i <;> fin_cases j <;> fin_cases x <;> simp_all [k, thirdFin3_eq_ite]
    constructor
    · rintro (⟨hp, ⟨m, y, hbp⟩ | ⟨m, y, hbp⟩⟩ | ⟨m, x, y, hbp, rfl⟩)
      · have hmk : m = k := by
          rcases hfin3 m with rfl | rfl | rfl
          · exact absurd rfl hbp.2.2.1
          · exact absurd rfl hbp.2.1
          · rfl
        subst hmk
        rcases zmod2_cases y with rfl | rfl <;>
          [exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hp, Or.inl (Or.inl (Or.inl hbp))⟩)));
           exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hp, Or.inl (Or.inl (Or.inr hbp))⟩)))]
      · have hmk : m = k := by
          rcases hfin3 m with rfl | rfl | rfl
          · exact absurd rfl hbp.1
          · exact absurd rfl hbp.2.2.1
          · rfl
        subst hmk
        rcases zmod2_cases y with rfl | rfl <;>
          [exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hp, Or.inl (Or.inr hbp)⟩)));
           exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hp, Or.inr hbp⟩)))]
      · have hmk : m = k := by
          rcases hfin3 m with rfl | rfl | rfl
          · exact absurd rfl hbp.1
          · exact absurd rfl hbp.2.1
          · rfl
        subst hmk
        rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
          simp_all [k, show (1 : ZMod 2) + 1 = 0 by decide]
    · rintro ((((⟨hp, ((h1 | h2) | h3) | h4⟩ | ⟨hbp, hp1⟩) | ⟨hbp, hp0⟩) | ⟨hbp, hp0⟩) |
        ⟨hbp, hp1⟩)
      · exact Or.inl ⟨hp, Or.inl ⟨k, 0, h1⟩⟩
      · exact Or.inl ⟨hp, Or.inl ⟨k, 1, h2⟩⟩
      · exact Or.inl ⟨hp, Or.inr ⟨k, 0, h3⟩⟩
      · exact Or.inl ⟨hp, Or.inr ⟨k, 1, h4⟩⟩
      · right; refine ⟨k, 0, 0, hbp, ?_⟩
        rcases zmod2_cases p with rfl | rfl
        · rw [h0pb] at hp1; exact absurd hp1 (by decide)
        · decide
      · right; refine ⟨k, 0, 1, hbp, ?_⟩
        rcases zmod2_cases p with rfl | rfl
        · decide
        · rw [h1pb] at hp0; exact absurd hp0 (by decide)
      · right; refine ⟨k, 1, 0, hbp, ?_⟩
        rcases zmod2_cases p with rfl | rfl
        · decide
        · rw [h1pb] at hp0; exact absurd hp0 (by decide)
      · right; refine ⟨k, 1, 1, hbp, ?_⟩
        rcases zmod2_cases p with rfl | rfl
        · rw [h0pb] at hp1; exact absurd hp1 (by decide)
        · decide
  refine ⟨hd_eq, ?_⟩
  set d1 := (closureRepairedBits (dirCode P) (viaCode P)).1
  have hd1_eq : d1 = dirCode (closureRepaired P) := hd_eq.symm
  change packBits _ = packBits (fun i k p ↦
    let j := 3 - i.val - k.val
    let pb := parityBit p
    !(d1.testBit (2 * pairIdxNat i.val k.val + pb)) &&
    ((d1.testBit (2 * pairIdxNat i.val j) && d1.testBit (2 * pairIdxNat j k.val + pb) &&
        !(isBadPairBits (dirCode P) (viaCode P) i.val j k.val 0 pb)) ||
     (d1.testBit (2 * pairIdxNat i.val j + 1) && d1.testBit (2 * pairIdxNat j k.val + (1 - pb)) &&
        !(isBadPairBits (dirCode P) (viaCode P) i.val j k.val 1 (1 - pb)))))
  refine packBits_eq_of_offDiag (fun i k hik p ↦ ?_)
  let j := thirdFin3 i k
  have hj_ne := thirdFin3_ne hik
  have hj_val : 3 - i.val - k.val = j.val := by
    fin_cases i <;> fin_cases k <;> simp_all [j, thirdFin3_eq_ite]
  rw [hj_val, hd1_eq]
  have hdt : ∀ a b : Fin 3, a ≠ b → ∀ q : ZMod 2,
      (dirCode (closureRepaired P)).testBit (2 * pairIdxNat a.val b.val + parityBit q) =
        decide (q ∈ (closureRepaired P).dir a b) := by
    intro a b hab q; rw [hpair]; exact testBit_packBits _ hab q
  have hbp0 := isBadPairBits_eq P hj_ne.1.symm hj_ne.2 hik 0 p
  have hbp1 := isBadPairBits_eq P hj_ne.1.symm hj_ne.2 hik 1 (p + 1)
  have h1sub : ∀ q : ZMod 2, 1 - parityBit q = parityBit (q + 1) := by decide
  have h0pb : parityBit (0 : ZMod 2) = 0 := rfl
  have h1pb : parityBit (1 : ZMod 2) = 1 := by decide
  simp only [h0pb, h1pb] at hbp0 hbp1
  dsimp only
  rw [h1sub p, hbp0, hbp1]
  have hd_ik := hdt i k hik p
  have hd_ij0 := hdt i j hj_ne.1.symm 0
  have hd_ij1 := hdt i j hj_ne.1.symm 1
  have hd_jkp := hdt j k hj_ne.2 p
  have hd_jkp1 := hdt j k hj_ne.2 (p + 1)
  simp only [h0pb, add_zero] at hd_ij0
  simp only [h1pb] at hd_ij1
  rw [hd_ik, hd_ij0, hd_ij1, hd_jkp, hd_jkp1]
  have hnd : ¬ (i = k ∨ i = j ∨ k = j) := by
    push Not; exact ⟨hik, hj_ne.1.symm, hj_ne.2.symm⟩
  have hmem : p ∈ (closureRepaired P).via i j k ↔
      (∃ x ∈ (closureRepaired P).dir i j, ∃ y ∈ (closureRepaired P).dir j k,
        ¬ IsBadPair P i j k x y ∧ x + y = p) ∧ p ∉ (closureRepaired P).dir i k := by
    change p ∈ (if i = k ∨ i = j ∨ k = j then ∅
      else Finset.univ.filter (fun q ↦
        (∃ x ∈ (closureRepaired P).dir i j, ∃ y ∈ (closureRepaired P).dir j k,
          ¬ IsBadPair P i j k x y ∧ x + y = q) ∧ q ∉ (closureRepaired P).dir i k)) ↔ _
    simp [hnd]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  rw [hmem]
  constructor
  · rintro ⟨⟨x, hx, y, hy, hnb, hxy⟩, hnotd⟩
    refine ⟨hnotd, ?_⟩
    rcases zmod2_cases x with rfl | rfl
    · rw [zero_add] at hxy; subst hxy
      exact Or.inl ⟨⟨hx, hy⟩, hnb⟩
    · have hy_eq : y = p + 1 := by
        rw [← hxy]; exact (show ∀ q : ZMod 2, q = 1 + q + 1 by decide) y
      subst hy_eq
      exact Or.inr ⟨⟨hx, hy⟩, hnb⟩
  · rintro ⟨hnotd, ⟨⟨hx, hy⟩, hnb⟩ | ⟨⟨hx, hy⟩, hnb⟩⟩
    · exact ⟨⟨0, hx, p, hy, hnb, zero_add p⟩, hnotd⟩
    · exact ⟨⟨1, hx, p + 1, hy, hnb, (show ∀ q : ZMod 2, 1 + (q + 1) = q by decide) p⟩, hnotd⟩

end BitEncoding

end Papers.arxiv_2407_00237
