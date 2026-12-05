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

public import CslibFrontier.Crypto.Protocols.Cipher.FeistelNetworks
public import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff
public import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Tactic.FinCases

/-!
# Classical SLIM Block Cipher Specification

This module formalizes the classical structure of the 32-bit-block, 80-bit-key, 32-round
Feistel lightweight block cipher SLIM as presented in Section 2 (`main.tex:160-203`) and
Section 3 (`main.tex:263-326`) of H. O. Cildiroglu and O. Yayla, *Qubit Optimized Quantum
Implementation of SLIM* (`arXiv:2412.10835`).

## Main definitions

* `presentSbox`, `presentSboxInv`, `presentSboxEquiv`: the 4-bit PRESENT S-box and its inverse
  as a permutation of `Cslib.BitString 4`.
* `sboxDnfOr`, `sboxDnfXor`, `sboxInvDnfOr`: the Boolean DNF formulas from `main.tex:272-277`
  and `main.tex:290-295`.
* `pBoxPerm`, `pBoxInvPerm`, `pBoxEquiv`: the 16-bit P-box permutation
  `(0 7 5 14 9 10 15 12 3 8 4 11)(1 13 6 2)` and its inverse (`main.tex:324-325`).
* `parallelSboxEquiv`, `subLayerEquiv`, `kspEquiv`: parallel 4-bit S-boxes and the 16-bit
  Key-Addition–Substitution–Permutation (`KSP`) round bijection, connected to
  `Cslib.Crypto.SPN.spnRoundEquiv`.
* `rotLPerm40`, `rotL40`, `keyScheduleStep`, `slimSubkeys`, `slimFinalKey`: the 80-bit SLIM
  key schedule (`main.tex:185, 263`).
* `slimEncryptEquiv`: the 32-round SLIM Feistel encryption permutation built directly on
  `Cslib.Crypto.LubyRackoff.feistelNetwork`.

## Main results

* `sboxDnfOr_eq_presentSbox`, `sboxInvDnfOr_eq_presentSboxInv`: the Boolean OR DNF formulas
  match the PRESENT S-box and its inverse identically, and compose to the identity.
* `not_injective_sboxDnfXor`, `sboxDnfXor_ne_presentSbox`: formalization note verifying that
  interpreting `\oplus` literally as bitwise XOR in `main.tex:272-277` yields a non-injective
  map disagreeing with the PRESENT S-box on 7 of 16 inputs.
* `pBoxInvPerm_eq_symm`, `pBoxPerm_pow_twelve`: exact inverse and order-12 verification for the
  P-box cycle decomposition.
* `keyAdd_involutive`, `not_keyScheduleStep_involutive`, `not_keyScheduleStepSwapped_involutive`:
  formalization note proving that the 16-bit key-addition XOR is an involution whereas the
  80-bit key-schedule step (`i > 5`) is not an involution (even under half-swapping).
* `slimDecrypt_eq_reverse_subkeys`: SLIM decryption equals Feistel encryption with the 32 round
  subkeys in reverse order, conjugated by swapping the two 16-bit halves.
-/

public section

namespace Papers.arxiv_2412_10835

open Cslib
open Cslib.BitString
open Cslib.Crypto.LubyRackoff
open Cslib.Crypto.SPN

/-! ### 4-bit PRESENT S-box and Boolean formulas (`main.tex:165, 270-298`) -/

private theorem forall_bitString4 {P : BitString 4 → Prop}
    (h : ∀ b0 b1 b2 b3 : Bool, P ![b0, b1, b2, b3]) (x : BitString 4) : P x := by
  have hx : x = ![x 0, x 1, x 2, x 3] := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  exact h (x 0) (x 1) (x 2) (x 3)

/-- Lookup table of the 4-bit PRESENT / SLIM S-box (`0xC, 5, 6, B, 9, 0, A, D, 3, E, F, 8,
4, 7, 1, 2`). -/
@[expose]
def presentSboxTable (x : Fin 16) : Fin 16 :=
  match x.val with
  | 0  => 12
  | 1  => 5
  | 2  => 6
  | 3  => 11
  | 4  => 9
  | 5  => 0
  | 6  => 10
  | 7  => 13
  | 8  => 3
  | 9  => 14
  | 10 => 15
  | 11 => 8
  | 12 => 4
  | 13 => 7
  | 14 => 1
  | _  => 2

/-- Lookup table of the inverse 4-bit PRESENT / SLIM S-box (`0x5, E, F, 8, C, 1, 2, D, B, 4,
6, 3, 0, 7, 9, A`). -/
def presentSboxInvTable (x : Fin 16) : Fin 16 :=
  match x.val with
  | 0  => 5
  | 1  => 14
  | 2  => 15
  | 3  => 8
  | 4  => 12
  | 5  => 1
  | 6  => 2
  | 7  => 13
  | 8  => 11
  | 9  => 4
  | 10 => 6
  | 11 => 3
  | 12 => 0
  | 13 => 7
  | 14 => 9
  | _  => 10

/-- `presentSboxInvTable` is a left inverse of `presentSboxTable`. -/
@[simp]
theorem presentSboxInvTable_presentSboxTable (x : Fin 16) :
    presentSboxInvTable (presentSboxTable x) = x := by
  fin_cases x <;> rfl

/-- `presentSboxInvTable` is a right inverse of `presentSboxTable`. -/
@[simp]
theorem presentSboxTable_presentSboxInvTable (x : Fin 16) :
    presentSboxTable (presentSboxInvTable x) = x := by
  fin_cases x <;> rfl

/-- The 4-bit PRESENT / SLIM S-box acting on `BitString 4` (LSB at index `0`, MSB at `3`). -/
@[expose]
def presentSbox (x : BitString 4) : BitString 4 :=
  (equivFin 4).symm (presentSboxTable (equivFin 4 x))

/-- The inverse 4-bit PRESENT / SLIM S-box acting on `BitString 4`. -/
def presentSboxInv (x : BitString 4) : BitString 4 :=
  (equivFin 4).symm (presentSboxInvTable (equivFin 4 x))

/-- `presentSboxInv` is a left inverse of `presentSbox`. -/
@[simp]
theorem presentSboxInv_presentSbox (x : BitString 4) :
    presentSboxInv (presentSbox x) = x := by
  simp [presentSbox, presentSboxInv]

/-- `presentSboxInv` is a right inverse of `presentSbox`. -/
@[simp]
theorem presentSbox_presentSboxInv (x : BitString 4) :
    presentSbox (presentSboxInv x) = x := by
  simp [presentSbox, presentSboxInv]

/-- The 4-bit PRESENT / SLIM S-box bundled as a permutation of `BitString 4`. -/
def presentSboxEquiv : Equiv.Perm (BitString 4) where
  toFun := presentSbox
  invFun := presentSboxInv
  left_inv := presentSboxInv_presentSbox
  right_inv := presentSbox_presentSboxInv

/-- Evaluating `presentSboxEquiv` applies `presentSbox`. -/
@[simp]
theorem presentSboxEquiv_apply (x : BitString 4) : presentSboxEquiv x = presentSbox x := by
  rfl

/-- Evaluating `presentSboxEquiv.symm` applies `presentSboxInv`. -/
@[simp]
theorem presentSboxEquiv_symm_apply (x : BitString 4) :
    presentSboxEquiv.symm x = presentSboxInv x := by
  rfl

/-- Boolean sum-of-products (DNF with Boolean OR) from `main.tex:272-277`. -/
def sboxDnfOr (x : BitString 4) : BitString 4 :=
  let x0 := x 0
  let x1 := x 1
  let x2 := x 2
  let x3 := x 3
  ![(!x3 && !x2 && x0) || (!x3 && x1 && x0) || (x3 && !x2 && !x0) ||
      (x3 && x1 && !x0) || (x3 && x2 && !x1 && x0) || (!x3 && x2 && !x1 && !x0),
    (!x3 && !x2 && x1) || (x3 && x2 && x0) || (!x3 && x1 && !x0) ||
      (x3 && !x2 && !x1) || (x3 && !x2 && !x0),
    (x3 && x2 && !x1) || (!x2 && x1 && !x0) || (!x3 && x2 && x1 && x0) ||
      (!x3 && !x2 && !x1) || (!x2 && !x1 && x0),
    (x3 && !x2 && x1) || (x3 && !x2 && x0) || (!x3 && !x1 && !x0) ||
      (!x3 && x2 && x1) || (!x3 && x1 && x0)]

/-- Literal XOR interpretation of `main.tex:272-277`, keeping `\oplus` as
bitwise exclusive OR across the overlapping prime implicants. -/
def sboxDnfXor (x : BitString 4) : BitString 4 :=
  let x0 := x 0
  let x1 := x 1
  let x2 := x 2
  let x3 := x 3
  ![(!x3 && !x2 && x0) ^^ (!x3 && x1 && x0) ^^ (x3 && !x2 && !x0) ^^
      (x3 && x1 && !x0) ^^ (x3 && x2 && !x1 && x0) ^^ (!x3 && x2 && !x1 && !x0),
    (!x3 && !x2 && x1) ^^ (x3 && x2 && x0) ^^ (!x3 && x1 && !x0) ^^
      (x3 && !x2 && !x1) ^^ (x3 && !x2 && !x0),
    (x3 && x2 && !x1) ^^ (!x2 && x1 && !x0) ^^ (!x3 && x2 && x1 && x0) ^^
      (!x3 && !x2 && !x1) ^^ (!x2 && !x1 && x0),
    (x3 && !x2 && x1) ^^ (x3 && !x2 && x0) ^^ (!x3 && !x1 && !x0) ^^
      (!x3 && x2 && x1) ^^ (!x3 && x1 && x0)]

/-- Boolean sum-of-products (DNF with Boolean OR `+`) for `S⁻¹` from `main.tex:290-295`. -/
def sboxInvDnfOr (s : BitString 4) : BitString 4 :=
  let s0 := s 0
  let s1 := s 1
  let s2 := s 2
  let s3 := s 3
  ![(!s3 && !s2 && !s0) || (!s2 && !s1 && !s0) || (s2 && !s1 && s0) ||
      (!s3 && s2 && s0) || (s3 && s2 && s1 && !s0) || (s3 && !s2 && s1 && s0),
    (!s3 && !s2 && !s1 && s0) || (!s3 && s1 && !s0) || (s3 && s2 && s0) ||
      (s3 && s1 && s0) || (s3 && !s2 && !s0),
    (!s3 && !s2 && !s1) || (!s3 && !s1 && !s0) || (s3 && !s1 && s0) ||
      (!s2 && s1 && !s0) || (!s3 && s2 && s1 && s0),
    (!s3 && !s2 && s0) || (!s3 && !s2 && s1) || (s2 && s1 && s0) ||
      (s3 && s2 && s1) || (s3 && !s2 && !s1 && !s0) || (!s3 && s2 && !s1 && !s0)]

/-- Evaluating `main.tex:272-277` with Boolean OR recovers the exact 4-bit PRESENT S-box. -/
theorem sboxDnfOr_eq_presentSbox (x : BitString 4) : sboxDnfOr x = presentSbox x := by
  refine forall_bitString4 (P := fun y ↦ sboxDnfOr y = presentSbox y) ?_ x
  intro b0 b1 b2 b3
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> funext i <;> fin_cases i <;> decide

/-- Evaluating `main.tex:290-295` with Boolean OR (`+`) recovers the exact inverse PRESENT S-box. -/
theorem sboxInvDnfOr_eq_presentSboxInv (s : BitString 4) :
    sboxInvDnfOr s = presentSboxInv s := by
  refine forall_bitString4 (P := fun y ↦ sboxInvDnfOr y = presentSboxInv y) ?_ s
  intro b0 b1 b2 b3
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> funext i <;> fin_cases i <;> decide

/-- `sboxInvDnfOr` is a left inverse of `sboxDnfOr`. -/
theorem sboxInvDnfOr_sboxDnfOr (x : BitString 4) : sboxInvDnfOr (sboxDnfOr x) = x := by
  rw [sboxDnfOr_eq_presentSbox, sboxInvDnfOr_eq_presentSboxInv, presentSboxInv_presentSbox]

/-- `sboxInvDnfOr` is a right inverse of `sboxDnfOr`. -/
theorem sboxDnfOr_sboxInvDnfOr (s : BitString 4) : sboxDnfOr (sboxInvDnfOr s) = s := by
  rw [sboxInvDnfOr_eq_presentSboxInv, sboxDnfOr_eq_presentSbox, presentSbox_presentSboxInv]

/-- Formalization note (`main.tex:272-277`): interpreting `\oplus` literally as
bitwise XOR yields a non-injective map (inputs `5 = 0101₂` and `11 = 1011₂` both map to `0`). -/
theorem not_injective_sboxDnfXor : ¬ Function.Injective sboxDnfXor := by
  intro hinj
  have h511 : sboxDnfXor ![true, false, true, false] =
      sboxDnfXor ![true, true, false, true] := by
    funext i
    fin_cases i <;> rfl
  have heq := hinj h511
  have h1 := congrFun heq (1 : Fin 4)
  simp at h1

/-- Formalization note (`main.tex:272-277`): the literal-XOR reading disagrees
with the PRESENT S-box (for example on input `1 = 0001₂`, where XOR gives `1` while PRESENT
gives `5`). -/
theorem sboxDnfXor_ne_presentSbox :
    sboxDnfXor ![true, false, false, false] ≠ presentSbox ![true, false, false, false] := by
  intro h
  have h2 := congrFun h (2 : Fin 4)
  have hval : presentSbox ![true, false, false, false] 2 = true := by decide
  rw [hval] at h2
  simp [sboxDnfXor] at h2

/-! ### 16-bit P-box permutation (`main.tex:175, 324-325`) -/

/-- Forward index map of the 16-bit SLIM P-box:
`(0 7 5 14 9 10 15 12 3 8 4 11)(1 13 6 2)` (`main.tex:324`). -/
@[expose]
def pBoxFun (i : Fin 16) : Fin 16 :=
  match i.val with
  | 0  => 7
  | 7  => 5
  | 5  => 14
  | 14 => 9
  | 9  => 10
  | 10 => 15
  | 15 => 12
  | 12 => 3
  | 3  => 8
  | 8  => 4
  | 4  => 11
  | 11 => 0
  | 1  => 13
  | 13 => 6
  | 6  => 2
  | _  => 1

/-- Inverse index map of the 16-bit SLIM P-box:
`(0 11 4 8 3 12 15 10 9 14 5 7)(1 2 6 13)` (`main.tex:325`). -/
@[expose]
def pBoxInvFun (i : Fin 16) : Fin 16 :=
  match i.val with
  | 0  => 11
  | 11 => 4
  | 4  => 8
  | 8  => 3
  | 3  => 12
  | 12 => 15
  | 15 => 10
  | 10 => 9
  | 9  => 14
  | 14 => 5
  | 5  => 7
  | 7  => 0
  | 1  => 2
  | 2  => 6
  | 6  => 13
  | _  => 1

/-- `pBoxInvFun` is a left inverse of `pBoxFun`. -/
@[simp]
theorem pBoxInvFun_pBoxFun (i : Fin 16) : pBoxInvFun (pBoxFun i) = i := by
  fin_cases i <;> rfl

/-- `pBoxInvFun` is a right inverse of `pBoxFun`. -/
@[simp]
theorem pBoxFun_pBoxInvFun (i : Fin 16) : pBoxFun (pBoxInvFun i) = i := by
  fin_cases i <;> rfl

/-- The 16-bit SLIM P-box wire permutation `(0 7 5 14 9 10 15 12 3 8 4 11)(1 13 6 2)`. -/
@[expose]
def pBoxPerm : Equiv.Perm (Fin 16) where
  toFun := pBoxFun
  invFun := pBoxInvFun
  left_inv := pBoxInvFun_pBoxFun
  right_inv := pBoxFun_pBoxInvFun

/-- Evaluating `pBoxPerm` applies `pBoxFun`. -/
@[simp]
theorem pBoxPerm_apply (i : Fin 16) : pBoxPerm i = pBoxFun i := by rfl

/-- Evaluating `pBoxPerm.symm` applies `pBoxInvFun`. -/
@[simp]
theorem pBoxPerm_symm_apply (i : Fin 16) : pBoxPerm.symm i = pBoxInvFun i := by rfl

/-- The inverse 16-bit SLIM P-box wire permutation `(0 11 4 8 3 12 15 10 9 14 5 7)(1 2 6 13)`. -/
def pBoxInvPerm : Equiv.Perm (Fin 16) where
  toFun := pBoxInvFun
  invFun := pBoxFun
  left_inv := pBoxFun_pBoxInvFun
  right_inv := pBoxInvFun_pBoxFun

/-- The paper's inverse P-box cycle notation equals `pBoxPerm.symm`. -/
theorem pBoxInvPerm_eq_symm : pBoxInvPerm = pBoxPerm.symm := by rfl

/-- `pBoxPerm` has order dividing `12` (the lcm of its 12-cycle and 4-cycle). -/
theorem pBoxPerm_pow_twelve : pBoxPerm ^ 12 = 1 := by
  ext i
  fin_cases i <;> rfl

/-- The 16-bit SLIM P-box acting on `BitString 16` via `Cslib.Crypto.SPN.spnPermuteEquiv`:
bit `i` is routed to wire `pBoxPerm i`, so `(pBoxEquiv x) j = x (pBoxPerm.symm j)`. -/
def pBoxEquiv : Equiv.Perm (BitString 16) :=
  spnPermuteEquiv pBoxPerm

/-- Evaluating `pBoxEquiv` at wire `j` reads from wire `pBoxPerm.symm j`. -/
@[simp]
theorem pBoxEquiv_apply (x : BitString 16) (j : Fin 16) :
    pBoxEquiv x j = x (pBoxPerm.symm j) := by
  rfl

/-- Evaluating `pBoxEquiv.symm` at wire `j` reads from wire `pBoxPerm j`. -/
@[simp]
theorem pBoxEquiv_symm_apply (x : BitString 16) (j : Fin 16) :
    pBoxEquiv.symm x j = x (pBoxPerm j) := by
  rfl

/-- `pBoxEquiv` sends the bit at wire `i` to wire `pBoxPerm i`. -/
theorem pBoxEquiv_apply_perm (x : BitString 16) (i : Fin 16) :
    pBoxEquiv x (pBoxPerm i) = x i := by
  simp

/-! ### Parallel S-boxes and the 16-bit KSP layer (`main.tex:246, 328-339`) -/

/-- Equivalence between `BitString (4 * m)` and `SPNState m (BitString 4)` (i.e. `m` parallel
4-bit nibbles, with nibble `k` occupying indices `4 * k + 0, ..., 4 * k + 3`). -/
def nibbleSplitEquiv (m : ℕ) : BitString (4 * m) ≃ SPNState m (BitString 4) where
  toFun x k j := x ⟨4 * k.val + j.val, by omega⟩
  invFun y i := y ⟨i.val / 4, by omega⟩ ⟨i.val % 4, Nat.mod_lt _ (by omega)⟩
  left_inv x := by
    funext i
    dsimp only
    congr 1
    exact Fin.ext (Nat.div_add_mod i.val 4)
  right_inv y := by
    funext k j
    have hdiv : (4 * k.val + j.val) / 4 = k.val := by omega
    have hmod : (4 * k.val + j.val) % 4 = j.val := by omega
    simp only [hdiv, hmod]

/-- Reading nibble `k`, bit `j` after `nibbleSplitEquiv` yields bit `4 * k + j`. -/
@[simp]
theorem nibbleSplitEquiv_apply (m : ℕ) (x : BitString (4 * m)) (k : Fin m) (j : Fin 4) :
    nibbleSplitEquiv m x k j = x ⟨4 * k.val + j.val, by omega⟩ := by
  rfl

/-- Applying `m` parallel 4-bit PRESENT S-boxes on `BitString (4 * m)` via
`Cslib.Crypto.SPN.spnSubstituteEquiv`. -/
def parallelSboxEquiv (m : ℕ) : Equiv.Perm (BitString (4 * m)) :=
  (nibbleSplitEquiv m).trans
    ((spnSubstituteEquiv (fun _ : Fin m ↦ presentSboxEquiv)).trans (nibbleSplitEquiv m).symm)

/-- On nibble `k`, `parallelSboxEquiv m` applies `presentSbox` independently. -/
theorem parallelSboxEquiv_nibble (m : ℕ) (x : BitString (4 * m)) (k : Fin m) (j : Fin 4) :
    parallelSboxEquiv m x ⟨4 * k.val + j.val, by omega⟩ =
      presentSbox (fun b : Fin 4 ↦ x ⟨4 * k.val + b.val, by omega⟩) j := by
  have hdiv : (4 * k.val + j.val) / 4 = k.val := by omega
  have hmod : (4 * k.val + j.val) % 4 = j.val := by omega
  simp only [parallelSboxEquiv, Equiv.trans_apply, nibbleSplitEquiv, spnSubstituteEquiv_apply,
    presentSboxEquiv_apply, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, hdiv, hmod, Fin.eta]

/-- On nibble `k`, `(parallelSboxEquiv m).symm` applies `presentSboxInv` independently. -/
theorem parallelSboxEquiv_symm_nibble (m : ℕ) (x : BitString (4 * m)) (k : Fin m) (j : Fin 4) :
    (parallelSboxEquiv m).symm x ⟨4 * k.val + j.val, by omega⟩ =
      presentSboxInv (fun b : Fin 4 ↦ x ⟨4 * k.val + b.val, by omega⟩) j := by
  have hdiv : (4 * k.val + j.val) / 4 = k.val := by omega
  have hmod : (4 * k.val + j.val) % 4 = j.val := by omega
  simp only [parallelSboxEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, nibbleSplitEquiv,
    spnSubstituteEquiv_symm, spnSubstituteEquiv_apply, presentSboxEquiv_symm_apply,
    Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, hdiv, hmod, Fin.eta]

/-- The 16-bit substitution layer (four parallel 4-bit PRESENT S-boxes). -/
def subLayerEquiv : Equiv.Perm (BitString 16) :=
  parallelSboxEquiv 4

/-- `subLayerEquiv` is the 4-nibble parallel PRESENT S-box layer. -/
theorem subLayerEquiv_eq : subLayerEquiv = parallelSboxEquiv 4 := by rfl

/-- The 16-bit key-addition XOR map `x ↦ x + k` as a permutation of `BitString 16`. -/
def keyAddEquiv (k : BitString 16) : Equiv.Perm (BitString 16) where
  toFun x := x + k
  invFun x := x + k
  left_inv x := BitString.add_cancel_right x k
  right_inv x := BitString.add_cancel_right x k

/-- `keyAddEquiv k` adds `k` bitwise (XOR). -/
@[simp]
theorem keyAddEquiv_apply (k x : BitString 16) : keyAddEquiv k x = x + k := by rfl

/-- The 16-bit key-addition XOR layer is an involution (`K_add⁻¹ = K_add`). -/
theorem keyAdd_involutive (k : BitString 16) : Function.Involutive (keyAddEquiv k) :=
  fun x ↦ BitString.add_cancel_right x k

/-- The 16-bit Key-Addition–Substitution–Permutation (`KSP`) round bijection
`D ↦ P(S^{⊗4}(D ⊕ k))` (`main.tex:195, 328-339`). -/
def kspEquiv (k : BitString 16) : Equiv.Perm (BitString 16) :=
  (keyAddEquiv k).trans (subLayerEquiv.trans pBoxEquiv)

/-- Evaluation formula for `kspEquiv`: `KSP(k, D) = P(S^{⊗4}(D ⊕ k))`. -/
@[simp]
theorem kspEquiv_apply (k d : BitString 16) :
    kspEquiv k d = pBoxEquiv (subLayerEquiv (d + k)) := by
  rfl

/-- Inverse formula for `kspEquiv`: `KSP⁻¹(k, y) = (S⁻¹)^{⊗4}(P⁻¹(y)) ⊕ k`. -/
@[simp]
theorem kspEquiv_symm_apply (k y : BitString 16) :
    (kspEquiv k).symm y = subLayerEquiv.symm (pBoxEquiv.symm y) + k := by
  rfl

/-- `kspEquiv` coincides with `Cslib.Crypto.SPN.spnRoundEquiv` conjugated by
`nibbleSplitEquiv 4`. -/
theorem kspEquiv_eq_spnRoundEquiv (k d : BitString 16) :
    nibbleSplitEquiv 4 (kspEquiv k d) =
      spnRoundEquiv (fun _ : Fin 4 ↦ presentSboxEquiv)
        ((nibbleSplitEquiv 4).symm.trans (pBoxEquiv.trans (nibbleSplitEquiv 4)))
        (nibbleSplitEquiv 4 k) (nibbleSplitEquiv 4 d) := by
  have hadd : nibbleSplitEquiv 4 (d + k) = nibbleSplitEquiv 4 d + nibbleSplitEquiv 4 k := by
    funext b j
    rfl
  simp only [kspEquiv_apply, subLayerEquiv, parallelSboxEquiv, spnRoundEquiv, spnKeyMixEquiv,
    Equiv.trans_apply, Equiv.coe_fn_mk, hadd]

/-! ### 80-bit SLIM Key Schedule (`main.tex:185, 263-267`) -/

/-- Left cyclical shift by `s` positions on `Fin 40`: moves bit `i` to `(i + s) % 40`. -/
@[expose]
def rotLPerm40 (s : ℕ) : Equiv.Perm (Fin 40) where
  toFun i := ⟨(i.val + s) % 40, Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(i.val + (40 - s % 40)) % 40, Nat.mod_lt _ (by omega)⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    have hi := i.isLt
    omega
  right_inv i := by
    apply Fin.ext
    dsimp only
    have hi := i.isLt
    omega

/-- Evaluating `rotLPerm40 s` at `i` gives `(i + s) % 40`. -/
@[simp]
theorem val_rotLPerm40 (s : ℕ) (i : Fin 40) :
    (rotLPerm40 s i).val = (i.val + s) % 40 := by
  rfl

/-- Evaluating `(rotLPerm40 s).symm` at `i` gives `(i + (40 - s % 40)) % 40`. -/
@[simp]
theorem val_rotLPerm40_symm (s : ℕ) (i : Fin 40) :
    ((rotLPerm40 s).symm i).val = (i.val + (40 - s % 40)) % 40 := by
  rfl

/-- Left cyclical shift by `s` bits on `BitString 40`. -/
def rotL40 (s : ℕ) : Equiv.Perm (BitString 40) :=
  spnPermuteEquiv (rotLPerm40 s)

/-- `rotL40 s` sends bit `i` to position `(i + s) % 40`. -/
@[simp]
theorem rotL40_apply (s : ℕ) (x : BitString 40) (j : Fin 40) :
    rotL40 s x j = x ((rotLPerm40 s).symm j) := by
  rfl

/-- The 40-bit substitution layer (ten parallel 4-bit PRESENT S-boxes) in the key schedule. -/
def keySubLayerEquiv : Equiv.Perm (BitString 40) :=
  parallelSboxEquiv 10

/-- `keySubLayerEquiv` is the 10-nibble parallel PRESENT S-box layer. -/
theorem keySubLayerEquiv_eq : keySubLayerEquiv = parallelSboxEquiv 10 := by rfl

/-- XORing the 40-bit MSB half into the 40-bit LSB half: `(L, M) ↦ (L ⊕ M, M)`. -/
def xorMsbIntoLsb : Equiv.Perm (BitString 40 × BitString 40) where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 + p.2, p.2)
  left_inv p := Prod.ext (BitString.add_cancel_right p.1 p.2) rfl
  right_inv p := Prod.ext (BitString.add_cancel_right p.1 p.2) rfl

/-- Evaluation of `xorMsbIntoLsb`. -/
@[simp]
theorem xorMsbIntoLsb_apply (p : BitString 40 × BitString 40) :
    xorMsbIntoLsb p = (p.1 + p.2, p.2) := by
  rfl

/-- One round (`i > 5`) of the 80-bit SLIM key schedule on `(LSB, MSB) : BitString 40 ×
BitString 40` (`main.tex:185, 263`):
1. `L₁ = ROTL₂(L)`,
2. `L₂ = L₁ ⊕ M`,
3. `L₃ = S^{⊗10}(L₂)`,
4. `M₁ = ROTL₃(M)`,
5. `L₄ = L₃ ⊕ M₁`,
producing `(L₄, M₁)`. -/
def keySchedulePairEquiv : Equiv.Perm (BitString 40 × BitString 40) :=
  (Equiv.prodCongr (rotL40 2) (Equiv.refl _)).trans
    (xorMsbIntoLsb.trans
      ((Equiv.prodCongr keySubLayerEquiv (Equiv.refl _)).trans
        ((Equiv.prodCongr (Equiv.refl _) (rotL40 3)).trans xorMsbIntoLsb)))

/-- Explicit formula for `keySchedulePairEquiv`. -/
theorem keySchedulePairEquiv_apply (l m : BitString 40) :
    keySchedulePairEquiv (l, m) =
      (keySubLayerEquiv (rotL40 2 l + m) + rotL40 3 m, rotL40 3 m) := by
  rfl

/-- Explicit inverse formula for `keySchedulePairEquiv`. -/
theorem keySchedulePairEquiv_symm_apply (l' m' : BitString 40) :
    keySchedulePairEquiv.symm (l', m') =
      ((rotL40 2).symm (keySubLayerEquiv.symm (l' + m') + (rotL40 3).symm m'),
        (rotL40 3).symm m') := by
  rfl

/-- Equivalence splitting an 80-bit key into its 40-bit LSB and 40-bit MSB halves. -/
def splitKey80Equiv : BitString 80 ≃ BitString 40 × BitString 40 :=
  (Fin.appendEquiv 40 40).symm

/-- First component of `splitKey80Equiv` is `BitString.fstBits` (bits `0..39`). -/
@[simp]
theorem splitKey80Equiv_fst (k : BitString 80) :
    (splitKey80Equiv k).1 = fstBits (a := 40) (b := 40) k := by
  rfl

/-- Second component of `splitKey80Equiv` is `BitString.sndBits` (bits `40..79`). -/
@[simp]
theorem splitKey80Equiv_snd (k : BitString 80) :
    (splitKey80Equiv k).2 = sndBits (a := 40) (b := 40) k := by
  rfl

/-- One in-place round (`i > 5`) of the 80-bit SLIM key schedule as a permutation of
`BitString 80`. -/
def keyScheduleStep : Equiv.Perm (BitString 80) :=
  splitKey80Equiv.trans (keySchedulePairEquiv.trans splitKey80Equiv.symm)

/-- Action of `keyScheduleStep` in `(LSB, MSB)` coordinates. -/
theorem splitKey80Equiv_keyScheduleStep (k : BitString 80) :
    splitKey80Equiv (keyScheduleStep k) = keySchedulePairEquiv (splitKey80Equiv k) := by
  simp [keyScheduleStep]

/-- Formalization note (`main.tex:265-266`): the 80-bit key-schedule transformation `K_{i>5}` is
**not** an involution (`K_{i>5} ∘ K_{i>5} ≠ id`), witnessed on the all-zero 80-bit key `0`
(whose first nibble after one step is `S(0) = 0xC`, and after two steps does not return to `0`).
In particular, while the 16-bit key-addition XOR `keyAddEquiv` satisfies `K_add⁻¹ = K_add`, the
80-bit key-schedule step `K_{i>5}` does not satisfy `K⁻¹ = K`. -/
theorem not_keyScheduleStep_involutive : ¬ Function.Involutive keyScheduleStep := by
  intro hinv
  let k0 : BitString 80 := 0
  have h0 := congrArg (fun x ↦ (splitKey80Equiv x).1 (0 : Fin 40)) (hinv k0)
  rw [splitKey80Equiv_keyScheduleStep, splitKey80Equiv_keyScheduleStep] at h0
  have hzero1 : (splitKey80Equiv k0).1 = 0 := rfl
  have hzero2 : (splitKey80Equiv k0).2 = 0 := rfl
  have hrot0 : ∀ s : ℕ, rotL40 s (0 : BitString 40) = 0 := fun _ ↦ rfl
  simp only [show splitKey80Equiv k0 = (0, 0) from Prod.ext hzero1 hzero2,
    keySchedulePairEquiv_apply, hrot0, add_zero] at h0
  have hval : keySubLayerEquiv (rotL40 2 (keySubLayerEquiv 0)) (0 : Fin 40) = true := by
    have hnib0 : ∀ j : Fin 4, keySubLayerEquiv 0 ⟨4 * 0 + j.val, by omega⟩ =
        presentSbox 0 j := fun j ↦
      parallelSboxEquiv_nibble 10 0 0 j
    have hnib9 : ∀ j : Fin 4, keySubLayerEquiv 0 ⟨4 * 9 + j.val, by omega⟩ =
        presentSbox 0 j := fun j ↦
      parallelSboxEquiv_nibble 10 0 9 j
    have hstep := parallelSboxEquiv_nibble 10 (rotL40 2 (keySubLayerEquiv 0)) 0 0
    change parallelSboxEquiv 10 (rotL40 2 (keySubLayerEquiv 0))
      ⟨4 * (0 : Fin 10).val + (0 : Fin 4).val, by omega⟩ = true
    rw [hstep]
    have harg : (fun b : Fin 4 ↦
        rotL40 2 (keySubLayerEquiv 0) ⟨4 * (0 : Fin 10).val + b.val, by omega⟩) =
        ![true, true, false, false] := by
      funext b
      fin_cases b
      · have h := hnib9 2
        have hp : presentSbox 0 2 = true := by decide
        simpa [rotL40_apply, rotLPerm40, hp] using h
      · have h := hnib9 3
        have hp : presentSbox 0 3 = true := by decide
        simpa [rotL40_apply, rotLPerm40, hp] using h
      · have h := hnib0 0
        have hp : presentSbox 0 0 = false := by decide
        simpa [rotL40_apply, rotLPerm40, hp] using h
      · have h := hnib0 1
        have hp : presentSbox 0 1 = false := by decide
        simpa [rotL40_apply, rotLPerm40, hp] using h
    rw [harg]
    decide
  rw [hval] at h0
  simp at h0

/-- Half-swapped variant of `keySchedulePairEquiv` (`(L, M) ↦ (M₁, L₄)`). -/
def keySchedulePairSwapped : Equiv.Perm (BitString 40 × BitString 40) :=
  keySchedulePairEquiv.trans (Equiv.prodComm _ _)

/-- Formalization note (`main.tex:265-266`): even under half-swapping `(L, M) ↦ (M₁, L₄)`, the
80-bit key-schedule step is not an involution (on `(0, 0)`, bit `1` of the second half becomes
`true` after two steps). -/
theorem not_keyScheduleStepSwapped_involutive : ¬ Function.Involutive keySchedulePairSwapped := by
  intro hinv
  have h0 := congrArg (fun p ↦ p.1 (1 : Fin 40)) (hinv (0, 0))
  have hrot0 : ∀ s : ℕ, rotL40 s (0 : BitString 40) = 0 := fun _ ↦ rfl
  simp only [keySchedulePairSwapped, Equiv.trans_apply, Equiv.prodComm_apply,
    keySchedulePairEquiv_apply, hrot0, add_zero, Prod.swap_prod_mk] at h0
  have hval : rotL40 3 (keySubLayerEquiv 0) (1 : Fin 40) = true := by
    have hnib9 : keySubLayerEquiv 0 38 = presentSbox 0 2 :=
      parallelSboxEquiv_nibble 10 (0 : BitString 40) 9 2
    have hp : presentSbox 0 2 = true := by decide
    simpa [rotL40_apply, rotLPerm40, hp] using hnib9
  rw [hval] at h0
  simp at h0

/-- The `r`-th initial 16-bit subkey (`r : Fin 5`, corresponding to paper rounds `1..5`), sliced
directly from the 80-bit master key starting from the least significant bits (`main.tex:185`). -/
def initialSubkey (k : BitString 80) (r : Fin 5) : BitString 16 :=
  fun j ↦ k ⟨16 * r.val + j.val, by omega⟩

/-- Bit `j` of the `r`-th initial 16-bit subkey is bit `16 * r + j` of the 80-bit key. -/
@[simp]
theorem initialSubkey_apply (k : BitString 80) (r : Fin 5) (j : Fin 16) :
    initialSubkey k r j = k ⟨16 * r.val + j.val, by omega⟩ := by
  rfl

/-- The first 16 least significant bits of an 80-bit key state, used as the round subkey for
rounds `i > 5` (`main.tex:263`). -/
def extractLowSubkey (k : BitString 80) : BitString 16 :=
  fun j ↦ k ⟨j.val, by omega⟩

/-- Bit `j` of `extractLowSubkey k` is bit `j` of the 80-bit key state. -/
@[simp]
theorem extractLowSubkey_apply (k : BitString 80) (j : Fin 16) :
    extractLowSubkey k j = k ⟨j.val, by omega⟩ := by
  rfl

/-- The 32 16-bit round subkeys `[K_1, ..., K_32]` generated by SLIM from an 80-bit master key `k`
(`main.tex:185, 263`). -/
def slimSubkeys (k : BitString 80) : List (BitString 16) :=
  (List.finRange 5).map (initialSubkey k) ++
    (List.finRange 27).map (fun r ↦ extractLowSubkey (keyScheduleStep^[r.val + 1] k))

/-- SLIM produces exactly 32 round subkeys. -/
@[simp]
theorem length_slimSubkeys (k : BitString 80) : (slimSubkeys k).length = 32 := by
  simp [slimSubkeys]

/-- The final 80-bit key register state after the 27 key-schedule updates (`i = 6..32`). -/
def slimFinalKey (k : BitString 80) : BitString 80 :=
  keyScheduleStep^[27] k

/-- `slimFinalKey k` equals `27` iterations of `keyScheduleStep` on `k`. -/
theorem slimFinalKey_eq_iterate (k : BitString 80) :
    slimFinalKey k = keyScheduleStep^[27] k := by
  rfl

/-! ### 32-round SLIM Feistel Cipher (`main.tex:165, 195`) -/

/-- The list of 32 round functions `D ↦ P(S^{⊗4}(D ⊕ K_i))` for `i = 1, ..., 32`. -/
def slimRoundFunctions (k : BitString 80) : List (BitString 16 → BitString 16) :=
  (slimSubkeys k).map (fun subkey ↦ (kspEquiv subkey : BitString 16 → BitString 16))

/-- One SLIM Feistel round `(U_{i-1}, D_{i-1}) ↦ (D_{i-1}, U_{i-1} ⊕ P(S^{⊗4}(K_i ⊕ D_{i-1})))`
(`main.tex:195`), directly instantiated via `Cslib.Crypto.LubyRackoff.feistelRoundEquiv`. -/
def slimRoundEquiv (subkey : BitString 16) : Equiv.Perm (BitString 16 × BitString 16) :=
  feistelRoundEquiv (kspEquiv subkey)

/-- Evaluation of one SLIM Feistel round (`main.tex:195`):
`U_i = D_{i-1}` and `D_i = U_{i-1} ⊕ P(S^{⊗4}(K_i ⊕ D_{i-1}))`. -/
theorem slimRoundEquiv_apply (subkey u d : BitString 16) :
    slimRoundEquiv subkey (u, d) = (d, u + pBoxEquiv (subLayerEquiv (d + subkey))) := by
  rfl

/-- The full 32-round SLIM encryption permutation on `BitString 16 × BitString 16` (`32`-bit
blocks), built directly on `Cslib.Crypto.LubyRackoff.feistelNetwork`. -/
def slimEncryptEquiv (k : BitString 80) : Equiv.Perm (BitString 16 × BitString 16) :=
  feistelNetwork (slimRoundFunctions k)

/-- Splitting 32-round SLIM encryption into the initial 5 key-sliced rounds followed by the 27
key-scheduled rounds. -/
theorem slimEncryptEquiv_eq_trans (k : BitString 80) :
    slimEncryptEquiv k =
      (feistelNetwork ((List.finRange 5).map fun r ↦
        (kspEquiv (initialSubkey k r) : BitString 16 → BitString 16))).trans
      (feistelNetwork ((List.finRange 27).map fun r ↦
        (kspEquiv (extractLowSubkey (keyScheduleStep^[r.val + 1] k)) :
          BitString 16 → BitString 16))) := by
  simp only [slimEncryptEquiv, slimRoundFunctions, slimSubkeys, List.map_append, List.map_map,
    feistelNetwork_append]
  rfl

/-- SLIM decryption equals Feistel encryption with the 32 round subkeys in reverse order,
conjugated by swapping the two 16-bit halves (`main.tex:165`), proved directly from
`Cslib.Crypto.LubyRackoff.prodComm_trans_feistelNetwork_reverse_trans_prodComm`. -/
theorem slimDecrypt_eq_reverse_subkeys (k : BitString 80) :
    (Equiv.prodComm (BitString 16) (BitString 16)).trans
      ((feistelNetwork (slimRoundFunctions k).reverse).trans
        (Equiv.prodComm (BitString 16) (BitString 16))) =
      (slimEncryptEquiv k).symm :=
  prodComm_trans_feistelNetwork_reverse_trans_prodComm
    (fun x ↦ neg_eq_iff_add_eq_zero.mpr (BitString.add_self x)) (slimRoundFunctions k)

/-- SLIM encryption is bijective for every 80-bit key. -/
theorem bijective_slimEncrypt (k : BitString 80) : Function.Bijective (slimEncryptEquiv k) :=
  (slimEncryptEquiv k).bijective

end Papers.arxiv_2412_10835
