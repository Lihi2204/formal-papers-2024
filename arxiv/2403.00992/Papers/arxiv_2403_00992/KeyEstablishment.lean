module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Adrián Lizama-Pérez, "Introducing a
   Novel Quantum-Resistant Secret Key Establishment Method", arXiv:2403.00992 (v1),
   https://arxiv.org/abs/2403.00992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00992.ModularPrelims

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Key Establishment Protocol and Algebraic Correctness

This module formalizes the public parameters, private and public key structures, integer Bézout
key representation, three-step key-establishment protocol, and algebraic key-agreement theorems
for the secret key establishment method of Luis Adrián Lizama-Pérez (`arXiv:2403.00992v1`).

## Main declarations

* `PublicParams`, `PublicParams.g_ne_zero`: public prime modulus `p` and primitive
  `(p - 1)`-th root of unity `g` in `ZMod p`.
* `PrivateKey`, `PrivateKey.w`, `PrivateKey.w_mul_sum`, `PrivateKey.sum_mul_w`,
  `PrivateKey.w_isUnit`, `PrivateKey.exists_int_bezout`, `PrivateKey.ofIntBezout`:
  private key triple `(x, y, z)` in `ZMod (p - 1)` with `IsUnit (x + y)`, modular inverse
  `w = (x + y)⁻¹`, and integer Bézout representation.
* `PublicKey`: public key pair `(P, Q)` in `ZMod p`.
* `publicKeyOf`, `publicKeyOf_P`, `publicKeyOf_Q`, `publicKeyOf_P_ne_zero`,
  `publicKeyOf_Q_ne_zero`: derivation of a user's public key `(g^(x+z), g^(y+z))`.
* `pairwiseGen`, `pairwiseGen_def`, `pairwiseGen_comm`, `pairwiseGen_ne_zero`:
  symmetric pairwise generator `g^(xA * xB + yA * yB)` in `ZMod p`.
* `step1Combine`, `step1Combine_def`, `step1Combine_eq`, `step1Combine_ne_zero`:
  first protocol combination step `P_A^x_B * Q_A^y_B`.
* `step2Mask`, `step2Mask_def`, `step2Mask_eq`, `step2Mask_eq_modPow`:
  second protocol masking step raising the combined value to `w_B`.
* `step3Derive`, `step3Derive_def`, `step3Derive_eq`:
  third protocol unblinding and shared-key derivation step.
* `kem_key_agreement`, `kem_key_agreement_int`:
  algebraic key-agreement theorems over `ZMod (p - 1)` and integer Bézout representatives.
* `params7`, `aliceKey7`, `bobKey7`, `kem_witness7`:
  concrete intended-domain key-agreement witness over `ZMod 7` with primitive root `3`.

## Source correspondence

Formalizes the key establishment algorithm and algebraic correctness of key agreement in
`SECRET.tex` (`arXiv:2403.00992v1`).
-/

@[expose] public section

namespace Papers.arxiv_2403_00992

section DomainStructures

/-- Public parameters for the key establishment protocol, consisting of a prime modulus `p`
and a primitive `(p - 1)`-th root of unity `g` in `ZMod p`. -/
@[ext]
structure PublicParams where
  /-- Prime modulus `p`. -/
  p : ℕ
  /-- Public generator `g` in `ZMod p`. -/
  g : ZMod p
  /-- Primality witness for `p`. -/
  prime_p : p.Prime
  /-- Witness that `g` is a primitive `(p - 1)`-th root of unity modulo `p`. -/
  primitiveRoot_g : IsPrimitiveRoot g (p - 1)

/-- Typeclass instance providing `Fact params.p.Prime` from `PublicParams`. -/
instance (params : PublicParams) : Fact params.p.Prime :=
  ⟨params.prime_p⟩

/-- The public generator `params.g` is nonzero in `ZMod params.p`. -/
theorem PublicParams.g_ne_zero (params : PublicParams) : params.g ≠ 0 :=
  isPrimitiveRoot_ne_zero params.primitiveRoot_g

/-- Private key `(x, y, z)` for a participant in the key establishment protocol modulo `p`,
where `x + y` is a unit in `ZMod (p - 1)`. -/
@[ext]
structure PrivateKey (p : ℕ) where
  /-- First secret exponent `x` in `ZMod (p - 1)`. -/
  x : ZMod (p - 1)
  /-- Second secret exponent `y` in `ZMod (p - 1)`. -/
  y : ZMod (p - 1)
  /-- Blinding secret exponent `z` in `ZMod (p - 1)`. -/
  z : ZMod (p - 1)
  /-- Witness that `x + y` is invertible in `ZMod (p - 1)`. -/
  sum_isUnit : IsUnit (x + y)

/-- Multiplicative inverse `w = (x + y)⁻¹` in `ZMod (p - 1)` associated with a private key. -/
noncomputable def PrivateKey.w {p : ℕ} (sk : PrivateKey p) : ZMod (p - 1) :=
  (sk.sum_isUnit.unit⁻¹ : (ZMod (p - 1))ˣ)

/-- Multiplying `sk.w` on the left by `sk.x + sk.y` equals `1` in `ZMod (p - 1)`. -/
@[simp]
theorem PrivateKey.w_mul_sum {p : ℕ} (sk : PrivateKey p) :
    sk.w * (sk.x + sk.y) = 1 :=
  sk.sum_isUnit.val_inv_mul

/-- Multiplying `sk.x + sk.y` on the right by `sk.w` equals `1` in `ZMod (p - 1)`. -/
@[simp]
theorem PrivateKey.sum_mul_w {p : ℕ} (sk : PrivateKey p) :
    (sk.x + sk.y) * sk.w = 1 :=
  sk.sum_isUnit.mul_val_inv

/-- The inverse exponent `sk.w` is a unit in `ZMod (p - 1)`. -/
theorem PrivateKey.w_isUnit {p : ℕ} (sk : PrivateKey p) : IsUnit sk.w :=
  sk.sum_isUnit.unit⁻¹.isUnit

/-- Every private key `sk` for `1 < p` admits integer witnesses `wInt` and `uInt` satisfying
the Bézout identity `wInt * (sk.x.val + sk.y.val) = uInt * (p - 1) + 1`. -/
theorem PrivateKey.exists_int_bezout {p : ℕ} (hp : 1 < p) (sk : PrivateKey p) :
    ∃ wInt uInt : ℤ, (wInt : ZMod (p - 1)) = sk.w ∧
      wInt * ((sk.x.val : ℤ) + (sk.y.val : ℤ)) = uInt * ((p : ℤ) - 1) + 1 := by
  have hne : NeZero (p - 1) := ⟨by omega⟩
  refine ⟨(sk.w.val : ℤ), ?_⟩
  have hk :
      (((sk.w.val : ℤ) * ((sk.x.val : ℤ) + (sk.y.val : ℤ)) - 1 : ℤ) : ZMod (p - 1)) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      sk.w_mul_sum, sub_self]
  obtain ⟨uInt, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p - 1)).1 hk
  refine ⟨uInt, by simp, ?_⟩
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  rw [hp1] at hu
  rw [sub_eq_iff_eq_add.1 hu, mul_comm]

/-- Constructs a `PrivateKey p` for `1 < p` from integer representatives
`(xInt, yInt, zInt, wInt, uInt)` satisfying `wInt * (xInt + yInt) = uInt * (p - 1) + 1`. -/
def PrivateKey.ofIntBezout {p : ℕ} (hp : 1 < p)
    (xInt yInt zInt wInt uInt : ℤ)
    (hbez : wInt * (xInt + yInt) = uInt * ((p : ℤ) - 1) + 1) :
    PrivateKey p where
  x := (xInt : ZMod (p - 1))
  y := (yInt : ZMod (p - 1))
  z := (zInt : ZMod (p - 1))
  sum_isUnit := by
    refine isUnit_iff_exists_inv.mpr ⟨(wInt : ZMod (p - 1)), ?_⟩
    have hp1 : (p : ℤ) - 1 = ((p - 1 : ℕ) : ℤ) := by omega
    have hcast : (((xInt + yInt) * wInt : ℤ) : ZMod (p - 1)) = 1 := by
      rw [mul_comm, hbez, hp1]
      push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add]
    simpa [Int.cast_mul, Int.cast_add] using hcast

/-- The `x` field of `PrivateKey.ofIntBezout` is the residue of `xInt` modulo `p - 1`. -/
@[simp]
theorem PrivateKey.ofIntBezout_x {p : ℕ} (hp : 1 < p)
    (xInt yInt zInt wInt uInt : ℤ)
    (hbez : wInt * (xInt + yInt) = uInt * ((p : ℤ) - 1) + 1) :
    (PrivateKey.ofIntBezout hp xInt yInt zInt wInt uInt hbez).x =
      (xInt : ZMod (p - 1)) :=
  rfl

/-- The `y` field of `PrivateKey.ofIntBezout` is the residue of `yInt` modulo `p - 1`. -/
@[simp]
theorem PrivateKey.ofIntBezout_y {p : ℕ} (hp : 1 < p)
    (xInt yInt zInt wInt uInt : ℤ)
    (hbez : wInt * (xInt + yInt) = uInt * ((p : ℤ) - 1) + 1) :
    (PrivateKey.ofIntBezout hp xInt yInt zInt wInt uInt hbez).y =
      (yInt : ZMod (p - 1)) :=
  rfl

/-- The `z` field of `PrivateKey.ofIntBezout` is the residue of `zInt` modulo `p - 1`. -/
@[simp]
theorem PrivateKey.ofIntBezout_z {p : ℕ} (hp : 1 < p)
    (xInt yInt zInt wInt uInt : ℤ)
    (hbez : wInt * (xInt + yInt) = uInt * ((p : ℤ) - 1) + 1) :
    (PrivateKey.ofIntBezout hp xInt yInt zInt wInt uInt hbez).z =
      (zInt : ZMod (p - 1)) :=
  rfl

private lemma privateKey_w_eq_of_mul {p : ℕ} (sk : PrivateKey p) {c : ZMod (p - 1)}
    (hc : (sk.x + sk.y) * c = 1) : sk.w = c := by
  calc
    sk.w = sk.w * 1 := (mul_one sk.w).symm
    _ = sk.w * ((sk.x + sk.y) * c) := by rw [hc]
    _ = (sk.w * (sk.x + sk.y)) * c := (mul_assoc _ _ _).symm
    _ = 1 * c := by rw [sk.w_mul_sum]
    _ = c := one_mul _

/-- The inverse exponent `w` of `PrivateKey.ofIntBezout` is the residue of `wInt` modulo
`p - 1`. -/
@[simp]
theorem PrivateKey.ofIntBezout_w {p : ℕ} (hp : 1 < p)
    (xInt yInt zInt wInt uInt : ℤ)
    (hbez : wInt * (xInt + yInt) = uInt * ((p : ℤ) - 1) + 1) :
    (PrivateKey.ofIntBezout hp xInt yInt zInt wInt uInt hbez).w =
      (wInt : ZMod (p - 1)) := by
  let sk := PrivateKey.ofIntBezout hp xInt yInt zInt wInt uInt hbez
  have hp1 : (p : ℤ) - 1 = ((p - 1 : ℕ) : ℤ) := by omega
  refine privateKey_w_eq_of_mul sk ?_
  rw [PrivateKey.ofIntBezout_x, PrivateKey.ofIntBezout_y, ← Int.cast_add, ← Int.cast_mul,
    mul_comm, hbez, hp1]
  push_cast
  rw [ZMod.natCast_self, mul_zero, zero_add]

/-- Public key `(P, Q)` for a participant in the key establishment protocol modulo `p`. -/
@[ext]
structure PublicKey (p : ℕ) where
  /-- First public key component `P = g ^ (x + z) mod p`. -/
  P : ZMod p
  /-- Second public key component `Q = g ^ (y + z) mod p`. -/
  Q : ZMod p

end DomainStructures

section ProtocolOperations

/-- Derives a participant's public key `(g ^ (x + z), g ^ (y + z))` in `ZMod params.p`
from public parameters `params` and a private key `sk`. -/
def publicKeyOf (params : PublicParams) (sk : PrivateKey params.p) : PublicKey params.p :=
  ⟨modPow params.g (sk.x + sk.z), modPow params.g (sk.y + sk.z)⟩

/-- First component `P` of `publicKeyOf params sk`. -/
@[simp]
theorem publicKeyOf_P (params : PublicParams) (sk : PrivateKey params.p) :
    (publicKeyOf params sk).P = modPow params.g (sk.x + sk.z) :=
  rfl

/-- Second component `Q` of `publicKeyOf params sk`. -/
@[simp]
theorem publicKeyOf_Q (params : PublicParams) (sk : PrivateKey params.p) :
    (publicKeyOf params sk).Q = modPow params.g (sk.y + sk.z) :=
  rfl

/-- The first component `(publicKeyOf params sk).P` is nonzero in `ZMod params.p`. -/
theorem publicKeyOf_P_ne_zero (params : PublicParams) (sk : PrivateKey params.p) :
    (publicKeyOf params sk).P ≠ 0 :=
  modPow_ne_zero params.g_ne_zero (sk.x + sk.z)

/-- The second component `(publicKeyOf params sk).Q` is nonzero in `ZMod params.p`. -/
theorem publicKeyOf_Q_ne_zero (params : PublicParams) (sk : PrivateKey params.p) :
    (publicKeyOf params sk).Q ≠ 0 :=
  modPow_ne_zero params.g_ne_zero (sk.y + sk.z)

/-- Symmetric pairwise generator `g ^ (skA.x * skB.x + skA.y * skB.y)` in `ZMod params.p`
for two participants with private keys `skA` and `skB`. -/
def pairwiseGen (params : PublicParams) (skA skB : PrivateKey params.p) : ZMod params.p :=
  modPow params.g (skA.x * skB.x + skA.y * skB.y)

/-- Definitional unfolding of `pairwiseGen`. -/
theorem pairwiseGen_def (params : PublicParams) (skA skB : PrivateKey params.p) :
    pairwiseGen params skA skB = modPow params.g (skA.x * skB.x + skA.y * skB.y) :=
  rfl

/-- Symmetry of the pairwise generator `pairwiseGen params skA skB` in `skA` and `skB`. -/
theorem pairwiseGen_comm (params : PublicParams) (skA skB : PrivateKey params.p) :
    pairwiseGen params skA skB = pairwiseGen params skB skA := by
  rw [pairwiseGen_def, pairwiseGen_def, mul_comm skA.x skB.x, mul_comm skA.y skB.y]

/-- The pairwise generator `pairwiseGen params skA skB` is nonzero in `ZMod params.p`. -/
theorem pairwiseGen_ne_zero (params : PublicParams) (skA skB : PrivateKey params.p) :
    pairwiseGen params skA skB ≠ 0 :=
  modPow_ne_zero params.g_ne_zero _

/-- First protocol combination step: given peer public key `pkA` and local private key `skB`,
computes `pkA.P ^ skB.x * pkA.Q ^ skB.y` in `ZMod p`. -/
def step1Combine {p : ℕ} (pkA : PublicKey p) (skB : PrivateKey p) : ZMod p :=
  modPow pkA.P skB.x * modPow pkA.Q skB.y

/-- Definitional unfolding of `step1Combine`. -/
theorem step1Combine_def {p : ℕ} (pkA : PublicKey p) (skB : PrivateKey p) :
    step1Combine pkA skB = modPow pkA.P skB.x * modPow pkA.Q skB.y :=
  rfl

/-- Expresses `step1Combine (publicKeyOf params skA) skB` as the product of
`pairwiseGen params skA skB` and the blinded power `g ^ (skA.z * (skB.x + skB.y))`. -/
theorem step1Combine_eq (params : PublicParams) (skA skB : PrivateKey params.p) :
    step1Combine (publicKeyOf params skA) skB =
      pairwiseGen params skA skB * modPow params.g (skA.z * (skB.x + skB.y)) := by
  rw [step1Combine_def, publicKeyOf_P, publicKeyOf_Q, pairwiseGen_def]
  have hg := params.g_ne_zero
  rw [← modPow_mul hg, ← modPow_mul hg, ← modPow_add hg, ← modPow_add hg]
  congr 1
  ring

/-- The intermediate value `step1Combine (publicKeyOf params skA) skB` is nonzero in
`ZMod params.p`. -/
theorem step1Combine_ne_zero (params : PublicParams) (skA skB : PrivateKey params.p) :
    step1Combine (publicKeyOf params skA) skB ≠ 0 := by
  rw [step1Combine_eq]
  exact mul_ne_zero (pairwiseGen_ne_zero params skA skB) (modPow_ne_zero params.g_ne_zero _)

/-- Second protocol masking step: raises `step1Combine pkA skB` to `skB.w` in `ZMod p`. -/
noncomputable def step2Mask {p : ℕ} (pkA : PublicKey p) (skB : PrivateKey p) : ZMod p :=
  modPow (step1Combine pkA skB) skB.w

/-- Definitional unfolding of `step2Mask`. -/
theorem step2Mask_def {p : ℕ} (pkA : PublicKey p) (skB : PrivateKey p) :
    step2Mask pkA skB = modPow (step1Combine pkA skB) skB.w :=
  rfl

/-- Expresses `step2Mask (publicKeyOf params skA) skB` as a single modular power of
`params.g`. -/
theorem step2Mask_eq_modPow (params : PublicParams) (skA skB : PrivateKey params.p) :
    step2Mask (publicKeyOf params skA) skB =
      modPow params.g (skB.w * (skA.x * skB.x + skA.y * skB.y) + skA.z) := by
  rw [step2Mask_def, step1Combine_eq, pairwiseGen_def]
  have hg := params.g_ne_zero
  rw [← modPow_add hg, ← modPow_mul hg]
  congr 1
  calc
    (skA.x * skB.x + skA.y * skB.y + skA.z * (skB.x + skB.y)) * skB.w
      = skB.w * (skA.x * skB.x + skA.y * skB.y) + skA.z * ((skB.x + skB.y) * skB.w) := by ring
    _ = skB.w * (skA.x * skB.x + skA.y * skB.y) + skA.z := by rw [skB.sum_mul_w, mul_one]

/-- Expresses `step2Mask (publicKeyOf params skA) skB` as
`modPow (pairwiseGen params skA skB) skB.w * modPow params.g skA.z`. -/
theorem step2Mask_eq (params : PublicParams) (skA skB : PrivateKey params.p) :
    step2Mask (publicKeyOf params skA) skB =
      modPow (pairwiseGen params skA skB) skB.w * modPow params.g skA.z := by
  rw [step2Mask_eq_modPow, pairwiseGen_def]
  have hg := params.g_ne_zero
  rw [modPow_add hg, ← modPow_mul hg, mul_comm skB.w]

/-- Third protocol step: removes the participant's blinding factor `(g ^ skA.z)⁻¹` from the
received message `msgFromB` and raises the result to `skA.w`. -/
noncomputable def step3Derive (params : PublicParams) (skA : PrivateKey params.p)
    (msgFromB : ZMod params.p) : ZMod params.p :=
  modPow (msgFromB * (modPow params.g skA.z)⁻¹) skA.w

/-- Definitional unfolding of `step3Derive`. -/
theorem step3Derive_def (params : PublicParams) (skA : PrivateKey params.p)
    (msgFromB : ZMod params.p) :
    step3Derive params skA msgFromB = modPow (msgFromB * (modPow params.g skA.z)⁻¹) skA.w :=
  rfl

/-- Evaluates the shared secret derived by `skA` upon receiving Bob's masked response
`step2Mask (publicKeyOf params skA) skB` as
`modPow params.g (skA.w * skB.w * (skA.x * skB.x + skA.y * skB.y))`. -/
theorem step3Derive_eq (params : PublicParams) (skA skB : PrivateKey params.p) :
    step3Derive params skA (step2Mask (publicKeyOf params skA) skB) =
      modPow params.g (skA.w * skB.w * (skA.x * skB.x + skA.y * skB.y)) := by
  rw [step3Derive_def, step2Mask_eq_modPow]
  have hg := params.g_ne_zero
  rw [modPow_add hg, mul_assoc, mul_inv_cancel₀ (modPow_ne_zero hg skA.z), mul_one,
    ← modPow_mul hg]
  congr 1
  ring

/-- Key agreement for the three-step key establishment protocol: Alice and Bob derive identical
shared secret keys in `ZMod params.p`. -/
theorem kem_key_agreement (params : PublicParams) (skA skB : PrivateKey params.p) :
    step3Derive params skA (step2Mask (publicKeyOf params skA) skB) =
      step3Derive params skB (step2Mask (publicKeyOf params skB) skA) := by
  rw [step3Derive_eq params skA skB, step3Derive_eq params skB skA]
  congr 1
  ring

/-- Integer-exponent formulation of intermediate unblinding and key agreement for integer
private-key witnesses satisfying the Bézout congruences modulo `params.p - 1`. -/
theorem kem_key_agreement_int (params : PublicParams)
    (xA yA zA wA uA xB yB zB wB uB : ℤ)
    (hA : wA * (xA + yA) = uA * ((params.p : ℤ) - 1) + 1)
    (hB : wB * (xB + yB) = uB * ((params.p : ℤ) - 1) + 1) :
    ((params.g ^ (xB + zB)) ^ xA * (params.g ^ (yB + zB)) ^ yA) ^ wA *
        (params.g ^ zB)⁻¹ =
      (params.g ^ (xA * xB + yA * yB)) ^ wA ∧
    (((params.g ^ (xB + zB)) ^ xA * (params.g ^ (yB + zB)) ^ yA) ^ wA *
        (params.g ^ zB)⁻¹) ^ wB =
      (((params.g ^ (xA + zA)) ^ xB * (params.g ^ (yA + zA)) ^ yB) ^ wB *
        (params.g ^ zA)⁻¹) ^ wA := by
  let hp := params.prime_p.one_lt
  let skA := PrivateKey.ofIntBezout hp xA yA zA wA uA hA
  let skB := PrivateKey.ofIntBezout hp xB yB zB wB uB hB
  have hg := params.g_ne_zero
  have step2_int :
      ∀ (x1 y1 z1 w1 u1 x2 y2 z2 w2 u2 : ℤ)
        (h1 : w1 * (x1 + y1) = u1 * ((params.p : ℤ) - 1) + 1)
        (h2 : w2 * (x2 + y2) = u2 * ((params.p : ℤ) - 1) + 1),
        ((params.g ^ (x2 + z2)) ^ x1 * (params.g ^ (y2 + z2)) ^ y1) ^ w1 =
          step2Mask
            (publicKeyOf params (PrivateKey.ofIntBezout hp x2 y2 z2 w2 u2 h2))
            (PrivateKey.ofIntBezout hp x1 y1 z1 w1 u1 h1) := by
    intro x1 y1 z1 w1 u1 x2 y2 z2 w2 u2 h1 h2
    let k1 := PrivateKey.ofIntBezout hp x1 y1 z1 w1 u1 h1
    let k2 := PrivateKey.ofIntBezout hp x2 y2 z2 w2 u2 h2
    have hP : params.g ^ (x2 + z2) = (publicKeyOf params k2).P := by
      rw [publicKeyOf_P, PrivateKey.ofIntBezout_x, PrivateKey.ofIntBezout_z,
        ← Int.cast_add, modPow_intCast hg]
    have hQ : params.g ^ (y2 + z2) = (publicKeyOf params k2).Q := by
      rw [publicKeyOf_Q, PrivateKey.ofIntBezout_y, PrivateKey.ofIntBezout_z,
        ← Int.cast_add, modPow_intCast hg]
    rw [hP, hQ, ← modPow_intCast (publicKeyOf_P_ne_zero params k2),
      ← modPow_intCast (publicKeyOf_Q_ne_zero params k2),
      ← PrivateKey.ofIntBezout_x hp x1 y1 z1 w1 u1 h1,
      ← PrivateKey.ofIntBezout_y hp x1 y1 z1 w1 u1 h1,
      ← step1Combine_def, ← modPow_intCast (step1Combine_ne_zero params k2 k1),
      ← PrivateKey.ofIntBezout_w hp x1 y1 z1 w1 u1 h1, ← step2Mask_def]
  have step3_int :
      ∀ (x1 y1 z1 w1 u1 x2 y2 z2 w2 u2 : ℤ)
        (h1 : w1 * (x1 + y1) = u1 * ((params.p : ℤ) - 1) + 1)
        (h2 : w2 * (x2 + y2) = u2 * ((params.p : ℤ) - 1) + 1),
        (((params.g ^ (x2 + z2)) ^ x1 * (params.g ^ (y2 + z2)) ^ y1) ^ w1 *
            (params.g ^ z2)⁻¹) ^ w2 =
          step3Derive params
            (PrivateKey.ofIntBezout hp x2 y2 z2 w2 u2 h2)
            (step2Mask
              (publicKeyOf params (PrivateKey.ofIntBezout hp x2 y2 z2 w2 u2 h2))
              (PrivateKey.ofIntBezout hp x1 y1 z1 w1 u1 h1)) := by
    intro x1 y1 z1 w1 u1 x2 y2 z2 w2 u2 h1 h2
    let k1 := PrivateKey.ofIntBezout hp x1 y1 z1 w1 u1 h1
    let k2 := PrivateKey.ofIntBezout hp x2 y2 z2 w2 u2 h2
    rw [step2_int x1 y1 z1 w1 u1 x2 y2 z2 w2 u2 h1 h2, ← modPow_intCast hg z2,
      ← PrivateKey.ofIntBezout_z hp x2 y2 z2 w2 u2 h2]
    have hne : step2Mask (publicKeyOf params k2) k1 * (modPow params.g k2.z)⁻¹ ≠ 0 := by
      rw [step2Mask_eq params k2 k1, mul_assoc,
        mul_inv_cancel₀ (modPow_ne_zero hg k2.z), mul_one]
      exact modPow_ne_zero (pairwiseGen_ne_zero params k2 k1) k1.w
    rw [← modPow_intCast hne w2, ← PrivateKey.ofIntBezout_w hp x2 y2 z2 w2 u2 h2,
      ← step3Derive_def]
  refine ⟨?_, ?_⟩
  · rw [step2_int xA yA zA wA uA xB yB zB wB uB hA hB, ← modPow_intCast hg zB,
      ← PrivateKey.ofIntBezout_z hp xB yB zB wB uB hB, step2Mask_eq params skB skA,
      mul_assoc, mul_inv_cancel₀ (modPow_ne_zero hg skB.z), mul_one,
      pairwiseGen_comm params skB skA, pairwiseGen_def]
    have hxy : ((xA * xB + yA * yB : ℤ) : ZMod (params.p - 1)) =
        skA.x * skB.x + skA.y * skB.y := by
      rw [PrivateKey.ofIntBezout_x, PrivateKey.ofIntBezout_y,
        PrivateKey.ofIntBezout_x, PrivateKey.ofIntBezout_y]
      push_cast
      rfl
    rw [← hxy, modPow_intCast hg, ← modPow_intCast (zpow_ne_zero _ hg) wA,
      ← PrivateKey.ofIntBezout_w hp xA yA zA wA uA hA]
  · rw [step3_int xA yA zA wA uA xB yB zB wB uB hA hB,
      step3_int xB yB zB wB uB xA yA zA wA uA hB hA,
      kem_key_agreement params skB skA]

end ProtocolOperations

section ConcreteWitness

/-- Concrete public parameters with prime modulus `p = 7` and primitive root `g = 3`. -/
def params7 : PublicParams where
  p := 7
  g := 3
  prime_p := by norm_num
  primitiveRoot_g := by
    refine IsPrimitiveRoot.mk_of_lt (3 : ZMod 7) (by norm_num) (by decide) ?_
    intro l _ hl
    interval_cases l <;> decide

/-- Concrete private key for Alice modulo `7` with `(x, y, z) = (1, 0, 2)`. -/
def aliceKey7 : PrivateKey 7 where
  x := 1
  y := 0
  z := 2
  sum_isUnit := isUnit_iff_exists_inv.mpr ⟨1, by decide⟩

/-- Concrete private key for Bob modulo `7` with `(x, y, z) = (2, 3, 1)`. -/
def bobKey7 : PrivateKey 7 where
  x := 2
  y := 3
  z := 1
  sum_isUnit := isUnit_iff_exists_inv.mpr ⟨5, by decide⟩

/-- Concrete key-agreement witness over `params7`, proving that Alice and Bob derive the
identical non-trivial shared key `4 : ZMod 7`. -/
theorem kem_witness7 :
    step3Derive params7 aliceKey7 (step2Mask (publicKeyOf params7 aliceKey7) bobKey7) =
      step3Derive params7 bobKey7 (step2Mask (publicKeyOf params7 bobKey7) aliceKey7) ∧
    step3Derive params7 aliceKey7 (step2Mask (publicKeyOf params7 aliceKey7) bobKey7) =
      (4 : ZMod 7) := by
  refine ⟨kem_key_agreement params7 aliceKey7 bobKey7, ?_⟩
  have hwA : aliceKey7.w = (1 : ZMod 6) := privateKey_w_eq_of_mul aliceKey7 (by decide)
  have hwB : bobKey7.w = (5 : ZMod 6) := privateKey_w_eq_of_mul bobKey7 (by decide)
  have h3 := step3Derive_eq params7 aliceKey7 bobKey7
  erw [hwA, hwB] at h3
  rw [modPow_def] at h3
  have h4 : (3 : ZMod 7) ^ ((1 : ZMod 6) * 5 * (1 * 2 + 0 * 3)).val = 4 := by decide
  exact h3.trans h4

end ConcreteWitness

end Papers.arxiv_2403_00992
