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

public import Papers.arxiv_2403_00992.KeyEstablishment

import Mathlib.Tactic.Ring

/-!
# Security Analysis of the Key Establishment Method

This module formalizes the security analysis of the key establishment method of Luis Adrián
Lizama-Pérez (`arXiv:2403.00992v1`) under a discrete-logarithm oracle across three threat models:
public-key-only eavesdropping, passive channel transcript eavesdropping, and active/passive
key recovery by a malicious receiver.

## Main declarations

* `PublicKeyEquations`, `publicKeyEquations_def`, `publicKeyEquations_iff_publicKeyOf`,
  `publicKeyEquations_param`: linear equation system induced by a user's public key `(P, Q)` in
  `ZMod (p - 1)` and its one-parameter solution family.
* `exists_distinct_privateKey_same_publicKey`, `privateKey_unique_of_p_eq_two`: non-uniqueness
  of the private key given only the public key for primes `p ≥ 3` and uniqueness when `p = 2`.
* `ChannelEquations`, `channelEquations_def`, `channelEquations_iff_transcript`,
  `channelEquations_linear_reduction`, `channelEquations_unique_of_isUnit`: six-equation
  channel-transcript system, algebraic elimination reducing it to linear equations for `skA.z`
  and `skB.z`, and unique key recovery whenever `2 * c₅ - c₃ - c₄` and `2 * c₆ - c₁ - c₂`
  are units in `ZMod (p - 1)`.
* `erratum_channelAnalysis_counterexample`, `aliceAmbKey7`, `aliceAmbKey7'`, `bobAmbKey7`,
  `channelAnalysis_ambiguous_witness7`: unique-recovery counterexample on the concrete key pair
  `(aliceKey7, bobKey7)` over `params7`, together with an ambiguous key-pair witness showing
  sharpness of the unit condition.
* `MaliciousReceiverEquations`, `maliciousReceiverEquations_def`,
  `maliciousReceiverEquations_iff_key`, `maliciousReceiverEquations_linear_reduction`,
  `maliciousReceiverEquations_unique_of_isUnit`,
  `maliciousReceiver_active_recovery_of_diff_isUnit`: three-equation system for a malicious
  receiver knowing `(xE, yE)` and the shared secret key, linear reduction for `skA.z`, unique
  recovery when `2 * c₃ - xE - yE` is a unit, and active key recovery whenever `skA.x - skA.y` is
  a unit in `ZMod (p - 1)`.
* `erratum_secretKeyAnalysis_counterexample`, `secretKeyAnalysis_ambiguous_witness7`: unique
  recovery of `aliceKey7` by `bobKey7` over `params7`, together with an ambiguous key witness
  indistinguishable to every receiver `skE : PrivateKey 7`.

## Source correspondence

Formalizes the public-key analysis, channel analysis, and malicious-receiver secret-key analysis
in `SECRET.tex` (`arXiv:2403.00992v1`).

## Formalization notes

Two discrepancies in the security analysis of `arXiv:2403.00992v1` are documented and repaired:
1. In the channel analysis, the text treats `w_a` and `w_b` as independent variables, concluding
   that a system of six equations in eight variables prevents an eavesdropper with a
   discrete-logarithm oracle from recovering the private keys. Because `w_a = (x_a + y_a)⁻¹` and
   `w_b = (x_b + y_b)⁻¹` in `ZMod (p - 1)`, eliminating `x_a, y_a, x_b, y_b` yields linear
   equations `(2 * c₅ - c₃ - c₄) * z_a = c₅ * (c₁ + c₂) - (c₁ * c₃ + c₂ * c₄)` and
   `(2 * c₆ - c₁ - c₂) * z_b = c₆ * (c₃ + c₄) - (c₁ * c₃ + c₂ * c₄)`, which uniquely determine
   both private keys whenever `2 * c₅ - c₃ - c₄` and `2 * c₆ - c₁ - c₂` are units in
   `ZMod (p - 1)` (`channelEquations_unique_of_isUnit`, `erratum_channelAnalysis_counterexample`).
2. In the malicious-receiver secret-key analysis, the text similarly treats `w_a` as an
   independent variable in a system of three equations in four variables. Eliminating `x_a, y_a`
   yields `(2 * c₃ - x_e - y_e) * z_a = c₃ * (c₁ + c₂) - (c₁ * x_e + c₂ * y_e)` with leading
   coefficient `w_a * (x_a - y_a) * (x_e - y_e)`, which uniquely determines Alice's private key
   whenever `2 * c₃ - x_e - y_e` is a unit (`maliciousReceiverEquations_unique_of_isUnit`,
   `erratum_secretKeyAnalysis_counterexample`) and allows active recovery by choosing
   `(x_e, y_e, z_e) = (1, 0, 0)` whenever `x_a - y_a` is a unit
   (`maliciousReceiver_active_recovery_of_diff_isUnit`).
-/

@[expose] public section

namespace Papers.arxiv_2403_00992

private lemma privateKey_w_eq_of_mul {p : ℕ} (sk : PrivateKey p) {c : ZMod (p - 1)}
    (hc : (sk.x + sk.y) * c = 1) : sk.w = c := by
  calc
    sk.w = sk.w * 1 := (mul_one sk.w).symm
    _ = sk.w * ((sk.x + sk.y) * c) := by rw [hc]
    _ = (sk.w * (sk.x + sk.y)) * c := (mul_assoc _ _ _).symm
    _ = 1 * c := by rw [sk.w_mul_sum]
    _ = c := one_mul _

section PublicKeySecurity

/-- System of linear equations `sk.x + sk.z = c₁` and `sk.y + sk.z = c₂` in `ZMod (p - 1)`
induced by a public key `(g ^ c₁, g ^ c₂)`. -/
def PublicKeyEquations {p : ℕ} (c₁ c₂ : ZMod (p - 1)) (sk : PrivateKey p) : Prop :=
  sk.x + sk.z = c₁ ∧ sk.y + sk.z = c₂

/-- Definitional unfolding of `PublicKeyEquations`. -/
theorem publicKeyEquations_def {p : ℕ} (c₁ c₂ : ZMod (p - 1)) (sk : PrivateKey p) :
    PublicKeyEquations c₁ c₂ sk ↔ sk.x + sk.z = c₁ ∧ sk.y + sk.z = c₂ :=
  Iff.rfl

/-- A private key `sk` satisfies `PublicKeyEquations (skA.x + skA.z) (skA.y + skA.z) sk` if and
only if it generates the same public key as `skA` under `params`. -/
@[simp]
theorem publicKeyEquations_iff_publicKeyOf (params : PublicParams)
    (skA sk : PrivateKey params.p) :
    PublicKeyEquations (skA.x + skA.z) (skA.y + skA.z) sk ↔
      publicKeyOf params sk = publicKeyOf params skA := by
  rw [publicKeyEquations_def, PublicKey.ext_iff, publicKeyOf_P, publicKeyOf_Q,
    publicKeyOf_P, publicKeyOf_Q, modPow_eq_iff params.primitiveRoot_g,
    modPow_eq_iff params.primitiveRoot_g]

/-- Parametrization of `PublicKeyEquations c₁ c₂ sk` expressing `sk.x` and `sk.y` in terms of
`sk.z`. -/
theorem publicKeyEquations_param {p : ℕ} (c₁ c₂ : ZMod (p - 1)) (sk : PrivateKey p) :
    PublicKeyEquations c₁ c₂ sk ↔ sk.x = c₁ - sk.z ∧ sk.y = c₂ - sk.z := by
  rw [publicKeyEquations_def, eq_sub_iff_add_eq, eq_sub_iff_add_eq]

/-- For any public parameters with `3 ≤ params.p` and any private key `sk`, there exists a
strictly distinct private key `sk' ≠ sk` having the exact same public key. -/
theorem exists_distinct_privateKey_same_publicKey (params : PublicParams) (hp : 3 ≤ params.p)
    (sk : PrivateKey params.p) :
    ∃ sk' : PrivateKey params.p, sk' ≠ sk ∧ publicKeyOf params sk' = publicKeyOf params sk := by
  let sk' : PrivateKey params.p :=
    { x := -sk.y
      y := -sk.x
      z := sk.z + sk.x + sk.y
      sum_isUnit := by
        have hneg : (-sk.y) + (-sk.x) = -(sk.x + sk.y) := by ring
        rw [hneg]
        exact sk.sum_isUnit.neg }
  refine ⟨sk', ?_, ?_⟩
  · intro h
    have hx : sk'.x = sk.x := congrArg PrivateKey.x h
    have hsum : sk.x + sk.y = 0 := by
      calc
        sk.x + sk.y = -sk.y + sk.y := by rw [← hx]
        _ = 0 := neg_add_cancel sk.y
    have hu0 : IsUnit (0 : ZMod (params.p - 1)) := hsum ▸ sk.sum_isUnit
    have : Fact (1 < params.p - 1) := ⟨by omega⟩
    exact not_isUnit_zero hu0
  · exact (publicKeyEquations_iff_publicKeyOf params sk sk').1 ⟨by ring, by ring⟩

/-- When `params.p = 2`, `ZMod (params.p - 1)` is trivial and every two private keys coincide,
showing that the bound `3 ≤ params.p` in `exists_distinct_privateKey_same_publicKey` is sharp. -/
theorem privateKey_unique_of_p_eq_two (params : PublicParams) (hp : params.p = 2)
    (sk sk' : PrivateKey params.p) : sk' = sk := by
  have hp1 : params.p - 1 = 1 := by omega
  have : Subsingleton (ZMod (params.p - 1)) := by
    rw [hp1]
    infer_instance
  ext <;> exact Subsingleton.elim _ _

end PublicKeySecurity

section ChannelSecurity

/-- System of six equations in `ZMod (p - 1)` induced by the public keys of two users and the
two masked messages exchanged over the public channel. -/
def ChannelEquations {p : ℕ} (c₁ c₂ c₃ c₄ c₅ c₆ : ZMod (p - 1))
    (skA skB : PrivateKey p) : Prop :=
  skA.x + skA.z = c₁ ∧
  skA.y + skA.z = c₂ ∧
  skB.x + skB.z = c₃ ∧
  skB.y + skB.z = c₄ ∧
  skA.w * (skA.x * skB.x + skA.y * skB.y) + skB.z = c₅ ∧
  skB.w * (skA.x * skB.x + skA.y * skB.y) + skA.z = c₆

/-- Definitional unfolding of `ChannelEquations`. -/
theorem channelEquations_def {p : ℕ} (c₁ c₂ c₃ c₄ c₅ c₆ : ZMod (p - 1))
    (skA skB : PrivateKey p) :
    ChannelEquations c₁ c₂ c₃ c₄ c₅ c₆ skA skB ↔
      skA.x + skA.z = c₁ ∧
      skA.y + skA.z = c₂ ∧
      skB.x + skB.z = c₃ ∧
      skB.y + skB.z = c₄ ∧
      skA.w * (skA.x * skB.x + skA.y * skB.y) + skB.z = c₅ ∧
      skB.w * (skA.x * skB.x + skA.y * skB.y) + skA.z = c₆ :=
  Iff.rfl

/-- Equivalence between `ChannelEquations` for the transcript generated by `(skA, skB)` and
equality of the observed public keys and step-2 channel messages for `(skA', skB')`. -/
theorem channelEquations_iff_transcript (params : PublicParams)
    (skA skB skA' skB' : PrivateKey params.p) :
    ChannelEquations
        (skA.x + skA.z) (skA.y + skA.z) (skB.x + skB.z) (skB.y + skB.z)
        (skA.w * (skA.x * skB.x + skA.y * skB.y) + skB.z)
        (skB.w * (skA.x * skB.x + skA.y * skB.y) + skA.z)
        skA' skB' ↔
      publicKeyOf params skA' = publicKeyOf params skA ∧
      publicKeyOf params skB' = publicKeyOf params skB ∧
      step2Mask (publicKeyOf params skB) skA' = step2Mask (publicKeyOf params skB) skA ∧
      step2Mask (publicKeyOf params skA) skB' = step2Mask (publicKeyOf params skA) skB := by
  rw [channelEquations_def, ← publicKeyEquations_iff_publicKeyOf params skA skA',
    ← publicKeyEquations_iff_publicKeyOf params skB skB', publicKeyEquations_def,
    publicKeyEquations_def]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have hpkA : publicKeyOf params skA' = publicKeyOf params skA :=
      (publicKeyEquations_iff_publicKeyOf params skA skA').1 ⟨h1, h2⟩
    have hpkB : publicKeyOf params skB' = publicKeyOf params skB :=
      (publicKeyEquations_iff_publicKeyOf params skB skB').1 ⟨h3, h4⟩
    have hstepA : step2Mask (publicKeyOf params skB) skA' =
        step2Mask (publicKeyOf params skB') skA' := by rw [hpkB]
    have hstepB : step2Mask (publicKeyOf params skA) skB' =
        step2Mask (publicKeyOf params skA') skB' := by rw [hpkA]
    refine ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ?_, ?_⟩
    · rw [hstepA, step2Mask_eq_modPow, step2Mask_eq_modPow]
      congr 1
      calc
        skA'.w * (skB'.x * skA'.x + skB'.y * skA'.y) + skB'.z
          = skA'.w * (skA'.x * skB'.x + skA'.y * skB'.y) + skB'.z := by ring
        _ = skA.w * (skA.x * skB.x + skA.y * skB.y) + skB.z := h5
        _ = skA.w * (skB.x * skA.x + skB.y * skA.y) + skB.z := by ring
    · rw [hstepB, step2Mask_eq_modPow, step2Mask_eq_modPow, h6]
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hmA, hmB⟩
    have hpkA : publicKeyOf params skA' = publicKeyOf params skA :=
      (publicKeyEquations_iff_publicKeyOf params skA skA').1 ⟨h1, h2⟩
    have hpkB : publicKeyOf params skB' = publicKeyOf params skB :=
      (publicKeyEquations_iff_publicKeyOf params skB skB').1 ⟨h3, h4⟩
    have hstepA : step2Mask (publicKeyOf params skB) skA' =
        step2Mask (publicKeyOf params skB') skA' := by rw [hpkB]
    have hstepB : step2Mask (publicKeyOf params skA) skB' =
        step2Mask (publicKeyOf params skA') skB' := by rw [hpkA]
    rw [hstepA, step2Mask_eq_modPow, step2Mask_eq_modPow,
      modPow_eq_iff params.primitiveRoot_g] at hmA
    rw [hstepB, step2Mask_eq_modPow, step2Mask_eq_modPow,
      modPow_eq_iff params.primitiveRoot_g] at hmB
    refine ⟨h1, h2, h3, h4, ?_, hmB⟩
    calc
      skA'.w * (skA'.x * skB'.x + skA'.y * skB'.y) + skB'.z
        = skA'.w * (skB'.x * skA'.x + skB'.y * skA'.y) + skB'.z := by ring
      _ = skA.w * (skB.x * skA.x + skB.y * skA.y) + skB.z := hmA
      _ = skA.w * (skA.x * skB.x + skA.y * skB.y) + skB.z := by ring

private lemma channel_linear_aux {R : Type*} [CommRing R]
    {xA yA zA wA xB yB zB c₁ c₂ c₃ c₄ c₅ : R}
    (h1 : xA + zA = c₁) (h2 : yA + zA = c₂)
    (h3 : xB + zB = c₃) (h4 : yB + zB = c₄)
    (h5 : wA * (xA * xB + yA * yB) + zB = c₅)
    (hwA : wA * (xA + yA) = 1) :
    (2 * c₅ - c₃ - c₄) * zA = c₅ * (c₁ + c₂) - (c₁ * c₃ + c₂ * c₄) := by
  rw [← h1, ← h2, ← h3, ← h4, ← h5]
  calc
    (2 * (wA * (xA * xB + yA * yB) + zB) - (xB + zB) - (yB + zB)) * zA
      = (wA * (xA + yA)) * (xA * xB + yA * yB) +
          2 * (wA * (xA * xB + yA * yB)) * zA -
          (xA * xB + yA * yB) - (xB + yB) * zA := by
        rw [hwA]
        ring
    _ = (wA * (xA * xB + yA * yB) + zB) * ((xA + zA) + (yA + zA)) -
          ((xA + zA) * (xB + zB) + (yA + zA) * (yB + zB)) := by
        ring

/-- Algebraic elimination of `xA, yA, xB, yB` from `ChannelEquations`, reducing the system to
linear equations for `skA.z` and `skB.z` in `ZMod (p - 1)`. -/
theorem channelEquations_linear_reduction {p : ℕ}
    {c₁ c₂ c₃ c₄ c₅ c₆ : ZMod (p - 1)} {skA skB : PrivateKey p}
    (h : ChannelEquations c₁ c₂ c₃ c₄ c₅ c₆ skA skB) :
    (2 * c₅ - c₃ - c₄) * skA.z = c₅ * (c₁ + c₂) - (c₁ * c₃ + c₂ * c₄) ∧
    (2 * c₆ - c₁ - c₂) * skB.z = c₆ * (c₃ + c₄) - (c₁ * c₃ + c₂ * c₄) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨channel_linear_aux h1 h2 h3 h4 h5 skA.w_mul_sum, ?_⟩
  have h6' : skB.w * (skB.x * skA.x + skB.y * skA.y) + skA.z = c₆ := by
    simpa [mul_comm] using h6
  have hB := channel_linear_aux h3 h4 h1 h2 h6' skB.w_mul_sum
  simpa [mul_comm, add_comm] using hB

/-- Whenever `2 * c₅ - c₃ - c₄` and `2 * c₆ - c₁ - c₂` are units in `ZMod (p - 1)`, any two
private-key pairs solving `ChannelEquations c₁ c₂ c₃ c₄ c₅ c₆` must be identical. -/
theorem channelEquations_unique_of_isUnit {p : ℕ}
    {c₁ c₂ c₃ c₄ c₅ c₆ : ZMod (p - 1)}
    (huA : IsUnit (2 * c₅ - c₃ - c₄)) (huB : IsUnit (2 * c₆ - c₁ - c₂))
    {skA skB skA' skB' : PrivateKey p}
    (h : ChannelEquations c₁ c₂ c₃ c₄ c₅ c₆ skA skB)
    (h' : ChannelEquations c₁ c₂ c₃ c₄ c₅ c₆ skA' skB') :
    skA' = skA ∧ skB' = skB := by
  rcases channelEquations_linear_reduction h with ⟨hredA, hredB⟩
  rcases channelEquations_linear_reduction h' with ⟨hredA', hredB'⟩
  have hzA : skA'.z = skA.z := huA.mul_left_cancel (hredA'.trans hredA.symm)
  have hzB : skB'.z = skB.z := huB.mul_left_cancel (hredB'.trans hredB.symm)
  rcases h with ⟨h1, h2, h3, h4, -, -⟩
  rcases h' with ⟨h1', h2', h3', h4', -, -⟩
  refine ⟨?_, ?_⟩
  · ext
    · exact add_right_cancel (h1'.trans (hzA ▸ h1.symm))
    · exact add_right_cancel (h2'.trans (hzA ▸ h2.symm))
    · exact hzA
  · ext
    · exact add_right_cancel (h3'.trans (hzB ▸ h3.symm))
    · exact add_right_cancel (h4'.trans (hzB ▸ h4.symm))
    · exact hzB

/-- Concrete counterexample to the channel-analysis claim on `(aliceKey7, bobKey7)` over
`params7`: any private keys `(skA', skB')` matching the public keys and channel messages of
`(aliceKey7, bobKey7)` must coincide with `(aliceKey7, bobKey7)`. -/
theorem erratum_channelAnalysis_counterexample :
    ∀ skA' skB' : PrivateKey 7,
      publicKeyOf params7 skA' = publicKeyOf params7 aliceKey7 →
      publicKeyOf params7 skB' = publicKeyOf params7 bobKey7 →
      step2Mask (publicKeyOf params7 bobKey7) skA' =
        step2Mask (publicKeyOf params7 bobKey7) aliceKey7 →
      step2Mask (publicKeyOf params7 aliceKey7) skB' =
        step2Mask (publicKeyOf params7 aliceKey7) bobKey7 →
      skA' = aliceKey7 ∧ skB' = bobKey7 := by
  intro skA' skB' hpkA hpkB hmA hmB
  have h :
      ChannelEquations
        (aliceKey7.x + aliceKey7.z) (aliceKey7.y + aliceKey7.z)
        (bobKey7.x + bobKey7.z) (bobKey7.y + bobKey7.z)
        (aliceKey7.w * (aliceKey7.x * bobKey7.x + aliceKey7.y * bobKey7.y) + bobKey7.z)
        (bobKey7.w * (aliceKey7.x * bobKey7.x + aliceKey7.y * bobKey7.y) + aliceKey7.z)
        aliceKey7 bobKey7 :=
    (channelEquations_iff_transcript params7 aliceKey7 bobKey7 aliceKey7 bobKey7).2
      ⟨rfl, rfl, rfl, rfl⟩
  have h' :
      ChannelEquations
        (aliceKey7.x + aliceKey7.z) (aliceKey7.y + aliceKey7.z)
        (bobKey7.x + bobKey7.z) (bobKey7.y + bobKey7.z)
        (aliceKey7.w * (aliceKey7.x * bobKey7.x + aliceKey7.y * bobKey7.y) + bobKey7.z)
        (bobKey7.w * (aliceKey7.x * bobKey7.x + aliceKey7.y * bobKey7.y) + aliceKey7.z)
        skA' skB' :=
    (channelEquations_iff_transcript params7 aliceKey7 bobKey7 skA' skB').2
      ⟨hpkA, hpkB, hmA, hmB⟩
  have hwA : aliceKey7.w = (1 : ZMod 6) := privateKey_w_eq_of_mul aliceKey7 (by decide)
  have hwB : bobKey7.w = (5 : ZMod 6) := privateKey_w_eq_of_mul bobKey7 (by decide)
  have huA :
      IsUnit (2 * (aliceKey7.w * (aliceKey7.x * bobKey7.x + aliceKey7.y * bobKey7.y) +
          bobKey7.z) -
        (bobKey7.x + bobKey7.z) - (bobKey7.y + bobKey7.z)) := by
    rw [hwA]
    exact isUnit_iff_exists_inv.mpr ⟨5, by decide⟩
  have huB :
      IsUnit (2 * (bobKey7.w * (aliceKey7.x * bobKey7.x + aliceKey7.y * bobKey7.y) +
          aliceKey7.z) -
        (aliceKey7.x + aliceKey7.z) - (aliceKey7.y + aliceKey7.z)) := by
    rw [hwB]
    exact isUnit_iff_exists_inv.mpr ⟨1, by decide⟩
  exact channelEquations_unique_of_isUnit huA huB h h'

/-- First ambiguous private key `(1, 4, 0)` modulo `7`, where `x - y` is not a unit in `ZMod 6`. -/
def aliceAmbKey7 : PrivateKey 7 where
  x := 1
  y := 4
  z := 0
  sum_isUnit := isUnit_iff_exists_inv.mpr ⟨5, by decide⟩

/-- Second ambiguous private key `(5, 2, 2)` modulo `7`, sharing public key and protocol
transcripts with `aliceAmbKey7`. -/
def aliceAmbKey7' : PrivateKey 7 where
  x := 5
  y := 2
  z := 2
  sum_isUnit := isUnit_iff_exists_inv.mpr ⟨1, by decide⟩

/-- Receiver private key `(2, 3, 0)` modulo `7` used in the ambiguous transcript witness. -/
def bobAmbKey7 : PrivateKey 7 where
  x := 2
  y := 3
  z := 0
  sum_isUnit := isUnit_iff_exists_inv.mpr ⟨5, by decide⟩

/-- Sharpness witness for `channelEquations_unique_of_isUnit` over `params7`: `aliceAmbKey7'`
and `aliceAmbKey7` are distinct, the channel determinant `2 * c₅ - c₃ - c₄` is not a unit in
`ZMod 6`, and both keys yield identical public keys and channel messages with `bobAmbKey7`. -/
theorem channelAnalysis_ambiguous_witness7 :
    aliceAmbKey7' ≠ aliceAmbKey7 ∧
    ¬ IsUnit (2 * (aliceAmbKey7.w * (aliceAmbKey7.x * bobAmbKey7.x +
        aliceAmbKey7.y * bobAmbKey7.y) + bobAmbKey7.z) -
      (bobAmbKey7.x + bobAmbKey7.z) - (bobAmbKey7.y + bobAmbKey7.z)) ∧
    publicKeyOf params7 aliceAmbKey7' = publicKeyOf params7 aliceAmbKey7 ∧
    step2Mask (publicKeyOf params7 bobAmbKey7) aliceAmbKey7' =
      step2Mask (publicKeyOf params7 bobAmbKey7) aliceAmbKey7 ∧
    step2Mask (publicKeyOf params7 aliceAmbKey7') bobAmbKey7 =
      step2Mask (publicKeyOf params7 aliceAmbKey7) bobAmbKey7 := by
  have hne : aliceAmbKey7' ≠ aliceAmbKey7 := by
    intro h
    have hx : aliceAmbKey7'.x = aliceAmbKey7.x := congrArg PrivateKey.x h
    exact (by decide : (5 : ZMod 6) ≠ 1) hx
  have hwA : aliceAmbKey7.w = (5 : ZMod 6) := privateKey_w_eq_of_mul aliceAmbKey7 (by decide)
  have hwA' : aliceAmbKey7'.w = (1 : ZMod 6) :=
    privateKey_w_eq_of_mul aliceAmbKey7' (by decide)
  have hnotUnit :
      ¬ IsUnit (2 * (aliceAmbKey7.w * (aliceAmbKey7.x * bobAmbKey7.x +
          aliceAmbKey7.y * bobAmbKey7.y) + bobAmbKey7.z) -
        (bobAmbKey7.x + bobAmbKey7.z) - (bobAmbKey7.y + bobAmbKey7.z)) := by
    rw [hwA]
    intro hu
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    exact (by decide : ∀ v : ZMod 6,
      (2 * ((5 : ZMod 6) * (1 * 2 + 4 * 3) + 0) - (2 + 0) - (3 + 0)) * v ≠ 1) v hv
  have hpk : publicKeyOf params7 aliceAmbKey7' = publicKeyOf params7 aliceAmbKey7 :=
    (publicKeyEquations_iff_publicKeyOf params7 aliceAmbKey7 aliceAmbKey7').1
      ⟨by decide, by decide⟩
  have hmA :
      step2Mask (publicKeyOf params7 bobAmbKey7) aliceAmbKey7' =
        step2Mask (publicKeyOf params7 bobAmbKey7) aliceAmbKey7 := by
    rw [step2Mask_eq_modPow params7 bobAmbKey7 aliceAmbKey7',
      step2Mask_eq_modPow params7 bobAmbKey7 aliceAmbKey7]
    congr 1
    erw [hwA', hwA]
    decide
  have hmB :
      step2Mask (publicKeyOf params7 aliceAmbKey7') bobAmbKey7 =
        step2Mask (publicKeyOf params7 aliceAmbKey7) bobAmbKey7 := by
    rw [hpk]
  exact ⟨hne, hnotUnit, hpk, hmA, hmB⟩

end ChannelSecurity

section MaliciousReceiverSecurity

/-- System of three equations in `ZMod (p - 1)` satisfied by Alice's private key `skA` when a
malicious receiver with secret exponents `(xE, yE)` observes public key exponents `(c₁, c₂)`
and unblinded shared exponent `c₃ = skA.w * (skA.x * xE + skA.y * yE)`. -/
def MaliciousReceiverEquations {p : ℕ} (c₁ c₂ c₃ xE yE : ZMod (p - 1))
    (skA : PrivateKey p) : Prop :=
  skA.x + skA.z = c₁ ∧
  skA.y + skA.z = c₂ ∧
  skA.w * (skA.x * xE + skA.y * yE) = c₃

/-- Definitional unfolding of `MaliciousReceiverEquations`. -/
theorem maliciousReceiverEquations_def {p : ℕ} (c₁ c₂ c₃ xE yE : ZMod (p - 1))
    (skA : PrivateKey p) :
    MaliciousReceiverEquations c₁ c₂ c₃ xE yE skA ↔
      skA.x + skA.z = c₁ ∧
      skA.y + skA.z = c₂ ∧
      skA.w * (skA.x * xE + skA.y * yE) = c₃ :=
  Iff.rfl

/-- Equivalence between `MaliciousReceiverEquations` for `(skA, skE)` and equality of Alice's
public key together with the shared secret key derived by receiver `skE`. -/
theorem maliciousReceiverEquations_iff_key (params : PublicParams)
    (skE skA skA' : PrivateKey params.p) :
    MaliciousReceiverEquations
        (skA.x + skA.z) (skA.y + skA.z)
        (skA.w * (skA.x * skE.x + skA.y * skE.y))
        skE.x skE.y skA' ↔
      publicKeyOf params skA' = publicKeyOf params skA ∧
      step3Derive params skE (step2Mask (publicKeyOf params skE) skA') =
        step3Derive params skE (step2Mask (publicKeyOf params skE) skA) := by
  rw [maliciousReceiverEquations_def, ← publicKeyEquations_iff_publicKeyOf params skA skA',
    publicKeyEquations_def, step3Derive_eq, step3Derive_eq,
    modPow_eq_iff params.primitiveRoot_g]
  have hexp : ∀ sk : PrivateKey params.p,
      skE.w * sk.w * (skE.x * sk.x + skE.y * sk.y) =
        skE.w * (sk.w * (sk.x * skE.x + sk.y * skE.y)) := fun sk => by ring
  rw [hexp skA', hexp skA, skE.w_isUnit.mul_right_inj, and_assoc]

/-- Algebraic elimination of `skA.x` and `skA.y` from `MaliciousReceiverEquations`, reducing the
system to a linear equation for `skA.z` and factoring its leading coefficient as
`skA.w * (skA.x - skA.y) * (xE - yE)`. -/
theorem maliciousReceiverEquations_linear_reduction {p : ℕ}
    {c₁ c₂ c₃ xE yE : ZMod (p - 1)} {skA : PrivateKey p}
    (h : MaliciousReceiverEquations c₁ c₂ c₃ xE yE skA) :
    (2 * c₃ - xE - yE) * skA.z = c₃ * (c₁ + c₂) - (c₁ * xE + c₂ * yE) ∧
    2 * c₃ - xE - yE = skA.w * (skA.x - skA.y) * (xE - yE) := by
  rcases h with ⟨h1, h2, h3⟩
  have hw := skA.w_mul_sum
  refine ⟨?_, ?_⟩
  · rw [← h1, ← h2, ← h3]
    calc
      (2 * (skA.w * (skA.x * xE + skA.y * yE)) - xE - yE) * skA.z
        = (skA.w * (skA.x + skA.y)) * (skA.x * xE + skA.y * yE) +
            2 * (skA.w * (skA.x * xE + skA.y * yE)) * skA.z -
            (skA.x * xE + skA.y * yE) - (xE + yE) * skA.z := by
          rw [hw]
          ring
      _ = (skA.w * (skA.x * xE + skA.y * yE)) * ((skA.x + skA.z) + (skA.y + skA.z)) -
            ((skA.x + skA.z) * xE + (skA.y + skA.z) * yE) := by
          ring
  · rw [← h3]
    calc
      2 * (skA.w * (skA.x * xE + skA.y * yE)) - xE - yE
        = 2 * (skA.w * (skA.x * xE + skA.y * yE)) -
            (skA.w * (skA.x + skA.y)) * (xE + yE) := by
          rw [hw, one_mul]
          ring
      _ = skA.w * (skA.x - skA.y) * (xE - yE) := by
          ring

/-- Whenever `2 * c₃ - xE - yE` is a unit in `ZMod (p - 1)`, Alice's private key `skA` is
uniquely determined by `MaliciousReceiverEquations c₁ c₂ c₃ xE yE skA`. -/
theorem maliciousReceiverEquations_unique_of_isUnit {p : ℕ}
    {c₁ c₂ c₃ xE yE : ZMod (p - 1)} (hu : IsUnit (2 * c₃ - xE - yE))
    {skA skA' : PrivateKey p}
    (h : MaliciousReceiverEquations c₁ c₂ c₃ xE yE skA)
    (h' : MaliciousReceiverEquations c₁ c₂ c₃ xE yE skA') :
    skA' = skA := by
  have hz : skA'.z = skA.z :=
    hu.mul_left_cancel
      ((maliciousReceiverEquations_linear_reduction h').1.trans
        (maliciousReceiverEquations_linear_reduction h).1.symm)
  rcases h with ⟨h1, h2, -⟩
  rcases h' with ⟨h1', h2', -⟩
  ext
  · exact add_right_cancel (h1'.trans (hz ▸ h1.symm))
  · exact add_right_cancel (h2'.trans (hz ▸ h2.symm))
  · exact hz

/-- Active key recovery by a malicious receiver: whenever `skA.x - skA.y` is a unit in
`ZMod (p - 1)`, choosing `skE = (1, 0, 0)` uniquely forces `skA' = skA` from Alice's public key
and the shared secret key. -/
theorem maliciousReceiver_active_recovery_of_diff_isUnit (p : ℕ) (skA : PrivateKey p)
    (hdiff : IsUnit (skA.x - skA.y)) :
    ∃ skE : PrivateKey p, ∀ skA' : PrivateKey p,
      skA'.x + skA'.z = skA.x + skA.z →
      skA'.y + skA'.z = skA.y + skA.z →
      skA'.w * (skA'.x * skE.x + skA'.y * skE.y) =
        skA.w * (skA.x * skE.x + skA.y * skE.y) →
      skA' = skA := by
  refine ⟨⟨1, 0, 0, by rw [add_zero]; exact isUnit_one⟩, fun skA' hx hy hm => ?_⟩
  have h :
      MaliciousReceiverEquations
        (skA.x + skA.z) (skA.y + skA.z)
        (skA.w * (skA.x * 1 + skA.y * 0)) 1 0 skA :=
    ⟨rfl, rfl, rfl⟩
  have h' :
      MaliciousReceiverEquations
        (skA.x + skA.z) (skA.y + skA.z)
        (skA.w * (skA.x * 1 + skA.y * 0)) 1 0 skA' :=
    ⟨hx, hy, hm⟩
  have hu : IsUnit (2 * (skA.w * (skA.x * 1 + skA.y * 0)) - 1 - 0) := by
    rw [(maliciousReceiverEquations_linear_reduction h).2, sub_zero, mul_one]
    exact skA.w_isUnit.mul hdiff
  exact maliciousReceiverEquations_unique_of_isUnit hu h h'

/-- Concrete counterexample to the malicious-receiver security claim over `params7`: knowing
`aliceKey7`'s public key and their shared secret key uniquely determines `skA' = aliceKey7` for
`bobKey7`. -/
theorem erratum_secretKeyAnalysis_counterexample :
    ∀ skA' : PrivateKey 7,
      publicKeyOf params7 skA' = publicKeyOf params7 aliceKey7 →
      step3Derive params7 bobKey7 (step2Mask (publicKeyOf params7 bobKey7) skA') =
        step3Derive params7 bobKey7 (step2Mask (publicKeyOf params7 bobKey7) aliceKey7) →
      skA' = aliceKey7 := by
  intro skA' hpk hk
  have h :
      MaliciousReceiverEquations
        (aliceKey7.x + aliceKey7.z) (aliceKey7.y + aliceKey7.z)
        (aliceKey7.w * (aliceKey7.x * bobKey7.x + aliceKey7.y * bobKey7.y))
        bobKey7.x bobKey7.y aliceKey7 :=
    ⟨rfl, rfl, rfl⟩
  have h' :
      MaliciousReceiverEquations
        (aliceKey7.x + aliceKey7.z) (aliceKey7.y + aliceKey7.z)
        (aliceKey7.w * (aliceKey7.x * bobKey7.x + aliceKey7.y * bobKey7.y))
        bobKey7.x bobKey7.y skA' :=
    (maliciousReceiverEquations_iff_key params7 bobKey7 aliceKey7 skA').2 ⟨hpk, hk⟩
  have hwA : aliceKey7.w = (1 : ZMod 6) := privateKey_w_eq_of_mul aliceKey7 (by decide)
  have hu :
      IsUnit (2 * (aliceKey7.w * (aliceKey7.x * bobKey7.x + aliceKey7.y * bobKey7.y)) -
        bobKey7.x - bobKey7.y) := by
    rw [hwA]
    exact isUnit_iff_exists_inv.mpr ⟨5, by decide⟩
  exact maliciousReceiverEquations_unique_of_isUnit hu h h'

/-- Sharpness witness for malicious-receiver key recovery over `params7`: `aliceAmbKey7'` and
`aliceAmbKey7` produce identical public keys and identical derived shared keys for every
receiver `skE : PrivateKey 7`. -/
theorem secretKeyAnalysis_ambiguous_witness7 :
    ∀ skE : PrivateKey 7,
      publicKeyOf params7 aliceAmbKey7' = publicKeyOf params7 aliceAmbKey7 ∧
      step3Derive params7 skE (step2Mask (publicKeyOf params7 skE) aliceAmbKey7') =
        step3Derive params7 skE (step2Mask (publicKeyOf params7 skE) aliceAmbKey7) := by
  intro skE
  refine ⟨channelAnalysis_ambiguous_witness7.2.2.1, ?_⟩
  rw [step3Derive_eq params7 skE aliceAmbKey7', step3Derive_eq params7 skE aliceAmbKey7]
  congr 1
  have hwA : aliceAmbKey7.w = (5 : ZMod 6) := privateKey_w_eq_of_mul aliceAmbKey7 (by decide)
  have hwA' : aliceAmbKey7'.w = (1 : ZMod 6) :=
    privateKey_w_eq_of_mul aliceAmbKey7' (by decide)
  have hwx : aliceAmbKey7'.w * aliceAmbKey7'.x = aliceAmbKey7.w * aliceAmbKey7.x := by
    rw [hwA', hwA]
    decide
  have hwy : aliceAmbKey7'.w * aliceAmbKey7'.y = aliceAmbKey7.w * aliceAmbKey7.y := by
    rw [hwA', hwA]
    decide
  calc
    skE.w * aliceAmbKey7'.w * (skE.x * aliceAmbKey7'.x + skE.y * aliceAmbKey7'.y)
      = skE.w * (skE.x * (aliceAmbKey7'.w * aliceAmbKey7'.x) +
          skE.y * (aliceAmbKey7'.w * aliceAmbKey7'.y)) := by ring
    _ = skE.w * (skE.x * (aliceAmbKey7.w * aliceAmbKey7.x) +
          skE.y * (aliceAmbKey7.w * aliceAmbKey7.y)) := by erw [hwx, hwy]
    _ = skE.w * aliceAmbKey7.w * (skE.x * aliceAmbKey7.x + skE.y * aliceAmbKey7.y) := by ring

end MaliciousReceiverSecurity

end Papers.arxiv_2403_00992
