module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ali Shaaban, Almohammady S.
   Alsharkawy, Mohammad T. AbouKreisha, Mohammed Abdel Razek, "Efficient ECC-based
   authentication scheme for fog-based IoT environment", arXiv:2408.02826,
   https://arxiv.org/abs/2408.02826, DOI: https://doi.org/10.5121/ijcnc.2023.15404. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02826.FogIoTProtocol
public import Papers.arxiv_2408_02826.SafeCurves

import Mathlib.Tactic.NormNum

/-!
# Unconditional Intended-Domain Non-Vacuity Witnesses

Provides concrete, zero-hypothesis intended-domain witnesses demonstrating that all curve
structures, ECDSA domain parameters, random-oracle signature instances, and two-phase
Cloud–Fog–IoT protocol theorems in this package are jointly satisfiable on non-degenerate
finite-field elliptic curves (no `0`, `∅`, `Fin 0`, `Fin 1`, or `Subsingleton` degeneracies):

## Main results

* `witness_ecdsa_complete_malleable_and_nonce_reuse`: instantiates `ECDSAParams 17 19` on the
  prime-order short Weierstrass curve `y² = x³ + 2 x + 2` over `GF(17)` with base point
  `G = (3, 1)` of exact order `19`, exhibiting concrete signing (`d = 7, k = 4`), verification,
  `(r, -s)` malleability, and Section 6 nonce-reuse private-key recovery on distinct digests
  `h₁ = 5 ≠ 11 = h₂`.
* `witness_ecdsa_rom_and_not_sufCma`: instantiates `ECDSAParams.TwoNonceCoins` (`k₁ = 4`,
  `k₂ = 9`, distinct nonzero `r₁ = 10 ≠ 6 = r₂`), proves `toROMScheme` satisfies
  `ROMSignature.Scheme.Correct`, and exhibits a 1-query SUF-CMA malleability break
  (`sufCmaGame = PMF.pure true`).
* `witness_fogIoT_protocol_escrow_and_replay_repair`: executes Phase 1 (Fog ↔ Cloud), Phase 2
  (IoT ↔ Cloud & Fog), Fog-side key escrow, stateless replayability of the literal §4.3 verifier,
  and strict replay rejection under the `FreshNonceFogState` repair on `ECDSAParams 17 19`.
* `witness_montgomery_cofactor_ecdsa`: instantiates `ECDSAParams.ofMontgomery` on the Montgomery
  curve `y² = x³ + 8 x² + x` over `GF(17)` (`|E(GF(17))| = 20 = 4 · 5`, cofactor `h = 4`,
  prime-order base point `G = (2, 5)` of exact order `5`).
* `witness_twisted_edwards_complete`: instantiates `TwistedEdwardsCurve (ZMod 7)` (`u = 2 = 3²`,
  `v = 3` non-square) on distinct non-identity points `(1, 2)` and `(3, 3)` with nonzero unified
  addition and doubling denominators.
-/

public section

namespace Papers.arxiv_2408_02826

private lemma zmod_nat_ne_zero {m a : ℕ} (h : a % m ≠ 0) : (a : ZMod m) ≠ 0 := by
  intro h0
  exact h (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a m).mp h0))

private lemma zmod_nat_ne {m a b : ℕ} (h : a % m ≠ b % m) : (a : ZMod m) ≠ (b : ZMod m) := by
  intro h0
  exact h ((ZMod.natCast_eq_natCast_iff' a b m).mp h0)

private lemma zmod_nat_eq {m a b : ℕ} (h : a % m = b % m) : (a : ZMod m) = (b : ZMod m) :=
  (ZMod.natCast_eq_natCast_iff' a b m).mpr h

private lemma zmod_eq_inv_mul_lin {n : ℕ} [Fact n.Prime] {a b h d r : ℕ}
    (hb : b % n ≠ 0) (heq : (b * a) % n = (h + d * r) % n) :
    (a : ZMod n) = (b : ZMod n)⁻¹ * ((h : ZMod n) + (d : ZMod n) * (r : ZMod n)) := by
  have hb0 : (b : ZMod n) ≠ 0 := zmod_nat_ne_zero hb
  have hmul : (b : ZMod n) * (a : ZMod n) = (h : ZMod n) + (d : ZMod n) * (r : ZMod n) := by
    have hc := zmod_nat_eq heq
    push_cast at hc
    exact hc
  rw [eq_inv_mul_iff_mul_eq₀ hb0]
  exact hmul

private lemma shortWeierstrass_add_distinct {p : ℕ} [Fact p.Prime] {a b x₁ y₁ x₂ y₂ x₃ y₃ : ℕ}
    (h₁ : (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).toAffine.Nonsingular
      (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).toAffine.Nonsingular
      (x₂ : ZMod p) (y₂ : ZMod p))
    (h₃ : (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).toAffine.Nonsingular
      (x₃ : ZMod p) (y₃ : ZMod p))
    (ℓ : ℕ)
    (hxne : x₁ % p ≠ x₂ % p)
    (hℓ : (ℓ * x₁ + y₂) % p = (ℓ * x₂ + y₁) % p)
    (hx3 : (ℓ ^ 2) % p = (x₃ + x₁ + x₂) % p)
    (hy3 : (y₃ + y₁ + ℓ * x₃) % p = (ℓ * x₁) % p) :
    WeierstrassCurve.Affine.Point.some (x₁ : ZMod p) (y₁ : ZMod p) h₁ +
      WeierstrassCurve.Affine.Point.some (x₂ : ZMod p) (y₂ : ZMod p) h₂ =
      WeierstrassCurve.Affine.Point.some (x₃ : ZMod p) (y₃ : ZMod p) h₃ := by
  have hxne' : (x₁ : ZMod p) ≠ (x₂ : ZMod p) := zmod_nat_ne hxne
  have hsub : (x₁ : ZMod p) - (x₂ : ZMod p) ≠ 0 := sub_ne_zero.mpr hxne'
  have hℓeq :
      ((y₁ : ZMod p) - (y₂ : ZMod p)) / ((x₁ : ZMod p) - (x₂ : ZMod p)) = (ℓ : ZMod p) := by
    rw [div_eq_iff hsub]
    have hc : ((ℓ * x₁ + y₂ : ℕ) : ZMod p) = ((ℓ * x₂ + y₁ : ℕ) : ZMod p) := zmod_nat_eq hℓ
    push_cast at hc
    linear_combination -hc
  have hx3' : (ℓ : ZMod p) ^ 2 - (x₁ : ZMod p) - (x₂ : ZMod p) = (x₃ : ZMod p) := by
    have hc : ((ℓ ^ 2 : ℕ) : ZMod p) = ((x₃ + x₁ + x₂ : ℕ) : ZMod p) := zmod_nat_eq hx3
    push_cast at hc
    linear_combination hc
  have hy3' :
      -((ℓ : ZMod p) * ((x₃ : ZMod p) - (x₁ : ZMod p)) + (y₁ : ZMod p)) = (y₃ : ZMod p) := by
    have hc : ((y₃ + y₁ + ℓ * x₃ : ℕ) : ZMod p) = ((ℓ * x₁ : ℕ) : ZMod p) := zmod_nat_eq hy3
    push_cast at hc
    linear_combination -hc
  have hxy : ¬ ((x₁ : ZMod p) = (x₂ : ZMod p) ∧
      (y₁ : ZMod p) = (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).toAffine.negY
        (x₂ : ZMod p) (y₂ : ZMod p)) := fun h => hxne' h.1
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  refine (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨?_, ?_⟩
  · simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hxne', hℓeq]
    change (ℓ : ZMod p) ^ 2 + (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).a₁ * (ℓ : ZMod p) -
      (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).a₂ - (x₁ : ZMod p) - (x₂ : ZMod p) =
      (x₃ : ZMod p)
    simpa [shortWeierstrassCurve_a₁, shortWeierstrassCurve_a₂] using hx3'
  · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope_of_X_ne hxne', hℓeq]
    change -((ℓ : ZMod p) *
        (((ℓ : ZMod p) ^ 2 +
          (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).a₁ * (ℓ : ZMod p) -
          (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).a₂ - (x₁ : ZMod p) - (x₂ : ZMod p)) -
          (x₁ : ZMod p)) + (y₁ : ZMod p)) -
      (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).a₁ * _ -
      (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).a₃ = (y₃ : ZMod p)
    simp only [shortWeierstrassCurve_a₁, shortWeierstrassCurve_a₂, shortWeierstrassCurve_a₃,
      zero_mul, add_zero, sub_zero]
    rwa [hx3']

private lemma shortWeierstrass_add_double {p : ℕ} [Fact p.Prime] {a b x₁ y₁ x₃ y₃ : ℕ}
    (h₁ : (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).toAffine.Nonsingular
      (x₁ : ZMod p) (y₁ : ZMod p))
    (h₃ : (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).toAffine.Nonsingular
      (x₃ : ZMod p) (y₃ : ZMod p))
    (ℓ : ℕ)
    (hp2 : 2 % p ≠ 0) (hy0 : y₁ % p ≠ 0)
    (hℓ : (ℓ * (2 * y₁)) % p = (3 * x₁ ^ 2 + a) % p)
    (hx3 : (ℓ ^ 2) % p = (x₃ + 2 * x₁) % p)
    (hy3 : (y₃ + y₁ + ℓ * x₃) % p = (ℓ * x₁) % p) :
    WeierstrassCurve.Affine.Point.some (x₁ : ZMod p) (y₁ : ZMod p) h₁ +
      WeierstrassCurve.Affine.Point.some (x₁ : ZMod p) (y₁ : ZMod p) h₁ =
      WeierstrassCurve.Affine.Point.some (x₃ : ZMod p) (y₃ : ZMod p) h₃ := by
  have hp2' : (2 : ZMod p) ≠ 0 := by simpa using zmod_nat_ne_zero hp2
  have hy0' : (y₁ : ZMod p) ≠ 0 := zmod_nat_ne_zero hy0
  have h2y : (2 : ZMod p) * (y₁ : ZMod p) ≠ 0 := mul_ne_zero hp2' hy0'
  have hne : (y₁ : ZMod p) ≠
      (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).toAffine.negY
        (x₁ : ZMod p) (y₁ : ZMod p) := by
    simp only [WeierstrassCurve.Affine.negY]
    change (y₁ : ZMod p) ≠ -(y₁ : ZMod p) -
      (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).a₁ * (x₁ : ZMod p) -
      (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).a₃
    simp only [shortWeierstrassCurve_a₁, shortWeierstrassCurve_a₃, zero_mul, sub_zero]
    intro h
    exact h2y (by linear_combination h)
  have hxy : ¬ ((x₁ : ZMod p) = (x₁ : ZMod p) ∧
      (y₁ : ZMod p) = (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).toAffine.negY
        (x₁ : ZMod p) (y₁ : ZMod p)) := fun h => hne h.2
  have hℓeq : (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).toAffine.slope
      (x₁ : ZMod p) (x₁ : ZMod p) (y₁ : ZMod p) (y₁ : ZMod p) = (ℓ : ZMod p) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]
    simp only [WeierstrassCurve.Affine.negY]
    change (3 * (x₁ : ZMod p) ^ 2 +
        2 * (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).a₂ * (x₁ : ZMod p) +
        (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).a₄ -
        (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).a₁ * (y₁ : ZMod p)) /
      ((y₁ : ZMod p) - (-(y₁ : ZMod p) -
        (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).a₁ * (x₁ : ZMod p) -
        (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).a₃)) = (ℓ : ZMod p)
    simp only [shortWeierstrassCurve_a₁, shortWeierstrassCurve_a₂, shortWeierstrassCurve_a₃,
      shortWeierstrassCurve_a₄, zero_mul, mul_zero, add_zero, sub_zero]
    have hden : (y₁ : ZMod p) - -(y₁ : ZMod p) = 2 * (y₁ : ZMod p) := by ring
    rw [hden, div_eq_iff h2y]
    have hc : ((ℓ * (2 * y₁) : ℕ) : ZMod p) = ((3 * x₁ ^ 2 + a : ℕ) : ZMod p) := zmod_nat_eq hℓ
    push_cast at hc
    linear_combination -hc
  have hx3' : (ℓ : ZMod p) ^ 2 - (x₁ : ZMod p) - (x₁ : ZMod p) = (x₃ : ZMod p) := by
    have hc : ((ℓ ^ 2 : ℕ) : ZMod p) = ((x₃ + 2 * x₁ : ℕ) : ZMod p) := zmod_nat_eq hx3
    push_cast at hc
    linear_combination hc
  have hy3' :
      -((ℓ : ZMod p) * ((x₃ : ZMod p) - (x₁ : ZMod p)) + (y₁ : ZMod p)) = (y₃ : ZMod p) := by
    have hc : ((y₃ + y₁ + ℓ * x₃ : ℕ) : ZMod p) = ((ℓ * x₁ : ℕ) : ZMod p) := zmod_nat_eq hy3
    push_cast at hc
    linear_combination -hc
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  refine (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨?_, ?_⟩
  · simp only [WeierstrassCurve.Affine.addX, hℓeq]
    change (ℓ : ZMod p) ^ 2 + (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).a₁ * (ℓ : ZMod p) -
      (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).a₂ - (x₁ : ZMod p) - (x₁ : ZMod p) =
      (x₃ : ZMod p)
    simpa [shortWeierstrassCurve_a₁, shortWeierstrassCurve_a₂] using hx3'
  · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, hℓeq]
    change -((ℓ : ZMod p) *
        (((ℓ : ZMod p) ^ 2 +
          (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).a₁ * (ℓ : ZMod p) -
          (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).a₂ - (x₁ : ZMod p) - (x₁ : ZMod p)) -
          (x₁ : ZMod p)) + (y₁ : ZMod p)) -
      (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).a₁ * _ -
      (shortWeierstrassCurve (a : ZMod p) (b : ZMod p)).a₃ = (y₃ : ZMod p)
    simp only [shortWeierstrassCurve_a₁, shortWeierstrassCurve_a₂, shortWeierstrassCurve_a₃,
      zero_mul, add_zero, sub_zero]
    rwa [hx3']

private lemma gf17_curve_isElliptic (hp : Fact (Nat.Prime 17)) :
    (shortWeierstrassCurve ((2 : ℕ) : ZMod 17) ((2 : ℕ) : ZMod 17)).IsElliptic := by
  have h2 : (2 : ZMod 17) ≠ 0 := by simpa using zmod_nat_ne_zero (m := 17) (a := 2) (by decide)
  rw [isElliptic_shortWeierstrassCurve_iff h2]
  have hdisc : ((140 : ℕ) : ZMod 17) ≠ 0 := zmod_nat_ne_zero (m := 17) (by decide)
  have heq : (4 : ZMod 17) * ((2 : ℕ) : ZMod 17) ^ 3 + 27 * ((2 : ℕ) : ZMod 17) ^ 2 =
      ((140 : ℕ) : ZMod 17) := by norm_num
  rwa [heq]

private lemma gf17_ns (hp : Fact (Nat.Prime 17)) {x y : ℕ}
    (h : (y ^ 2) % 17 = (x ^ 3 + 2 * x + 2) % 17) :
    (shortWeierstrassCurve ((2 : ℕ) : ZMod 17) ((2 : ℕ) : ZMod 17)).toAffine.Nonsingular
      (x : ZMod 17) (y : ZMod 17) := by
  have := gf17_curve_isElliptic hp
  have heq : ((y ^ 2 : ℕ) : ZMod 17) = ((x ^ 3 + 2 * x + 2 : ℕ) : ZMod 17) := zmod_nat_eq h
  push_cast at heq
  exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp
    ((shortWeierstrassCurve_equation_iff _ _ _ _).mpr heq)

private def gf17Params (hp : Fact (Nat.Prime 17)) (hn : Fact (Nat.Prime 19)) :
    ECDSAParams 17 19 where
  curve := shortWeierstrassCurve ((2 : ℕ) : ZMod 17) ((2 : ℕ) : ZMod 17)
  isElliptic := gf17_curve_isElliptic hp
  G := .some ((3 : ℕ) : ZMod 17) ((1 : ℕ) : ZMod 17) (gf17_ns hp (by decide))
  orderG := by
    have h2 : (2 : ZMod 17) ≠ 0 := by simpa using zmod_nat_ne_zero (m := 17) (a := 2) (by decide)
    have hmul : 19 • (WeierstrassCurve.Affine.Point.some ((3 : ℕ) : ZMod 17) ((1 : ℕ) : ZMod 17)
        (gf17_ns hp (by decide))) = 0 := by
      have hcert : StepChain (repeatPow2 3 (jacStepFast 17 2 3 1 19))
          (fun st => st.2.2.2 % 17 = 0) (2 ^ 7, (0, 1, 0)) [] := rfl
      exact jacChain_certifies_nsmul_eq_zero h2 2 3 1 3 (2 ^ 7) 19 []
        rfl (by decide) ((2 : ℕ) : ZMod 17) (gf17_ns hp (by decide)) hcert
    exact addOrderOf_eq_prime_of_nsmul_eq_zero hn.out (by simp) hmul

private lemma gf17_multiples (hp : Fact (Nat.Prime 17)) (hn : Fact (Nat.Prime 19)) :
    let params := gf17Params hp hn
    params.zmodSmul ((2 : ℕ) : ZMod 19) =
      .some ((13 : ℕ) : ZMod 17) ((7 : ℕ) : ZMod 17) (gf17_ns hp (by decide)) ∧
    params.zmodSmul ((4 : ℕ) : ZMod 19) =
      .some ((10 : ℕ) : ZMod 17) ((11 : ℕ) : ZMod 17) (gf17_ns hp (by decide)) ∧
    params.zmodSmul ((5 : ℕ) : ZMod 19) =
      .some ((5 : ℕ) : ZMod 17) ((1 : ℕ) : ZMod 17) (gf17_ns hp (by decide)) ∧
    params.zmodSmul ((6 : ℕ) : ZMod 19) =
      .some ((9 : ℕ) : ZMod 17) ((16 : ℕ) : ZMod 17) (gf17_ns hp (by decide)) ∧
    params.zmodSmul ((9 : ℕ) : ZMod 19) =
      .some ((6 : ℕ) : ZMod 17) ((14 : ℕ) : ZMod 17) (gf17_ns hp (by decide)) := by
  intro params
  have h1 : params.G =
      .some ((3 : ℕ) : ZMod 17) ((1 : ℕ) : ZMod 17) (gf17_ns hp (by decide)) := rfl
  have h2 : 2 • params.G =
      .some ((13 : ℕ) : ZMod 17) ((7 : ℕ) : ZMod 17) (gf17_ns hp (by decide)) := by
    rw [two_nsmul, h1]
    exact shortWeierstrass_add_double (gf17_ns hp (by decide)) (gf17_ns hp (by decide)) 6
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : 4 • params.G =
      .some ((10 : ℕ) : ZMod 17) ((11 : ℕ) : ZMod 17) (gf17_ns hp (by decide)) := by
    calc 4 • params.G = 2 • params.G + 2 • params.G := by rw [← add_nsmul]
      _ = _ := by
        rw [h2]
        exact shortWeierstrass_add_double (gf17_ns hp (by decide)) (gf17_ns hp (by decide)) 6
          (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 : 5 • params.G =
      .some ((5 : ℕ) : ZMod 17) ((1 : ℕ) : ZMod 17) (gf17_ns hp (by decide)) := by
    calc 5 • params.G = 4 • params.G + 1 • params.G := by rw [← add_nsmul]
      _ = _ := by
        rw [one_nsmul, h4, h1]
        exact shortWeierstrass_add_distinct (gf17_ns hp (by decide)) (gf17_ns hp (by decide))
          (gf17_ns hp (by decide)) 16 (by decide) (by decide) (by decide) (by decide)
  have h6 : 6 • params.G =
      .some ((9 : ℕ) : ZMod 17) ((16 : ℕ) : ZMod 17) (gf17_ns hp (by decide)) := by
    calc 6 • params.G = 4 • params.G + 2 • params.G := by rw [← add_nsmul]
      _ = _ := by
        rw [h4, h2]
        exact shortWeierstrass_add_distinct (gf17_ns hp (by decide)) (gf17_ns hp (by decide))
          (gf17_ns hp (by decide)) 10 (by decide) (by decide) (by decide) (by decide)
  have h9 : 9 • params.G =
      .some ((6 : ℕ) : ZMod 17) ((14 : ℕ) : ZMod 17) (gf17_ns hp (by decide)) := by
    calc 9 • params.G = 4 • params.G + 5 • params.G := by rw [← add_nsmul]
      _ = _ := by
        rw [h4, h5]
        exact shortWeierstrass_add_distinct (gf17_ns hp (by decide)) (gf17_ns hp (by decide))
          (gf17_ns hp (by decide)) 2 (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← params.nsmul_G_eq_zmodSmul 2]; exact h2
  · rw [← params.nsmul_G_eq_zmodSmul 4]; exact h4
  · rw [← params.nsmul_G_eq_zmodSmul 5]; exact h5
  · rw [← params.nsmul_G_eq_zmodSmul 6]; exact h6
  · rw [← params.nsmul_G_eq_zmodSmul 9]; exact h9

private lemma gf17_nonceR_eq {hp : Fact (Nat.Prime 17)} {hn : Fact (Nat.Prime 19)}
    {k : (ZMod 19)ˣ} {x y : ℕ} (hx : x < 17)
    {hns : (gf17Params hp hn).curve.toAffine.Nonsingular (x : ZMod 17) (y : ZMod 17)}
    (hpt : (gf17Params hp hn).zmodSmul k.val = .some (x : ZMod 17) (y : ZMod 17) hns) :
    (gf17Params hp hn).nonceR k = (x : ZMod 19) := by
  have h := (gf17Params hp hn).pointXModN_zmodSmul_unit k
  rw [hpt, (gf17Params hp hn).pointXModN_some hns] at h
  have hval : (x : ZMod 17).val = x := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]
  rw [hval] at h
  exact (Option.some.inj h).symm

/-- **Unconditional ECDSA Completeness, Malleability, and Section 6 Nonce-Reuse Witness**:
on the genuine prime-order curve `y² = x³ + 2 x + 2 / GF(17)` (`n = 19`, `G = (3, 1)`), exhibits
concrete valid signatures, a distinct malleable `(r, -s)` signature, and exact recovery of both
nonce `k = 4` and private key `d = 7` from nonce reuse across distinct digests
`h₁ = 5 ≠ 11 = h₂`. -/
theorem witness_ecdsa_complete_malleable_and_nonce_reuse :
    ∃ (_ : Fact (Nat.Prime 17)) (_ : Fact (Nat.Prime 19)) (params : ECDSAParams 17 19)
      (d k : (ZMod 19)ˣ) (h₁ h₂ : ZMod 19) (σ₁ σ₂ : ZMod 19 × ZMod 19),
      h₁ ≠ h₂ ∧
      params.ecdsaSign d h₁ k = some σ₁ ∧
      params.ecdsaSign d h₂ k = some σ₂ ∧
      params.ecdsaVerify (params.publicKey d) h₁ σ₁ = true ∧
      (σ₁.1, -σ₁.2) ≠ σ₁ ∧
      params.ecdsaVerify (params.publicKey d) h₁ (σ₁.1, -σ₁.2) = true ∧
      (h₁ - h₂) * (σ₁.2 - σ₂.2)⁻¹ = k.val ∧
      (σ₂.2 * h₁ - σ₁.2 * h₂) * (σ₁.1 * (σ₁.2 - σ₂.2))⁻¹ = d.val := by
  have hp : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hn : Fact (Nat.Prime 19) := ⟨by decide⟩
  let params := gf17Params hp hn
  let d : (ZMod 19)ˣ := Units.mk0 ((7 : ℕ) : ZMod 19) (zmod_nat_ne_zero (by decide))
  let k : (ZMod 19)ˣ := Units.mk0 ((4 : ℕ) : ZMod 19) (zmod_nat_ne_zero (by decide))
  have h4 := (gf17_multiples hp hn).2.1
  have hr4 : params.nonceR k = ((10 : ℕ) : ZMod 19) := gf17_nonceR_eq (k := k) (by decide) h4
  have hsign1 : params.ecdsaSign d ((5 : ℕ) : ZMod 19) k =
      some (((10 : ℕ) : ZMod 19), ((14 : ℕ) : ZMod 19)) := by
    rw [params.ecdsaSign_eq_some_iff]
    refine ⟨hr4.symm, ?_, zmod_nat_ne_zero (by decide), zmod_nat_ne_zero (by decide)⟩
    exact zmod_eq_inv_mul_lin (n := 19) (a := 14) (b := 4) (h := 5) (d := 7) (r := 10)
      (by decide) (by decide)
  have hsign2 : params.ecdsaSign d ((11 : ℕ) : ZMod 19) k =
      some (((10 : ℕ) : ZMod 19), ((6 : ℕ) : ZMod 19)) := by
    rw [params.ecdsaSign_eq_some_iff]
    refine ⟨hr4.symm, ?_, zmod_nat_ne_zero (by decide), zmod_nat_ne_zero (by decide)⟩
    exact zmod_eq_inv_mul_lin (n := 19) (a := 6) (b := 4) (h := 11) (d := 7) (r := 10)
      (by decide) (by decide)
  have hne12 : ((5 : ℕ) : ZMod 19) ≠ ((11 : ℕ) : ZMod 19) := zmod_nat_ne (by decide)
  have hv1 := params.ecdsa_verify_sign d ((5 : ℕ) : ZMod 19) k hsign1
  have hvm := (params.ecdsa_verify_publicKey_neg_s d ((5 : ℕ) : ZMod 19)
    ((10 : ℕ) : ZMod 19) ((14 : ℕ) : ZMod 19)).trans hv1
  have hrecK := params.ecdsa_nonce_reuse_recover_nonce d k hsign1 hsign2 hne12
  have hrecD := params.ecdsa_nonce_reuse_recover_privateKey d k hsign1 hsign2 hne12
  have hneg_ne : -((14 : ℕ) : ZMod 19) ≠ ((14 : ℕ) : ZMod 19) := by
    intro h0
    have h28 : ((28 : ℕ) : ZMod 19) = 0 := by
      have : ((28 : ℕ) : ZMod 19) = ((14 : ℕ) : ZMod 19) + ((14 : ℕ) : ZMod 19) := by
        push_cast; ring
      rw [this]
      linear_combination -h0
    exact zmod_nat_ne_zero (m := 19) (a := 28) (by decide) h28
  refine ⟨hp, hn, params, d, k, ((5 : ℕ) : ZMod 19), ((11 : ℕ) : ZMod 19),
    (((10 : ℕ) : ZMod 19), ((14 : ℕ) : ZMod 19)),
    (((10 : ℕ) : ZMod 19), ((6 : ℕ) : ZMod 19)),
    hne12, hsign1, hsign2, hv1, fun hp' => hneg_ne (congrArg Prod.snd hp'), hvm,
    hrecK.2.2.2.symm, hrecD.symm⟩

/-- **Unconditional ROM Completeness & SUF-CMA Break Witness**: instantiates `TwoNonceCoins` on
`y² = x³ + 2 x + 2 / GF(17)` (`k₁ = 4, r₁ = 10` and `k₂ = 9, r₂ = 6`), certifying both
`Scheme.Correct` and `ROMSignature.sufCmaGame = PMF.pure true` via the 1-query
`malleabilityForger`. -/
theorem witness_ecdsa_rom_and_not_sufCma :
    ∃ (_ : Fact (Nat.Prime 17)) (_ : Fact (Nat.Prime 19)) (params : ECDSAParams 17 19)
      (coins : ECDSAParams.TwoNonceCoins params),
      (params.toROMScheme Bool (PMF.pure coins)).Correct ∧
      (params.malleabilityForger true).CallBounded 1 0 ∧
      Cslib.Crypto.Protocols.ROMSignature.sufCmaGame
        (params.toROMScheme Bool (PMF.pure coins)) (params.malleabilityForger true) =
        PMF.pure true := by
  have hp : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hn : Fact (Nat.Prime 19) := ⟨by decide⟩
  let params := gf17Params hp hn
  let k₁ : (ZMod 19)ˣ := Units.mk0 ((4 : ℕ) : ZMod 19) (zmod_nat_ne_zero (by decide))
  let k₂ : (ZMod 19)ˣ := Units.mk0 ((9 : ℕ) : ZMod 19) (zmod_nat_ne_zero (by decide))
  have hm := gf17_multiples hp hn
  have hr₁ : params.nonceR k₁ = ((10 : ℕ) : ZMod 19) := gf17_nonceR_eq (k := k₁) (by decide) hm.2.1
  have hr₂ : params.nonceR k₂ = ((6 : ℕ) : ZMod 19) :=
    gf17_nonceR_eq (k := k₂) (by decide) hm.2.2.2.2
  let coins : ECDSAParams.TwoNonceCoins params :=
    { k₁ := k₁
      k₂ := k₂
      r₁_ne_zero := by rw [hr₁]; exact zmod_nat_ne_zero (by decide)
      r₂_ne_zero := by rw [hr₂]; exact zmod_nat_ne_zero (by decide)
      r₁_ne_r₂ := by rw [hr₁, hr₂]; exact zmod_nat_ne (by decide) }
  have hn2 : (2 : ZMod 19) ≠ 0 := by simpa using zmod_nat_ne_zero (m := 19) (a := 2) (by decide)
  exact ⟨hp, hn, params, coins,
    params.toROMScheme_correct Bool (PMF.pure coins),
    params.malleabilityForger_callBounded true,
    params.ecdsa_not_sufCma true (PMF.pure coins) hn2⟩

/-- **Unconditional Cloud–Fog–IoT Protocol, Key Escrow, Replay & Nonce-Repair Witness**:
executes both phases of Section 4.3 on `ECDSAParams 17 19`, demonstrating honest authentication,
Fog-side key escrow, stateless replayability of §4.3, and strict replay rejection under the
`FreshNonceFogState` repair. -/
theorem witness_fogIoT_protocol_escrow_and_replay_repair :
    ∃ (_ : Fact (Nat.Prime 17)) (_ : Fact (Nat.Prime 19)) (params : ECDSAParams 17 19)
      (cst' : CloudState params ℕ ℕ) (fst' : FogState params ℕ ℕ)
      (fogBundle devBundle : KeySigBundle params)
      (σFog σDev σEscrow : ZMod 19 × ZMod 19),
      cloudVerifyFogAuth cst' (fun m : ℕ => (m : ZMod 19)) ⟨1, 5, σFog⟩ = .valid ∧
      fogVerifyDeviceAuth fst' (fun m : ℕ => (m : ZMod 19)) ⟨42, 5, σDev⟩ = .valid ∧
      fogVerifyDeviceAuth fst' (fun m : ℕ => (m : ZMod 19)) ⟨42, 11, σEscrow⟩ = .valid ∧
      (∀ m : ℕ,
        fogVerifyDeviceTrace fst' (fun m : ℕ => (m : ZMod 19))
          (List.replicate m ⟨42, 5, σDev⟩) = List.replicate m .valid) ∧
      (let st0 : FreshNonceFogState params ℕ ℕ ℕ := ⟨fst', []⟩
       let hashReq : ℕ → ℕ → ℕ → ZMod 19 := fun _ _ m => (m : ZMod 19)
       let res := freshNonceFogVerify st0 hashReq ⟨42, 1, 5, σDev⟩
       res.1 = .valid ∧ (freshNonceFogVerify res.2 hashReq ⟨42, 1, 5, σDev⟩).1 = .notValid) ∧
      fogBundle.pk ≠ 0 ∧ devBundle.pk ≠ 0 := by
  have hp : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hn : Fact (Nat.Prime 19) := ⟨by decide⟩
  let params := gf17Params hp hn
  let dCloud : (ZMod 19)ˣ := Units.mk0 ((3 : ℕ) : ZMod 19) (zmod_nat_ne_zero (by decide))
  let dFog : (ZMod 19)ˣ := Units.mk0 ((5 : ℕ) : ZMod 19) (zmod_nat_ne_zero (by decide))
  let dDev : (ZMod 19)ˣ := Units.mk0 ((7 : ℕ) : ZMod 19) (zmod_nat_ne_zero (by decide))
  let kCloud : (ZMod 19)ˣ := Units.mk0 ((2 : ℕ) : ZMod 19) (zmod_nat_ne_zero (by decide))
  let kFog : (ZMod 19)ˣ := Units.mk0 ((5 : ℕ) : ZMod 19) (zmod_nat_ne_zero (by decide))
  let kDev : (ZMod 19)ˣ := Units.mk0 ((4 : ℕ) : ZMod 19) (zmod_nat_ne_zero (by decide))
  let kEscrow : (ZMod 19)ˣ := Units.mk0 ((6 : ℕ) : ZMod 19) (zmod_nat_ne_zero (by decide))
  have hm := gf17_multiples hp hn
  have hr2 : params.nonceR kCloud = ((13 : ℕ) : ZMod 19) :=
    gf17_nonceR_eq (k := kCloud) (by decide) hm.1
  have hr5 : params.nonceR kFog = ((5 : ℕ) : ZMod 19) :=
    gf17_nonceR_eq (k := kFog) (by decide) hm.2.2.1
  have hr4 : params.nonceR kDev = ((10 : ℕ) : ZMod 19) :=
    gf17_nonceR_eq (k := kDev) (by decide) hm.2.1
  have hr6 : params.nonceR kEscrow = ((9 : ℕ) : ZMod 19) :=
    gf17_nonceR_eq (k := kEscrow) (by decide) hm.2.2.2.1
  have hCloudReg : params.ecdsaSign dCloud ((1 : ℕ) : ZMod 19) kCloud =
      some (((13 : ℕ) : ZMod 19), ((1 : ℕ) : ZMod 19)) := by
    rw [params.ecdsaSign_eq_some_iff]
    refine ⟨hr2.symm, ?_, zmod_nat_ne_zero (by decide), zmod_nat_ne_zero (by decide)⟩
    exact zmod_eq_inv_mul_lin (n := 19) (a := 1) (b := 2) (h := 1) (d := 3) (r := 13)
      (by decide) (by decide)
  have hFogSign : params.ecdsaSign dFog ((5 : ℕ) : ZMod 19) kDev =
      some (((10 : ℕ) : ZMod 19), ((9 : ℕ) : ZMod 19)) := by
    rw [params.ecdsaSign_eq_some_iff]
    refine ⟨hr4.symm, ?_, zmod_nat_ne_zero (by decide), zmod_nat_ne_zero (by decide)⟩
    exact zmod_eq_inv_mul_lin (n := 19) (a := 9) (b := 4) (h := 5) (d := 5) (r := 10)
      (by decide) (by decide)
  have hFogReg : params.ecdsaSign dFog ((42 : ℕ) : ZMod 19) kFog =
      some (((5 : ℕ) : ZMod 19), ((2 : ℕ) : ZMod 19)) := by
    rw [params.ecdsaSign_eq_some_iff]
    refine ⟨hr5.symm, ?_, zmod_nat_ne_zero (by decide), zmod_nat_ne_zero (by decide)⟩
    exact zmod_eq_inv_mul_lin (n := 19) (a := 2) (b := 5) (h := 42) (d := 5) (r := 5)
      (by decide) (by decide)
  have hDevSign : params.ecdsaSign dDev ((5 : ℕ) : ZMod 19) kDev =
      some (((10 : ℕ) : ZMod 19), ((14 : ℕ) : ZMod 19)) := by
    rw [params.ecdsaSign_eq_some_iff]
    refine ⟨hr4.symm, ?_, zmod_nat_ne_zero (by decide), zmod_nat_ne_zero (by decide)⟩
    exact zmod_eq_inv_mul_lin (n := 19) (a := 14) (b := 4) (h := 5) (d := 7) (r := 10)
      (by decide) (by decide)
  have hEscrowSign : params.ecdsaSign dDev ((11 : ℕ) : ZMod 19) kEscrow =
      some (((9 : ℕ) : ZMod 19), ((6 : ℕ) : ZMod 19)) := by
    rw [params.ecdsaSign_eq_some_iff]
    refine ⟨hr6.symm, ?_, zmod_nat_ne_zero (by decide), zmod_nat_ne_zero (by decide)⟩
    exact zmod_eq_inv_mul_lin (n := 19) (a := 6) (b := 6) (h := 11) (d := 7) (r := 9)
      (by decide) (by decide)
  let cst0 : CloudState params ℕ ℕ := CloudState.init params dCloud
  have hCloudReg' : params.ecdsaSign cst0.cloudKey ((1 : ℕ) : ZMod 19) kCloud =
      some (((13 : ℕ) : ZMod 19), ((1 : ℕ) : ZMod 19)) := by
    simpa [cst0] using hCloudReg
  obtain ⟨cst', fogBundle, _, _, hFogPk, _, _, hFogValid⟩ :=
    initPhase_honest_valid cst0 (fun x : ℕ => (x : ZMod 19)) (fun m : ℕ => (m : ZMod 19))
      1 dFog kCloud kDev 5 hCloudReg' hFogSign
  let fst0 : FogState params ℕ ℕ := FogState.init params 1 dFog
  have hFogReg' : params.ecdsaSign fst0.fogKey ((42 : ℕ) : ZMod 19) kFog =
      some (((5 : ℕ) : ZMod 19), ((2 : ℕ) : ZMod 19)) := by
    simpa [fst0] using hFogReg
  obtain ⟨fst', devBundle, hissueDev, hDevSk, hDevPk, hDevPkLookup, _, hDevValid⟩ :=
    iotAuth_honest_valid cst' fst0 (fun x : ℕ => (x : ZMod 19)) (fun m : ℕ => (m : ZMod 19))
      42 dDev kFog kDev 5 hFogReg' hDevSign
  have hEscrowValid :
      fogVerifyDeviceAuth fst' (fun m : ℕ => (m : ZMod 19))
        ⟨42, 11, (((9 : ℕ) : ZMod 19), ((6 : ℕ) : ZMod 19))⟩ = .valid :=
    (fogIssueDeviceKeys_key_escrow _ (fun x : ℕ => (x : ZMod 19)) (fun m : ℕ => (m : ZMod 19))
      42 dDev kFog kEscrow 11 hissueDev (by rwa [hDevSk])).2
  have hReplay := iotAuth_stateless_replay fst' (fun m : ℕ => (m : ZMod 19))
    ⟨42, 5, (((10 : ℕ) : ZMod 19), ((14 : ℕ) : ZMod 19))⟩ hDevValid
  let hashReq : ℕ → ℕ → ℕ → ZMod 19 := fun _ _ m => (m : ZMod 19)
  have hFresh := freshNonceFogAuth_honest_valid (⟨fst', []⟩ : FreshNonceFogState params ℕ ℕ ℕ)
    hashReq 42 dDev kDev 1 5 hDevPkLookup (by simp) hDevSign
  have hRej : (freshNonceFogVerify
      (freshNonceFogVerify (⟨fst', []⟩ : FreshNonceFogState params ℕ ℕ ℕ)
        hashReq ⟨42, 1, 5, (((10 : ℕ) : ZMod 19), ((14 : ℕ) : ZMod 19))⟩).2
      hashReq ⟨42, 1, 5, (((10 : ℕ) : ZMod 19), ((14 : ℕ) : ZMod 19))⟩).1 = .notValid := by
    cases hres : freshNonceFogVerify (⟨fst', []⟩ : FreshNonceFogState params ℕ ℕ ℕ)
        hashReq ⟨42, 1, 5, (((10 : ℕ) : ZMod 19), ((14 : ℕ) : ZMod 19))⟩ with
    | mk out st' =>
      have hout : out = .valid := by
        have h1 := hFresh.1
        rw [hres] at h1
        exact h1
      subst hout
      exact freshNonceFogAuth_replay_rejected ⟨fst', []⟩ st' hashReq
        ⟨42, 1, 5, (((10 : ℕ) : ZMod 19), ((14 : ℕ) : ZMod 19))⟩ hres
  exact ⟨hp, hn, params, cst', fst', fogBundle, devBundle,
    (((10 : ℕ) : ZMod 19), ((9 : ℕ) : ZMod 19)),
    (((10 : ℕ) : ZMod 19), ((14 : ℕ) : ZMod 19)),
    (((9 : ℕ) : ZMod 19), ((6 : ℕ) : ZMod 19)),
    hFogValid, hDevValid, hEscrowValid, hReplay, ⟨hFresh.1, hRej⟩,
    by rw [hFogPk]; exact params.publicKey_ne_zero dFog,
    by rw [hDevPk]; exact params.publicKey_ne_zero dDev⟩

/-- **Unconditional Montgomery Curve & Cofactor ECDSA Witness**: instantiates
`MontgomeryCurve (ZMod 17)` (`y² = x³ + 8 x² + x`, `A = 8, B = 1`) and `ECDSAParams.ofMontgomery`
with prime-order base point `G = (2, 5)` of exact order `5` (certified via
`montLadderChain_certifies_nsmul_eq_zero`), verifying `4 ∣ params.cofactor`. -/
theorem witness_montgomery_cofactor_ecdsa :
    ∃ (_ : Fact (Nat.Prime 17)) (_ : Fact (Nat.Prime 5))
      (M : MontgomeryCurve (ZMod 17)) (params : ECDSAParams 17 5),
      params.curve = M.toWeierstrass ∧
      4 ∣ params.cofactor ∧
      params.G ≠ 0 := by
  have hp : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hn : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h2 : (2 : ZMod 17) ≠ 0 := by simpa using zmod_nat_ne_zero (m := 17) (a := 2) (by decide)
  have hA2 : (((8 : ℕ) : ZMod 17) ^ 2 - 4) ≠ 0 := by
    have h60 : ((60 : ℕ) : ZMod 17) ≠ 0 := zmod_nat_ne_zero (m := 17) (a := 60) (by decide)
    have heq : ((60 : ℕ) : ZMod 17) = ((8 : ℕ) : ZMod 17) ^ 2 - 4 := by
      have : (60 + 4 : ℕ) = 8 ^ 2 := by decide
      have hc := congrArg (Nat.cast (R := ZMod 17)) this
      push_cast at hc
      linear_combination hc
    rwa [← heq]
  let M : MontgomeryCurve (ZMod 17) :=
    { A := ((8 : ℕ) : ZMod 17)
      B := 1
      nondegenerate := by simpa using hA2 }
  have hA4 : ((8 : ℕ) : ZMod 17) ^ 2 ≠ 4 := sub_ne_zero.mp hA2
  have hEllModel : (TauCeti.Montgomery.model ((8 : ℕ) : ZMod 17) 1).IsElliptic :=
    (TauCeti.Montgomery.isElliptic_model_iff_ne_zero (K := ZMod 17)).mpr ⟨h2, one_ne_zero, hA4⟩
  have hGeq : (TauCeti.Montgomery.model ((8 : ℕ) : ZMod 17) 1).toAffine.Equation
      ((2 : ℕ) : ZMod 17) ((5 : ℕ) : ZMod 17) := by
    have hc : ((25 : ℕ) : ZMod 17) = ((42 : ℕ) : ZMod 17) := zmod_nat_eq (by decide)
    have hpt : ((5 : ℕ) : ZMod 17) ^ 2 =
        ((2 : ℕ) : ZMod 17) ^ 3 + ((8 : ℕ) : ZMod 17) * ((2 : ℕ) : ZMod 17) ^ 2 +
          ((2 : ℕ) : ZMod 17) := by
      calc ((5 : ℕ) : ZMod 17) ^ 2 = ((25 : ℕ) : ZMod 17) := by norm_num
        _ = ((42 : ℕ) : ZMod 17) := hc
        _ = _ := by norm_num
    have h := (TauCeti.Montgomery.equation_model_iff (A := ((8 : ℕ) : ZMod 17))
      (B := (1 : ZMod 17)) one_ne_zero ((2 : ℕ) : ZMod 17) ((5 : ℕ) : ZMod 17)).mpr
      (by rw [one_mul]; exact hpt)
    simpa only [one_mul, one_pow] using h
  have hGns : (TauCeti.Montgomery.model ((8 : ℕ) : ZMod 17) 1).toAffine.Nonsingular
      ((2 : ℕ) : ZMod 17) ((5 : ℕ) : ZMod 17) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp hGeq
  let Gmodel : (TauCeti.Montgomery.model ((8 : ℕ) : ZMod 17) 1).toAffine.Point :=
    .some ((2 : ℕ) : ZMod 17) ((5 : ℕ) : ZMod 17) hGns
  have h5G : 5 • Gmodel = 0 := by
    have hcert : StepChain (repeatPow2 2 (montStepFast 17 (8 + 2) 4 2 1 5))
        (fun st => st.2.1.2 % 17 = 0) (2 ^ 3, (1 % 17, 0), (2 % 17, 1 % 17)) [] := rfl
    exact montLadderChain_certifies_nsmul_eq_zero h2 8 2 2 (2 ^ 3) 5 []
      rfl (by decide) hGns (zmod_nat_ne_zero (by decide)) hcert
  have hordModel : addOrderOf Gmodel = 5 :=
    addOrderOf_eq_prime_of_nsmul_eq_zero hn.out (by simp [Gmodel]) h5G
  let G : M.toWeierstrass.toAffine.Point := (montgomeryToTauCetiEquiv M).symm Gmodel
  have hordG : addOrderOf G = 5 := by
    rw [AddEquiv.addOrderOf_eq (montgomeryToTauCetiEquiv M).symm Gmodel]
    exact hordModel
  let params := ECDSAParams.ofMontgomery M h2 G hordG
  have hchar : ringChar (ZMod 17) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have h4 : 4 ∣ params.cofactor :=
    ECDSAParams.four_dvd_cofactor_of_montgomery M h2 hchar (by decide) G hordG
  exact ⟨hp, hn, M, params, ECDSAParams.ofMontgomery_curve M h2 G hordG, h4, params.G_ne_zero⟩

/-- **Unconditional Complete Twisted Edwards Curve Witness**: instantiates
`TwistedEdwardsCurve (ZMod 7)` with `u = 2 = 3²` (square) and `v = 3` (non-square), exhibiting
distinct non-identity points `P = (1, 2)` and `Q = (3, 3)` with nonzero unified addition and
doubling denominators (`1 ± v x₁ x₂ y₁ y₂ ≠ 0`). -/
theorem witness_twisted_edwards_complete :
    ∃ (_ : Fact (Nat.Prime 7)) (E : TwistedEdwardsCurve (ZMod 7))
      (hu : IsSquare E.u) (hv : ¬ IsSquare E.v) (P Q : E.Point),
      P ≠ E.zero ∧ Q ≠ E.zero ∧ P ≠ Q ∧
      1 + E.v * P.x * Q.x * P.y * Q.y ≠ 0 ∧
      1 - E.v * P.x * Q.x * P.y * Q.y ≠ 0 ∧
      E.add hu hv P Q = E.add hu hv Q P ∧
      E.add hu hv (E.neg P) P = E.zero := by
  have h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  let E : TwistedEdwardsCurve (ZMod 7) :=
    { u := ((2 : ℕ) : ZMod 7)
      v := ((3 : ℕ) : ZMod 7)
      u_ne_zero := zmod_nat_ne_zero (by decide)
      v_ne_zero := zmod_nat_ne_zero (by decide)
      u_ne_v := zmod_nat_ne (by decide) }
  have hu : IsSquare E.u := ⟨((3 : ℕ) : ZMod 7), by
    have hc : ((2 : ℕ) : ZMod 7) = ((3 * 3 : ℕ) : ZMod 7) := zmod_nat_eq (by decide)
    push_cast at hc
    exact hc⟩
  have hv : ¬ IsSquare E.v := by
    rintro ⟨r, hr⟩
    have hr' : (r.val * r.val) % 7 = 3 % 7 := by
      have hc : ((r.val * r.val : ℕ) : ZMod 7) = ((3 : ℕ) : ZMod 7) := by
        simpa [E, Nat.cast_mul, ZMod.natCast_zmod_val] using hr.symm
      exact (ZMod.natCast_eq_natCast_iff' _ _ 7).mp hc
    have hnone : ∀ x : ℕ, x < 7 → (x * x) % 7 ≠ 3 % 7 := by decide
    exact hnone r.val r.val_lt hr'
  have hPeq : E.Equation ((1 : ℕ) : ZMod 7) ((2 : ℕ) : ZMod 7) := by
    have hc : ((6 : ℕ) : ZMod 7) = ((13 : ℕ) : ZMod 7) := zmod_nat_eq (by decide)
    change E.u * ((1 : ℕ) : ZMod 7) ^ 2 + ((2 : ℕ) : ZMod 7) ^ 2 =
      1 + E.v * ((1 : ℕ) : ZMod 7) ^ 2 * ((2 : ℕ) : ZMod 7) ^ 2
    calc E.u * ((1 : ℕ) : ZMod 7) ^ 2 + ((2 : ℕ) : ZMod 7) ^ 2 = ((6 : ℕ) : ZMod 7) := by
          dsimp only [E]; norm_num
      _ = ((13 : ℕ) : ZMod 7) := hc
      _ = _ := by dsimp only [E]; norm_num
  have hQeq : E.Equation ((3 : ℕ) : ZMod 7) ((3 : ℕ) : ZMod 7) := by
    have hc : ((27 : ℕ) : ZMod 7) = ((244 : ℕ) : ZMod 7) := zmod_nat_eq (by decide)
    change E.u * ((3 : ℕ) : ZMod 7) ^ 2 + ((3 : ℕ) : ZMod 7) ^ 2 =
      1 + E.v * ((3 : ℕ) : ZMod 7) ^ 2 * ((3 : ℕ) : ZMod 7) ^ 2
    calc E.u * ((3 : ℕ) : ZMod 7) ^ 2 + ((3 : ℕ) : ZMod 7) ^ 2 = ((27 : ℕ) : ZMod 7) := by
          dsimp only [E]; norm_num
      _ = ((244 : ℕ) : ZMod 7) := hc
      _ = _ := by dsimp only [E]; norm_num
  let P : E.Point := ⟨((1 : ℕ) : ZMod 7), ((2 : ℕ) : ZMod 7), hPeq⟩
  let Q : E.Point := ⟨((3 : ℕ) : ZMod 7), ((3 : ℕ) : ZMod 7), hQeq⟩
  have hden := E.denom_ne_zero hu hv P Q
  refine ⟨h7, E, hu, hv, P, Q, ?_, ?_, ?_, hden.1, hden.2, E.add_comm hu hv P Q,
    E.neg_add_cancel hu hv P⟩
  · intro h
    exact zmod_nat_ne (m := 7) (a := 1) (b := 0) (by decide)
      (by simpa [P] using congrArg TwistedEdwardsCurve.Point.x h)
  · intro h
    exact zmod_nat_ne (m := 7) (a := 3) (b := 0) (by decide)
      (by simpa [Q] using congrArg TwistedEdwardsCurve.Point.x h)
  · intro h
    exact zmod_nat_ne (m := 7) (a := 1) (b := 3) (by decide)
      (by simpa [P, Q] using congrArg TwistedEdwardsCurve.Point.x h)

end Papers.arxiv_2408_02826
