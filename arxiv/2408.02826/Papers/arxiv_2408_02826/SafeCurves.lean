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

public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Hasse
public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Montgomery
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2408_02826.Curves

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Five Safe ECC Curves: Domain Parameters, Validity, Order Certification & Discrepancies

Formalizes all five elliptic curves specified in Section 4 (Table 1, `paper.md:115-164`) and
Section 5 (Table 2, `paper.md:278-287`) of Shaaban et al., *"Efficient ECC-based authentication
scheme for fog-based IoT environment"* (`arXiv:2408.02826`):

1. **M-221** (221-bit Montgomery curve, `p = 2²²¹ - 3`, `h = 8`)
2. **M-511** (511-bit Montgomery curve, `p = 2⁵¹¹ - 187`, `h = 8`; abstract prints "M-551")
3. **Brainpool P256t1** (256-bit short Weierstrass curve, `h = 1`)
4. **SECP256r1** (256-bit short Weierstrass curve, `h = 1`)
5. **Curve25519** (255-bit Montgomery curve, `p = 2²⁵⁵ - 19`, `h = 8`)

For every curve we prove:
- exact bit-length bounds matching Table 2 (`2^(k - 1) ≤ p < 2^k`),
- nondegeneracy (`B (A² - 4) ≠ 0` or `4 a³ + 27 b² ≠ 0`) instantiating canonical
  `MontgomeryCurve (ZMod p)` / `WeierstrassCurve (ZMod p)` carriers,
- base-point membership (`G` satisfies the curve equation and is nonsingular), and
- verified low-overhead Jacobian (`jacChain_certifies_nsmul_eq_zero`) and Montgomery
  (`montLadderChain_certifies_nsmul_eq_zero` from `Curves.lean`) certification machinery used in
  `SafeCurvesOrder.lean` to certify **`n • G = 0`** and **`addOrderOf G = n`** for all five curves
  in the Lean 4 kernel without `native_decide`.

We also formalize the **Table 1 Curve25519 prime discrepancy** (`paper.md:157`): the printed
76-digit integer omits one `0` digit from `2²⁵⁵ - 19`, making it a 252-bit number on which Table 1's
base point `G` does not lie on the curve and — via Hasse's theorem (`WeierstrassCurve.hasse_bound`)
— **no** elliptic curve over `ZMod p_lit` can have `8 * n` points.
-/

public section

namespace Papers.arxiv_2408_02826

/-! ### Verified Jacobian Scalar Multiplication for Short Weierstrass Curves -/

/-- Modular subtraction `(a % p - b % p) mod p` on `ℕ`. -/
@[expose] def subMod (p a b : ℕ) : ℕ :=
  (a % p + p - b % p) % p

/-- Casting `subMod p a b` to `ZMod p` equals `(a : ZMod p) - (b : ZMod p)`. -/
theorem subMod_cast {p : ℕ} (hp : 0 < p) (a b : ℕ) :
    ((subMod p a b : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
  have hb : b % p ≤ a % p + p := by
    have hlt : b % p < p := Nat.mod_lt b hp
    omega
  simp only [subMod, ZMod.natCast_mod, Nat.cast_sub hb, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- Factor-ring (`r ∣ p`) cast of `subMod p a b` to `ZMod r`. -/
theorem subMod_cast_dvd {r p : ℕ} (hr : r ∣ p) (hp : 0 < p) (a b : ℕ) :
    ((subMod p a b : ℕ) : ZMod r) = (a : ZMod r) - (b : ZMod r) := by
  have hb : b % p ≤ a % p + p := by
    have hlt : b % p < p := Nat.mod_lt b hp
    omega
  have hpz : (p : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff p r).mpr hr
  have hmod : ∀ x : ℕ, ((x % p : ℕ) : ZMod r) = (x : ZMod r) := fun x => by
    have hd : x / p * p + x % p = x := Nat.div_add_mod' x p
    have hc := congrArg (Nat.cast (R := ZMod r)) hd
    simpa [hpz] using hc
  simp only [subMod, hmod, Nat.cast_sub hb, Nat.cast_add, hpz, add_zero]

/-- Jacobian doubling `(X, Y, Z) ↦ 2 (X, Y, Z)` modulo `p` for `y² = x³ + a x + b`. -/
@[expose] def jacDoubleMod (p a : ℕ) (P : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let X := P.1 % p
  let Y := P.2.1 % p
  let Z := P.2.2 % p
  if Z = 0 ∨ Y = 0 then
    (0, 1, 0)
  else
    let Y2 := Y * Y % p
    let S := 4 * X * Y2 % p
    let X2 := X * X % p
    let Z2 := Z * Z % p
    let Z4 := Z2 * Z2 % p
    let M := (3 * X2 + a * Z4) % p
    let X3 := subMod p (M * M % p) (2 * S % p)
    let Y4 := Y2 * Y2 % p
    let Y3 := subMod p (M * subMod p S X3 % p) (8 * Y4 % p)
    let Z3 := 2 * Y * Z % p
    (X3, Y3, Z3)

/-- Jacobian addition `(X₁, Y₁, Z₁) + (X₂, Y₂, Z₂)` modulo `p` for `y² = x³ + a x + b`. -/
@[expose] def jacAddMod (p a : ℕ) (P₁ P₂ : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let X₁ := P₁.1 % p
  let Y₁ := P₁.2.1 % p
  let Z₁ := P₁.2.2 % p
  let X₂ := P₂.1 % p
  let Y₂ := P₂.2.1 % p
  let Z₂ := P₂.2.2 % p
  if Z₁ = 0 then
    (X₂, Y₂, Z₂)
  else if Z₂ = 0 then
    (X₁, Y₁, Z₁)
  else
    let Z1sq := Z₁ * Z₁ % p
    let Z2sq := Z₂ * Z₂ % p
    let U₁ := X₁ * Z2sq % p
    let U₂ := X₂ * Z1sq % p
    let S₁ := Y₁ * (Z2sq * Z₂ % p) % p
    let S₂ := Y₂ * (Z1sq * Z₁ % p) % p
    if U₁ = U₂ then
      if S₁ = S₂ then jacDoubleMod p a (X₁, Y₁, Z₁) else (0, 1, 0)
    else
      let H := subMod p U₂ U₁
      let R := subMod p S₂ S₁
      let H2 := H * H % p
      let H3 := H2 * H % p
      let U1H2 := U₁ * H2 % p
      let X3 := subMod p (subMod p (R * R % p) H3) (2 * U1H2 % p)
      let Y3 := subMod p (R * subMod p U1H2 X3 % p) (S₁ * H3 % p)
      let Z3 := H * Z₁ % p * Z₂ % p
      (X3, Y3, Z3)

/-- Relation asserting that a Jacobian triple `(X, Y, Z)` over `ℕ` represents the affine point
`P` on `shortWeierstrassCurve (a : ZMod p) (b : ZMod p)`. -/
def JacRepresents {p : ℕ} [Fact p.Prime] (a b : ZMod p)
    (P : (shortWeierstrassCurve a b).toAffine.Point) (T : ℕ × ℕ × ℕ) : Prop :=
  if (T.2.2 : ZMod p) = 0 then
    P = 0
  else
    ∃ h : (shortWeierstrassCurve a b).toAffine.Nonsingular
        ((T.1 : ZMod p) / (T.2.2 : ZMod p) ^ 2) ((T.2.1 : ZMod p) / (T.2.2 : ZMod p) ^ 3),
      P = .some _ _ h

/-- `JacRepresents` when `Z ≡ 0 (mod p)` reduces to `P = 0`. -/
theorem jacRepresents_of_z_eq_zero {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {P : (shortWeierstrassCurve a b).toAffine.Point} {T : ℕ × ℕ × ℕ}
    (hz : (T.2.2 : ZMod p) = 0) :
    JacRepresents a b P T ↔ P = 0 := by
  simp [JacRepresents, hz]

/-- `JacRepresents` when `Z ≢ 0 (mod p)` reduces to affine representation. -/
theorem jacRepresents_of_z_ne_zero {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {P : (shortWeierstrassCurve a b).toAffine.Point} {T : ℕ × ℕ × ℕ}
    (hz : (T.2.2 : ZMod p) ≠ 0) :
    JacRepresents a b P T ↔
      ∃ h : (shortWeierstrassCurve a b).toAffine.Nonsingular
          ((T.1 : ZMod p) / (T.2.2 : ZMod p) ^ 2) ((T.2.1 : ZMod p) / (T.2.2 : ZMod p) ^ 3),
        P = .some _ _ h := by
  simp [JacRepresents, hz]

/-- `JacRepresents` depends only on the `ZMod p` residues of `(X, Y, Z)`. -/
theorem jacRepresents_congr_zmod {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {P : (shortWeierstrassCurve a b).toAffine.Point} {T₁ T₂ : ℕ × ℕ × ℕ}
    (hx : (T₁.1 : ZMod p) = (T₂.1 : ZMod p))
    (hy : (T₁.2.1 : ZMod p) = (T₂.2.1 : ZMod p))
    (hz : (T₁.2.2 : ZMod p) = (T₂.2.2 : ZMod p)) :
    JacRepresents a b P T₁ ↔ JacRepresents a b P T₂ := by
  simp only [JacRepresents, hx, hy, hz]

private lemma nat_mod_eq_zero_iff_zmod {p : ℕ} (x : ℕ) :
    x % p = 0 ↔ (x : ZMod p) = 0 := by
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

private lemma nat_mod_eq_iff_zmod {p : ℕ} (x y : ℕ) :
    x % p = y % p ↔ (x : ZMod p) = (y : ZMod p) := by
  rw [ZMod.natCast_eq_natCast_iff']

private lemma shortWeierstrass_negY {F : Type*} [Field F] (a b x y : F) :
    (shortWeierstrassCurve a b).toAffine.negY x y = -y := by
  simp only [WeierstrassCurve.Affine.negY]
  change -y - (shortWeierstrassCurve a b).a₁ * x - (shortWeierstrassCurve a b).a₃ = -y
  simp only [shortWeierstrassCurve_a₁, shortWeierstrassCurve_a₃, zero_mul, sub_zero]

private lemma shortWeierstrass_addX {F : Type*} [Field F] (a b x₁ x₂ ℓ : F) :
    (shortWeierstrassCurve a b).toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  simp only [WeierstrassCurve.Affine.addX]
  change ℓ ^ 2 + (shortWeierstrassCurve a b).a₁ * ℓ - (shortWeierstrassCurve a b).a₂ - x₁ - x₂ = _
  simp only [shortWeierstrassCurve_a₁, shortWeierstrassCurve_a₂, zero_mul, add_zero, sub_zero]

private lemma shortWeierstrass_addY {F : Type*} [Field F] (a b x₁ x₂ y₁ ℓ : F) :
    (shortWeierstrassCurve a b).toAffine.addY x₁ x₂ y₁ ℓ =
      -(ℓ * ((ℓ ^ 2 - x₁ - x₂) - x₁) + y₁) := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, shortWeierstrass_negY,
    shortWeierstrass_addX]

private lemma shortWeierstrass_slope_self {F : Type*} [Field F] [DecidableEq F] (a b x y : F)
    (hy : y ≠ (shortWeierstrassCurve a b).toAffine.negY x y) :
    (shortWeierstrassCurve a b).toAffine.slope x x y y = (3 * x ^ 2 + a) / (2 * y) := by
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, shortWeierstrass_negY]
  change (3 * x ^ 2 + 2 * (shortWeierstrassCurve a b).a₂ * x + (shortWeierstrassCurve a b).a₄ -
      (shortWeierstrassCurve a b).a₁ * y) / (y - -y) = _
  simp only [shortWeierstrassCurve_a₁, shortWeierstrassCurve_a₂, shortWeierstrassCurve_a₄]
  ring_nf

/-- Soundness of Jacobian doubling `jacDoubleMod` with respect to `JacRepresents`. -/
theorem jacDoubleMod_sound {p : ℕ} [Fact p.Prime] (hp2 : (2 : ZMod p) ≠ 0)
    (a : ℕ) (b : ZMod p) {P : (shortWeierstrassCurve (a : ZMod p) b).toAffine.Point}
    {T : ℕ × ℕ × ℕ} (hT : JacRepresents (a : ZMod p) b P T) :
    JacRepresents (a : ZMod p) b (P + P) (jacDoubleMod p a T) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold jacDoubleMod
  dsimp only
  by_cases hZY : T.2.2 % p = 0 ∨ T.2.1 % p = 0
  · simp only [hZY, ↓reduceIte]
    unfold JacRepresents
    simp only [Nat.cast_zero, ↓reduceIte]
    rcases hZY with hZ | hY
    · have hZ0 : (T.2.2 : ZMod p) = 0 := (nat_mod_eq_zero_iff_zmod T.2.2).mp hZ
      unfold JacRepresents at hT
      simp only [hZ0, ↓reduceIte] at hT
      rw [hT, add_zero]
    · by_cases hZ0 : (T.2.2 : ZMod p) = 0
      · unfold JacRepresents at hT
        simp only [hZ0, ↓reduceIte] at hT
        rw [hT, add_zero]
      · unfold JacRepresents at hT
        simp only [hZ0, ↓reduceIte] at hT
        obtain ⟨hns, rfl⟩ := hT
        have hY0 : (T.2.1 : ZMod p) = 0 := (nat_mod_eq_zero_iff_zmod T.2.1).mp hY
        have hy : (T.2.1 : ZMod p) / (T.2.2 : ZMod p) ^ 3 =
            (shortWeierstrassCurve (a : ZMod p) b).toAffine.negY
              ((T.1 : ZMod p) / (T.2.2 : ZMod p) ^ 2)
              ((T.2.1 : ZMod p) / (T.2.2 : ZMod p) ^ 3) := by
          rw [shortWeierstrass_negY, hY0, zero_div, neg_zero]
        exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy
  · simp only [hZY, ↓reduceIte]
    push Not at hZY
    have hZ0 : (T.2.2 : ZMod p) ≠ 0 := mt (nat_mod_eq_zero_iff_zmod T.2.2).mpr hZY.1
    have hY0 : (T.2.1 : ZMod p) ≠ 0 := mt (nat_mod_eq_zero_iff_zmod T.2.1).mpr hZY.2
    unfold JacRepresents at hT
    simp only [hZ0, ↓reduceIte] at hT
    obtain ⟨hns, rfl⟩ := hT
    set X : ZMod p := (T.1 : ZMod p)
    set Y : ZMod p := (T.2.1 : ZMod p)
    set Z : ZMod p := (T.2.2 : ZMod p)
    set x : ZMod p := X / Z ^ 2
    set y : ZMod p := Y / Z ^ 3
    have hyne : y ≠ (shortWeierstrassCurve (a : ZMod p) b).toAffine.negY x y := by
      rw [shortWeierstrass_negY]
      intro heq
      have h2y : (2 : ZMod p) * y = 0 := by linear_combination heq
      have hy0 : y = 0 := (mul_eq_zero.mp h2y).resolve_left hp2
      exact hY0 ((div_eq_zero_iff.mp hy0).resolve_right (pow_ne_zero 3 hZ0))
    have hxy : ¬ (x = x ∧ y = (shortWeierstrassCurve (a : ZMod p) b).toAffine.negY x y) :=
      fun h => hyne h.2
    have hZ3_cast : ((2 * (T.2.1 % p) * (T.2.2 % p) % p : ℕ) : ZMod p) = 2 * Y * Z := by
      simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, Y, Z]
    have hZ3_ne : ((2 * (T.2.1 % p) * (T.2.2 % p) % p : ℕ) : ZMod p) ≠ 0 := by
      rw [hZ3_cast]
      exact mul_ne_zero (mul_ne_zero hp2 hY0) hZ0
    unfold JacRepresents
    dsimp only
    simp only [hZ3_ne, ↓reduceIte]
    have h2Y : 2 * Y ≠ 0 := mul_ne_zero hp2 hY0
    have hslope : (shortWeierstrassCurve (a : ZMod p) b).toAffine.slope x x y y =
        (3 * X ^ 2 + (a : ZMod p) * Z ^ 4) / (2 * Y * Z) := by
      rw [shortWeierstrass_slope_self _ _ x y hyne]
      simp only [x, y]
      field_simp [hZ0, h2Y]
    have hX : (T.1 : ZMod p) = X := rfl
    have hY : (T.2.1 : ZMod p) = Y := rfl
    have hZ : (T.2.2 : ZMod p) = Z := rfl
    have hX3 : ((((subMod p
          (((3 * ((T.1 % p) * (T.1 % p) % p) +
              a * ((T.2.2 % p) * (T.2.2 % p) % p * ((T.2.2 % p) * (T.2.2 % p) % p) % p)) % p) *
            ((3 * ((T.1 % p) * (T.1 % p) % p) +
              a * ((T.2.2 % p) * (T.2.2 % p) % p * ((T.2.2 % p) * (T.2.2 % p) % p) % p)) % p) % p)
          (2 * (4 * (T.1 % p) * ((T.2.1 % p) * (T.2.1 % p) % p) % p) % p)) : ℕ) : ZMod p) /
        ((2 * (T.2.1 % p) * (T.2.2 % p) % p : ℕ) : ZMod p) ^ 2) =
        (shortWeierstrassCurve (a : ZMod p) b).toAffine.addX x x
          ((shortWeierstrassCurve (a : ZMod p) b).toAffine.slope x x y y) := by
      rw [hZ3_cast, shortWeierstrass_addX, hslope]
      simp only [subMod_cast hp, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
        hX, hY, hZ, x]
      field_simp [hZ0, h2Y]
      ring
    have hY3 : ((((subMod p
          (((3 * ((T.1 % p) * (T.1 % p) % p) +
              a * ((T.2.2 % p) * (T.2.2 % p) % p * ((T.2.2 % p) * (T.2.2 % p) % p) % p)) % p) *
            subMod p (4 * (T.1 % p) * ((T.2.1 % p) * (T.2.1 % p) % p) % p)
              (subMod p
                (((3 * ((T.1 % p) * (T.1 % p) % p) +
                  a * ((T.2.2 % p) * (T.2.2 % p) % p *
                    ((T.2.2 % p) * (T.2.2 % p) % p) % p)) % p) *
                  ((3 * ((T.1 % p) * (T.1 % p) % p) +
                  a * ((T.2.2 % p) * (T.2.2 % p) % p *
                    ((T.2.2 % p) * (T.2.2 % p) % p) % p)) % p) % p)
                (2 * (4 * (T.1 % p) * ((T.2.1 % p) * (T.2.1 % p) % p) % p) % p)) % p)
          (8 * (((T.2.1 % p) * (T.2.1 % p) % p) * ((T.2.1 % p) * (T.2.1 % p) % p) % p) % p)) : ℕ) :
          ZMod p) /
        ((2 * (T.2.1 % p) * (T.2.2 % p) % p : ℕ) : ZMod p) ^ 3) =
        (shortWeierstrassCurve (a : ZMod p) b).toAffine.addY x x y
          ((shortWeierstrassCurve (a : ZMod p) b).toAffine.slope x x y y) := by
      rw [hZ3_cast, shortWeierstrass_addY, hslope]
      simp only [subMod_cast hp, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
        hX, hY, hZ, x, y]
      field_simp [hZ0, hY0, hp2]
      ring
    have hadd := WeierstrassCurve.Affine.Point.add_some hxy (h₁ := hns) (h₂ := hns)
    refine ⟨by rw [hX3, hY3]; exact WeierstrassCurve.Affine.nonsingular_add hns hns hxy, ?_⟩
    rw [hadd]
    exact WeierstrassCurve.Affine.Point.some.injEq .. |>.mpr ⟨hX3.symm, hY3.symm⟩

/-- Soundness of Jacobian addition `jacAddMod` with respect to `JacRepresents`. -/
theorem jacAddMod_sound {p : ℕ} [Fact p.Prime] (hp2 : (2 : ZMod p) ≠ 0)
    (a : ℕ) (b : ZMod p) {P₁ P₂ : (shortWeierstrassCurve (a : ZMod p) b).toAffine.Point}
    {T₁ T₂ : ℕ × ℕ × ℕ} (hT₁ : JacRepresents (a : ZMod p) b P₁ T₁)
    (hT₂ : JacRepresents (a : ZMod p) b P₂ T₂) :
    JacRepresents (a : ZMod p) b (P₁ + P₂) (jacAddMod p a T₁ T₂) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold jacAddMod
  dsimp only
  by_cases hZ₁ : T₁.2.2 % p = 0
  · simp only [hZ₁, ↓reduceIte]
    have hZ₁0 : (T₁.2.2 : ZMod p) = 0 := (nat_mod_eq_zero_iff_zmod T₁.2.2).mp hZ₁
    unfold JacRepresents at hT₁
    simp only [hZ₁0, ↓reduceIte] at hT₁
    rw [hT₁, zero_add]
    unfold JacRepresents at hT₂ ⊢
    simpa only [ZMod.natCast_mod] using hT₂
  · simp only [hZ₁, ↓reduceIte]
    have hZ₁ne : (T₁.2.2 : ZMod p) ≠ 0 := mt (nat_mod_eq_zero_iff_zmod T₁.2.2).mpr hZ₁
    by_cases hZ₂ : T₂.2.2 % p = 0
    · simp only [hZ₂, ↓reduceIte]
      have hZ₂0 : (T₂.2.2 : ZMod p) = 0 := (nat_mod_eq_zero_iff_zmod T₂.2.2).mp hZ₂
      unfold JacRepresents at hT₂
      simp only [hZ₂0, ↓reduceIte] at hT₂
      rw [hT₂, add_zero]
      unfold JacRepresents at hT₁ ⊢
      simpa only [ZMod.natCast_mod] using hT₁
    · simp only [hZ₂, ↓reduceIte]
      have hZ₂ne : (T₂.2.2 : ZMod p) ≠ 0 := mt (nat_mod_eq_zero_iff_zmod T₂.2.2).mpr hZ₂
      unfold JacRepresents at hT₁ hT₂
      simp only [hZ₁ne, hZ₂ne, ↓reduceIte] at hT₁ hT₂
      obtain ⟨hns₁, rfl⟩ := hT₁
      obtain ⟨hns₂, rfl⟩ := hT₂
      set X₁ : ZMod p := (T₁.1 : ZMod p)
      set Y₁ : ZMod p := (T₁.2.1 : ZMod p)
      set Z₁ : ZMod p := (T₁.2.2 : ZMod p)
      set X₂ : ZMod p := (T₂.1 : ZMod p)
      set Y₂ : ZMod p := (T₂.2.1 : ZMod p)
      set Z₂ : ZMod p := (T₂.2.2 : ZMod p)
      set x₁ : ZMod p := X₁ / Z₁ ^ 2
      set y₁ : ZMod p := Y₁ / Z₁ ^ 3
      set x₂ : ZMod p := X₂ / Z₂ ^ 2
      set y₂ : ZMod p := Y₂ / Z₂ ^ 3
      have hU_iff : (T₁.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p) % p =
          T₂.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p) % p) ↔ x₁ = x₂ := by
        rw [nat_mod_eq_iff_zmod]
        simp only [ZMod.natCast_mod, Nat.cast_mul, x₁, x₂]
        rw [div_eq_div_iff (pow_ne_zero 2 hZ₁ne) (pow_ne_zero 2 hZ₂ne)]
        simp only [sq, X₁, Z₁, X₂, Z₂]
      have hS_iff : (T₁.2.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p * (T₂.2.2 % p) % p) % p =
          T₂.2.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p * (T₁.2.2 % p) % p) % p) ↔ y₁ = y₂ := by
        rw [nat_mod_eq_iff_zmod]
        simp only [ZMod.natCast_mod, Nat.cast_mul, y₁, y₂]
        rw [div_eq_div_iff (pow_ne_zero 3 hZ₁ne) (pow_ne_zero 3 hZ₂ne)]
        have h3₁ : Z₁ ^ 3 = Z₁ * Z₁ * Z₁ := by ring
        have h3₂ : Z₂ ^ 3 = Z₂ * Z₂ * Z₂ := by ring
        rw [h3₁, h3₂]
      by_cases hU : T₁.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p) % p =
          T₂.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p) % p
      · simp only [hU, ↓reduceIte]
        have hx : x₁ = x₂ := hU_iff.mp hU
        by_cases hS : T₁.2.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p * (T₂.2.2 % p) % p) % p =
            T₂.2.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p * (T₁.2.2 % p) % p) % p
        · simp only [hS, ↓reduceIte]
          have hy : y₁ = y₂ := hS_iff.mp hS
          have hPeq : (WeierstrassCurve.Affine.Point.some x₂ y₂ hns₂) =
              WeierstrassCurve.Affine.Point.some x₁ y₁ hns₁ :=
            (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hx.symm, hy.symm⟩
          rw [hPeq]
          have hT₁' : JacRepresents (a : ZMod p) b
              (WeierstrassCurve.Affine.Point.some x₁ y₁ hns₁)
              (T₁.1 % p, T₁.2.1 % p, T₁.2.2 % p) := by
            unfold JacRepresents
            dsimp only
            rw [ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_mod]
            split_ifs with hz
            · exact absurd hz hZ₁ne
            · exact ⟨hns₁, rfl⟩
          exact jacDoubleMod_sound hp2 a b hT₁'
        · simp only [hS, ↓reduceIte]
          have hyne : y₁ ≠ y₂ := mt hS_iff.mpr hS
          have hyneg : y₁ = (shortWeierstrassCurve (a : ZMod p) b).toAffine.negY x₂ y₂ :=
            (WeierstrassCurve.Affine.Y_eq_of_X_eq hns₁.1 hns₂.1 hx).resolve_left hyne
          unfold JacRepresents
          simp only [Nat.cast_zero, ↓reduceIte]
          exact WeierstrassCurve.Affine.Point.add_of_Y_eq hx hyneg
      · simp only [hU, ↓reduceIte]
        have hxne : x₁ ≠ x₂ := mt hU_iff.mpr hU
        have hxy : ¬ (x₁ = x₂ ∧ y₁ = (shortWeierstrassCurve (a : ZMod p) b).toAffine.negY x₂ y₂) :=
          fun h => hxne h.1
        have hH_ne : (X₂ * Z₁ ^ 2 - X₁ * Z₂ ^ 2) ≠ 0 := by
          intro h0
          apply hxne
          rw [show x₁ = X₁ / Z₁ ^ 2 from rfl, show x₂ = X₂ / Z₂ ^ 2 from rfl,
            div_eq_div_iff (pow_ne_zero 2 hZ₁ne) (pow_ne_zero 2 hZ₂ne)]
          linear_combination -h0
        have hH_ne' : (X₁ * Z₂ ^ 2 - X₂ * Z₁ ^ 2) ≠ 0 := fun h0 =>
          hH_ne (by linear_combination -h0)
        have hZ3_cast : ((subMod p
            (T₂.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p) % p)
            (T₁.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p) % p) *
            (T₁.2.2 % p) % p * (T₂.2.2 % p) % p : ℕ) : ZMod p) =
            (X₂ * Z₁ ^ 2 - X₁ * Z₂ ^ 2) * Z₁ * Z₂ := by
          simp only [ZMod.natCast_mod, Nat.cast_mul, subMod_cast hp, X₁, Z₁, X₂, Z₂]
          ring
        have hZ3_ne : ((subMod p
            (T₂.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p) % p)
            (T₁.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p) % p) *
            (T₁.2.2 % p) % p * (T₂.2.2 % p) % p : ℕ) : ZMod p) ≠ 0 := by
          rw [hZ3_cast]
          exact mul_ne_zero (mul_ne_zero hH_ne hZ₁ne) hZ₂ne
        unfold JacRepresents
        dsimp only
        simp only [hZ3_ne, ↓reduceIte]
        have hslope : (shortWeierstrassCurve (a : ZMod p) b).toAffine.slope x₁ x₂ y₁ y₂ =
            (Y₂ * Z₁ ^ 3 - Y₁ * Z₂ ^ 3) / ((X₂ * Z₁ ^ 2 - X₁ * Z₂ ^ 2) * Z₁ * Z₂) := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hxne]
          have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hxne
          have hnum : y₁ - y₂ = (Y₁ * Z₂ ^ 3 - Y₂ * Z₁ ^ 3) / (Z₁ ^ 3 * Z₂ ^ 3) := by
            simp only [y₁, y₂]; field_simp [hZ₁ne, hZ₂ne]
          have hden : x₁ - x₂ = (X₁ * Z₂ ^ 2 - X₂ * Z₁ ^ 2) / (Z₁ ^ 2 * Z₂ ^ 2) := by
            simp only [x₁, x₂]; field_simp [hZ₁ne, hZ₂ne]
          rw [hnum, hden, div_div_div_eq, div_eq_div_iff
            (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hZ₁ne) (pow_ne_zero 3 hZ₂ne)) hH_ne')
            (mul_ne_zero (mul_ne_zero hH_ne hZ₁ne) hZ₂ne)]
          ring
        have hX₁ : (T₁.1 : ZMod p) = X₁ := rfl
        have hY₁ : (T₁.2.1 : ZMod p) = Y₁ := rfl
        have hZ₁' : (T₁.2.2 : ZMod p) = Z₁ := rfl
        have hX₂ : (T₂.1 : ZMod p) = X₂ := rfl
        have hY₂ : (T₂.2.1 : ZMod p) = Y₂ := rfl
        have hZ₂' : (T₂.2.2 : ZMod p) = Z₂ := rfl
        have hX3 : ((((subMod p
              (subMod p
                (subMod p
                  (T₂.2.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p * (T₁.2.2 % p) % p) % p)
                  (T₁.2.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p * (T₂.2.2 % p) % p) % p) *
                subMod p
                  (T₂.2.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p * (T₁.2.2 % p) % p) % p)
                  (T₁.2.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p * (T₂.2.2 % p) % p) % p) % p)
                ((subMod p
                  (T₂.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p) % p)
                  (T₁.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p) % p) *
                  subMod p
                    (T₂.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p) % p)
                    (T₁.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p) % p) % p) *
                  subMod p
                    (T₂.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p) % p)
                    (T₁.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p) % p) % p))
              (2 * (T₁.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p) % p *
                (subMod p
                  (T₂.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p) % p)
                  (T₁.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p) % p) *
                  subMod p
                    (T₂.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p) % p)
                    (T₁.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p) % p) % p) % p) % p)) : ℕ) :
              ZMod p) /
            ((subMod p
              (T₂.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p) % p)
              (T₁.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p) % p) *
              (T₁.2.2 % p) % p * (T₂.2.2 % p) % p : ℕ) : ZMod p) ^ 2) =
            (shortWeierstrassCurve (a : ZMod p) b).toAffine.addX x₁ x₂
              ((shortWeierstrassCurve (a : ZMod p) b).toAffine.slope x₁ x₂ y₁ y₂) := by
          rw [hZ3_cast, shortWeierstrass_addX, hslope]
          simp only [subMod_cast hp, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat,
            hX₁, hY₁, hZ₁', hX₂, hY₂, hZ₂', x₁, x₂]
          have hHZ : (X₂ * Z₁ ^ 2 - X₁ * Z₂ ^ 2) * Z₁ * Z₂ ≠ 0 :=
            mul_ne_zero (mul_ne_zero hH_ne hZ₁ne) hZ₂ne
          set D := (X₂ * Z₁ ^ 2 - X₁ * Z₂ ^ 2) * Z₁ * Z₂
          field_simp [hZ₁ne, hZ₂ne, hHZ]
          dsimp only [D]
          ring
        have hY3 : ((((subMod p
              (subMod p
                (T₂.2.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p * (T₁.2.2 % p) % p) % p)
                (T₁.2.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p * (T₂.2.2 % p) % p) % p) *
              subMod p
                (T₁.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p) % p *
                  (subMod p
                    (T₂.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p) % p)
                    (T₁.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p) % p) *
                    subMod p
                      (T₂.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p) % p)
                      (T₁.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p) % p) % p) % p)
                (subMod p
                  (subMod p
                    (subMod p
                      (T₂.2.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p * (T₁.2.2 % p) % p) % p)
                      (T₁.2.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p * (T₂.2.2 % p) % p) % p) *
                    subMod p
                      (T₂.2.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p * (T₁.2.2 % p) % p) % p)
                      (T₁.2.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p * (T₂.2.2 % p) % p) % p) % p)
                    ((subMod p
                      (T₂.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p) % p)
                      (T₁.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p) % p) *
                      subMod p
                        (T₂.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p) % p)
                        (T₁.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p) % p) % p) *
                      subMod p
                        (T₂.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p) % p)
                        (T₁.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p) % p) % p))
                  (2 * (T₁.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p) % p *
                    (subMod p
                      (T₂.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p) % p)
                      (T₁.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p) % p) *
                      subMod p
                        (T₂.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p) % p)
                        (T₁.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p) % p) % p) % p) % p)) % p)
              (T₁.2.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p * (T₂.2.2 % p) % p) % p *
                ((subMod p
                  (T₂.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p) % p)
                  (T₁.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p) % p) *
                  subMod p
                    (T₂.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p) % p)
                    (T₁.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p) % p) % p) *
                  subMod p
                    (T₂.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p) % p)
                    (T₁.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p) % p) % p) % p)) : ℕ) : ZMod p) /
            ((subMod p
              (T₂.1 % p * (T₁.2.2 % p * (T₁.2.2 % p) % p) % p)
              (T₁.1 % p * (T₂.2.2 % p * (T₂.2.2 % p) % p) % p) *
              (T₁.2.2 % p) % p * (T₂.2.2 % p) % p : ℕ) : ZMod p) ^ 3) =
            (shortWeierstrassCurve (a : ZMod p) b).toAffine.addY x₁ x₂ y₁
              ((shortWeierstrassCurve (a : ZMod p) b).toAffine.slope x₁ x₂ y₁ y₂) := by
          rw [hZ3_cast, shortWeierstrass_addY, hslope]
          simp only [subMod_cast hp, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat,
            hX₁, hY₁, hZ₁', hX₂, hY₂, hZ₂', x₁, x₂, y₁]
          have hHZ : (X₂ * Z₁ ^ 2 - X₁ * Z₂ ^ 2) * Z₁ * Z₂ ≠ 0 :=
            mul_ne_zero (mul_ne_zero hH_ne hZ₁ne) hZ₂ne
          set D := (X₂ * Z₁ ^ 2 - X₁ * Z₂ ^ 2) * Z₁ * Z₂
          field_simp [hZ₁ne, hZ₂ne, hHZ]
          dsimp only [D]
          ring
        have hadd := WeierstrassCurve.Affine.Point.add_some hxy (h₁ := hns₁) (h₂ := hns₂)
        refine ⟨by rw [hX3, hY3]; exact WeierstrassCurve.Affine.nonsingular_add hns₁ hns₂ hxy, ?_⟩
        rw [hadd]
        exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hX3.symm, hY3.symm⟩

/-- One MSB-first Jacobian double-and-add step advancing `mask := mask / 2` and processing bit
`(k / mask) % 2`. -/
@[expose] def jacStepMod (p a Gx Gy k : ℕ) (st : ℕ × (ℕ × ℕ × ℕ)) : ℕ × (ℕ × ℕ × ℕ) :=
  let mask := st.1
  if mask = 0 then
    st
  else
    let dbl := jacDoubleMod p a st.2
    let nxt :=
      if (k / mask) % 2 == 1 then
        jacAddMod p a dbl (Gx % p, Gy % p, 1 % p)
      else
        dbl
    (mask / 2, nxt)

private lemma div_pow_two_step_jac (k j : ℕ) :
    2 * (k / 2 ^ (j + 1)) + ((k / 2 ^ j) % 2 == 1).toNat = k / 2 ^ j := by
  have hdiv : k / 2 ^ (j + 1) = (k / 2 ^ j) / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [hdiv]
  cases hmod : (k / 2 ^ j) % 2 with
  | zero => simp; omega
  | succ m =>
    have hm : m = 0 := by omega
    subst hm
    simp; omega

private lemma jacStepMod_iterate {p : ℕ} [Fact p.Prime] (hp2 : (2 : ZMod p) ≠ 0)
    (a Gx Gy k : ℕ) (b : ZMod p)
    (hG : (shortWeierstrassCurve (a : ZMod p) b).toAffine.Nonsingular (Gx : ZMod p) (Gy : ZMod p)) :
    ∀ t (st : ℕ × (ℕ × ℕ × ℕ)),
      (0 < t → st.1 = 2 ^ (t - 1)) →
      JacRepresents (a : ZMod p) b
        ((k / 2 ^ t) • WeierstrassCurve.Affine.Point.some (Gx : ZMod p) (Gy : ZMod p) hG) st.2 →
      JacRepresents (a : ZMod p) b
        (k • WeierstrassCurve.Affine.Point.some (Gx : ZMod p) (Gy : ZMod p) hG)
        ((jacStepMod p a Gx Gy k)^[t] st).2 := by
  intro t
  induction t with
  | zero =>
    intro st _ hrep
    simpa using hrep
  | succ t ih =>
    intro st hmask hrep
    rw [Function.iterate_succ_apply]
    have hm : st.1 = 2 ^ t := hmask (Nat.succ_pos t)
    have hne : (2 : ℕ) ^ t ≠ 0 := pow_ne_zero t (by decide)
    have hstep : jacStepMod p a Gx Gy k st =
        (2 ^ t / 2,
          if (k / 2 ^ t) % 2 == 1 then
            jacAddMod p a (jacDoubleMod p a st.2) (Gx % p, Gy % p, 1 % p)
          else
            jacDoubleMod p a st.2) := by
      unfold jacStepMod
      simp only [hm, hne, ↓reduceIte]
    rw [hstep]
    apply ih
    · intro ht
      cases t with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    · have hdbl := jacDoubleMod_sound hp2 a b hrep
      have hGrep : JacRepresents (a : ZMod p) b
          (WeierstrassCurve.Affine.Point.some (Gx : ZMod p) (Gy : ZMod p) hG)
          (Gx % p, Gy % p, 1 % p) := by
        unfold JacRepresents
        dsimp only
        rw [ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_one]
        split_ifs with hz
        · exact absurd hz one_ne_zero
        · exact ⟨by simpa only [one_pow, div_one] using hG, by simp only [one_pow, div_one]⟩
      have hnum := div_pow_two_step_jac k t
      cases hbit : ((k / 2 ^ t) % 2 == 1) with
      | true =>
        simp only [↓reduceIte]
        rw [hbit, Bool.toNat_true] at hnum
        have hpt : (k / 2 ^ (t + 1)) •
              WeierstrassCurve.Affine.Point.some (Gx : ZMod p) (Gy : ZMod p) hG +
            (k / 2 ^ (t + 1)) •
              WeierstrassCurve.Affine.Point.some (Gx : ZMod p) (Gy : ZMod p) hG +
            WeierstrassCurve.Affine.Point.some (Gx : ZMod p) (Gy : ZMod p) hG =
            (k / 2 ^ t) • WeierstrassCurve.Affine.Point.some (Gx : ZMod p) (Gy : ZMod p) hG := by
          rw [← add_nsmul, ← two_mul, ← succ_nsmul, hnum]
        rw [← hpt]
        exact jacAddMod_sound hp2 a b hdbl hGrep
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hbit, Bool.toNat_false, Nat.add_zero] at hnum
        have hpt : (k / 2 ^ (t + 1)) •
              WeierstrassCurve.Affine.Point.some (Gx : ZMod p) (Gy : ZMod p) hG +
            (k / 2 ^ (t + 1)) •
              WeierstrassCurve.Affine.Point.some (Gx : ZMod p) (Gy : ZMod p) hG =
            (k / 2 ^ t) • WeierstrassCurve.Affine.Point.some (Gx : ZMod p) (Gy : ZMod p) hG := by
          rw [← add_nsmul, ← two_mul, hnum]
        rw [← hpt]
        exact hdbl

/-- Low-depth (`depth = d`) kernel-reducible certificate for `k • G = 0` on
`shortWeierstrassCurve (a : ZMod p) b` via `repeatPow2 d (jacStepMod ...)`. -/
theorem jacPow2_certifies_nsmul_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : (2 : ZMod p) ≠ 0)
    (a Gx Gy d initMask k : ℕ) (hmask : initMask = 2 ^ (2 ^ d - 1)) (hk : k < 2 ^ (2 ^ d))
    (b : ZMod p)
    (hG : (shortWeierstrassCurve (a : ZMod p) b).toAffine.Nonsingular (Gx : ZMod p) (Gy : ZMod p))
    (hcert : (repeatPow2 d (jacStepMod p a Gx Gy k) (initMask, (0, 1, 0))).2.2.2 % p = 0) :
    k • WeierstrassCurve.Affine.Point.some (Gx : ZMod p) (Gy : ZMod p) hG = 0 := by
  have hrep0 : JacRepresents (a : ZMod p) b
      ((k / 2 ^ (2 ^ d)) • WeierstrassCurve.Affine.Point.some (Gx : ZMod p) (Gy : ZMod p) hG)
      (0, 1, 0) := by
    rw [Nat.div_eq_of_lt hk]
    unfold JacRepresents
    simp
  have hrep := jacStepMod_iterate hp2 a Gx Gy k b hG (2 ^ d) (initMask, (0, 1, 0))
    (fun _ => hmask) hrep0
  rw [← repeatPow2_eq_iterate] at hrep
  have hz : ((repeatPow2 d (jacStepMod p a Gx Gy k) (initMask, (0, 1, 0))).2.2.2 : ZMod p) = 0 :=
    (nat_mod_eq_zero_iff_zmod _).mp hcert
  unfold JacRepresents at hrep
  simpa only [hz, ↓reduceIte] using hrep

/-- Low-overhead direct-`Nat` modular subtraction matching `subMod`. -/
@[expose] def subModFast (p a b : ℕ) : ℕ :=
  Nat.mod (Nat.sub (Nat.add (Nat.mod a p) p) (Nat.mod b p)) p

/-- `subModFast` equals `subMod`. -/
theorem subModFast_eq (p a b : ℕ) : subModFast p a b = subMod p a b := rfl

/-- Low-overhead direct-`Nat` Jacobian doubling matching `jacDoubleMod`. -/
@[expose] def jacDoubleFast (p a : ℕ) (T : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  match T with
  | (X, Y, Z) =>
    match Nat.beq (Nat.mod Z p) 0 with
    | true => (0, 1, 0)
    | false =>
      match Nat.beq (Nat.mod Y p) 0 with
      | true => (0, 1, 0)
      | false =>
        let X := Nat.mod X p
        let Y := Nat.mod Y p
        let Z := Nat.mod Z p
        let Y2 := Nat.mod (Nat.mul Y Y) p
        let S := Nat.mod (Nat.mul (Nat.mul 4 X) Y2) p
        let Z2 := Nat.mod (Nat.mul Z Z) p
        let Z4 := Nat.mod (Nat.mul Z2 Z2) p
        let M := Nat.mod (Nat.add (Nat.mul 3 (Nat.mod (Nat.mul X X) p)) (Nat.mul a Z4)) p
        let X3 := subModFast p (Nat.mod (Nat.mul M M) p) (Nat.mod (Nat.mul 2 S) p)
        let Y4 := Nat.mod (Nat.mul Y2 Y2) p
        let Y3 := subModFast p (Nat.mod (Nat.mul M (subModFast p S X3)) p)
          (Nat.mod (Nat.mul 8 Y4) p)
        let Z3 := Nat.mod (Nat.mul (Nat.mul 2 Y) Z) p
        (X3, Y3, Z3)

/-- Low-overhead direct-`Nat` Jacobian addition matching `jacAddMod`. -/
@[expose] def jacAddFast (p a : ℕ) (T₁ T₂ : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  match T₁, T₂ with
  | (X₁, Y₁, Z₁), (X₂, Y₂, Z₂) =>
    let X₁ := Nat.mod X₁ p; let Y₁ := Nat.mod Y₁ p; let Z₁ := Nat.mod Z₁ p
    let X₂ := Nat.mod X₂ p; let Y₂ := Nat.mod Y₂ p; let Z₂ := Nat.mod Z₂ p
    match Nat.beq Z₁ 0 with
    | true => (X₂, Y₂, Z₂)
    | false =>
      match Nat.beq Z₂ 0 with
      | true => (X₁, Y₁, Z₁)
      | false =>
        let Z1sq := Nat.mod (Nat.mul Z₁ Z₁) p
        let Z2sq := Nat.mod (Nat.mul Z₂ Z₂) p
        let U₁ := Nat.mod (Nat.mul X₁ Z2sq) p
        let U₂ := Nat.mod (Nat.mul X₂ Z1sq) p
        let S₁ := Nat.mod (Nat.mul Y₁ (Nat.mod (Nat.mul Z2sq Z₂) p)) p
        let S₂ := Nat.mod (Nat.mul Y₂ (Nat.mod (Nat.mul Z1sq Z₁) p)) p
        match Nat.beq U₁ U₂ with
        | true =>
          match Nat.beq S₁ S₂ with
          | true => jacDoubleFast p a (X₁, Y₁, Z₁)
          | false => (0, 1, 0)
        | false =>
          let H := subModFast p U₂ U₁
          let R := subModFast p S₂ S₁
          let H2 := Nat.mod (Nat.mul H H) p
          let H3 := Nat.mod (Nat.mul H2 H) p
          let U1H2 := Nat.mod (Nat.mul U₁ H2) p
          let X3 := subModFast p (subModFast p (Nat.mod (Nat.mul R R) p) H3)
            (Nat.mod (Nat.mul 2 U1H2) p)
          let Y3 := subModFast p (Nat.mod (Nat.mul R (subModFast p U1H2 X3)) p)
            (Nat.mod (Nat.mul S₁ H3) p)
          let Z3 := Nat.mod (Nat.mul (Nat.mod (Nat.mul H Z₁) p) Z₂) p
          (X3, Y3, Z3)

/-- Low-overhead direct-`Nat` Jacobian double-and-add step equal to `jacStepMod`. -/
@[expose] def jacStepFast (p a Gx Gy k : ℕ) (st : ℕ × (ℕ × ℕ × ℕ)) : ℕ × (ℕ × ℕ × ℕ) :=
  match st with
  | (mask, T) =>
    match Nat.beq mask 0 with
    | true => st
    | false =>
      let dbl := jacDoubleFast p a T
      let nxt :=
        match Nat.beq (Nat.mod (Nat.div k mask) 2) 1 with
        | true => jacAddFast p a dbl (Nat.mod Gx p, Nat.mod Gy p, Nat.mod 1 p)
        | false => dbl
      (Nat.div mask 2, nxt)

private lemma nat_beq_true_of_eq' {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  subst h
  exact Nat.beq_refl a

private lemma nat_beq_false_of_ne' {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

/-- `jacDoubleFast` equals `jacDoubleMod`. -/
theorem jacDoubleFast_eq (p a : ℕ) (T : ℕ × ℕ × ℕ) :
    jacDoubleFast p a T = jacDoubleMod p a T := by
  rcases T with ⟨X, Y, Z⟩
  unfold jacDoubleFast jacDoubleMod
  by_cases hZ : Z % p = 0
  · have hZb : Nat.beq (Nat.mod Z p) 0 = true := nat_beq_true_of_eq' hZ
    simp only [hZb, hZ, true_or, ↓reduceIte]
  · have hZb : Nat.beq (Nat.mod Z p) 0 = false := nat_beq_false_of_ne' hZ
    by_cases hY : Y % p = 0
    · have hYb : Nat.beq (Nat.mod Y p) 0 = true := nat_beq_true_of_eq' hY
      simp only [hZb, hYb, hY, or_true, ↓reduceIte]
    · have hYb : Nat.beq (Nat.mod Y p) 0 = false := nat_beq_false_of_ne' hY
      have hnot : ¬ (Z % p = 0 ∨ Y % p = 0) := not_or.mpr ⟨hZ, hY⟩
      simp only [hZb, hYb, hnot, ↓reduceIte]
      rfl

/-- `jacDoubleMod` returns `(0, 1, 0)` when `Z ≡ 0 (mod p)`. -/
theorem jacDoubleMod_of_z_eq_zero {p a X Y Z : ℕ} (hZ : Z % p = 0) :
    jacDoubleMod p a (X, Y, Z) = (0, 1, 0) := by
  unfold jacDoubleMod
  simp only [hZ, true_or, ↓reduceIte]

/-- `jacDoubleMod` returns `(0, 1, 0)` when `Y ≡ 0 (mod p)`. -/
theorem jacDoubleMod_of_y_eq_zero {p a X Y Z : ℕ} (hY : Y % p = 0) :
    jacDoubleMod p a (X, Y, Z) = (0, 1, 0) := by
  unfold jacDoubleMod
  simp only [hY, or_true, ↓reduceIte]

/-- Explicit non-branching formula for `jacDoubleMod` when `Z ≢ 0` and `Y ≢ 0 (mod p)`. -/
theorem jacDoubleMod_of_ne {p a X Y Z : ℕ} (hZ : Z % p ≠ 0) (hY : Y % p ≠ 0) :
    jacDoubleMod p a (X, Y, Z) =
      let X' := X % p; let Y' := Y % p; let Z' := Z % p
      let Y2 := Y' * Y' % p
      let S := 4 * X' * Y2 % p
      let X2 := X' * X' % p
      let Z2 := Z' * Z' % p
      let Z4 := Z2 * Z2 % p
      let M := (3 * X2 + a * Z4) % p
      let X3 := subMod p (M * M % p) (2 * S % p)
      let Y4 := Y2 * Y2 % p
      let Y3 := subMod p (M * subMod p S X3 % p) (8 * Y4 % p)
      let Z3 := 2 * Y' * Z' % p
      (X3, Y3, Z3) := by
  have hnot : ¬ (Z % p = 0 ∨ Y % p = 0) := not_or.mpr ⟨hZ, hY⟩
  unfold jacDoubleMod
  simp only [hnot, ↓reduceIte]

/-- `jacAddMod` reduces to `jacDoubleMod` when both points have the same affine `(x, y)`. -/
theorem jacAddMod_of_eq_eq {p a X₁ Y₁ Z₁ X₂ Y₂ Z₂ : ℕ}
    (hZ₁ : Z₁ % p ≠ 0) (hZ₂ : Z₂ % p ≠ 0)
    (hU : X₁ % p * (Z₂ % p * (Z₂ % p) % p) % p =
      X₂ % p * (Z₁ % p * (Z₁ % p) % p) % p)
    (hS : Y₁ % p * (Z₂ % p * (Z₂ % p) % p * (Z₂ % p) % p) % p =
      Y₂ % p * (Z₁ % p * (Z₁ % p) % p * (Z₁ % p) % p) % p) :
    jacAddMod p a (X₁, Y₁, Z₁) (X₂, Y₂, Z₂) =
      jacDoubleMod p a (X₁ % p, Y₁ % p, Z₁ % p) := by
  unfold jacAddMod
  simp only [hZ₁, hZ₂, hU, hS, ↓reduceIte]

/-- `jacAddMod` returns `(0, 1, 0)` when two points have equal `x` and distinct `y`. -/
theorem jacAddMod_of_eq_ne {p a X₁ Y₁ Z₁ X₂ Y₂ Z₂ : ℕ}
    (hZ₁ : Z₁ % p ≠ 0) (hZ₂ : Z₂ % p ≠ 0)
    (hU : X₁ % p * (Z₂ % p * (Z₂ % p) % p) % p =
      X₂ % p * (Z₁ % p * (Z₁ % p) % p) % p)
    (hS : Y₁ % p * (Z₂ % p * (Z₂ % p) % p * (Z₂ % p) % p) % p ≠
      Y₂ % p * (Z₁ % p * (Z₁ % p) % p * (Z₁ % p) % p) % p) :
    jacAddMod p a (X₁, Y₁, Z₁) (X₂, Y₂, Z₂) = (0, 1, 0) := by
  unfold jacAddMod
  simp only [hZ₁, hZ₂, hU, hS, ↓reduceIte]

/-- Explicit non-branching formula for `jacAddMod` when `U₁ ≠ U₂`. -/
theorem jacAddMod_of_ne {p a X₁ Y₁ Z₁ X₂ Y₂ Z₂ : ℕ}
    (hZ₁ : Z₁ % p ≠ 0) (hZ₂ : Z₂ % p ≠ 0)
    (hU : X₁ % p * (Z₂ % p * (Z₂ % p) % p) % p ≠
      X₂ % p * (Z₁ % p * (Z₁ % p) % p) % p) :
    jacAddMod p a (X₁, Y₁, Z₁) (X₂, Y₂, Z₂) =
      let X₁' := X₁ % p; let Y₁' := Y₁ % p; let Z₁' := Z₁ % p
      let X₂' := X₂ % p; let Y₂' := Y₂ % p; let Z₂' := Z₂ % p
      let Z1sq := Z₁' * Z₁' % p
      let Z2sq := Z₂' * Z₂' % p
      let U₁ := X₁' * Z2sq % p
      let U₂ := X₂' * Z1sq % p
      let S₁ := Y₁' * (Z2sq * Z₂' % p) % p
      let S₂ := Y₂' * (Z1sq * Z₁' % p) % p
      let H := subMod p U₂ U₁
      let R := subMod p S₂ S₁
      let H2 := H * H % p
      let H3 := H2 * H % p
      let U1H2 := U₁ * H2 % p
      let X3 := subMod p (subMod p (R * R % p) H3) (2 * U1H2 % p)
      let Y3 := subMod p (R * subMod p U1H2 X3 % p) (S₁ * H3 % p)
      let Z3 := H * Z₁' % p * Z₂' % p
      (X3, Y3, Z3) := by
  unfold jacAddMod
  simp only [hZ₁, hZ₂, hU, ↓reduceIte]

private lemma jacAddFast_eq (p a : ℕ) (T₁ T₂ : ℕ × ℕ × ℕ) :
    jacAddFast p a T₁ T₂ = jacAddMod p a T₁ T₂ := by
  rcases T₁ with ⟨X₁, Y₁, Z₁⟩
  rcases T₂ with ⟨X₂, Y₂, Z₂⟩
  unfold jacAddFast jacAddMod
  by_cases hZ₁ : Z₁ % p = 0
  · have hZ₁b : Nat.beq (Nat.mod Z₁ p) 0 = true := nat_beq_true_of_eq' hZ₁
    simp only [hZ₁b, hZ₁, ↓reduceIte]
    rfl
  · have hZ₁b : Nat.beq (Nat.mod Z₁ p) 0 = false := nat_beq_false_of_ne' hZ₁
    by_cases hZ₂ : Z₂ % p = 0
    · have hZ₂b : Nat.beq (Nat.mod Z₂ p) 0 = true := nat_beq_true_of_eq' hZ₂
      simp only [hZ₁b, hZ₂b, hZ₁, hZ₂, ↓reduceIte]
      rfl
    · have hZ₂b : Nat.beq (Nat.mod Z₂ p) 0 = false := nat_beq_false_of_ne' hZ₂
      simp only [hZ₁b, hZ₂b, hZ₁, hZ₂, ↓reduceIte]
      by_cases hU : X₁ % p * (Z₂ % p * (Z₂ % p) % p) % p = X₂ % p * (Z₁ % p * (Z₁ % p) % p) % p
      · have hUb : Nat.beq (Nat.mod (Nat.mul (Nat.mod X₁ p)
            (Nat.mod (Nat.mul (Nat.mod Z₂ p) (Nat.mod Z₂ p)) p)) p)
            (Nat.mod (Nat.mul (Nat.mod X₂ p)
              (Nat.mod (Nat.mul (Nat.mod Z₁ p) (Nat.mod Z₁ p)) p)) p) = true :=
          nat_beq_true_of_eq' hU
        by_cases hS : Y₁ % p * (Z₂ % p * (Z₂ % p) % p * (Z₂ % p) % p) % p =
            Y₂ % p * (Z₁ % p * (Z₁ % p) % p * (Z₁ % p) % p) % p
        · have hSb : Nat.beq (Nat.mod (Nat.mul (Nat.mod Y₁ p)
              (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod Z₂ p) (Nat.mod Z₂ p)) p)
                (Nat.mod Z₂ p)) p)) p)
              (Nat.mod (Nat.mul (Nat.mod Y₂ p)
                (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod Z₁ p) (Nat.mod Z₁ p)) p)
                  (Nat.mod Z₁ p)) p)) p) = true :=
            nat_beq_true_of_eq' hS
          simp only [hUb, hSb, hU, hS, ↓reduceIte]
          exact jacDoubleFast_eq p a (X₁ % p, Y₁ % p, Z₁ % p)
        · have hSb : Nat.beq (Nat.mod (Nat.mul (Nat.mod Y₁ p)
              (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod Z₂ p) (Nat.mod Z₂ p)) p)
                (Nat.mod Z₂ p)) p)) p)
              (Nat.mod (Nat.mul (Nat.mod Y₂ p)
                (Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mod Z₁ p) (Nat.mod Z₁ p)) p)
                  (Nat.mod Z₁ p)) p)) p) = false :=
            nat_beq_false_of_ne' hS
          simp only [hUb, hSb, hU, hS, ↓reduceIte]
      · have hUb : Nat.beq (Nat.mod (Nat.mul (Nat.mod X₁ p)
            (Nat.mod (Nat.mul (Nat.mod Z₂ p) (Nat.mod Z₂ p)) p)) p)
            (Nat.mod (Nat.mul (Nat.mod X₂ p)
              (Nat.mod (Nat.mul (Nat.mod Z₁ p) (Nat.mod Z₁ p)) p)) p) = false :=
          nat_beq_false_of_ne' hU
        simp only [hUb, hU, ↓reduceIte]
        rfl

private lemma jacStepFast_eq (p a Gx Gy k : ℕ) (st : ℕ × (ℕ × ℕ × ℕ)) :
    jacStepFast p a Gx Gy k st = jacStepMod p a Gx Gy k st := by
  rcases st with ⟨mask, T⟩
  unfold jacStepFast jacStepMod
  by_cases hm : mask = 0
  · subst hm; rfl
  · have hbeq : Nat.beq mask 0 = false := nat_beq_false_of_ne' hm
    simp only [hbeq, hm, ↓reduceIte, jacDoubleFast_eq]
    cases hb : Nat.beq (Nat.mod (Nat.div k mask) 2) 1
    · have hfalse : ((k / mask) % 2 == 1) = false := hb
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      rfl
    · have htrue : ((k / mask) % 2 == 1) = true := hb
      simp only [htrue, ↓reduceIte]
      exact congrArg (fun x => (mask / 2, x))
        (jacAddFast_eq p a (jacDoubleMod p a T) (Gx % p, Gy % p, 1 % p))

/-- Checkpointed low-depth kernel certificate for `k • G = 0` on
`shortWeierstrassCurve (a : ZMod p) b` via `StepChain (repeatPow2 d (jacStepFast ...))`. -/
theorem jacChain_certifies_nsmul_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : (2 : ZMod p) ≠ 0)
    (a Gx Gy d initMask k : ℕ) (mids : List (ℕ × (ℕ × ℕ × ℕ)))
    (hmask : initMask = 2 ^ ((mids.length + 1) * 2 ^ d - 1))
    (hk : k < 2 ^ ((mids.length + 1) * 2 ^ d)) (b : ZMod p)
    (hG : (shortWeierstrassCurve (a : ZMod p) b).toAffine.Nonsingular (Gx : ZMod p) (Gy : ZMod p))
    (hcert : StepChain (repeatPow2 d (jacStepFast p a Gx Gy k))
      (fun st => st.2.2.2 % p = 0) (initMask, (0, 1, 0)) mids) :
    k • WeierstrassCurve.Affine.Point.some (Gx : ZMod p) (Gy : ZMod p) hG = 0 := by
  let Nsteps := (mids.length + 1) * 2 ^ d
  have hrep0 : JacRepresents (a : ZMod p) b
      ((k / 2 ^ Nsteps) • WeierstrassCurve.Affine.Point.some (Gx : ZMod p) (Gy : ZMod p) hG)
      (0, 1, 0) := by
    rw [Nat.div_eq_of_lt hk]
    unfold JacRepresents
    simp
  have hrep := jacStepMod_iterate hp2 a Gx Gy k b hG Nsteps (initMask, (0, 1, 0))
    (fun _ => hmask) hrep0
  have hfeq : jacStepFast p a Gx Gy k = jacStepMod p a Gx Gy k :=
    funext (jacStepFast_eq p a Gx Gy k)
  have hfin : ((jacStepMod p a Gx Gy k)^[Nsteps] (initMask, (0, 1, 0))).2.2.2 % p = 0 := by
    rw [← hfeq]
    exact stepChain_sound (jacStepFast p a Gx Gy k) d (fun st => st.2.2.2 % p = 0)
      (initMask, (0, 1, 0)) mids hcert
  have hz : (((jacStepMod p a Gx Gy k)^[Nsteps] (initMask, (0, 1, 0))).2.2.2 : ZMod p) = 0 :=
    (nat_mod_eq_zero_iff_zmod _).mp hfin
  unfold JacRepresents at hrep
  simpa only [hz, ↓reduceIte] using hrep

/-- Helper: if `n` is prime, `G ≠ 0`, and `n • G = 0`, then `addOrderOf G = n`. -/
theorem addOrderOf_eq_prime_of_nsmul_eq_zero {M : Type*} [AddCommGroup M] {n : ℕ}
    (hn : n.Prime) {G : M} (hG0 : G ≠ 0) (hnG : n • G = 0) : addOrderOf G = n := by
  have hdvd : addOrderOf G ∣ n := addOrderOf_dvd_of_nsmul_eq_zero hnG
  rcases hn.eq_one_or_self_of_dvd _ hdvd with h1 | hself
  · exfalso
    have h0 := addOrderOf_nsmul_eq_zero G
    rw [h1, one_nsmul] at h0
    exact hG0 h0
  · exact hself

private lemma zmod_two_ne_zero_of_mod {p : ℕ} (h : 2 % p ≠ 0) : (2 : ZMod p) ≠ 0 := by
  intro h0
  exact h (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)))

private lemma zmod_nat_ne_zero_of_mod {p a : ℕ} (h : a % p ≠ 0) : (a : ZMod p) ≠ 0 := by
  intro h0
  exact h (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a p).mp h0))

private lemma mont_model_isElliptic_of_params {p A : ℕ} [Fact p.Prime]
    (h2 : (2 : ZMod p) ≠ 0) (hA : ((A : ZMod p) ^ 2) ≠ 4) :
    (TauCeti.Montgomery.model (A : ZMod p) 1).IsElliptic :=
  (TauCeti.Montgomery.isElliptic_model_iff_ne_zero (K := ZMod p)).mpr ⟨h2, one_ne_zero, hA⟩

/-! ### Curve 1: M-221 (Table 1, `paper.md:128-134`; Table 2, `paper.md:282-283`) -/

/-- Prime field modulus `p = 2²²¹ - 3` of M-221 (Table 1, `paper.md:129`). -/
@[expose] def m221P : ℕ :=
  3369993333393829974333376885877453834204643052817571560137951281149

/-- Montgomery coefficient `A = 0x01c93a = 117050` of M-221 (Table 1, `paper.md:130`). -/
@[expose] def m221A : ℕ := 0x01c93a

/-- Base point `x`-coordinate `Gx = 4` of M-221 (Table 1, `paper.md:132`). -/
@[expose] def m221Gx : ℕ := 4

/-- Base point `y`-coordinate of M-221 (Table 1, `paper.md:132`). -/
@[expose] def m221Gy : ℕ := 0x0f7acdd2a4939571d1cef14eca37c228e61dbff10707dc6c08c5056d

/-- Prime subgroup order `n` of M-221 (Table 1, `paper.md:133`). -/
@[expose] def m221N : ℕ :=
  421249166674228746791672110734682167926895081980396304944335052891

/-- Cofactor `h = 8` of M-221 (Table 1, `paper.md:134`). -/
@[expose] def m221H : ℕ := 8

/-- M-221 field modulus equals `2²²¹ - 3` and has exact 221-bit key size (Table 2). -/
theorem m221_bitLength : m221P = 2 ^ 221 - 3 ∧ 2 ^ 220 ≤ m221P ∧ m221P < 2 ^ 221 := by
  unfold m221P
  norm_num

/-- M-221 subgroup order satisfies `m221N < 2²²⁴`. -/
theorem m221N_lt : m221N < 2 ^ 224 := by
  unfold m221N
  norm_num

/-- M-221 instantiated as a canonical `MontgomeryCurve (ZMod m221P)`. -/
def m221Curve : MontgomeryCurve (ZMod m221P) where
  A := (m221A : ZMod m221P)
  B := 1
  nondegenerate := by
    have : (m221A ^ 2 - 4) % m221P ≠ 0 := by decide
    intro h
    apply this
    rw [one_mul] at h
    have hnat : ((m221A ^ 2 - 4 : ℕ) : ZMod m221P) = 0 := by
      have hge : 4 ≤ m221A ^ 2 := by decide
      rw [Nat.cast_sub hge]
      simpa using h
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hnat)

/-- Table 1's base point `G` lies on M-221 (`y² = x³ + A x² + x` in `ZMod m221P`). -/
theorem m221_G_on_curve :
    (m221Gy : ZMod m221P) ^ 2 =
      (m221Gx : ZMod m221P) ^ 3 + (m221A : ZMod m221P) * (m221Gx : ZMod m221P) ^ 2 +
        (m221Gx : ZMod m221P) := by
  have hmod : (m221Gy ^ 2) % m221P = (m221Gx ^ 3 + m221A * m221Gx ^ 2 + m221Gx) % m221P := by
    decide
  have hcast := congrArg (Nat.cast (R := ZMod m221P)) hmod
  simpa [ZMod.natCast_mod] using hcast

/-- Base point `G` on `TauCeti.Montgomery.model m221A 1` over `ZMod m221P`. -/
noncomputable def m221BasePoint (hp : m221P.Prime) :
    (TauCeti.Montgomery.model (m221A : ZMod m221P) 1).toAffine.Point :=
  have : Fact m221P.Prime := ⟨hp⟩
  have h2 : (2 : ZMod m221P) ≠ 0 := zmod_two_ne_zero_of_mod (by decide)
  have hA : (m221A : ZMod m221P) ^ 2 ≠ 4 := fun h => by
    have hsub : ((m221A ^ 2 - 4 : ℕ) : ZMod m221P) = 0 := by
      rw [Nat.cast_sub (by decide : 4 ≤ m221A ^ 2)]
      simpa [sub_eq_zero] using h
    exact absurd (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hsub)) (by decide)
  have : (TauCeti.Montgomery.model (m221A : ZMod m221P) 1).IsElliptic :=
    mont_model_isElliptic_of_params h2 hA
  have heq : (TauCeti.Montgomery.model (m221A : ZMod m221P) 1).toAffine.Equation
      (m221Gx : ZMod m221P) (m221Gy : ZMod m221P) := by
    have h1 := (TauCeti.Montgomery.equation_model_iff (A := (m221A : ZMod m221P))
      (B := (1 : ZMod m221P)) one_ne_zero (m221Gx : ZMod m221P) (m221Gy : ZMod m221P)).mpr
    simpa only [one_mul, one_pow] using h1 (by simpa only [one_mul] using m221_G_on_curve)
  .some (m221Gx : ZMod m221P) (m221Gy : ZMod m221P)
    (WeierstrassCurve.Affine.equation_iff_nonsingular.mp heq)

/-- Affine coordinate representation of `m221BasePoint`. -/
theorem m221BasePoint_eq_some (hp : m221P.Prime) :
    have : Fact m221P.Prime := ⟨hp⟩
    ∃ h, m221BasePoint hp = .some (m221Gx : ZMod m221P) (m221Gy : ZMod m221P) h := by
  have : Fact m221P.Prime := ⟨hp⟩
  exact ⟨_, rfl⟩

/-! ### Curve 2: M-511 (Table 1, `paper.md:135-141`; Table 2, `paper.md:282-283`) -/

/-- Prime field modulus `p = 2⁵¹¹ - 187` of M-511 (Table 1, `paper.md:136`; note the abstract
prints "M-551" as a typographical variant). -/
@[expose] def m511P : ℕ :=
  67039039649712985497870124991029230637396829102961966888617807218608820150367 * 10 ^ 77 +
    73488400937149083451713845015929093243025426876941405973284973216824503041861

/-- Montgomery coefficient `A = 0x81806 = 530438` of M-511 (Table 1, `paper.md:137`). -/
@[expose] def m511A : ℕ := 0x81806

/-- Base point `x`-coordinate `Gx = 5` of M-511 (Table 1, `paper.md:139`). -/
@[expose] def m511Gx : ℕ := 5

/-- Base point `y`-coordinate of M-511 (Table 1, `paper.md:139`). -/
@[expose] def m511Gy : ℕ :=
  0x2fbdc0ad8530803d28fdbad354bb488d32399ac1cf8f6e01ee3f96389b90c809 * 2 ^ 256 +
    0x422b9429e8a43dbf49308ac4455940abe9f1dbca542093a895e30a64af056fa5

/-- Prime subgroup order `n` of M-511 (Table 1, `paper.md:140`). -/
@[expose] def m511N : ℕ :=
  83798799562141231872337656238786538296746036378702458610772259023261025187960 * 10 ^ 76 +
    7410804876779383055508762141059258497448934987052508775626162460930737942299

/-- Cofactor `h = 8` of M-511 (Table 1, `paper.md:141`). -/
@[expose] def m511H : ℕ := 8

/-- M-511 field modulus equals `2⁵¹¹ - 187` and has exact 511-bit key size (Table 2). -/
theorem m511_bitLength : m511P = 2 ^ 511 - 187 ∧ 2 ^ 510 ≤ m511P ∧ m511P < 2 ^ 511 := by
  have h510 : (2 : ℕ) ^ 510 = 2 ^ 255 * 2 ^ 255 := by rw [← pow_add]
  have h511 : (2 : ℕ) ^ 511 = 2 ^ 255 * 2 ^ 256 := by rw [← pow_add]
  rw [h510, h511]
  unfold m511P
  norm_num

/-- M-511 subgroup order satisfies `m511N < 2⁵¹²`. -/
theorem m511N_lt : m511N < 2 ^ 512 := by
  have h512 : (2 : ℕ) ^ 512 = 2 ^ 256 * 2 ^ 256 := by rw [← pow_add]
  rw [h512]
  unfold m511N
  norm_num

/-- M-511 instantiated as a canonical `MontgomeryCurve (ZMod m511P)`. -/
def m511Curve : MontgomeryCurve (ZMod m511P) where
  A := (m511A : ZMod m511P)
  B := 1
  nondegenerate := by
    have : (m511A ^ 2 - 4) % m511P ≠ 0 := by decide
    intro h
    apply this
    rw [one_mul] at h
    have hnat : ((m511A ^ 2 - 4 : ℕ) : ZMod m511P) = 0 := by
      have hge : 4 ≤ m511A ^ 2 := by decide
      rw [Nat.cast_sub hge]
      simpa using h
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hnat)

/-- Table 1's base point `G` lies on M-511 (`y² = x³ + A x² + x` in `ZMod m511P`). -/
theorem m511_G_on_curve :
    (m511Gy : ZMod m511P) ^ 2 =
      (m511Gx : ZMod m511P) ^ 3 + (m511A : ZMod m511P) * (m511Gx : ZMod m511P) ^ 2 +
        (m511Gx : ZMod m511P) := by
  have hmod : (m511Gy ^ 2) % m511P = (m511Gx ^ 3 + m511A * m511Gx ^ 2 + m511Gx) % m511P := by
    decide
  have hcast := congrArg (Nat.cast (R := ZMod m511P)) hmod
  simpa [ZMod.natCast_mod] using hcast

/-- Base point `G` on `TauCeti.Montgomery.model m511A 1` over `ZMod m511P`. -/
noncomputable def m511BasePoint (hp : m511P.Prime) :
    (TauCeti.Montgomery.model (m511A : ZMod m511P) 1).toAffine.Point :=
  have : Fact m511P.Prime := ⟨hp⟩
  have h2 : (2 : ZMod m511P) ≠ 0 := zmod_two_ne_zero_of_mod (by decide)
  have hA : (m511A : ZMod m511P) ^ 2 ≠ 4 := fun h => by
    have hsub : ((m511A ^ 2 - 4 : ℕ) : ZMod m511P) = 0 := by
      rw [Nat.cast_sub (by decide : 4 ≤ m511A ^ 2)]
      simpa [sub_eq_zero] using h
    exact absurd (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hsub)) (by decide)
  have : (TauCeti.Montgomery.model (m511A : ZMod m511P) 1).IsElliptic :=
    mont_model_isElliptic_of_params h2 hA
  have heq : (TauCeti.Montgomery.model (m511A : ZMod m511P) 1).toAffine.Equation
      (m511Gx : ZMod m511P) (m511Gy : ZMod m511P) := by
    have h1 := (TauCeti.Montgomery.equation_model_iff (A := (m511A : ZMod m511P))
      (B := (1 : ZMod m511P)) one_ne_zero (m511Gx : ZMod m511P) (m511Gy : ZMod m511P)).mpr
    simpa only [one_mul, one_pow] using h1 (by simpa only [one_mul] using m511_G_on_curve)
  .some (m511Gx : ZMod m511P) (m511Gy : ZMod m511P)
    (WeierstrassCurve.Affine.equation_iff_nonsingular.mp heq)

/-- Affine coordinate representation of `m511BasePoint`. -/
theorem m511BasePoint_eq_some (hp : m511P.Prime) :
    have : Fact m511P.Prime := ⟨hp⟩
    ∃ h, m511BasePoint hp = .some (m511Gx : ZMod m511P) (m511Gy : ZMod m511P) h := by
  have : Fact m511P.Prime := ⟨hp⟩
  exact ⟨_, rfl⟩

/-! ### Curve 3: Brainpool P256t1 (Table 1, `paper.md:142-148`; Table 2, `paper.md:282-283`) -/

/-- Prime field modulus `p` of Brainpool P256t1 (Table 1, `paper.md:143`). -/
@[expose] def bp256t1P : ℕ :=
  76884956397045344220809746629001649093037950200943055203735601445031516197751

/-- Short Weierstrass coefficient `a` of Brainpool P256t1 (Table 1, `paper.md:144`). -/
@[expose] def bp256t1A : ℕ :=
  0xa9fb57dba1eea9bc3e660a909d838d726e3bf623d52620282013481d1f6e5374

/-- Short Weierstrass coefficient `b` of Brainpool P256t1 (Table 1, `paper.md:145`). -/
@[expose] def bp256t1B : ℕ :=
  0x662c61c430d84ea4fe66a7733d0b76b7bf93ebc4af2f49256ae58101fee92b04

/-- Base point `x`-coordinate of Brainpool P256t1 (Table 1, `paper.md:146`). -/
@[expose] def bp256t1Gx : ℕ :=
  0xa3e8eb3cc1cfe7b7732213b23a656149afa142c47aafbc2b79a191562e1305f4

/-- Base point `y`-coordinate of Brainpool P256t1 (Table 1, `paper.md:146`). -/
@[expose] def bp256t1Gy : ℕ :=
  0x2d996c823439c56d7f7b22e14644417e69bcb6de39d027001dabe8f35b25c9be

/-- Prime order `n` of Brainpool P256t1 (Table 1, `paper.md:147`; cofactor `h = 1`). -/
@[expose] def bp256t1N : ℕ :=
  76884956397045344220809746629001649092737531784414529538755519063063536359079

/-- Brainpool P256t1 has exact 256-bit key size (Table 2). -/
theorem bp256t1_bitLength : 2 ^ 255 ≤ bp256t1P ∧ bp256t1P < 2 ^ 256 := by
  unfold bp256t1P
  norm_num

/-- Brainpool P256t1 subgroup order satisfies `bp256t1N < 2²⁵⁶`. -/
theorem bp256t1N_lt : bp256t1N < 2 ^ 256 := by
  unfold bp256t1N
  norm_num

/-- Brainpool P256t1 instantiated as a short `WeierstrassCurve (ZMod bp256t1P)`. -/
@[expose] def bp256t1Curve : WeierstrassCurve (ZMod bp256t1P) :=
  shortWeierstrassCurve (bp256t1A : ZMod bp256t1P) (bp256t1B : ZMod bp256t1P)

/-- Brainpool P256t1 has nonzero discriminant (`4 a³ + 27 b² ≠ 0` in `ZMod bp256t1P`). -/
theorem bp256t1_isElliptic (hp : bp256t1P.Prime) : bp256t1Curve.IsElliptic := by
  have : Fact bp256t1P.Prime := ⟨hp⟩
  have h2 : (2 : ZMod bp256t1P) ≠ 0 := zmod_two_ne_zero_of_mod (by decide)
  rw [bp256t1Curve, isElliptic_shortWeierstrassCurve_iff h2]
  have hmod : (4 * bp256t1A ^ 3 + 27 * bp256t1B ^ 2) % bp256t1P ≠ 0 := by decide
  intro h
  apply hmod
  have hnat : ((4 * bp256t1A ^ 3 + 27 * bp256t1B ^ 2 : ℕ) : ZMod bp256t1P) = 0 := by
    simpa using h
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hnat)

/-- Table 1's base point `G` lies on Brainpool P256t1. -/
theorem bp256t1_G_on_curve :
    bp256t1Curve.toAffine.Equation (bp256t1Gx : ZMod bp256t1P) (bp256t1Gy : ZMod bp256t1P) := by
  rw [bp256t1Curve, shortWeierstrassCurve_equation_iff]
  have hmod : (bp256t1Gy ^ 2) % bp256t1P =
      (bp256t1Gx ^ 3 + bp256t1A * bp256t1Gx + bp256t1B) % bp256t1P := by decide
  have hcast := congrArg (Nat.cast (R := ZMod bp256t1P)) hmod
  simpa [ZMod.natCast_mod] using hcast

/-- Base point `G` of Brainpool P256t1 on `bp256t1Curve.toAffine.Point`. -/
def bp256t1BasePoint (hp : bp256t1P.Prime) : bp256t1Curve.toAffine.Point :=
  have : Fact bp256t1P.Prime := ⟨hp⟩
  have := bp256t1_isElliptic hp
  .some (bp256t1Gx : ZMod bp256t1P) (bp256t1Gy : ZMod bp256t1P)
    (WeierstrassCurve.Affine.equation_iff_nonsingular.mp bp256t1_G_on_curve)

/-- Affine coordinate representation of `bp256t1BasePoint`. -/
theorem bp256t1BasePoint_eq_some (hp : bp256t1P.Prime) :
    ∃ h, bp256t1BasePoint hp = .some (bp256t1Gx : ZMod bp256t1P) (bp256t1Gy : ZMod bp256t1P) h := by
  exact ⟨_, rfl⟩

/-! ### Curve 4: SECP256r1 / NIST P-256 (Table 1, `paper.md:149-155`; Table 2, `paper.md:282`) -/

/-- Prime field modulus `p = 2²⁵⁶ - 2²²⁴ + 2¹⁹² + 2⁹⁶ - 1` of SECP256r1
(Table 1, `paper.md:150`). -/
@[expose] def secp256r1P : ℕ :=
  115792089210356248762697446949407573530086143415290314195533631308867097853951

/-- Short Weierstrass coefficient `a = p - 3 ≡ -3 (mod p)` of SECP256r1
(Table 1, `paper.md:151`). -/
@[expose] def secp256r1A : ℕ := secp256r1P - 3

/-- Short Weierstrass coefficient `b` of SECP256r1 (Table 1, `paper.md:152`). -/
@[expose] def secp256r1B : ℕ :=
  0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b

/-- Base point `x`-coordinate of SECP256r1 (Table 1, `paper.md:153`). -/
@[expose] def secp256r1Gx : ℕ :=
  0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296

/-- Base point `y`-coordinate of SECP256r1 (Table 1, `paper.md:153`). -/
@[expose] def secp256r1Gy : ℕ :=
  0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5

/-- Prime order `n` of SECP256r1 (Table 1, `paper.md:154`; cofactor `h = 1`). -/
@[expose] def secp256r1N : ℕ :=
  115792089210356248762697446949407573529996955224135760342422259061068512044369

/-- SECP256r1 field modulus equals `2²⁵⁶ - 2²²⁴ + 2¹⁹² + 2⁹⁶ - 1` and has 256-bit key size
(Table 2). -/
theorem secp256r1_bitLength :
    secp256r1P = 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1 ∧
      2 ^ 255 ≤ secp256r1P ∧ secp256r1P < 2 ^ 256 := by
  unfold secp256r1P
  norm_num

/-- SECP256r1 subgroup order satisfies `secp256r1N < 2²⁵⁶`. -/
theorem secp256r1N_lt : secp256r1N < 2 ^ 256 := by
  unfold secp256r1N
  norm_num

/-- `secp256r1A` represents `-3` in `ZMod secp256r1P`. -/
theorem secp256r1A_eq_neg_three : (secp256r1A : ZMod secp256r1P) = -3 := by
  have hge : 3 ≤ secp256r1P := by decide
  rw [secp256r1A, Nat.cast_sub hge, ZMod.natCast_self, zero_sub, Nat.cast_ofNat]

/-- SECP256r1 instantiated as a short `WeierstrassCurve (ZMod secp256r1P)`. -/
@[expose] def secp256r1Curve : WeierstrassCurve (ZMod secp256r1P) :=
  shortWeierstrassCurve (secp256r1A : ZMod secp256r1P) (secp256r1B : ZMod secp256r1P)

/-- SECP256r1 has nonzero discriminant (`4 a³ + 27 b² ≠ 0` in `ZMod secp256r1P`). -/
theorem secp256r1_isElliptic (hp : secp256r1P.Prime) : secp256r1Curve.IsElliptic := by
  have : Fact secp256r1P.Prime := ⟨hp⟩
  have h2 : (2 : ZMod secp256r1P) ≠ 0 := zmod_two_ne_zero_of_mod (by decide)
  rw [secp256r1Curve, isElliptic_shortWeierstrassCurve_iff h2]
  have hmod : (4 * secp256r1A ^ 3 + 27 * secp256r1B ^ 2) % secp256r1P ≠ 0 := by decide
  intro h
  apply hmod
  have hnat : ((4 * secp256r1A ^ 3 + 27 * secp256r1B ^ 2 : ℕ) : ZMod secp256r1P) = 0 := by
    simpa using h
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hnat)

/-- Table 1's base point `G` lies on SECP256r1. -/
theorem secp256r1_G_on_curve :
    secp256r1Curve.toAffine.Equation (secp256r1Gx : ZMod secp256r1P)
      (secp256r1Gy : ZMod secp256r1P) := by
  rw [secp256r1Curve, shortWeierstrassCurve_equation_iff]
  have hmod : (secp256r1Gy ^ 2) % secp256r1P =
      (secp256r1Gx ^ 3 + secp256r1A * secp256r1Gx + secp256r1B) % secp256r1P := by decide
  have hcast := congrArg (Nat.cast (R := ZMod secp256r1P)) hmod
  simpa [ZMod.natCast_mod] using hcast

/-- Base point `G` of SECP256r1 on `secp256r1Curve.toAffine.Point`. -/
def secp256r1BasePoint (hp : secp256r1P.Prime) : secp256r1Curve.toAffine.Point :=
  have : Fact secp256r1P.Prime := ⟨hp⟩
  have := secp256r1_isElliptic hp
  .some (secp256r1Gx : ZMod secp256r1P) (secp256r1Gy : ZMod secp256r1P)
    (WeierstrassCurve.Affine.equation_iff_nonsingular.mp secp256r1_G_on_curve)

/-- Affine coordinate representation of `secp256r1BasePoint`. -/
theorem secp256r1BasePoint_eq_some (hp : secp256r1P.Prime) :
    ∃ h, secp256r1BasePoint hp =
      .some (secp256r1Gx : ZMod secp256r1P) (secp256r1Gy : ZMod secp256r1P) h := by
  exact ⟨_, rfl⟩

/-! ### Curve 5: Curve25519 and Table 1 Prime Discrepancy (`paper.md:156-163, 282-283`) -/

/-- Literal 76-digit modulus printed for Curve25519 in Table 1 (`paper.md:157`), which omits one
`0` digit from `2²⁵⁵ - 19`. -/
@[expose] def curve25519Table1LiteralP : ℕ :=
  5789604461865809771178549250434395392663499233282028219728792003956564819949

/-- Repaired standard Curve25519 prime field modulus `p = 2²⁵⁵ - 19` (Bernstein [32]). -/
@[expose] def curve25519P : ℕ :=
  57896044618658097711785492504343953926634992332820282019728792003956564819949

/-- Montgomery coefficient `A = 0x76d06 = 486662` of Curve25519 (Table 1, `paper.md:158`). -/
@[expose] def curve25519A : ℕ := 0x76d06

/-- Base point `x`-coordinate `Gx = 9` of Curve25519 (Table 1, `paper.md:160`). -/
@[expose] def curve25519Gx : ℕ := 9

/-- Base point `y`-coordinate of Curve25519 (Table 1, `paper.md:160`). -/
@[expose] def curve25519Gy : ℕ :=
  0x20ae19a1b8a086b4e01edd2c7748d14c923d4d7e6d7c61b229e9c5a27eced3d9

/-- Prime subgroup order `n = 2²⁵² + 27742317777372353535851937790883648493` of Curve25519
(Table 1, `paper.md:161`). -/
@[expose] def curve25519N : ℕ :=
  7237005577332262213973186563042994240857116359379907606001950938285454250989

/-- Cofactor `h = 8` of Curve25519 (Table 1, `paper.md:162`). -/
@[expose] def curve25519H : ℕ := 8

/-- **Discrepancy (a) for Table 1's literal Curve25519 modulus**: it is a 252-bit integer
(`< 2²⁵²`), contradicting Table 2's 255-bit key size (`paper.md:283`). -/
theorem curve25519_table1_literal_bitLength :
    2 ^ 251 ≤ curve25519Table1LiteralP ∧ curve25519Table1LiteralP < 2 ^ 252 := by
  unfold curve25519Table1LiteralP
  norm_num

/-- **Discrepancy (b) for Table 1's literal Curve25519 modulus**: Table 1's listed base point `G`
does NOT satisfy the Montgomery equation `y² = x³ + 486662 x² + x` modulo
`curve25519Table1LiteralP`. -/
theorem curve25519_table1_literal_G_not_on_curve :
    (curve25519Gy : ZMod curve25519Table1LiteralP) ^ 2 ≠
      (curve25519Gx : ZMod curve25519Table1LiteralP) ^ 3 +
        (curve25519A : ZMod curve25519Table1LiteralP) *
          (curve25519Gx : ZMod curve25519Table1LiteralP) ^ 2 +
        (curve25519Gx : ZMod curve25519Table1LiteralP) := by
  have hmod : (curve25519Gy ^ 2) % curve25519Table1LiteralP ≠
      (curve25519Gx ^ 3 + curve25519A * curve25519Gx ^ 2 + curve25519Gx) %
        curve25519Table1LiteralP := by decide
  intro heq
  apply hmod
  have hcast : ((curve25519Gy ^ 2 : ℕ) : ZMod curve25519Table1LiteralP) =
      ((curve25519Gx ^ 3 + curve25519A * curve25519Gx ^ 2 + curve25519Gx : ℕ) :
        ZMod curve25519Table1LiteralP) := by
    simpa using heq
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast

/-- **Discrepancy (c) — Hasse Bound Impossibility for Table 1's literal Curve25519 modulus**:
assuming `curve25519Table1LiteralP` is prime, by Hasse's theorem (`WeierstrassCurve.hasse_bound`),
NO elliptic curve over `ZMod curve25519Table1LiteralP` can have order `8 * curve25519N`. -/
theorem curve25519_table1_literal_hasse_impossible (hp : curve25519Table1LiteralP.Prime)
    (W : WeierstrassCurve (ZMod curve25519Table1LiteralP)) [W.IsElliptic] :
    Nat.card W.toAffine.Point ≠ curve25519H * curve25519N := by
  have : Fact curve25519Table1LiteralP.Prime := ⟨hp⟩
  intro hcard
  have hchar : ringChar (ZMod curve25519Table1LiteralP) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  have hhasse := WeierstrassCurve.hasse_bound hchar W
  rw [hcard, ZMod.card] at hhasse
  have hcontra :
      4 * (curve25519Table1LiteralP : ℤ) <
        ((curve25519H * curve25519N : ℕ) - ((curve25519Table1LiteralP : ℤ) + 1)) ^ 2 := by
    unfold curve25519H curve25519N curve25519Table1LiteralP
    norm_num
  omega

/-- Repaired Curve25519 field modulus equals `2²⁵⁵ - 19` and has exact 255-bit key size
(Table 2). -/
theorem curve25519_bitLength :
    curve25519P = 2 ^ 255 - 19 ∧ 2 ^ 254 ≤ curve25519P ∧ curve25519P < 2 ^ 255 := by
  unfold curve25519P
  norm_num

/-- Curve25519 subgroup order satisfies `curve25519N < 2²⁵⁶`. -/
theorem curve25519N_lt : curve25519N < 2 ^ 256 := by
  unfold curve25519N
  norm_num

/-- Repaired Curve25519 instantiated as a canonical `MontgomeryCurve (ZMod curve25519P)`. -/
def curve25519Curve : MontgomeryCurve (ZMod curve25519P) where
  A := (curve25519A : ZMod curve25519P)
  B := 1
  nondegenerate := by
    have : (curve25519A ^ 2 - 4) % curve25519P ≠ 0 := by decide
    intro h
    apply this
    rw [one_mul] at h
    have hnat : ((curve25519A ^ 2 - 4 : ℕ) : ZMod curve25519P) = 0 := by
      have hge : 4 ≤ curve25519A ^ 2 := by decide
      rw [Nat.cast_sub hge]
      simpa using h
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hnat)

/-- Table 1's base point `G` lies on repaired Curve25519 (`p = 2²⁵⁵ - 19`). -/
theorem curve25519_G_on_curve :
    (curve25519Gy : ZMod curve25519P) ^ 2 =
      (curve25519Gx : ZMod curve25519P) ^ 3 +
        (curve25519A : ZMod curve25519P) * (curve25519Gx : ZMod curve25519P) ^ 2 +
        (curve25519Gx : ZMod curve25519P) := by
  have hmod : (curve25519Gy ^ 2) % curve25519P =
      (curve25519Gx ^ 3 + curve25519A * curve25519Gx ^ 2 + curve25519Gx) % curve25519P := by decide
  have hcast := congrArg (Nat.cast (R := ZMod curve25519P)) hmod
  simpa [ZMod.natCast_mod] using hcast

/-- Base point `G` on `TauCeti.Montgomery.model curve25519A 1` over `ZMod curve25519P`. -/
noncomputable def curve25519BasePoint (hp : curve25519P.Prime) :
    (TauCeti.Montgomery.model (curve25519A : ZMod curve25519P) 1).toAffine.Point :=
  have : Fact curve25519P.Prime := ⟨hp⟩
  have h2 : (2 : ZMod curve25519P) ≠ 0 := zmod_two_ne_zero_of_mod (by decide)
  have hA : (curve25519A : ZMod curve25519P) ^ 2 ≠ 4 := fun h => by
    have hsub : ((curve25519A ^ 2 - 4 : ℕ) : ZMod curve25519P) = 0 := by
      rw [Nat.cast_sub (by decide : 4 ≤ curve25519A ^ 2)]
      simpa [sub_eq_zero] using h
    exact absurd (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hsub)) (by decide)
  have : (TauCeti.Montgomery.model (curve25519A : ZMod curve25519P) 1).IsElliptic :=
    mont_model_isElliptic_of_params h2 hA
  have heq : (TauCeti.Montgomery.model (curve25519A : ZMod curve25519P) 1).toAffine.Equation
      (curve25519Gx : ZMod curve25519P) (curve25519Gy : ZMod curve25519P) := by
    have h1 := (TauCeti.Montgomery.equation_model_iff (A := (curve25519A : ZMod curve25519P))
      (B := (1 : ZMod curve25519P)) one_ne_zero (curve25519Gx : ZMod curve25519P)
      (curve25519Gy : ZMod curve25519P)).mpr
    simpa only [one_mul, one_pow] using h1 (by simpa only [one_mul] using curve25519_G_on_curve)
  .some (curve25519Gx : ZMod curve25519P) (curve25519Gy : ZMod curve25519P)
    (WeierstrassCurve.Affine.equation_iff_nonsingular.mp heq)

/-- Affine coordinate representation of `curve25519BasePoint`. -/
theorem curve25519BasePoint_eq_some (hp : curve25519P.Prime) :
    have : Fact curve25519P.Prime := ⟨hp⟩
    ∃ h, curve25519BasePoint hp =
      .some (curve25519Gx : ZMod curve25519P) (curve25519Gy : ZMod curve25519P) h := by
  have : Fact curve25519P.Prime := ⟨hp⟩
  exact ⟨_, rfl⟩

end Papers.arxiv_2408_02826
