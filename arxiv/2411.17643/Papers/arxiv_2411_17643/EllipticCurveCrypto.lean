module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yehia Lalili, Toufik Bouden, Morad Grimes,
   Abderrazek Lachouri, "A robust image encryption scheme based on new 4-D hyperchaotic system
   and elliptic curve", arXiv:2411.17643, https://arxiv.org/abs/2411.17643. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_17643/README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import CslibFrontier.Crypto.Computational.ElGamal
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Elliptic Curve Cryptography Over Prime Fields (arXiv:2411.17643, Section 2.5 & Table 1)

This module formalizes the elliptic-curve definitions, ElGamal encryption/decryption scheme,
explicit affine point addition and doubling formulas (Section 2.5, `main.tex:146–185`,
Eqs. (9)–(16)), and the concrete elliptic-curve parameters of Table 1 (`main.tex:223–224`)
from Lalili–Bouden–Grimes–Lachouri (`arXiv:2411.17643`).

All elliptic-curve constructions are built directly on Mathlib's canonical
`WeierstrassCurve` / `WeierstrassCurve.Affine.Point` group law, and the ElGamal scheme is
bridged directly to `CslibFrontier.Crypto.Computational.ElGamal`
(`Cslib.Crypto.PrimeOrderGroupFamily.elGamalEncrypt` / `elGamalDecrypt`).

## Main definitions

* `shortWeierstrassCurve` / `shortWeierstrassCurveZMod`: short Weierstrass curve
  `y² = x³ + a x + b` over a ring `R` or prime field `ZMod p` (Eq. (9)).
* `eccPublicKey`, `eccEncrypt`, `eccDecrypt`: ElGamal key generation, encryption, and
  decryption on `W.toAffine.Point` (Eqs. (11)–(13)).
* `eccAddSlope`, `eccDoubleSlope`, `eccAddX`, `eccAddY`: explicit affine chord-and-tangent
  formulas matching Eqs. (14)–(16).
* `paperPrime`, `paperCurve`, `paperG`, `paperPB`, `paperC1`, `paperSharedSecret`,
  `paperTwoTorsion`: concrete Table 1 curve `E_{123457}(5376, 2438)` and points.

## Main results

* `shortWeierstrass_equation_iff`, `shortWeierstrass_Δ`, `shortWeierstrass_isElliptic_iff`,
  `shortWeierstrassZMod_isElliptic_iff`, `not_isElliptic_shortWeierstrassZMod_two`: Eq. (9)–(10)
  and the `p ≠ 2` characteristic requirement.
* `eccDecrypt_eccEncrypt`, `eccEncrypt_add`, `eccEncrypt_injective_msg`: exact algebraic
  correctness, additive homomorphism, and message injectivity of Eqs. (11)–(13).
* `elGamalEncrypt_eq_paperForm`, `elGamalDecrypt_eq_paperForm`,
  `elGamalDecrypt_elGamalEncrypt_paper`: direct 1:1 bridge to
  `CslibFrontier.Crypto.Computational.ElGamal`.
* `point_add_eq_formula`, `point_double_eq_formula`, `point_add_neg_eq_zero`,
  `point_double_of_Y_eq_zero`: exact agreement of Eqs. (14)–(16) with Mathlib's group law and
  explicit characterization of the omitted vertical-line edge cases.
* `paperPrime_isPrime`, `paperCurve_isElliptic`, `paperKeyRelation` (`36548 • G = P_B`),
  `paperC1_eq`, `paperSharedSecret_eq`, `paperG_addOrderOf` (`addOrderOf paperG = 30847`),
  `paper_eccDecrypt_eccEncrypt`, `paperG_ne_neg_and_add_eq_zero`,
  `paperTwoTorsion_ne_zero_and_add_self`: kernel-verified Table 1 instantiation and edge-case
  witnesses.
-/

public section

namespace Papers.arxiv_2411_17643

open WeierstrassCurve WeierstrassCurve.Affine

/-! ### Short Weierstrass curve `E_p(a, b) : y² = x³ + ax + b` (Eqs. (9)–(10)) -/

/-- Short Weierstrass curve `y² = x³ + a x + b` over a commutative ring `R` (Eq. (9),
`main.tex:150`). -/
def shortWeierstrassCurve {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, a, b⟩

/-- Short Weierstrass curve `E_p(a, b) : y² ≡ x³ + a x + b (mod p)` over `ZMod p` (Eq. (9),
`main.tex:150`). -/
def shortWeierstrassCurveZMod (p : ℕ) (a b : ℤ) : WeierstrassCurve (ZMod p) :=
  shortWeierstrassCurve (a : ZMod p) (b : ZMod p)

/-- Equation characterization of `shortWeierstrassCurve a b`, matching Eq. (9) verbatim:
`y² = x³ + a x + b`. -/
theorem shortWeierstrass_equation_iff {R : Type*} [CommRing R] (a b x y : R) :
    (shortWeierstrassCurve a b).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [shortWeierstrassCurve]

/-- Exact discriminant of `shortWeierstrassCurve a b`: `Δ = -16 (4 a³ + 27 b²)`. -/
theorem shortWeierstrass_Δ {R : Type*} [CommRing R] (a b : R) :
    (shortWeierstrassCurve a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, shortWeierstrassCurve]
  ring

/-- **Eq. (10) Nonsingularity Criterion** (`main.tex:154`): over any field `F` with
`char F ≠ 2`, the short Weierstrass curve `y² = x³ + a x + b` is elliptic (`IsElliptic`)
if and only if `4 a³ + 27 b² ≠ 0`. -/
theorem shortWeierstrass_isElliptic_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (a b : F) :
    (shortWeierstrassCurve a b).IsElliptic ↔ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  have h16 : (-16 : F) ≠ 0 := by
    have : (-16 : F) = -((2 : F) ^ 4) := by ring
    rw [this]
    exact neg_ne_zero.mpr (pow_ne_zero 4 h2)
  constructor
  · intro hE
    have hΔ : (shortWeierstrassCurve a b).Δ ≠ 0 := hE.isUnit.ne_zero
    rw [shortWeierstrass_Δ] at hΔ
    exact right_ne_zero_of_mul hΔ
  · intro hcond
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    rw [shortWeierstrass_Δ]
    exact mul_ne_zero h16 hcond

/-- Prime-field specialization of Eq. (10) (`main.tex:152–155`): for every odd prime `p`
(`p ≠ 2`), `shortWeierstrassCurveZMod p a b` is elliptic iff `4 a³ + 27 b² ≠ 0` in `ZMod p`. -/
theorem shortWeierstrassZMod_isElliptic_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a b : ℤ) :
    (shortWeierstrassCurveZMod p a b).IsElliptic ↔
      4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2 ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hzero
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hzero)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
    exact hp2 (le_antisymm hle hge)
  exact shortWeierstrass_isElliptic_iff h2 (a : ZMod p) (b : ZMod p)

/-- Characteristic-2 boundary note for Eq. (10): over `ZMod 2`, `4 a³ + 27 b² ≡ 1 (mod 2)`
for `(a, b) = (0, 1)`, yet `Δ = -16 (4 a³ + 27 b²) = 0` so the short Weierstrass curve is
never elliptic over `ZMod 2`. This confirms why the hypothesis "$p$ is a large prime number"
(`p ≠ 2`) in `main.tex:152` is mathematically essential. -/
theorem not_isElliptic_shortWeierstrassZMod_two (a b : ℤ) :
    ¬ (shortWeierstrassCurveZMod 2 a b).IsElliptic := by
  intro hE
  have hΔ : (shortWeierstrassCurveZMod 2 a b).Δ ≠ 0 := hE.isUnit.ne_zero
  rw [shortWeierstrassCurveZMod, shortWeierstrass_Δ] at hΔ
  have h16 : (-16 : ZMod 2) = 0 := by decide
  rw [h16, zero_mul] at hΔ
  exact hΔ rfl

/-- Witness that Eq. (10)'s literal discriminant expression `4 a³ + 27 b²` is nonzero modulo
`2` at `(a, b) = (0, 1)` despite `shortWeierstrassCurveZMod 2 0 1` failing `IsElliptic`. -/
theorem disc_expr_mod_two_witness :
    (4 * (0 : ZMod 2) ^ 3 + 27 * (1 : ZMod 2) ^ 2 : ZMod 2) ≠ 0 ∧
      ¬ (shortWeierstrassCurveZMod 2 0 1).IsElliptic :=
  ⟨by decide, not_isElliptic_shortWeierstrassZMod_two 0 1⟩

/-! ### ECC ElGamal Key Generation, Encryption & Decryption (Eqs. (11)–(13)) -/

section ElGamal

variable {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F}

/-- Public key `P = s • G` from private key `s : ℤ` and base point `G` (Eq. (11),
`main.tex:160`: `P_A = x G`, `P_B = y G`). -/
def eccPublicKey (G : W.toAffine.Point) (priv : ℤ) : W.toAffine.Point :=
  priv • G

/-- ECC ElGamal encryption of a message point `P_M` using base point `G`, recipient public
key `P_B`, and random integer `k : ℤ` (Eq. (12), `main.tex:164`):
`P_C = (k • G, P_M + k • P_B)`. -/
def eccEncrypt (G P_B P_M : W.toAffine.Point) (k : ℤ) :
    W.toAffine.Point × W.toAffine.Point :=
  (k • G, P_M + k • P_B)

/-- ECC ElGamal decryption of ciphertext `P_C = (C₁, C₂)` using private key `y : ℤ`
(Eq. (13), `main.tex:168`): `C₂ - y • C₁`. -/
def eccDecrypt (y : ℤ) (P_C : W.toAffine.Point × W.toAffine.Point) : W.toAffine.Point :=
  P_C.2 - y • P_C.1

/-- **Eq. (13) Decryption Correctness** (`main.tex:166–169`): for any elliptic curve `W`,
base point `G`, message point `P_M`, private key `y : ℤ` with `P_B = y • G`, and random
integer `k : ℤ`, decrypting `eccEncrypt G (eccPublicKey G y) P_M k` recovers `P_M`. -/
theorem eccDecrypt_eccEncrypt (G P_M : W.toAffine.Point) (y k : ℤ) :
    eccDecrypt y (eccEncrypt G (eccPublicKey G y) P_M k) = P_M := by
  simp only [eccDecrypt, eccEncrypt, eccPublicKey]
  rw [smul_smul, smul_smul, mul_comm k y, add_sub_cancel_right]

/-- Additive homomorphism of ECC ElGamal encryption in `(P_M, k)`. -/
theorem eccEncrypt_add (G P_B P_M₁ P_M₂ : W.toAffine.Point) (k₁ k₂ : ℤ) :
    eccEncrypt G P_B (P_M₁ + P_M₂) (k₁ + k₂) =
      ((eccEncrypt G P_B P_M₁ k₁).1 + (eccEncrypt G P_B P_M₂ k₂).1,
       (eccEncrypt G P_B P_M₁ k₁).2 + (eccEncrypt G P_B P_M₂ k₂).2) := by
  simp only [eccEncrypt, add_zsmul]
  exact Prod.ext rfl (add_add_add_comm P_M₁ P_M₂ (k₁ • P_B) (k₂ • P_B))

/-- For fixed `(G, P_B, k)`, ECC ElGamal encryption is injective in the message point `P_M`. -/
theorem eccEncrypt_injective_msg (G P_B : W.toAffine.Point) (k : ℤ) :
    Function.Injective (fun P_M ↦ eccEncrypt G P_B P_M k) := by
  intro P₁ P₂ h
  have h2 : P₁ + k • P_B = P₂ + k • P_B := congrArg Prod.snd h
  exact add_right_cancel h2

end ElGamal

/-! ### Bridge to `CslibFrontier.Crypto.Computational.ElGamal` -/

/-- Direct correspondence with `CslibFrontier.Crypto.Computational.ElGamal`: over any
prime-order group family `F : Cslib.Crypto.PrimeOrderGroupFamily`, `F.elGamalEncrypt`
equals the paper's Eq. (12) pair `(β • g, m + β • u)` (by commutativity of group addition). -/
theorem elGamalEncrypt_eq_paperForm (F : Cslib.Crypto.PrimeOrderGroupFamily) (d : F.Desc)
    (u m : F.Carrier d) (β : ZMod (F.order d)) :
    F.elGamalEncrypt d u m β = (β • F.generator d, m + β • u) := by
  simp only [Cslib.Crypto.PrimeOrderGroupFamily.elGamalEncrypt, add_comm]

/-- Direct correspondence with `CslibFrontier.Crypto.Computational.ElGamal`: `F.elGamalDecrypt`
equals the paper's Eq. (13) decryption map `ct.2 - α • ct.1`. -/
theorem elGamalDecrypt_eq_paperForm (F : Cslib.Crypto.PrimeOrderGroupFamily) (d : F.Desc)
    (α : ZMod (F.order d)) (ct : F.Carrier d × F.Carrier d) :
    F.elGamalDecrypt d α ct = ct.2 - α • ct.1 :=
  rfl

/-- Decryption correctness recalled directly from `CslibFrontier.Crypto.Computational.ElGamal`. -/
theorem elGamalDecrypt_elGamalEncrypt_paper (F : Cslib.Crypto.PrimeOrderGroupFamily) (d : F.Desc)
    (α β : ZMod (F.order d)) (m : F.Carrier d) :
    F.elGamalDecrypt d α (F.elGamalEncrypt d (α • F.generator d) m β) = m :=
  F.elGamalDecrypt_elGamalEncrypt d α β m

/-! ### Explicit Affine Point Addition and Doubling Formulas (Eqs. (14)–(16)) -/

section AffineFormulas

variable {F : Type*} [Field F] [DecidableEq F]

/-- Secant slope `λ = (Y_Q - Y_P) / (X_Q - X_P)` for point addition (Eq. (16), top branch,
`main.tex:180`). -/
def eccAddSlope (xP yP xQ yQ : F) : F :=
  (yQ - yP) / (xQ - xP)

/-- Tangent slope `λ = (3 X_P² + a) / (2 Y_P)` for point doubling (Eq. (16), bottom branch,
`main.tex:182`). -/
def eccDoubleSlope (a xP yP : F) : F :=
  (3 * xP ^ 2 + a) / (2 * yP)

/-- Output `X`-coordinate `X₃ = λ² - X_P - X_Q` (Eq. (14), `main.tex:172`). -/
def eccAddX (xP xQ lam : F) : F :=
  lam ^ 2 - xP - xQ

/-- Output `Y`-coordinate `Y₃ = λ (X_P - X₃) - Y_P` (Eq. (15), `main.tex:175`). -/
def eccAddY (xP yP x3 lam : F) : F :=
  lam * (xP - x3) - yP

omit [DecidableEq F] in
private lemma shortWeierstrass_negY (a b x y : F) :
    (shortWeierstrassCurve a b).toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, shortWeierstrassCurve]

omit [DecidableEq F] in
private lemma shortWeierstrass_addX_eq (a b xP xQ lam : F) :
    (shortWeierstrassCurve a b).toAffine.addX xP xQ lam = eccAddX xP xQ lam := by
  simp [WeierstrassCurve.Affine.addX, eccAddX, shortWeierstrassCurve]

omit [DecidableEq F] in
private lemma shortWeierstrass_addY_eq (a b xP xQ yP lam : F) :
    (shortWeierstrassCurve a b).toAffine.addY xP xQ yP lam =
      eccAddY xP yP (eccAddX xP xQ lam) lam := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    shortWeierstrass_negY, shortWeierstrass_addX_eq, eccAddY]
  ring

/-- **Eqs. (14)–(16) Point Addition Formula** (`main.tex:170–180`): for two nonsingular
affine points `P = (xP, yP)` and `Q = (xQ, yQ)` on `shortWeierstrassCurve a b` with
`xP ≠ xQ`, their group sum `P + Q` is the affine point `(x₃, y₃)` given verbatim by
Eqs. (14)–(16) with `λ = (yQ - yP) / (xQ - xP)`. -/
theorem point_add_eq_formula {a b xP yP xQ yQ : F}
    (hP : (shortWeierstrassCurve a b).toAffine.Nonsingular xP yP)
    (hQ : (shortWeierstrassCurve a b).toAffine.Nonsingular xQ yQ)
    (hx : xP ≠ xQ) :
    ∃ h3 : (shortWeierstrassCurve a b).toAffine.Nonsingular
        (eccAddX xP xQ (eccAddSlope xP yP xQ yQ))
        (eccAddY xP yP (eccAddX xP xQ (eccAddSlope xP yP xQ yQ)) (eccAddSlope xP yP xQ yQ)),
      Point.some xP yP hP + Point.some xQ yQ hQ = Point.some _ _ h3 := by
  have hslope :
      (shortWeierstrassCurve a b).toAffine.slope xP xQ yP yQ = eccAddSlope xP yP xQ yQ := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx, eccAddSlope]
    have hne : xP - xQ ≠ 0 := sub_ne_zero.mpr hx
    have hne' : xQ - xP ≠ 0 := sub_ne_zero.mpr hx.symm
    field_simp [hne, hne']
    ring
  have hadd := Point.add_of_X_ne (W := (shortWeierstrassCurve a b).toAffine) (h₁ := hP) (h₂ :=
    hQ) hx
  have hns : (shortWeierstrassCurve a b).toAffine.Nonsingular
      (eccAddX xP xQ (eccAddSlope xP yP xQ yQ))
      (eccAddY xP yP (eccAddX xP xQ (eccAddSlope xP yP xQ yQ)) (eccAddSlope xP yP xQ yQ)) := by
    have hns0 := nonsingular_add hP hQ (fun hxy ↦ hx hxy.1)
    rwa [hslope, shortWeierstrass_addX_eq, shortWeierstrass_addY_eq] at hns0
  refine ⟨hns, ?_⟩
  rw [hadd]
  congr 1
  · rw [hslope, shortWeierstrass_addX_eq]
  · rw [hslope, shortWeierstrass_addY_eq]

/-- **Eqs. (14)–(16) Point Doubling Formula** (`main.tex:170–183`): over a field `F` with
`(2 : F) ≠ 0`, for any nonsingular affine point `P = (xP, yP)` on `shortWeierstrassCurve a b`
with `yP ≠ 0`, its double `P + P` is the affine point `(x₃, y₃)` given verbatim by
Eqs. (14)–(16) with `λ = (3 xP² + a) / (2 yP)`. -/
theorem point_double_eq_formula {a b xP yP : F} (h2 : (2 : F) ≠ 0)
    (hP : (shortWeierstrassCurve a b).toAffine.Nonsingular xP yP) (hy : yP ≠ 0) :
    ∃ h3 : (shortWeierstrassCurve a b).toAffine.Nonsingular
        (eccAddX xP xP (eccDoubleSlope a xP yP))
        (eccAddY xP yP (eccAddX xP xP (eccDoubleSlope a xP yP)) (eccDoubleSlope a xP yP)),
      Point.some xP yP hP + Point.some xP yP hP = Point.some _ _ h3 := by
  have hyneg : yP ≠ (shortWeierstrassCurve a b).toAffine.negY xP yP := by
    rw [shortWeierstrass_negY]
    intro heq
    have h2y : 2 * yP = 0 := by linear_combination heq
    exact (mul_ne_zero h2 hy) h2y
  have hslope :
      (shortWeierstrassCurve a b).toAffine.slope xP xP yP yP = eccDoubleSlope a xP yP := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg, shortWeierstrass_negY, eccDoubleSlope]
    simp only [shortWeierstrassCurve, zero_mul, sub_zero, sub_neg_eq_add]
    congr 1 <;> ring
  have hadd := Point.add_self_of_Y_ne (W := (shortWeierstrassCurve a b).toAffine) (h₁ := hP) hyneg
  have hns : (shortWeierstrassCurve a b).toAffine.Nonsingular
      (eccAddX xP xP (eccDoubleSlope a xP yP))
      (eccAddY xP yP (eccAddX xP xP (eccDoubleSlope a xP yP)) (eccDoubleSlope a xP yP)) := by
    have hns0 := nonsingular_add hP hP (fun hxy ↦ hyneg hxy.2)
    rwa [hslope, shortWeierstrass_addX_eq, shortWeierstrass_addY_eq] at hns0
  refine ⟨hns, ?_⟩
  rw [hadd]
  congr 1
  · rw [hslope, shortWeierstrass_addX_eq]
  · rw [hslope, shortWeierstrass_addY_eq]

/-- Vertical-secant edge case omitted in Eq. (16) (`main.tex:180`): when `P = (xP, yP)` and
`Q = (xP, -yP)` share the same `X`-coordinate (even when `P ≠ Q`), their sum is the point
at infinity `0` (`Point.zero`), not an affine point. -/
theorem point_add_neg_eq_zero {a b xP yP : F}
    (hP : (shortWeierstrassCurve a b).toAffine.Nonsingular xP yP)
    (hQ : (shortWeierstrassCurve a b).toAffine.Nonsingular xP (-yP)) :
    Point.some xP yP hP + Point.some xP (-yP) hQ = 0 := by
  apply Point.add_of_Y_eq rfl
  rw [shortWeierstrass_negY, neg_neg]

/-- Vertical-tangent edge case omitted in Eq. (16) (`main.tex:182`): when `P = (xP, 0)` is an
affine 2-torsion point (`Y_P = 0`), its double `P + P` is the point at infinity `0`. -/
theorem point_double_of_Y_eq_zero {a b xP : F}
    (hP : (shortWeierstrassCurve a b).toAffine.Nonsingular xP 0) :
    Point.some xP 0 hP + Point.some xP 0 hP = 0 := by
  apply Point.add_self_of_Y_eq
  rw [shortWeierstrass_negY, neg_zero]

end AffineFormulas

/-! ### Table 1 Concrete Instantiation: `E_{123457}(5376, 2438)` (`main.tex:223–224`) -/

/-- Prime modulus `p = 123457` from Table 1 (`main.tex:224`). -/
@[expose] def paperPrime : ℕ := 123457

/-- `123457` is prime (kernel-verified via `norm_num`). -/
theorem paperPrime_isPrime : Nat.Prime paperPrime := by
  unfold paperPrime
  norm_num

local instance instFactPaperPrime : Fact paperPrime.Prime :=
  ⟨paperPrime_isPrime⟩

/-- Table 1 elliptic curve `E_{123457}(5376, 2438) : y² = x³ + 5376 x + 2438` over
`ZMod 123457` (`main.tex:224`). -/
def paperCurve : WeierstrassCurve (ZMod paperPrime) :=
  shortWeierstrassCurveZMod paperPrime 5376 2438

/-- Exact modular congruence helper in `ZMod 123457` via integer quotient witness. -/
private lemma zmod_eq_of_dvd {u v : ℤ} (q : ℤ) (h : u - v = (paperPrime : ℤ) * q) :
    (u : ZMod paperPrime) = (v : ZMod paperPrime) := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨q, h⟩

/-- Nonzero witness in `ZMod 123457` via an explicit modular inverse. -/
private lemma zmod_ne_zero_of_mul_eq_one {u inv : ℤ} (q : ℤ)
    (h : u * inv - 1 = (paperPrime : ℤ) * q) :
    (u : ZMod paperPrime) ≠ 0 := by
  have hmul : (u : ZMod paperPrime) * (inv : ZMod paperPrime) = 1 := by
    have h1 := zmod_eq_of_dvd q h
    simpa [Int.cast_mul] using h1
  exact left_ne_zero_of_mul_eq_one hmul

/-- Exact value of the Table 1 discriminant expression:
`4 · 5376³ + 27 · 2438² ≡ 48578 (mod 123457)`. -/
theorem paperCurve_disc_expr :
    4 * (5376 : ZMod paperPrime) ^ 3 + 27 * (2438 : ZMod paperPrime) ^ 2 = 48578 := by
  have h := zmod_eq_of_dvd (u := 4 * 5376 ^ 3 + 27 * 2438 ^ 2) (v := 48578) 5035402 (by
    unfold paperPrime; norm_num)
  push_cast at h
  exact h

/-- Table 1's curve `E_{123457}(5376, 2438)` is a nonsingular elliptic curve (`IsElliptic`). -/
theorem paperCurve_isElliptic : paperCurve.IsElliptic := by
  rw [paperCurve, shortWeierstrassZMod_isElliptic_iff paperPrime (by unfold paperPrime; decide)]
  have heq : 4 * ((5376 : ℤ) : ZMod paperPrime) ^ 3 + 27 * ((2438 : ℤ) : ZMod paperPrime) ^ 2 =
      (48578 : ZMod paperPrime) := by
    simpa using paperCurve_disc_expr
  rw [heq]
  exact zmod_ne_zero_of_mul_eq_one (u := 48578) (inv := 58323) 22949 (by
    unfold paperPrime; norm_num)

local instance instPaperCurveIsElliptic : paperCurve.IsElliptic :=
  paperCurve_isElliptic

/-- Certified affine point constructor on `paperCurve` using a quotient witness for
`y² - (x³ + 5376 x + 2438) = 123457 · q`. -/
private def mkPaperPoint (x y : ℤ) (q : ℤ)
    (h : y ^ 2 - (x ^ 3 + 5376 * x + 2438) = (paperPrime : ℤ) * q) :
    paperCurve.toAffine.Point :=
  Point.mk (W' := paperCurve.toAffine) (x := (x : ZMod paperPrime)) (y := (y : ZMod paperPrime)) <|
    by
      rw [paperCurve, shortWeierstrassCurveZMod, shortWeierstrass_equation_iff]
      have hz := zmod_eq_of_dvd q h
      simpa [Int.cast_pow, Int.cast_mul, Int.cast_add] using hz

/-- Base point `G = (2225, 75856)` from Table 1 (`main.tex:224`). -/
def paperG : paperCurve.toAffine.Point :=
  mkPaperPoint 2225 75856 (-42711) (by unfold paperPrime; norm_num)

/-- Bob's public key `P_B = (30402, 35513)` from Table 1 (`main.tex:224`). -/
def paperPB : paperCurve.toAffine.Point :=
  mkPaperPoint 30402 35513 (-227600797) (by unfold paperPrime; norm_num)

/-- First ElGamal ciphertext component `k • G = (117616, 24017)` for Table 1's `k = 23412`. -/
def paperC1 : paperCurve.toAffine.Point :=
  mkPaperPoint 117616 24017 (-13179031973) (by unfold paperPrime; norm_num)

/-- Shared Diffie–Hellman secret `k • P_B = y • (k • G) = (64146, 22527)` for Table 1's
`y = 36548`, `k = 23412`. -/
def paperSharedSecret : paperCurve.toAffine.Point :=
  mkPaperPoint 64146 22527 (-2137926413) (by unfold paperPrime; norm_num)

/-- Affine 2-torsion point `T = (42908, 0)` on Table 1's elliptic curve `paperCurve`. -/
def paperTwoTorsion : paperCurve.toAffine.Point :=
  mkPaperPoint 42908 0 (-639882694) (by unfold paperPrime; norm_num)

/-- Certified affine point addition step on `paperCurve` using modular inverse and quotient
witnesses (zero `native_decide`, zero division). -/
private lemma paperPoint_add_cert {x₁ y₁ x₂ y₂ x₃ y₃ lam inv q₁ q₂ q₃ qinv qlam qx qy : ℤ}
    (h₁ : y₁ ^ 2 - (x₁ ^ 3 + 5376 * x₁ + 2438) = (paperPrime : ℤ) * q₁)
    (h₂ : y₂ ^ 2 - (x₂ ^ 3 + 5376 * x₂ + 2438) = (paperPrime : ℤ) * q₂)
    (h₃ : y₃ ^ 2 - (x₃ ^ 3 + 5376 * x₃ + 2438) = (paperPrime : ℤ) * q₃)
    (hinv : (x₂ - x₁) * inv - 1 = (paperPrime : ℤ) * qinv)
    (hlam : lam * (x₂ - x₁) - (y₂ - y₁) = (paperPrime : ℤ) * qlam)
    (hx : (lam ^ 2 - x₁ - x₂) - x₃ = (paperPrime : ℤ) * qx)
    (hy : (lam * (x₁ - x₃) - y₁) - y₃ = (paperPrime : ℤ) * qy) :
    mkPaperPoint x₁ y₁ q₁ h₁ + mkPaperPoint x₂ y₂ q₂ h₂ = mkPaperPoint x₃ y₃ q₃ h₃ := by
  have hdx : ((x₂ : ZMod paperPrime) - (x₁ : ZMod paperPrime)) ≠ 0 := by
    have hne := zmod_ne_zero_of_mul_eq_one qinv hinv
    simpa [Int.cast_sub] using hne
  have hxne : (x₁ : ZMod paperPrime) ≠ (x₂ : ZMod paperPrime) :=
    fun heq ↦ hdx (sub_eq_zero.mpr heq.symm)
  have hslope : eccAddSlope (x₁ : ZMod paperPrime) (y₁ : ZMod paperPrime)
      (x₂ : ZMod paperPrime) (y₂ : ZMod paperPrime) = (lam : ZMod paperPrime) := by
    rw [eccAddSlope, div_eq_iff hdx]
    have h := zmod_eq_of_dvd qlam hlam
    simpa [Int.cast_mul, Int.cast_sub] using h.symm
  have hx3 : eccAddX (x₁ : ZMod paperPrime) (x₂ : ZMod paperPrime) (lam : ZMod paperPrime) =
      (x₃ : ZMod paperPrime) := by
    have h := zmod_eq_of_dvd qx hx
    simpa [eccAddX, Int.cast_pow, Int.cast_sub] using h
  have hy3 : eccAddY (x₁ : ZMod paperPrime) (y₁ : ZMod paperPrime)
      (x₃ : ZMod paperPrime) (lam : ZMod paperPrime) = (y₃ : ZMod paperPrime) := by
    have h := zmod_eq_of_dvd qy hy
    simpa [eccAddY, Int.cast_mul, Int.cast_sub] using h
  have hns₁ : (shortWeierstrassCurve (5376 : ZMod paperPrime) 2438).toAffine.Nonsingular
      (x₁ : ZMod paperPrime) (y₁ : ZMod paperPrime) :=
    (equation_iff_nonsingular (W := paperCurve.toAffine)).mp <| by
      rw [paperCurve, shortWeierstrassCurveZMod, shortWeierstrass_equation_iff]
      simpa [Int.cast_pow, Int.cast_mul, Int.cast_add] using zmod_eq_of_dvd q₁ h₁
  have hns₂ : (shortWeierstrassCurve (5376 : ZMod paperPrime) 2438).toAffine.Nonsingular
      (x₂ : ZMod paperPrime) (y₂ : ZMod paperPrime) :=
    (equation_iff_nonsingular (W := paperCurve.toAffine)).mp <| by
      rw [paperCurve, shortWeierstrassCurveZMod, shortWeierstrass_equation_iff]
      simpa [Int.cast_pow, Int.cast_mul, Int.cast_add] using zmod_eq_of_dvd q₂ h₂
  obtain ⟨hns, hsum⟩ := point_add_eq_formula
    (a := (5376 : ZMod paperPrime)) (b := (2438 : ZMod paperPrime)) hns₁ hns₂ hxne
  refine hsum.trans ?_
  change Point.some (W' := (shortWeierstrassCurve (5376 : ZMod paperPrime) 2438).toAffine) _ _ _ =
    Point.some (W' := (shortWeierstrassCurve (5376 : ZMod paperPrime) 2438).toAffine) _ _ _
  congr 1
  · rw [hslope, hx3]
  · rw [hslope, hx3, hy3]

/-- Certified affine point doubling step on `paperCurve` using modular inverse and quotient
witnesses (zero `native_decide`, zero division). -/
private lemma paperPoint_double_cert {x₁ y₁ x₃ y₃ lam inv q₁ q₃ qinv qlam qx qy : ℤ}
    (h₁ : y₁ ^ 2 - (x₁ ^ 3 + 5376 * x₁ + 2438) = (paperPrime : ℤ) * q₁)
    (h₃ : y₃ ^ 2 - (x₃ ^ 3 + 5376 * x₃ + 2438) = (paperPrime : ℤ) * q₃)
    (hinv : (2 * y₁) * inv - 1 = (paperPrime : ℤ) * qinv)
    (hlam : lam * (2 * y₁) - (3 * x₁ ^ 2 + 5376) = (paperPrime : ℤ) * qlam)
    (hx : (lam ^ 2 - x₁ - x₁) - x₃ = (paperPrime : ℤ) * qx)
    (hy : (lam * (x₁ - x₃) - y₁) - y₃ = (paperPrime : ℤ) * qy) :
    mkPaperPoint x₁ y₁ q₁ h₁ + mkPaperPoint x₁ y₁ q₁ h₁ = mkPaperPoint x₃ y₃ q₃ h₃ := by
  have h2y : (2 : ZMod paperPrime) * (y₁ : ZMod paperPrime) ≠ 0 := by
    have hne := zmod_ne_zero_of_mul_eq_one qinv hinv
    simpa [Int.cast_mul] using hne
  have h2 : (2 : ZMod paperPrime) ≠ 0 := left_ne_zero_of_mul h2y
  have hyne : (y₁ : ZMod paperPrime) ≠ 0 := right_ne_zero_of_mul h2y
  have hslope : eccDoubleSlope (5376 : ZMod paperPrime)
      (x₁ : ZMod paperPrime) (y₁ : ZMod paperPrime) = (lam : ZMod paperPrime) := by
    rw [eccDoubleSlope, div_eq_iff h2y]
    have h := zmod_eq_of_dvd qlam hlam
    simpa [Int.cast_mul, Int.cast_pow, Int.cast_add] using h.symm
  have hx3 : eccAddX (x₁ : ZMod paperPrime) (x₁ : ZMod paperPrime) (lam : ZMod paperPrime) =
      (x₃ : ZMod paperPrime) := by
    have h := zmod_eq_of_dvd qx hx
    simpa [eccAddX, Int.cast_pow, Int.cast_sub] using h
  have hy3 : eccAddY (x₁ : ZMod paperPrime) (y₁ : ZMod paperPrime)
      (x₃ : ZMod paperPrime) (lam : ZMod paperPrime) = (y₃ : ZMod paperPrime) := by
    have h := zmod_eq_of_dvd qy hy
    simpa [eccAddY, Int.cast_mul, Int.cast_sub] using h
  have hns₁ : (shortWeierstrassCurve (5376 : ZMod paperPrime) 2438).toAffine.Nonsingular
      (x₁ : ZMod paperPrime) (y₁ : ZMod paperPrime) :=
    (equation_iff_nonsingular (W := paperCurve.toAffine)).mp <| by
      rw [paperCurve, shortWeierstrassCurveZMod, shortWeierstrass_equation_iff]
      simpa [Int.cast_pow, Int.cast_mul, Int.cast_add] using zmod_eq_of_dvd q₁ h₁
  obtain ⟨hns, hsum⟩ := point_double_eq_formula
    (a := (5376 : ZMod paperPrime)) (b := (2438 : ZMod paperPrime)) h2 hns₁ hyne
  refine hsum.trans ?_
  change Point.some (W' := (shortWeierstrassCurve (5376 : ZMod paperPrime) 2438).toAffine) _ _ _ =
    Point.some (W' := (shortWeierstrassCurve (5376 : ZMod paperPrime) 2438).toAffine) _ _ _
  congr 1
  · rw [hslope, hx3]
  · rw [hslope, hx3, hy3]

/-! #### Certified binary powers `2^j • paperG` for `0 ≤ j ≤ 15` -/

private def paperG2 : paperCurve.toAffine.Point :=
  mkPaperPoint 29607 117509 (-210106276) (by unfold paperPrime; norm_num)

private def paperG4 : paperCurve.toAffine.Point :=
  mkPaperPoint 62946 21676 (-2020172542) (by unfold paperPrime; norm_num)

private def paperG8 : paperCurve.toAffine.Point :=
  mkPaperPoint 34735 4603 (-339459452) (by unfold paperPrime; norm_num)

private def paperG16 : paperCurve.toAffine.Point :=
  mkPaperPoint 8346 9944 (-4708462) (by unfold paperPrime; norm_num)

private def paperG32 : paperCurve.toAffine.Point :=
  mkPaperPoint 2564 1356 (-136630) (by unfold paperPrime; norm_num)

private def paperG64 : paperCurve.toAffine.Point :=
  mkPaperPoint 59464 73501 (-1703084285) (by unfold paperPrime; norm_num)

private def paperG128 : paperCurve.toAffine.Point :=
  mkPaperPoint 62662 9922 (-1992954842) (by unfold paperPrime; norm_num)

private def paperG256 : paperCurve.toAffine.Point :=
  mkPaperPoint 20688 12 (-71720822) (by unfold paperPrime; norm_num)

private def paperG512 : paperCurve.toAffine.Point :=
  mkPaperPoint 103636 99851 (-9015971597) (by unfold paperPrime; norm_num)

private def paperG1024 : paperCurve.toAffine.Point :=
  mkPaperPoint 110858 61860 (-11035305694) (by unfold paperPrime; norm_num)

private def paperG2048 : paperCurve.toAffine.Point :=
  mkPaperPoint 115122 18002 (-12358317322) (by unfold paperPrime; norm_num)

private def paperG4096 : paperCurve.toAffine.Point :=
  mkPaperPoint 42043 9544 (-601957961) (by unfold paperPrime; norm_num)

private def paperG8192 : paperCurve.toAffine.Point :=
  mkPaperPoint 465 115891 (107954) (by unfold paperPrime; norm_num)

private def paperG16384 : paperCurve.toAffine.Point :=
  mkPaperPoint 29837 36473 (-215144682) (by unfold paperPrime; norm_num)

private def paperG32768 : paperCurve.toAffine.Point :=
  mkPaperPoint 63254 26624 (-2049970590) (by unfold paperPrime; norm_num)

private lemma nsmul_two_paperG : (2 : ℕ) • paperG = paperG2 := by
  rw [two_nsmul]
  exact paperPoint_double_cert (lam := 86393) (inv := 59345)
    (qinv := 72927) (qlam := 106045) (qx := 60456) (qy := -19163)
    _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
    (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)

private lemma nsmul_4_paperG : (4 : ℕ) • paperG = paperG4 := by
  rw [show (4 : ℕ) • paperG = (2 : ℕ) • paperG + (2 : ℕ) • paperG by
    rw [← add_nsmul], nsmul_two_paperG]
  exact paperPoint_double_cert (lam := 49132) (inv := 5573)
    (qinv := 10609) (qlam := 72229) (qx := 19552) (qy := -13269)
    _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
    (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)

private lemma nsmul_8_paperG : (8 : ℕ) • paperG = paperG8 := by
  rw [show (8 : ℕ) • paperG = (4 : ℕ) • paperG + (4 : ℕ) • paperG by
    rw [← add_nsmul], nsmul_4_paperG]
  exact paperPoint_double_cert (lam := 41251) (inv := 50756)
    (qinv := 17823) (qlam := -81796) (qx := 13782) (qy := 9426)
    _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
    (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)

private lemma nsmul_16_paperG : (16 : ℕ) • paperG = paperG16 := by
  rw [show (16 : ℕ) • paperG = (8 : ℕ) • paperG + (8 : ℕ) • paperG by
    rw [← add_nsmul], nsmul_8_paperG]
  exact paperPoint_double_cert (lam := 112426) (inv := 63901)
    (qinv := 4765) (qlam := -20935) (qx := 102380) (qy := 24031)
    _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
    (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)

private lemma nsmul_32_paperG : (32 : ℕ) • paperG = paperG32 := by
  rw [show (32 : ℕ) • paperG = (16 : ℕ) • paperG + (16 : ℕ) • paperG by
    rw [← add_nsmul], nsmul_16_paperG]
  exact paperPoint_double_cert (lam := 102107) (inv := 121663)
    (qinv := 19599) (qlam := 14756) (qx := 84449) (qy := 4782)
    _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
    (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)

private lemma nsmul_64_paperG : (64 : ℕ) • paperG = paperG64 := by
  rw [show (64 : ℕ) • paperG = (32 : ℕ) • paperG + (32 : ℕ) • paperG by
    rw [← add_nsmul], nsmul_32_paperG]
  exact paperPoint_double_cert (lam := 83752) (inv := 110301)
    (qinv := 2423) (qlam := 1680) (qx := 56816) (qy := -38601)
    _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
    (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)

private lemma nsmul_128_paperG : (128 : ℕ) • paperG = paperG128 := by
  rw [show (128 : ℕ) • paperG = (64 : ℕ) • paperG + (64 : ℕ) • paperG by
    rw [← add_nsmul], nsmul_64_paperG]
  exact paperPoint_double_cert (lam := 26804) (inv := 32415)
    (qinv := 38597) (qlam := -54008) (qx := 5818) (qy := -695)
    _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
    (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)

private lemma nsmul_256_paperG : (256 : ℕ) • paperG = paperG256 := by
  rw [show (256 : ℕ) • paperG = (128 : ℕ) • paperG + (128 : ℕ) • paperG by
    rw [← add_nsmul], nsmul_128_paperG]
  exact paperPoint_double_cert (lam := 12483) (inv := 35157)
    (qinv := 5651) (qlam := -93408) (qx := 1261) (qy := 4244)
    _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
    (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)

private lemma nsmul_512_paperG : (512 : ℕ) • paperG = paperG512 := by
  rw [show (512 : ℕ) • paperG = (256 : ℕ) • paperG + (256 : ℕ) • paperG by
    rw [← add_nsmul], nsmul_256_paperG]
  exact paperPoint_double_cert (lam := 42511) (inv := 118313)
    (qinv := 23) (qlam := -10392) (qx := 14637) (qy := -28563)
    _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
    (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)

private lemma nsmul_1024_paperG : (1024 : ℕ) • paperG = paperG1024 := by
  rw [show (1024 : ℕ) • paperG = (512 : ℕ) • paperG + (512 : ℕ) • paperG by
    rw [← add_nsmul], nsmul_512_paperG]
  exact paperPoint_double_cert (lam := 62048) (inv := 112822)
    (qinv := 182499) (qlam := -160624) (qx := 31182) (qy := -3631)
    _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
    (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)

private lemma nsmul_2048_paperG : (2048 : ℕ) • paperG = paperG2048 := by
  rw [show (2048 : ℕ) • paperG = (1024 : ℕ) • paperG + (1024 : ℕ) • paperG by
    rw [← add_nsmul], nsmul_1024_paperG]
  exact paperPoint_double_cert (lam := 36752) (inv := 97639)
    (qinv := 97847) (qlam := -261804) (qx := 10938) (qy := -1270)
    _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
    (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)

private lemma nsmul_4096_paperG : (4096 : ℕ) • paperG = paperG4096 := by
  rw [show (4096 : ℕ) • paperG = (2048 : ℕ) • paperG + (2048 : ℕ) • paperG by
    rw [← add_nsmul], nsmul_2048_paperG]
  exact paperPoint_double_cert (lam := 98073) (inv := 23972)
    (qinv := 6991) (qlam := -293448) (qx := 77906) (qy := 58053)
    _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
    (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)

private lemma nsmul_8192_paperG : (8192 : ℕ) • paperG = paperG8192 := by
  rw [show (8192 : ℕ) • paperG = (4096 : ℕ) • paperG + (4096 : ℕ) • paperG by
    rw [← add_nsmul], nsmul_4096_paperG]
  exact paperPoint_double_cert (lam := 3195) (inv := 40249)
    (qinv := 6223) (qlam := -42459) (qx := 82) (qy := 1075)
    _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
    (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)

private lemma nsmul_16384_paperG : (16384 : ℕ) • paperG = paperG16384 := by
  rw [show (16384 : ℕ) • paperG = (8192 : ℕ) • paperG + (8192 : ℕ) • paperG by
    rw [← add_nsmul], nsmul_8192_paperG]
  exact paperPoint_double_cert (lam := 112473) (inv := 73632)
    (qinv := 138239) (qlam := 211155) (qx := 102466) (qy := -26760)
    _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
    (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)

private lemma nsmul_32768_paperG : (32768 : ℕ) • paperG = paperG32768 := by
  rw [show (32768 : ℕ) • paperG = (16384 : ℕ) • paperG + (16384 : ℕ) • paperG by
    rw [← add_nsmul], nsmul_16384_paperG]
  exact paperPoint_double_cert (lam := 68940) (inv := 66992)
    (qinv := 39583) (qlam := 19101) (qx := 38496) (qy := -18661)
    _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
    (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)

/-! #### Table 1 verification theorems: `y • G = P_B`, `k • G`, `addOrderOf G = 30847`, `k • P_B` -/

private lemma nsmul_36548_paperG : (36548 : ℕ) • paperG = paperPB := by
  let p68 := mkPaperPoint 57889 7829 (-1571350190) (by unfold paperPrime; norm_num)
  let p196 := mkPaperPoint 28794 33511 (-193362685) (by unfold paperPrime; norm_num)
  let p708 := mkPaperPoint 111147 28967 (-11121860392) (by unfold paperPrime; norm_num)
  let p1732 := mkPaperPoint 58584 50272 (-1628608006) (by unfold paperPrime; norm_num)
  let p3780 := mkPaperPoint 91150 51533 (-6134131157) (by unfold paperPrime; norm_num)
  have h68 : paperG4 + paperG64 = p68 :=
    paperPoint_add_cert (lam := 51786) (inv := 23649)
      (qinv := -667) (qlam := -1461) (qx := 21721) (qy := 2121)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h196 : p68 + paperG128 = p196 :=
    paperPoint_add_cert (lam := 94074) (inv := 110938)
      (qinv := 4289) (qlam := 3637) (qx := 71683) (qy := 22170)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h708 : p196 + paperG512 = p708 :=
    paperPoint_add_cert (lam := 55753) (inv := 43382)
      (qinv := 26299) (qlam := 33798) (qx := 25176) (qy := -37191)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h1732 : p708 + paperG1024 = p1732 :=
    paperPoint_add_cert (lam := 38333) (inv := 38874)
      (qinv := -91) (qlam := -90) (qx := 11900) (qy := 16320)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h3780 : p1732 + paperG2048 = p3780 :=
    paperPoint_add_cert (lam := 77094) (inv := 117035)
      (qinv := 53597) (qlam := 35306) (qx := 48140) (qy := -20337)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h36548 : p3780 + paperG32768 = paperPB :=
    paperPoint_add_cert (lam := 73444) (inv := 5563)
      (qinv := -1257) (qlam := -16595) (qx := 43690) (qy := 36138)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have hdecomp : (36548 : ℕ) = 4 + 64 + 128 + 512 + 1024 + 2048 + 32768 := by norm_num
  rw [hdecomp]
  simp only [add_nsmul, nsmul_4_paperG, nsmul_64_paperG, nsmul_128_paperG,
    nsmul_512_paperG, nsmul_1024_paperG, nsmul_2048_paperG, nsmul_32768_paperG]
  rw [h68, h196, h708, h1732, h3780, h36548]

/-- **Table 1 Public-Key Relation** (`main.tex:224`): Bob's listed public key
`P_B = (30402, 35513)` satisfies `P_B = y • G = 36548 • (2225, 75856)` on
`E_{123457}(5376, 2438)`. -/
theorem paperKeyRelation : eccPublicKey paperG 36548 = paperPB := by
  rw [eccPublicKey, show (36548 : ℤ) = ((36548 : ℕ) : ℤ) by rfl, natCast_zsmul]
  exact nsmul_36548_paperG

private lemma nsmul_23412_paperG : (23412 : ℕ) • paperG = paperC1 := by
  let p20 := mkPaperPoint 96802 123123 (-7347342117) (by unfold paperPrime; norm_num)
  let p52 := mkPaperPoint 31473 41396 (-252509191) (by unfold paperPrime; norm_num)
  let p116 := mkPaperPoint 7626 14788 (-3590878) (by unfold paperPrime; norm_num)
  let p372 := mkPaperPoint 78696 102299 (-3947601517) (by unfold paperPrime; norm_num)
  let p884 := mkPaperPoint 46769 24598 (-828623091) (by unfold paperPrime; norm_num)
  let p2932 := mkPaperPoint 72327 56135 (-3064661164) (by unfold paperPrime; norm_num)
  let p7028 := mkPaperPoint 120192 75163 (-14064027757) (by unfold paperPrime; norm_num)
  have h20 : paperG4 + paperG16 = p20 :=
    paperPoint_add_cert (lam := 27414) (inv := 100830)
      (qinv := -44593) (qlam := -12124) (qx := 6086) (qy := -7519)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h52 : p20 + paperG32 = p52 :=
    paperPoint_add_cert (lam := 89351) (inv := 38551)
      (qinv := -29427) (qlam := -68203) (qx := 64666) (qy := 47280)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h116 : p52 + paperG64 = p116 :=
    paperPoint_add_cert (lam := 99588) (inv := 122791)
      (qinv := 27840) (qlam := 22579) (qx := 80333) (qy := 19236)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h372 : p116 + paperG256 = p372 :=
    paperPoint_add_cert (lam := 8373) (inv := 123164)
      (qinv := 13031) (qlam := 886) (qx := 567) (qy := -4821)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h884 : p372 + paperG512 = p884 :=
    paperPoint_add_cert (lam := 101795) (inv := 103394)
      (qinv := 20887) (qlam := 20564) (qx := 83932) (qy := 26324)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h2932 : p884 + paperG2048 = p2932 :=
    paperPoint_add_cert (lam := 39853) (inv := 109694)
      (qinv := 60733) (qlam := 22065) (qx := 12863) (qy := -8251)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h7028 : p2932 + paperG4096 = p7028 :=
    paperPoint_add_cert (lam := 6675) (inv := 12234)
      (qinv := -3001) (qlam := -1637) (qx := 359) (qy := -2589)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h23412 : p7028 + paperG16384 = paperC1 :=
    paperPoint_add_cert (lam := 112185) (inv := 36964)
      (qinv := -27053) (qlam := -82105) (qx := 101940) (qy := 2340)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have hdecomp : (23412 : ℕ) = 4 + 16 + 32 + 64 + 256 + 512 + 2048 + 4096 + 16384 := by norm_num
  rw [hdecomp]
  simp only [add_nsmul, nsmul_4_paperG, nsmul_16_paperG, nsmul_32_paperG, nsmul_64_paperG,
    nsmul_256_paperG, nsmul_512_paperG, nsmul_2048_paperG, nsmul_4096_paperG, nsmul_16384_paperG]
  rw [h20, h52, h116, h372, h884, h2932, h7028, h23412]

/-- Exact ElGamal ciphertext component `k • G = (117616, 24017)` for Table 1's `k = 23412`. -/
theorem paperC1_eq : (23412 : ℤ) • paperG = paperC1 := by
  rw [show (23412 : ℤ) = ((23412 : ℕ) : ℤ) by rfl, natCast_zsmul]
  exact nsmul_23412_paperG

private lemma nsmul_30847_paperG : (30847 : ℕ) • paperG = 0 := by
  let p6 := mkPaperPoint 121283 22816 (-14450540961) (by unfold paperPrime; norm_num)
  let p14 := mkPaperPoint 72413 2289 (-3075631786) (by unfold paperPrime; norm_num)
  let p30 := mkPaperPoint 81642 51494 (-4407815626) (by unfold paperPrime; norm_num)
  let p62 := mkPaperPoint 35783 66168 (-371086237) (by unfold paperPrime; norm_num)
  let p126 := mkPaperPoint 54823 19133 (-1334665652) (by unfold paperPrime; norm_num)
  let p2174 := mkPaperPoint 40043 55779 (-520049296) (by unfold paperPrime; norm_num)
  let p6270 := mkPaperPoint 67880 23853 (-2533433437) (by unfold paperPrime; norm_num)
  let p14462 := mkPaperPoint 61154 98697 (-1852426621) (by unfold paperPrime; norm_num)
  let pNegG := mkPaperPoint 2225 47601 (-70966) (by unfold paperPrime; norm_num)
  have h6 : paperG2 + paperG4 = p6 :=
    paperPoint_add_cert (lam := 24730) (inv := 96169)
      (qinv := 25970) (qlam := 6679) (qx := 4952) (qy := -18365)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h14 : p6 + paperG8 = p14 :=
    paperPoint_add_cert (lam := 63750) (inv := 1542)
      (qinv := -1081) (qlam := -44691) (qx := 32917) (qy := 25235)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h30 : p14 + paperG16 = p30 :=
    paperPoint_add_cert (lam := 90062) (inv := 78134)
      (qinv := -40547) (qlam := -46737) (qx := 65699) (qy := -6733)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h62 : p30 + paperG32 = p62 :=
    paperPoint_add_cert (lam := 106887) (inv := 74240)
      (qinv := -47553) (qlam := -68464) (qx := 92540) (qy := 39703)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h126 : p62 + paperG64 = p126 :=
    paperPoint_add_cert (lam := 116534) (inv := 92495)
      (qinv := 17742) (qlam := 22353) (qx := 109998) (qy := -17973)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h2174 : p126 + paperG2048 = p2174 :=
    paperPoint_add_cert (lam := 80060) (inv := 475)
      (qinv := 232) (qlam := 39103) (qx := 51916) (qy := 9584)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h6270 : p2174 + paperG4096 = p6270 :=
    paperPoint_add_cert (lam := 83619) (inv := 86852)
      (qinv := 1407) (qlam := 1355) (qx := 56635) (qy := -18855)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h14462 : p6270 + paperG8192 = p14462 :=
    paperPoint_add_cert (lam := 54423) (inv := 106056)
      (qinv := -57913) (qlam := -29719) (qx := 23990) (qy := 2964)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h30846 : p14462 + paperG16384 = pNegG :=
    paperPoint_add_cert (lam := 44312) (inv := 60331)
      (qinv := -15304) (qlam := -11240) (qx := 15904) (qy := 21150)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h30846_eq : (30846 : ℕ) • paperG = pNegG := by
    have hdecomp : (30846 : ℕ) = 2 + 4 + 8 + 16 + 32 + 64 + 2048 + 4096 + 8192 + 16384 := by
      norm_num
    rw [hdecomp]
    simp only [add_nsmul, nsmul_two_paperG, nsmul_4_paperG, nsmul_8_paperG, nsmul_16_paperG,
      nsmul_32_paperG, nsmul_64_paperG, nsmul_2048_paperG, nsmul_4096_paperG,
      nsmul_8192_paperG, nsmul_16384_paperG]
    rw [h6, h14, h30, h62, h126, h2174, h6270, h14462, h30846]
  have hneg : pNegG = -paperG := by
    change Point.some _ _ _ = -Point.some _ _ _
    rw [Point.neg_some]
    congr 1
  rw [show (30847 : ℕ) = 30846 + 1 by norm_num, add_nsmul, one_nsmul, h30846_eq, hneg,
    neg_add_cancel]

private lemma nsmul_109_paperG_ne_zero : (109 : ℕ) • paperG ≠ 0 := by
  let p5 := mkPaperPoint 38852 42819 (-475020541) (by unfold paperPrime; norm_num)
  let p13 := mkPaperPoint 9157 115095 (-6112434) (by unfold paperPrime; norm_num)
  let p45 := mkPaperPoint 22368 110152 (-90552262) (by unfold paperPrime; norm_num)
  let p109 := mkPaperPoint 51008 49003 (-1074959757) (by unfold paperPrime; norm_num)
  have h5 : paperG + paperG4 = p5 :=
    paperPoint_add_cert (lam := 58872) (inv := 28245)
      (qinv := 13892) (qlam := 28956) (qx := 28073) (qy := -17467)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h13 : p5 + paperG8 = p13 :=
    paperPoint_add_cert (lam := 72878) (inv := 65222)
      (qinv := -2175) (qlam := -2430) (qx := 43020) (qy := 17528)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h45 : p13 + paperG32 = p45 :=
    paperPoint_add_cert (lam := 105348) (inv := 46177)
      (qinv := -2466) (qlam := -5625) (qx := 89895) (qy := -11275)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h109 : p45 + paperG64 = p109 :=
    paperPoint_add_cert (lam := 59115) (inv := 56174)
      (qinv := 16879) (qlam := 17763) (qx := 28305) (qy := -13715)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h109_eq : (109 : ℕ) • paperG = p109 := by
    have hdecomp : (109 : ℕ) = 1 + 4 + 8 + 32 + 64 := by norm_num
    rw [hdecomp]
    simp only [add_nsmul, one_nsmul, nsmul_4_paperG, nsmul_8_paperG, nsmul_32_paperG,
      nsmul_64_paperG]
    rw [h5, h13, h45, h109]
  rw [h109_eq]
  exact Point.some_ne_zero _

private lemma nsmul_283_paperG_ne_zero : (283 : ℕ) • paperG ≠ 0 := by
  let p3 := mkPaperPoint 90396 74604 (-5983136822) (by unfold paperPrime; norm_num)
  let p11 := mkPaperPoint 83988 24398 (-4798835842) (by unfold paperPrime; norm_num)
  let p27 := mkPaperPoint 111280 37947 (-11161829037) (by unfold paperPrime; norm_num)
  let p283 := mkPaperPoint 61569 12522 (-1890474851) (by unfold paperPrime; norm_num)
  have h3 : paperG + paperG2 = p3 :=
    paperPoint_add_cert (lam := 107367) (inv := 97780)
      (qinv := 21687) (qlam := 23813) (qx := 93373) (qy := -76681)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h11 : p3 + paperG8 = p11 :=
    paperPoint_add_cert (lam := 94766) (inv := 85957)
      (qinv := -38754) (qlam := -42725) (qx := 72741) (qy := 4918)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h27 : p11 + paperG16 = p27 :=
    paperPoint_add_cert (lam := 84629) (inv := 119189)
      (qinv := -73027) (qlam := -51852) (qx := 58011) (qy := -18709)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h283 : p27 + paperG256 = p283 :=
    paperPoint_add_cert (lam := 51613) (inv := 73090)
      (qinv := -53633) (qlam := -37873) (qx := 21576) (qy := 20782)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h283_eq : (283 : ℕ) • paperG = p283 := by
    have hdecomp : (283 : ℕ) = 1 + 2 + 8 + 16 + 256 := by norm_num
    rw [hdecomp]
    simp only [add_nsmul, one_nsmul, nsmul_two_paperG, nsmul_8_paperG, nsmul_16_paperG,
      nsmul_256_paperG]
    rw [h3, h11, h27, h283]
  rw [h283_eq]
  exact Point.some_ne_zero _

/-- Exact additive order of the Table 1 base point `G = (2225, 75856)` on
`E_{123457}(5376, 2438)`: `addOrderOf paperG = 30847 = 109 · 283`. -/
theorem paperG_addOrderOf : addOrderOf paperG = 30847 := by
  have hdvd : addOrderOf paperG ∣ 30847 := addOrderOf_dvd_of_nsmul_eq_zero nsmul_30847_paperG
  have hp109 : Nat.Prime 109 := by norm_num
  have hp283 : Nat.Prime 283 := by norm_num
  have hfac : (30847 : ℕ) = 109 * 283 := by norm_num
  rw [hfac] at hdvd
  rcases (Nat.dvd_mul.mp hdvd) with ⟨d₁, d₂, hd₁, hd₂, heq⟩
  rcases hp109.eq_one_or_self_of_dvd d₁ hd₁ with rfl | rfl <;>
  rcases hp283.eq_one_or_self_of_dvd d₂ hd₂ with rfl | rfl
  · exfalso
    have hord : addOrderOf paperG = 1 := by omega
    have h1 : paperG = 0 := by
      have := addOrderOf_nsmul_eq_zero paperG
      rwa [hord, one_nsmul] at this
    exact Point.some_ne_zero _ h1
  · exfalso
    have hord : addOrderOf paperG = 283 := by omega
    have h283 : (283 : ℕ) • paperG = 0 := by rw [← hord]; exact addOrderOf_nsmul_eq_zero paperG
    exact nsmul_283_paperG_ne_zero h283
  · exfalso
    have hord : addOrderOf paperG = 109 := by omega
    have h109 : (109 : ℕ) • paperG = 0 := by rw [← hord]; exact addOrderOf_nsmul_eq_zero paperG
    exact nsmul_109_paperG_ne_zero h109
  · omega

/-- Exact shared Diffie–Hellman secret `k • P_B = (64146, 22527)` for Table 1's
`y = 36548`, `k = 23412`. -/
theorem paperSharedSecret_eq : (23412 : ℤ) • paperPB = paperSharedSecret := by
  let p10 := mkPaperPoint 118603 69654 (-13513573461) (by unfold paperPrime; norm_num)
  let p42 := mkPaperPoint 36806 68596 (-403832142) (by unfold paperPrime; norm_num)
  let p1066 := mkPaperPoint 98961 123427 (-7850004718) (by unfold paperPrime; norm_num)
  let p3114 := mkPaperPoint 93441 35959 (-6608399542) (by unfold paperPrime; norm_num)
  let p11306 := mkPaperPoint 79459 38415 (-4063615968) (by unfold paperPrime; norm_num)
  have h10 : paperG2 + paperG8 = p10 :=
    paperPoint_add_cert (lam := 20827) (inv := 23088)
      (qinv := 959) (qlam := 866) (qx := 3512) (qy := -15015)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h42 : p10 + paperG32 = p42 :=
    paperPoint_add_cert (lam := 89463) (inv := 30806)
      (qinv := -28955) (qlam := -84087) (qx := 64828) (qy := 59273)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h1066 : p42 + paperG1024 = p1066 :=
    paperPoint_add_cert (lam := 8089) (inv := 98988)
      (qinv := 59375) (qlam := 4852) (qx := 528) (qy := -4074)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h3114 : p1066 + paperG2048 = p3114 :=
    paperPoint_add_cert (lam := 16624) (inv := 110203)
      (qinv := 14426) (qlam := 2177) (qx := 2236) (qy := 742)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h11306 : p3114 + paperG8192 = p11306 :=
    paperPoint_add_cert (lam := 7281) (inv := 26898)
      (qinv := -20257) (qlam := -5484) (qx := 428) (qy := 824)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h27690 : p11306 + paperG16384 = paperSharedSecret :=
    paperPoint_add_cert (lam := 84859) (inv := 25703)
      (qinv := -10331) (qlam := -34108) (qx := 58327) (qy := 10525)
      _ _ _ (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
      (by unfold paperPrime; norm_num) (by unfold paperPrime; norm_num)
  have h27690_eq : (27690 : ℕ) • paperG = paperSharedSecret := by
    have hdecomp : (27690 : ℕ) = 2 + 8 + 32 + 1024 + 2048 + 8192 + 16384 := by norm_num
    rw [hdecomp]
    simp only [add_nsmul, nsmul_two_paperG, nsmul_8_paperG, nsmul_32_paperG,
      nsmul_1024_paperG, nsmul_2048_paperG, nsmul_8192_paperG, nsmul_16384_paperG]
    rw [h10, h42, h1066, h3114, h11306, h27690]
  rw [show (23412 : ℤ) = ((23412 : ℕ) : ℤ) by rfl, natCast_zsmul, ← nsmul_36548_paperG,
    ← mul_nsmul, show (23412 * 36548 : ℕ) = 27738 * 30847 + 27690 by norm_num,
    add_nsmul, mul_nsmul', nsmul_30847_paperG, nsmul_zero, zero_add, h27690_eq]

/-- End-to-end Table 1 ECC ElGamal round-trip correctness for every message point `P_M` on
`E_{123457}(5376, 2438)` (joint non-vacuity witness for Eqs. (9)–(13) & Table 1). -/
theorem paper_eccDecrypt_eccEncrypt (P_M : paperCurve.toAffine.Point) :
    eccDecrypt 36548 (eccEncrypt paperG paperPB P_M 23412) = P_M := by
  rw [← paperKeyRelation]
  exact eccDecrypt_eccEncrypt paperG P_M 36548 23412

/-- Concrete counterexample on Table 1's own curve `E_{123457}(5376, 2438)` for the vertical
secant omission in Eq. (16) (`main.tex:180`): `paperG` and `-paperG` are distinct affine
points (`(2225, 75856) ≠ (2225, 47601)`), yet `paperG + (-paperG) = 0`. -/
theorem paperG_ne_neg_and_add_eq_zero :
    paperG ≠ -paperG ∧ paperG + (-paperG) = 0 := by
  refine ⟨?_, add_neg_cancel paperG⟩
  intro h
  have hy : (75856 : ZMod paperPrime) = (-75856 : ZMod paperPrime) := by
    have h' := congrArg (fun P ↦ P) h
    simp only [paperG, mkPaperPoint, Point.mk, Point.neg_some, Point.some.injEq] at h'
    simpa [paperCurve, shortWeierstrassCurveZMod, shortWeierstrassCurve] using h'.2
  have h2y : ((2 * 75856 : ℤ) : ZMod paperPrime) = 0 := by
    push_cast
    linear_combination hy
  exact zmod_ne_zero_of_mul_eq_one (u := 2 * 75856) (inv := 59345) 72927
    (by unfold paperPrime; norm_num) h2y

/-- Concrete counterexample on Table 1's own curve `E_{123457}(5376, 2438)` for the vertical
tangent omission in Eq. (16) (`main.tex:182`): `paperTwoTorsion = (42908, 0)` is a nonzero
affine point with `Y = 0` whose doubling is `0` (`Point.zero`), not an affine point. -/
theorem paperTwoTorsion_ne_zero_and_add_self :
    paperTwoTorsion ≠ 0 ∧ paperTwoTorsion + paperTwoTorsion = 0 := by
  refine ⟨Point.some_ne_zero _, ?_⟩
  exact point_double_of_Y_eq_zero _

end Papers.arxiv_2411_17643
