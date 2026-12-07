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

public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Montgomery
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2408_02826.Curves

import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# ECDSA Protocol, Completeness, Nonce-Reuse Key Recovery, and ROM Scheme (Sections 4.1–4.2, 6)

Formalizes the Elliptic Curve Digital Signature Algorithm (ECDSA) over prime fields as presented in
Sections 4.1–4.2 and Section 6 of Shaaban et al., *"Efficient ECC-based authentication scheme for
fog-based IoT environment"* (`arXiv:2408.02826`, `paper.md`,
lines 176–240, 346):

- **Domain parameters (`ECDSAParams`, Section 4.1)**: an elliptic `WeierstrassCurve (ZMod p)` with
  prime `p`, base point `G` of prime order `n`, and cofactor `h = |E(F_p)| / n` (proving
  `n ∣ |E(F_p)|`, `h * n = |E(F_p)|`, and `4 ∣ h` for odd-characteristic Montgomery curves).
- **Key generation (Section 4.2.1)**: private keys `d : (ZMod n)ˣ` (integers in `[1, n - 1]`)
  and public keys `Q = d • G`, proving `Q ≠ 0`, `addOrderOf Q = n`, injectivity, and uniqueness
  of discrete logarithms in `⟨G⟩ \ {0}`.
- **Signing & verification (Sections 4.2.2–4.2.3)**: `ecdsaSign` and `ecdsaVerify`, proving
  completeness (`ecdsa_verify_sign`), exact verification characterization
  (`ecdsa_verify_iff_exists_nonce`), and signature malleability `(r, s) ↔ (r, -s)`
  (`ecdsa_verify_neg_s`, `ecdsa_verify_publicKey_neg_s`).
- **Nonce-reuse private-key recovery (Section 6, line 346)**: closed-form recovery of both the
  ephemeral nonce `k` and private key `d` from two valid signatures sharing `k` on distinct
  digests `h₁ ≠ h₂`, sharpness under hash collisions `h₁ = h₂`, and generalized key extraction
  from any two verifying signatures sharing the same verification-point `x`-coordinate.
- **Random-oracle signature scheme (`Cslib.Crypto.Protocols.ROMSignature.Scheme`)**: instantiation
  with 2-nonce rejection-free signing, completeness (`toROMScheme_correct`), and an explicit
  1-query SUF-CMA malleability forger (`ecdsa_not_sufCma`).
-/

public section

namespace Papers.arxiv_2408_02826

/-! ### Section 4.1: ECDSA Domain Parameters -/

/-- ECDSA elliptic-curve domain parameters over the prime field `ZMod p` with prime-order
base point `G` of order `n` (Section 4.1, `paper.md:184-192`). -/
structure ECDSAParams (p n : ℕ) [Fact p.Prime] [Fact n.Prime] where
  /-- The underlying elliptic curve `E` over `F_p`. -/
  curve : WeierstrassCurve (ZMod p)
  /-- Non-singularity witness (`Δ ≠ 0`). -/
  isElliptic : curve.IsElliptic
  /-- The base point `G ∈ E(F_p)`. -/
  G : curve.toAffine.Point
  /-- The prime order `n = addOrderOf G`. -/
  orderG : addOrderOf G = n

namespace ECDSAParams

variable {p n : ℕ} [Fact p.Prime] [Fact n.Prime]

/-- Construct `ECDSAParams` from a canonical `MontgomeryCurve (ZMod p)` (Section 3 Eq. 3 &
Section 4, `paper.md:88, 117-121`). -/
noncomputable def ofMontgomery (M : MontgomeryCurve (ZMod p)) (hp2 : (2 : ZMod p) ≠ 0)
    (G : M.toWeierstrass.toAffine.Point) (hG : addOrderOf G = n) :
    ECDSAParams p n where
  curve := M.toWeierstrass
  isElliptic := M.isElliptic_toWeierstrass hp2
  G := G
  orderG := hG

/-- Underlying Weierstrass curve of `ECDSAParams.ofMontgomery`. -/
@[simp] theorem ofMontgomery_curve (M : MontgomeryCurve (ZMod p)) (hp2 : (2 : ZMod p) ≠ 0)
    (G : M.toWeierstrass.toAffine.Point) (hG : addOrderOf G = n) :
    (ofMontgomery M hp2 G hG).curve = M.toWeierstrass := by rfl

/-- The affine points of `params.curve` form a finite type over `ZMod p`. -/
theorem finite_points (params : ECDSAParams p n) :
    Finite params.curve.toAffine.Point := by
  have := params.isElliptic
  have hfin : Finite
      (Option { xy : ZMod p × ZMod p // params.curve.toAffine.Equation xy.1 xy.2 }) :=
    inferInstance
  exact @Finite.of_equiv _ _ hfin params.curve.toAffine.pointEquiv.symm

/-- The base point `G` is not the point at infinity. -/
theorem G_ne_zero (params : ECDSAParams p n) : params.G ≠ 0 := by
  intro h0
  have hord : addOrderOf params.G = 1 := by simp [h0]
  have hn1 : n = 1 := params.orderG.symm.trans hord
  exact (Fact.out : n.Prime).ne_one hn1

/-- By Lagrange's theorem, the prime subgroup order `n` divides `|E(F_p)|`
(Section 4.2.1, `paper.md:202`). -/
theorem order_dvd_card (params : ECDSAParams p n) :
    n ∣ Nat.card params.curve.toAffine.Point := by
  have := params.finite_points
  have h := addOrderOf_dvd_natCard params.G
  rwa [params.orderG] at h

/-- The cofactor `h = |E(F_p)| / n` (Section 4.1, `paper.md:191`). -/
noncomputable def cofactor (params : ECDSAParams p n) : ℕ :=
  Nat.card params.curve.toAffine.Point / n

/-- Exact cofactor identity `h * n = |E(F_p)|` (Section 4.1, `paper.md:191`). -/
theorem cofactor_mul_order (params : ECDSAParams p n) :
    params.cofactor * n = Nat.card params.curve.toAffine.Point :=
  Nat.div_mul_cancel params.order_dvd_card

/-- The cofactor is strictly positive. -/
theorem cofactor_pos (params : ECDSAParams p n) : 0 < params.cofactor := by
  have := params.finite_points
  have hpos : 0 < Nat.card params.curve.toAffine.Point := Nat.card_pos
  have hmul : 0 < params.cofactor * n := by rwa [params.cofactor_mul_order]
  exact Nat.pos_of_mul_pos_right hmul

/-- For a Montgomery curve over an odd prime field with odd prime subgroup order `n`, the cofactor
is divisible by `4` (consistent with `h = 8` for M-221, M-511, and Curve25519). -/
theorem four_dvd_cofactor_of_montgomery (M : MontgomeryCurve (ZMod p)) (hp2 : (2 : ZMod p) ≠ 0)
    (hchar : ringChar (ZMod p) ≠ 2) (hn2 : Odd n)
    (G : M.toWeierstrass.toAffine.Point) (hG : addOrderOf G = n) :
    4 ∣ (ofMontgomery M hp2 G hG).cofactor := by
  have hcardM : Nat.card M.Point = Nat.card M.toWeierstrass.toAffine.Point :=
    Nat.card_congr (M.toWeierstrassEquiv hp2)
  have hmul : (ofMontgomery M hp2 G hG).cofactor * n = Nat.card M.Point := by
    rw [hcardM]
    exact (ofMontgomery M hp2 G hG).cofactor_mul_order
  exact Papers.arxiv_2408_02826.four_dvd_cofactor_of_montgomery M hchar hmul.symm hn2

/-! ### Scalar Multiplication by `ZMod n` on `⟨G⟩` -/

/-- The `n`-th multiple of `G` is the point at infinity `0`. -/
theorem order_nsmul_G (params : ECDSAParams p n) : n • params.G = 0 := by
  have h := addOrderOf_nsmul_eq_zero params.G
  rwa [params.orderG] at h

/-- Scalar multiplication `a ↦ a.val • G` from `ZMod n` to `E(F_p)`. -/
def zmodSmul (params : ECDSAParams p n) (a : ZMod n) : params.curve.toAffine.Point :=
  a.val • params.G

/-- Scalar multiplication by `0 : ZMod n` yields the point at infinity `0`. -/
@[simp] theorem zmodSmul_zero (params : ECDSAParams p n) : params.zmodSmul 0 = 0 := by
  change (0 : ZMod n).val • params.G = 0
  simp

/-- Scalar multiplication by `1 : ZMod n` yields the base point `G`. -/
@[simp] theorem zmodSmul_one (params : ECDSAParams p n) : params.zmodSmul 1 = params.G := by
  have : Fact (1 < n) := ⟨(Fact.out : n.Prime).one_lt⟩
  simp [zmodSmul, ZMod.val_one]

/-- Natural scalar multiples depend only on the residue modulo `n`. -/
theorem nsmul_G_eq_zmodSmul (params : ECDSAParams p n) (m : ℕ) :
    m • params.G = params.zmodSmul (m : ZMod n) := by
  have hdiv : (m / n) * n + m % n = m := by
    rw [mul_comm]
    exact Nat.div_add_mod m n
  calc m • params.G
      = ((m / n) * n + m % n) • params.G := by rw [hdiv]
    _ = ((m / n) * n) • params.G + (m % n) • params.G := add_nsmul _ _ _
    _ = (m / n) • (n • params.G) + (m % n) • params.G := by rw [mul_nsmul']
    _ = 0 + (m % n) • params.G := by rw [params.order_nsmul_G, smul_zero]
    _ = params.zmodSmul (m : ZMod n) := by simp [zmodSmul, ZMod.val_natCast]

/-- Additivity of `zmodSmul`. -/
theorem zmodSmul_add (params : ECDSAParams p n) (a b : ZMod n) :
    params.zmodSmul (a + b) = params.zmodSmul a + params.zmodSmul b := by
  have h1 : (a.val + b.val) • params.G = params.zmodSmul ((a.val + b.val : ℕ) : ZMod n) :=
    params.nsmul_G_eq_zmodSmul (a.val + b.val)
  rw [add_nsmul] at h1
  simpa [zmodSmul, Nat.cast_add, ZMod.natCast_zmod_val] using h1.symm

/-- Associativity of scalar multiplication in `⟨G⟩`. -/
theorem nsmul_zmodSmul (params : ECDSAParams p n) (a b : ZMod n) :
    a.val • params.zmodSmul b = params.zmodSmul (a * b) := by
  have h1 : (a.val * b.val) • params.G = params.zmodSmul ((a.val * b.val : ℕ) : ZMod n) :=
    params.nsmul_G_eq_zmodSmul (a.val * b.val)
  rw [mul_comm a.val b.val, mul_nsmul] at h1
  simpa [zmodSmul, Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm b a] using h1

/-- Negation compatibility of `zmodSmul`. -/
theorem zmodSmul_neg (params : ECDSAParams p n) (a : ZMod n) :
    params.zmodSmul (-a) = -params.zmodSmul a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← params.zmodSmul_add, neg_add_cancel, params.zmodSmul_zero]

/-- `a • G = 0` if and only if `a = 0` in `ZMod n`. -/
theorem zmodSmul_eq_zero_iff (params : ECDSAParams p n) (a : ZMod n) :
    params.zmodSmul a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hdvd : n ∣ a.val := by
      have h0 := addOrderOf_dvd_of_nsmul_eq_zero h
      rwa [params.orderG] at h0
    have hlt : a.val < n := a.val_lt
    have h0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact (ZMod.val_eq_zero a).mp h0
  · rintro rfl
    exact params.zmodSmul_zero

/-- `zmodSmul` is injective on `ZMod n`. -/
theorem zmodSmul_injective (params : ECDSAParams p n) :
    Function.Injective params.zmodSmul := by
  intro a b h
  have hsub : params.zmodSmul (a - b) = 0 := by
    rw [sub_eq_add_neg, params.zmodSmul_add, params.zmodSmul_neg, h, add_neg_cancel]
  exact sub_eq_zero.mp ((params.zmodSmul_eq_zero_iff (a - b)).mp hsub)

/-- Every nonzero multiple `a • G` has exact prime order `n`. -/
theorem addOrderOf_zmodSmul_of_ne_zero (params : ECDSAParams p n) {a : ZMod n} (ha : a ≠ 0) :
    addOrderOf (params.zmodSmul a) = n := by
  have hn : n • params.zmodSmul a = 0 := by
    rw [zmodSmul, ← mul_nsmul, mul_comm, mul_nsmul, params.order_nsmul_G, nsmul_zero]
  have hdvd : addOrderOf (params.zmodSmul a) ∣ n := addOrderOf_dvd_of_nsmul_eq_zero hn
  rcases (Fact.out : n.Prime).eq_one_or_self_of_dvd _ hdvd with h1 | hself
  · have hzero : params.zmodSmul a = 0 := by
      have hord := addOrderOf_nsmul_eq_zero (params.zmodSmul a)
      rwa [h1, one_nsmul] at hord
    exact absurd ((params.zmodSmul_eq_zero_iff a).mp hzero) ha
  · exact hself

/-! ### Section 4.2.1: ECDSA Key Generation -/

/-- ECDSA public key `Q = d • G` corresponding to private key `d ∈ (ZMod n)ˣ`
(Section 4.2.1, `paper.md:204-207`). -/
def publicKey (params : ECDSAParams p n) (d : (ZMod n)ˣ) : params.curve.toAffine.Point :=
  params.zmodSmul d.val

/-- Every ECDSA public key is nonzero (not the point at infinity). -/
theorem publicKey_ne_zero (params : ECDSAParams p n) (d : (ZMod n)ˣ) :
    params.publicKey d ≠ 0 := by
  intro h
  exact d.ne_zero ((params.zmodSmul_eq_zero_iff d.val).mp h)

/-- Every ECDSA public key has exact order `n`. -/
theorem addOrderOf_publicKey (params : ECDSAParams p n) (d : (ZMod n)ˣ) :
    addOrderOf (params.publicKey d) = n :=
  params.addOrderOf_zmodSmul_of_ne_zero d.ne_zero

/-- Every ECDSA public key is killed by `n`. -/
theorem order_nsmul_publicKey (params : ECDSAParams p n) (d : (ZMod n)ˣ) :
    n • params.publicKey d = 0 := by
  have h := addOrderOf_nsmul_eq_zero (params.publicKey d)
  rwa [params.addOrderOf_publicKey d] at h

/-- Distinct private keys generate distinct public keys. -/
theorem publicKey_injective (params : ECDSAParams p n) :
    Function.Injective params.publicKey := by
  intro d₁ d₂ h
  exact Units.ext (params.zmodSmul_injective h)

/-- Well-posedness of ECDLP on `⟨G⟩ \ {0}`: every nonzero point `Q ∈ AddSubgroup.zmultiples G`
has a unique private key `d ∈ (ZMod n)ˣ` with `Q = d • G`. -/
theorem existsUnique_privateKey_of_mem_zmultiples (params : ECDSAParams p n)
    {Q : params.curve.toAffine.Point} (hmem : Q ∈ AddSubgroup.zmultiples params.G) (hQ : Q ≠ 0) :
    ∃! d : (ZMod n)ˣ, params.publicKey d = Q := by
  obtain ⟨k, rfl⟩ := hmem
  let a : ZMod n := (k : ZMod n)
  have hka : k • params.G = params.zmodSmul a := by
    have hnonneg : 0 ≤ k % (n : ℤ) :=
      Int.emod_nonneg k (by exact_mod_cast (Fact.out : n.Prime).ne_zero)
    have hlt : k % (n : ℤ) < n :=
      Int.emod_lt_of_pos k (by exact_mod_cast (Fact.out : n.Prime).pos)
    let r : ℕ := (k % (n : ℤ)).toNat
    have hr_int : (r : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg hnonneg
    have hr_lt : r < n := by omega
    have hr_cast : (r : ZMod n) = a := by
      have hdiv : k = (n : ℤ) * (k / (n : ℤ)) + (r : ℤ) := by
        rw [hr_int]
        exact (Int.mul_ediv_add_emod k (n : ℤ)).symm
      have hcast := congrArg (Int.cast (R := ZMod n)) hdiv
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        zero_add] at hcast
      exact hcast.symm
    have hval : a.val = r := by
      rw [← hr_cast, ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt]
    have hdiv : k = (k / (n : ℤ)) * (n : ℤ) + (r : ℤ) := by
      rw [hr_int, mul_comm]
      exact (Int.mul_ediv_add_emod k (n : ℤ)).symm
    have hnz : ((n : ℤ)) • params.G = 0 := by
      rw [natCast_zsmul, params.order_nsmul_G]
    calc k • params.G
        = ((k / (n : ℤ)) * (n : ℤ) + (r : ℤ)) • params.G := by rw [← hdiv]
      _ = ((k / (n : ℤ)) * (n : ℤ)) • params.G + (r : ℤ) • params.G := add_zsmul _ _ _
      _ = (k / (n : ℤ)) • ((n : ℤ) • params.G) + (r : ℤ) • params.G := by rw [mul_zsmul]
      _ = 0 + r • params.G := by rw [hnz, smul_zero, natCast_zsmul]
      _ = params.zmodSmul a := by rw [zero_add, ← hval]; rfl
  have ha0 : a ≠ 0 := by
    intro h0
    apply hQ
    change k • params.G = 0
    rw [hka, h0, params.zmodSmul_zero]
  refine ⟨Units.mk0 a ha0, ?_, ?_⟩
  · simpa [publicKey] using hka.symm
  · intro d' hd'
    exact params.publicKey_injective (hd'.trans (by simpa [publicKey] using hka))

/-! ### Affine `x`-Coordinate Extraction -/

/-- Extracts the affine `x`-coordinate of a point on a Weierstrass curve (`none` at infinity). -/
def pointX {R : Type*} [CommRing R] {W : WeierstrassCurve R} : W.toAffine.Point → Option R
  | .zero => none
  | .some x _ _ => some x

/-- `pointX` of the point at infinity is `none`. -/
@[simp] theorem pointX_zero {R : Type*} [CommRing R] {W : WeierstrassCurve R} :
    pointX (0 : W.toAffine.Point) = none := by rfl

/-- `pointX` of an affine point `.some x y h` is `some x`. -/
@[simp] theorem pointX_some {R : Type*} [CommRing R] {W : WeierstrassCurve R} {x y : R}
    (h : W.toAffine.Nonsingular x y) :
    pointX (WeierstrassCurve.Affine.Point.some x y h) = some x := by rfl

/-- Negation preserves `pointX` on every Weierstrass curve. -/
@[simp] theorem pointX_neg {R : Type*} [CommRing R] {W : WeierstrassCurve R}
    (P : W.toAffine.Point) : pointX (-P) = pointX P := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    rfl

/-- Two affine points on a Weierstrass curve over a field share the same `x`-coordinate if and
only if they are equal or negatives of each other. -/
theorem pointX_eq_some_iff_eq_or_eq_neg {F : Type*} [Field F] {W : WeierstrassCurve F}
    {P Q : W.toAffine.Point} {x : F} (hP : pointX P = some x) (hQ : pointX Q = some x) :
    P = Q ∨ P = -Q := by
  cases P with
  | zero => simp [pointX] at hP
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => simp [pointX] at hQ
    | some x₂ y₂ h₂ =>
      simp only [pointX_some, Option.some.injEq] at hP hQ
      exact WeierstrassCurve.Affine.Point.X_eq_iff.mp (hP.trans hQ.symm)

/-- Extracts the affine `x`-coordinate reduced modulo `n` (`x₁ mod n` in Sections 4.2.2–4.2.3). -/
def pointXModN (params : ECDSAParams p n) (P : params.curve.toAffine.Point) : Option (ZMod n) :=
  (pointX P).map fun x => (x.val : ZMod n)

/-- `pointXModN` of an affine point `.some x y h` is `some (x.val : ZMod n)`. -/
@[simp] theorem pointXModN_some (params : ECDSAParams p n) {x y : ZMod p}
    (h : params.curve.toAffine.Nonsingular x y) :
    params.pointXModN (WeierstrassCurve.Affine.Point.some x y h) = some (x.val : ZMod n) := by rfl

/-- Negation preserves `pointXModN`. -/
@[simp] theorem pointXModN_neg (params : ECDSAParams p n) (P : params.curve.toAffine.Point) :
    params.pointXModN (-P) = params.pointXModN P := by
  change (pointX (-P)).map (fun x => (x.val : ZMod n)) = params.pointXModN P
  rw [pointX_neg]
  rfl

/-- The `r`-component `x₁ mod n` associated with a nonzero ephemeral nonce `k : (ZMod n)ˣ`
(Section 4.2.2, `paper.md:218-220`). -/
def nonceR (params : ECDSAParams p n) (k : (ZMod n)ˣ) : ZMod n :=
  match params.pointXModN (params.zmodSmul k.val) with
  | none => 0
  | some r => r

/-- For every `k : (ZMod n)ˣ`, `k • G` is affine and its reduced `x`-coordinate equals
`some (params.nonceR k)`. -/
theorem pointXModN_zmodSmul_unit (params : ECDSAParams p n) (k : (ZMod n)ˣ) :
    params.pointXModN (params.zmodSmul k.val) = some (params.nonceR k) := by
  have hne : params.zmodSmul k.val ≠ 0 := fun h =>
    k.ne_zero ((params.zmodSmul_eq_zero_iff k.val).mp h)
  unfold nonceR pointXModN
  cases hP : params.zmodSmul k.val with
  | zero => exact absurd hP hne
  | some x y h => rfl

/-! ### Sections 4.2.2 & 4.2.3: ECDSA Signing and Verification -/

/-- ECDSA signature generation (Section 4.2.2, `paper.md:216-224`): given private key `d`,
message digest `h = H(M) mod n`, and ephemeral nonce `k ∈ (ZMod n)ˣ`, outputs `some (r, s)` when
`r ≠ 0` and `s ≠ 0`, or `none` (signalling retry of `k`) otherwise. -/
def ecdsaSign (params : ECDSAParams p n) (d : (ZMod n)ˣ) (h : ZMod n) (k : (ZMod n)ˣ) :
    Option (ZMod n × ZMod n) :=
  if params.nonceR k = 0 ∨ k.val⁻¹ * (h + d.val * params.nonceR k) = 0 then
    none
  else
    some (params.nonceR k, k.val⁻¹ * (h + d.val * params.nonceR k))

/-- ECDSA signature verification (Section 4.2.3, `paper.md:230-239`): given public key `Q`,
message digest `h = H(M) mod n`, and candidate signature `(r, s)`, checks `r ≠ 0`, `s ≠ 0`,
computes `w = s⁻¹`, `u₁ = h * w`, `u₂ = r * w`, `X = u₁ • G + u₂ • Q`, and accepts iff `X` is
affine with `x(X) mod n = r`. -/
def ecdsaVerify (params : ECDSAParams p n) (Q : params.curve.toAffine.Point) (h : ZMod n)
    (sig : ZMod n × ZMod n) : Bool :=
  if sig.1 = 0 ∨ sig.2 = 0 then
    false
  else
    match params.pointXModN (params.zmodSmul (h * sig.2⁻¹) + (sig.1 * sig.2⁻¹).val • Q) with
    | none => false
    | some v => decide (v = sig.1)

/-- Exact characterization of when `ecdsaSign` succeeds and its output components. -/
theorem ecdsaSign_eq_some_iff (params : ECDSAParams p n) (d : (ZMod n)ˣ) (h : ZMod n)
    (k : (ZMod n)ˣ) (r s : ZMod n) :
    params.ecdsaSign d h k = some (r, s) ↔
      r = params.nonceR k ∧ s = k.val⁻¹ * (h + d.val * r) ∧ r ≠ 0 ∧ s ≠ 0 := by
  unfold ecdsaSign
  constructor
  · intro hsign
    by_cases hbad : params.nonceR k = 0 ∨ k.val⁻¹ * (h + d.val * params.nonceR k) = 0
    · simp only [hbad, ↓reduceIte] at hsign
      cases hsign
    · simp only [hbad, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsign
      push Not at hbad
      obtain ⟨rfl, rfl⟩ := hsign
      exact ⟨rfl, rfl, hbad.1, hbad.2⟩
  · rintro ⟨rfl, rfl, hr, hs⟩
    have hnot : ¬ (params.nonceR k = 0 ∨ k.val⁻¹ * (h + d.val * params.nonceR k) = 0) :=
      not_or.mpr ⟨hr, hs⟩
    simp only [hnot, ↓reduceIte]

/-- Core ECDSA verification algebraic identity: for `Q = d • G`, `s = k⁻¹ (h + d r) ≠ 0`,
`w = s⁻¹`, we have `(h w) • G + (r w) • Q = k • G`. -/
theorem ecdsa_verification_point_eq (params : ECDSAParams p n) (d : (ZMod n)ˣ) (h : ZMod n)
    (k : (ZMod n)ˣ) (r : ZMod n) (hs : k.val⁻¹ * (h + d.val * r) ≠ 0) :
    let s := k.val⁻¹ * (h + d.val * r)
    let w := s⁻¹
    params.zmodSmul (h * w) + (r * w).val • params.publicKey d = params.zmodSmul k.val := by
  intro s w
  rw [publicKey, params.nsmul_zmodSmul, ← params.zmodSmul_add]
  congr 1
  have hhd0 : h + d.val * r ≠ 0 := by
    intro h0
    apply hs
    rw [h0, mul_zero]
  have hw : w = k.val * (h + d.val * r)⁻¹ := by
    simp only [w, s, mul_inv_rev, inv_inv]
    ring
  rw [hw]
  calc h * (k.val * (h + d.val * r)⁻¹) + r * (k.val * (h + d.val * r)⁻¹) * d.val
      = k.val * ((h + d.val * r) * (h + d.val * r)⁻¹) := by ring
    _ = k.val * 1 := by rw [mul_inv_cancel₀ hhd0]
    _ = k.val := mul_one _

/-- **ECDSA Completeness Theorem** (Sections 4.2.1–4.2.3, `paper.md:198-239`): every signature
produced by `ecdsaSign` under private key `d` verifies under `publicKey d`. -/
theorem ecdsa_verify_sign (params : ECDSAParams p n) (d : (ZMod n)ˣ) (h : ZMod n)
    (k : (ZMod n)ˣ) {σ : ZMod n × ZMod n} (hsign : params.ecdsaSign d h k = some σ) :
    params.ecdsaVerify (params.publicKey d) h σ = true := by
  rcases σ with ⟨r, s⟩
  obtain ⟨rfl, rfl, hr, hs⟩ := (params.ecdsaSign_eq_some_iff d h k r s).mp hsign
  have hnot : ¬ (params.nonceR k = 0 ∨ k.val⁻¹ * (h + d.val * params.nonceR k) = 0) :=
    not_or.mpr ⟨hr, hs⟩
  unfold ecdsaVerify
  simp only [hnot, ↓reduceIte]
  rw [params.ecdsa_verification_point_eq d h k (params.nonceR k) hs,
    params.pointXModN_zmodSmul_unit k]
  simp

/-- Exact algebraic characterization of verifying signatures under `Q = publicKey d`. -/
theorem ecdsa_verify_iff_exists_nonce (params : ECDSAParams p n) (d : (ZMod n)ˣ) (h : ZMod n)
    (r s : ZMod n) :
    params.ecdsaVerify (params.publicKey d) h (r, s) = true ↔
      r ≠ 0 ∧ s ≠ 0 ∧ ∃ k : (ZMod n)ˣ, s = k.val⁻¹ * (h + d.val * r) ∧ params.nonceR k = r := by
  constructor
  · intro hv
    unfold ecdsaVerify at hv
    by_cases hbad : r = 0 ∨ s = 0
    · simp only [hbad, ↓reduceIte] at hv
      cases hv
    · simp only [hbad, ↓reduceIte] at hv
      push Not at hbad
      obtain ⟨hr, hs⟩ := hbad
      have hcomb : params.zmodSmul (h * s⁻¹) + (r * s⁻¹).val • params.publicKey d =
          params.zmodSmul (s⁻¹ * (h + d.val * r)) := by
        rw [publicKey, params.nsmul_zmodSmul, ← params.zmodSmul_add]
        congr 1; ring
      rw [hcomb] at hv
      have hk0 : s⁻¹ * (h + d.val * r) ≠ 0 := by
        intro h0
        rw [h0, params.zmodSmul_zero] at hv
        simp [pointXModN] at hv
      let k : (ZMod n)ˣ := Units.mk0 (s⁻¹ * (h + d.val * r)) hk0
      have hX : params.pointXModN (params.zmodSmul (s⁻¹ * (h + d.val * r))) =
          some (params.nonceR k) := params.pointXModN_zmodSmul_unit k
      rw [hX] at hv
      simp only [decide_eq_true_eq] at hv
      refine ⟨hr, hs, k, ?_, hv⟩
      have hks : k.val * s = h + d.val * r := by
        change (s⁻¹ * (h + d.val * r)) * s = h + d.val * r
        rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
      calc s = k.val⁻¹ * (k.val * s) := by rw [← mul_assoc, inv_mul_cancel₀ k.ne_zero, one_mul]
        _ = k.val⁻¹ * (h + d.val * r) := by rw [hks]
  · rintro ⟨hr, hs, k, rfl, hnr⟩
    have hsign : params.ecdsaSign d h k = some (r, k.val⁻¹ * (h + d.val * r)) :=
      (params.ecdsaSign_eq_some_iff d h k r _).mpr ⟨hnr.symm, rfl, hr, hs⟩
    exact params.ecdsa_verify_sign d h k hsign

/-- **ECDSA Signature Malleability**: for any `n`-torsion public key `Q` (in particular every
valid public key `Q = publicKey d`), `(r, -s)` verifies if and only if `(r, s)` verifies. -/
theorem ecdsa_verify_neg_s (params : ECDSAParams p n) {Q : params.curve.toAffine.Point}
    (hQ : n • Q = 0) (h r s : ZMod n) :
    params.ecdsaVerify Q h (r, -s) = params.ecdsaVerify Q h (r, s) := by
  unfold ecdsaVerify
  simp only [neg_eq_zero]
  split_ifs with hbad
  · rfl
  · have hnegQ : params.zmodSmul (h * (-s)⁻¹) + (r * (-s)⁻¹).val • Q =
        -(params.zmodSmul (h * s⁻¹) + (r * s⁻¹).val • Q) := by
      have h1 : params.zmodSmul (h * (-s)⁻¹) = -params.zmodSmul (h * s⁻¹) := by
        rw [inv_neg, mul_neg, params.zmodSmul_neg]
      have h2 : (r * (-s)⁻¹).val • Q = -((r * s⁻¹).val • Q) := by
        rw [inv_neg, mul_neg]
        by_cases hu : r * s⁻¹ = 0
        · simp [hu]
        · apply eq_neg_of_add_eq_zero_left
          rw [← add_nsmul]
          have hadd : (-(r * s⁻¹) + (r * s⁻¹)).val =
              ((-(r * s⁻¹)).val + (r * s⁻¹).val) % n := ZMod.val_add _ _
          rw [neg_add_cancel, ZMod.val_zero] at hadd
          have hpos : 0 < (r * s⁻¹).val :=
            Nat.pos_of_ne_zero fun h0 => hu ((ZMod.val_eq_zero _).mp h0)
          have hlt₁ : (-(r * s⁻¹)).val < n := (-(r * s⁻¹)).val_lt
          have hlt₂ : (r * s⁻¹).val < n := (r * s⁻¹).val_lt
          have hdvd : n ∣ (-(r * s⁻¹)).val + (r * s⁻¹).val := Nat.dvd_of_mod_eq_zero hadd.symm
          obtain ⟨q, hq⟩ := hdvd
          have hq1 : q = 1 := by nlinarith
          have hsum : (-(r * s⁻¹)).val + (r * s⁻¹).val = n := by rw [hq, hq1, mul_one]
          rw [hsum, hQ]
      rw [h1, h2, neg_add]
    rw [hnegQ, params.pointXModN_neg]

/-- Signature malleability specialized to any generated public key `publicKey d`. -/
theorem ecdsa_verify_publicKey_neg_s (params : ECDSAParams p n) (d : (ZMod n)ˣ)
    (h r s : ZMod n) :
    params.ecdsaVerify (params.publicKey d) h (r, -s) =
      params.ecdsaVerify (params.publicKey d) h (r, s) :=
  params.ecdsa_verify_neg_s (params.order_nsmul_publicKey d) h r s

/-! ### Section 6 (line 346): Nonce-Reuse Private-Key Recovery and Generalized Extraction -/

/-- **Nonce-Reuse Ephemeral Nonce Recovery** (Section 6, `paper.md:346`): if the same ephemeral
nonce `k` is reused to sign two messages with distinct hashes `h₁ ≠ h₂` in `ZMod n`, then
`r₁ = r₂ ≠ 0`, `s₁ ≠ s₂`, and `k = (h₁ - h₂) * (s₁ - s₂)⁻¹` in `ZMod n`. -/
theorem ecdsa_nonce_reuse_recover_nonce (params : ECDSAParams p n) (d k : (ZMod n)ˣ)
    {h₁ h₂ r₁ s₁ r₂ s₂ : ZMod n}
    (hsig₁ : params.ecdsaSign d h₁ k = some (r₁, s₁))
    (hsig₂ : params.ecdsaSign d h₂ k = some (r₂, s₂))
    (hh : h₁ ≠ h₂) :
    r₁ = r₂ ∧ r₁ ≠ 0 ∧ s₁ ≠ s₂ ∧ k.val = (h₁ - h₂) * (s₁ - s₂)⁻¹ := by
  obtain ⟨rfl, rfl, hr₁, _⟩ := (params.ecdsaSign_eq_some_iff d h₁ k r₁ s₁).mp hsig₁
  obtain ⟨rfl, rfl, _, _⟩ := (params.ecdsaSign_eq_some_iff d h₂ k r₂ s₂).mp hsig₂
  have hdiff : k.val⁻¹ * (h₁ + d.val * params.nonceR k) -
      k.val⁻¹ * (h₂ + d.val * params.nonceR k) = k.val⁻¹ * (h₁ - h₂) := by ring
  have hsne : k.val⁻¹ * (h₁ + d.val * params.nonceR k) ≠
      k.val⁻¹ * (h₂ + d.val * params.nonceR k) := by
    intro heq
    have hz : k.val⁻¹ * (h₁ - h₂) = 0 := by rw [← hdiff, heq, sub_self]
    have h12 : h₁ - h₂ = 0 := (mul_eq_zero.mp hz).resolve_left (inv_ne_zero k.ne_zero)
    exact hh (sub_eq_zero.mp h12)
  refine ⟨rfl, hr₁, hsne, ?_⟩
  rw [hdiff, mul_inv_rev, inv_inv]
  have hh0 : h₁ - h₂ ≠ 0 := sub_ne_zero.mpr hh
  calc k.val = (h₁ - h₂) * (h₁ - h₂)⁻¹ * k.val := by rw [mul_inv_cancel₀ hh0, one_mul]
    _ = (h₁ - h₂) * ((h₁ - h₂)⁻¹ * k.val) := by ring

/-- **Nonce-Reuse Private-Key Recovery Theorem** (Section 6, `paper.md:346`): if the same
ephemeral nonce `k` is reused to sign two messages with distinct hashes `h₁ ≠ h₂` in `ZMod n`,
the signer's long-term private key `d` is recovered directly as
`d = (s₂ * h₁ - s₁ * h₂) * (r₁ * (s₁ - s₂))⁻¹`. -/
theorem ecdsa_nonce_reuse_recover_privateKey (params : ECDSAParams p n) (d k : (ZMod n)ˣ)
    {h₁ h₂ r₁ s₁ r₂ s₂ : ZMod n}
    (hsig₁ : params.ecdsaSign d h₁ k = some (r₁, s₁))
    (hsig₂ : params.ecdsaSign d h₂ k = some (r₂, s₂))
    (hh : h₁ ≠ h₂) :
    d.val = (s₂ * h₁ - s₁ * h₂) * (r₁ * (s₁ - s₂))⁻¹ := by
  obtain ⟨hr_eq, hr₁, hsne, _⟩ :=
    params.ecdsa_nonce_reuse_recover_nonce d k hsig₁ hsig₂ hh
  obtain ⟨rfl, hs₁, _, _⟩ := (params.ecdsaSign_eq_some_iff d h₁ k r₁ s₁).mp hsig₁
  obtain ⟨hr₂, hs₂, _, _⟩ := (params.ecdsaSign_eq_some_iff d h₂ k r₂ s₂).mp hsig₂
  have hks₁ : k.val * s₁ = h₁ + d.val * params.nonceR k := by
    rw [hs₁, ← mul_assoc, mul_inv_cancel₀ k.ne_zero, one_mul]
  have hks₂ : k.val * s₂ = h₂ + d.val * params.nonceR k := by
    rw [hs₂, hr₂, ← mul_assoc, mul_inv_cancel₀ k.ne_zero, one_mul]
  have hlin : d.val * (params.nonceR k * (s₁ - s₂)) = s₂ * h₁ - s₁ * h₂ := by
    have hmul : s₂ * (k.val * s₁) - s₁ * (k.val * s₂) = 0 := by ring
    rw [hks₁, hks₂] at hmul
    linear_combination -hmul
  have hden : params.nonceR k * (s₁ - s₂) ≠ 0 :=
    mul_ne_zero hr₁ (sub_ne_zero.mpr hsne)
  calc d.val = d.val * (params.nonceR k * (s₁ - s₂)) * (params.nonceR k * (s₁ - s₂))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hden, mul_one]
    _ = (s₂ * h₁ - s₁ * h₂) * (params.nonceR k * (s₁ - s₂))⁻¹ := by rw [hlin]

/-- Sharpness of `h₁ ≠ h₂` in nonce-reuse recovery: if two messages collide modulo `n`
(`h₁ = h₂`), reusing `k` yields identical signatures. -/
theorem ecdsa_nonce_reuse_hash_collision_eq (params : ECDSAParams p n) (d k : (ZMod n)ˣ)
    {h₁ h₂ : ZMod n} (hh : h₁ = h₂) :
    params.ecdsaSign d h₁ k = params.ecdsaSign d h₂ k := by
  subst hh
  exact Eq.refl (params.ecdsaSign d h₁ k)

/-- **Generalized Same-Point Forging Key Extraction**: given ANY two verifying ECDSA signatures
`(r, s₁)` for `h₁` and `(r, s₂)` for `h₂` (`h₁ ≠ h₂`) under `Q = publicKey d` whose verification
points share the same affine `x`-coordinate in `ZMod p`, the private key `d` is extracted by one
of two closed-form formulas (corresponding to equal or opposite `y`-coordinates). -/
theorem ecdsa_same_point_extract_key (params : ECDSAParams p n) (d : (ZMod n)ˣ)
    {h₁ h₂ r s₁ s₂ : ZMod n} {x : ZMod p}
    (hv₁ : params.ecdsaVerify (params.publicKey d) h₁ (r, s₁) = true)
    (hv₂ : params.ecdsaVerify (params.publicKey d) h₂ (r, s₂) = true)
    (hx₁ : pointX (params.zmodSmul (h₁ * s₁⁻¹) + (r * s₁⁻¹).val • params.publicKey d) = some x)
    (hx₂ : pointX (params.zmodSmul (h₂ * s₂⁻¹) + (r * s₂⁻¹).val • params.publicKey d) = some x)
    (hh : h₁ ≠ h₂) :
    (s₁ ≠ s₂ ∧ d.val = (s₂ * h₁ - s₁ * h₂) * (r * (s₁ - s₂))⁻¹) ∨
      (s₁ + s₂ ≠ 0 ∧ d.val = -(s₂ * h₁ + s₁ * h₂) * (r * (s₁ + s₂))⁻¹) := by
  obtain ⟨hr, hs₁, k₁, hk₁_eq, _⟩ := (params.ecdsa_verify_iff_exists_nonce d h₁ r s₁).mp hv₁
  obtain ⟨_, hs₂, k₂, hk₂_eq, _⟩ := (params.ecdsa_verify_iff_exists_nonce d h₂ r s₂).mp hv₂
  have hP₁ : params.zmodSmul (h₁ * s₁⁻¹) + (r * s₁⁻¹).val • params.publicKey d =
      params.zmodSmul k₁.val := by
    rw [hk₁_eq]
    exact params.ecdsa_verification_point_eq d h₁ k₁ r (hk₁_eq ▸ hs₁)
  have hP₂ : params.zmodSmul (h₂ * s₂⁻¹) + (r * s₂⁻¹).val • params.publicKey d =
      params.zmodSmul k₂.val := by
    rw [hk₂_eq]
    exact params.ecdsa_verification_point_eq d h₂ k₂ r (hk₂_eq ▸ hs₂)
  rw [hP₁] at hx₁
  rw [hP₂] at hx₂
  have hks₁ : k₁.val * s₁ = h₁ + d.val * r := by
    rw [hk₁_eq, ← mul_assoc, mul_inv_cancel₀ k₁.ne_zero, one_mul]
  have hks₂ : k₂.val * s₂ = h₂ + d.val * r := by
    rw [hk₂_eq, ← mul_assoc, mul_inv_cancel₀ k₂.ne_zero, one_mul]
  rcases pointX_eq_some_iff_eq_or_eq_neg hx₁ hx₂ with heq | hneg
  · left
    have hk : k₁.val = k₂.val := params.zmodSmul_injective heq
    have hsne : s₁ ≠ s₂ := by
      intro hs
      have h12 : h₁ + d.val * r = h₂ + d.val * r := by rw [← hks₁, ← hks₂, hk, hs]
      exact hh (add_right_cancel h12)
    have hlin : d.val * (r * (s₁ - s₂)) = s₂ * h₁ - s₁ * h₂ := by
      have hmul : s₂ * (k₁.val * s₁) - s₁ * (k₂.val * s₂) = 0 := by rw [hk]; ring
      rw [hks₁, hks₂] at hmul
      linear_combination -hmul
    have hden : r * (s₁ - s₂) ≠ 0 := mul_ne_zero hr (sub_ne_zero.mpr hsne)
    refine ⟨hsne, ?_⟩
    calc d.val = d.val * (r * (s₁ - s₂)) * (r * (s₁ - s₂))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hden, mul_one]
      _ = (s₂ * h₁ - s₁ * h₂) * (r * (s₁ - s₂))⁻¹ := by rw [hlin]
  · right
    rw [← params.zmodSmul_neg] at hneg
    have hk : k₁.val = -k₂.val := params.zmodSmul_injective hneg
    have hsne : s₁ + s₂ ≠ 0 := by
      intro hs
      have hsum : s₁ = -s₂ := eq_neg_of_add_eq_zero_left hs
      have h12 : h₁ + d.val * r = h₂ + d.val * r := by
        rw [← hks₁, ← hks₂, hk, hsum]; ring
      exact hh (add_right_cancel h12)
    have hlin : d.val * (r * (s₁ + s₂)) = -(s₂ * h₁ + s₁ * h₂) := by
      have hmul : s₂ * (k₁.val * s₁) + s₁ * (k₂.val * s₂) = 0 := by rw [hk]; ring
      rw [hks₁, hks₂] at hmul
      linear_combination hmul
    have hden : r * (s₁ + s₂) ≠ 0 := mul_ne_zero hr hsne
    refine ⟨hsne, ?_⟩
    calc d.val = d.val * (r * (s₁ + s₂)) * (r * (s₁ + s₂))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hden, mul_one]
      _ = -(s₂ * h₁ + s₁ * h₂) * (r * (s₁ + s₂))⁻¹ := by rw [hlin]

/-! ### Random-Oracle Model Instantiation (`Cslib.Crypto.Protocols.ROMSignature.Scheme`) -/

/-- A pair of signing nonces `(k₁, k₂)` whose reduced `x`-coordinates `r₁, r₂` are nonzero and
distinct; for every private key `d` and digest `h`, at least one of `h + d r₁` and `h + d r₂` is
nonzero, giving deterministic 2-try rejection-free ECDSA signing. -/
@[ext]
structure TwoNonceCoins (params : ECDSAParams p n) where
  /-- First candidate nonce `k₁`. -/
  k₁ : (ZMod n)ˣ
  /-- Second fallback nonce `k₂`. -/
  k₂ : (ZMod n)ˣ
  /-- First `r`-component is nonzero. -/
  r₁_ne_zero : params.nonceR k₁ ≠ 0
  /-- Second `r`-component is nonzero. -/
  r₂_ne_zero : params.nonceR k₂ ≠ 0
  /-- The two `r`-components are distinct. -/
  r₁_ne_r₂ : params.nonceR k₁ ≠ params.nonceR k₂

/-- Deterministic 2-try ECDSA signing using `TwoNonceCoins`: uses `k₁` when `s₁ ≠ 0`, otherwise
falls back to `k₂`, which is guaranteed to produce a nonzero `s₂`. -/
def ecdsaSignTwoNonce (params : ECDSAParams p n) (d : (ZMod n)ˣ) (h : ZMod n)
    (c : TwoNonceCoins params) : ZMod n × ZMod n :=
  if c.k₁.val⁻¹ * (h + d.val * params.nonceR c.k₁) ≠ 0 then
    (params.nonceR c.k₁, c.k₁.val⁻¹ * (h + d.val * params.nonceR c.k₁))
  else
    (params.nonceR c.k₂, c.k₂.val⁻¹ * (h + d.val * params.nonceR c.k₂))

/-- Every signature produced by `ecdsaSignTwoNonce` comes from `ecdsaSign` with either `c.k₁`
or `c.k₂`. -/
theorem ecdsaSignTwoNonce_eq_some_ecdsaSign (params : ECDSAParams p n) (d : (ZMod n)ˣ)
    (h : ZMod n) (c : TwoNonceCoins params) :
    params.ecdsaSign d h c.k₁ = some (params.ecdsaSignTwoNonce d h c) ∨
      params.ecdsaSign d h c.k₂ = some (params.ecdsaSignTwoNonce d h c) := by
  unfold ecdsaSignTwoNonce
  split_ifs with hs₁
  · left
    exact (params.ecdsaSign_eq_some_iff d h c.k₁ _ _).mpr ⟨rfl, rfl, c.r₁_ne_zero, hs₁⟩
  · right
    push Not at hs₁
    have hh₁ : h + d.val * params.nonceR c.k₁ = 0 :=
      (mul_eq_zero.mp hs₁).resolve_left (inv_ne_zero c.k₁.ne_zero)
    have hh₂ : h + d.val * params.nonceR c.k₂ ≠ 0 := by
      intro h0
      have hdiff : d.val * (params.nonceR c.k₁ - params.nonceR c.k₂) = 0 := by
        linear_combination hh₁ - h0
      have hr : params.nonceR c.k₁ - params.nonceR c.k₂ = 0 :=
        (mul_eq_zero.mp hdiff).resolve_left d.ne_zero
      exact c.r₁_ne_r₂ (sub_eq_zero.mp hr)
    have hs₂ : c.k₂.val⁻¹ * (h + d.val * params.nonceR c.k₂) ≠ 0 :=
      mul_ne_zero (inv_ne_zero c.k₂.ne_zero) hh₂
    exact (params.ecdsaSign_eq_some_iff d h c.k₂ _ _).mpr ⟨rfl, rfl, c.r₂_ne_zero, hs₂⟩

/-- Every signature produced by `ecdsaSignTwoNonce` has nonzero `r` and `s` components and
verifies under `publicKey d`. -/
theorem ecdsa_verify_signTwoNonce (params : ECDSAParams p n) (d : (ZMod n)ˣ) (h : ZMod n)
    (c : TwoNonceCoins params) :
    params.ecdsaVerify (params.publicKey d) h (params.ecdsaSignTwoNonce d h c) = true ∧
      (params.ecdsaSignTwoNonce d h c).1 ≠ 0 ∧
      (params.ecdsaSignTwoNonce d h c).2 ≠ 0 := by
  rcases params.ecdsaSignTwoNonce_eq_some_ecdsaSign d h c with h₁ | h₂
  · refine ⟨params.ecdsa_verify_sign d h c.k₁ h₁, ?_⟩
    have hcomp := (params.ecdsaSign_eq_some_iff d h c.k₁ _ _).mp h₁
    exact ⟨hcomp.2.2.1, hcomp.2.2.2⟩
  · refine ⟨params.ecdsa_verify_sign d h c.k₂ h₂, ?_⟩
    have hcomp := (params.ecdsaSign_eq_some_iff d h c.k₂ _ _).mp h₂
    exact ⟨hcomp.2.2.1, hcomp.2.2.2⟩

/-- Canonical `Cslib.Crypto.Protocols.ROMSignature.Scheme` instantiation of ECDSA over `params`
with uniform private-key generation in `(ZMod n)ˣ` and random-oracle hashing `H : Msg → ZMod n`. -/
noncomputable def toROMScheme (params : ECDSAParams p n) (Msg : Type)
    (coinDist : PMF (TwoNonceCoins params)) :
    Cslib.Crypto.Protocols.ROMSignature.Scheme
      params.curve.toAffine.Point (ZMod n)ˣ Msg (ZMod n × ZMod n) Msg (ZMod n) where
  keyGen := (Cslib.Probability.PMF.uniformOfFintype (ZMod n)ˣ).map fun d => (params.publicKey d, d)
  SignCoins := TwoNonceCoins params
  signCoins _ _ := coinDist
  sign d m c := do
    let h ← Cslib.OracleComp.query m
    return params.ecdsaSignTwoNonce d h c
  verify Q m σ := do
    let h ← Cslib.OracleComp.query m
    return params.ecdsaVerify Q h σ

/-- Verification oracle program of `params.toROMScheme`. -/
theorem toROMScheme_verify (params : ECDSAParams p n) (Msg : Type)
    (coinDist : PMF (TwoNonceCoins params)) (Q : params.curve.toAffine.Point) (m : Msg)
    (σ : ZMod n × ZMod n) :
    (params.toROMScheme Msg coinDist).verify Q m σ =
      (do
        let h ← Cslib.OracleComp.query m
        return params.ecdsaVerify Q h σ) := by rfl

/-- **ROM Completeness of ECDSA**: `params.toROMScheme Msg coinDist` satisfies
`Cslib.Crypto.Protocols.ROMSignature.Scheme.Correct` for every message space and coin
distribution. -/
theorem toROMScheme_correct (params : ECDSAParams p n) (Msg : Type) [DecidableEq Msg]
    (coinDist : PMF (TwoNonceCoins params)) :
    (params.toROMScheme Msg coinDist).Correct := by
  intro keys hkeys m c _ cache signed hsigned verified hverified
  simp only [toROMScheme, PMF.mem_support_map_iff] at hkeys
  obtain ⟨d, _, rfl⟩ := hkeys
  simp only [toROMScheme, interp_norm, Cslib.Probability.PMF.monad_bind_eq_bind,
    Cslib.Probability.PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hsigned hverified
  obtain ⟨⟨h, cache₁⟩, hh, rfl⟩ := hsigned
  have hlookup := Cslib.Crypto.Protocols.ROMSignature.lookup_of_mem_support_oracle hh
  obtain ⟨⟨h', cache₂⟩, hh', rfl⟩ := hverified
  have hor := Cslib.Crypto.Protocols.ROMSignature.run_oracle_of_lookup_eq_some hlookup
  change (h', cache₂) ∈ ((Cslib.Crypto.Protocols.ROMSignature.oracle (ZMod n) m).run
    cache₁).support at hh'
  rw [hor, PMF.mem_support_pure_iff, Prod.mk.injEq] at hh'
  obtain ⟨rfl, rfl⟩ := hh'
  exact (params.ecdsa_verify_signTwoNonce d h' c).1

/-- Explicit 1-signing-query SUF-CMA malleability forger against ECDSA: queries the signing oracle
once on `m₀` to receive `(r, s)` and outputs the distinct valid signature `(m₀, (r, -s))`. -/
noncomputable def malleabilityForger (params : ECDSAParams p n) {Msg : Type} (m₀ : Msg) :
    Cslib.Crypto.Protocols.ROMSignature.Forger
      params.curve.toAffine.Point Msg (ZMod n × ZMod n) Msg (ZMod n) where
  Coins := Unit
  coins := PMF.pure ()
  forge _ _ :=
    Cslib.OracleComp.query
      (spec := Cslib.Crypto.Protocols.ROMSignature.ForgerSpec Msg Msg (ZMod n × ZMod n) (ZMod n))
      (Sum.inl m₀) >>= fun sig => pure (m₀, (sig.1, -sig.2))

/-- `malleabilityForger` makes at most `1` signing query and `0` direct hash queries. -/
theorem malleabilityForger_callBounded (params : ECDSAParams p n) {Msg : Type} (m₀ : Msg) :
    (params.malleabilityForger m₀).CallBounded 1 0 := by
  intro pk _
  refine ⟨?_, ?_⟩
  · simpa [malleabilityForger, Cslib.Crypto.Protocols.ROMSignature.signingCost] using
      Cslib.OracleComp.IsCostBounded.liftBind
        (cost := Cslib.Crypto.Protocols.ROMSignature.signingCost)
        (spec := Cslib.Crypto.Protocols.ROMSignature.ForgerSpec Msg Msg (ZMod n × ZMod n) (ZMod n))
        (Sum.inl m₀) (fun sig => pure (m₀, (sig.1, -sig.2))) 0
        (fun sig => .pure (m₀, (sig.1, -sig.2)) 0)
  · simpa [malleabilityForger, Cslib.Crypto.Protocols.ROMSignature.hashCost] using
      Cslib.OracleComp.IsCostBounded.liftBind
        (cost := Cslib.Crypto.Protocols.ROMSignature.hashCost)
        (spec := Cslib.Crypto.Protocols.ROMSignature.ForgerSpec Msg Msg (ZMod n × ZMod n) (ZMod n))
        (Sum.inl m₀) (fun sig => pure (m₀, (sig.1, -sig.2))) 0
        (fun sig => .pure (m₀, (sig.1, -sig.2)) 0)

/-- **ECDSA fails SUF-CMA without low-`s` normalization**: for any odd prime order `n ≠ 2`,
the 1-query `malleabilityForger` wins `ROMSignature.sufCmaGame` with probability `1`. -/
theorem ecdsa_not_sufCma (params : ECDSAParams p n) {Msg : Type} [DecidableEq Msg]
    (m₀ : Msg) (coinDist : PMF (TwoNonceCoins params)) (hn2 : (2 : ZMod n) ≠ 0) :
    Cslib.Crypto.Protocols.ROMSignature.sufCmaGame
      (params.toROMScheme Msg coinDist) (params.malleabilityForger m₀) = PMF.pure true := by
  have hchar : ∀ s : ZMod n, s ≠ 0 → -s ≠ s := by
    intro s hs heq
    have h2s : (2 : ZMod n) * s = 0 := by linear_combination -heq
    exact hs ((mul_eq_zero.mp h2s).resolve_left hn2)
  have hinner : ∀ d : (ZMod n)ˣ,
      Cslib.Interactive.World.eval
        (Cslib.Crypto.Protocols.ROMSignature.world (params.toROMScheme Msg coinDist) d)
        (Cslib.Crypto.Protocols.ROMSignature.worldRealize
          (params.toROMScheme Msg coinDist) (params.publicKey d)
          (Cslib.Crypto.Protocols.ROMSignature.liftOracleForger
            ((params.malleabilityForger m₀).forge (params.publicKey d) ()))
          (fun verified msig pairs => verified && !pairs.contains msig)) = PMF.pure true := by
    intro d
    rw [Cslib.Crypto.Protocols.ROMSignature.eval_world_worldRealize_liftOracleForger]
    simp only [toROMScheme, malleabilityForger,
      Cslib.Crypto.Protocols.ROMSignature.runLoggedForger,
      Cslib.Crypto.Protocols.ROMSignature.liftOracleForger,
      Cslib.Crypto.Protocols.ROMSignature.forgerWorldImpl, interp_norm]
    simp only [StateT.run, Cslib.Crypto.Protocols.ROMSignature.logSigning,
      Cslib.ProbOracleComp.runWith_bind, Cslib.ProbOracleComp.runWith_query,
      Cslib.ProbOracleComp.runWith_pure, Cslib.OracleComp.sumHandler,
      Cslib.Probability.PMF.monad_bind_eq_bind,
      Cslib.Probability.PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    rw [Cslib.Probability.PMF.bind_congr_on_support coinDist _ (fun _ => PMF.pure true)]
    · exact PMF.bind_const coinDist (PMF.pure true)
    · intro c _
      rw [Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)]
      · simp
      · intro x hx
        have hlookup := Cslib.Crypto.Protocols.ROMSignature.lookup_of_mem_support_oracle hx
        have hor := Cslib.Crypto.Protocols.ROMSignature.run_oracle_of_lookup_eq_some hlookup
        change ((Cslib.Crypto.Protocols.ROMSignature.oracle (ZMod n) m₀).run x.2).bind _ = _
        rw [hor, PMF.pure_bind]
        have hok := params.ecdsa_verify_signTwoNonce d x.1 c
        have hneg_ok : params.ecdsaVerify (params.publicKey d) x.1
            ((params.ecdsaSignTwoNonce d x.1 c).1,
              -(params.ecdsaSignTwoNonce d x.1 c).2) = true := by
          rw [params.ecdsa_verify_publicKey_neg_s]
          exact hok.1
        have hne : -(params.ecdsaSignTwoNonce d x.1 c).2 ≠
            (params.ecdsaSignTwoNonce d x.1 c).2 := hchar _ hok.2.2
        have hpair_ne : ((params.ecdsaSignTwoNonce d x.1 c).1,
            -(params.ecdsaSignTwoNonce d x.1 c).2) ≠ params.ecdsaSignTwoNonce d x.1 c := by
          intro hp
          exact hne (congrArg Prod.snd hp)
        simp [hneg_ok, hpair_ne]
  unfold Cslib.Crypto.Protocols.ROMSignature.sufCmaGame
  simp only [Cslib.Probability.PMF.monad_bind_eq_bind]
  change ((Cslib.Probability.PMF.uniformOfFintype (ZMod n)ˣ).map
      (fun d => (params.publicKey d, d))).bind
    (fun keys => (PMF.pure ()).bind fun s =>
      Cslib.Interactive.World.eval
        (Cslib.Crypto.Protocols.ROMSignature.world (params.toROMScheme Msg coinDist) keys.2)
        (Cslib.Crypto.Protocols.ROMSignature.worldRealize
          (params.toROMScheme Msg coinDist) keys.1
          (Cslib.Crypto.Protocols.ROMSignature.liftOracleForger
            ((params.malleabilityForger m₀).forge keys.1 s))
          (fun verified msig pairs => verified && !pairs.contains msig))) = PMF.pure true
  rw [PMF.bind_map]
  have hcomp :
      ((fun keys : params.curve.toAffine.Point × (ZMod n)ˣ =>
          (PMF.pure ()).bind fun s =>
            Cslib.Interactive.World.eval
              (Cslib.Crypto.Protocols.ROMSignature.world (params.toROMScheme Msg coinDist) keys.2)
              (Cslib.Crypto.Protocols.ROMSignature.worldRealize
                (params.toROMScheme Msg coinDist) keys.1
                (Cslib.Crypto.Protocols.ROMSignature.liftOracleForger
                  ((params.malleabilityForger m₀).forge keys.1 s))
                (fun verified msig pairs => verified && !pairs.contains msig))) ∘
        fun d => (params.publicKey d, d)) = fun _ => PMF.pure true := by
    funext d
    simp only [Function.comp_apply, PMF.pure_bind]
    exact hinner d
  rw [hcomp, PMF.bind_const]

end ECDSAParams

end Papers.arxiv_2408_02826
