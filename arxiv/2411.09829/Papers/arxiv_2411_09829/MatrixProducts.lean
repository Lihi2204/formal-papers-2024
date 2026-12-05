module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nabil Bennenni and André Leroy,
"Scalar products and Left LCD codes", arXiv:2411.09829 (v1),
https://arxiv.org/abs/2411.09829. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Perfect

/-!
# Matrix Products via Additive Isomorphisms and Ring Automorphisms

This module formalizes transported ring multiplications along additive group equivalences,
coprime multiplier ring structures on `ZMod n`, rectangular matrix products induced by
additive equivalences, concrete `2 × 2` matrix product examples, and row-wise ring
automorphism matrix products (`∘` and `*`) over arbitrary associative unital rings.

## Main declarations

* `AddEquiv.transportedMul`: binary multiplication transported from a ring `R` to an
  additive commutative group `S` along `φ : R ≃+ S`.
* `AddEquiv.MulTransport`: wrapper equipping `S` with the transported ring structure
  without creating typeclass diamonds on `S`.
* `AddEquiv.mulTransportRingEquiv`: bundled ring isomorphism `R ≃+* φ.MulTransport`.
* `ZMod.coprimeMulAddEquiv`: additive automorphism of `ZMod n` multiplying by `m` when
  `Nat.Coprime m n`.
* `Matrix.addEquivCircMul`, `Matrix.addEquivStarMul`: rectangular `∘` and `*` matrix
  products induced by additive equivalences on matrix spaces.
* `Matrix.cyclicEntryShift2AddEquiv`: cyclic entry-shift additive equivalence on `2 × 2`
  matrices.
* `Matrix.rowAutAddEquiv`: additive equivalence on `Fin n × Fin k` matrices applying
  `θ ^ (i : ℤ)` to row `i`.
* `Matrix.autCircMul`, `Matrix.autStarMul`: rectangular `∘` and `*` matrix products induced
  by a ring automorphism `θ : R ≃+* R`.
* `Matrix.rowAutStarRingEquiv`: ring isomorphism between `Matrix (Fin n) (Fin n) R` and
  `AddEquiv.MulTransport (Matrix.rowAutAddEquiv θ)`.

## Source correspondence

* Lemma 2.1 (`\label{Lemme general construction of new product}`):
  `AddEquiv.transportedMul`, `AddEquiv.instRingMulTransport`,
  `AddEquiv.mulTransportRingEquiv`.
* Example 2.2 (1)–(2): `ZMod.coprimeMulAddEquiv`, `ZMod.coprimeMulAddEquiv_one`,
  `ZMod.val_one_mulTransport_coprimeMulAddEquiv`,
  `ZMod.coprimeMulAddEquiv_eight_three_transportedMul`,
  `ZMod.coprimeMulAddEquiv_eight_three_image_two_mul`.
* Theorem 2.3 (`\label{New Product on Matrices}`): `Matrix.autStarMul_apply` (and square
  specialization `Matrix.rowAutAddEquiv_transportedMul_apply`).
* Example 2.4: `Matrix.transposeAddEquiv_transportedMul_fin2`.
* Example 2.5: `Matrix.cyclicEntryShift2AddEquiv`,
  `Matrix.cyclicEntryShift2AddEquiv_transportedMul`.
* Proposition 2.6: `Matrix.rowAutStarRingEquiv`.
* Corollary 2.7: `Matrix.autStarMul_rowAutAddEquiv_eq_one_iff`,
  `Matrix.rowAutAddEquiv_autStarMul_eq_one_iff`,
  `Matrix.isUnit_mulTransport_rowAutAddEquiv_iff`,
  `Matrix.mulTransportRowAutUnit`, `Matrix.val_inv_mulTransportRowAutUnit`.
* General rectangular products (Section 2, items (a)–(b)): `Matrix.addEquivCircMul`,
  `Matrix.addEquivStarMul`.
* Lemma 2.8 (`\label{star and circ}`): `Matrix.autCircMul_apply`, `Matrix.autStarMul_apply`,
  `Matrix.rowAutStarRingEquiv`, `Matrix.smul_autCircMul`, `Matrix.smul_autStarMul`,
  `Matrix.exists_autStarMul_smul_ne`, `Matrix.exists_autCircMul_smul_ne`.

-/

@[expose] public section

namespace Papers.arxiv_2411_09829

namespace AddEquiv

section Transport

variable {R S : Type*} [Ring R] [AddCommGroup S]

/-- Multiplication on `S` transported from a ring `R` along an additive equivalence
`φ : R ≃+ S`, defined by `s₁, s₂ ↦ φ (φ.symm s₁ * φ.symm s₂)`. -/
def transportedMul (φ : R ≃+ S) (s₁ s₂ : S) : S :=
  φ (φ.symm s₁ * φ.symm s₂)

theorem transportedMul_def (φ : R ≃+ S) (s₁ s₂ : S) :
    transportedMul φ s₁ s₂ = φ (φ.symm s₁ * φ.symm s₂) := rfl

@[simp, grind =]
theorem transportedMul_apply (φ : R ≃+ S) (s₁ s₂ : S) :
    transportedMul φ s₁ s₂ = φ (φ.symm s₁ * φ.symm s₂) := rfl

/-- Associativity of the multiplication transported along an additive equivalence. -/
theorem transportedMul_assoc (φ : R ≃+ S) (s₁ s₂ s₃ : S) :
    transportedMul φ (transportedMul φ s₁ s₂) s₃ =
      transportedMul φ s₁ (transportedMul φ s₂ s₃) := by simp [mul_assoc]

/-- Left distributivity of `AddEquiv.transportedMul` over addition. -/
theorem transportedMul_add (φ : R ≃+ S) (s₁ s₂ s₃ : S) :
    transportedMul φ s₁ (s₂ + s₃) = transportedMul φ s₁ s₂ + transportedMul φ s₁ s₃ := by
  simp [mul_add]

/-- Right distributivity of `AddEquiv.transportedMul` over addition. -/
theorem add_transportedMul (φ : R ≃+ S) (s₁ s₂ s₃ : S) :
    transportedMul φ (s₁ + s₂) s₃ = transportedMul φ s₁ s₃ + transportedMul φ s₂ s₃ := by
  simp [add_mul]

theorem zero_transportedMul (φ : R ≃+ S) (s : S) : transportedMul φ 0 s = 0 := by simp

theorem transportedMul_zero (φ : R ≃+ S) (s : S) : transportedMul φ s 0 = 0 := by simp

theorem neg_transportedMul (φ : R ≃+ S) (s₁ s₂ : S) :
    transportedMul φ (-s₁) s₂ = -transportedMul φ s₁ s₂ := by simp

theorem transportedMul_neg (φ : R ≃+ S) (s₁ s₂ : S) :
    transportedMul φ s₁ (-s₂) = -transportedMul φ s₁ s₂ := by simp

/-- Right multiplicative identity `φ 1` for `AddEquiv.transportedMul`. -/
theorem transportedMul_apply_one (φ : R ≃+ S) (s : S) : transportedMul φ s (φ 1) = s := by simp

/-- Left multiplicative identity `φ 1` for `AddEquiv.transportedMul`. -/
theorem apply_one_transportedMul (φ : R ≃+ S) (s : S) : transportedMul φ (φ 1) s = s := by simp

/-- Multiplicative compatibility of `φ` with `AddEquiv.transportedMul`. -/
theorem apply_mul_eq_transportedMul (φ : R ≃+ S) (r₁ r₂ : R) :
    φ (r₁ * r₂) = transportedMul φ (φ r₁) (φ r₂) := by simp

theorem symm_transportedMul (φ : R ≃+ S) (s₁ s₂ : S) :
    φ.symm (transportedMul φ s₁ s₂) = φ.symm s₁ * φ.symm s₂ := by simp

end Transport

/-- Type wrapper equipping the codomain `S` of an additive equivalence `φ : R ≃+ S` with
the ring structure transported from `R`, avoiding `Ring` instance diamonds when `S` already
carries a standard multiplication. -/
@[ext]
structure MulTransport {R S : Type*} [Add R] [Add S] (φ : R ≃+ S) where
  /-- Wrap an element of `S` into `φ.MulTransport`. -/
  ofVal ::
  /-- Underlying element of `S`. -/
  val : S

namespace MulTransport

section AddGroup

variable {R S : Type*} [Add R] [AddCommGroup S] {φ : R ≃+ S}

@[simp] theorem val_ofVal (s : S) : (ofVal s : MulTransport φ).val = s := rfl
@[simp] theorem ofVal_val (x : MulTransport φ) : ofVal x.val = x := rfl

/-- Zero element of `MulTransport φ`. -/
instance instZero : Zero (MulTransport φ) where zero := ⟨0⟩

/-- Addition on `MulTransport φ` inherited from `S`. -/
instance instAdd : Add (MulTransport φ) where add x y := ⟨x.val + y.val⟩

/-- Negation on `MulTransport φ` inherited from `S`. -/
instance instNeg : Neg (MulTransport φ) where neg x := ⟨-x.val⟩

/-- Subtraction on `MulTransport φ` inherited from `S`. -/
instance instSub : Sub (MulTransport φ) where sub x y := ⟨x.val - y.val⟩

/-- Natural-number scalar multiplication on `MulTransport φ`. -/
instance instNSMul : SMul ℕ (MulTransport φ) where smul n x := ⟨n • x.val⟩

/-- Integer scalar multiplication on `MulTransport φ`. -/
instance instZSMul : SMul ℤ (MulTransport φ) where smul z x := ⟨z • x.val⟩

@[simp, grind =] theorem val_zero : (0 : MulTransport φ).val = 0 := rfl
@[simp, grind =] theorem val_add (x y : MulTransport φ) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem val_neg (x : MulTransport φ) : (-x).val = -x.val := rfl
@[simp, grind =] theorem val_sub (x y : MulTransport φ) : (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem val_nsmul (n : ℕ) (x : MulTransport φ) : (n • x).val = n • x.val := rfl
@[simp, grind =] theorem val_zsmul (z : ℤ) (x : MulTransport φ) : (z • x).val = z • x.val := rfl

@[simp] theorem ofVal_zero : (ofVal 0 : MulTransport φ) = 0 := rfl
@[simp] theorem ofVal_neg (s : S) : (ofVal (-s) : MulTransport φ) = -ofVal s := rfl

@[simp]
theorem ofVal_add (s₁ s₂ : S) :
    (ofVal (s₁ + s₂) : MulTransport φ) = ofVal s₁ + ofVal s₂ := rfl

@[simp]
theorem ofVal_sub (s₁ s₂ : S) :
    (ofVal (s₁ - s₂) : MulTransport φ) = ofVal s₁ - ofVal s₂ := rfl

/-- Additive commutative group structure on `MulTransport φ` inherited from `S`. -/
instance instAddCommGroup : AddCommGroup (MulTransport φ) where
  add_assoc x y z := MulTransport.ext (add_assoc x.val y.val z.val)
  zero_add x := MulTransport.ext (zero_add x.val)
  add_zero x := MulTransport.ext (add_zero x.val)
  nsmul := (· • ·)
  nsmul_zero x := MulTransport.ext (zero_nsmul x.val)
  nsmul_succ n x := MulTransport.ext (succ_nsmul x.val n)
  neg_add_cancel x := MulTransport.ext (neg_add_cancel x.val)
  sub_eq_add_neg x y := MulTransport.ext (sub_eq_add_neg x.val y.val)
  zsmul := (· • ·)
  zsmul_zero' x := MulTransport.ext (zero_zsmul x.val)
  zsmul_succ' n x := MulTransport.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := MulTransport.ext (SubNegMonoid.zsmul_neg' n x.val)
  add_comm x y := MulTransport.ext (add_comm x.val y.val)

end AddGroup

end MulTransport

section Ring

variable {R S : Type*} [Ring R] [AddCommGroup S]

/-- Full associative unital ring structure on `MulTransport φ` transported along `φ : R ≃+ S`. -/
instance instRingMulTransport (φ : R ≃+ S) : Ring (MulTransport φ) where
  __ := MulTransport.instAddCommGroup
  one := ⟨φ 1⟩
  mul x y := ⟨transportedMul φ x.val y.val⟩
  left_distrib x y z := MulTransport.ext (transportedMul_add φ x.val y.val z.val)
  right_distrib x y z := MulTransport.ext (add_transportedMul φ x.val y.val z.val)
  zero_mul x := MulTransport.ext (zero_transportedMul φ x.val)
  mul_zero x := MulTransport.ext (transportedMul_zero φ x.val)
  mul_assoc x y z := MulTransport.ext (transportedMul_assoc φ x.val y.val z.val)
  one_mul x := MulTransport.ext (apply_one_transportedMul φ x.val)
  mul_one x := MulTransport.ext (transportedMul_apply_one φ x.val)
  npow n x := ⟨φ ((φ.symm x.val) ^ n)⟩
  npow_zero x := MulTransport.ext (by change φ ((φ.symm x.val) ^ 0) = φ 1; rw [pow_zero])
  npow_succ n x := MulTransport.ext (by
    change φ ((φ.symm x.val) ^ (n + 1)) = transportedMul φ (φ ((φ.symm x.val) ^ n)) x.val
    rw [transportedMul_apply φ, φ.symm_apply_apply, pow_succ])
  natCast n := ⟨φ n⟩
  natCast_zero := MulTransport.ext (by change φ (0 : ℕ) = 0; simp)
  natCast_succ n := MulTransport.ext (by
    change φ ↑(n + 1) = φ ↑n + φ 1; rw [Nat.cast_succ, map_add])
  intCast z := ⟨φ z⟩
  intCast_ofNat n := MulTransport.ext (by
    change φ (Int.ofNat n : R) = φ (n : R); rw [Int.ofNat_eq_natCast, Int.cast_natCast])
  intCast_negSucc n := MulTransport.ext (by
    change φ (Int.negSucc n : R) = -φ ↑(n + 1); rw [Int.cast_negSucc, map_neg])

end Ring

namespace MulTransport

section RingLemmas

variable {R S : Type*} [Ring R] [AddCommGroup S] {φ : R ≃+ S}

@[simp, grind =] theorem val_one : (1 : MulTransport φ).val = φ 1 := rfl
@[simp, grind =] theorem val_natCast (n : ℕ) : (n : MulTransport φ).val = φ n := rfl
@[simp, grind =] theorem val_intCast (z : ℤ) : (z : MulTransport φ).val = φ z := rfl

@[simp, grind =]
theorem val_mul (x y : MulTransport φ) : (x * y).val = transportedMul φ x.val y.val := rfl

@[simp, grind =]
theorem val_pow (x : MulTransport φ) (n : ℕ) : (x ^ n).val = φ ((φ.symm x.val) ^ n) := rfl

theorem ofVal_transportedMul (s₁ s₂ : S) :
    (ofVal (transportedMul φ s₁ s₂) : MulTransport φ) = ofVal s₁ * ofVal s₂ := rfl

end RingLemmas

end MulTransport

section RingEquiv

variable {R S : Type*} [Ring R] [AddCommGroup S]

/-- Bundled ring isomorphism `R ≃+* MulTransport φ` induced by an additive equivalence
`φ : R ≃+ S`. -/
def mulTransportRingEquiv (φ : R ≃+ S) : R ≃+* MulTransport φ where
  toFun r := ⟨φ r⟩
  invFun s := φ.symm s.val
  left_inv r := φ.symm_apply_apply r
  right_inv s := MulTransport.ext (φ.apply_symm_apply s.val)
  map_mul' r₁ r₂ := MulTransport.ext (apply_mul_eq_transportedMul φ r₁ r₂)
  map_add' r₁ r₂ := MulTransport.ext (φ.map_add r₁ r₂)

theorem mulTransportRingEquiv_def (φ : R ≃+ S) (r : R) :
    mulTransportRingEquiv φ r = MulTransport.ofVal (φ r) := rfl

@[simp, grind =]
theorem mulTransportRingEquiv_apply (φ : R ≃+ S) (r : R) :
    mulTransportRingEquiv φ r = MulTransport.ofVal (φ r) := rfl

@[simp, grind =]
theorem val_mulTransportRingEquiv_apply (φ : R ≃+ S) (r : R) :
    (mulTransportRingEquiv φ r).val = φ r := rfl

@[simp, grind =]
theorem mulTransportRingEquiv_symm_apply (φ : R ≃+ S) (x : MulTransport φ) :
    (mulTransportRingEquiv φ).symm x = φ.symm x.val := rfl

/-- Multiplicative equivalence `Rˣ ≃* (MulTransport φ)ˣ` induced by `φ : R ≃+ S`. -/
def mulTransportUnitsEquiv (φ : R ≃+ S) : Rˣ ≃* (MulTransport φ)ˣ :=
  Units.mapEquiv (mulTransportRingEquiv φ).toMulEquiv

@[simp]
theorem val_mulTransportUnitsEquiv_apply (φ : R ≃+ S) (u : Rˣ) :
    ((mulTransportUnitsEquiv φ u : (MulTransport φ)ˣ) : MulTransport φ).val = φ u.val := rfl

@[simp]
theorem val_inv_mulTransportUnitsEquiv_apply (φ : R ≃+ S) (u : Rˣ) :
    (((mulTransportUnitsEquiv φ u)⁻¹ : (MulTransport φ)ˣ) : MulTransport φ).val =
      φ (↑u⁻¹ : R) := by
  rw [← map_inv]
  rfl

/-- Characterization of units in `MulTransport φ` in terms of units of `R`. -/
theorem isUnit_mulTransport_ofVal_iff (φ : R ≃+ S) (s : S) :
    IsUnit (MulTransport.ofVal s : MulTransport φ) ↔ IsUnit (φ.symm s) := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨(mulTransportUnitsEquiv φ).symm v, ?_⟩
    change φ.symm v.val.val = φ.symm s
    rw [hv]
  · rintro ⟨u, hu⟩
    refine ⟨mulTransportUnitsEquiv φ u, ?_⟩
    apply MulTransport.ext
    change φ u.val = s
    rw [hu, φ.apply_symm_apply]

end RingEquiv

end AddEquiv

namespace ZMod

/-- Additive automorphism of `ZMod n` given by left multiplication by `m` when `m` and `n`
are coprime. -/
def coprimeMulAddEquiv {n m : ℕ} (hcop : Nat.Coprime m n) : ZMod n ≃+ ZMod n where
  toFun x := (m : ZMod n) * x
  invFun x := (m : ZMod n)⁻¹ * x
  left_inv x := by
    dsimp only
    rw [← mul_assoc, mul_comm (m : ZMod n)⁻¹, ZMod.coe_mul_inv_eq_one m hcop, one_mul]
  right_inv x := by
    dsimp only
    rw [← mul_assoc, ZMod.coe_mul_inv_eq_one m hcop, one_mul]
  map_add' x y := mul_add (m : ZMod n) x y

theorem coprimeMulAddEquiv_def {n m : ℕ} (hcop : Nat.Coprime m n) (x : ZMod n) :
    coprimeMulAddEquiv hcop x = (m : ZMod n) * x := rfl

@[simp, grind =]
theorem coprimeMulAddEquiv_apply {n m : ℕ} (hcop : Nat.Coprime m n) (x : ZMod n) :
    coprimeMulAddEquiv hcop x = (m : ZMod n) * x := rfl

@[simp, grind =]
theorem coprimeMulAddEquiv_symm_apply {n m : ℕ} (hcop : Nat.Coprime m n) (x : ZMod n) :
    (coprimeMulAddEquiv hcop).symm x = (m : ZMod n)⁻¹ * x := rfl

/-- Under `ZMod.coprimeMulAddEquiv hcop`, `1` maps to `(m : ZMod n)`. -/
theorem coprimeMulAddEquiv_one {n m : ℕ} (hcop : Nat.Coprime m n) :
    coprimeMulAddEquiv hcop 1 = (m : ZMod n) :=
  mul_one (m : ZMod n)

/-- In the ring structure on `ZMod n` transported along `ZMod.coprimeMulAddEquiv hcop`,
the multiplicative identity is `(m : ZMod n)`. -/
theorem val_one_mulTransport_coprimeMulAddEquiv {n m : ℕ} (hcop : Nat.Coprime m n) :
    (1 : AddEquiv.MulTransport (coprimeMulAddEquiv hcop)).val = (m : ZMod n) := by simp

/-- In `ZMod 8` with additive automorphism `x ↦ 3 * x`, the transported product of `2` and
`3` equals `2`. -/
theorem coprimeMulAddEquiv_eight_three_transportedMul :
    AddEquiv.transportedMul (coprimeMulAddEquiv (n := 8) (m := 3) (by decide))
      (2 : ZMod 8) (3 : ZMod 8) = (2 : ZMod 8) := by
  let φ₈ := coprimeMulAddEquiv (n := 8) (m := 3) (by decide)
  change AddEquiv.transportedMul φ₈ 2 3 = 2
  have h2 : φ₈ 6 = 2 := by rw [coprimeMulAddEquiv_apply]; decide
  have h3 : φ₈ 1 = 3 := by rw [coprimeMulAddEquiv_apply]; decide
  have hsymm2 : φ₈.symm 2 = 6 := by rw [← h2, φ₈.symm_apply_apply]
  have hsymm3 : φ₈.symm 3 = 1 := by rw [← h3, φ₈.symm_apply_apply]
  rw [AddEquiv.transportedMul_apply φ₈, hsymm2, hsymm3, mul_one, h2]

/-- Under `φ : ZMod 8 ≃+ ZMod 8` given by `x ↦ 3 * x`, the image of the ideal `2 · (ZMod 8)`
equals the principal ideal `6 * (ZMod 8)` with respect to `AddEquiv.transportedMul φ`. -/
theorem coprimeMulAddEquiv_eight_three_image_two_mul :
    let φ₈ := coprimeMulAddEquiv (n := 8) (m := 3) (by decide)
    (φ₈ '' {x : ZMod 8 | ∃ y : ZMod 8, x = 2 * y}) =
      {z : ZMod 8 | ∃ y : ZMod 8, z = AddEquiv.transportedMul φ₈ 6 y} := by
  intro φ₈
  have h26 : φ₈ 2 = 6 := by rw [coprimeMulAddEquiv_apply]; decide
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨φ₈ y, ?_⟩
    rw [← h26, ← AddEquiv.apply_mul_eq_transportedMul φ₈]
  · rintro ⟨y, rfl⟩
    refine ⟨2 * φ₈.symm y, ⟨φ₈.symm y, rfl⟩, ?_⟩
    have h62 : φ₈.symm 6 = 2 := by rw [← h26, φ₈.symm_apply_apply]
    rw [AddEquiv.transportedMul_apply φ₈, h62]

end ZMod

namespace Matrix

section GeneralAddEquivProducts

variable {m k l p R : Type*} [Ring R]

/-- Rectangular `∘`-product of matrices induced by additive equivalences on `m × k`, `k × l`,
and `m × l` matrices: `A ∘ B = φ₃⁻¹ (φ₁(A) * φ₂(B))`. -/
def addEquivCircMul [Fintype k] (φ₁ : Matrix m k R ≃+ Matrix m k R)
    (φ₂ : Matrix k l R ≃+ Matrix k l R) (φ₃ : Matrix m l R ≃+ Matrix m l R)
    (A : Matrix m k R) (B : Matrix k l R) : Matrix m l R :=
  φ₃.symm (φ₁ A * φ₂ B)

/-- Rectangular `*`-product of matrices induced by additive equivalences on `m × k`, `k × l`,
and `m × l` matrices: `A * B = φ₃ (φ₁⁻¹(A) * φ₂⁻¹(B))`. -/
def addEquivStarMul [Fintype k] (φ₁ : Matrix m k R ≃+ Matrix m k R)
    (φ₂ : Matrix k l R ≃+ Matrix k l R) (φ₃ : Matrix m l R ≃+ Matrix m l R)
    (A : Matrix m k R) (B : Matrix k l R) : Matrix m l R :=
  φ₃ (φ₁.symm A * φ₂.symm B)

theorem addEquivCircMul_def [Fintype k] (φ₁ : Matrix m k R ≃+ Matrix m k R)
    (φ₂ : Matrix k l R ≃+ Matrix k l R) (φ₃ : Matrix m l R ≃+ Matrix m l R)
    (A : Matrix m k R) (B : Matrix k l R) :
    addEquivCircMul φ₁ φ₂ φ₃ A B = φ₃.symm (φ₁ A * φ₂ B) := rfl

theorem addEquivStarMul_def [Fintype k] (φ₁ : Matrix m k R ≃+ Matrix m k R)
    (φ₂ : Matrix k l R ≃+ Matrix k l R) (φ₃ : Matrix m l R ≃+ Matrix m l R)
    (A : Matrix m k R) (B : Matrix k l R) :
    addEquivStarMul φ₁ φ₂ φ₃ A B = φ₃ (φ₁.symm A * φ₂.symm B) := rfl

@[simp] theorem addEquivCircMul_symm_eq_addEquivStarMul [Fintype k]
    (φ₁ : Matrix m k R ≃+ Matrix m k R) (φ₂ : Matrix k l R ≃+ Matrix k l R)
    (φ₃ : Matrix m l R ≃+ Matrix m l R) (A : Matrix m k R) (B : Matrix k l R) :
    addEquivCircMul φ₁.symm φ₂.symm φ₃.symm A B = addEquivStarMul φ₁ φ₂ φ₃ A B := rfl

@[simp] theorem addEquivStarMul_symm_eq_addEquivCircMul [Fintype k]
    (φ₁ : Matrix m k R ≃+ Matrix m k R) (φ₂ : Matrix k l R ≃+ Matrix k l R)
    (φ₃ : Matrix m l R ≃+ Matrix m l R) (A : Matrix m k R) (B : Matrix k l R) :
    addEquivStarMul φ₁.symm φ₂.symm φ₃.symm A B = addEquivCircMul φ₁ φ₂ φ₃ A B := rfl

/-- For square matrices and a single additive equivalence `φ`, `Matrix.addEquivStarMul φ φ φ`
coincides with `AddEquiv.transportedMul φ`. -/
@[simp] theorem addEquivStarMul_self_eq_transportedMul [Fintype m] [DecidableEq m]
    (φ : Matrix m m R ≃+ Matrix m m R) (A B : Matrix m m R) :
    addEquivStarMul φ φ φ A B = AddEquiv.transportedMul φ A B := rfl

@[simp] theorem addEquivCircMul_refl [Fintype k] (A : Matrix m k R) (B : Matrix k l R) :
    addEquivCircMul (AddEquiv.refl _) (AddEquiv.refl _) (AddEquiv.refl _) A B = A * B := rfl

@[simp] theorem addEquivStarMul_refl [Fintype k] (A : Matrix m k R) (B : Matrix k l R) :
    addEquivStarMul (AddEquiv.refl _) (AddEquiv.refl _) (AddEquiv.refl _) A B = A * B := rfl

@[simp] theorem addEquivCircMul_add_left [Fintype k] (φ₁ : Matrix m k R ≃+ Matrix m k R)
    (φ₂ : Matrix k l R ≃+ Matrix k l R) (φ₃ : Matrix m l R ≃+ Matrix m l R)
    (A₁ A₂ : Matrix m k R) (B : Matrix k l R) :
    addEquivCircMul φ₁ φ₂ φ₃ (A₁ + A₂) B =
      addEquivCircMul φ₁ φ₂ φ₃ A₁ B + addEquivCircMul φ₁ φ₂ φ₃ A₂ B := by
  rw [addEquivCircMul_def, map_add, Matrix.add_mul, map_add]; rfl

@[simp] theorem addEquivCircMul_add_right [Fintype k] (φ₁ : Matrix m k R ≃+ Matrix m k R)
    (φ₂ : Matrix k l R ≃+ Matrix k l R) (φ₃ : Matrix m l R ≃+ Matrix m l R)
    (A : Matrix m k R) (B₁ B₂ : Matrix k l R) :
    addEquivCircMul φ₁ φ₂ φ₃ A (B₁ + B₂) =
      addEquivCircMul φ₁ φ₂ φ₃ A B₁ + addEquivCircMul φ₁ φ₂ φ₃ A B₂ := by
  rw [addEquivCircMul_def, map_add, Matrix.mul_add, map_add]; rfl

@[simp] theorem addEquivCircMul_zero_left [Fintype k] (φ₁ : Matrix m k R ≃+ Matrix m k R)
    (φ₂ : Matrix k l R ≃+ Matrix k l R) (φ₃ : Matrix m l R ≃+ Matrix m l R) (B : Matrix k l R) :
    addEquivCircMul φ₁ φ₂ φ₃ 0 B = 0 := by simp [addEquivCircMul_def]

@[simp] theorem addEquivCircMul_zero_right [Fintype k] (φ₁ : Matrix m k R ≃+ Matrix m k R)
    (φ₂ : Matrix k l R ≃+ Matrix k l R) (φ₃ : Matrix m l R ≃+ Matrix m l R) (A : Matrix m k R) :
    addEquivCircMul φ₁ φ₂ φ₃ A 0 = 0 := by simp [addEquivCircMul_def]

@[simp] theorem addEquivCircMul_neg_left [Fintype k] (φ₁ : Matrix m k R ≃+ Matrix m k R)
    (φ₂ : Matrix k l R ≃+ Matrix k l R) (φ₃ : Matrix m l R ≃+ Matrix m l R)
    (A : Matrix m k R) (B : Matrix k l R) :
    addEquivCircMul φ₁ φ₂ φ₃ (-A) B = -addEquivCircMul φ₁ φ₂ φ₃ A B := by simp [addEquivCircMul_def]

@[simp] theorem addEquivCircMul_neg_right [Fintype k] (φ₁ : Matrix m k R ≃+ Matrix m k R)
    (φ₂ : Matrix k l R ≃+ Matrix k l R) (φ₃ : Matrix m l R ≃+ Matrix m l R)
    (A : Matrix m k R) (B : Matrix k l R) :
    addEquivCircMul φ₁ φ₂ φ₃ A (-B) = -addEquivCircMul φ₁ φ₂ φ₃ A B := by simp [addEquivCircMul_def]

@[simp] theorem addEquivStarMul_add_left [Fintype k] (φ₁ : Matrix m k R ≃+ Matrix m k R)
    (φ₂ : Matrix k l R ≃+ Matrix k l R) (φ₃ : Matrix m l R ≃+ Matrix m l R)
    (A₁ A₂ : Matrix m k R) (B : Matrix k l R) :
    addEquivStarMul φ₁ φ₂ φ₃ (A₁ + A₂) B =
      addEquivStarMul φ₁ φ₂ φ₃ A₁ B + addEquivStarMul φ₁ φ₂ φ₃ A₂ B := by
  rw [addEquivStarMul_def, map_add, Matrix.add_mul, map_add]; rfl

@[simp] theorem addEquivStarMul_add_right [Fintype k] (φ₁ : Matrix m k R ≃+ Matrix m k R)
    (φ₂ : Matrix k l R ≃+ Matrix k l R) (φ₃ : Matrix m l R ≃+ Matrix m l R)
    (A : Matrix m k R) (B₁ B₂ : Matrix k l R) :
    addEquivStarMul φ₁ φ₂ φ₃ A (B₁ + B₂) =
      addEquivStarMul φ₁ φ₂ φ₃ A B₁ + addEquivStarMul φ₁ φ₂ φ₃ A B₂ := by
  rw [addEquivStarMul_def, map_add, Matrix.mul_add, map_add]; rfl

@[simp] theorem addEquivStarMul_zero_left [Fintype k] (φ₁ : Matrix m k R ≃+ Matrix m k R)
    (φ₂ : Matrix k l R ≃+ Matrix k l R) (φ₃ : Matrix m l R ≃+ Matrix m l R) (B : Matrix k l R) :
    addEquivStarMul φ₁ φ₂ φ₃ 0 B = 0 := by simp [addEquivStarMul_def]

@[simp] theorem addEquivStarMul_zero_right [Fintype k] (φ₁ : Matrix m k R ≃+ Matrix m k R)
    (φ₂ : Matrix k l R ≃+ Matrix k l R) (φ₃ : Matrix m l R ≃+ Matrix m l R) (A : Matrix m k R) :
    addEquivStarMul φ₁ φ₂ φ₃ A 0 = 0 := by simp [addEquivStarMul_def]

@[simp] theorem addEquivStarMul_neg_left [Fintype k] (φ₁ : Matrix m k R ≃+ Matrix m k R)
    (φ₂ : Matrix k l R ≃+ Matrix k l R) (φ₃ : Matrix m l R ≃+ Matrix m l R)
    (A : Matrix m k R) (B : Matrix k l R) :
    addEquivStarMul φ₁ φ₂ φ₃ (-A) B = -addEquivStarMul φ₁ φ₂ φ₃ A B := by simp [addEquivStarMul_def]

@[simp] theorem addEquivStarMul_neg_right [Fintype k] (φ₁ : Matrix m k R ≃+ Matrix m k R)
    (φ₂ : Matrix k l R ≃+ Matrix k l R) (φ₃ : Matrix m l R ≃+ Matrix m l R)
    (A : Matrix m k R) (B : Matrix k l R) :
    addEquivStarMul φ₁ φ₂ φ₃ A (-B) = -addEquivStarMul φ₁ φ₂ φ₃ A B := by simp [addEquivStarMul_def]

/-- Generalized associativity of `Matrix.addEquivCircMul` across compatible matrix sizes. -/
theorem addEquivCircMul_assoc [Fintype k] [Fintype l]
    (φ_mk : Matrix m k R ≃+ Matrix m k R) (φ_kl : Matrix k l R ≃+ Matrix k l R)
    (φ_lp : Matrix l p R ≃+ Matrix l p R) (φ_ml : Matrix m l R ≃+ Matrix m l R)
    (φ_kp : Matrix k p R ≃+ Matrix k p R) (φ_mp : Matrix m p R ≃+ Matrix m p R)
    (A : Matrix m k R) (B : Matrix k l R) (C : Matrix l p R) :
    addEquivCircMul φ_ml φ_lp φ_mp (addEquivCircMul φ_mk φ_kl φ_ml A B) C =
      addEquivCircMul φ_mk φ_kp φ_mp A (addEquivCircMul φ_kl φ_lp φ_kp B C) := by
  simp [addEquivCircMul_def, Matrix.mul_assoc]

/-- Generalized associativity of `Matrix.addEquivStarMul` across compatible matrix sizes. -/
theorem addEquivStarMul_assoc [Fintype k] [Fintype l]
    (φ_mk : Matrix m k R ≃+ Matrix m k R) (φ_kl : Matrix k l R ≃+ Matrix k l R)
    (φ_lp : Matrix l p R ≃+ Matrix l p R) (φ_ml : Matrix m l R ≃+ Matrix m l R)
    (φ_kp : Matrix k p R ≃+ Matrix k p R) (φ_mp : Matrix m p R ≃+ Matrix m p R)
    (A : Matrix m k R) (B : Matrix k l R) (C : Matrix l p R) :
    addEquivStarMul φ_ml φ_lp φ_mp (addEquivStarMul φ_mk φ_kl φ_ml A B) C =
      addEquivStarMul φ_mk φ_kp φ_mp A (addEquivStarMul φ_kl φ_lp φ_kp B C) := by
  simp [addEquivStarMul_def, Matrix.mul_assoc]

end GeneralAddEquivProducts

section ConcreteTwoByTwoExamples

variable {R : Type*} [Ring R]

/-- Explicit formula for the multiplication on `2 × 2` matrices over `[Ring R]` transported
along the transpose additive equivalence `Matrix.transposeAddEquiv`. -/
theorem transposeAddEquiv_transportedMul_fin2 (a b c d a' b' c' d' : R) :
    AddEquiv.transportedMul (Matrix.transposeAddEquiv (Fin 2) (Fin 2) R)
      (Matrix.of ![![a, b], ![c, d]]) (Matrix.of ![![a', b'], ![c', d']]) =
      Matrix.of ![![a * a' + c * b', b * a' + d * b'],
                  ![a * c' + c * d', b * c' + d * d']] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [AddEquiv.transportedMul_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Additive equivalence on `2 × 2` matrices cyclically shifting the four entries via
`![![a, b], ![c, d]] ↦ ![![b, c], ![d, a]]`. -/
def cyclicEntryShift2AddEquiv : Matrix (Fin 2) (Fin 2) R ≃+ Matrix (Fin 2) (Fin 2) R where
  toFun A := Matrix.of ![![A 0 1, A 1 0], ![A 1 1, A 0 0]]
  invFun A := Matrix.of ![![A 1 1, A 0 0], ![A 0 1, A 1 0]]
  left_inv A := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  right_inv A := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_add' A B := by ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem cyclicEntryShift2AddEquiv_def (A : Matrix (Fin 2) (Fin 2) R) :
    cyclicEntryShift2AddEquiv A = Matrix.of ![![A 0 1, A 1 0], ![A 1 1, A 0 0]] := rfl

@[simp]
theorem cyclicEntryShift2AddEquiv_of (a b c d : R) :
    cyclicEntryShift2AddEquiv (Matrix.of ![![a, b], ![c, d]]) =
      Matrix.of ![![b, c], ![d, a]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem cyclicEntryShift2AddEquiv_symm_of (a b c d : R) :
    cyclicEntryShift2AddEquiv.symm (Matrix.of ![![a, b], ![c, d]]) =
      Matrix.of ![![d, a], ![b, c]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Explicit formula for the multiplication on `2 × 2` matrices over `[Ring R]` transported
along `Matrix.cyclicEntryShift2AddEquiv`. -/
theorem cyclicEntryShift2AddEquiv_transportedMul (a b c d a' b' c' d' : R) :
    AddEquiv.transportedMul (cyclicEntryShift2AddEquiv (R := R))
      (Matrix.of ![![a, b], ![c, d]]) (Matrix.of ![![a', b'], ![c', d']]) =
      Matrix.of ![![d * a' + a * c', b * d' + c * b'],
                  ![b * a' + c * c', d * d' + a * b']] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [AddEquiv.transportedMul_apply, cyclicEntryShift2AddEquiv]

end ConcreteTwoByTwoExamples

section RowAutProducts

variable {n k l p : ℕ} {R : Type*} [Ring R]

private theorem ringAut_zpow_apply_zpow (θ : R ≃+* R) (a b : ℤ) (x : R) :
    (θ ^ a) ((θ ^ b) x) = (θ ^ (a + b)) x := by
  rw [zpow_add]; rfl

/-- Additive equivalence on `Fin n × Fin k` matrices applying `(θ ^ (i : ℤ))` entrywise to
row `i`. Since `Fin n` is `0`-indexed in Lean (`i ∈ {0, …, n - 1}`), `(i : ℤ)` matches the
`1`-indexed exponent `i - 1` for `1 ≤ i ≤ n`. -/
def rowAutAddEquiv (θ : R ≃+* R) : Matrix (Fin n) (Fin k) R ≃+ Matrix (Fin n) (Fin k) R where
  toFun A := Matrix.of fun (i : Fin n) (j : Fin k) ↦ (θ ^ (i : ℤ)) (A i j)
  invFun A := Matrix.of fun (i : Fin n) (j : Fin k) ↦ (θ ^ (-(i : ℤ))) (A i j)
  left_inv A := by
    ext i j
    change (θ ^ (-(i : ℤ))) ((θ ^ (i : ℤ)) (A i j)) = A i j
    rw [ringAut_zpow_apply_zpow, neg_add_cancel, zpow_zero]; rfl
  right_inv A := by
    ext i j
    change (θ ^ (i : ℤ)) ((θ ^ (-(i : ℤ))) (A i j)) = A i j
    rw [ringAut_zpow_apply_zpow, add_neg_cancel, zpow_zero]; rfl
  map_add' A B := by ext i j; exact map_add (θ ^ (i : ℤ)) (A i j) (B i j)

theorem rowAutAddEquiv_def (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R) :
    rowAutAddEquiv θ A = Matrix.of fun (i : Fin n) (j : Fin k) ↦ (θ ^ (i : ℤ)) (A i j) := rfl

@[simp, grind =] theorem rowAutAddEquiv_apply (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R)
    (i : Fin n) (j : Fin k) :
    rowAutAddEquiv θ A i j = (θ ^ (i : ℤ)) (A i j) := rfl

@[simp, grind =] theorem rowAutAddEquiv_symm_apply (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R)
    (i : Fin n) (j : Fin k) :
    (rowAutAddEquiv θ).symm A i j = (θ ^ (-(i : ℤ))) (A i j) := rfl

@[simp] theorem rowAutAddEquiv_refl :
    rowAutAddEquiv (RingEquiv.refl R) = AddEquiv.refl (Matrix (Fin n) (Fin k) R) := by
  ext A i j
  change ((1 : R ≃+* R) ^ (i : ℤ)) (A i j) = A i j
  rw [one_zpow]; rfl

@[simp] theorem rowAutAddEquiv_symm (θ : R ≃+* R) :
    (rowAutAddEquiv θ : Matrix (Fin n) (Fin k) R ≃+ Matrix (Fin n) (Fin k) R).symm =
      rowAutAddEquiv θ.symm := by
  ext A i j
  simp only [rowAutAddEquiv_symm_apply, rowAutAddEquiv_apply]
  change (θ ^ (-(i : ℤ))) (A i j) = (θ⁻¹ ^ (i : ℤ)) (A i j)
  rw [inv_zpow, zpow_neg]

@[simp] theorem rowAutAddEquiv_symm_self (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R) :
    rowAutAddEquiv θ.symm (rowAutAddEquiv θ A) = A := by
  rw [← rowAutAddEquiv_symm]; exact (rowAutAddEquiv θ).symm_apply_apply A

@[simp] theorem rowAutAddEquiv_self_symm (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R) :
    rowAutAddEquiv θ (rowAutAddEquiv θ.symm A) = A := by
  rw [← rowAutAddEquiv_symm]; exact (rowAutAddEquiv θ).apply_symm_apply A

@[simp] theorem rowAutAddEquiv_one (θ : R ≃+* R) :
    rowAutAddEquiv θ (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

theorem rowAutAddEquiv_symm_one (θ : R ≃+* R) :
    (rowAutAddEquiv θ).symm (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [rowAutAddEquiv_symm, rowAutAddEquiv_one]

/-- Rectangular `∘`-product of matrices induced by a ring automorphism `θ : R ≃+* R` via
`Matrix.rowAutAddEquiv θ`. -/
def autCircMul (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R) (B : Matrix (Fin k) (Fin l) R) :
    Matrix (Fin n) (Fin l) R :=
  addEquivCircMul (rowAutAddEquiv θ) (rowAutAddEquiv θ) (rowAutAddEquiv θ) A B

/-- Rectangular `*`-product of matrices induced by a ring automorphism `θ : R ≃+* R` via
`Matrix.rowAutAddEquiv θ`. -/
def autStarMul (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R) (B : Matrix (Fin k) (Fin l) R) :
    Matrix (Fin n) (Fin l) R :=
  addEquivStarMul (rowAutAddEquiv θ) (rowAutAddEquiv θ) (rowAutAddEquiv θ) A B

theorem autCircMul_def (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R)
    (B : Matrix (Fin k) (Fin l) R) :
    autCircMul θ A B =
      addEquivCircMul (rowAutAddEquiv θ) (rowAutAddEquiv θ) (rowAutAddEquiv θ) A B := rfl

theorem autStarMul_def (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R)
    (B : Matrix (Fin k) (Fin l) R) :
    autStarMul θ A B =
      addEquivStarMul (rowAutAddEquiv θ) (rowAutAddEquiv θ) (rowAutAddEquiv θ) A B := rfl

/-- On square `n × n` matrices, `Matrix.autStarMul θ` agrees with the multiplication
transported along `Matrix.rowAutAddEquiv θ`. -/
theorem autStarMul_eq_transportedMul (θ : R ≃+* R) (A B : Matrix (Fin n) (Fin n) R) :
    autStarMul θ A B = AddEquiv.transportedMul (rowAutAddEquiv θ) A B := rfl

/-- Explicit entrywise formula for `Matrix.autCircMul θ A B`:
`(A ∘ B) i j = ∑ r, A i r * (θ ^ ((r : ℤ) - (i : ℤ))) (B r j)`. -/
@[simp, grind =] theorem autCircMul_apply (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R)
    (B : Matrix (Fin k) (Fin l) R) (i : Fin n) (j : Fin l) :
    autCircMul θ A B i j = ∑ r : Fin k, A i r * (θ ^ ((r : ℤ) - (i : ℤ))) (B r j) := by
  rw [autCircMul_def, addEquivCircMul_def, rowAutAddEquiv_symm_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [rowAutAddEquiv_apply, rowAutAddEquiv_apply, map_mul, ringAut_zpow_apply_zpow,
    ringAut_zpow_apply_zpow]
  have hi : -(i : ℤ) + (i : ℤ) = 0 := neg_add_cancel (i : ℤ)
  have hr : -(i : ℤ) + (r : ℤ) = (r : ℤ) - (i : ℤ) := by omega
  rw [hi, hr, zpow_zero]; rfl

/-- Explicit entrywise formula for `Matrix.autStarMul θ A B`:
`(A * B) i j = ∑ r, A i r * (θ ^ ((i : ℤ) - (r : ℤ))) (B r j)`. -/
@[simp, grind =] theorem autStarMul_apply (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R)
    (B : Matrix (Fin k) (Fin l) R) (i : Fin n) (j : Fin l) :
    autStarMul θ A B i j = ∑ r : Fin k, A i r * (θ ^ ((i : ℤ) - (r : ℤ))) (B r j) := by
  rw [autStarMul_def, addEquivStarMul_def, rowAutAddEquiv_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [rowAutAddEquiv_symm_apply, rowAutAddEquiv_symm_apply, map_mul, ringAut_zpow_apply_zpow,
    ringAut_zpow_apply_zpow]
  have hi : (i : ℤ) + -(i : ℤ) = 0 := add_neg_cancel (i : ℤ)
  have hr : (i : ℤ) + -(r : ℤ) = (i : ℤ) - (r : ℤ) := sub_eq_add_neg (i : ℤ) (r : ℤ)
  rw [hi, hr, zpow_zero]; rfl

/-- Entrywise formula for the square-matrix product transported along `Matrix.rowAutAddEquiv θ`. -/
theorem rowAutAddEquiv_transportedMul_apply (θ : R ≃+* R) (A B : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    AddEquiv.transportedMul (rowAutAddEquiv θ) A B i j =
      ∑ r : Fin n, A i r * (θ ^ ((i : ℤ) - (r : ℤ))) (B r j) :=
  autStarMul_apply θ A B i j

@[simp] theorem autCircMul_refl (A : Matrix (Fin n) (Fin k) R) (B : Matrix (Fin k) (Fin l) R) :
    autCircMul (RingEquiv.refl R) A B = A * B := by simp [autCircMul_def]

@[simp] theorem autStarMul_refl (A : Matrix (Fin n) (Fin k) R) (B : Matrix (Fin k) (Fin l) R) :
    autStarMul (RingEquiv.refl R) A B = A * B := by simp [autStarMul_def]

@[simp] theorem autCircMul_symm_eq_autStarMul (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R)
    (B : Matrix (Fin k) (Fin l) R) :
    autCircMul θ.symm A B = autStarMul θ A B := by
  simp [autCircMul_def, autStarMul_def, ← rowAutAddEquiv_symm]

@[simp] theorem autStarMul_symm_eq_autCircMul (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R)
    (B : Matrix (Fin k) (Fin l) R) :
    autStarMul θ.symm A B = autCircMul θ A B := by
  simp [autCircMul_def, autStarMul_def, ← rowAutAddEquiv_symm]

@[simp] theorem autCircMul_add (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R)
    (B₁ B₂ : Matrix (Fin k) (Fin l) R) :
    autCircMul θ A (B₁ + B₂) = autCircMul θ A B₁ + autCircMul θ A B₂ :=
  addEquivCircMul_add_right _ _ _ A B₁ B₂

@[simp] theorem add_autCircMul (θ : R ≃+* R) (A₁ A₂ : Matrix (Fin n) (Fin k) R)
    (B : Matrix (Fin k) (Fin l) R) :
    autCircMul θ (A₁ + A₂) B = autCircMul θ A₁ B + autCircMul θ A₂ B :=
  addEquivCircMul_add_left _ _ _ A₁ A₂ B

@[simp] theorem autStarMul_add (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R)
    (B₁ B₂ : Matrix (Fin k) (Fin l) R) :
    autStarMul θ A (B₁ + B₂) = autStarMul θ A B₁ + autStarMul θ A B₂ :=
  addEquivStarMul_add_right _ _ _ A B₁ B₂

@[simp] theorem add_autStarMul (θ : R ≃+* R) (A₁ A₂ : Matrix (Fin n) (Fin k) R)
    (B : Matrix (Fin k) (Fin l) R) :
    autStarMul θ (A₁ + A₂) B = autStarMul θ A₁ B + autStarMul θ A₂ B :=
  addEquivStarMul_add_left _ _ _ A₁ A₂ B

@[simp] theorem autCircMul_zero (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R) :
    autCircMul θ A (0 : Matrix (Fin k) (Fin l) R) = 0 :=
  addEquivCircMul_zero_right _ _ _ A

@[simp] theorem zero_autCircMul (θ : R ≃+* R) (B : Matrix (Fin k) (Fin l) R) :
    autCircMul θ (0 : Matrix (Fin n) (Fin k) R) B = 0 :=
  addEquivCircMul_zero_left _ _ _ B

@[simp] theorem autStarMul_zero (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R) :
    autStarMul θ A (0 : Matrix (Fin k) (Fin l) R) = 0 :=
  addEquivStarMul_zero_right _ _ _ A

@[simp] theorem zero_autStarMul (θ : R ≃+* R) (B : Matrix (Fin k) (Fin l) R) :
    autStarMul θ (0 : Matrix (Fin n) (Fin k) R) B = 0 :=
  addEquivStarMul_zero_left _ _ _ B

@[simp] theorem neg_autCircMul (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R)
    (B : Matrix (Fin k) (Fin l) R) :
    autCircMul θ (-A) B = -autCircMul θ A B :=
  addEquivCircMul_neg_left _ _ _ A B

@[simp] theorem autCircMul_neg (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R)
    (B : Matrix (Fin k) (Fin l) R) :
    autCircMul θ A (-B) = -autCircMul θ A B :=
  addEquivCircMul_neg_right _ _ _ A B

@[simp] theorem neg_autStarMul (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R)
    (B : Matrix (Fin k) (Fin l) R) :
    autStarMul θ (-A) B = -autStarMul θ A B :=
  addEquivStarMul_neg_left _ _ _ A B

@[simp] theorem autStarMul_neg (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R)
    (B : Matrix (Fin k) (Fin l) R) :
    autStarMul θ A (-B) = -autStarMul θ A B :=
  addEquivStarMul_neg_right _ _ _ A B

/-- Left `R`-linearity of `Matrix.autCircMul` over any (possibly non-commutative) ring `R`. -/
@[simp] theorem smul_autCircMul (θ : R ≃+* R) (c : R) (A : Matrix (Fin n) (Fin k) R)
    (B : Matrix (Fin k) (Fin l) R) :
    autCircMul θ (c • A) B = c • autCircMul θ A B := by
  ext i j
  simp only [autCircMul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Left `R`-linearity of `Matrix.autStarMul` over any (possibly non-commutative) ring `R`. -/
@[simp] theorem smul_autStarMul (θ : R ≃+* R) (c : R) (A : Matrix (Fin n) (Fin k) R)
    (B : Matrix (Fin k) (Fin l) R) :
    autStarMul θ (c • A) B = c • autStarMul θ A B := by
  ext i j
  simp only [autStarMul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Associativity of `Matrix.autCircMul` across compatible rectangular matrix dimensions. -/
theorem autCircMul_assoc (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R)
    (B : Matrix (Fin k) (Fin l) R) (C : Matrix (Fin l) (Fin p) R) :
    autCircMul θ (autCircMul θ A B) C = autCircMul θ A (autCircMul θ B C) :=
  addEquivCircMul_assoc _ _ _ _ _ _ A B C

/-- Associativity of `Matrix.autStarMul` across compatible rectangular matrix dimensions. -/
theorem autStarMul_assoc (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R)
    (B : Matrix (Fin k) (Fin l) R) (C : Matrix (Fin l) (Fin p) R) :
    autStarMul θ (autStarMul θ A B) C = autStarMul θ A (autStarMul θ B C) :=
  addEquivStarMul_assoc _ _ _ _ _ _ A B C

@[simp] theorem one_autCircMul (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R) :
    autCircMul θ (1 : Matrix (Fin n) (Fin n) R) A = A := by
  simp [autCircMul_def, addEquivCircMul_def]

@[simp] theorem autCircMul_one (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R) :
    autCircMul θ A (1 : Matrix (Fin k) (Fin k) R) = A := by
  simp [autCircMul_def, addEquivCircMul_def]

@[simp] theorem one_autStarMul (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R) :
    autStarMul θ (1 : Matrix (Fin n) (Fin n) R) A = A := by
  simp [autStarMul_def, addEquivStarMul_def]

@[simp] theorem autStarMul_one (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R) :
    autStarMul θ A (1 : Matrix (Fin k) (Fin k) R) = A := by
  simp [autStarMul_def, addEquivStarMul_def]

/-- Ring isomorphism from `Matrix (Fin n) (Fin n) R` (with usual matrix multiplication) to
`AddEquiv.MulTransport (Matrix.rowAutAddEquiv θ)` (with multiplication `Matrix.autStarMul θ`). -/
def rowAutStarRingEquiv (θ : R ≃+* R) :
    Matrix (Fin n) (Fin n) R ≃+*
      AddEquiv.MulTransport (rowAutAddEquiv (n := n) (k := n) θ) :=
  AddEquiv.mulTransportRingEquiv (rowAutAddEquiv (n := n) (k := n) θ)

theorem rowAutStarRingEquiv_def (θ : R ≃+* R) (A : Matrix (Fin n) (Fin n) R) :
    rowAutStarRingEquiv θ A =
      AddEquiv.MulTransport.ofVal (rowAutAddEquiv (n := n) (k := n) θ A) := rfl

@[simp, grind =]
theorem rowAutStarRingEquiv_apply (θ : R ≃+* R) (A : Matrix (Fin n) (Fin n) R) :
    rowAutStarRingEquiv θ A =
      AddEquiv.MulTransport.ofVal (rowAutAddEquiv (n := n) (k := n) θ A) := rfl

@[simp, grind =]
theorem val_rowAutStarRingEquiv_apply (θ : R ≃+* R) (A : Matrix (Fin n) (Fin n) R) :
    (rowAutStarRingEquiv θ A).val = rowAutAddEquiv (n := n) (k := n) θ A := rfl

@[simp, grind =]
theorem rowAutStarRingEquiv_symm_apply (θ : R ≃+* R)
    (X : AddEquiv.MulTransport (rowAutAddEquiv (n := n) (k := n) θ)) :
    (rowAutStarRingEquiv θ).symm X = (rowAutAddEquiv (n := n) (k := n) θ).symm X.val := rfl

/-- The multiplicative identity of `AddEquiv.MulTransport (Matrix.rowAutAddEquiv θ)` is the
standard identity matrix `1`. -/
theorem val_one_mulTransport_rowAutAddEquiv (θ : R ≃+* R) :
    (1 : AddEquiv.MulTransport (rowAutAddEquiv (n := n) (k := n) θ)).val = 1 := by simp

theorem rowAutAddEquiv_mul (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R)
    (B : Matrix (Fin k) (Fin l) R) :
    rowAutAddEquiv θ (A * B) = autStarMul θ (rowAutAddEquiv θ A) (rowAutAddEquiv θ B) := by
  simp [autStarMul_def, addEquivStarMul_def]

theorem rowAutAddEquiv_symm_mul (θ : R ≃+* R) (A : Matrix (Fin n) (Fin k) R)
    (B : Matrix (Fin k) (Fin l) R) :
    (rowAutAddEquiv θ).symm (A * B) =
      autCircMul θ ((rowAutAddEquiv θ).symm A) ((rowAutAddEquiv θ).symm B) := by
  simp [autCircMul_def, addEquivCircMul_def]

/-- Right inverse characterization for `Matrix.autStarMul`: `B` is a right inverse of
`(rowAutAddEquiv θ).symm A` in the standard matrix ring if and only if `rowAutAddEquiv θ B`
is a right `*`-inverse of `A`. -/
theorem autStarMul_rowAutAddEquiv_eq_one_iff (θ : R ≃+* R) (A B : Matrix (Fin n) (Fin n) R) :
    (rowAutAddEquiv θ).symm A * B = 1 ↔ autStarMul θ A (rowAutAddEquiv θ B) = 1 := by
  rw [autStarMul_def, addEquivStarMul_def, AddEquiv.symm_apply_apply]
  exact ⟨fun h ↦ by rw [h, rowAutAddEquiv_one],
    fun h ↦ (rowAutAddEquiv θ).injective (by rw [h, rowAutAddEquiv_one])⟩

/-- Left inverse characterization for `Matrix.autStarMul`: `B` is a left inverse of
`(rowAutAddEquiv θ).symm A` in the standard matrix ring if and only if `rowAutAddEquiv θ B`
is a left `*`-inverse of `A`. -/
theorem rowAutAddEquiv_autStarMul_eq_one_iff (θ : R ≃+* R) (A B : Matrix (Fin n) (Fin n) R) :
    B * (rowAutAddEquiv θ).symm A = 1 ↔ autStarMul θ (rowAutAddEquiv θ B) A = 1 := by
  rw [autStarMul_def, addEquivStarMul_def, AddEquiv.symm_apply_apply]
  exact ⟨fun h ↦ by rw [h, rowAutAddEquiv_one],
    fun h ↦ (rowAutAddEquiv θ).injective (by rw [h, rowAutAddEquiv_one])⟩

/-- An `n × n` matrix `A` is invertible under the `*`-multiplication `Matrix.autStarMul θ`
if and only if `(Matrix.rowAutAddEquiv θ).symm A` is invertible in the standard matrix ring. -/
theorem isUnit_mulTransport_rowAutAddEquiv_iff (θ : R ≃+* R) (A : Matrix (Fin n) (Fin n) R) :
    IsUnit (AddEquiv.MulTransport.ofVal A :
      AddEquiv.MulTransport (rowAutAddEquiv (n := n) (k := n) θ)) ↔
      IsUnit ((rowAutAddEquiv (n := n) (k := n) θ).symm A) :=
  AddEquiv.isUnit_mulTransport_ofVal_iff (rowAutAddEquiv (n := n) (k := n) θ) A

/-- Bundled unit in `(Matrix (Fin n) (Fin n) R, *)` transported from a unit of the standard
matrix ring via `Matrix.rowAutAddEquiv θ`. -/
def mulTransportRowAutUnit (θ : R ≃+* R) (u : (Matrix (Fin n) (Fin n) R)ˣ) :
    (AddEquiv.MulTransport (rowAutAddEquiv (n := n) (k := n) θ))ˣ :=
  AddEquiv.mulTransportUnitsEquiv (rowAutAddEquiv (n := n) (k := n) θ) u

/-- Explicit inverse formula in `(Matrix (Fin n) (Fin n) R, *)`: if `u` is a unit of the
standard matrix ring, then the inverse of `mulTransportRowAutUnit θ u` has underlying matrix
`rowAutAddEquiv θ (↑u⁻¹)`. -/
@[simp]
theorem val_inv_mulTransportRowAutUnit (θ : R ≃+* R) (u : (Matrix (Fin n) (Fin n) R)ˣ) :
    ((mulTransportRowAutUnit θ u)⁻¹).val.val =
      rowAutAddEquiv (n := n) (k := n) θ (↑u⁻¹ : Matrix (Fin n) (Fin n) R) :=
  AddEquiv.val_inv_mulTransportUnitsEquiv_apply (rowAutAddEquiv (n := n) (k := n) θ) u

end RowAutProducts

section RightNonlinearityWitness

private theorem exists_galoisField_two_two_sq_ne : ∃ c : GaloisField 2 2, c ^ 2 ≠ c := by
  classical
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  have hnot_all : ¬ ∀ c : GaloisField 2 2, c ^ 2 = c := by
    intro hall
    let S : Finset (GaloisField 2 2) := {0, 1}
    have hmem : ∀ c : GaloisField 2 2, c ∈ S := by
      intro c
      have hmul : c * (c - 1) = 0 := by
        calc
          c * (c - 1) = c ^ 2 - c := by ring
          _ = 0 := sub_eq_zero.mpr (hall c)
      rcases mul_eq_zero.mp hmul with rfl | hc1
      · simp [S]
      · simp [S, sub_eq_zero.mp hc1]
    let instFin : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
    have huniv : (@Finset.univ (GaloisField 2 2) instFin) ⊆ S := fun c _ ↦ hmem c
    have hle : Nat.card (GaloisField 2 2) ≤ 2 := by
      calc
        Nat.card (GaloisField 2 2) = @Fintype.card (GaloisField 2 2) instFin :=
          @Nat.card_eq_fintype_card (GaloisField 2 2) instFin
        _ = (@Finset.univ (GaloisField 2 2) instFin).card := rfl
        _ ≤ S.card := Finset.card_le_card huniv
        _ ≤ 2 := Finset.card_insert_le 0 {1}
    omega
  push Not at hnot_all
  exact hnot_all

/-- Concrete witness over `GaloisField 2 2` (i.e. `𝔽₄`) with the Frobenius automorphism
showing that `Matrix.autStarMul` is not right `R`-linear in general. -/
theorem exists_autStarMul_smul_ne :
    ∃ (c : GaloisField 2 2) (A B : Matrix (Fin 2) (Fin 2) (GaloisField 2 2)),
      autStarMul (frobeniusEquiv (GaloisField 2 2) 2) A (c • B) ≠
        c • autStarMul (frobeniusEquiv (GaloisField 2 2) 2) A B := by
  obtain ⟨c, hc⟩ := exists_galoisField_two_two_sq_ne
  let A : Matrix (Fin 2) (Fin 2) (GaloisField 2 2) := Matrix.of ![![0, 0], ![1, 0]]
  let B : Matrix (Fin 2) (Fin 2) (GaloisField 2 2) := Matrix.of ![![1, 0], ![0, 0]]
  refine ⟨c, A, B, fun heq ↦ hc ?_⟩
  have hentry := congrArg (fun M ↦ M 1 0) heq
  simp only [autStarMul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, A, B,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero, sub_self, zpow_one,
    zpow_zero, one_mul, mul_one, mul_zero, map_zero, add_zero, frobeniusEquiv_def, one_pow]
    at hentry
  exact hentry

/-- Concrete witness over `GaloisField 2 2` (i.e. `𝔽₄`) with the Frobenius automorphism
showing that `Matrix.autCircMul` is not right `R`-linear in general. -/
theorem exists_autCircMul_smul_ne :
    ∃ (c : GaloisField 2 2) (A B : Matrix (Fin 2) (Fin 2) (GaloisField 2 2)),
      autCircMul (frobeniusEquiv (GaloisField 2 2) 2) A (c • B) ≠
        c • autCircMul (frobeniusEquiv (GaloisField 2 2) 2) A B := by
  obtain ⟨c, hc⟩ := exists_galoisField_two_two_sq_ne
  let A : Matrix (Fin 2) (Fin 2) (GaloisField 2 2) := Matrix.of ![![0, 1], ![0, 0]]
  let B : Matrix (Fin 2) (Fin 2) (GaloisField 2 2) := Matrix.of ![![0, 0], ![1, 0]]
  refine ⟨c, A, B, fun heq ↦ hc ?_⟩
  have hentry := congrArg (fun M ↦ M 0 0) heq
  simp only [autCircMul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, A, B,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero, zpow_one, zpow_zero,
    one_mul, mul_one, mul_zero, map_zero, zero_add, frobeniusEquiv_def, one_pow] at hentry
  exact hentry

end RightNonlinearityWitness

end Matrix

end Papers.arxiv_2411_09829
