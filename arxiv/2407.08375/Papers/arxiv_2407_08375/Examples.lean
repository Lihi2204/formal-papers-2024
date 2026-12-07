module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Dias, Bruno Dinis,
   "Flasque Meadows", arXiv:2407.08375 (v1), https://arxiv.org/abs/2407.08375.
   Dedicated to the public domain (2024) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Minimal
public import Mathlib.Order.Preorder.Finite
public import Papers.arxiv_2407_08375.Flasque

import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Concrete Flasque Meadows, Boolean-Cube Product Ideals, and Separation Counterexamples

Concrete directed-lattice and ring-ideal examples and counterexamples accompanying Section 3 of
João Dias and Bruno Dinis, *Flasque Meadows* (`arXiv:2407.08375v1`):
1. **Flasque common meadow on `ℤ₂ × ℤ₂` with `(π₁, π₂)`** (`PreMeadow.zmod2PairPi1Pi2System`):
   diamond lattice with `ZMod 2 × ZMod 2` at `.top`/`.mid` and `(fst, snd)` onto `ZMod 2`, giving a
   flasque common meadow whose top fiber is not a field.
2. **Eight-vertex ring-ideal meadow `M(ℤ₂ × ℤ₃ × ℤ₅)`** (`PreMeadow.Z2Z3Z5`,
   `PreMeadow.z2z3z5Ideal`, `PreMeadow.z2z3z5IdealOrderIso`, `PreMeadow.z2z3z5ZeroMulOrderIso`):
   flasque Artinian common meadow `RingIdealMeadow Z2Z3Z5` with `Nat.card (Ideal Z2Z3Z5) = 8` and
   explicit ring isomorphisms of all eight quotient rings and fibers to `ZMod 2 × ZMod 3 × ZMod 5`,
   `ZMod 2 × ZMod 3`, `ZMod 2 × ZMod 5`, `ZMod 3 × ZMod 5`, `ZMod 2`, `ZMod 3`, `ZMod 5`, `PUnit`.
3. **Flasque pre-meadow with `abf` that is not a common meadow**
   (`PreMeadow.zmod2PairPi1Pi1System`): `(fst, fst)` on `ZMod 2 × ZMod 2` preserves flasqueness
   while `unitIndices .top (1, 0) = {.left, .right, .bot}` has no greatest element.
4. **Common meadow that is not flasque** (`PreMeadow.intRealPairDiamondSystem`): `ℤ` above
   `ℝ × ℝ` via `n ↦ ((n : ℝ), (n : ℝ))` and `(fst, snd)` onto `ℝ` yields a common meadow that is
   not flasque since `(1, 0)` is outside the diagonal image of `ℤ`.
5. **Sharpness counterexample for the top-fiber unit-locus criterion without flasqueness**
   (`PreMeadow.zmod2DiagPi1Pi1System`): `ZMod 2` above `ZMod 2 × ZMod 2` via `a ↦ (a, a)` and
   `(fst, fst)` onto `ZMod 2` is not flasque; every top-fiber element has a greatest element in
   `unitZeros`, yet `⟨.mid, (1, 0)⟩` has two maximal unit-locus elements and no greatest element.

## Main declarations
- `PreMeadow.Diamond5.unitIndices_directedRingLattice_top`,
  `PreMeadow.Diamond5.unitIndices_directedRingLattice_mid`,
  `PreMeadow.Diamond5.unitIndices_directedRingLattice_left`,
  `PreMeadow.Diamond5.unitIndices_directedRingLattice_right`,
  `PreMeadow.Diamond5.unitIndices_directedRingLattice_bot`
- `PreMeadow.zmod2PairPi1Pi2System`, `PreMeadow.isFlasque_zmod2PairPi1Pi2System`,
  `PreMeadow.isCommonMeadow_zmod2PairPi1Pi2System`, `PreMeadow.commonMeadowZmod2PairPi1Pi2`,
  `PreMeadow.not_isField_fiberTop_zmod2PairPi1Pi2System`
- `PreMeadow.Z2Z3Z5`, `PreMeadow.isFlasque_ringIdealMeadow_z2z3z5`,
  `PreMeadow.isCommonMeadow_ringIdealMeadow_z2z3z5`, `PreMeadow.commonMeadowRingIdealZ2Z3Z5`,
  `PreMeadow.z2z3z5Ideal`, `PreMeadow.z2z3z5IdealOrderIso`, `PreMeadow.z2z3z5ZeroMulOrderIso`,
  `PreMeadow.card_ideal_z2z3z5`, `PreMeadow.card_zeroMul_ringIdealMeadow_z2z3z5`,
  `PreMeadow.z2z3z5QuotEquivTTT`–`PreMeadow.z2z3z5QuotEquivFFF`,
  `PreMeadow.z2z3z5FiberEquivTTT`–`PreMeadow.z2z3z5FiberEquivFFF`
- `PreMeadow.zmod2PairPi1Pi1System`, `PreMeadow.isFlasque_zmod2PairPi1Pi1System`,
  `PreMeadow.unitIndices_zmod2PairPi1Pi1System_one_zero`,
  `PreMeadow.not_isCommonMeadow_zmod2PairPi1Pi1System`,
  `PreMeadow.exists_isFlasque_not_isCommonMeadow`
- `PreMeadow.intRealPairDiamondSystem`, `PreMeadow.not_mem_range_diagIntReal`,
  `PreMeadow.not_isFlasque_intRealPairDiamondSystem`,
  `PreMeadow.isCommonMeadow_intRealPairDiamondSystem`, `PreMeadow.commonMeadowIntRealPairDiamond`,
  `PreMeadow.exists_commonMeadow_not_isFlasque`
- `PreMeadow.zmod2DiagPi1Pi1System`, `PreMeadow.not_isFlasque_zmod2DiagPi1Pi1System`,
  `PreMeadow.zmod2DiagPi1Pi1FiberTopRingEquiv`,
  `PreMeadow.forall_fiberTop_exists_isGreatest_unitZeros_zmod2DiagPi1Pi1System`,
  `PreMeadow.unitIndices_zmod2DiagPi1Pi1System_mid_one_zero`,
  `PreMeadow.maximal_left_unitIndices_zmod2DiagPi1Pi1System`,
  `PreMeadow.maximal_right_unitIndices_zmod2DiagPi1Pi1System`,
  `PreMeadow.not_exists_isGreatest_unitZeros_zmod2DiagPi1Pi1System_mid_one_zero`,
  `PreMeadow.not_isCommonMeadow_zmod2DiagPi1Pi1System`,
  `PreMeadow.exists_not_isFlasque_fiberTop_unitZeros_greatest_not_isCommonMeadow`

## Source correspondence
`main.tex` (`arXiv:2407.08375v1`, Section 3, lines 380–475, 635–650):
- Lines 380–395: `PreMeadow.zmod2PairPi1Pi2System`, `PreMeadow.isFlasque_zmod2PairPi1Pi2System`,
  `PreMeadow.isCommonMeadow_zmod2PairPi1Pi2System`, `PreMeadow.commonMeadowZmod2PairPi1Pi2`,
  `PreMeadow.not_isField_fiberTop_zmod2PairPi1Pi2System`.
- Lines 398–442: `PreMeadow.Z2Z3Z5`, `PreMeadow.isFlasque_ringIdealMeadow_z2z3z5`,
  `PreMeadow.isCommonMeadow_ringIdealMeadow_z2z3z5`, `PreMeadow.z2z3z5Ideal`,
  `PreMeadow.z2z3z5IdealOrderIso`, `PreMeadow.z2z3z5ZeroMulOrderIso`, `PreMeadow.card_ideal_z2z3z5`,
  `PreMeadow.card_zeroMul_ringIdealMeadow_z2z3z5`, `PreMeadow.z2z3z5QuotEquivTTT`–`FFF`,
  `PreMeadow.z2z3z5FiberEquivTTT`–`FFF`.
- Lines 445–458 (Counterexample 3.4 (1)): `PreMeadow.zmod2PairPi1Pi1System`,
  `PreMeadow.isFlasque_zmod2PairPi1Pi1System`,
  `PreMeadow.unitIndices_zmod2PairPi1Pi1System_one_zero`,
  `PreMeadow.not_isCommonMeadow_zmod2PairPi1Pi1System`,
  `PreMeadow.exists_isFlasque_not_isCommonMeadow`.
- Lines 459–474 (Counterexample 3.4 (2)): `PreMeadow.intRealPairDiamondSystem`,
  `PreMeadow.not_mem_range_diagIntReal`, `PreMeadow.not_isFlasque_intRealPairDiamondSystem`,
  `PreMeadow.isCommonMeadow_intRealPairDiamondSystem`, `PreMeadow.commonMeadowIntRealPairDiamond`,
  `PreMeadow.exists_commonMeadow_not_isFlasque`.
- Lines 635–649 (Counterexample 3.13, sharpness in Theorem 3.12): `PreMeadow.zmod2DiagPi1Pi1System`,
  `PreMeadow.not_isFlasque_zmod2DiagPi1Pi1System`,
  `PreMeadow.forall_fiberTop_exists_isGreatest_unitZeros_zmod2DiagPi1Pi1System`,
  `PreMeadow.unitIndices_zmod2DiagPi1Pi1System_mid_one_zero`,
  `PreMeadow.maximal_left_unitIndices_zmod2DiagPi1Pi1System`,
  `PreMeadow.maximal_right_unitIndices_zmod2DiagPi1Pi1System`,
  `PreMeadow.not_isCommonMeadow_zmod2DiagPi1Pi1System`,
  `PreMeadow.exists_not_isFlasque_fiberTop_unitZeros_greatest_not_isCommonMeadow`.
-/

public section

universe u

namespace Papers.arxiv_2407_08375

open _root_.PreMeadow _root_.PreMeadowWithA _root_.CommonMeadow _root_.DirectedRingLattice
  _root_.RingIdealMeadow _root_.SubPreMeadow

namespace PreMeadow

/-! ### Unit-index formulas for `Diamond5.directedRingLattice` and `ZMod 2` helpers -/

namespace Diamond5

section UnitIndices
variable {Rtop Rmid Rleft Rright : Type u}
  [CommRing Rtop] [Nontrivial Rtop] [CommRing Rmid] [Nontrivial Rmid]
  [CommRing Rleft] [Nontrivial Rleft] [CommRing Rright] [Nontrivial Rright]
  (ftop : Rtop →+* Rmid) (fleft : Rmid →+* Rleft) (fright : Rmid →+* Rright)

/-- Description of `(Diamond5.directedRingLattice ftop fleft fright).unitIndices .top x`. -/
theorem unitIndices_directedRingLattice_top (x : Rtop) :
    (directedRingLattice ftop fleft fright).unitIndices .top x =
      {j : Diamond5 | match j with
        | .top => IsUnit x | .mid => IsUnit (ftop x)
        | .left => IsUnit (fleft (ftop x)) | .right => IsUnit (fright (ftop x))
        | .bot => True} := by
  ext j; refine ((directedRingLattice ftop fleft fright).mem_unitIndices_iff).trans ?_
  cases j with
  | top => exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨le_rfl, h⟩⟩
  | mid | left | right => exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by decide, h⟩⟩
  | bot => exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨by decide, isUnit_one⟩⟩

/-- Description of `(Diamond5.directedRingLattice ftop fleft fright).unitIndices .mid x`. -/
theorem unitIndices_directedRingLattice_mid (x : Rmid) :
    (directedRingLattice ftop fleft fright).unitIndices .mid x =
      {j : Diamond5 | match j with
        | .top => False | .mid => IsUnit x
        | .left => IsUnit (fleft x) | .right => IsUnit (fright x) | .bot => True} := by
  ext j; refine ((directedRingLattice ftop fleft fright).mem_unitIndices_iff).trans ?_
  cases j with
  | top => exact ⟨fun ⟨h, _⟩ ↦ h, False.elim⟩
  | mid => exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨le_rfl, h⟩⟩
  | left | right => exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by decide, h⟩⟩
  | bot => exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨by decide, isUnit_one⟩⟩

/-- Description of `(Diamond5.directedRingLattice ftop fleft fright).unitIndices .left x`. -/
theorem unitIndices_directedRingLattice_left (x : Rleft) :
    (directedRingLattice ftop fleft fright).unitIndices .left x =
      {j : Diamond5 | match j with | .left => IsUnit x | .bot => True | _ => False} := by
  ext j; refine ((directedRingLattice ftop fleft fright).mem_unitIndices_iff).trans ?_
  cases j with
  | top | mid | right => exact ⟨fun ⟨h, _⟩ ↦ h, False.elim⟩
  | left => exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨le_rfl, h⟩⟩
  | bot => exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨by decide, isUnit_one⟩⟩

/-- Description of `(Diamond5.directedRingLattice ftop fleft fright).unitIndices .right x`. -/
theorem unitIndices_directedRingLattice_right (x : Rright) :
    (directedRingLattice ftop fleft fright).unitIndices .right x =
      {j : Diamond5 | match j with | .right => IsUnit x | .bot => True | _ => False} := by
  ext j; refine ((directedRingLattice ftop fleft fright).mem_unitIndices_iff).trans ?_
  cases j with
  | top | mid | left => exact ⟨fun ⟨h, _⟩ ↦ h, False.elim⟩
  | right => exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨le_rfl, h⟩⟩
  | bot => exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨by decide, isUnit_one⟩⟩

/-- Description of `(Diamond5.directedRingLattice ftop fleft fright).unitIndices .bot x`. -/
theorem unitIndices_directedRingLattice_bot
    (x : (directedRingLattice ftop fleft fright).ring .bot) :
    (directedRingLattice ftop fleft fright).unitIndices .bot x = {.bot} := by
  ext j; refine ((directedRingLattice ftop fleft fright).mem_unitIndices_iff).trans ?_
  cases j with
  | top | mid | left | right => exact ⟨fun ⟨h, _⟩ ↦ False.elim h, by simp⟩
  | bot => exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨le_rfl, isUnit_one⟩⟩

end UnitIndices
end Diamond5

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  match a with | 0 => exact Or.inl rfl | 1 => exact Or.inr rfl

/-- The subset `{.left, .right, .bot}` of `Diamond5` has no greatest element because
`.left ⊔ .right = .mid`. -/
theorem not_exists_isGreatest_left_right_bot :
    ¬ ∃ m : Diamond5, IsGreatest ({.left, .right, .bot} : Set Diamond5) m := by
  rintro ⟨m, hm_mem, hm_ge⟩
  have hmid : Diamond5.mid ≤ m :=
    Diamond5.left_sup_right ▸ sup_le (hm_ge (by simp)) (hm_ge (by simp))
  rcases hm_mem with rfl | rfl | rfl <;> revert hmid <;> decide

/-! ### 1. Flasque common meadow on `ZMod 2 × ZMod 2` with `(π₁, π₂)` -/

/-- Five-vertex diamond directed lattice of rings with `ZMod 2 × ZMod 2` at `.top` and `.mid`,
first and second coordinate projections `fst`, `snd` into `ZMod 2` at `.left` and `.right`, and
`ULift PUnit` at `.bot`. -/
@[expose, reducible]
def zmod2PairPi1Pi2System : DirectedRingLattice Diamond5 :=
  Diamond5.directedRingLattice (RingHom.id (ZMod 2 × ZMod 2))
    (RingHom.fst (ZMod 2) (ZMod 2)) (RingHom.snd (ZMod 2) (ZMod 2))

/-- Definitional unfolding of `PreMeadow.zmod2PairPi1Pi2System`. -/
theorem zmod2PairPi1Pi2System_def :
    zmod2PairPi1Pi2System =
      Diamond5.directedRingLattice (RingHom.id (ZMod 2 × ZMod 2))
        (RingHom.fst (ZMod 2) (ZMod 2)) (RingHom.snd (ZMod 2) (ZMod 2)) := rfl

/-- The disjoint-union pre-meadow of `zmod2PairPi1Pi2System` is flasque because the identity map
and both coordinate projections on `ZMod 2 × ZMod 2` are surjective. -/
theorem isFlasque_zmod2PairPi1Pi2System : IsFlasque zmod2PairPi1Pi2System.Meadow := by
  rw [zmod2PairPi1Pi2System_def, Diamond5.isFlasque_directedRingLattice_iff]
  exact ⟨fun x ↦ ⟨x, rfl⟩, fun a ↦ ⟨(a, 0), rfl⟩, fun b ↦ ⟨(0, b), rfl⟩⟩

/-- Explicit greatest element of `zmod2PairPi1Pi2System.unitIndices .top x` for each element `x` of
the top ring `ZMod 2 × ZMod 2`. -/
theorem isGreatest_unitIndices_zmod2PairPi1Pi2System_top (x : ZMod 2 × ZMod 2) :
    IsGreatest (zmod2PairPi1Pi2System.unitIndices .top x)
      (if x.1 = 1 then (if x.2 = 1 then .top else .left)
        else (if x.2 = 1 then .right else .bot)) := by
  rw [Diamond5.unitIndices_directedRingLattice_top]
  rcases x with ⟨a, b⟩
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · refine ⟨trivial, fun j hj ↦ ?_⟩; cases j <;> simp at hj ⊢
  · refine ⟨isUnit_one, fun j hj ↦ ?_⟩; cases j <;> simp at hj ⊢
  · refine ⟨isUnit_one, fun j hj ↦ ?_⟩; cases j <;> simp at hj ⊢
  · exact ⟨isUnit_one, fun j _ ↦ Diamond5.le_top_elem j⟩

/-- `zmod2PairPi1Pi2System.Meadow` admits a common meadow structure. -/
theorem isCommonMeadow_zmod2PairPi1Pi2System :
    PreMeadowWithA.IsCommonMeadow zmod2PairPi1Pi2System.Meadow := by
  rw [DirectedRingLattice.isCommonMeadow_iff_top_of_isFlasque zmod2PairPi1Pi2System
    isFlasque_zmod2PairPi1Pi2System]
  exact fun x ↦ ⟨_, isGreatest_unitIndices_zmod2PairPi1Pi2System_top x⟩

/-- Canonical `CommonMeadow` structure on `zmod2PairPi1Pi2System.Meadow`. -/
@[instance_reducible]
noncomputable def commonMeadowZmod2PairPi1Pi2 : CommonMeadow zmod2PairPi1Pi2System.Meadow :=
  PreMeadowWithA.IsCommonMeadow.toCommonMeadow isCommonMeadow_zmod2PairPi1Pi2System

/-- The top fiber `Fiber zmod2PairPi1Pi2System.Meadow ⊤` (`≃+* ZMod 2 × ZMod 2`) is not a field,
witnessing a flasque common meadow whose top fiber has nontrivial zero divisors. -/
theorem not_isField_fiberTop_zmod2PairPi1Pi2System :
    ¬ IsField (Fiber zmod2PairPi1Pi2System.Meadow ⊤) := by
  intro hF
  let eqv : Fiber zmod2PairPi1Pi2System.Meadow ⊤ ≃+* ZMod 2 × ZMod 2 :=
    zmod2PairPi1Pi2System.fiberRingEquiv .top
  have ha : eqv.symm ((1 : ZMod 2), (0 : ZMod 2)) ≠ 0 := fun h0 ↦
    absurd ((RingEquiv.apply_symm_apply eqv _).symm.trans (congrArg eqv h0 |>.trans (map_zero eqv)))
      (by decide)
  obtain ⟨u, hu⟩ := hF.mul_inv_cancel ha
  have h1 := congrArg eqv hu
  rw [map_mul, RingEquiv.apply_symm_apply, map_one] at h1
  have h2 : (0 : ZMod 2) * (eqv u).2 = 1 := congrArg Prod.snd h1
  rw [zero_mul] at h2
  exact absurd h2 (by decide)

/-! ### 2. Eight-vertex ring-ideal meadow `M(ℤ₂ × ℤ₃ × ℤ₅)` and Boolean cube of fibers -/

/-- The 30-element finite product ring `ZMod 2 × ZMod 3 × ZMod 5`. -/
abbrev Z2Z3Z5 : Type := ZMod 2 × ZMod 3 × ZMod 5

/-- `Z2Z3Z5` is an Artinian commutative ring by finiteness of its submodule lattice. -/
instance instIsArtinianRingZ2Z3Z5 : IsArtinianRing Z2Z3Z5 :=
  Finite.wellFounded_of_trans_of_irrefl _

/-- `RingIdealMeadow Z2Z3Z5` is a flasque pre-meadow with `abf`. -/
theorem isFlasque_ringIdealMeadow_z2z3z5 : IsFlasque (RingIdealMeadow Z2Z3Z5) :=
  RingIdealMeadow.isFlasque Z2Z3Z5

/-- `RingIdealMeadow Z2Z3Z5` admits a common meadow structure as `Z2Z3Z5` is an Artinian
commutative ring. -/
theorem isCommonMeadow_ringIdealMeadow_z2z3z5 :
    PreMeadowWithA.IsCommonMeadow (RingIdealMeadow Z2Z3Z5) :=
  RingIdealMeadow.isCommonMeadow_of_isArtinianRing Z2Z3Z5

/-- Canonical `CommonMeadow` structure on `RingIdealMeadow Z2Z3Z5`. -/
@[instance_reducible]
noncomputable def commonMeadowRingIdealZ2Z3Z5 : CommonMeadow (RingIdealMeadow Z2Z3Z5) :=
  RingIdealMeadow.commonMeadowOfIsArtinianRing Z2Z3Z5

/-- Explicit coordinate ideal of `Z2Z3Z5 = ZMod 2 × ZMod 3 × ZMod 5` indexed by
`b : Bool × Bool × Bool`, where `b_k = true` requires the `k`-th coordinate to vanish (so the
`k`-th factor survives in `Z2Z3Z5 ⧸ z2z3z5Ideal b`) and `b_k = false` leaves the `k`-th coordinate
unconstrained. -/
@[expose] def z2z3z5Ideal (b : Bool × Bool × Bool) : _root_.Ideal Z2Z3Z5 where
  carrier :=
    {x : Z2Z3Z5 | (b.1 = true → x.1 = 0) ∧ (b.2.1 = true → x.2.1 = 0) ∧
      (b.2.2 = true → x.2.2 = 0)}
  zero_mem' := ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  add_mem' {x y} hx hy :=
    ⟨fun h ↦ by change x.1 + y.1 = 0; rw [hx.1 h, hy.1 h, add_zero],
      fun h ↦ by change x.2.1 + y.2.1 = 0; rw [hx.2.1 h, hy.2.1 h, add_zero],
      fun h ↦ by change x.2.2 + y.2.2 = 0; rw [hx.2.2 h, hy.2.2 h, add_zero]⟩
  smul_mem' c {x} hx :=
    ⟨fun h ↦ by change c.1 * x.1 = 0; rw [hx.1 h, mul_zero],
      fun h ↦ by change c.2.1 * x.2.1 = 0; rw [hx.2.1 h, mul_zero],
      fun h ↦ by change c.2.2 * x.2.2 = 0; rw [hx.2.2 h, mul_zero]⟩

/-- Carrier description of `PreMeadow.z2z3z5Ideal`. -/
theorem z2z3z5Ideal_def (b : Bool × Bool × Bool) :
    (z2z3z5Ideal b : Set Z2Z3Z5) =
      {x : Z2Z3Z5 | (b.1 = true → x.1 = 0) ∧ (b.2.1 = true → x.2.1 = 0) ∧
        (b.2.2 = true → x.2.2 = 0)} := rfl

/-- Coordinate characterization of membership in `z2z3z5Ideal b`. -/
@[simp, grind =]
theorem mem_z2z3z5Ideal_iff {b : Bool × Bool × Bool} {x : Z2Z3Z5} :
    x ∈ z2z3z5Ideal b ↔
      (b.1 = true → x.1 = 0) ∧ (b.2.1 = true → x.2.1 = 0) ∧ (b.2.2 = true → x.2.2 = 0) :=
  Iff.rfl

/-- At `(true, true, true)`, `z2z3z5Ideal` is the zero ideal `⊥`. -/
theorem z2z3z5Ideal_top : z2z3z5Ideal (true, true, true) = ⊥ := by
  ext ⟨x₁, x₂, x₃⟩; simp [Prod.ext_iff]

/-- At `(false, false, false)`, `z2z3z5Ideal` is the improper ideal `⊤`. -/
theorem z2z3z5Ideal_bot : z2z3z5Ideal (false, false, false) = ⊤ := by
  ext x; simp

/-- Reverse-inclusion characterization of `z2z3z5Ideal` in terms of the product order on
`Bool × Bool × Bool`. -/
theorem z2z3z5Ideal_le_iff {b c : Bool × Bool × Bool} :
    z2z3z5Ideal c ≤ z2z3z5Ideal b ↔ b ≤ c := by
  rcases b with ⟨b₁, b₂, b₃⟩; rcases c with ⟨c₁, c₂, c₃⟩
  refine ⟨fun hle ↦ ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ x hx ↦
    ⟨fun hb1 ↦ hx.1 (Bool.eq_true_of_true_le (hb1 ▸ h1)),
      fun hb2 ↦ hx.2.1 (Bool.eq_true_of_true_le (hb2 ▸ h2)),
      fun hb3 ↦ hx.2.2 (Bool.eq_true_of_true_le (hb3 ▸ h3))⟩⟩
  · cases b₁ <;> cases c₁ <;> first | exact Bool.false_le _ | exact le_rfl |
      exact absurd ((hle (by simp : ((1 : ZMod 2), (0 : ZMod 3), (0 : ZMod 5)) ∈ _)).1 rfl)
        (by decide)
  · cases b₂ <;> cases c₂ <;> first | exact Bool.false_le _ | exact le_rfl |
      exact absurd ((hle (by simp : ((0 : ZMod 2), (1 : ZMod 3), (0 : ZMod 5)) ∈ _)).2.1 rfl)
        (by decide)
  · cases b₃ <;> cases c₃ <;> first | exact Bool.false_le _ | exact le_rfl |
      exact absurd ((hle (by simp : ((0 : ZMod 2), (0 : ZMod 3), (1 : ZMod 5)) ∈ _)).2.2 rfl)
        (by decide)

/-- Every ideal of `Z2Z3Z5 = ZMod 2 × ZMod 3 × ZMod 5` is of the form `z2z3z5Ideal b` for some
`b : Bool × Bool × Bool`. -/
theorem exists_z2z3z5Ideal_eq (I : _root_.Ideal Z2Z3Z5) :
    ∃ b : Bool × Bool × Bool, z2z3z5Ideal b = I := by
  classical
  let e₁ : Z2Z3Z5 := (1, 0, 0); let e₂ : Z2Z3Z5 := (0, 1, 0); let e₃ : Z2Z3Z5 := (0, 0, 1)
  refine ⟨(if e₁ ∈ I then false else true, if e₂ ∈ I then false else true,
      if e₃ ∈ I then false else true), ?_⟩
  ext ⟨x₁, x₂, x₃⟩
  rw [mem_z2z3z5Ideal_iff]
  refine ⟨fun ⟨hx₁, hx₂, hx₃⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hm₁ : ((x₁, 0, 0) : Z2Z3Z5) ∈ I := by
      by_cases he₁ : e₁ ∈ I
      · exact (show ((x₁, 0, 0) : Z2Z3Z5) * e₁ = (x₁, 0, 0) by ext <;> simp [e₁]) ▸
          I.mul_mem_left (x₁, 0, 0) he₁
      · have h0 : x₁ = 0 := hx₁ (ite_eq_right_iff.mpr fun hm ↦ absurd hm he₁)
        rw [h0]; exact I.zero_mem
    have hm₂ : ((0, x₂, 0) : Z2Z3Z5) ∈ I := by
      by_cases he₂ : e₂ ∈ I
      · exact (show ((0, x₂, 0) : Z2Z3Z5) * e₂ = (0, x₂, 0) by ext <;> simp [e₂]) ▸
          I.mul_mem_left (0, x₂, 0) he₂
      · have h0 : x₂ = 0 := hx₂ (ite_eq_right_iff.mpr fun hm ↦ absurd hm he₂)
        rw [h0]; exact I.zero_mem
    have hm₃ : ((0, 0, x₃) : Z2Z3Z5) ∈ I := by
      by_cases he₃ : e₃ ∈ I
      · exact (show ((0, 0, x₃) : Z2Z3Z5) * e₃ = (0, 0, x₃) by ext <;> simp [e₃]) ▸
          I.mul_mem_left (0, 0, x₃) he₃
      · have h0 : x₃ = 0 := hx₃ (ite_eq_right_iff.mpr fun hm ↦ absurd hm he₃)
        rw [h0]; exact I.zero_mem
    exact (show ((x₁, 0, 0) : Z2Z3Z5) + (0, x₂, 0) + (0, 0, x₃) = (x₁, x₂, x₃) by ext <;> simp) ▸
      I.add_mem (I.add_mem hm₁ hm₂) hm₃
  · have hinv₂ : ∀ a : ZMod 2, a ≠ 0 → ∃ u : ZMod 2, u * a = 1 := by decide
    have hinv₃ : ∀ a : ZMod 3, a ≠ 0 → ∃ u : ZMod 3, u * a = 1 := by decide
    have hinv₅ : ∀ a : ZMod 5, a ≠ 0 → ∃ u : ZMod 5, u * a = 1 := by decide
    refine ⟨fun h1 ↦ by_contra fun hx1 ↦ ?_, fun h2 ↦ by_contra fun hx2 ↦ ?_,
      fun h3 ↦ by_contra fun hx3 ↦ ?_⟩
    · obtain ⟨u, hu⟩ := hinv₂ x₁ hx1
      have hm := (show ((u, 0, 0) : Z2Z3Z5) * (x₁, x₂, x₃) = e₁ by ext <;> simp [e₁, hu]) ▸
        I.mul_mem_left (u, 0, 0) hx
      simp [hm] at h1
    · obtain ⟨u, hu⟩ := hinv₃ x₂ hx2
      have hm := (show ((0, u, 0) : Z2Z3Z5) * (x₁, x₂, x₃) = e₂ by ext <;> simp [e₂, hu]) ▸
        I.mul_mem_left (0, u, 0) hx
      simp [hm] at h2
    · obtain ⟨u, hu⟩ := hinv₅ x₃ hx3
      have hm := (show ((0, 0, u) : Z2Z3Z5) * (x₁, x₂, x₃) = e₃ by ext <;> simp [e₃, hu]) ▸
        I.mul_mem_left (0, 0, u) hx
      simp [hm] at h3

/-- Order isomorphism between the 8-element Boolean cube `Bool × Bool × Bool` and the opposite
ideal lattice `(_root_.Ideal Z2Z3Z5)ᵒᵈ`, sending `b ↦ OrderDual.toDual (z2z3z5Ideal b)`. -/
@[expose] noncomputable def z2z3z5IdealOrderIso :
    (Bool × Bool × Bool) ≃o (_root_.Ideal Z2Z3Z5)ᵒᵈ :=
  OrderIso.ofRelIsoLT
    { toEquiv := Equiv.ofBijective (fun b ↦ OrderDual.toDual (z2z3z5Ideal b))
        ⟨fun _ _ hbc ↦ le_antisymm
          (z2z3z5Ideal_le_iff.mp (OrderDual.ofDual_inj.mpr hbc).ge)
          (z2z3z5Ideal_le_iff.mp (OrderDual.ofDual_inj.mpr hbc).le),
          fun I ↦ (exists_z2z3z5Ideal_eq (OrderDual.ofDual I)).imp
            fun _ hb ↦ OrderDual.ofDual_inj.mp hb⟩
      map_rel_iff' := fun {b c} ↦ by
        change OrderDual.toDual (z2z3z5Ideal b) < OrderDual.toDual (z2z3z5Ideal c) ↔ b < c
        rw [OrderDual.toDual_lt_toDual, lt_iff_le_not_ge, lt_iff_le_not_ge,
          z2z3z5Ideal_le_iff, z2z3z5Ideal_le_iff] }

/-- Evaluation of `z2z3z5IdealOrderIso` at `b : Bool × Bool × Bool`. -/
@[simp, grind =]
theorem z2z3z5IdealOrderIso_apply (b : Bool × Bool × Bool) :
    z2z3z5IdealOrderIso b = OrderDual.toDual (z2z3z5Ideal b) := rfl

/-- Order isomorphism identifying the zero-multiple lattice `ZeroMul (RingIdealMeadow Z2Z3Z5)` with
the 8-element Boolean cube `Bool × Bool × Bool`. -/
@[expose] noncomputable def z2z3z5ZeroMulOrderIso :
    ZeroMul (RingIdealMeadow Z2Z3Z5) ≃o Bool × Bool × Bool :=
  (RingIdealMeadow.zeroMulOrderIso Z2Z3Z5).trans z2z3z5IdealOrderIso.symm

/-- Inverse evaluation of `z2z3z5ZeroMulOrderIso` at `b : Bool × Bool × Bool`. -/
@[simp, grind =]
theorem z2z3z5ZeroMulOrderIso_symm_apply (b : Bool × Bool × Bool) :
    z2z3z5ZeroMulOrderIso.symm b =
      (RingIdealMeadow.zeroMulOrderIso Z2Z3Z5).symm (OrderDual.toDual (z2z3z5Ideal b)) := rfl

/-- The ring `Z2Z3Z5 = ZMod 2 × ZMod 3 × ZMod 5` has exactly `8` ideals. -/
theorem card_ideal_z2z3z5 : Nat.card (_root_.Ideal Z2Z3Z5) = 8 := by
  rw [Nat.card_congr OrderDual.toDual, Nat.card_congr z2z3z5IdealOrderIso.toEquiv.symm]; simp

/-- The ring-ideal common meadow `RingIdealMeadow Z2Z3Z5` has exactly `8` zero-multiples. -/
theorem card_zeroMul_ringIdealMeadow_z2z3z5 :
    Nat.card (ZeroMul (RingIdealMeadow Z2Z3Z5)) = 8 := by
  rw [Nat.card_congr z2z3z5ZeroMulOrderIso.toEquiv]; simp

/-- Assembles a computable quotient ring isomorphism `(R ⧸ I) ≃+* S` from a ring homomorphism
`π : R →+* S` equipped with a right-inverse section `σ : S → R` and kernel characterization
`r ∈ I ↔ π r = 0`. -/
@[expose] def quotRingEquivOfSection {R S : Type*} [CommRing R] [CommRing S] (I : _root_.Ideal R)
    (π : R →+* S) (σ : S → R) (hsec : ∀ s : S, π (σ s) = s) (hker : ∀ r : R, r ∈ I ↔ π r = 0) :
    (R ⧸ I) ≃+* S where
  toFun := _root_.Ideal.Quotient.lift I π fun r hr ↦ (hker r).mp hr
  invFun s := _root_.Ideal.Quotient.mk I (σ s)
  left_inv q := Quotient.inductionOn' q fun r ↦
    _root_.Ideal.Quotient.eq.mpr ((hker (σ (π r) - r)).mpr (by rw [map_sub, hsec, sub_self]))
  right_inv s := hsec s
  map_mul' := map_mul _
  map_add' := map_add _

/-- Quotient ring isomorphism `(Z2Z3Z5 ⧸ (0 × 0 × 0)) ≃+* ZMod 2 × ZMod 3 × ZMod 5`. -/
@[expose] def z2z3z5QuotEquivTTT :
    (Z2Z3Z5 ⧸ z2z3z5Ideal (true, true, true)) ≃+* ZMod 2 × ZMod 3 × ZMod 5 :=
  quotRingEquivOfSection _ (RingHom.id Z2Z3Z5) id (fun _ ↦ rfl)
    fun ⟨_, _, _⟩ ↦ by simp [Prod.ext_iff]
/-- Quotient ring isomorphism `(Z2Z3Z5 ⧸ (0 × 0 × ZMod 5)) ≃+* ZMod 2 × ZMod 3`. -/
@[expose] def z2z3z5QuotEquivTTF :
    (Z2Z3Z5 ⧸ z2z3z5Ideal (true, true, false)) ≃+* ZMod 2 × ZMod 3 :=
  quotRingEquivOfSection _
    (RingHom.prod (RingHom.fst _ _) ((RingHom.fst _ _).comp (RingHom.snd _ _)))
    (fun p ↦ (p.1, p.2, 0)) (fun ⟨_, _⟩ ↦ rfl) fun ⟨_, _, _⟩ ↦ by simp [Prod.ext_iff]
/-- Quotient ring isomorphism `(Z2Z3Z5 ⧸ (0 × ZMod 3 × 0)) ≃+* ZMod 2 × ZMod 5`. -/
@[expose] def z2z3z5QuotEquivTFT :
    (Z2Z3Z5 ⧸ z2z3z5Ideal (true, false, true)) ≃+* ZMod 2 × ZMod 5 :=
  quotRingEquivOfSection _
    (RingHom.prod (RingHom.fst _ _) ((RingHom.snd _ _).comp (RingHom.snd _ _)))
    (fun p ↦ (p.1, 0, p.2)) (fun ⟨_, _⟩ ↦ rfl) fun ⟨_, _, _⟩ ↦ by simp [Prod.ext_iff]
/-- Quotient ring isomorphism `(Z2Z3Z5 ⧸ (ZMod 2 × 0 × 0)) ≃+* ZMod 3 × ZMod 5`. -/
@[expose] def z2z3z5QuotEquivFTT :
    (Z2Z3Z5 ⧸ z2z3z5Ideal (false, true, true)) ≃+* ZMod 3 × ZMod 5 :=
  quotRingEquivOfSection _ (RingHom.snd _ _) (fun p ↦ (0, p.1, p.2)) (fun ⟨_, _⟩ ↦ rfl)
    fun ⟨_, _, _⟩ ↦ by simp [Prod.ext_iff]
/-- Quotient ring isomorphism `(Z2Z3Z5 ⧸ (0 × ZMod 3 × ZMod 5)) ≃+* ZMod 2`. -/
@[expose] def z2z3z5QuotEquivTFF : (Z2Z3Z5 ⧸ z2z3z5Ideal (true, false, false)) ≃+* ZMod 2 :=
  quotRingEquivOfSection _ (RingHom.fst _ _) (fun a ↦ (a, 0, 0)) (fun _ ↦ rfl)
    fun ⟨_, _, _⟩ ↦ by simp
/-- Quotient ring isomorphism `(Z2Z3Z5 ⧸ (ZMod 2 × 0 × ZMod 5)) ≃+* ZMod 3`. -/
@[expose] def z2z3z5QuotEquivFTF : (Z2Z3Z5 ⧸ z2z3z5Ideal (false, true, false)) ≃+* ZMod 3 :=
  quotRingEquivOfSection _ ((RingHom.fst _ _).comp (RingHom.snd _ _)) (fun b ↦ (0, b, 0))
    (fun _ ↦ rfl) fun ⟨_, _, _⟩ ↦ by simp
/-- Quotient ring isomorphism `(Z2Z3Z5 ⧸ (ZMod 2 × ZMod 3 × 0)) ≃+* ZMod 5`. -/
@[expose] def z2z3z5QuotEquivFFT : (Z2Z3Z5 ⧸ z2z3z5Ideal (false, false, true)) ≃+* ZMod 5 :=
  quotRingEquivOfSection _ ((RingHom.snd _ _).comp (RingHom.snd _ _)) (fun c ↦ (0, 0, c))
    (fun _ ↦ rfl) fun ⟨_, _, _⟩ ↦ by simp
/-- Quotient ring isomorphism `(Z2Z3Z5 ⧸ (ZMod 2 × ZMod 3 × ZMod 5)) ≃+* PUnit`. -/
def z2z3z5QuotEquivFFF : (Z2Z3Z5 ⧸ z2z3z5Ideal (false, false, false)) ≃+* PUnit.{1} :=
  quotRingEquivOfSection _
    { toFun := fun _ ↦ PUnit.unit, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ ↦ 0) (fun ⟨⟩ ↦ rfl) fun _ ↦ by simp

/-- Coset evaluation of `z2z3z5QuotEquivTTT`. -/
@[simp, grind =] theorem z2z3z5QuotEquivTTT_mk (x : Z2Z3Z5) :
    z2z3z5QuotEquivTTT (Ideal.Quotient.mk _ x) = x := rfl
/-- Coset evaluation of `z2z3z5QuotEquivTTF`. -/
@[simp, grind =] theorem z2z3z5QuotEquivTTF_mk (x : Z2Z3Z5) :
    z2z3z5QuotEquivTTF (Ideal.Quotient.mk _ x) = (x.1, x.2.1) := rfl
/-- Coset evaluation of `z2z3z5QuotEquivTFT`. -/
@[simp, grind =] theorem z2z3z5QuotEquivTFT_mk (x : Z2Z3Z5) :
    z2z3z5QuotEquivTFT (Ideal.Quotient.mk _ x) = (x.1, x.2.2) := rfl
/-- Coset evaluation of `z2z3z5QuotEquivFTT`. -/
@[simp, grind =] theorem z2z3z5QuotEquivFTT_mk (x : Z2Z3Z5) :
    z2z3z5QuotEquivFTT (Ideal.Quotient.mk _ x) = (x.2.1, x.2.2) := rfl
/-- Coset evaluation of `z2z3z5QuotEquivTFF`. -/
@[simp, grind =] theorem z2z3z5QuotEquivTFF_mk (x : Z2Z3Z5) :
    z2z3z5QuotEquivTFF (Ideal.Quotient.mk _ x) = x.1 := rfl
/-- Coset evaluation of `z2z3z5QuotEquivFTF`. -/
@[simp, grind =] theorem z2z3z5QuotEquivFTF_mk (x : Z2Z3Z5) :
    z2z3z5QuotEquivFTF (Ideal.Quotient.mk _ x) = x.2.1 := rfl
/-- Coset evaluation of `z2z3z5QuotEquivFFT`. -/
@[simp, grind =] theorem z2z3z5QuotEquivFFT_mk (x : Z2Z3Z5) :
    z2z3z5QuotEquivFFT (Ideal.Quotient.mk _ x) = x.2.2 := rfl
/-- Coset evaluation of `z2z3z5QuotEquivFFF`. -/
@[simp, grind =] theorem z2z3z5QuotEquivFFF_mk (x : Z2Z3Z5) :
    z2z3z5QuotEquivFFF (Ideal.Quotient.mk _ x) = PUnit.unit := rfl

/-- Ring isomorphism of the `(true, true, true)` fiber with `ZMod 2 × ZMod 3 × ZMod 5`. -/
noncomputable def z2z3z5FiberEquivTTT :
    Fiber (RingIdealMeadow Z2Z3Z5) (z2z3z5ZeroMulOrderIso.symm (true, true, true)) ≃+* Z2Z3Z5 :=
  (RingIdealMeadow.fiberRingEquiv Z2Z3Z5 (z2z3z5Ideal (true, true, true))).trans z2z3z5QuotEquivTTT
/-- Ring isomorphism of the `(true, true, false)` fiber with `ZMod 2 × ZMod 3`. -/
noncomputable def z2z3z5FiberEquivTTF :
    Fiber (RingIdealMeadow Z2Z3Z5) (z2z3z5ZeroMulOrderIso.symm (true, true, false)) ≃+*
      ZMod 2 × ZMod 3 :=
  (RingIdealMeadow.fiberRingEquiv Z2Z3Z5 (z2z3z5Ideal (true, true, false))).trans z2z3z5QuotEquivTTF
/-- Ring isomorphism of the `(true, false, true)` fiber with `ZMod 2 × ZMod 5`. -/
noncomputable def z2z3z5FiberEquivTFT :
    Fiber (RingIdealMeadow Z2Z3Z5) (z2z3z5ZeroMulOrderIso.symm (true, false, true)) ≃+*
      ZMod 2 × ZMod 5 :=
  (RingIdealMeadow.fiberRingEquiv Z2Z3Z5 (z2z3z5Ideal (true, false, true))).trans z2z3z5QuotEquivTFT
/-- Ring isomorphism of the `(false, true, true)` fiber with `ZMod 3 × ZMod 5`. -/
noncomputable def z2z3z5FiberEquivFTT :
    Fiber (RingIdealMeadow Z2Z3Z5) (z2z3z5ZeroMulOrderIso.symm (false, true, true)) ≃+*
      ZMod 3 × ZMod 5 :=
  (RingIdealMeadow.fiberRingEquiv Z2Z3Z5 (z2z3z5Ideal (false, true, true))).trans z2z3z5QuotEquivFTT
/-- Ring isomorphism of the `(true, false, false)` fiber with `ZMod 2`. -/
noncomputable def z2z3z5FiberEquivTFF :
    Fiber (RingIdealMeadow Z2Z3Z5) (z2z3z5ZeroMulOrderIso.symm (true, false, false)) ≃+* ZMod 2 :=
  (RingIdealMeadow.fiberRingEquiv Z2Z3Z5 (z2z3z5Ideal (true, false, false))).trans
    z2z3z5QuotEquivTFF
/-- Ring isomorphism of the `(false, true, false)` fiber with `ZMod 3`. -/
noncomputable def z2z3z5FiberEquivFTF :
    Fiber (RingIdealMeadow Z2Z3Z5) (z2z3z5ZeroMulOrderIso.symm (false, true, false)) ≃+* ZMod 3 :=
  (RingIdealMeadow.fiberRingEquiv Z2Z3Z5 (z2z3z5Ideal (false, true, false))).trans
    z2z3z5QuotEquivFTF
/-- Ring isomorphism of the `(false, false, true)` fiber with `ZMod 5`. -/
noncomputable def z2z3z5FiberEquivFFT :
    Fiber (RingIdealMeadow Z2Z3Z5) (z2z3z5ZeroMulOrderIso.symm (false, false, true)) ≃+* ZMod 5 :=
  (RingIdealMeadow.fiberRingEquiv Z2Z3Z5 (z2z3z5Ideal (false, false, true))).trans
    z2z3z5QuotEquivFFT
/-- Ring isomorphism of the `(false, false, false)` bottom fiber with `PUnit`. -/
noncomputable def z2z3z5FiberEquivFFF :
    Fiber (RingIdealMeadow Z2Z3Z5) (z2z3z5ZeroMulOrderIso.symm (false, false, false)) ≃+*
      PUnit.{1} :=
  (RingIdealMeadow.fiberRingEquiv Z2Z3Z5 (z2z3z5Ideal (false, false, false))).trans
    z2z3z5QuotEquivFFF

/-! ### 3. Flasque pre-meadow with `abf` that is not a common meadow -/

/-- Five-vertex diamond directed lattice of rings with `ZMod 2 × ZMod 2` at `.top` and `.mid` and
the first projection `RingHom.fst (ZMod 2) (ZMod 2)` on both lower branches `.left` and `.right`. -/
@[expose, reducible]
def zmod2PairPi1Pi1System : DirectedRingLattice Diamond5 :=
  Diamond5.directedRingLattice (RingHom.id (ZMod 2 × ZMod 2))
    (RingHom.fst (ZMod 2) (ZMod 2)) (RingHom.fst (ZMod 2) (ZMod 2))

/-- Definitional unfolding of `PreMeadow.zmod2PairPi1Pi1System`. -/
theorem zmod2PairPi1Pi1System_def :
    zmod2PairPi1Pi1System =
      Diamond5.directedRingLattice (RingHom.id (ZMod 2 × ZMod 2))
        (RingHom.fst (ZMod 2) (ZMod 2)) (RingHom.fst (ZMod 2) (ZMod 2)) := rfl

/-- `zmod2PairPi1Pi1System.Meadow` is flasque because `id` and `fst` on `ZMod 2 × ZMod 2` are
surjective. -/
theorem isFlasque_zmod2PairPi1Pi1System : IsFlasque zmod2PairPi1Pi1System.Meadow := by
  rw [zmod2PairPi1Pi1System_def, Diamond5.isFlasque_directedRingLattice_iff]
  exact ⟨fun x ↦ ⟨x, rfl⟩, fun a ↦ ⟨(a, 0), rfl⟩, fun a ↦ ⟨(a, 0), rfl⟩⟩

/-- In `zmod2PairPi1Pi1System`, the index unit locus of `(1, 0) : ZMod 2 × ZMod 2` at `.top` is
`{.left, .right, .bot}`. -/
theorem unitIndices_zmod2PairPi1Pi1System_one_zero :
    zmod2PairPi1Pi1System.unitIndices .top ((1 : ZMod 2), (0 : ZMod 2)) =
      {.left, .right, .bot} := by
  rw [Diamond5.unitIndices_directedRingLattice_top]; ext j; cases j <;> simp

/-- `zmod2PairPi1Pi1System.Meadow` is not a common meadow because the unit locus
`{.left, .right, .bot}` of `(1, 0)` at `.top` lacks a greatest element in `Diamond5`. -/
theorem not_isCommonMeadow_zmod2PairPi1Pi1System :
    ¬ PreMeadowWithA.IsCommonMeadow zmod2PairPi1Pi1System.Meadow := by
  intro hCM
  rw [zmod2PairPi1Pi1System.isCommonMeadow_iff] at hCM
  obtain ⟨m, hm⟩ := hCM .top ((1 : ZMod 2), (0 : ZMod 2))
  rw [unitIndices_zmod2PairPi1Pi1System_one_zero] at hm
  exact not_exists_isGreatest_left_right_bot ⟨m, hm⟩

/-- Separation witness: there exists a flasque pre-meadow with `abf` that is not a common meadow. -/
theorem exists_isFlasque_not_isCommonMeadow :
    ∃ (P : Type) (_ : PreMeadowWithA P), IsFlasque P ∧ ¬ PreMeadowWithA.IsCommonMeadow P :=
  ⟨zmod2PairPi1Pi1System.Meadow, inferInstance,
    isFlasque_zmod2PairPi1Pi1System, not_isCommonMeadow_zmod2PairPi1Pi1System⟩

/-! ### 4. Common meadow that is not flasque -/

/-- Five-vertex diamond directed lattice of rings with `ℤ` at `.top`, `ℝ × ℝ` at `.mid` linked via
the diagonal integer cast `n ↦ ((n : ℝ), (n : ℝ))`, and coordinate projections `fst`, `snd` onto
`ℝ` at `.left` and `.right`. -/
@[expose, reducible]
noncomputable def intRealPairDiamondSystem : DirectedRingLattice Diamond5 :=
  Diamond5.directedRingLattice (RingHom.prod (Int.castRingHom ℝ) (Int.castRingHom ℝ))
    (RingHom.fst ℝ ℝ) (RingHom.snd ℝ ℝ)

/-- Definitional unfolding of `PreMeadow.intRealPairDiamondSystem`. -/
theorem intRealPairDiamondSystem_def :
    intRealPairDiamondSystem =
      Diamond5.directedRingLattice (RingHom.prod (Int.castRingHom ℝ) (Int.castRingHom ℝ))
        (RingHom.fst ℝ ℝ) (RingHom.snd ℝ ℝ) := rfl

/-- The pair `((1 : ℝ), (0 : ℝ))` does not lie in the range of the diagonal integer cast
`n ↦ ((n : ℝ), (n : ℝ))`. -/
theorem not_mem_range_diagIntReal :
    ((1 : ℝ), (0 : ℝ)) ∉ Set.range (RingHom.prod (Int.castRingHom ℝ) (Int.castRingHom ℝ)) := by
  rintro ⟨n, hn⟩
  exact one_ne_zero ((congrArg Prod.fst hn).symm.trans (congrArg Prod.snd hn))

/-- `intRealPairDiamondSystem.Meadow` is not flasque because the transition map `ℤ →+* ℝ × ℝ`
sending `1 ↦ (1, 1)` is not surjective. -/
theorem not_isFlasque_intRealPairDiamondSystem : ¬ IsFlasque intRealPairDiamondSystem.Meadow := by
  rw [intRealPairDiamondSystem_def, Diamond5.isFlasque_directedRingLattice_iff]
  exact fun ⟨hsurj, _, _⟩ ↦ not_mem_range_diagIntReal (hsurj ((1 : ℝ), (0 : ℝ)))

/-- Every element `(i, x)` of `intRealPairDiamondSystem` has a greatest element in its index unit
locus `intRealPairDiamondSystem.unitIndices i x`. -/
theorem exists_isGreatest_unitIndices_intRealPairDiamondSystem (i : Diamond5)
    (x : intRealPairDiamondSystem.ring i) :
    ∃ m : Diamond5, IsGreatest (intRealPairDiamondSystem.unitIndices i x) m := by
  cases i with
  | top =>
    let n : ℤ := x
    change ∃ m, IsGreatest (intRealPairDiamondSystem.unitIndices .top n) m
    rw [Diamond5.unitIndices_directedRingLattice_top]
    by_cases hu : IsUnit n
    · exact ⟨.top, hu, fun j _ ↦ Diamond5.le_top_elem j⟩
    · by_cases hn0 : n = 0
      · refine ⟨.bot, trivial, fun j hj ↦ ?_⟩; cases j <;> simp [hn0] at hj ⊢
      · have hnr : IsUnit (n : ℝ) := isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hn0)
        refine ⟨.mid, Prod.isUnit_iff.mpr ⟨hnr, hnr⟩, fun j hj ↦ ?_⟩
        cases j with | top => exact False.elim (hu hj) | _ => decide
  | mid =>
    let p : ℝ × ℝ := x
    change ∃ m, IsGreatest (intRealPairDiamondSystem.unitIndices .mid p) m
    rw [Diamond5.unitIndices_directedRingLattice_mid]
    rcases p with ⟨a, b⟩
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · refine ⟨.bot, trivial, fun j hj ↦ ?_⟩; cases j <;> simp [Prod.isUnit_iff, ha, hb] at hj ⊢
    · refine ⟨.right, isUnit_iff_ne_zero.mpr hb, fun j hj ↦ ?_⟩
      cases j <;> simp [Prod.isUnit_iff, ha, hb] at hj ⊢
    · refine ⟨.left, isUnit_iff_ne_zero.mpr ha, fun j hj ↦ ?_⟩
      cases j <;> simp [Prod.isUnit_iff, ha, hb] at hj ⊢
    · refine ⟨.mid, Prod.isUnit_iff.mpr ⟨isUnit_iff_ne_zero.mpr ha, isUnit_iff_ne_zero.mpr hb⟩,
        fun j hj ↦ ?_⟩
      cases j with | top => exact False.elim hj | _ => decide
  | left =>
    let a : ℝ := x
    change ∃ m, IsGreatest (intRealPairDiamondSystem.unitIndices .left a) m
    rw [Diamond5.unitIndices_directedRingLattice_left]
    by_cases ha : a = 0
    · refine ⟨.bot, trivial, fun j hj ↦ ?_⟩; cases j <;> simp [ha] at hj ⊢
    · refine ⟨.left, isUnit_iff_ne_zero.mpr ha, fun j hj ↦ ?_⟩; cases j <;> simp [ha] at hj ⊢
  | right =>
    let b : ℝ := x
    change ∃ m, IsGreatest (intRealPairDiamondSystem.unitIndices .right b) m
    rw [Diamond5.unitIndices_directedRingLattice_right]
    by_cases hb : b = 0
    · refine ⟨.bot, trivial, fun j hj ↦ ?_⟩; cases j <;> simp [hb] at hj ⊢
    · refine ⟨.right, isUnit_iff_ne_zero.mpr hb, fun j hj ↦ ?_⟩; cases j <;> simp [hb] at hj ⊢
  | bot =>
    rw [Diamond5.unitIndices_directedRingLattice_bot]
    exact ⟨.bot, isGreatest_singleton⟩

/-- `intRealPairDiamondSystem.Meadow` admits a common meadow structure. -/
theorem isCommonMeadow_intRealPairDiamondSystem :
    PreMeadowWithA.IsCommonMeadow intRealPairDiamondSystem.Meadow :=
  (intRealPairDiamondSystem.isCommonMeadow_iff).mpr
    exists_isGreatest_unitIndices_intRealPairDiamondSystem

/-- Canonical `CommonMeadow` structure on `intRealPairDiamondSystem.Meadow`. -/
@[instance_reducible]
noncomputable def commonMeadowIntRealPairDiamond : CommonMeadow intRealPairDiamondSystem.Meadow :=
  PreMeadowWithA.IsCommonMeadow.toCommonMeadow isCommonMeadow_intRealPairDiamondSystem

/-- Separation witness: there exists a common meadow that is not flasque. -/
theorem exists_commonMeadow_not_isFlasque :
    ∃ (M : Type) (_ : CommonMeadow M), ¬ IsFlasque M :=
  ⟨intRealPairDiamondSystem.Meadow, commonMeadowIntRealPairDiamond,
    not_isFlasque_intRealPairDiamondSystem⟩

/-! ### 5. Non-flasque sharpness counterexample for the top-fiber unit-locus criterion -/

/-- Five-vertex diamond directed lattice of rings with `ZMod 2` at `.top`, `ZMod 2 × ZMod 2` at
`.mid` via the diagonal map `a ↦ (a, a)`, and `RingHom.fst (ZMod 2) (ZMod 2)` into `ZMod 2` on both
branches `.left` and `.right`. -/
@[expose, reducible]
def zmod2DiagPi1Pi1System : DirectedRingLattice Diamond5 :=
  Diamond5.directedRingLattice (RingHom.prod (RingHom.id (ZMod 2)) (RingHom.id (ZMod 2)))
    (RingHom.fst (ZMod 2) (ZMod 2)) (RingHom.fst (ZMod 2) (ZMod 2))

/-- Definitional unfolding of `PreMeadow.zmod2DiagPi1Pi1System`. -/
theorem zmod2DiagPi1Pi1System_def :
    zmod2DiagPi1Pi1System =
      Diamond5.directedRingLattice (RingHom.prod (RingHom.id (ZMod 2)) (RingHom.id (ZMod 2)))
        (RingHom.fst (ZMod 2) (ZMod 2)) (RingHom.fst (ZMod 2) (ZMod 2)) := rfl

/-- `((1 : ZMod 2), (0 : ZMod 2))` does not lie in the range of the diagonal homomorphism
`a ↦ (a, a)` on `ZMod 2`. -/
theorem not_mem_range_diagZMod2 :
    ((1 : ZMod 2), (0 : ZMod 2)) ∉
      Set.range (RingHom.prod (RingHom.id (ZMod 2)) (RingHom.id (ZMod 2))) := by
  rintro ⟨a, ha⟩; rcases zmod2_cases a with rfl | rfl <;> revert ha <;> decide

/-- `zmod2DiagPi1Pi1System.Meadow` is not flasque because the diagonal homomorphism
`ZMod 2 →+* ZMod 2 × ZMod 2` is not surjective. -/
theorem not_isFlasque_zmod2DiagPi1Pi1System : ¬ IsFlasque zmod2DiagPi1Pi1System.Meadow := by
  rw [zmod2DiagPi1Pi1System_def, Diamond5.isFlasque_directedRingLattice_iff]
  exact fun ⟨hsurj, _, _⟩ ↦ not_mem_range_diagZMod2 (hsurj ((1 : ZMod 2), (0 : ZMod 2)))

/-- Canonical ring isomorphism identifying the top fiber `Fiber zmod2DiagPi1Pi1System.Meadow ⊤`
with `ZMod 2`. -/
def zmod2DiagPi1Pi1FiberTopRingEquiv : Fiber zmod2DiagPi1Pi1System.Meadow ⊤ ≃+* ZMod 2 :=
  zmod2DiagPi1Pi1System.fiberRingEquiv .top

/-- Every element `y` of the top fiber `Fiber zmod2DiagPi1Pi1System.Meadow ⊤` (`0 * y = 0`) has a
greatest element in its unit locus `unitZeros y.val`. -/
theorem forall_fiberTop_exists_isGreatest_unitZeros_zmod2DiagPi1Pi1System :
    ∀ y : Fiber zmod2DiagPi1Pi1System.Meadow ⊤,
      ∃ m : ZeroMul zmod2DiagPi1Pi1System.Meadow, IsGreatest (unitZeros y.val) m := by
  intro y
  let eqv := zmod2DiagPi1Pi1FiberTopRingEquiv
  rcases zmod2_cases (eqv y) with h0 | h1
  · have hy : y = 0 := eqv.injective (h0.trans (map_zero eqv).symm)
    rw [hy, Fiber.val_zero, ZeroMul.val_top, unitZeros_zero]
    exact ⟨⊥, isGreatest_singleton⟩
  · have hy : y = 1 := eqv.injective (h1.trans (map_one eqv).symm)
    rw [hy, Fiber.val_one, ZeroMul.val_top, add_zero, unitZeros_one]
    exact ⟨⊤, Set.mem_univ ⊤, fun _ _ ↦ le_top⟩

/-- For `(1, 0) : ZMod 2 × ZMod 2` in the `.mid` ring of `zmod2DiagPi1Pi1System`, the index unit
locus is `{.left, .right, .bot}`. -/
theorem unitIndices_zmod2DiagPi1Pi1System_mid_one_zero :
    zmod2DiagPi1Pi1System.unitIndices .mid ((1 : ZMod 2), (0 : ZMod 2)) =
      {.left, .right, .bot} := by
  rw [Diamond5.unitIndices_directedRingLattice_mid]; ext j; cases j <;> simp

/-- `.left` is a maximal element of
`zmod2DiagPi1Pi1System.unitIndices .mid ((1 : ZMod 2), (0 : ZMod 2))`. -/
theorem maximal_left_unitIndices_zmod2DiagPi1Pi1System :
    Maximal (· ∈ zmod2DiagPi1Pi1System.unitIndices .mid ((1 : ZMod 2), (0 : ZMod 2))) .left := by
  rw [unitIndices_zmod2DiagPi1Pi1System_mid_one_zero]
  refine ⟨by simp, fun j hj hlj ↦ ?_⟩
  rcases hj with rfl | rfl | rfl <;> revert hlj <;> decide

/-- `.right` is a maximal element of
`zmod2DiagPi1Pi1System.unitIndices .mid ((1 : ZMod 2), (0 : ZMod 2))` distinct from `.left`. -/
theorem maximal_right_unitIndices_zmod2DiagPi1Pi1System :
    Maximal (· ∈ zmod2DiagPi1Pi1System.unitIndices .mid ((1 : ZMod 2), (0 : ZMod 2))) .right := by
  rw [unitIndices_zmod2DiagPi1Pi1System_mid_one_zero]
  refine ⟨by simp, fun j hj hrj ↦ ?_⟩
  rcases hj with rfl | rfl | rfl <;> revert hrj <;> decide

/-- The element `⟨.mid, ((1 : ZMod 2), (0 : ZMod 2))⟩` of `zmod2DiagPi1Pi1System.Meadow` has no
greatest element in its unit locus `unitZeros`. -/
theorem not_exists_isGreatest_unitZeros_zmod2DiagPi1Pi1System_mid_one_zero :
    ¬ ∃ m : ZeroMul zmod2DiagPi1Pi1System.Meadow,
      IsGreatest
        (unitZeros (⟨.mid, ((1 : ZMod 2), (0 : ZMod 2))⟩ : zmod2DiagPi1Pi1System.Meadow)) m := by
  rintro ⟨e, he_mem, he_ge⟩
  refine not_exists_isGreatest_left_right_bot ⟨zmod2DiagPi1Pi1System.zeroMulOrderIso e, ?_, ?_⟩
  · rw [← unitIndices_zmod2DiagPi1Pi1System_mid_one_zero]
    exact (zmod2DiagPi1Pi1System.mem_unitZeros_mk_iff .mid _ e).mp he_mem
  · intro j hj
    rw [← unitIndices_zmod2DiagPi1Pi1System_mid_one_zero] at hj
    rw [← zmod2DiagPi1Pi1System.zeroMulOrderIso.symm.map_rel_iff, OrderIso.symm_apply_apply]
    exact he_ge ((zmod2DiagPi1Pi1System.zeroMulOrderIso_symm_mem_unitZeros_iff).mpr hj)

/-- `zmod2DiagPi1Pi1System.Meadow` does not admit a common meadow structure despite every top-fiber
element having a greatest element in `unitZeros`. -/
theorem not_isCommonMeadow_zmod2DiagPi1Pi1System :
    ¬ PreMeadowWithA.IsCommonMeadow zmod2DiagPi1Pi1System.Meadow := by
  rw [PreMeadowWithA.isCommonMeadow_iff_forall_exists_isGreatest_unitZeros]
  exact fun h ↦ not_exists_isGreatest_unitZeros_zmod2DiagPi1Pi1System_mid_one_zero
    (h ⟨.mid, ((1 : ZMod 2), (0 : ZMod 2))⟩)

/-- Hypothesis-sharpness witness for `IsFlasque` in the top-fiber common-meadow criterion: there
exists a non-flasque pre-meadow with `abf` in which every top-fiber element has a greatest element
in `unitZeros`, yet `PreMeadowWithA.IsCommonMeadow` fails. -/
theorem exists_not_isFlasque_fiberTop_unitZeros_greatest_not_isCommonMeadow :
    ∃ (P : Type) (_ : PreMeadowWithA P),
      ¬ IsFlasque P ∧
        (∀ y : Fiber P ⊤, ∃ m : ZeroMul P, IsGreatest (unitZeros y.val) m) ∧
        ¬ PreMeadowWithA.IsCommonMeadow P :=
  ⟨zmod2DiagPi1Pi1System.Meadow, inferInstance,
    not_isFlasque_zmod2DiagPi1Pi1System,
    forall_fiberTop_exists_isGreatest_unitZeros_zmod2DiagPi1Pi1System,
    not_isCommonMeadow_zmod2DiagPi1Pi1System⟩

end PreMeadow

end Papers.arxiv_2407_08375
