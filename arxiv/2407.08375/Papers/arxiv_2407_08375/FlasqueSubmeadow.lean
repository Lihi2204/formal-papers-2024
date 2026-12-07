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

public import Papers.arxiv_2407_08375.Flasque
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Basic.Complex.Basic

import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Artinian.Module

/-!
# Largest Flasque Submeadow, Common-Meadow Preservation, and Diamond Examples

Construction and structural theory of the largest flasque submeadow `PreMeadow.flasqueCore P`
(`P_0 + 0 · P`) of a pre-meadow with absorbent element `abf`, its factorization diagram
`P_0 × 0 · P ↠ P_0 + 0 · P ↪ P`, a counterexample and three sharp repaired criteria for common
meadow preservation under `flasqueCore`, and the concluding 5-element diamond examples of Section 3
of João Dias and Bruno Dinis, *Flasque Meadows* (`arXiv:2407.08375v1`, lines 666–712).

## Main declarations
- `PreMeadow.flasqueCore`, `PreMeadow.coe_flasqueCore_eq_fiberTop_add_zeroMul`,
  `PreMeadow.instPreMeadowWithAFlasqueCore`, `PreMeadow.isFlasque_flasqueCore`,
  `PreMeadow.flasqueCoreFiberTopRingEquiv`, `PreMeadow.flasqueCoreZeroMulOrderIso`,
  `PreMeadow.range_flasqueCoreFiberToFiberHom`, `PreMeadow.flasqueCoreFiberRingEquivRange`,
  `PreMeadow.le_flasqueCore_of_isFlasque`, `PreMeadow.isGreatest_flasqueCore_with_fiberTop`,
  `PreMeadow.flasqueCore_eq_top_iff`, `PreMeadow.TopZeroProduct`,
  `PreMeadow.topZeroToFlasqueCoreHom`, `PreMeadow.topZeroToFlasqueCoreHom_surjective`
- `PreMeadow.Diamond5.isCommonMeadow_directedRingLattice_iff`, `PreMeadow.ZLoc5`,
  `PreMeadow.zLoc5ToZMod5`, `PreMeadow.isUnit_zLoc5_iff`, `PreMeadow.zLoc5CounterexampleSystem`,
  `PreMeadow.isCommonMeadow_zLoc5CounterexampleSystem`,
  `PreMeadow.exists_commonMeadow_not_isCommonMeadow_flasqueCore`
- `PreMeadow.isCommonMeadow_flasqueCore_iff`, `PreMeadow.forall_inv_mem_flasqueCore_iff`,
  `PreMeadow.forall_inv_mem_flasqueCore_iff_image_unitZeros_eq`,
  `PreMeadow.commonMeadowFlasqueCoreOfInvMem`, `PreMeadow.isCommonMeadow_flasqueCore_of_inv_mem`,
  `PreMeadow.isUnit_of_map_isUnit_of_isArtinianRing`,
  `PreMeadow.inv_mem_flasqueCore_of_isArtinianRing_fiberTop`,
  `PreMeadow.image_unitZeros_flasqueCore_eq_of_isArtinianRing_fiberTop`,
  `PreMeadow.commonMeadowFlasqueCoreOfIsArtinianRingFiberTop`,
  `PreMeadow.isCommonMeadow_flasqueCore_of_isArtinianRing_fiberTop`
- `PreMeadow.realComplexDiamondSystem`, `PreMeadow.isCommonMeadow_realComplexDiamondSystem`,
  `PreMeadow.not_isFlasque_realComplexDiamondSystem`, `PreMeadow.intPairPrintedDiamondSystem`,
  `PreMeadow.not_isFlasque_intPairPrintedDiamondSystem`, `PreMeadow.intConstantDiamondSystem`,
  `PreMeadow.intConstantDiamondToFlasqueCoreEquiv`,
  `PreMeadow.isCommonMeadow_flasqueCore_realComplexDiamondSystem`

## Source correspondence
`main.tex` (`arXiv:2407.08375v1`, Section 3, lines 666–712):
- Lines 666–673 (`P_0 + 0 · P` & `P_0 × 0 · P ↠ P_0 + 0 · P ↪ P`): `PreMeadow.flasqueCore`,
  `PreMeadow.coe_flasqueCore_eq_fiberTop_add_zeroMul`, `PreMeadow.TopZeroProduct`,
  `PreMeadow.topZeroToFlasqueCoreHom`, `PreMeadow.topZeroToFlasqueCoreHom_surjective`,
  `SubPreMeadow.subtypeHom_injective`.
- Lines 675–682 (flasqueness, maximality, and common-meadow preservation of `\overline{P}`):
  `PreMeadow.isFlasque_flasqueCore`, `PreMeadow.le_flasqueCore_of_isFlasque`,
  `PreMeadow.isGreatest_flasqueCore_with_fiberTop`,
  `PreMeadow.exists_commonMeadow_not_isCommonMeadow_flasqueCore`,
  `PreMeadow.isCommonMeadow_flasqueCore_iff`, `PreMeadow.isCommonMeadow_flasqueCore_of_inv_mem`,
  `PreMeadow.isCommonMeadow_flasqueCore_of_isArtinianRing_fiberTop`.
- Lines 684–712 (diamond example `ℤ, ℝ × ℝ, ℂ, ℝ, {abf}` and transition-map image submeadow):
  `PreMeadow.range_flasqueCoreFiberToFiberHom`, `PreMeadow.realComplexDiamondSystem`,
  `PreMeadow.isCommonMeadow_realComplexDiamondSystem`,
  `PreMeadow.not_isFlasque_realComplexDiamondSystem`, `PreMeadow.intPairPrintedDiamondSystem`,
  `PreMeadow.not_isFlasque_intPairPrintedDiamondSystem`, `PreMeadow.intConstantDiamondSystem`,
  `PreMeadow.intConstantDiamondToFlasqueCoreEquiv`,
  `PreMeadow.isCommonMeadow_flasqueCore_realComplexDiamondSystem`.

## Formalization notes
1. **Lines 676–682 (common-meadow preservation for `\overline{P} = P_0 + 0 · P`)**:
   Statement discrepancy on line 676: line 681 identifies the unit locus of `x ∈ P_0` in
   `\overline{P}` with `J_x` in `P`, whereas `\overline{P}_e = \mathrm{im}(f_{0, e})` need not
   contain inverses from `P_e` (`PreMeadow.exists_commonMeadow_not_isCommonMeadow_flasqueCore`).
   Repaired by `PreMeadow.isCommonMeadow_flasqueCore_iff`,
   `PreMeadow.isCommonMeadow_flasqueCore_of_inv_mem`, and unconditionally for Artinian `P_0` by
   `PreMeadow.isCommonMeadow_flasqueCore_of_isArtinianRing_fiberTop`.
2. **Lines 699–711 (middle vertex of the second diamond diagram)**:
   Statement discrepancy on lines 700–710: the image of `ℤ → ℝ × ℝ`, `n ↦ (n, n)` is `{(n, n)} ≅ ℤ`
   rather than `ℤ × ℤ`. `PreMeadow.intPairPrintedDiamondSystem` is not flasque
   (`PreMeadow.not_isFlasque_intPairPrintedDiamondSystem`), whereas
   `PreMeadow.flasqueCore PreMeadow.realComplexDiamondSystem.Meadow` is isomorphic to
   `PreMeadow.intConstantDiamondSystem.Meadow` (`PreMeadow.intConstantDiamondToFlasqueCoreEquiv`).
-/

public section

universe u v

namespace Papers.arxiv_2407_08375

open _root_.PreMeadow _root_.PreMeadowWithA _root_.CommonMeadow _root_.DirectedRingLattice
  _root_.RingIdealMeadow _root_.SubPreMeadow

namespace PreMeadow

/-! ### Largest flasque submeadow `flasqueCore P = P_0 + 0 · P` -/

private theorem add_zero_mul_mul_add_zero_mul {P : Type u} [PreMeadow P]
    {y₁ y₂ : P} (hy₁ : 0 * y₁ = 0) (hy₂ : 0 * y₂ = 0) (z₁ z₂ : P) :
    (y₁ + 0 * z₁) * (y₂ + 0 * z₂) = y₁ * y₂ + 0 * (z₁ * z₂) := by
  have h₁ : y₁ * (0 * z₂) = 0 * z₂ := by rw [← mul_assoc, mul_comm y₁ 0, hy₁]
  have h₂ : 0 * z₁ * y₂ = 0 * z₁ := by rw [mul_right_comm, hy₂]
  have h₃ : 0 * z₁ * (0 * z₂) = 0 * (z₁ * z₂) := by rw [zero_mul_mul_zero_mul, zero_mul_mul]
  calc (y₁ + 0 * z₁) * (y₂ + 0 * z₂)
      = (y₁ * y₂ + y₁ * (0 * z₂)) + (0 * z₁ * y₂ + 0 * z₁ * (0 * z₂)) := by
          rw [add_mul, mul_add, mul_add]
    _ = y₁ * y₂ + ((0 * z₂ + 0 * z₁) + 0 * (z₁ * z₂)) := by
          rw [h₁, h₂, h₃, add_assoc, ← add_assoc (0 * z₂)]
    _ = y₁ * y₂ + 0 * (z₁ * z₂) := by
          rw [zero_mul_add_zero_mul, ← zero_mul_mul, mul_comm z₂ z₁, zero_mul_idem_add]

/-- The largest flasque submeadow `P_0 + 0 · P` of a pre-meadow `P` with absorbent element `abf`,
consisting of all elements `x : P` that decompose as `x = y + 0 * x` with `0 * y = 0`. -/
@[expose] def flasqueCore (P : Type u) [PreMeadowWithA P] : SubPreMeadow P where
  carrier := {x : P | ∃ y : P, 0 * y = 0 ∧ x = y + 0 * x}
  zero_mem' := ⟨0, zero_mul_zero, (add_zero_mul 0).symm⟩
  one_mem' := ⟨1, mul_one 0, (add_zero_mul 1).symm⟩
  add_mem' := by
    rintro x₁ x₂ ⟨y₁, hy₁, hx₁⟩ ⟨y₂, hy₂, hx₂⟩
    refine ⟨y₁ + y₂, by rw [zero_mul_add, hy₁, hy₂], ?_⟩
    calc x₁ + x₂ = (y₁ + 0 * x₁) + (y₂ + 0 * x₂) := by rw [← hx₁, ← hx₂]
      _ = (y₁ + y₂) + (0 * x₁ + 0 * x₂) := add_add_add_comm y₁ (0 * x₁) y₂ (0 * x₂)
      _ = (y₁ + y₂) + 0 * (x₁ + x₂) := by rw [zero_mul_add_zero_mul, zero_mul_add]
  neg_mem' := by
    rintro x ⟨y, hy, hx⟩
    refine ⟨-y, by rw [zero_mul_neg, hy], ?_⟩
    calc -x = -(y + 0 * x) := congrArg Neg.neg hx
      _ = -y + 0 * (-x) := by rw [neg_add_distrib, neg_zero_mul, zero_mul_neg]
  mul_mem' := by
    rintro x₁ x₂ ⟨y₁, hy₁, hx₁⟩ ⟨y₂, hy₂, hx₂⟩
    exact ⟨y₁ * y₂, by rw [← mul_assoc, hy₁, hy₂], by
      calc x₁ * x₂ = (y₁ + 0 * x₁) * (y₂ + 0 * x₂) := by rw [← hx₁, ← hx₂]
        _ = y₁ * y₂ + 0 * (x₁ * x₂) := add_zero_mul_mul_add_zero_mul hy₁ hy₂ x₁ x₂⟩

/-- Carrier characterization of `PreMeadow.flasqueCore`. -/
theorem flasqueCore_def (P : Type u) [PreMeadowWithA P] :
    (flasqueCore P : Set P) = {x : P | ∃ y : P, 0 * y = 0 ∧ x = y + 0 * x} := rfl

@[simp, grind =] theorem mem_flasqueCore_iff {P : Type u} [PreMeadowWithA P] {x : P} :
    x ∈ flasqueCore P ↔ ∃ y : P, 0 * y = 0 ∧ x = y + 0 * x := Iff.rfl

section PointwiseFlasqueCore
open scoped Pointwise

/-- Pointwise set-sum identification `(flasqueCore P : Set P) = P_0 + 0 · P`. -/
theorem coe_flasqueCore_eq_fiberTop_add_zeroMul (P : Type u) [PreMeadowWithA P] :
    (flasqueCore P : Set P) = {y : P | 0 * y = 0} + Set.range ((0 : P) * ·) := by
  ext x; rw [SetLike.mem_coe, mem_flasqueCore_iff, Set.mem_add]
  refine ⟨fun ⟨y, hy, hx⟩ ↦ ⟨y, hy, 0 * x, ⟨x, rfl⟩, hx.symm⟩, ?_⟩
  rintro ⟨y, hy, _, ⟨z, rfl⟩, rfl⟩
  have hy0 : 0 * y = 0 := hy
  exact ⟨y, hy0, by rw [zero_mul_add, hy0, zero_mul_zero_mul]⟩

end PointwiseFlasqueCore

/-- Every element of the top fiber `P_0 = {y : P | 0 * y = 0}` belongs to `flasqueCore P`. -/
theorem mem_flasqueCore_of_zero_mul_eq_zero {P : Type u} [PreMeadowWithA P] {y : P}
    (hy : 0 * y = 0) : y ∈ flasqueCore P := ⟨y, hy, by rw [hy, add_zero]⟩
/-- Every zero-multiple `0 * x` belongs to `flasqueCore P`. -/
theorem zero_mul_mem_flasqueCore {P : Type u} [PreMeadowWithA P] (x : P) :
    0 * x ∈ flasqueCore P := ⟨0, zero_mul_zero, by rw [zero_add, zero_mul_zero_mul]⟩
/-- Every fixed point of `0 * ·` belongs to `flasqueCore P`. -/
theorem mem_flasqueCore_of_zero_mul_eq {P : Type u} [PreMeadowWithA P] {e : P} (he : 0 * e = e) :
    e ∈ flasqueCore P := he ▸ zero_mul_mem_flasqueCore e
/-- The absorbent element `abf` belongs to `flasqueCore P`. -/
theorem abf_mem_flasqueCore (P : Type u) [PreMeadowWithA P] : (abf : P) ∈ flasqueCore P :=
  mem_flasqueCore_of_zero_mul_eq zero_mul_abf
/-- Canonical `PreMeadowWithA` structure on `flasqueCore P` with absorbent element `abf`. -/
instance instPreMeadowWithAFlasqueCore (P : Type u) [PreMeadowWithA P] :
    PreMeadowWithA (flasqueCore P) := (flasqueCore P).preMeadowWithA (abf_mem_flasqueCore P)
@[simp, norm_cast] theorem coe_abf_flasqueCore (P : Type u) [PreMeadowWithA P] :
    ((abf : flasqueCore P) : P) = abf := rfl
/-- `flasqueCore P` is unconditionally a flasque pre-meadow with `abf`. -/
theorem isFlasque_flasqueCore (P : Type u) [PreMeadowWithA P] : IsFlasque (flasqueCore P) :=
  isFlasque_of_forall_exists_zero_mul_eq_zero_add fun x ↦
    let ⟨y, hy0, hx⟩ := x.2
    ⟨⟨y, mem_flasqueCore_of_zero_mul_eq_zero hy0⟩, Subtype.ext hy0, Subtype.ext hx⟩
/-- The `0`-fiber of `flasqueCore P` inside `P` coincides with the entire `0`-fiber `P_0` of `P`. -/
theorem setOf_mem_flasqueCore_and_zero_mul_eq_zero (P : Type u) [PreMeadowWithA P] :
    {x : P | x ∈ flasqueCore P ∧ 0 * x = 0} = {x : P | 0 * x = 0} :=
  Set.ext fun _ ↦ ⟨fun h ↦ h.2, fun hx ↦ ⟨mem_flasqueCore_of_zero_mul_eq_zero hx, hx⟩⟩

/-- Canonical ring isomorphism `Fiber (flasqueCore P) ⊤ ≃+* Fiber P ⊤` (`\overline{P}_0 = P_0`). -/
@[expose] def flasqueCoreFiberTopRingEquiv (P : Type u) [PreMeadowWithA P] :
    Fiber (flasqueCore P) ⊤ ≃+* Fiber P ⊤ where
  toFun x := ⟨x.val.val, congrArg Subtype.val x.zero_mul_val⟩
  invFun y :=
    ⟨⟨y.val, mem_flasqueCore_of_zero_mul_eq_zero y.zero_mul_val⟩, Subtype.ext y.zero_mul_val⟩
  left_inv _ := Fiber.ext (Subtype.ext rfl)
  right_inv _ := Fiber.ext rfl
  map_mul' _ _ := Fiber.ext rfl
  map_add' _ _ := Fiber.ext rfl

@[simp, grind =] theorem val_flasqueCoreFiberTopRingEquiv {P : Type u} [PreMeadowWithA P]
    (x : Fiber (flasqueCore P) ⊤) : (flasqueCoreFiberTopRingEquiv P x).val = x.val.val := rfl
@[simp, grind =] theorem coe_val_flasqueCoreFiberTopRingEquiv_symm {P : Type u} [PreMeadowWithA P]
    (y : Fiber P ⊤) : (((flasqueCoreFiberTopRingEquiv P).symm y).val : P) = y.val := rfl

/-- Canonical order isomorphism `ZeroMul (flasqueCore P) ≃o ZeroMul P`
(`0 · \overline{P} = 0 · P`). -/
@[expose] def flasqueCoreZeroMulOrderIso (P : Type u) [PreMeadowWithA P] :
    ZeroMul (flasqueCore P) ≃o ZeroMul P where
  toFun := ZeroMul.map (flasqueCore P).subtypeHom
  invFun e := ⟨⟨e.val, mem_flasqueCore_of_zero_mul_eq e.zero_mul_val⟩, Subtype.ext e.zero_mul_val⟩
  left_inv _ := ZeroMul.ext (Subtype.ext rfl)
  right_inv _ := ZeroMul.ext rfl
  map_rel_iff' {e₁ e₂} := by
    change (e₁.val * e₂.val : flasqueCore P).val = e₁.val.val ↔ e₁.val * e₂.val = e₁.val
    exact Subtype.val_injective.eq_iff

@[simp, grind =] theorem val_flasqueCoreZeroMulOrderIso {P : Type u} [PreMeadowWithA P]
    (e : ZeroMul (flasqueCore P)) : (flasqueCoreZeroMulOrderIso P e).val = e.val.val := rfl
@[simp, grind =] theorem coe_val_flasqueCoreZeroMulOrderIso_symm {P : Type u} [PreMeadowWithA P]
    (e : ZeroMul P) : (((flasqueCoreZeroMulOrderIso P).symm e).val : P) = e.val := rfl

/-- Canonical injective ring homomorphism from the `e`-fiber of `flasqueCore P` into `Fiber P e`. -/
@[expose] def flasqueCoreFiberToFiberHom (P : Type u) [PreMeadowWithA P] (e : ZeroMul P) :
    Fiber (flasqueCore P) ((flasqueCoreZeroMulOrderIso P).symm e) →+* Fiber P e where
  toFun x := ⟨x.val.val, congrArg Subtype.val x.zero_mul_val⟩
  map_one' := Fiber.ext rfl
  map_mul' _ _ := Fiber.ext rfl
  map_zero' := Fiber.ext rfl
  map_add' _ _ := Fiber.ext rfl

@[simp, grind =] theorem val_flasqueCoreFiberToFiberHom {P : Type u} [PreMeadowWithA P]
    (e : ZeroMul P) (x : Fiber (flasqueCore P) ((flasqueCoreZeroMulOrderIso P).symm e)) :
    (flasqueCoreFiberToFiberHom P e x).val = x.val.val := rfl

/-- `flasqueCoreFiberToFiberHom P e` is injective. -/
theorem flasqueCoreFiberToFiberHom_injective {P : Type u} [PreMeadowWithA P] (e : ZeroMul P) :
    Function.Injective (flasqueCoreFiberToFiberHom P e) :=
  fun _ _ h ↦ Fiber.ext (Subtype.ext (congrArg Fiber.val h))

/-- An element `z : Fiber P e` lies in `flasqueCore P` iff it lies in
`(transitionMap (le_top : e ≤ ⊤)).range`. -/
theorem val_mem_flasqueCore_iff_mem_range_transitionMap {P : Type u} [PreMeadowWithA P]
    {e : ZeroMul P} (z : Fiber P e) :
    z.val ∈ flasqueCore P ↔ z ∈ (transitionMap (le_top : e ≤ ⊤)).range := by
  rw [mem_flasqueCore_iff, RingHom.mem_range]
  exact ⟨fun ⟨y, hy0, hz⟩ ↦ ⟨⟨y, by rw [hy0, ZeroMul.val_top]⟩,
      Fiber.ext (by rw [val_transitionMap, ← z.zero_mul_val, ← hz])⟩,
    fun ⟨y, hy⟩ ↦ ⟨y.val, by rw [y.zero_mul_val, ZeroMul.val_top],
      by rw [z.zero_mul_val, ← val_transitionMap (le_top : e ≤ ⊤) y, hy]⟩⟩

/-- Set-level fiber identification `{z : Fiber P e | z.val ∈ flasqueCore P}` with the image of
`transitionMap (le_top : e ≤ ⊤)`. -/
theorem setOf_val_mem_flasqueCore_eq_range_transitionMap (P : Type u) [PreMeadowWithA P]
    (e : ZeroMul P) :
    {z : Fiber P e | z.val ∈ flasqueCore P} = ((transitionMap (le_top : e ≤ ⊤)).range : Set _) :=
  Set.ext val_mem_flasqueCore_iff_mem_range_transitionMap

/-- For every `e : ZeroMul P`, the image subring of `Fiber (flasqueCore P) _` inside `Fiber P e`
equals `(transitionMap (le_top : e ≤ ⊤)).range`. -/
@[simp] theorem range_flasqueCoreFiberToFiberHom (P : Type u) [PreMeadowWithA P] (e : ZeroMul P) :
    (flasqueCoreFiberToFiberHom P e).range = (transitionMap (le_top : e ≤ ⊤)).range := by
  ext z; rw [RingHom.mem_range, ← val_mem_flasqueCore_iff_mem_range_transitionMap]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.val.2,
    fun hz ↦ ⟨⟨⟨z.val, hz⟩, Subtype.ext z.zero_mul_val⟩, Fiber.ext rfl⟩⟩

/-- Canonical ring isomorphism between the `e`-fiber of `flasqueCore P` and the transition-map
image subring `(transitionMap (le_top : e ≤ ⊤)).range` inside `Fiber P e`. -/
noncomputable def flasqueCoreFiberRingEquivRange (P : Type u) [PreMeadowWithA P] (e : ZeroMul P) :
    Fiber (flasqueCore P) ((flasqueCoreZeroMulOrderIso P).symm e) ≃+*
      (transitionMap (le_top : e ≤ ⊤)).range :=
  (RingEquiv.ofBijective (flasqueCoreFiberToFiberHom P e).rangeRestrict
    ⟨fun _ _ h ↦ flasqueCoreFiberToFiberHom_injective e (congrArg Subtype.val h),
      (flasqueCoreFiberToFiberHom P e).rangeRestrict_surjective⟩).trans
    (RingEquiv.subringCongr (range_flasqueCoreFiberToFiberHom P e))

/-- Maximality of `flasqueCore P`: every sub-pre-meadow `Q` of `P` containing `abf` that is flasque
under `Q.preMeadowWithA habf` is contained in `flasqueCore P`. -/
theorem le_flasqueCore_of_isFlasque {P : Type u} [PreMeadowWithA P] {Q : SubPreMeadow P}
    (habf : abf ∈ Q) (hQ : @IsFlasque Q (Q.preMeadowWithA habf)) : Q ≤ flasqueCore P := by
  let _ : PreMeadowWithA Q := Q.preMeadowWithA habf
  intro x hx
  obtain ⟨y, hy0, hxy⟩ := hQ.exists_zero_mul_eq_zero_add ⟨x, hx⟩
  exact ⟨y.1, congrArg Subtype.val hy0, congrArg Subtype.val hxy⟩

/-- `flasqueCore P` is the greatest flasque sub-pre-meadow of `P` containing `abf`. -/
theorem isGreatest_flasqueCore (P : Type u) [PreMeadowWithA P] :
    IsGreatest {Q : SubPreMeadow P | ∃ habf : abf ∈ Q, @IsFlasque Q (Q.preMeadowWithA habf)}
      (flasqueCore P) :=
  ⟨⟨abf_mem_flasqueCore P, isFlasque_flasqueCore P⟩,
    fun _ ⟨habf, hQ⟩ ↦ le_flasqueCore_of_isFlasque habf hQ⟩

/-- `flasqueCore P` is the greatest flasque sub-pre-meadow of `P` containing `abf` whose `0`-fiber
agrees with `P_0`. -/
theorem isGreatest_flasqueCore_with_fiberTop (P : Type u) [PreMeadowWithA P] :
    IsGreatest
      {Q : SubPreMeadow P | ∃ habf : abf ∈ Q,
        @IsFlasque Q (Q.preMeadowWithA habf) ∧
          {x : P | x ∈ Q ∧ 0 * x = 0} = {x : P | 0 * x = 0}}
      (flasqueCore P) :=
  ⟨⟨abf_mem_flasqueCore P, isFlasque_flasqueCore P,
      setOf_mem_flasqueCore_and_zero_mul_eq_zero P⟩,
    fun _ ⟨habf, hQ, _⟩ ↦ le_flasqueCore_of_isFlasque habf hQ⟩

/-- `flasqueCore P` equals `⊤` if and only if `P` is flasque. -/
@[simp] theorem flasqueCore_eq_top_iff {P : Type u} [PreMeadowWithA P] :
    flasqueCore P = ⊤ ↔ IsFlasque P := by
  rw [isFlasque_iff_forall_exists_zero_mul_eq_zero_add]
  exact ⟨fun h x ↦ mem_flasqueCore_iff.mp (h.symm ▸ SubPreMeadow.mem_top x),
    fun h ↦ SubPreMeadow.ext fun x ↦ ⟨fun _ ↦ SubPreMeadow.mem_top x, fun _ ↦ h x⟩⟩

/-! ### Factorization diagram `P_0 × 0 · P ↠ P_0 + 0 · P ↪ P` -/

/-- The Cartesian product carrier `Fiber P ⊤ × ZeroMul P` (`P_0 × 0 · P`) equipped with coordinate
ring operations on `Fiber P ⊤` and semilattice-product operations on `ZeroMul P`. -/
@[expose] def TopZeroProduct (P : Type u) [PreMeadow P] : Type u := Fiber P ⊤ × ZeroMul P

namespace TopZeroProduct
section Ops
variable {P : Type u} [PreMeadow P]
/-- Additive neutral element `(0, 1)` on `TopZeroProduct P`. -/
instance instZero : Zero (TopZeroProduct P) := ⟨(0, 1)⟩
/-- Multiplicative neutral element `(1, 1)` on `TopZeroProduct P`. -/
instance instOne : One (TopZeroProduct P) := ⟨(1, 1)⟩
/-- Addition `(x, e) + (y, f) = (x + y, e * f)` on `TopZeroProduct P`. -/
instance instAdd : Add (TopZeroProduct P) := ⟨fun p q ↦ (p.1 + q.1, p.2 * q.2)⟩
/-- Unary negation `-(x, e) = (-x, e)` on `TopZeroProduct P`. -/
instance instNeg : Neg (TopZeroProduct P) := ⟨fun p ↦ (-p.1, p.2)⟩
/-- Subtraction `(x, e) - (y, f) = (x - y, e * f)` on `TopZeroProduct P`. -/
instance instSub : Sub (TopZeroProduct P) := ⟨fun p q ↦ (p.1 - q.1, p.2 * q.2)⟩
/-- Multiplication `(x, e) * (y, f) = (x * y, e * f)` on `TopZeroProduct P`. -/
instance instMul : Mul (TopZeroProduct P) := ⟨fun p q ↦ (p.1 * q.1, p.2 * q.2)⟩
end Ops

/-- Canonical `PreMeadow` structure on `TopZeroProduct P` (`P_0 × 0 · P`). -/
instance instPreMeadow (P : Type u) [PreMeadow P] : PreMeadow (TopZeroProduct P) where
  add_assoc a b c := Prod.ext (add_assoc a.1 b.1 c.1) (mul_assoc a.2 b.2 c.2)
  zero_add a := Prod.ext (zero_add a.1) (one_mul a.2)
  add_zero a := Prod.ext (add_zero a.1) (mul_one a.2)
  nsmul := nsmulRec
  add_comm a b := Prod.ext (add_comm a.1 b.1) (mul_comm a.2 b.2)
  mul_assoc a b c := Prod.ext (mul_assoc a.1 b.1 c.1) (mul_assoc a.2 b.2 c.2)
  one_mul a := Prod.ext (one_mul a.1) (one_mul a.2)
  mul_one a := Prod.ext (mul_one a.1) (mul_one a.2)
  npow := npowRec
  mul_comm a b := Prod.ext (mul_comm a.1 b.1) (mul_comm a.2 b.2)
  neg_neg a := Prod.ext (neg_neg a.1) rfl
  left_distrib a b c := Prod.ext (left_distrib a.1 b.1 c.1) (by
    change a.2 * (b.2 * c.2) = (a.2 * b.2) * (a.2 * c.2); rw [mul_mul_mul_comm, mul_self_zeroMul])
  right_distrib a b c := Prod.ext (right_distrib a.1 b.1 c.1) (by
    change (a.2 * b.2) * c.2 = (a.2 * c.2) * (b.2 * c.2); rw [mul_mul_mul_comm, mul_self_zeroMul])
  sub_eq_add_neg a b := Prod.ext (_root_.sub_eq_add_neg a.1 b.1) rfl
  add_neg_eq_zero_mul a := Prod.ext (by change a.1 + -a.1 = 0 * a.1; rw [add_neg_cancel, zero_mul])
    (by change a.2 * a.2 = 1 * a.2; rw [mul_self_zeroMul, one_mul])
  zero_mul_add a b := Prod.ext
    (by change 0 * (a.1 + b.1) = (0 * a.1) * b.1; rw [zero_mul, zero_mul, zero_mul])
    (by change 1 * (a.2 * b.2) = (1 * a.2) * b.2; rw [one_mul, one_mul])
end TopZeroProduct

/-- Canonical surjective pre-meadow homomorphism `TopZeroProduct P → flasqueCore P` sending
`(x, e) ↦ x + e`. -/
@[expose] def topZeroToFlasqueCoreHom (P : Type u) [PreMeadowWithA P] :
    PreMeadowHom (TopZeroProduct P) (flasqueCore P) where
  toFun p := ⟨p.1.val + p.2.val, p.1.val, by rw [p.1.zero_mul_val, ZeroMul.val_top], by
    rw [zero_mul_add, ← zero_mul_add_zero_mul, p.1.zero_mul_val, ZeroMul.val_top, zero_add,
      p.2.zero_mul_val]⟩
  map_zero' := Subtype.ext (by
    change (0 : Fiber P ⊤).val + (1 : ZeroMul P).val = 0
    rw [Fiber.val_zero, ZeroMul.val_top, ZeroMul.val_one, add_zero])
  map_one' := Subtype.ext (by
    change (1 : Fiber P ⊤).val + (1 : ZeroMul P).val = 1
    rw [Fiber.val_one, ZeroMul.val_top, ZeroMul.val_one, add_zero, add_zero])
  map_add' p q := Subtype.ext (by
    change (p.1.val + q.1.val) + (p.2.val * q.2.val) = (p.1.val + p.2.val) + (q.1.val + q.2.val)
    rw [← ZeroMul.add_val_eq_mul_val, add_add_add_comm])
  map_mul' p q := Subtype.ext (by
    change (p.1.val * q.1.val) + (p.2.val * q.2.val) = (p.1.val + p.2.val) * (q.1.val + q.2.val)
    have hp0 : 0 * p.1.val = 0 := by rw [p.1.zero_mul_val, ZeroMul.val_top]
    have hq0 : 0 * q.1.val = 0 := by rw [q.1.zero_mul_val, ZeroMul.val_top]
    have hmul_zm : 0 * (p.2.val * q.2.val) = p.2.val * q.2.val := (p.2 * q.2).zero_mul_val
    rw [← p.2.zero_mul_val, ← q.2.zero_mul_val,
      add_zero_mul_mul_add_zero_mul hp0 hq0 p.2.val q.2.val, p.2.zero_mul_val, q.2.zero_mul_val,
      hmul_zm])

@[simp, grind =] theorem coe_topZeroToFlasqueCoreHom_apply {P : Type u} [PreMeadowWithA P]
    (p : TopZeroProduct P) : ((topZeroToFlasqueCoreHom P p) : P) = p.1.val + p.2.val := rfl

/-- The first map `P_0 × 0 · P ↠ P_0 + 0 · P` in the factorization diagram is surjective. -/
theorem topZeroToFlasqueCoreHom_surjective (P : Type u) [PreMeadowWithA P] :
    Function.Surjective (topZeroToFlasqueCoreHom P) := fun x ↦
  let ⟨y, hy0, hxy⟩ := x.2
  ⟨(⟨y, by rw [hy0, ZeroMul.val_top]⟩, zeroMulOf x.1), Subtype.ext hxy.symm⟩

/-- Composite homomorphism `TopZeroProduct P → flasqueCore P → P` sends `(x, e) ↦ x + e`. -/
@[simp, grind =] theorem subtypeHom_comp_topZeroToFlasqueCoreHom_apply {P : Type u}
    [PreMeadowWithA P] (p : TopZeroProduct P) :
    ((flasqueCore P).subtypeHom.comp (topZeroToFlasqueCoreHom P)) p = p.1.val + p.2.val := rfl

/-- The image of the composite pre-meadow homomorphism `TopZeroProduct P → P` is `flasqueCore P`. -/
@[simp] theorem range_subtypeHom_comp_topZeroToFlasqueCoreHom (P : Type u) [PreMeadowWithA P] :
    ((flasqueCore P).subtypeHom.comp (topZeroToFlasqueCoreHom P)).range = flasqueCore P := by
  ext x; rw [PreMeadowHom.mem_range]
  refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ (topZeroToFlasqueCoreHom P p).2, fun hx ↦ ?_⟩
  obtain ⟨p, hp⟩ := topZeroToFlasqueCoreHom_surjective P ⟨x, hx⟩
  exact ⟨p, congrArg Subtype.val hp⟩

/-! ### Reusable common-meadow characterization for `Diamond5` directed ring systems -/

namespace Diamond5

private theorem exists_isGreatest_mid {Rtop Rmid Rleft Rright : Type u}
    [CommRing Rtop] [Nontrivial Rtop] [CommRing Rmid] [Nontrivial Rmid]
    [CommRing Rleft] [Nontrivial Rleft] [CommRing Rright] [Nontrivial Rright]
    (ftop : Rtop →+* Rmid) (fleft : Rmid →+* Rleft) (fright : Rmid →+* Rright)
    (hmid : ∀ y : Rmid, IsUnit (fleft y) → IsUnit (fright y) → IsUnit y) (y : Rmid) :
    ∃ m : Diamond5, IsGreatest ((directedRingLattice ftop fleft fright).unitIndices .mid y) m := by
  by_cases hy : IsUnit y
  · exact ⟨.mid, ⟨le_rfl, hy⟩, fun _ ⟨hj, _⟩ ↦ hj⟩
  · by_cases hl : IsUnit (fleft y)
    · have hr : ¬ IsUnit (fright y) := fun hr ↦ hy (hmid y hl hr)
      refine ⟨.left, ⟨show Diamond5.left ≤ .mid from trivial, hl⟩, fun j ⟨hj, hu⟩ ↦ ?_⟩
      cases j <;> first | exact False.elim hj | exact False.elim (hy hu) |
        exact False.elim (hr hu) | exact le_rfl | exact bot_le_elem _
    · by_cases hr : IsUnit (fright y)
      · refine ⟨.right, ⟨show Diamond5.right ≤ .mid from trivial, hr⟩, fun j ⟨hj, hu⟩ ↦ ?_⟩
        cases j <;> first | exact False.elim hj | exact False.elim (hy hu) |
          exact False.elim (hl hu) | exact le_rfl | exact bot_le_elem _
      · refine ⟨⊥, ⟨bot_le, isUnit_of_subsingleton _⟩, fun j ⟨hj, hu⟩ ↦ ?_⟩
        cases j <;> first | exact False.elim hj | exact False.elim (hy hu) |
          exact False.elim (hl hu) | exact False.elim (hr hu) | exact le_rfl

/-- `(Diamond5.directedRingLattice ftop fleft fright).Meadow` is a common meadow if and only if
every `y : Rmid` whose images under both `fleft` and `fright` are units is already a unit in
`Rmid`. -/
@[simp] theorem isCommonMeadow_directedRingLattice_iff {Rtop Rmid Rleft Rright : Type u}
    [CommRing Rtop] [Nontrivial Rtop] [CommRing Rmid] [Nontrivial Rmid]
    [CommRing Rleft] [Nontrivial Rleft] [CommRing Rright] [Nontrivial Rright]
    (ftop : Rtop →+* Rmid) (fleft : Rmid →+* Rleft) (fright : Rmid →+* Rright) :
    PreMeadowWithA.IsCommonMeadow (directedRingLattice ftop fleft fright).Meadow ↔
      ∀ y : Rmid, IsUnit (fleft y) → IsUnit (fright y) → IsUnit y := by
  rw [(directedRingLattice ftop fleft fright).isCommonMeadow_iff]
  refine ⟨fun h y hl hr ↦ ?_, fun hmid i x ↦ ?_⟩
  · obtain ⟨m, ⟨hm_le, hm_u⟩, hm_max⟩ := h .mid y
    have hmeq : m = .mid := le_antisymm hm_le (left_sup_right ▸ sup_le
      (hm_max ⟨show Diamond5.left ≤ .mid from trivial, hl⟩)
      (hm_max ⟨show Diamond5.right ≤ .mid from trivial, hr⟩))
    subst hmeq; exact hm_u
  · cases i with
    | bot =>
      exact ⟨⊥, ⟨le_rfl, isUnit_of_subsingleton _⟩, fun _ ⟨hj, _⟩ ↦ le_bot_iff_eq.mp hj ▸ le_rfl⟩
    | left =>
      by_cases hx : IsUnit x
      · exact ⟨.left, ⟨le_rfl, hx⟩, fun _ ⟨hj, _⟩ ↦ hj⟩
      · refine ⟨⊥, ⟨bot_le, isUnit_of_subsingleton _⟩, fun _ ⟨hj, hu⟩ ↦ ?_⟩
        rcases le_left_iff.mp hj with rfl | rfl
        · exact le_rfl
        · exact False.elim (hx hu)
    | right =>
      by_cases hx : IsUnit x
      · exact ⟨.right, ⟨le_rfl, hx⟩, fun _ ⟨hj, _⟩ ↦ hj⟩
      · refine ⟨⊥, ⟨bot_le, isUnit_of_subsingleton _⟩, fun _ ⟨hj, hu⟩ ↦ ?_⟩
        rcases le_right_iff.mp hj with rfl | rfl
        · exact le_rfl
        · exact False.elim (hx hu)
    | mid => exact exists_isGreatest_mid ftop fleft fright hmid x
    | top =>
      by_cases hx : IsUnit x
      · exact ⟨.top, ⟨le_rfl, hx⟩, fun _ ⟨hj, _⟩ ↦ hj⟩
      · obtain ⟨m, ⟨hm_le, hm_u⟩, hm_max⟩ := exists_isGreatest_mid ftop fleft fright hmid (ftop x)
        refine ⟨m, ⟨le_top_elem m, by cases m <;> first | exact False.elim hm_le | exact hm_u⟩,
          fun j ⟨_, hu⟩ ↦ ?_⟩
        cases j with
        | top => exact False.elim (hx hu)
        | mid => exact hm_max ⟨le_rfl, hu⟩
        | left => exact hm_max ⟨show Diamond5.left ≤ .mid from trivial, hu⟩
        | right => exact hm_max ⟨show Diamond5.right ≤ .mid from trivial, hu⟩
        | bot => exact bot_le_elem m

end Diamond5

/-! ### Counterexample to unconditional common-meadow preservation (`ℤ, ℤ_{(5)}, 𝔽₅, 𝔽₅, {abf}`) -/

/-- Localization subring `ℤ_{(5)} = {q ∈ ℚ | 5 ∤ q.den}` of rational numbers whose reduced
denominator is not divisible by `5`. -/
@[expose] def ZLoc5 : Subring ℚ where
  carrier := {q : ℚ | ¬ (5 : ℕ) ∣ q.den}
  mul_mem' {a b} ha hb h := (Nat.prime_five.not_dvd_mul ha hb) (h.trans (Rat.mul_den_dvd a b))
  one_mem' := by change ¬ (5 : ℕ) ∣ (1 : ℚ).den; rw [Rat.den_one]; decide
  add_mem' {a b} ha hb h := (Nat.prime_five.not_dvd_mul ha hb) (h.trans (Rat.add_den_dvd a b))
  zero_mem' := by change ¬ (5 : ℕ) ∣ (0 : ℚ).den; rw [Rat.den_zero]; decide
  neg_mem' {a} ha := by change ¬ (5 : ℕ) ∣ (-a).den; rwa [Rat.neg_den]

/-- Carrier characterization of `PreMeadow.ZLoc5`. -/
theorem zLoc5_def : (ZLoc5 : Set ℚ) = {q : ℚ | ¬ (5 : ℕ) ∣ q.den} := rfl
@[simp, grind =] theorem mem_zLoc5_iff {q : ℚ} : q ∈ ZLoc5 ↔ ¬ (5 : ℕ) ∣ q.den := Iff.rfl

private theorem zLoc5_den_cast_ne_zero (q : ZLoc5) : ((q.1.den : ℕ) : ZMod 5) ≠ 0 :=
  fun h ↦ mem_zLoc5_iff.mp q.2 ((ZMod.natCast_eq_zero_iff q.1.den 5).mp h)

private theorem zLoc5_intCast_eq_zMod5 (q : ZLoc5) :
    ((q.1.den : ℕ) : ZMod 5) * ((q.1.num : ZMod 5) * ((q.1.den : ZMod 5))⁻¹) =
      (q.1.num : ZMod 5) := by
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rw [mul_left_comm, mul_inv_cancel₀ (zLoc5_den_cast_ne_zero q), mul_one]

/-- Canonical residue ring homomorphism `ℤ_{(5)} →+* ZMod 5` sending `a / b ↦ a * b⁻¹ mod 5`. -/
@[expose] noncomputable def zLoc5ToZMod5 : ZLoc5 →+* ZMod 5 :=
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  { toFun := fun q ↦ (q.1.num : ZMod 5) * ((q.1.den : ZMod 5))⁻¹
    map_one' := by change (((1 : ℚ).num : ZMod 5) * (((1 : ℚ).den : ZMod 5))⁻¹) = 1; simp
    map_mul' := fun a b ↦ by
      have hab : (a * b).1 = a.1 * b.1 := rfl
      have hq : (((a.1.den : ℤ) * b.1.den * (a * b).1.num : ℤ) : ℚ) =
          ((((a * b).1.den : ℤ) * a.1.num * b.1.num : ℤ) : ℚ) := by
        push_cast; rw [← Rat.mul_den_eq_num a.1, ← Rat.mul_den_eq_num b.1,
          ← Rat.mul_den_eq_num (a.1 * b.1)]; ring
      have hz := congrArg (Int.cast : ℤ → ZMod 5) (Int.cast_injective hq)
      push_cast at hz
      rw [← hab, ← zLoc5_intCast_eq_zMod5 (a * b), ← zLoc5_intCast_eq_zMod5 a,
        ← zLoc5_intCast_eq_zMod5 b] at hz
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (zLoc5_den_cast_ne_zero a)
        (zLoc5_den_cast_ne_zero b)) (zLoc5_den_cast_ne_zero (a * b)))
        ((by ring : _ = (a.1.den : ZMod 5) * b.1.den * ((a * b).1.den * _)).trans
          (hz.trans (by ring)))
    map_zero' := by change (((0 : ℚ).num : ZMod 5) * (((0 : ℚ).den : ZMod 5))⁻¹) = 0; simp
    map_add' := fun a b ↦ by
      have hab : (a + b).1 = a.1 + b.1 := rfl
      have hq : (((a.1.den : ℤ) * b.1.den * (a + b).1.num : ℤ) : ℚ) =
          ((((a + b).1.den : ℤ) * (a.1.num * b.1.den + a.1.den * b.1.num) : ℤ) : ℚ) := by
        push_cast; rw [← Rat.mul_den_eq_num a.1, ← Rat.mul_den_eq_num b.1,
          ← Rat.mul_den_eq_num (a.1 + b.1)]; ring
      have hz := congrArg (Int.cast : ℤ → ZMod 5) (Int.cast_injective hq)
      push_cast at hz
      rw [← hab, ← zLoc5_intCast_eq_zMod5 (a + b), ← zLoc5_intCast_eq_zMod5 a,
        ← zLoc5_intCast_eq_zMod5 b] at hz
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (zLoc5_den_cast_ne_zero a)
        (zLoc5_den_cast_ne_zero b)) (zLoc5_den_cast_ne_zero (a + b)))
        ((by ring : _ = (a.1.den : ZMod 5) * b.1.den * ((a + b).1.den * _)).trans
          (hz.trans (by ring))) }

@[simp, grind =] theorem zLoc5ToZMod5_apply (q : ZLoc5) :
    zLoc5ToZMod5 q = (q.1.num : ZMod 5) * ((q.1.den : ZMod 5))⁻¹ := rfl
theorem zLoc5ToZMod5_intCast (n : ℤ) : zLoc5ToZMod5 (n : ZLoc5) = (n : ZMod 5) :=
  map_intCast zLoc5ToZMod5 n

/-- An element `q : ZLoc5` is a unit in `ZLoc5` iff `5` does not divide its numerator `q.1.num`. -/
theorem isUnit_zLoc5_iff (q : ZLoc5) : IsUnit q ↔ ¬ (5 : ℤ) ∣ q.1.num := by
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨fun hu hdvd ↦ ?_, fun hndvd ↦ ?_⟩
  · have h0 : zLoc5ToZMod5 q = 0 := by
      rw [zLoc5ToZMod5_apply, (ZMod.intCast_zmod_eq_zero_iff_dvd q.1.num 5).mpr hdvd, zero_mul]
    exact not_isUnit_zero (h0 ▸ hu.map zLoc5ToZMod5)
  · have hq0 : q.1 ≠ 0 := fun h0 ↦ hndvd (by rw [h0, Rat.num_zero]; exact dvd_zero 5)
    exact IsUnit.of_mul_eq_one ⟨q.1⁻¹, by
      rwa [mem_zLoc5_iff, Rat.den_inv_of_ne_zero hq0, ← Int.ofNat_dvd_left]⟩
      (Subtype.ext (mul_inv_cancel₀ hq0))

/-- The local residue map `zLoc5ToZMod5 : ZLoc5 →+* ZMod 5` both preserves and reflects units. -/
theorem isUnit_zLoc5ToZMod5_iff (q : ZLoc5) : IsUnit (zLoc5ToZMod5 q) ↔ IsUnit q := by
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rw [isUnit_iff_ne_zero, zLoc5ToZMod5_apply, mul_ne_zero_iff,
    and_iff_left (inv_ne_zero (zLoc5_den_cast_ne_zero q)), Ne,
    ZMod.intCast_zmod_eq_zero_iff_dvd, isUnit_zLoc5_iff]; rfl

/-- Directed lattice of rings over `Diamond5` with `ℤ` at `.top`, `ZLoc5` (`ℤ_{(5)}`) at `.mid`,
`ZMod 5` at `.left` and `.right`, and `ULift PUnit` at `.bot`. -/
noncomputable def zLoc5CounterexampleSystem : DirectedRingLattice Diamond5 :=
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  Diamond5.directedRingLattice (Int.castRingHom ZLoc5) zLoc5ToZMod5 zLoc5ToZMod5

/-- `zLoc5CounterexampleSystem.Meadow` is a common meadow because `zLoc5ToZMod5` reflects units. -/
theorem isCommonMeadow_zLoc5CounterexampleSystem :
    PreMeadowWithA.IsCommonMeadow zLoc5CounterexampleSystem.Meadow :=
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  (Diamond5.isCommonMeadow_directedRingLattice_iff _ _ _).mpr fun y hy _ ↦
    (isUnit_zLoc5ToZMod5_iff y).mp hy

/-- Canonical `CommonMeadow` instance on `zLoc5CounterexampleSystem.Meadow`. -/
noncomputable instance instCommonMeadowZLoc5CounterexampleSystem :
    CommonMeadow zLoc5CounterexampleSystem.Meadow :=
  PreMeadowWithA.IsCommonMeadow.toCommonMeadow isCommonMeadow_zLoc5CounterexampleSystem

/-- `flasqueCore zLoc5CounterexampleSystem.Meadow` is not a common meadow: for `2 ∈ ℤ` at `.top`,
`.left` and `.right` belong to its unit locus in `flasqueCore`, whereas `.mid = .left ⊔ .right`
does not because `2` has no inverse in the image subring `ℤ ⊆ ℤ_{(5)}`. -/
theorem not_isCommonMeadow_flasqueCore_zLoc5CounterexampleSystem :
    ¬ PreMeadowWithA.IsCommonMeadow (flasqueCore zLoc5CounterexampleSystem.Meadow) := by
  intro hCM
  rw [PreMeadowWithA.isCommonMeadow_iff_forall_exists_isGreatest_unitZeros] at hCM
  have h20 := DirectedRingLattice.Meadow.zero_mul_mk (Γ := zLoc5CounterexampleSystem) .top (2 : ℤ)
  have h30M := DirectedRingLattice.Meadow.zero_mul_mk (Γ := zLoc5CounterexampleSystem) .top (3 : ℤ)
  let two : flasqueCore zLoc5CounterexampleSystem.Meadow :=
    ⟨⟨.top, (2 : ℤ)⟩, mem_flasqueCore_of_zero_mul_eq_zero h20⟩
  let three : flasqueCore zLoc5CounterexampleSystem.Meadow :=
    ⟨⟨.top, (3 : ℤ)⟩, mem_flasqueCore_of_zero_mul_eq_zero h30M⟩
  let φ := (flasqueCoreZeroMulOrderIso zLoc5CounterexampleSystem.Meadow).trans
    zLoc5CounterexampleSystem.zeroMulOrderIso
  have htwo_top : zeroMulOf two = ⊤ := ZeroMul.ext (Subtype.ext h20)
  have h30 : (0 : flasqueCore zLoc5CounterexampleSystem.Meadow) * three = 0 := Subtype.ext h30M
  have h23 : (zLoc5ToZMod5 (2 : ZLoc5) + 0) * (zLoc5ToZMod5 (3 : ZLoc5) + 0) =
      zLoc5ToZMod5 (1 : ZLoc5) + 0 := by
    rw [map_ofNat zLoc5ToZMod5 2, map_ofNat zLoc5ToZMod5 3, map_one]; decide
  have hleft_mem : φ.symm .left ∈ unitZeros two := mem_unitZeros_iff_exists_mul_eq.mpr
    ⟨htwo_top ▸ le_top, ⟨three + (φ.symm .left).val, by
      rw [zero_mul_add, ← zero_mul_add_zero_mul, (φ.symm .left).zero_mul_val, h30, zero_add]⟩,
      Subtype.ext (DirectedRingLattice.Meadow.ext_hom rfl h23)⟩
  have hright_mem : φ.symm .right ∈ unitZeros two := mem_unitZeros_iff_exists_mul_eq.mpr
    ⟨htwo_top ▸ le_top, ⟨three + (φ.symm .right).val, by
      rw [zero_mul_add, ← zero_mul_add_zero_mul, (φ.symm .right).zero_mul_val, h30, zero_add]⟩,
      Subtype.ext (DirectedRingLattice.Meadow.ext_hom rfl h23)⟩
  obtain ⟨m₀, hm₀⟩ := hCM two
  have hmid_le : φ.symm .mid ≤ m₀ := by
    rw [← φ.map_rel_iff, OrderIso.apply_symm_apply, ← Diamond5.left_sup_right]
    exact sup_le
      ((φ.map_rel_iff.mpr (hm₀.2 hleft_mem)).trans' (by rw [OrderIso.apply_symm_apply]))
      ((φ.map_rel_iff.mpr (hm₀.2 hright_mem)).trans' (by rw [OrderIso.apply_symm_apply]))
  obtain ⟨_, u, hu⟩ := mem_unitZeros_iff_exists_mul_eq.mp (mem_unitZeros_of_le hmid_le hm₀.1)
  obtain ⟨y, hy0, huy⟩ := u.val.2
  have hy_idx : y.idx = .top := by
    have h := congrArg DirectedRingLattice.Meadow.idx hy0
    rwa [DirectedRingLattice.Meadow.zero_mul_eq] at h
  let k : ℤ := zLoc5CounterexampleSystem.hom hy_idx.ge y.elem
  have hu_eq : u.val.val = ⟨.mid, (k : ZLoc5)⟩ := by
    have hy_eq : y = ⟨.top, (k : zLoc5CounterexampleSystem.ring .top)⟩ :=
      DirectedRingLattice.Meadow.ext_hom hy_idx
        (by rw [zLoc5CounterexampleSystem.hom_comp, zLoc5CounterexampleSystem.hom_self])
    have hu_zm : (0 : zLoc5CounterexampleSystem.Meadow) * u.val.val = ⟨.mid, 0⟩ :=
      congrArg Subtype.val u.zero_mul_val
    rw [huy, hy_eq, hu_zm]
    exact DirectedRingLattice.Meadow.ext_hom rfl (by change (k : ZLoc5) + 0 = (k : ZLoc5); simp)
  have hmul_M :
      (⟨.top, (2 : ℤ)⟩ + (⟨.mid, 0⟩ : zLoc5CounterexampleSystem.Meadow)) * ⟨.mid, (k : ZLoc5)⟩ =
        ⟨.top, (1 : ℤ)⟩ + ⟨.mid, 0⟩ := by
    have hv := congrArg Subtype.val hu
    rwa [SubPreMeadow.coe_mul, SubPreMeadow.coe_add, SubPreMeadow.coe_add, SubPreMeadow.coe_one,
      hu_eq] at hv
  have hmid_eq :
      (⟨.mid, ((2 : ZLoc5) + (0 : ZLoc5)) * (k : ZLoc5)⟩ : zLoc5CounterexampleSystem.Meadow) =
        ⟨.mid, (1 : ZLoc5) + (0 : ZLoc5)⟩ := hmul_M
  injection hmid_eq with _ helem
  have h2k1 : ((2 * k : ℤ) : ZLoc5) = ((1 : ℤ) : ZLoc5) := by
    simpa only [add_zero, Int.cast_mul, Int.cast_ofNat, Int.cast_one] using helem
  have hint : 2 * k = 1 := Int.cast_injective (α := ℚ)
    (by simpa only [Subring.coe_intCast] using congrArg Subtype.val h2k1)
  omega

/-- Counterexample witness: there exists a common meadow `P` whose largest flasque submeadow
`flasqueCore P` is not a common meadow. -/
theorem exists_commonMeadow_not_isCommonMeadow_flasqueCore :
    ∃ (P : Type) (_ : CommonMeadow P), ¬ PreMeadowWithA.IsCommonMeadow (flasqueCore P) :=
  ⟨zLoc5CounterexampleSystem.Meadow, inferInstance,
    not_isCommonMeadow_flasqueCore_zLoc5CounterexampleSystem⟩

/-! ### Three sharp repaired criteria for `flasqueCore P` being a common meadow -/

/-- **Repair 1 (Exact top-fiber criterion)**: for any pre-meadow `P` with `abf`, `flasqueCore P`
is a common meadow if and only if every `y : Fiber (flasqueCore P) ⊤` has a greatest unit-zero
locus `unitZeros y.val` inside `ZeroMul (flasqueCore P)`. -/
theorem isCommonMeadow_flasqueCore_iff (P : Type u) [PreMeadowWithA P] :
    PreMeadowWithA.IsCommonMeadow (flasqueCore P) ↔
      ∀ y : Fiber (flasqueCore P) ⊤,
        ∃ m : ZeroMul (flasqueCore P), IsGreatest (unitZeros y.val) m :=
  (isFlasque_flasqueCore P).isCommonMeadow_iff_forall_fiberTop_unitZeros_greatest

section InverseClosureRepair
variable {P : Type u} [CommonMeadow P]

/-- **Repair 2a (Top-fiber reduction of inverse closure)**: in any common meadow `P`,
`flasqueCore P` is closed under `(·)⁻¹` iff `y⁻¹ ∈ flasqueCore P` whenever `0 * y = 0`. -/
theorem forall_inv_mem_flasqueCore_iff :
    (∀ x ∈ flasqueCore P, x⁻¹ ∈ flasqueCore P) ↔ ∀ y : P, 0 * y = 0 → y⁻¹ ∈ flasqueCore P := by
  refine ⟨fun h y hy ↦ h y (mem_flasqueCore_of_zero_mul_eq_zero hy), fun h x ⟨y, hy0, hxy⟩ ↦ ?_⟩
  have hmul : y * (1 + 0 * x) = x := by
    rw [mul_one_add_zero_mul_of_eq (zero_mul_zero_mul x)
      (by rw [hy0, mul_comm, zero_mul_zero_mul]), ← hxy]
  rw [← hmul, CommonMeadow.mul_inv, CommonMeadow.inv_one_add_zero_mul]
  exact (flasqueCore P).mul_mem (h y hy0)
    ((flasqueCore P).add_mem (flasqueCore P).one_mem (zero_mul_mem_flasqueCore x))

/-- For any `x : flasqueCore P`, `flasqueCoreZeroMulOrderIso P '' unitZeros x ⊆ unitZeros x.1`. -/
theorem image_flasqueCoreZeroMulOrderIso_unitZeros_subset (x : flasqueCore P) :
    flasqueCoreZeroMulOrderIso P '' unitZeros x ⊆ unitZeros x.1 := by
  rintro _ ⟨d, ⟨hle, hu⟩, rfl⟩
  let f := Fiber.map (flasqueCore P).subtypeHom d
  have htr : f (transitionMap hle (fiberOf x)) =
      transitionMap (ZeroMul.monotone_map (flasqueCore P).subtypeHom hle) (fiberOf x.1) :=
    Fiber.ext rfl
  exact ⟨ZeroMul.monotone_map (flasqueCore P).subtypeHom hle, htr ▸ hu.map f⟩

/-- **Repair 2b (Equivalence of inverse closure and top-fiber unit-locus preservation)**:
`flasqueCore P` is closed under `(·)⁻¹` iff for every `y : P` with `0 * y = 0`, the unit locus of
`⟨y, _⟩` in `flasqueCore P` maps onto the ambient `unitZeros y` in `P`. -/
theorem forall_inv_mem_flasqueCore_iff_image_unitZeros_eq :
    (∀ x ∈ flasqueCore P, x⁻¹ ∈ flasqueCore P) ↔
      ∀ (y : P) (hy : 0 * y = 0),
        flasqueCoreZeroMulOrderIso P ''
          unitZeros (⟨y, mem_flasqueCore_of_zero_mul_eq_zero hy⟩ : flasqueCore P) =
          unitZeros y := by
  rw [forall_inv_mem_flasqueCore_iff]; let ord := flasqueCoreZeroMulOrderIso P
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · let y_core : flasqueCore P := ⟨y, mem_flasqueCore_of_zero_mul_eq_zero hy⟩
    refine Set.Subset.antisymm (image_flasqueCoreZeroMulOrderIso_unitZeros_subset y_core)
      fun e he ↦ ?_
    have hd_inv : ord.symm (zeroMulOf y⁻¹) ∈ unitZeros y_core :=
      mem_unitZeros_iff_exists_mul_eq.mpr ⟨(ZeroMul.ext (Subtype.ext hy) : zeroMulOf y_core = ⊤) ▸
        le_top, ⟨⟨y⁻¹, h y hy⟩, Subtype.ext rfl⟩, Subtype.ext (by
          change (y + 0 * y⁻¹) * y⁻¹ = 1 + 0 * y⁻¹
          rw [right_distrib, CommonMeadow.mul_inv_eq, zero_mul_mul_self, add_assoc,
            zero_mul_idem_add])⟩
    exact ⟨ord.symm e, mem_unitZeros_of_le
      (ord.symm.monotone ((isGreatest_unitZeros_zeroMulOf_inv y).2 he)) hd_inv,
      ord.apply_symm_apply e⟩
  · obtain ⟨d, hd, hde⟩ : zeroMulOf y⁻¹ ∈
        ord '' unitZeros (⟨y, mem_flasqueCore_of_zero_mul_eq_zero hy⟩ : flasqueCore P) :=
      h y hy ▸ (isGreatest_unitZeros_zeroMulOf_inv y).1
    obtain ⟨_, u, hu⟩ := mem_unitZeros_iff_exists_mul_eq.mp hd
    have hd_val : d.val.val = 0 * y⁻¹ := congrArg ZeroMul.val hde
    let a := transitionMap (CommonMeadow.zero_mul_inv_le_zero_mul y) (fiberOf y)
    let z₂ : Fiber P (zeroMulOf y⁻¹) :=
      ⟨u.val.val, (congrArg Subtype.val u.zero_mul_val).trans hd_val⟩
    have hz₁ : fiberOf y⁻¹ * a = 1 := by
      rw [mul_comm]; exact CommonMeadow.transitionMap_fiberOf_mul_fiberOf_inv y
    have hz₂ : a * z₂ = 1 := Fiber.ext (by
      change (y + 0 * y⁻¹) * u.val.val = 1 + 0 * y⁻¹
      simpa only [SubPreMeadow.coe_mul, SubPreMeadow.coe_add, SubPreMeadow.coe_one, hd_val]
        using congrArg Subtype.val hu)
    have heq : y⁻¹ = u.val.val := congrArg Fiber.val (left_inv_eq_right_inv hz₁ hz₂)
    exact heq ▸ u.val.2

/-- **Repair 2c (Restricted `CommonMeadow` structure)**: when `y⁻¹ ∈ flasqueCore P` for all `y : P`
with `0 * y = 0`, `flasqueCore P` inherits a `CommonMeadow` structure via `(·)⁻¹`. -/
@[instance_reducible]
def commonMeadowFlasqueCoreOfInvMem (h : ∀ y : P, 0 * y = 0 → y⁻¹ ∈ flasqueCore P) :
    CommonMeadow (flasqueCore P) where
  inv x := ⟨x.1⁻¹, forall_inv_mem_flasqueCore_iff.mpr h x.1 x.2⟩
  mul_inv_eq x := Subtype.ext (CommonMeadow.mul_inv_eq x.1)
  mul_inv x y := Subtype.ext (CommonMeadow.mul_inv x.1 y.1)
  inv_one_add_zero_mul x := Subtype.ext (CommonMeadow.inv_one_add_zero_mul x.1)
  inv_zero_eq_abf := Subtype.ext CommonMeadow.inv_zero_eq_abf

/-- Predicate form of `commonMeadowFlasqueCoreOfInvMem`. -/
theorem isCommonMeadow_flasqueCore_of_inv_mem (h : ∀ y : P, 0 * y = 0 → y⁻¹ ∈ flasqueCore P) :
    PreMeadowWithA.IsCommonMeadow (flasqueCore P) := by
  let _ : CommonMeadow (flasqueCore P) := commonMeadowFlasqueCoreOfInvMem h
  exact CommonMeadow.isCommonMeadow

end InverseClosureRepair

/-! ### Unconditional Artinian top-fiber theorem -/

/-- **Repair 3a (Artinian unit reflection)**: any injective ring homomorphism out of a commutative
Artinian ring reflects units. -/
theorem isUnit_of_map_isUnit_of_isArtinianRing {A : Type u} {B : Type v} [CommRing A]
    [IsArtinianRing A] [CommRing B] (f : A →+* B) (hf : Function.Injective f) {a : A}
    (ha : IsUnit (f a)) : IsUnit a := by
  rw [IsArtinianRing.isUnit_iff_isRightRegular]
  intro x y hxy; dsimp only at hxy
  exact hf (ha.isRegular.2 (by dsimp only; rw [← map_mul, ← map_mul, hxy]))

/-- Subring specialization of `isUnit_of_map_isUnit_of_isArtinianRing`. -/
@[simp] theorem isUnit_subring_iff_of_isArtinianRing {B : Type u} [CommRing B] (S : Subring B)
    [IsArtinianRing S] (a : S) : IsUnit (a : B) ↔ IsUnit a :=
  ⟨isUnit_of_map_isUnit_of_isArtinianRing S.subtype Subtype.val_injective,
    fun ha ↦ ha.map S.subtype⟩

section ArtinianTopFiber
variable {P : Type u} [CommonMeadow P] [IsArtinianRing (Fiber P ⊤)]

/-- **Repair 3b**: in any common meadow `P` whose top fiber `Fiber P ⊤` (`P_0`) is Artinian,
every `y : P` with `0 * y = 0` satisfies `y⁻¹ ∈ flasqueCore P`. -/
theorem inv_mem_flasqueCore_of_isArtinianRing_fiberTop {y : P} (hy : 0 * y = 0) :
    y⁻¹ ∈ flasqueCore P := by
  let d := (flasqueCoreZeroMulOrderIso P).symm (zeroMulOf y⁻¹)
  let ψ : Fiber P ⊤ →+* Fiber (flasqueCore P) d :=
    (transitionMap (le_top : d ≤ ⊤)).comp (flasqueCoreFiberTopRingEquiv P).symm.toRingHom
  have hψ_surj : Function.Surjective ψ :=
    ((isFlasque_flasqueCore P).transitionMap_surjective (le_top : d ≤ ⊤)).comp
      (flasqueCoreFiberTopRingEquiv P).symm.surjective
  have _ : IsArtinianRing (Fiber (flasqueCore P) d) := hψ_surj.isArtinianRing
  let b := ψ ⟨y, by rw [hy, ZeroMul.val_top]⟩
  let ι := flasqueCoreFiberToFiberHom P (zeroMulOf y⁻¹)
  have hιb : ι b = transitionMap (CommonMeadow.zero_mul_inv_le_zero_mul y) (fiberOf y) :=
    Fiber.ext rfl
  obtain ⟨u, hbu⟩ := (isUnit_of_map_isUnit_of_isArtinianRing ι
    (flasqueCoreFiberToFiberHom_injective (zeroMulOf y⁻¹))
    (hιb.symm ▸ CommonMeadow.isUnit_transitionMap_fiberOf_inv y)).exists_right_inv
  have h_inv_u : fiberOf y⁻¹ * ι b = 1 := by
    rw [mul_comm, hιb]; exact CommonMeadow.transitionMap_fiberOf_mul_fiberOf_inv y
  have h_u_eq : fiberOf y⁻¹ = ι u :=
    left_inv_eq_right_inv h_inv_u (by rw [← map_mul, hbu, map_one])
  have hval : y⁻¹ = u.val.val := congrArg Fiber.val h_u_eq
  exact hval ▸ u.val.2

/-- When `Fiber P ⊤` is Artinian, `flasqueCore P` is closed under `(·)⁻¹`. -/
theorem inv_mem_flasqueCore_of_mem_of_isArtinianRing_fiberTop {x : P} (hx : x ∈ flasqueCore P) :
    x⁻¹ ∈ flasqueCore P :=
  (forall_inv_mem_flasqueCore_iff.mpr fun _ hy ↦
    inv_mem_flasqueCore_of_isArtinianRing_fiberTop hy) x hx

/-- When `Fiber P ⊤` is Artinian, `unitZeros x` in `flasqueCore P` maps onto `unitZeros x.1`. -/
theorem image_unitZeros_flasqueCore_eq_of_isArtinianRing_fiberTop (x : flasqueCore P) :
    flasqueCoreZeroMulOrderIso P '' unitZeros x = unitZeros x.1 := by
  obtain ⟨y, hy0, hxy⟩ := x.2
  let y_core : flasqueCore P := ⟨y, mem_flasqueCore_of_zero_mul_eq_zero hy0⟩
  have hx_core : x = y_core + 0 * x := Subtype.ext hxy
  have hy_core0 : (0 : flasqueCore P) * y_core = 0 := Subtype.ext hy0
  have himg_y := (forall_inv_mem_flasqueCore_iff_image_unitZeros_eq.mp
    fun _ hmem ↦ inv_mem_flasqueCore_of_mem_of_isArtinianRing_fiberTop hmem) y hy0
  have hzm : flasqueCoreZeroMulOrderIso P (zeroMulOf x) = zeroMulOf x.1 := rfl
  ext e; rw [unitZeros_eq_of_eq_add_zero_mul hy0 hxy, Set.mem_sep_iff, ← himg_y, Set.mem_image,
    Set.mem_image]
  refine ⟨fun ⟨d, hd, hde⟩ ↦ ?_, fun ⟨⟨d, hd, hde⟩, hle⟩ ↦ ⟨d, ?_, hde⟩⟩
  · rw [unitZeros_eq_of_eq_add_zero_mul hy_core0 hx_core] at hd
    exact ⟨⟨d, hd.1, hde⟩, hde ▸ hzm ▸ (flasqueCoreZeroMulOrderIso P).monotone hd.2⟩
  · rw [unitZeros_eq_of_eq_add_zero_mul hy_core0 hx_core]
    exact ⟨hd, (flasqueCoreZeroMulOrderIso P).map_rel_iff.mp (hde.symm ▸ hzm.symm ▸ hle)⟩

end ArtinianTopFiber

/-- **Repair 3c**: `CommonMeadow` structure on `flasqueCore P` when `Fiber P ⊤` is Artinian. -/
@[instance_reducible]
def commonMeadowFlasqueCoreOfIsArtinianRingFiberTop (P : Type u) [CommonMeadow P]
    [IsArtinianRing (Fiber P ⊤)] : CommonMeadow (flasqueCore P) :=
  commonMeadowFlasqueCoreOfInvMem fun _ hy ↦ inv_mem_flasqueCore_of_isArtinianRing_fiberTop hy

/-- **Repair 3d (Unconditional Artinian Common-Meadow Preservation Theorem)**: for every common
meadow `P` with Artinian `Fiber P ⊤`, `flasqueCore P` is unconditionally a common meadow. -/
theorem isCommonMeadow_flasqueCore_of_isArtinianRing_fiberTop (P : Type u) [CommonMeadow P]
    [IsArtinianRing (Fiber P ⊤)] : PreMeadowWithA.IsCommonMeadow (flasqueCore P) :=
  isCommonMeadow_flasqueCore_of_inv_mem fun _ hy ↦ inv_mem_flasqueCore_of_isArtinianRing_fiberTop hy

/-! ### Concluding 5-element diamond example (`ℤ, ℝ × ℝ, ℂ, ℝ, {abf}`) -/

/-- Directed lattice of rings over `Diamond5` with `ℤ` at `.top`, `ℝ × ℝ` at `.mid`, `ℂ` at
`.left`, `ℝ` at `.right`, and `ULift PUnit` at `.bot`, linked by `n ↦ (n, n)`, `ι ∘ π₁`, `π₂`. -/
@[expose] noncomputable def realComplexDiamondSystem : DirectedRingLattice Diamond5 :=
  Diamond5.directedRingLattice (Int.castRingHom (ℝ × ℝ))
    (Complex.ofRealHom.comp (RingHom.fst ℝ ℝ)) (RingHom.snd ℝ ℝ)

/-- `realComplexDiamondSystem.Meadow` is a common meadow. -/
theorem isCommonMeadow_realComplexDiamondSystem :
    PreMeadowWithA.IsCommonMeadow realComplexDiamondSystem.Meadow := by
  rw [realComplexDiamondSystem, Diamond5.isCommonMeadow_directedRingLattice_iff]
  rintro ⟨r, s⟩ hl hr
  have hr0 : r ≠ 0 := fun h0 ↦ not_isUnit_zero
    (by change IsUnit (Complex.ofRealHom r) at hl; rwa [h0, map_zero] at hl)
  exact Prod.isUnit_iff.mpr ⟨Ne.isUnit hr0, hr⟩

/-- Canonical `CommonMeadow` instance on `realComplexDiamondSystem.Meadow`. -/
noncomputable instance instCommonMeadowRealComplexDiamondSystem :
    CommonMeadow realComplexDiamondSystem.Meadow :=
  PreMeadowWithA.IsCommonMeadow.toCommonMeadow isCommonMeadow_realComplexDiamondSystem

/-- `realComplexDiamondSystem.Meadow` is not flasque because `n ↦ (n, n)` misses `(1, 0)`. -/
theorem not_isFlasque_realComplexDiamondSystem : ¬ IsFlasque realComplexDiamondSystem.Meadow := by
  rintro h; obtain ⟨n, hn⟩ := ((Diamond5.isFlasque_directedRingLattice_iff _ _ _).mp h).1 (1, 0)
  exact one_ne_zero ((congrArg Prod.fst hn).symm.trans (congrArg Prod.snd hn))

/-- Directed lattice of rings over `Diamond5` for the literally printed second diagram (`ℤ` at
`.top`, `ℤ × ℤ` at `.mid`, `ℤ` at `.left` and `.right`, `ULift PUnit` at `.bot`, `1 ↦ (1, 1)`). -/
def intPairPrintedDiamondSystem : DirectedRingLattice Diamond5 :=
  Diamond5.directedRingLattice (Int.castRingHom (ℤ × ℤ)) (RingHom.fst ℤ ℤ) (RingHom.snd ℤ ℤ)

/-- `intPairPrintedDiamondSystem.Meadow` is a common meadow. -/
theorem isCommonMeadow_intPairPrintedDiamondSystem :
    PreMeadowWithA.IsCommonMeadow intPairPrintedDiamondSystem.Meadow :=
  (Diamond5.isCommonMeadow_directedRingLattice_iff _ _ _).mpr fun _ hl hr ↦
    Prod.isUnit_iff.mpr ⟨hl, hr⟩

/-- Canonical `CommonMeadow` instance on `intPairPrintedDiamondSystem.Meadow`. -/
noncomputable instance instCommonMeadowIntPairPrintedDiamondSystem :
    CommonMeadow intPairPrintedDiamondSystem.Meadow :=
  PreMeadowWithA.IsCommonMeadow.toCommonMeadow isCommonMeadow_intPairPrintedDiamondSystem

/-- Formalization note witness: `intPairPrintedDiamondSystem.Meadow` is not flasque, since `(1, 0)`
is outside the diagonal image of `Int.castRingHom (ℤ × ℤ)`. -/
theorem not_isFlasque_intPairPrintedDiamondSystem :
    ¬ IsFlasque intPairPrintedDiamondSystem.Meadow := by
  rintro h; obtain ⟨n, hn⟩ := ((Diamond5.isFlasque_directedRingLattice_iff _ _ _).mp h).1 (1, 0)
  have h1 : n = 1 := congrArg Prod.fst hn; have h0 : n = 0 := congrArg Prod.snd hn; omega

/-- Constant `ℤ` directed lattice over `Diamond5`, representing the transition-map image fibers of
`realComplexDiamondSystem` (`{(n, n) | n ∈ ℤ} ⊆ ℝ × ℝ` at `.mid`). -/
@[expose] def intConstantDiamondSystem : DirectedRingLattice Diamond5 :=
  Diamond5.directedRingLattice (RingHom.id ℤ) (RingHom.id ℤ) (RingHom.id ℤ)

/-- `intConstantDiamondSystem.Meadow` is flasque. -/
theorem isFlasque_intConstantDiamondSystem : IsFlasque intConstantDiamondSystem.Meadow :=
  (Diamond5.isFlasque_directedRingLattice_iff _ _ _).mpr
    ⟨Function.surjective_id, Function.surjective_id, Function.surjective_id⟩

/-- `intConstantDiamondSystem.Meadow` is a common meadow. -/
theorem isCommonMeadow_intConstantDiamondSystem :
    PreMeadowWithA.IsCommonMeadow intConstantDiamondSystem.Meadow :=
  (Diamond5.isCommonMeadow_directedRingLattice_iff _ _ _).mpr fun _ hl _ ↦ hl

/-- Canonical `CommonMeadow` instance on `intConstantDiamondSystem.Meadow`. -/
noncomputable instance instCommonMeadowIntConstantDiamondSystem :
    CommonMeadow intConstantDiamondSystem.Meadow :=
  PreMeadowWithA.IsCommonMeadow.toCommonMeadow isCommonMeadow_intConstantDiamondSystem

/-- Extracts the integer coordinate from non-bottom elements of
`intConstantDiamondSystem.Meadow`. -/
@[expose] def intConstantExtractInt : intConstantDiamondSystem.Meadow → ℤ
  | ⟨.bot, _⟩ => 0
  | ⟨.top, n⟩ | ⟨.mid, n⟩ | ⟨.left, n⟩ | ⟨.right, n⟩ => n

private theorem intConstantExtractInt_add_eq {m₁ m₂ : intConstantDiamondSystem.Meadow}
    (h : m₁.idx ⊓ m₂.idx ≠ .bot) :
    intConstantExtractInt (m₁ + m₂) = intConstantExtractInt m₁ + intConstantExtractInt m₂ := by
  rcases m₁ with ⟨i, _⟩; rcases m₂ with ⟨j, _⟩
  cases i <;> cases j <;> first | exact False.elim (h rfl) | rfl

private theorem intConstantExtractInt_mul_eq {m₁ m₂ : intConstantDiamondSystem.Meadow}
    (h : m₁.idx ⊓ m₂.idx ≠ .bot) :
    intConstantExtractInt (m₁ * m₂) = intConstantExtractInt m₁ * intConstantExtractInt m₂ := by
  rcases m₁ with ⟨i, _⟩; rcases m₂ with ⟨j, _⟩
  cases i <;> cases j <;> first | exact False.elim (h rfl) | rfl

/-- Embeds `n : ℤ` into the top fiber `Fiber realComplexDiamondSystem.Meadow ⊤`. -/
@[expose] def realComplexTopFiberOfInt (n : ℤ) : Fiber realComplexDiamondSystem.Meadow ⊤ :=
  ⟨⟨.top, n⟩, DirectedRingLattice.Meadow.zero_mul_mk (Γ := realComplexDiamondSystem) .top n⟩

private theorem intConstantToFlasqueCore_bot_eq {m : intConstantDiamondSystem.Meadow}
    (hm : m.idx = .bot) {x : realComplexDiamondSystem.Meadow} (hx : x.idx = ⊥) :
    ((topZeroToFlasqueCoreHom realComplexDiamondSystem.Meadow
      (realComplexTopFiberOfInt (intConstantExtractInt m),
        realComplexDiamondSystem.zeroMulOrderIso.symm m.idx) :
      flasqueCore realComplexDiamondSystem.Meadow) : realComplexDiamondSystem.Meadow) = x := by
  have habf : ∀ y : realComplexDiamondSystem.Meadow, y.idx = ⊥ → y = abf := by
    rintro ⟨i, _⟩ hy; dsimp only at hy; subst hy
    exact DirectedRingLattice.Meadow.ext_hom rfl (Subsingleton.elim _ _)
  exact (habf _ ((top_inf_eq _).trans hm)).trans (habf x hx).symm

/-- Canonical pre-meadow homomorphism from `intConstantDiamondSystem.Meadow` onto
`flasqueCore realComplexDiamondSystem.Meadow`, factoring through `topZeroToFlasqueCoreHom`. -/
noncomputable def intConstantDiamondToFlasqueCoreHom :
    PreMeadowHom intConstantDiamondSystem.Meadow (flasqueCore realComplexDiamondSystem.Meadow) where
  toFun m := topZeroToFlasqueCoreHom realComplexDiamondSystem.Meadow
    (realComplexTopFiberOfInt (intConstantExtractInt m),
      realComplexDiamondSystem.zeroMulOrderIso.symm m.idx)
  map_zero' := (topZeroToFlasqueCoreHom realComplexDiamondSystem.Meadow).map_zero
  map_one' := (topZeroToFlasqueCoreHom realComplexDiamondSystem.Meadow).map_one
  map_add' m₁ m₂ := by
    by_cases hbot : m₁.idx ⊓ m₂.idx = .bot
    · refine Subtype.ext (intConstantToFlasqueCore_bot_eq hbot ?_)
      change (Diamond5.top ⊓ m₁.idx) ⊓ (Diamond5.top ⊓ m₂.idx) = .bot
      rwa [Diamond5.top_inf, Diamond5.top_inf]
    · exact (congrArg (topZeroToFlasqueCoreHom _)
        (Prod.ext (Fiber.ext ((intConstantExtractInt_add_eq hbot) ▸
          (DirectedRingLattice.Meadow.add_mk_same (Γ := realComplexDiamondSystem) .top _ _).symm))
          (realComplexDiamondSystem.zeroMulOrderIso.symm.map_inf m₁.idx m₂.idx))).trans
        ((topZeroToFlasqueCoreHom _).map_add _ _)
  map_mul' m₁ m₂ := by
    by_cases hbot : m₁.idx ⊓ m₂.idx = .bot
    · refine Subtype.ext (intConstantToFlasqueCore_bot_eq hbot ?_)
      change (Diamond5.top ⊓ m₁.idx) ⊓ (Diamond5.top ⊓ m₂.idx) = .bot
      rwa [Diamond5.top_inf, Diamond5.top_inf]
    · exact (congrArg (topZeroToFlasqueCoreHom _)
        (Prod.ext (Fiber.ext ((intConstantExtractInt_mul_eq hbot) ▸
          (DirectedRingLattice.Meadow.mul_mk_same (Γ := realComplexDiamondSystem) .top _ _).symm))
          (realComplexDiamondSystem.zeroMulOrderIso.symm.map_inf m₁.idx m₂.idx))).trans
        ((topZeroToFlasqueCoreHom _).map_mul _ _)

private theorem intConstantDiamondHom_eq_of_sum_eq (i : Diamond5) (hi : i ≠ .bot) {a b : ℤ}
    (hv : (⟨.top, a⟩ : realComplexDiamondSystem.Meadow) + ⟨i, 0⟩ = ⟨.top, b⟩ + ⟨i, 0⟩) :
    a = b := by
  have hmk : ∀ c : ℤ, (⟨.top, c⟩ : realComplexDiamondSystem.Meadow) + ⟨i, 0⟩ =
      ⟨i, realComplexDiamondSystem.hom (Diamond5.le_top_elem i) c⟩ := fun c ↦
    (DirectedRingLattice.Meadow.ext_hom (Diamond5.top_inf i)
      (by simp only [DirectedRingLattice.Meadow.add_elem, map_zero, add_zero];
          exact (realComplexDiamondSystem.hom_comp _ _ _).symm)).symm
  have hv' := (hmk a).symm.trans (hv.trans (hmk b))
  injection hv' with _ helem
  cases i with
  | bot => exact False.elim (hi rfl)
  | top => exact helem
  | mid => exact Int.cast_injective (congrArg Prod.fst helem : (a : ℝ) = (b : ℝ))
  | left =>
    have hc : Complex.ofRealHom (a : ℝ) = Complex.ofRealHom (b : ℝ) := helem
    exact Int.cast_injective (α := ℂ)
      (by simpa only [Complex.ofRealHom_eq_coe, Complex.ofReal_intCast] using hc)
  | right => exact Int.cast_injective (α := ℝ) (helem : (a : ℝ) = (b : ℝ))

/-- `intConstantDiamondToFlasqueCoreHom` is bijective. -/
theorem intConstantDiamondToFlasqueCoreHom_bijective :
    Function.Bijective intConstantDiamondToFlasqueCoreHom := by
  refine ⟨fun m₁ m₂ h ↦ ?_, fun z ↦ ?_⟩
  · have hv : (⟨.top, intConstantExtractInt m₁⟩ : realComplexDiamondSystem.Meadow) + ⟨m₁.idx, 0⟩ =
        ⟨.top, intConstantExtractInt m₂⟩ + ⟨m₂.idx, 0⟩ := congrArg Subtype.val h
    have hidx : m₁.idx = m₂.idx := by
      have hi := congrArg DirectedRingLattice.Meadow.idx hv
      rwa [DirectedRingLattice.Meadow.add_idx, DirectedRingLattice.Meadow.add_idx,
        Diamond5.top_inf, Diamond5.top_inf] at hi
    rcases m₁ with ⟨i, x₁⟩; rcases m₂ with ⟨j, x₂⟩; dsimp only at hidx; subst hidx
    cases i with
    | bot => cases x₁; cases x₂; rfl
    | top => exact congrArg _ (intConstantDiamondHom_eq_of_sum_eq .top nofun hv)
    | mid => exact congrArg _ (intConstantDiamondHom_eq_of_sum_eq .mid nofun hv)
    | left => exact congrArg _ (intConstantDiamondHom_eq_of_sum_eq .left nofun hv)
    | right => exact congrArg _ (intConstantDiamondHom_eq_of_sum_eq .right nofun hv)
  · obtain ⟨⟨y, e⟩, hp⟩ := topZeroToFlasqueCoreHom_surjective realComplexDiamondSystem.Meadow z
    have hy_idx : y.val.idx = .top := by
      have h := congrArg DirectedRingLattice.Meadow.idx y.zero_mul_val
      rwa [DirectedRingLattice.Meadow.zero_mul_eq] at h
    let n : ℤ := realComplexDiamondSystem.hom hy_idx.ge y.val.elem
    have hp1 : y = realComplexTopFiberOfInt n := Fiber.ext (DirectedRingLattice.Meadow.ext_hom
      hy_idx (by change y.val.elem = realComplexDiamondSystem.hom hy_idx.le n
                 rw [realComplexDiamondSystem.hom_comp, realComplexDiamondSystem.hom_self]))
    have hpre : ∀ (j : Diamond5) (hj : realComplexDiamondSystem.zeroMulOrderIso e = j),
        topZeroToFlasqueCoreHom realComplexDiamondSystem.Meadow
          (realComplexTopFiberOfInt n, realComplexDiamondSystem.zeroMulOrderIso.symm j) = z :=
      fun _ hj ↦ (congrArg (topZeroToFlasqueCoreHom _) (Prod.ext hp1.symm
        ((realComplexDiamondSystem.zeroMulOrderIso.symm_apply_eq).mpr hj.symm))).trans hp
    rcases hp2 : realComplexDiamondSystem.zeroMulOrderIso e with _ | _ | _ | _ | _
    · exact ⟨⟨.top, n⟩, hpre .top hp2⟩
    · exact ⟨⟨.mid, n⟩, hpre .mid hp2⟩
    · exact ⟨⟨.left, n⟩, hpre .left hp2⟩
    · exact ⟨⟨.right, n⟩, hpre .right hp2⟩
    · refine ⟨⟨.bot, ⟨PUnit.unit⟩⟩, Subtype.ext (intConstantToFlasqueCore_bot_eq rfl ?_)⟩
      have hv : z.1 = y.val + e.val := congrArg Subtype.val hp.symm
      rw [hv, hp1, ((realComplexDiamondSystem.zeroMulOrderIso.symm_apply_eq).mpr hp2.symm).symm]
      exact Diamond5.top_inf .bot

/-- Canonical pre-meadow isomorphism identifying `intConstantDiamondSystem.Meadow` with
`flasqueCore realComplexDiamondSystem.Meadow`. -/
noncomputable def intConstantDiamondToFlasqueCoreEquiv :
    PreMeadowEquiv intConstantDiamondSystem.Meadow (flasqueCore realComplexDiamondSystem.Meadow) :=
  PreMeadowEquiv.ofBijective intConstantDiamondToFlasqueCoreHom
    intConstantDiamondToFlasqueCoreHom_bijective

/-- `flasqueCore realComplexDiamondSystem.Meadow` is both flasque and a common meadow. -/
theorem isCommonMeadow_flasqueCore_realComplexDiamondSystem :
    PreMeadowWithA.IsCommonMeadow (flasqueCore realComplexDiamondSystem.Meadow) := by
  let e := intConstantDiamondToFlasqueCoreEquiv
  rw [PreMeadowWithA.isCommonMeadow_iff]
  refine ⟨fun y ↦ e (e.symm y)⁻¹, fun y ↦ ?_, fun x y ↦ ?_, fun y ↦ ?_, ?_⟩
  · calc y * e (e.symm y)⁻¹ = e (e.symm y) * e (e.symm y)⁻¹ := by rw [e.apply_symm_apply]
      _ = e (e.symm y * (e.symm y)⁻¹) := (e.map_mul _ _).symm
      _ = 1 + 0 * e (e.symm y)⁻¹ := by rw [CommonMeadow.mul_inv_eq, e.map_add, e.map_one,
          e.map_zero_mul]
  · change e (e.symm (x * y))⁻¹ = e (e.symm x)⁻¹ * e (e.symm y)⁻¹
    rw [e.symm.map_mul, CommonMeadow.mul_inv, e.map_mul]
  · change e (e.symm (1 + 0 * y))⁻¹ = 1 + 0 * y
    rw [e.symm.map_add, e.symm.map_one, e.symm.map_zero_mul, CommonMeadow.inv_one_add_zero_mul,
      e.map_add, e.map_one, e.map_zero_mul, e.apply_symm_apply]
  · change e (e.symm 0)⁻¹ = abf; rw [e.symm.map_zero, CommonMeadow.inv_zero_eq_abf, e.map_abf]

/-- Canonical `CommonMeadow` instance on `flasqueCore realComplexDiamondSystem.Meadow`. -/
noncomputable instance instCommonMeadowFlasqueCoreRealComplexDiamondSystem :
    CommonMeadow (flasqueCore realComplexDiamondSystem.Meadow) :=
  PreMeadowWithA.IsCommonMeadow.toCommonMeadow isCommonMeadow_flasqueCore_realComplexDiamondSystem

end PreMeadow

end Papers.arxiv_2407_08375
