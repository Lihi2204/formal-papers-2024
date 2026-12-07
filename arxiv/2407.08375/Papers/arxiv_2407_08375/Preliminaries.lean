module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Dias, Bruno Dinis,
   "Flasque Meadows", arXiv:2407.08375 (v1), https://arxiv.org/abs/2407.08375.
   Dedicated to the public domain under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Meadow.Lattice
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.PNat.Prime
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import Mathlib.Algebra.CharP.Frobenius

/-!
# Preliminaries and Concrete Meadow Benchmarks

Concrete algebraic examples and directed-lattice models accompanying the preliminary theory of
pre-meadows, pre-meadows with absorbent element `abf`, and common meadows:

1. **Four-element pre-meadow without `abf`** (`PreMeadow.FourElemExample`): a 4-element
   commutative pre-meadow `{0, 1, x, abf}` in which both `x` and `abf` are distinct zero-multiples
   with singleton fibers `{y | 0 * y = x} = {x}` and `{y | 0 * y = abf} = {abf}`, refuting
   `PreMeadow.IsPreMeadowWithA`.
2. **Five-element common meadow** (`PreMeadow.FiveElemMeadow`): a 5-element common meadow
   `{0, 1, x, y, abf}` decomposing into fibers `{0, 1}`, `{x, y}`, and `{abf}`, with explicit
   total inversion `1⁻¹ = 1`, `y⁻¹ = y`, and `0⁻¹ = x⁻¹ = abf⁻¹ = abf`.
3. **Five-node directed lattice of rings `ℤ, ZMod 2, ℚ, ℝ, PUnit`** (`PreMeadow.FiveNodeLattice`,
   `PreMeadow.intModRatRealSystem`): a pentagon bounded lattice carrying `ℤ` at the top, `ZMod 2`
   on one branch, `ℚ → ℝ` on the other branch, and `PUnit` at the bottom, whose disjoint-union
   pre-meadow with `abf` fails to be a common meadow because the unit locus of `3 : ℤ` is
   `{v1, v2, v3, v4}` and lacks a greatest element.
4. **Infinite finite-field divisibility common meadow** (`PreMeadow.DivisibilityLattice`,
   `PreMeadow.finiteFieldSubfield`, `PreMeadow.finiteFieldSystem`): for any prime `p`, the coherent
   family of subfields `𝔽_{p^n} = {x ∈ AlgebraicClosure (ZMod p) | x ^ p ^ n = x}` (`n ∈ ℕ+`)
   indexed by the reverse-divisibility bounded lattice with bottom `⊥`, yielding an infinite
   common meadow by the field-fiber criterion.

## Main declarations
- `PreMeadow.FourElemExample`, `PreMeadow.FourElemExample.instPreMeadow`,
  `PreMeadow.FourElemExample.fiber_x`, `PreMeadow.FourElemExample.fiber_abf`,
  `PreMeadow.FourElemExample.not_isPreMeadowWithA`
- `PreMeadow.FiveElemMeadow`, `PreMeadow.FiveElemMeadow.instPreMeadowWithA`,
  `PreMeadow.FiveElemMeadow.instCommonMeadow`, `PreMeadow.FiveElemMeadow.fiber_zero`,
  `PreMeadow.FiveElemMeadow.fiber_x`, `PreMeadow.FiveElemMeadow.fiber_abf`
- `PreMeadow.FiveNodeLattice`, `PreMeadow.intModRatRealSystem`,
  `PreMeadow.intModRatRealSystem_hom_v3_v2_comp_v2_v0`,
  `PreMeadow.intModRatRealZeroMulOrderIso`,
  `PreMeadow.unitIndices_intModRatRealSystem_three`,
  `PreMeadow.not_isCommonMeadow_intModRatRealSystem`
- `PreMeadow.DivisibilityLattice`, `PreMeadow.finiteFieldSubfield`,
  `PreMeadow.coe_finiteFieldSubfield_eq_rootSet`, `PreMeadow.card_finiteFieldSubfield`,
  `PreMeadow.finiteFieldSubfield_mono`, `PreMeadow.finiteFieldSubfieldRingEquiv`,
  `PreMeadow.finiteFieldSystem`, `PreMeadow.instCommonMeadowFiniteFieldSystem`,
  `PreMeadow.isCommonMeadow_finiteFieldSystem`, `PreMeadow.card_fiber_finiteFieldSystem`,
  `PreMeadow.not_surjective_hom_finiteFieldSystem_one_two`

## Source correspondence
`main.tex` (`arXiv:2407.08375v1`, Section 2, lines 138–348):
- Finite total-order common meadow criterion noted in Section 1 (`line 134`): realized in general
  by `CommonMeadow.ofFiniteIsTotal` and `PreMeadowWithA.isCommonMeadow_of_finite_isTotal`.
- Definition 2.1 (`lines 141–168`, pre-meadows, pre-meadows with `abf`, and common meadows):
  realized by `PreMeadow`, `PreMeadow.IsPreMeadowWithA`, `PreMeadowWithA`,
  `PreMeadowWithA.IsCommonMeadow`, and `CommonMeadow`.
- Example 2.2(1) (`lines 172–197`, 4-element pre-meadow without `abf`):
  `PreMeadow.FourElemExample`, `PreMeadow.FourElemExample.instPreMeadow`,
  `PreMeadow.FourElemExample.fiber_x`, `PreMeadow.FourElemExample.fiber_abf`,
  `PreMeadow.FourElemExample.ncard_fiber_x`, `PreMeadow.FourElemExample.ncard_fiber_abf`,
  `PreMeadow.FourElemExample.not_isPreMeadowWithA`.
- Example 2.2(2) (`lines 200–227`, 5-element common meadow):
  `PreMeadow.FiveElemMeadow`, `PreMeadow.FiveElemMeadow.instPreMeadowWithA`,
  `PreMeadow.FiveElemMeadow.instCommonMeadow`, `PreMeadow.FiveElemMeadow.fiber_zero`,
  `PreMeadow.FiveElemMeadow.fiber_x`, `PreMeadow.FiveElemMeadow.fiber_abf`.
- Example 2.3 (`lines 237–259`, 5-node directed lattice of rings `ℤ, ℤ₂, ℚ, ℝ, {abf}`):
  `PreMeadow.FiveNodeLattice`, `PreMeadow.intModRatRealSystem`,
  `PreMeadow.intModRatRealSystem_hom_v3_v2_comp_v2_v0`,
  `PreMeadow.intModRatRealZeroMulOrderIso`,
  `PreMeadow.unitIndices_intModRatRealSystem_three`,
  `PreMeadow.not_isCommonMeadow_intModRatRealSystem`.
- Theorem 2.4 (`lines 267–277`): realized in general by
  `DirectedRingLattice.isCommonMeadow_iff`, `DirectedRingLattice.commonMeadowOfGreatest`, and
  `DirectedRingLattice.zeroMulOrderIso`.
- Corollary 2.5 (`lines 305–307`): realized in general by
  `CommonMeadow.ofIsFieldFiber`, `PreMeadowWithA.isCommonMeadow_of_isField_fiber`,
  `DirectedRingLattice.commonMeadowOfFields`, and `DirectedRingLattice.isCommonMeadow_of_isField`.
- Example 2.6 (`lines 309–347`, infinite finite-field divisibility common meadow indexed by
  positive integers with bottom `{abf}`): `PreMeadow.DivisibilityLattice`,
  `PreMeadow.finiteFieldSubfield`, `PreMeadow.card_finiteFieldSubfield`,
  `PreMeadow.finiteFieldSubfield_mono`, `PreMeadow.finiteFieldSystem`,
  `PreMeadow.instCommonMeadowFiniteFieldSystem`, `PreMeadow.isCommonMeadow_finiteFieldSystem`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2407_08375

open PreMeadow PreMeadowWithA CommonMeadow DirectedRingLattice RingIdealMeadow

namespace PreMeadow

/-! ### Four-element pre-meadow without `abf` -/

/-- Four-element carrier `{0, 1, x, abf}` forming a commutative pre-meadow with two distinct
singleton zero-multiple fibers `{x}` and `{abf}`, hence admitting no `PreMeadowWithA` structure. -/
inductive FourElemExample : Type
  /-- Additive neutral element `0`. -/
  | zero : FourElemExample
  /-- Multiplicative neutral element `1`. -/
  | one : FourElemExample
  /-- Intermediate idempotent zero-multiple `x` with singleton fiber `{x}`. -/
  | x : FourElemExample
  /-- Bottom absorbent element `abf` with singleton fiber `{abf}`. -/
  | abf : FourElemExample
  deriving DecidableEq

namespace FourElemExample

/-- Enumeration of all four elements of `FourElemExample`. -/
instance instFintype : Fintype FourElemExample where
  elems := {.zero, .one, .x, .abf}
  complete a := by cases a <;> decide

/-- Addition on `FourElemExample`, where `{zero, one}` adds like `𝔽₂`, `x` absorbs `{zero, one, x}`,
and `abf` absorbs all elements. -/
@[expose] def add : FourElemExample → FourElemExample → FourElemExample
  | .zero, .zero => .zero
  | .zero, .one => .one
  | .zero, .x => .x
  | .zero, .abf => .abf
  | .one, .zero => .one
  | .one, .one => .zero
  | .one, .x => .x
  | .one, .abf => .abf
  | .x, .zero => .x
  | .x, .one => .x
  | .x, .x => .x
  | .x, .abf => .abf
  | .abf, _ => .abf

/-- Multiplication on `FourElemExample`, where `{zero, one}` multiplies like `𝔽₂`, `x` absorbs
`{zero, one, x}`, and `abf` absorbs all elements. -/
@[expose] def mul : FourElemExample → FourElemExample → FourElemExample
  | .zero, .zero => .zero
  | .zero, .one => .zero
  | .zero, .x => .x
  | .zero, .abf => .abf
  | .one, .zero => .zero
  | .one, .one => .one
  | .one, .x => .x
  | .one, .abf => .abf
  | .x, .zero => .x
  | .x, .one => .x
  | .x, .x => .x
  | .x, .abf => .abf
  | .abf, _ => .abf

/-- Additive identity `0 = .zero` on `FourElemExample`. -/
instance instZero : Zero FourElemExample := ⟨.zero⟩

/-- Multiplicative identity `1 = .one` on `FourElemExample`. -/
instance instOne : One FourElemExample := ⟨.one⟩

/-- Addition instance on `FourElemExample`. -/
instance instAdd : Add FourElemExample := ⟨add⟩

/-- Involutive unary negation `-a = a` on `FourElemExample` (characteristic `2` on every fiber). -/
instance instNeg : Neg FourElemExample := ⟨id⟩

/-- Subtraction `a - b = a + -b` on `FourElemExample`. -/
instance instSub : Sub FourElemExample := ⟨fun a b ↦ add a b⟩

/-- Multiplication instance on `FourElemExample`. -/
instance instMul : Mul FourElemExample := ⟨mul⟩

/-- Definitional characterization of `0` in `FourElemExample`. -/
theorem zero_def : (0 : FourElemExample) = .zero := rfl

/-- Definitional characterization of `1` in `FourElemExample`. -/
theorem one_def : (1 : FourElemExample) = .one := rfl

/-- Definitional characterization of `+` in `FourElemExample`. -/
theorem add_def (a b : FourElemExample) : a + b = add a b := rfl

/-- Every element of `FourElemExample` is fixed by unary negation. -/
@[simp, grind =] theorem neg_eq_self (a : FourElemExample) : -a = a := rfl

/-- Definitional characterization of `*` in `FourElemExample`. -/
theorem mul_def (a b : FourElemExample) : a * b = mul a b := rfl

@[simp, grind =] theorem zero_mul_x : (0 : FourElemExample) * .x = .x := rfl
@[simp, grind =] theorem zero_mul_abf : (0 : FourElemExample) * .abf = .abf := rfl

/-- Cardinality of `FourElemExample` is `4`. -/
@[simp] theorem card : Fintype.card FourElemExample = 4 := rfl

/-- `FourElemExample` satisfies all pre-meadow axioms `(P₁)`–`(P₁₀)`. -/
instance instPreMeadow : PreMeadow FourElemExample where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul := nsmulRec
  add_comm a b := by cases a <;> cases b <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  npow := npowRec
  mul_comm a b := by cases a <;> cases b <;> rfl
  neg_neg a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  sub_eq_add_neg _ _ := rfl
  add_neg_eq_zero_mul a := by cases a <;> rfl
  zero_mul_add a b := by cases a <;> cases b <;> rfl

/-- The `0`-fiber of `FourElemExample` consists of `.zero` and `.one`. -/
theorem fiber_zero : {y : FourElemExample | 0 * y = 0} = {.zero, .one} := by
  ext y
  cases y <;> simp [zero_def, mul_def, mul]

/-- The `.x`-fiber `{y : FourElemExample | 0 * y = .x}` is the singleton `{.x}`. -/
theorem fiber_x : {y : FourElemExample | 0 * y = .x} = {.x} := by
  ext y
  cases y <;> simp [zero_def, mul_def, mul]

/-- The `.abf`-fiber `{y : FourElemExample | 0 * y = .abf}` is the singleton `{.abf}`. -/
theorem fiber_abf : {y : FourElemExample | 0 * y = .abf} = {.abf} := by
  ext y
  cases y <;> simp [zero_def, mul_def, mul]

/-- The `.x`-fiber in `FourElemExample` has `Set.ncard` equal to `1`. -/
@[simp] theorem ncard_fiber_x : ({y : FourElemExample | 0 * y = .x}).ncard = 1 := by
  rw [fiber_x, Set.ncard_singleton]

/-- The `.abf`-fiber in `FourElemExample` has `Set.ncard` equal to `1`. -/
@[simp] theorem ncard_fiber_abf : ({y : FourElemExample | 0 * y = .abf}).ncard = 1 := by
  rw [fiber_abf, Set.ncard_singleton]

/-- The two singleton-fiber zero-multiples `.x` and `.abf` in `FourElemExample` are distinct. -/
theorem x_ne_abf : (FourElemExample.x : FourElemExample) ≠ .abf := nofun

/-- `FourElemExample` is a pre-meadow that does not satisfy `PreMeadow.IsPreMeadowWithA`, because
both `.x` and `.abf` are distinct zero-multiples whose fibers are singletons. -/
theorem not_isPreMeadowWithA : ¬ PreMeadow.IsPreMeadowWithA FourElemExample := by
  intro h
  rw [PreMeadow.isPreMeadowWithA_def] at h
  obtain ⟨a, _, _, huniq, _⟩ := h
  have hx : FourElemExample.x = a :=
    huniq .x ⟨.x, rfl⟩ fun u v hu hv ↦ by cases u <;> cases v <;> cases hu <;> cases hv; rfl
  have habf : FourElemExample.abf = a :=
    huniq .abf ⟨.abf, rfl⟩ fun u v hu hv ↦ by cases u <;> cases v <;> cases hu <;> cases hv; rfl
  exact x_ne_abf (hx.trans habf.symm)

end FourElemExample

/-! ### Five-element common meadow -/

/-- Five-element carrier `{0, 1, x, y, abf}` forming a common meadow with two 2-element `𝔽₂` fibers
`{0, 1}` and `{x, y}` above the singleton absorbent fiber `{abf}`. -/
inductive FiveElemMeadow : Type
  /-- Additive neutral element `0`. -/
  | zero : FiveElemMeadow
  /-- Multiplicative neutral element `1`. -/
  | one : FiveElemMeadow
  /-- Zero element `x` of the intermediate 2-element fiber `{x, y}`. -/
  | x : FiveElemMeadow
  /-- Multiplicative unit `y = 1 + x` of the intermediate 2-element fiber `{x, y}`. -/
  | y : FiveElemMeadow
  /-- Unique singleton-fiber absorbent element `abf`. -/
  | abf : FiveElemMeadow
  deriving DecidableEq

namespace FiveElemMeadow

/-- Enumeration of all five elements of `FiveElemMeadow`. -/
instance instFintype : Fintype FiveElemMeadow where
  elems := {.zero, .one, .x, .y, .abf}
  complete a := by cases a <;> decide

/-- Addition Cayley table on `FiveElemMeadow`. -/
@[expose] def add : FiveElemMeadow → FiveElemMeadow → FiveElemMeadow
  | .zero, .zero => .zero
  | .zero, .one => .one
  | .zero, .x => .x
  | .zero, .y => .y
  | .zero, .abf => .abf
  | .one, .zero => .one
  | .one, .one => .zero
  | .one, .x => .y
  | .one, .y => .x
  | .one, .abf => .abf
  | .x, .zero => .x
  | .x, .one => .y
  | .x, .x => .x
  | .x, .y => .y
  | .x, .abf => .abf
  | .y, .zero => .y
  | .y, .one => .x
  | .y, .x => .y
  | .y, .y => .x
  | .y, .abf => .abf
  | .abf, _ => .abf

/-- Multiplication Cayley table on `FiveElemMeadow`. -/
@[expose] def mul : FiveElemMeadow → FiveElemMeadow → FiveElemMeadow
  | .zero, .zero => .zero
  | .zero, .one => .zero
  | .zero, .x => .x
  | .zero, .y => .x
  | .zero, .abf => .abf
  | .one, .zero => .zero
  | .one, .one => .one
  | .one, .x => .x
  | .one, .y => .y
  | .one, .abf => .abf
  | .x, .zero => .x
  | .x, .one => .x
  | .x, .x => .x
  | .x, .y => .x
  | .x, .abf => .abf
  | .y, .zero => .x
  | .y, .one => .y
  | .y, .x => .x
  | .y, .y => .y
  | .y, .abf => .abf
  | .abf, _ => .abf

/-- Total inversion on `FiveElemMeadow`: `1⁻¹ = 1`, `y⁻¹ = y`, and `0⁻¹ = x⁻¹ = abf⁻¹ = abf`. -/
@[expose] def inv : FiveElemMeadow → FiveElemMeadow
  | .one => .one
  | .y => .y
  | .zero | .x | .abf => .abf

/-- Additive identity `0 = .zero` on `FiveElemMeadow`. -/
instance instZero : Zero FiveElemMeadow := ⟨.zero⟩

/-- Multiplicative identity `1 = .one` on `FiveElemMeadow`. -/
instance instOne : One FiveElemMeadow := ⟨.one⟩

/-- Addition instance on `FiveElemMeadow`. -/
instance instAdd : Add FiveElemMeadow := ⟨add⟩

/-- Involutive unary negation `-a = a` on `FiveElemMeadow`. -/
instance instNeg : Neg FiveElemMeadow := ⟨id⟩

/-- Subtraction `a - b = a + -b` on `FiveElemMeadow`. -/
instance instSub : Sub FiveElemMeadow := ⟨fun a b ↦ add a b⟩

/-- Multiplication instance on `FiveElemMeadow`. -/
instance instMul : Mul FiveElemMeadow := ⟨mul⟩

/-- Total unary inverse instance on `FiveElemMeadow`. -/
instance instInv : Inv FiveElemMeadow := ⟨inv⟩

/-- Definitional characterization of `0` in `FiveElemMeadow`. -/
theorem zero_def : (0 : FiveElemMeadow) = .zero := rfl

/-- Definitional characterization of `1` in `FiveElemMeadow`. -/
theorem one_def : (1 : FiveElemMeadow) = .one := rfl

/-- Definitional characterization of `+` in `FiveElemMeadow`. -/
theorem add_def (a b : FiveElemMeadow) : a + b = add a b := rfl

/-- Every element of `FiveElemMeadow` is fixed by unary negation. -/
@[simp, grind =] theorem neg_eq_self (a : FiveElemMeadow) : -a = a := rfl

/-- Definitional characterization of `*` in `FiveElemMeadow`. -/
theorem mul_def (a b : FiveElemMeadow) : a * b = mul a b := rfl

/-- Definitional characterization of `(·)⁻¹` in `FiveElemMeadow`. -/
theorem inv_def (a : FiveElemMeadow) : a⁻¹ = inv a := rfl

@[simp, grind =] theorem inv_y : (FiveElemMeadow.y)⁻¹ = .y := rfl
@[simp, grind =] theorem inv_x : (FiveElemMeadow.x)⁻¹ = .abf := rfl

/-- Cardinality of `FiveElemMeadow` is `5`. -/
@[simp] theorem card : Fintype.card FiveElemMeadow = 5 := rfl

/-- `FiveElemMeadow` satisfies all pre-meadow axioms `(P₁)`–`(P₁₀)`. -/
instance instPreMeadow : PreMeadow FiveElemMeadow where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul := nsmulRec
  add_comm a b := by cases a <;> cases b <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  npow := npowRec
  mul_comm a b := by cases a <;> cases b <;> rfl
  neg_neg a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  sub_eq_add_neg _ _ := rfl
  add_neg_eq_zero_mul a := by cases a <;> rfl
  zero_mul_add a b := by cases a <;> cases b <;> rfl

/-- `FiveElemMeadow` is a pre-meadow with unique singleton-fiber absorbent element `.abf`. -/
instance instPreMeadowWithA : PreMeadowWithA FiveElemMeadow where
  toPreMeadow := instPreMeadow
  abf := .abf
  zero_mul_abf := rfl
  eq_abf_of_zero_mul_eq_abf {u} hu := by cases u <;> cases hu; rfl
  eq_abf_of_fiber_subsingleton {z} hz huv := by
    cases z with
    | zero => exact absurd (huv .zero .one rfl rfl) nofun
    | one => cases hz
    | x => exact absurd (huv .x .y rfl rfl) nofun
    | y => cases hz
    | abf => rfl
  add_abf u := by cases u <;> rfl

/-- Definitional identification of `PreMeadowWithA.abf` on `FiveElemMeadow`. -/
theorem abf_def : (PreMeadowWithA.abf : FiveElemMeadow) = .abf := rfl

/-- `FiveElemMeadow` is a common meadow under `1⁻¹ = 1`, `y⁻¹ = y`, and
`0⁻¹ = x⁻¹ = abf⁻¹ = abf`. -/
instance instCommonMeadow : CommonMeadow FiveElemMeadow where
  toPreMeadowWithA := instPreMeadowWithA
  inv := inv
  mul_inv_eq u := by cases u <;> rfl
  mul_inv u v := by cases u <;> cases v <;> rfl
  inv_one_add_zero_mul u := by cases u <;> rfl
  inv_zero_eq_abf := rfl

/-- The `0`-fiber `{u : FiveElemMeadow | 0 * u = 0}` equals `{.zero, .one}`. -/
theorem fiber_zero : {u : FiveElemMeadow | 0 * u = 0} = {.zero, .one} := by
  ext u
  cases u <;> simp [zero_def, mul_def, mul]

/-- The `.x`-fiber `{u : FiveElemMeadow | 0 * u = .x}` equals `{.x, .y}`. -/
theorem fiber_x : {u : FiveElemMeadow | 0 * u = .x} = {.x, .y} := by
  ext u
  cases u <;> simp [zero_def, mul_def, mul]

/-- The `.abf`-fiber `{u : FiveElemMeadow | 0 * u = .abf}` equals `{.abf}`. -/
theorem fiber_abf : {u : FiveElemMeadow | 0 * u = .abf} = {.abf} := by
  ext u
  cases u <;> simp [zero_def, mul_def, mul]

end FiveElemMeadow

/-! ### Five-node directed lattice of rings `ℤ, ZMod 2, ℚ, ℝ, PUnit` -/

/-- Five-element pentagon bounded lattice `{v0, v1, v2, v3, v4}` with top `v0`, bottom `v4`, a
two-edge branch `v4 < v1 < v0`, and a three-edge branch `v4 < v3 < v2 < v0`. -/
inductive FiveNodeLattice : Type
  /-- Top vertex `0` (`⊤`), carrying `ℤ`. -/
  | v0 : FiveNodeLattice
  /-- Left branch vertex `1`, carrying `ZMod 2`. -/
  | v1 : FiveNodeLattice
  /-- Upper right branch vertex `2`, carrying `ℚ`. -/
  | v2 : FiveNodeLattice
  /-- Lower right branch vertex `3`, carrying `ℝ`. -/
  | v3 : FiveNodeLattice
  /-- Bottom vertex `4` (`⊥`), carrying `PUnit`. -/
  | v4 : FiveNodeLattice
  deriving DecidableEq

namespace FiveNodeLattice

/-- Enumeration of all five vertices of `FiveNodeLattice`. -/
instance instFintype : Fintype FiveNodeLattice where
  elems := {.v0, .v1, .v2, .v3, .v4}
  complete a := by cases a <;> decide

/-- Partial order relation on `FiveNodeLattice`: `v4 < v1 < v0` and `v4 < v3 < v2 < v0`. -/
@[expose] def le : FiveNodeLattice → FiveNodeLattice → Prop
  | .v4, _ => True
  | _, .v0 => True
  | .v1, .v1 => True
  | .v2, .v2 => True
  | .v3, .v2 => True
  | .v3, .v3 => True
  | .v0, .v1 | .v0, .v2 | .v0, .v3 | .v0, .v4 => False
  | .v1, .v2 | .v1, .v3 | .v1, .v4 => False
  | .v2, .v1 | .v2, .v3 | .v2, .v4 => False
  | .v3, .v1 | .v3, .v4 => False

/-- Binary join (`⊔`) on `FiveNodeLattice`. -/
@[expose] def sup : FiveNodeLattice → FiveNodeLattice → FiveNodeLattice
  | .v4, b => b
  | a, .v4 => a
  | .v0, _ => .v0
  | _, .v0 => .v0
  | .v1, .v1 => .v1
  | .v1, .v2 | .v2, .v1 | .v1, .v3 | .v3, .v1 => .v0
  | .v2, .v2 | .v2, .v3 | .v3, .v2 => .v2
  | .v3, .v3 => .v3

/-- Binary meet (`⊓`) on `FiveNodeLattice`. -/
@[expose] def inf : FiveNodeLattice → FiveNodeLattice → FiveNodeLattice
  | .v0, b => b
  | a, .v0 => a
  | .v4, _ => .v4
  | _, .v4 => .v4
  | .v1, .v1 => .v1
  | .v1, .v2 | .v2, .v1 | .v1, .v3 | .v3, .v1 => .v4
  | .v2, .v2 => .v2
  | .v2, .v3 | .v3, .v2 | .v3, .v3 => .v3

/-- Lattice structure on `FiveNodeLattice`. -/
instance instLattice : Lattice FiveNodeLattice where
  le := le
  le_refl a := by cases a <;> trivial
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> cases hab <;> cases hbc <;> trivial
  le_antisymm a b hab hba := by cases a <;> cases b <;> cases hab <;> cases hba <;> rfl
  sup := sup
  le_sup_left a b := by cases a <;> cases b <;> trivial
  le_sup_right a b := by cases a <;> cases b <;> trivial
  sup_le a b c hac hbc := by cases a <;> cases b <;> cases c <;> cases hac <;> cases hbc <;> trivial
  inf := inf
  inf_le_left a b := by cases a <;> cases b <;> trivial
  inf_le_right a b := by cases a <;> cases b <;> trivial
  le_inf a b c hab hac := by cases a <;> cases b <;> cases c <;> cases hab <;> cases hac <;> trivial

/-- Bounded order structure on `FiveNodeLattice` with `⊤ = .v0` and `⊥ = .v4`. -/
instance instBoundedOrder : BoundedOrder FiveNodeLattice where
  top := .v0
  le_top a := by cases a <;> trivial
  bot := .v4
  bot_le a := by cases a <;> trivial

/-- Decidability of `≤` on `FiveNodeLattice`. -/
instance instDecidableLE : DecidableRel (· ≤ · : FiveNodeLattice → FiveNodeLattice → Prop) :=
  fun a b ↦ by
    cases a <;> cases b <;>
      first | exact isTrue trivial | exact isFalse id

/-- Top element of `FiveNodeLattice` is `.v0`. -/
theorem top_def : (⊤ : FiveNodeLattice) = .v0 := rfl

/-- Bottom element of `FiveNodeLattice` is `.v4`. -/
theorem bot_def : (⊥ : FiveNodeLattice) = .v4 := rfl

/-- Cover relation `.v1 ≤ .v0` in `FiveNodeLattice`. -/
theorem v1_le_v0 : FiveNodeLattice.v1 ≤ .v0 := trivial

/-- Cover relation `.v2 ≤ .v0` in `FiveNodeLattice`. -/
theorem v2_le_v0 : FiveNodeLattice.v2 ≤ .v0 := trivial

/-- Order relation `.v3 ≤ .v0` in `FiveNodeLattice`. -/
theorem v3_le_v0 : FiveNodeLattice.v3 ≤ .v0 := trivial

/-- Cover relation `.v3 ≤ .v2` in `FiveNodeLattice`. -/
theorem v3_le_v2 : FiveNodeLattice.v3 ≤ .v2 := trivial

/-- Order relation `.v4 ≤ .v0` in `FiveNodeLattice`. -/
theorem v4_le_v0 : FiveNodeLattice.v4 ≤ .v0 := trivial

@[simp] theorem v1_inf_v2 : FiveNodeLattice.v1 ⊓ .v2 = .v4 := rfl
@[simp] theorem v1_inf_v3 : FiveNodeLattice.v1 ⊓ .v3 = .v4 := rfl
@[simp] theorem v2_inf_v3 : FiveNodeLattice.v2 ⊓ .v3 = .v3 := rfl
@[simp] theorem v1_sup_v2 : FiveNodeLattice.v1 ⊔ .v2 = .v0 := rfl
@[simp] theorem v1_sup_v3 : FiveNodeLattice.v1 ⊔ .v3 = .v0 := rfl
@[simp] theorem v2_sup_v3 : FiveNodeLattice.v2 ⊔ .v3 = .v2 := rfl

end FiveNodeLattice

/-- Unique unital ring homomorphism from any semiring `R` to the one-element ring `PUnit`. -/
@[expose] def ringHomPUnit (R : Type*) [Semiring R] : R →+* PUnit.{1} where
  toFun _ := PUnit.unit
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem ringHomPUnit_apply {R : Type*} [Semiring R] (r : R) :
    ringHomPUnit R r = PUnit.unit := rfl

/-- Directed lattice of unital commutative rings over `FiveNodeLattice` assigning `ℤ` to `.v0`,
`ZMod 2` to `.v1`, `ℚ` to `.v2`, `ℝ` to `.v3`, and `PUnit` to `.v4`, linked by `Int.castRingHom`
and `Rat.castHom`. -/
@[expose] noncomputable def intModRatRealSystem : DirectedRingLattice FiveNodeLattice where
  ring
    | .v0 => ℤ
    | .v1 => ZMod 2
    | .v2 => ℚ
    | .v3 => ℝ
    | .v4 => PUnit.{1}
  commRing
    | .v0 => inferInstanceAs (CommRing ℤ)
    | .v1 => inferInstanceAs (CommRing (ZMod 2))
    | .v2 => inferInstanceAs (CommRing ℚ)
    | .v3 => inferInstanceAs (CommRing ℝ)
    | .v4 => inferInstanceAs (CommRing PUnit.{1})
  subsingleton_bot := inferInstanceAs (Subsingleton PUnit.{1})
  nontrivial_of_ne_bot {i} hi := by
    cases i with
    | v0 => exact inferInstanceAs (Nontrivial ℤ)
    | v1 => exact inferInstanceAs (Nontrivial (ZMod 2))
    | v2 => exact inferInstanceAs (Nontrivial ℚ)
    | v3 => exact inferInstanceAs (Nontrivial ℝ)
    | v4 => exact absurd rfl hi
  hom {j i} h :=
    match j, i with
    | .v0, .v0 => RingHom.id ℤ
    | .v1, .v1 => RingHom.id (ZMod 2)
    | .v2, .v2 => RingHom.id ℚ
    | .v3, .v3 => RingHom.id ℝ
    | .v4, .v0 => ringHomPUnit ℤ
    | .v4, .v1 => ringHomPUnit (ZMod 2)
    | .v4, .v2 => ringHomPUnit ℚ
    | .v4, .v3 => ringHomPUnit ℝ
    | .v4, .v4 => RingHom.id PUnit.{1}
    | .v1, .v0 => Int.castRingHom (ZMod 2)
    | .v2, .v0 => Int.castRingHom ℚ
    | .v3, .v0 => Int.castRingHom ℝ
    | .v3, .v2 => Rat.castHom ℝ
    | .v0, .v1 | .v0, .v2 | .v0, .v3 | .v0, .v4 => absurd h id
    | .v1, .v2 | .v1, .v3 | .v1, .v4 => absurd h id
    | .v2, .v1 | .v2, .v3 | .v2, .v4 => absurd h id
    | .v3, .v1 | .v3, .v4 => absurd h id
  hom_refl i x := by cases i <;> rfl
  hom_comp {k j i} hkj hji x := by
    cases k <;> cases j <;> cases i <;> cases hkj <;> cases hji <;> rfl

@[simp] theorem intModRatRealSystem_ring_v0 : intModRatRealSystem.ring .v0 = ℤ := rfl
@[simp] theorem intModRatRealSystem_ring_v1 : intModRatRealSystem.ring .v1 = ZMod 2 := rfl
@[simp] theorem intModRatRealSystem_ring_v2 : intModRatRealSystem.ring .v2 = ℚ := rfl
@[simp] theorem intModRatRealSystem_ring_v3 : intModRatRealSystem.ring .v3 = ℝ := rfl
@[simp] theorem intModRatRealSystem_ring_v4 : intModRatRealSystem.ring .v4 = PUnit.{1} := rfl

@[simp] theorem intModRatRealSystem_hom_v1_v0 :
    intModRatRealSystem.hom FiveNodeLattice.v1_le_v0 = Int.castRingHom (ZMod 2) := rfl

@[simp] theorem intModRatRealSystem_hom_v2_v0 :
    intModRatRealSystem.hom FiveNodeLattice.v2_le_v0 = Int.castRingHom ℚ := rfl

@[simp] theorem intModRatRealSystem_hom_v3_v2 :
    intModRatRealSystem.hom FiveNodeLattice.v3_le_v2 = Rat.castHom ℝ := rfl

@[simp] theorem intModRatRealSystem_hom_v3_v0 :
    intModRatRealSystem.hom FiveNodeLattice.v3_le_v0 = Int.castRingHom ℝ := rfl

/-- Composing the rational-to-real inclusion `ℚ →+* ℝ` with the integer-to-rational inclusion
`ℤ →+* ℚ` along `.v3 ≤ .v2 ≤ .v0` in `intModRatRealSystem` yields the canonical inclusion
`Int.castRingHom ℝ : ℤ →+* ℝ`. -/
theorem intModRatRealSystem_hom_v3_v2_comp_v2_v0 :
    (intModRatRealSystem.hom FiveNodeLattice.v3_le_v2).comp
        (intModRatRealSystem.hom FiveNodeLattice.v2_le_v0) =
      Int.castRingHom ℝ := by
  rw [intModRatRealSystem.hom_comp_eq FiveNodeLattice.v3_le_v2 FiveNodeLattice.v2_le_v0]
  rfl

/-- Order isomorphism identifying the zero-multiple lattice of `intModRatRealSystem.Meadow` with
`FiveNodeLattice`. -/
@[expose] noncomputable def intModRatRealZeroMulOrderIso :
    PreMeadow.ZeroMul intModRatRealSystem.Meadow ≃o FiveNodeLattice :=
  intModRatRealSystem.zeroMulOrderIso

@[simp] theorem intModRatRealZeroMulOrderIso_apply
    (e : PreMeadow.ZeroMul intModRatRealSystem.Meadow) :
    intModRatRealZeroMulOrderIso e = e.val.idx := rfl

@[simp] theorem val_intModRatRealZeroMulOrderIso_symm (i : FiveNodeLattice) :
    (intModRatRealZeroMulOrderIso.symm i).val = ⟨i, 0⟩ := rfl

/-- For `3` at the top vertex `.v0` (`ℤ`) of `intModRatRealSystem`, the unit locus consists of the
four proper lower vertices `{.v1, .v2, .v3, .v4}` (`3 ≡ 1` is a unit in `ZMod 2`, `3 ≠ 0` is a unit
in `ℚ` and `ℝ`, and `PUnit` is trivial, whereas `3` is not a unit in `ℤ`). -/
theorem unitIndices_intModRatRealSystem_three :
    intModRatRealSystem.unitIndices .v0 3 = {.v1, .v2, .v3, .v4} := by
  ext j
  rw [DirectedRingLattice.mem_unitIndices_iff]
  cases j with
  | v0 =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self, iff_false]
    rintro ⟨_, hu⟩
    have hu' : IsUnit (3 : ℤ) := hu
    rw [Int.isUnit_iff] at hu'
    omega
  | v1 =>
    simp only [Set.mem_insert_iff, true_or, iff_true]
    refine ⟨FiveNodeLattice.v1_le_v0, ?_⟩
    have h3 : intModRatRealSystem.hom FiveNodeLattice.v1_le_v0 3 = (1 : ZMod 2) := rfl
    rw [h3]
    exact isUnit_one
  | v2 =>
    simp only [Set.mem_insert_iff, reduceCtorEq, true_or, or_true, iff_true]
    refine ⟨FiveNodeLattice.v2_le_v0, ?_⟩
    change IsUnit ((3 : ℤ) : ℚ)
    norm_num
  | v3 =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, true_or, or_true, iff_true]
    refine ⟨FiveNodeLattice.v3_le_v0, ?_⟩
    change IsUnit ((3 : ℤ) : ℝ)
    norm_num
  | v4 =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true, iff_true]
    have hsub : Subsingleton (intModRatRealSystem.ring .v4) := intModRatRealSystem.subsingleton_bot
    exact ⟨FiveNodeLattice.v4_le_v0, @isUnit_of_subsingleton _ _ hsub _⟩

/-- The unit-locus pre-meadow `intModRatRealSystem.Meadow` (which carries a canonical
`PreMeadowWithA` structure) does not admit a `CommonMeadow` structure, because the unit locus
`{.v1, .v2, .v3, .v4}` of `3` at `.v0` (`ℤ`) has two incomparable maximal elements `.v1` and `.v2`
and hence no greatest element in `FiveNodeLattice`. -/
theorem not_isCommonMeadow_intModRatRealSystem :
    ¬ PreMeadowWithA.IsCommonMeadow intModRatRealSystem.Meadow := by
  intro h
  rw [intModRatRealSystem.isCommonMeadow_iff] at h
  obtain ⟨m, hm_mem, hm_ge⟩ := h .v0 3
  rw [unitIndices_intModRatRealSystem_three] at hm_mem hm_ge
  have h1 : FiveNodeLattice.v1 ≤ m := hm_ge (by simp)
  have h2 : FiveNodeLattice.v2 ≤ m := hm_ge (by simp)
  cases m with
  | v0 => simp at hm_mem
  | v1 => exact h2
  | v2 | v3 | v4 => exact h1

/-! ### Infinite finite-field divisibility common meadow -/

/-- Bounded lattice of positive integers ordered by reverse divisibility (`pos n ≤ pos m` iff
`m ∣ n`), together with a bottom element `bot` (`⊥`). Here `⊤ = pos 1`, binary meet is given by
`PNat.lcm`, and binary join is given by `PNat.gcd`. -/
inductive DivisibilityLattice : Type
  /-- Bottom element `⊥`, corresponding to the singleton absorbent ring `PUnit`. -/
  | bot : DivisibilityLattice
  /-- Positive integer vertex `n : ℕ+`, corresponding to the finite field of cardinality `p ^ n`. -/
  | pos (n : ℕ+) : DivisibilityLattice
  deriving DecidableEq

namespace DivisibilityLattice

/-- Partial order on `DivisibilityLattice`: `bot` is minimum, and `pos n ≤ pos m ↔ m ∣ n`. -/
@[expose] def le : DivisibilityLattice → DivisibilityLattice → Prop
  | .bot, _ => True
  | .pos _, .bot => False
  | .pos n, .pos m => m ∣ n

/-- Binary join (`⊔`) on `DivisibilityLattice`, given on positive nodes by `PNat.gcd`. -/
@[expose] def sup : DivisibilityLattice → DivisibilityLattice → DivisibilityLattice
  | .bot, b => b
  | a, .bot => a
  | .pos m, .pos n => .pos (PNat.gcd m n)

/-- Binary meet (`⊓`) on `DivisibilityLattice`, given on positive nodes by `PNat.lcm`. -/
@[expose] def inf : DivisibilityLattice → DivisibilityLattice → DivisibilityLattice
  | .bot, _ => .bot
  | _, .bot => .bot
  | .pos m, .pos n => .pos (PNat.lcm m n)

/-- Lattice structure on `DivisibilityLattice`. -/
instance instLattice : Lattice DivisibilityLattice where
  le := le
  le_refl
    | .bot => trivial
    | .pos n => dvd_refl n
  le_trans
    | .bot, _, _, _, _ => trivial
    | .pos _, .bot, _, hab, _ => absurd hab id
    | .pos _, .pos _, .bot, _, hbc => absurd hbc id
    | .pos _, .pos _, .pos _, hab, hbc => dvd_trans hbc hab
  le_antisymm
    | .bot, .bot, _, _ => rfl
    | .bot, .pos _, _, hba => absurd hba id
    | .pos _, .bot, hab, _ => absurd hab id
    | .pos n, .pos m, hab, hba =>
      congrArg pos (Subtype.ext (Nat.dvd_antisymm (PNat.dvd_iff.mp hba) (PNat.dvd_iff.mp hab)))
  sup := sup
  le_sup_left
    | .bot, _ => trivial
    | .pos _, .bot => dvd_refl _
    | .pos m, .pos n => PNat.gcd_dvd_left m n
  le_sup_right
    | _, .bot => trivial
    | .bot, .pos _ => dvd_refl _
    | .pos m, .pos n => PNat.gcd_dvd_right m n
  sup_le
    | .bot, .bot, _, _, _ => trivial
    | .bot, .pos _, .bot, _, hbc => absurd hbc id
    | .bot, .pos _, .pos _, _, hbc => hbc
    | .pos _, .bot, .bot, hac, _ => absurd hac id
    | .pos _, .bot, .pos _, hac, _ => hac
    | .pos _, .pos _, .bot, hac, _ => absurd hac id
    | .pos _, .pos _, .pos _, hac, hbc => PNat.dvd_gcd hac hbc
  inf := inf
  inf_le_left
    | .bot, _ => trivial
    | .pos _, .bot => trivial
    | .pos m, .pos n => PNat.dvd_lcm_left m n
  inf_le_right
    | .bot, _ => trivial
    | .pos _, .bot => trivial
    | .pos m, .pos n => PNat.dvd_lcm_right m n
  le_inf
    | .bot, _, _, _, _ => trivial
    | .pos _, .bot, _, hab, _ => absurd hab id
    | .pos _, .pos _, .bot, _, hac => absurd hac id
    | .pos _, .pos _, .pos _, hab, hac => PNat.lcm_dvd hab hac

/-- Bounded order structure on `DivisibilityLattice` with `⊤ = pos 1` and `⊥ = bot`. -/
instance instBoundedOrder : BoundedOrder DivisibilityLattice where
  top := .pos 1
  le_top
    | .bot => trivial
    | .pos n => one_dvd n
  bot := .bot
  bot_le _ := trivial

/-- `DivisibilityLattice` is infinite. -/
instance instInfinite : Infinite DivisibilityLattice :=
  Infinite.of_injective pos fun _ _ h ↦ by injection h

/-- Top element of `DivisibilityLattice` is `pos 1`. -/
theorem top_def : (⊤ : DivisibilityLattice) = .pos 1 := rfl

/-- Bottom element of `DivisibilityLattice` is `bot`. -/
theorem bot_def : (⊥ : DivisibilityLattice) = .bot := rfl

@[simp, grind =] theorem pos_le_pos_iff (n m : ℕ+) : pos n ≤ pos m ↔ m ∣ n := Iff.rfl
@[simp] theorem not_pos_le_bot (n : ℕ+) : ¬ pos n ≤ .bot := id
@[simp] theorem pos_ne_bot (n : ℕ+) : pos n ≠ ⊥ := nofun
@[simp, grind =] theorem pos_inf_pos (m n : ℕ+) : pos m ⊓ pos n = pos (PNat.lcm m n) := rfl
@[simp, grind =] theorem pos_sup_pos (m n : ℕ+) : pos m ⊔ pos n = pos (PNat.gcd m n) := rfl

end DivisibilityLattice

/-- Canonical finite subfield `𝔽_{p^n}` (`n : ℕ+`) inside `AlgebraicClosure (ZMod p)` for a prime
`p`, defined as the fixed locus `{x | x ^ p ^ (n : ℕ) = x}` of the `n`-fold Frobenius
endomorphism. -/
@[expose] noncomputable def finiteFieldSubfield (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    Subfield (AlgebraicClosure (ZMod p)) :=
  RingHom.eqLocusField
    (iterateFrobenius (AlgebraicClosure (ZMod p)) p (n : ℕ))
    (RingHom.id (AlgebraicClosure (ZMod p)))

/-- Membership in `finiteFieldSubfield p n` is equivalent to `x ^ p ^ (n : ℕ) = x`. -/
@[simp, grind =]
theorem mem_finiteFieldSubfield_iff (p : ℕ) [Fact p.Prime] (n : ℕ+)
    {x : AlgebraicClosure (ZMod p)} :
    x ∈ finiteFieldSubfield p n ↔ x ^ p ^ (n : ℕ) = x := Iff.rfl

/-- Carrier set of `finiteFieldSubfield p n` as `{x | x ^ p ^ (n : ℕ) = x}`. -/
theorem coe_finiteFieldSubfield (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    (finiteFieldSubfield p n : Set (AlgebraicClosure (ZMod p))) =
      {x : AlgebraicClosure (ZMod p) | x ^ p ^ (n : ℕ) = x} := rfl

/-- The carrier of `finiteFieldSubfield p n` equals the root set of `X ^ p ^ n - X` inside
`AlgebraicClosure (ZMod p)`. -/
theorem coe_finiteFieldSubfield_eq_rootSet (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    (finiteFieldSubfield p n : Set (AlgebraicClosure (ZMod p))) =
      (Polynomial.X ^ p ^ (n : ℕ) - Polynomial.X : (ZMod p)[X]).rootSet
        (AlgebraicClosure (ZMod p)) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hpn : 1 < p ^ (n : ℕ) := Nat.one_lt_pow n.ne_zero hp
  have hne : (Polynomial.X ^ p ^ (n : ℕ) - Polynomial.X : (ZMod p)[X]) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero hpn
  ext x
  rw [SetLike.mem_coe, mem_finiteFieldSubfield_iff, Polynomial.mem_rootSet_of_ne hne]
  simp only [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero]

/-- `finiteFieldSubfield p n` is a finite type, identified with the root set of
`X ^ p ^ n - X` in `AlgebraicClosure (ZMod p)`. -/
noncomputable instance instFintypeFiniteFieldSubfield (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    Fintype ↥(finiteFieldSubfield p n) :=
  Fintype.ofEquiv
    ((Polynomial.X ^ p ^ (n : ℕ) - Polynomial.X : (ZMod p)[X]).rootSet
      (AlgebraicClosure (ZMod p)))
    (Equiv.subtypeEquivRight fun x ↦ by
      simpa only [SetLike.mem_coe] using
        Set.ext_iff.mp (coe_finiteFieldSubfield_eq_rootSet p n) x).symm

/-- Exact cardinality `Fintype.card ↥(finiteFieldSubfield p n) = p ^ (n : ℕ)`. -/
@[simp]
theorem fintypeCard_finiteFieldSubfield (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    Fintype.card ↥(finiteFieldSubfield p n) = p ^ (n : ℕ) := by
  let g : (ZMod p)[X] := Polynomial.X ^ p ^ (n : ℕ) - Polynomial.X
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hpn : 1 < p ^ (n : ℕ) := Nat.one_lt_pow n.ne_zero hp
  have hsep : g.Separable := galois_poly_separable p (p ^ (n : ℕ)) (dvd_pow_self p n.ne_zero)
  have hsplit : (g.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).Splits :=
    IsAlgClosed.splits _
  have heq : ↥(finiteFieldSubfield p n) ≃ g.rootSet (AlgebraicClosure (ZMod p)) :=
    Equiv.subtypeEquivRight fun x ↦ by
      simpa only [SetLike.mem_coe] using Set.ext_iff.mp (coe_finiteFieldSubfield_eq_rootSet p n) x
  calc Fintype.card ↥(finiteFieldSubfield p n)
      = Fintype.card (g.rootSet (AlgebraicClosure (ZMod p))) := Fintype.card_congr heq
    _ = g.natDegree := Polynomial.card_rootSet_eq_natDegree hsep hsplit
    _ = p ^ (n : ℕ) := Polynomial.natDegree_X_pow_sub_X hpn

/-- Exact cardinality `Nat.card ↥(finiteFieldSubfield p n) = p ^ (n : ℕ)`. -/
theorem card_finiteFieldSubfield (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    Nat.card ↥(finiteFieldSubfield p n) = p ^ (n : ℕ) := by
  rw [Nat.card_eq_fintype_card, fintypeCard_finiteFieldSubfield]

/-- Ring isomorphism between `finiteFieldSubfield p n` and `GaloisField p (n : ℕ)`. -/
noncomputable def finiteFieldSubfieldRingEquiv (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    ↥(finiteFieldSubfield p n) ≃+* GaloisField p (n : ℕ) :=
  let instAlg : Algebra (ZMod p) ↥(finiteFieldSubfield p n) := ZMod.algebra _ p
  (@GaloisField.algEquivGaloisField p _ (n : ℕ) _ _ instAlg
    (card_finiteFieldSubfield p n)).toRingEquiv

/-- Whenever `m ∣ n` in `ℕ+`, `finiteFieldSubfield p m` is a subfield of
`finiteFieldSubfield p n` inside `AlgebraicClosure (ZMod p)`. -/
theorem finiteFieldSubfield_mono (p : ℕ) [Fact p.Prime] {m n : ℕ+} (h : m ∣ n) :
    finiteFieldSubfield p m ≤ finiteFieldSubfield p n := by
  obtain ⟨k, hk⟩ := PNat.dvd_iff.mp h
  intro x hx
  rw [mem_finiteFieldSubfield_iff] at hx ⊢
  rw [hk]
  have hfix : Function.IsFixedPt (iterateFrobenius (AlgebraicClosure (ZMod p)) p (m : ℕ)) x := hx
  exact (iterateFrobenius_mul_apply (AlgebraicClosure (ZMod p)) p (m : ℕ) k x).trans
    (hfix.iterate k)

/-- Coherent directed lattice of finite fields `(𝔽_{p^n})_{n ∈ ℕ+}` with bottom singleton ring
`PUnit` over `DivisibilityLattice`, using `Subfield.inclusion` inside `AlgebraicClosure (ZMod p)`
so that functoriality holds definitionally. -/
@[expose] noncomputable def finiteFieldSystem (p : ℕ) [Fact p.Prime] :
    DirectedRingLattice DivisibilityLattice where
  ring
    | .bot => PUnit.{1}
    | .pos n => ↥(finiteFieldSubfield p n)
  commRing
    | .bot => inferInstanceAs (CommRing PUnit.{1})
    | .pos n => inferInstanceAs (CommRing ↥(finiteFieldSubfield p n))
  subsingleton_bot := inferInstanceAs (Subsingleton PUnit.{1})
  nontrivial_of_ne_bot {i} hi := by
    cases i with
    | bot => exact absurd rfl hi
    | pos n => exact inferInstanceAs (Nontrivial ↥(finiteFieldSubfield p n))
  hom {j i} h :=
    match j, i with
    | .bot, .bot => RingHom.id PUnit.{1}
    | .bot, .pos n => ringHomPUnit ↥(finiteFieldSubfield p n)
    | .pos _, .bot => absurd h id
    | .pos n, .pos m => Subfield.inclusion (finiteFieldSubfield_mono p h)
  hom_refl i x := by cases i <;> rfl
  hom_comp {k j i} hkj hji x := by
    cases k with
    | bot => exact Subsingleton.elim _ _
    | pos l =>
      cases j with
      | bot => exact absurd hkj id
      | pos n =>
        cases i with
        | bot => exact absurd hji id
        | pos m => rfl

@[simp] theorem finiteFieldSystem_ring_bot (p : ℕ) [Fact p.Prime] :
    (finiteFieldSystem p).ring .bot = PUnit.{1} := rfl

@[simp] theorem finiteFieldSystem_ring_pos (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    (finiteFieldSystem p).ring (.pos n) = ↥(finiteFieldSubfield p n) := rfl

@[simp] theorem finiteFieldSystem_hom_pos (p : ℕ) [Fact p.Prime] {n m : ℕ+}
    (h : DivisibilityLattice.pos n ≤ .pos m) :
    (finiteFieldSystem p).hom h = Subfield.inclusion (finiteFieldSubfield_mono p h) := rfl

/-- Every non-bottom vertex of `finiteFieldSystem p` carries a field. -/
theorem isField_finiteFieldSystem (p : ℕ) [Fact p.Prime] (i : DivisibilityLattice) (hi : i ≠ ⊥) :
    IsField ((finiteFieldSystem p).ring i) := by
  cases i with
  | bot => exact absurd rfl hi
  | pos n => exact Field.toIsField ↥(finiteFieldSubfield p n)

/-- Canonical `CommonMeadow` structure on `(finiteFieldSystem p).Meadow`, obtained via the
field-fiber criterion over `DivisibilityLattice`. -/
noncomputable instance instCommonMeadowFiniteFieldSystem (p : ℕ) [Fact p.Prime] :
    CommonMeadow (finiteFieldSystem p).Meadow :=
  (finiteFieldSystem p).commonMeadowOfFields (isField_finiteFieldSystem p)

/-- Predicate form: `(finiteFieldSystem p).Meadow` is a common meadow for every prime `p`. -/
theorem isCommonMeadow_finiteFieldSystem (p : ℕ) [Fact p.Prime] :
    PreMeadowWithA.IsCommonMeadow (finiteFieldSystem p).Meadow :=
  (finiteFieldSystem p).isCommonMeadow_of_isField (isField_finiteFieldSystem p)

/-- The `.pos n` pre-meadow fiber of `(finiteFieldSystem p).Meadow` has cardinality
`p ^ (n : ℕ)`. -/
@[simp]
theorem card_fiber_finiteFieldSystem (p : ℕ) [Fact p.Prime] (n : ℕ+) :
    Nat.card (PreMeadow.Fiber (finiteFieldSystem p).Meadow
      ((finiteFieldSystem p).zeroMulOrderIso.symm (.pos n))) = p ^ (n : ℕ) := by
  rw [Nat.card_congr ((finiteFieldSystem p).fiberRingEquiv (.pos n)).toEquiv]
  exact card_finiteFieldSubfield p n

/-- The inclusion transition homomorphism from `𝔽_p` (`pos 1`) to `𝔽_{p^2}` (`pos 2`) in
`finiteFieldSystem p` is not surjective (`p < p ^ 2`). -/
theorem not_surjective_hom_finiteFieldSystem_one_two (p : ℕ) [Fact p.Prime] :
    ¬ Function.Surjective
      ((finiteFieldSystem p).hom (show DivisibilityLattice.pos 2 ≤ .pos 1 from one_dvd 2)) := by
  intro hsurj
  have hfin : Finite ((finiteFieldSystem p).ring (.pos 1)) :=
    inferInstanceAs (Finite ↥(finiteFieldSubfield p 1))
  have hle := @Nat.card_le_card_of_surjective _ _ hfin _ hsurj
  simp only [finiteFieldSystem_ring_pos, card_finiteFieldSubfield, PNat.val_ofNat, pow_one] at hle
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hlt : p < p ^ 2 := by nlinarith
  omega

end PreMeadow

end Papers.arxiv_2407_08375
