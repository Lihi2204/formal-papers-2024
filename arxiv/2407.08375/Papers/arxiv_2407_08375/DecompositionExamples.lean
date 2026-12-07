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
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2407_08375.Decomposition
public import Papers.arxiv_2407_08375.Examples

/-!
# Decomposition and Quotient Examples (Examples 3.9 and 3.11)

Formalization of the two concrete examples accompanying Section 3 of João Dias and Bruno Dinis,
*Flasque Meadows* (`arXiv:2407.08375v1`, lines 549–584 and 606–618):
1. **Six-node mixed-diamond decomposition (`Example 3.9`, `lines 549–584`)**:
   - `PreMeadow.MixedDiamond6` and `PreMeadow.intRealMixedDiamondSystem` (left-hand directed
     lattice with `ℤ` at `.top`, `ℤ × ℤ` at `.midL`, `ℤ` at `.midR`, `ℤ` at `.botL`, `ℝ` at
     `.botM`, and `{abf}` at `.bot`).
   - `PreMeadow.not_isFlasque_intRealMixedDiamondSystem` and
     `PreMeadow.not_isCommonMeadow_intRealMixedDiamondSystem` (formalization note: at
     `⟨.midL, (1, 2)⟩`, the unit locus `{.botL, .botM, .bot}` has no greatest element, so `M` is
     a non-flasque pre-meadow with `abf` rather than a common meadow).
   - `PreMeadow.intRealMixedConstantSystem` (right-hand constant-`ℤ` directed lattice over
     `MixedDiamond6`), proved to be a flasque common meadow and pre-meadow isomorphic to the
     monoid-product decomposition `M' = M_0 × (0 · M \ {abf}) ⊔ {abf}` via
     `PreMeadow.intRealMixedDecompEquivConstantSystem`.
2. **Quotients of `(ℤ₂ × ℤ₂) × (S \ {abf}) ⊔ {abf}` (`Example 3.11`, `lines 606–618`)**:
   - `PreMeadow.FourElemIdemMonoid` (`{0, x, y, abf}` with `x · y = abf`) and
     `PreMeadow.Example311AmbientMeadow :=
       MonoidProductMeadow (ZMod 2 × ZMod 2) FourElemIdemMonoid`.
   - Ideals `PreMeadow.example311IdealI` (generated over `0 · M` by `((0, 1), x)` and `((0, 1), y)`)
     and `PreMeadow.example311IdealJ` (generated over `0 · M` by `((0, 1), x)` and `((1, 0), y)`).
   - Explicit pre-meadow isomorphisms `PreMeadow.example311QuotientIEquiv` and
     `PreMeadow.example311QuotientJEquiv` onto the 4-node Boolean-diamond systems
     `fourNodeZmod2Pi1Pi1System.Meadow` and `fourNodeZmod2Pi1Pi2System.Meadow`, yielding
     `¬ PreMeadowWithA.IsCommonMeadow example311IdealI.Quotient` and
     `PreMeadowWithA.IsCommonMeadow example311IdealJ.Quotient`.

## Main declarations
- `PreMeadow.MixedDiamond6`, `PreMeadow.intRealMixedDiamondSystem`,
  `PreMeadow.not_isFlasque_intRealMixedDiamondSystem`,
  `PreMeadow.not_isCommonMeadow_intRealMixedDiamondSystem`,
  `PreMeadow.intRealMixedConstantSystem`, `PreMeadow.isFlasque_intRealMixedConstantSystem`,
  `PreMeadow.isCommonMeadow_intRealMixedConstantSystem`,
  `PreMeadow.intRealMixedDecompEquivConstantSystem`
- `PreMeadow.FourElemIdemMonoid`, `PreMeadow.Example311AmbientMeadow`,
  `PreMeadow.example311IdealI`, `PreMeadow.mem_example311IdealI_iff`,
  `PreMeadow.not_isCommonMeadow_example311QuotientI`,
  `PreMeadow.example311IdealJ`, `PreMeadow.mem_example311IdealJ_iff`,
  `PreMeadow.isCommonMeadow_example311QuotientJ`

## Source correspondence
`main.tex` (`arXiv:2407.08375v1`, Section 3):
- Lines 549–584 (Example 3.9): `MixedDiamond6`, `intRealMixedDiamondSystem`,
  `not_isFlasque_intRealMixedDiamondSystem`, `not_isCommonMeadow_intRealMixedDiamondSystem`,
  `intRealMixedConstantSystem`, `intRealMixedDecompEquivConstantSystem`.
- Lines 606–618 (Example 3.11): `FourElemIdemMonoid`, `Example311AmbientMeadow`,
  `example311IdealI`, `not_isCommonMeadow_example311QuotientI`,
  `example311IdealJ`, `isCommonMeadow_example311QuotientJ`.

## Formalization notes
- Example 3.9 (`main.tex` line 550) refers to the left-hand directed lattice `M` as a "common
  meadow", whereas at `(1, 2) ∈ ℤ × ℤ` the unit locus `{.botL, .botM, .bot}` has no greatest
  element; `not_isCommonMeadow_intRealMixedDiamondSystem` records this obstruction while
  `intRealMixedDecompEquivConstantSystem` formalizes the decomposition `M'` on the right.
- Example 3.11 (`main.tex` line 617) writes `I = {((0,0), 0), ((0,1), x), ((0,1), y), abf}` and
  `J = {((0,0), 0), ((0,1), x), ((1,0), y), abf}`, omitting the zero-multiples `((0,0), x)` and
  `((0,0), y)` required by ideal axiom `(I₁)`; `mem_example311IdealI_iff` and
  `mem_example311IdealJ_iff` include them.
-/

public section

namespace Papers.arxiv_2407_08375

open _root_.PreMeadow _root_.PreMeadowWithA _root_.CommonMeadow _root_.DirectedRingLattice
  _root_.RingIdealMeadow _root_.SubPreMeadow

namespace PreMeadow

/-- The unique ring homomorphism from a semiring `R` to the trivial semiring `PUnit.{1}`. -/
def zeroToPUnitHom (R : Type*) [Semiring R] : R →+* PUnit.{1} where
  toFun _ := PUnit.unit
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-! ### Example 3.9: Six-node mixed-diamond decomposition (`lines 549–584`) -/

/-- Six-vertex poset underlying Example 3.9 (`main.tex` lines 555–581):
`top` above `midL` and `midR`; `midL` above `botL` and `botM`; and `bot` below all vertices. -/
inductive MixedDiamond6 : Type
  | top | midL | midR | botL | botM | bot
  deriving DecidableEq, Repr

namespace MixedDiamond6

/-- Order relation on `MixedDiamond6`. -/
def le : MixedDiamond6 → MixedDiamond6 → Bool
  | _, .top => true
  | .bot, _ => true
  | .midL, .midL | .midR, .midR | .botL, .botL | .botM, .botM => true
  | .botL, .midL | .botM, .midL => true
  | _, _ => false

/-- Meet operation on `MixedDiamond6`. -/
def inf : MixedDiamond6 → MixedDiamond6 → MixedDiamond6
  | .top, x => x
  | x, .top => x
  | .midL, .midL => .midL
  | .midL, .botL | .botL, .midL => .botL
  | .midL, .botM | .botM, .midL => .botM
  | .midR, .midR => .midR
  | .botL, .botL => .botL
  | .botM, .botM => .botM
  | _, _ => .bot

instance instSemilatticeInf : SemilatticeInf MixedDiamond6 where
  le a b := le a b = true
  le_refl a := by cases a <;> rfl
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide
  inf := inf
  inf_le_left a b := by cases a <;> cases b <;> decide
  inf_le_right a b := by cases a <;> cases b <;> decide
  le_inf a b c := by cases a <;> cases b <;> cases c <;> decide

instance instBoundedOrder : BoundedOrder MixedDiamond6 where
  top := .top
  bot := .bot
  le_top a := by cases a <;> rfl
  bot_le a := by cases a <;> rfl

instance instDecidableLE : DecidableRel (· ≤ · : MixedDiamond6 → MixedDiamond6 → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (le a b = true))

/-- Left-hand directed lattice of rings in Example 3.9 (`main.tex` lines 555–567):
`ℤ` at `.top`, `ℤ × ℤ` at `.midL`, `ℤ` at `.midR`, `ℤ` at `.botL`, `ℝ` at `.botM`, and
`PUnit.{1}` at `.bot`. -/
noncomputable abbrev intRealSystem : DirectedRingLattice.{0, 0} MixedDiamond6 where
  ring
    | .top => ℤ
    | .midL => ℤ × ℤ
    | .midR => ℤ
    | .botL => ℤ
    | .botM => ℝ
    | .bot => PUnit.{1}
  commRing
    | .top => inferInstanceAs (CommRing ℤ)
    | .midL => inferInstanceAs (CommRing (ℤ × ℤ))
    | .midR => inferInstanceAs (CommRing ℤ)
    | .botL => inferInstanceAs (CommRing ℤ)
    | .botM => inferInstanceAs (CommRing ℝ)
    | .bot => inferInstanceAs (CommRing PUnit.{1})
  subsingleton_bot := inferInstanceAs (Subsingleton PUnit.{1})
  nontrivial_of_ne_bot {i} hi := by
    cases i with
    | bot => exact False.elim (hi rfl)
    | top => exact inferInstanceAs (Nontrivial ℤ)
    | midL => exact inferInstanceAs (Nontrivial (ℤ × ℤ))
    | midR => exact inferInstanceAs (Nontrivial ℤ)
    | botL => exact inferInstanceAs (Nontrivial ℤ)
    | botM => exact inferInstanceAs (Nontrivial ℝ)
  hom {j i} hji :=
    match j, i with
    | .top, .top => RingHom.id ℤ
    | .midL, .midL => RingHom.id (ℤ × ℤ)
    | .midR, .midR => RingHom.id ℤ
    | .botL, .botL => RingHom.id ℤ
    | .botM, .botM => RingHom.id ℝ
    | .bot, .bot => RingHom.id PUnit.{1}
    | .midL, .top => Int.castRingHom (ℤ × ℤ)
    | .midR, .top => RingHom.id ℤ
    | .botL, .midL => RingHom.fst ℤ ℤ
    | .botM, .midL => (Int.castRingHom ℝ).comp (RingHom.snd ℤ ℤ)
    | .botL, .top => (RingHom.fst ℤ ℤ).comp (Int.castRingHom (ℤ × ℤ))
    | .botM, .top => ((Int.castRingHom ℝ).comp (RingHom.snd ℤ ℤ)).comp (Int.castRingHom (ℤ × ℤ))
    | .bot, .top => zeroToPUnitHom ℤ
    | .bot, .midL => zeroToPUnitHom (ℤ × ℤ)
    | .bot, .midR => zeroToPUnitHom ℤ
    | .bot, .botL => zeroToPUnitHom ℤ
    | .bot, .botM => zeroToPUnitHom ℝ
    | .top, .midL | .top, .midR | .top, .botL | .top, .botM | .top, .bot
    | .midL, .midR | .midL, .botL | .midL, .botM | .midL, .bot
    | .midR, .midL | .midR, .botL | .midR, .botM | .midR, .bot
    | .botL, .midR | .botL, .botM | .botL, .bot
    | .botM, .midR | .botM, .botL | .botM, .bot => False.elim (by cases hji)
  hom_refl i x := by cases i <;> rfl
  hom_comp {k j i} hkj hji x := by
    cases k <;> cases j <;> cases i <;> first
      | exact absurd hkj (by decide)
      | exact absurd hji (by decide)
      | rfl

/-- Right-hand constant-`ℤ` directed lattice in Example 3.9 (`main.tex` lines 569–581). -/
abbrev intConstantSystem : DirectedRingLattice.{0, 0} MixedDiamond6 :=
  IdemMonoidWithZeroOrder.constDirectedRingLattice ℤ MixedDiamond6

end MixedDiamond6

/-- Left-hand directed lattice `intRealMixedDiamondSystem` of Example 3.9 (`main.tex` line 555). -/
noncomputable abbrev intRealMixedDiamondSystem : DirectedRingLattice.{0, 0} MixedDiamond6 :=
  MixedDiamond6.intRealSystem

/-- Right-hand constant-`ℤ` directed lattice `intRealMixedConstantSystem` of Example 3.9
(`main.tex` line 569). -/
abbrev intRealMixedConstantSystem : DirectedRingLattice.{0, 0} MixedDiamond6 :=
  MixedDiamond6.intConstantSystem

/-- `intRealMixedDiamondSystem.Meadow` is not flasque because `(1, 0) : ℤ × ℤ` does not lie in the
image of `Int.castRingHom (ℤ × ℤ)`. -/
theorem not_isFlasque_intRealMixedDiamondSystem :
    ¬ IsFlasque intRealMixedDiamondSystem.Meadow := by
  intro hF
  rw [isFlasque_iff_surjective_from_top] at hF
  let e : ZeroMul intRealMixedDiamondSystem.Meadow :=
    intRealMixedDiamondSystem.zeroMulOrderIso.symm .midL
  obtain ⟨y, hy⟩ := hF e ⟨⟨.midL, (1, 0)⟩,
    DirectedRingLattice.Meadow.zero_mul_mk (Γ := intRealMixedDiamondSystem) .midL (1, 0)⟩
  have hval := congrArg Fiber.val hy
  have hy_idx : y.val.idx = .top := by
    have h := congrArg DirectedRingLattice.Meadow.idx y.zero_mul_val
    rwa [DirectedRingLattice.Meadow.zero_mul_eq] at h
  rcases y with ⟨⟨i, n⟩, hy0⟩
  dsimp only at hy_idx
  subst hy_idx
  change (⟨.top, n⟩ : intRealMixedDiamondSystem.Meadow) + ⟨.midL, 0⟩ = ⟨.midL, (1, 0)⟩ at hval
  have hsum : (⟨.top, n⟩ : intRealMixedDiamondSystem.Meadow) + ⟨.midL, 0⟩ =
      ⟨.midL, ((n : ℤ), (n : ℤ))⟩ :=
    (DirectedRingLattice.Meadow.ext_hom (rfl : (MixedDiamond6.top ⊓ MixedDiamond6.midL) = .midL)
      (by
        simp only [DirectedRingLattice.Meadow.add_elem, map_zero, add_zero]
        rfl)).symm
  have heq := hsum.symm.trans hval
  injection heq with _ helem
  have h1 : (n : ℤ) = 1 := congrArg Prod.fst helem
  have h0 : (n : ℤ) = 0 := congrArg Prod.snd helem
  rw [h1] at h0
  exact one_ne_zero h0

/-- Formalization note witness (`Example 3.9`, `main.tex` line 550): at `⟨.midL, (1, 2)⟩`, the
unit locus in `MixedDiamond6` is `{.botL, .botM, .bot}`, which has no greatest element because
`.botL ⊔ .botM = .midL`; hence `intRealMixedDiamondSystem.Meadow` is not a common meadow. -/
theorem not_isCommonMeadow_intRealMixedDiamondSystem :
    ¬ PreMeadowWithA.IsCommonMeadow intRealMixedDiamondSystem.Meadow := by
  intro hCM
  rw [intRealMixedDiamondSystem.isCommonMeadow_iff] at hCM
  obtain ⟨m, hm_mem, hm_ge⟩ := hCM .midL ((1 : ℤ), (2 : ℤ))
  have hmem_iff : ∀ j : MixedDiamond6,
      j ∈ intRealMixedDiamondSystem.unitIndices .midL ((1 : ℤ), (2 : ℤ)) ↔
        j = .botL ∨ j = .botM ∨ j = .bot := by
    intro j
    rw [intRealMixedDiamondSystem.mem_unitIndices_iff (i := .midL) (x := ((1 : ℤ), (2 : ℤ)))]
    cases j with
    | top | midR => exact ⟨fun ⟨h, _⟩ ↦ False.elim (by revert h; decide), by simp⟩
    | midL =>
      refine ⟨fun ⟨_, hu⟩ ↦ False.elim ?_, by simp⟩
      have h2 : IsUnit (2 : ℤ) := (Prod.isUnit_iff.mp hu).2
      rcases Int.isUnit_iff.mp h2 with h | h <;> cases h
    | botL => exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨by decide, isUnit_one⟩⟩
    | botM =>
      refine ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ ⟨by decide, ?_⟩⟩
      exact Ne.isUnit (by norm_num : ((2 : ℤ) : ℝ) ≠ 0)
    | bot => exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ ⟨by decide, isUnit_one⟩⟩
  have hbotL : MixedDiamond6.botL ≤ m := hm_ge ((hmem_iff .botL).mpr (Or.inl rfl))
  have hbotM : MixedDiamond6.botM ≤ m := hm_ge ((hmem_iff .botM).mpr (Or.inr (Or.inl rfl)))
  rcases (hmem_iff m).mp hm_mem with rfl | rfl | rfl <;>
    first | (revert hbotL; decide) | (revert hbotM; decide)

/-- The right-hand constant-`ℤ` directed lattice `intRealMixedConstantSystem.Meadow` is flasque. -/
theorem isFlasque_intRealMixedConstantSystem :
    IsFlasque intRealMixedConstantSystem.Meadow := by
  rw [isFlasque_iff_surjective_from_top]
  intro e ⟨⟨i, x⟩, hx⟩
  by_cases hi : i = MixedDiamond6.bot
  · subst hi
    refine ⟨0, Fiber.ext ?_⟩
    change (0 : Fiber intRealMixedConstantSystem.Meadow ⊤).val + e.val = ⟨MixedDiamond6.bot, x⟩
    have he : e.val = ⟨MixedDiamond6.bot, 0⟩ := by
      rw [← hx]
      exact DirectedRingLattice.Meadow.zero_mul_mk (Γ := intRealMixedConstantSystem)
        MixedDiamond6.bot x
    have habf : (abf : intRealMixedConstantSystem.Meadow) = ⟨MixedDiamond6.bot, 0⟩ := rfl
    have hx0 : (⟨MixedDiamond6.bot, x⟩ : intRealMixedConstantSystem.Meadow) =
        ⟨MixedDiamond6.bot, 0⟩ :=
      DirectedRingLattice.Meadow.ext rfl
        (heq_of_eq (@Subsingleton.elim _ intRealMixedConstantSystem.subsingleton_bot x 0))
    rw [he, ← habf, add_abf, habf, hx0]
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have he : e.val = ⟨i, 0⟩ := by
      rw [← hx]
      exact DirectedRingLattice.Meadow.zero_mul_mk (Γ := intRealMixedConstantSystem) i
        (Ideal.Quotient.mk _ r)
    refine ⟨⟨⟨MixedDiamond6.top, Ideal.Quotient.mk _ r⟩,
      DirectedRingLattice.Meadow.zero_mul_mk (Γ := intRealMixedConstantSystem)
        MixedDiamond6.top (Ideal.Quotient.mk _ r)⟩, Fiber.ext ?_⟩
    change (⟨MixedDiamond6.top, Ideal.Quotient.mk _ r⟩ : intRealMixedConstantSystem.Meadow) +
      e.val = ⟨i, Ideal.Quotient.mk _ r⟩
    rw [he]
    refine (DirectedRingLattice.Meadow.ext_hom
      (rfl : (MixedDiamond6.top ⊓ i) = i) ?_).symm
    simp only [DirectedRingLattice.Meadow.add_elem, map_zero, add_zero]
    rfl

/-- `intRealMixedConstantSystem.Meadow` is a common meadow. -/
theorem isCommonMeadow_intRealMixedConstantSystem :
    PreMeadowWithA.IsCommonMeadow intRealMixedConstantSystem.Meadow := by
  rw [intRealMixedConstantSystem.isCommonMeadow_iff]
  intro i x
  by_cases hi : i = MixedDiamond6.bot
  · subst hi
    refine ⟨MixedDiamond6.bot, ?_, fun j hj ↦ ?_⟩
    · rw [intRealMixedConstantSystem.mem_unitIndices_iff]
      exact ⟨le_rfl, @isUnit_of_subsingleton _ _ intRealMixedConstantSystem.subsingleton_bot _⟩
    · rw [intRealMixedConstantSystem.mem_unitIndices_iff] at hj
      exact hj.1
  · by_cases hx : IsUnit x
    · refine ⟨i, ?_, fun j hj ↦ ?_⟩
      · rw [intRealMixedConstantSystem.mem_unitIndices_iff]
        refine ⟨le_rfl, ?_⟩
        rwa [intRealMixedConstantSystem.hom_refl]
      · rw [intRealMixedConstantSystem.mem_unitIndices_iff] at hj
        exact hj.1
    · refine ⟨MixedDiamond6.bot, ?_, fun j hj ↦ ?_⟩
      · rw [intRealMixedConstantSystem.mem_unitIndices_iff]
        exact ⟨bot_le, @isUnit_of_subsingleton _ _ intRealMixedConstantSystem.subsingleton_bot _⟩
      · rw [intRealMixedConstantSystem.mem_unitIndices_iff] at hj
        by_cases hj_bot : j = MixedDiamond6.bot
        · exact hj_bot.le
        · exfalso
          apply hx
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨u, hu_eq⟩ := hj.2
          have hu_eq' :
              (u : intRealMixedConstantSystem.ring j) =
                Ideal.Quotient.mk (IdemMonoidWithZeroOrder.constIdeal ℤ j) r :=
            hu_eq
          obtain ⟨s, hs⟩ :=
            Ideal.Quotient.mk_surjective (u.inv : ℤ ⧸ IdemMonoidWithZeroOrder.constIdeal ℤ j)
          have h1 : Ideal.Quotient.mk (IdemMonoidWithZeroOrder.constIdeal ℤ j) (r * s) = 1 := by
            rw [map_mul, ← hu_eq', hs]
            exact u.val_inv
          have hrs : r * s = 1 :=
            sub_eq_zero.mp (Ideal.Quotient.eq.mp (h1.trans (map_one _).symm) hj_bot)
          exact (isUnit_iff_exists_inv.mpr ⟨s, hrs⟩).map _

/-- Canonical `CommonMeadow` instance on `intRealMixedConstantSystem.Meadow`. -/
noncomputable instance instCommonMeadowIntRealMixedConstantSystem :
    CommonMeadow intRealMixedConstantSystem.Meadow :=
  PreMeadowWithA.IsCommonMeadow.toCommonMeadow isCommonMeadow_intRealMixedConstantSystem

local instance instIsIdempotentZeroMulIntRealMixed :
    IsIdempotentCommMonoidWithZero (ZeroMul intRealMixedDiamondSystem.Meadow) where
  mul_self := ZeroMul.mul_self

local instance instNontrivialFiberTopIntRealMixed :
    Nontrivial (Fiber intRealMixedDiamondSystem.Meadow ⊤) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (by
    have h' := congrArg Fiber.val h
    rw [Fiber.val_zero, Fiber.val_one, ZeroMul.val_top, add_zero] at h'
    exact Option.some.inj (congrArg (fun q : intRealMixedDiamondSystem.Meadow ↦
      (if hq : q.idx = .top then some (cast (congrArg intRealMixedDiamondSystem.ring hq) q.elem : ℤ)
       else none)) h'))⟩⟩

local instance instNontrivialZeroMulIntRealMixed :
    Nontrivial (ZeroMul intRealMixedDiamondSystem.Meadow) :=
  ⟨⟨⊤, ⊥, fun h ↦ by
    have h' := congrArg (fun e : ZeroMul intRealMixedDiamondSystem.Meadow ↦ e.val.idx) h
    cases h'⟩⟩

/-- Canonical ring isomorphism from the top fiber of `intRealMixedDiamondSystem.Meadow` to `ℤ`. -/
noncomputable def intRealMixedETop :
    Fiber intRealMixedDiamondSystem.Meadow ⊤ ≃+* ℤ :=
  (intRealMixedDiamondSystem.fiberRingEquiv .top).trans (RingEquiv.refl ℤ)

/-- Canonical order isomorphism from `ZeroMul intRealMixedDiamondSystem.Meadow` to
`MixedDiamond6`. -/
noncomputable def intRealMixedEZero :
    ZeroMul intRealMixedDiamondSystem.Meadow ≃o MixedDiamond6 :=
  intRealMixedDiamondSystem.zeroMulOrderIso

private theorem bot_meadow_ext' {L : Type*} [SemilatticeInf L] [BoundedOrder L]
    {Γ : DirectedRingLattice L} {q₁ q₂ : Γ.Meadow} (h₁ : q₁.idx = ⊥) (h₂ : q₂.idx = ⊥) :
    q₁ = q₂ := by
  rcases q₁ with ⟨i₁, x₁⟩
  rcases q₂ with ⟨i₂, x₂⟩
  dsimp at h₁ h₂
  subst h₁ h₂
  exact DirectedRingLattice.Meadow.ext rfl (heq_of_eq (Subsingleton.elim _ _))

/-- The monoid-product decomposition `M' = M_0 × (0 · M \ {abf}) ⊔ {abf}` of
`intRealMixedDiamondSystem.Meadow` is pre-meadow isomorphic to the right-hand constant-`ℤ`
directed lattice `intRealMixedConstantSystem.Meadow` (`Example 3.9`, `lines 549–584`). -/
noncomputable def intRealMixedDecompEquivConstantSystem :
    PreMeadowEquiv
      (MonoidProductMeadow (Fiber intRealMixedDiamondSystem.Meadow ⊤)
        (ZeroMul intRealMixedDiamondSystem.Meadow))
      intRealMixedConstantSystem.Meadow where
  toFun z := match z with
    | none => ⟨.bot, 0⟩
    | some p =>
      ⟨intRealMixedEZero p.2.1,
        Ideal.Quotient.mk (IdemMonoidWithZeroOrder.constIdeal ℤ (intRealMixedEZero p.2.1))
          (intRealMixedETop p.1)⟩
  invFun q :=
    if hi : q.idx = ⊥ then none
    else
      let x : ℤ ⧸ IdemMonoidWithZeroOrder.constIdeal ℤ q.idx := q.elem
      let n : ℤ := Quotient.liftOn' x id fun a b hab ↦
        sub_eq_zero.mp
          ((Submodule.quotientRel_def
            (IdemMonoidWithZeroOrder.constIdeal ℤ q.idx)).mp hab hi)
      some (intRealMixedETop.symm n, ⟨intRealMixedEZero.symm q.idx, fun hbot ↦ hi (by
        have h := congrArg intRealMixedEZero hbot
        rw [ZeroMul.zero_eq_bot, map_bot] at h
        simpa only [OrderIso.apply_symm_apply] using h)⟩)
  left_inv z := by
    cases z with
    | none => simp; rfl
    | some p =>
      have hp : intRealMixedEZero p.2.1 ≠ (⊥ : MixedDiamond6) := fun hbot ↦
        p.2.2 (intRealMixedEZero.injective (by simpa [ZeroMul.zero_eq_bot] using hbot))
      simp only [hp, ↓reduceDIte]
      congr 1
      exact Prod.ext (intRealMixedETop.symm_apply_apply p.1)
        (Subtype.ext (intRealMixedEZero.symm_apply_apply p.2.1))
  right_inv := fun ⟨i, x⟩ ↦ by
    by_cases hi : i = ⊥
    · subst hi
      simp only [↓reduceDIte]
      exact bot_meadow_ext' rfl rfl
    · simp only [hi, ↓reduceDIte]
      let x' : ℤ ⧸ IdemMonoidWithZeroOrder.constIdeal ℤ i := x
      rw [DirectedRingLattice.Meadow.ext_iff]
      refine ⟨intRealMixedEZero.apply_symm_apply i, ?_⟩
      dsimp only
      have heq_idx : intRealMixedEZero (intRealMixedEZero.symm i) = i :=
        intRealMixedEZero.apply_symm_apply i
      generalize intRealMixedEZero (intRealMixedEZero.symm i) = j at heq_idx ⊢
      subst heq_idx
      rw [intRealMixedETop.apply_symm_apply]
      refine heq_of_eq ?_
      change Ideal.Quotient.mk (IdemMonoidWithZeroOrder.constIdeal ℤ _)
        (Quotient.liftOn' x' id _) = x'
      exact Quotient.inductionOn' x' fun _ ↦ rfl
  map_zero' := by
    rw [MonoidProductMeadow.zero_def]
    exact DirectedRingLattice.Meadow.ext
      (by change intRealMixedEZero ⊤ = .top; exact map_top intRealMixedEZero)
      (heq_of_eq (by
        change Ideal.Quotient.mk (IdemMonoidWithZeroOrder.constIdeal ℤ (intRealMixedEZero ⊤))
          (intRealMixedETop 0) = 0
        rw [map_zero]; rfl))
  map_one' := by
    rw [MonoidProductMeadow.one_def]
    exact DirectedRingLattice.Meadow.ext
      (by change intRealMixedEZero ⊤ = .top; exact map_top intRealMixedEZero)
      (heq_of_eq (by
        change Ideal.Quotient.mk (IdemMonoidWithZeroOrder.constIdeal ℤ (intRealMixedEZero ⊤))
          (intRealMixedETop 1) = 1
        rw [map_one]; rfl))
  map_add' u v := by
    cases u with
    | none =>
      rw [MonoidProductMeadow.none_add]
      cases v with
      | none => exact bot_meadow_ext' rfl (bot_inf_eq ⊥)
      | some q => exact bot_meadow_ext' rfl (bot_inf_eq _)
    | some p => cases v with
      | none =>
        rw [MonoidProductMeadow.add_none]
        exact bot_meadow_ext' rfl (inf_bot_eq _)
      | some q =>
        by_cases hpq : p.2.1 * q.2.1 = 0
        · have hinf : intRealMixedEZero p.2.1 ⊓ intRealMixedEZero q.2.1 = ⊥ := by
            rw [← intRealMixedEZero.map_inf]
            change intRealMixedEZero (p.2.1 * q.2.1) = ⊥
            rw [hpq, ZeroMul.zero_eq_bot, map_bot]
          have hadd : some p + some q = none :=
            MonoidProductMeadow.some_add_some_of_eq_zero hpq
          rw [hadd]
          exact bot_meadow_ext' rfl hinf
        · have hadd : some p + some q = some (p.1 + q.1, ⟨p.2.1 * q.2.1, hpq⟩) :=
            MonoidProductMeadow.some_add_some_of_ne_zero hpq
          rw [hadd]
          have hinf : intRealMixedEZero (p.2.1 * q.2.1) =
              intRealMixedEZero p.2.1 ⊓ intRealMixedEZero q.2.1 :=
            intRealMixedEZero.map_inf p.2.1 q.2.1
          rw [DirectedRingLattice.Meadow.ext_iff]
          refine ⟨hinf, ?_⟩
          dsimp only
          generalize intRealMixedEZero (p.2.1 * q.2.1) = k at hinf ⊢
          subst hinf
          exact heq_of_eq (congrArg (Ideal.Quotient.mk _) (map_add intRealMixedETop p.1 q.1))
  map_mul' u v := by
    cases u with
    | none =>
      rw [MonoidProductMeadow.none_mul]
      cases v with
      | none => exact bot_meadow_ext' rfl (bot_inf_eq ⊥)
      | some q => exact bot_meadow_ext' rfl (bot_inf_eq _)
    | some p => cases v with
      | none =>
        rw [MonoidProductMeadow.mul_none]
        exact bot_meadow_ext' rfl (inf_bot_eq _)
      | some q =>
        by_cases hpq : p.2.1 * q.2.1 = 0
        · have hinf : intRealMixedEZero p.2.1 ⊓ intRealMixedEZero q.2.1 = ⊥ := by
            rw [← intRealMixedEZero.map_inf]
            change intRealMixedEZero (p.2.1 * q.2.1) = ⊥
            rw [hpq, ZeroMul.zero_eq_bot, map_bot]
          have hmul : some p * some q = none :=
            MonoidProductMeadow.some_mul_some_of_eq_zero hpq
          rw [hmul]
          exact bot_meadow_ext' rfl hinf
        · have hmul : some p * some q = some (p.1 * q.1, ⟨p.2.1 * q.2.1, hpq⟩) :=
            MonoidProductMeadow.some_mul_some_of_ne_zero hpq
          rw [hmul]
          have hinf : intRealMixedEZero (p.2.1 * q.2.1) =
              intRealMixedEZero p.2.1 ⊓ intRealMixedEZero q.2.1 :=
            intRealMixedEZero.map_inf p.2.1 q.2.1
          rw [DirectedRingLattice.Meadow.ext_iff]
          refine ⟨hinf, ?_⟩
          dsimp only
          generalize intRealMixedEZero (p.2.1 * q.2.1) = k at hinf ⊢
          subst hinf
          exact heq_of_eq (congrArg (Ideal.Quotient.mk _) (map_mul intRealMixedETop p.1 q.1))

/-! ### Example 3.11: Quotients of `(ℤ₂ × ℤ₂) × (S \ {abf}) ⊔ {abf}` (`lines 606–618`) -/

/-- Four-element idempotent commutative monoid with zero `S = {0, x, y, abf}` (`Example 3.11`,
`main.tex` line 607), where `.one` is the multiplicative identity (`0` in the paper's additive
notation), `.abf` is the multiplicative zero, `.x` and `.y` are idempotent, and `x * y = abf`. -/
inductive FourElemIdemMonoid : Type
  | one | x | y | abf
  deriving DecidableEq, Repr

namespace FourElemIdemMonoid

/-- Multiplication on `FourElemIdemMonoid`. -/
def mul : FourElemIdemMonoid → FourElemIdemMonoid → FourElemIdemMonoid
  | .one, a => a
  | a, .one => a
  | .x, .x => .x
  | .y, .y => .y
  | _, _ => .abf

instance instCommMonoidWithZero : CommMonoidWithZero FourElemIdemMonoid where
  mul := mul
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one := .one
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  zero := .abf
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl

instance instNontrivial : Nontrivial FourElemIdemMonoid :=
  ⟨⟨.one, .abf, nofun⟩⟩

instance instIsIdempotentCommMonoidWithZero :
    IsIdempotentCommMonoidWithZero FourElemIdemMonoid where
  mul_self a := by cases a <;> rfl

end FourElemIdemMonoid

/-- Ambient common meadow `M = (ℤ₂ × ℤ₂) × (S \ {abf}) ⊔ {abf}` of Example 3.11
(`main.tex` line 607). -/
abbrev Example311AmbientMeadow : Type :=
  MonoidProductMeadow (ZMod 2 × ZMod 2) FourElemIdemMonoid

/-- Four-node Boolean diamond `Bool × Bool` underlying the directed lattice in Example 3.11
(`main.tex` line 608). -/
abbrev BoolDiamond4 : Type := Bool × Bool

/-- Four-node Boolean-diamond directed lattice with `ZMod 2 × ZMod 2` at `(true, true)`,
first coordinate projection `RingHom.fst (ZMod 2) (ZMod 2)` onto `ZMod 2` at both `(true, false)`
and `(false, true)`, and `PUnit.{1}` at `(false, false)`. -/
def fourNodeZmod2Pi1Pi1System : DirectedRingLattice.{0, 0} BoolDiamond4 where
  ring
    | (true, true) => ZMod 2 × ZMod 2
    | (true, false) | (false, true) => ZMod 2
    | (false, false) => PUnit.{1}
  commRing
    | (true, true) => inferInstanceAs (CommRing (ZMod 2 × ZMod 2))
    | (true, false) | (false, true) => inferInstanceAs (CommRing (ZMod 2))
    | (false, false) => inferInstanceAs (CommRing PUnit.{1})
  subsingleton_bot := inferInstanceAs (Subsingleton PUnit.{1})
  nontrivial_of_ne_bot {i} hi := by
    rcases i with ⟨_ | _, _ | _⟩
    · exact False.elim (hi rfl)
    · exact inferInstanceAs (Nontrivial (ZMod 2))
    · exact inferInstanceAs (Nontrivial (ZMod 2))
    · exact inferInstanceAs (Nontrivial (ZMod 2 × ZMod 2))
  hom {j i} hji :=
    match j, i with
    | (true, true), (true, true) => RingHom.id (ZMod 2 × ZMod 2)
    | (true, false), (true, false) => RingHom.id (ZMod 2)
    | (false, true), (false, true) => RingHom.id (ZMod 2)
    | (false, false), (false, false) => RingHom.id PUnit.{1}
    | (true, false), (true, true) => RingHom.fst (ZMod 2) (ZMod 2)
    | (false, true), (true, true) => RingHom.fst (ZMod 2) (ZMod 2)
    | (false, false), (true, true) => zeroToPUnitHom (ZMod 2 × ZMod 2)
    | (false, false), (true, false) => zeroToPUnitHom (ZMod 2)
    | (false, false), (false, true) => zeroToPUnitHom (ZMod 2)
    | (true, true), (true, false) | (true, true), (false, true) | (true, true), (false, false)
    | (true, false), (false, true) | (true, false), (false, false)
    | (false, true), (true, false) | (false, true), (false, false) =>
      False.elim (by revert hji; decide)
  hom_refl i x := by rcases i with ⟨_ | _, _ | _⟩ <;> rfl
  hom_comp {k j i} hkj hji x := by
    rcases k with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
      rcases i with ⟨_ | _, _ | _⟩ <;> first
        | exact False.elim (by revert hkj; decide)
        | exact False.elim (by revert hji; decide)
        | rfl

/-- Four-node Boolean-diamond directed lattice with `ZMod 2 × ZMod 2` at `(true, true)`,
`RingHom.fst (ZMod 2) (ZMod 2)` at `(true, false)`, `RingHom.snd (ZMod 2) (ZMod 2)` at
`(false, true)`, and `PUnit.{1}` at `(false, false)`. -/
def fourNodeZmod2Pi1Pi2System : DirectedRingLattice.{0, 0} BoolDiamond4 where
  ring
    | (true, true) => ZMod 2 × ZMod 2
    | (true, false) | (false, true) => ZMod 2
    | (false, false) => PUnit.{1}
  commRing
    | (true, true) => inferInstanceAs (CommRing (ZMod 2 × ZMod 2))
    | (true, false) | (false, true) => inferInstanceAs (CommRing (ZMod 2))
    | (false, false) => inferInstanceAs (CommRing PUnit.{1})
  subsingleton_bot := inferInstanceAs (Subsingleton PUnit.{1})
  nontrivial_of_ne_bot {i} hi := by
    rcases i with ⟨_ | _, _ | _⟩
    · exact False.elim (hi rfl)
    · exact inferInstanceAs (Nontrivial (ZMod 2))
    · exact inferInstanceAs (Nontrivial (ZMod 2))
    · exact inferInstanceAs (Nontrivial (ZMod 2 × ZMod 2))
  hom {j i} hji :=
    match j, i with
    | (true, true), (true, true) => RingHom.id (ZMod 2 × ZMod 2)
    | (true, false), (true, false) => RingHom.id (ZMod 2)
    | (false, true), (false, true) => RingHom.id (ZMod 2)
    | (false, false), (false, false) => RingHom.id PUnit.{1}
    | (true, false), (true, true) => RingHom.fst (ZMod 2) (ZMod 2)
    | (false, true), (true, true) => RingHom.snd (ZMod 2) (ZMod 2)
    | (false, false), (true, true) => zeroToPUnitHom (ZMod 2 × ZMod 2)
    | (false, false), (true, false) => zeroToPUnitHom (ZMod 2)
    | (false, false), (false, true) => zeroToPUnitHom (ZMod 2)
    | (true, true), (true, false) | (true, true), (false, true) | (true, true), (false, false)
    | (true, false), (false, true) | (true, false), (false, false)
    | (false, true), (true, false) | (false, true), (false, false) =>
      False.elim (by revert hji; decide)
  hom_refl i x := by rcases i with ⟨_ | _, _ | _⟩ <;> rfl
  hom_comp {k j i} hkj hji x := by
    rcases k with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
      rcases i with ⟨_ | _, _ | _⟩ <;> first
        | exact False.elim (by revert hkj; decide)
        | exact False.elim (by revert hji; decide)
        | rfl

/-- Underlying function of `example311HomI` projecting both branches onto the first coordinate. -/
def example311HomIToFun : Example311AmbientMeadow → fourNodeZmod2Pi1Pi1System.Meadow
  | none => ⟨(false, false), PUnit.unit⟩
  | some (v, ⟨.one, _⟩) => ⟨(true, true), v⟩
  | some (v, ⟨.x, _⟩) => ⟨(true, false), v.1⟩
  | some (v, ⟨.y, _⟩) => ⟨(false, true), v.1⟩
  | some (_, ⟨.abf, h⟩) => False.elim (h rfl)

/-- Canonical quotient homomorphism `M → fourNodeZmod2Pi1Pi1System.Meadow` projecting onto the
first coordinate on both branches `x` and `y` (`Example 3.11`, ideal `I`). -/
def example311HomI : PreMeadowHom Example311AmbientMeadow fourNodeZmod2Pi1Pi1System.Meadow where
  toFun := example311HomIToFun
  map_zero' := by simp [example311HomIToFun]; rfl
  map_one' := by simp [example311HomIToFun]; rfl
  map_add' u v := by
    classical
    cases u with
    | none => cases v with
      | none => rfl
      | some q => rcases q with ⟨w, ⟨_ | _ | _ | _, h⟩⟩ <;> first | exact False.elim (h rfl) | rfl
    | some p => cases v with
      | none => rcases p with ⟨w, ⟨_ | _ | _ | _, h⟩⟩ <;> first | exact False.elim (h rfl) | rfl
      | some q =>
        rcases p with ⟨w₁, ⟨a₁, h₁⟩⟩
        rcases q with ⟨w₂, ⟨a₂, h₂⟩⟩
        cases a₁ <;> cases a₂ <;>
          first
            | exact False.elim (h₁ rfl)
            | exact False.elim (h₂ rfl)
            | (by_cases h : (⟨_, h₁⟩ : {a : FourElemIdemMonoid // a ≠ 0}).1 *
                  (⟨_, h₂⟩ : {a : FourElemIdemMonoid // a ≠ 0}).1 = 0
               · rw [MonoidProductMeadow.some_add_some_of_eq_zero h]
                 dsimp only at h
                 first | exact absurd h (by decide) | rfl
               · rw [MonoidProductMeadow.some_add_some_of_ne_zero h]
                 dsimp only at h
                 first | exact False.elim (h rfl) | rfl)
  map_mul' u v := by
    cases u with
    | none => cases v with
      | none => rfl
      | some q => rcases q with ⟨w, ⟨_ | _ | _ | _, h⟩⟩ <;> first | exact False.elim (h rfl) | rfl
    | some p => cases v with
      | none => rcases p with ⟨w, ⟨_ | _ | _ | _, h⟩⟩ <;> first | exact False.elim (h rfl) | rfl
      | some q =>
        rcases p with ⟨w₁, ⟨a₁, h₁⟩⟩
        rcases q with ⟨w₂, ⟨a₂, h₂⟩⟩
        cases a₁ <;> cases a₂ <;>
          first
            | exact False.elim (h₁ rfl)
            | exact False.elim (h₂ rfl)
            | (by_cases h : (⟨_, h₁⟩ : {a : FourElemIdemMonoid // a ≠ 0}).1 *
                  (⟨_, h₂⟩ : {a : FourElemIdemMonoid // a ≠ 0}).1 = 0
               · rw [MonoidProductMeadow.some_mul_some_of_eq_zero h]
                 dsimp only at h
                 first | exact absurd h (by decide) | rfl
               · rw [MonoidProductMeadow.some_mul_some_of_ne_zero h]
                 dsimp only at h
                 first | exact False.elim (h rfl) | rfl)

/-- `example311HomI` is surjective. -/
theorem example311HomI_surjective : Function.Surjective example311HomI := by
  rintro ⟨⟨_ | _, _ | _⟩, val⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some ((val, 0), ⟨.y, nofun⟩), rfl⟩
  · exact ⟨some ((val, 0), ⟨.x, nofun⟩), rfl⟩
  · exact ⟨some (val, ⟨.one, nofun⟩), rfl⟩

/-- `ZeroMul.map example311HomI` is injective. -/
theorem zeroMul_map_example311HomI_injective :
    Function.Injective (ZeroMul.map example311HomI) := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
  have hval := congrArg ZeroMul.val huv
  have hidx := congrArg DirectedRingLattice.Meadow.idx hval
  apply ZeroMul.ext
  cases u with
  | none => cases v with
    | none => rfl
    | some q =>
      rcases q with ⟨_, ⟨_ | _ | _ | _, h2⟩⟩ <;>
        first | exact False.elim (h2 rfl) | cases hidx
  | some p =>
    have hp := MonoidProductMeadow.zero_mul_some (R := ZMod 2 × ZMod 2)
      (S := FourElemIdemMonoid) p.1 p.2
    rw [hu] at hp
    have hp1 : p.1 = 0 := (Prod.mk.inj (Option.some.inj hp)).1
    cases v with
    | none =>
      rcases p with ⟨_, ⟨_ | _ | _ | _, h2⟩⟩ <;>
        first | exact False.elim (h2 rfl) | cases hidx
    | some q =>
      have hq := MonoidProductMeadow.zero_mul_some (R := ZMod 2 × ZMod 2)
        (S := FourElemIdemMonoid) q.1 q.2
      rw [hv] at hq
      have hq1 : q.1 = 0 := (Prod.mk.inj (Option.some.inj hq)).1
      rcases p with ⟨_, ⟨_ | _ | _ | _, h1⟩⟩ <;> rcases q with ⟨_, ⟨_ | _ | _ | _, h2⟩⟩ <;>
        first
          | exact False.elim (h1 rfl)
          | exact False.elim (h2 rfl)
          | (dsimp only at hp1 hq1; subst hp1 hq1; first | rfl | cases hidx)

/-- The ideal `I` of `Example311AmbientMeadow` (`Example 3.11`, `main.tex` line 617), defined as
the restricted kernel of `example311HomI`. -/
noncomputable def example311IdealI : PreMeadow.Ideal Example311AmbientMeadow :=
  example311HomI.rker zeroMul_map_example311HomI_injective
    (example311HomI.map_abf_of_surjective example311HomI_surjective)

/-- Explicit membership characterization of `example311IdealI`:
`{abf, ((0,0), 1), ((0,0), x), ((0,1), x), ((0,0), y), ((0,1), y)}`. -/
theorem mem_example311IdealI_iff (z : Example311AmbientMeadow) :
    z ∈ example311IdealI ↔
      z = none ∨
        ∃ p, z = some p ∧
          ((p.2.1 = .one ∧ p.1 = (0, 0)) ∨
            ((p.2.1 = .x ∨ p.2.1 = .y) ∧ p.1.1 = 0)) := by
  change 0 * example311HomIToFun z = example311HomIToFun z ↔ _
  cases z with
  | none =>
    simp [example311HomIToFun, DirectedRingLattice.Meadow.ext_iff]
    rfl
  | some p =>
    rcases p with ⟨⟨a, b⟩, ⟨_ | _ | _ | _, hs⟩⟩
    · dsimp only [example311HomIToFun]
      rw [DirectedRingLattice.Meadow.zero_mul_eq, DirectedRingLattice.Meadow.ext_iff]
      simp only [true_and, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and, or_false,
        exists_eq_left', false_or]
      change (0 : ZMod 2 × ZMod 2) ≍ (a, b) ↔ _
      rw [heq_iff_eq, Prod.ext_iff]
      exact ⟨fun h ↦ ⟨h.1.symm, h.2.symm⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩⟩
    · dsimp only [example311HomIToFun]
      rw [DirectedRingLattice.Meadow.zero_mul_eq, DirectedRingLattice.Meadow.ext_iff]
      simp only [true_and, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and, or_false,
        exists_eq_left', false_or]
      change (0 : ZMod 2) ≍ a ↔ _
      rw [heq_iff_eq]
      exact eq_comm
    · dsimp only [example311HomIToFun]
      rw [DirectedRingLattice.Meadow.zero_mul_eq, DirectedRingLattice.Meadow.ext_iff]
      simp only [true_and, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and, false_or,
        exists_eq_left']
      change (0 : ZMod 2) ≍ a ↔ _
      rw [heq_iff_eq]
      exact eq_comm
    · exact False.elim (hs rfl)

/-- Pre-meadow isomorphism `example311IdealI.Quotient ≃ₘ fourNodeZmod2Pi1Pi1System.Meadow`. -/
noncomputable def example311QuotientIEquiv :
    PreMeadowEquiv example311IdealI.Quotient fourNodeZmod2Pi1Pi1System.Meadow :=
  example311HomI.quotientRkerEquiv example311HomI_surjective zeroMul_map_example311HomI_injective

/-- `fourNodeZmod2Pi1Pi1System.Meadow` is not a common meadow because the unit locus of `(1, 0)` at
`(true, true)` is `{(true, false), (false, true), (false, false)}`, which has no greatest element
in `Bool × Bool`. -/
theorem not_isCommonMeadow_fourNodeZmod2Pi1Pi1System :
    ¬ PreMeadowWithA.IsCommonMeadow fourNodeZmod2Pi1Pi1System.Meadow := by
  intro hCM
  rw [fourNodeZmod2Pi1Pi1System.isCommonMeadow_iff] at hCM
  obtain ⟨m, hm_mem, hm_ge⟩ := hCM (true, true) ((1 : ZMod 2), (0 : ZMod 2))
  have hmem_iff : ∀ j : BoolDiamond4,
      j ∈ fourNodeZmod2Pi1Pi1System.unitIndices (true, true) ((1 : ZMod 2), (0 : ZMod 2)) ↔
        j = (true, false) ∨ j = (false, true) ∨ j = (false, false) := by
    intro j
    rw [fourNodeZmod2Pi1Pi1System.mem_unitIndices_iff
      (i := (true, true)) (x := ((1 : ZMod 2), (0 : ZMod 2)))]
    rcases j with ⟨_ | _, _ | _⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ ⟨by decide, isUnit_one⟩⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ ⟨by decide, isUnit_one⟩⟩
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨by decide, isUnit_one⟩⟩
    · constructor
      · rintro ⟨_, hu⟩
        have hu' : IsUnit ((1 : ZMod 2), (0 : ZMod 2)) := hu
        revert hu'
        decide
      · rintro (h | h | h) <;> cases h
  have h1 : (true, false) ≤ m := hm_ge ((hmem_iff (true, false)).mpr (Or.inl rfl))
  have h2 : (false, true) ≤ m := hm_ge ((hmem_iff (false, true)).mpr (Or.inr (Or.inl rfl)))
  rcases (hmem_iff m).mp hm_mem with rfl | rfl | rfl <;>
    first | (revert h1; decide) | (revert h2; decide)

/-- The quotient `M / I` in Example 3.11 (`main.tex` line 617) is not a common meadow. -/
theorem not_isCommonMeadow_example311QuotientI :
    ¬ PreMeadowWithA.IsCommonMeadow example311IdealI.Quotient := by
  intro hCM
  apply not_isCommonMeadow_fourNodeZmod2Pi1Pi1System
  let e := example311QuotientIEquiv
  obtain ⟨inv, h1, h2, h3, h4⟩ := hCM
  refine ⟨fun y ↦ e (inv (e.symm y)), fun y ↦ ?_, fun x y ↦ ?_, fun y ↦ ?_, ?_⟩
  · calc y * e (inv (e.symm y)) = e (e.symm y) * e (inv (e.symm y)) := by rw [e.apply_symm_apply]
      _ = e (e.symm y * inv (e.symm y)) := (e.map_mul _ _).symm
      _ = 1 + 0 * e (inv (e.symm y)) := by rw [h1, e.map_add, e.map_one, e.map_zero_mul]
  · change e (inv (e.symm (x * y))) = e (inv (e.symm x)) * e (inv (e.symm y))
    rw [e.symm.map_mul, h2, e.map_mul]
  · change e (inv (e.symm (1 + 0 * y))) = 1 + 0 * y
    rw [e.symm.map_add, e.symm.map_one, e.symm.map_zero_mul, h3, e.map_add, e.map_one,
      e.map_zero_mul, e.apply_symm_apply]
  · change e (inv (e.symm 0)) = abf
    rw [e.symm.map_zero, h4, e.map_abf]

/-- Underlying function of `example311HomJ` projecting `x` onto coordinate 1 and `y` onto 2. -/
def example311HomJToFun : Example311AmbientMeadow → fourNodeZmod2Pi1Pi2System.Meadow
  | none => ⟨(false, false), PUnit.unit⟩
  | some (v, ⟨.one, _⟩) => ⟨(true, true), v⟩
  | some (v, ⟨.x, _⟩) => ⟨(true, false), v.1⟩
  | some (v, ⟨.y, _⟩) => ⟨(false, true), v.2⟩
  | some (_, ⟨.abf, h⟩) => False.elim (h rfl)

/-- Canonical quotient homomorphism `M → fourNodeZmod2Pi1Pi2System.Meadow` projecting onto the
first coordinate on `x` and second coordinate on `y` (`Example 3.11`, ideal `J`). -/
def example311HomJ : PreMeadowHom Example311AmbientMeadow fourNodeZmod2Pi1Pi2System.Meadow where
  toFun := example311HomJToFun
  map_zero' := by simp [example311HomJToFun]; rfl
  map_one' := by simp [example311HomJToFun]; rfl
  map_add' u v := by
    cases u with
    | none => cases v with
      | none => rfl
      | some q => rcases q with ⟨w, ⟨_ | _ | _ | _, h⟩⟩ <;> first | exact False.elim (h rfl) | rfl
    | some p => cases v with
      | none => rcases p with ⟨w, ⟨_ | _ | _ | _, h⟩⟩ <;> first | exact False.elim (h rfl) | rfl
      | some q =>
        rcases p with ⟨w₁, ⟨a₁, h₁⟩⟩
        rcases q with ⟨w₂, ⟨a₂, h₂⟩⟩
        cases a₁ <;> cases a₂ <;>
          first
            | exact False.elim (h₁ rfl)
            | exact False.elim (h₂ rfl)
            | (by_cases h : (⟨_, h₁⟩ : {a : FourElemIdemMonoid // a ≠ 0}).1 *
                  (⟨_, h₂⟩ : {a : FourElemIdemMonoid // a ≠ 0}).1 = 0
               · rw [MonoidProductMeadow.some_add_some_of_eq_zero h]
                 dsimp only at h
                 first | exact absurd h (by decide) | rfl
               · rw [MonoidProductMeadow.some_add_some_of_ne_zero h]
                 dsimp only at h
                 first | exact False.elim (h rfl) | rfl)
  map_mul' u v := by
    cases u with
    | none => cases v with
      | none => rfl
      | some q => rcases q with ⟨w, ⟨_ | _ | _ | _, h⟩⟩ <;> first | exact False.elim (h rfl) | rfl
    | some p => cases v with
      | none => rcases p with ⟨w, ⟨_ | _ | _ | _, h⟩⟩ <;> first | exact False.elim (h rfl) | rfl
      | some q =>
        rcases p with ⟨w₁, ⟨a₁, h₁⟩⟩
        rcases q with ⟨w₂, ⟨a₂, h₂⟩⟩
        cases a₁ <;> cases a₂ <;>
          first
            | exact False.elim (h₁ rfl)
            | exact False.elim (h₂ rfl)
            | (by_cases h : (⟨_, h₁⟩ : {a : FourElemIdemMonoid // a ≠ 0}).1 *
                  (⟨_, h₂⟩ : {a : FourElemIdemMonoid // a ≠ 0}).1 = 0
               · rw [MonoidProductMeadow.some_mul_some_of_eq_zero h]
                 dsimp only at h
                 first | exact absurd h (by decide) | rfl
               · rw [MonoidProductMeadow.some_mul_some_of_ne_zero h]
                 dsimp only at h
                 first | exact False.elim (h rfl) | rfl)

/-- `example311HomJ` is surjective. -/
theorem example311HomJ_surjective : Function.Surjective example311HomJ := by
  rintro ⟨⟨_ | _, _ | _⟩, val⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some ((0, val), ⟨.y, nofun⟩), rfl⟩
  · exact ⟨some ((val, 0), ⟨.x, nofun⟩), rfl⟩
  · exact ⟨some (val, ⟨.one, nofun⟩), rfl⟩

/-- `ZeroMul.map example311HomJ` is injective. -/
theorem zeroMul_map_example311HomJ_injective :
    Function.Injective (ZeroMul.map example311HomJ) := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
  have hval := congrArg ZeroMul.val huv
  have hidx := congrArg DirectedRingLattice.Meadow.idx hval
  apply ZeroMul.ext
  cases u with
  | none => cases v with
    | none => rfl
    | some q =>
      rcases q with ⟨_, ⟨_ | _ | _ | _, h2⟩⟩ <;>
        first | exact False.elim (h2 rfl) | cases hidx
  | some p =>
    have hp := MonoidProductMeadow.zero_mul_some (R := ZMod 2 × ZMod 2)
      (S := FourElemIdemMonoid) p.1 p.2
    rw [hu] at hp
    have hp1 : p.1 = 0 := (Prod.mk.inj (Option.some.inj hp)).1
    cases v with
    | none =>
      rcases p with ⟨_, ⟨_ | _ | _ | _, h2⟩⟩ <;>
        first | exact False.elim (h2 rfl) | cases hidx
    | some q =>
      have hq := MonoidProductMeadow.zero_mul_some (R := ZMod 2 × ZMod 2)
        (S := FourElemIdemMonoid) q.1 q.2
      rw [hv] at hq
      have hq1 : q.1 = 0 := (Prod.mk.inj (Option.some.inj hq)).1
      rcases p with ⟨_, ⟨_ | _ | _ | _, h1⟩⟩ <;> rcases q with ⟨_, ⟨_ | _ | _ | _, h2⟩⟩ <;>
        first
          | exact False.elim (h1 rfl)
          | exact False.elim (h2 rfl)
          | (dsimp only at hp1 hq1; subst hp1 hq1; first | rfl | cases hidx)

/-- The ideal `J` of `Example311AmbientMeadow` (`Example 3.11`, `main.tex` line 617), defined as
the restricted kernel of `example311HomJ`. -/
noncomputable def example311IdealJ : PreMeadow.Ideal Example311AmbientMeadow :=
  example311HomJ.rker zeroMul_map_example311HomJ_injective
    (example311HomJ.map_abf_of_surjective example311HomJ_surjective)

/-- Explicit membership characterization of `example311IdealJ`:
`{abf, ((0,0), 1), ((0,0), x), ((0,1), x), ((0,0), y), ((1,0), y)}`. -/
theorem mem_example311IdealJ_iff (z : Example311AmbientMeadow) :
    z ∈ example311IdealJ ↔
      z = none ∨
        ∃ p, z = some p ∧
          ((p.2.1 = .one ∧ p.1 = (0, 0)) ∨
            (p.2.1 = .x ∧ p.1.1 = 0) ∨
            (p.2.1 = .y ∧ p.1.2 = 0)) := by
  change 0 * example311HomJToFun z = example311HomJToFun z ↔ _
  cases z with
  | none =>
    simp [example311HomJToFun, DirectedRingLattice.Meadow.ext_iff]
    rfl
  | some p =>
    rcases p with ⟨⟨a, b⟩, ⟨_ | _ | _ | _, hs⟩⟩
    · dsimp only [example311HomJToFun]
      rw [DirectedRingLattice.Meadow.zero_mul_eq, DirectedRingLattice.Meadow.ext_iff]
      simp only [true_and, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and, or_false,
        exists_eq_left', false_or]
      change (0 : ZMod 2 × ZMod 2) ≍ (a, b) ↔ _
      rw [heq_iff_eq, Prod.ext_iff]
      exact ⟨fun h ↦ ⟨h.1.symm, h.2.symm⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩⟩
    · dsimp only [example311HomJToFun]
      rw [DirectedRingLattice.Meadow.zero_mul_eq, DirectedRingLattice.Meadow.ext_iff]
      simp only [true_and, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and, or_false,
        exists_eq_left', false_or]
      change (0 : ZMod 2) ≍ a ↔ _
      rw [heq_iff_eq]
      exact eq_comm
    · dsimp only [example311HomJToFun]
      rw [DirectedRingLattice.Meadow.zero_mul_eq, DirectedRingLattice.Meadow.ext_iff]
      simp only [true_and, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and, false_or,
        exists_eq_left']
      change (0 : ZMod 2) ≍ b ↔ _
      rw [heq_iff_eq]
      exact eq_comm
    · exact False.elim (hs rfl)

/-- Pre-meadow isomorphism `example311IdealJ.Quotient ≃ₘ fourNodeZmod2Pi1Pi2System.Meadow`. -/
noncomputable def example311QuotientJEquiv :
    PreMeadowEquiv example311IdealJ.Quotient fourNodeZmod2Pi1Pi2System.Meadow :=
  example311HomJ.quotientRkerEquiv example311HomJ_surjective zeroMul_map_example311HomJ_injective

private lemma zmod2_cases' (a : ZMod 2) : a = 0 ∨ a = 1 := by
  match a with | 0 => exact Or.inl rfl | 1 => exact Or.inr rfl

/-- `fourNodeZmod2Pi1Pi2System.Meadow` is a common meadow because the unit locus of every element
has a greatest element in `Bool × Bool`. -/
theorem isCommonMeadow_fourNodeZmod2Pi1Pi2System :
    PreMeadowWithA.IsCommonMeadow fourNodeZmod2Pi1Pi2System.Meadow := by
  rw [fourNodeZmod2Pi1Pi2System.isCommonMeadow_iff]
  rintro ⟨_ | _, _ | _⟩ x
  · refine ⟨(false, false), ?_, fun j hj ↦ ?_⟩
    · rw [fourNodeZmod2Pi1Pi2System.mem_unitIndices_iff (i := (false, false)) (x := x)]
      exact ⟨le_rfl, isUnit_one⟩
    · rw [fourNodeZmod2Pi1Pi2System.mem_unitIndices_iff (i := (false, false)) (x := x)] at hj
      exact hj.1
  · rcases zmod2_cases' x with rfl | rfl
    · refine ⟨(false, false), ?_, fun j hj ↦ ?_⟩
      · rw [fourNodeZmod2Pi1Pi2System.mem_unitIndices_iff (i := (false, true)) (x := (0 : ZMod 2))]
        exact ⟨by decide, isUnit_one⟩
      · rw [fourNodeZmod2Pi1Pi2System.mem_unitIndices_iff (i := (false, true)) (x := (0 : ZMod 2))]
          at hj
        rcases j with ⟨_ | _, _ | _⟩
        · exact le_rfl
        · simp only [fourNodeZmod2Pi1Pi2System] at hj
          exact absurd hj.2 not_isUnit_zero
        · exact absurd hj.1 (by decide)
        · exact absurd hj.1 (by decide)
    · refine ⟨(false, true), ?_, fun j hj ↦ ?_⟩
      · rw [fourNodeZmod2Pi1Pi2System.mem_unitIndices_iff (i := (false, true)) (x := (1 : ZMod 2))]
        exact ⟨le_rfl, isUnit_one⟩
      · rw [fourNodeZmod2Pi1Pi2System.mem_unitIndices_iff (i := (false, true)) (x := (1 : ZMod 2))]
          at hj
        exact hj.1
  · rcases zmod2_cases' x with rfl | rfl
    · refine ⟨(false, false), ?_, fun j hj ↦ ?_⟩
      · rw [fourNodeZmod2Pi1Pi2System.mem_unitIndices_iff (i := (true, false)) (x := (0 : ZMod 2))]
        exact ⟨by decide, isUnit_one⟩
      · rw [fourNodeZmod2Pi1Pi2System.mem_unitIndices_iff (i := (true, false)) (x := (0 : ZMod 2))]
          at hj
        rcases j with ⟨_ | _, _ | _⟩
        · exact le_rfl
        · exact absurd hj.1 (by decide)
        · simp only [fourNodeZmod2Pi1Pi2System] at hj
          exact absurd hj.2 not_isUnit_zero
        · exact absurd hj.1 (by decide)
    · refine ⟨(true, false), ?_, fun j hj ↦ ?_⟩
      · rw [fourNodeZmod2Pi1Pi2System.mem_unitIndices_iff (i := (true, false)) (x := (1 : ZMod 2))]
        exact ⟨le_rfl, isUnit_one⟩
      · rw [fourNodeZmod2Pi1Pi2System.mem_unitIndices_iff (i := (true, false)) (x := (1 : ZMod 2))]
          at hj
        exact hj.1
  · rcases x with ⟨a, b⟩
    rcases zmod2_cases' a with rfl | rfl <;> rcases zmod2_cases' b with rfl | rfl
    · refine ⟨(false, false), ?_, fun j hj ↦ ?_⟩
      · rw [fourNodeZmod2Pi1Pi2System.mem_unitIndices_iff (i := (true, true))
          (x := ((0 : ZMod 2), (0 : ZMod 2)))]
        exact ⟨by decide, isUnit_one⟩
      · rw [fourNodeZmod2Pi1Pi2System.mem_unitIndices_iff (i := (true, true))
          (x := ((0 : ZMod 2), (0 : ZMod 2)))] at hj
        rcases j with ⟨_ | _, _ | _⟩
        · exact le_rfl
        · simp only [fourNodeZmod2Pi1Pi2System] at hj
          exact absurd hj.2 not_isUnit_zero
        · simp only [fourNodeZmod2Pi1Pi2System] at hj
          exact absurd hj.2 not_isUnit_zero
        · have hu : IsUnit ((0 : ZMod 2), (0 : ZMod 2)) := hj.2
          revert hu; decide
    · refine ⟨(false, true), ?_, fun j hj ↦ ?_⟩
      · rw [fourNodeZmod2Pi1Pi2System.mem_unitIndices_iff (i := (true, true))
          (x := ((0 : ZMod 2), (1 : ZMod 2)))]
        exact ⟨by decide, isUnit_one⟩
      · rw [fourNodeZmod2Pi1Pi2System.mem_unitIndices_iff (i := (true, true))
          (x := ((0 : ZMod 2), (1 : ZMod 2)))] at hj
        rcases j with ⟨_ | _, _ | _⟩
        · decide
        · exact le_rfl
        · simp only [fourNodeZmod2Pi1Pi2System] at hj
          exact absurd hj.2 not_isUnit_zero
        · have hu : IsUnit ((0 : ZMod 2), (1 : ZMod 2)) := hj.2
          revert hu; decide
    · refine ⟨(true, false), ?_, fun j hj ↦ ?_⟩
      · rw [fourNodeZmod2Pi1Pi2System.mem_unitIndices_iff (i := (true, true))
          (x := ((1 : ZMod 2), (0 : ZMod 2)))]
        exact ⟨by decide, isUnit_one⟩
      · rw [fourNodeZmod2Pi1Pi2System.mem_unitIndices_iff (i := (true, true))
          (x := ((1 : ZMod 2), (0 : ZMod 2)))] at hj
        rcases j with ⟨_ | _, _ | _⟩
        · decide
        · simp only [fourNodeZmod2Pi1Pi2System] at hj
          exact absurd hj.2 not_isUnit_zero
        · exact le_rfl
        · have hu : IsUnit ((1 : ZMod 2), (0 : ZMod 2)) := hj.2
          revert hu; decide
    · refine ⟨(true, true), ?_, fun j hj ↦ ?_⟩
      · rw [fourNodeZmod2Pi1Pi2System.mem_unitIndices_iff (i := (true, true))
          (x := ((1 : ZMod 2), (1 : ZMod 2)))]
        exact ⟨le_rfl, isUnit_one⟩
      · rw [fourNodeZmod2Pi1Pi2System.mem_unitIndices_iff (i := (true, true))
          (x := ((1 : ZMod 2), (1 : ZMod 2)))] at hj
        exact hj.1

/-- The quotient `M / J` in Example 3.11 (`main.tex` line 617) is a common meadow. -/
theorem isCommonMeadow_example311QuotientJ :
    PreMeadowWithA.IsCommonMeadow example311IdealJ.Quotient := by
  let e := example311QuotientJEquiv.symm
  obtain ⟨inv, h1, h2, h3, h4⟩ := isCommonMeadow_fourNodeZmod2Pi1Pi2System
  refine ⟨fun y ↦ e (inv (e.symm y)), fun y ↦ ?_, fun x y ↦ ?_, fun y ↦ ?_, ?_⟩
  · calc y * e (inv (e.symm y)) = e (e.symm y) * e (inv (e.symm y)) := by rw [e.apply_symm_apply]
      _ = e (e.symm y * inv (e.symm y)) := (e.map_mul _ _).symm
      _ = 1 + 0 * e (inv (e.symm y)) := by rw [h1, e.map_add, e.map_one, e.map_zero_mul]
  · change e (inv (e.symm (x * y))) = e (inv (e.symm x)) * e (inv (e.symm y))
    rw [e.symm.map_mul, h2, e.map_mul]
  · change e (inv (e.symm (1 + 0 * y))) = 1 + 0 * y
    rw [e.symm.map_add, e.symm.map_one, e.symm.map_zero_mul, h3, e.map_add, e.map_one,
      e.map_zero_mul, e.apply_symm_apply]
  · change e (inv (e.symm 0)) = abf
    rw [e.symm.map_zero, h4, e.map_abf]

end PreMeadow

end Papers.arxiv_2407_08375
