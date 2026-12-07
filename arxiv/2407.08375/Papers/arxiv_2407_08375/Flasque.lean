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

public import PaperLib.Algebra.Meadow.Ideal
public import PaperLib.Algebra.Meadow.Lattice
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Flasque Pre-Meadows, Additive Decomposition, and Top-Fiber Unit Loci

Core algebraic theory of flasque pre-meadows with absorbent element `abf` and flasque common
meadows, following Section 3 of João Dias and Bruno Dinis, *Flasque Meadows* (`arXiv:2407.08375v1`).

A pre-meadow with `abf` is *flasque* (`PreMeadow.IsFlasque P`) if all transition ring
homomorphisms `PreMeadow.transitionMap h : Fiber P e₂ →+* Fiber P e₁` (`e₁ ≤ e₂`) are surjective,
equivalently if every transition map from the top fiber `Fiber P ⊤` (`P_0`) is surjective. Under
flasqueness:
- every fiber `Fiber P e₁` is canonically isomorphic to the quotient of `Fiber P e₂` by the kernel
  of `transitionMap h`, flasqueness is preserved under pre-meadow equivalences and ideal quotients,
  and `RingIdealMeadow R` is flasque for every commutative ring `R`;
- `P` decomposes additively as `P = P_0 + 0 · P`, and whenever `P_0` is a field every non-bottom
  transition map is a ring isomorphism so `P` is a common meadow;
- for every `x = y + 0 * x` with `0 * y = 0`, the unit locus satisfies
  `unitZeros x = {e ∈ unitZeros y | e ≤ zeroMulOf x}`, reducing the common-meadow unit-locus
  criterion on `P` to elements of `P_0`;
- as an application, the non-Artinian countable Boolean product ring `∏_{n ∈ ℕ} ℤ₂` yields a
  flasque common meadow `RingIdealMeadow PreMeadow.CountableBoolRing`.

We also provide the reusable 5-element diamond bounded lattice `PreMeadow.Diamond5` and its
directed ring system constructor `PreMeadow.Diamond5.directedRingLattice` underlying the diamond
examples and counterexamples of Section 3.

## Main declarations
- `PreMeadow.IsFlasque`, `PreMeadow.isFlasque_def`, `PreMeadow.isFlasque_iff`,
  `PreMeadow.IsFlasque.transitionMap_surjective`,
  `PreMeadow.IsFlasque.quotientKerTransitionEquiv`
- `PreMeadowEquiv.isFlasque_iff`, `PreMeadow.Ideal.isFlasque_quotient`,
  `DirectedRingLattice.isFlasque_iff`
- `PreMeadow.Diamond5`, `PreMeadow.Diamond5.directedRingLattice`,
  `PreMeadow.Diamond5.isFlasque_directedRingLattice_iff`
- `RingIdealMeadow.isFlasque`
- `PreMeadow.forall_transitionMap_surjective_iff_from_top`,
  `PreMeadow.isFlasque_iff_surjective_from_top`
- `PreMeadow.IsFlasque.exists_zero_mul_eq_zero_add`,
  `PreMeadow.isFlasque_iff_forall_exists_zero_mul_eq_zero_add`,
  `PreMeadow.IsFlasque.univ_eq_fiberTop_add_zeroMul`,
  `PreMeadow.isFlasque_iff_univ_eq_fiberTop_add_zeroMul`
- `PreMeadow.IsFlasque.bijective_transitionMap_of_isField_fiberTop`,
  `PreMeadow.IsFlasque.transitionRingEquivOfIsFieldFiberTop`,
  `PreMeadow.IsFlasque.isField_fiber_of_isField_fiberTop`,
  `PreMeadow.IsFlasque.isCommonMeadow_of_isField_fiberTop`,
  `PreMeadow.IsFlasque.commonMeadowOfIsFieldFiberTop`
- `PreMeadow.unitZeros_eq_of_eq_add_zero_mul`,
  `PreMeadow.IsFlasque.forall_exists_isGreatest_unitZeros_iff`,
  `PreMeadow.IsFlasque.isCommonMeadow_iff_forall_fiberTop_unitZeros_greatest`
- `PreMeadow.CountableBoolRing`, `PreMeadow.not_isArtinianRing_countableBoolRing`,
  `PreMeadow.complementSeq`, `PreMeadow.isUnit_mk_countableBoolRing_iff`,
  `RingIdealMeadow.isGreatest_unitZeros_mk_bot_countableBoolRing`,
  `RingIdealMeadow.isCommonMeadow_countableBoolRing`,
  `RingIdealMeadow.exists_not_isArtinianRing_isCommonMeadow`

## Source correspondence
`main.tex` (`arXiv:2407.08375v1`, Section 3, lines 367–664):
- Lines 368–372 (flasque pre-meadow definition and quotient-kernel isomorphism):
  `PreMeadow.IsFlasque`, `PreMeadow.IsFlasque.quotientKerTransitionEquiv`.
- Lines 476–482 (Proposition 3.5): `RingIdealMeadow.isFlasque`.
- Lines 493–504 (Proposition 3.6):
  `PreMeadow.forall_transitionMap_surjective_iff_from_top`,
  `PreMeadow.isFlasque_iff_surjective_from_top`.
- Lines 508–515 (Proposition 3.7 and field-fiber corollary):
  `PreMeadow.IsFlasque.exists_zero_mul_eq_zero_add`,
  `PreMeadow.IsFlasque.univ_eq_fiberTop_add_zeroMul`,
  `PreMeadow.IsFlasque.isCommonMeadow_of_isField_fiberTop`.
- Lines 629–634 (Theorem 3.12):
  `PreMeadow.unitZeros_eq_of_eq_add_zero_mul`,
  `PreMeadow.IsFlasque.forall_exists_isGreatest_unitZeros_iff`,
  `PreMeadow.IsFlasque.isCommonMeadow_iff_forall_fiberTop_unitZeros_greatest`.
- Lines 654–663 (non-Artinian common meadow `M(∏_{n ∈ ℕ} ℤ₂)`):
  `PreMeadow.CountableBoolRing`, `PreMeadow.not_isArtinianRing_countableBoolRing`,
  `PreMeadow.complementSeq`, `PreMeadow.isUnit_mk_countableBoolRing_iff`,
  `RingIdealMeadow.isGreatest_unitZeros_mk_bot_countableBoolRing`,
  `RingIdealMeadow.isCommonMeadow_countableBoolRing`,
  `RingIdealMeadow.exists_not_isArtinianRing_isCommonMeadow`.
-/

public section

universe u v

/-! ### Flasque pre-meadows, equivalences, quotients, and directed ring systems -/

namespace Papers.arxiv_2407_08375

open PreMeadow PreMeadowWithA CommonMeadow DirectedRingLattice RingIdealMeadow PreMeadowHom
  PreMeadowEquiv SubPreMeadow

namespace PreMeadow

/-- A pre-meadow `P` with absorbent element `abf` is *flasque* if every transition ring
homomorphism `transitionMap h : Fiber P e₂ →+* Fiber P e₁` (`e₁ ≤ e₂` in `ZeroMul P`) is
surjective. -/
@[expose] def IsFlasque (P : Type u) [PreMeadowWithA P] : Prop :=
  ∀ ⦃e₁ e₂ : ZeroMul P⦄ (h : e₁ ≤ e₂), Function.Surjective (transitionMap h)

/-- Definitional unfolding of `PreMeadow.IsFlasque`. -/
theorem isFlasque_def (P : Type u) [PreMeadowWithA P] :
    IsFlasque P = ∀ ⦃e₁ e₂ : ZeroMul P⦄ (h : e₁ ≤ e₂), Function.Surjective (transitionMap h) :=
  rfl

/-- Logical equivalence unfolding `PreMeadow.IsFlasque`. -/
theorem isFlasque_iff {P : Type u} [PreMeadowWithA P] :
    IsFlasque P ↔ ∀ ⦃e₁ e₂ : ZeroMul P⦄ (h : e₁ ≤ e₂), Function.Surjective (transitionMap h) :=
  Iff.rfl

/-- In a flasque pre-meadow with `abf`, every transition map `transitionMap h` (`e₁ ≤ e₂`) is
surjective. -/
theorem IsFlasque.transitionMap_surjective {P : Type u} [PreMeadowWithA P] (hF : IsFlasque P)
    {e₁ e₂ : ZeroMul P} (h : e₁ ≤ e₂) : Function.Surjective (transitionMap h) :=
  hF h

/-- In a flasque pre-meadow with `abf`, each target fiber `Fiber P e₁` (`e₁ ≤ e₂`) is canonically
ring-isomorphic to the quotient of `Fiber P e₂` by the kernel of `transitionMap h`. -/
@[expose] noncomputable def IsFlasque.quotientKerTransitionEquiv {P : Type u} [PreMeadowWithA P]
    (hF : IsFlasque P) {e₁ e₂ : ZeroMul P} (h : e₁ ≤ e₂) :
    (Fiber P e₂ ⧸ RingHom.ker (transitionMap h)) ≃+* Fiber P e₁ :=
  RingHom.quotientKerEquivOfSurjective (hF.transitionMap_surjective h)

@[simp, grind =]
theorem IsFlasque.quotientKerTransitionEquiv_mk {P : Type u} [PreMeadowWithA P]
    (hF : IsFlasque P) {e₁ e₂ : ZeroMul P} (h : e₁ ≤ e₂) (x : Fiber P e₂) :
    hF.quotientKerTransitionEquiv h
      (_root_.Ideal.Quotient.mk (RingHom.ker (transitionMap h)) x) = transitionMap h x :=
  rfl

/-- Flasqueness transfers forward along any pre-meadow equivalence between pre-meadows with
`abf`. -/
theorem IsFlasque.of_equiv {P : Type u} {Q : Type v} [PreMeadowWithA P] [PreMeadowWithA Q]
    (hF : IsFlasque P) (f : PreMeadowEquiv P Q) : IsFlasque Q := by
  intro d₁ d₂ hd y₁
  let e₁ : ZeroMul P := ZeroMul.map f.symm.toPreMeadowHom d₁
  let e₂ : ZeroMul P := ZeroMul.map f.symm.toPreMeadowHom d₂
  have he : e₁ ≤ e₂ := ZeroMul.monotone_map f.symm.toPreMeadowHom hd
  obtain ⟨x₂, hx₂⟩ := hF.transitionMap_surjective he (Fiber.map f.symm.toPreMeadowHom d₁ y₁)
  refine ⟨⟨f x₂.val, ?_⟩, Fiber.ext ?_⟩
  · rw [← f.map_zero_mul, x₂.zero_mul_val, ZeroMul.val_map, PreMeadowEquiv.coe_toPreMeadowHom,
      f.apply_symm_apply]
  · calc (transitionMap hd ⟨f x₂.val, _⟩).val
        = f x₂.val + d₁.val := rfl
      _ = f x₂.val + f (f.symm d₁.val) := by rw [f.apply_symm_apply]
      _ = f (x₂.val + e₁.val) := (f.map_add x₂.val e₁.val).symm
      _ = f (transitionMap he x₂).val := rfl
      _ = f (f.symm y₁.val) := by rw [hx₂]; rfl
      _ = y₁.val := f.apply_symm_apply y₁.val

end PreMeadow

namespace PreMeadowEquiv

/-- Pre-meadow equivalences preserve flasqueness. -/
theorem isFlasque_iff {P : Type u} {Q : Type v} [PreMeadowWithA P] [PreMeadowWithA Q]
    (f : PreMeadowEquiv P Q) : PreMeadow.IsFlasque P ↔ PreMeadow.IsFlasque Q :=
  ⟨fun h ↦ h.of_equiv f, fun h ↦ h.of_equiv f.symm⟩

end PreMeadowEquiv

namespace PreMeadow.Ideal

/-- Every quotient `I.Quotient` of a flasque pre-meadow `P` by an ideal `I : PreMeadow.Ideal P` is
again flasque. -/
theorem isFlasque_quotient {P : Type u} [PreMeadowWithA P] (hF : IsFlasque P) (I : Ideal P) :
    IsFlasque I.Quotient := by
  intro d₁ d₂ hd
  have hd₁ := I.zeroMulOrderIso.symm_apply_apply d₁
  have hd₂ := I.zeroMulOrderIso.symm_apply_apply d₂
  have he : I.zeroMulOrderIso d₁ ≤ I.zeroMulOrderIso d₂ := I.zeroMulOrderIso.monotone hd
  revert hd
  rw [← hd₁, ← hd₂]
  intro hd'
  exact I.transitionMap_quotient_surjective_of_surjective he (hF.transitionMap_surjective he)

end PreMeadow.Ideal

namespace DirectedRingLattice

/-- The disjoint-union pre-meadow `Γ.Meadow` of a directed ring system `Γ` is flasque if and only
if every transition homomorphism `Γ.hom h` (`j ≤ i`) is surjective. -/
theorem isFlasque_iff {L : Type u} [SemilatticeInf L] [BoundedOrder L]
    (Γ : DirectedRingLattice.{u, v} L) :
    PreMeadow.IsFlasque Γ.Meadow ↔ ∀ ⦃j i : L⦄ (h : j ≤ i), Function.Surjective (Γ.hom h) := by
  rw [PreMeadow.isFlasque_iff]
  refine ⟨fun hF j i h y ↦ ?_, fun hsurj _ _ hle ↦
    Γ.transitionMap_surjective_of_hom_surjective hsurj hle⟩
  have hle : Γ.zeroMulOrderIso.symm j ≤ Γ.zeroMulOrderIso.symm i :=
    Γ.zeroMulOrderIso.symm.monotone h
  obtain ⟨x, hx⟩ := hF hle ((Γ.fiberRingEquiv j).symm y)
  refine ⟨Γ.fiberRingEquiv i x, ?_⟩
  rw [← Γ.fiberRingEquiv_transitionMap h x, hx, RingEquiv.apply_symm_apply]

end DirectedRingLattice

namespace PreMeadow

/-- Flasqueness of `P` agrees with flasqueness of its reconstructed fiber system
`(fiberLattice P).Meadow`. -/
theorem isFlasque_fiberLattice_meadow_iff {P : Type u} [PreMeadowWithA P] :
    IsFlasque (fiberLattice P).Meadow ↔ IsFlasque P :=
  PreMeadowEquiv.isFlasque_iff (meadowEquiv P)

/-! ### Reusable 5-element diamond lattice (`PreMeadow.Diamond5`) -/

/-- The 5-element diamond lattice with Hasse diagram `bot < left, right < mid < top` and
incomparable middle-lower elements `left`, `right` (`left ⊓ right = bot`, `left ⊔ right = mid`),
underlying five-vertex diamond-shaped directed lattices of rings. -/
inductive Diamond5 : Type
  /-- Top vertex `⊤`. -/
  | top
  /-- Coatom vertex below `top` and above `left` and `right`. -/
  | mid
  /-- Left atom vertex between `bot` and `mid`. -/
  | left
  /-- Right atom vertex between `bot` and `mid`. -/
  | right
  /-- Bottom vertex `⊥`. -/
  | bot
  deriving DecidableEq

namespace Diamond5

/-- Finite enumeration of the five elements of `Diamond5`. -/
instance instFintype : Fintype Diamond5 where
  elems := {.top, .mid, .left, .right, .bot}
  complete x := by cases x <;> decide

/-- Partial order predicate on `Diamond5` (`bot < left, right < mid < top`). -/
@[expose] protected def le : Diamond5 → Diamond5 → Prop
  | .bot, _ => True
  | .left, .left | .left, .mid | .left, .top => True
  | .right, .right | .right, .mid | .right, .top => True
  | .mid, .mid | .mid, .top => True
  | .top, .top => True
  | _, _ => False

/-- Join operation on `Diamond5` (`left ⊔ right = mid`). -/
@[expose] protected def sup : Diamond5 → Diamond5 → Diamond5
  | .top, _ => .top
  | .mid, .top => .top
  | .mid, _ => .mid
  | .left, .top => .top
  | .left, .mid | .left, .right => .mid
  | .left, .left | .left, .bot => .left
  | .right, .top => .top
  | .right, .mid | .right, .left => .mid
  | .right, .right | .right, .bot => .right
  | .bot, x => x

/-- Meet operation on `Diamond5` (`left ⊓ right = bot`). -/
@[expose] protected def inf : Diamond5 → Diamond5 → Diamond5
  | .bot, _ => .bot
  | .left, .top | .left, .mid | .left, .left => .left
  | .left, .right | .left, .bot => .bot
  | .right, .top | .right, .mid | .right, .right => .right
  | .right, .left | .right, .bot => .bot
  | .mid, .top | .mid, .mid => .mid
  | .mid, .left => .left
  | .mid, .right => .right
  | .mid, .bot => .bot
  | .top, x => x

/-- Lattice structure on `Diamond5` with `left ⊓ right = bot` and `left ⊔ right = mid`. -/
instance instLattice : Lattice Diamond5 where
  le := Diamond5.le
  le_refl a := by cases a <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> trivial
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> first | rfl | exact False.elim hab | exact False.elim hba
  sup := Diamond5.sup
  le_sup_left a b := by cases a <;> cases b <;> trivial
  le_sup_right a b := by cases a <;> cases b <;> trivial
  sup_le a b c hac hbc := by cases a <;> cases b <;> cases c <;> trivial
  inf := Diamond5.inf
  inf_le_left a b := by cases a <;> cases b <;> trivial
  inf_le_right a b := by cases a <;> cases b <;> trivial
  le_inf a b c hab hac := by cases a <;> cases b <;> cases c <;> trivial

/-- Bounded order structure on `Diamond5` with `⊤ = .top` and `⊥ = .bot`. -/
instance instBoundedOrder : BoundedOrder Diamond5 where
  top := .top
  le_top a := by cases a <;> trivial
  bot := .bot
  bot_le a := by cases a <;> trivial

/-- Decidable `≤` relation on `Diamond5`. -/
instance instDecidableLE : DecidableLE Diamond5 := fun a b ↦ by
  cases a <;> cases b <;>
    first | exact isTrue trivial | exact isFalse (fun h ↦ h)

/-- Decidable `<` relation on `Diamond5`. -/
instance instDecidableLT : DecidableLT Diamond5 := fun a b ↦
  @instDecidableAnd (a ≤ b) (¬ b ≤ a) (instDecidableLE a b)
    (@instDecidableNot (b ≤ a) (instDecidableLE b a))

/-- `Diamond5` is nontrivial (`top ≠ bot`). -/
instance instNontrivial : Nontrivial Diamond5 := ⟨⟨.top, .bot, by decide⟩⟩

@[simp, grind =] theorem top_eq : (⊤ : Diamond5) = .top := rfl
@[simp, grind =] theorem bot_eq : (⊥ : Diamond5) = .bot := rfl

@[simp] theorem bot_le_elem (x : Diamond5) : .bot ≤ x := by cases x <;> trivial
@[simp] theorem le_top_elem (x : Diamond5) : x ≤ .top := by cases x <;> trivial

@[simp] theorem le_bot_iff_eq {x : Diamond5} : x ≤ .bot ↔ x = .bot := by
  cases x <;> decide

@[simp] theorem top_le_iff_eq {x : Diamond5} : .top ≤ x ↔ x = .top := by
  cases x <;> decide

@[simp] theorem mid_le_iff {x : Diamond5} : .mid ≤ x ↔ x = .mid ∨ x = .top := by
  cases x <;> decide

@[simp] theorem left_le_iff {x : Diamond5} : .left ≤ x ↔ x = .left ∨ x = .mid ∨ x = .top := by
  cases x <;> decide

@[simp] theorem right_le_iff {x : Diamond5} : .right ≤ x ↔ x = .right ∨ x = .mid ∨ x = .top := by
  cases x <;> decide

/-- Elements below `.left` in `Diamond5` are `.bot` and `.left`. -/
theorem le_left_iff {x : Diamond5} : x ≤ .left ↔ x = .bot ∨ x = .left := by
  cases x <;> decide

/-- Elements below `.right` in `Diamond5` are `.bot` and `.right`. -/
theorem le_right_iff {x : Diamond5} : x ≤ .right ↔ x = .bot ∨ x = .right := by
  cases x <;> decide

/-- Elements below `.mid` in `Diamond5` are all vertices except `.top`. -/
theorem le_mid_iff {x : Diamond5} : x ≤ .mid ↔ x ≠ .top := by
  cases x <;> decide

/-- Meet with `.bot` on the left in `Diamond5`. -/
@[grind =] theorem bot_inf (x : Diamond5) : .bot ⊓ x = .bot := by cases x <;> rfl
/-- Meet with `.bot` on the right in `Diamond5`. -/
@[grind =] theorem inf_bot (x : Diamond5) : x ⊓ .bot = .bot := by cases x <;> rfl
/-- Meet with `.top` on the left in `Diamond5`. -/
@[grind =] theorem top_inf (x : Diamond5) : .top ⊓ x = x := by cases x <;> rfl
/-- Meet with `.top` on the right in `Diamond5`. -/
@[grind =] theorem inf_top (x : Diamond5) : x ⊓ .top = x := by cases x <;> rfl
@[simp, grind =] theorem mid_inf_left : Diamond5.mid ⊓ .left = .left := rfl
@[simp, grind =] theorem left_inf_mid : Diamond5.left ⊓ .mid = .left := rfl
@[simp, grind =] theorem mid_inf_right : Diamond5.mid ⊓ .right = .right := rfl
@[simp, grind =] theorem right_inf_mid : Diamond5.right ⊓ .mid = .right := rfl
@[simp, grind =] theorem left_inf_right : Diamond5.left ⊓ .right = .bot := rfl
@[simp, grind =] theorem right_inf_left : Diamond5.right ⊓ .left = .bot := rfl

/-- Join with `.bot` on the left in `Diamond5`. -/
@[grind =] theorem bot_sup (x : Diamond5) : .bot ⊔ x = x := by cases x <;> rfl
/-- Join with `.bot` on the right in `Diamond5`. -/
@[grind =] theorem sup_bot (x : Diamond5) : x ⊔ .bot = x := by cases x <;> rfl
/-- Join with `.top` on the left in `Diamond5`. -/
@[grind =] theorem top_sup (x : Diamond5) : .top ⊔ x = .top := by cases x <;> rfl
/-- Join with `.top` on the right in `Diamond5`. -/
@[grind =] theorem sup_top (x : Diamond5) : x ⊔ .top = .top := by cases x <;> rfl
@[simp, grind =] theorem mid_sup_left : Diamond5.mid ⊔ .left = .mid := rfl
@[simp, grind =] theorem left_sup_mid : Diamond5.left ⊔ .mid = .mid := rfl
@[simp, grind =] theorem mid_sup_right : Diamond5.mid ⊔ .right = .mid := rfl
@[simp, grind =] theorem right_sup_mid : Diamond5.right ⊔ .mid = .mid := rfl
@[simp, grind =] theorem left_sup_right : Diamond5.left ⊔ .right = .mid := rfl
@[simp, grind =] theorem right_sup_left : Diamond5.right ⊔ .left = .mid := rfl

section DirectedRingLattice

/-- Unique ring homomorphism into the trivial bottom ring `ULift PUnit`. -/
@[expose] def toBotRingHom (R : Type u) [CommRing R] : R →+* ULift.{u} PUnit where
  toFun _ := ⟨PUnit.unit⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Assembles four nontrivial commutative rings `(Rtop, Rmid, Rleft, Rright)` and three unital ring
homomorphisms `ftop : Rtop →+* Rmid`, `fleft : Rmid →+* Rleft`, `fright : Rmid →+* Rright` (with
`ULift PUnit` at `.bot`) into a `DirectedRingLattice Diamond5`. -/
@[expose] def directedRingLattice {Rtop Rmid Rleft Rright : Type u}
    [CommRing Rtop] [Nontrivial Rtop]
    [CommRing Rmid] [Nontrivial Rmid]
    [CommRing Rleft] [Nontrivial Rleft]
    [CommRing Rright] [Nontrivial Rright]
    (ftop : Rtop →+* Rmid) (fleft : Rmid →+* Rleft) (fright : Rmid →+* Rright) :
    DirectedRingLattice Diamond5 where
  ring
    | .top => Rtop
    | .mid => Rmid
    | .left => Rleft
    | .right => Rright
    | .bot => ULift.{u} PUnit
  commRing
    | .top => inferInstanceAs (CommRing Rtop)
    | .mid => inferInstanceAs (CommRing Rmid)
    | .left => inferInstanceAs (CommRing Rleft)
    | .right => inferInstanceAs (CommRing Rright)
    | .bot => inferInstanceAs (CommRing (ULift.{u} PUnit))
  subsingleton_bot := inferInstanceAs (Subsingleton (ULift.{u} PUnit))
  nontrivial_of_ne_bot {i} hi := by
    cases i with
    | top => exact inferInstanceAs (Nontrivial Rtop)
    | mid => exact inferInstanceAs (Nontrivial Rmid)
    | left => exact inferInstanceAs (Nontrivial Rleft)
    | right => exact inferInstanceAs (Nontrivial Rright)
    | bot => exact False.elim (hi rfl)
  hom {j i} h :=
    match j, i, h with
    | .top, .top, _ => RingHom.id Rtop
    | .mid, .top, _ => ftop
    | .mid, .mid, _ => RingHom.id Rmid
    | .left, .top, _ => fleft.comp ftop
    | .left, .mid, _ => fleft
    | .left, .left, _ => RingHom.id Rleft
    | .right, .top, _ => fright.comp ftop
    | .right, .mid, _ => fright
    | .right, .right, _ => RingHom.id Rright
    | .bot, .top, _ => toBotRingHom Rtop
    | .bot, .mid, _ => toBotRingHom Rmid
    | .bot, .left, _ => toBotRingHom Rleft
    | .bot, .right, _ => toBotRingHom Rright
    | .bot, .bot, _ => toBotRingHom (ULift.{u} PUnit)
  hom_refl i x := by
    cases i with
    | bot => cases x; rfl
    | _ => rfl
  hom_comp {k j i} hkj hji x := by
    cases k <;> cases j <;> cases i <;>
      first | rfl | exact False.elim hkj | exact False.elim hji

variable {Rtop Rmid Rleft Rright : Type u}
  [CommRing Rtop] [Nontrivial Rtop]
  [CommRing Rmid] [Nontrivial Rmid]
  [CommRing Rleft] [Nontrivial Rleft]
  [CommRing Rright] [Nontrivial Rright]
  (ftop : Rtop →+* Rmid) (fleft : Rmid →+* Rleft) (fright : Rmid →+* Rright)

@[simp, grind =] theorem directedRingLattice_ring_top :
    (directedRingLattice ftop fleft fright).ring .top = Rtop := rfl

@[simp, grind =] theorem directedRingLattice_ring_mid :
    (directedRingLattice ftop fleft fright).ring .mid = Rmid := rfl

@[simp, grind =] theorem directedRingLattice_ring_left :
    (directedRingLattice ftop fleft fright).ring .left = Rleft := rfl

@[simp, grind =] theorem directedRingLattice_ring_right :
    (directedRingLattice ftop fleft fright).ring .right = Rright := rfl

@[simp, grind =] theorem directedRingLattice_ring_bot :
    (directedRingLattice ftop fleft fright).ring .bot = ULift.{u} PUnit := rfl

@[simp, grind =] theorem directedRingLattice_hom_mid_top (h : Diamond5.mid ≤ .top) :
    (directedRingLattice ftop fleft fright).hom h = ftop := rfl

@[simp, grind =] theorem directedRingLattice_hom_left_mid (h : Diamond5.left ≤ .mid) :
    (directedRingLattice ftop fleft fright).hom h = fleft := rfl

@[simp, grind =] theorem directedRingLattice_hom_right_mid (h : Diamond5.right ≤ .mid) :
    (directedRingLattice ftop fleft fright).hom h = fright := rfl

@[simp, grind =] theorem directedRingLattice_hom_left_top (h : Diamond5.left ≤ .top) :
    (directedRingLattice ftop fleft fright).hom h = fleft.comp ftop := rfl

@[simp, grind =] theorem directedRingLattice_hom_right_top (h : Diamond5.right ≤ .top) :
    (directedRingLattice ftop fleft fright).hom h = fright.comp ftop := rfl

/-- Transition homomorphisms into `.bot` map every element to `0`. -/
@[grind =] theorem directedRingLattice_hom_bot_apply {i : Diamond5} (h : .bot ≤ i)
    (x : (directedRingLattice ftop fleft fright).ring i) :
    (directedRingLattice ftop fleft fright).hom h x = 0 := by
  cases i <;> rfl

/-- The pre-meadow `(Diamond5.directedRingLattice ftop fleft fright).Meadow` is flasque if and only
if all three structural homomorphisms `ftop`, `fleft`, and `fright` are surjective. -/
@[simp]
theorem isFlasque_directedRingLattice_iff :
    IsFlasque (directedRingLattice ftop fleft fright).Meadow ↔
      Function.Surjective ftop ∧ Function.Surjective fleft ∧ Function.Surjective fright := by
  rw [DirectedRingLattice.isFlasque_iff (directedRingLattice ftop fleft fright)]
  refine ⟨fun h ↦ ⟨h (show Diamond5.mid ≤ .top from trivial),
      h (show Diamond5.left ≤ .mid from trivial),
      h (show Diamond5.right ≤ .mid from trivial)⟩, ?_⟩
  rintro ⟨hftop, hfleft, hfright⟩ j i hij
  cases j <;> cases i <;>
    first
    | exact False.elim hij
    | exact fun y ↦ ⟨y, rfl⟩
    | exact fun ⟨⟨⟩⟩ ↦ ⟨0, rfl⟩
    | exact hftop
    | exact hfleft
    | exact hfright
    | exact hfleft.comp hftop
    | exact hfright.comp hftop

end DirectedRingLattice
end Diamond5
end PreMeadow

/-! ### Flasqueness of ring-ideal meadows -/

namespace RingIdealMeadow

/-- For every commutative ring `R`, the opposite-ideal-lattice pre-meadow `RingIdealMeadow R` is
flasque. -/
theorem isFlasque (R : Type u) [CommRing R] : PreMeadow.IsFlasque (RingIdealMeadow R) :=
  fun _ _ hle ↦ transitionMap_surjective hle

end RingIdealMeadow

/-! ### Top-fiber surjectivity characterization of flasque pre-meadows -/

namespace PreMeadow

/-- In a pre-meadow with `abf`, all transition maps `transitionMap h` (`e₁ ≤ e₂`) are surjective if
and only if all transition maps `transitionMap (le_top : e ≤ ⊤)` from the top fiber `Fiber P ⊤` are
surjective. -/
theorem forall_transitionMap_surjective_iff_from_top {P : Type u} [PreMeadowWithA P] :
    (∀ ⦃e₁ e₂ : ZeroMul P⦄ (h : e₁ ≤ e₂), Function.Surjective (transitionMap h)) ↔
      ∀ e : ZeroMul P, Function.Surjective (transitionMap (le_top : e ≤ ⊤)) := by
  refine ⟨fun h e ↦ h (le_top : e ≤ ⊤), fun htop e₁ e₂ h y ↦ ?_⟩
  obtain ⟨x, hx⟩ := htop e₁ y
  exact ⟨transitionMap (le_top : e₂ ≤ ⊤) x, by rw [transitionMap_apply_apply]; exact hx⟩

/-- A pre-meadow with `abf` is flasque if and only if every transition map from the top fiber
`Fiber P ⊤` (`P_0`) is surjective. -/
theorem isFlasque_iff_surjective_from_top {P : Type u} [PreMeadowWithA P] :
    IsFlasque P ↔ ∀ e : ZeroMul P, Function.Surjective (transitionMap (le_top : e ≤ ⊤)) :=
  isFlasque_iff.trans forall_transitionMap_surjective_iff_from_top

end PreMeadow

namespace DirectedRingLattice

/-- The disjoint-union pre-meadow `Γ.Meadow` of a directed ring system `Γ` is flasque if and only
if every homomorphism `Γ.hom (le_top : i ≤ ⊤)` from the top ring `Γ.ring ⊤` is surjective. -/
theorem isFlasque_iff_surjective_from_top {L : Type u} [SemilatticeInf L] [BoundedOrder L]
    (Γ : DirectedRingLattice.{u, v} L) :
    PreMeadow.IsFlasque Γ.Meadow ↔
      ∀ i : L, Function.Surjective (Γ.hom (le_top : i ≤ ⊤)) := by
  rw [DirectedRingLattice.isFlasque_iff Γ]
  refine ⟨fun h i ↦ h (le_top : i ≤ ⊤), fun htop j i h y ↦ ?_⟩
  obtain ⟨x, hx⟩ := htop j y
  exact ⟨Γ.hom (le_top : i ≤ ⊤) x, by rw [Γ.hom_comp]; exact hx⟩

end DirectedRingLattice

/-! ### Additive decomposition `P = P_0 + 0 · P` and field-at-zero corollary -/

namespace PreMeadow

/-- Every element `x` of a flasque pre-meadow `P` with `abf` decomposes as `x = y + 0 * x` for some
`y : P` in the top fiber (`0 * y = 0`). -/
theorem IsFlasque.exists_zero_mul_eq_zero_add {P : Type u} [PreMeadowWithA P]
    (hF : IsFlasque P) (x : P) : ∃ y : P, 0 * y = 0 ∧ x = y + 0 * x := by
  obtain ⟨y, hy⟩ := hF.transitionMap_surjective (le_top : zeroMulOf x ≤ ⊤) (fiberOf x)
  refine ⟨y.val, ?_, ?_⟩
  · rw [y.zero_mul_val, ZeroMul.val_top]
  · have hv := congrArg Fiber.val hy
    rwa [val_transitionMap, val_zeroMulOf, val_fiberOf, eq_comm] at hv

/-- A pre-meadow `P` with `abf` in which every `x : P` decomposes as `y + 0 * x` with `0 * y = 0`
is flasque. -/
theorem isFlasque_of_forall_exists_zero_mul_eq_zero_add {P : Type u} [PreMeadowWithA P]
    (h : ∀ x : P, ∃ y : P, 0 * y = 0 ∧ x = y + 0 * x) : IsFlasque P := by
  rw [isFlasque_iff_surjective_from_top]
  intro e x
  obtain ⟨y, hy0, hxy⟩ := h x.val
  refine ⟨⟨y, by rw [hy0, ZeroMul.val_top]⟩, Fiber.ext ?_⟩
  rw [val_transitionMap, ← x.zero_mul_val, ← hxy]

/-- Elementwise additive decomposition characterization of flasqueness: `P` is flasque if and only
if every `x : P` can be written as `y + 0 * x` with `0 * y = 0`. -/
theorem isFlasque_iff_forall_exists_zero_mul_eq_zero_add {P : Type u} [PreMeadowWithA P] :
    IsFlasque P ↔ ∀ x : P, ∃ y : P, 0 * y = 0 ∧ x = y + 0 * x :=
  ⟨fun hF ↦ hF.exists_zero_mul_eq_zero_add, isFlasque_of_forall_exists_zero_mul_eq_zero_add⟩

section PointwiseDecomposition
open scoped Pointwise

/-- Every flasque pre-meadow `P` with `abf` decomposes additively as `P = P_0 + 0 · P`. -/
theorem IsFlasque.univ_eq_fiberTop_add_zeroMul {P : Type u} [PreMeadowWithA P]
    (hF : IsFlasque P) :
    (Set.univ : Set P) = {x : P | 0 * x = 0} + Set.range ((0 : P) * ·) := by
  refine Set.Subset.antisymm (fun x _ ↦ ?_) (Set.subset_univ _)
  obtain ⟨y, hy0, hxy⟩ := hF.exists_zero_mul_eq_zero_add x
  exact Set.mem_add.mpr ⟨y, hy0, 0 * x, ⟨x, rfl⟩, hxy.symm⟩

/-- Pointwise set-sum characterization of flasqueness: `P` is flasque if and only if
`P = P_0 + 0 · P`. -/
theorem isFlasque_iff_univ_eq_fiberTop_add_zeroMul {P : Type u} [PreMeadowWithA P] :
    IsFlasque P ↔ (Set.univ : Set P) = {x : P | 0 * x = 0} + Set.range ((0 : P) * ·) := by
  refine ⟨fun hF ↦ hF.univ_eq_fiberTop_add_zeroMul, fun h ↦ ?_⟩
  refine isFlasque_of_forall_exists_zero_mul_eq_zero_add fun x ↦ ?_
  have hx_mem : x ∈ ({y : P | 0 * y = 0} : Set P) + Set.range ((0 : P) * ·) := by
    rw [← h]; exact Set.mem_univ x
  obtain ⟨y, hy0, _, ⟨z, rfl⟩, hsum⟩ := Set.mem_add.mp hx_mem
  have hy0' : 0 * y = 0 := hy0
  have hz : 0 * z = 0 * x := by
    calc 0 * z = 0 * (0 * z) := (zero_mul_zero_mul z).symm
      _ = 0 * y * (0 * z) := by rw [hy0', zero_mul_zero_mul]
      _ = 0 * (y + 0 * z) := (zero_mul_add y (0 * z)).symm
      _ = 0 * x := by rw [hsum]
  exact ⟨y, hy0', by rw [← hz, hsum]⟩

end PointwiseDecomposition

section FieldAtZero
variable {P : Type u} [PreMeadowWithA P]

/-- In a flasque pre-meadow `P` with `abf` whose top fiber `Fiber P ⊤` is a field, the transition
map `transitionMap (le_top : e ≤ ⊤)` onto every non-bottom fiber `Fiber P e` (`e ≠ ⊥`) is
bijective. -/
theorem IsFlasque.bijective_transitionMap_of_isField_fiberTop (hF : IsFlasque P)
    (hField : IsField (Fiber P ⊤)) {e : ZeroMul P} (he : e ≠ ⊥) :
    Function.Bijective (transitionMap (le_top : e ≤ ⊤)) := by
  refine ⟨fun x y hxy ↦ ?_, hF.transitionMap_surjective (le_top : e ≤ ⊤)⟩
  have _ : Nontrivial (Fiber P e) := nontrivial_fiber_of_ne_bot he
  by_contra hne
  obtain ⟨u, hu⟩ := hField.mul_inv_cancel (sub_ne_zero.mpr hne)
  have hsub : transitionMap (le_top : e ≤ ⊤) (x - y) = 0 := by rw [_root_.map_sub, hxy, sub_self]
  have h01 : (0 : Fiber P e) = 1 := by
    calc (0 : Fiber P e) = 0 * transitionMap (le_top : e ≤ ⊤) u := (zero_mul _).symm
      _ = transitionMap (le_top : e ≤ ⊤) ((x - y) * u) := by rw [← hsub, ← _root_.map_mul]
      _ = 1 := by rw [hu, _root_.map_one]
  exact zero_ne_one h01

/-- Canonical ring isomorphism `Fiber P ⊤ ≃+* Fiber P e` (`e ≠ ⊥`) induced by `transitionMap` when
`P` is flasque and `Fiber P ⊤` is a field. -/
@[expose] noncomputable def IsFlasque.transitionRingEquivOfIsFieldFiberTop (hF : IsFlasque P)
    (hField : IsField (Fiber P ⊤)) {e : ZeroMul P} (he : e ≠ ⊥) :
    Fiber P ⊤ ≃+* Fiber P e :=
  RingEquiv.ofBijective (transitionMap (le_top : e ≤ ⊤))
    (hF.bijective_transitionMap_of_isField_fiberTop hField he)

@[simp, grind =]
theorem IsFlasque.transitionRingEquivOfIsFieldFiberTop_apply (hF : IsFlasque P)
    (hField : IsField (Fiber P ⊤)) {e : ZeroMul P} (he : e ≠ ⊥) (x : Fiber P ⊤) :
    hF.transitionRingEquivOfIsFieldFiberTop hField he x = transitionMap (le_top : e ≤ ⊤) x :=
  rfl

/-- In a flasque pre-meadow `P` with `abf` whose top fiber `Fiber P ⊤` is a field, every non-bottom
transition map `transitionMap h : Fiber P e₂ →+* Fiber P e₁` (`e₁ ≤ e₂`, `e₁ ≠ ⊥`) is bijective. -/
theorem IsFlasque.bijective_transitionMap_of_ne_bot (hF : IsFlasque P)
    (hField : IsField (Fiber P ⊤)) {e₁ e₂ : ZeroMul P} (h : e₁ ≤ e₂) (he₁ : e₁ ≠ ⊥) :
    Function.Bijective (transitionMap h) := by
  have he₂ : e₂ ≠ ⊥ := fun hbot ↦ he₁ (le_bot_iff.mp (hbot ▸ h))
  have hb₁ := hF.bijective_transitionMap_of_isField_fiberTop hField he₁
  have hb₂ := hF.bijective_transitionMap_of_isField_fiberTop hField he₂
  refine ⟨fun x y hxy ↦ ?_, hF.transitionMap_surjective h⟩
  obtain ⟨x₀, rfl⟩ := hb₂.2 x
  obtain ⟨y₀, rfl⟩ := hb₂.2 y
  rw [transitionMap_apply_apply, transitionMap_apply_apply] at hxy
  rw [hb₁.1 hxy]

/-- Ring isomorphism `Fiber P e₂ ≃+* Fiber P e₁` (`e₁ ≤ e₂`, `e₁ ≠ ⊥`) induced by `transitionMap h`
when `P` is flasque and `Fiber P ⊤` is a field. -/
noncomputable def IsFlasque.transitionRingEquivOfNeBot (hF : IsFlasque P)
    (hField : IsField (Fiber P ⊤)) {e₁ e₂ : ZeroMul P} (h : e₁ ≤ e₂) (he₁ : e₁ ≠ ⊥) :
    Fiber P e₂ ≃+* Fiber P e₁ :=
  RingEquiv.ofBijective (transitionMap h) (hF.bijective_transitionMap_of_ne_bot hField h he₁)

/-- In a flasque pre-meadow `P` with `abf` whose top fiber `Fiber P ⊤` is a field, every non-bottom
fiber `Fiber P e` (`e ≠ ⊥`) is a field. -/
theorem IsFlasque.isField_fiber_of_isField_fiberTop (hF : IsFlasque P)
    (hField : IsField (Fiber P ⊤)) {e : ZeroMul P} (he : e ≠ ⊥) :
    IsField (Fiber P e) := by
  let eqv := hF.transitionRingEquivOfIsFieldFiberTop hField he
  exact
    { exists_pair_ne := by
        obtain ⟨x, y, hxy⟩ := hField.exists_pair_ne
        exact ⟨eqv x, eqv y, fun h_eq ↦ hxy (eqv.injective h_eq)⟩
      mul_comm := CommRing.mul_comm
      mul_inv_cancel := fun {a} ha ↦ by
        have ha' : eqv.symm a ≠ 0 := fun h0 ↦ ha (by
          rw [← eqv.apply_symm_apply a, h0, _root_.map_zero])
        obtain ⟨b, hb⟩ := hField.mul_inv_cancel ha'
        refine ⟨eqv b, ?_⟩
        calc a * eqv b = eqv (eqv.symm a) * eqv b := by rw [eqv.apply_symm_apply]
          _ = eqv (eqv.symm a * b) := (_root_.map_mul eqv _ _).symm
          _ = 1 := by rw [hb, _root_.map_one] }

/-- Canonical `CommonMeadow` structure on a flasque pre-meadow `P` with `abf` whose top fiber
`Fiber P ⊤` is a field. -/
@[instance_reducible]
noncomputable def IsFlasque.commonMeadowOfIsFieldFiberTop (hF : IsFlasque P)
    (hField : IsField (Fiber P ⊤)) : CommonMeadow P :=
  CommonMeadow.ofIsFieldFiber fun _ he ↦ hF.isField_fiber_of_isField_fiberTop hField he

/-- Every flasque pre-meadow `P` with `abf` whose top fiber `Fiber P ⊤` (`P_0`) is a field is a
common meadow. -/
theorem IsFlasque.isCommonMeadow_of_isField_fiberTop (hF : IsFlasque P)
    (hField : IsField (Fiber P ⊤)) : PreMeadowWithA.IsCommonMeadow P :=
  PreMeadowWithA.isCommonMeadow_of_isField_fiber fun _ he ↦
    hF.isField_fiber_of_isField_fiberTop hField he

end FieldAtZero

/-! ### Top-fiber unit-locus characterization of flasque common meadows -/

/-- If `y : P` lies in the top fiber (`0 * y = 0`) and `x = y + 0 * x`, then the unit locus of `x`
consists precisely of those elements of `unitZeros y` lying below `zeroMulOf x`. -/
theorem unitZeros_eq_of_eq_add_zero_mul {P : Type u} [PreMeadow P] {x y : P}
    (hy : 0 * y = 0) (hx : x = y + 0 * x) :
    unitZeros x = {e ∈ unitZeros y | e ≤ zeroMulOf x} := by
  have hy_top : zeroMulOf y = ⊤ := ZeroMul.ext (by rw [val_zeroMulOf, hy, ZeroMul.val_top])
  ext e
  have htr : ∀ (hle : e ≤ zeroMulOf x) (hle_y : e ≤ zeroMulOf y),
      transitionMap hle (fiberOf x) = transitionMap hle_y (fiberOf y) := fun hle hle_y ↦ by
    apply Fiber.ext
    rw [val_transitionMap, val_fiberOf, val_transitionMap, val_fiberOf]
    calc x + e.val = y + (0 * x + e.val) := by rw [hx, add_assoc, ← hx]
      _ = y + ((zeroMulOf x).val + e.val) := rfl
      _ = y + e.val := by rw [add_comm (zeroMulOf x).val e.val, ZeroMul.le_iff_add_eq.mp hle]
  refine ⟨fun ⟨hle, hu⟩ ↦ ⟨⟨hy_top ▸ le_top, ?_⟩, hle⟩,
    fun ⟨⟨hle_y, hu⟩, hle⟩ ↦ ⟨hle, ?_⟩⟩
  · rwa [← htr hle (hy_top ▸ le_top)]
  · rwa [htr hle hle_y]

/-- If `0 * y = 0`, `x = y + 0 * x`, and `m` is the greatest element of `unitZeros y`, then
`m ⊓ zeroMulOf x` is the greatest element of `unitZeros x`. -/
theorem isGreatest_unitZeros_inf_zeroMulOf {P : Type u} [PreMeadow P] {x y : P}
    {m : ZeroMul P} (hy : 0 * y = 0) (hx : x = y + 0 * x)
    (hm : IsGreatest (unitZeros y) m) :
    IsGreatest (unitZeros x) (m ⊓ zeroMulOf x) := by
  have heq : unitZeros x = Set.Iic (m ⊓ zeroMulOf x) := by
    ext e
    rw [unitZeros_eq_of_eq_add_zero_mul hy hx, unitZeros_eq_Iic_of_isGreatest hm]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ le_inf h₁ h₂, fun h ↦
      ⟨Set.mem_Iic.mpr (h.trans inf_le_left), h.trans inf_le_right⟩⟩
  rw [heq]
  exact isGreatest_Iic

/-- In a flasque pre-meadow `P` with `abf`, every `unitZeros x` (`x : P`) has a greatest element if
and only if `unitZeros y.val` has a greatest element for every `y : Fiber P ⊤` in the top fiber. -/
theorem IsFlasque.forall_exists_isGreatest_unitZeros_iff {P : Type u} [PreMeadowWithA P]
    (hF : IsFlasque P) :
    (∀ x : P, ∃ m : ZeroMul P, IsGreatest (unitZeros x) m) ↔
      ∀ y : Fiber P ⊤, ∃ m : ZeroMul P, IsGreatest (unitZeros y.val) m := by
  refine ⟨fun h y ↦ h y.val, fun h x ↦ ?_⟩
  obtain ⟨y, hy0, hx⟩ := hF.exists_zero_mul_eq_zero_add x
  obtain ⟨m, hm⟩ := h ⟨y, by rw [hy0, ZeroMul.val_top]⟩
  exact ⟨m ⊓ zeroMulOf x, isGreatest_unitZeros_inf_zeroMulOf hy0 hx hm⟩

/-- Unbundled top-fiber version of `IsFlasque.forall_exists_isGreatest_unitZeros_iff` quantifying
over `y : P` with `0 * y = 0`. -/
theorem IsFlasque.forall_exists_isGreatest_unitZeros_iff_zero_mul_eq_zero
    {P : Type u} [PreMeadowWithA P] (hF : IsFlasque P) :
    (∀ x : P, ∃ m : ZeroMul P, IsGreatest (unitZeros x) m) ↔
      ∀ y : P, 0 * y = 0 → ∃ m : ZeroMul P, IsGreatest (unitZeros y) m := by
  rw [hF.forall_exists_isGreatest_unitZeros_iff]
  exact ⟨fun h y hy ↦ h ⟨y, by rw [hy, ZeroMul.val_top]⟩,
    fun h y ↦ h y.val (by rw [y.zero_mul_val, ZeroMul.val_top])⟩

/-- A flasque pre-meadow `P` with `abf` admits a common meadow structure if and only if for every
element `y : Fiber P ⊤` of the top fiber `P_0`, the unit locus `unitZeros y.val` has a greatest
element in `ZeroMul P`. -/
theorem IsFlasque.isCommonMeadow_iff_forall_fiberTop_unitZeros_greatest
    {P : Type u} [PreMeadowWithA P] (hF : IsFlasque P) :
    PreMeadowWithA.IsCommonMeadow P ↔
      ∀ y : Fiber P ⊤, ∃ m : ZeroMul P, IsGreatest (unitZeros y.val) m :=
  PreMeadowWithA.isCommonMeadow_iff_forall_exists_isGreatest_unitZeros.trans
    hF.forall_exists_isGreatest_unitZeros_iff

end PreMeadow

namespace DirectedRingLattice

/-- When `Γ.Meadow` is flasque, `Γ.Meadow` admits a common meadow structure if and only if for
every `x : Γ.ring ⊤` in the top ring, `Γ.unitIndices ⊤ x` has a greatest element in `L`. -/
theorem isCommonMeadow_iff_top_of_isFlasque {L : Type u} [SemilatticeInf L] [BoundedOrder L]
    (Γ : DirectedRingLattice.{u, v} L) (hF : PreMeadow.IsFlasque Γ.Meadow) :
    PreMeadowWithA.IsCommonMeadow Γ.Meadow ↔
      ∀ x : Γ.ring ⊤, ∃ m : L, IsGreatest (Γ.unitIndices ⊤ x) m := by
  rw [hF.isCommonMeadow_iff_forall_fiberTop_unitZeros_greatest]
  refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · let y : PreMeadow.Fiber Γ.Meadow ⊤ :=
      ⟨⟨⊤, x⟩, by rw [Meadow.zero_mul_mk, PreMeadow.ZeroMul.val_top]; rfl⟩
    obtain ⟨e, he⟩ := h y
    refine ⟨Γ.zeroMulOrderIso e, (Γ.mem_unitZeros_mk_iff ⊤ x e).mp he.1, fun j hj ↦ ?_⟩
    rw [← Γ.zeroMulOrderIso.symm.map_rel_iff, OrderIso.symm_apply_apply]
    exact he.2 ((Γ.zeroMulOrderIso_symm_mem_unitZeros_iff).mpr hj)
  · have hidx : y.val.idx = ⊤ := by
      have h0 := congrArg Meadow.idx y.zero_mul_val
      rwa [Meadow.mul_idx, Meadow.zero_idx, top_inf_eq, PreMeadow.ZeroMul.val_top,
        Meadow.zero_idx] at h0
    let r : Γ.ring ⊤ := Γ.hom hidx.ge y.val.elem
    have hy_val : y.val = ⟨⊤, r⟩ :=
      Meadow.ext_hom hidx (by rw [hom_comp, hom_self])
    obtain ⟨m, hm⟩ := h r
    rw [hy_val]
    refine ⟨Γ.zeroMulOrderIso.symm m, (Γ.zeroMulOrderIso_symm_mem_unitZeros_iff).mpr hm.1,
      fun e he ↦ ?_⟩
    rw [← Γ.zeroMulOrderIso.map_rel_iff, OrderIso.apply_symm_apply]
    exact hm.2 ((Γ.mem_unitZeros_mk_iff ⊤ r e).mp he)

end DirectedRingLattice

/-! ### Non-Artinian common meadow `RingIdealMeadow (ℕ → ZMod 2)` -/

namespace PreMeadow

/-- The countable direct product ring `∏_{n ∈ ℕ} ℤ₂` (`ℕ → ZMod 2`), providing a non-Artinian
commutative ring whose ring-ideal meadow `RingIdealMeadow CountableBoolRing` is a flasque common
meadow. -/
abbrev CountableBoolRing : Type := ℕ → ZMod 2

/-- Ideal of sequences in `CountableBoolRing` vanishing on `{0, …, k - 1}`. -/
private def prefixVanishingIdeal (k : ℕ) : _root_.Ideal CountableBoolRing where
  carrier := {f : CountableBoolRing | ∀ j < k, f j = 0}
  add_mem' {a b} ha hb j hj := by
    change a j + b j = 0
    rw [ha j hj, hb j hj, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c {f} hf j hj := by
    change c j * f j = 0
    rw [hf j hj, mul_zero]

private lemma prefixVanishingIdeal_strictAnti (k : ℕ) :
    prefixVanishingIdeal (k + 1) < prefixVanishingIdeal k := by
  refine lt_of_le_not_ge (fun f hf j hj ↦ hf j (Nat.lt_succ_of_lt hj)) fun hle ↦ ?_
  let g : CountableBoolRing := fun j ↦ if j = k then 1 else 0
  have hg_mem : g ∈ prefixVanishingIdeal k := fun j hj ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt hj)
  have hg_succ : g ∈ prefixVanishingIdeal (k + 1) := hle hg_mem
  have hgk : g k = 0 := hg_succ k (Nat.lt_succ_self k)
  have hgk1 : g k = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have h10 : (1 : ZMod 2) = 0 := hgk1.symm.trans hgk
  exact absurd h10 (by decide)

/-- The countable product ring `CountableBoolRing = ℕ → ZMod 2` is not Artinian, witnessed by the
strictly descending chain of ideals `I_k = {f | ∀ j < k, f j = 0}`. -/
theorem not_isArtinianRing_countableBoolRing : ¬ IsArtinianRing CountableBoolRing := by
  intro _
  let S : Set (_root_.Ideal CountableBoolRing) := Set.range prefixVanishingIdeal
  have hs : S.Nonempty := ⟨prefixVanishingIdeal 0, 0, rfl⟩
  obtain ⟨k, hk⟩ := wellFounded_lt.min_mem S hs
  have hlt : prefixVanishingIdeal (k + 1) < wellFounded_lt.min S hs :=
    hk ▸ prefixVanishingIdeal_strictAnti k
  exact wellFounded_lt.not_lt_min S ⟨k + 1, rfl⟩ hlt

/-- Indicator-complement sequence `b` of `a : CountableBoolRing`, defined coordinatewise by
`b n = 0` if `a n ≠ 0` and `b n = 1` if `a n = 0`. -/
@[expose] def complementSeq (a : CountableBoolRing) : CountableBoolRing :=
  fun n ↦ if a n ≠ 0 then 0 else 1

/-- Definitional unfolding of `PreMeadow.complementSeq`. -/
theorem complementSeq_def (a : CountableBoolRing) :
    complementSeq a = fun n ↦ if a n ≠ 0 then 0 else 1 :=
  rfl

@[simp, grind =]
theorem complementSeq_apply (a : CountableBoolRing) (n : ℕ) :
    complementSeq a n = if a n ≠ 0 then 0 else 1 :=
  rfl

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  match z with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

/-- Every sequence `a : CountableBoolRing` and its indicator complement sum to `1`. -/
@[simp]
theorem add_complementSeq (a : CountableBoolRing) : a + complementSeq a = 1 := by
  funext n
  change a n + complementSeq a n = 1
  rcases zmod2_eq_zero_or_one (a n) with h | h <;> rw [complementSeq_apply, h] <;> decide

/-- Every sequence `a : CountableBoolRing` is orthogonal (`a * complementSeq a = 0`) to its
indicator complement. -/
@[simp]
theorem mul_complementSeq (a : CountableBoolRing) : a * complementSeq a = 0 := by
  funext n
  change a n * complementSeq a n = 0
  rcases zmod2_eq_zero_or_one (a n) with h | h <;> rw [complementSeq_apply, h] <;> decide

/-- For any ideal `I` of `CountableBoolRing` and sequence `a : CountableBoolRing`, the coset
`a + I` is invertible in `CountableBoolRing ⧸ I` if and only if `complementSeq a ∈ I`. -/
theorem isUnit_mk_countableBoolRing_iff (I : _root_.Ideal CountableBoolRing)
    (a : CountableBoolRing) :
    IsUnit (_root_.Ideal.Quotient.mk I a) ↔ complementSeq a ∈ I := by
  constructor
  · intro hu
    obtain ⟨u_bar, hu_eq⟩ := hu.exists_right_inv
    obtain ⟨u, rfl⟩ := _root_.Ideal.Quotient.mk_surjective u_bar
    have hcomm : complementSeq a * (a * u) = (a * complementSeq a) * u := by
      rw [← mul_assoc, mul_comm (complementSeq a) a]
    have h0 : _root_.Ideal.Quotient.mk I (complementSeq a) = 0 := by
      calc _root_.Ideal.Quotient.mk I (complementSeq a)
          = _root_.Ideal.Quotient.mk I (complementSeq a) *
              (_root_.Ideal.Quotient.mk I a * _root_.Ideal.Quotient.mk I u) := by
                rw [hu_eq, mul_one]
        _ = _root_.Ideal.Quotient.mk I (complementSeq a * (a * u)) := by
                rw [← _root_.map_mul, ← _root_.map_mul]
        _ = _root_.Ideal.Quotient.mk I ((a * complementSeq a) * u) := by rw [hcomm]
        _ = 0 := by rw [mul_complementSeq, zero_mul, _root_.map_zero]
    exact _root_.Ideal.Quotient.eq_zero_iff_mem.mp h0
  · intro hb
    have hb0 : _root_.Ideal.Quotient.mk I (complementSeq a) = 0 :=
      _root_.Ideal.Quotient.eq_zero_iff_mem.mpr hb
    have ha1 : _root_.Ideal.Quotient.mk I a = 1 := by
      calc _root_.Ideal.Quotient.mk I a
          = _root_.Ideal.Quotient.mk I a + _root_.Ideal.Quotient.mk I (complementSeq a) := by
              rw [hb0, add_zero]
        _ = _root_.Ideal.Quotient.mk I (a + complementSeq a) := (_root_.map_add _ _ _).symm
        _ = 1 := by rw [add_complementSeq, _root_.map_one]
    rw [ha1]
    exact isUnit_one

end PreMeadow

namespace RingIdealMeadow

/-- Every element of the top fiber `Fiber (RingIdealMeadow R) ⊤` arises as
`RingIdealMeadow.mk ⊥ (Ideal.Quotient.mk ⊥ r)` for some `r : R`. -/
theorem exists_mk_bot_of_mem_fiberTop {R : Type u} [CommRing R]
    (y : PreMeadow.Fiber (RingIdealMeadow R) ⊤) :
    ∃ r : R, y.val = mk ⊥ (_root_.Ideal.Quotient.mk ⊥ r) := by
  have hidx : y.val.idx = OrderDual.toDual (⊥ : _root_.Ideal R) := by
    have h := congrArg DirectedRingLattice.Meadow.idx y.zero_mul_val
    rwa [DirectedRingLattice.Meadow.mul_idx, DirectedRingLattice.Meadow.zero_idx, top_inf_eq,
      PreMeadow.ZeroMul.val_top, DirectedRingLattice.Meadow.zero_idx] at h
  obtain ⟨r, hr⟩ := _root_.Ideal.Quotient.mk_surjective
    ((DirectedRingLattice.ofRingIdeals R).hom hidx.ge y.val.elem)
  have hmk : y.val = ⟨OrderDual.toDual (⊥ : _root_.Ideal R), _root_.Ideal.Quotient.mk ⊥ r⟩ :=
    DirectedRingLattice.Meadow.ext_hom hidx (by
      change y.val.elem = (DirectedRingLattice.ofRingIdeals R).hom hidx.le
        (_root_.Ideal.Quotient.mk (OrderDual.ofDual (OrderDual.toDual ⊥)) r)
      rw [hr, DirectedRingLattice.hom_comp, DirectedRingLattice.hom_self])
  exact ⟨r, hmk⟩

/-- In `RingIdealMeadow PreMeadow.CountableBoolRing`, the unit locus of a top-fiber element
`RingIdealMeadow.mk ⊥ (Ideal.Quotient.mk ⊥ a)` has greatest element corresponding to the principal
ideal `Ideal.span {PreMeadow.complementSeq a}`. -/
theorem isGreatest_unitZeros_mk_bot_countableBoolRing (a : PreMeadow.CountableBoolRing) :
    IsGreatest
      (PreMeadow.unitZeros (mk (⊥ : _root_.Ideal PreMeadow.CountableBoolRing)
        (_root_.Ideal.Quotient.mk ⊥ a)))
      ((zeroMulOrderIso PreMeadow.CountableBoolRing).symm
        (OrderDual.toDual (_root_.Ideal.span {PreMeadow.complementSeq a}))) := by
  let Γ := DirectedRingLattice.ofRingIdeals PreMeadow.CountableBoolRing
  let q₀ : Γ.ring (OrderDual.toDual ⊥) :=
    _root_.Ideal.Quotient.mk (OrderDual.ofDual (OrderDual.toDual ⊥)) a
  let J₀ : _root_.Ideal PreMeadow.CountableBoolRing :=
    _root_.Ideal.span {PreMeadow.complementSeq a}
  have hmem_iff : ∀ I : _root_.Ideal PreMeadow.CountableBoolRing,
      OrderDual.toDual I ∈ Γ.unitIndices (OrderDual.toDual ⊥) q₀ ↔ J₀ ≤ I := fun I ↦ by
    refine (Γ.mem_unitIndices_iff).trans ⟨fun ⟨_, hu⟩ ↦ ?_,
      fun hle ↦ ⟨OrderDual.toDual_le_toDual.mpr bot_le, ?_⟩⟩
    · have hu' : IsUnit (_root_.Ideal.Quotient.mk I a) := hu
      exact (_root_.Ideal.span_singleton_le_iff_mem I).mpr
        ((PreMeadow.isUnit_mk_countableBoolRing_iff I a).mp hu')
    · change IsUnit (_root_.Ideal.Quotient.mk I a)
      exact (PreMeadow.isUnit_mk_countableBoolRing_iff I a).mpr
        (hle (_root_.Ideal.mem_span_singleton_self (PreMeadow.complementSeq a)))
  refine ⟨?_, fun e he ↦ ?_⟩
  · exact (Γ.zeroMulOrderIso_symm_mem_unitZeros_iff
      (i := OrderDual.toDual ⊥) (x := q₀)).mpr ((hmem_iff J₀).mpr le_rfl)
  · have he_idx : Γ.zeroMulOrderIso e ∈ Γ.unitIndices (OrderDual.toDual ⊥) q₀ :=
      (Γ.mem_unitZeros_mk_iff (OrderDual.toDual ⊥) q₀ e).mp he
    have hle : J₀ ≤ OrderDual.ofDual (Γ.zeroMulOrderIso e) := (hmem_iff _).mp he_idx
    have hod : Γ.zeroMulOrderIso e ≤ OrderDual.toDual J₀ := OrderDual.ofDual_le_ofDual.mp hle
    exact (Γ.zeroMulOrderIso.map_rel_iff (a := e)
      (b := (zeroMulOrderIso PreMeadow.CountableBoolRing).symm (OrderDual.toDual J₀))).mp
      (by
        change Γ.zeroMulOrderIso e ≤
          Γ.zeroMulOrderIso (Γ.zeroMulOrderIso.symm (OrderDual.toDual J₀))
        rwa [OrderIso.apply_symm_apply])

/-- The ring-ideal pre-meadow `RingIdealMeadow PreMeadow.CountableBoolRing` of `∏_{n ∈ ℕ} ℤ₂` is a
common meadow, proved via its flasqueness and the top-fiber unit-locus reduction. -/
theorem isCommonMeadow_countableBoolRing :
    PreMeadowWithA.IsCommonMeadow (RingIdealMeadow PreMeadow.CountableBoolRing) := by
  rw [(isFlasque PreMeadow.CountableBoolRing).isCommonMeadow_iff_forall_fiberTop_unitZeros_greatest]
  intro y
  obtain ⟨a, ha⟩ := exists_mk_bot_of_mem_fiberTop y
  rw [ha]
  exact ⟨_, isGreatest_unitZeros_mk_bot_countableBoolRing a⟩

/-- Canonical `CommonMeadow` structure on `RingIdealMeadow PreMeadow.CountableBoolRing`. -/
@[instance_reducible]
noncomputable def commonMeadowCountableBoolRing :
    CommonMeadow (RingIdealMeadow PreMeadow.CountableBoolRing) :=
  PreMeadowWithA.IsCommonMeadow.toCommonMeadow isCommonMeadow_countableBoolRing

/-- There exists a non-Artinian commutative ring `R` whose ring-ideal pre-meadow
`RingIdealMeadow R` is a flasque common meadow. -/
theorem exists_not_isArtinianRing_isCommonMeadow :
    ∃ (R : Type) (_ : CommRing R),
      ¬ IsArtinianRing R ∧ PreMeadow.IsFlasque (RingIdealMeadow R) ∧
        PreMeadowWithA.IsCommonMeadow (RingIdealMeadow R) :=
  ⟨PreMeadow.CountableBoolRing, inferInstance,
    PreMeadow.not_isArtinianRing_countableBoolRing,
    isFlasque PreMeadow.CountableBoolRing,
    isCommonMeadow_countableBoolRing⟩

end RingIdealMeadow

end Papers.arxiv_2407_08375
