module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean B Nganou, "MV-frames",
   arXiv:2405.03604, https://arxiv.org/abs/2405.03604. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.LatticeGroup.Product
public import PaperLib.Algebra.PseudoMVAlgebra.Representation.Reflection
public import Papers.arxiv_2405_03604.Coherent
public import Papers.arxiv_2405_03604.Defs
public import Papers.arxiv_2405_03604.LUFrameEquiv

import Mathlib.Tactic.Linarith
import TauCeti.Order.CompactlyGenerated

/-!
# Algebraic `ℓu`-Frames and Their Characterizations (`arXiv:2405.03604`, Section 4.4)

This module formalizes Section 4.4 of Jean B. Nganou, *"MV-frames"* (`arXiv:2405.03604`,
lines 379–398) under standard Lean axioms, strictly inside `namespace Papers.arxiv_2405_03604`.

## Main declarations (`main.tex`, lines 379–398)

1. **Categorical isomorphism bridges (`MVEquiv`, `MVFrameObj`, and `LUFrame`)**:
   - `mvFrameIsoOfMVEquiv`, `mvEquivOfMVFrameIso`, `luFrameIsoOfGammaMVEquiv`,
     `gammaMVEquivOfLUFrameIso`, `luFrameIsoOrderIso`, `luFrameIso_isCompactLU_iff`,
     `luFrameIso_isAlgebraicLU_iff`, and `luFrameIso_isPosAlgebraicLU_iff`.
2. **Bounded-product and finite-product integer `ℓu`-frames**:
   - `boundedIntPiLUFrame` on `AddSubgroup.boundedPi (fun x : X ↦ (n x : ℤ) + 1)` with strong
     order unit `AddSubgroup.boundedPiUnit`, `coe_sSup_boundedIntPiLUFrame`, and
     `gammaBoundedIntPiMVEquiv` identifying `Γ(boundedIntPiLUFrame n)` with
     `∀ x : X, FinLukChain (n x)` via `UnitIntervalPseudoMV.boundedPiEquiv` and `iccEquiv`.
   - `intPiLUFrame` on `X → ℤ` for `[Finite X]` with strong order unit `fun x ↦ (n x : ℤ) + 1`
     via `Order.IsStrongOrderUnit.pi_of_finite`, and `intPiIsoBoundedIntPi` exhibiting
     `intPiLUFrame n ≅ boundedIntPiLUFrame n` in `LUFrame`.
3. **Compact elements and unit-interval algebraicity**:
   - `isCompactLU_boundedIntPiLUFrame_iff`, `setOf_isCompactLU_boundedIntPiLUFrame`, and
     `isCompactLU_intPiLUFrame`, characterizing `k(boundedIntPiLUFrame n)` as the finite-support
     direct sum `{g | {x : X | g.1 x ≠ 0}.Finite}`.
   - `isCompactlyGenerated_gammaObj_of_isPosAlgebraicLU` and
     `isCompactlyGenerated_gammaObj_of_isAlgebraicLU`, proving that `Γ(G, u)` is an algebraic
     MV-frame whenever `G` is positive-algebraic or algebraic (using positive-part truncation
     `(a ⊔ 0) ⊓ u` to handle negative compact elements `a ≤ x`).
4. **Sharp characterizations of algebraic `ℓu`-frames and infinite-index counterexamples**:
   - `not_isStrongOrderUnit_intPi_nat` and `not_isStrongOrderUnit_intPi_of_infinite`: for
     infinite `X`, `(n x + 1)_{x ∈ X}` fails the strong-unit axiom on the full product `ℤ^X`.
   - `not_isAlgebraicLU_boundedIntPiLUFrame_nat` and
     `not_isAlgebraicLU_boundedIntPiLUFrame_of_infinite`: for infinite `X`, the bounded product
     `boundedIntPiLUFrame n` fails literal `IsAlgebraicLU` at `g = -u` because no finite-support
     element lies below `-u`.
   - `isAlgebraicLU_iff_exists_finite_intPiIso`: an `ℓu`-frame `G` satisfies literal
     `IsAlgebraicLU` if and only if `G ≅ intPiLUFrame n` for some finite type `X` and `n : X → ℕ`.
   - `isPosAlgebraicLU_iff_isCompactlyGenerated_gammaObj` and
     `isPosAlgebraicLU_iff_exists_boundedIntPiIso`: an `ℓu`-frame `G` satisfies positive-cone
     algebraicity `IsPosAlgebraicLU` if and only if `Γ(G, u)` is algebraic, if and only if
     `G ≅ boundedIntPiLUFrame n` for some arbitrary index type `X` and `n : X → ℕ`.
-/

public section

namespace Papers.arxiv_2405_03604

universe u

open MVAlgebra CategoryTheory

/-! ### 1. Categorical Isomorphism Bridges Between `MVEquiv`, `MVFrameObj`, and `LUFrame` -/

/-- Any `MVEquiv` between the underlying carriers of two `MVFrameObj`s upgrades to a categorical
isomorphism in `MVFrameObj`, since `MVEquiv.orderIso` preserves arbitrary suprema. -/
noncomputable def mvFrameIsoOfMVEquiv {A B : MVFrameObj.{u}}
    (e : MVEquiv A.carrier B.carrier) : A ≅ B where
  hom :=
    { toMVHom := e.toMVHom
      map_sSup' S := by
        change e.orderIso (sSup S) = sSup (e.orderIso '' S)
        rw [e.orderIso.map_sSup, sSup_image] }
  inv :=
    { toMVHom := e.symm.toMVHom
      map_sSup' S := by
        change e.symm.orderIso (sSup S) = sSup (e.symm.orderIso '' S)
        rw [e.symm.orderIso.map_sSup, sSup_image] }
  hom_inv_id := by
    apply MVFrameHom.ext; apply MVHom.ext; intro x
    rw [mvFrameCategory_comp_apply, mvFrameCategory_id_apply]
    exact e.symm_apply_apply x
  inv_hom_id := by
    apply MVFrameHom.ext; apply MVHom.ext; intro y
    rw [mvFrameCategory_comp_apply, mvFrameCategory_id_apply]
    exact e.apply_symm_apply y

@[simp] theorem mvFrameIsoOfMVEquiv_hom_apply {A B : MVFrameObj.{u}}
    (e : MVEquiv A.carrier B.carrier) (x : A.carrier) :
    (mvFrameIsoOfMVEquiv e).hom.toMVHom x = e x := by rfl

@[simp] theorem mvFrameIsoOfMVEquiv_inv_apply {A B : MVFrameObj.{u}}
    (e : MVEquiv A.carrier B.carrier) (y : B.carrier) :
    (mvFrameIsoOfMVEquiv e).inv.toMVHom y = e.symm y := by rfl

/-- Underlying `MVEquiv` extracted from a categorical isomorphism in `MVFrameObj`. -/
noncomputable def mvEquivOfMVFrameIso {A B : MVFrameObj.{u}} (i : A ≅ B) :
    MVEquiv A.carrier B.carrier where
  toEquiv :=
    { toFun := i.hom.toMVHom
      invFun := i.inv.toMVHom
      left_inv x := by
        have h := congrArg (fun f : A ⟶ A ↦ f.toMVHom x) i.hom_inv_id
        rwa [mvFrameCategory_comp_apply, mvFrameCategory_id_apply] at h
      right_inv y := by
        have h := congrArg (fun f : B ⟶ B ↦ f.toMVHom y) i.inv_hom_id
        rwa [mvFrameCategory_comp_apply, mvFrameCategory_id_apply] at h }
  map_mvZero' := i.hom.toMVHom.map_mvZero
  map_mvNeg' := i.hom.toMVHom.map_mvNeg
  map_mvAdd' := i.hom.toMVHom.map_mvAdd

@[simp] theorem mvEquivOfMVFrameIso_apply {A B : MVFrameObj.{u}}
    (i : A ≅ B) (x : A.carrier) :
    mvEquivOfMVFrameIso i x = i.hom.toMVHom x := by rfl

@[simp] theorem mvEquivOfMVFrameIso_symm_apply {A B : MVFrameObj.{u}}
    (i : A ≅ B) (y : B.carrier) :
    (mvEquivOfMVFrameIso i).symm y = i.inv.toMVHom y := by rfl

/-- Any `MVEquiv` between the unit-interval MV-frames `Γ(G)` and `Γ(H)` lifts via `phiFunctor`
and `unitIso` to a categorical isomorphism `G ≅ H` in `LUFrame`. -/
noncomputable def luFrameIsoOfGammaMVEquiv {G H : LUFrame.{u}}
    (e : MVEquiv (gammaObj G).carrier (gammaObj H).carrier) : G ≅ H :=
  unitIso.app G ≪≫ phiFunctor.mapIso (mvFrameIsoOfMVEquiv e) ≪≫ (unitIso.app H).symm

/-- Any categorical isomorphism `G ≅ H` in `LUFrame` restricts via `gammaFunctor` to an `MVEquiv`
between `(gammaObj G).carrier` and `(gammaObj H).carrier`. -/
noncomputable def gammaMVEquivOfLUFrameIso {G H : LUFrame.{u}} (i : G ≅ H) :
    MVEquiv (gammaObj G).carrier (gammaObj H).carrier :=
  mvEquivOfMVFrameIso (gammaFunctor.mapIso i)

@[simp] theorem gammaMVEquivOfLUFrameIso_apply {G H : LUFrame.{u}}
    (i : G ≅ H) (x : (gammaObj G).carrier) :
    gammaMVEquivOfLUFrameIso i x = gammaMap i.hom x := by rfl

/-- Order isomorphism between underlying carriers induced by a categorical isomorphism in
`LUFrame`. -/
noncomputable def luFrameIsoOrderIso {G H : LUFrame.{u}} (i : G ≅ H) :
    G.carrier ≃o H.carrier where
  toEquiv :=
    { toFun := i.hom.toUnitalHom
      invFun := i.inv.toUnitalHom
      left_inv x := by
        have h := congrArg (fun f : G ⟶ G ↦ f.toUnitalHom x) i.hom_inv_id
        rwa [luFrameCategory_comp_apply, luFrameCategory_id_apply] at h
      right_inv y := by
        have h := congrArg (fun f : H ⟶ H ↦ f.toUnitalHom y) i.inv_hom_id
        rwa [luFrameCategory_comp_apply, luFrameCategory_id_apply] at h }
  map_rel_iff' {x y} := by
    refine ⟨fun h ↦ ?_, fun h ↦ OrderHomClass.mono i.hom.toUnitalHom h⟩
    have h' : i.inv.toUnitalHom (i.hom.toUnitalHom x) ≤
        i.inv.toUnitalHom (i.hom.toUnitalHom y) := OrderHomClass.mono i.inv.toUnitalHom h
    have hx : i.inv.toUnitalHom (i.hom.toUnitalHom x) = x := by
      have h0 := congrArg (fun f : G ⟶ G ↦ f.toUnitalHom x) i.hom_inv_id
      rwa [luFrameCategory_comp_apply, luFrameCategory_id_apply] at h0
    have hy : i.inv.toUnitalHom (i.hom.toUnitalHom y) = y := by
      have h0 := congrArg (fun f : G ⟶ G ↦ f.toUnitalHom y) i.hom_inv_id
      rwa [luFrameCategory_comp_apply, luFrameCategory_id_apply] at h0
    rwa [hx, hy] at h'

@[simp] theorem luFrameIsoOrderIso_apply {G H : LUFrame.{u}} (i : G ≅ H) (x : G.carrier) :
    luFrameIsoOrderIso i x = i.hom.toUnitalHom x := by rfl

@[simp] theorem luFrameIsoOrderIso_symm_apply {G H : LUFrame.{u}} (i : G ≅ H) (y : H.carrier) :
    (luFrameIsoOrderIso i).symm y = i.inv.toUnitalHom y := by rfl

/-- Categorical isomorphisms in `LUFrame` preserve and reflect `IsCompactLU`. -/
theorem luFrameIso_isCompactLU_iff {G H : LUFrame.{u}} (i : G ≅ H) (g : G.carrier) :
    IsCompactLU H (i.hom.toUnitalHom g) ↔ IsCompactLU G g := by
  let e : (gammaObj G).carrier ≃o (gammaObj H).carrier :=
    (gammaMVEquivOfLUFrameIso i).orderIso
  let aG : (gammaObj G).carrier :=
    ⟨|g| ⊓ G.unit, le_inf (abs_nonneg g) G.unit_nonneg, inf_le_right⟩
  let aH : (gammaObj H).carrier :=
    ⟨|i.hom.toUnitalHom g| ⊓ H.unit,
      le_inf (abs_nonneg (i.hom.toUnitalHom g)) H.unit_nonneg, inf_le_right⟩
  have heq : e aG = aH := by
    apply Subtype.ext
    have hval : Subtype.val (e aG) = i.hom.toUnitalHom (Subtype.val aG) := by
      rw [MVEquiv.orderIso_apply, gammaMVEquivOfLUFrameIso_apply]
      exact coe_gammaMap_apply i.hom aG
    rw [hval]
    change i.hom.toUnitalHom (|g| ⊓ G.unit) = |i.hom.toUnitalHom g| ⊓ H.unit
    rw [map_inf, LatticeHomClass.map_abs, i.hom.toUnitalHom.map_unit]
  rw [isCompactLU_iff, isCompactLU_iff]
  change IsCompactElement aH ↔ IsCompactElement aG
  rw [← heq]
  exact ⟨fun h ↦ by simpa using e.symm.isCompactElement h, fun h ↦ e.isCompactElement h⟩

private lemma luFrameIso_isAlgebraicLU {G H : LUFrame.{u}} (i : G ≅ H) (hG : IsAlgebraicLU G) :
    IsAlgebraicLU H := by
  rw [isAlgebraicLU_iff] at hG ⊢
  intro y
  let o := luFrameIsoOrderIso i
  have hlub := hG (o.symm y)
  refine ⟨fun b hb ↦ hb.2, fun u hu ↦ ?_⟩
  have hle : o.symm y ≤ o.symm u := by
    refine hlub.2 fun a ha ↦ o.le_symm_apply.mpr ?_
    apply hu
    refine ⟨?_, o.le_symm_apply.mp ha.2⟩
    exact (luFrameIso_isCompactLU_iff i a).mpr ha.1
  simpa using o.monotone hle

/-- Categorical isomorphisms in `LUFrame` preserve and reflect `IsAlgebraicLU`. -/
theorem luFrameIso_isAlgebraicLU_iff {G H : LUFrame.{u}} (i : G ≅ H) :
    IsAlgebraicLU G ↔ IsAlgebraicLU H :=
  ⟨luFrameIso_isAlgebraicLU i, luFrameIso_isAlgebraicLU i.symm⟩

private lemma luFrameIso_isPosAlgebraicLU {G H : LUFrame.{u}} (i : G ≅ H)
    (hG : IsPosAlgebraicLU G) : IsPosAlgebraicLU H := by
  rw [isPosAlgebraicLU_iff] at hG ⊢
  intro y hy
  let o := luFrameIsoOrderIso i
  have hy0 : 0 ≤ o.symm y := by
    rw [luFrameIsoOrderIso_symm_apply]
    have h0 : i.inv.toUnitalHom 0 = 0 := map_zero i.inv.toUnitalHom
    exact h0 ▸ OrderHomClass.mono i.inv.toUnitalHom hy
  have hlub := hG (o.symm y) hy0
  refine ⟨fun b hb ↦ hb.2, fun u hu ↦ ?_⟩
  have hle : o.symm y ≤ o.symm u := by
    refine hlub.2 fun a ha ↦ o.le_symm_apply.mpr ?_
    apply hu
    refine ⟨?_, o.le_symm_apply.mp ha.2⟩
    exact (luFrameIso_isCompactLU_iff i a).mpr ha.1
  simpa using o.monotone hle

/-- Categorical isomorphisms in `LUFrame` preserve and reflect `IsPosAlgebraicLU`. -/
theorem luFrameIso_isPosAlgebraicLU_iff {G H : LUFrame.{u}} (i : G ≅ H) :
    IsPosAlgebraicLU G ↔ IsPosAlgebraicLU H :=
  ⟨luFrameIso_isPosAlgebraicLU i, luFrameIso_isPosAlgebraicLU i.symm⟩

/-! ### 2. Bounded-Product and Finite-Product Integer `ℓu`-Frames -/

/-- Coordinatewise suprema of nonempty bounded-above subsets of
`AddSubgroup.boundedPi (fun x ↦ (n x : ℤ) + 1)` remain inside `AddSubgroup.boundedPi`. -/
theorem boundedIntPi_coord_sSup_mem {X : Type u} (n : X → ℕ)
    {S : Set (AddSubgroup.boundedPi (fun x : X ↦ (n x : ℤ) + 1))}
    (hne : S.Nonempty) (hbdd : BddAbove S) :
    (fun x : X ↦
      sSup ((fun g : AddSubgroup.boundedPi (fun z : X ↦ (n z : ℤ) + 1) ↦ g.1 x) '' S)) ∈
      AddSubgroup.boundedPi (fun x : X ↦ (n x : ℤ) + 1) := by
  obtain ⟨s₀, hs₀⟩ := hne
  obtain ⟨b, hb⟩ := hbdd
  obtain ⟨m₁, hm₁⟩ := s₀.2
  obtain ⟨m₂, hm₂⟩ := b.2
  refine ⟨m₁ + m₂, fun x ↦ ?_⟩
  let Sx : Set ℤ :=
    (fun g : AddSubgroup.boundedPi (fun z : X ↦ (n z : ℤ) + 1) ↦ g.1 x) '' S
  have hSx_ne : Sx.Nonempty := ⟨s₀.1 x, s₀, hs₀, rfl⟩
  have hSx_bdd : BddAbove Sx := ⟨b.1 x, by rintro _ ⟨g, hg, rfl⟩; exact hb hg x⟩
  have hlo : s₀.1 x ≤ sSup Sx := le_csSup hSx_bdd ⟨s₀, hs₀, rfl⟩
  have hhi : sSup Sx ≤ b.1 x := csSup_le hSx_ne (by rintro _ ⟨g, hg, rfl⟩; exact hb hg x)
  have hs₀_lo : -(m₁ • ((n x : ℤ) + 1)) ≤ s₀.1 x := neg_le_of_abs_le (hm₁ x)
  have hb_hi : b.1 x ≤ m₂ • ((n x : ℤ) + 1) := le_of_abs_le (hm₂ x)
  have hu0 : (0 : ℤ) ≤ (n x : ℤ) + 1 := by omega
  have hm₁0 : (0 : ℤ) ≤ m₁ • ((n x : ℤ) + 1) := nsmul_nonneg hu0 m₁
  have hm₂0 : (0 : ℤ) ≤ m₂ • ((n x : ℤ) + 1) := nsmul_nonneg hu0 m₂
  change |sSup Sx| ≤ (m₁ + m₂) • ((n x : ℤ) + 1)
  rw [add_nsmul, abs_le]
  exact ⟨by omega, by omega⟩

/-- Conditionally complete lattice structure on `AddSubgroup.boundedPi (fun x ↦ (n x : ℤ) + 1)`
with coordinatewise suprema and infima. -/
@[expose, instance_reducible]
noncomputable def boundedIntPiCondCompleteLattice {X : Type u} (n : X → ℕ) :
    ConditionallyCompleteLattice (AddSubgroup.boundedPi (fun x : X ↦ (n x : ℤ) + 1)) :=
  @conditionallyCompleteLatticeOfLatticeOfsSup
    (AddSubgroup.boundedPi (fun x : X ↦ (n x : ℤ) + 1))
    (AddSubgroup.instLatticeBoundedPi (fun x : X ↦ (n x : ℤ) + 1))
    ⟨fun S ↦ by
      classical
      exact if h : S.Nonempty ∧ BddAbove S then
        ⟨fun x ↦
          sSup ((fun g : AddSubgroup.boundedPi (fun z : X ↦ (n z : ℤ) + 1) ↦ g.1 x) '' S),
          boundedIntPi_coord_sSup_mem n h.1 h.2⟩
      else 0⟩
    (fun S hbdd hne ↦ by
      dsimp only [sSup]
      classical
      split_ifs with h
      · obtain ⟨s₀, hs₀⟩ := hne
        obtain ⟨b, hb⟩ := hbdd
        refine ⟨fun g hg x ↦ ?_, fun w hw x ↦ ?_⟩
        · exact le_csSup ⟨b.1 x, by rintro _ ⟨q, hq, rfl⟩; exact hb hq x⟩ ⟨g, hg, rfl⟩
        · exact csSup_le ⟨s₀.1 x, s₀, hs₀, rfl⟩ (by rintro _ ⟨q, hq, rfl⟩; exact hw hq x)
      · exact absurd ⟨hne, hbdd⟩ h)

/-- The bounded-product integer `ℓu`-frame on `AddSubgroup.boundedPi (fun x ↦ (n x : ℤ) + 1)`
with strong order unit `AddSubgroup.boundedPiUnit`, for any index type `X` and `n : X → ℕ`. -/
@[expose] noncomputable def boundedIntPiLUFrame {X : Type u} (n : X → ℕ) : LUFrame.{u} where
  carrier := AddSubgroup.boundedPi (fun x : X ↦ (n x : ℤ) + 1)
  addCommGroup := inferInstance
  condCompleteLattice := boundedIntPiCondCompleteLattice n
  isOrderedAddMonoid :=
    ⟨fun _ _ hab c x ↦ add_le_add_left (hab x) (c.1 x),
      fun _ _ hab c x ↦ add_le_add_right (hab x) (c.1 x)⟩
  unit := AddSubgroup.boundedPiUnit (fun x : X ↦ (by omega : (0 : ℤ) ≤ (n x : ℤ) + 1))
  unit_nonneg x := by change (0 : ℤ) ≤ (n x : ℤ) + 1; omega
  isStrongOrderUnit :=
    AddSubgroup.isStrongOrderUnit_boundedPiUnit
      (fun x : X ↦ (by omega : (0 : ℤ) ≤ (n x : ℤ) + 1))

@[simp] theorem coe_boundedIntPiLUFrame_unit {X : Type u} (n : X → ℕ) (x : X) :
    ((boundedIntPiLUFrame n).unit : (boundedIntPiLUFrame n).carrier).1 x =
      (n x : ℤ) + 1 := by rfl

/-- Coordinatewise evaluation of nonempty bounded-above suprema in `boundedIntPiLUFrame n`. -/
theorem coe_sSup_boundedIntPiLUFrame {X : Type u} {n : X → ℕ}
    {S : Set (boundedIntPiLUFrame n).carrier} (hne : S.Nonempty) (hbdd : BddAbove S) (x : X) :
    (sSup S : (boundedIntPiLUFrame n).carrier).1 x =
      sSup ((fun g : (boundedIntPiLUFrame n).carrier ↦ g.1 x) '' S) := by
  let v : (boundedIntPiLUFrame n).carrier :=
    ⟨fun z ↦ sSup ((fun g : (boundedIntPiLUFrame n).carrier ↦ g.1 z) '' S),
      boundedIntPi_coord_sSup_mem n hne hbdd⟩
  have hlub_v : IsLUB S v := by
    obtain ⟨s₀, hs₀⟩ := hne
    obtain ⟨b, hb⟩ := hbdd
    refine ⟨fun g hg z ↦ ?_, fun w hw z ↦ ?_⟩
    · exact le_csSup ⟨b.1 z, by rintro _ ⟨q, hq, rfl⟩; exact hb hq z⟩ ⟨g, hg, rfl⟩
    · exact csSup_le ⟨s₀.1 z, s₀, hs₀, rfl⟩ (by rintro _ ⟨q, hq, rfl⟩; exact hw hq z)
  have heq : sSup S = v := (isLUB_csSup hne hbdd).unique hlub_v
  exact congrArg (fun g : (boundedIntPiLUFrame n).carrier ↦ g.1 x) heq

/-- Canonical MV-isomorphism identifying `Γ(boundedIntPiLUFrame n)` with the direct product of
finite Łukasiewicz chains `∀ x : X, FinLukChain (n x)`, constructed via
`UnitIntervalPseudoMV.boundedPiEquiv` and `UnitIntervalPseudoMV.iccEquiv`. -/
@[expose] noncomputable def gammaBoundedIntPiMVEquiv {X : Type u} (n : X → ℕ) :
    MVEquiv (gammaObj (boundedIntPiLUFrame n)).carrier (∀ x : X, FinLukChain (n x)) where
  toEquiv :=
    UnitIntervalPseudoMV.iccEquiv.symm.trans
      ((UnitIntervalPseudoMV.boundedPiEquiv
          (G := fun _ : X ↦ ℤ) (u := fun x : X ↦ (n x : ℤ) + 1)).toEquiv.trans
        (Equiv.piCongrRight fun _ ↦ UnitIntervalPseudoMV.iccEquiv))
  map_mvZero' := funext fun _ ↦ Subtype.ext rfl
  map_mvNeg' _ := funext fun _ ↦ Subtype.ext rfl
  map_mvAdd' _ _ := funext fun _ ↦ Subtype.ext rfl

@[simp] theorem coe_gammaBoundedIntPiMVEquiv_apply {X : Type u} (n : X → ℕ)
    (a : (gammaObj (boundedIntPiLUFrame n)).carrier) (x : X) :
    ((gammaBoundedIntPiMVEquiv n a x : FinLukChain (n x)) : ℤ) = a.1.1 x := by rfl

@[simp] theorem coe_gammaBoundedIntPiMVEquiv_symm_apply {X : Type u} (n : X → ℕ)
    (f : ∀ x : X, FinLukChain (n x)) (x : X) :
    (((gammaBoundedIntPiMVEquiv n).symm f).1 : (boundedIntPiLUFrame n).carrier).1 x =
      (f x : ℤ) := by rfl

/-- Conditionally complete lattice structure on `X → ℤ` with coordinatewise suprema and infima. -/
@[expose, instance_reducible]
noncomputable def intPiCondCompleteLattice (X : Type u) :
    ConditionallyCompleteLattice (X → ℤ) :=
  @conditionallyCompleteLatticeOfLatticeOfsSup (X → ℤ) inferInstance
    ⟨fun S x ↦ sSup ((fun f : X → ℤ ↦ f x) '' S)⟩
    (fun S hbdd hne ↦ by
      obtain ⟨f₀, hf₀⟩ := hne
      obtain ⟨b, hb⟩ := hbdd
      refine ⟨fun f hf x ↦ ?_, fun w hw x ↦ ?_⟩
      · exact le_csSup ⟨b x, by rintro _ ⟨g, hg, rfl⟩; exact hb hg x⟩ ⟨f, hf, rfl⟩
      · exact csSup_le ⟨f₀ x, f₀, hf₀, rfl⟩ (by rintro _ ⟨g, hg, rfl⟩; exact hw hg x))

/-- Every positive integer `(k : ℤ) + 1` is a strong order unit of `ℤ`. -/
theorem isStrongOrderUnit_natSucc_int (k : ℕ) :
    Order.IsStrongOrderUnit ((k : ℤ) + 1) := by
  rw [Order.isStrongOrderUnit_iff]
  refine ⟨by omega, fun g ↦ ⟨|g|.toNat, ?_⟩⟩
  have h1 : |g| = (|g|.toNat : ℤ) := (Int.toNat_of_nonneg (abs_nonneg g)).symm
  rw [nsmul_eq_mul, h1]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by omega)

/-- For a finite index type `X`, the full integer product `X → ℤ` with strong order unit
`fun x ↦ (n x : ℤ) + 1` forms an `ℓu`-frame directly. -/
@[expose] noncomputable def intPiLUFrame {X : Type u} [Finite X] (n : X → ℕ) : LUFrame.{u} where
  carrier := X → ℤ
  addCommGroup := inferInstance
  condCompleteLattice := intPiCondCompleteLattice X
  isOrderedAddMonoid :=
    ⟨fun _ _ hab c x ↦ add_le_add_left (hab x) (c x),
      fun _ _ hab c x ↦ add_le_add_right (hab x) (c x)⟩
  unit x := (n x : ℤ) + 1
  unit_nonneg x := by change (0 : ℤ) ≤ (n x : ℤ) + 1; omega
  isStrongOrderUnit :=
    Order.IsStrongOrderUnit.pi_of_finite (fun x ↦ isStrongOrderUnit_natSucc_int (n x))

@[simp] theorem intPiLUFrame_unit_apply {X : Type u} [Finite X] (n : X → ℕ) (x : X) :
    (intPiLUFrame n).unit x = (n x : ℤ) + 1 := by rfl

private lemma mem_boundedPi_of_finite {X : Type u} [Finite X] (n : X → ℕ) (f : X → ℤ) :
    f ∈ AddSubgroup.boundedPi (fun x : X ↦ (n x : ℤ) + 1) := by
  have hu : Order.IsStrongOrderUnit (fun x : X ↦ (n x : ℤ) + 1) :=
    Order.IsStrongOrderUnit.pi_of_finite (fun x ↦ isStrongOrderUnit_natSucc_int (n x))
  obtain ⟨_, hstrong⟩ := Order.isStrongOrderUnit_iff.mp hu
  obtain ⟨m, hm⟩ := hstrong f
  exact ⟨m, fun x ↦ hm x⟩

/-- Forward `LUFrameHom` from `intPiLUFrame n` to `boundedIntPiLUFrame n` for finite `X`. -/
noncomputable def intPiToBoundedIntPiHom {X : Type u} [Finite X] (n : X → ℕ) :
    LUFrameHom (intPiLUFrame n) (boundedIntPiLUFrame n) where
  toUnitalHom :=
    { toFun f := ⟨f, mem_boundedPi_of_finite n f⟩
      map_zero' := Subtype.ext rfl
      map_add' _ _ := Subtype.ext rfl
      map_sup' _ _ := Subtype.ext rfl
      map_inf' _ _ := Subtype.ext rfl
      map_unit' := Subtype.ext rfl }
  map_sSup' S hne hbdd := by
    apply Subtype.ext
    funext x
    let emb : (intPiLUFrame n).carrier → (boundedIntPiLUFrame n).carrier :=
      fun f ↦ ⟨f, mem_boundedPi_of_finite n f⟩
    have hbdd' : BddAbove (emb '' S) := by
      obtain ⟨b, hb⟩ := hbdd
      exact ⟨emb b, by rintro _ ⟨f, hf, rfl⟩; exact hb hf⟩
    change (sSup S : (intPiLUFrame n).carrier) x =
      (sSup (emb '' S) : (boundedIntPiLUFrame n).carrier).1 x
    rw [coe_sSup_boundedIntPiLUFrame (hne.image emb) hbdd' x]
    change sSup ((fun f : X → ℤ ↦ f x) '' S) = _
    congr 1
    ext z
    simp only [emb, Set.mem_image]
    exact ⟨by rintro ⟨f, hf, rfl⟩; exact ⟨⟨f, mem_boundedPi_of_finite n f⟩, ⟨f, hf, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, rfl⟩⟩

/-- Inverse `LUFrameHom` from `boundedIntPiLUFrame n` to `intPiLUFrame n` for finite `X`. -/
noncomputable def boundedIntPiToIntPiHom {X : Type u} [Finite X] (n : X → ℕ) :
    LUFrameHom (boundedIntPiLUFrame n) (intPiLUFrame n) where
  toUnitalHom :=
    { toFun g := g.1
      map_zero' := rfl
      map_add' _ _ := rfl
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_unit' := rfl }
  map_sSup' S hne hbdd := by
    funext x
    change (sSup S : (boundedIntPiLUFrame n).carrier).1 x =
      sSup ((fun f : X → ℤ ↦ f x) '' ((fun g : (boundedIntPiLUFrame n).carrier ↦ g.1) '' S))
    rw [coe_sSup_boundedIntPiLUFrame hne hbdd x]
    congr 1
    ext z
    simp only [Set.mem_image]
    exact ⟨by rintro ⟨g, hg, rfl⟩; exact ⟨g.1, ⟨g, hg, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨g, hg, rfl⟩⟩

/-- When `X` is finite, `intPiLUFrame n` and `boundedIntPiLUFrame n` are categorically isomorphic
in `LUFrame`. -/
noncomputable def intPiIsoBoundedIntPi {X : Type u} [Finite X] (n : X → ℕ) :
    intPiLUFrame n ≅ boundedIntPiLUFrame n where
  hom := intPiToBoundedIntPiHom n
  inv := boundedIntPiToIntPiHom n
  hom_inv_id := by
    apply LUFrameHom.ext; apply UnitalLatticeAddMonoidHom.ext; intro f
    rw [luFrameCategory_comp_apply, luFrameCategory_id_apply]
    rfl
  inv_hom_id := by
    apply LUFrameHom.ext; apply UnitalLatticeAddMonoidHom.ext; intro g
    rw [luFrameCategory_comp_apply, luFrameCategory_id_apply]
    exact Subtype.ext rfl

@[simp] theorem coe_intPiIsoBoundedIntPi_hom_apply {X : Type u} [Finite X] (n : X → ℕ)
    (f : (intPiLUFrame n).carrier) :
    ((intPiIsoBoundedIntPi n).hom.toUnitalHom f).1 = f := by rfl

@[simp] theorem intPiIsoBoundedIntPi_inv_apply {X : Type u} [Finite X] (n : X → ℕ)
    (g : (boundedIntPiLUFrame n).carrier) :
    (intPiIsoBoundedIntPi n).inv.toUnitalHom g = g.1 := by rfl

/-! ### 3. Compact Elements of `boundedIntPiLUFrame` and `intPiLUFrame` -/

/-- An element `g` of `boundedIntPiLUFrame n` is compact (`IsCompactLU`) if and only if its
support `{x : X | g.1 x ≠ 0}` is finite (`k(⟨ℤ^X, n⟩) = ⊕_{x ∈ X} ℤ`). -/
theorem isCompactLU_boundedIntPiLUFrame_iff {X : Type u} (n : X → ℕ)
    (g : (boundedIntPiLUFrame n).carrier) :
    IsCompactLU (boundedIntPiLUFrame n) g ↔ {x : X | g.1 x ≠ 0}.Finite := by
  let a : (gammaObj (boundedIntPiLUFrame n)).carrier :=
    ⟨|g| ⊓ (boundedIntPiLUFrame n).unit,
      le_inf (abs_nonneg g) (boundedIntPiLUFrame n).unit_nonneg, inf_le_right⟩
  let e := (gammaBoundedIntPiMVEquiv n).orderIso
  have hcomp : IsCompactElement a ↔ IsCompactElement (e a) :=
    ⟨fun h ↦ e.isCompactElement h, fun h ↦ by simpa using e.symm.isCompactElement h⟩
  rw [isCompactLU_iff]
  change IsCompactElement a ↔ _
  rw [hcomp, isCompactElement_pi_finLukChain_iff, mem_finSupportPi]
  have hset : {x : X | e a x ≠ ⊥} = {x : X | g.1 x ≠ 0} := by
    ext x
    have hbot : ((⊥ : FinLukChain (n x)) : ℤ) = 0 := by
      rw [IsMVFrame.bot_eq_mvZero, coe_mvZero_icc]
    have hval : ((e a x : FinLukChain (n x)) : ℤ) = min |g.1 x| ((n x : ℤ) + 1) := by
      rw [MVEquiv.orderIso_apply, coe_gammaBoundedIntPiMVEquiv_apply]
      rfl
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hne hg0
      apply hne
      apply Subtype.ext
      rw [hval, hbot, hg0, abs_zero]
      exact min_eq_left (by omega)
    · intro hg0 hbot_eq
      have hv := congrArg Subtype.val hbot_eq
      rw [hval, hbot] at hv
      have habs_pos : 0 < |g.1 x| := abs_pos.mpr hg0
      omega
  rw [hset]

/-- Set-level identity `k(boundedIntPiLUFrame n) = {g | {x | g.1 x ≠ 0}.Finite}`. -/
theorem setOf_isCompactLU_boundedIntPiLUFrame {X : Type u} (n : X → ℕ) :
    {g : (boundedIntPiLUFrame n).carrier | IsCompactLU (boundedIntPiLUFrame n) g} =
      {g | {x : X | g.1 x ≠ 0}.Finite} := by
  ext g; exact isCompactLU_boundedIntPiLUFrame_iff n g

/-- When `X` is finite, every element of `intPiLUFrame n` is compact (`IsCompactLU`). -/
theorem isCompactLU_intPiLUFrame {X : Type u} [Finite X] (n : X → ℕ)
    (g : (intPiLUFrame n).carrier) :
    IsCompactLU (intPiLUFrame n) g := by
  rw [← luFrameIso_isCompactLU_iff (intPiIsoBoundedIntPi n) g,
    isCompactLU_boundedIntPiLUFrame_iff]
  exact Set.toFinite _

/-! ### 4. Unit-Interval MV-Frame of a (Positive-)Algebraic `ℓu`-Frame -/

private lemma isCompactElement_icc_of_sup_of_inf_eq_bot {G : LUFrame.{u}}
    {p q : (gammaObj G).carrier} (hdisj : p ⊓ q = ⊥) (hcomp : IsCompactElement (p ⊔ q)) :
    IsCompactElement p := by
  rw [isCompactElement_iff_exists_le_sSup_of_le_sSup]
  intro S hp
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · exact ⟨∅, by simp, by simpa using hp⟩
  · let S' : Set (gammaObj G).carrier := (· ⊔ q) '' S
    have hpq : p ⊔ q ≤ sSup S' := by
      refine sup_le ?_ ?_
      · exact hp.trans (sSup_le fun s hs ↦ le_sup_left.trans (le_sSup ⟨s, hs, rfl⟩))
      · exact le_sup_right.trans (le_sSup ⟨s₀, hs₀, rfl⟩)
    obtain ⟨t', ht'_sub, hpqt'⟩ :=
      (isCompactElement_iff_exists_le_sSup_of_le_sSup (p ⊔ q)).mp hcomp S' hpq
    classical
    choose g hgS hg_eq using fun y : t' ↦ ht'_sub y.2
    let t : Finset (gammaObj G).carrier := t'.attach.image g
    refine ⟨t, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact hgS y
    · have ht'_le : t'.sup id ≤ t.sup id ⊔ q := by
        refine Finset.sup_le fun y hy ↦ ?_
        have hgy : g ⟨y, hy⟩ ≤ t.sup id :=
          Finset.le_sup (f := id) (Finset.mem_image_of_mem g (Finset.mem_attach _ _))
        exact (hg_eq ⟨y, hy⟩).symm.le.trans (sup_le_sup_right hgy q)
      have hp_le : p ≤ t.sup id ⊔ q := le_sup_left.trans (hpqt'.trans ht'_le)
      have hdist : p ⊓ (t.sup id ⊔ q) = (p ⊓ t.sup id) ⊔ (p ⊓ q) :=
        Subtype.ext (inf_sup_left_of_addGroup p.1 (t.sup id).1 q.1)
      calc p = p ⊓ (t.sup id ⊔ q) := (inf_eq_left.mpr hp_le).symm
        _ = (p ⊓ t.sup id) ⊔ (p ⊓ q) := hdist
        _ = p ⊓ t.sup id := by rw [hdisj, sup_bot_eq]
        _ ≤ t.sup id := inf_le_right

private lemma isCompactElement_posPart_inf_unit {G : LUFrame.{u}} {a : G.carrier}
    (ha : IsCompactLU G a) :
    IsCompactElement
      (⟨(a ⊔ 0) ⊓ G.unit, le_inf le_sup_right G.unit_nonneg, inf_le_right⟩ :
        (gammaObj G).carrier) := by
  let p : (gammaObj G).carrier :=
    ⟨(a ⊔ 0) ⊓ G.unit, le_inf le_sup_right G.unit_nonneg, inf_le_right⟩
  let q : (gammaObj G).carrier :=
    ⟨((-a) ⊔ 0) ⊓ G.unit, le_inf le_sup_right G.unit_nonneg, inf_le_right⟩
  have hdisj : p ⊓ q = ⊥ := by
    apply Subtype.ext
    have hbot : ((⊥ : Set.Icc (0 : G.carrier) G.unit) : G.carrier) = 0 := by
      rw [IsMVFrame.bot_eq_mvZero, coe_mvZero_icc]
    change ((a ⊔ 0) ⊓ G.unit) ⊓ (((-a) ⊔ 0) ⊓ G.unit) =
      ((⊥ : Set.Icc (0 : G.carrier) G.unit) : G.carrier)
    rw [hbot]
    have horth : (a ⊔ 0) ⊓ ((-a) ⊔ 0) = 0 := by
      rw [← posPart_def, ← negPart_def]
      exact posPart_inf_negPart_eq_zero a
    calc ((a ⊔ 0) ⊓ G.unit) ⊓ (((-a) ⊔ 0) ⊓ G.unit)
        = ((a ⊔ 0) ⊓ ((-a) ⊔ 0)) ⊓ G.unit := by ac_rfl
      _ = 0 ⊓ G.unit := by rw [horth]
      _ = 0 := inf_eq_left.mpr G.unit_nonneg
  have hsup : p ⊔ q =
      ⟨|a| ⊓ G.unit, le_inf (abs_nonneg a) G.unit_nonneg, inf_le_right⟩ := by
    apply Subtype.ext
    change ((a ⊔ 0) ⊓ G.unit) ⊔ (((-a) ⊔ 0) ⊓ G.unit) = |a| ⊓ G.unit
    rw [← inf_sup_right_of_addGroup]
    have habs : (a ⊔ 0) ⊔ ((-a) ⊔ 0) = |a| := by
      calc (a ⊔ 0) ⊔ ((-a) ⊔ 0) = (a ⊔ -a) ⊔ 0 := by ac_rfl
        _ = |a| ⊔ 0 := rfl
        _ = |a| := sup_eq_left.mpr (abs_nonneg a)
    rw [habs]
  exact isCompactElement_icc_of_sup_of_inf_eq_bot hdisj (hsup.symm ▸ isCompactLU_iff.mp ha)

/-- Every algebraic `ℓu`-frame is positive-algebraic. -/
theorem isPosAlgebraicLU_of_isAlgebraicLU {G : LUFrame.{u}} (h : IsAlgebraicLU G) :
    IsPosAlgebraicLU G :=
  isPosAlgebraicLU_iff.mpr fun g _ ↦ isAlgebraicLU_iff.mp h g

/-- If `G` is a positive-algebraic `ℓu`-frame (`IsPosAlgebraicLU G`), then its unit-interval
MV-frame `Γ(G, u)` is an algebraic MV-frame (`IsCompactlyGenerated`). -/
theorem isCompactlyGenerated_gammaObj_of_isPosAlgebraicLU
    (G : LUFrame.{u}) (h : IsPosAlgebraicLU G) :
    IsCompactlyGenerated (gammaObj G).carrier := by
  refine ⟨fun x ↦ ?_⟩
  let K : Set (gammaObj G).carrier := {b : (gammaObj G).carrier | IsCompactElement b ∧ b ≤ x}
  refine ⟨K, fun _ hb ↦ hb.1, fun _ hb ↦ hb.2, fun w hw ↦ ?_⟩
  change x.1 ≤ w.1
  refine (isPosAlgebraicLU_iff.mp h x.1 x.2.1).2 fun a ⟨ha_comp, hax⟩ ↦ ?_
  let p : (gammaObj G).carrier :=
    ⟨(a ⊔ 0) ⊓ G.unit, le_inf le_sup_right G.unit_nonneg, inf_le_right⟩
  have hp_mem : p ∈ K :=
    ⟨isCompactElement_posPart_inf_unit ha_comp, inf_le_left.trans (sup_le hax x.2.1)⟩
  have ha_le_p : a ≤ p.1 := le_inf le_sup_left (hax.trans x.2.2)
  exact ha_le_p.trans (hw hp_mem)

/-- If `G` is an algebraic `ℓu`-frame (`IsAlgebraicLU G`), then its unit-interval MV-frame
`Γ(G, u)` is an algebraic MV-frame (`IsCompactlyGenerated`). -/
theorem isCompactlyGenerated_gammaObj_of_isAlgebraicLU
    (G : LUFrame.{u}) (h : IsAlgebraicLU G) :
    IsCompactlyGenerated (gammaObj G).carrier :=
  isCompactlyGenerated_gammaObj_of_isPosAlgebraicLU G (isPosAlgebraicLU_of_isAlgebraicLU h)

/-! ### 5. Counterexamples on Infinite Products and Sharp Characterizations -/

/-- Counterexample showing that the constant vector `fun _ : ℕ ↦ (1 : ℤ)` is not a strong order
unit on the full countable integer product `ℕ → ℤ`. -/
theorem not_isStrongOrderUnit_intPi_nat :
    ¬ Order.IsStrongOrderUnit (fun _ : ℕ ↦ (1 : ℤ)) :=
  Order.not_isStrongOrderUnit_const_one_nat_int

/-- For any infinite index type `X` and `n : X → ℕ`, the vector `fun x ↦ (n x : ℤ) + 1` fails
to be a strong order unit on the full direct product `X → ℤ`. -/
theorem not_isStrongOrderUnit_intPi_of_infinite {X : Type*} [Infinite X] (n : X → ℕ) :
    ¬ Order.IsStrongOrderUnit (fun x : X ↦ (n x : ℤ) + 1) := by
  intro hu
  let emb : ℕ ↪ X := Infinite.natEmbedding X
  let g : X → ℤ := fun x ↦ ((Function.invFun emb x + 1 : ℕ) : ℤ) * ((n x : ℤ) + 1)
  obtain ⟨m, hm⟩ := (Order.isStrongOrderUnit_iff.mp hu).2 g
  have hg_val : g (emb m) = ((m + 1 : ℕ) : ℤ) * ((n (emb m) : ℤ) + 1) := by
    dsimp only [g]
    rw [Function.leftInverse_invFun emb.injective m]
  have hle : g (emb m) ≤ (m • fun x : X ↦ (n x : ℤ) + 1) (emb m) :=
    (le_abs_self (g (emb m))).trans (hm (emb m))
  change g (emb m) ≤ m • ((n (emb m) : ℤ) + 1) at hle
  rw [hg_val, nsmul_eq_mul] at hle
  have hpos : (1 : ℤ) ≤ (n (emb m) : ℤ) + 1 := by omega
  have hstep : ((m + 1 : ℕ) : ℤ) * ((n (emb m) : ℤ) + 1) =
      (m : ℤ) * ((n (emb m) : ℤ) + 1) + ((n (emb m) : ℤ) + 1) := by push_cast; ring
  omega

/-- If `boundedIntPiLUFrame n` satisfies literal `IsAlgebraicLU`, then the index type `X` must be
finite (tested at `g = -u`). -/
theorem finite_of_isAlgebraicLU_boundedIntPiLUFrame {X : Type u} {n : X → ℕ}
    (h : IsAlgebraicLU (boundedIntPiLUFrame n)) : Finite X := by
  by_contra hinf
  have _ : Infinite X := not_finite_iff_infinite.mp hinf
  let u := (boundedIntPiLUFrame n).unit
  have hlub := isAlgebraicLU_iff.mp h (-u)
  have hub : ∀ a ∈ {a : (boundedIntPiLUFrame n).carrier |
      IsCompactLU (boundedIntPiLUFrame n) a ∧ a ≤ -u}, a ≤ -(2 • u) := by
    rintro a ⟨ha_comp, ha_le⟩
    have hfin : {x : X | a.1 x ≠ 0}.Finite :=
      (isCompactLU_boundedIntPiLUFrame_iff n a).mp ha_comp
    obtain ⟨x₀, _, hx₀⟩ := (Set.infinite_univ.sdiff hfin).nonempty
    have hax₀ : a.1 x₀ = 0 := not_not.mp hx₀
    have hle_x₀ : a.1 x₀ ≤ -((n x₀ : ℤ) + 1) := ha_le x₀
    omega
  have hneg_le : -u ≤ -(2 • u) := hlub.2 hub
  let x₀ : X := Classical.arbitrary X
  have hx₀_le := hneg_le x₀
  rw [two_nsmul] at hx₀_le
  change -((n x₀ : ℤ) + 1) ≤ -(((n x₀ : ℤ) + 1) + ((n x₀ : ℤ) + 1)) at hx₀_le
  omega

/-- For any infinite index type `X`, `boundedIntPiLUFrame n` fails literal `IsAlgebraicLU`. -/
theorem not_isAlgebraicLU_boundedIntPiLUFrame_of_infinite {X : Type u} [Infinite X]
    (n : X → ℕ) : ¬ IsAlgebraicLU (boundedIntPiLUFrame n) :=
  fun h ↦ not_finite_iff_infinite.mpr inferInstance (finite_of_isAlgebraicLU_boundedIntPiLUFrame h)

/-- Concrete counterexample on `ℕ`: the bounded product `boundedIntPiLUFrame (fun _ : ℕ ↦ 0)`
fails literal `IsAlgebraicLU` because `{a ∈ k(G, u) | a ≤ -u} = ∅`. -/
theorem not_isAlgebraicLU_boundedIntPiLUFrame_nat :
    ¬ IsAlgebraicLU (boundedIntPiLUFrame (fun _ : ℕ ↦ 0)) :=
  not_isAlgebraicLU_boundedIntPiLUFrame_of_infinite (fun _ : ℕ ↦ 0)

/-- For every index type `X` and `n : X → ℕ`, `boundedIntPiLUFrame n` is positive-algebraic
(`IsPosAlgebraicLU`): every `g ≥ 0` is the supremum of single-coordinate compact elements below
`g`. -/
theorem isPosAlgebraicLU_boundedIntPiLUFrame {X : Type u} (n : X → ℕ) :
    IsPosAlgebraicLU (boundedIntPiLUFrame n) := by
  rw [isPosAlgebraicLU_iff]
  intro g hg
  refine ⟨fun _ ha ↦ ha.2, fun b hb x₀ ↦ ?_⟩
  obtain ⟨m, hm⟩ := g.2
  classical
  let a : (boundedIntPiLUFrame n).carrier :=
    ⟨fun x ↦ if x = x₀ then g.1 x₀ else 0, m, fun x ↦ by
      dsimp only
      split_ifs with hx
      · subst hx; exact hm x
      · rw [abs_zero]; exact nsmul_nonneg (by omega) m⟩
  have ha_comp : IsCompactLU (boundedIntPiLUFrame n) a := by
    rw [isCompactLU_boundedIntPiLUFrame_iff]
    refine (Set.finite_singleton x₀).subset fun x hx ↦ ?_
    by_contra hne
    exact hx (ite_eq_right_iff.mpr fun h ↦ (hne h).elim)
  have ha_le : a ≤ g := fun x ↦ by
    change (if x = x₀ then g.1 x₀ else 0) ≤ g.1 x
    split_ifs with hx
    · subst hx; exact le_rfl
    · exact hg x
  simpa [a] using hb ⟨ha_comp, ha_le⟩ x₀

/-- For any finite index type `X` and `n : X → ℕ`, `intPiLUFrame n` satisfies `IsAlgebraicLU`. -/
theorem isAlgebraicLU_intPiLUFrame {X : Type u} [Finite X] (n : X → ℕ) :
    IsAlgebraicLU (intPiLUFrame n) :=
  isAlgebraicLU_iff.mpr fun g ↦
    ⟨fun _ ha ↦ ha.2, fun _ hb ↦ hb ⟨isCompactLU_intPiLUFrame n g, le_rfl⟩⟩

/-- `boundedIntPiLUFrame n` satisfies literal `IsAlgebraicLU` if and only if `X` is finite. -/
theorem isAlgebraicLU_boundedIntPiLUFrame_iff_finite {X : Type u} (n : X → ℕ) :
    IsAlgebraicLU (boundedIntPiLUFrame n) ↔ Finite X :=
  ⟨finite_of_isAlgebraicLU_boundedIntPiLUFrame, fun _ ↦
    (luFrameIso_isAlgebraicLU_iff (intPiIsoBoundedIntPi n)).mp (isAlgebraicLU_intPiLUFrame n)⟩

/-- Positive-cone characterization of algebraic `ℓu`-frames on arbitrary index sets: an `ℓu`-frame
`G` satisfies `IsPosAlgebraicLU` if and only if `G ≅ boundedIntPiLUFrame n` for some `X : Type u`
and `n : X → ℕ`. -/
theorem isPosAlgebraicLU_iff_exists_boundedIntPiIso (G : LUFrame.{u}) :
    IsPosAlgebraicLU G ↔
      ∃ (X : Type u) (n : X → ℕ), Nonempty (G ≅ boundedIntPiLUFrame n) := by
  constructor
  · intro hpos
    have _ : IsCompactlyGenerated (gammaObj G).carrier :=
      isCompactlyGenerated_gammaObj_of_isPosAlgebraicLU G hpos
    obtain ⟨X, n, ⟨e⟩⟩ :=
      exists_mvEquiv_pi_finLukChain_of_isCompactlyGenerated (A := (gammaObj G).carrier)
    exact ⟨X, n, ⟨luFrameIsoOfGammaMVEquiv (e.trans (gammaBoundedIntPiMVEquiv n).symm)⟩⟩
  · rintro ⟨X, n, ⟨i⟩⟩
    exact (luFrameIso_isPosAlgebraicLU_iff i).mpr (isPosAlgebraicLU_boundedIntPiLUFrame n)

/-- An `ℓu`-frame `G` satisfies positive-cone algebraicity `IsPosAlgebraicLU` if and only if its
unit-interval MV-frame `Γ(G, u)` is algebraic (`IsCompactlyGenerated`). -/
theorem isPosAlgebraicLU_iff_isCompactlyGenerated_gammaObj (G : LUFrame.{u}) :
    IsPosAlgebraicLU G ↔ IsCompactlyGenerated (gammaObj G).carrier := by
  refine ⟨isCompactlyGenerated_gammaObj_of_isPosAlgebraicLU G, fun hcg ↦ ?_⟩
  obtain ⟨X, n, ⟨e⟩⟩ :=
    exists_mvEquiv_pi_finLukChain_of_isCompactlyGenerated (A := (gammaObj G).carrier)
  exact (isPosAlgebraicLU_iff_exists_boundedIntPiIso G).mpr
    ⟨X, n, ⟨luFrameIsoOfGammaMVEquiv (e.trans (gammaBoundedIntPiMVEquiv n).symm)⟩⟩

/-- Sharp characterization of literal `IsAlgebraicLU`: an `ℓu`-frame `G` satisfies `IsAlgebraicLU`
if and only if `G ≅ intPiLUFrame n` for some finite type `X` and `n : X → ℕ`. -/
theorem isAlgebraicLU_iff_exists_finite_intPiIso (G : LUFrame.{u}) :
    IsAlgebraicLU G ↔
      ∃ (X : Type u) (_ : Finite X) (n : X → ℕ), Nonempty (G ≅ intPiLUFrame n) := by
  constructor
  · intro halg
    obtain ⟨X, n, ⟨i⟩⟩ :=
      (isPosAlgebraicLU_iff_exists_boundedIntPiIso G).mp (isPosAlgebraicLU_of_isAlgebraicLU halg)
    have halg_b : IsAlgebraicLU (boundedIntPiLUFrame n) :=
      (luFrameIso_isAlgebraicLU_iff i).mp halg
    have hfin : Finite X := finite_of_isAlgebraicLU_boundedIntPiLUFrame halg_b
    exact ⟨X, hfin, n, ⟨i ≪≫ (intPiIsoBoundedIntPi n).symm⟩⟩
  · rintro ⟨X, hfin, n, ⟨i⟩⟩
    exact (luFrameIso_isAlgebraicLU_iff i).mpr (isAlgebraicLU_intPiLUFrame n)

/-! ### 6. Concrete Non-Vacuity and Separation Witnesses -/

/-- Concrete separation witnesses on genuine `LUFrame` carriers:
1. `intPiLUFrame (fun _ : Unit ↦ 0)` is nontrivial and satisfies `IsAlgebraicLU` (with negative
   compact element `-u ≤ 0` satisfying `|-u| ⊓ u = u ≰ 0`),
2. `boundedIntPiLUFrame (fun _ : ℕ ↦ 0)` satisfies `IsPosAlgebraicLU` yet fails `IsAlgebraicLU`,
3. `realLUFrame` (`(ℝ, 1)`) fails `IsPosAlgebraicLU`. -/
theorem algebraic_luFrame_separation_witnesses :
    (Nontrivial (intPiLUFrame (fun _ : Unit ↦ 0)).carrier ∧
      IsAlgebraicLU (intPiLUFrame (fun _ : Unit ↦ 0)) ∧
      IsCompactLU (intPiLUFrame (fun _ : Unit ↦ 0)) (-(intPiLUFrame (fun _ : Unit ↦ 0)).unit) ∧
      -(intPiLUFrame (fun _ : Unit ↦ 0)).unit ≤ 0 ∧
      ¬ (|-(intPiLUFrame (fun _ : Unit ↦ 0)).unit| ⊓
          (intPiLUFrame (fun _ : Unit ↦ 0)).unit ≤ 0)) ∧
    (IsPosAlgebraicLU (boundedIntPiLUFrame (fun _ : ℕ ↦ 0)) ∧
      ¬ IsAlgebraicLU (boundedIntPiLUFrame (fun _ : ℕ ↦ 0))) ∧
    ∃ G : LUFrame.{0}, ¬ IsPosAlgebraicLU G := by
  refine ⟨⟨⟨0, (intPiLUFrame (fun _ : Unit ↦ 0)).unit, fun h ↦ by
      have h0 : (0 : ℤ) = 1 := congrFun h (); omega⟩,
    isAlgebraicLU_intPiLUFrame (fun _ : Unit ↦ 0),
    isCompactLU_intPiLUFrame (fun _ : Unit ↦ 0) _,
    fun _ ↦ by change (-1 : ℤ) ≤ 0; omega,
    fun h ↦ absurd (show min |(-1 : ℤ)| 1 ≤ 0 from h ()) (by decide)⟩,
    ⟨isPosAlgebraicLU_boundedIntPiLUFrame (fun _ : ℕ ↦ 0),
      not_isAlgebraicLU_boundedIntPiLUFrame_nat⟩,
    ⟨realLUFrame, fun hpos ↦ ?_⟩⟩
  have hcg : IsCompactlyGenerated (gammaObj realLUFrame).carrier :=
    isCompactlyGenerated_gammaObj_of_isPosAlgebraicLU realLUFrame hpos
  let toPi : MVEquiv (Set.Icc (0 : ℝ) 1) (Unit → unitInterval) :=
    { toEquiv :=
        { toFun x _ := x
          invFun f := f ()
          left_inv _ := rfl
          right_inv f := funext fun ⟨⟩ ↦ rfl }
      map_mvZero' := rfl
      map_mvNeg' _ := rfl
      map_mvAdd' _ _ := rfl }
  let o := toPi.orderIso
  obtain ⟨s, hs_comp, hs_lub⟩ :=
    @IsCompactlyGenerated.exists_isLUB _ _ hcg (⊤ : (gammaObj realLUFrame).carrier)
  have hs_sub : s ⊆ {⊥} := fun x hx ↦ by
    have hx' : IsCompactElement (o x) := o.isCompactElement (hs_comp x hx)
    rw [isCompactElement_pi_unitInterval_iff] at hx'
    exact o.injective (hx'.trans o.map_bot.symm)
  have htop_le_bot : (⊤ : (gammaObj realLUFrame).carrier) ≤ ⊥ :=
    hs_lub.2 fun x hx ↦ (Set.mem_singleton_iff.mp (hs_sub hx)).le
  have htop_val : ((⊤ : Set.Icc (0 : ℝ) 1) : ℝ) = 1 := by
    rw [IsMVFrame.top_eq_mvOne, coe_mvOne_icc]
  have hbot_val : ((⊥ : Set.Icc (0 : ℝ) 1) : ℝ) = 0 := by
    rw [IsMVFrame.bot_eq_mvZero, coe_mvZero_icc]
  have hle : ((⊤ : Set.Icc (0 : ℝ) 1) : ℝ) ≤ ((⊥ : Set.Icc (0 : ℝ) 1) : ℝ) := htop_le_bot
  linarith

end Papers.arxiv_2405_03604
