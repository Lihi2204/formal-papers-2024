module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tamar Datuashvili, Osman Mucuk, Nazmiye Alemdar, Tunçar Şahan,
"From cssc-crossed modules to categorical groups", arXiv:2402.07286v1,
https://arxiv.org/abs/2402.07286v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2402_07286.AssociatedCatGroup
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Errata Counterexamples and Concrete Intended-Domain Instantiations

This module provides:
1. **Concrete counterexamples** documenting every formal discrepancy noted in
   `README.md#formalization-notes`
   for `arXiv:2402.07286`:
   - `Counterexample1.bareCGroupHom_not_map_zero_specialCong` (Section 2.2 / Lemma 3.1): a bare
     additive, congruence-preserving map between c-groups need not map `0` to an element specially
     congruent to `0`, so preservation of special congruences (`CGroupHom.map_specialCong'`) is
     an independent condition beyond `map_add'` and `map_rel'`.
   - `Counterexample2.starCrossedModule_not_unique_special` (Section 2.3, Definitions 2.12–2.13 /
     Theorem 2.14): in a coherent categorical group with nontrivial $\mathrm{Aut}(\mathbb{1}_C)$
     (`Z2Unit`, with $\pi_1 = 0$ and $\pi_2 = \mathbb{Z}/2\mathbb{Z}$), two distinct elements of
     $\mathbf{Star}_{\mathsf{C}} 0$ satisfy the literal binary `WeakSpecialCong` and share the
     same boundary in $C_0$, so uniqueness requires witness-carrying weak special isomorphisms
     (`IsStarWeakSpecial`) or thinness.
   - `Counterexample3.associatedCatGroup_hom_subsingleton` (Sections 3–4, Corollary 4.8
     `\label{cor:2}`): under the paper's literal binary `WeakSpecialCong` and Corollary 4.8,
     parallel arrows in `AssociatedCatGroup X` collapse to a subsingleton.
   - `Counterexample4.not_isCoherent_twistedZ2` (Section 2.1): a valid Baez–Lauda categorical
     group (`TwistedZ2`) whose accidental object equality `invObj pt ⊗ pt = pt` creates distinct
     parallel `SpecialMorphism`s (`leftInvIso pt = true ≠ false = 𝟙 pt`), showing that raw
     hom-set equality `IsCoherent C` is strictly stronger than `CategoricalGroup C`.
   - `Counterexample5.lemma2_1_not_weakSpecial_of_arbitrary_ker` (Section 2.1, Lemma 2.1
     `\label{comm}`): in the indiscrete coherent categorical group `IndiscretePerm3` over $S_3$,
     when $\mathrm{Ker}\, d_0$ and $\mathrm{Ker}\, d_1$ allow arbitrary isomorphisms to
     $\mathbb{1}_C$ rather than special isomorphisms, $f \otimes g$ and $g \otimes f$ fail to be
     weakly specially isomorphic.
   - `Counterexample6.empty_bareCGroupHom_to_semidirect_cKer` (Section 2.3, semi-direct product
     $\mathrm{cKer}(p') \mathrel{\tilde{\approx}} A$): for the non-idempotent c-group `ShiftZ2`
     acting trivially on `ℤ`, there is no bare c-group morphism `ℤ → cKer(proj)`, justifying the
     explicit strictness hypotheses in `CSemidirect.kerIncl_isCGroupIso`.
   - `Counterexample7.literalIdentII_preserves_mid` and
     `Counterexample7.literalIdentII_not_cor4_8` (Sections 3–4, Identification II `\label{diag:31}`
     vs Definition 4.1(b) Eq. (4.2) and Corollary 4.8 `\label{cor:2}`): literal fixed-basepoint
     Identification II preserves `PreArrow.mid`, so on a non-strict cssc-crossed module with
     `r₀ ≠ r₁` and `SpecialCong r₀ r₁`, literal Identification II alone cannot equate arrows with
     distinct middle objects (justifying `BaseShiftRel` in `AssociatedGroupoid.lean`).
2. **Concrete non-degenerate intended-domain instantiation**:
   - `CCrossedModule.Examples.nonStrictS3CSSC`: a genuinely **non-abelian**,
     **non-trivial-action**, **non-strict** (`SpecialCong ≠ Eq`) cssc-crossed module
     $M = S_3 \times \mathrm{Bool} \to N = S_3 \times \mathbb{Z}/2\mathbb{Z} \times \mathrm{Bool}$
     under $S_3$-conjugation with non-unital boolean coordinate
     `(x, t₁) + (y, t₂) = (x * y, false)`, proving `IsCSSC`, non-commutativity, non-trivial
     action, non-identity `SpecialCong`, non-identity structural special isomorphisms in
     `AssociatedCatGroup`, and non-trivial connected components.

## Main declarations

- `Errata.Counterexample1.bareCGroupHom_not_map_zero_specialCong`: counterexample to Section 2.2
  claim that bare c-group homomorphisms preserve special congruences.
- `Errata.Counterexample2.starCrossedModule_not_unique_special`: counterexample to literal
  unrefined uniqueness in Definition 2.13 for `CatGroupStar` when $\pi_2 \neq 0$.
- `Errata.Counterexample3.associatedCatGroup_hom_subsingleton`: formal proof that Corollary 4.8
  makes `AssociatedCatGroup.Hom r₁ r₂` a subsingleton for any cssc-crossed module.
- `Errata.Counterexample4.not_isCoherent_twistedZ2`: counterexample showing raw hom-set
  `IsCoherent` does not follow from the Baez–Lauda axioms alone.
- `Errata.Counterexample5.lemma2_1_not_weakSpecial_of_arbitrary_ker`: counterexample showing
  Lemma 2.1 requires special-isomorphism witnesses in $\mathrm{Ker}\, d_0, \mathrm{Ker}\, d_1$
  for a weak special isomorphism conclusion.
- `Errata.Counterexample6.empty_bareCGroupHom_to_semidirect_cKer`: counterexample showing
  unconditional $\mathrm{cKer}(p') \mathrel{\tilde{\approx}} A$ fails when $B$ lacks a strict
  zero representative.
- `Errata.Counterexample7.literalIdentII_not_cor4_8`: counterexample showing literal fixed-`mid`
  Identification II preserves `PreArrow.mid` and cannot prove Corollary 4.8 / Eq. (4.2) on
  non-strict c-groups.
- `CCrossedModule.Examples.nonStrictS3CSSC`,
  `CCrossedModule.Examples.nonStrictS3CSSC_isCSSC`,
  `CCrossedModule.Examples.nonStrictS3CSSC_nonabelian`,
  `CCrossedModule.Examples.nonStrictS3CSSC_nontrivial_action`,
  `CCrossedModule.Examples.nonStrictS3CSSC_non_strict_specialCong`,
  `CCrossedModule.Examples.nonStrictS3CSSC_nontrivial_associatedCatGroup`,
  `CCrossedModule.Examples.nonStrictS3CSSC_corollary3_3_witness`: non-abelian,
  non-trivial-action, non-strict intended-domain witness and direct Corollary 3.3 witness.

## Source correspondence

- `main.tex`:
  - Section 2.1 (coherence, line 185): `Errata.Counterexample4`.
  - Section 2.1 (Lemma 2.1, lines 189–193): `Errata.Counterexample5`.
  - Section 2.2 / Lemma 3.1 (lines 221, 366): `Errata.Counterexample1`.
  - Section 2.3 (semi-direct kernel $\mathrm{cKer}\, p' \mathrel{\tilde{\approx}} A$, line 272):
    `Errata.Counterexample6`.
  - Section 2.3 (Definitions 2.12–2.13, Theorem 2.14, lines 333–347): `Errata.Counterexample2`.
  - Section 3 (Corollary 3.3): `CCrossedModule.Examples.nonStrictS3CSSC_corollary3_3_witness`.
  - Sections 3–4 (Identification II displayed equation (3.1), Definition 4.1(b), Corollary 4.8,
    lines 404, 480–487, 740–777):
    `Errata.Counterexample3`, `Errata.Counterexample7`.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2402_07286

namespace Errata

/-! ### 1. Bare c-group homomorphisms need not preserve special congruences -/

namespace Counterexample1

/-- Wrapper on `ℤ` with standard `+`, `-`, distinguished zero `0 := 1`, and total congruence
`rel _ _ := True`. -/
structure ShiftedZeroInt where
  /-- Underlying integer. -/
  val : ℤ
  deriving DecidableEq

/-- `CGroup` instance on `ShiftedZeroInt`: addition and negation are standard on `ℤ`,
`0` is `⟨1⟩`, and `rel` is the total relation `True`. -/
@[instance_reducible]
def instCGroupShiftedZeroInt : CGroup ShiftedZeroInt where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨1⟩
  neg a := ⟨-a.val⟩
  rel _ _ := True
  rel_equiv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  add_congr _ _ := trivial
  add_assoc_rel _ _ _ := trivial
  add_zero_rel _ := trivial
  zero_add_rel _ := trivial
  add_neg_rel _ := trivial
  neg_add_rel _ := trivial

/-- Wrapper on `ℤ` with standard `AddGroup` structure and total congruence `rel _ _ := True`. -/
@[ext]
structure ConnectedInt where
  /-- Underlying integer. -/
  val : ℤ
  deriving DecidableEq

/-- `CGroup` instance on `ConnectedInt` with standard `0 := ⟨0⟩` and total congruence `True`. -/
@[instance_reducible]
def instCGroupConnectedInt : CGroup ConnectedInt where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  rel _ _ := True
  rel_equiv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  add_congr _ _ := trivial
  add_assoc_rel _ _ _ := trivial
  add_zero_rel _ := trivial
  zero_add_rel _ := trivial
  add_neg_rel _ := trivial
  neg_add_rel _ := trivial

attribute [local instance] instCGroupShiftedZeroInt instCGroupConnectedInt

/-- In `ConnectedInt`, every special congruence is strict equality of underlying integers,
because `add`, `zero`, and `neg` already satisfy all group axioms strictly. -/
theorem specialCong_connectedInt_iff {a b : ConnectedInt} :
    CGroup.SpecialCong a b ↔ a = b := by
  constructor
  · intro h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | add _ _ ih₁ ih₂ => cases ih₁; cases ih₂; rfl
    | assoc a b c =>
      ext
      change a.val + (b.val + c.val) = (a.val + b.val) + c.val
      exact Int.add_assoc a.val b.val c.val |>.symm
    | add_zero a =>
      ext
      change a.val + 0 = a.val
      exact Int.add_zero a.val
    | zero_add a =>
      ext
      change 0 + a.val = a.val
      exact Int.zero_add a.val
    | add_neg a =>
      ext
      change a.val + (-a.val) = 0
      exact Int.add_right_neg a.val
    | neg_add a =>
      ext
      change (-a.val) + a.val = 0
      exact Int.add_left_neg a.val
  · rintro rfl; exact CGroup.SpecialCong.refl _

/-- The identity map `ShiftedZeroInt → ConnectedInt` is strictly additive and preserves `rel`,
so it is a `BareCGroupHom`, yet `f 0 = ⟨1⟩` is not specially congruent to `0 = ⟨0⟩`. -/
theorem bareCGroupHom_not_map_zero_specialCong :
    ∃ (G H : Type) (_ : CGroup G) (_ : CGroup H) (f : BareCGroupHom G H),
      ¬ CGroup.SpecialCong (f 0) 0 := by
  refine ⟨ShiftedZeroInt, ConnectedInt, instCGroupShiftedZeroInt, instCGroupConnectedInt,
    ⟨fun x => ⟨x.val⟩, fun _ => trivial, fun _ _ => rfl⟩, ?_⟩
  rw [specialCong_connectedInt_iff]
  intro h
  have h1 : (1 : ℤ) = 0 := congrArg ConnectedInt.val h
  omega

end Counterexample1

/-! ### 2. Uniqueness of special lifts in `CatGroupStar C` when $\mathrm{Aut}(\mathbb{1}_C)$ is
nontrivial -/

namespace Counterexample2

open CategoryTheory CategoryTheory.MonoidalCategory CategoricalGroup

/-- A one-object strict coherent categorical group with
$\mathrm{Aut}(\mathbb{1}) = \mathbb{Z}/2\mathbb{Z}$:
single object `Z2Unit.pt`, morphisms `Bool` (`false` = identity, `true` = involution),
with composition and tensor both equal to `Bool.xor`. -/
inductive Z2Unit : Type
  | pt : Z2Unit

@[instance_reducible]
instance : Groupoid Z2Unit where
  Hom _ _ := Bool
  id _ := false
  comp a b := xor a b
  id_comp a := Bool.false_xor a
  comp_id a := Bool.xor_false a
  assoc a b c := Bool.xor_assoc a b c
  inv a := a
  inv_comp a := Bool.xor_self a
  comp_inv a := Bool.xor_self a

@[instance_reducible]
instance : MonoidalCategoryStruct Z2Unit where
  tensorObj _ _ := Z2Unit.pt
  whiskerLeft _ _ _ g := g
  whiskerRight f _ := f
  tensorHom f g := xor f g
  tensorUnit := Z2Unit.pt
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _

@[instance_reducible]
instance : MonoidalCategory Z2Unit where
  tensorHom_def f g := by
    change xor f g = xor f g
    rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    change xor (xor f₁ f₂) (xor g₁ g₂) = xor (xor f₁ g₁) (xor f₂ g₂)
    cases f₁ <;> cases f₂ <;> cases g₁ <;> cases g₂ <;> rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := by
    change xor (xor (xor f₁ f₂) f₃) false = xor false (xor f₁ (xor f₂ f₃))
    cases f₁ <;> cases f₂ <;> cases f₃ <;> rfl
  leftUnitor_naturality {X Y} f := by
    change xor f false = xor false f
    cases f <;> rfl
  rightUnitor_naturality {X Y} f := by
    change xor f false = xor false f
    cases f <;> rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

@[instance_reducible]
instance : CategoricalGroup Z2Unit where
  invObj _ := Z2Unit.pt
  leftInvIso _ := Iso.refl _
  rightInvIso _ := Iso.refl _
  zigzag_left _ := rfl
  zigzag_right _ := rfl

/-- Every `SpecialMorphism` in `Z2Unit` is `false` (the identity), so `Z2Unit` is coherent. -/
theorem specialMorphism_z2Unit_eq_false {x y : Z2Unit} {f : x ⟶ y}
    (hf : SpecialMorphism f) : f = false := by
  induction hf with
  | id _ => rfl
  | assoc _ _ _ => rfl
  | leftUnitor _ => rfl
  | rightUnitor _ => rfl
  | leftInv _ => rfl
  | rightInv _ => rfl
  | inv _ ih => exact ih
  | comp _ _ ih₁ ih₂ =>
    change xor _ _ = false
    rw [ih₁, ih₂]
    rfl
  | tensor _ _ ih₁ ih₂ =>
    change xor _ _ = false
    rw [ih₁, ih₂]
    rfl

instance : IsCoherent Z2Unit where
  special_eq hf hg := by
    rw [specialMorphism_z2Unit_eq_false hf, specialMorphism_z2Unit_eq_false hg]

attribute [local instance] CatGroupStar.starAction

/-- `Z2Unit` is a coherent categorical group (`IsCoherent Z2Unit`), yet its `starCrossedModule`
does not satisfy the literal unrefined `CCrossedModule.IsSpecial` uniqueness condition:
`⟨Z2Unit.pt, false⟩` and `⟨Z2Unit.pt, true⟩` in `CatGroupStar Z2Unit` are distinct, share the
same boundary in `CatGroupObj Z2Unit`, and are both weakly specially congruent to `0`. -/
theorem starCrossedModule_not_unique_special :
    ¬ CCrossedModule.IsSpecial (CatGroupStar.starCrossedModule (C := Z2Unit)) := by
  intro hspec
  let c₁ : CatGroupStar Z2Unit := ⟨Z2Unit.pt, false⟩
  let c₂ : CatGroupStar Z2Unit := ⟨Z2Unit.pt, true⟩
  have hw₁ : (CatGroupStar.starCrossedModule (C := Z2Unit)).WeakSpecialCong c₁ 0 :=
    ⟨isMorphIso_of_dom_unit _ _, CGroup.SpecialCong.refl _⟩
  have hw₂ : (CatGroupStar.starCrossedModule (C := Z2Unit)).WeakSpecialCong c₂ 0 :=
    ⟨isMorphIso_of_dom_unit _ _, CGroup.SpecialCong.refl _⟩
  have heq : c₁ = c₂ :=
    @CCrossedModule.IsSpecial.unique_special _ _ _ _ CatGroupStar.starAction
      (CatGroupStar.starCrossedModule (C := Z2Unit)) hspec 0 c₁ c₂ hw₁ hw₂ rfl
  have hfalse : false = true := congrArg CatGroupStar.hom heq
  exact Bool.false_ne_true hfalse

end Counterexample2

/-! ### 3. Parallel-arrow collapse in `AssociatedCatGroup` -/

namespace Counterexample3

/-- For every cssc-crossed module $X = (M, N, \partial)$, `hom_eq_of_weakSpecialCong` implies
that any two parallel morphisms in `AssociatedCatGroup X` are equal (`Subsingleton (r₁ ⟶ r₂)`),
because both labels map to the special-congruence class of $r_2 + (-r_1)$ and $M$ is connected. -/
theorem associatedCatGroup_hom_subsingleton {M : Type u} {N : Type v}
    [CGroup M] [CGroup N] [CGroupAction N M] (X : CCrossedModule M N) [X.IsCSSC]
    (r₁ r₂ : X.AssociatedCatGroup) :
    Subsingleton (r₁ ⟶ r₂) := by
  refine ⟨fun f g => ?_⟩
  refine Quotient.inductionOn₂ f g fun p q => ?_
  apply CCrossedModule.AssociatedCatGroup.hom_eq_of_weakSpecialCong
  rw [X.weakSpecialCong_iff_of_isConnected]
  exact CGroup.SpecialCong.trans p.bdy_lbl_specialCong
    (CGroup.SpecialCong.symm q.bdy_lbl_specialCong)

end Counterexample3

/-! ### 4. Raw hom-set `IsCoherent` vs Baez–Lauda `CategoricalGroup` axioms -/

namespace Counterexample4

open CategoryTheory CategoryTheory.MonoidalCategory CategoricalGroup

/-- One-object monoidal groupoid with morphisms `Bool` (`xor`), where `leftInvIso` and
`rightInvIso` are chosen to be the non-identity involution `true`. Because `xor true true = false`,
both Baez–Lauda zig-zag axioms hold strictly, yet `leftInvIso.hom = true ≠ false = 𝟙 pt`. -/
inductive TwistedZ2 : Type
  | pt : TwistedZ2

@[instance_reducible]
instance : Groupoid TwistedZ2 where
  Hom _ _ := Bool
  id _ := false
  comp a b := xor a b
  id_comp a := Bool.false_xor a
  comp_id a := Bool.xor_false a
  assoc a b c := Bool.xor_assoc a b c
  inv a := a
  inv_comp a := Bool.xor_self a
  comp_inv a := Bool.xor_self a

@[instance_reducible]
instance : MonoidalCategoryStruct TwistedZ2 where
  tensorObj _ _ := TwistedZ2.pt
  whiskerLeft _ _ _ g := g
  whiskerRight f _ := f
  tensorHom f g := xor f g
  tensorUnit := TwistedZ2.pt
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _

@[instance_reducible]
instance : MonoidalCategory TwistedZ2 where
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    change xor (xor f₁ f₂) (xor g₁ g₂) = xor (xor f₁ g₁) (xor f₂ g₂)
    cases f₁ <;> cases f₂ <;> cases g₁ <;> cases g₂ <;> rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := by
    change xor (xor (xor f₁ f₂) f₃) false = xor false (xor f₁ (xor f₂ f₃))
    cases f₁ <;> cases f₂ <;> cases f₃ <;> rfl
  leftUnitor_naturality f := by
    change xor f false = xor false f
    cases f <;> rfl
  rightUnitor_naturality f := by
    change xor f false = xor false f
    cases f <;> rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

@[instance_reducible]
instance : CategoricalGroup TwistedZ2 where
  invObj _ := TwistedZ2.pt
  leftInvIso _ := ⟨true, true, rfl, rfl⟩
  rightInvIso _ := ⟨true, true, rfl, rfl⟩
  zigzag_left _ := rfl
  zigzag_right _ := rfl

/-- `TwistedZ2` satisfies all `CategoricalGroup` axioms, yet fails raw hom-set `IsCoherent`:
both `𝟙 TwistedZ2.pt` (`false`) and `(leftInvIso TwistedZ2.pt).hom` (`true`) are parallel
special morphisms `TwistedZ2.pt ⟶ TwistedZ2.pt`. -/
theorem not_isCoherent_twistedZ2 : ¬ IsCoherent TwistedZ2 := by
  intro hcoh
  have h1 : SpecialMorphism (𝟙 TwistedZ2.pt) := SpecialMorphism.id TwistedZ2.pt
  have h2 : SpecialMorphism (leftInvIso TwistedZ2.pt).hom :=
    SpecialMorphism.leftInv TwistedZ2.pt
  have heq : (𝟙 TwistedZ2.pt : TwistedZ2.pt ⟶ TwistedZ2.pt) = (leftInvIso TwistedZ2.pt).hom :=
    hcoh.special_eq h1 h2
  exact Bool.false_ne_true heq

end Counterexample4

/-! ### 5. Arbitrary `kerDom`/`kerCod` isomorphisms vs weak special isomorphism in `S₃` -/

namespace Counterexample5

open CategoryTheory CategoryTheory.MonoidalCategory CategoricalGroup

/-- The indiscrete strict coherent categorical group on
$S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\, 3)$: objects are elements of $S_3$, each hom-set
`x ⟶ y` is `PUnit` (unique morphism between any two objects), tensor product is group
multiplication, unit is `1`, and `invObj x = x⁻¹`. -/
structure IndiscretePerm3 where
  /-- Underlying permutation in $S_3$. -/
  perm : Equiv.Perm (Fin 3)
  deriving DecidableEq

@[instance_reducible]
instance : Groupoid IndiscretePerm3 where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv _ := PUnit.unit
  inv_comp _ := rfl
  comp_inv _ := rfl

@[instance_reducible]
instance : MonoidalCategoryStruct IndiscretePerm3 where
  tensorObj x y := ⟨x.perm * y.perm⟩
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  tensorHom _ _ := PUnit.unit
  tensorUnit := ⟨1⟩
  associator _ _ _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  leftUnitor _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  rightUnitor _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩

@[instance_reducible]
instance : MonoidalCategory IndiscretePerm3 where
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom _ _ _ _ := rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

@[instance_reducible]
instance : CategoricalGroup IndiscretePerm3 where
  invObj x := ⟨x.perm⁻¹⟩
  leftInvIso _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  rightInvIso _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  zigzag_left _ := rfl
  zigzag_right _ := rfl

/-- `IndiscretePerm3` is coherent (every hom-set is a subsingleton). -/
instance : IsCoherent IndiscretePerm3 where
  special_eq _ _ := rfl

/-- In `IndiscretePerm3`, every `SpecialMorphism` connects equal objects, because $S_3$ already
satisfies the group axioms strictly on objects. -/
theorem eq_of_specialMorphism_indiscretePerm3 {x y : IndiscretePerm3} {f : x ⟶ y}
    (hf : SpecialMorphism f) : x = y := by
  induction hf with
  | id _ => rfl
  | assoc a b c =>
    change IndiscretePerm3.mk ((a.perm * b.perm) * c.perm) = ⟨a.perm * (b.perm * c.perm)⟩
    rw [mul_assoc]
  | leftUnitor a =>
    change IndiscretePerm3.mk (1 * a.perm) = a
    rw [one_mul]
  | rightUnitor a =>
    change IndiscretePerm3.mk (a.perm * 1) = a
    rw [mul_one]
  | leftInv a =>
    change IndiscretePerm3.mk (a.perm⁻¹ * a.perm) = ⟨1⟩
    rw [inv_mul_cancel]
  | rightInv a =>
    change IndiscretePerm3.mk (a.perm * a.perm⁻¹) = ⟨1⟩
    rw [mul_inv_cancel]
  | inv _ ih => exact ih.symm
  | comp _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | tensor _ _ ih₁ ih₂ =>
    cases ih₁
    cases ih₂
    rfl

/-- In the coherent categorical group `IndiscretePerm3`, using arbitrary isomorphisms to `𝟙_ C`
in `kerCod` and `kerDom` does not guarantee a weak special isomorphism
`IsWeakSpecialMorphIso (f.hom ⊗ₘ g.hom) (g.hom ⊗ₘ f.hom)`: non-commuting transpositions
`swap 0 1` and `swap 1 2` give `f ∈ kerCod` and `g ∈ kerDom` whose tensor domains are distinct
and therefore cannot be joined by a `SpecialMorphism`. -/
theorem lemma2_1_not_weakSpecial_of_arbitrary_ker :
    ∃ (f g : ArrowObj IndiscretePerm3),
      f ∈ kerCod (C := IndiscretePerm3) ∧
      g ∈ kerDom (C := IndiscretePerm3) ∧
      ¬ IsWeakSpecialMorphIso (f.hom ⊗ₘ g.hom) (g.hom ⊗ₘ f.hom) := by
  let s₁ : IndiscretePerm3 := ⟨Equiv.swap (0 : Fin 3) 1⟩
  let s₂ : IndiscretePerm3 := ⟨Equiv.swap (1 : Fin 3) 2⟩
  let f : ArrowObj IndiscretePerm3 := ⟨s₁, ⟨1⟩, PUnit.unit⟩
  let g : ArrowObj IndiscretePerm3 := ⟨s₂, ⟨1⟩, PUnit.unit⟩
  refine ⟨f, g, ⟨⟨PUnit.unit, PUnit.unit, rfl, rfl⟩⟩, ⟨⟨PUnit.unit, PUnit.unit, rfl, rfl⟩⟩, ?_⟩
  rintro ⟨θ₀, _, hθ₀, _, _⟩
  have hobj := eq_of_specialMorphism_indiscretePerm3 hθ₀
  have hperm : Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 =
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 :=
    congrArg IndiscretePerm3.perm hobj
  have h0 := congrArg (fun e : Equiv.Perm (Fin 3) => e 0) hperm
  exact absurd h0 (by decide)

end Counterexample5

/-! ### 6. Semi-direct kernel c-isomorphism $\mathrm{cKer}(p') \mathrel{\tilde{\approx}} A$
requires strictness on zero / kernel action -/

namespace Counterexample6

/-- A connected two-element c-group on `Bool` with non-idempotent zero:
`add a _ := !a`, `zero := false`, `neg a := a`, `rel _ _ := True`.
In particular `0 + 0 = true ≠ false = 0`. -/
structure ShiftZ2 where
  /-- Underlying boolean value. -/
  val : Bool
  deriving DecidableEq

/-- `CGroup` instance on `ShiftZ2`. -/
@[instance_reducible]
def instCGroupShiftZ2 : CGroup ShiftZ2 where
  add a _ := ⟨!a.val⟩
  zero := ⟨false⟩
  neg a := a
  rel _ _ := True
  rel_equiv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  add_congr _ _ := trivial
  add_assoc_rel _ _ _ := trivial
  add_zero_rel _ := trivial
  zero_add_rel _ := trivial
  add_neg_rel _ := trivial
  neg_add_rel _ := trivial

/-- Wrapper on `ℤ` as an ordinary `AddGroup` c-group (`rel = Eq`) for `Counterexample6`. -/
@[ext]
structure StrictInt where
  /-- Underlying integer. -/
  val : ℤ
  deriving DecidableEq

/-- `CGroup` instance on `StrictInt` with equality congruence. -/
@[instance_reducible]
def instCGroupStrictInt : CGroup StrictInt where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  rel := Eq
  rel_equiv := eq_equivalence
  add_congr h₁ h₂ := by rw [h₁, h₂]
  add_assoc_rel a b c := by ext; exact (Int.add_assoc a.val b.val c.val).symm
  add_zero_rel a := by ext; exact Int.add_zero a.val
  zero_add_rel a := by ext; exact Int.zero_add a.val
  add_neg_rel a := by ext; exact Int.add_right_neg a.val
  neg_add_rel a := by ext; exact Int.add_left_neg a.val

attribute [local instance] instCGroupShiftZ2 instCGroupStrictInt

/-- Trivial action of `ShiftZ2` on `StrictInt`. -/
@[instance_reducible]
def instActionShiftZ2Int : CGroupAction ShiftZ2 StrictInt where
  act _ n := n
  act_add _ _ _ := rfl
  add_act _ _ _ := rfl
  zero_act _ := rfl
  act_congr _ h := h

attribute [local instance] instActionShiftZ2Int

/-- There is no `BareCGroupHom` (and hence no `CGroupHom` or c-isomorphism) from `StrictInt` into
`cKer(proj)` for `CSemidirect ShiftZ2 StrictInt`: any additive map `f : StrictInt → cKer(proj)`
must satisfy `f 0 = f (0 + 0) = f 0 + f 0`, whose first coordinate forces `b = !b` in `Bool`. -/
theorem empty_bareCGroupHom_to_semidirect_cKer :
    IsEmpty (BareCGroupHom StrictInt
      (CSemidirect.proj (B := ShiftZ2) (A := StrictInt)).cKerSubgroup) := by
  refine ⟨fun f => ?_⟩
  have hadd : f (0 + 0) = f 0 + f 0 := f.map_add' 0 0
  have hzero : (0 : StrictInt) + 0 = 0 := rfl
  rw [hzero] at hadd
  have hfst : ((f 0).1.fst).val = !((f 0).1.fst).val :=
    congrArg (fun x => x.1.fst.val) hadd
  cases hval : ((f 0).1.fst).val <;> simp [hval] at hfst

end Counterexample6

end Errata

/-! ### 7. Non-abelian, non-trivial-action, non-strict cssc-crossed module witness and literal
fixed-basepoint Identification II counterexample -/

namespace CCrossedModule.Examples

/-- Non-abelian, non-strict connected c-group $M = S_3 \times \mathrm{Bool}$:
addition `(m₁, t₁) + (m₂, t₂) := (m₁ * m₂, false)`, zero `(1, true)`, negation `(m⁻¹, false)`,
and total congruence `rel _ _ := True`. Because the boolean coordinate is reset to `false` on
sums while `0 = (1, true)`, `a + 0 ≠ a` strictly even though `SpecialCong (a + 0) a`. -/
@[ext]
structure NonStrictS3Dom where
  /-- Permutation in $S_3$. -/
  perm : Equiv.Perm (Fin 3)
  /-- Non-strict tag coordinate. -/
  tag : Bool
  deriving DecidableEq

/-- Non-abelian, non-strict codomain c-group
$N = S_3 \times \mathbb{Z}/2\mathbb{Z} \times \mathrm{Bool}$:
addition `(g₁, z₁, t₁) + (g₂, z₂, t₂) := (g₁ * g₂, z₁ + z₂, false)`, zero `(1, 0, true)`,
negation `(g⁻¹, -z, false)`, and congruence `(g₁, z₁, t₁) ~ (g₂, z₂, t₂) ↔ z₁ = z₂`
(non-equality, non-total, non-strict). -/
@[ext]
structure NonStrictS3Cod where
  /-- Permutation in $S_3$. -/
  perm : Equiv.Perm (Fin 3)
  /-- Component label in $\mathbb{Z}/2\mathbb{Z}$. -/
  comp : ZMod 2
  /-- Non-strict tag coordinate. -/
  tag : Bool
  deriving DecidableEq

/-- `CGroup` instance on `NonStrictS3Dom`. -/
@[instance_reducible]
def instCGroupNonStrictS3Dom : CGroup NonStrictS3Dom where
  add a b := ⟨a.perm * b.perm, false⟩
  zero := ⟨1, true⟩
  neg a := ⟨a.perm⁻¹, false⟩
  rel _ _ := True
  rel_equiv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  add_congr _ _ := trivial
  add_assoc_rel _ _ _ := trivial
  add_zero_rel _ := trivial
  zero_add_rel _ := trivial
  add_neg_rel _ := trivial
  neg_add_rel _ := trivial

/-- `CGroup` instance on `NonStrictS3Cod`. -/
@[instance_reducible]
def instCGroupNonStrictS3Cod : CGroup NonStrictS3Cod where
  add a b := ⟨a.perm * b.perm, a.comp + b.comp, false⟩
  zero := ⟨1, 0, true⟩
  neg a := ⟨a.perm⁻¹, -a.comp, false⟩
  rel a b := a.comp = b.comp
  rel_equiv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  add_congr h₁ h₂ := by
    change _ + _ = _ + _
    rw [h₁, h₂]
  add_assoc_rel a b c := by
    change a.comp + (b.comp + c.comp) = (a.comp + b.comp) + c.comp
    rw [add_assoc]
  add_zero_rel a := by
    change a.comp + 0 = a.comp
    rw [add_zero]
  zero_add_rel a := by
    change 0 + a.comp = a.comp
    rw [zero_add]
  add_neg_rel a := by
    change a.comp + (-a.comp) = 0
    rw [add_neg_cancel]
  neg_add_rel a := by
    change (-a.comp) + a.comp = 0
    rw [neg_add_cancel]

attribute [local instance] instCGroupNonStrictS3Dom instCGroupNonStrictS3Cod

/-- Conjugation action of `NonStrictS3Cod` on `NonStrictS3Dom`:
`(g, z, t) · (m, s) = (g * m * g⁻¹, false)`. -/
@[instance_reducible]
def instActionNonStrictS3 : CGroupAction NonStrictS3Cod NonStrictS3Dom where
  act b a := ⟨b.perm * a.perm * b.perm⁻¹, false⟩
  act_add _ _ _ := trivial
  add_act _ _ _ := trivial
  zero_act _ := trivial
  act_congr _ _ := trivial

attribute [local instance] instActionNonStrictS3

/-- Boundary morphism `NonStrictS3Dom → NonStrictS3Cod` sending `(m, s) ↦ (m, 0, s)`. -/
def nonStrictS3Bdy : CGroupHom NonStrictS3Dom NonStrictS3Cod :=
  CGroupHom.ofMapZeroNegSpecial
    (fun m => ⟨m.perm, 0, m.tag⟩)
    (fun _ => rfl)
    (fun a b => by
      apply NonStrictS3Cod.ext
      · rfl
      · change (0 : ZMod 2) = 0 + 0
        simp
      · rfl)
    (CGroup.SpecialCong.refl _)
    (fun a => by
      have hneg : (⟨(-a).perm, (0 : ZMod 2), (-a).tag⟩ : NonStrictS3Cod) =
          -(⟨a.perm, (0 : ZMod 2), a.tag⟩ : NonStrictS3Cod) := by
        apply NonStrictS3Cod.ext
        · rfl
        · change (0 : ZMod 2) = -(0 : ZMod 2)
          simp
        · rfl
      rw [hneg]
      exact CGroup.SpecialCong.refl _)

@[simp]
theorem nonStrictS3Bdy_apply (m : NonStrictS3Dom) :
    nonStrictS3Bdy m = ⟨m.perm, 0, m.tag⟩ := rfl

/-- In `NonStrictS3Cod`, every `SpecialCong` preserves the permutation and `ZMod 2` coordinates
(while identifying `tag = false` and `tag = true`). -/
theorem specialCong_nonStrictS3Cod_perm_comp {a b : NonStrictS3Cod}
    (h : CGroup.SpecialCong a b) : a.perm = b.perm ∧ a.comp = b.comp := by
  induction h with
  | refl _ => exact ⟨rfl, rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩
  | add _ _ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · change _ * _ = _ * _; rw [ih₁.1, ih₂.1]
    · change _ + _ = _ + _; rw [ih₁.2, ih₂.2]
  | assoc a b c =>
    refine ⟨?_, ?_⟩
    · change a.perm * (b.perm * c.perm) = (a.perm * b.perm) * c.perm; rw [mul_assoc]
    · change a.comp + (b.comp + c.comp) = (a.comp + b.comp) + c.comp; rw [add_assoc]
  | add_zero a =>
    refine ⟨?_, ?_⟩
    · change a.perm * 1 = a.perm; rw [mul_one]
    · change a.comp + 0 = a.comp; rw [add_zero]
  | zero_add a =>
    refine ⟨?_, ?_⟩
    · change 1 * a.perm = a.perm; rw [one_mul]
    · change 0 + a.comp = a.comp; rw [zero_add]
  | add_neg a =>
    refine ⟨?_, ?_⟩
    · change a.perm * a.perm⁻¹ = 1; rw [mul_inv_cancel]
    · change a.comp + (-a.comp) = 0; rw [add_neg_cancel]
  | neg_add a =>
    refine ⟨?_, ?_⟩
    · change a.perm⁻¹ * a.perm = 1; rw [inv_mul_cancel]
    · change (-a.comp) + a.comp = 0; rw [neg_add_cancel]

/-- Non-abelian, non-trivial-action, non-strict cssc-crossed module `nonStrictS3CSSC`. -/
def nonStrictS3CSSC : CCrossedModule NonStrictS3Dom NonStrictS3Cod where
  bdy := nonStrictS3Bdy
  bdy_act b a := by
    apply NonStrictS3Cod.ext
    · change b.perm * a.perm * b.perm⁻¹ = b.perm * (a.perm * b.perm⁻¹)
      rw [mul_assoc]
    · change (0 : ZMod 2) = b.comp + (0 + -b.comp)
      simp
    · rfl
  peiffer_rel _ _ := trivial

/-- `nonStrictS3CSSC` satisfies `CCrossedModule.IsCSSC`: connected, strict, and special. -/
instance nonStrictS3CSSC_isCSSC : nonStrictS3CSSC.IsCSSC where
  connected := ⟨fun _ _ => trivial⟩
  peiffer_eq a a₁ := by
    apply NonStrictS3Dom.ext
    · change a.perm * a₁.perm * a.perm⁻¹ = a.perm * (a₁.perm * a.perm⁻¹)
      rw [mul_assoc]
    · rfl
  lift_rel c r hr := by
    refine ⟨⟨r.perm, r.tag⟩, trivial, ?_⟩
    apply NonStrictS3Cod.ext
    · rfl
    · exact hr
    · rfl
  unique_special {c c₁ c₂} _ _ hbdy := by
    apply NonStrictS3Dom.ext
    · exact congrArg NonStrictS3Cod.perm hbdy
    · exact congrArg NonStrictS3Cod.tag hbdy

/-- `nonStrictS3CSSC` is genuinely non-abelian in both domain and codomain. -/
theorem nonStrictS3CSSC_nonabelian :
    ∃ a b : NonStrictS3Dom, a + b ≠ b + a := by
  refine ⟨⟨Equiv.swap 0 1, false⟩, ⟨Equiv.swap 1 2, false⟩, ?_⟩
  intro h
  have hp := congrArg (fun x : NonStrictS3Dom => x.perm 0) h
  exact absurd hp (by decide)

/-- The action of `NonStrictS3Cod` on `NonStrictS3Dom` is genuinely non-trivial. -/
theorem nonStrictS3CSSC_nontrivial_action :
    ∃ (b : NonStrictS3Cod) (a : NonStrictS3Dom),
      CGroupAction.act b a ≠ a := by
  refine ⟨⟨Equiv.swap 0 1, 0, false⟩, ⟨Equiv.swap 1 2, false⟩, ?_⟩
  intro h
  have hp := congrArg (fun x : NonStrictS3Dom => x.perm 0) h
  exact absurd hp (by decide)

/-- `NonStrictS3Cod` is genuinely non-strict: `⟨1, 0, false⟩ ≠ ⟨1, 0, true⟩`, yet they are
specially congruent (`0 + 0 ≈ 0` with `0 = ⟨1, 0, true⟩` and `0 + 0 = ⟨1, 0, false⟩`). -/
theorem nonStrictS3CSSC_non_strict_specialCong :
    ∃ r₀ r₁ : NonStrictS3Cod, r₀ ≠ r₁ ∧ CGroup.SpecialCong r₀ r₁ := by
  refine ⟨⟨1, 0, false⟩, ⟨1, 0, true⟩, ?_, ?_⟩
  · intro h
    exact Bool.false_ne_true (congrArg NonStrictS3Cod.tag h)
  · exact CGroup.SpecialCong.add_zero (⟨1, 0, true⟩ : NonStrictS3Cod)

/-- In `nonStrictS3CSSC`, the associated categorical group has distinct objects in the same
connected component (joined by a non-identity morphism), distinct specially congruent objects
joined by a non-identity special isomorphism, and objects in distinct connected components
(empty hom-set). -/
theorem nonStrictS3CSSC_nontrivial_associatedCatGroup :
    Nonempty (({ obj := ⟨1, 0, false⟩ } : nonStrictS3CSSC.AssociatedCatGroup) ⟶
      { obj := ⟨Equiv.swap 0 1, 0, false⟩ }) ∧
    Nonempty (({ obj := ⟨1, 0, false⟩ } : nonStrictS3CSSC.AssociatedCatGroup) ⟶
      { obj := ⟨1, 0, true⟩ }) ∧
    IsEmpty (({ obj := ⟨1, 0, false⟩ } : nonStrictS3CSSC.AssociatedCatGroup) ⟶
      { obj := ⟨1, 1, false⟩ }) := by
  have h1 : Nonempty (({ obj := ⟨1, 0, false⟩ } : nonStrictS3CSSC.AssociatedCatGroup) ⟶
      { obj := ⟨Equiv.swap 0 1, 0, false⟩ }) := by
    have hbasic : nonStrictS3CSSC.bdy (⟨Equiv.swap 0 1, false⟩ : NonStrictS3Dom) +
        (⟨1, 0, false⟩ : NonStrictS3Cod) = ⟨Equiv.swap 0 1, 0, false⟩ := by
      apply NonStrictS3Cod.ext
      · change Equiv.swap (0 : Fin 3) 1 * 1 = Equiv.swap 0 1; rw [mul_one]
      · change (0 : ZMod 2) + 0 = 0; simp
      · rfl
    refine ⟨AssociatedCatGroup.mkHom
      ⟨⟨1, 0, false⟩, ⟨Equiv.swap 0 1, false⟩, CGroup.SpecialCong.refl _,
        by rw [hbasic]; exact CGroup.SpecialCong.refl _⟩⟩
  have h2 : Nonempty (({ obj := ⟨1, 0, false⟩ } : nonStrictS3CSSC.AssociatedCatGroup) ⟶
      { obj := ⟨1, 0, true⟩ }) :=
    ⟨AssociatedCatGroup.ofSpecial (CGroup.SpecialCong.add_zero (⟨1, 0, true⟩ : NonStrictS3Cod))⟩
  refine ⟨h1, h2, ⟨fun f => ?_⟩⟩
  refine Quotient.inductionOn f fun p => ?_
  have hbdy := p.bdy_lbl_specialCong
  have hrel :
      CGroup.rel (nonStrictS3Bdy p.lbl)
        ((⟨1, 1, false⟩ : NonStrictS3Cod) + -(⟨1, 0, false⟩ : NonStrictS3Cod)) :=
    hbdy.to_rel
  change (0 : ZMod 2) = ((1 : ZMod 2) + -(0 : ZMod 2)) at hrel
  have h01 : (0 : ZMod 2) = 1 := by simpa using hrel
  exact absurd h01 (by decide)

/-- Direct concrete witness for Corollary 3.3 (`identIChoice`, `identIChoice_spec`,
`identIChoice_unique`, and `PreArrow.ofSpecial`) on the non-strict cssc-crossed module
`nonStrictS3CSSC`: for the non-trivial special congruence `h : SpecialCong ⟨1, 0, false⟩
⟨1, 0, true⟩`, the unique weakly specially congruent lift `identIChoice h` equals
`⟨1, false⟩ ≠ 0`, and `PreArrow.ofSpecial h` produces a concrete representative arrow with
middle object `⟨1, 0, false⟩` and label `⟨1, false⟩`. -/
theorem nonStrictS3CSSC_corollary3_3_witness :
    let r₀ : NonStrictS3Cod := ⟨1, 0, false⟩
    let r₁ : NonStrictS3Cod := ⟨1, 0, true⟩
    let h : CGroup.SpecialCong r₀ r₁ :=
      CGroup.SpecialCong.add_zero (⟨1, 0, true⟩ : NonStrictS3Cod)
    let p : AssociatedCatGroup.PreArrow (X := nonStrictS3CSSC) ⟨r₀⟩ ⟨r₁⟩ :=
      AssociatedCatGroup.PreArrow.ofSpecial (X := nonStrictS3CSSC) (r₁ := ⟨r₀⟩) (r₂ := ⟨r₁⟩) h
    AssociatedCatGroup.identIChoice (X := nonStrictS3CSSC) h = ⟨1, false⟩ ∧
    nonStrictS3CSSC.bdy p.lbl = r₁ + (-r₀) ∧
    p.mid = r₀ ∧ p.lbl = ⟨1, false⟩ ∧ p.lbl ≠ 0 := by
  intro r₀ r₁ h p
  have hws : nonStrictS3CSSC.WeakSpecialCong (⟨1, false⟩ : NonStrictS3Dom) 0 := by
    rw [nonStrictS3CSSC.weakSpecialCong_iff_of_isConnected]
    exact CGroup.SpecialCong.add_zero (⟨1, 0, true⟩ : NonStrictS3Cod)
  have hbdy : nonStrictS3CSSC.bdy (⟨1, false⟩ : NonStrictS3Dom) = r₁ + (-r₀) := by
    apply NonStrictS3Cod.ext
    · change (1 : Equiv.Perm (Fin 3)) = 1 * 1⁻¹
      simp
    · change (0 : ZMod 2) = 0 + -(0 : ZMod 2)
      simp
    · rfl
  have hid : AssociatedCatGroup.identIChoice (X := nonStrictS3CSSC) h = ⟨1, false⟩ :=
    (AssociatedCatGroup.identIChoice_unique (X := nonStrictS3CSSC) h ⟨hws, hbdy⟩).symm
  refine ⟨hid, (AssociatedCatGroup.identIChoice_spec (X := nonStrictS3CSSC) h).2, rfl, hid, ?_⟩
  intro h0
  exact Bool.false_ne_true (congrArg NonStrictS3Dom.tag (hid.symm.trans h0))

end CCrossedModule.Examples

/-! ### 8. Literal fixed-basepoint Identification II preserves `PreArrow.mid` and fails
Corollary 4.8 / Eq. (4.2) on non-strict c-groups -/

namespace Errata.Counterexample7

open CCrossedModule CCrossedModule.AssociatedCatGroup CCrossedModule.Examples

attribute [local instance]
  instCGroupNonStrictS3Dom instCGroupNonStrictS3Cod instActionNonStrictS3

/-- Literal fixed-basepoint Identification II (`IdentIIRel`) is already an equivalence relation
that strictly preserves `PreArrow.mid`. -/
theorem literalIdentII_preserves_mid {M : Type u} {N : Type v}
    [CGroup M] [CGroup N] [CGroupAction N M] {X : CCrossedModule M N} [X.IsCSSC]
    {r₁ r₂ : X.AssociatedCatGroup} {p q : PreArrow (X := X) r₁ r₂}
    (h : Relation.EqvGen (IdentIIRel (X := X) (r₁ := r₁) (r₂ := r₂)) p q) :
    p.mid = q.mid := by
  induction h with
  | rel _ _ hII => exact hII.1
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- On the non-strict cssc-crossed module `nonStrictS3CSSC`, taking `r₀ = ⟨1, 0, false⟩ ≠
⟨1, 0, true⟩ = r₁` with `δ : SpecialCong r₀ r₁`, the two representatives
`(PreArrow.ofSpecial δ).comp p` and `p.preCompSpecial δ` (for `p = PreArrow.basic r₁ 0`) have
weakly specially congruent labels yet distinct middle objects `r₀ ≠ r₁`, so they are not
identified by literal fixed-basepoint Identification II alone. -/
theorem literalIdentII_not_cor4_8 :
    ∃ (r₁ r₂ : nonStrictS3CSSC.AssociatedCatGroup)
      (p q : PreArrow (X := nonStrictS3CSSC) r₁ r₂),
      nonStrictS3CSSC.WeakSpecialCong p.lbl q.lbl ∧
      ¬ Relation.EqvGen (IdentIIRel (X := nonStrictS3CSSC) (r₁ := r₁) (r₂ := r₂)) p q := by
  let r₀ : nonStrictS3CSSC.AssociatedCatGroup := ⟨⟨1, 0, false⟩⟩
  let r₁ : nonStrictS3CSSC.AssociatedCatGroup := ⟨⟨1, 0, true⟩⟩
  have hδ : CGroup.SpecialCong r₀.obj r₁.obj :=
    CGroup.SpecialCong.add_zero (⟨1, 0, true⟩ : NonStrictS3Cod)
  let base : PreArrow (X := nonStrictS3CSSC) r₁ ⟨nonStrictS3CSSC.bdy 0 + r₁.obj⟩ :=
    PreArrow.basic r₁.obj 0
  let p := (PreArrow.ofSpecial hδ).comp base
  let q := base.preCompSpecial hδ
  refine ⟨r₀, ⟨nonStrictS3CSSC.bdy 0 + r₁.obj⟩, p, q, ?_, ?_⟩
  · exact (ArrowRel.to_weakSpecialCong (Relation.EqvGen.rel _ _
      (ArrowStep.baseShift (BaseShiftRel.mk hδ base))))
  · intro hII
    have hmid : p.mid = q.mid := literalIdentII_preserves_mid hII
    have htag : false = true := congrArg NonStrictS3Cod.tag hmid
    exact Bool.false_ne_true htag

end Errata.Counterexample7

end Papers.arxiv_2402_07286
