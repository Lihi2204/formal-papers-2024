module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Byard, Brian Cai, Nathan P.
   Jones, Lucy H. Vuong, David N. Yetter, "On Profinite Quandles", arXiv:2406.15387v1,
   https://arxiv.org/abs/2406.15387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quandle.Basic
public import PaperLib.Algebra.Quandle.Constructions
public import PaperLib.Algebra.Quandle.EnvelopingGroup
public import PaperLib.Algebra.Quandle.Subrack
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Maps.Basic

import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Basic Quandle Theory and Finite Right Coset Quandles

Formalization of Section 2 and the foundational right-coset quandle construction from Section 5 of
Byard, Cai, Jones, Vuong, and Yetter, *On Profinite Quandles* (`arXiv:2406.15387v1`), proved under
standard Lean axioms.

Mathlib's `Shelf` and `Quandle` typeclasses use a left-distributive left action `y ◃ x`. Throughout
this module we work with the canonical right-action bridge `rAct x y := y ◃ x` and
`rInvAct x y := y ◃⁻¹ x`, under which `Quandle`, `ShelfHom`, `ShelfEquiv`, `Subquandle`,
`Shelf.Trivial`, `Quandle.AddCore`, `Quandle.Core`, and `Rack.IsInvolutory` match the paper's
right-distributive axioms **(Q1)**–**(Q3)** verbatim.

## Main declarations

- `rAct`, `rInvAct`, `rAct_self`, `rInvAct_rAct`, `rAct_rInvAct`, `rAct_self_distrib`,
  `rActEquiv`, `rackOfRightBijective`, `quandleOfRightOps`: right-action quandle interface
  matching **(Q1)**–**(Q3)** and equivalence with bijective right translations.
- `TaitQuandle`, `taitEquivDihedralThree`, `rAct_trivial`, `RightConj`, `Adconj`, `toAdconj`,
  `adconjHomEquiv`, `isInvolutory_iff_rAct`, `rAct_addCore`, `AdTak`, `toAdTak`, `adTakHomEquiv`,
  `rAct_core`, `coreAddEquivAddCore`, `paperCoreOp`: Tait quandle, trivial quandle, right
  conjugation quandle and its left adjoint `Adconj`, involutory quandles (kei), Takasaki quandles
  and their left adjoint `AdTak`, and core quandles with counterexamples to the uninverted formula
  `(x, y) ↦ x * y⁻¹ * x`.
- `subquandle_inter`, `generatedSubquandle_eq_sInf`, `coe_generatedSubquandle`, `RightAut`,
  `symmAut`, `RightInn`, `RightInn.instNormal`, `rightInn_eq_closure_symmAut`, `rAutSmul`,
  `rInnSmul`, `rightInnStabilizer`, `IsAlgConnected`, `isAlgConnected_iff_isConnected`: subquandle
  intersections, generated subquandles, right-acting automorphism and inner automorphism groups,
  normality of inner automorphisms, and algebraic connectedness.
- `IsCentralInSubgroup`, `RightCosetQuandle`, `RightCosetQuandle.instQuandle`,
  `RightCosetQuandle.map`, `RightCosetQuandle.surjective_map`,
  `rightCosetEquivConnected`, `rightAutToPerm`, `RightCosetQuandle.isAlgConnected_of_generators`:
  right coset quandles, functoriality along group homomorphisms, and the Ehrman et al.
  characterization of finite algebraically connected quandles.
- `rAct_prod`, `rAct_pi`, `DisjointUnion`, `DisjointUnion.lift`, `AugmentedQuandle`,
  `adconjAugmentedQuandle`, `existsUnique_adconj_augmentation_hom`: binary and indexed product
  quandles, disjoint union quandles with their universal property, and augmented quandles with
  Joyce's universal augmentation theorem.

## Source correspondence

`main.tex` (`arXiv:2406.15387v1`, `\section{Basic Quandle Theory}`,
lines 503–680, and right coset quandles in `\section{(Profinitely) Algebraically Connected ...}`,
lines 1270–1317).
-/

@[expose] public section
open scoped Quandles
namespace Papers.arxiv_2406_15387
/-! ### 1. Right-Action Quandle Interface -/
section RightActionInterface

/-- Right-action view `x ◁ y := y ◃ x` of a Mathlib shelf operation. -/
def rAct {Q : Type*} [Shelf Q] (x y : Q) : Q := y ◃ x
/-- Definitional unfolding of `rAct`. -/
theorem rAct_def {Q : Type*} [Shelf Q] (x y : Q) : rAct x y = y ◃ x := rfl
/-- Right-action view `x ◁⁻¹ y := y ◃⁻¹ x` of a Mathlib inverse rack operation. -/
def rInvAct {Q : Type*} [Rack Q] (x y : Q) : Q := y ◃⁻¹ x
/-- Definitional unfolding of `rInvAct`. -/
theorem rInvAct_def {Q : Type*} [Rack Q] (x y : Q) : rInvAct x y = y ◃⁻¹ x := rfl
/-- **(Q1)** Idempotence of the right quandle operation: `x ◁ x = x`. -/
@[simp, grind =] theorem rAct_self {Q : Type*} [Quandle Q] (x : Q) : rAct x x = x := Quandle.fix
/-- **(Q2)** First right-invertibility identity: `(x ◁ y) ◁⁻¹ y = x`. -/
@[simp, grind =] theorem rInvAct_rAct {Q : Type*} [Rack Q] (x y : Q) :
    rInvAct (rAct x y) y = x := Rack.invAct_act_eq y x
/-- **(Q2)** Second right-invertibility identity: `(x ◁⁻¹ y) ◁ y = x`. -/
@[simp, grind =] theorem rAct_rInvAct {Q : Type*} [Rack Q] (x y : Q) :
    rAct (rInvAct x y) y = x := Rack.act_invAct_eq y x
/-- **(Q3)** Right self-distributivity: `(x ◁ y) ◁ z = (x ◁ z) ◁ (y ◁ z)`. -/
theorem rAct_self_distrib {Q : Type*} [Shelf Q] (x y z : Q) :
    rAct (rAct x y) z = rAct (rAct x z) (rAct y z) := Shelf.self_distrib
/-- Right translation `x ↦ x ◁ y` as an equivalence on a rack `Q`. -/
def rActEquiv {Q : Type*} [Rack Q] (y : Q) : Q ≃ Q where
  toFun x := rAct x y; invFun x := rInvAct x y
  left_inv x := rInvAct_rAct x y; right_inv x := rAct_rInvAct x y
/-- Evaluation of `rActEquiv y` on `x`. -/
@[simp, grind =] theorem rActEquiv_apply {Q : Type*} [Rack Q] (y x : Q) :
    rActEquiv y x = rAct x y := rfl
/-- Evaluation of `(rActEquiv y).symm` on `x`. -/
@[simp, grind =] theorem rActEquiv_symm_apply {Q : Type*} [Rack Q] (y x : Q) :
    (rActEquiv y).symm x = rInvAct x y := rfl
/-- Right-action cancellation `x₁ ◁ y = x₂ ◁ y ↔ x₁ = x₂` in a rack. -/
theorem rAct_right_cancel {Q : Type*} [Rack Q] {x₁ x₂ y : Q} :
    rAct x₁ y = rAct x₂ y ↔ x₁ = x₂ := (rActEquiv y).injective.eq_iff

/-- Builds a `Rack Q` from a single right-distributive operation `rOp : Q → Q → Q` whose right
translations `x ↦ rOp x y` are all bijective. -/
@[instance_reducible]
noncomputable def rackOfRightBijective (Q : Type*) (rOp : Q → Q → Q)
    (hdistrib : ∀ x y z : Q, rOp (rOp x y) z = rOp (rOp x z) (rOp y z))
    (hbij : ∀ y : Q, Function.Bijective (fun x ↦ rOp x y)) : Rack Q where
  act y x := rOp x y; self_distrib := hdistrib _ _ _; invAct y x := Function.surjInv (hbij y).2 x
  left_inv y x := (hbij y).1 (Function.surjInv_eq (hbij y).2 (rOp x y))
  right_inv y x := Function.surjInv_eq (hbij y).2 x
/-- Evaluation of `rAct` for the rack built by `rackOfRightBijective`. -/
theorem rackOfRightBijective_rAct {Q : Type*} (rOp : Q → Q → Q)
    (hdistrib : ∀ x y z : Q, rOp (rOp x y) z = rOp (rOp x z) (rOp y z))
    (hbij : ∀ y : Q, Function.Bijective (fun x ↦ rOp x y)) (x y : Q) :
    @rAct Q (rackOfRightBijective Q rOp hdistrib hbij).toShelf x y = rOp x y := rfl

/-- Builds a `Quandle Q` from explicit right operations `(rOp, rInvOp)` satisfying
**(Q1)**–**(Q3)**. -/
@[instance_reducible]
def quandleOfRightOps (Q : Type*) (rOp rInvOp : Q → Q → Q) (h1 : ∀ x : Q, rOp x x = x)
    (h2l : ∀ x y : Q, rInvOp (rOp x y) y = x) (h2r : ∀ x y : Q, rOp (rInvOp x y) y = x)
    (h3 : ∀ x y z : Q, rOp (rOp x y) z = rOp (rOp x z) (rOp y z)) : Quandle Q where
  act y x := rOp x y; self_distrib := h3 _ _ _; invAct y x := rInvOp x y
  left_inv y x := h2l x y; right_inv y x := h2r x y; fix {x} := h1 x
/-- Evaluation of `rAct` for the quandle built by `quandleOfRightOps`. -/
theorem quandleOfRightOps_rAct {Q : Type*} (rOp rInvOp : Q → Q → Q)
    (h1 : ∀ x : Q, rOp x x = x) (h2l : ∀ x y : Q, rInvOp (rOp x y) y = x)
    (h2r : ∀ x y : Q, rOp (rInvOp x y) y = x)
    (h3 : ∀ x y z : Q, rOp (rOp x y) z = rOp (rOp x z) (rOp y z)) (x y : Q) :
    @rAct Q (quandleOfRightOps Q rOp rInvOp h1 h2l h2r h3).toShelf x y = rOp x y := rfl
/-- Evaluation of `rInvAct` for the quandle built by `quandleOfRightOps`. -/
theorem quandleOfRightOps_rInvAct {Q : Type*} (rOp rInvOp : Q → Q → Q)
    (h1 : ∀ x : Q, rOp x x = x) (h2l : ∀ x y : Q, rInvOp (rOp x y) y = x)
    (h2r : ∀ x y : Q, rOp (rInvOp x y) y = x)
    (h3 : ∀ x y z : Q, rOp (rOp x y) z = rOp (rOp x z) (rOp y z)) (x y : Q) :
    @rInvAct Q (quandleOfRightOps Q rOp rInvOp h1 h2l h2r h3).toRack x y = rInvOp x y := rfl

/-- Any shelf homomorphism preserves the right action `rAct`. -/
@[simp, grind =] theorem map_rAct {Q₁ Q₂ : Type*} [Shelf Q₁] [Shelf Q₂] (f : Q₁ →◃ Q₂)
    (x y : Q₁) : f (rAct x y) = rAct (f x) (f y) := f.map_act
/-- Any shelf homomorphism between racks preserves the right inverse action `rInvAct`. -/
@[simp, grind =] theorem map_rInvAct {Q₁ Q₂ : Type*} [Rack Q₁] [Rack Q₂] (f : Q₁ →◃ Q₂)
    (x y : Q₁) : f (rInvAct x y) = rInvAct (f x) (f y) := ShelfHom.map_invAct f y x
/-- Any shelf equivalence preserves the right action `rAct`. -/
@[simp, grind =] theorem equiv_map_rAct {Q₁ Q₂ : Type*} [Shelf Q₁] [Shelf Q₂] (e : Q₁ ≃◃ Q₂)
    (x y : Q₁) : e (rAct x y) = rAct (e x) (e y) := e.map_act y x
/-- Any shelf equivalence between racks preserves the right inverse action `rInvAct`. -/
@[simp, grind =] theorem equiv_map_rInvAct {Q₁ Q₂ : Type*} [Rack Q₁] [Rack Q₂] (e : Q₁ ≃◃ Q₂)
    (x y : Q₁) : e (rInvAct x y) = rInvAct (e x) (e y) := e.map_invAct y x

end RightActionInterface

/-! ### 2. Section 2 Examples & Universal Left Adjoints -/

section ExamplesAndAdjoints

/-- Carrier of the 3-element Tait quandle, representing `{1, 2, 3}` via `Fin 3`. -/
@[ext] structure TaitQuandle where
  /-- Wraps a `Fin 3` residue into `TaitQuandle`. -/
  ofFin ::
  /-- Extracts the underlying `Fin 3` index (`0, 1, 2` for `1, 2, 3`). -/
  val : Fin 3
deriving DecidableEq

namespace TaitQuandle
/-- Canonical equivalence between `TaitQuandle` and `Fin 3`. -/
def equivFin : TaitQuandle ≃ Fin 3 := ⟨val, ofFin, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Evaluation of `TaitQuandle.equivFin`. -/
@[simp, grind =] theorem equivFin_apply (x : TaitQuandle) : equivFin x = x.val := rfl
/-- Evaluation of `(TaitQuandle.equivFin).symm`. -/
@[simp, grind =] theorem equivFin_symm_apply (i : Fin 3) : equivFin.symm i = ofFin i := rfl
/-- `TaitQuandle` is nonempty. -/
instance instNonempty : Nonempty TaitQuandle := ⟨ofFin 0⟩
/-- `TaitQuandle` is inhabited by `ofFin 0`. -/
instance instInhabited : Inhabited TaitQuandle := ⟨ofFin 0⟩
/-- `TaitQuandle` is finite with cardinality `3`. -/
instance instFintype : Fintype TaitQuandle := Fintype.ofEquiv (Fin 3) equivFin.symm
/-- Explicit right operation for the 3-element Tait quandle matching the `3 × 3` table
(with `0, 1, 2` corresponding to `1, 2, 3`). -/
def rOp (x y : TaitQuandle) : TaitQuandle :=
  match x.val, y.val with
  | 0, 0 => ofFin 0 | 0, 1 => ofFin 2 | 0, 2 => ofFin 1
  | 1, 0 => ofFin 2 | 1, 1 => ofFin 1 | 1, 2 => ofFin 0
  | 2, 0 => ofFin 1 | 2, 1 => ofFin 0 | 2, 2 => ofFin 2
/-- Idempotence of `TaitQuandle.rOp`. -/
theorem rOp_self_eq (x : TaitQuandle) : rOp x x = x := by obtain ⟨i⟩ := x; fin_cases i <;> rfl
/-- Right involutivity of `TaitQuandle.rOp`. -/
theorem rOp_invol (x y : TaitQuandle) : rOp (rOp x y) y = x := by
  obtain ⟨i⟩ := x; obtain ⟨j⟩ := y; fin_cases i <;> fin_cases j <;> rfl
/-- Right self-distributivity of `TaitQuandle.rOp`. -/
theorem rOp_self_distrib (x y z : TaitQuandle) :
    rOp (rOp x y) z = rOp (rOp x z) (rOp y z) := by
  obtain ⟨i⟩ := x; obtain ⟨j⟩ := y; obtain ⟨k⟩ := z
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
/-- Quandle structure on `TaitQuandle`. -/
instance instQuandle : Quandle TaitQuandle :=
  quandleOfRightOps TaitQuandle rOp rOp rOp_self_eq rOp_invol rOp_invol rOp_self_distrib
/-- The right action on `TaitQuandle` equals `TaitQuandle.rOp`. -/
@[simp, grind =] theorem rAct_eq (x y : TaitQuandle) : rAct x y = rOp x y := rfl
/-- The right inverse action on `TaitQuandle` equals `TaitQuandle.rOp`. -/
@[simp, grind =] theorem rInvAct_eq (x y : TaitQuandle) : rInvAct x y = rOp x y := rfl
/-- `TaitQuandle` is involutory (a kei). -/
theorem isInvolutory : Rack.IsInvolutory TaitQuandle := fun y x ↦ rOp_invol x y
end TaitQuandle

/-- Canonical quandle isomorphism `TaitQuandle ≃◃ Quandle.Dihedral 3`. -/
def taitEquivDihedralThree : TaitQuandle ≃◃ Quandle.Dihedral 3 where
  toFun x := Quandle.Dihedral.ofZMod x.val
  invFun y := TaitQuandle.ofFin (Quandle.Dihedral.toZMod y)
  left_inv x := by obtain ⟨i⟩ := x; fin_cases i <;> rfl
  right_inv y := by fin_cases y <;> rfl
  map_act' := by
    intro y x; obtain ⟨i⟩ := x; obtain ⟨j⟩ := y; fin_cases i <;> fin_cases j <;> decide
/-- Evaluation of `taitEquivDihedralThree`. -/
@[simp, grind =] theorem taitEquivDihedralThree_apply (x : TaitQuandle) :
    taitEquivDihedralThree x = Quandle.Dihedral.ofZMod (x.val : ZMod 3) := by
  obtain ⟨i⟩ := x; fin_cases i <;> rfl
/-- Evaluation of `taitEquivDihedralThree.symm`. -/
@[simp, grind =] theorem taitEquivDihedralThree_symm_apply (y : Quandle.Dihedral 3) :
    taitEquivDihedralThree.symm y = TaitQuandle.ofFin (Quandle.Dihedral.toZMod y) := rfl

/-- On the trivial quandle `Shelf.Trivial S`, the right action satisfies `x ◁ y = x`. -/
@[simp, grind =] theorem rAct_trivial {S : Type*} (x y : Shelf.Trivial S) : rAct x y = x := rfl
/-- On the trivial quandle `Shelf.Trivial S`, the inverse right action satisfies
`x ◁⁻¹ y = x`. -/
@[simp, grind =] theorem rInvAct_trivial {S : Type*} (x y : Shelf.Trivial S) :
    rInvAct x y = x := rfl

/-- Type wrapper equipping a group `G` with the right conjugation quandle `g ◁ h = h⁻¹ * g * h`. -/
@[ext] structure RightConj (G : Type*) where
  /-- Wraps an element of `G` into `RightConj G`. -/
  ofVal ::
  /-- Extracts the underlying group element. -/
  val : G

namespace RightConj
section Carrier
variable {G : Type*}
/-- Extracting `.val` after `RightConj.ofVal` recovers `g`. -/
@[simp] theorem val_ofVal (g : G) : (ofVal g).val = g := rfl
/-- Wrapping `x.val` via `RightConj.ofVal` recovers `x`. -/
@[simp] theorem ofVal_val (x : RightConj G) : ofVal x.val = x := rfl
variable (G) in
/-- Canonical bijection between `RightConj G` and `G`. -/
def equiv : RightConj G ≃ G := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Evaluation of `RightConj.equiv G`. -/
@[simp, grind =] theorem equiv_apply (x : RightConj G) : equiv G x = x.val := rfl
/-- Evaluation of `(RightConj.equiv G).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (g : G) : (equiv G).symm g = ofVal g := rfl
/-- `RightConj G` is nonempty whenever `G` is nonempty. -/
instance instNonempty [h : Nonempty G] : Nonempty (RightConj G) := h.map ofVal
/-- `RightConj G` is inhabited by `ofVal 1` whenever `G` has `1`. -/
instance instInhabited [One G] : Inhabited (RightConj G) := ⟨ofVal 1⟩
/-- `RightConj G` is nontrivial whenever `G` is nontrivial. -/
instance instNontrivial [Nontrivial G] : Nontrivial (RightConj G) :=
  (equiv G).symm.injective.nontrivial
/-- `RightConj G` is finite whenever `G` is finite. -/
instance instFinite [Finite G] : Finite (RightConj G) := Finite.of_equiv G (equiv G).symm
/-- `RightConj G` carries a canonical `Fintype` structure whenever `G` does. -/
instance instFintype [Fintype G] : Fintype (RightConj G) := Fintype.ofEquiv G (equiv G).symm
/-- `RightConj G` inherits the topology induced by `val : RightConj G → G`. -/
instance instTopologicalSpace [TopologicalSpace G] : TopologicalSpace (RightConj G) :=
  TopologicalSpace.induced val inferInstance
/-- Canonical homeomorphism `RightConj G ≃ₜ G`. -/
def homeomorph (G : Type*) [TopologicalSpace G] : RightConj G ≃ₜ G where
  toEquiv := equiv G; continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id
/-- Evaluation of `RightConj.homeomorph G`. -/
@[simp, grind =] theorem homeomorph_apply [TopologicalSpace G] (x : RightConj G) :
    homeomorph G x = x.val := rfl
/-- Evaluation of `(RightConj.homeomorph G).symm`. -/
@[simp, grind =] theorem homeomorph_symm_apply [TopologicalSpace G] (g : G) :
    (homeomorph G).symm g = ofVal g := rfl
end Carrier

section Group
variable {G H K : Type*} [Group G] [Group H] [Group K]
/-- Right conjugation quandle structure on `RightConj G` with `g ◁ h = h⁻¹ * g * h`. -/
instance instQuandle : Quandle (RightConj G) :=
  quandleOfRightOps (RightConj G) (fun x y ↦ ofVal (y.val⁻¹ * x.val * y.val))
    (fun x y ↦ ofVal (y.val * x.val * y.val⁻¹))
    (fun _ ↦ RightConj.ext (by dsimp; group)) (fun _ _ ↦ RightConj.ext (by dsimp; group))
    (fun _ _ ↦ RightConj.ext (by dsimp; group)) (fun _ _ _ ↦ RightConj.ext (by dsimp; group))
/-- Forward right action on `RightConj G`: `x ◁ y = ofVal (y.val⁻¹ * x.val * y.val)`. -/
@[simp, grind =] theorem rAct_eq (x y : RightConj G) :
    rAct x y = ofVal (y.val⁻¹ * x.val * y.val) := rfl
/-- Inverse right action on `RightConj G`: `x ◁⁻¹ y = ofVal (y.val * x.val * y.val⁻¹)`. -/
@[simp, grind =] theorem rInvAct_eq (x y : RightConj G) :
    rInvAct x y = ofVal (y.val * x.val * y.val⁻¹) := rfl
/-- Mathlib left action on `RightConj G`: `y ◃ x = ofVal (y.val⁻¹ * x.val * y.val)`. -/
@[simp, grind =] theorem act_eq (y x : RightConj G) :
    y ◃ x = ofVal (y.val⁻¹ * x.val * y.val) := rfl
/-- Mathlib inverse left action on `RightConj G`: `y ◃⁻¹ x = ofVal (y.val * x.val * y.val⁻¹)`. -/
@[simp, grind =] theorem invAct_eq (y x : RightConj G) :
    y ◃⁻¹ x = ofVal (y.val * x.val * y.val⁻¹) := rfl
/-- Functorial action of `RightConj` on group homomorphisms `f : G →* H`. -/
def map (f : G →* H) : RightConj G →◃ RightConj H where
  toFun x := ofVal (f x.val); map_act' := by intro y x; ext; simp
/-- Evaluation of `RightConj.map f`. -/
@[simp, grind =] theorem map_apply (f : G →* H) (x : RightConj G) : map f x = ofVal (f x.val) := rfl
/-- `RightConj.map` preserves the identity homomorphism. -/
@[simp] theorem map_id : map (MonoidHom.id G) = ShelfHom.id (RightConj G) := by ext x; rfl
/-- Functoriality of `RightConj.map` under composition. -/
theorem map_comp (g : H →* K) (f : G →* H) : map (g.comp f) = (map g).comp (map f) := by ext x; rfl
/-- Every group isomorphism `e : G ≃* H` induces `RightConj G ≃◃ RightConj H`. -/
def mapEquiv (e : G ≃* H) : RightConj G ≃◃ RightConj H :=
  { (equiv G).trans (e.toEquiv.trans (equiv H).symm) with map_act' := by intro y x; ext; simp }
/-- Evaluation of `RightConj.mapEquiv e`. -/
@[simp, grind =] theorem mapEquiv_apply (e : G ≃* H) (x : RightConj G) :
    mapEquiv e x = ofVal (e x.val) := rfl
/-- Evaluation of `(RightConj.mapEquiv e).symm`. -/
@[simp, grind =] theorem mapEquiv_symm_apply (e : G ≃* H) (y : RightConj H) :
    (mapEquiv e).symm y = ofVal (e.symm y.val) := rfl
end Group
end RightConj

/-- Canonical quandle isomorphism `RightConj G ≃◃ Quandle.Conj G` via inversion `x ↦ x.val⁻¹`. -/
def rightConjEquivConj (G : Type*) [Group G] : RightConj G ≃◃ Quandle.Conj G where
  toFun x := x.val⁻¹
  invFun g := RightConj.ofVal g⁻¹
  left_inv x := by simp
  right_inv g := by simp
  map_act' := by
    intro y x; change (y.val⁻¹ * x.val * y.val)⁻¹ = (y.val⁻¹ : Quandle.Conj G) ◃ (x.val⁻¹ : _)
    rw [Quandle.conj_act_eq_conj]; group
/-- Evaluation of `rightConjEquivConj G`. -/
@[simp, grind =] theorem rightConjEquivConj_apply {G : Type*} [Group G] (x : RightConj G) :
    rightConjEquivConj G x = (x.val⁻¹ : Quandle.Conj G) := rfl
/-- Evaluation of `(rightConjEquivConj G).symm`. -/
@[simp, grind =] theorem rightConjEquivConj_symm_apply {G : Type*} [Group G] (g : Quandle.Conj G) :
    (rightConjEquivConj G).symm g = RightConj.ofVal (g : G)⁻¹ := rfl

/-- Universal right-conjugation enveloping group `Adconj Q := (Rack.EnvelGroup Q)ᵐᵒᵖ`,
representing `F(Q) / (x ◁ y ~ y⁻¹ * x * y)` left adjoint to `RightConj`. -/
def Adconj (Q : Type*) [Rack Q] : Type _ := (Rack.EnvelGroup Q)ᵐᵒᵖ
namespace Adconj
/-- Group instance on `Adconj Q`. -/
instance instGroup (Q : Type*) [Rack Q] : Group (Adconj Q) :=
  inferInstanceAs (Group (Rack.EnvelGroup Q)ᵐᵒᵖ)
/-- `Adconj Q` is inhabited. -/
instance instInhabited (Q : Type*) [Rack Q] : Inhabited (Adconj Q) := ⟨1⟩
end Adconj

/-- Canonical rack homomorphism `toAdconj Q : Q →◃ RightConj (Adconj Q)`. -/
def toAdconj (Q : Type*) [Rack Q] : Q →◃ RightConj (Adconj Q) where
  toFun x := RightConj.ofVal (MulOpposite.op (Rack.toEnvelGroup Q x))
  map_act' := by
    intro y x; ext
    change MulOpposite.op (Rack.toEnvelGroup Q (y ◃ x)) =
      (MulOpposite.op (Rack.toEnvelGroup Q y))⁻¹ * MulOpposite.op (Rack.toEnvelGroup Q x) *
        MulOpposite.op (Rack.toEnvelGroup Q y)
    rw [Rack.toEnvelGroup_act, ← MulOpposite.op_inv, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
      mul_assoc]
/-- Evaluation of `toAdconj Q` on `x : Q`. -/
@[simp, grind =] theorem toAdconj_apply {Q : Type*} [Rack Q] (x : Q) :
    toAdconj Q x = RightConj.ofVal (MulOpposite.op (Rack.toEnvelGroup Q x)) := rfl

private def adconjToOpEnvel {Q G : Type*} [Rack Q] [Group G] (φ : Adconj Q →* G) :
    Rack.EnvelGroup Q →* Gᵐᵒᵖ where
  toFun w := MulOpposite.op (φ (MulOpposite.op w : Adconj Q))
  map_one' := congrArg MulOpposite.op φ.map_one
  map_mul' w₁ w₂ := by
    have hmul : (MulOpposite.op (w₁ * w₂) : Adconj Q) =
        (MulOpposite.op w₂ : Adconj Q) * (MulOpposite.op w₁ : Adconj Q) := rfl
    change MulOpposite.op (φ (MulOpposite.op (w₁ * w₂) : Adconj Q)) =
      MulOpposite.op (φ (MulOpposite.op w₁ : Adconj Q)) *
        MulOpposite.op (φ (MulOpposite.op w₂ : Adconj Q))
    rw [hmul]; erw [φ.map_mul]; rfl

/-- Group-homomorphism extensionality on `Adconj Q`: maps agreeing on generators are equal. -/
@[ext] theorem Adconj.hom_ext {Q G : Type*} [Rack Q] [Group G] {φ ψ : Adconj Q →* G}
    (h : ∀ x : Q, φ (toAdconj Q x).val = ψ (toAdconj Q x).val) : φ = ψ := by
  have hop : adconjToOpEnvel φ = adconjToOpEnvel ψ := by ext x; exact congrArg MulOpposite.op (h x)
  ext w; induction w using MulOpposite.rec' with
  | _ u => exact congrArg MulOpposite.unop (DFunLike.congr_fun hop u)

/-- Converts a shelf homomorphism `f : Q →◃ RightConj G` into
`Q →◃ Quandle.Conj (ULift.{0} Gᵐᵒᵖ)`. -/
def rightConjToOpConj {Q G : Type*} [Rack Q] [Group G]
    (f : Q →◃ RightConj G) : Q →◃ Quandle.Conj (ULift.{0} Gᵐᵒᵖ) where
  toFun x := ULift.up.{0} (MulOpposite.op (f x).val)
  map_act' := by
    intro y x
    have hact := congrArg (fun z : RightConj G ↦ z.val) (f.map_act (x := y) (y := x))
    change (f (y ◃ x)).val = (f y).val⁻¹ * (f x).val * (f y).val at hact
    change ULift.up.{0} (MulOpposite.op (f (y ◃ x)).val) =
      (ULift.up.{0} (MulOpposite.op (f y).val) : Quandle.Conj (ULift.{0} Gᵐᵒᵖ)) ◃
        (ULift.up.{0} (MulOpposite.op (f x).val) : Quandle.Conj (ULift.{0} Gᵐᵒᵖ))
    rw [hact, Quandle.conj_act_eq_conj]; ext1
    change MulOpposite.op ((f y).val⁻¹ * (f x).val * (f y).val) =
      MulOpposite.op (f y).val * MulOpposite.op (f x).val * (MulOpposite.op (f y).val)⁻¹
    simp only [MulOpposite.op_inv, MulOpposite.op_mul, mul_assoc]

/-- Adjunction `(Adconj Q →* G) ≃ (Q →◃ RightConj G)` witnessing that `Adconj` is left adjoint to
`RightConj`. -/
def adconjHomEquiv (Q : Type*) [Rack Q] (G : Type*) [Group G] :
    (Adconj Q →* G) ≃ (Q →◃ RightConj G) where
  toFun φ := (RightConj.map φ).comp (toAdconj Q)
  invFun f :=
    let ψ : Rack.EnvelGroup Q →* ULift.{0} Gᵐᵒᵖ := Rack.toEnvelGroup.map (rightConjToOpConj f)
    { toFun := fun w ↦ (ψ (MulOpposite.unop w)).down.unop
      map_one' := by change (ψ 1).down.unop = 1; rw [ψ.map_one]; rfl
      map_mul' := fun w₁ w₂ ↦ by
        have hunop : MulOpposite.unop (w₁ * w₂ : Adconj Q) =
            MulOpposite.unop w₂ * MulOpposite.unop w₁ := rfl
        change (ψ (MulOpposite.unop (w₁ * w₂ : Adconj Q))).down.unop = _
        rw [hunop, ψ.map_mul]; rfl }
  left_inv φ := by
    ext x
    change (Rack.toEnvelGroup.map
      (rightConjToOpConj ((RightConj.map φ).comp (toAdconj Q)))
        (Rack.toEnvelGroup Q x)).down.unop = φ (toAdconj Q x).val
    rw [Rack.toEnvelGroup.map_toEnvelGroup]; rfl
  right_inv f := by
    ext x
    change (Rack.toEnvelGroup.map (rightConjToOpConj f)
      (Rack.toEnvelGroup Q x)).down.unop = (f x).val
    rw [Rack.toEnvelGroup.map_toEnvelGroup]; rfl
/-- Evaluation of `adconjHomEquiv Q G φ` on `x : Q`. -/
@[simp, grind =] theorem adconjHomEquiv_apply {Q G : Type*} [Rack Q] [Group G]
    (φ : Adconj Q →* G) (x : Q) :
    adconjHomEquiv Q G φ x = RightConj.ofVal (φ (toAdconj Q x).val) := rfl
/-- Evaluation of `(adconjHomEquiv Q G).symm f` on a generator `(toAdconj Q x).val`. -/
@[grind =] theorem adconjHomEquiv_symm_toAdconj {Q G : Type*} [Rack Q] [Group G]
    (f : Q →◃ RightConj G) (x : Q) :
    (adconjHomEquiv Q G).symm f (toAdconj Q x).val = (f x).val := by
  change (Rack.toEnvelGroup.map (rightConjToOpConj f)
    (Rack.toEnvelGroup Q x)).down.unop = (f x).val
  rw [Rack.toEnvelGroup.map_toEnvelGroup]; rfl

/-- Characterization of involutory racks (kei) in right-action form: `(x ◁ y) ◁ y = x`. -/
theorem isInvolutory_iff_rAct {Q : Type*} [Rack Q] :
    Rack.IsInvolutory Q ↔ ∀ x y : Q, rAct (rAct x y) y = x := by
  rw [Rack.isInvolutory_iff]; exact ⟨fun h x y ↦ h y x, fun h y x ↦ h x y⟩

/-- In the Takasaki quandle `Quandle.AddCore A` of an abelian group `A`, the right action equals
`2 • y - x`. -/
@[simp, grind =] theorem rAct_addCore {A : Type*} [AddCommGroup A] (x y : Quandle.AddCore A) :
    rAct x y = Quandle.AddCore.ofVal (2 • y.val - x.val) :=
  Quandle.AddCore.act_eq_two_nsmul_sub y x

/-- Subgroup of `FreeAbelianGroup Q` generated by the Takasaki relations
`(x ◁ y) - (2 • y - x)` for all `x, y : Q`. -/
def adTakRelSubgroup (Q : Type*) [Rack Q] : AddSubgroup (FreeAbelianGroup Q) :=
  AddSubgroup.closure
    { FreeAbelianGroup.of (rAct x y) - (2 • FreeAbelianGroup.of y - FreeAbelianGroup.of x) |
      (x : Q) (y : Q) }
/-- Membership of each defining Takasaki generator relation in `adTakRelSubgroup Q`. -/
theorem adTakRel_mem {Q : Type*} [Rack Q] (x y : Q) :
    FreeAbelianGroup.of (rAct x y) - (2 • FreeAbelianGroup.of y - FreeAbelianGroup.of x) ∈
      adTakRelSubgroup Q := AddSubgroup.subset_closure ⟨x, y, rfl⟩
/-- Left adjoint `AdTak Q := FreeAbelianGroup Q ⧸ adTakRelSubgroup Q` to `Quandle.AddCore`. -/
abbrev AdTak (Q : Type*) [Rack Q] : Type _ := FreeAbelianGroup Q ⧸ adTakRelSubgroup Q

namespace AdTak
/-- Quotient projection `FreeAbelianGroup Q →+ AdTak Q`. -/
def mk' (Q : Type*) [Rack Q] : FreeAbelianGroup Q →+ AdTak Q :=
  QuotientAddGroup.mk' (adTakRelSubgroup Q)
/-- Defining relation `mk' Q (of (x ◁ y)) = 2 • mk' Q (of y) - mk' Q (of x)` in `AdTak Q`. -/
theorem mk'_of_rAct {Q : Type*} [Rack Q] (x y : Q) :
    mk' Q (FreeAbelianGroup.of (rAct x y)) =
      2 • mk' Q (FreeAbelianGroup.of y) - mk' Q (FreeAbelianGroup.of x) := by
  rw [← sub_eq_zero, ← map_nsmul, ← map_sub, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (adTakRel_mem x y)
end AdTak

/-- Canonical rack homomorphism `toAdTak Q : Q →◃ Quandle.AddCore (AdTak Q)`. -/
def toAdTak (Q : Type*) [Rack Q] : Q →◃ Quandle.AddCore (AdTak Q) where
  toFun x := Quandle.AddCore.ofVal (AdTak.mk' Q (FreeAbelianGroup.of x))
  map_act' := by
    intro y x; ext
    change AdTak.mk' Q (FreeAbelianGroup.of (rAct x y)) =
      AdTak.mk' Q (FreeAbelianGroup.of y) - AdTak.mk' Q (FreeAbelianGroup.of x) +
        AdTak.mk' Q (FreeAbelianGroup.of y)
    rw [AdTak.mk'_of_rAct, two_nsmul]; abel
/-- Evaluation of `toAdTak Q` on `x : Q`. -/
@[simp, grind =] theorem toAdTak_apply {Q : Type*} [Rack Q] (x : Q) :
    toAdTak Q x = Quandle.AddCore.ofVal (AdTak.mk' Q (FreeAbelianGroup.of x)) := rfl

/-- Additive-homomorphism extensionality on `AdTak Q`: maps agreeing on generators are equal. -/
@[ext] theorem AdTak.hom_ext {Q A : Type*} [Rack Q] [AddCommGroup A] {φ ψ : AdTak Q →+ A}
    (h : ∀ x : Q, φ (toAdTak Q x).val = ψ (toAdTak Q x).val) : φ = ψ := by
  have hcomp : φ.comp (AdTak.mk' Q) = ψ.comp (AdTak.mk' Q) := by ext x; exact h x
  exact QuotientAddGroup.addMonoidHom_ext (N := adTakRelSubgroup Q) hcomp

/-- Kernel containment for the Takasaki relation subgroup. -/
lemma adTakLift_ker {Q A : Type*} [Rack Q] [AddCommGroup A] (f : Q →◃ Quandle.AddCore A) :
    adTakRelSubgroup Q ≤ (FreeAbelianGroup.lift (fun x ↦ (f x).val)).ker := by
  refine (AddSubgroup.closure_le _).mpr ?_; rintro _ ⟨x, y, rfl⟩
  change FreeAbelianGroup.lift (fun x ↦ (f x).val) _ = 0
  rw [map_sub, map_sub, map_nsmul,
    FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of]
  have hact : (f (rAct x y)).val = 2 • (f y).val - (f x).val := by
    have hm := congrArg Quandle.AddCore.val (map_rAct f x y)
    simpa only [rAct_addCore, Quandle.AddCore.val_ofVal] using hm
  rw [hact, sub_self]

/-- Lifts a quandle map `f : Q →◃ Quandle.AddCore A` to an additive homomorphism `AdTak Q →+ A`. -/
def adTakLift {Q A : Type*} [Rack Q] [AddCommGroup A] (f : Q →◃ Quandle.AddCore A) :
    AdTak Q →+ A :=
  QuotientAddGroup.lift (adTakRelSubgroup Q) (FreeAbelianGroup.lift fun x ↦ (f x).val)
    (adTakLift_ker f)
/-- Evaluation of `adTakLift f` on a generator `(toAdTak Q x).val`. -/
theorem adTakLift_toAdTak {Q A : Type*} [Rack Q] [AddCommGroup A]
    (f : Q →◃ Quandle.AddCore A) (x : Q) : adTakLift f (toAdTak Q x).val = (f x).val := by
  exact QuotientAddGroup.lift_mk (adTakRelSubgroup Q) (adTakLift_ker f)
    (FreeAbelianGroup.of x) |>.trans (FreeAbelianGroup.lift_apply_of _ _)
/-- Adjunction `(AdTak Q →+ A) ≃ (Q →◃ Quandle.AddCore A)` witnessing that `AdTak` is left
adjoint to `Quandle.AddCore`. -/
def adTakHomEquiv (Q : Type*) [Rack Q] (A : Type*) [AddCommGroup A] :
    (AdTak Q →+ A) ≃ (Q →◃ Quandle.AddCore A) where
  toFun φ := (Quandle.AddCore.map φ).comp (toAdTak Q); invFun := adTakLift
  left_inv φ := by ext x; exact adTakLift_toAdTak ((Quandle.AddCore.map φ).comp (toAdTak Q)) x
  right_inv f := by ext x; exact adTakLift_toAdTak f x
/-- Evaluation of `adTakHomEquiv Q A φ` on `x : Q`. -/
@[simp, grind =] theorem adTakHomEquiv_apply {Q A : Type*} [Rack Q] [AddCommGroup A]
    (φ : AdTak Q →+ A) (x : Q) :
    adTakHomEquiv Q A φ x = Quandle.AddCore.ofVal (φ (toAdTak Q x).val) := rfl
/-- Evaluation of `(adTakHomEquiv Q A).symm f` on a generator `(toAdTak Q x).val`. -/
@[grind =] theorem adTakHomEquiv_symm_toAdTak {Q A : Type*} [Rack Q] [AddCommGroup A]
    (f : Q →◃ Quandle.AddCore A) (x : Q) :
    (adTakHomEquiv Q A).symm f (toAdTak Q x).val = (f x).val := adTakLift_toAdTak f x

/-- In `Quandle.Core G`, `x ◁ y = ofVal (y.val * x.val⁻¹ * y.val)`. -/
@[simp, grind =] theorem rAct_core {G : Type*} [Group G] (x y : Quandle.Core G) :
    rAct x y = Quandle.Core.ofVal (y.val * x.val⁻¹ * y.val) := Quandle.Core.act_eq y x
/-- Canonical quandle isomorphism `Quandle.Core (Multiplicative A) ≃◃ Quandle.AddCore A`. -/
def coreAddEquivAddCore (A : Type*) [AddCommGroup A] :
    Quandle.Core (Multiplicative A) ≃◃ Quandle.AddCore A where
  toFun x := Quandle.AddCore.ofVal x.val.toAdd; invFun y := Quandle.Core.ofVal (.ofAdd y.val)
  left_inv _ := rfl; right_inv _ := rfl
  map_act' := by
    intro y x; ext
    change (y.val * x.val⁻¹ * y.val).toAdd = y.val.toAdd - x.val.toAdd + y.val.toAdd
    simp only [toAdd_mul, toAdd_inv, sub_eq_add_neg]
/-- Evaluation of `coreAddEquivAddCore A`. -/
@[simp, grind =] theorem coreAddEquivAddCore_apply {A : Type*} [AddCommGroup A]
    (x : Quandle.Core (Multiplicative A)) :
    coreAddEquivAddCore A x = Quandle.AddCore.ofVal x.val.toAdd := rfl

/-- Uninverted binary operation `(x, y) ↦ x * y⁻¹ * x` on a group `G`, contrasted with
`Quandle.Core G`. -/
def paperCoreOp {G : Type*} [Group G] (x y : G) : G := x * y⁻¹ * x
/-- `paperCoreOp` fails right-invertibility **(Q2)** on `Equiv.Perm (Fin 3)`. -/
theorem not_bijective_paperCoreOp_perm_fin3 :
    ¬ ∀ y : Equiv.Perm (Fin 3), Function.Bijective (fun x ↦ paperCoreOp x y) := by
  intro h; have hinj := (h (1 : Equiv.Perm (Fin 3))).1
  have heq : paperCoreOp (Equiv.swap (0 : Fin 3) 1) 1 = paperCoreOp 1 1 := by decide
  have hne : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
  exact hne (hinj heq)
/-- `paperCoreOp` fails right-invertibility **(Q2)** on `Multiplicative (ZMod 2)`. -/
theorem not_bijective_paperCoreOp_zmod2 :
    ¬ ∀ y : Multiplicative (ZMod 2), Function.Bijective (fun x ↦ paperCoreOp x y) := by
  intro h; have hinj := (h (Multiplicative.ofAdd 0)).1
  have heq : paperCoreOp (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd 0) =
      paperCoreOp (Multiplicative.ofAdd (0 : ZMod 2)) (Multiplicative.ofAdd 0) := by decide
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ Multiplicative.ofAdd (0 : ZMod 2) := by decide
  exact hne (hinj heq)
/-- On `Multiplicative (ZMod 5)`, `paperCoreOp` fails the kei identity `(x ◁ y) ◁ y = x`. -/
theorem not_involutory_paperCoreOp_zmod5 :
    ¬ ∀ x y : Multiplicative (ZMod 5), paperCoreOp (paperCoreOp x y) y = x := by
  intro h; exact absurd (h (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 0)) (by decide)

end ExamplesAndAdjoints

/-! ### 3. Subquandles, Right Automorphisms, Symmetries & Algebraic Connectedness -/

section SubquandlesAndAutomorphisms

/-- Intersection of two subquandles `Q₁` and `Q₂` of `Q` is a subquandle `Q₁ ⊓ Q₂`. -/
theorem subquandle_inter {Q : Type*} [Quandle Q] (Q₁ Q₂ : Subquandle Q) :
    ((Q₁ ⊓ Q₂ : Subquandle Q) : Set Q) = (Q₁ : Set Q) ∩ (Q₂ : Set Q) := Subrack.coe_inf Q₁ Q₂
/-- The subquandle generated by `S : Set Q` is `sInf {Q' : Subquandle Q | S ⊆ Q'}`. -/
theorem generatedSubquandle_eq_sInf {Q : Type*} [Quandle Q] (S : Set Q) :
    Subrack.closure S = sInf {Q' : Subquandle Q | S ⊆ Q'} := Subrack.closure_def S
/-- Underlying set of `Subrack.closure S` as an indexed intersection. -/
theorem coe_generatedSubquandle {Q : Type*} [Quandle Q] (S : Set Q) :
    ((Subrack.closure S : Subquandle Q) : Set Q) =
      ⋂ Q' ∈ {Q' : Subquandle Q | S ⊆ Q'}, (Q' : Set Q) := by
  rw [generatedSubquandle_eq_sInf, Subrack.coe_sInf]

/-- Right-acting automorphism group `RightAut Q := (Q ≃◃ Q)ᵐᵒᵖ`. -/
abbrev RightAut (Q : Type*) [Shelf Q] := (Q ≃◃ Q)ᵐᵒᵖ
/-- Right-acting evaluation `x · g := g.unop x` of `RightAut Q` on `Q`. -/
def rAutSmul {Q : Type*} [Shelf Q] (x : Q) (g : RightAut Q) : Q := g.unop x
/-- Definitional unfolding of `rAutSmul`. -/
theorem rAutSmul_def {Q : Type*} [Shelf Q] (x : Q) (g : RightAut Q) :
    rAutSmul x g = g.unop x := rfl
/-- Right-action identity law `x · 1 = x`. -/
@[simp, grind =] theorem rAutSmul_one {Q : Type*} [Shelf Q] (x : Q) :
    rAutSmul x (1 : RightAut Q) = x := rfl
/-- Right-action multiplication law `x · (g₁ * g₂) = (x · g₁) · g₂`. -/
@[simp, grind =] theorem rAutSmul_mul {Q : Type*} [Shelf Q] (x : Q) (g₁ g₂ : RightAut Q) :
    rAutSmul x (g₁ * g₂) = rAutSmul (rAutSmul x g₁) g₂ := rfl
/-- Right-action inverse cancellation `(x · g) · g⁻¹ = x`. -/
@[simp, grind =] theorem rAutSmul_inv_cancel {Q : Type*} [Shelf Q] (x : Q) (g : RightAut Q) :
    rAutSmul (rAutSmul x g) g⁻¹ = x := by rw [← rAutSmul_mul, mul_inv_cancel, rAutSmul_one]
/-- Right-action inverse cancellation `(x · g⁻¹) · g = x`. -/
@[simp, grind =] theorem rAutSmul_inv_cancel' {Q : Type*} [Shelf Q] (x : Q) (g : RightAut Q) :
    rAutSmul (rAutSmul x g⁻¹) g = x := by rw [← rAutSmul_mul, inv_mul_cancel, rAutSmul_one]
/-- Every `g : RightAut Q` acts as a shelf automorphism: `(x ◁ y) · g = (x · g) ◁ (y · g)`. -/
@[simp, grind =] theorem rAutSmul_rAct {Q : Type*} [Shelf Q] (x y : Q) (g : RightAut Q) :
    rAutSmul (rAct x y) g = rAct (rAutSmul x g) (rAutSmul y g) := g.unop.map_act y x

/-- Symmetry `S_y : x ↦ x ◁ y` viewed in `RightAut Q`. -/
def symmAut {Q : Type*} [Rack Q] (y : Q) : RightAut Q := MulOpposite.op (Rack.innerAut y)
/-- Evaluation of `rAutSmul x (symmAut y)` equals `rAct x y`. -/
@[simp, grind =] theorem rAutSmul_symmAut {Q : Type*} [Rack Q] (x y : Q) :
    rAutSmul x (symmAut y) = rAct x y := rfl
/-- Evaluation of `rAutSmul x (symmAut y)⁻¹` equals `rInvAct x y`. -/
@[simp, grind =] theorem rAutSmul_symmAut_inv {Q : Type*} [Rack Q] (x y : Q) :
    rAutSmul x (symmAut y)⁻¹ = rInvAct x y := rfl
/-- Conjugation equivariance of symmetries: `S_{x · g} = g⁻¹ * S_x * g` in `RightAut Q`. -/
@[simp, grind =] theorem symmAut_rAutSmul {Q : Type*} [Rack Q] (x : Q) (g : RightAut Q) :
    symmAut (rAutSmul x g) = g⁻¹ * symmAut x * g := by
  apply MulOpposite.unop_injective
  simp only [symmAut, rAutSmul, MulOpposite.unop_mul, MulOpposite.unop_inv, MulOpposite.unop_op]
  rw [← Rack.conj_innerAut g.unop x, mul_assoc]

/-- Right-acting inner automorphism group `RightInn Q ≤ RightAut Q`. -/
def RightInn (Q : Type*) [Rack Q] : Subgroup (RightAut Q) := (Rack.innerAutSubgroup Q).op
/-- `RightInn Q` is a normal subgroup of `RightAut Q` (Joyce's normality theorem). -/
instance RightInn.instNormal (Q : Type*) [Rack Q] : (RightInn Q).Normal :=
  inferInstanceAs ((Rack.innerAutSubgroup Q).op.Normal)
/-- `RightInn Q` is generated by the symmetries `{symmAut y | y : Q}`. -/
theorem rightInn_eq_closure_symmAut (Q : Type*) [Rack Q] :
    RightInn Q = Subgroup.closure (Set.range symmAut) := by
  rw [RightInn, Rack.innerAutSubgroup_def, Subgroup.op_closure]
  congr 1; ext g; simp only [Set.mem_preimage, Set.mem_range, symmAut]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, MulOpposite.unop_injective hy⟩,
    fun ⟨y, hy⟩ ↦ ⟨y, congrArg MulOpposite.unop hy⟩⟩
/-- Every symmetry `symmAut y` lies in `RightInn Q`. -/
theorem symmAut_mem_rightInn {Q : Type*} [Rack Q] (y : Q) : symmAut y ∈ RightInn Q :=
  Rack.innerAut_mem_innerAutSubgroup y
/-- Symmetry `symmInn y` bundled as an element of `RightInn Q`. -/
def symmInn {Q : Type*} [Rack Q] (y : Q) : RightInn Q := ⟨symmAut y, symmAut_mem_rightInn y⟩
/-- Underlying element of `symmInn y` in `RightAut Q`. -/
@[simp, grind =] theorem coe_symmInn {Q : Type*} [Rack Q] (y : Q) :
    ((symmInn y : RightInn Q) : RightAut Q) = symmAut y := rfl
/-- Right-acting evaluation `x · g := g.1.unop x` of `RightInn Q` on `Q`. -/
def rInnSmul {Q : Type*} [Rack Q] (x : Q) (g : RightInn Q) : Q := g.1.unop x
/-- Definitional unfolding of `rInnSmul`. -/
theorem rInnSmul_def {Q : Type*} [Rack Q] (x : Q) (g : RightInn Q) :
    rInnSmul x g = g.1.unop x := rfl
/-- Compatibility between `rInnSmul` and `rAutSmul`. -/
@[simp, grind =] theorem rInnSmul_eq_rAutSmul {Q : Type*} [Rack Q] (x : Q) (g : RightInn Q) :
    rInnSmul x g = rAutSmul x g.1 := rfl
/-- Identity law for `rInnSmul`: `x · 1 = x`. -/
@[simp, grind =] theorem rInnSmul_one {Q : Type*} [Rack Q] (x : Q) :
    rInnSmul x (1 : RightInn Q) = x := rfl
/-- Multiplication law for `rInnSmul`: `x · (g₁ * g₂) = (x · g₁) · g₂`. -/
@[simp, grind =] theorem rInnSmul_mul {Q : Type*} [Rack Q] (x : Q) (g₁ g₂ : RightInn Q) :
    rInnSmul x (g₁ * g₂) = rInnSmul (rInnSmul x g₁) g₂ := rfl
/-- Evaluation of `rInnSmul x (symmInn y)` equals `rAct x y`. -/
@[simp, grind =] theorem rInnSmul_symmInn {Q : Type*} [Rack Q] (x y : Q) :
    rInnSmul x (symmInn y) = rAct x y := rfl
/-- Conjugation equivariance in `RightInn Q`: `symmInn (x · g) = g⁻¹ * symmInn x * g`. -/
@[grind =] theorem symmInn_rInnSmul {Q : Type*} [Rack Q] (x : Q) (g : RightInn Q) :
    symmInn (rInnSmul x g) = g⁻¹ * symmInn x * g := by ext1; exact symmAut_rAutSmul x g.1

/-- Stabilizer subgroup of `q : Q` inside `RightInn Q` under `rInnSmul`. -/
def rightInnStabilizer {Q : Type*} [Rack Q] (q : Q) : Subgroup (RightInn Q) where
  carrier := {g : RightInn Q | rInnSmul q g = q}; one_mem' := rfl
  mul_mem' {g₁ g₂} hg₁ hg₂ := by change rInnSmul q (g₁ * g₂) = q; rw [rInnSmul_mul, hg₁, hg₂]
  inv_mem' {g} hg := by
    change rInnSmul q g⁻¹ = q
    have h := congrArg (fun z ↦ rInnSmul z g⁻¹) hg; simpa [← rInnSmul_mul] using h.symm
/-- Membership in `rightInnStabilizer q`. -/
@[simp, grind =] theorem mem_rightInnStabilizer {Q : Type*} [Rack Q] (q : Q) (g : RightInn Q) :
    g ∈ rightInnStabilizer q ↔ rInnSmul q g = q := Iff.rfl

/-- Algebraic connectedness: `Q` is nonempty with one orbit under `RightInn Q`. -/
def IsAlgConnected (Q : Type*) [Rack Q] : Prop :=
  Nonempty Q ∧ ∀ x y : Q, ∃ g : RightInn Q, rInnSmul x g = y
/-- Definitional unfolding of `IsAlgConnected`. -/
theorem isAlgConnected_def (Q : Type*) [Rack Q] :
    IsAlgConnected Q = (Nonempty Q ∧ ∀ x y : Q, ∃ g : RightInn Q, rInnSmul x g = y) := rfl
/-- Equivalence between `IsAlgConnected Q` and `Rack.IsConnected Q`. -/
@[simp] theorem isAlgConnected_iff_isConnected {Q : Type*} [Rack Q] :
    IsAlgConnected Q ↔ Rack.IsConnected Q := by
  rw [isAlgConnected_def, Rack.isConnected_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · obtain ⟨⟨g, hg⟩, hxy⟩ := h x y; exact ⟨⟨g.unop, hg⟩, hxy⟩
  · obtain ⟨⟨g, hg⟩, hxy⟩ := h x y; exact ⟨⟨MulOpposite.op g, hg⟩, hxy⟩

end SubquandlesAndAutomorphisms

/-! ### 4. Right Coset Quandles and Finite Connected Quandles -/

section RightCosetAndFiniteConnected

/-- Predicate asserting that `h : G` lies in the center of the subgroup `H ≤ G`. -/
class IsCentralInSubgroup {G : Type*} [Group G] (H : Subgroup G) (h : G) : Prop where
  /-- Membership of `h` in `H`. -/
  mem : h ∈ H
  /-- Centrality of `h` with respect to all elements of `H`. -/
  comm : ∀ k ∈ H, k * h = h * k
/-- Characterization of `IsCentralInSubgroup H h` via `Subgroup.center H`. -/
@[simp] theorem isCentralInSubgroup_iff {G : Type*} [Group G] (H : Subgroup G) (h : G) :
    IsCentralInSubgroup H h ↔ ∃ h' : H, h' ∈ Subgroup.center H ∧ (h' : G) = h := by
  constructor
  · rintro ⟨hmem, hcomm⟩
    exact ⟨⟨h, hmem⟩, Subgroup.mem_center_iff.mpr fun k ↦ Subtype.ext (hcomm k.1 k.2), rfl⟩
  · rintro ⟨⟨h', hh'mem⟩, hc, rfl⟩
    exact ⟨hh'mem, fun k hk ↦ congrArg Subtype.val ((Subgroup.mem_center_iff.mp hc) ⟨k, hk⟩)⟩
/-- `IsCentralInSubgroup` pushes forward along any group homomorphism `φ : G →* Γ`. -/
instance IsCentralInSubgroup.map {G Γ : Type*} [Group G] [Group Γ]
    (H : Subgroup G) (h : G) [IsCentralInSubgroup H h] (φ : G →* Γ) :
    IsCentralInSubgroup (H.map φ) (φ h) where
  mem := Subgroup.mem_map_of_mem φ IsCentralInSubgroup.mem
  comm := by rintro _ ⟨k, hk, rfl⟩; rw [← φ.map_mul, ← φ.map_mul, IsCentralInSubgroup.comm k hk]

/-- Carrier of the right coset quandle `H \ G` associated to `H ≤ G` and `h ∈ Z(H)`. -/
@[ext] structure RightCosetQuandle {G : Type*} [Group G] (H : Subgroup G) (h : G) where
  /-- Wraps a right coset in `Quotient (QuotientGroup.rightRel H)`. -/
  ofCoset ::
  /-- Extracts the underlying right coset. -/
  coset : Quotient (QuotientGroup.rightRel H)

namespace RightCosetQuandle
section Carrier
variable {G : Type*} [Group G] {H : Subgroup G} {h : G}
/-- Extracting `.coset` after `ofCoset` recovers `q`. -/
@[simp] theorem coset_ofCoset (q : Quotient (QuotientGroup.rightRel H)) :
    (ofCoset q : RightCosetQuandle H h).coset = q := rfl
/-- Wrapping `x.coset` via `ofCoset` recovers `x`. -/
@[simp] theorem ofCoset_coset (x : RightCosetQuandle H h) : ofCoset x.coset = x := rfl
variable (H h) in
/-- Canonical equivalence between `RightCosetQuandle H h` and
`Quotient (QuotientGroup.rightRel H)`. -/
def equivQuotient : RightCosetQuandle H h ≃ Quotient (QuotientGroup.rightRel H) :=
  ⟨coset, ofCoset, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Evaluation of `RightCosetQuandle.equivQuotient H h`. -/
@[simp, grind =] theorem equivQuotient_apply (x : RightCosetQuandle H h) :
    equivQuotient H h x = x.coset := rfl
/-- Evaluation of `(RightCosetQuandle.equivQuotient H h).symm`. -/
@[simp, grind =] theorem equivQuotient_symm_apply (q : Quotient (QuotientGroup.rightRel H)) :
    (equivQuotient H h).symm q = ofCoset q := rfl
variable (H h) in
/-- Canonical projection `G → RightCosetQuandle H h` sending `g` to `Hg`. -/
def mk (g : G) : RightCosetQuandle H h := ofCoset (Quotient.mk (QuotientGroup.rightRel H) g)
/-- Definitional unfolding of `RightCosetQuandle.mk`. -/
theorem mk_def (g : G) : mk H h g = ofCoset (Quotient.mk (QuotientGroup.rightRel H) g) := rfl
/-- Surjectivity of `RightCosetQuandle.mk H h`. -/
theorem mk_surjective : Function.Surjective (mk H h) := by
  intro x; obtain ⟨q⟩ := x; obtain ⟨g, rfl⟩ := Quotient.exists_rep q; exact ⟨g, rfl⟩
/-- Equality of right cosets `mk H h g₁ = mk H h g₂ ↔ g₂ * g₁⁻¹ ∈ H`. -/
theorem mk_eq_mk_iff {g₁ g₂ : G} : mk H h g₁ = mk H h g₂ ↔ g₂ * g₁⁻¹ ∈ H := by
  rw [RightCosetQuandle.ext_iff, mk, mk, coset_ofCoset, coset_ofCoset, Quotient.eq]
  exact QuotientGroup.rightRel_apply
/-- Induction principle for `RightCosetQuandle H h` along representatives `mk H h g`. -/
theorem ind {motive : RightCosetQuandle H h → Prop}
    (hmk : ∀ g : G, motive (mk H h g)) (x : RightCosetQuandle H h) : motive x := by
  obtain ⟨q⟩ := x; exact Quotient.inductionOn q hmk
/-- `RightCosetQuandle H h` is nonempty. -/
instance instNonempty : Nonempty (RightCosetQuandle H h) := ⟨mk H h 1⟩
/-- `RightCosetQuandle H h` is inhabited by `mk H h 1`. -/
instance instInhabited : Inhabited (RightCosetQuandle H h) := ⟨mk H h 1⟩
/-- `RightCosetQuandle H h` is finite whenever `G ⧸ H` is finite. -/
instance instFinite [Finite (G ⧸ H)] : Finite (RightCosetQuandle H h) :=
  Finite.of_equiv (G ⧸ H)
    ((QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm.trans (equivQuotient H h).symm)
/-- `RightCosetQuandle H h` carries a `Fintype` structure whenever the right quotient does. -/
instance instFintype [Fintype (Quotient (QuotientGroup.rightRel H))] :
    Fintype (RightCosetQuandle H h) :=
  Fintype.ofEquiv (Quotient (QuotientGroup.rightRel H)) (equivQuotient H h).symm
/-- Quotient topology on `RightCosetQuandle H h`. -/
instance instTopologicalSpace [TopologicalSpace G] : TopologicalSpace (RightCosetQuandle H h) :=
  TopologicalSpace.induced (equivQuotient H h) instTopologicalSpaceQuotient
/-- Canonical homeomorphism `RightCosetQuandle H h ≃ₜ Quotient (QuotientGroup.rightRel H)`. -/
def homeomorphQuotient (H : Subgroup G) (h : G) [TopologicalSpace G] :
    RightCosetQuandle H h ≃ₜ Quotient (QuotientGroup.rightRel H) where
  toEquiv := equivQuotient H h; continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id
/-- The canonical map `RightCosetQuandle.mk H h : G → RightCosetQuandle H h` is a quotient map. -/
theorem isQuotientMap_mk [TopologicalSpace G] : Topology.IsQuotientMap (mk H h) := by
  have hcomp : mk H h = (homeomorphQuotient H h).symm ∘ Quotient.mk (QuotientGroup.rightRel H) :=
    rfl
  rw [hcomp]; exact (homeomorphQuotient H h).symm.isQuotientMap.comp isQuotientMap_quot_mk
end Carrier

/-- Well-definedness of the right coset quandle operation on cosets of `H`. -/
lemma rOp_wellDefined {G : Type*} [Group G] {H : Subgroup G} {h : G} (z : G)
    (hcomm : ∀ k ∈ H, k * z = z * k) {g₁ g₂ k₁ k₂ : G}
    (hg : (QuotientGroup.rightRel H).r g₁ g₂) (hk : (QuotientGroup.rightRel H).r k₁ k₂) :
    mk H h (g₁ * k₁⁻¹ * z * k₁) = mk H h (g₂ * k₂⁻¹ * z * k₂) := by
  rw [QuotientGroup.rightRel_apply] at hg hk; rw [mk_eq_mk_iff]
  have hconj : k₂⁻¹ * z * k₂ = k₁⁻¹ * z * k₁ := by
    calc k₂⁻¹ * z * k₂ = k₁⁻¹ * (k₁ * k₂⁻¹ * z) * k₂ := by group
      _ = k₁⁻¹ * (z * (k₁ * k₂⁻¹)) * k₂ := by
        rw [hcomm (k₁ * k₂⁻¹) (by simpa using H.inv_mem hk)]
      _ = k₁⁻¹ * z * k₁ := by group
  have hid : g₂ * k₂⁻¹ * z * k₂ * (g₁ * k₁⁻¹ * z * k₁)⁻¹ = g₂ * g₁⁻¹ := by
    calc g₂ * k₂⁻¹ * z * k₂ * (g₁ * k₁⁻¹ * z * k₁)⁻¹
        = g₂ * (k₂⁻¹ * z * k₂) * (k₁⁻¹ * z * k₁)⁻¹ * g₁⁻¹ := by group
      _ = g₂ * (k₁⁻¹ * z * k₁) * (k₁⁻¹ * z * k₁)⁻¹ * g₁⁻¹ := by rw [hconj]
      _ = g₂ * g₁⁻¹ := by group
  rw [hid]; exact hg

/-- Centrality of `h⁻¹` in `H` from centrality of `h` in `H`. -/
lemma isCentral_inv {G : Type*} [Group G] {H : Subgroup G} {h : G}
    (hcomm : ∀ k ∈ H, k * h = h * k) : ∀ k ∈ H, k * h⁻¹ = h⁻¹ * k := fun k hk ↦ by
  simpa [mul_assoc] using congrArg (fun x ↦ h⁻¹ * x * h⁻¹) (hcomm k hk).symm

section QuandleStructure
variable {G : Type*} [Group G] {H : Subgroup G} {h : G} [IsCentralInSubgroup H h]

/-- Right coset quandle structure on `RightCosetQuandle H h`. -/
instance instQuandle : Quandle (RightCosetQuandle H h) :=
  quandleOfRightOps (RightCosetQuandle H h)
    (fun x y ↦ Quotient.liftOn₂ x.coset y.coset (fun g k ↦ mk H h (g * k⁻¹ * h * k))
      fun _ _ _ _ hg hk ↦ rOp_wellDefined h IsCentralInSubgroup.comm hg hk)
    (fun x y ↦ Quotient.liftOn₂ x.coset y.coset (fun g k ↦ mk H h (g * k⁻¹ * h⁻¹ * k))
      fun _ _ _ _ hg hk ↦ rOp_wellDefined h⁻¹ (isCentral_inv IsCentralInSubgroup.comm) hg hk)
    (fun x ↦ by
      induction x using ind with
      | hmk g =>
        change mk H h (g * g⁻¹ * h * g) = mk H h g; rw [mk_eq_mk_iff]
        have hid : g * (g * g⁻¹ * h * g)⁻¹ = h⁻¹ := by group
        rw [hid]; exact H.inv_mem IsCentralInSubgroup.mem)
    (fun x y ↦ by
      induction x using ind with
      | hmk g => induction y using ind with
        | hmk k => change mk H h ((g * k⁻¹ * h * k) * k⁻¹ * h⁻¹ * k) = mk H h g; congr 2; group)
    (fun x y ↦ by
      induction x using ind with
      | hmk g => induction y using ind with
        | hmk k => change mk H h ((g * k⁻¹ * h⁻¹ * k) * k⁻¹ * h * k) = mk H h g; congr 2; group)
    (fun x y z ↦ by
      induction x using ind with
      | hmk g => induction y using ind with
        | hmk k => induction z using ind with
          | hmk m =>
            change mk H h ((g * k⁻¹ * h * k) * m⁻¹ * h * m) =
              mk H h ((g * m⁻¹ * h * m) * (k * m⁻¹ * h * m)⁻¹ * h * (k * m⁻¹ * h * m))
            rw [mk_eq_mk_iff]
            have hprod :
                (g * m⁻¹ * h * m) * (k * m⁻¹ * h * m)⁻¹ * h * (k * m⁻¹ * h * m) *
                  ((g * k⁻¹ * h * k) * m⁻¹ * h * m)⁻¹ = 1 := by group
            rw [hprod]; exact H.one_mem)

/-- Forward right action on coset representatives: `mk H h g ◁ mk H h k = mk H h (g * k⁻¹ * h * k)`.
-/
@[simp, grind =] theorem rAct_mk (g k : G) :
    rAct (mk H h g) (mk H h k) = mk H h (g * k⁻¹ * h * k) := rfl
/-- Inverse right action on coset representatives:
`mk H h g ◁⁻¹ mk H h k = mk H h (g * k⁻¹ * h⁻¹ * k)`. -/
@[simp, grind =] theorem rInvAct_mk (g k : G) :
    rInvAct (mk H h g) (mk H h k) = mk H h (g * k⁻¹ * h⁻¹ * k) := rfl

omit [IsCentralInSubgroup H h] in
/-- Right multiplication of `G` on `RightCosetQuandle H h`: `(Hg) · x = H(gx)`. -/
def rCosetSmul (q : RightCosetQuandle H h) (x : G) : RightCosetQuandle H h :=
  Quotient.liftOn q.coset (fun g ↦ mk H h (g * x)) fun g₁ g₂ hg ↦ by
    have hrel : (QuotientGroup.rightRel H).r g₁ g₂ := hg
    rw [QuotientGroup.rightRel_apply] at hrel; rw [mk_eq_mk_iff]; simpa [mul_assoc] using hrel
omit [IsCentralInSubgroup H h] in
/-- Evaluation of `rCosetSmul` on `mk H h g`. -/
@[simp, grind =] theorem rCosetSmul_mk (g x : G) : rCosetSmul (mk H h g) x = mk H h (g * x) := rfl
omit [IsCentralInSubgroup H h] in
/-- Identity law for `rCosetSmul`: `q · 1 = q`. -/
@[simp, grind =] theorem rCosetSmul_one (q : RightCosetQuandle H h) : rCosetSmul q 1 = q := by
  induction q using ind with | hmk g => simp
omit [IsCentralInSubgroup H h] in
/-- Multiplication law for `rCosetSmul`: `q · (x * y) = (q · x) · y`. -/
@[simp, grind =] theorem rCosetSmul_mul (q : RightCosetQuandle H h) (x y : G) :
    rCosetSmul q (x * y) = rCosetSmul (rCosetSmul q x) y := by
  induction q using ind with | hmk g => simp [mul_assoc]
/-- `rCosetSmul · x` preserves `rAct`, hence acts by quandle automorphisms. -/
theorem rCosetSmul_rAct (q₁ q₂ : RightCosetQuandle H h) (x : G) :
    rCosetSmul (rAct q₁ q₂) x = rAct (rCosetSmul q₁ x) (rCosetSmul q₂ x) := by
  induction q₁ using ind with
  | hmk g => induction q₂ using ind with
    | hmk k =>
      change mk H h (g * k⁻¹ * h * k * x) = mk H h ((g * x) * (k * x)⁻¹ * h * (k * x))
      rw [mk_eq_mk_iff]
      have hprod :
          (g * x) * (k * x)⁻¹ * h * (k * x) * (g * k⁻¹ * h * k * x)⁻¹ = 1 := by group
      rw [hprod]; exact H.one_mem
end QuandleStructure

section Map
variable {G Γ : Type*} [Group G] [Group Γ]
/-- Functorial quandle homomorphism
`RightCosetQuandle H h →◃ RightCosetQuandle (H.map φ) (φ h)`. -/
def map (H : Subgroup G) (h : G) [IsCentralInSubgroup H h]
    (φ : G →* Γ) : RightCosetQuandle H h →◃ RightCosetQuandle (H.map φ) (φ h) where
  toFun q := Quotient.liftOn q.coset (fun g ↦ mk (H.map φ) (φ h) (φ g)) fun g₁ g₂ hg ↦ by
    have hrel : (QuotientGroup.rightRel H).r g₁ g₂ := hg
    rw [QuotientGroup.rightRel_apply] at hrel; rw [mk_eq_mk_iff, ← map_inv, ← map_mul]
    exact Subgroup.mem_map_of_mem φ hrel
  map_act' := by
    intro y x; induction x using ind with
    | hmk g => induction y using ind with
      | hmk k =>
        change mk (H.map φ) (φ h) (φ (g * k⁻¹ * h * k)) =
          mk (H.map φ) (φ h) (φ g * (φ k)⁻¹ * φ h * φ k)
        simp only [map_mul, map_inv, mul_assoc]
/-- Evaluation of `RightCosetQuandle.map H h φ` on a coset representative. -/
@[simp, grind =] theorem map_mk (H : Subgroup G) (h : G) [IsCentralInSubgroup H h]
    (φ : G →* Γ) (g : G) : map H h φ (mk H h g) = mk (H.map φ) (φ h) (φ g) := rfl
/-- If `φ : G →* Γ` is surjective, then `RightCosetQuandle.map H h φ` is surjective. -/
theorem surjective_map (H : Subgroup G) (h : G) [IsCentralInSubgroup H h]
    (φ : G →* Γ) (hφ : Function.Surjective φ) : Function.Surjective (map H h φ) := by
  intro y; induction y using ind with | hmk γ => obtain ⟨g, rfl⟩ := hφ γ; exact ⟨mk H h g, rfl⟩
end Map
end RightCosetQuandle

section FiniteConnectedCharacterization
/-- Faithful group homomorphism embedding `RightAut Q` into `(Equiv.Perm Q)ᵐᵒᵖ`. -/
def rightAutToPerm (Q : Type*) [Shelf Q] : RightAut Q →* (Equiv.Perm Q)ᵐᵒᵖ where
  toFun g := MulOpposite.op (ShelfEquiv.toPermHom Q g.unop); map_one' := rfl; map_mul' _ _ := rfl
/-- `rightAutToPerm Q` is injective. -/
theorem injective_rightAutToPerm (Q : Type*) [Shelf Q] : Function.Injective (rightAutToPerm Q) := by
  intro g₁ g₂ h; apply MulOpposite.unop_injective
  exact ShelfEquiv.toPermHom_injective Q (MulOpposite.op_injective h)
/-- Every finite rack `Q` has finite `RightAut Q`. -/
scoped instance instFiniteRightAut {Q : Type*} [Rack Q] [Finite Q] : Finite (RightAut Q) :=
  Finite.of_injective (MulOpposite.unop.comp (rightAutToPerm Q))
    (MulOpposite.unop_injective.comp (injective_rightAutToPerm Q))
/-- Every finite rack `Q` has finite `RightInn Q`. -/
instance instFiniteRightInn {Q : Type*} [Rack Q] [Finite Q] : Finite (RightInn Q) := Subtype.finite

/-- For an algebraically connected rack `Q` and `q : Q`, the right cosets of
`rightInnStabilizer q` biject with `Q` via `⟦g⟧ ↦ q · g`. -/
noncomputable def rightCosetEquivConnected {Q : Type*} [Rack Q] (hQ : IsAlgConnected Q) (q : Q) :
    Quotient (QuotientGroup.rightRel (rightInnStabilizer q)) ≃ Q :=
  Equiv.ofBijective
    (fun c ↦ Quotient.liftOn c (fun g ↦ rInnSmul q g) fun g₁ g₂ hg ↦ by
      have hrel : (QuotientGroup.rightRel (rightInnStabilizer q)).r g₁ g₂ := hg
      rw [QuotientGroup.rightRel_apply, mem_rightInnStabilizer] at hrel
      have h' := congrArg (fun z ↦ rInnSmul z g₁) hrel
      simpa [← rInnSmul_mul, mul_assoc] using h'.symm)
    ⟨fun c₁ c₂ hc ↦ by
      refine Quotient.inductionOn₂ c₁ c₂ (fun g₁ g₂ h ↦ Quotient.sound ?_) hc
      change (QuotientGroup.rightRel (rightInnStabilizer q)).r g₁ g₂
      rw [QuotientGroup.rightRel_apply, mem_rightInnStabilizer]
      change rInnSmul q g₁ = rInnSmul q g₂ at h
      have h' := congrArg (fun z ↦ rInnSmul z g₁⁻¹) h
      simpa [← rInnSmul_mul] using h'.symm,
    fun y ↦ let ⟨g, hg⟩ := hQ.2 q y; ⟨Quotient.mk _ g, hg⟩⟩

/-- Evaluation of `rightCosetEquivConnected hQ q` on a right coset `⟦g⟧`. -/
@[simp, grind =] theorem rightCosetEquivConnected_mk {Q : Type*} [Rack Q] (hQ : IsAlgConnected Q)
    (q : Q) (g : RightInn Q) :
    rightCosetEquivConnected hQ q (Quotient.mk (QuotientGroup.rightRel (rightInnStabilizer q)) g) =
      rInnSmul q g := rfl
/-- Right-action equivariance of `rightCosetEquivConnected`. -/
theorem rightCosetEquivConnected_smul {Q : Type*} [Rack Q] (hQ : IsAlgConnected Q) (q : Q)
    (g k : RightInn Q) :
    rightCosetEquivConnected hQ q
        (Quotient.mk (QuotientGroup.rightRel (rightInnStabilizer q)) (g * k)) =
      rInnSmul (rightCosetEquivConnected hQ q
        (Quotient.mk (QuotientGroup.rightRel (rightInnStabilizer q)) g)) k := by
  simp only [rightCosetEquivConnected_mk, rInnSmul_mul]

/-- In a finite algebraically connected rack `Q`, `|Q|` divides `|RightInn Q|`. -/
theorem card_dvd_card_rightInn {Q : Type*} [Rack Q] [Fintype Q] (hQ : IsAlgConnected Q) :
    Fintype.card Q ∣ Nat.card (RightInn Q) := by
  obtain ⟨q⟩ := hQ.1; let H := rightInnStabilizer q
  have hcard : Nat.card (Quotient (QuotientGroup.rightRel H)) = Fintype.card Q :=
    (Nat.card_congr (rightCosetEquivConnected hQ q)).trans Nat.card_eq_fintype_card
  have hquot : Nat.card (RightInn Q ⧸ H) = Fintype.card Q := by
    rw [← hcard]; exact Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup H, hquot]; exact dvd_mul_right _ _

/-- Index formula `|RightInn Q| / |rightInnStabilizer q| = Fintype.card Q` for finite
algebraically connected racks. -/
theorem card_rightInn_div_card_stabilizer {Q : Type*} [Rack Q] [Fintype Q]
    (hQ : IsAlgConnected Q) (q : Q) :
    Nat.card (RightInn Q) / Nat.card (rightInnStabilizer q) = Fintype.card Q := by
  let H := rightInnStabilizer q; have hpos : 0 < Nat.card H := Nat.card_pos
  have hcard : Nat.card (Quotient (QuotientGroup.rightRel H)) = Fintype.card Q :=
    (Nat.card_congr (rightCosetEquivConnected hQ q)).trans Nat.card_eq_fintype_card
  have hquot : Nat.card (RightInn Q ⧸ H) = Fintype.card Q := by
    rw [← hcard]; exact Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup H, hquot, Nat.mul_div_cancel _ hpos]

/-- Centrality of `symmInn q` in `rightInnStabilizer q` for any quandle element `q : Q`. -/
instance instIsCentralInSubgroup_symmInn {Q : Type*} [Quandle Q] (q : Q) :
    IsCentralInSubgroup (rightInnStabilizer q) (symmInn q) where
  mem := by rw [mem_rightInnStabilizer, rInnSmul_symmInn, rAct_self]
  comm := by
    intro k hk; rw [mem_rightInnStabilizer] at hk
    have hconj : symmInn (rInnSmul q k) = k⁻¹ * symmInn q * k := symmInn_rInnSmul q k
    rw [hk] at hconj
    calc k * symmInn q = k * (k⁻¹ * symmInn q * k) := by rw [← hconj]
      _ = symmInn q * k := by group

/-- Conjugation formula `symmInn (q · g) = g⁻¹ * symmInn q * g` in `RightInn Q`. -/
theorem symmInn_smul_eq_conj {Q : Type*} [Rack Q] (q : Q) (g : RightInn Q) :
    symmInn (rInnSmul q g) = g⁻¹ * symmInn q * g := symmInn_rInnSmul q g

/-- For an algebraically connected rack `Q`, `q : Q`, and any family `g : ι → RightInn Q` covering
all right cosets outside `rightInnStabilizer q`, `RightInn Q` is generated by
`{symmInn q} ∪ Set.range (fun i ↦ symmInn (rInnSmul q (g i)))`. -/
theorem closure_symmInn_union_reps_eq_top {Q : Type*} [Rack Q] (hQ : IsAlgConnected Q) (q : Q)
    {ι : Type*} (g : ι → RightInn Q)
    (hcover : ∀ x : RightInn Q, x ∉ rightInnStabilizer q →
      ∃ i : ι, (QuotientGroup.rightRel (rightInnStabilizer q)).r x (g i)) :
    Subgroup.closure ({symmInn q} ∪ Set.range (fun i ↦ symmInn (rInnSmul q (g i)))) = ⊤ := by
  rw [Subgroup.eq_top_iff']; intro w
  have hw_cl : w.1 ∈ Subgroup.closure (Set.range (symmAut : Q → RightAut Q)) := by
    rw [← rightInn_eq_closure_symmAut]; exact w.2
  let K : Subgroup (RightInn Q) :=
    Subgroup.closure ({symmInn q} ∪ Set.range (fun i ↦ symmInn (rInnSmul q (g i))))
  have hsymm_mem : ∀ y : Q, symmInn y ∈ K := by
    intro y; obtain ⟨x, hx⟩ := hQ.2 q y; rw [← hx]
    by_cases hxH : x ∈ rightInnStabilizer q
    · rw [(mem_rightInnStabilizer q x).mp hxH]; exact Subgroup.subset_closure (Or.inl rfl)
    · obtain ⟨i, hi⟩ := hcover x hxH
      rw [QuotientGroup.rightRel_apply, mem_rightInnStabilizer] at hi
      have heq : rInnSmul q x = rInnSmul q (g i) := by
        simpa [← rInnSmul_mul, mul_assoc] using (congrArg (fun z ↦ rInnSmul z x) hi).symm
      rw [heq]; exact Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)
  have hsub : ∀ u : RightAut Q, u ∈ Subgroup.closure (Set.range (symmAut : Q → RightAut Q)) →
      u ∈ Subgroup.map (RightInn Q).subtype K := by
    intro u hu; induction hu using Subgroup.closure_induction with
    | mem _ hy => obtain ⟨y, rfl⟩ := hy; exact ⟨symmInn y, hsymm_mem y, rfl⟩
    | one => exact ⟨1, K.one_mem, rfl⟩
    | mul _ _ _ _ ihu ihv =>
      obtain ⟨a, ha, rfl⟩ := ihu; obtain ⟨b, hb, rfl⟩ := ihv; exact ⟨a * b, K.mul_mem ha hb, rfl⟩
    | inv _ _ ihu => obtain ⟨a, ha, rfl⟩ := ihu; exact ⟨a⁻¹, K.inv_mem ha, rfl⟩
  obtain ⟨k, hk, hkw⟩ := hsub w.1 hw_cl
  have hk_eq : k = w := Subtype.ext hkw; rwa [← hk_eq]

/-- Coset representation `RightCosetQuandle (rightInnStabilizer q) (symmInn q) ≃◃ Q` for any
algebraically connected quandle `Q` and basepoint `q : Q`. -/
noncomputable def rightCosetQuandleEquivConnected {Q : Type*} [Quandle Q] (hQ : IsAlgConnected Q)
    (q : Q) : RightCosetQuandle (rightInnStabilizer q) (symmInn q) ≃◃ Q where
  toEquiv := (RightCosetQuandle.equivQuotient (rightInnStabilizer q) (symmInn q)).trans
    (rightCosetEquivConnected hQ q)
  map_act' := by
    intro y x; induction x using RightCosetQuandle.ind with
    | hmk g => induction y using RightCosetQuandle.ind with
      | hmk k =>
        change rightCosetEquivConnected hQ q (Quotient.mk _ (g * k⁻¹ * symmInn q * k)) =
          rInnSmul q k ◃ rInnSmul q g
        rw [rightCosetEquivConnected_mk]
        change rInnSmul (rInnSmul (rInnSmul (rInnSmul q g) k⁻¹) (symmInn q)) k =
          rAct (rInnSmul q g) (rInnSmul q k)
        rw [rInnSmul_symmInn]
        have hstep : rInnSmul (rAct (rInnSmul (rInnSmul q g) k⁻¹) q) k =
            rAct (rInnSmul (rInnSmul (rInnSmul q g) k⁻¹) k) (rInnSmul q k) := by
          simpa only [rInnSmul_eq_rAutSmul] using
            rAutSmul_rAct (rInnSmul (rInnSmul q g) k⁻¹) q k.1
        rw [hstep, ← rInnSmul_mul, inv_mul_cancel, rInnSmul_one]
/-- Evaluation of `rightCosetQuandleEquivConnected hQ q` on a coset representative. -/
@[simp, grind =] theorem rightCosetQuandleEquivConnected_mk {Q : Type*} [Quandle Q]
    (hQ : IsAlgConnected Q) (q : Q) (g : RightInn Q) :
    rightCosetQuandleEquivConnected hQ q (RightCosetQuandle.mk _ _ g) = rInnSmul q g := rfl

/-- Given `H ≤ G`, coset representatives `g : Fin n → G` bijecting onto `H \ G`, and `h ∈ Z(H)`
whose conjugates `{(g i)⁻¹ * h * g i}` generate `G`, `RightCosetQuandle H h` is algebraically
connected and has cardinality `n`. -/
theorem RightCosetQuandle.isAlgConnected_of_generators {G : Type*} [Group G]
    (H : Subgroup G) {n : ℕ} (g : Fin n → G)
    (hg : Function.Bijective (fun i : Fin n ↦ Quotient.mk (QuotientGroup.rightRel H) (g i)))
    (h : G) [IsCentralInSubgroup H h]
    (hgen : Subgroup.closure (Set.range (fun i : Fin n ↦ (g i)⁻¹ * h * g i)) = ⊤) :
    IsAlgConnected (RightCosetQuandle H h) ∧ Nat.card (RightCosetQuandle H h) = n := by
  let ψ : G →* RightAut (RightCosetQuandle H h) :=
    { toFun := fun x ↦ MulOpposite.op
        { toFun := fun q ↦ RightCosetQuandle.rCosetSmul q x
          invFun := fun q ↦ RightCosetQuandle.rCosetSmul q x⁻¹
          left_inv := fun q ↦ by
            dsimp; rw [← RightCosetQuandle.rCosetSmul_mul, mul_inv_cancel,
              RightCosetQuandle.rCosetSmul_one]
          right_inv := fun q ↦ by
            dsimp; rw [← RightCosetQuandle.rCosetSmul_mul, inv_mul_cancel,
              RightCosetQuandle.rCosetSmul_one]
          map_act' := fun {y z} ↦ RightCosetQuandle.rCosetSmul_rAct z y x }
      map_one' := by
        apply MulOpposite.unop_injective; ext q
        exact congrArg RightCosetQuandle.coset (RightCosetQuandle.rCosetSmul_one q)
      map_mul' := fun x₁ x₂ ↦ by
        apply MulOpposite.unop_injective; ext q
        exact congrArg RightCosetQuandle.coset (RightCosetQuandle.rCosetSmul_mul q x₁ x₂) }
  have hconj : ∀ i : Fin n, ψ ((g i)⁻¹ * h * g i) = symmAut (RightCosetQuandle.mk H h (g i)) := by
    intro i; apply MulOpposite.unop_injective; ext q; induction q using RightCosetQuandle.ind with
    | hmk k =>
      have hq :
          RightCosetQuandle.rCosetSmul (RightCosetQuandle.mk H h k) ((g i)⁻¹ * h * g i) =
            rAct (RightCosetQuandle.mk H h k) (RightCosetQuandle.mk H h (g i)) := by
        rw [RightCosetQuandle.rCosetSmul_mk, RightCosetQuandle.rAct_mk]
        have heq : k * ((g i)⁻¹ * h * g i) = k * (g i)⁻¹ * h * g i := by group
        rw [heq]
      exact congrArg RightCosetQuandle.coset hq
  have hmem : ∀ x : G, ψ x ∈ RightInn (RightCosetQuandle H h) := by
    intro x
    have hx : x ∈ Subgroup.closure (Set.range (fun i : Fin n ↦ (g i)⁻¹ * h * g i)) := by
      rw [hgen]; trivial
    induction hx using Subgroup.closure_induction with
    | mem _ hu => obtain ⟨i, rfl⟩ := hu; rw [hconj i]; exact symmAut_mem_rightInn _
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul _ _ _ _ ihu ihv => rw [map_mul]; exact Subgroup.mul_mem _ ihu ihv
    | inv _ _ ihu => rw [map_inv]; exact Subgroup.inv_mem _ ihu
  have hconn : IsAlgConnected (RightCosetQuandle H h) := by
    refine ⟨inferInstance, fun x y ↦ ?_⟩
    induction x using RightCosetQuandle.ind with
    | hmk a => induction y using RightCosetQuandle.ind with
      | hmk b =>
        refine ⟨⟨ψ (a⁻¹ * b), hmem (a⁻¹ * b)⟩, ?_⟩
        change RightCosetQuandle.rCosetSmul (RightCosetQuandle.mk H h a) (a⁻¹ * b) =
          RightCosetQuandle.mk H h b
        rw [RightCosetQuandle.rCosetSmul_mk, mul_inv_cancel_left]
  have hcard : Nat.card (RightCosetQuandle H h) = n := by
    let e : Fin n ≃ RightCosetQuandle H h :=
      (Equiv.ofBijective _ hg).trans (RightCosetQuandle.equivQuotient H h).symm
    rw [← Nat.card_congr e, Nat.card_fin]
  exact ⟨hconn, hcard⟩

/-- Finite permutation-subgroup specialization of `RightCosetQuandle.isAlgConnected_of_generators`
for `G ≤ Equiv.Perm (Fin n)`. -/
theorem RightCosetQuandle.isAlgConnected_of_perm_subgroup {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) (H : Subgroup G) (g : Fin n → G)
    (hg : Function.Bijective (fun i : Fin n ↦ Quotient.mk (QuotientGroup.rightRel H) (g i)))
    (h : G) [IsCentralInSubgroup H h]
    (hgen : Subgroup.closure (Set.range (fun i : Fin n ↦ (g i)⁻¹ * h * g i)) = ⊤) :
    IsAlgConnected (RightCosetQuandle H h) ∧ Nat.card (RightCosetQuandle H h) = n :=
  RightCosetQuandle.isAlgConnected_of_generators H g hg h hgen

end FiniteConnectedCharacterization
end RightCosetAndFiniteConnected

/-! ### 5. Product Quandles, Disjoint Unions, and Augmented Quandles -/

section ProductsDisjointUnionAugmented

/-- Binary product right-action formula `(q₁, s₁) ◁ (q₂, s₂) = (q₁ ◁ q₂, s₁ ◁ s₂)`. -/
@[simp, grind =] theorem rAct_prod {Q S : Type*} [Shelf Q] [Shelf S] (q₁ q₂ : Q) (s₁ s₂ : S) :
    rAct (q₁, s₁) (q₂, s₂) = (rAct q₁ q₂, rAct s₁ s₂) := rfl
/-- Binary product inverse right-action formula. -/
@[simp, grind =] theorem rInvAct_prod {Q S : Type*} [Rack Q] [Rack S] (q₁ q₂ : Q) (s₁ s₂ : S) :
    rInvAct (q₁, s₁) (q₂, s₂) = (rInvAct q₁ q₂, rInvAct s₁ s₂) := rfl
/-- Indexed product right-action formula `(q ◁ r) i = (q i) ◁ (r i)`. -/
@[simp, grind =] theorem rAct_pi {ι : Type*} {Q : ι → Type*} [∀ i, Shelf (Q i)]
    (q r : ∀ i, Q i) (i : ι) : rAct q r i = rAct (q i) (r i) := rfl
/-- Indexed product inverse right-action formula `(q ◁⁻¹ r) i = (q i) ◁⁻¹ (r i)`. -/
@[simp, grind =] theorem rInvAct_pi {ι : Type*} {Q : ι → Type*} [∀ i, Rack (Q i)]
    (q r : ∀ i, Q i) (i : ι) : rInvAct q r i = rInvAct (q i) (r i) := rfl

/-- Disjoint union quandle `Q ⊔ S` on `Q ⊕ S`. -/
@[ext] structure DisjointUnion (Q S : Type*) where
  /-- Wraps an element of `Q ⊕ S` into `DisjointUnion Q S`. -/
  ofSum ::
  /-- Extracts the underlying element of `Q ⊕ S`. -/
  toSum : Q ⊕ S

namespace DisjointUnion
section Carrier
variable {Q S Q' S' : Type*}
/-- Extracting `.toSum` after `ofSum` recovers `x`. -/
@[simp] theorem toSum_ofSum (x : Q ⊕ S) : (ofSum x : DisjointUnion Q S).toSum = x := rfl
/-- Wrapping `x.toSum` via `ofSum` recovers `x`. -/
@[simp] theorem ofSum_toSum (x : DisjointUnion Q S) : ofSum x.toSum = x := rfl
variable (Q S) in
/-- Canonical equivalence between `DisjointUnion Q S` and `Q ⊕ S`. -/
def equivSum : DisjointUnion Q S ≃ Q ⊕ S := ⟨toSum, ofSum, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Evaluation of `DisjointUnion.equivSum Q S`. -/
@[simp, grind =] theorem equivSum_apply (x : DisjointUnion Q S) : equivSum Q S x = x.toSum := rfl
/-- Evaluation of `(DisjointUnion.equivSum Q S).symm`. -/
@[simp, grind =] theorem equivSum_symm_apply (x : Q ⊕ S) :
    (equivSum Q S).symm x = ofSum x := rfl
/-- Left injection `Q → DisjointUnion Q S`. -/
def inl (q : Q) : DisjointUnion Q S := ofSum (.inl q)
/-- Right injection `S → DisjointUnion Q S`. -/
def inr (s : S) : DisjointUnion Q S := ofSum (.inr s)
/-- Injectivity of `DisjointUnion.inl`. -/
theorem inl_injective : Function.Injective (inl : Q → DisjointUnion Q S) := fun _ _ h ↦ by
  injection (congrArg toSum h)
/-- Injectivity of `DisjointUnion.inr`. -/
theorem inr_injective : Function.Injective (inr : S → DisjointUnion Q S) := fun _ _ h ↦ by
  injection (congrArg toSum h)
/-- Disjointness of `inl` and `inr` images. -/
@[simp] theorem inl_ne_inr (q : Q) (s : S) : inl q ≠ inr s := by
  intro h; have hsum := congrArg toSum h; simp [inl, inr] at hsum
/-- Disjointness of `inr` and `inl` images. -/
@[simp] theorem inr_ne_inl (s : S) (q : Q) : inr s ≠ inl q := (inl_ne_inr q s).symm
/-- Case induction principle for `DisjointUnion Q S`. -/
theorem ind {motive : DisjointUnion Q S → Prop}
    (hl : ∀ q : Q, motive (inl q)) (hr : ∀ s : S, motive (inr s)) (x : DisjointUnion Q S) :
    motive x := by obtain ⟨u⟩ := x; cases u with | inl q => exact hl q | inr s => exact hr s
/-- `DisjointUnion Q S` inherits the sum topology induced from `Q ⊕ S`. -/
instance instTopologicalSpace [TopologicalSpace Q] [TopologicalSpace S] :
    TopologicalSpace (DisjointUnion Q S) := TopologicalSpace.induced toSum instTopologicalSpaceSum
/-- Canonical homeomorphism `DisjointUnion Q S ≃ₜ Q ⊕ S`. -/
def homeomorphSum (Q S : Type*) [TopologicalSpace Q] [TopologicalSpace S] :
    DisjointUnion Q S ≃ₜ Q ⊕ S where
  toEquiv := equivSum Q S; continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id
/-- Evaluation of `DisjointUnion.homeomorphSum Q S`. -/
@[simp, grind =] theorem homeomorphSum_apply [TopologicalSpace Q] [TopologicalSpace S]
    (x : DisjointUnion Q S) : homeomorphSum Q S x = x.toSum := rfl
/-- Evaluation of `(DisjointUnion.homeomorphSum Q S).symm`. -/
@[simp, grind =] theorem homeomorphSum_symm_apply [TopologicalSpace Q] [TopologicalSpace S]
    (x : Q ⊕ S) : (homeomorphSum Q S).symm x = ofSum x := rfl
/-- `DisjointUnion Q S` is finite whenever `Q` and `S` are finite. -/
instance instFinite [Finite Q] [Finite S] : Finite (DisjointUnion Q S) :=
  Finite.of_equiv (Q ⊕ S) (equivSum Q S).symm
/-- `DisjointUnion Q S` carries a `Fintype` structure whenever `Q` and `S` do. -/
instance instFintype [Fintype Q] [Fintype S] : Fintype (DisjointUnion Q S) :=
  Fintype.ofEquiv (Q ⊕ S) (equivSum Q S).symm
end Carrier

/-- Right binary operation on `DisjointUnion Q S`. -/
def rOp {Q S : Type*} [Shelf Q] [Shelf S] (x y : DisjointUnion Q S) : DisjointUnion Q S :=
  match x.toSum, y.toSum with
  | .inl q₁, .inl q₂ => inl (rAct q₁ q₂) | .inl q, .inr _ => inl q
  | .inr s, .inl _ => inr s | .inr s₁, .inr s₂ => inr (rAct s₁ s₂)
/-- Right inverse binary operation on `DisjointUnion Q S`. -/
def rInvOp {Q S : Type*} [Rack Q] [Rack S] (x y : DisjointUnion Q S) : DisjointUnion Q S :=
  match x.toSum, y.toSum with
  | .inl q₁, .inl q₂ => inl (rInvAct q₁ q₂) | .inl q, .inr _ => inl q
  | .inr s, .inl _ => inr s | .inr s₁, .inr s₂ => inr (rInvAct s₁ s₂)

section Algebraic
/-- Disjoint union shelf structure on `DisjointUnion Q S`. -/
instance instShelf {Q S : Type*} [Shelf Q] [Shelf S] : Shelf (DisjointUnion Q S) where
  act y x := rOp x y
  self_distrib := by
    intro z y x; induction x using ind with
    | hl q₁ => induction y using ind with
      | hl q₂ => induction z using ind with
        | hl q₃ =>
          change inl (rAct (rAct q₁ q₂) q₃) = inl (rAct (rAct q₁ q₃) (rAct q₂ q₃))
          rw [rAct_self_distrib]
        | hr _ => rfl
      | hr _ => induction z using ind <;> rfl
    | hr s₁ => induction y using ind with
      | hl _ => induction z using ind <;> rfl
      | hr s₂ => induction z using ind with
        | hl _ => rfl
        | hr s₃ =>
          change inr (rAct (rAct s₁ s₂) s₃) = inr (rAct (rAct s₁ s₃) (rAct s₂ s₃))
          rw [rAct_self_distrib]
/-- Disjoint union rack structure on `DisjointUnion Q S`. -/
instance instRack {Q S : Type*} [Rack Q] [Rack S] : Rack (DisjointUnion Q S) where
  invAct y x := rInvOp x y
  left_inv y x := by
    induction x using ind <;> induction y using ind <;>
      first | rfl | exact congrArg inl (rInvAct_rAct _ _) | exact congrArg inr (rInvAct_rAct _ _)
  right_inv y x := by
    induction x using ind <;> induction y using ind <;>
      first | rfl | exact congrArg inl (rAct_rInvAct _ _) | exact congrArg inr (rAct_rInvAct _ _)
/-- Disjoint union quandle structure on `DisjointUnion Q S`. -/
instance instQuandle {Q S : Type*} [Quandle Q] [Quandle S] : Quandle (DisjointUnion Q S) where
  fix {x} := by
    induction x using ind with
    | hl q => exact congrArg inl (rAct_self q)
    | hr s => exact congrArg inr (rAct_self s)
/-- **(i)** `inl q ◁ inr s = inl q`. -/
@[simp, grind =] theorem rAct_inl_inr {Q S : Type*} [Shelf Q] [Shelf S] (q : Q) (s : S) :
    rAct (inl q) (inr s) = inl q := rfl
/-- **(i)** `inr s ◁ inl q = inr s`. -/
@[simp, grind =] theorem rAct_inr_inl {Q S : Type*} [Shelf Q] [Shelf S] (s : S) (q : Q) :
    rAct (inr s) (inl q) = inr s := rfl
/-- **(ii)** `inl q₁ ◁ inl q₂ = inl (q₁ ◁ q₂)`. -/
@[simp, grind =] theorem rAct_inl_inl {Q S : Type*} [Shelf Q] [Shelf S] (q₁ q₂ : Q) :
    rAct (inl q₁ : DisjointUnion Q S) (inl q₂) = inl (rAct q₁ q₂) := rfl
/-- **(iii)** `inr s₁ ◁ inr s₂ = inr (s₁ ◁ s₂)`. -/
@[simp, grind =] theorem rAct_inr_inr {Q S : Type*} [Shelf Q] [Shelf S] (s₁ s₂ : S) :
    rAct (inr s₁ : DisjointUnion Q S) (inr s₂) = inr (rAct s₁ s₂) := rfl
/-- Canonical left inclusion homomorphism `Q →◃ DisjointUnion Q S`. -/
def inlHom (Q S : Type*) [Shelf Q] [Shelf S] : Q →◃ DisjointUnion Q S where
  toFun := inl; map_act' := by intro _ _; rfl
/-- Evaluation of `DisjointUnion.inlHom Q S`. -/
@[simp, grind =] theorem inlHom_apply {Q S : Type*} [Shelf Q] [Shelf S] (q : Q) :
    inlHom Q S q = inl q := rfl
/-- Canonical right inclusion homomorphism `S →◃ DisjointUnion Q S`. -/
def inrHom (Q S : Type*) [Shelf Q] [Shelf S] : S →◃ DisjointUnion Q S where
  toFun := inr; map_act' := by intro _ _; rfl
/-- Evaluation of `DisjointUnion.inrHom Q S`. -/
@[simp, grind =] theorem inrHom_apply {Q S : Type*} [Shelf Q] [Shelf S] (s : S) :
    inrHom Q S s = inr s := rfl
/-- Functoriality of `DisjointUnion` on pairs of shelf homomorphisms. -/
def map {Q₁ S₁ Q₂ S₂ : Type*} [Shelf Q₁] [Shelf S₁] [Shelf Q₂] [Shelf S₂]
    (f : Q₁ →◃ Q₂) (g : S₁ →◃ S₂) : DisjointUnion Q₁ S₁ →◃ DisjointUnion Q₂ S₂ where
  toFun x := match x.toSum with | .inl q => inl (f q) | .inr s => inr (g s)
  map_act' := by
    intro y x; induction x using ind <;> induction y using ind <;>
      first | rfl | exact congrArg inl f.map_act | exact congrArg inr g.map_act
/-- Evaluation of `DisjointUnion.map f g` on `inl q`. -/
@[simp, grind =] theorem map_inl {Q₁ S₁ Q₂ S₂ : Type*} [Shelf Q₁] [Shelf S₁] [Shelf Q₂] [Shelf S₂]
    (f : Q₁ →◃ Q₂) (g : S₁ →◃ S₂) (q : Q₁) : map f g (inl q) = inl (f q) := rfl
/-- Evaluation of `DisjointUnion.map f g` on `inr s`. -/
@[simp, grind =] theorem map_inr {Q₁ S₁ Q₂ S₂ : Type*} [Shelf Q₁] [Shelf S₁] [Shelf Q₂] [Shelf S₂]
    (f : Q₁ →◃ Q₂) (g : S₁ →◃ S₂) (s : S₁) : map f g (inr s) = inr (g s) := rfl
/-- Universal map `DisjointUnion Q S →◃ T` induced by `f : Q →◃ T` and `g : S →◃ T` whose
images act trivially on each other. -/
def lift {Q S T : Type*} [Shelf Q] [Shelf S] [Shelf T] (f : Q →◃ T) (g : S →◃ T)
    (hmut : ∀ (q : Q) (s : S), rAct (f q) (g s) = f q ∧ rAct (g s) (f q) = g s) :
    DisjointUnion Q S →◃ T where
  toFun x := match x.toSum with | .inl q => f q | .inr s => g s
  map_act' := by
    intro y x; induction x using ind with
    | hl q₁ => induction y using ind with
      | hl _ => exact f.map_act
      | hr s => exact (hmut q₁ s).1.symm
    | hr s₁ => induction y using ind with
      | hl q => exact (hmut q s₁).2.symm
      | hr _ => exact g.map_act
/-- Left compatibility `(lift f g hmut).comp (inlHom Q S) = f`. -/
@[simp] theorem lift_comp_inlHom {Q S T : Type*} [Shelf Q] [Shelf S] [Shelf T]
    (f : Q →◃ T) (g : S →◃ T)
    (hmut : ∀ (q : Q) (s : S), rAct (f q) (g s) = f q ∧ rAct (g s) (f q) = g s) :
    (lift f g hmut).comp (inlHom Q S) = f := by ext q; rfl
/-- Right compatibility `(lift f g hmut).comp (inrHom Q S) = g`. -/
@[simp] theorem lift_comp_inrHom {Q S T : Type*} [Shelf Q] [Shelf S] [Shelf T]
    (f : Q →◃ T) (g : S →◃ T)
    (hmut : ∀ (q : Q) (s : S), rAct (f q) (g s) = f q ∧ rAct (g s) (f q) = g s) :
    (lift f g hmut).comp (inrHom Q S) = g := by ext s; rfl
/-- Uniqueness in the universal property of `DisjointUnion Q S`. -/
theorem lift_unique {Q S T : Type*} [Shelf Q] [Shelf S] [Shelf T] (f : Q →◃ T) (g : S →◃ T)
    (hmut : ∀ (q : Q) (s : S), rAct (f q) (g s) = f q ∧ rAct (g s) (f q) = g s)
    {φ : DisjointUnion Q S →◃ T}
    (hf : φ.comp (inlHom Q S) = f) (hg : φ.comp (inrHom Q S) = g) : φ = lift f g hmut := by
  ext x; induction x using ind with
  | hl q => exact DFunLike.congr_fun hf q | hr s => exact DFunLike.congr_fun hg s
end Algebraic
end DisjointUnion

/-- An augmented quandle `(Q, G)` with right `G`-action and augmentation `aug : Q → G`. -/
structure AugmentedQuandle (Q G : Type*) [Group G] where
  /-- Right `G`-action on `Q`. -/
  rSmul : Q → G → Q
  /-- Right-action identity law `q · 1 = q`. -/
  rSmul_one : ∀ q : Q, rSmul q 1 = q
  /-- Right-action associativity law `q · (g * h) = (q · g) · h`. -/
  rSmul_mul : ∀ q : Q, ∀ g h : G, rSmul q (g * h) = rSmul (rSmul q g) h
  /-- Augmentation map `|·| : Q → G`. -/
  aug : Q → G
  /-- **(AQ1)**: `q · |q| = q` for all `q ∈ Q`. -/
  aq1 : ∀ q : Q, rSmul q (aug q) = q
  /-- **(AQ2)**: `|q · g| = g⁻¹ * |q| * g` for all `q ∈ Q` and `g ∈ G`. -/
  aq2 : ∀ q : Q, ∀ g : G, aug (rSmul q g) = g⁻¹ * aug q * g

namespace AugmentedQuandle
attribute [simp, grind =] rSmul_one rSmul_mul aq1 aq2
variable {Q G : Type*} [Group G] (A : AugmentedQuandle Q G)

/-- Quandle structure on `Q` induced by `A : AugmentedQuandle Q G`. -/
@[instance_reducible]
def toQuandle : Quandle Q :=
  quandleOfRightOps Q (fun x y ↦ A.rSmul x (A.aug y)) (fun x y ↦ A.rSmul x (A.aug y)⁻¹)
    (fun x ↦ A.aq1 x) (fun x y ↦ by rw [← A.rSmul_mul, mul_inv_cancel, A.rSmul_one])
    (fun x y ↦ by rw [← A.rSmul_mul, inv_mul_cancel, A.rSmul_one])
    (fun x y z ↦ by rw [← A.rSmul_mul, ← A.rSmul_mul, A.aq2]; group)

private lemma shelf_ext {Q : Type*} {s₁ s₂ : Shelf Q} (hact : s₁.act = s₂.act) : s₁ = s₂ := by
  cases s₁; cases s₂; dsimp at hact; subst hact; rfl
private lemma rack_ext {Q : Type*} {r₁ r₂ : Rack Q}
    (hact : r₁.act = r₂.act) (hinv : r₁.invAct = r₂.invAct) : r₁ = r₂ := by
  cases r₁; cases r₂; rename_i s₁ _ _ _ s₂ _ _ _
  have hs : s₁ = s₂ := shelf_ext hact; dsimp at hinv; subst hs hinv; rfl
private lemma quandle_ext {Q : Type*} {q₁ q₂ : Quandle Q}
    (hact : q₁.act = q₂.act) (hinv : q₁.invAct = q₂.invAct) : q₁ = q₂ := by
  cases q₁; cases q₂; rename_i r₁ _ r₂ _; have hr : r₁ = r₂ := rack_ext hact hinv; subst hr; rfl

/-- Compatibility: if `Q` already carries `Quandle Q` with `A.rSmul x (A.aug y) = rAct x y`, then
`A.toQuandle` equals `‹Quandle Q›`. -/
theorem toQuandle_eq_of_rSmul_aug [qQ : Quandle Q]
    (hcompat : ∀ x y : Q, A.rSmul x (A.aug y) = rAct x y) : A.toQuandle = qQ := by
  apply quandle_ext
  · ext y x; exact hcompat x y
  · ext y x; apply (@rAct_right_cancel Q qQ.toRack _ _ y).mp
    change qQ.act y (A.rSmul x (A.aug y)⁻¹) = rAct (rInvAct x y) y
    have hinv' : A.rSmul (A.rSmul x (A.aug y)⁻¹) (A.aug y) = x := by
      rw [← A.rSmul_mul, inv_mul_cancel, A.rSmul_one]
    have hact_eq : qQ.act y (A.rSmul x (A.aug y)⁻¹) =
        A.rSmul (A.rSmul x (A.aug y)⁻¹) (A.aug y) := (hcompat _ _).symm
    rw [hact_eq, hinv', rAct_rInvAct]
end AugmentedQuandle

/-- Canonical group homomorphism `Adconj Q →* RightAut Q` induced by symmetries `symmAut`. -/
noncomputable def adconjActionHom (Q : Type*) [Rack Q] : Adconj Q →* RightAut Q :=
  (adconjHomEquiv Q (RightAut Q)).symm
    { toFun := fun x ↦ RightConj.ofVal (symmAut x)
      map_act' := by intro y x; ext1; exact symmAut_rAutSmul x (symmAut y) }
/-- Canonical right action of `Adconj Q` on `Q` induced by Joyce's universal augmentation. -/
noncomputable def adconjRSmul {Q : Type*} [Rack Q] (q : Q) (g : Adconj Q) : Q :=
  rAutSmul q (adconjActionHom Q g)
/-- Right-action identity law for `adconjRSmul`. -/
theorem adconjRSmul_one {Q : Type*} [Rack Q] (q : Q) : adconjRSmul q 1 = q := by simp [adconjRSmul]
/-- Right-action associativity law for `adconjRSmul`. -/
theorem adconjRSmul_mul {Q : Type*} [Rack Q] (q : Q) (g h : Adconj Q) :
    adconjRSmul q (g * h) = adconjRSmul (adconjRSmul q g) h := by simp [adconjRSmul, map_mul]
/-- Generator evaluation for `adconjRSmul`. -/
theorem adconjRSmul_toAdconj {Q : Type*} [Rack Q] (x y : Q) :
    adconjRSmul x (toAdconj Q y).val = rAct x y := by
  change rAutSmul x (adconjActionHom Q (toAdconj Q y).val) = rAct x y
  rw [adconjActionHom, adconjHomEquiv_symm_toAdconj]; rfl

private lemma mem_closure_toAdconj {Q : Type*} [Rack Q] (g : Adconj Q) :
    g ∈ Subgroup.closure (Set.range (fun x : Q ↦ (toAdconj Q x).val)) := by
  induction g using MulOpposite.rec' with
  | _ u =>
    have hu : u ∈ Subgroup.closure (Set.range (Rack.toEnvelGroup Q)) := by
      rw [Rack.EnvelGroup.closure_range_toEnvelGroup]; trivial
    induction hu using Subgroup.closure_induction with
    | mem _ hru => obtain ⟨x, rfl⟩ := hru; exact Subgroup.subset_closure ⟨x, rfl⟩
    | one => exact Subgroup.one_mem _
    | mul _ _ _ _ ih₁ ih₂ =>
      change MulOpposite.op (_ * _) ∈ _; rw [MulOpposite.op_mul]; exact Subgroup.mul_mem _ ih₂ ih₁
    | inv _ _ ih =>
      change MulOpposite.op _⁻¹ ∈ _; rw [MulOpposite.op_inv]; exact Subgroup.inv_mem _ ih

/-- Joyce's universal augmentation `(Q, Adconj Q)` for any quandle `Q`. -/
noncomputable def adconjAugmentedQuandle (Q : Type*) [Quandle Q] :
    AugmentedQuandle Q (Adconj Q) where
  rSmul := adconjRSmul; rSmul_one := adconjRSmul_one; rSmul_mul := adconjRSmul_mul
  aug q := (toAdconj Q q).val; aq1 q := by rw [adconjRSmul_toAdconj, rAct_self]
  aq2 q g := by
    have hsub := mem_closure_toAdconj g; revert q
    induction hsub using Subgroup.closure_induction with
    | mem _ hu =>
      obtain ⟨y, rfl⟩ := hu; intro q; rw [adconjRSmul_toAdconj]
      exact congrArg RightConj.val ((toAdconj Q).map_act (x := y) (y := q))
    | one => intro q; rw [adconjRSmul_one, inv_one, one_mul, mul_one]
    | mul a b _ _ iha ihb => intro q; rw [adconjRSmul_mul, ihb, iha]; group
    | inv a _ iha =>
      intro q; have h' := iha (adconjRSmul q a⁻¹)
      rw [← adconjRSmul_mul, inv_mul_cancel, adconjRSmul_one] at h'
      calc (toAdconj Q (adconjRSmul q a⁻¹)).val
          = a * (a⁻¹ * (toAdconj Q (adconjRSmul q a⁻¹)).val * a) * a⁻¹ := by group
        _ = (a⁻¹)⁻¹ * (toAdconj Q q).val * a⁻¹ := by rw [← h']; group

/-- **Joyce's Universal Augmentation Theorem**: every augmentation `(Q, G)` inducing `Q` factors
uniquely through `(Q, Adconj Q)`. -/
theorem existsUnique_adconj_augmentation_hom {Q G : Type*} [Quandle Q] [Group G]
    (A : AugmentedQuandle Q G) (hcompat : ∀ x y : Q, A.rSmul x (A.aug y) = rAct x y) :
    ∃! φ : Adconj Q →* G,
      (∀ q : Q, φ (toAdconj Q q).val = A.aug q) ∧
        (∀ (q : Q) (g : Adconj Q), (adconjAugmentedQuandle Q).rSmul q g = A.rSmul q (φ g)) := by
  let f : Q →◃ RightConj G :=
    { toFun := fun q ↦ RightConj.ofVal (A.aug q)
      map_act' := by
        intro y x; ext; change A.aug (rAct x y) = (A.aug y)⁻¹ * A.aug x * A.aug y
        rw [← hcompat x y, A.aq2] }
  let φ : Adconj Q →* G := (adconjHomEquiv Q G).symm f
  refine ⟨φ, ⟨fun q ↦ adconjHomEquiv_symm_toAdconj f q, fun q g ↦ ?_⟩, ?_⟩
  · have hg := mem_closure_toAdconj g; revert q
    induction hg using Subgroup.closure_induction with
    | mem _ hu =>
      obtain ⟨y, rfl⟩ := hu; intro q
      change adconjRSmul q (toAdconj Q y).val = A.rSmul q (φ (toAdconj Q y).val)
      rw [adconjRSmul_toAdconj, adconjHomEquiv_symm_toAdconj f y]; exact (hcompat q y).symm
    | one =>
      intro q; change adconjRSmul q 1 = A.rSmul q (φ 1); rw [adconjRSmul_one, map_one, A.rSmul_one]
    | mul a b _ _ iha ihb =>
      intro q; change adconjRSmul q (a * b) = A.rSmul q (φ (a * b))
      rw [adconjRSmul_mul, map_mul, A.rSmul_mul]
      change adconjRSmul (adconjRSmul q a) b = A.rSmul (A.rSmul q (φ a)) (φ b)
      have h1 : adconjRSmul q a = A.rSmul q (φ a) := iha q
      rw [← h1]; exact ihb (adconjRSmul q a)
    | inv a _ iha =>
      intro q; change adconjRSmul q a⁻¹ = A.rSmul q (φ a⁻¹)
      have h1 : adconjRSmul (adconjRSmul q a⁻¹) a = q := by
        rw [← adconjRSmul_mul, inv_mul_cancel, adconjRSmul_one]
      have h2 : q = A.rSmul (adconjRSmul q a⁻¹) (φ a) := by
        have hi := iha (adconjRSmul q a⁻¹)
        change adconjRSmul (adconjRSmul q a⁻¹) a = A.rSmul (adconjRSmul q a⁻¹) (φ a) at hi
        exact h1.symm.trans hi
      have h3 := congrArg (fun z ↦ A.rSmul z (φ a)⁻¹) h2
      rw [← A.rSmul_mul, mul_inv_cancel, A.rSmul_one, ← map_inv] at h3; exact h3.symm
  · rintro ψ ⟨haug, _⟩; ext q; exact (haug q).trans (adconjHomEquiv_symm_toAdconj f q).symm

end ProductsDisjointUnionAugmented
end Papers.arxiv_2406_15387
