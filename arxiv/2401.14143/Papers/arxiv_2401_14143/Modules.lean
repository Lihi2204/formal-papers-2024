module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biswadeep Karmakar, Deepanshi Saraf,
   Mahender Singh, "Generalized (co)homology of symmetric quandles over homogeneous Beck
   modules", arXiv:2401.14143 (arXiv:2401.14143v1), https://arxiv.org/abs/2401.14143, DOI:
   https://doi.org/10.1016/j.jpaa.2025.107956. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quandle.Symmetric.Basic
public import Papers.arxiv_2401_14143.Trunks

/-!
# Modules over Symmetric Racks and Symmetric Quandles

Algebraic definitions and trunk-map correspondence of Section 3 of Karmakar--Saraf--Singh
(`arXiv:2401.14143v1`): the associated trunk `SymRack.trunk X`, algebraic modules
`SymRackModule X` and `SymQuandleModule X`, the correspondence with module trunk maps into
`abTrunk`, homogeneity, morphisms `SymRackModuleHom`, and equivalences `SymRackModuleEquiv` (using
the left-acting convention `y ◃ x` for `x * y` and `y ◃⁻¹ x` for `x *⁻¹ y`).

## Main declarations

* `SymRack.TrunkHom`, `SymRack.TrunkSquare`, `SymRack.trunk`, `SymRack.IsModuleTrunkMap`,
  `SymQuandle.IsModuleTrunkMap`: associated trunk of a symmetric rack and module trunk maps.
* `SymRackModule`, `SymRackModule.transport`, `SymRackModule.phiEquiv`,
  `SymRackModule.phi_bijective`, `SymRackModule.etaEquiv`, `SymRackModule.eta_bijective`,
  `SymRackModule.IsQuandleModule`, `SymQuandleModule`, `SymRackModule.IsHomogeneous`:
  algebraic modules, transport API, bijectivity of `ϕ` and `η`, and homogeneity.
* `SymRackModule.toTrunkMap`, `SymRackModule.ofTrunkMap`, `SymQuandleModule.ofTrunkMap`,
  `SymRackModuleHom`, `SymRackModuleHom.toTrunkNatTrans`, `SymRackModuleHom.ofTrunkNatTrans`,
  `SymRackModuleEquiv`: trunk-map and natural-transformation bridges, morphisms, and equivalences.

## Source correspondence

* `2024Jan25gencohomsymmetricracks.tex` (`arXiv:2401.14143v1`):
  - Section 3 (`lines 213–293`): `SymRack.TrunkHom`, `SymRack.TrunkSquare`, `SymRack.trunk`,
    `SymRackModule`, `SymRackModule.IsQuandleModule`, `SymQuandleModule`,
    `SymRack.IsModuleTrunkMap`, `SymQuandle.IsModuleTrunkMap`, `SymRackModule.toTrunkMap`,
    `SymRackModule.ofTrunkMap`, `SymQuandleModule.ofTrunkMap`, `SymRackModule.IsHomogeneous`.
  - Section 3, Definition `\label{map}` (`lines 323–333`): `SymRackModuleHom`,
    `SymRackModuleEquiv`, `SymRackModuleHom.toTrunkNatTrans`, `SymRackModuleHom.ofTrunkNatTrans`.

## Formalization Notes

* Section 3, fourth preferred square (`lines 240–244` of `arXiv:2401.14143v1`): prints the left
  vertical arrow as `x → ρ_X(x)` labeled `id_x` instead of `y → y` labeled `id_y`, conflicting
  with `β_{x,y} : y → x * y` and relation (M5) on `line 270`. Repaired in
  `SymRack.TrunkSquare.psiSymm`.
-/

@[expose] public section

namespace Papers.arxiv_2401_14143

open Quandle CategoryTheory
open scoped Quandles

universe u v

/-! ### Associated Trunk of a Symmetric Rack -/

namespace SymRack

/-- Cancellation identity `y ◃ (SymmetricRack.symm y ◃ x) = x` in a symmetric rack. -/
theorem act_symm_act {X : Type u} [SymmetricRack X] (x y : X) :
    y ◃ (SymmetricRack.symm y ◃ x) = x := by
  rw [SymmetricRack.symm_act_eq_invAct, Rack.right_inv]

section Trunk
variable (X : Type u) [SymmetricRack X]

/-- Generating morphisms of `SymRack.trunk X`: `id x`, `gamma x`, `alpha x y`, `beta x y`. -/
inductive TrunkHom : X → X → Type u where
  /-- Identity arrow `id_x : x → x`. -/
  | id (x : X) : TrunkHom x x
  /-- Involution arrow `γ_x : x → ρ_X(x)`. -/
  | gamma (x : X) {b : X} (hb : SymmetricRack.symm x = b) : TrunkHom x b
  /-- First action arrow `α_{x,y} : x → y ◃ x`. -/
  | alpha (x y : X) {b : X} (hb : y ◃ x = b) : TrunkHom x b
  /-- Second action arrow `β_{x,y} : y → y ◃ x`. -/
  | beta (x y : X) {b : X} (hb : y ◃ x = b) : TrunkHom y b

/-- Preferred squares of `SymRack.trunk X`, encoding relations (M1)--(M6). -/
inductive TrunkSquare :
    ∀ {a b c d : X},
      TrunkHom X a b → TrunkHom X a c → TrunkHom X b d → TrunkHom X c d → Prop where
  /-- Preferred square (M1): `α_{x,y} ; α_{y ◃ x, z} = α_{x,z} ; α_{z ◃ x, z ◃ y}`. -/
  | phiPhi (x y z : X) :
      TrunkSquare (.alpha x y rfl) (.alpha x z rfl)
        (.alpha (y ◃ x) z rfl) (.alpha (z ◃ x) (z ◃ y) Shelf.self_distrib.symm)
  /-- Preferred square (M2): `β_{x,y} ; α_{y ◃ x, z} = α_{y,z} ; β_{z ◃ x, z ◃ y}`. -/
  | phiPsi (x y z : X) :
      TrunkSquare (.beta x y rfl) (.alpha y z rfl)
        (.alpha (y ◃ x) z rfl) (.beta (z ◃ x) (z ◃ y) Shelf.self_distrib.symm)
  /-- Preferred square (M4): `α_{x,y} ; γ_{y ◃ x} = γ_x ; α_{ρ(x), y}`. -/
  | etaPhi (x y : X) :
      TrunkSquare (.alpha x y rfl) (.gamma x rfl)
        (.gamma (y ◃ x) rfl) (.alpha (SymmetricRack.symm x) y (SymmetricRack.symm_act x y).symm)
  /-- Preferred square (M5): `β_{x,y} ; γ_{y ◃ x} = id_y ; β_{ρ(x), y}`. -/
  | psiSymm (x y : X) :
      TrunkSquare (.beta x y rfl) (.id y)
        (.gamma (y ◃ x) rfl) (.beta (SymmetricRack.symm x) y (SymmetricRack.symm_act x y).symm)
  /-- Preferred square (M3): `γ_x ; γ_{ρ(x)} = id_x ; id_x`. -/
  | etaEta (x : X) :
      TrunkSquare (.gamma x rfl) (.id x)
        (.gamma (SymmetricRack.symm x) (SymmetricRack.symm_symm x)) (.id x)
  /-- Preferred square (M6): `α_{x, ρ(y)} ; α_{ρ(y) ◃ x, y} = id_x ; id_x`. -/
  | phiInv (x y : X) :
      TrunkSquare (.alpha x (SymmetricRack.symm y) rfl) (.id x)
        (.alpha (SymmetricRack.symm y ◃ x) y (act_symm_act x y)) (.id x)

/-- The trunk `SymRack.trunk X` associated to a symmetric rack `X`. -/
abbrev trunk : Trunk.{u, u} where
  Obj := X
  Hom := TrunkHom X
  IsPreferredSquare := TrunkSquare X

/-- Definitional unfolding of `SymRack.trunk`. -/
theorem trunk_def : trunk X = ⟨X, TrunkHom X, TrunkSquare X⟩ := rfl
end Trunk

/-- Predicate characterizing trunk maps `F : TrunkMap (SymRack.trunk X) abTrunk` that define
symmetric rack modules: unitality, invertibility of `α_{x,y}`, and axioms (M7)--(M8). -/
def IsModuleTrunkMap {X : Type u} [SymmetricRack X] (F : TrunkMap (trunk X) abTrunk.{v}) : Prop :=
  (∀ x : X, F.map (.id x) = 𝟙 (F.obj x)) ∧ (∀ x y : X, IsIso (F.map (.alpha x y rfl))) ∧
  (∀ x y z : X, F.map (.beta (y ◃ x) z rfl) =
    F.map (.beta x z rfl) ≫ F.map (.alpha (z ◃ x) (z ◃ y) Shelf.self_distrib.symm) +
    F.map (.beta y z rfl) ≫ F.map (.beta (z ◃ x) (z ◃ y) Shelf.self_distrib.symm)) ∧
  (∀ x y : X, F.map (.gamma y rfl) ≫ F.map (.beta x (SymmetricRack.symm y) rfl) ≫
    F.map (.alpha (SymmetricRack.symm y ◃ x) y (act_symm_act x y)) =
    -F.map (.beta (SymmetricRack.symm y ◃ x) y (act_symm_act x y)))

@[simp, grind =] theorem isModuleTrunkMap_iff {X : Type u} [SymmetricRack X]
    (F : TrunkMap (trunk X) abTrunk.{v}) : IsModuleTrunkMap F ↔
      (∀ x : X, F.map (.id x) = 𝟙 (F.obj x)) ∧ (∀ x y : X, IsIso (F.map (.alpha x y rfl))) ∧
      (∀ x y z : X, F.map (.beta (y ◃ x) z rfl) =
        F.map (.beta x z rfl) ≫ F.map (.alpha (z ◃ x) (z ◃ y) Shelf.self_distrib.symm) +
        F.map (.beta y z rfl) ≫ F.map (.beta (z ◃ x) (z ◃ y) Shelf.self_distrib.symm)) ∧
      (∀ x y : X, F.map (.gamma y rfl) ≫ F.map (.beta x (SymmetricRack.symm y) rfl) ≫
        F.map (.alpha (SymmetricRack.symm y ◃ x) y (act_symm_act x y)) =
        -F.map (.beta (SymmetricRack.symm y ◃ x) y (act_symm_act x y))) := Iff.rfl
end SymRack

namespace SymQuandle
/-- Predicate characterizing trunk maps `F : TrunkMap (SymRack.trunk X) abTrunk` that define
symmetric quandle modules: `SymRack.IsModuleTrunkMap F` together with axiom (M9). -/
def IsModuleTrunkMap {X : Type u} [SymmetricQuandle X]
    (F : TrunkMap (SymRack.trunk X) abTrunk.{v}) : Prop :=
  SymRack.IsModuleTrunkMap F ∧
  ∀ x : X, F.map (.alpha x x Quandle.fix) + F.map (.beta x x Quandle.fix) = 𝟙 (F.obj x)

@[simp, grind =] theorem isModuleTrunkMap_iff {X : Type u} [SymmetricQuandle X]
    (F : TrunkMap (SymRack.trunk X) abTrunk.{v}) : IsModuleTrunkMap F ↔
      SymRack.IsModuleTrunkMap F ∧
      ∀ x : X, F.map (.alpha x x Quandle.fix) + F.map (.beta x x Quandle.fix) = 𝟙 (F.obj x) :=
  Iff.rfl
end SymQuandle

/-! ### Modules over Symmetric Racks and Symmetric Quandles -/

/-- A module over a symmetric rack `X` consists of abelian groups `fiber x` (`x : X`) and
homomorphisms `phi x y : fiber x →+ fiber (y ◃ x)`, `psi x y : fiber y →+ fiber (y ◃ x)`, and
`eta x : fiber x →+ fiber (SymmetricRack.symm x)` satisfying axioms (M1)--(M8). -/
structure SymRackModule (X : Type u) [SymmetricRack X] : Type (max u (v + 1)) where
  /-- The underlying abelian group fiber `A_x` over each `x : X`. -/
  fiber : X → Type v
  /-- The abelian group structure on each fiber `A_x`. -/
  instAddCommGroup : ∀ x : X, AddCommGroup (fiber x)
  /-- The action homomorphism `ϕ_{x,y} : A_x →+ A_{y ◃ x}`. -/
  phi (x y : X) : fiber x →+ fiber (y ◃ x)
  /-- The action homomorphism `ψ_{x,y} : A_y →+ A_{y ◃ x}`. -/
  psi (x y : X) : fiber y →+ fiber (y ◃ x)
  /-- The involution homomorphism `η_x : A_x →+ A_{ρ_X(x)}`. -/
  eta (x : X) : fiber x →+ fiber (SymmetricRack.symm x)
  /-- Axiom (M1): `ϕ_{y ◃ x, z} (ϕ_{x,y} a) = ϕ_{z ◃ x, z ◃ y} (ϕ_{x,z} a)`. -/
  map_phi_phi : ∀ (x y z : X) (a : fiber x), phi (y ◃ x) z (phi x y a) =
    ((Shelf.self_distrib (α := X)).symm ▸ phi (z ◃ x) (z ◃ y) (phi x z a) : fiber (z ◃ y ◃ x))
  /-- Axiom (M2): `ϕ_{y ◃ x, z} (ψ_{x,y} b) = ψ_{z ◃ x, z ◃ y} (ϕ_{y,z} b)`. -/
  map_phi_psi : ∀ (x y z : X) (b : fiber y), phi (y ◃ x) z (psi x y b) =
    ((Shelf.self_distrib (α := X)).symm ▸ psi (z ◃ x) (z ◃ y) (phi y z b) : fiber (z ◃ y ◃ x))
  /-- Axiom (M3): `η_{ρ(x)} (η_x a) = a`. -/
  map_eta_eta : ∀ (x : X) (a : fiber x), eta (SymmetricRack.symm x) (eta x a) =
    ((SymmetricRack.symm_symm x).symm ▸ a : fiber (SymmetricRack.symm (SymmetricRack.symm x)))
  /-- Axiom (M4): `η_{y ◃ x} (ϕ_{x,y} a) = ϕ_{ρ(x), y} (η_x a)`. -/
  map_eta_phi : ∀ (x y : X) (a : fiber x), eta (y ◃ x) (phi x y a) =
    ((SymmetricRack.symm_act x y).symm ▸ phi (SymmetricRack.symm x) y (eta x a) :
      fiber (SymmetricRack.symm (y ◃ x)))
  /-- Axiom (M5): `ψ_{ρ(x), y} b = η_{y ◃ x} (ψ_{x,y} b)`. -/
  map_psi_symm : ∀ (x y : X) (b : fiber y), psi (SymmetricRack.symm x) y b =
    (SymmetricRack.symm_act x y ▸ eta (y ◃ x) (psi x y b) : fiber (y ◃ SymmetricRack.symm x))
  /-- Axiom (M6): `ϕ_{ρ(y) ◃ x, y} (ϕ_{x, ρ(y)} a) = a`. -/
  map_phi_inv : ∀ (x y : X) (a : fiber x),
    phi (SymmetricRack.symm y ◃ x) y (phi x (SymmetricRack.symm y) a) =
      ((SymRack.act_symm_act x y).symm ▸ a : fiber (y ◃ (SymmetricRack.symm y ◃ x)))
  /-- Axiom (M7):
  `ψ_{y ◃ x, z} c = ϕ_{z ◃ x, z ◃ y} (ψ_{x,z} c) + ψ_{z ◃ x, z ◃ y} (ψ_{y,z} c)`. -/
  map_psi_act : ∀ (x y z : X) (c : fiber z), psi (y ◃ x) z c =
    ((Shelf.self_distrib (α := X)).symm ▸ (phi (z ◃ x) (z ◃ y) (psi x z c) +
      psi (z ◃ x) (z ◃ y) (psi y z c)) : fiber (z ◃ y ◃ x))
  /-- Axiom (M8): `ϕ_{ρ(y) ◃ x, y} (ψ_{x, ρ(y)} (η_y b)) = -ψ_{ρ(y) ◃ x, y} b`. -/
  map_phi_psi_eta : ∀ (x y : X) (b : fiber y),
    phi (SymmetricRack.symm y ◃ x) y (psi x (SymmetricRack.symm y) (eta y b)) =
      -psi (SymmetricRack.symm y ◃ x) y b

/-- Typeclass instance registering the abelian group structure on every fiber `M.fiber x`. -/
instance SymRackModule.instFiberAddCommGroup {X : Type u} [SymmetricRack X]
    (M : SymRackModule.{u, v} X) (x : X) : AddCommGroup (M.fiber x) := M.instAddCommGroup x

namespace SymRackModule

section Transport
variable {X : Type u} [SymmetricRack X] (M : SymRackModule.{u, v} X)

/-- Transport an element between fibers `M.fiber x` and `M.fiber y` along `h : x = y`. -/
def transport {x y : X} (h : x = y) : M.fiber x ≃+ M.fiber y := h ▸ AddEquiv.refl (M.fiber x)
/-- Definitional unfolding of `SymRackModule.transport`. -/
theorem transport_def {x y : X} (h : x = y) :
    M.transport h = (h ▸ AddEquiv.refl (M.fiber x)) := rfl
@[simp, grind =] theorem transport_rfl (x : X) :
    M.transport (rfl : x = x) = AddEquiv.refl (M.fiber x) := rfl
@[simp] theorem transport_apply_rfl {x : X} (a : M.fiber x) : M.transport rfl a = a := rfl
@[simp] theorem transport_eq_rec {x y : X} (h : x = y) (a : M.fiber x) :
    (h ▸ a : M.fiber y) = M.transport h a := by subst h; rfl
@[simp] theorem transport_trans {x y z : X} (h₁ : x = y) (h₂ : y = z) (a : M.fiber x) :
    M.transport h₂ (M.transport h₁ a) = M.transport (h₁.trans h₂) a := by subst h₁; subst h₂; rfl
@[simp] theorem transport_symm {x y : X} (h : x = y) :
    (M.transport h).symm = M.transport h.symm := by subst h; rfl
/-- Transporting along `h` and then `h.symm` returns the original element. -/
theorem transport_symm_apply {x y : X} (h : x = y) (a : M.fiber x) :
    M.transport h.symm (M.transport h a) = a := by subst h; rfl
/-- Transporting along `h.symm` and then `h` returns the original element. -/
theorem transport_apply_symm {x y : X} (h : x = y) (b : M.fiber y) :
    M.transport h (M.transport h.symm b) = b := by subst h; rfl
/-- Characterization of equality after fiber transport. -/
theorem transport_apply_eq_iff {x y : X} (h : x = y) (a : M.fiber x) (b : M.fiber y) :
    M.transport h a = b ↔ a = M.transport h.symm b := by subst h; rfl
/-- `M.phi` commutes with transporting its first index. -/
theorem phi_transport_left {x x' y : X} (h : x = x') (a : M.fiber x) :
    M.phi x' y (M.transport h a) = M.transport (congrArg (y ◃ ·) h) (M.phi x y a) := by
  subst h; rfl
/-- `M.phi` commutes with transporting its second index. -/
theorem phi_eq_transport_right {x y y' : X} (h : y = y') (a : M.fiber x) :
    M.phi x y' a = M.transport (congrArg (· ◃ x) h) (M.phi x y a) := by subst h; rfl
/-- `M.psi` commutes with transporting its second index. -/
theorem psi_transport_right {x y y' : X} (h : y = y') (b : M.fiber y) :
    M.psi x y' (M.transport h b) = M.transport (congrArg (· ◃ x) h) (M.psi x y b) := by
  subst h; rfl
/-- `M.psi` commutes with transporting its first index. -/
theorem psi_eq_transport_left {x x' y : X} (h : x = x') (b : M.fiber y) :
    M.psi x' y b = M.transport (congrArg (y ◃ ·) h) (M.psi x y b) := by subst h; rfl
/-- `M.eta` commutes with fiber transport. -/
theorem eta_transport {x x' : X} (h : x = x') (a : M.fiber x) :
    M.eta x' (M.transport h a) = M.transport (congrArg SymmetricRack.symm h) (M.eta x a) := by
  subst h; rfl
end Transport

section DerivedAPI
variable {X : Type u} [SymmetricRack X] (M : SymRackModule.{u, v} X)

/-- Axiom (M6) stated in terms of the inverse rack action `y ◃⁻¹ x`. -/
theorem map_phi_invAct (x y : X) (a : M.fiber x) :
    M.phi (y ◃⁻¹ x) y
        (M.transport (SymmetricRack.symm_act_eq_invAct x y) (M.phi x (SymmetricRack.symm y) a)) =
      M.transport (Rack.right_inv y x).symm a := by
  rw [M.phi_transport_left (SymmetricRack.symm_act_eq_invAct x y), M.map_phi_inv]; simp

/-- Dual cancellation to (M6): applying `ϕ_{y ◃ x, ρ(y)}` after `ϕ_{x,y}` yields the identity. -/
theorem map_phi_symm_phi (x y : X) (a : M.fiber x) :
    M.phi (y ◃ x) (SymmetricRack.symm y) (M.phi x y a) =
      M.transport (by rw [SymmetricRack.symm_act_eq_invAct, Rack.left_inv]) a := by
  have h := M.map_phi_inv x (SymmetricRack.symm y) a
  have heq : SymmetricRack.symm y ◃ (y ◃ x) =
      SymmetricRack.symm y ◃ (SymmetricRack.symm (SymmetricRack.symm y) ◃ x) := by
    rw [SymmetricRack.symm_symm]
  have h1 : M.phi (SymmetricRack.symm (SymmetricRack.symm y) ◃ x) (SymmetricRack.symm y)
      (M.phi x (SymmetricRack.symm (SymmetricRack.symm y)) a) =
      M.transport heq (M.phi (y ◃ x) (SymmetricRack.symm y) (M.phi x y a)) := by
    rw [M.phi_eq_transport_right (SymmetricRack.symm_symm y).symm, M.phi_transport_left]
  rw [h1] at h; simpa using congrArg (M.transport heq.symm) h

/-- `M.phi x y : M.fiber x →+ M.fiber (y ◃ x)` bundled as an `AddEquiv`. -/
def phiEquiv (x y : X) : M.fiber x ≃+ M.fiber (y ◃ x) where
  toFun := M.phi x y
  invFun b := M.transport (by rw [SymmetricRack.symm_act_eq_invAct, Rack.left_inv])
    (M.phi (y ◃ x) (SymmetricRack.symm y) b)
  left_inv a := by dsimp only; rw [M.map_phi_symm_phi]; simp
  right_inv b := by
    dsimp only
    have hact : SymmetricRack.symm y ◃ (y ◃ x) = x := by
      rw [SymmetricRack.symm_act_eq_invAct, Rack.left_inv]
    rw [M.phi_transport_left hact, M.map_phi_inv, transport_eq_rec, transport_trans]
    exact M.transport_apply_rfl b
  map_add' := (M.phi x y).map_add

@[simp, grind =] theorem phiEquiv_apply (x y : X) (a : M.fiber x) :
    M.phiEquiv x y a = M.phi x y a := rfl
@[simp] theorem phiEquiv_symm_apply (x y : X) (b : M.fiber (y ◃ x)) :
    (M.phiEquiv x y).symm b =
      M.transport (by rw [SymmetricRack.symm_act_eq_invAct, Rack.left_inv])
        (M.phi (y ◃ x) (SymmetricRack.symm y) b) := rfl
@[simp] theorem toAddMonoidHom_phiEquiv (x y : X) :
    (M.phiEquiv x y : M.fiber x →+ M.fiber (y ◃ x)) = M.phi x y := rfl
/-- Every structure map `M.phi x y : M.fiber x →+ M.fiber (y ◃ x)` is bijective. -/
theorem phi_bijective (x y : X) : Function.Bijective (M.phi x y) := (M.phiEquiv x y).bijective

/-- `M.eta x : M.fiber x →+ M.fiber (SymmetricRack.symm x)` bundled as an `AddEquiv`. -/
def etaEquiv (x : X) : M.fiber x ≃+ M.fiber (SymmetricRack.symm x) where
  toFun := M.eta x
  invFun b := M.transport (SymmetricRack.symm_symm x) (M.eta (SymmetricRack.symm x) b)
  left_inv a := by dsimp only; rw [M.map_eta_eta]; simp
  right_inv b := by dsimp only; rw [M.eta_transport, M.map_eta_eta]; simp
  map_add' := (M.eta x).map_add

@[simp, grind =] theorem etaEquiv_apply (x : X) (a : M.fiber x) :
    M.etaEquiv x a = M.eta x a := rfl
@[simp] theorem etaEquiv_symm_apply (x : X) (b : M.fiber (SymmetricRack.symm x)) :
    (M.etaEquiv x).symm b =
      M.transport (SymmetricRack.symm_symm x) (M.eta (SymmetricRack.symm x) b) := rfl
@[simp] theorem toAddMonoidHom_etaEquiv (x : X) :
    (M.etaEquiv x : M.fiber x →+ M.fiber (SymmetricRack.symm x)) = M.eta x := rfl
/-- Every involution map `M.eta x` is bijective. -/
theorem eta_bijective (x : X) : Function.Bijective (M.eta x) := (M.etaEquiv x).bijective
/-- A symmetric rack module `M` is **homogeneous** if all constituent fibers `M.fiber x` are
pairwise isomorphic. -/
def IsHomogeneous (M : SymRackModule.{u, v} X) : Prop :=
  ∀ x y : X, Nonempty (M.fiber x ≃+ M.fiber y)
@[simp, grind =] theorem isHomogeneous_iff (M : SymRackModule.{u, v} X) :
    M.IsHomogeneous ↔ ∀ x y : X, Nonempty (M.fiber x ≃+ M.fiber y) := Iff.rfl
end DerivedAPI

section QuandlePred
variable {X : Type u} [SymmetricQuandle X]
/-- Predicate expressing the symmetric quandle module axiom (M9):
`ϕ_{x,x}(a) + ψ_{x,x}(a) = a` (up to transport along `x ◃ x = x`). -/
def IsQuandleModule (M : SymRackModule.{u, v} X) : Prop :=
  ∀ (x : X) (a : M.fiber x), M.phi x x a + M.psi x x a = M.transport (Quandle.fix (α := X)).symm a
@[simp, grind =] theorem isQuandleModule_iff (M : SymRackModule.{u, v} X) :
    M.IsQuandleModule ↔
      ∀ (x : X) (a : M.fiber x),
        M.phi x x a + M.psi x x a = M.transport (Quandle.fix (α := X)).symm a := Iff.rfl
end QuandlePred
end SymRackModule

/-- A module over a symmetric quandle `X` is a `SymRackModule X` satisfying axiom (M9). -/
structure SymQuandleModule (X : Type u) [SymmetricQuandle X] : Type (max u (v + 1))
    extends SymRackModule.{u, v} X where
  /-- Axiom (M9): `ϕ_{x,x}(a) + ψ_{x,x}(a) = a` (up to transport along `x ◃ x = x`). -/
  map_quandle : ∀ (x : X) (a : fiber x),
    phi x x a + psi x x a = ((Quandle.fix (α := X)).symm ▸ a : fiber (x ◃ x))

/-- Underlying `SymRackModule` of a `SymQuandleModule`. -/
add_decl_doc SymQuandleModule.toSymRackModule

namespace SymQuandleModule
variable {X : Type u} [SymmetricQuandle X]
@[ext] theorem ext {M N : SymQuandleModule.{u, v} X}
    (h : M.toSymRackModule = N.toSymRackModule) : M = N := by
  obtain ⟨_, _⟩ := M; obtain ⟨_, _⟩ := N; congr
/-- Every `SymQuandleModule X` satisfies `SymRackModule.IsQuandleModule`. -/
theorem isQuandleModule (M : SymQuandleModule.{u, v} X) : M.toSymRackModule.IsQuandleModule := by
  intro x a; simpa using M.map_quandle x a
/-- Construct a `SymQuandleModule X` from a `SymRackModule X` satisfying `IsQuandleModule`. -/
def ofSymRackModule (M : SymRackModule.{u, v} X) (hM : M.IsQuandleModule) :
    SymQuandleModule.{u, v} X where
  toSymRackModule := M
  map_quandle x a := by simpa using hM x a
@[simp] theorem ofSymRackModule_toSymRackModule (M : SymRackModule.{u, v} X)
    (hM : M.IsQuandleModule) : (ofSymRackModule M hM).toSymRackModule = M := rfl
end SymQuandleModule

/-! ### Trunk-Map Correspondence -/

namespace SymRackModule

section TrunkBridge
variable {X : Type u} [SymmetricRack X]

/-- Bundle the fiber `M.fiber x` as an object of `AddCommGrpCat`. -/
abbrev fiberObj (M : SymRackModule.{u, v} X) (x : X) : AddCommGrpCat.{v} :=
  AddCommGrpCat.of (M.fiber x)

/-- Evaluation of a transported `AddCommGrpCat.ofHom` morphism on a fiber element. -/
theorem eq_rec_ofHom_apply (M : SymRackModule.{u, v} X) {a b c : X} (h : b = c)
    (f : M.fiber a →+ M.fiber b) (u : M.fiber a) :
    ((h ▸ (AddCommGrpCat.ofHom f : M.fiberObj a ⟶ M.fiberObj b) :
      M.fiberObj a ⟶ M.fiberObj c)).hom u = M.transport h (f u) := by subst h; rfl

/-- The trunk map `SymRack.trunk X → abTrunk` associated to a symmetric rack module `M`. -/
def toTrunkMap (M : SymRackModule.{u, v} X) : TrunkMap (SymRack.trunk X) abTrunk.{v} where
  obj x := M.fiberObj x
  map
    | .id x => 𝟙 (M.fiberObj x)
    | .gamma x hb => hb ▸ (AddCommGrpCat.ofHom (M.eta x) : M.fiberObj x ⟶ M.fiberObj _)
    | .alpha x y hb => hb ▸ (AddCommGrpCat.ofHom (M.phi x y) : M.fiberObj x ⟶ M.fiberObj _)
    | .beta x y hb => hb ▸ (AddCommGrpCat.ofHom (M.psi x y) : M.fiberObj y ⟶ M.fiberObj _)
  map_square' {A B C D} {f g h i} hsq := by
    induction hsq with
    | phiPhi x y z =>
      refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (a : M.fiber x) ↦ ?_)
      simpa only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, AddCommGrpCat.hom_ofHom,
        M.eq_rec_ofHom_apply, transport_eq_rec] using M.map_phi_phi x y z a
    | phiPsi x y z =>
      refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (b : M.fiber y) ↦ ?_)
      simpa only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, AddCommGrpCat.hom_ofHom,
        M.eq_rec_ofHom_apply, transport_eq_rec] using M.map_phi_psi x y z b
    | etaPhi x y =>
      refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (a : M.fiber x) ↦ ?_)
      simpa only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, AddCommGrpCat.hom_ofHom,
        M.eq_rec_ofHom_apply, transport_eq_rec] using M.map_eta_phi x y a
    | psiSymm x y =>
      refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (b : M.fiber y) ↦ ?_)
      simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, AddCommGrpCat.hom_ofHom,
        AddCommGrpCat.hom_id, AddMonoidHom.id_apply, M.eq_rec_ofHom_apply, M.map_psi_symm]; simp
    | etaEta x =>
      refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (a : M.fiber x) ↦ ?_)
      simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, AddCommGrpCat.hom_ofHom,
        AddCommGrpCat.hom_id, AddMonoidHom.id_apply, M.eq_rec_ofHom_apply, M.map_eta_eta]; simp
    | phiInv x y =>
      refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (a : M.fiber x) ↦ ?_)
      simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, AddCommGrpCat.hom_ofHom,
        AddCommGrpCat.hom_id, AddMonoidHom.id_apply, M.eq_rec_ofHom_apply, M.map_phi_inv]; simp
@[simp] theorem toTrunkMap_obj (M : SymRackModule.{u, v} X) (x : X) :
    M.toTrunkMap.obj x = M.fiberObj x := rfl
@[simp] theorem toTrunkMap_map_id (M : SymRackModule.{u, v} X) (x : X) :
    M.toTrunkMap.map (.id x) = 𝟙 (M.fiberObj x) := rfl
@[simp] theorem toTrunkMap_map_alpha (M : SymRackModule.{u, v} X) (x y : X) :
    M.toTrunkMap.map (.alpha x y rfl) = AddCommGrpCat.ofHom (M.phi x y) := rfl
@[simp] theorem toTrunkMap_map_beta (M : SymRackModule.{u, v} X) (x y : X) :
    M.toTrunkMap.map (.beta x y rfl) = AddCommGrpCat.ofHom (M.psi x y) := rfl
@[simp] theorem toTrunkMap_map_gamma (M : SymRackModule.{u, v} X) (x : X) :
    M.toTrunkMap.map (.gamma x rfl) = AddCommGrpCat.ofHom (M.eta x) := rfl

/-- The trunk map `M.toTrunkMap` of every `SymRackModule X` satisfies
`SymRack.IsModuleTrunkMap`. -/
theorem toTrunkMap_isModuleTrunkMap (M : SymRackModule.{u, v} X) :
    SymRack.IsModuleTrunkMap M.toTrunkMap := by
  refine ⟨fun _ ↦ rfl, fun x y ↦ ?_, fun x y z ↦ ?_, fun x y ↦ ?_⟩
  · exact ⟨AddCommGrpCat.ofHom (M.phiEquiv x y).symm.toAddMonoidHom,
      AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a ↦ (M.phiEquiv x y).symm_apply_apply a),
      AddCommGrpCat.hom_ext (AddMonoidHom.ext fun b ↦ (M.phiEquiv x y).apply_symm_apply b)⟩
  · refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (c : M.fiber z) ↦ ?_)
    change M.psi (y ◃ x) z c =
      ((Shelf.self_distrib (α := X)).symm ▸
        (AddCommGrpCat.ofHom (M.phi (z ◃ x) (z ◃ y)) : M.fiberObj _ ⟶ _)).hom (M.psi x z c) +
      ((Shelf.self_distrib (α := X)).symm ▸
        (AddCommGrpCat.ofHom (M.psi (z ◃ x) (z ◃ y)) : M.fiberObj _ ⟶ _)).hom (M.psi y z c)
    rw [M.eq_rec_ofHom_apply, M.eq_rec_ofHom_apply, ← map_add]; simpa using M.map_psi_act x y z c
  · refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (b : M.fiber y) ↦ ?_)
    change ((SymRack.act_symm_act x y) ▸ (AddCommGrpCat.ofHom
        (M.phi (SymmetricRack.symm y ◃ x) y) : M.fiberObj _ ⟶ _)).hom
        (M.psi x (SymmetricRack.symm y) (M.eta y b)) =
      -((SymRack.act_symm_act x y) ▸ (AddCommGrpCat.ofHom
        (M.psi (SymmetricRack.symm y ◃ x) y) : M.fiberObj _ ⟶ _)).hom b
    rw [M.eq_rec_ofHom_apply, M.eq_rec_ofHom_apply, M.map_phi_psi_eta, map_neg]

/-- Evaluation of a trunk map on a transported `alpha` morphism. -/
theorem trunkMap_alpha_apply (F : TrunkMap (SymRack.trunk X) abTrunk.{v}) (x y : X)
    {b : X} (hb : y ◃ x = b) (u : F.obj x) :
    (F.map (.alpha x y hb)).hom u = (hb ▸ (F.map (.alpha x y rfl)).hom u : F.obj b) := by
  subst hb; rfl
/-- Evaluation of a trunk map on a transported `beta` morphism. -/
theorem trunkMap_beta_apply (F : TrunkMap (SymRack.trunk X) abTrunk.{v}) (x y : X)
    {b : X} (hb : y ◃ x = b) (u : F.obj y) :
    (F.map (.beta x y hb)).hom u = (hb ▸ (F.map (.beta x y rfl)).hom u : F.obj b) := by
  subst hb; rfl
/-- Evaluation of a trunk map on a transported `gamma` morphism. -/
theorem trunkMap_gamma_apply (F : TrunkMap (SymRack.trunk X) abTrunk.{v}) (x : X)
    {b : X} (hb : SymmetricRack.symm x = b) (u : F.obj x) :
    (F.map (.gamma x hb)).hom u = (hb ▸ (F.map (.gamma x rfl)).hom u : F.obj b) := by
  subst hb; rfl

private theorem eq_rec_eq_iff {Y : Type u} {P : Y → Type v} {a b : Y} (h : a = b) (u : P a)
    (v : P b) : (h ▸ u : P b) = v ↔ u = (h.symm ▸ v : P a) := by subst h; rfl
private theorem trunkMap_eq_rec_add (F : TrunkMap (SymRack.trunk X) abTrunk.{v}) {a b : X}
    (h : a = b) (u v : F.obj a) :
    (h ▸ (u + v) : F.obj b) = (h ▸ u : F.obj b) + (h ▸ v : F.obj b) := by subst h; rfl
private theorem trunkMap_eq_rec_neg (F : TrunkMap (SymRack.trunk X) abTrunk.{v}) {a b : X}
    (h : a = b) (u : F.obj a) : (h ▸ (-u) : F.obj b) = -(h ▸ u : F.obj b) := by subst h; rfl
private theorem eq_rec_injective {Y : Type u} {P : Y → Type v} {a b : Y} (h : a = b)
    {u v : P a} (huv : (h ▸ u : P b) = (h ▸ v : P b)) : u = v := by subst h; exact huv
private theorem map_comm_apply (F : TrunkMap (SymRack.trunk X) abTrunk.{v}) {a b c d : X}
    {f : SymRack.TrunkHom X a b} {g : SymRack.TrunkHom X a c} {h : SymRack.TrunkHom X b d}
    {i : SymRack.TrunkHom X c d} (hsq : SymRack.TrunkSquare X f g h i) (u : F.obj a) :
    (F.map h).hom ((F.map f).hom u) = (F.map i).hom ((F.map g).hom u) :=
  DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (F.map_comm hsq)) u

/-- Construct a `SymRackModule X` from any trunk map `F : TrunkMap (SymRack.trunk X) abTrunk`
satisfying `SymRack.IsModuleTrunkMap F`. -/
def ofTrunkMap (F : TrunkMap (SymRack.trunk X) abTrunk.{v})
    (hF : SymRack.IsModuleTrunkMap F) : SymRackModule.{u, v} X where
  fiber x := F.obj x
  instAddCommGroup x := (F.obj x).str
  phi x y := (F.map (.alpha x y rfl)).hom
  psi x y := (F.map (.beta x y rfl)).hom
  eta x := (F.map (.gamma x rfl)).hom
  map_phi_phi x y z a := by
    exact (map_comm_apply F (.phiPhi x y z) a).trans
      (trunkMap_alpha_apply F (z ◃ x) (z ◃ y) Shelf.self_distrib.symm _)
  map_phi_psi x y z b := by
    exact (map_comm_apply F (.phiPsi x y z) b).trans
      (trunkMap_beta_apply F (z ◃ x) (z ◃ y) Shelf.self_distrib.symm _)
  map_eta_eta x a := by
    have h := map_comm_apply F (.etaEta x) a
    rw [hF.1 x, AddCommGrpCat.hom_id, AddMonoidHom.id_apply, AddMonoidHom.id_apply,
      trunkMap_gamma_apply F (SymmetricRack.symm x) (SymmetricRack.symm_symm x)] at h
    exact (eq_rec_eq_iff (P := fun t ↦ (F.obj t : Type v)) (SymmetricRack.symm_symm x) _ a).mp h
  map_eta_phi x y a := by
    exact (map_comm_apply F (.etaPhi x y) a).trans
      (trunkMap_alpha_apply F (SymmetricRack.symm x) y (SymmetricRack.symm_act x y).symm _)
  map_psi_symm x y b := by
    have h := map_comm_apply F (.psiSymm x y) b
    rw [hF.1 y, AddCommGrpCat.hom_id, AddMonoidHom.id_apply,
      trunkMap_beta_apply F (SymmetricRack.symm x) y (SymmetricRack.symm_act x y).symm] at h
    exact (eq_rec_eq_iff (P := fun t ↦ (F.obj t : Type v)) (SymmetricRack.symm_act x y).symm
      _ _).mp h.symm
  map_phi_inv x y a := by
    have h := map_comm_apply F (.phiInv x y) a
    rw [hF.1 x, AddCommGrpCat.hom_id, AddMonoidHom.id_apply, AddMonoidHom.id_apply,
      trunkMap_alpha_apply F (SymmetricRack.symm y ◃ x) y (SymRack.act_symm_act x y)] at h
    exact (eq_rec_eq_iff (P := fun t ↦ (F.obj t : Type v)) (SymRack.act_symm_act x y) _ a).mp h
  map_psi_act x y z c := by
    have h := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (hF.2.2.1 x y z)) c
    rw [AddCommGrpCat.hom_add, AddMonoidHom.add_apply, AddCommGrpCat.hom_comp,
      AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      trunkMap_alpha_apply F (z ◃ x) (z ◃ y) Shelf.self_distrib.symm,
      trunkMap_beta_apply F (z ◃ x) (z ◃ y) Shelf.self_distrib.symm] at h
    exact h.trans (trunkMap_eq_rec_add F (Shelf.self_distrib (α := X)).symm _ _).symm
  map_phi_psi_eta x y b := by
    have h := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (hF.2.2.2 x y)) b
    have hact := SymRack.act_symm_act x y
    rw [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply, AddCommGrpCat.hom_neg, AddMonoidHom.neg_apply,
      trunkMap_alpha_apply F (SymmetricRack.symm y ◃ x) y hact,
      trunkMap_beta_apply F (SymmetricRack.symm y ◃ x) y hact] at h
    exact eq_rec_injective (P := fun t ↦ (F.obj t : Type v)) hact
      (h.trans (trunkMap_eq_rec_neg F hact _).symm)
@[simp] theorem ofTrunkMap_fiber (F : TrunkMap (SymRack.trunk X) abTrunk.{v})
    (hF : SymRack.IsModuleTrunkMap F) (x : X) : (ofTrunkMap F hF).fiber x = F.obj x := rfl
@[simp] theorem ofTrunkMap_phi (F : TrunkMap (SymRack.trunk X) abTrunk.{v})
    (hF : SymRack.IsModuleTrunkMap F) (x y : X) :
    (ofTrunkMap F hF).phi x y = (F.map (.alpha x y rfl)).hom := rfl
@[simp] theorem ofTrunkMap_psi (F : TrunkMap (SymRack.trunk X) abTrunk.{v})
    (hF : SymRack.IsModuleTrunkMap F) (x y : X) :
    (ofTrunkMap F hF).psi x y = (F.map (.beta x y rfl)).hom := rfl
@[simp] theorem ofTrunkMap_eta (F : TrunkMap (SymRack.trunk X) abTrunk.{v})
    (hF : SymRack.IsModuleTrunkMap F) (x : X) :
    (ofTrunkMap F hF).eta x = (F.map (.gamma x rfl)).hom := rfl
/-- Converting a `SymRackModule` to a trunk map and back recovers the exact same module. -/
theorem ofTrunkMap_toTrunkMap (M : SymRackModule.{u, v} X) :
    ofTrunkMap M.toTrunkMap M.toTrunkMap_isModuleTrunkMap = M := by cases M; rfl
/-- Converting a module trunk map `F` to a `SymRackModule` and back recovers `F`. -/
theorem toTrunkMap_ofTrunkMap (F : TrunkMap (SymRack.trunk X) abTrunk.{v})
    (hF : SymRack.IsModuleTrunkMap F) : (ofTrunkMap F hF).toTrunkMap = F := by
  refine TrunkMap.ext (fun _ ↦ rfl) (fun {a b} f ↦ heq_of_eq ?_)
  induction f with
  | id x => exact (hF.1 x).symm
  | gamma x hb => subst hb; exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl)
  | alpha x y hb => subst hb; exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl)
  | beta x y hb => subst hb; exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl)
end TrunkBridge
end SymRackModule

namespace SymQuandleModule
variable {X : Type u} [SymmetricQuandle X]
/-- The trunk map of a `SymQuandleModule X` satisfies `SymQuandle.IsModuleTrunkMap`. -/
theorem toTrunkMap_isModuleTrunkMap (M : SymQuandleModule.{u, v} X) :
    SymQuandle.IsModuleTrunkMap M.toSymRackModule.toTrunkMap := by
  refine ⟨M.toSymRackModule.toTrunkMap_isModuleTrunkMap, fun x ↦ ?_⟩
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (a : M.fiber x) ↦ ?_)
  change ((Quandle.fix (α := X)) ▸
      (AddCommGrpCat.ofHom (M.phi x x) : M.toSymRackModule.fiberObj x ⟶ _)).hom a +
    ((Quandle.fix (α := X)) ▸
      (AddCommGrpCat.ofHom (M.psi x x) : M.toSymRackModule.fiberObj x ⟶ _)).hom a = a
  rw [M.toSymRackModule.eq_rec_ofHom_apply, M.toSymRackModule.eq_rec_ofHom_apply, ← map_add,
    M.isQuandleModule x a]
  exact M.toSymRackModule.transport_apply_symm _ a
/-- Construct a `SymQuandleModule X` from any trunk map `F : TrunkMap (SymRack.trunk X) abTrunk`
satisfying `SymQuandle.IsModuleTrunkMap F`. -/
def ofTrunkMap (F : TrunkMap (SymRack.trunk X) abTrunk.{v})
    (hF : SymQuandle.IsModuleTrunkMap F) : SymQuandleModule.{u, v} X where
  toSymRackModule := SymRackModule.ofTrunkMap F hF.1
  map_quandle x a := by
    have h := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (hF.2 x)) a
    have h' : (F.map (.alpha x x Quandle.fix)).hom a + (F.map (.beta x x Quandle.fix)).hom a =
        (𝟙 (F.obj x) : F.obj x ⟶ F.obj x).hom a := h
    rw [SymRackModule.trunkMap_alpha_apply F x x (Quandle.fix (α := X)) a,
      SymRackModule.trunkMap_beta_apply F x x (Quandle.fix (α := X)) a] at h'
    exact (SymRackModule.eq_rec_eq_iff (P := fun t ↦ (F.obj t : Type v))
      (Quandle.fix (α := X)) _ a).mp <|
      (SymRackModule.trunkMap_eq_rec_add F (Quandle.fix (α := X)) _ _).trans h'
@[simp] theorem ofTrunkMap_toSymRackModule (F : TrunkMap (SymRack.trunk X) abTrunk.{v})
    (hF : SymQuandle.IsModuleTrunkMap F) :
    (ofTrunkMap F hF).toSymRackModule = SymRackModule.ofTrunkMap F hF.1 := rfl
end SymQuandleModule

/-! ### Morphisms and Equivalences of Modules -/

/-- A morphism between symmetric rack modules `M` and `N` is a family of additive group
homomorphisms `app x : M.fiber x →+ N.fiber x` commuting with `phi`, `psi`, and `eta`. -/
structure SymRackModuleHom {X : Type u} [SymmetricRack X]
    (M N : SymRackModule.{u, v} X) : Type (max u v) where
  /-- Component homomorphism `f_x : M.fiber x →+ N.fiber x` at each `x : X`. -/
  app : ∀ x : X, M.fiber x →+ N.fiber x
  /-- Compatibility with `phi`. -/
  map_phi : ∀ (x y : X) (a : M.fiber x), N.phi x y (app x a) = app (y ◃ x) (M.phi x y a)
  /-- Compatibility with `psi`. -/
  map_psi : ∀ (x y : X) (b : M.fiber y), N.psi x y (app y b) = app (y ◃ x) (M.psi x y b)
  /-- Compatibility with `eta`. -/
  map_eta : ∀ (x : X) (a : M.fiber x), N.eta x (app x a) = app (SymmetricRack.symm x) (M.eta x a)

namespace SymRackModuleHom
variable {X : Type u} [SymmetricRack X] {M N P : SymRackModule.{u, v} X}
@[ext] theorem ext {f g : SymRackModuleHom M N} (h : ∀ x : X, f.app x = g.app x) : f = g := by
  obtain ⟨_, _, _, _⟩ := f; obtain ⟨_, _, _, _⟩ := g; congr 1; exact funext h
/-- Pointwise extensionality for `SymRackModuleHom`. -/
theorem ext_apply {f g : SymRackModuleHom M N}
    (h : ∀ (x : X) (a : M.fiber x), f.app x a = g.app x a) : f = g :=
  ext fun x ↦ AddMonoidHom.ext (h x)
/-- Morphisms commute with fiber transport. -/
theorem map_transport (f : SymRackModuleHom M N) {x y : X} (h : x = y) (a : M.fiber x) :
    f.app y (M.transport h a) = N.transport h (f.app x a) := by subst h; rfl
/-- The identity morphism of a symmetric rack module `M`. -/
def id (M : SymRackModule.{u, v} X) : SymRackModuleHom M M :=
  ⟨fun x ↦ AddMonoidHom.id (M.fiber x), fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
/-- Composition of morphisms of symmetric rack modules. -/
def comp (g : SymRackModuleHom N P) (f : SymRackModuleHom M N) : SymRackModuleHom M P where
  app x := (g.app x).comp (f.app x)
  map_phi x y a := by simp only [AddMonoidHom.comp_apply, g.map_phi, f.map_phi]
  map_psi x y b := by simp only [AddMonoidHom.comp_apply, g.map_psi, f.map_psi]
  map_eta x a := by simp only [AddMonoidHom.comp_apply, g.map_eta, f.map_eta]
@[simp, grind =] theorem id_app (M : SymRackModule.{u, v} X) (x : X) :
    (id M).app x = AddMonoidHom.id (M.fiber x) := rfl
@[simp, grind =] theorem comp_app (g : SymRackModuleHom N P) (f : SymRackModuleHom M N) (x : X) :
    (g.comp f).app x = (g.app x).comp (f.app x) := rfl
@[simp] theorem comp_id (f : SymRackModuleHom M N) : f.comp (id M) = f :=
  ext fun _ ↦ AddMonoidHom.comp_id _
@[simp] theorem id_comp (f : SymRackModuleHom M N) : (id N).comp f = f :=
  ext fun _ ↦ AddMonoidHom.id_comp _
@[simp] theorem comp_assoc {Q : SymRackModule.{u, v} X} (h : SymRackModuleHom P Q)
    (g : SymRackModuleHom N P) (f : SymRackModuleHom M N) :
    (h.comp g).comp f = h.comp (g.comp f) := ext fun _ ↦ AddMonoidHom.comp_assoc _ _ _
/-- Zero morphism of symmetric rack modules. -/
instance instZero : Zero (SymRackModuleHom M N) :=
  ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩
/-- Pointwise sum of morphisms of symmetric rack modules. -/
instance instAdd : Add (SymRackModuleHom M N) :=
  ⟨fun f g ↦ ⟨fun x ↦ f.app x + g.app x, fun x y a ↦ by simp [map_add, f.map_phi, g.map_phi],
    fun x y b ↦ by simp [map_add, f.map_psi, g.map_psi],
    fun x a ↦ by simp [map_add, f.map_eta, g.map_eta]⟩⟩
/-- Pointwise negation of a morphism of symmetric rack modules. -/
instance instNeg : Neg (SymRackModuleHom M N) :=
  ⟨fun f ↦ ⟨fun x ↦ -f.app x, fun x y a ↦ by simp [map_neg, f.map_phi],
    fun x y b ↦ by simp [map_neg, f.map_psi], fun x a ↦ by simp [map_neg, f.map_eta]⟩⟩
/-- Pointwise difference of morphisms of symmetric rack modules. -/
instance instSub : Sub (SymRackModuleHom M N) :=
  ⟨fun f g ↦ ⟨fun x ↦ f.app x - g.app x, fun x y a ↦ by simp [map_sub, f.map_phi, g.map_phi],
    fun x y b ↦ by simp [map_sub, f.map_psi, g.map_psi],
    fun x a ↦ by simp [map_sub, f.map_eta, g.map_eta]⟩⟩
/-- Pointwise `ℕ`-scalar multiple of a morphism of symmetric rack modules. -/
instance instSMulNat : SMul ℕ (SymRackModuleHom M N) :=
  ⟨fun n f ↦ ⟨fun x ↦ n • f.app x, fun x y a ↦ by simp [map_nsmul, f.map_phi],
    fun x y b ↦ by simp [map_nsmul, f.map_psi], fun x a ↦ by simp [map_nsmul, f.map_eta]⟩⟩
/-- Pointwise `ℤ`-scalar multiple of a morphism of symmetric rack modules. -/
instance instSMulInt : SMul ℤ (SymRackModuleHom M N) :=
  ⟨fun n f ↦ ⟨fun x ↦ n • f.app x, fun x y a ↦ by simp [map_zsmul, f.map_phi],
    fun x y b ↦ by simp [map_zsmul, f.map_psi], fun x a ↦ by simp [map_zsmul, f.map_eta]⟩⟩
/-- Pointwise abelian group structure on `SymRackModuleHom M N`. -/
instance instAddCommGroup : AddCommGroup (SymRackModuleHom M N) :=
  Function.Injective.addCommGroup (fun f : SymRackModuleHom M N ↦ f.app)
    (fun _ _ h ↦ ext fun x ↦ congrFun h x)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
@[simp, grind =] theorem zero_app (x : X) : (0 : SymRackModuleHom M N).app x = 0 := rfl
@[simp, grind =] theorem add_app (f g : SymRackModuleHom M N) (x : X) :
    (f + g).app x = f.app x + g.app x := rfl
@[simp, grind =] theorem neg_app (f : SymRackModuleHom M N) (x : X) : (-f).app x = -f.app x := rfl
@[simp, grind =] theorem sub_app (f g : SymRackModuleHom M N) (x : X) :
    (f - g).app x = f.app x - g.app x := rfl
@[simp, grind =] theorem nsmul_app (n : ℕ) (f : SymRackModuleHom M N) (x : X) :
    (n • f).app x = n • f.app x := rfl
@[simp, grind =] theorem zsmul_app (n : ℤ) (f : SymRackModuleHom M N) (x : X) :
    (n • f).app x = n • f.app x := rfl

/-- Convert `f : SymRackModuleHom M N` into a natural transformation
`M.toTrunkMap ⟶ N.toTrunkMap`. -/
def toTrunkNatTrans (f : SymRackModuleHom M N) : M.toTrunkMap ⟶ N.toTrunkMap where
  app x := AddCommGrpCat.ofHom (f.app x)
  naturality {a b} m := by
    induction m with
    | id _ => exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl)
    | gamma x hb =>
      subst hb; exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun u ↦ (f.map_eta x u).symm)
    | alpha x y hb =>
      subst hb; exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun u ↦ (f.map_phi x y u).symm)
    | beta x y hb =>
      subst hb; exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun u ↦ (f.map_psi x y u).symm)
@[simp] theorem toTrunkNatTrans_app (f : SymRackModuleHom M N) (x : X) :
    f.toTrunkNatTrans.app x = AddCommGrpCat.ofHom (f.app x) := rfl
/-- Recover a `SymRackModuleHom M N` from a natural transformation
`M.toTrunkMap ⟶ N.toTrunkMap`. -/
def ofTrunkNatTrans (α : M.toTrunkMap ⟶ N.toTrunkMap) : SymRackModuleHom M N where
  app x := (α.app x).hom
  map_phi x y a :=
    (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (α.naturality (.alpha x y rfl))) a).symm
  map_psi x y b :=
    (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (α.naturality (.beta x y rfl))) b).symm
  map_eta x a :=
    (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (α.naturality (.gamma x rfl))) a).symm
@[simp] theorem ofTrunkNatTrans_app (α : M.toTrunkMap ⟶ N.toTrunkMap) (x : X) :
    (ofTrunkNatTrans α).app x = (α.app x).hom := rfl
@[simp] theorem ofTrunkNatTrans_toTrunkNatTrans (f : SymRackModuleHom M N) :
    ofTrunkNatTrans f.toTrunkNatTrans = f := ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl
@[simp] theorem toTrunkNatTrans_ofTrunkNatTrans (α : M.toTrunkMap ⟶ N.toTrunkMap) :
    (ofTrunkNatTrans α).toTrunkNatTrans = α :=
  TrunkNatTrans.ext fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl)
end SymRackModuleHom

/-- An isomorphism of symmetric rack modules is a family of additive group equivalences
`app x : M.fiber x ≃+ N.fiber x` compatible with `phi`, `psi`, and `eta`. -/
structure SymRackModuleEquiv {X : Type u} [SymmetricRack X]
    (M N : SymRackModule.{u, v} X) : Type (max u v) where
  /-- Component additive group equivalence `f_x : M.fiber x ≃+ N.fiber x`. -/
  app : ∀ x : X, M.fiber x ≃+ N.fiber x
  /-- Compatibility with `phi`. -/
  map_phi : ∀ (x y : X) (a : M.fiber x), N.phi x y (app x a) = app (y ◃ x) (M.phi x y a)
  /-- Compatibility with `psi`. -/
  map_psi : ∀ (x y : X) (b : M.fiber y), N.psi x y (app y b) = app (y ◃ x) (M.psi x y b)
  /-- Compatibility with `eta`. -/
  map_eta : ∀ (x : X) (a : M.fiber x), N.eta x (app x a) = app (SymmetricRack.symm x) (M.eta x a)

namespace SymRackModuleEquiv
variable {X : Type u} [SymmetricRack X] {M N P : SymRackModule.{u, v} X}
@[ext] theorem ext {e₁ e₂ : SymRackModuleEquiv M N} (h : ∀ x : X, e₁.app x = e₂.app x) :
    e₁ = e₂ := by
  obtain ⟨_, _, _, _⟩ := e₁; obtain ⟨_, _, _, _⟩ := e₂; congr 1; exact funext h
/-- Underlying `SymRackModuleHom` of a `SymRackModuleEquiv`. -/
def toHom (e : SymRackModuleEquiv M N) : SymRackModuleHom M N :=
  ⟨fun x ↦ (e.app x).toAddMonoidHom, e.map_phi, e.map_psi, e.map_eta⟩
/-- Identity equivalence of a symmetric rack module. -/
def refl (M : SymRackModule.{u, v} X) : SymRackModuleEquiv M M :=
  ⟨fun x ↦ AddEquiv.refl (M.fiber x), fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
/-- Inverse of an equivalence of symmetric rack modules. -/
def symm (e : SymRackModuleEquiv M N) : SymRackModuleEquiv N M where
  app x := (e.app x).symm
  map_phi x y a := (e.app (y ◃ x)).injective <| by
    rw [AddEquiv.apply_symm_apply, ← e.map_phi, AddEquiv.apply_symm_apply]
  map_psi x y b := (e.app (y ◃ x)).injective <| by
    rw [AddEquiv.apply_symm_apply, ← e.map_psi, AddEquiv.apply_symm_apply]
  map_eta x a := (e.app (SymmetricRack.symm x)).injective <| by
    rw [AddEquiv.apply_symm_apply, ← e.map_eta, AddEquiv.apply_symm_apply]
/-- Composition of equivalences of symmetric rack modules. -/
def trans (e₁ : SymRackModuleEquiv M N) (e₂ : SymRackModuleEquiv N P) :
    SymRackModuleEquiv M P where
  app x := (e₁.app x).trans (e₂.app x)
  map_phi x y a := by simp only [AddEquiv.trans_apply, e₂.map_phi, e₁.map_phi]
  map_psi x y b := by simp only [AddEquiv.trans_apply, e₂.map_psi, e₁.map_psi]
  map_eta x a := by simp only [AddEquiv.trans_apply, e₂.map_eta, e₁.map_eta]
@[simp] theorem toHom_app (e : SymRackModuleEquiv M N) (x : X) :
    e.toHom.app x = (e.app x).toAddMonoidHom := rfl
@[simp] theorem refl_app (M : SymRackModule.{u, v} X) (x : X) :
    (refl M).app x = AddEquiv.refl (M.fiber x) := rfl
@[simp] theorem symm_app (e : SymRackModuleEquiv M N) (x : X) :
    e.symm.app x = (e.app x).symm := rfl
@[simp] theorem trans_app (e₁ : SymRackModuleEquiv M N) (e₂ : SymRackModuleEquiv N P) (x : X) :
    (e₁.trans e₂).app x = (e₁.app x).trans (e₂.app x) := rfl
@[simp] theorem symm_symm (e : SymRackModuleEquiv M N) : e.symm.symm = e := ext fun _ ↦ rfl
@[simp] theorem symm_trans_self (e : SymRackModuleEquiv M N) : e.symm.trans e = refl N :=
  ext fun x ↦ (e.app x).symm_trans_self
@[simp] theorem self_trans_symm (e : SymRackModuleEquiv M N) : e.trans e.symm = refl M :=
  ext fun x ↦ (e.app x).self_trans_symm
end SymRackModuleEquiv

end Papers.arxiv_2401_14143
