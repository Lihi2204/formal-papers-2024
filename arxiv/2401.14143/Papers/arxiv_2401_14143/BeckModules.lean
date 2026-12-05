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

public import PaperLib.Algebra.Quandle.Symmetric.Limits
public import Papers.arxiv_2401_14143.ModuleCategory

import Mathlib.Tactic.Abel

/-!
# Semidirect Products and Beck Module Functors over Symmetric Racks and Quandles

Semidirect products `M.SemidirectProd` and the functors between algebraic modules and Beck modules
from Section 4 of Karmakar--Saraf--Singh (`arXiv:2401.14143v1`), under `y ◃ x` for `x * y`.

## Main declarations
* `SymRackModule.SemidirectProd`, `SymRackModule.SemidirectProd.instSymmetricRack`,
  `SymQuandleModule.SemidirectProd`, `SymQuandleModule.instSymmetricQuandleSemidirectProd`.
* `SymRackModule.proj`, `SymRackModule.zeroSection`, `SymRackModule.negHom`,
  `SymRackModule.addHom`, `SymRackModule.SemidirectProd.mapHom`, `toBeckObj`, `toBeckFunctor`.
* `beckMulHom`, `beckZeroHom`, `beckNegHom`, `BeckFiber`, `BeckFiber.instAddCommGroup`,
  `ofBeckObj`, `ofBeckFunctor`.

## Source correspondence
* `2024Jan25gencohomsymmetricracks.tex` (`arXiv:2401.14143v1`):
  Section 4, Propositions `\label{semi-direct product}` (`lines 345–384`),
  `\label{abelian-group-object}` (`lines 388–424`), and `\label{module}` (`lines 426–476`).

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2401_14143
open Quandle CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped Quandles Quandle.SymRackCat
universe u v

/-! ### Semidirect Product of a Symmetric Rack or Symmetric Quandle by a Module -/
namespace SymRackModule

/-- Semidirect product `M ⋊ X` of a symmetric rack `X` and `M : SymRackModule X`. -/
@[ext] structure SemidirectProd {X : Type u} [SymmetricRack X]
    (M : SymRackModule.{u, v} X) : Type (max u v) where
  /-- Underlying base point `x : X`. -/
  base : X
  /-- Fiber element `a : M.fiber base` over `base`. -/
  val : M.fiber base
namespace SemidirectProd
section RackStructure
variable {X : Type u} [SymmetricRack X] (M : SymRackModule.{u, v} X)
@[simp] theorem mk_eta (p : M.SemidirectProd) : (⟨p.base, p.val⟩ : M.SemidirectProd) = p := rfl
/-- Dependent extensionality for `M.SemidirectProd` via `M.transport`. -/
theorem ext_transport {M : SymRackModule.{u, v} X} {p q : M.SemidirectProd} (hb : p.base = q.base)
    (hv : M.transport hb p.val = q.val) : p = q := by
  rcases p with ⟨x₁, a₁⟩; rcases q with ⟨x₂, a₂⟩; dsimp only at hb hv; subst hb; simpa using hv
/-- Shelf structure on `M.SemidirectProd`: `⟨y, b⟩ ◃ ⟨x, a⟩ = ⟨y ◃ x, ϕ(a) + ψ(b)⟩`. -/
instance instShelf : Shelf M.SemidirectProd where
  act q p := ⟨q.base ◃ p.base, M.phi p.base q.base p.val + M.psi p.base q.base q.val⟩
  self_distrib {r q p} := by
    rcases p with ⟨x, a⟩; rcases q with ⟨y, b⟩; rcases r with ⟨z, c⟩
    refine ext_transport Shelf.self_distrib ?_
    let hsd : (z ◃ y) ◃ (z ◃ x) = z ◃ (y ◃ x) := Shelf.self_distrib.symm
    change M.transport Shelf.self_distrib (M.phi (y ◃ x) z (M.phi x y a + M.psi x y b) +
        M.psi (y ◃ x) z c) = M.phi (z ◃ x) (z ◃ y) (M.phi x z a + M.psi x z c) +
        M.psi (z ◃ x) (z ◃ y) (M.phi y z b + M.psi y z c)
    have h1 : M.phi (y ◃ x) z (M.phi x y a) =
        M.transport hsd (M.phi (z ◃ x) (z ◃ y) (M.phi x z a)) := by
      simpa [hsd] using M.map_phi_phi x y z a
    have h2 : M.phi (y ◃ x) z (M.psi x y b) =
        M.transport hsd (M.psi (z ◃ x) (z ◃ y) (M.phi y z b)) := by
      simpa [hsd] using M.map_phi_psi x y z b
    have h3 : M.psi (y ◃ x) z c = M.transport hsd
        (M.phi (z ◃ x) (z ◃ y) (M.psi x z c) + M.psi (z ◃ x) (z ◃ y) (M.psi y z c)) := by
      simpa [hsd] using M.map_psi_act x y z c
    rw [(M.phi (y ◃ x) z).map_add, h1, h2, h3, ← map_add, ← map_add,
      M.transport_apply_symm Shelf.self_distrib, (M.phi (z ◃ x) (z ◃ y)).map_add,
      (M.psi (z ◃ x) (z ◃ y)).map_add]; abel
private theorem act_injective {M : SymRackModule.{u, v} X} (q : M.SemidirectProd) :
    Function.Injective (q ◃ ·) := by
  rintro ⟨x₁, a₁⟩ ⟨x₂, a₂⟩ h
  have hb : x₁ = x₂ := (Rack.left_cancel q.base).mp (congrArg SemidirectProd.base h); subst hb
  have hv : M.phi x₁ q.base a₁ + M.psi x₁ q.base q.val =
      M.phi x₁ q.base a₂ + M.psi x₁ q.base q.val := by injection h
  exact congrArg (SemidirectProd.mk x₁)
    ((M.phi_bijective x₁ q.base).injective (add_right_cancel hv))
private theorem right_inv_mk {M : SymRackModule.{u, v} X} (y x : X) (b : M.fiber y)
    (a : M.fiber x) :
    (⟨y, b⟩ : M.SemidirectProd) ◃ ⟨y ◃⁻¹ x, M.transport (SymmetricRack.symm_act_eq_invAct x y)
      (M.phi x (SymmetricRack.symm y) a + M.psi x (SymmetricRack.symm y) (M.eta y b))⟩ =
      ⟨x, a⟩ := by
  refine ext_transport (Rack.right_inv y x) ?_; let hact := SymmetricRack.symm_act_eq_invAct x y
  change M.transport (Rack.right_inv y x) (M.phi (y ◃⁻¹ x) y (M.transport hact
      (M.phi x (SymmetricRack.symm y) a + M.psi x (SymmetricRack.symm y) (M.eta y b))) +
      M.psi (y ◃⁻¹ x) y b) = a
  have h2 : M.phi (y ◃⁻¹ x) y (M.transport hact (M.psi x (SymmetricRack.symm y) (M.eta y b))) =
      -M.psi (y ◃⁻¹ x) y b := by
    rw [M.phi_transport_left hact, M.map_phi_psi_eta, map_neg, ← M.psi_eq_transport_left hact b]
  rw [(M.transport hact).map_add, (M.phi (y ◃⁻¹ x) y).map_add, M.map_phi_invAct x y a, h2,
    add_assoc, neg_add_cancel, add_zero, M.transport_apply_symm (Rack.right_inv y x) a]
/-- Rack structure on `M.SemidirectProd`. -/
instance instRack : Rack M.SemidirectProd where
  toShelf := instShelf M
  invAct q p := ⟨q.base ◃⁻¹ p.base, M.transport (SymmetricRack.symm_act_eq_invAct p.base q.base)
    (M.phi p.base (SymmetricRack.symm q.base) p.val +
      M.psi p.base (SymmetricRack.symm q.base) (M.eta q.base q.val))⟩
  left_inv q p := by exact act_injective q (right_inv_mk q.base (q ◃ p).base q.val (q ◃ p).val)
  right_inv q p := by exact right_inv_mk q.base p.base q.val p.val
/-- Symmetric rack structure on `M.SemidirectProd` with `symm ⟨x, a⟩ = ⟨symm x, η_x(a)⟩`. -/
instance instSymmetricRack : SymmetricRack M.SemidirectProd where
  toRack := instRack M
  symm p := ⟨SymmetricRack.symm p.base, M.eta p.base p.val⟩
  symm_symm' p := ext_transport (SymmetricRack.symm_symm p.base) <| by
    change M.transport (SymmetricRack.symm_symm p.base)
      (M.eta (SymmetricRack.symm p.base) (M.eta p.base p.val)) = p.val
    rw [M.map_eta_eta, M.transport_eq_rec, M.transport_apply_symm]
  symm_act' p q := by
    rcases p with ⟨x, a⟩; rcases q with ⟨y, b⟩; refine ext_transport (SymmetricRack.symm_act x y) ?_
    change M.transport (SymmetricRack.symm_act x y) (M.eta (y ◃ x) (M.phi x y a + M.psi x y b)) =
      M.phi (SymmetricRack.symm x) y (M.eta x a) + M.psi (SymmetricRack.symm x) y b
    have h4 : M.eta (y ◃ x) (M.phi x y a) = M.transport (SymmetricRack.symm_act x y).symm
        (M.phi (SymmetricRack.symm x) y (M.eta x a)) := by simpa using M.map_eta_phi x y a
    have h5 : M.eta (y ◃ x) (M.psi x y b) =
        M.transport (SymmetricRack.symm_act x y).symm (M.psi (SymmetricRack.symm x) y b) := by
      rw [M.map_psi_symm, M.transport_eq_rec, M.transport_symm_apply]
    rw [(M.eta (y ◃ x)).map_add, h4, h5, ← map_add, M.transport_apply_symm]
  symm_act_eq_invAct' p q := ext_transport (SymmetricRack.symm_act_eq_invAct p.base q.base) rfl
end RackStructure
section RackAPI
variable {X : Type u} [SymmetricRack X] {M : SymRackModule.{u, v} X}
theorem act_def (q p : M.SemidirectProd) :
    q ◃ p = ⟨q.base ◃ p.base, M.phi p.base q.base p.val + M.psi p.base q.base q.val⟩ := rfl
theorem invAct_def (q p : M.SemidirectProd) :
    q ◃⁻¹ p = ⟨q.base ◃⁻¹ p.base, M.transport (SymmetricRack.symm_act_eq_invAct p.base q.base)
      (M.phi p.base (SymmetricRack.symm q.base) p.val +
        M.psi p.base (SymmetricRack.symm q.base) (M.eta q.base q.val))⟩ := rfl
theorem symm_def (p : M.SemidirectProd) :
    SymmetricRack.symm p = ⟨SymmetricRack.symm p.base, M.eta p.base p.val⟩ := rfl
@[simp, grind =] theorem mk_act (y x : X) (b : M.fiber y) (a : M.fiber x) :
    (⟨y, b⟩ : M.SemidirectProd) ◃ ⟨x, a⟩ = ⟨y ◃ x, M.phi x y a + M.psi x y b⟩ := rfl
@[simp, grind =] theorem mk_invAct (y x : X) (b : M.fiber y) (a : M.fiber x) :
    (⟨y, b⟩ : M.SemidirectProd) ◃⁻¹ ⟨x, a⟩ = ⟨y ◃⁻¹ x, M.transport
      (SymmetricRack.symm_act_eq_invAct x y)
      (M.phi x (SymmetricRack.symm y) a + M.psi x (SymmetricRack.symm y) (M.eta y b))⟩ := rfl
@[simp, grind =] theorem mk_symm (x : X) (a : M.fiber x) :
    SymmetricRack.symm (⟨x, a⟩ : M.SemidirectProd) = ⟨SymmetricRack.symm x, M.eta x a⟩ := rfl
@[simp, grind =] theorem act_base (q p : M.SemidirectProd) : (q ◃ p).base = q.base ◃ p.base := rfl
@[simp, grind =] theorem invAct_base (q p : M.SemidirectProd) :
    (q ◃⁻¹ p).base = q.base ◃⁻¹ p.base := rfl
@[simp, grind =] theorem symm_base (p : M.SemidirectProd) :
    (SymmetricRack.symm p).base = SymmetricRack.symm p.base := rfl
end RackAPI
/-- Symmetric quandle structure on `M.SemidirectProd` when `M.IsQuandleModule` holds. -/
@[expose, instance_reducible]
def symmetricQuandleOfIsQuandleModule {X : Type u} [SymmetricQuandle X]
    (M : SymRackModule.{u, v} X) (hM : M.IsQuandleModule) : SymmetricQuandle M.SemidirectProd where
  toSymmetricRack := instSymmetricRack M
  fix {p} := by
    rcases p with ⟨x, a⟩; refine ext_transport Quandle.fix ?_
    change M.transport Quandle.fix (M.phi x x a + M.psi x x a) = a
    rw [hM x a, M.transport_apply_symm Quandle.fix a]
/-- Induced symmetric rack homomorphism `M.SemidirectProd → N.SemidirectProd` of a module map. -/
def mapHom {X : Type u} [SymmetricRack X] {M N : SymRackModule.{u, v} X}
    (f : SymRackModuleHom M N) : SymRackHom M.SemidirectProd N.SemidirectProd where
  toFun p := ⟨p.base, f.app p.base p.val⟩
  map_act' {q p} := by
    rcases q with ⟨y, b⟩; rcases p with ⟨x, a⟩; simp only [mk_act, map_add, f.map_phi, f.map_psi]
  map_symm' p := by rcases p with ⟨x, a⟩; simp only [mk_symm, f.map_eta]
theorem mapHom_def {X : Type u} [SymmetricRack X] {M N : SymRackModule.{u, v} X}
    (f : SymRackModuleHom M N) (p : M.SemidirectProd) :
    mapHom f p = ⟨p.base, f.app p.base p.val⟩ := by rfl
@[simp, grind =] theorem mapHom_apply {X : Type u} [SymmetricRack X]
    {M N : SymRackModule.{u, v} X} (f : SymRackModuleHom M N) (p : M.SemidirectProd) :
    mapHom f p = ⟨p.base, f.app p.base p.val⟩ := by rfl
end SemidirectProd
section SliceMorphisms
variable {X : Type u} [SymmetricRack X] (M : SymRackModule.{u, v} X)
/-- Natural base projection `p : M.SemidirectProd → X` sending `⟨x, a⟩ ↦ x`. -/
@[expose] def proj : SymRackHom M.SemidirectProd X where
  toFun := SemidirectProd.base
  map_act' {q p} := SemidirectProd.act_base q p
  map_symm' p := SemidirectProd.symm_base p
theorem proj_def (p : M.SemidirectProd) : M.proj p = p.base := rfl
@[simp, grind =] theorem proj_apply (p : M.SemidirectProd) : M.proj p = p.base := rfl
/-- Zero section `σ : X → M.SemidirectProd` sending `x ↦ ⟨x, 0⟩`. -/
def zeroSection : SymRackHom X M.SemidirectProd where
  toFun x := ⟨x, 0⟩
  map_act' := by simp
  map_symm' _ := by simp
theorem zeroSection_def (x : X) : M.zeroSection x = ⟨x, 0⟩ := by rfl
@[simp, grind =] theorem zeroSection_apply (x : X) : M.zeroSection x = ⟨x, 0⟩ := by rfl
@[simp] theorem proj_comp_zeroSection : M.proj.comp M.zeroSection = SymRackHom.id X :=
  SymRackHom.ext fun _ ↦ by simp
/-- Fiberwise negation `ν : M.SemidirectProd → M.SemidirectProd` sending `⟨x, a⟩ ↦ ⟨x, -a⟩`. -/
def negHom : SymRackHom M.SemidirectProd M.SemidirectProd where
  toFun p := ⟨p.base, -p.val⟩
  map_act' {q p} := by
    rcases q with ⟨y, b⟩; rcases p with ⟨x, a⟩
    simp only [SemidirectProd.mk_act, map_neg, neg_add_rev, add_comm]
  map_symm' p := by rcases p with ⟨x, a⟩; simp only [SemidirectProd.mk_symm, map_neg]
theorem negHom_def (p : M.SemidirectProd) : M.negHom p = ⟨p.base, -p.val⟩ := by rfl
@[simp, grind =] theorem negHom_apply (p : M.SemidirectProd) : M.negHom p = ⟨p.base, -p.val⟩ := by
  rfl
@[simp] theorem proj_comp_negHom : M.proj.comp M.negHom = M.proj := SymRackHom.ext fun _ ↦ by simp
/-- Fiberwise addition `μ : FiberProd M.proj M.proj → M.SemidirectProd`. -/
def addHom : SymRackHom (SymRack.FiberProd M.proj M.proj) M.SemidirectProd where
  toFun w := ⟨w.val.1.base,
    w.val.1.val + M.transport (x := w.val.2.base) (y := w.val.1.base) w.prop.symm w.val.2.val⟩
  map_act' {w₁ w₂} := by
    rcases w₁ with ⟨⟨⟨y₁, b₁⟩, ⟨y₂, b₂⟩⟩, hy⟩; rcases w₂ with ⟨⟨⟨x₁, a₁⟩, ⟨x₂, a₂⟩⟩, hx⟩
    change y₁ = y₂ at hy; change x₁ = x₂ at hx; subst hy; subst hx
    simp only [SymRack.FiberProd.val_act, Shelf.fst_act, Shelf.snd_act, SemidirectProd.mk_act,
      transport_apply_rfl, map_add]; congr 1; abel
  map_symm' w := by
    rcases w with ⟨⟨⟨x₁, a₁⟩, ⟨x₂, a₂⟩⟩, hx⟩; change x₁ = x₂ at hx; subst hx
    simp only [SymRack.FiberProd.val_symm, SymmetricRack.fst_symm, SymmetricRack.snd_symm,
      SemidirectProd.mk_symm, transport_apply_rfl, map_add]
theorem addHom_def (w : SymRack.FiberProd M.proj M.proj) : M.addHom w = ⟨w.val.1.base,
    w.val.1.val + M.transport (x := w.val.2.base) (y := w.val.1.base) w.prop.symm w.val.2.val⟩ := by
  rfl
@[simp, grind =] theorem addHom_apply (w : SymRack.FiberProd M.proj M.proj) : M.addHom w =
    ⟨w.val.1.base,
      w.val.1.val + M.transport (x := w.val.2.base) (y := w.val.1.base) w.prop.symm w.val.2.val⟩ :=
  by rfl
@[simp] theorem proj_comp_addHom :
    M.proj.comp M.addHom = SymRack.FiberProd.hom M.proj M.proj := SymRackHom.ext fun _ ↦ by simp
end SliceMorphisms
end SymRackModule
namespace SymQuandleModule
variable {X : Type u} [SymmetricQuandle X]
/-- Semidirect product `M ⋊ X` of a symmetric quandle `X` and `M : SymQuandleModule X`. -/
abbrev SemidirectProd (M : SymQuandleModule.{u, v} X) : Type (max u v) :=
  M.toSymRackModule.SemidirectProd
/-- `M.SemidirectProd` is a symmetric quandle for every `M : SymQuandleModule X`. -/
instance instSymmetricQuandleSemidirectProd (M : SymQuandleModule.{u, v} X) :
    SymmetricQuandle M.toSymRackModule.SemidirectProd :=
  SymRackModule.SemidirectProd.symmetricQuandleOfIsQuandleModule
    M.toSymRackModule M.isQuandleModule
end SymQuandleModule
/-! ### Functor `T : SymRackModuleCat X ⥤ CommGrp (Over (SymRackCat.of X))` -/
section ToBeck
variable {X : Type u} [SymmetricRack X]
/-- Slice object `M.SemidirectProd ⟶ X` in `Over (SymRackCat.of X)` associated to `M`. -/
abbrev SymRackModule.overObj (M : SymRackModule.{u, u} X) : Over (SymRackCat.of X) :=
  Over.mk (SymRackCat.ofHom M.proj)
private noncomputable def toBeckOne (M : SymRackModule.{u, u} X) :
    𝟙_ (Over (SymRackCat.of X)) ⟶ M.overObj :=
  Over.homMk (SymRackCat.ofHom M.zeroSection) (SymRackCat.hom_ext M.proj_comp_zeroSection)
private noncomputable def toBeckInv (M : SymRackModule.{u, u} X) : M.overObj ⟶ M.overObj :=
  Over.homMk (SymRackCat.ofHom M.negHom) (SymRackCat.hom_ext M.proj_comp_negHom)
private noncomputable def toBeckMul (M : SymRackModule.{u, u} X) :
    M.overObj ⊗ M.overObj ⟶ M.overObj :=
  (SymRackCat.overTensorIsoFiberProd M.proj M.proj).hom ≫
    Over.homMk (SymRackCat.ofHom M.addHom) (SymRackCat.hom_ext M.proj_comp_addHom)
private theorem overObj_base_eq {M : SymRackModule.{u, u} X} {Q : Over (SymRackCat.of X)}
    (F₁ F₂ : Q ⟶ M.overObj) (q : Q.left) : (F₁.left q).base = (F₂.left q).base :=
  ConcreteCategory.congr_hom (F₁.w.trans F₂.w.symm) q
private theorem toBeckMul_lift_apply (M : SymRackModule.{u, u} X) {Q : Over (SymRackCat.of X)}
    (F₁ F₂ : Q ⟶ M.overObj) (q : Q.left) (hbase : (F₁.left q).base = (F₂.left q).base) :
    ((lift F₁ F₂ ≫ toBeckMul M).left) q = ⟨(F₁.left q).base,
      (F₁.left q).val + M.transport hbase.symm (F₂.left q).val⟩ := by
  have hcomp : (lift F₁ F₂).left ≫ (toBeckMul M).left =
      SymRackCat.ofHom (SymRack.FiberProd.lift F₁.left.hom F₂.left.hom
        (congrArg SymRackCat.Hom.hom (F₁.w.trans F₂.w.symm))) ≫ SymRackCat.ofHom M.addHom := by
    change (lift F₁ F₂).left ≫
      ((SymRackCat.pullbackIsoFiberProd M.overObj.hom M.overObj.hom).hom ≫
        SymRackCat.ofHom M.addHom) = _
    rw [Over.lift_left, ← Category.assoc, SymRackCat.lift_comp_pullbackIsoFiberProd_hom]
  exact (ConcreteCategory.congr_hom hcomp q).trans rfl
@[instance_reducible]
private noncomputable def toBeckMonObj (M : SymRackModule.{u, u} X) : MonObj M.overObj where
  one := toBeckOne M
  mul := toBeckMul M
  one_mul := by
    let π₁ := fst (𝟙_ (Over (SymRackCat.of X))) M.overObj
    let π₂ := snd (𝟙_ (Over (SymRackCat.of X))) M.overObj
    rw [← Category.id_comp (toBeckOne M ▷ M.overObj ≫ toBeckMul M),
      ← Category.id_comp (λ_ M.overObj).hom, ← lift_fst_snd, lift_whiskerRight_assoc,
      lift_leftUnitor_hom]; ext t
    have hx := overObj_base_eq (π₁ ≫ toBeckOne M) π₂ t
    refine (toBeckMul_lift_apply M (π₁ ≫ toBeckOne M) π₂ t hx).trans ?_
    suffices ∀ (x₀ : X) (p : M.SemidirectProd) (h : x₀ = p.base),
        (⟨x₀, 0 + M.transport h.symm p.val⟩ : M.SemidirectProd) = p from
      this (π₁.left t) (π₂.left t) hx
    rintro x₀ ⟨y, a⟩ h; dsimp only at h; subst h; simp
  mul_one := by
    let π₁ := fst M.overObj (𝟙_ (Over (SymRackCat.of X)))
    let π₂ := snd M.overObj (𝟙_ (Over (SymRackCat.of X)))
    rw [← Category.id_comp (M.overObj ◁ toBeckOne M ≫ toBeckMul M),
      ← Category.id_comp (ρ_ M.overObj).hom, ← lift_fst_snd, lift_whiskerLeft_assoc,
      lift_rightUnitor_hom]; ext t
    have hx := overObj_base_eq π₁ (π₂ ≫ toBeckOne M) t
    refine (toBeckMul_lift_apply M π₁ (π₂ ≫ toBeckOne M) t hx).trans ?_
    suffices ∀ (p : M.SemidirectProd) (x₀ : X) (h : p.base = x₀),
        (⟨p.base, p.val + M.transport h.symm (0 : M.fiber x₀)⟩ : M.SemidirectProd) = p from
      this (π₁.left t) (π₂.left t) hx
    rintro ⟨y, a⟩ x₀ h; dsimp only at h; subst h; simp
  mul_assoc := by
    let π₁ : (M.overObj ⊗ M.overObj) ⊗ M.overObj ⟶ M.overObj := fst _ _ ≫ fst _ _
    let π₂ : (M.overObj ⊗ M.overObj) ⊗ M.overObj ⟶ M.overObj := fst _ _ ≫ snd _ _
    let π₃ : (M.overObj ⊗ M.overObj) ⊗ M.overObj ⟶ M.overObj := snd _ _
    have hid : lift (lift π₁ π₂) π₃ = 𝟙 ((M.overObj ⊗ M.overObj) ⊗ M.overObj) := by
      simp [π₁, π₂, π₃]
    rw [← Category.id_comp (toBeckMul M ▷ M.overObj ≫ toBeckMul M),
      ← Category.id_comp ((α_ M.overObj M.overObj M.overObj).hom ≫ _), ← hid,
      lift_whiskerRight_assoc, lift_lift_associator_hom_assoc, lift_whiskerLeft_assoc]; ext t
    have h12 := overObj_base_eq π₁ π₂ t; have h23 := overObj_base_eq π₂ π₃ t
    have hL0 := overObj_base_eq (lift π₁ π₂ ≫ toBeckMul M) π₃ t
    have hR0 := overObj_base_eq π₁ (lift π₂ π₃ ≫ toBeckMul M) t
    suffices ∀ (p₁ p₂ p₃ u₁₂ u₂₃ : M.SemidirectProd) (e₁₂ : p₁.base = p₂.base)
        (e₂₃ : p₂.base = p₃.base) (eL : u₁₂.base = p₃.base) (eR : p₁.base = u₂₃.base),
        u₁₂ = ⟨p₁.base, p₁.val + M.transport e₁₂.symm p₂.val⟩ →
        u₂₃ = ⟨p₂.base, p₂.val + M.transport e₂₃.symm p₃.val⟩ →
        (⟨u₁₂.base, u₁₂.val + M.transport eL.symm p₃.val⟩ : M.SemidirectProd) =
          ⟨p₁.base, p₁.val + M.transport eR.symm u₂₃.val⟩ from
      (toBeckMul_lift_apply M _ _ t hL0).trans <|
        (this _ _ _ _ _ h12 h23 hL0 hR0 (toBeckMul_lift_apply M π₁ π₂ t h12)
          (toBeckMul_lift_apply M π₂ π₃ t h23)).trans (toBeckMul_lift_apply M _ _ t hR0).symm
    rintro ⟨x₁, a₁⟩ ⟨x₂, a₂⟩ ⟨x₃, a₃⟩ ⟨x₁₂, a₁₂⟩ ⟨x₂₃, a₂₃⟩ e₁₂ e₂₃ eL eR hL hR
    dsimp only at e₁₂ e₂₃ eL eR; subst e₁₂; subst e₂₃; subst eL; subst eR
    cases hL; cases hR; simp [add_assoc]
/-- Group object structure on `M.overObj` in `Over (SymRackCat.of X)`. -/
@[instance_reducible]
noncomputable def toBeckGrpObj (M : SymRackModule.{u, u} X) : GrpObj M.overObj where
  toMonObj := toBeckMonObj M
  inv := toBeckInv M
  left_inv := by
    ext ⟨x, a⟩; refine (toBeckMul_lift_apply M (toBeckInv M) (𝟙 M.overObj) ⟨x, a⟩ rfl).trans ?_
    exact SymRackModule.SemidirectProd.ext_transport rfl
      (by change (-a) + M.transport rfl a = 0; simp)
  right_inv := by
    ext ⟨x, a⟩; refine (toBeckMul_lift_apply M (𝟙 M.overObj) (toBeckInv M) ⟨x, a⟩ rfl).trans ?_
    exact SymRackModule.SemidirectProd.ext_transport rfl
      (by change a + M.transport rfl (-a) = 0; simp)
/-- Commutative monoid object witness on `M.overObj` in `Over (SymRackCat.of X)`. -/
theorem toBeckIsCommMonObj (M : SymRackModule.{u, u} X) :
    @IsCommMonObj (Over (SymRackCat.of X)) _ _ _ M.overObj (toBeckGrpObj M).toMonObj :=
  let _ : MonObj M.overObj := (toBeckGrpObj M).toMonObj
  { mul_comm := by
      let π₁ := fst M.overObj M.overObj; let π₂ := snd M.overObj M.overObj
      have hL : (β_ M.overObj M.overObj).hom ≫ toBeckMul M = lift π₂ π₁ ≫ toBeckMul M := by
        rw [← lift_braiding_hom_assoc]; simp [π₁, π₂]
      have hR : toBeckMul M = lift π₁ π₂ ≫ toBeckMul M := by simp [π₁, π₂]
      refine hL.trans (Eq.trans ?_ hR.symm); ext t
      have hp := overObj_base_eq π₁ π₂ t
      suffices ∀ (p₁ p₂ : M.SemidirectProd) (h : p₁.base = p₂.base),
          (⟨p₂.base, p₂.val + M.transport h.symm.symm p₁.val⟩ : M.SemidirectProd) =
            ⟨p₁.base, p₁.val + M.transport h.symm p₂.val⟩ from
        (toBeckMul_lift_apply M π₂ π₁ t hp.symm).trans <|
          (this (π₁.left t) (π₂.left t) hp).trans (toBeckMul_lift_apply M π₁ π₂ t hp).symm
      rintro ⟨x₁, a₁⟩ ⟨x₂, a₂⟩ h; dsimp only at h; subst h; simp [add_comm] }
/-- Internal commutative group object `M.SemidirectProd ⟶ X` in `Over (SymRackCat.of X)`. -/
@[expose] noncomputable def toBeckObj (M : SymRackModule.{u, u} X) :
    CommGrp (Over (SymRackCat.of X)) where
  X := M.overObj
  grp := toBeckGrpObj M
  comm := toBeckIsCommMonObj M
theorem toBeckObj_X (M : SymRackModule.{u, u} X) : (toBeckObj M).X = M.overObj := rfl
@[simp] theorem toBeckObj_one_left (M : SymRackModule.{u, u} X) :
    η[(toBeckObj M).X].left = SymRackCat.ofHom M.zeroSection := by rfl
@[simp] theorem toBeckObj_inv_left (M : SymRackModule.{u, u} X) :
    ι[(toBeckObj M).X].left = SymRackCat.ofHom M.negHom := by rfl
theorem toBeckObj_mul_left (M : SymRackModule.{u, u} X) :
    μ[(toBeckObj M).X].left =
      (SymRackCat.pullbackIsoFiberProd M.overObj.hom M.overObj.hom).hom ≫
        SymRackCat.ofHom M.addHom := by rfl
/-- Induced morphism `toBeckObj M ⟶ toBeckObj N` in `CommGrp (Over (SymRackCat.of X))`. -/
noncomputable def toBeckMap {M N : SymRackModule.{u, u} X} (f : SymRackModuleHom M N) :
    toBeckObj M ⟶ toBeckObj N :=
  let φ : M.overObj ⟶ N.overObj :=
    Over.homMk (SymRackCat.ofHom (SymRackModule.SemidirectProd.mapHom f)) rfl
  InducedCategory.homMk <| Grp.homMk'' (A := (toBeckObj M).toGrp) (B := (toBeckObj N).toGrp) φ
    (Over.OverMorphism.ext <| SymRackCat.hom_ext <| SymRackHom.ext fun x ↦ by
      change SymRackModule.SemidirectProd.mapHom f (M.zeroSection x) = N.zeroSection x; simp)
    (by
      let π₁ := fst M.overObj M.overObj; let π₂ := snd M.overObj M.overObj
      have hL : toBeckMul M ≫ φ = lift π₁ π₂ ≫ toBeckMul M ≫ φ := by simp [π₁, π₂]
      have hR : (φ ⊗ₘ φ) ≫ toBeckMul N = lift (π₁ ≫ φ) (π₂ ≫ φ) ≫ toBeckMul N := by
        rw [← lift_map_assoc]; simp [π₁, π₂]
      refine hL.trans (Eq.trans ?_ hR.symm); ext t
      have hp := overObj_base_eq π₁ π₂ t
      suffices ∀ (p₁ p₂ : M.SemidirectProd) (h : p₁.base = p₂.base),
          SymRackModule.SemidirectProd.mapHom f ⟨p₁.base, p₁.val + M.transport h.symm p₂.val⟩ =
            ⟨p₁.base, f.app p₁.base p₁.val + N.transport h.symm (f.app p₂.base p₂.val)⟩ from
        (congrArg (SymRackModule.SemidirectProd.mapHom f) (toBeckMul_lift_apply M π₁ π₂ t hp)).trans
          ((this (π₁.left t) (π₂.left t) hp).trans
            (toBeckMul_lift_apply N (π₁ ≫ φ) (π₂ ≫ φ) t hp).symm)
      rintro ⟨x₁, a₁⟩ ⟨x₂, a₂⟩ h; dsimp only at h; subst h; simp [map_add])
theorem toBeckMap_hom_left {M N : SymRackModule.{u, u} X} (f : SymRackModuleHom M N) :
    (toBeckMap f).hom.hom.hom.left =
      SymRackCat.ofHom (SymRackModule.SemidirectProd.mapHom f) := by rfl
@[simp] theorem toBeckMap_hom_left_apply {M N : SymRackModule.{u, u} X} (f : SymRackModuleHom M N)
    (p : M.SemidirectProd) :
    (toBeckMap f).hom.hom.hom.left p = SymRackModule.SemidirectProd.mapHom f p := by rfl
variable (X) in
/-- Functor `T : SymRackModuleCat X ⥤ CommGrp (Over (SymRackCat.of X))`. -/
@[expose] noncomputable def toBeckFunctor :
    SymRackModuleCat.{u, u} X ⥤ CommGrp (Over (SymRackCat.of X)) where
  obj M := toBeckObj M.obj
  map f := toBeckMap f
  map_id _ := by
    apply CommGrp.hom_ext; apply Over.OverMorphism.ext; apply SymRackCat.hom_ext
    refine SymRackHom.ext fun ⟨x, a⟩ ↦ ?_
    change SymRackModule.SemidirectProd.mapHom _ ⟨x, a⟩ = ⟨x, a⟩; simp
  map_comp f g := by
    apply CommGrp.hom_ext; apply Over.OverMorphism.ext; apply SymRackCat.hom_ext
    refine SymRackHom.ext fun ⟨x, a⟩ ↦ ?_
    change SymRackModule.SemidirectProd.mapHom (f ≫ g) ⟨x, a⟩ =
      SymRackModule.SemidirectProd.mapHom g (SymRackModule.SemidirectProd.mapHom f ⟨x, a⟩); simp
@[simp] theorem toBeckFunctor_obj (M : SymRackModuleCat.{u, u} X) :
    (toBeckFunctor X).obj M = toBeckObj M.obj := rfl
@[simp] theorem toBeckFunctor_map {M N : SymRackModuleCat.{u, u} X} (f : M ⟶ N) :
    (toBeckFunctor X).map f = toBeckMap f := rfl
end ToBeck
/-! ### Functor `S : CommGrp (Over (SymRackCat.of X)) ⥤ SymRackModuleCat X` -/
section OfBeck
variable {X : Type u} [SymmetricRack X]
/-- Multiplication of `G : CommGrp (Over (SymRackCat.of X))` on the algebraic fiber product. -/
noncomputable def beckMulHom (G : CommGrp (Over (SymRackCat.of X))) :
    SymRackHom (SymRack.FiberProd G.X.hom.hom G.X.hom.hom) G.X.left :=
  ((SymRackCat.pullbackIsoFiberProd G.X.hom G.X.hom).inv ≫ μ[G.X].left).hom
/-- Zero section `X → G.X.left` of `G : CommGrp (Over (SymRackCat.of X))`. -/
noncomputable def beckZeroHom (G : CommGrp (Over (SymRackCat.of X))) : SymRackHom X G.X.left :=
  η[G.X].left.hom
/-- Fiberwise inversion `G.X.left → G.X.left` of `G : CommGrp (Over (SymRackCat.of X))`. -/
noncomputable def beckNegHom (G : CommGrp (Over (SymRackCat.of X))) :
    SymRackHom G.X.left G.X.left := ι[G.X].left.hom
theorem beckZeroHom_def (G : CommGrp (Over (SymRackCat.of X))) :
    beckZeroHom G = η[G.X].left.hom := by rfl
theorem beckNegHom_def (G : CommGrp (Over (SymRackCat.of X))) :
    beckNegHom G = ι[G.X].left.hom := by rfl
theorem beckZeroHom_apply (G : CommGrp (Over (SymRackCat.of X))) (x : X) :
    beckZeroHom G x = η[G.X].left x := by rfl
theorem beckNegHom_apply (G : CommGrp (Over (SymRackCat.of X))) (y : G.X.left) :
    beckNegHom G y = ι[G.X].left y := by rfl
@[simp] theorem proj_beckZeroHom (G : CommGrp (Over (SymRackCat.of X))) (x : X) :
    G.X.hom.hom (beckZeroHom G x) = x := ConcreteCategory.congr_hom η[G.X].w x
@[simp] theorem proj_beckNegHom (G : CommGrp (Over (SymRackCat.of X))) (y : G.X.left) :
    G.X.hom.hom (beckNegHom G y) = G.X.hom.hom y := ConcreteCategory.congr_hom ι[G.X].w y
@[simp] theorem proj_beckMulHom (G : CommGrp (Over (SymRackCat.of X)))
    (w : SymRack.FiberProd G.X.hom.hom G.X.hom.hom) :
    G.X.hom.hom (beckMulHom G w) = G.X.hom.hom w.val.1 := by
  have hw : ((SymRackCat.pullbackIsoFiberProd G.X.hom G.X.hom).inv ≫ μ[G.X].left) ≫ G.X.hom =
      SymRackCat.ofHom (SymRack.FiberProd.fst G.X.hom.hom G.X.hom.hom) ≫ G.X.hom := by
    rw [Category.assoc, μ[G.X].w, Over.tensorObj_hom,
      SymRackCat.pullbackIsoFiberProd_inv_fst_assoc]
  exact ConcreteCategory.congr_hom hw w
@[simp] theorem beckZeroHom_toBeckObj (M : SymRackModule.{u, u} X) :
    beckZeroHom (toBeckObj M) = M.zeroSection := by rfl
@[simp] theorem beckNegHom_toBeckObj (M : SymRackModule.{u, u} X) :
    beckNegHom (toBeckObj M) = M.negHom := by rfl
@[simp] theorem beckMulHom_toBeckObj (M : SymRackModule.{u, u} X) :
    beckMulHom (toBeckObj M) = M.addHom := by
  change ((SymRackCat.pullbackIsoFiberProd M.overObj.hom M.overObj.hom).inv ≫
    ((SymRackCat.pullbackIsoFiberProd M.overObj.hom M.overObj.hom).hom ≫
      SymRackCat.ofHom M.addHom)).hom = M.addHom; rw [Iso.inv_hom_id_assoc]; rfl
theorem beckMul_lift_apply (G : CommGrp (Over (SymRackCat.of X)))
    {Q : Over (SymRackCat.of X)} (F₁ F₂ : Q ⟶ G.X) (q : Q.left) :
    ((lift F₁ F₂ ≫ μ[G.X]).left) q = beckMulHom G ⟨(F₁.left q, F₂.left q),
      ConcreteCategory.congr_hom (F₁.w.trans F₂.w.symm) q⟩ := by
  have hμ : μ[G.X].left =
      (SymRackCat.pullbackIsoFiberProd G.X.hom G.X.hom).hom ≫ SymRackCat.ofHom (beckMulHom G) := by
    unfold beckMulHom; rw [SymRackCat.ofHom_hom, Iso.hom_inv_id_assoc]
  have hcomp : (lift F₁ F₂).left ≫ μ[G.X].left =
      SymRackCat.ofHom (SymRack.FiberProd.lift F₁.left.hom F₂.left.hom
        (congrArg SymRackCat.Hom.hom (F₁.w.trans F₂.w.symm))) ≫
        SymRackCat.ofHom (beckMulHom G) := by
    rw [hμ, Over.lift_left, ← Category.assoc, SymRackCat.lift_comp_pullbackIsoFiberProd_hom]
  exact ConcreteCategory.congr_hom hcomp q
private noncomputable def beckPairFst (G : CommGrp (Over (SymRackCat.of X))) :
    Over.mk (SymRackCat.ofHom (SymRack.FiberProd.hom G.X.hom.hom G.X.hom.hom)) ⟶ G.X :=
  Over.homMk (SymRackCat.ofHom (SymRack.FiberProd.fst _ _)) rfl
private noncomputable def beckPairSnd (G : CommGrp (Over (SymRackCat.of X))) :
    Over.mk (SymRackCat.ofHom (SymRack.FiberProd.hom G.X.hom.hom G.X.hom.hom)) ⟶ G.X :=
  Over.homMk (SymRackCat.ofHom (SymRack.FiberProd.snd _ _)) <|
    SymRackCat.hom_ext (SymRack.FiberProd.condition _ _).symm
/-- Fiber `p⁻¹(x)` of `G : CommGrp (Over (SymRackCat.of X))` over `x : X`. -/
@[ext] structure BeckFiber (G : CommGrp (Over (SymRackCat.of X))) (x : X) : Type u where
  /-- Underlying element of `G.X.left`. -/
  val : G.X.left
  /-- Fiber membership equation `G.X.hom.hom val = x`. -/
  prop : G.X.hom.hom val = x
namespace BeckFiber
variable {G : CommGrp (Over (SymRackCat.of X))} {x : X}
@[simp] theorem val_mk (y : G.X.left) (hy : G.X.hom.hom y = x) :
    (⟨y, hy⟩ : BeckFiber G x).val = y := rfl
theorem mulHom_congr {a₁ a₂ b₁ b₂ : G.X.left}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (h₁ : G.X.hom.hom a₁ = G.X.hom.hom b₁)
    (h₂ : G.X.hom.hom a₂ = G.X.hom.hom b₂) :
    beckMulHom G ⟨(a₁, b₁), h₁⟩ = beckMulHom G ⟨(a₂, b₂), h₂⟩ := by subst ha; subst hb; rfl
/-- Zero element `⟨s(x), ...⟩` in `BeckFiber G x`. -/
noncomputable instance instZero : Zero (BeckFiber G x) :=
  ⟨⟨beckZeroHom G x, proj_beckZeroHom G x⟩⟩
/-- Negation `-u = ⟨i(u), ...⟩` in `BeckFiber G x`. -/
noncomputable instance instNeg : Neg (BeckFiber G x) :=
  ⟨fun u ↦ ⟨beckNegHom G u.val, (proj_beckNegHom G u.val).trans u.prop⟩⟩
/-- Fiberwise addition `u + v = ⟨m(u, v), ...⟩` in `BeckFiber G x`. -/
noncomputable instance instAdd : Add (BeckFiber G x) :=
  ⟨fun u v ↦ ⟨beckMulHom G ⟨(u.val, v.val), u.prop.trans v.prop.symm⟩,
    (proj_beckMulHom G _).trans u.prop⟩⟩
@[simp, grind =] theorem val_zero : (0 : BeckFiber G x).val = beckZeroHom G x := by rfl
@[simp, grind =] theorem val_neg (u : BeckFiber G x) : (-u).val = beckNegHom G u.val := by rfl
@[simp, grind =] theorem val_add (u v : BeckFiber G x) :
    (u + v).val = beckMulHom G ⟨(u.val, v.val), u.prop.trans v.prop.symm⟩ := by rfl

/-- Induced abelian group structure on `BeckFiber G x`. -/
noncomputable instance instAddCommGroup : AddCommGroup (BeckFiber G x) where
  add_assoc u v w := by
    apply BeckFiber.ext
    let p := G.X.hom.hom; let P₃ := SymRack.FiberProd (SymRack.FiberProd.hom p p) p
    let f₃ : SymRackCat.of P₃ ⟶ G.X.left := SymRackCat.ofHom (SymRack.FiberProd.snd _ _)
    let Q : Over (SymRackCat.of X) := Over.mk (f₃ ≫ G.X.hom)
    let F₁ : Q ⟶ G.X := Over.homMk
      (SymRackCat.ofHom ((SymRack.FiberProd.fst p p).comp (SymRack.FiberProd.fst _ _)))
      (SymRackCat.hom_ext <| SymRackHom.ext fun t ↦ t.prop)
    let F₂ : Q ⟶ G.X := Over.homMk
      (SymRackCat.ofHom ((SymRack.FiberProd.snd p p).comp (SymRack.FiberProd.fst _ _)))
      (SymRackCat.hom_ext <| SymRackHom.ext fun t ↦ t.val.1.prop.symm.trans t.prop)
    let F₃ : Q ⟶ G.X := Over.homMk f₃ rfl
    let q₀ : Q.left := ⟨(⟨(u.val, v.val), u.prop.trans v.prop.symm⟩, w.val),
      u.prop.trans w.prop.symm⟩
    have hassoc := ConcreteCategory.congr_hom
      (congrArg Over.Hom.left (MonObj.lift_lift_assoc F₁ F₂ F₃)) q₀
    have hL : (lift F₁ F₂ ≫ μ[G.X]).left q₀ = (u + v).val :=
      (beckMul_lift_apply G F₁ F₂ q₀).trans (mulHom_congr rfl rfl _ _)
    have hR : (lift F₂ F₃ ≫ μ[G.X]).left q₀ = (v + w).val :=
      (beckMul_lift_apply G F₂ F₃ q₀).trans (mulHom_congr rfl rfl _ _)
    exact (mulHom_congr hL.symm rfl _ _).trans <|
      (beckMul_lift_apply G (lift F₁ F₂ ≫ μ[G.X]) F₃ q₀).symm.trans <|
        hassoc.trans <| (beckMul_lift_apply G F₁ (lift F₂ F₃ ≫ μ[G.X]) q₀).trans <|
          mulHom_congr rfl hR _ _
  zero_add u := by
    apply BeckFiber.ext
    have h := ConcreteCategory.congr_hom
      (congrArg Over.Hom.left (MonObj.lift_comp_one_left (toUnit G.X) (𝟙 G.X))) u.val
    exact (mulHom_congr (congrArg (beckZeroHom G) u.prop.symm) rfl _ _).trans
      ((beckMul_lift_apply G (toUnit G.X ≫ η[G.X]) (𝟙 G.X) u.val).symm.trans h)
  add_zero u := by
    apply BeckFiber.ext
    have h := ConcreteCategory.congr_hom
      (congrArg Over.Hom.left (MonObj.lift_comp_one_right (𝟙 G.X) (toUnit G.X))) u.val
    exact (mulHom_congr rfl (congrArg (beckZeroHom G) u.prop.symm) _ _).trans
      ((beckMul_lift_apply G (𝟙 G.X) (toUnit G.X ≫ η[G.X]) u.val).symm.trans h)
  neg_add_cancel u := by
    apply BeckFiber.ext
    have h := ConcreteCategory.congr_hom (congrArg Over.Hom.left (GrpObj.left_inv G.X)) u.val
    exact ((beckMul_lift_apply G ι[G.X] (𝟙 G.X) u.val).symm.trans h).trans
      (congrArg (beckZeroHom G) u.prop)
  add_comm u v := by
    apply BeckFiber.ext
    have hcomm : lift (beckPairSnd G) (beckPairFst G) ≫ μ[G.X] =
        lift (beckPairFst G) (beckPairSnd G) ≫ μ[G.X] := by
      rw [show lift (beckPairSnd G) (beckPairFst G) =
        lift (beckPairFst G) (beckPairSnd G) ≫ (β_ G.X G.X).hom by simp,
        Category.assoc, IsCommMonObj.mul_comm]
    let q₀ : SymRack.FiberProd G.X.hom.hom G.X.hom.hom := ⟨(u.val, v.val), u.prop.trans v.prop.symm⟩
    exact (beckMul_lift_apply G (beckPairFst G) (beckPairSnd G) q₀).symm.trans <|
      (ConcreteCategory.congr_hom (congrArg Over.Hom.left hcomm) q₀).symm.trans
        (beckMul_lift_apply G (beckPairSnd G) (beckPairFst G) q₀)
  nsmul := nsmulRec
  zsmul := zsmulRec
@[simp, grind =] theorem val_sub (u v : BeckFiber G x) :
    (u - v).val = beckMulHom G ⟨(u.val, beckNegHom G v.val),
      u.prop.trans ((proj_beckNegHom G v.val).trans v.prop).symm⟩ := by
  rw [sub_eq_add_neg, val_add]; exact mulHom_congr rfl (val_neg v) _ _
theorem beckMulHom_zero_left (y : G.X.left) :
    beckMulHom G ⟨(beckZeroHom G (G.X.hom.hom y), y), proj_beckZeroHom G _⟩ = y := by
  have h := congrArg BeckFiber.val (zero_add (⟨y, rfl⟩ : BeckFiber G (G.X.hom.hom y)))
  rw [val_add] at h; exact (mulHom_congr val_zero.symm rfl _ _).trans h
theorem beckMulHom_zero_right (y : G.X.left) :
    beckMulHom G ⟨(y, beckZeroHom G (G.X.hom.hom y)), (proj_beckZeroHom G _).symm⟩ = y := by
  have h := congrArg BeckFiber.val (add_zero (⟨y, rfl⟩ : BeckFiber G (G.X.hom.hom y)))
  rw [val_add] at h; exact (mulHom_congr rfl val_zero.symm _ _).trans h
theorem beckMulHom_diag_zero (x : X) :
    beckMulHom G ⟨(beckZeroHom G x, beckZeroHom G x), rfl⟩ = beckZeroHom G x := by
  have h := congrArg BeckFiber.val (add_zero (0 : BeckFiber G x))
  rw [val_add] at h; exact (mulHom_congr val_zero.symm val_zero.symm _ _).trans (h.trans val_zero)
end BeckFiber

/-- First module action homomorphism `ϕ_{x,y}(u) = s(y) ◃ u` on `BeckFiber G`. -/
noncomputable def beckPhi (G : CommGrp (Over (SymRackCat.of X))) (x y : X) :
    BeckFiber G x →+ BeckFiber G (y ◃ x) where
  toFun u := ⟨beckZeroHom G y ◃ u.val, by rw [G.X.hom.hom.map_act, proj_beckZeroHom, u.prop]⟩
  map_zero' := BeckFiber.ext <| by
    change beckZeroHom G y ◃ (0 : BeckFiber G x).val = (0 : BeckFiber G (y ◃ x)).val
    rw [BeckFiber.val_zero, BeckFiber.val_zero]; exact ((beckZeroHom G).map_act y x).symm
  map_add' u₁ u₂ := BeckFiber.ext <| by
    change beckZeroHom G y ◃ (u₁ + u₂).val =
      ((⟨beckZeroHom G y ◃ u₁.val, _⟩ : BeckFiber G (y ◃ x)) + ⟨beckZeroHom G y ◃ u₂.val, _⟩).val
    rw [BeckFiber.val_add, BeckFiber.val_add]
    conv_lhs => rw [← BeckFiber.beckMulHom_diag_zero (G := G) y]
    exact ((beckMulHom G).map_act ⟨(beckZeroHom G y, beckZeroHom G y), rfl⟩
      ⟨(u₁.val, u₂.val), u₁.prop.trans u₂.prop.symm⟩).symm
/-- Second module action homomorphism `ψ_{x,y}(v) = v ◃ s(x)` on `BeckFiber G`. -/
noncomputable def beckPsi (G : CommGrp (Over (SymRackCat.of X))) (x y : X) :
    BeckFiber G y →+ BeckFiber G (y ◃ x) where
  toFun v := ⟨v.val ◃ beckZeroHom G x, by rw [G.X.hom.hom.map_act, v.prop, proj_beckZeroHom]⟩
  map_zero' := BeckFiber.ext <| by
    change (0 : BeckFiber G y).val ◃ beckZeroHom G x = (0 : BeckFiber G (y ◃ x)).val
    rw [BeckFiber.val_zero, BeckFiber.val_zero]; exact ((beckZeroHom G).map_act y x).symm
  map_add' v₁ v₂ := BeckFiber.ext <| by
    change (v₁ + v₂).val ◃ beckZeroHom G x =
      ((⟨v₁.val ◃ beckZeroHom G x, _⟩ : BeckFiber G (y ◃ x)) + ⟨v₂.val ◃ beckZeroHom G x, _⟩).val
    rw [BeckFiber.val_add, BeckFiber.val_add]
    conv_lhs => rw [← BeckFiber.beckMulHom_diag_zero (G := G) x]
    exact ((beckMulHom G).map_act ⟨(v₁.val, v₂.val), v₁.prop.trans v₂.prop.symm⟩
      ⟨(beckZeroHom G x, beckZeroHom G x), rfl⟩).symm
/-- Involution module homomorphism `η_x(u) = ρ_Y(u)` on `BeckFiber G`. -/
noncomputable def beckEta (G : CommGrp (Over (SymRackCat.of X))) (x : X) :
    BeckFiber G x →+ BeckFiber G (SymmetricRack.symm x) where
  toFun u := ⟨SymmetricRack.symm u.val, by rw [G.X.hom.hom.map_symm, u.prop]⟩
  map_zero' := BeckFiber.ext <| by
    change SymmetricRack.symm (0 : BeckFiber G x).val =
      (0 : BeckFiber G (SymmetricRack.symm x)).val
    rw [BeckFiber.val_zero, BeckFiber.val_zero]; exact ((beckZeroHom G).map_symm x).symm
  map_add' u₁ u₂ := BeckFiber.ext <| by
    change SymmetricRack.symm (u₁ + u₂).val =
      ((⟨SymmetricRack.symm u₁.val, _⟩ : BeckFiber G (SymmetricRack.symm x)) +
        ⟨SymmetricRack.symm u₂.val, _⟩).val
    rw [BeckFiber.val_add, BeckFiber.val_add]
    exact ((beckMulHom G).map_symm ⟨(u₁.val, u₂.val), u₁.prop.trans u₂.prop.symm⟩).symm
private theorem beckFiber_eq_rec_val (G : CommGrp (Over (SymRackCat.of X))) {a b : X} (h : a = b)
    (u : BeckFiber G a) : (h ▸ u : BeckFiber G b).val = u.val := by subst h; rfl
private theorem beck_map_psi_act (G : CommGrp (Over (SymRackCat.of X))) (x y z : X)
    (c : BeckFiber G z) : beckPsi G (y ◃ x) z c = ((Shelf.self_distrib (α := X)).symm ▸
      (beckPhi G (z ◃ x) (z ◃ y) (beckPsi G x z c) +
        beckPsi G (z ◃ x) (z ◃ y) (beckPsi G y z c)) : BeckFiber G (z ◃ y ◃ x)) := by
  apply BeckFiber.ext; rw [beckFiber_eq_rec_val, BeckFiber.val_add]
  dsimp only [beckPhi, beckPsi, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; symm
  have hzc := (proj_beckZeroHom G z).trans c.prop.symm
  let w₁ : SymRack.FiberProd G.X.hom.hom G.X.hom.hom := ⟨(beckZeroHom G z, c.val), hzc⟩
  let w₂ : SymRack.FiberProd G.X.hom.hom G.X.hom.hom := ⟨(beckZeroHom G y, beckZeroHom G y), rfl⟩
  let w₃ : SymRack.FiberProd G.X.hom.hom G.X.hom.hom := ⟨(c.val, beckZeroHom G z), hzc.symm⟩
  let w₄ : SymRack.FiberProd G.X.hom.hom G.X.hom.hom := ⟨(beckZeroHom G x, beckZeroHom G x), rfl⟩
  refine (BeckFiber.mulHom_congr
    (by dsimp only [w₁, w₂, w₃, w₄]; rw [(beckZeroHom G).map_act]; rfl)
    (by dsimp only [w₁, w₂, w₃, w₄]; rw [(beckZeroHom G).map_act]; rfl) _
    ((w₁ ◃ w₂) ◃ (w₃ ◃ w₄)).prop).trans ?_
  rw [(beckMulHom G).map_act, (beckMulHom G).map_act, (beckMulHom G).map_act,
    show beckMulHom G w₁ = c.val by
      simpa [w₁, c.prop] using BeckFiber.beckMulHom_zero_left (G := G) c.val,
    BeckFiber.beckMulHom_diag_zero y,
    show beckMulHom G w₃ = c.val by
      simpa [w₃, c.prop] using BeckFiber.beckMulHom_zero_right (G := G) c.val,
    BeckFiber.beckMulHom_diag_zero x, ← Shelf.self_distrib, ← (beckZeroHom G).map_act]
private theorem beck_map_phi_psi_eta (G : CommGrp (Over (SymRackCat.of X))) (x y : X)
    (b : BeckFiber G y) :
    beckPhi G (SymmetricRack.symm y ◃ x) y (beckPsi G x (SymmetricRack.symm y) (beckEta G y b)) =
      -beckPsi G (SymmetricRack.symm y ◃ x) y b := by
  refine eq_neg_of_add_eq_zero_left (BeckFiber.ext ?_)
  rw [BeckFiber.val_add, BeckFiber.val_zero]
  dsimp only [beckPhi, beckPsi, beckEta, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have hyb := (proj_beckZeroHom G y).trans b.prop.symm
  let w₁ : SymRack.FiberProd G.X.hom.hom G.X.hom.hom := ⟨(beckZeroHom G y, b.val), hyb⟩
  let w₂ : SymRack.FiberProd G.X.hom.hom G.X.hom.hom := ⟨(b.val, beckZeroHom G y), hyb.symm⟩
  let w₃ : SymRack.FiberProd G.X.hom.hom G.X.hom.hom := ⟨(beckZeroHom G x, beckZeroHom G x), rfl⟩
  refine (BeckFiber.mulHom_congr rfl
    (by dsimp only [w₁, w₂, w₃]; rw [(beckZeroHom G).map_act, (beckZeroHom G).map_symm]; rfl) _
    (w₁ ◃ (SymmetricRack.symm w₂ ◃ w₃)).prop).trans ?_
  rw [(beckMulHom G).map_act, (beckMulHom G).map_act, (beckMulHom G).map_symm,
    show beckMulHom G w₁ = b.val by
      simpa [w₁, b.prop] using BeckFiber.beckMulHom_zero_left (G := G) b.val,
    show beckMulHom G w₂ = b.val by
      simpa [w₂, b.prop] using BeckFiber.beckMulHom_zero_right (G := G) b.val,
    BeckFiber.beckMulHom_diag_zero x, SymRack.act_symm_act, SymRack.act_symm_act]

/-- Symmetric rack module `(BeckFiber G, ϕ, ψ, η)` associated to `G`. -/
@[expose] noncomputable def ofBeckObj (G : CommGrp (Over (SymRackCat.of X))) :
    SymRackModule.{u, u} X where
  fiber := BeckFiber G
  instAddCommGroup _ := BeckFiber.instAddCommGroup
  phi := beckPhi G
  psi := beckPsi G
  eta := beckEta G
  map_phi_phi x y z u := by
    apply BeckFiber.ext; rw [beckFiber_eq_rec_val]; dsimp only [beckPhi, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]; rw [(beckZeroHom G).map_act, ← Shelf.self_distrib]
  map_phi_psi x y z v := by
    apply BeckFiber.ext; rw [beckFiber_eq_rec_val]; dsimp only [beckPhi, beckPsi,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rw [(beckZeroHom G).map_act, ← Shelf.self_distrib]
  map_eta_eta x u := by
    apply BeckFiber.ext; rw [beckFiber_eq_rec_val]; exact SymmetricRack.symm_symm u.val
  map_eta_phi x y u := by
    apply BeckFiber.ext; rw [beckFiber_eq_rec_val]; exact SymmetricRack.symm_act u.val _
  map_psi_symm x y v := by
    apply BeckFiber.ext; rw [beckFiber_eq_rec_val]; dsimp only [beckPsi, beckEta,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rw [(beckZeroHom G).map_symm, SymmetricRack.symm_act]
  map_phi_inv x y u := by
    apply BeckFiber.ext; rw [beckFiber_eq_rec_val]; dsimp only [beckPhi, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]; rw [(beckZeroHom G).map_symm, SymRack.act_symm_act]
  map_psi_act x y z c := by exact beck_map_psi_act G x y z c
  map_phi_psi_eta x y b := by exact beck_map_phi_psi_eta G x y b
theorem ofBeckObj_fiber (G : CommGrp (Over (SymRackCat.of X))) (x : X) :
    (ofBeckObj G).fiber x = BeckFiber G x := rfl
@[simp, grind =] theorem ofBeckObj_phi_apply_val (G : CommGrp (Over (SymRackCat.of X)))
    (x y : X) (u : (ofBeckObj G).fiber x) :
    ((ofBeckObj G).phi x y u).val = beckZeroHom G y ◃ u.val := by rfl
@[simp, grind =] theorem ofBeckObj_psi_apply_val (G : CommGrp (Over (SymRackCat.of X)))
    (x y : X) (v : (ofBeckObj G).fiber y) :
    ((ofBeckObj G).psi x y v).val = v.val ◃ beckZeroHom G x := by rfl
@[simp, grind =] theorem ofBeckObj_eta_apply_val (G : CommGrp (Over (SymRackCat.of X)))
    (x : X) (u : (ofBeckObj G).fiber x) :
    ((ofBeckObj G).eta x u).val = SymmetricRack.symm u.val := by rfl
@[simp] theorem ofBeckObj_transport_val (G : CommGrp (Over (SymRackCat.of X))) {x y : X}
    (h : x = y) (u : (ofBeckObj G).fiber x) : ((ofBeckObj G).transport h u).val = u.val := by
  subst h; rfl

/-- Induced morphism `SymRackModuleHom (ofBeckObj G₁) (ofBeckObj G₂)` of `f : G₁ ⟶ G₂`. -/
noncomputable def ofBeckMap {G₁ G₂ : CommGrp (Over (SymRackCat.of X))} (f : G₁ ⟶ G₂) :
    SymRackModuleHom (ofBeckObj G₁) (ofBeckObj G₂) :=
  let φ : G₁.X ⟶ G₂.X := f.hom.hom.hom
  have _ : IsMonHom φ := f.hom.hom.isMonHom_hom
  have hone : ∀ x : X, φ.left (beckZeroHom G₁ x) = beckZeroHom G₂ x := fun x ↦
    ConcreteCategory.congr_hom (congrArg Over.Hom.left (IsMonHom.one_hom φ)) x
  { app := fun x ↦
      { toFun := fun u ↦ ⟨φ.left u.val, (ConcreteCategory.congr_hom φ.w u.val).trans u.prop⟩
        map_zero' := BeckFiber.ext <| by
          change φ.left (0 : BeckFiber G₁ x).val = (0 : BeckFiber G₂ x).val
          rw [BeckFiber.val_zero, BeckFiber.val_zero]; exact hone x
        map_add' := fun u v ↦ BeckFiber.ext <| by
          let u' : BeckFiber G₁ x := u; let v' : BeckFiber G₁ x := v
          change φ.left (u' + v').val =
            ((⟨φ.left u'.val, _⟩ : BeckFiber G₂ x) + ⟨φ.left v'.val, _⟩).val
          rw [BeckFiber.val_add, BeckFiber.val_add]
          have hmul : (lift (beckPairFst G₁) (beckPairSnd G₁) ≫ μ[G₁.X]) ≫ φ =
              lift (beckPairFst G₁ ≫ φ) (beckPairSnd G₁ ≫ φ) ≫ μ[G₂.X] := by
            rw [Category.assoc, IsMonHom.mul_hom φ, lift_map_assoc]
          let q₀ : SymRack.FiberProd G₁.X.hom.hom G₁.X.hom.hom :=
            ⟨(u'.val, v'.val), u'.prop.trans v'.prop.symm⟩
          exact (congrArg φ.left (beckMul_lift_apply G₁ (beckPairFst G₁) (beckPairSnd G₁) q₀)).symm
            |>.trans <| (ConcreteCategory.congr_hom (congrArg Over.Hom.left hmul) q₀).trans <|
              (beckMul_lift_apply G₂ (beckPairFst G₁ ≫ φ) (beckPairSnd G₁ ≫ φ) q₀).trans <|
                BeckFiber.mulHom_congr rfl rfl _ _ }
    map_phi := fun x y u ↦ BeckFiber.ext <| by
      change beckZeroHom G₂ y ◃ φ.left u.val = φ.left (beckZeroHom G₁ y ◃ u.val)
      rw [φ.left.hom.map_act, hone y]
    map_psi := fun x y v ↦ BeckFiber.ext <| by
      change φ.left v.val ◃ beckZeroHom G₂ x = φ.left (v.val ◃ beckZeroHom G₁ x)
      rw [φ.left.hom.map_act, hone x]
    map_eta := fun x u ↦ BeckFiber.ext (φ.left.hom.map_symm u.val).symm }
@[simp, grind =] theorem ofBeckMap_app_apply_val {G₁ G₂ : CommGrp (Over (SymRackCat.of X))}
    (f : G₁ ⟶ G₂) (x : X) (u : (ofBeckObj G₁).fiber x) :
    ((ofBeckMap f).app x u).val = f.hom.hom.hom.left u.val := by rfl

variable (X) in
/-- Functor `S : CommGrp (Over (SymRackCat.of X)) ⥤ SymRackModuleCat X`. -/
@[expose] noncomputable def ofBeckFunctor :
    CommGrp (Over (SymRackCat.of X)) ⥤ SymRackModuleCat.{u, u} X where
  obj G := ⟨ofBeckObj G⟩
  map f := ofBeckMap f
  map_id G := by
    refine SymRackModuleCat.hom_ext fun x ↦ AddMonoidHom.ext fun u ↦ BeckFiber.ext ?_
    exact ofBeckMap_app_apply_val (𝟙 G) x u
  map_comp f g := by
    refine SymRackModuleCat.hom_ext fun x ↦ AddMonoidHom.ext fun u ↦ BeckFiber.ext ?_
    exact (ofBeckMap_app_apply_val (f ≫ g) x u).trans <| by
      change (f.hom.hom.hom.left ≫ g.hom.hom.hom.left) u.val =
        ((ofBeckMap g).app x ((ofBeckMap f).app x u)).val
      rw [ofBeckMap_app_apply_val g x ((ofBeckMap f).app x u), ofBeckMap_app_apply_val f x u]; rfl
@[simp] theorem ofBeckFunctor_obj (G : CommGrp (Over (SymRackCat.of X))) :
    (ofBeckFunctor X).obj G = ⟨ofBeckObj G⟩ := rfl
@[simp] theorem ofBeckFunctor_map {G₁ G₂ : CommGrp (Over (SymRackCat.of X))} (f : G₁ ⟶ G₂) :
    (ofBeckFunctor X).map f = ofBeckMap f := rfl
end OfBeck
end Papers.arxiv_2401_14143
end
