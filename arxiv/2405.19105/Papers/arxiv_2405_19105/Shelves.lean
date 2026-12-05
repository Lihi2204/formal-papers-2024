module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Albano, Marzia Mazzotta, Paola
   Stefanelli, "Reflections to set-theoretic solutions of the Yang-Baxter equation",
   arXiv:2405.19105, https://arxiv.org/abs/2405.19105, DOI:
   https://doi.org/10.1016/j.jalgebra.2025.03.034. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19105.Defs
public import PaperLib.Algebra.Quandle.Basic

/-!
# Left and Right Shelves, Racks, Quandles, and Associated Solutions

This module formalizes the shelf-theoretic foundations from Section 1.2 of
Andrea Albano, Marzia Mazzotta, and Paola Stefanelli, *Reflections to set-theoretic solutions of
the Yang-Baxter equation* (`arXiv:2405.19105`): left multiplication maps $L_x$, the endomorphism
monoid `End(S, ▷)`, right shelves, right racks, right quandles, right multiplication groups
`RMlt(R, ◁)`, anti-equivalences between left and right shelves, and the solutions $r_\triangleright$
and $r_\triangleleft$ associated to left and right shelves.

## Main declarations

- `Papers.«arxiv-2405.19105».instMonoidShelfHom`, `Papers.«arxiv-2405.19105».leftMul`,
  `Papers.«arxiv-2405.19105».mem_centralizer_lmlt_end_iff`,
  `Papers.«arxiv-2405.19105».mem_centralizer_lmlt_aut_iff`: scoped endomorphism monoid on
  `S →◃ S`, left multiplications, and centralizer characterizations for `LMlt(R)`.
- `Papers.«arxiv-2405.19105».RightShelf`, `Papers.«arxiv-2405.19105».RightRack`,
  `Papers.«arxiv-2405.19105».RightQuandle`, `Papers.«arxiv-2405.19105».RightShelfHom`,
  `Papers.«arxiv-2405.19105».RightShelfEquiv`, `Papers.«arxiv-2405.19105».rightMul`,
  `Papers.«arxiv-2405.19105».RightRack.innerAutR`,
  `Papers.«arxiv-2405.19105».RightRack.rmltSubgroup`:
  right shelves, racks, quandles, homomorphisms, automorphisms, and `RMlt(R)`.
- `Papers.«arxiv-2405.19105».ShelfAntiEquiv`: bijective anti-homomorphisms from a left shelf to a
  right shelf.
- `Papers.«arxiv-2405.19105».leftShelfSol`, `Papers.«arxiv-2405.19105».rightShelfSol`,
  `Papers.«arxiv-2405.19105».isLeftNondegenerateYBESolution_leftShelfSol`,
  `Papers.«arxiv-2405.19105».isNondegenerateYBESolution_leftShelfSol_iff`,
  `Papers.«arxiv-2405.19105».isRightNondegenerateYBESolution_rightShelfSol`,
  `Papers.«arxiv-2405.19105».isNondegenerateYBESolution_rightShelfSol_iff`: solutions associated
  to left and right shelves and their non-degeneracy characterizations.

## Source correspondence

- Section 1.2 (`\label{self_distri}`): `leftMul`, `instMonoidShelfHom`, `RightShelf`,
  `RightRack`, `RightQuandle`, `RightShelfHom`, `RightShelfEquiv`, `rightMul`.
- `\label{YBE_and_shelf}` (part 1) and Proposition (Section 1.2): `leftShelfSol`, `rightShelfSol`,
  `isLeftNondegenerateYBESolution_leftShelfSol`, `isNondegenerateYBESolution_leftShelfSol_iff`,
  `isRightNondegenerateYBESolution_rightShelfSol`,
  `isNondegenerateYBESolution_rightShelfSol_iff`.
- Definition (Section 1.2, `LMlt` and `RMlt`): `Rack.innerAutSubgroup` (reused from
  `PaperLib.Algebra.Quandle.Basic`), `RightRack.innerAutR`, `RightRack.rmltSubgroup`.
-/

@[expose] public section

namespace Papers.arxiv_2405_19105

open YangBaxter
open scoped Quandles

/-! ### Left Shelf Endomorphisms, Left Multiplications, and `LMlt` Centralizers -/

section LeftShelfEndomorphisms

/-- Scoped monoid structure on shelf endomorphisms `S →◃ S` given by function composition. -/
scoped instance instMonoidShelfHom {S : Type*} [Shelf S] :
    Monoid (S →◃ S) where
  mul f g := f.comp g
  one := ShelfHom.id S
  mul_assoc _ _ _ := by ext x; rfl
  one_mul _ := by ext x; rfl
  mul_one _ := by ext x; rfl

open scoped Papers.arxiv_2405_19105

@[scoped simp] lemma shelfHom_one_apply {S : Type*} [Shelf S] (x : S) :
    (1 : S →◃ S) x = x := rfl

@[scoped simp] lemma shelfHom_mul_apply {S : Type*} [Shelf S] (f g : S →◃ S) (x : S) :
    (f * g) x = f (g x) := rfl

lemma shelfHom_mul_def {S : Type*} [Shelf S] (f g : S →◃ S) : f * g = f.comp g := rfl

/-- Monoid homomorphism embedding `S →◃ S` into `Function.End S`. -/
def shelfHomToEnd {S : Type*} [Shelf S] : (S →◃ S) →* Function.End S where
  toFun f := (f : S → S)
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =] lemma shelfHomToEnd_apply {S : Type*} [Shelf S] (f : S →◃ S) (x : S) :
    shelfHomToEnd f x = f x := rfl

/-- Monoid homomorphism sending a shelf automorphism `S ≃◃ S` to `S →◃ S`. -/
def shelfEquivToHom {S : Type*} [Shelf S] : (S ≃◃ S) →* (S →◃ S) where
  toFun e := e.toShelfHom
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

@[simp, grind =] lemma shelfEquivToHom_apply {S : Type*} [Shelf S] (e : S ≃◃ S) (x : S) :
    shelfEquivToHom e x = e x := rfl

/-- Left multiplication $L_x(y) = x \triangleright y$ as a shelf endomorphism of $S$. -/
def leftMul {S : Type*} [Shelf S] (x : S) : S →◃ S where
  toFun := Shelf.act x
  map_act' := Shelf.self_distrib

lemma leftMul_def {S : Type*} [Shelf S] (x : S) :
    leftMul x = { toFun := Shelf.act x, map_act' := Shelf.self_distrib } := rfl

@[simp, grind =] lemma leftMul_apply {S : Type*} [Shelf S] (x y : S) :
    leftMul x y = x ◃ y := rfl

@[scoped simp] lemma toShelfHom_innerAut {R : Type*} [Rack R] (x : R) :
    (Rack.innerAut x).toShelfHom = leftMul x := rfl

/-- Characterization of the centralizer of `LMlt(R)` inside `End(R, ▷)` by commutation with
every left multiplication $L_x$. -/
theorem mem_centralizer_lmlt_end_iff {R : Type*} [Rack R] (κ : R →◃ R) :
    κ ∈ Set.centralizer (Set.range fun g : Rack.innerAutSubgroup R ↦ g.1.toShelfHom) ↔
      ∀ x : R, κ * leftMul x = leftMul x * κ := by
  constructor
  · intro h x
    exact (h _ ⟨⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩, rfl⟩).symm
  · intro h _ ⟨⟨g, hg⟩, hg_eq⟩
    subst hg_eq
    change g.toShelfHom * κ = κ * g.toShelfHom
    induction hg using Subgroup.closure_induction with
    | mem u hu =>
      obtain ⟨x, rfl⟩ := hu
      exact (h x).symm
    | one => simp only [ShelfEquiv.one_def, ShelfEquiv.toShelfHom_refl]; change 1 * κ = κ * 1; simp
    | mul u v _ _ ihu ihv =>
      have hu : u.toShelfHom * κ = κ * u.toShelfHom := ihu
      have hv : v.toShelfHom * κ = κ * v.toShelfHom := ihv
      have hmul : (u * v).toShelfHom = u.toShelfHom * v.toShelfHom := by ext x; rfl
      rw [hmul, mul_assoc, hv, ← mul_assoc, hu, mul_assoc]
    | inv u _ ihu =>
      have hu : u.toShelfHom * κ = κ * u.toShelfHom := ihu
      have hinv1 : u⁻¹.toShelfHom * u.toShelfHom = 1 := by ext x; simp
      have hinv2 : u.toShelfHom * u⁻¹.toShelfHom = 1 := by ext x; simp
      calc u⁻¹.toShelfHom * κ
          = u⁻¹.toShelfHom * (κ * 1) := by rw [mul_one]
        _ = u⁻¹.toShelfHom * (κ * (u.toShelfHom * u⁻¹.toShelfHom)) := by rw [hinv2]
        _ = u⁻¹.toShelfHom * ((κ * u.toShelfHom) * u⁻¹.toShelfHom) := by rw [mul_assoc]
        _ = u⁻¹.toShelfHom * ((u.toShelfHom * κ) * u⁻¹.toShelfHom) := by rw [← hu]
        _ = (u⁻¹.toShelfHom * u.toShelfHom) * (κ * u⁻¹.toShelfHom) := by simp only [mul_assoc]
        _ = κ * u⁻¹.toShelfHom := by rw [hinv1, one_mul]

/-- Characterization of the centralizer of `LMlt(R)` inside `Aut(R, ▷)` by commutation with
every elementary inner automorphism `Rack.innerAut x`. -/
theorem mem_centralizer_lmlt_aut_iff {R : Type*} [Rack R] (κ : R ≃◃ R) :
    κ ∈ Set.centralizer (Rack.innerAutSubgroup R : Set (R ≃◃ R)) ↔
      ∀ x : R, κ * Rack.innerAut x = Rack.innerAut x * κ := by
  constructor
  · intro h x
    exact (h _ (Rack.innerAut_mem_innerAutSubgroup x)).symm
  · intro h g hg
    induction hg using Subgroup.closure_induction with
    | mem u hu =>
      obtain ⟨x, rfl⟩ := hu
      exact (h x).symm
    | one => simp
    | mul u v _ _ ihu ihv =>
      calc (u * v) * κ = u * (v * κ) := mul_assoc _ _ _
        _ = u * (κ * v) := by rw [ihv]
        _ = (u * κ) * v := (mul_assoc _ _ _).symm
        _ = (κ * u) * v := by rw [ihu]
        _ = κ * (u * v) := mul_assoc _ _ _
    | inv u _ ihu =>
      calc u⁻¹ * κ = u⁻¹ * (κ * u) * u⁻¹ := by simp only [mul_assoc, mul_inv_cancel, mul_one]
        _ = u⁻¹ * (u * κ) * u⁻¹ := by rw [ihu]
        _ = κ * u⁻¹ := by simp only [← mul_assoc, inv_mul_cancel, one_mul]

end LeftShelfEndomorphisms

/-! ### Right Shelves, Right Racks, Right Quandles, and `RMlt` -/

section RightShelves

/-- A right shelf is a set equipped with a right self-distributive binary operation
$(x \triangleleft y) \triangleleft z = (x \triangleleft z) \triangleleft (y \triangleleft z)$. -/
class RightShelf (α : Type*) where
  /-- The right shelf binary operation $x \triangleleft y$. -/
  actR : α → α → α
  /-- Right self-distributivity $(x \triangleleft y) \triangleleft z =
  (x \triangleleft z) \triangleleft (y \triangleleft z)$. -/
  self_distribR : ∀ {x y z : α}, actR (actR x y) z = actR (actR x z) (actR y z)

/-- Right shelf action $x \triangleleft y$. -/
scoped[Papers.arxiv_2405_19105] infixl:65 " ◁ " => RightShelf.actR

open scoped Papers.arxiv_2405_19105

/-- A homomorphism of right shelves preserves the right shelf operation `◁`. -/
@[ext]
structure RightShelfHom (S₁ S₂ : Type*) [RightShelf S₁] [RightShelf S₂] where
  /-- The underlying function of a right shelf homomorphism. -/
  toFun : S₁ → S₂
  /-- Compatibility with the right shelf operation `◁`. -/
  map_actR' : ∀ {x y : S₁}, toFun (x ◁ y) = toFun x ◁ toFun y

/-- Right shelf homomorphism $S_1 \to_\triangleleft S_2$. -/
scoped[Papers.arxiv_2405_19105] infixr:25 " →◁ " => RightShelfHom

namespace RightShelfHom

section Basic
variable {S₁ S₂ S₃ S₄ : Type*} [RightShelf S₁] [RightShelf S₂] [RightShelf S₃] [RightShelf S₄]

instance instFunLike : FunLike (S₁ →◁ S₂) S₁ S₂ where
  coe := RightShelfHom.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] lemma toFun_eq_coe (f : S₁ →◁ S₂) : f.toFun = f := rfl

@[simp, grind =] lemma map_actR (f : S₁ →◁ S₂) (x y : S₁) : f (x ◁ y) = f x ◁ f y := f.map_actR'

/-- Identity right shelf homomorphism on `S`. -/
def id (S : Type*) [RightShelf S] : S →◁ S where
  toFun := _root_.id
  map_actR' := rfl

@[simp, grind =] lemma id_apply (x : S₁) : id S₁ x = x := rfl

/-- Composition of right shelf homomorphisms. -/
def comp (g : S₂ →◁ S₃) (f : S₁ →◁ S₂) : S₁ →◁ S₃ where
  toFun := g ∘ f
  map_actR' := by intro x y; simp

@[simp, grind =] lemma comp_apply (g : S₂ →◁ S₃) (f : S₁ →◁ S₂) (x : S₁) :
    g.comp f x = g (f x) := rfl

@[simp] lemma comp_id (f : S₁ →◁ S₂) : f.comp (id S₁) = f := by ext x; rfl

@[simp] lemma id_comp (f : S₁ →◁ S₂) : (id S₂).comp f = f := by ext x; rfl

lemma comp_assoc (h : S₃ →◁ S₄) (g : S₂ →◁ S₃) (f : S₁ →◁ S₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext x; rfl

end Basic

/-- Monoid structure on right shelf endomorphisms `S →◁ S` under composition. -/
instance instMonoid {S : Type*} [RightShelf S] :
    Monoid (S →◁ S) where
  mul := comp
  one := id S
  mul_assoc _ _ _ := by ext x; rfl
  one_mul _ := by ext x; rfl
  mul_one _ := by ext x; rfl

@[simp, grind =] lemma one_apply {S : Type*} [RightShelf S] (x : S) :
    (1 : S →◁ S) x = x := rfl

@[simp, grind =] lemma mul_apply {S : Type*} [RightShelf S] (f g : S →◁ S) (x : S) :
    (f * g) x = f (g x) := rfl

/-- Monoid homomorphism embedding `S →◁ S` into `Function.End S`. -/
def toEnd {S : Type*} [RightShelf S] : (S →◁ S) →* Function.End S where
  toFun f := (f : S → S)
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =] lemma toEnd_apply {S : Type*} [RightShelf S] (f : S →◁ S) (x : S) :
    toEnd f x = f x := rfl

end RightShelfHom

/-- Right multiplication $R_x(y) = y \triangleleft x$ as a right shelf endomorphism of $S$. -/
def rightMul {S : Type*} [RightShelf S] (x : S) : S →◁ S where
  toFun y := y ◁ x
  map_actR' := RightShelf.self_distribR

lemma rightMul_def {S : Type*} [RightShelf S] (x : S) :
    rightMul x = { toFun := fun y ↦ y ◁ x, map_actR' := RightShelf.self_distribR } := rfl

@[simp, grind =] lemma rightMul_apply {S : Type*} [RightShelf S] (x y : S) :
    rightMul x y = y ◁ x := rfl

/-- A right rack is a right shelf in which every right multiplication $y \mapsto y \triangleleft x$
is bijective, with inverse `invActR`. -/
class RightRack (α : Type*) extends RightShelf α where
  /-- The inverse right action $y \triangleleft^{-1} x$. -/
  invActR : α → α → α
  /-- Left inverse property $(y \triangleleft x) \triangleleft^{-1} x = y$. -/
  left_invR : ∀ x : α, Function.LeftInverse (fun y ↦ invActR y x) (fun y ↦ y ◁ x)
  /-- Right inverse property $(y \triangleleft^{-1} x) \triangleleft x = y$. -/
  right_invR : ∀ x : α, Function.RightInverse (fun y ↦ invActR y x) (fun y ↦ y ◁ x)

/-- Inverse right rack action $y \triangleleft^{-1} x$. -/
scoped[Papers.arxiv_2405_19105] infixl:65 " ◁⁻¹ " => RightRack.invActR

/-- A right quandle is a right rack satisfying $x \triangleleft x = x$ for all $x$. -/
class RightQuandle (α : Type*) extends RightRack α where
  /-- Idempotence $x \triangleleft x = x$. -/
  fixR : ∀ {x : α}, x ◁ x = x

namespace RightRack
variable {R : Type*} [RightRack R]

/-- Right multiplication by $x$ in a right rack as a self-equivalence $R \simeq R$. -/
def actR' (x : R) : R ≃ R where
  toFun y := y ◁ x
  invFun y := y ◁⁻¹ x
  left_inv := left_invR x
  right_inv := right_invR x

@[simp, grind =] lemma actR'_apply (x y : R) : actR' x y = y ◁ x := rfl

@[simp, grind =] lemma actR'_symm_apply (x y : R) : (actR' x).symm y = y ◁⁻¹ x := rfl

@[simp, grind =] lemma invActR_actR_eq (x y : R) : (y ◁ x) ◁⁻¹ x = y := left_invR x y

@[simp, grind =] lemma actR_invActR_eq (x y : R) : (y ◁⁻¹ x) ◁ x = y := right_invR x y

lemma right_cancel (x : R) {y y' : R} : y ◁ x = y' ◁ x ↔ y = y' :=
  (actR' x).injective.eq_iff

lemma right_cancel_inv (x : R) {y y' : R} : y ◁⁻¹ x = y' ◁⁻¹ x ↔ y = y' :=
  (actR' x).symm.injective.eq_iff

lemma self_distribR_inv {x y z : R} : (x ◁⁻¹ y) ◁⁻¹ z = (x ◁⁻¹ z) ◁⁻¹ (y ◁⁻¹ z) := by
  rw [← right_cancel (y ◁⁻¹ z), actR_invActR_eq, ← right_cancel z, actR_invActR_eq,
    RightShelf.self_distribR, actR_invActR_eq, actR_invActR_eq, actR_invActR_eq]

end RightRack

/-- Bundled isomorphism between right shelves (and hence right racks/quandles). -/
structure RightShelfEquiv (S₁ S₂ : Type*) [RightShelf S₁] [RightShelf S₂] extends
    S₁ ≃ S₂, S₁ →◁ S₂

/-- Underlying right shelf homomorphism of a `RightShelfEquiv`. -/
add_decl_doc RightShelfEquiv.toRightShelfHom

/-- Right shelf equivalence $S_1 \simeq_\triangleleft S_2$. -/
scoped[Papers.arxiv_2405_19105] infixl:25 " ≃◁ " => RightShelfEquiv

namespace RightShelfEquiv

section Shelf
variable {S₁ S₂ S₃ S₄ : Type*} [RightShelf S₁] [RightShelf S₂] [RightShelf S₃] [RightShelf S₄]

instance instEquivLike : EquivLike (S₁ ≃◁ S₂) S₁ S₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

@[simp] lemma toEquiv_eq_coe (e : S₁ ≃◁ S₂) : e.toEquiv = e := rfl
@[simp] lemma coe_toEquiv (e : S₁ ≃◁ S₂) : ⇑(e : S₁ ≃ S₂) = e := rfl
@[simp] lemma coe_toRightShelfHom (e : S₁ ≃◁ S₂) : ⇑e.toRightShelfHom = e := rfl
@[simp] lemma toFun_eq_coe (e : S₁ ≃◁ S₂) : e.toFun = e := rfl
@[ext] lemma ext {e₁ e₂ : S₁ ≃◁ S₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h
@[simp, grind =] lemma map_actR (e : S₁ ≃◁ S₂) (x y : S₁) : e (x ◁ y) = e x ◁ e y := e.map_actR'

protected lemma bijective (e : S₁ ≃◁ S₂) : Function.Bijective e := EquivLike.bijective e
protected lemma injective (e : S₁ ≃◁ S₂) : Function.Injective e := EquivLike.injective e
protected lemma surjective (e : S₁ ≃◁ S₂) : Function.Surjective e := EquivLike.surjective e

/-- Reflexive right shelf equivalence. -/
@[refl] def refl (S : Type*) [RightShelf S] : S ≃◁ S := { Equiv.refl S with map_actR' := rfl }
instance instInhabited (S : Type*) [RightShelf S] : Inhabited (S ≃◁ S) := ⟨refl S⟩
@[simp, grind =] lemma refl_apply (x : S₁) : refl S₁ x = x := rfl

/-- Inverse right shelf equivalence. -/
@[symm] def symm (e : S₁ ≃◁ S₂) : S₂ ≃◁ S₁ :=
  { e.toEquiv.symm with
    map_actR' := fun {u v} ↦ e.injective <| by
      change e (e.invFun (u ◁ v)) = e (e.invFun u ◁ e.invFun v)
      rw [e.map_actR]
      exact (e.right_inv (u ◁ v)).trans
        (congrArg₂ RightShelf.actR (e.right_inv u).symm (e.right_inv v).symm) }

@[simp, grind =] lemma symm_apply_apply (e : S₁ ≃◁ S₂) (x : S₁) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x
@[simp, grind =] lemma apply_symm_apply (e : S₁ ≃◁ S₂) (y : S₂) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y
@[simp] lemma coe_toEquiv_symm (e : S₁ ≃◁ S₂) : ⇑(e : S₁ ≃ S₂).symm = e.symm := rfl

/-- Composition of right shelf equivalences in diagram order. -/
@[trans] def trans (e₁ : S₁ ≃◁ S₂) (e₂ : S₂ ≃◁ S₃) : S₁ ≃◁ S₃ :=
  { e₁.toEquiv.trans e₂.toEquiv with map_actR' := by intro x y; simp }

@[simp, grind =] lemma trans_apply (e₁ : S₁ ≃◁ S₂) (e₂ : S₂ ≃◁ S₃) (x : S₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

@[simp, grind =] lemma symm_trans_self (e : S₁ ≃◁ S₂) : e.symm.trans e = refl S₂ := by
  ext x; simp

@[simp, grind =] lemma self_trans_symm (e : S₁ ≃◁ S₂) : e.trans e.symm = refl S₁ := by
  ext x; simp

/-- Upgrade a bijective right shelf homomorphism to a `RightShelfEquiv`. -/
noncomputable def ofBijective (f : S₁ →◁ S₂) (hf : Function.Bijective f) : S₁ ≃◁ S₂ :=
  { Equiv.ofBijective f hf with map_actR' := fun {x y} ↦ by simp [f.map_actR] }

@[simp, grind =] lemma ofBijective_apply (f : S₁ →◁ S₂) (hf : Function.Bijective f) (x : S₁) :
    ofBijective f hf x = f x := by
  exact Equiv.ofBijective_apply f hf x

end Shelf

section AutGroup
variable {S : Type*} [RightShelf S]

/-- Automorphism group structure on `S ≃◁ S` under composition `(e₁ * e₂) x = e₁ (e₂ x)`. -/
instance instGroup : Group (S ≃◁ S) where
  mul e₁ e₂ := e₂.trans e₁
  one := refl S
  inv := symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel := self_trans_symm

@[simp, grind =] lemma one_apply (x : S) : (1 : S ≃◁ S) x = x := rfl
@[simp, grind =] lemma mul_apply (e₁ e₂ : S ≃◁ S) (x : S) : (e₁ * e₂) x = e₁ (e₂ x) := rfl
@[simp, grind =] lemma inv_apply (e : S ≃◁ S) (x : S) : e⁻¹ x = e.symm x := rfl
lemma inv_eq_symm (e : S ≃◁ S) : e⁻¹ = e.symm := rfl

variable (S) in
/-- Faithful group homomorphism embedding `S ≃◁ S` into `Equiv.Perm S`. -/
def toPermHom : (S ≃◁ S) →* Equiv.Perm S where
  toFun e := e.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =] lemma toPermHom_apply (e : S ≃◁ S) (x : S) : toPermHom S e x = e x := rfl

lemma toPermHom_injective : Function.Injective (toPermHom S) :=
  fun _ _ h ↦ ext fun x ↦ Equiv.congr_fun h x

variable (S) in
/-- Monoid homomorphism embedding `S ≃◁ S` into `Function.End S`. -/
def toEndHom : (S ≃◁ S) →* Function.End S where
  toFun e := (e : S → S)
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =] lemma toEndHom_apply (e : S ≃◁ S) (x : S) : toEndHom S e x = e x := rfl

lemma toEndHom_injective : Function.Injective (toEndHom S) :=
  fun _ _ h ↦ ext fun x ↦ congr_fun h x

end AutGroup

section Rack
variable {R₁ R₂ : Type*} [RightRack R₁] [RightRack R₂]

@[simp, grind =] lemma map_invActR (e : R₁ ≃◁ R₂) (x y : R₁) :
    e (x ◁⁻¹ y) = e x ◁⁻¹ e y := by
  rw [← RightRack.right_cancel (e y), ← e.map_actR, RightRack.actR_invActR_eq,
    RightRack.actR_invActR_eq]

end Rack

end RightShelfEquiv

namespace RightRack

section Inner
variable {R : Type*} [RightRack R]

/-- Elementary right inner automorphism $R_x : R \simeq_\triangleleft R$ sending
$y \mapsto y \triangleleft x$. -/
def innerAutR (x : R) : R ≃◁ R where
  toEquiv := actR' x
  map_actR' := RightShelf.self_distribR

lemma innerAutR_def (x : R) :
    innerAutR x = { toEquiv := actR' x, map_actR' := RightShelf.self_distribR } := rfl

@[simp, grind =] lemma innerAutR_apply (x y : R) : innerAutR x y = y ◁ x := rfl

@[simp, grind =] lemma innerAutR_symm_apply (x y : R) : (innerAutR x).symm y = y ◁⁻¹ x := rfl

@[simp] lemma innerAutR_inv_apply (x y : R) : (innerAutR x)⁻¹ y = y ◁⁻¹ x := rfl

/-- Conjugation formula $\alpha R_x \alpha^{-1} = R_{\alpha(x)}$ in `R ≃◁ R`. -/
theorem conj_innerAutR (α : R ≃◁ R) (x : R) :
    α * innerAutR x * α⁻¹ = innerAutR (α x) := by
  ext z
  simp only [RightShelfEquiv.mul_apply, innerAutR_apply, RightShelfEquiv.inv_apply,
    RightShelfEquiv.map_actR, RightShelfEquiv.apply_symm_apply]

/-- Right self-distributivity in `R ≃◁ R`: $R_{x \triangleleft y} = R_y^{-1} R_x R_y$. -/
theorem innerAutR_actR (x y : R) :
    innerAutR (x ◁ y) = innerAutR y * innerAutR x * (innerAutR y)⁻¹ :=
  (conj_innerAutR (innerAutR y) x).symm

end Inner

/-- The right multiplication group
$\mathrm{RMlt}(R, \triangleleft) = \langle R_x \mid x \in R \rangle$. -/
def rmltSubgroup (R : Type*) [RightRack R] : Subgroup (R ≃◁ R) :=
  Subgroup.closure (Set.range innerAutR)

lemma rmltSubgroup_def (R : Type*) [RightRack R] :
    rmltSubgroup R = Subgroup.closure (Set.range innerAutR) := rfl

theorem innerAutR_mem_rmltSubgroup {R : Type*} [RightRack R] (x : R) :
    innerAutR x ∈ rmltSubgroup R :=
  Subgroup.subset_closure ⟨x, rfl⟩

/-- $\mathrm{RMlt}(R, \triangleleft)$ is a normal subgroup of $\mathrm{Aut}(R, \triangleleft)$. -/
instance rmltSubgroup_normal (R : Type*) [RightRack R] : (rmltSubgroup R).Normal where
  conj_mem g hg α := by
    induction hg using Subgroup.closure_induction with
    | mem u hu =>
      obtain ⟨x, rfl⟩ := hu
      rw [conj_innerAutR]
      exact innerAutR_mem_rmltSubgroup _
    | one => simp
    | mul u v _ _ ihu ihv =>
      have hmul : α * (u * v) * α⁻¹ = (α * u * α⁻¹) * (α * v * α⁻¹) := by
        simp only [mul_assoc, inv_mul_cancel_left]
      exact hmul ▸ Subgroup.mul_mem _ ihu ihv
    | inv u _ ihu =>
      have hinv : α * u⁻¹ * α⁻¹ = (α * u * α⁻¹)⁻¹ := by
        simp only [mul_inv_rev, inv_inv, mul_assoc]
      exact hinv ▸ Subgroup.inv_mem _ ihu

variable {R : Type*} [RightRack R]

/-- Commuting with `RMlt(R)` in `Function.End R` is equivalent to commuting with all $R_x$. -/
theorem mem_centralizer_rmlt_end_iff (κ : Function.End R) :
    κ ∈ Set.centralizer (Set.range fun g : rmltSubgroup R ↦ RightShelfEquiv.toEndHom R g.1) ↔
      ∀ x : R, κ ∘ (fun y ↦ y ◁ x) = (fun y ↦ y ◁ x) ∘ κ := by
  constructor
  · intro h x
    funext y
    exact congrFun (h _ ⟨⟨innerAutR x, innerAutR_mem_rmltSubgroup x⟩, rfl⟩).symm y
  · intro h _ ⟨⟨g, hg⟩, hg_eq⟩
    subst hg_eq
    change RightShelfEquiv.toEndHom R g * κ = κ * RightShelfEquiv.toEndHom R g
    induction hg using Subgroup.closure_induction with
    | mem u hu =>
      obtain ⟨x, rfl⟩ := hu
      funext y
      exact congrFun (h x).symm y
    | one =>
      rw [map_one, one_mul, mul_one]
    | mul u v _ _ ihu ihv =>
      have hu : RightShelfEquiv.toEndHom R u * κ = κ * RightShelfEquiv.toEndHom R u := ihu
      have hv : RightShelfEquiv.toEndHom R v * κ = κ * RightShelfEquiv.toEndHom R v := ihv
      rw [map_mul, mul_assoc, hv, ← mul_assoc, hu, mul_assoc]
    | inv u _ ihu =>
      have hu : RightShelfEquiv.toEndHom R u * κ = κ * RightShelfEquiv.toEndHom R u := ihu
      have h1 : RightShelfEquiv.toEndHom R u⁻¹ * RightShelfEquiv.toEndHom R u = 1 := by
        rw [← map_mul, inv_mul_cancel, map_one]
      have h2 : RightShelfEquiv.toEndHom R u * RightShelfEquiv.toEndHom R u⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel, map_one]
      calc RightShelfEquiv.toEndHom R u⁻¹ * κ
          = RightShelfEquiv.toEndHom R u⁻¹ * (κ * 1) := by rw [mul_one]
        _ = RightShelfEquiv.toEndHom R u⁻¹ *
              (κ * (RightShelfEquiv.toEndHom R u * RightShelfEquiv.toEndHom R u⁻¹)) := by rw [h2]
        _ = RightShelfEquiv.toEndHom R u⁻¹ *
              ((κ * RightShelfEquiv.toEndHom R u) * RightShelfEquiv.toEndHom R u⁻¹) := by
            rw [mul_assoc]
        _ = RightShelfEquiv.toEndHom R u⁻¹ *
              ((RightShelfEquiv.toEndHom R u * κ) * RightShelfEquiv.toEndHom R u⁻¹) := by rw [← hu]
        _ = (RightShelfEquiv.toEndHom R u⁻¹ * RightShelfEquiv.toEndHom R u) *
              (κ * RightShelfEquiv.toEndHom R u⁻¹) := by simp only [mul_assoc]
        _ = κ * RightShelfEquiv.toEndHom R u⁻¹ := by rw [h1, one_mul]

/-- Commuting with `RMlt(R)` in `Equiv.Perm R` is equivalent to commuting with all $R_x$. -/
theorem mem_centralizer_rmlt_perm_iff (κ : Equiv.Perm R) :
    κ ∈ Set.centralizer (Set.range fun g : rmltSubgroup R ↦ RightShelfEquiv.toPermHom R g.1) ↔
      ∀ x : R, (κ : R → R) ∘ (fun y ↦ y ◁ x) = (fun y ↦ y ◁ x) ∘ κ := by
  constructor
  · intro h x
    funext y
    exact Equiv.Perm.congr_fun
      (h _ ⟨⟨innerAutR x, innerAutR_mem_rmltSubgroup x⟩, rfl⟩).symm y
  · intro h _ ⟨⟨g, hg⟩, hg_eq⟩
    subst hg_eq
    change RightShelfEquiv.toPermHom R g * κ = κ * RightShelfEquiv.toPermHom R g
    induction hg using Subgroup.closure_induction with
    | mem u hu =>
      obtain ⟨x, rfl⟩ := hu
      exact Equiv.Perm.ext fun y ↦ (congrFun (h x) y).symm
    | one =>
      rw [map_one, one_mul, mul_one]
    | mul u v _ _ ihu ihv =>
      have hu : RightShelfEquiv.toPermHom R u * κ = κ * RightShelfEquiv.toPermHom R u := ihu
      have hv : RightShelfEquiv.toPermHom R v * κ = κ * RightShelfEquiv.toPermHom R v := ihv
      rw [map_mul, mul_assoc, hv, ← mul_assoc, hu, mul_assoc]
    | inv u _ ihu =>
      have hu : RightShelfEquiv.toPermHom R u * κ = κ * RightShelfEquiv.toPermHom R u := ihu
      rw [map_inv]
      calc (RightShelfEquiv.toPermHom R u)⁻¹ * κ
          = (RightShelfEquiv.toPermHom R u)⁻¹ * (κ * RightShelfEquiv.toPermHom R u) *
              (RightShelfEquiv.toPermHom R u)⁻¹ := by
            simp only [mul_assoc, mul_inv_cancel, mul_one]
        _ = (RightShelfEquiv.toPermHom R u)⁻¹ * (RightShelfEquiv.toPermHom R u * κ) *
              (RightShelfEquiv.toPermHom R u)⁻¹ := by rw [hu]
        _ = κ * (RightShelfEquiv.toPermHom R u)⁻¹ := by
            simp only [← mul_assoc, inv_mul_cancel, one_mul]

end RightRack

/-- A bijective anti-homomorphism $F : (S_1, \triangleright) \simeq (S_2, \triangleleft)$ satisfying
$F(x \triangleright y) = F(y) \triangleleft F(x)$. -/
structure ShelfAntiEquiv (S₁ S₂ : Type*) [Shelf S₁] [RightShelf S₂] extends S₁ ≃ S₂ where
  /-- Anti-preservation of the shelf operations. -/
  map_act_anti' : ∀ {x y : S₁}, toFun (x ◃ y) = toFun y ◁ toFun x

namespace ShelfAntiEquiv
variable {S₁ S₂ : Type*} [Shelf S₁] [RightShelf S₂]

instance instEquivLike : EquivLike (ShelfAntiEquiv S₁ S₂) S₁ S₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

@[simp] lemma toEquiv_eq_coe (e : ShelfAntiEquiv S₁ S₂) : e.toEquiv = e := rfl
@[simp] lemma coe_toEquiv (e : ShelfAntiEquiv S₁ S₂) : ⇑(e : S₁ ≃ S₂) = e := rfl
@[simp] lemma toFun_eq_coe (e : ShelfAntiEquiv S₁ S₂) : e.toFun = e := rfl
@[ext] lemma ext {e₁ e₂ : ShelfAntiEquiv S₁ S₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] lemma map_act_anti (e : ShelfAntiEquiv S₁ S₂) (x y : S₁) :
    e (x ◃ y) = e y ◁ e x := e.map_act_anti'

@[grind =] lemma symm_apply_apply (e : ShelfAntiEquiv S₁ S₂) (x : S₁) :
    e.toEquiv.symm (e x) = x := e.toEquiv.symm_apply_apply x

@[grind =] lemma apply_symm_apply (e : ShelfAntiEquiv S₁ S₂) (y : S₂) :
    e (e.toEquiv.symm y) = y := e.toEquiv.apply_symm_apply y

@[grind =] lemma symm_map_actR_anti (e : ShelfAntiEquiv S₁ S₂) (u v : S₂) :
    e.toEquiv.symm (u ◁ v) = e.toEquiv.symm v ◃ e.toEquiv.symm u := by
  apply EquivLike.injective e
  rw [apply_symm_apply, map_act_anti, apply_symm_apply, apply_symm_apply]

end ShelfAntiEquiv

end RightShelves

/-! ### Solutions Associated to Left and Right Shelves -/

section ShelfSolutions

/-- Solution $r_\triangleright(x, y) = (y, y \triangleright x)$ associated to a left shelf
$(S, \triangleright)$. -/
def leftShelfSol (S : Type*) [Shelf S] (p : S × S) : S × S :=
  (p.2, p.2 ◃ p.1)

lemma leftShelfSol_def (S : Type*) [Shelf S] (p : S × S) :
    leftShelfSol S p = (p.2, p.2 ◃ p.1) := rfl

@[simp, grind =] lemma leftShelfSol_apply (S : Type*) [Shelf S] (x y : S) :
    leftShelfSol S (x, y) = (y, y ◃ x) := rfl

@[grind =] lemma ybeLeft_leftShelfSol (S : Type*) [Shelf S] (x y : S) :
    ybeLeft (leftShelfSol S) x y = y := rfl

@[grind =] lemma ybeRight_leftShelfSol (S : Type*) [Shelf S] (y x : S) :
    ybeRight (leftShelfSol S) y x = y ◃ x := rfl

/-- The map $r_\triangleright$ associated to a left shelf is a left non-degenerate YBE solution. -/
theorem isLeftNondegenerateYBESolution_leftShelfSol (S : Type*) [Shelf S] :
    IsLeftNondegenerateYBESolution (leftShelfSol S) := by
  refine ⟨(isYBESolution_iff_y1_y2_y3 _).mpr ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun x y z ↦ ?_⟩,
    fun _ ↦ Function.bijective_id⟩
  simp only [ybeRight_leftShelfSol, ybeLeft_leftShelfSol]
  exact Shelf.self_distrib

/-- For a left shelf $S$, $r_\triangleright$ is non-degenerate iff every left multiplication $L_x$
is bijective. -/
theorem isNondegenerateYBESolution_leftShelfSol_iff (S : Type*) [Shelf S] :
    IsNondegenerateYBESolution (leftShelfSol S) ↔ ∀ x : S, Function.Bijective (leftMul x) := by
  have hl : IsLeftNondegenerateYBESolution (leftShelfSol S) :=
    isLeftNondegenerateYBESolution_leftShelfSol S
  refine ⟨fun h ↦ h.2.2, fun h ↦ ⟨hl.1, hl.2, h⟩⟩

/-- For a left rack $R$, $r_\triangleright$ is bijective with inverse
$(y, x) \mapsto (y \triangleright^{-1} x, y)$. -/
theorem bijective_leftShelfSol (R : Type*) [Rack R] : Function.Bijective (leftShelfSol R) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun p ↦ (p.1 ◃⁻¹ p.2, p.1), ?_, ?_⟩
  · intro ⟨x, y⟩; simp
  · intro ⟨y, x⟩; simp

/-- For a left rack $R$, $r_\triangleright$ is a non-degenerate YBE solution. -/
theorem isNondegenerateYBESolution_leftShelfSol (R : Type*) [Rack R] :
    IsNondegenerateYBESolution (leftShelfSol R) :=
  (isNondegenerateYBESolution_leftShelfSol_iff R).mpr fun x ↦ (Rack.act' x).bijective

/-- Solution $r_\triangleleft(x, y) = (y \triangleleft x, x)$ associated to a right shelf
$(S, \triangleleft)$. -/
def rightShelfSol (S : Type*) [RightShelf S] (p : S × S) : S × S :=
  (p.2 ◁ p.1, p.1)

lemma rightShelfSol_def (S : Type*) [RightShelf S] (p : S × S) :
    rightShelfSol S p = (p.2 ◁ p.1, p.1) := rfl

@[simp, grind =] lemma rightShelfSol_apply (S : Type*) [RightShelf S] (x y : S) :
    rightShelfSol S (x, y) = (y ◁ x, x) := rfl

@[grind =] lemma ybeLeft_rightShelfSol (S : Type*) [RightShelf S] (x y : S) :
    ybeLeft (rightShelfSol S) x y = y ◁ x := rfl

@[grind =] lemma ybeRight_rightShelfSol (S : Type*) [RightShelf S] (y x : S) :
    ybeRight (rightShelfSol S) y x = x := rfl

/-- The map $r_\triangleleft$ associated to a right shelf is a right non-degenerate YBE solution. -/
theorem isRightNondegenerateYBESolution_rightShelfSol (S : Type*) [RightShelf S] :
    IsRightNondegenerateYBESolution (rightShelfSol S) := by
  refine ⟨(isYBESolution_iff_y1_y2_y3 _).mpr ⟨fun x y z ↦ ?_, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩,
    fun _ ↦ Function.bijective_id⟩
  simp only [ybeLeft_rightShelfSol, ybeRight_rightShelfSol]
  exact RightShelf.self_distribR

/-- For a right shelf $S$, $r_\triangleleft$ is non-degenerate iff every right multiplication $R_x$
is bijective. -/
theorem isNondegenerateYBESolution_rightShelfSol_iff (S : Type*) [RightShelf S] :
    IsNondegenerateYBESolution (rightShelfSol S) ↔ ∀ x : S, Function.Bijective (rightMul x) := by
  have hr : IsRightNondegenerateYBESolution (rightShelfSol S) :=
    isRightNondegenerateYBESolution_rightShelfSol S
  refine ⟨fun h ↦ h.2.1, fun h ↦ ⟨hr.1, h, hr.2⟩⟩

/-- For a right rack $R$, $r_\triangleleft$ is bijective with inverse
$(y, x) \mapsto (x, y \triangleleft^{-1} x)$. -/
theorem bijective_rightShelfSol (R : Type*) [RightRack R] :
    Function.Bijective (rightShelfSol R) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun p ↦ (p.2, p.1 ◁⁻¹ p.2), ?_, ?_⟩
  · intro ⟨x, y⟩; simp
  · intro ⟨y, x⟩; simp

/-- For a right rack $R$, $r_\triangleleft$ is a non-degenerate YBE solution. -/
theorem isNondegenerateYBESolution_rightShelfSol (R : Type*) [RightRack R] :
    IsNondegenerateYBESolution (rightShelfSol R) :=
  (isNondegenerateYBESolution_rightShelfSol_iff R).mpr fun x ↦ (RightRack.actR' x).bijective

end ShelfSolutions

end Papers.arxiv_2405_19105
