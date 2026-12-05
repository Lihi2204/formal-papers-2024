module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley G. Lautenschlaeger, Thaísa
   Tamusiunas, "Globalization of Partial Actions of Ordered Groupoids on Rings",
   arXiv:2402.16758, https://arxiv.org/abs/2402.16758. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16758.Defs
public import Mathlib.CategoryTheory.Category.Basic

/-!
# Modules and Morita Contexts over Idempotent Rings

Core definitions for the García–Simón Morita theory of idempotent rings used in Subsection 5.1
of Lautenschlaeger and Tamusiunas (`arXiv:2402.16758`):
- Left modules over a possibly non-unital ring (`NonUnitalModule`), unital modules
  (`IsUnitalLeftMod`), torsion-free modules (`IsTorsionFreeLeftMod`), `R`-linear maps
  (`NonUnitalLinearMap`), and the category `UnitalTorsionFreeMod R`.
- Morita contexts `(R, R', M, M', φ, φ')` over idempotent rings (`IdempotentMoritaContext`) and
  Morita equivalence (`IdempotentMoritaEquiv`).

## Main declarations
- `Papers.arxiv_2402_16758.NonUnitalModule`
- `Papers.arxiv_2402_16758.IsUnitalLeftMod`, `Papers.arxiv_2402_16758.IsTorsionFreeLeftMod`
- `Papers.arxiv_2402_16758.NonUnitalLinearMap`, `Papers.arxiv_2402_16758.UnitalTorsionFreeMod`
- `Papers.arxiv_2402_16758.IdempotentMoritaContext`,
  `Papers.arxiv_2402_16758.IdempotentMoritaEquiv`

## Source correspondence
- `main.tex` (`arXiv:2402.16758`):
  - Subsection 5.1 (lines 704–714): `IsUnitalLeftMod`, `IsTorsionFreeLeftMod`,
    `UnitalTorsionFreeMod`, `IdempotentMoritaContext`, `IdempotentMoritaEquiv`.

## Formalization Notes
None in these foundational definitions.
-/

public section

namespace Papers.arxiv_2402_16758

open CategoryTheory

universe u u' v w₁ w₂

/-! ### 1. Modules over Non-Unital Rings -/

/-- Left module over a possibly non-unital associative ring `R`. -/
class NonUnitalModule (R : Type u) [NonUnitalRing R] (M : Type v) [AddCommGroup M] extends
    SMul R M, IsScalarTower R R M where
  /-- Scalar multiplication distributes over addition in the module. -/
  smul_add : ∀ (r : R) (m₁ m₂ : M), r • (m₁ + m₂) = r • m₁ + r • m₂
  /-- Scalar multiplication distributes over addition in the ring. -/
  add_smul : ∀ (r₁ r₂ : R) (m : M), (r₁ + r₂) • m = r₁ • m + r₂ • m

namespace NonUnitalModule

section Basic

variable {R : Type u} [NonUnitalRing R] {M : Type v} [AddCommGroup M] [NonUnitalModule R M]

@[simp] lemma smul_zero (r : R) : r • (0 : M) = 0 :=
  left_eq_add.mp (by simpa only [add_zero] using smul_add r (0 : M) 0)

@[simp] lemma zero_smul (m : M) : (0 : R) • m = 0 :=
  left_eq_add.mp (by simpa only [zero_add] using add_smul (0 : R) 0 m)

@[simp] lemma smul_neg (r : R) (m : M) : r • (-m) = -(r • m) :=
  eq_neg_of_add_eq_zero_left (by rw [← smul_add, neg_add_cancel, smul_zero])

@[simp] lemma neg_smul (r : R) (m : M) : (-r) • m = -(r • m) :=
  eq_neg_of_add_eq_zero_left (by rw [← add_smul, neg_add_cancel, zero_smul])

lemma smul_sub (r : R) (m₁ m₂ : M) : r • (m₁ - m₂) = r • m₁ - r • m₂ := by
  rw [sub_eq_add_neg, smul_add, smul_neg, sub_eq_add_neg]

lemma sub_smul (r₁ r₂ : R) (m : M) : (r₁ - r₂) • m = r₁ • m - r₂ • m := by
  rw [sub_eq_add_neg, add_smul, neg_smul, sub_eq_add_neg]

lemma mul_smul (r₁ r₂ : R) (m : M) : (r₁ * r₂) • m = r₁ • (r₂ • m) :=
  smul_assoc r₁ r₂ m

lemma smul_zsmul (r : R) (n : ℤ) (m : M) : r • (n • m) = n • (r • m) := by
  induction n using Int.induction_on with
  | zero => simp only [zero_zsmul, smul_zero]
  | succ k ih => rw [add_zsmul, one_zsmul, smul_add, ih, add_zsmul, one_zsmul]
  | pred k ih =>
    rw [sub_eq_add_neg, add_zsmul, neg_one_zsmul, smul_add, smul_neg, ih,
      add_zsmul, neg_one_zsmul]

lemma zsmul_smul (n : ℤ) (r : R) (m : M) : (n • r) • m = n • (r • m) := by
  induction n using Int.induction_on with
  | zero => simp only [zero_zsmul, zero_smul]
  | succ k ih => rw [add_zsmul, one_zsmul, add_smul, ih, add_zsmul, one_zsmul]
  | pred k ih =>
    rw [sub_eq_add_neg, add_zsmul, neg_one_zsmul, add_smul, neg_smul, ih,
      add_zsmul, neg_one_zsmul]

/-- Left multiplication by `r : R` as a `ℤ`-linear endomorphism of `M`. -/
@[expose] def lsmulInt (r : R) : M →ₗ[ℤ] M where
  toFun m := r • m
  map_add' m₁ m₂ := smul_add r m₁ m₂
  map_smul' n m := by simp only [RingHom.id_apply]; exact smul_zsmul r n m

@[simp] lemma lsmulInt_apply (r : R) (m : M) : lsmulInt r m = r • m := rfl

end Basic

/-- Every `NonUnitalRing R` is a left `NonUnitalModule` over itself. -/
instance selfLeft (R : Type u) [NonUnitalRing R] : NonUnitalModule R R where
  smul r x := r * x
  smul_assoc := mul_assoc
  smul_add := mul_add
  add_smul := add_mul

/-- Every `NonUnitalRing R` is a right `NonUnitalModule` (via `Rᵐᵒᵖ`) over itself. -/
instance selfRight (R : Type u) [NonUnitalRing R] : NonUnitalModule Rᵐᵒᵖ R where
  smul r x := x * MulOpposite.unop r
  smul_assoc r₁ r₂ x := (mul_assoc x (MulOpposite.unop r₂) (MulOpposite.unop r₁)).symm
  smul_add r x₁ x₂ := add_mul x₁ x₂ (MulOpposite.unop r)
  add_smul r₁ r₂ x := mul_add x (MulOpposite.unop r₁) (MulOpposite.unop r₂)

instance selfBimodule (R : Type u) [NonUnitalRing R] : SMulCommClass R Rᵐᵒᵖ R where
  smul_comm r₁ r₂ x := (mul_assoc r₁ x (MulOpposite.unop r₂)).symm

/-- Submodule structure on an `R`-invariant `AddSubgroup`. -/
@[expose, instance_reducible] def subgroupModule {R : Type u} [NonUnitalRing R]
    {M : Type v} [AddCommGroup M] [NonUnitalModule R M] (N : AddSubgroup M)
    (hN : ∀ (r : R) {m : M}, m ∈ N → r • m ∈ N) : NonUnitalModule R N where
  smul r x := ⟨r • x.1, hN r x.2⟩
  smul_assoc r₁ r₂ x := Subtype.ext (smul_assoc r₁ r₂ x.1)
  smul_add r x₁ x₂ := Subtype.ext (smul_add r x₁.1 x₂.1)
  add_smul r₁ r₂ x := Subtype.ext (add_smul r₁ r₂ x.1)

/-- Quotient module structure on `M ⧸ N` for an `R`-invariant `AddSubgroup N`. -/
@[expose, instance_reducible] def quotientModule {R : Type u} [NonUnitalRing R]
    {M : Type v} [AddCommGroup M] [NonUnitalModule R M] (N : AddSubgroup M)
    (hN : ∀ (r : R) {m : M}, m ∈ N → r • m ∈ N) : NonUnitalModule R (M ⧸ N) where
  smul r := QuotientAddGroup.lift N ((QuotientAddGroup.mk' N).comp (lsmulInt r).toAddMonoidHom)
    fun m hm ↦ (QuotientAddGroup.eq_zero_iff _).mpr (hN r hm)
  smul_assoc r₁ r₂ z := by
    obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact congrArg QuotientAddGroup.mk (smul_assoc r₁ r₂ m)
  smul_add r z₁ z₂ := by
    obtain ⟨m₁, rfl⟩ := QuotientAddGroup.mk_surjective z₁
    obtain ⟨m₂, rfl⟩ := QuotientAddGroup.mk_surjective z₂
    exact congrArg QuotientAddGroup.mk (smul_add r m₁ m₂)
  add_smul r₁ r₂ z := by
    obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact congrArg QuotientAddGroup.mk (add_smul r₁ r₂ m)

/-- Universe-lifted `NonUnitalModule` structure on `ULift M`. -/
instance uliftModule {R : Type u} [NonUnitalRing R]
    {M : Type v} [AddCommGroup M] [NonUnitalModule R M] :
    NonUnitalModule R (ULift.{w₁} M) where
  smul r x := ULift.up (r • x.down)
  smul_assoc r₁ r₂ x := congrArg ULift.up (smul_assoc r₁ r₂ x.down)
  smul_add r x₁ x₂ := congrArg ULift.up (smul_add r x₁.down x₂.down)
  add_smul r₁ r₂ x := congrArg ULift.up (add_smul r₁ r₂ x.down)

instance uliftSMulComm {R : Type u} [NonUnitalRing R] {S : Type u'} [NonUnitalRing S]
    {M : Type v} [AddCommGroup M] [NonUnitalModule R M] [NonUnitalModule S M]
    [SMulCommClass R S M] : SMulCommClass R S (ULift.{w₁} M) where
  smul_comm r s x := congrArg ULift.up (smul_comm r s x.down)

end NonUnitalModule

/-! ### 2. Unital & Torsion-Free Left Modules and `UnitalTorsionFreeMod R` -/

/-- A left `R`-module `M` is *unital* if $RM = M$. -/
@[expose] def IsUnitalLeftMod (R : Type u) [NonUnitalRing R] (M : Type v) [AddCommGroup M]
    [NonUnitalModule R M] : Prop :=
  AddSubgroup.closure {m : M | ∃ (r : R) (x : M), m = r • x} = ⊤

/-- A left `R`-module `M` is *torsion-free* if $Rm = 0 \implies m = 0$. -/
@[expose] def IsTorsionFreeLeftMod (R : Type u) [NonUnitalRing R] (M : Type v) [AddCommGroup M]
    [NonUnitalModule R M] : Prop :=
  ∀ m : M, (∀ r : R, r • m = 0) → m = 0

/-- `R`-linear map between left `NonUnitalModule`s. -/
structure NonUnitalLinearMap (R : Type u) [NonUnitalRing R]
    (M : Type v) [AddCommGroup M] [NonUnitalModule R M]
    (N : Type w₁) [AddCommGroup N] [NonUnitalModule R N] extends M →+ N where
  /-- Compatibility with the left `R`-action. -/
  map_smul' : ∀ (r : R) (m : M), toFun (r • m) = r • toFun m

namespace NonUnitalLinearMap

section Basic

variable {R : Type u} [NonUnitalRing R]
  {M : Type v} [AddCommGroup M] [NonUnitalModule R M]
  {N : Type w₁} [AddCommGroup N] [NonUnitalModule R N]
  {P : Type w₂} [AddCommGroup P] [NonUnitalModule R P]

instance : CoeFun (NonUnitalLinearMap R M N) fun _ ↦ M → N where
  coe f := f.toFun

@[ext] lemma ext {f g : NonUnitalLinearMap R M N} (h : ∀ m : M, f m = g m) : f = g := by
  cases f; cases g; congr 1; exact AddMonoidHom.ext h

@[simp] lemma map_zero (f : NonUnitalLinearMap R M N) : f 0 = 0 := f.map_zero'
@[simp] lemma map_add (f : NonUnitalLinearMap R M N) (x y : M) : f (x + y) = f x + f y :=
  f.map_add' x y
@[simp] lemma map_neg (f : NonUnitalLinearMap R M N) (x : M) : f (-x) = -f x :=
  f.toAddMonoidHom.map_neg x
@[simp] lemma map_sub (f : NonUnitalLinearMap R M N) (x y : M) : f (x - y) = f x - f y :=
  f.toAddMonoidHom.map_sub x y
@[simp] lemma map_smul (f : NonUnitalLinearMap R M N) (r : R) (m : M) : f (r • m) = r • f m :=
  f.map_smul' r m

/-- Composition of `R`-linear maps. -/
@[expose] def comp (g : NonUnitalLinearMap R N P) (f : NonUnitalLinearMap R M N) :
    NonUnitalLinearMap R M P where
  toAddMonoidHom := g.toAddMonoidHom.comp f.toAddMonoidHom
  map_smul' r m := by
    change g (f (r • m)) = r • g (f m)
    rw [f.map_smul, g.map_smul]

end Basic

/-- Identity `R`-linear map. -/
@[expose] def id {R : Type u} [NonUnitalRing R] (M : Type v) [AddCommGroup M]
    [NonUnitalModule R M] : NonUnitalLinearMap R M M where
  toAddMonoidHom := AddMonoidHom.id M
  map_smul' _ _ := rfl

end NonUnitalLinearMap

/-- Object in the category $R\text{-mod}$ of unital left torsion-free `R`-modules. -/
structure UnitalTorsionFreeMod (R : Type u) [NonUnitalRing R] where
  /-- Underlying additive group. -/
  carrier : Type v
  /-- Additive group instance. -/
  [addCommGroup : AddCommGroup carrier]
  /-- Left `R`-module instance. -/
  [module : NonUnitalModule R carrier]
  /-- Unitality $RM = M$. -/
  isUnital : IsUnitalLeftMod R carrier
  /-- Torsion-freeness $Rm = 0 \implies m = 0$. -/
  isTorsionFree : IsTorsionFreeLeftMod R carrier

instance {R : Type u} [NonUnitalRing R] (X : UnitalTorsionFreeMod.{u, v} R) :
    AddCommGroup X.carrier := X.addCommGroup

instance {R : Type u} [NonUnitalRing R] (X : UnitalTorsionFreeMod.{u, v} R) :
    NonUnitalModule R X.carrier := X.module

instance {R : Type u} [NonUnitalRing R] : Category (UnitalTorsionFreeMod.{u, v} R) where
  Hom X Y := NonUnitalLinearMap R X.carrier Y.carrier
  id X := NonUnitalLinearMap.id X.carrier
  comp f g := NonUnitalLinearMap.comp g f
  id_comp _ := NonUnitalLinearMap.ext fun _ ↦ rfl
  comp_id _ := NonUnitalLinearMap.ext fun _ ↦ rfl
  assoc _ _ _ := NonUnitalLinearMap.ext fun _ ↦ rfl

/-! ### 3. Morita Contexts for Idempotent Rings -/

/-- A Morita context $(R, R', M, M', \varphi, \varphi')$ over idempotent rings $R, R'$. -/
structure IdempotentMoritaContext (R : Type u) [NonUnitalRing R]
    (R' : Type u') [NonUnitalRing R'] where
  /-- $R$ is an idempotent ring ($R^2 = R$). -/
  idemR : PartialGroupoidAction.IsIdempotentRing R
  /-- $R'$ is an idempotent ring ($R'^2 = R'$). -/
  idemR' : PartialGroupoidAction.IsIdempotentRing R'
  /-- $(R, R')$-bimodule $M$. -/
  M : Type w₁
  /-- $(R', R)$-bimodule $M'$. -/
  M' : Type w₂
  /-- Additive group instance on $M$. -/
  [addCommGroupM : AddCommGroup M]
  /-- Additive group instance on $M'$. -/
  [addCommGroupM' : AddCommGroup M']
  /-- Left $R$-module structure on $M$. -/
  [modRM : NonUnitalModule R M]
  /-- Right $R'$-module structure on $M$. -/
  [modR'M : NonUnitalModule R'ᵐᵒᵖ M]
  /-- $(R, R')$-bimodule compatibility on $M$. -/
  [bimodM : SMulCommClass R R'ᵐᵒᵖ M]
  /-- Left $R'$-module structure on $M'$. -/
  [modR'M' : NonUnitalModule R' M']
  /-- Right $R$-module structure on $M'$. -/
  [modRM' : NonUnitalModule Rᵐᵒᵖ M']
  /-- $(R', R)$-bimodule compatibility on $M'$. -/
  [bimodM' : SMulCommClass R' Rᵐᵒᵖ M']
  /-- Biadditive pairing $\varphi : M \times M' \to R$. -/
  φ : M →+ M' →+ R
  /-- Biadditive pairing $\varphi' : M' \times M \to R'$. -/
  φ' : M' →+ M →+ R'
  /-- Left $R$-linearity of $\varphi$. -/
  φ_smul_left : ∀ (r : R) (x : M) (x' : M'), φ (r • x) x' = r * φ x x'
  /-- Right $R$-linearity of $\varphi$. -/
  φ_smul_right : ∀ (x : M) (x' : M') (r : R), φ x (MulOpposite.op r • x') = φ x x' * r
  /-- $R'$-balancing of $\varphi$. -/
  φ_balanced : ∀ (x : M) (r' : R') (x' : M'), φ (MulOpposite.op r' • x) x' = φ x (r' • x')
  /-- Left $R'$-linearity of $\varphi'$. -/
  φ'_smul_left : ∀ (r' : R') (x' : M') (x : M), φ' (r' • x') x = r' * φ' x' x
  /-- Right $R'$-linearity of $\varphi'$. -/
  φ'_smul_right : ∀ (x' : M') (x : M) (r' : R'), φ' x' (MulOpposite.op r' • x) = φ' x' x * r'
  /-- $R$-balancing of $\varphi'$. -/
  φ'_balanced : ∀ (x' : M') (r : R) (x : M), φ' (MulOpposite.op r • x') x = φ' x' (r • x)
  /-- Morita associativity (i): $\varphi(x, x') y = x \varphi'(x', y)$. -/
  assoc_one : ∀ (x y : M) (x' : M'), φ x x' • y = MulOpposite.op (φ' x' y) • x
  /-- Morita associativity (ii): $\varphi'(x', x) y' = x' \varphi(x, y')$. -/
  assoc_two : ∀ (x' y' : M') (x : M), φ' x' x • y' = MulOpposite.op (φ x y') • x'

instance {R : Type u} [NonUnitalRing R] {R' : Type u'} [NonUnitalRing R']
    (ctx : IdempotentMoritaContext.{u, u', w₁, w₂} R R') : AddCommGroup ctx.M :=
  ctx.addCommGroupM

instance {R : Type u} [NonUnitalRing R] {R' : Type u'} [NonUnitalRing R']
    (ctx : IdempotentMoritaContext.{u, u', w₁, w₂} R R') : AddCommGroup ctx.M' :=
  ctx.addCommGroupM'

instance {R : Type u} [NonUnitalRing R] {R' : Type u'} [NonUnitalRing R']
    (ctx : IdempotentMoritaContext.{u, u', w₁, w₂} R R') : NonUnitalModule R ctx.M :=
  ctx.modRM

instance {R : Type u} [NonUnitalRing R] {R' : Type u'} [NonUnitalRing R']
    (ctx : IdempotentMoritaContext.{u, u', w₁, w₂} R R') : NonUnitalModule R'ᵐᵒᵖ ctx.M :=
  ctx.modR'M

instance {R : Type u} [NonUnitalRing R] {R' : Type u'} [NonUnitalRing R']
    (ctx : IdempotentMoritaContext.{u, u', w₁, w₂} R R') : SMulCommClass R R'ᵐᵒᵖ ctx.M :=
  ctx.bimodM

instance {R : Type u} [NonUnitalRing R] {R' : Type u'} [NonUnitalRing R']
    (ctx : IdempotentMoritaContext.{u, u', w₁, w₂} R R') : NonUnitalModule R' ctx.M' :=
  ctx.modR'M'

instance {R : Type u} [NonUnitalRing R] {R' : Type u'} [NonUnitalRing R']
    (ctx : IdempotentMoritaContext.{u, u', w₁, w₂} R R') : NonUnitalModule Rᵐᵒᵖ ctx.M' :=
  ctx.modRM'

instance {R : Type u} [NonUnitalRing R] {R' : Type u'} [NonUnitalRing R']
    (ctx : IdempotentMoritaContext.{u, u', w₁, w₂} R R') : SMulCommClass R' Rᵐᵒᵖ ctx.M' :=
  ctx.bimodM'

namespace IdempotentMoritaContext

variable {R : Type u} [NonUnitalRing R] {R' : Type u'} [NonUnitalRing R']

/-- A Morita context is *unital* if $_R M$, $M_{R'}$, $_{R'} M'$, and $M'_R$ are unital modules. -/
@[expose] def IsUnital (ctx : IdempotentMoritaContext.{u, u', w₁, w₂} R R') : Prop :=
  IsUnitalLeftMod R ctx.M ∧ IsUnitalLeftMod R'ᵐᵒᵖ ctx.M ∧
    IsUnitalLeftMod R' ctx.M' ∧ IsUnitalLeftMod Rᵐᵒᵖ ctx.M'

/-- A Morita context is *surjective* if $\varphi$ and $\varphi'$ span $R$ and $R'$ additively. -/
@[expose] def IsSurjective (ctx : IdempotentMoritaContext.{u, u', w₁, w₂} R R') : Prop :=
  AddSubgroup.closure (Set.range (Function.uncurry fun x x' ↦ ctx.φ x x')) = ⊤ ∧
    AddSubgroup.closure (Set.range (Function.uncurry fun x' x ↦ ctx.φ' x' x)) = ⊤

/-- Dual Morita context obtained by swapping $(R, M, \varphi)$ and $(R', M', \varphi')$. -/
@[expose] def symm (ctx : IdempotentMoritaContext.{u, u', w₁, w₂} R R') :
    IdempotentMoritaContext.{u', u, w₂, w₁} R' R where
  idemR := ctx.idemR'
  idemR' := ctx.idemR
  M := ctx.M'
  M' := ctx.M
  φ := ctx.φ'
  φ' := ctx.φ
  φ_smul_left := ctx.φ'_smul_left
  φ_smul_right := ctx.φ'_smul_right
  φ_balanced := ctx.φ'_balanced
  φ'_smul_left := ctx.φ_smul_left
  φ'_smul_right := ctx.φ_smul_right
  φ'_balanced := ctx.φ_balanced
  assoc_one := ctx.assoc_two
  assoc_two := ctx.assoc_one

end IdempotentMoritaContext

/-- Two idempotent rings $R, R'$ are *Morita equivalent* if there exists a unital, surjective
Morita context between them. -/
@[expose] def IdempotentMoritaEquiv (R : Type u) [NonUnitalRing R]
    (R' : Type u') [NonUnitalRing R'] : Prop :=
  ∃ (ctx : IdempotentMoritaContext.{u, u', max u u', max u u'} R R'),
    ctx.IsUnital ∧ ctx.IsSurjective

end Papers.arxiv_2402_16758
