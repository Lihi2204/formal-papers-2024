module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Nola, Giacomo Lenzi, Brunella
   Gerla, "Tropicalization through the lens of {\L}ukasiewicz logic, with a topos theoretic
   perspective", arXiv:2409.08682 (v1), https://arxiv.org/abs/2409.08682. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.MVAlgebra.DeltaEquivalence
public import PaperLib.Algebra.Tropical.RumpSemifield
public import Papers.arxiv_2409_08682.ThetaInvariant

/-!
# $\ell$-Bisemirings and the Functors $\theta$ and $\theta^*$

Formalizes Definition 3.2 and Theorem 3.1 of Section 3.2 (`arXiv:2409.08682v1`,
`main.tex:299-336`) under standard Lean axioms:

- **Definition 3.2**: `LBisemiring`, semiring reducts `toSupAddIdempotentSemiring` and
  `toInfAddIdempotentSemiring`, `LBisemiring.dual`, `lbisemiringOfMVAlgebra`, `LBisemiringHom`,
  `LBisemiringEquiv`, and `LBisemiringCat`.
- **Theorem 3.1**: `ThetaSub`, `ThetaStarSub`, `thetaLBisemiring`, `thetaStarLBisemiring`,
  `thetaFunctor`, `thetaStarFunctor`, `thetaNegDualEquiv`, `thetaNegDualLBisemiringEquiv`,
  `ofBooleanAlgebra_mvLe_iff`, and `mvLe_mvSubalgebra_iff`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2409_08682

open CategoryTheory MVAlgebra

theorem ofBooleanAlgebra_mvLe_iff {C : Type*} [BooleanAlgebra C] (a b : C) :
    @mvLe C (ofBooleanAlgebra C) a b ↔ a ≤ b := by
  let _ : MVAlgebra C := ofBooleanAlgebra C
  rw [mvLe_def, ofBooleanAlgebra_mvAdd, ofBooleanAlgebra_mvNeg, mvOne_def,
    ofBooleanAlgebra_mvNeg, ofBooleanAlgebra_mvZero, compl_bot]
  exact ⟨fun h ↦ by
    have ha : a = a ⊓ (aᶜ ⊔ b) := by rw [h, inf_top_eq]
    rw [inf_sup_left, inf_compl_eq_bot, bot_sup_eq] at ha; exact ha ▸ inf_le_right,
    fun h ↦ by rw [sup_comm]; exact top_le_iff.mp (sup_compl_eq_top (x := a) ▸
      sup_le_sup_right h aᶜ)⟩

theorem mvLe_mvSubalgebra_iff {A : Type*} [MVAlgebra A] (S : MVSubalgebra A) (x y : S) :
    mvLe x y ↔ mvLe (x : A) (y : A) := by
  rw [mvLe_def, mvLe_def, Subtype.ext_iff, S.coe_mvAdd, S.coe_mvNeg, S.coe_mvOne]

/-! ### Definition 3.2: $\ell$-Bisemirings, Semiring Reducts, Morphisms, and Category $\ell BS$ -/

section LBisemiringDef

/-- An $\ell$-bisemiring `(S, ∧, ∨, ⊙, ⊕, ⊥, ⊤)` is a bounded distributive lattice with
commutative associative `oplus` and `odot` forming idempotent commutative semirings
`(S, ∧, ⊤, ⊕, ⊥)` and `(S, ∨, ⊥, ⊙, ⊤)`. -/
class LBisemiring (S : Type*) extends DistribLattice S, BoundedOrder S where
  /-- Łukasiewicz-type disjunction `⊕`. -/ oplus : S → S → S
  /-- Łukasiewicz-type conjunction `⊙`. -/ odot : S → S → S
  /-- Associativity of `oplus`. -/
  oplus_assoc : ∀ x y z : S, oplus (oplus x y) z = oplus x (oplus y z)
  /-- Commutativity of `oplus`. -/ oplus_comm : ∀ x y : S, oplus x y = oplus y x
  /-- Identity `⊥` for `oplus`. -/ bot_oplus : ∀ x : S, oplus ⊥ x = x
  /-- Absorbing element `⊤` for `oplus`. -/ top_oplus : ∀ x : S, oplus ⊤ x = ⊤
  /-- Distributivity of `oplus` over `⊓`. -/
  oplus_inf_distrib_left : ∀ x y z : S, oplus x (y ⊓ z) = oplus x y ⊓ oplus x z
  /-- Associativity of `odot`. -/
  odot_assoc : ∀ x y z : S, odot (odot x y) z = odot x (odot y z)
  /-- Commutativity of `odot`. -/ odot_comm : ∀ x y : S, odot x y = odot y x
  /-- Identity `⊤` for `odot`. -/ top_odot : ∀ x : S, odot ⊤ x = x
  /-- Absorbing element `⊥` for `odot`. -/ bot_odot : ∀ x : S, odot ⊥ x = ⊥
  /-- Distributivity of `odot` over `⊔`. -/
  odot_sup_distrib_left : ∀ x y z : S, odot x (y ⊔ z) = odot x y ⊔ odot x z

namespace LBisemiring

attribute [scoped simp, scoped grind =] bot_oplus top_oplus top_odot bot_odot

section BasicLaws
variable {S : Type*} [LBisemiring S]

@[simp, grind =] theorem oplus_bot (x : S) : oplus x ⊥ = x := by rw [oplus_comm, bot_oplus]
@[simp, grind =] theorem oplus_top (x : S) : oplus x ⊤ = ⊤ := by rw [oplus_comm, top_oplus]
@[simp, grind =] theorem odot_top (x : S) : odot x ⊤ = x := by rw [odot_comm, top_odot]
@[simp, grind =] theorem odot_bot (x : S) : odot x ⊥ = ⊥ := by rw [odot_comm, bot_odot]
theorem oplus_inf_distrib_right (x y z : S) : oplus (x ⊓ y) z = oplus x z ⊓ oplus y z := by
  rw [oplus_comm, oplus_inf_distrib_left, oplus_comm z x, oplus_comm z y]
theorem odot_sup_distrib_right (x y z : S) : odot (x ⊔ y) z = odot x z ⊔ odot y z := by
  rw [odot_comm, odot_sup_distrib_left, odot_comm z x, odot_comm z y]
theorem oplus_mono_left {x y : S} (z : S) (h : x ≤ y) : oplus x z ≤ oplus y z :=
  inf_eq_left.mp (by rw [← oplus_inf_distrib_right, inf_eq_left.mpr h])
theorem oplus_mono_right (x : S) {y z : S} (h : y ≤ z) : oplus x y ≤ oplus x z := by
  rw [oplus_comm x y, oplus_comm x z]; exact oplus_mono_left x h
theorem oplus_mono {w x y z : S} (hwx : w ≤ x) (hyz : y ≤ z) : oplus w y ≤ oplus x z :=
  (oplus_mono_left y hwx).trans (oplus_mono_right x hyz)
theorem odot_mono_left {x y : S} (z : S) (h : x ≤ y) : odot x z ≤ odot y z :=
  sup_eq_right.mp (by rw [← odot_sup_distrib_right, sup_eq_right.mpr h])
theorem odot_mono_right (x : S) {y z : S} (h : y ≤ z) : odot x y ≤ odot x z := by
  rw [odot_comm x y, odot_comm x z]; exact odot_mono_left x h
theorem odot_mono {w x y z : S} (hwx : w ≤ x) (hyz : y ≤ z) : odot w y ≤ odot x z :=
  (odot_mono_left y hwx).trans (odot_mono_right x hyz)
theorem le_oplus_left (x y : S) : x ≤ oplus x y := by
  simpa only [oplus_bot] using oplus_mono_right x (bot_le : ⊥ ≤ y)
theorem le_oplus_right (x y : S) : y ≤ oplus x y := oplus_comm y x ▸ le_oplus_left y x
theorem odot_le_left (x y : S) : odot x y ≤ x := by
  simpa only [odot_top] using odot_mono_right x (le_top : y ≤ ⊤)
theorem odot_le_right (x y : S) : odot x y ≤ y := odot_comm y x ▸ odot_le_left y x

end BasicLaws

section ReductsAndDual
open OrderDual

/-- The `sup`-reduct `(S, ⊔, ⊥, ⊙, ⊤)` of an $\ell$-bisemiring `S`. -/
@[instance_reducible] def toSupAddIdempotentSemiring (S : Type*) [LBisemiring S] :
    Tropical.AddIdempotentSemiring S :=
  { add := (· ⊔ ·), add_assoc := sup_assoc, zero := ⊥, zero_add := bot_sup_eq,
    add_zero := sup_bot_eq, nsmul := fun n x ↦ if n = 0 then ⊥ else x, nsmul_zero := fun _ ↦ rfl,
    nsmul_succ := fun n x ↦ by
      cases n with | zero => exact (bot_sup_eq x).symm | succ _ => exact (sup_idem x).symm,
    add_comm := sup_comm, mul := odot, left_distrib := odot_sup_distrib_left,
    right_distrib := odot_sup_distrib_right, zero_mul := bot_odot, mul_zero := odot_bot,
    mul_assoc := odot_assoc, one := ⊤, one_mul := top_odot, mul_one := odot_top,
    natCast := fun n ↦ if n = 0 then ⊥ else ⊤, natCast_zero := rfl,
    natCast_succ := fun n ↦ by
      cases n with
      | zero => exact (bot_sup_eq (⊤ : S)).symm | succ _ => exact (sup_idem (⊤ : S)).symm,
    mul_comm := odot_comm, add_idem := sup_idem }

/-- The order induced by `toSupAddIdempotentSemiring S` coincides with `≤` on `S`. -/
theorem le_toSupAddIdempotentSemiring_iff {S : Type*} [LBisemiring S] (a b : S) :
    @LE.le S (@Tropical.AddIdempotentSemiring.toSemilatticeSup S
      (toSupAddIdempotentSemiring S)).toLE a b ↔ a ≤ b := sup_eq_right

/-- The `inf`-reduct `(Sᵒᵈ, ⊓, ⊤, ⊕, ⊥)` of an $\ell$-bisemiring `S`. -/
@[instance_reducible] def toInfAddIdempotentSemiring (S : Type*) [LBisemiring S] :
    Tropical.AddIdempotentSemiring Sᵒᵈ :=
  { add := fun x y ↦ toDual (ofDual x ⊓ ofDual y),
    add_assoc := fun _ _ _ ↦ congrArg toDual (inf_assoc _ _ _), zero := toDual (⊤ : S),
    zero_add := fun x ↦ congrArg toDual (top_inf_eq (ofDual x)),
    add_zero := fun x ↦ congrArg toDual (inf_top_eq (ofDual x)),
    nsmul := fun n x ↦ if n = 0 then toDual (⊤ : S) else x, nsmul_zero := fun _ ↦ rfl,
    nsmul_succ := fun n x ↦ by
      cases n with
      | zero => exact congrArg toDual (top_inf_eq (ofDual x)).symm
      | succ _ => exact congrArg toDual (inf_idem (ofDual x)).symm,
    add_comm := fun _ _ ↦ congrArg toDual (inf_comm _ _),
    mul := fun x y ↦ toDual (oplus (ofDual x) (ofDual y)),
    left_distrib := fun _ _ _ ↦ congrArg toDual (oplus_inf_distrib_left _ _ _),
    right_distrib := fun _ _ _ ↦ congrArg toDual (oplus_inf_distrib_right _ _ _),
    zero_mul := fun _ ↦ congrArg toDual (top_oplus _),
    mul_zero := fun _ ↦ congrArg toDual (oplus_top _),
    mul_assoc := fun _ _ _ ↦ congrArg toDual (oplus_assoc _ _ _), one := toDual (⊥ : S),
    one_mul := fun _ ↦ congrArg toDual (bot_oplus _),
    mul_one := fun _ ↦ congrArg toDual (oplus_bot _),
    natCast := fun n ↦ if n = 0 then toDual (⊤ : S) else toDual (⊥ : S), natCast_zero := rfl,
    natCast_succ := fun n ↦ by
      cases n with
      | zero => exact congrArg toDual (top_inf_eq (⊥ : S)).symm
      | succ _ => exact congrArg toDual (inf_idem (⊥ : S)).symm,
    mul_comm := fun _ _ ↦ congrArg toDual (oplus_comm _ _),
    add_idem := fun x ↦ congrArg toDual (inf_idem (ofDual x)) }

/-- The order induced by `toInfAddIdempotentSemiring S` coincides with `≤` on `Sᵒᵈ`. -/
theorem le_toInfAddIdempotentSemiring_iff {S : Type*} [LBisemiring S] (a b : Sᵒᵈ) :
    @LE.le Sᵒᵈ (@Tropical.AddIdempotentSemiring.toSemilatticeSup Sᵒᵈ
      (toInfAddIdempotentSemiring S)).toLE a b ↔ a ≤ b := by
  change toDual (ofDual a ⊓ ofDual b) = b ↔ ofDual b ≤ ofDual a
  exact ⟨fun h ↦ inf_eq_right.mp (congrArg ofDual h),
    fun h ↦ congrArg toDual (inf_eq_right.mpr h)⟩

/-- The order-dual $\ell$-bisemiring structure on `Sᵒᵈ`, swapping `⊓`/`⊔`, `⊥`/`⊤`, `⊕`/`⊙`. -/
@[instance_reducible] def dual (S : Type*) [LBisemiring S] : LBisemiring Sᵒᵈ :=
  { oplus := fun x y ↦ toDual (odot (ofDual x) (ofDual y)),
    odot := fun x y ↦ toDual (oplus (ofDual x) (ofDual y)),
    oplus_assoc := fun _ _ _ ↦ congrArg toDual (odot_assoc _ _ _),
    oplus_comm := fun _ _ ↦ congrArg toDual (odot_comm _ _),
    bot_oplus := fun _ ↦ congrArg toDual (top_odot _),
    top_oplus := fun _ ↦ congrArg toDual (bot_odot _),
    oplus_inf_distrib_left := fun _ _ _ ↦ congrArg toDual (odot_sup_distrib_left _ _ _),
    odot_assoc := fun _ _ _ ↦ congrArg toDual (oplus_assoc _ _ _),
    odot_comm := fun _ _ ↦ congrArg toDual (oplus_comm _ _),
    top_odot := fun _ ↦ congrArg toDual (bot_oplus _),
    bot_odot := fun _ ↦ congrArg toDual (top_oplus _),
    odot_sup_distrib_left := fun _ _ _ ↦ congrArg toDual (oplus_inf_distrib_left _ _ _) }

end ReductsAndDual

end LBisemiring

/-- Canonical $\ell$-bisemiring structure on any `MVAlgebra A`. -/
@[instance_reducible] def lbisemiringOfMVAlgebra (A : Type*) [MVAlgebra A] : LBisemiring A :=
  { le := mvLe, le_refl := mvLe_refl, le_trans := fun _ _ _ ↦ mvLe_trans,
    le_antisymm := fun _ _ ↦ mvLe_antisymm, sup := mvSup, le_sup_left := mvLe_mvSup_left,
    le_sup_right := mvLe_mvSup_right, sup_le := fun _ _ _ ↦ mvSup_le, inf := mvInf,
    inf_le_left := mvInf_le_left, inf_le_right := mvInf_le_right, le_inf := fun _ _ _ ↦ le_mvInf,
    le_sup_inf := fun x y z ↦ by
      change mvLe (mvInf (mvSup x y) (mvSup x z)) (mvSup x (mvInf y z))
      rw [← mvSup_mvInf_left]; exact mvLe_refl _,
    top := mvOne, le_top := mvLe_one, bot := mvZero, bot_le := zero_mvLe,
    oplus := mvAdd, odot := mvMul, oplus_assoc := mvAdd_assoc, oplus_comm := mvAdd_comm,
    bot_oplus := zero_mvAdd, top_oplus := mvOne_mvAdd, oplus_inf_distrib_left := mvAdd_mvInf,
    odot_assoc := mvMul_assoc, odot_comm := mvMul_comm, top_odot := one_mvMul,
    bot_odot := zero_mvMul, odot_sup_distrib_left := mvMul_mvSup }

@[simp, grind =] theorem lbisemiringOfMVAlgebra_le_iff {A : Type*} [MVAlgebra A] (x y : A) :
    @LE.le A (lbisemiringOfMVAlgebra A).toLE x y ↔ mvLe x y := Iff.rfl
@[simp, grind =] theorem lbisemiringOfMVAlgebra_bot {A : Type*} [MVAlgebra A] :
    @Bot.bot A (lbisemiringOfMVAlgebra A).toBot = mvZero := rfl
@[simp, grind =] theorem lbisemiringOfMVAlgebra_top {A : Type*} [MVAlgebra A] :
    @Top.top A (lbisemiringOfMVAlgebra A).toTop = mvOne := rfl
@[simp, grind =] theorem lbisemiringOfMVAlgebra_inf {A : Type*} [MVAlgebra A] (x y : A) :
    @Min.min A (lbisemiringOfMVAlgebra A).toMin x y = mvInf x y := rfl
@[simp, grind =] theorem lbisemiringOfMVAlgebra_sup {A : Type*} [MVAlgebra A] (x y : A) :
    @Max.max A (lbisemiringOfMVAlgebra A).toMax x y = mvSup x y := rfl
@[simp, grind =] theorem lbisemiringOfMVAlgebra_oplus {A : Type*} [MVAlgebra A] (x y : A) :
    @LBisemiring.oplus A (lbisemiringOfMVAlgebra A) x y = mvAdd x y := rfl
@[simp, grind =] theorem lbisemiringOfMVAlgebra_odot {A : Type*} [MVAlgebra A] (x y : A) :
    @LBisemiring.odot A (lbisemiringOfMVAlgebra A) x y = mvMul x y := rfl

/-- Bundled homomorphism of $\ell$-bisemirings. -/
structure LBisemiringHom (S T : Type*) [LBisemiring S] [LBisemiring T] extends
    BoundedLatticeHom S T where
  /-- Preservation of `oplus`. -/
  map_oplus' (x y : S) : toFun (LBisemiring.oplus x y) = LBisemiring.oplus (toFun x) (toFun y)
  /-- Preservation of `odot`. -/
  map_odot' (x y : S) : toFun (LBisemiring.odot x y) = LBisemiring.odot (toFun x) (toFun y)

namespace LBisemiringHom
variable {S T U : Type*} [LBisemiring S] [LBisemiring T] [LBisemiring U]

instance instFunLike : FunLike (LBisemiringHom S T) S T where
  coe f := f.toBoundedLatticeHom.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

instance instBoundedLatticeHomClass : BoundedLatticeHomClass (LBisemiringHom S T) S T where
  map_sup f := f.toBoundedLatticeHom.map_sup'; map_inf f := f.toBoundedLatticeHom.map_inf'
  map_top f := f.toBoundedLatticeHom.map_top'; map_bot f := f.toBoundedLatticeHom.map_bot'

@[ext] theorem ext {f g : LBisemiringHom S T} (h : ∀ x : S, f x = g x) : f = g :=
  DFunLike.ext f g h
@[simp, grind =] theorem toBoundedLatticeHom_apply (f : LBisemiringHom S T) (x : S) :
    f.toBoundedLatticeHom x = f x := rfl
@[simp, grind =] theorem map_oplus (f : LBisemiringHom S T) (x y : S) :
    f (LBisemiring.oplus x y) = LBisemiring.oplus (f x) (f y) := f.map_oplus' x y
@[simp, grind =] theorem map_odot (f : LBisemiringHom S T) (x y : S) :
    f (LBisemiring.odot x y) = LBisemiring.odot (f x) (f y) := f.map_odot' x y

variable (S) in
/-- Identity $\ell$-bisemiring homomorphism on `S`. -/
def id : LBisemiringHom S S :=
  { toBoundedLatticeHom := BoundedLatticeHom.id S,
    map_oplus' := fun _ _ ↦ rfl, map_odot' := fun _ _ ↦ rfl }

@[simp, grind =] theorem id_apply (x : S) : id S x = x := rfl

/-- Composition of $\ell$-bisemiring homomorphisms. -/
def comp (g : LBisemiringHom T U) (f : LBisemiringHom S T) : LBisemiringHom S U :=
  { toBoundedLatticeHom := g.toBoundedLatticeHom.comp f.toBoundedLatticeHom,
    map_oplus' := fun x y ↦ by
      change g (f (LBisemiring.oplus x y)) = LBisemiring.oplus (g (f x)) (g (f y))
      rw [f.map_oplus, g.map_oplus],
    map_odot' := fun x y ↦ by
      change g (f (LBisemiring.odot x y)) = LBisemiring.odot (g (f x)) (g (f y))
      rw [f.map_odot, g.map_odot] }

@[simp, grind =] theorem comp_apply (g : LBisemiringHom T U) (f : LBisemiringHom S T) (x : S) :
    g.comp f x = g (f x) := rfl

/-- Lift an `MVHom` to an `LBisemiringHom` on canonical `lbisemiringOfMVAlgebra` structures. -/
def ofMVHom {A B : Type*} [MVAlgebra A] [MVAlgebra B] (f : MVHom A B) :
    @LBisemiringHom A B (lbisemiringOfMVAlgebra A) (lbisemiringOfMVAlgebra B) :=
  let _ := lbisemiringOfMVAlgebra A; let _ := lbisemiringOfMVAlgebra B
  { toFun := f, map_sup' := f.map_mvSup, map_inf' := f.map_mvInf, map_top' := f.map_mvOne,
    map_bot' := f.map_mvZero, map_oplus' := f.map_mvAdd, map_odot' := f.map_mvMul }

end LBisemiringHom

/-- Bundled isomorphism of $\ell$-bisemirings. -/
structure LBisemiringEquiv (S T : Type*) [LBisemiring S] [LBisemiring T] extends S ≃ T where
  /-- Preservation of `⊥`. -/ map_bot' : toFun ⊥ = ⊥
  /-- Preservation of `⊤`. -/ map_top' : toFun ⊤ = ⊤
  /-- Preservation of `⊓`. -/ map_inf' (x y : S) : toFun (x ⊓ y) = toFun x ⊓ toFun y
  /-- Preservation of `⊔`. -/ map_sup' (x y : S) : toFun (x ⊔ y) = toFun x ⊔ toFun y
  /-- Preservation of `⊕`. -/
  map_oplus' (x y : S) : toFun (LBisemiring.oplus x y) = LBisemiring.oplus (toFun x) (toFun y)
  /-- Preservation of `⊙`. -/
  map_odot' (x y : S) : toFun (LBisemiring.odot x y) = LBisemiring.odot (toFun x) (toFun y)

namespace LBisemiringEquiv
variable {S T U : Type*} [LBisemiring S] [LBisemiring T] [LBisemiring U]

instance instEquivLike : EquivLike (LBisemiringEquiv S T) S T where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h

@[ext] theorem ext {e₁ e₂ : LBisemiringEquiv S T} (h : ∀ x : S, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
@[simp, grind =] theorem toEquiv_apply (e : LBisemiringEquiv S T) (x : S) :
    e.toEquiv x = e x := rfl
@[simp, grind =] theorem map_bot (e : LBisemiringEquiv S T) : e ⊥ = ⊥ := e.map_bot'
@[simp, grind =] theorem map_top (e : LBisemiringEquiv S T) : e ⊤ = ⊤ := e.map_top'
@[simp, grind =] theorem map_inf (e : LBisemiringEquiv S T) (x y : S) :
    e (x ⊓ y) = e x ⊓ e y := e.map_inf' x y
@[simp, grind =] theorem map_sup (e : LBisemiringEquiv S T) (x y : S) :
    e (x ⊔ y) = e x ⊔ e y := e.map_sup' x y
@[simp, grind =] theorem map_oplus (e : LBisemiringEquiv S T) (x y : S) :
    e (LBisemiring.oplus x y) = LBisemiring.oplus (e x) (e y) := e.map_oplus' x y
@[simp, grind =] theorem map_odot (e : LBisemiringEquiv S T) (x y : S) :
    e (LBisemiring.odot x y) = LBisemiring.odot (e x) (e y) := e.map_odot' x y

/-- Underlying homomorphism `LBisemiringHom S T` of an `LBisemiringEquiv S T`. -/
def toLBisemiringHom (e : LBisemiringEquiv S T) : LBisemiringHom S T :=
  { toFun := e, map_sup' := e.map_sup', map_inf' := e.map_inf', map_top' := e.map_top',
    map_bot' := e.map_bot', map_oplus' := e.map_oplus', map_odot' := e.map_odot' }

@[simp, grind =] theorem toLBisemiringHom_apply (e : LBisemiringEquiv S T) (x : S) :
    e.toLBisemiringHom x = e x := rfl

/-- Underlying order isomorphism `S ≃o T` of an `LBisemiringEquiv S T`. -/
def toOrderIso (e : LBisemiringEquiv S T) : S ≃o T where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} :=
    ⟨fun h ↦ inf_eq_left.mp (e.toEquiv.injective <| (e.map_inf' x y).trans (inf_eq_left.mpr h)),
     fun h ↦ show e.toFun x ≤ e.toFun y by rw [← inf_eq_left, ← e.map_inf' x y, inf_eq_left.mpr h]⟩

@[simp, grind =] theorem map_le_iff (e : LBisemiringEquiv S T) {x y : S} : e x ≤ e y ↔ x ≤ y :=
  e.toOrderIso.map_rel_iff'

variable (S) in
/-- Identity $\ell$-bisemiring isomorphism on `S`. -/
@[refl] def refl : LBisemiringEquiv S S :=
  { toEquiv := Equiv.refl S, map_bot' := rfl, map_top' := rfl, map_inf' := fun _ _ ↦ rfl,
    map_sup' := fun _ _ ↦ rfl, map_oplus' := fun _ _ ↦ rfl, map_odot' := fun _ _ ↦ rfl }

/-- Inverse of an $\ell$-bisemiring isomorphism. -/
@[symm] def symm (e : LBisemiringEquiv S T) : LBisemiringEquiv T S :=
  { toEquiv := e.toEquiv.symm,
    map_bot' := e.toEquiv.injective <| (e.right_inv ⊥).trans e.map_bot'.symm,
    map_top' := e.toEquiv.injective <| (e.right_inv ⊤).trans e.map_top'.symm,
    map_inf' := fun x y ↦ e.toEquiv.injective <| (e.right_inv (x ⊓ y)).trans
      ((congrArg₂ (· ⊓ ·) (e.right_inv x).symm (e.right_inv y).symm).trans (e.map_inf' _ _).symm),
    map_sup' := fun x y ↦ e.toEquiv.injective <| (e.right_inv (x ⊔ y)).trans
      ((congrArg₂ (· ⊔ ·) (e.right_inv x).symm (e.right_inv y).symm).trans (e.map_sup' _ _).symm),
    map_oplus' := fun x y ↦ e.toEquiv.injective <| (e.right_inv (LBisemiring.oplus x y)).trans
      ((congrArg₂ LBisemiring.oplus (e.right_inv x).symm (e.right_inv y).symm).trans
        (e.map_oplus' _ _).symm),
    map_odot' := fun x y ↦ e.toEquiv.injective <| (e.right_inv (LBisemiring.odot x y)).trans
      ((congrArg₂ LBisemiring.odot (e.right_inv x).symm (e.right_inv y).symm).trans
        (e.map_odot' _ _).symm) }

@[simp, grind =] theorem symm_apply_apply (e : LBisemiringEquiv S T) (x : S) : e.symm (e x) = x :=
  e.left_inv x
@[simp, grind =] theorem apply_symm_apply (e : LBisemiringEquiv S T) (y : T) : e (e.symm y) = y :=
  e.right_inv y

/-- Composition of $\ell$-bisemiring isomorphisms. -/
@[trans] def trans (e₁ : LBisemiringEquiv S T) (e₂ : LBisemiringEquiv T U) :
    LBisemiringEquiv S U :=
  { toEquiv := e₁.toEquiv.trans e₂.toEquiv, map_bot' := by simp, map_top' := by simp,
    map_inf' := fun _ _ ↦ by simp, map_sup' := fun _ _ ↦ by simp,
    map_oplus' := fun _ _ ↦ by simp, map_odot' := fun _ _ ↦ by simp }

end LBisemiringEquiv

/-- Concrete category $\ell BS$ of $\ell$-bisemirings and `LBisemiringHom`s. -/
structure LBisemiringCat : Type (u + 1) where
  /-- Construct an object of `LBisemiringCat`. -/ of ::
  /-- Underlying carrier type. -/ carrier : Type u
  /-- Canonical `LBisemiring` instance. -/ [instLBisemiring : LBisemiring carrier]

namespace LBisemiringCat
instance instCoeSort : CoeSort LBisemiringCat.{u} (Type u) := ⟨carrier⟩
attribute [coe] carrier
instance instLBisemiringObj (X : LBisemiringCat.{u}) : LBisemiring X := X.instLBisemiring
/-- Morphisms in `LBisemiringCat`, wrapping `LBisemiringHom`. -/
@[ext] structure Hom (X Y : LBisemiringCat.{u}) where
  /-- Construct a morphism in `LBisemiringCat`. -/ mk ::
  /-- Underlying `LBisemiringHom`. -/ hom' : LBisemiringHom X Y
instance instLargeCategory : LargeCategory.{u} LBisemiringCat.{u} :=
  { Hom := Hom, id := fun X ↦ ⟨LBisemiringHom.id X⟩, comp := fun f g ↦ ⟨g.hom'.comp f.hom'⟩ }
instance instConcreteCategory :
    ConcreteCategory LBisemiringCat.{u} (fun X Y ↦ LBisemiringHom X Y) :=
  { hom := fun f ↦ f.hom', ofHom := fun f ↦ ⟨f⟩ }
/-- Unwrap the underlying `LBisemiringHom`. -/
abbrev Hom.hom {X Y : LBisemiringCat.{u}} (f : X ⟶ Y) : LBisemiringHom X Y := f.hom'
/-- Lift an `LBisemiringHom` into `LBisemiringCat`. -/
abbrev ofHom {X Y : Type u} [LBisemiring X] [LBisemiring Y] (f : LBisemiringHom X Y) :
    of X ⟶ of Y := ⟨f⟩
@[ext] theorem ext {X Y : LBisemiringCat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) :
    f = g := ConcreteCategory.hom_ext _ _ w
end LBisemiringCat

end LBisemiringDef

/-! ### Theorem 3.1: The $\theta$ and $\theta^*$ Functors and Negation Duality -/

section ThetaFunctors

/-- Wrapped carrier type for `theta A`, avoiding orphan `Subtype` instances. -/
structure ThetaSub (A : Type*) [MVAlgebra A] where
  /-- Underlying element of `A`. -/ val : A
  /-- Membership witness in `theta A`. -/ mem : val ∈ theta A

/-- Wrapped carrier type for `thetaStar A`, avoiding orphan `Subtype` instances. -/
structure ThetaStarSub (A : Type*) [MVAlgebra A] where
  /-- Underlying element of `A`. -/ val : A
  /-- Membership witness in `thetaStar A`. -/ mem : val ∈ thetaStar A

namespace ThetaSub
section
variable {A : Type*} [MVAlgebra A]
@[ext] theorem ext {x y : ThetaSub A} (h : x.val = y.val) : x = y := by
  cases x; cases y; subst h; rfl
theorem val_injective : Function.Injective (ThetaSub.val (A := A)) := fun _ _ ↦ ext
end
/-- Canonical bijection `ThetaSub A ≃ theta A`. -/
def thetaSubEquiv (A : Type*) [MVAlgebra A] : ThetaSub A ≃ theta A :=
  { toFun := fun x ↦ ⟨x.val, x.mem⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
@[simp, grind =] theorem thetaSubEquiv_apply {A : Type*} [MVAlgebra A] (x : ThetaSub A) :
    (thetaSubEquiv A x : A) = x.val := rfl
@[simp, grind =] theorem thetaSubEquiv_symm_apply {A : Type*} [MVAlgebra A] (x : theta A) :
    ((thetaSubEquiv A).symm x).val = x.1 := rfl
end ThetaSub

namespace ThetaStarSub
section
variable {A : Type*} [MVAlgebra A]
@[ext] theorem ext {x y : ThetaStarSub A} (h : x.val = y.val) : x = y := by
  cases x; cases y; subst h; rfl
theorem val_injective : Function.Injective (ThetaStarSub.val (A := A)) := fun _ _ ↦ ext
end
/-- Canonical bijection `ThetaStarSub A ≃ thetaStar A`. -/
def thetaStarSubEquiv (A : Type*) [MVAlgebra A] : ThetaStarSub A ≃ thetaStar A :=
  { toFun := fun x ↦ ⟨x.val, x.mem⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
@[simp, grind =] theorem thetaStarSubEquiv_apply {A : Type*} [MVAlgebra A] (x : ThetaStarSub A) :
    (thetaStarSubEquiv A x : A) = x.val := rfl
@[simp, grind =] theorem thetaStarSubEquiv_symm_apply {A : Type*} [MVAlgebra A]
    (x : thetaStar A) : ((thetaStarSubEquiv A).symm x).val = x.1 := rfl
end ThetaStarSub

/-- For `A ∈ V(C)`, `ThetaSub A` carries an $\ell$-bisemiring structure. -/
@[instance_reducible] def thetaLBisemiring {A : Type*} [MVAlgebra A] (hA : IsInVC A) :
    LBisemiring (ThetaSub A) :=
  { le := fun x y ↦ mvLe x.val y.val, le_refl := fun x ↦ mvLe_refl x.val,
    le_trans := fun _ _ _ ↦ mvLe_trans,
    le_antisymm := fun _ _ hxy hyx ↦ ThetaSub.ext (mvLe_antisymm hxy hyx),
    sup := fun x y ↦ ⟨mvSup x.val y.val, mvSup_mem_theta hA x.mem y.mem⟩,
    le_sup_left := fun x y ↦ mvLe_mvSup_left x.val y.val,
    le_sup_right := fun x y ↦ mvLe_mvSup_right x.val y.val, sup_le := fun _ _ _ ↦ mvSup_le,
    inf := fun x y ↦ ⟨mvInf x.val y.val, mvInf_mem_theta hA x.mem y.mem⟩,
    inf_le_left := fun x y ↦ mvInf_le_left x.val y.val,
    inf_le_right := fun x y ↦ mvInf_le_right x.val y.val, le_inf := fun _ _ _ ↦ le_mvInf,
    le_sup_inf := fun x y z ↦ by
      change mvLe (mvInf (mvSup x.val y.val) (mvSup x.val z.val)) (mvSup x.val (mvInf y.val z.val))
      rw [← mvSup_mvInf_left]; exact mvLe_refl _,
    top := ⟨mvOne, mvOne_mem_theta⟩, le_top := fun x ↦ mvLe_one x.val,
    bot := ⟨mvZero, mvZero_mem_theta⟩, bot_le := fun x ↦ zero_mvLe x.val,
    oplus := fun x y ↦ ⟨mvAdd x.val y.val, mvAdd_mem_theta hA x.mem y.mem⟩,
    odot := fun x y ↦ ⟨mvMul x.val y.val, mvMul_mem_theta hA x.mem y.mem⟩,
    oplus_assoc := fun _ _ _ ↦ ThetaSub.ext (mvAdd_assoc _ _ _),
    oplus_comm := fun _ _ ↦ ThetaSub.ext (mvAdd_comm _ _),
    bot_oplus := fun _ ↦ ThetaSub.ext (zero_mvAdd _),
    top_oplus := fun _ ↦ ThetaSub.ext (mvOne_mvAdd _),
    oplus_inf_distrib_left := fun _ _ _ ↦ ThetaSub.ext (mvAdd_mvInf _ _ _),
    odot_assoc := fun _ _ _ ↦ ThetaSub.ext (mvMul_assoc _ _ _),
    odot_comm := fun _ _ ↦ ThetaSub.ext (mvMul_comm _ _),
    top_odot := fun _ ↦ ThetaSub.ext (one_mvMul _),
    bot_odot := fun _ ↦ ThetaSub.ext (zero_mvMul _),
    odot_sup_distrib_left := fun _ _ _ ↦ ThetaSub.ext (mvMul_mvSup _ _ _) }

/-- For `A ∈ V(C)`, `ThetaStarSub A` carries an $\ell$-bisemiring structure. -/
@[instance_reducible] def thetaStarLBisemiring {A : Type*} [MVAlgebra A] (hA : IsInVC A) :
    LBisemiring (ThetaStarSub A) :=
  { le := fun x y ↦ mvLe x.val y.val, le_refl := fun x ↦ mvLe_refl x.val,
    le_trans := fun _ _ _ ↦ mvLe_trans,
    le_antisymm := fun _ _ hxy hyx ↦ ThetaStarSub.ext (mvLe_antisymm hxy hyx),
    sup := fun x y ↦ ⟨mvSup x.val y.val, mvSup_mem_thetaStar hA x.mem y.mem⟩,
    le_sup_left := fun x y ↦ mvLe_mvSup_left x.val y.val,
    le_sup_right := fun x y ↦ mvLe_mvSup_right x.val y.val, sup_le := fun _ _ _ ↦ mvSup_le,
    inf := fun x y ↦ ⟨mvInf x.val y.val, mvInf_mem_thetaStar hA x.mem y.mem⟩,
    inf_le_left := fun x y ↦ mvInf_le_left x.val y.val,
    inf_le_right := fun x y ↦ mvInf_le_right x.val y.val, le_inf := fun _ _ _ ↦ le_mvInf,
    le_sup_inf := fun x y z ↦ by
      change mvLe (mvInf (mvSup x.val y.val) (mvSup x.val z.val)) (mvSup x.val (mvInf y.val z.val))
      rw [← mvSup_mvInf_left]; exact mvLe_refl _,
    top := ⟨mvOne, mvOne_mem_thetaStar⟩, le_top := fun x ↦ mvLe_one x.val,
    bot := ⟨mvZero, mvZero_mem_thetaStar⟩, bot_le := fun x ↦ zero_mvLe x.val,
    oplus := fun x y ↦ ⟨mvAdd x.val y.val, mvAdd_mem_thetaStar hA x.mem y.mem⟩,
    odot := fun x y ↦ ⟨mvMul x.val y.val, mvMul_mem_thetaStar hA x.mem y.mem⟩,
    oplus_assoc := fun _ _ _ ↦ ThetaStarSub.ext (mvAdd_assoc _ _ _),
    oplus_comm := fun _ _ ↦ ThetaStarSub.ext (mvAdd_comm _ _),
    bot_oplus := fun _ ↦ ThetaStarSub.ext (zero_mvAdd _),
    top_oplus := fun _ ↦ ThetaStarSub.ext (mvOne_mvAdd _),
    oplus_inf_distrib_left := fun _ _ _ ↦ ThetaStarSub.ext (mvAdd_mvInf _ _ _),
    odot_assoc := fun _ _ _ ↦ ThetaStarSub.ext (mvMul_assoc _ _ _),
    odot_comm := fun _ _ ↦ ThetaStarSub.ext (mvMul_comm _ _),
    top_odot := fun _ ↦ ThetaStarSub.ext (one_mvMul _),
    bot_odot := fun _ ↦ ThetaStarSub.ext (zero_mvMul _),
    odot_sup_distrib_left := fun _ _ _ ↦ ThetaStarSub.ext (mvMul_mvSup _ _ _) }

section ThetaAPI
variable {A : Type*} [MVAlgebra A] (hA : IsInVC A)

@[simp, grind =] theorem thetaLBisemiring_le_iff (x y : ThetaSub A) :
    @LE.le (ThetaSub A) (thetaLBisemiring hA).toLE x y ↔ mvLe x.val y.val := Iff.rfl
@[simp, grind =] theorem thetaLBisemiring_bot_val :
    (@Bot.bot (ThetaSub A) (thetaLBisemiring hA).toBot).val = mvZero := rfl
@[simp, grind =] theorem thetaLBisemiring_top_val :
    (@Top.top (ThetaSub A) (thetaLBisemiring hA).toTop).val = mvOne := rfl
@[simp, grind =] theorem thetaLBisemiring_inf_val (x y : ThetaSub A) :
    (@Min.min (ThetaSub A) (thetaLBisemiring hA).toMin x y).val = mvInf x.val y.val := rfl
@[simp, grind =] theorem thetaLBisemiring_sup_val (x y : ThetaSub A) :
    (@Max.max (ThetaSub A) (thetaLBisemiring hA).toMax x y).val = mvSup x.val y.val := rfl
@[simp, grind =] theorem thetaLBisemiring_oplus_val (x y : ThetaSub A) :
    (@LBisemiring.oplus (ThetaSub A) (thetaLBisemiring hA) x y).val = mvAdd x.val y.val := rfl
@[simp, grind =] theorem thetaLBisemiring_odot_val (x y : ThetaSub A) :
    (@LBisemiring.odot (ThetaSub A) (thetaLBisemiring hA) x y).val = mvMul x.val y.val := rfl

@[simp, grind =] theorem thetaStarLBisemiring_le_iff (x y : ThetaStarSub A) :
    @LE.le (ThetaStarSub A) (thetaStarLBisemiring hA).toLE x y ↔ mvLe x.val y.val := Iff.rfl
@[simp, grind =] theorem thetaStarLBisemiring_bot_val :
    (@Bot.bot (ThetaStarSub A) (thetaStarLBisemiring hA).toBot).val = mvZero := rfl
@[simp, grind =] theorem thetaStarLBisemiring_top_val :
    (@Top.top (ThetaStarSub A) (thetaStarLBisemiring hA).toTop).val = mvOne := rfl
@[simp, grind =] theorem thetaStarLBisemiring_inf_val (x y : ThetaStarSub A) :
    (@Min.min (ThetaStarSub A) (thetaStarLBisemiring hA).toMin x y).val =
      mvInf x.val y.val := rfl
@[simp, grind =] theorem thetaStarLBisemiring_sup_val (x y : ThetaStarSub A) :
    (@Max.max (ThetaStarSub A) (thetaStarLBisemiring hA).toMax x y).val =
      mvSup x.val y.val := rfl
@[simp, grind =] theorem thetaStarLBisemiring_oplus_val (x y : ThetaStarSub A) :
    (@LBisemiring.oplus (ThetaStarSub A) (thetaStarLBisemiring hA) x y).val =
      mvAdd x.val y.val := rfl
@[simp, grind =] theorem thetaStarLBisemiring_odot_val (x y : ThetaStarSub A) :
    (@LBisemiring.odot (ThetaStarSub A) (thetaStarLBisemiring hA) x y).val =
      mvMul x.val y.val := rfl

end ThetaAPI

/-- Functorial action of `f : MVHom A B` on `ThetaSub`. -/
def MVHom.mapThetaSub {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (hA : IsInVC A) (hB : IsInVC B) (f : MVHom A B) :
    @LBisemiringHom (ThetaSub A) (ThetaSub B) (thetaLBisemiring hA) (thetaLBisemiring hB) :=
  let _ := thetaLBisemiring hA; let _ := thetaLBisemiring hB
  { toFun := fun x ↦ ⟨f x.val, MVHom.map_mem_theta f x.mem⟩,
    map_sup' := fun x y ↦ ThetaSub.ext (f.map_mvSup x.val y.val),
    map_inf' := fun x y ↦ ThetaSub.ext (f.map_mvInf x.val y.val),
    map_top' := ThetaSub.ext f.map_mvOne, map_bot' := ThetaSub.ext f.map_mvZero,
    map_oplus' := fun x y ↦ ThetaSub.ext (f.map_mvAdd x.val y.val),
    map_odot' := fun x y ↦ ThetaSub.ext (f.map_mvMul x.val y.val) }

/-- Functorial action of `f : MVHom A B` on `ThetaStarSub`. -/
def MVHom.mapThetaStarSub {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (hA : IsInVC A) (hB : IsInVC B) (f : MVHom A B) :
    @LBisemiringHom (ThetaStarSub A) (ThetaStarSub B)
      (thetaStarLBisemiring hA) (thetaStarLBisemiring hB) :=
  let _ := thetaStarLBisemiring hA; let _ := thetaStarLBisemiring hB
  { toFun := fun x ↦ ⟨f x.val, MVHom.map_mem_thetaStar f x.mem⟩,
    map_sup' := fun x y ↦ ThetaStarSub.ext (f.map_mvSup x.val y.val),
    map_inf' := fun x y ↦ ThetaStarSub.ext (f.map_mvInf x.val y.val),
    map_top' := ThetaStarSub.ext f.map_mvOne, map_bot' := ThetaStarSub.ext f.map_mvZero,
    map_oplus' := fun x y ↦ ThetaStarSub.ext (f.map_mvAdd x.val y.val),
    map_odot' := fun x y ↦ ThetaStarSub.ext (f.map_mvMul x.val y.val) }

/-- The $\theta$ functor `MVAlgebra.VCCat ⥤ LBisemiringCat`. -/
def thetaFunctor : MVAlgebra.VCCat.{u} ⥤ LBisemiringCat.{u} where
  obj X := @LBisemiringCat.of (ThetaSub X) (thetaLBisemiring X.isInVC)
  map {X Y} f := @LBisemiringCat.ofHom (ThetaSub X) (ThetaSub Y)
    (thetaLBisemiring X.isInVC) (thetaLBisemiring Y.isInVC)
    (MVHom.mapThetaSub X.isInVC Y.isInVC f.hom)
  map_id _ := LBisemiringCat.ext fun _ ↦ ThetaSub.ext rfl
  map_comp _ _ := LBisemiringCat.ext fun _ ↦ ThetaSub.ext rfl

/-- The $\theta^*$ functor `MVAlgebra.VCCat ⥤ LBisemiringCat`. -/
def thetaStarFunctor : MVAlgebra.VCCat.{u} ⥤ LBisemiringCat.{u} where
  obj X := @LBisemiringCat.of (ThetaStarSub X) (thetaStarLBisemiring X.isInVC)
  map {X Y} f := @LBisemiringCat.ofHom (ThetaStarSub X) (ThetaStarSub Y)
    (thetaStarLBisemiring X.isInVC) (thetaStarLBisemiring Y.isInVC)
    (MVHom.mapThetaStarSub X.isInVC Y.isInVC f.hom)
  map_id _ := LBisemiringCat.ext fun _ ↦ ThetaStarSub.ext rfl
  map_comp _ _ := LBisemiringCat.ext fun _ ↦ ThetaStarSub.ext rfl

section NegationDuality
variable {A : Type*} [MVAlgebra A] (hA : IsInVC A)

/-- Negation duality bijection `ThetaSub A ≃ ThetaStarSub A` for `A ∈ V(C)`. -/
def thetaNegDualEquiv : ThetaSub A ≃ ThetaStarSub A :=
  { toFun := fun x ↦ ⟨mvNeg x.val, (mem_theta_iff_mvNeg_mem_thetaStar hA x.val).mp x.mem⟩,
    invFun := fun y ↦ ⟨mvNeg y.val, (mem_thetaStar_iff_mvNeg_mem_theta hA y.val).mp y.mem⟩,
    left_inv := fun x ↦ ThetaSub.ext (mvNeg_neg x.val),
    right_inv := fun y ↦ ThetaStarSub.ext (mvNeg_neg y.val) }

@[simp, grind =] theorem thetaNegDualEquiv_apply_val (x : ThetaSub A) :
    (thetaNegDualEquiv hA x).val = mvNeg x.val := rfl
@[simp, grind =] theorem thetaNegDualEquiv_symm_apply_val (y : ThetaStarSub A) :
    ((thetaNegDualEquiv hA).symm y).val = mvNeg y.val := rfl

theorem thetaNegDualEquiv_natural {B : Type*} [MVAlgebra B] (hB : IsInVC B) (f : MVHom A B)
    (x : ThetaSub A) : MVHom.mapThetaStarSub hA hB f (thetaNegDualEquiv hA x) =
      thetaNegDualEquiv hB (MVHom.mapThetaSub hA hB f x) :=
  ThetaStarSub.ext (f.map_mvNeg x.val)

theorem thetaNegDualEquiv_le_iff (x y : ThetaSub A) :
    @LE.le (ThetaStarSub A) (thetaStarLBisemiring hA).toLE
      (thetaNegDualEquiv hA x) (thetaNegDualEquiv hA y) ↔
      @LE.le (ThetaSub A) (thetaLBisemiring hA).toLE y x := mvNeg_mvLe_mvNeg_iff
theorem thetaNegDualEquiv_bot :
    thetaNegDualEquiv hA (@Bot.bot (ThetaSub A) (thetaLBisemiring hA).toBot) =
      @Top.top (ThetaStarSub A) (thetaStarLBisemiring hA).toTop :=
  ThetaStarSub.ext (by simp [mvOne_def])
theorem thetaNegDualEquiv_top :
    thetaNegDualEquiv hA (@Top.top (ThetaSub A) (thetaLBisemiring hA).toTop) =
      @Bot.bot (ThetaStarSub A) (thetaStarLBisemiring hA).toBot := ThetaStarSub.ext mvNeg_one
theorem thetaNegDualEquiv_inf (x y : ThetaSub A) :
    thetaNegDualEquiv hA (@Min.min (ThetaSub A) (thetaLBisemiring hA).toMin x y) =
      @Max.max (ThetaStarSub A) (thetaStarLBisemiring hA).toMax
        (thetaNegDualEquiv hA x) (thetaNegDualEquiv hA y) := ThetaStarSub.ext (mvNeg_mvInf _ _)
theorem thetaNegDualEquiv_sup (x y : ThetaSub A) :
    thetaNegDualEquiv hA (@Max.max (ThetaSub A) (thetaLBisemiring hA).toMax x y) =
      @Min.min (ThetaStarSub A) (thetaStarLBisemiring hA).toMin
        (thetaNegDualEquiv hA x) (thetaNegDualEquiv hA y) := ThetaStarSub.ext (mvNeg_mvSup _ _)
theorem thetaNegDualEquiv_oplus (x y : ThetaSub A) :
    thetaNegDualEquiv hA (@LBisemiring.oplus (ThetaSub A) (thetaLBisemiring hA) x y) =
      @LBisemiring.odot (ThetaStarSub A) (thetaStarLBisemiring hA)
        (thetaNegDualEquiv hA x) (thetaNegDualEquiv hA y) := ThetaStarSub.ext (mvNeg_mvAdd _ _)
theorem thetaNegDualEquiv_odot (x y : ThetaSub A) :
    thetaNegDualEquiv hA (@LBisemiring.odot (ThetaSub A) (thetaLBisemiring hA) x y) =
      @LBisemiring.oplus (ThetaStarSub A) (thetaStarLBisemiring hA)
        (thetaNegDualEquiv hA x) (thetaNegDualEquiv hA y) := ThetaStarSub.ext (mvNeg_mvMul _ _)

/-- Negation duality as an $\ell$-bisemiring isomorphism `ThetaSub A ≃ (ThetaStarSub A)ᵒᵈ`. -/
def thetaNegDualLBisemiringEquiv :
    @LBisemiringEquiv (ThetaSub A) (ThetaStarSub A)ᵒᵈ
      (thetaLBisemiring hA) (@LBisemiring.dual (ThetaStarSub A) (thetaStarLBisemiring hA)) :=
  let _ := thetaLBisemiring hA
  let _ := @LBisemiring.dual (ThetaStarSub A) (thetaStarLBisemiring hA)
  { toFun := fun x ↦ OrderDual.toDual (thetaNegDualEquiv hA x),
    invFun := fun y ↦ (thetaNegDualEquiv hA).symm (OrderDual.ofDual y),
    left_inv := fun x ↦ (thetaNegDualEquiv hA).left_inv x,
    right_inv := fun y ↦ congrArg OrderDual.toDual
      ((thetaNegDualEquiv hA).right_inv (OrderDual.ofDual y)),
    map_bot' := congrArg OrderDual.toDual (thetaNegDualEquiv_bot hA),
    map_top' := congrArg OrderDual.toDual (thetaNegDualEquiv_top hA),
    map_inf' := fun x y ↦ congrArg OrderDual.toDual (thetaNegDualEquiv_inf hA x y),
    map_sup' := fun x y ↦ congrArg OrderDual.toDual (thetaNegDualEquiv_sup hA x y),
    map_oplus' := fun x y ↦ congrArg OrderDual.toDual (thetaNegDualEquiv_oplus hA x y),
    map_odot' := fun x y ↦ congrArg OrderDual.toDual (thetaNegDualEquiv_odot hA x y) }

end NegationDuality

end ThetaFunctors

end Papers.arxiv_2409_08682
