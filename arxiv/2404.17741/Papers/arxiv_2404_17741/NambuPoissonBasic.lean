module

public import Papers.arxiv_2404_17741.Lie3Basic
public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Order.Zorn

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Nambu–Poisson (Poisson $(2\text{-}3)$) Algebras (Local Compatibility Module)

Self-contained definitions and basic API for Poisson $(2\text{-}3)$-algebras, their subalgebras,
ideals, homomorphisms, quotients, principal right-multiple subalgebras, centers, unitizations,
and finite-product / positive-power Leibniz derivation formulas.
-/

@[expose] public section

open scoped TernaryBracket

/-! ### 1. Nambu–Poisson Algebras and Leibniz Identities -/

/-- A (not-necessarily-unital) Poisson $(2\text{-}3)$-algebra (Nambu–Poisson algebra) over `R`. -/
class IsNambuPoissonAlgebra (R P : Type*) [CommRing R] [NonUnitalCommRing P] [Module R P]
    [TernaryBracket P] : Prop extends
      IsLie3Algebra R P, IsScalarTower R P P, SMulCommClass R P P where
  leibniz_lie3 : ∀ a₁ a₂ b c : P, ⁅a₁ * a₂, b, c⁆ = a₂ * ⁅a₁, b, c⁆ + a₁ * ⁅a₂, b, c⁆

section LeibnizIdentities

variable {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P]
  [TernaryBracket P] [IsNambuPoissonAlgebra R P]
include R

theorem leibniz_lie3 (a₁ a₂ b c : P) :
    ⁅a₁ * a₂, b, c⁆ = a₂ * ⁅a₁, b, c⁆ + a₁ * ⁅a₂, b, c⁆ :=
  IsNambuPoissonAlgebra.leibniz_lie3 (R := R) a₁ a₂ b c

theorem leibniz_lie3_mid (a b₁ b₂ c : P) :
    ⁅a, b₁ * b₂, c⁆ = b₂ * ⁅a, b₁, c⁆ + b₁ * ⁅a, b₂, c⁆ := by
  rw [← lie3_cyclic a (b₁ * b₂) c, leibniz_lie3 (R := R) b₁ b₂ c a,
    lie3_cyclic a b₁ c, lie3_cyclic a b₂ c]

theorem leibniz_lie3_right (a b c₁ c₂ : P) :
    ⁅a, b, c₁ * c₂⁆ = c₂ * ⁅a, b, c₁⁆ + c₁ * ⁅a, b, c₂⁆ := by
  rw [← lie3_cyclic_twice a b (c₁ * c₂), leibniz_lie3 (R := R) c₁ c₂ a b,
    lie3_cyclic_twice a b c₁, lie3_cyclic_twice a b c₂]

end LeibnizIdentities

/-! ### 2. Product Submodules, Subalgebras, Ideals, Homomorphisms, and Quotients -/

/-- The `R`-submodule spanned by products `a * b` with `a ∈ A` and `b ∈ B`. -/
def NambuPoissonAlgebra.mulSubmodule (R : Type*) {P : Type*} [CommRing R]
    [NonUnitalCommRing P] [Module R P] (A B : Submodule R P) : Submodule R P :=
  Submodule.span R {x : P | ∃ a ∈ A, ∃ b ∈ B, a * b = x}

namespace NambuPoissonAlgebra

variable {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P]

theorem mul_mem_mulSubmodule {A B : Submodule R P} {a b : P} (ha : a ∈ A) (hb : b ∈ B) :
    a * b ∈ mulSubmodule R A B :=
  Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

theorem mulSubmodule_le {A B S : Submodule R P} :
    mulSubmodule R A B ≤ S ↔ ∀ a ∈ A, ∀ b ∈ B, a * b ∈ S := by
  rw [mulSubmodule, Submodule.span_le]
  constructor
  · intro h a ha b hb
    exact h ⟨a, ha, b, hb, rfl⟩
  · rintro h _ ⟨a, ha, b, hb, rfl⟩
    exact h a ha b hb

end NambuPoissonAlgebra

/-- A Poisson $(2\text{-}3)$-subalgebra of `P` over `R`. -/
structure NambuPoissonSubalgebra (R P : Type*) [CommRing R] [NonUnitalCommRing P] [Module R P]
    [TernaryBracket P] extends Submodule R P where
  mul_mem' : ∀ {a b : P}, a ∈ toSubmodule → b ∈ toSubmodule → a * b ∈ toSubmodule
  lie3_mem' : ∀ {a b c : P},
    a ∈ toSubmodule → b ∈ toSubmodule → c ∈ toSubmodule → ⁅a, b, c⁆ ∈ toSubmodule

/-- A Poisson $(2\text{-}3)$-ideal of `P` over `R`. -/
structure NambuPoissonIdeal (R P : Type*) [CommRing R] [NonUnitalCommRing P] [Module R P]
    [TernaryBracket P] extends Submodule R P where
  mul_mem_right' : ∀ {x : P} (y : P), x ∈ toSubmodule → x * y ∈ toSubmodule
  lie3_mem' : ∀ {x : P} (y z : P), x ∈ toSubmodule → ⁅x, y, z⁆ ∈ toSubmodule

/-- A homomorphism of Poisson $(2\text{-}3)$-algebras over `R`. -/
structure NambuPoissonHom (R A B : Type*) [CommRing R]
    [NonUnitalCommRing A] [Module R A] [TernaryBracket A]
    [NonUnitalCommRing B] [Module R B] [TernaryBracket B] extends A →ₙₐ[R] B where
  map_lie3' : ∀ a b c : A, toFun ⁅a, b, c⁆ = ⁅toFun a, toFun b, toFun c⁆

instance {R A B : Type*} [CommRing R]
    [NonUnitalCommRing A] [Module R A] [TernaryBracket A]
    [NonUnitalCommRing B] [Module R B] [TernaryBracket B] :
    FunLike (NambuPoissonHom R A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with
    | mk f1 hf =>
      cases g with
      | mk g1 hg =>
        congr
        exact DFunLike.coe_injective h

/-- Simplicity of a Poisson $(2\text{-}3)$-algebra: nontrivial with only trivial ideals. -/
def IsNambuPoissonSimple (R P : Type*) [CommRing R] [NonUnitalCommRing P] [Module R P]
    [TernaryBracket P] [IsNambuPoissonAlgebra R P] : Prop :=
  Nontrivial P ∧ ∀ I : NambuPoissonIdeal R P, I.toSubmodule = ⊥ ∨ I.toSubmodule = ⊤

namespace NambuPoissonSubalgebra

variable {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P] [TernaryBracket P]

instance : SetLike (NambuPoissonSubalgebra R P) P where
  coe S := S.toSubmodule
  coe_injective S T h := by
    cases S
    cases T
    congr
    exact SetLike.coe_injective h

instance : AddSubgroupClass (NambuPoissonSubalgebra R P) P where
  add_mem {S} := S.toSubmodule.add_mem
  zero_mem {S} := S.toSubmodule.zero_mem
  neg_mem {S} := S.toSubmodule.neg_mem

instance : SMulMemClass (NambuPoissonSubalgebra R P) R P where
  smul_mem {S} r _ hx := S.toSubmodule.smul_mem r hx

@[simp] theorem mem_toSubmodule {S : NambuPoissonSubalgebra R P} {x : P} :
    x ∈ S.toSubmodule ↔ x ∈ S := Iff.rfl

theorem mul_mem (S : NambuPoissonSubalgebra R P) {a b : P} (ha : a ∈ S) (hb : b ∈ S) :
    a * b ∈ S := S.mul_mem' ha hb

theorem lie3_mem (S : NambuPoissonSubalgebra R P) {a b c : P}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : ⁅a, b, c⁆ ∈ S :=
  S.lie3_mem' ha hb hc

end NambuPoissonSubalgebra

namespace NambuPoissonIdeal

section Basic

variable {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P] [TernaryBracket P]

instance : SetLike (NambuPoissonIdeal R P) P where
  coe I := I.toSubmodule
  coe_injective I J h := by
    cases I
    cases J
    congr
    exact SetLike.coe_injective h

instance : AddSubgroupClass (NambuPoissonIdeal R P) P where
  add_mem {I} := I.toSubmodule.add_mem
  zero_mem {I} := I.toSubmodule.zero_mem
  neg_mem {I} := I.toSubmodule.neg_mem

instance : SMulMemClass (NambuPoissonIdeal R P) R P where
  smul_mem {I} r _ hx := I.toSubmodule.smul_mem r hx

@[simp] theorem mem_toSubmodule {I : NambuPoissonIdeal R P} {x : P} :
    x ∈ I.toSubmodule ↔ x ∈ I := Iff.rfl

@[simp] theorem toSubmodule_inj {I J : NambuPoissonIdeal R P} :
    I.toSubmodule = J.toSubmodule ↔ I = J :=
  ⟨fun h ↦ by cases I; cases J; congr, fun h ↦ by rw [h]⟩

instance : PartialOrder (NambuPoissonIdeal R P) :=
  PartialOrder.lift (fun I : NambuPoissonIdeal R P ↦ I.toSubmodule)
    (fun _ _ h ↦ toSubmodule_inj.mp h)

theorem mul_mem_right (I : NambuPoissonIdeal R P) {x : P} (y : P) (hx : x ∈ I) :
    x * y ∈ I := I.mul_mem_right' y hx

theorem mul_mem_left (I : NambuPoissonIdeal R P) (x : P) {y : P} (hy : y ∈ I) :
    x * y ∈ I := by
  rw [mul_comm]
  exact I.mul_mem_right x hy

theorem lie3_mem (I : NambuPoissonIdeal R P) {x : P} (y z : P) (hx : x ∈ I) :
    ⁅x, y, z⁆ ∈ I := I.lie3_mem' y z hx

theorem lie3_mem_mid [IsLie3Ring P] (I : NambuPoissonIdeal R P) (x : P) {y : P} (z : P)
    (hy : y ∈ I) : ⁅x, y, z⁆ ∈ I := by
  rw [← lie3_cyclic]
  exact I.lie3_mem z x hy

theorem lie3_mem_right [IsLie3Ring P] (I : NambuPoissonIdeal R P) (x y : P) {z : P}
    (hz : z ∈ I) : ⁅x, y, z⁆ ∈ I := by
  rw [← lie3_cyclic_twice]
  exact I.lie3_mem x y hz

instance [IsLie3Ring P] : Bot (NambuPoissonIdeal R P) where
  bot :=
    { toSubmodule := ⊥
      mul_mem_right' := fun y hx ↦ by
        rw [Submodule.mem_bot] at hx ⊢
        rw [hx, zero_mul]
      lie3_mem' := fun y z hx ↦ by
        rw [Submodule.mem_bot] at hx ⊢
        rw [hx, zero_lie3] }

@[simp] theorem bot_toSubmodule [IsLie3Ring P] :
    (⊥ : NambuPoissonIdeal R P).toSubmodule = ⊥ := rfl

@[simp] theorem mem_bot [IsLie3Ring P] {x : P} : x ∈ (⊥ : NambuPoissonIdeal R P) ↔ x = 0 :=
  Submodule.mem_bot R

instance [IsLie3Ring P] : Top (NambuPoissonIdeal R P) where
  top :=
    { toSubmodule := ⊤
      mul_mem_right' := fun _ _ ↦ trivial
      lie3_mem' := fun _ _ _ ↦ trivial }

@[simp] theorem top_toSubmodule [IsLie3Ring P] :
    (⊤ : NambuPoissonIdeal R P).toSubmodule = ⊤ := rfl

instance [IsLie3Ring P] : BoundedOrder (NambuPoissonIdeal R P) where
  bot_le I := bot_le (a := I.toSubmodule)
  le_top I := le_top (a := I.toSubmodule)

instance [IsNambuPoissonAlgebra R P] : Add (NambuPoissonIdeal R P) where
  add A B :=
    { toSubmodule := A.toSubmodule + B.toSubmodule
      mul_mem_right' := fun {x} y hx ↦ by
        rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
        rw [add_mul]
        exact Submodule.add_mem_sup (A.mul_mem_right y ha) (B.mul_mem_right y hb)
      lie3_mem' := fun {x} y z hx ↦ by
        rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
        rw [add_lie3]
        exact Submodule.add_mem_sup (A.lie3_mem y z ha) (B.lie3_mem y z hb) }

@[simp] theorem add_toSubmodule [IsNambuPoissonAlgebra R P] (A B : NambuPoissonIdeal R P) :
    (A + B).toSubmodule = A.toSubmodule + B.toSubmodule := rfl

private def rightMulLM [IsNambuPoissonAlgebra R P] (y : P) : P →ₗ[R] P where
  toFun x := x * y
  map_add' a b := add_mul a b y
  map_smul' r a := smul_mul_assoc r a y

private def lie3LeftLM [IsNambuPoissonAlgebra R P] (y z : P) : P →ₗ[R] P where
  toFun x := ⁅x, y, z⁆
  map_add' a b := add_lie3 a b y z
  map_smul' r a := smul_lie3 r a y z

instance [IsNambuPoissonAlgebra R P] : Mul (NambuPoissonIdeal R P) where
  mul A B :=
    { toSubmodule := NambuPoissonAlgebra.mulSubmodule R A.toSubmodule B.toSubmodule
      mul_mem_right' := fun {x} y hx ↦ by
        let M := NambuPoissonAlgebra.mulSubmodule R A.toSubmodule B.toSubmodule
        have hle : M ≤ M.comap (rightMulLM (R := R) y) :=
          NambuPoissonAlgebra.mulSubmodule_le.mpr fun a ha b hb ↦ by
            change (a * b) * y ∈ M
            rw [mul_assoc]
            exact NambuPoissonAlgebra.mul_mem_mulSubmodule ha (B.mul_mem_right y hb)
        exact hle hx
      lie3_mem' := fun {x} y z hx ↦ by
        let M := NambuPoissonAlgebra.mulSubmodule R A.toSubmodule B.toSubmodule
        have hle : M ≤ M.comap (lie3LeftLM (R := R) y z) :=
          NambuPoissonAlgebra.mulSubmodule_le.mpr fun a ha b hb ↦ by
            change ⁅a * b, y, z⁆ ∈ M
            rw [leibniz_lie3 (R := R) a b y z, mul_comm b ⁅a, y, z⁆]
            exact add_mem
              (NambuPoissonAlgebra.mul_mem_mulSubmodule (A.lie3_mem y z ha) hb)
              (NambuPoissonAlgebra.mul_mem_mulSubmodule ha (B.lie3_mem y z hb))
        exact hle hx }

@[simp] theorem mul_toSubmodule [IsNambuPoissonAlgebra R P] (A B : NambuPoissonIdeal R P) :
    (A * B).toSubmodule = NambuPoissonAlgebra.mulSubmodule R A.toSubmodule B.toSubmodule := rfl

end Basic

section Quotient

variable {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P] [TernaryBracket P]

/-- The quotient of a Poisson $(2\text{-}3)$-algebra `P` by a `NambuPoissonIdeal R P`. -/
def Quotient (I : NambuPoissonIdeal R P) : Type _ := P ⧸ I.toSubmodule

instance : HasQuotient P (NambuPoissonIdeal R P) := ⟨fun I ↦ Quotient I⟩

namespace Quotient

variable (I : NambuPoissonIdeal R P)

instance : AddCommGroup (P ⧸ I) :=
  inferInstanceAs (AddCommGroup (P ⧸ I.toSubmodule))

instance : Module R (P ⧸ I) :=
  inferInstanceAs (Module R (P ⧸ I.toSubmodule))

/-- The canonical quotient map `P → P ⧸ I`. -/
def mk : P → (P ⧸ I) := Submodule.Quotient.mk

theorem mk_surjective : Function.Surjective (mk I) :=
  Submodule.Quotient.mk_surjective I.toSubmodule

@[simp] theorem mk_zero : mk I 0 = 0 := rfl

@[simp] theorem mk_add (a b : P) : mk I (a + b) = mk I a + mk I b := rfl

@[simp] theorem mk_smul (r : R) (a : P) : mk I (r • a) = r • mk I a := rfl

theorem mk_eq_zero {a : P} : mk I a = 0 ↔ a ∈ I :=
  Submodule.Quotient.mk_eq_zero I.toSubmodule

theorem mul_rel {a₁ a₂ b₁ b₂ : P}
    (ha : (Submodule.quotientRel I.toSubmodule).r a₁ a₂)
    (hb : (Submodule.quotientRel I.toSubmodule).r b₁ b₂) :
    (Submodule.quotientRel I.toSubmodule).r (a₁ * b₁) (a₂ * b₂) := by
  rw [Submodule.quotientRel_def] at ha hb ⊢
  have hdecomp : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by
    rw [sub_mul, mul_sub]
    abel
  rw [hdecomp]
  exact add_mem (I.mul_mem_right b₁ ha) (I.mul_mem_left a₂ hb)

instance : Mul (P ⧸ I) where
  mul x y :=
    _root_.Quotient.liftOn₂ x y (fun a b ↦ mk I (a * b))
      fun _ _ _ _ ha hb ↦ _root_.Quotient.sound (mul_rel I ha hb)

@[simp] theorem mk_mul (a b : P) : mk I a * mk I b = mk I (a * b) := rfl

instance : NonUnitalCommRing (P ⧸ I) where
  mul_assoc x y z := by
    obtain ⟨a, rfl⟩ := mk_surjective I x
    obtain ⟨b, rfl⟩ := mk_surjective I y
    obtain ⟨c, rfl⟩ := mk_surjective I z
    simp [mul_assoc]
  mul_comm x y := by
    obtain ⟨a, rfl⟩ := mk_surjective I x
    obtain ⟨b, rfl⟩ := mk_surjective I y
    simp [mul_comm]
  left_distrib x y z := by
    obtain ⟨a, rfl⟩ := mk_surjective I x
    obtain ⟨b, rfl⟩ := mk_surjective I y
    obtain ⟨c, rfl⟩ := mk_surjective I z
    simp [← mk_add, left_distrib]
  right_distrib x y z := by
    obtain ⟨a, rfl⟩ := mk_surjective I x
    obtain ⟨b, rfl⟩ := mk_surjective I y
    obtain ⟨c, rfl⟩ := mk_surjective I z
    simp [← mk_add, right_distrib]
  zero_mul x := by
    obtain ⟨a, rfl⟩ := mk_surjective I x
    simp [← mk_zero]
  mul_zero x := by
    obtain ⟨a, rfl⟩ := mk_surjective I x
    simp [← mk_zero]

section Bracket

variable [IsNambuPoissonAlgebra R P]

theorem lie3_rel {a₁ a₂ b₁ b₂ c₁ c₂ : P}
    (ha : (Submodule.quotientRel I.toSubmodule).r a₁ a₂)
    (hb : (Submodule.quotientRel I.toSubmodule).r b₁ b₂)
    (hc : (Submodule.quotientRel I.toSubmodule).r c₁ c₂) :
    (Submodule.quotientRel I.toSubmodule).r ⁅a₁, b₁, c₁⁆ ⁅a₂, b₂, c₂⁆ := by
  rw [Submodule.quotientRel_def] at ha hb hc ⊢
  have hdecomp : ⁅a₁, b₁, c₁⁆ - ⁅a₂, b₂, c₂⁆ =
      ⁅a₁ - a₂, b₁, c₁⁆ + ⁅a₂, b₁ - b₂, c₁⁆ + ⁅a₂, b₂, c₁ - c₂⁆ := by
    rw [sub_lie3, lie3_sub_mid, lie3_sub_right]
    abel
  rw [hdecomp]
  exact add_mem (add_mem (I.lie3_mem b₁ c₁ ha) (I.lie3_mem_mid a₂ c₁ hb))
    (I.lie3_mem_right a₂ b₂ hc)

instance : TernaryBracket (P ⧸ I) where
  lie3 x y z :=
    _root_.Quotient.liftOn x
      (fun a ↦ _root_.Quotient.liftOn₂ y z (fun b c ↦ mk I ⁅a, b, c⁆)
        fun _ _ _ _ hb hc ↦ _root_.Quotient.sound
          (lie3_rel I ((Submodule.quotientRel I.toSubmodule).refl a) hb hc))
      fun _ _ ha ↦ by
        induction y using _root_.Quotient.ind with
        | _ b =>
          induction z using _root_.Quotient.ind with
          | _ c =>
            exact _root_.Quotient.sound (lie3_rel I ha
              ((Submodule.quotientRel I.toSubmodule).refl b)
              ((Submodule.quotientRel I.toSubmodule).refl c))

@[simp] theorem mk_lie3 (a b c : P) : ⁅mk I a, mk I b, mk I c⁆ = mk I ⁅a, b, c⁆ := rfl

instance : IsNambuPoissonAlgebra R (P ⧸ I) where
  add_lie3 x₁ x₂ y z := by
    obtain ⟨a₁, rfl⟩ := mk_surjective I x₁
    obtain ⟨a₂, rfl⟩ := mk_surjective I x₂
    obtain ⟨b, rfl⟩ := mk_surjective I y
    obtain ⟨c, rfl⟩ := mk_surjective I z
    simp [← mk_add, add_lie3]
  lie3_add_mid x y₁ y₂ z := by
    obtain ⟨a, rfl⟩ := mk_surjective I x
    obtain ⟨b₁, rfl⟩ := mk_surjective I y₁
    obtain ⟨b₂, rfl⟩ := mk_surjective I y₂
    obtain ⟨c, rfl⟩ := mk_surjective I z
    simp [← mk_add, lie3_add_mid]
  lie3_add_right x y z₁ z₂ := by
    obtain ⟨a, rfl⟩ := mk_surjective I x
    obtain ⟨b, rfl⟩ := mk_surjective I y
    obtain ⟨c₁, rfl⟩ := mk_surjective I z₁
    obtain ⟨c₂, rfl⟩ := mk_surjective I z₂
    simp [← mk_add, lie3_add_right]
  lie3_self_left_mid x y := by
    obtain ⟨a, rfl⟩ := mk_surjective I x
    obtain ⟨b, rfl⟩ := mk_surjective I y
    simp [lie3_self_left_mid]
  lie3_self_left_right x y := by
    obtain ⟨a, rfl⟩ := mk_surjective I x
    obtain ⟨b, rfl⟩ := mk_surjective I y
    simp [lie3_self_left_right]
  lie3_self_mid_right x y := by
    obtain ⟨a, rfl⟩ := mk_surjective I x
    obtain ⟨b, rfl⟩ := mk_surjective I y
    simp [lie3_self_mid_right]
  lie3_jacobi x₁ x₂ y₁ y₂ y₃ := by
    obtain ⟨a, rfl⟩ := mk_surjective I x₁
    obtain ⟨b, rfl⟩ := mk_surjective I x₂
    obtain ⟨u, rfl⟩ := mk_surjective I y₁
    obtain ⟨v, rfl⟩ := mk_surjective I y₂
    obtain ⟨w, rfl⟩ := mk_surjective I y₃
    simp only [mk_lie3, ← mk_add]
    rw [lie3_jacobi]
  smul_lie3 r x y z := by
    obtain ⟨a, rfl⟩ := mk_surjective I x
    obtain ⟨b, rfl⟩ := mk_surjective I y
    obtain ⟨c, rfl⟩ := mk_surjective I z
    simp [← mk_smul, smul_lie3]
  smul_assoc r x y := by
    obtain ⟨a, rfl⟩ := mk_surjective I x
    obtain ⟨b, rfl⟩ := mk_surjective I y
    change mk I ((r • a) * b) = mk I (r • (a * b))
    rw [smul_mul_assoc]
  smul_comm r x y := by
    obtain ⟨a, rfl⟩ := mk_surjective I x
    obtain ⟨b, rfl⟩ := mk_surjective I y
    change mk I (r • (a * b)) = mk I (a * (r • b))
    rw [mul_smul_comm]
  leibniz_lie3 x₁ x₂ y z := by
    obtain ⟨a₁, rfl⟩ := mk_surjective I x₁
    obtain ⟨a₂, rfl⟩ := mk_surjective I x₂
    obtain ⟨b, rfl⟩ := mk_surjective I y
    obtain ⟨c, rfl⟩ := mk_surjective I z
    simp only [mk_mul, mk_lie3, ← mk_add]
    rw [leibniz_lie3 (R := R)]

theorem isLie3Abelian_quotient_iff {I : NambuPoissonIdeal R P} :
    IsLie3Abelian (P ⧸ I) ↔ (Lie3Algebra.derivedIdeal R P).toSubmodule ≤ I.toSubmodule := by
  rw [isLie3Abelian_iff, Lie3Algebra.derivedIdeal, Lie3Algebra.bracketSubmodule_le]
  constructor
  · intro h a _ b _ c _
    exact (mk_eq_zero I).mp (h (mk I a) (mk I b) (mk I c))
  · intro h x y z
    obtain ⟨a, rfl⟩ := mk_surjective I x
    obtain ⟨b, rfl⟩ := mk_surjective I y
    obtain ⟨c, rfl⟩ := mk_surjective I z
    exact (mk_eq_zero I).mpr (h a trivial b trivial c trivial)

end Bracket

end Quotient

end Quotient

section MaximalIdeal

/-- Every nontrivial non-simple unital Poisson $(2\text{-}3)$-algebra over a commutative ring
admits a proper nonzero maximal Poisson $(2\text{-}3)$-ideal. -/
theorem exists_maximal_proper_nonzero {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    [Nontrivial P] [TernaryBracket P] [IsNambuPoissonAlgebra R P]
    (hns : ¬ IsNambuPoissonSimple R P) :
    ∃ M : NambuPoissonIdeal R P, M ≠ ⊥ ∧ M ≠ ⊤ ∧ IsCoatom M := by
  have hex : ∃ I₀ : NambuPoissonIdeal R P, I₀ ≠ ⊥ ∧ I₀ ≠ ⊤ := by
    by_contra h
    push Not at h
    apply hns
    refine ⟨inferInstance, fun I ↦ ?_⟩
    by_cases hbot : I = ⊥
    · left; rw [hbot, bot_toSubmodule]
    · right; rw [h I hbot, top_toSubmodule]
  obtain ⟨I₀, hI₀_bot, hI₀_top⟩ := hex
  have h1_notMem_iff : ∀ I : NambuPoissonIdeal R P, I ≠ ⊤ ↔ (1 : P) ∉ I := by
    intro I
    constructor
    · intro hne h1
      apply hne
      rw [← toSubmodule_inj, top_toSubmodule, eq_top_iff]
      intro x _
      rw [← one_mul x]
      exact I.mul_mem_right x h1
    · intro h1 htop
      exact h1 (by rw [htop]; trivial)
  let S : Set (NambuPoissonIdeal R P) := {I | I₀ ≤ I ∧ (1 : P) ∉ I}
  have hI₀_mem : I₀ ∈ S := ⟨le_rfl, (h1_notMem_iff I₀).mp hI₀_top⟩
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ I ∈ c, I ≤ ub := by
    intro c hcS hch I₁ hI₁
    let U : NambuPoissonIdeal R P :=
      { carrier := ⋃ I ∈ c, (I : Set P)
        zero_mem' := Set.mem_biUnion hI₁ (zero_mem I₁)
        add_mem' := by
          intro x y hx hy
          rcases Set.mem_iUnion₂.mp hx with ⟨Ix, hIx, hxI⟩
          rcases Set.mem_iUnion₂.mp hy with ⟨Iy, hIy, hyI⟩
          rcases hch.total hIx hIy with hle | hle
          · exact Set.mem_biUnion hIy (add_mem (hle hxI) hyI)
          · exact Set.mem_biUnion hIx (add_mem hxI (hle hyI))
        smul_mem' := by
          intro r x hx
          rcases Set.mem_iUnion₂.mp hx with ⟨Ix, hIx, hxI⟩
          exact Set.mem_biUnion hIx (SMulMemClass.smul_mem r hxI)
        mul_mem_right' := by
          intro x y hx
          rcases Set.mem_iUnion₂.mp hx with ⟨Ix, hIx, hxI⟩
          exact Set.mem_biUnion hIx (Ix.mul_mem_right y hxI)
        lie3_mem' := by
          intro x y z hx
          rcases Set.mem_iUnion₂.mp hx with ⟨Ix, hIx, hxI⟩
          exact Set.mem_biUnion hIx (Ix.lie3_mem y z hxI) }
    have hle_U : ∀ I ∈ c, I ≤ U := fun I hI x hx ↦ Set.mem_biUnion hI hx
    refine ⟨U, ⟨(hcS hI₁).1.trans (hle_U I₁ hI₁), ?_⟩, hle_U⟩
    intro h1
    rcases Set.mem_iUnion₂.mp h1 with ⟨I, hIc, h1I⟩
    exact (hcS hIc).2 h1I
  obtain ⟨M, hI₀M, hMmax⟩ := zorn_le_nonempty₀ S hchain I₀ hI₀_mem
  have hMS : M ∈ S := hMmax.prop
  have hM_bot : M ≠ ⊥ := fun h ↦ hI₀_bot (le_bot_iff.mp (h ▸ hI₀M))
  have hM_top : M ≠ ⊤ := (h1_notMem_iff M).mpr hMS.2
  refine ⟨M, hM_bot, hM_top, hM_top, fun J hMJ ↦ ?_⟩
  by_contra hJ_top
  have hJS : J ∈ S := ⟨hMS.1.trans hMJ.le, (h1_notMem_iff J).mp hJ_top⟩
  exact hMJ.not_ge (hMmax.le_of_ge hJS hMJ.le)

end MaximalIdeal

end NambuPoissonIdeal

namespace NambuPoissonSubalgebra

section Operations

variable {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P]
  [TernaryBracket P] [IsNambuPoissonAlgebra R P]

/-- Sum `A + B` of a subalgebra `A` and an ideal `B` as a `NambuPoissonSubalgebra`. -/
def addIdeal (A : NambuPoissonSubalgebra R P) (B : NambuPoissonIdeal R P) :
    NambuPoissonSubalgebra R P where
  toSubmodule := A.toSubmodule + B.toSubmodule
  mul_mem' {x y} hx hy := by
    rcases Submodule.mem_sup.mp hx with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    have h : (a₁ + b₁) * (a₂ + b₂) = a₁ * a₂ + (a₁ * b₂ + b₁ * a₂ + b₁ * b₂) := by
      rw [add_mul, mul_add, mul_add]
      abel
    rw [h]
    exact Submodule.add_mem_sup (A.mul_mem ha₁ ha₂)
      (add_mem (add_mem (B.mul_mem_left a₁ hb₂) (B.mul_mem_right a₂ hb₁))
        (B.mul_mem_right b₂ hb₁))
  lie3_mem' {x y z} hx hy hz := by
    rcases Submodule.mem_sup.mp hx with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    rcases Submodule.mem_sup.mp hz with ⟨a₃, ha₃, b₃, hb₃, rfl⟩
    rw [add_lie3, lie3_add_mid, lie3_add_mid, lie3_add_right, lie3_add_right,
      lie3_add_right, lie3_add_right]
    refine add_mem (add_mem (add_mem ?_ ?_) (add_mem ?_ ?_))
      (add_mem (add_mem ?_ ?_) (add_mem ?_ ?_))
    · exact Submodule.mem_sup_left (A.lie3_mem ha₁ ha₂ ha₃)
    · exact Submodule.mem_sup_right (B.lie3_mem_right a₁ a₂ hb₃)
    · exact Submodule.mem_sup_right (B.lie3_mem_mid a₁ a₃ hb₂)
    · exact Submodule.mem_sup_right (B.lie3_mem_mid a₁ b₃ hb₂)
    · exact Submodule.mem_sup_right (B.lie3_mem a₂ a₃ hb₁)
    · exact Submodule.mem_sup_right (B.lie3_mem a₂ b₃ hb₁)
    · exact Submodule.mem_sup_right (B.lie3_mem b₂ a₃ hb₁)
    · exact Submodule.mem_sup_right (B.lie3_mem b₂ b₃ hb₁)

@[simp] theorem addIdeal_toSubmodule (A : NambuPoissonSubalgebra R P) (B : NambuPoissonIdeal R P) :
    (A.addIdeal B).toSubmodule = A.toSubmodule + B.toSubmodule := rfl

private def rightMulLM (y : P) : P →ₗ[R] P where
  toFun x := x * y
  map_add' a b := add_mul a b y
  map_smul' r a := smul_mul_assoc r a y

private def lie3LeftLM (y z : P) : P →ₗ[R] P where
  toFun x := ⁅x, y, z⁆
  map_add' a b := add_lie3 a b y z
  map_smul' r a := smul_lie3 r a y z

/-- Product `AB` of a subalgebra `A` and an ideal `B` as a `NambuPoissonSubalgebra`. -/
def mulIdeal (A : NambuPoissonSubalgebra R P) (B : NambuPoissonIdeal R P) :
    NambuPoissonSubalgebra R P where
  toSubmodule := NambuPoissonAlgebra.mulSubmodule R A.toSubmodule B.toSubmodule
  mul_mem' {x y} hx hy := by
    let M := NambuPoissonAlgebra.mulSubmodule R A.toSubmodule B.toSubmodule
    have hAB_le_B : M ≤ B.toSubmodule :=
      NambuPoissonAlgebra.mulSubmodule_le.mpr fun a _ b hb ↦ B.mul_mem_left a hb
    have hyB : y ∈ B := hAB_le_B hy
    have hle : M ≤ M.comap (rightMulLM (R := R) y) :=
      NambuPoissonAlgebra.mulSubmodule_le.mpr fun a ha b _ ↦ by
        change (a * b) * y ∈ M
        rw [mul_assoc]
        exact NambuPoissonAlgebra.mul_mem_mulSubmodule ha (B.mul_mem_left b hyB)
    exact hle hx
  lie3_mem' {x y z} hx hy hz := by
    let M := NambuPoissonAlgebra.mulSubmodule R A.toSubmodule B.toSubmodule
    have hgen : ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B, ∀ a₃ ∈ A, ∀ b₃ ∈ B,
        ⁅a₁ * b₁, a₂ * b₂, a₃ * b₃⁆ ∈ M := by
      intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ a₃ ha₃ b₃ hb₃
      rw [leibniz_lie3 (R := R) a₁ b₁ (a₂ * b₂) (a₃ * b₃),
        leibniz_lie3_mid (R := R) a₁ a₂ b₂ (a₃ * b₃),
        leibniz_lie3_mid (R := R) b₁ a₂ b₂ (a₃ * b₃),
        leibniz_lie3_right (R := R) a₁ a₂ a₃ b₃,
        leibniz_lie3_right (R := R) a₁ b₂ a₃ b₃,
        leibniz_lie3_right (R := R) b₁ a₂ a₃ b₃,
        leibniz_lie3_right (R := R) b₁ b₂ a₃ b₃]
      simp only [mul_add]
      refine add_mem (add_mem (add_mem ?_ ?_) (add_mem ?_ ?_))
        (add_mem (add_mem ?_ ?_) (add_mem ?_ ?_))
      · rw [show b₁ * (b₂ * (b₃ * ⁅a₁, a₂, a₃⁆)) = ⁅a₁, a₂, a₃⁆ * (b₁ * (b₂ * b₃)) by
          rw [mul_comm ⁅a₁, a₂, a₃⁆, mul_assoc, mul_assoc]]
        exact NambuPoissonAlgebra.mul_mem_mulSubmodule (A.lie3_mem ha₁ ha₂ ha₃)
          (B.mul_mem_right (b₂ * b₃) hb₁)
      · rw [show b₁ * (b₂ * (a₃ * ⁅a₁, a₂, b₃⁆)) = a₃ * (b₁ * (b₂ * ⁅a₁, a₂, b₃⁆)) by
          rw [mul_left_comm b₂ a₃, mul_left_comm b₁ a₃]]
        exact NambuPoissonAlgebra.mul_mem_mulSubmodule ha₃
          (B.mul_mem_right (b₂ * ⁅a₁, a₂, b₃⁆) hb₁)
      · rw [show b₁ * (a₂ * (b₃ * ⁅a₁, b₂, a₃⁆)) = a₂ * (b₁ * (b₃ * ⁅a₁, b₂, a₃⁆)) by
          rw [mul_left_comm b₁ a₂]]
        exact NambuPoissonAlgebra.mul_mem_mulSubmodule ha₂
          (B.mul_mem_right (b₃ * ⁅a₁, b₂, a₃⁆) hb₁)
      · rw [show b₁ * (a₂ * (a₃ * ⁅a₁, b₂, b₃⁆)) = a₂ * (b₁ * (a₃ * ⁅a₁, b₂, b₃⁆)) by
          rw [mul_left_comm b₁ a₂]]
        exact NambuPoissonAlgebra.mul_mem_mulSubmodule ha₂
          (B.mul_mem_right (a₃ * ⁅a₁, b₂, b₃⁆) hb₁)
      · exact NambuPoissonAlgebra.mul_mem_mulSubmodule ha₁
          (B.mul_mem_right (b₃ * ⁅b₁, a₂, a₃⁆) hb₂)
      · exact NambuPoissonAlgebra.mul_mem_mulSubmodule ha₁
          (B.mul_mem_right (a₃ * ⁅b₁, a₂, b₃⁆) hb₂)
      · exact NambuPoissonAlgebra.mul_mem_mulSubmodule ha₁
          (B.mul_mem_left a₂ (B.mul_mem_right ⁅b₁, b₂, a₃⁆ hb₃))
      · exact NambuPoissonAlgebra.mul_mem_mulSubmodule ha₁
          (B.mul_mem_left a₂ (B.mul_mem_left a₃ (B.lie3_mem b₂ b₃ hb₁)))
    have hstep3 : ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B, ∀ z' ∈ M,
        ⁅a₁ * b₁, a₂ * b₂, z'⁆ ∈ M := by
      intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ z' hz'
      let f : P →ₗ[R] P :=
        { toFun := fun w ↦ ⁅a₁ * b₁, a₂ * b₂, w⁆
          map_add' := fun w₁ w₂ ↦ lie3_add_right _ _ w₁ w₂
          map_smul' := fun r w ↦ lie3_smul_right r _ _ w }
      have hle : M ≤ M.comap f :=
        NambuPoissonAlgebra.mulSubmodule_le.mpr fun a₃ ha₃ b₃ hb₃ ↦
          hgen a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ a₃ ha₃ b₃ hb₃
      exact hle hz'
    have hstep2 : ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ y' ∈ M, ⁅a₁ * b₁, y', z⁆ ∈ M := by
      intro a₁ ha₁ b₁ hb₁ y' hy'
      let f : P →ₗ[R] P :=
        { toFun := fun w ↦ ⁅a₁ * b₁, w, z⁆
          map_add' := fun w₁ w₂ ↦ lie3_add_mid _ w₁ w₂ _
          map_smul' := fun r w ↦ lie3_smul_mid r _ w _ }
      have hle : M ≤ M.comap f :=
        NambuPoissonAlgebra.mulSubmodule_le.mpr fun a₂ ha₂ b₂ hb₂ ↦
          hstep3 a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ z hz
      exact hle hy'
    have hstep1 : M ≤ M.comap (lie3LeftLM (R := R) y z) :=
      NambuPoissonAlgebra.mulSubmodule_le.mpr fun a₁ ha₁ b₁ hb₁ ↦ hstep2 a₁ ha₁ b₁ hb₁ y hy
    exact hstep1 hx

@[simp] theorem mulIdeal_toSubmodule (A : NambuPoissonSubalgebra R P) (B : NambuPoissonIdeal R P) :
    (A.mulIdeal B).toSubmodule = NambuPoissonAlgebra.mulSubmodule R A.toSubmodule B.toSubmodule :=
  rfl

end Operations

end NambuPoissonSubalgebra

/-! ### 3. Principal Right-Multiple Subalgebra and Center -/

namespace NambuPoissonAlgebra

section PrincipalAndCenter

variable {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P]
  [TernaryBracket P] [IsNambuPoissonAlgebra R P]

variable (R) in
/-- The principal right-multiple Poisson $(2\text{-}3)$-subalgebra `aP = {a * b | b ∈ P}`. -/
def principalMulSubalgebra (a : P) : NambuPoissonSubalgebra R P where
  carrier := {x : P | ∃ b : P, a * b = x}
  zero_mem' := ⟨0, mul_zero a⟩
  add_mem' := by
    rintro _ _ ⟨b₁, rfl⟩ ⟨b₂, rfl⟩
    exact ⟨b₁ + b₂, mul_add a b₁ b₂⟩
  smul_mem' := by
    rintro r _ ⟨b, rfl⟩
    exact ⟨r • b, mul_smul_comm r a b⟩
  mul_mem' := by
    rintro _ _ ⟨b₁, rfl⟩ ⟨b₂, rfl⟩
    exact ⟨b₁ * (a * b₂), (mul_assoc a b₁ (a * b₂)).symm⟩
  lie3_mem' := by
    rintro _ _ _ ⟨b₁, rfl⟩ ⟨b₂, rfl⟩ ⟨b₃, rfl⟩
    rw [leibniz_lie3 (R := R) a b₁ (a * b₂) (a * b₃),
      leibniz_lie3_mid (R := R) a a b₂ (a * b₃),
      leibniz_lie3_mid (R := R) b₁ a b₂ (a * b₃),
      leibniz_lie3_right (R := R) a a a b₃,
      leibniz_lie3_right (R := R) a b₂ a b₃,
      leibniz_lie3_right (R := R) b₁ a a b₃,
      leibniz_lie3_right (R := R) b₁ b₂ a b₃]
    simp only [lie3_self_left_mid, lie3_self_left_right, lie3_self_mid_right, mul_zero, zero_add,
      add_zero]
    refine ⟨a * b₁ * ⁅a, b₂, b₃⁆ + a * b₂ * ⁅b₁, a, b₃⁆ +
      a * b₃ * ⁅b₁, b₂, a⁆ + a * a * ⁅b₁, b₂, b₃⁆, ?_⟩
    simp only [mul_add]
    have h1 : a * (a * b₁ * ⁅a, b₂, b₃⁆) = b₁ * (a * (a * ⁅a, b₂, b₃⁆)) := by
      rw [mul_assoc a b₁, mul_left_comm a b₁, mul_left_comm a b₁]
    have h2 : a * (a * b₂ * ⁅b₁, a, b₃⁆) = a * (b₂ * (a * ⁅b₁, a, b₃⁆)) := by
      rw [mul_assoc a b₂, mul_left_comm a b₂]
    have h3 : a * (a * b₃ * ⁅b₁, b₂, a⁆) = a * (a * (b₃ * ⁅b₁, b₂, a⁆)) := by
      rw [mul_assoc a b₃]
    have h4 : a * (a * a * ⁅b₁, b₂, b₃⁆) = a * (a * (a * ⁅b₁, b₂, b₃⁆)) := by
      rw [mul_assoc a a]
    rw [h1, h2, h3, h4]
    abel

@[simp] theorem mem_principalMulSubalgebra_iff {a x : P} :
    x ∈ principalMulSubalgebra R a ↔ ∃ b : P, a * b = x := Iff.rfl

theorem mul_mem_principalMulSubalgebra_right {a x : P} (hx : x ∈ principalMulSubalgebra R a)
    (c : P) : x * c ∈ principalMulSubalgebra R a := by
  rcases hx with ⟨b, rfl⟩
  exact ⟨b * c, (mul_assoc a b c).symm⟩

theorem mul_mem_principalMulSubalgebra_left {a x : P} (hx : x ∈ principalMulSubalgebra R a)
    (c : P) : c * x ∈ principalMulSubalgebra R a := by
  rw [mul_comm]
  exact mul_mem_principalMulSubalgebra_right hx c

variable (R P) in
/-- The center `{a : P | ∀ b c : P, ⁅a, b, c⁆ = 0}` as a `NambuPoissonSubalgebra R P`. -/
def center : NambuPoissonSubalgebra R P where
  toSubmodule := (Lie3Algebra.center R P).toSubmodule
  mul_mem' {a b} ha hb c d := by
    rw [leibniz_lie3 (R := R) a b c d, Lie3Algebra.mem_center_iff.mp ha,
      Lie3Algebra.mem_center_iff.mp hb, mul_zero, mul_zero, add_zero]
  lie3_mem' {a b c} ha _ _ d e := by
    rw [Lie3Algebra.mem_center_iff.mp ha, zero_lie3]

@[simp] theorem mem_center_iff {a : P} : a ∈ center R P ↔ ∀ b c : P, ⁅a, b, c⁆ = 0 := Iff.rfl

@[simp] theorem center_toSubmodule :
    (center R P).toSubmodule = (Lie3Algebra.center R P).toSubmodule := rfl

end PrincipalAndCenter

section UnitalCenter

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
  [TernaryBracket P] [IsNambuPoissonAlgebra R P]
include R

theorem one_mem_center : (1 : P) ∈ center R P := by
  rw [mem_center_iff]
  intro b c
  have h : ⁅(1 : P), b, c⁆ = ⁅(1 : P), b, c⁆ + ⁅(1 : P), b, c⁆ := by
    conv_lhs => rw [← one_mul (1 : P)]
    rw [leibniz_lie3 (R := R), one_mul]
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem algebraMap_mem_center (r : R) : algebraMap R P r ∈ center R P := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact SMulMemClass.smul_mem r (one_mem_center (R := R))

end UnitalCenter

end NambuPoissonAlgebra

/-! ### 4. Unitization of a Poisson $(2\text{-}3)$-Algebra and Canonical Action -/

namespace Unitization

section Action

variable {R A : Type*} [CommRing R] [NonUnitalCommRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The canonical module action `(r, a) • x = r • x + a * x` of `Unitization R A` on `A`. -/
instance instModuleSelf : Module (Unitization R A) A where
  smul u x := u.fst • x + u.snd * x
  one_smul x := by
    change (1 : R) • x + (0 : A) * x = x
    rw [one_smul, zero_mul, add_zero]
  mul_smul u v x := by
    change (u.fst * v.fst) • x + (u.fst • v.snd + v.fst • u.snd + u.snd * v.snd) * x =
      u.fst • (v.fst • x + v.snd * x) + u.snd * (v.fst • x + v.snd * x)
    rw [mul_smul, smul_add, mul_add, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, mul_assoc]
    abel
  smul_zero u := by
    change u.fst • (0 : A) + u.snd * 0 = 0
    rw [smul_zero, mul_zero, add_zero]
  smul_add u x y := by
    change u.fst • (x + y) + u.snd * (x + y) =
      (u.fst • x + u.snd * x) + (u.fst • y + u.snd * y)
    rw [smul_add, mul_add]
    abel
  add_smul u v x := by
    change (u.fst + v.fst) • x + (u.snd + v.snd) * x =
      (u.fst • x + u.snd * x) + (v.fst • x + v.snd * x)
    rw [add_smul, add_mul]
    abel
  zero_smul x := by
    change (0 : R) • x + (0 : A) * x = 0
    rw [zero_smul, zero_mul, add_zero]

@[simp] theorem smul_def (u : Unitization R A) (x : A) :
    u • x = u.fst • x + u.snd * x := rfl

@[simp] theorem inr_smul_eq_mul (a x : A) : (a : Unitization R A) • x = a * x := by
  change (0 : R) • x + a * x = a * x
  rw [zero_smul, zero_add]

theorem inr_smul_self (u : Unitization R A) (x : A) :
    Unitization.inr (R := R) (u • x) = u * Unitization.inr (R := R) x := by
  ext
  · change (0 : R) = u.fst * 0
    rw [mul_zero]
  · change u.fst • x + u.snd * x = u.fst • x + (0 : R) • u.snd + u.snd * x
    rw [zero_smul, add_zero]

end Action

section Bracket

variable {R A : Type*} [Zero R] [TernaryBracket A]

instance instTernaryBracket : TernaryBracket (Unitization R A) where
  lie3 x y z := inr ⁅x.snd, y.snd, z.snd⁆

@[simp] theorem fst_lie3 (x y z : Unitization R A) : ⁅x, y, z⁆.fst = 0 := rfl

@[simp] theorem snd_lie3 (x y z : Unitization R A) : ⁅x, y, z⁆.snd = ⁅x.snd, y.snd, z.snd⁆ := rfl

@[simp] theorem inr_lie3 (a b c : A) :
    Unitization.inr (R := R) ⁅a, b, c⁆ =
      ⁅Unitization.inr (R := R) a, Unitization.inr (R := R) b, Unitization.inr (R := R) c⁆ := rfl

end Bracket

section NambuPoisson

variable {R A : Type*} [CommRing R] [NonUnitalCommRing A] [Module R A]
  [TernaryBracket A] [IsNambuPoissonAlgebra R A]

instance instIsNambuPoissonAlgebra : IsNambuPoissonAlgebra R (Unitization R A) where
  add_lie3 x₁ x₂ y z := by ext <;> simp [add_lie3]
  lie3_add_mid x y₁ y₂ z := by ext <;> simp [lie3_add_mid]
  lie3_add_right x y z₁ z₂ := by ext <;> simp [lie3_add_right]
  lie3_self_left_mid x y := by ext <;> simp [lie3_self_left_mid]
  lie3_self_left_right x y := by ext <;> simp [lie3_self_left_right]
  lie3_self_mid_right x y := by ext <;> simp [lie3_self_mid_right]
  lie3_jacobi a b x y z := by
    ext
    · simp
    · simp only [snd_lie3, snd_add]
      rw [lie3_jacobi]
  smul_lie3 r x y z := by ext <;> simp [smul_lie3]
  leibniz_lie3 x₁ x₂ y z := by
    ext
    · simp
    · change ⁅x₁.fst • x₂.snd + x₂.fst • x₁.snd + x₁.snd * x₂.snd, y.snd, z.snd⁆ =
        x₂.fst • ⁅x₁.snd, y.snd, z.snd⁆ + (0 : R) • x₂.snd + x₂.snd * ⁅x₁.snd, y.snd, z.snd⁆ +
        (x₁.fst • ⁅x₂.snd, y.snd, z.snd⁆ + (0 : R) • x₁.snd + x₁.snd * ⁅x₂.snd, y.snd, z.snd⁆)
      rw [add_lie3, add_lie3, smul_lie3, smul_lie3, leibniz_lie3 (R := R), zero_smul, zero_smul,
        add_zero, add_zero]
      abel

variable (R A)

/-- The canonical embedding `A → Unitization R A` as a `NambuPoissonHom`. -/
def inrNambuPoissonHom : NambuPoissonHom R A (Unitization R A) where
  toNonUnitalAlgHom := Unitization.inrNonUnitalAlgHom R A
  map_lie3' _ _ _ := rfl

theorem inrNambuPoissonHom_injective : Function.Injective (inrNambuPoissonHom R A) :=
  Unitization.inr_injective

/-- The range of `inrNambuPoissonHom R A` as a `NambuPoissonIdeal` of `Unitization R A`. -/
def inrRangeIdeal : NambuPoissonIdeal R (Unitization R A) where
  carrier := Set.range (inrNambuPoissonHom R A)
  zero_mem' := ⟨0, Unitization.inr_zero R⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, Unitization.inr_add R a b⟩
  smul_mem' := by
    rintro r _ ⟨a, rfl⟩
    exact ⟨r • a, Unitization.inr_smul R r a⟩
  mul_mem_right' := by
    rintro _ y ⟨a, rfl⟩
    refine ⟨y.fst • a + a * y.snd, ?_⟩
    ext
    · change (0 : R) = (0 : R) * y.fst
      rw [zero_mul]
    · change y.fst • a + a * y.snd = (0 : R) • y.snd + y.fst • a + a * y.snd
      rw [zero_smul, zero_add]
  lie3_mem' := by
    rintro _ y z ⟨a, rfl⟩
    exact ⟨⁅a, y.snd, z.snd⁆, rfl⟩

theorem coe_inrRangeIdeal :
    (inrRangeIdeal R A : Set (Unitization R A)) = Set.range (inrNambuPoissonHom R A) := rfl

end NambuPoisson

end Unitization

/-! ### 5. Finite-Product and Positive-Power Derivation Formulas -/

namespace NambuPoissonAlgebra

section UnitalProducts

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
  [TernaryBracket P] [IsNambuPoissonAlgebra R P]
include R

theorem lie3_prod_left {k : ℕ} (a : Fin k → P) (b c : P) :
    ⁅∏ i, a i, b, c⁆ = ∑ i, (∏ τ ∈ Finset.univ.erase i, a τ) * ⁅a i, b, c⁆ := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty]
    exact mem_center_iff.mp (one_mem_center (R := R)) b c
  | succ k ih =>
    rw [Fin.prod_univ_succ, leibniz_lie3 (R := R), ih, Finset.mul_sum, Fin.sum_univ_succ]
    congr 1
    · congr 1
      have hsub : (Finset.univ.erase (0 : Fin (k + 1))) =
          Finset.univ.map ⟨Fin.succ, Fin.succ_injective k⟩ := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
          Function.Embedding.coeFn_mk, true_and]
        exact ⟨fun hj ↦ ⟨j.pred hj, Fin.succ_pred j hj⟩, fun ⟨i, hi⟩ ↦ hi ▸ Fin.succ_ne_zero i⟩
      rw [hsub, Finset.prod_map]
      rfl
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc]
      congr 1
      have hsub : (Finset.univ.erase i.succ) =
          insert (0 : Fin (k + 1))
            ((Finset.univ.erase i).map ⟨Fin.succ, Fin.succ_injective k⟩) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
          Finset.mem_map, Function.Embedding.coeFn_mk]
        refine Fin.cases (by simp [Ne.symm (Fin.succ_ne_zero i)]) (fun m ↦ ?_) j
        simp [Fin.succ_inj]
      rw [hsub, Finset.prod_insert (by simp), Finset.prod_map]
      rfl

theorem lie3_prod_mid {s : ℕ} (a : P) (b : Fin s → P) (c : P) :
    ⁅a, ∏ j, b j, c⁆ = ∑ j, (∏ μ ∈ Finset.univ.erase j, b μ) * ⁅a, b j, c⁆ := by
  rw [← lie3_cyclic, lie3_prod_left (R := R)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [lie3_cyclic]

theorem lie3_prod_right {t : ℕ} (a b : P) (c : Fin t → P) :
    ⁅a, b, ∏ r, c r⁆ = ∑ r, (∏ ν ∈ Finset.univ.erase r, c ν) * ⁅a, b, c r⁆ := by
  rw [← lie3_cyclic_twice, lie3_prod_left (R := R)]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [lie3_cyclic_twice]

theorem lie3_prod_prod_prod {k s t : ℕ} (a : Fin k → P) (b : Fin s → P) (c : Fin t → P) :
    ⁅∏ i, a i, ∏ j, b j, ∏ r, c r⁆ =
      ∑ i, ∑ j, ∑ r,
        (∏ τ ∈ Finset.univ.erase i, a τ) * (∏ μ ∈ Finset.univ.erase j, b μ) *
        (∏ ν ∈ Finset.univ.erase r, c ν) * ⁅a i, b j, c r⁆ := by
  rw [lie3_prod_left (R := R)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lie3_prod_mid (R := R), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lie3_prod_right (R := R), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

theorem lie3_pow_pow_pow (a b c : P) {k s t : ℕ} (_hk : 1 ≤ k) (_hs : 1 ≤ s) (_ht : 1 ≤ t) :
    ⁅a ^ k, b ^ s, c ^ t⁆ =
      (k * s * t) • (a ^ (k - 1) * b ^ (s - 1) * c ^ (t - 1) * ⁅a, b, c⁆) := by
  have ha : a ^ k = ∏ _ : Fin k, a := by simp
  have hb : b ^ s = ∏ _ : Fin s, b := by simp
  have hc : c ^ t = ∏ _ : Fin t, c := by simp
  rw [ha, hb, hc, lie3_prod_prod_prod (R := R)]
  have hterm : ∀ (i : Fin k) (j : Fin s) (r : Fin t),
      (∏ _ ∈ Finset.univ.erase i, a) * (∏ _ ∈ Finset.univ.erase j, b) *
      (∏ _ ∈ Finset.univ.erase r, c) * ⁅a, b, c⁆ =
        a ^ (k - 1) * b ^ (s - 1) * c ^ (t - 1) * ⁅a, b, c⁆ := fun i j r ↦ by
    simp [Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← mul_nsmul]
  congr 1
  ring

end UnitalProducts

section NonUnitalProducts

/-- Non-unital finite product `a 0 * a 1 * ⋯ * a k` of a nonempty tuple in `P`. -/
def nonUnitalProd {P : Type*} [Mul P] : {k : ℕ} → (Fin (k + 1) → P) → P
  | 0, a => a 0
  | _ + 1, a => a 0 * nonUnitalProd (fun i ↦ a i.succ)

/-- Non-unital `(k + 1)`-st power of an element `a : P`. -/
def nonUnitalPow {P : Type*} [Mul P] (a : P) (k : ℕ) : P :=
  nonUnitalProd (fun _ : Fin (k + 1) ↦ a)

variable {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P]
  [TernaryBracket P] [IsNambuPoissonAlgebra R P]

private lemma inr_nonUnitalProd {k : ℕ} (a : Fin (k + 1) → P) :
    Unitization.inr (R := R) (nonUnitalProd a) = ∏ i, Unitization.inr (R := R) (a i) := by
  induction k with
  | zero => simp [nonUnitalProd]
  | succ k ih =>
    rw [nonUnitalProd, Unitization.inr_mul, ih]
    exact (Fin.prod_univ_succ fun i ↦ Unitization.inr (R := R) (a i)).symm

private lemma inr_nonUnitalPow (a : P) (k : ℕ) :
    Unitization.inr (R := R) (nonUnitalPow a k) = (Unitization.inr (R := R) a) ^ (k + 1) := by
  rw [nonUnitalPow, inr_nonUnitalProd (R := R)]
  simp

variable (R)

theorem lie3_nonUnitalProd_left {k : ℕ} (a : Fin (k + 1) → P) (b c : P) :
    ⁅nonUnitalProd a, b, c⁆ =
      ∑ i, (∏ τ ∈ Finset.univ.erase i, (a τ : Unitization R P)) • ⁅a i, b, c⁆ := by
  apply Unitization.inr_injective (R := R)
  rw [Unitization.inr_lie3, inr_nonUnitalProd (R := R), lie3_prod_left (R := R)]
  rw [show Unitization.inr (R := R)
      (∑ i, (∏ τ ∈ Finset.univ.erase i, (a τ : Unitization R P)) • ⁅a i, b, c⁆) =
      ∑ i, Unitization.inr (R := R)
        ((∏ τ ∈ Finset.univ.erase i, (a τ : Unitization R P)) • ⁅a i, b, c⁆) from
    map_sum (Unitization.inrNonUnitalAlgHom R P) _ _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Unitization.inr_smul_self, Unitization.inr_lie3]

theorem lie3_nonUnitalProd_mid {s : ℕ} (a : P) (b : Fin (s + 1) → P) (c : P) :
    ⁅a, nonUnitalProd b, c⁆ =
      ∑ j, (∏ μ ∈ Finset.univ.erase j, (b μ : Unitization R P)) • ⁅a, b j, c⁆ := by
  rw [← lie3_cyclic, lie3_nonUnitalProd_left R]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [lie3_cyclic]

theorem lie3_nonUnitalProd_right {t : ℕ} (a b : P) (c : Fin (t + 1) → P) :
    ⁅a, b, nonUnitalProd c⁆ =
      ∑ r, (∏ ν ∈ Finset.univ.erase r, (c ν : Unitization R P)) • ⁅a, b, c r⁆ := by
  rw [← lie3_cyclic_twice, lie3_nonUnitalProd_left R]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [lie3_cyclic_twice]

theorem lie3_nonUnitalProd_prod_prod {k s t : ℕ} (a : Fin (k + 1) → P)
    (b : Fin (s + 1) → P) (c : Fin (t + 1) → P) :
    ⁅nonUnitalProd a, nonUnitalProd b, nonUnitalProd c⁆ =
      ∑ i, ∑ j, ∑ r,
        ((∏ τ ∈ Finset.univ.erase i, (a τ : Unitization R P)) *
         (∏ μ ∈ Finset.univ.erase j, (b μ : Unitization R P)) *
         (∏ ν ∈ Finset.univ.erase r, (c ν : Unitization R P))) • ⁅a i, b j, c r⁆ := by
  apply Unitization.inr_injective (R := R)
  rw [Unitization.inr_lie3, inr_nonUnitalProd (R := R), inr_nonUnitalProd (R := R),
    inr_nonUnitalProd (R := R), lie3_prod_prod_prod (R := R)]
  change _ = (Unitization.inrNonUnitalAlgHom R P) _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change _ = Unitization.inr (R := R) _
  rw [Unitization.inr_smul_self, Unitization.inr_lie3]

theorem lie3_nonUnitalPow (a b c : P) (k s t : ℕ) :
    ⁅nonUnitalPow a k, nonUnitalPow b s, nonUnitalPow c t⁆ =
      ((k + 1) * (s + 1) * (t + 1)) •
        (((a : Unitization R P) ^ k * (b : Unitization R P) ^ s * (c : Unitization R P) ^ t) •
          ⁅a, b, c⁆) := by
  apply Unitization.inr_injective (R := R)
  rw [Unitization.inr_lie3, inr_nonUnitalPow (R := R), inr_nonUnitalPow (R := R),
    inr_nonUnitalPow (R := R),
    lie3_pow_pow_pow (R := R) _ _ _ (Nat.le_add_left 1 k) (Nat.le_add_left 1 s)
      (Nat.le_add_left 1 t)]
  simp only [Nat.add_sub_cancel]
  change _ = (Unitization.inrNonUnitalAlgHom R P) _
  rw [map_nsmul]
  change _ = ((k + 1) * (s + 1) * (t + 1)) •
    Unitization.inr (R := R) (((a : Unitization R P) ^ k * (b : Unitization R P) ^ s *
      (c : Unitization R P) ^ t) • ⁅a, b, c⁆)
  rw [Unitization.inr_smul_self, Unitization.inr_lie3]

end NonUnitalProducts

end NambuPoissonAlgebra
