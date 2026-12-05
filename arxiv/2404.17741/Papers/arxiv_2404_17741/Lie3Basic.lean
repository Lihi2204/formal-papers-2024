module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Tactic.Abel

/-!
# Filippov $3$-Lie Algebras (Local Compatibility Module)

Self-contained definitions and basic API for Filippov $3$-Lie algebras, ideals, quotients,
centers, and derived ideals.
-/

@[expose] public section

/-! ### 1. Ternary Bracket and Filippov $3$-Lie Algebras -/

/-- A type carrying a ternary bracket operation `⁅a, b, c⁆`. -/
class TernaryBracket (L : Type*) where
  lie3 : L → L → L → L

namespace TernaryBracket

/-- Scoped notation `⁅a, b, c⁆` for `TernaryBracket.lie3 a b c`. -/
scoped notation "⁅" a ", " b ", " c "⁆" => TernaryBracket.lie3 a b c

end TernaryBracket

open scoped TernaryBracket

/-- Ring-free axioms of a Filippov $3$-Lie ring (additive trilinearity, characteristic-free
alternation, and the fundamental / Filippov–Jacobi identity). -/
class IsLie3Ring (L : Type*) [AddCommGroup L] [TernaryBracket L] : Prop where
  add_lie3 : ∀ a₁ a₂ b c : L, ⁅a₁ + a₂, b, c⁆ = ⁅a₁, b, c⁆ + ⁅a₂, b, c⁆
  lie3_add_mid : ∀ a b₁ b₂ c : L, ⁅a, b₁ + b₂, c⁆ = ⁅a, b₁, c⁆ + ⁅a, b₂, c⁆
  lie3_add_right : ∀ a b c₁ c₂ : L, ⁅a, b, c₁ + c₂⁆ = ⁅a, b, c₁⁆ + ⁅a, b, c₂⁆
  lie3_self_left_mid : ∀ a b : L, ⁅a, a, b⁆ = 0
  lie3_self_left_right : ∀ a b : L, ⁅a, b, a⁆ = 0
  lie3_self_mid_right : ∀ a b : L, ⁅a, b, b⁆ = 0
  lie3_jacobi : ∀ a b x y z : L,
    ⁅a, b, ⁅x, y, z⁆⁆ = ⁅⁅a, b, x⁆, y, z⁆ + ⁅x, ⁅a, b, y⁆, z⁆ + ⁅x, y, ⁅a, b, z⁆⁆

/-- A Filippov $3$-Lie algebra over a commutative ring `R`. -/
class IsLie3Algebra (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L]
    [TernaryBracket L] : Prop extends IsLie3Ring L where
  smul_lie3 : ∀ (r : R) (a b c : L), ⁅r • a, b, c⁆ = r • ⁅a, b, c⁆

/-- Predicate asserting that a ternary bracket vanishes identically. -/
class IsLie3Abelian (L : Type*) [Zero L] [TernaryBracket L] : Prop where
  lie3_eq_zero : ∀ a b c : L, ⁅a, b, c⁆ = 0

theorem isLie3Abelian_iff {L : Type*} [Zero L] [TernaryBracket L] :
    IsLie3Abelian L ↔ ∀ a b c : L, ⁅a, b, c⁆ = 0 :=
  ⟨fun h ↦ h.lie3_eq_zero, fun h ↦ ⟨h⟩⟩

section BasicIdentities

variable {L : Type*} [AddCommGroup L] [TernaryBracket L] [IsLie3Ring L]

theorem add_lie3 (a₁ a₂ b c : L) : ⁅a₁ + a₂, b, c⁆ = ⁅a₁, b, c⁆ + ⁅a₂, b, c⁆ :=
  IsLie3Ring.add_lie3 a₁ a₂ b c

theorem lie3_add_mid (a b₁ b₂ c : L) : ⁅a, b₁ + b₂, c⁆ = ⁅a, b₁, c⁆ + ⁅a, b₂, c⁆ :=
  IsLie3Ring.lie3_add_mid a b₁ b₂ c

theorem lie3_add_right (a b c₁ c₂ : L) : ⁅a, b, c₁ + c₂⁆ = ⁅a, b, c₁⁆ + ⁅a, b, c₂⁆ :=
  IsLie3Ring.lie3_add_right a b c₁ c₂

@[simp] theorem lie3_self_left_mid (a b : L) : ⁅a, a, b⁆ = 0 :=
  IsLie3Ring.lie3_self_left_mid a b

@[simp] theorem lie3_self_left_right (a b : L) : ⁅a, b, a⁆ = 0 :=
  IsLie3Ring.lie3_self_left_right a b

@[simp] theorem lie3_self_mid_right (a b : L) : ⁅a, b, b⁆ = 0 :=
  IsLie3Ring.lie3_self_mid_right a b

theorem lie3_jacobi (a b x y z : L) :
    ⁅a, b, ⁅x, y, z⁆⁆ = ⁅⁅a, b, x⁆, y, z⁆ + ⁅x, ⁅a, b, y⁆, z⁆ + ⁅x, y, ⁅a, b, z⁆⁆ :=
  IsLie3Ring.lie3_jacobi a b x y z

@[simp] theorem zero_lie3 (b c : L) : ⁅(0 : L), b, c⁆ = 0 := by
  have h : ⁅(0 : L), b, c⁆ + ⁅(0 : L), b, c⁆ = ⁅(0 : L), b, c⁆ + 0 := by
    rw [← add_lie3, add_zero, add_zero]
  exact add_left_cancel h

@[simp] theorem lie3_zero_mid (a c : L) : ⁅a, (0 : L), c⁆ = 0 := by
  have h : ⁅a, (0 : L), c⁆ + ⁅a, (0 : L), c⁆ = ⁅a, (0 : L), c⁆ + 0 := by
    rw [← lie3_add_mid, add_zero, add_zero]
  exact add_left_cancel h

@[simp] theorem lie3_zero_right (a b : L) : ⁅a, b, (0 : L)⁆ = 0 := by
  have h : ⁅a, b, (0 : L)⁆ + ⁅a, b, (0 : L)⁆ = ⁅a, b, (0 : L)⁆ + 0 := by
    rw [← lie3_add_right, add_zero, add_zero]
  exact add_left_cancel h

@[simp] theorem neg_lie3 (a b c : L) : ⁅-a, b, c⁆ = -⁅a, b, c⁆ :=
  eq_neg_of_add_eq_zero_left <| by rw [← add_lie3, neg_add_cancel, zero_lie3]

@[simp] theorem lie3_neg_mid (a b c : L) : ⁅a, -b, c⁆ = -⁅a, b, c⁆ :=
  eq_neg_of_add_eq_zero_left <| by rw [← lie3_add_mid, neg_add_cancel, lie3_zero_mid]

@[simp] theorem lie3_neg_right (a b c : L) : ⁅a, b, -c⁆ = -⁅a, b, c⁆ :=
  eq_neg_of_add_eq_zero_left <| by rw [← lie3_add_right, neg_add_cancel, lie3_zero_right]

theorem sub_lie3 (a₁ a₂ b c : L) : ⁅a₁ - a₂, b, c⁆ = ⁅a₁, b, c⁆ - ⁅a₂, b, c⁆ := by
  rw [sub_eq_add_neg, add_lie3, neg_lie3, sub_eq_add_neg]

theorem lie3_sub_mid (a b₁ b₂ c : L) : ⁅a, b₁ - b₂, c⁆ = ⁅a, b₁, c⁆ - ⁅a, b₂, c⁆ := by
  rw [sub_eq_add_neg, lie3_add_mid, lie3_neg_mid, sub_eq_add_neg]

theorem lie3_sub_right (a b c₁ c₂ : L) : ⁅a, b, c₁ - c₂⁆ = ⁅a, b, c₁⁆ - ⁅a, b, c₂⁆ := by
  rw [sub_eq_add_neg, lie3_add_right, lie3_neg_right, sub_eq_add_neg]

theorem lie3_swap_left_mid (a b c : L) : ⁅b, a, c⁆ = -⁅a, b, c⁆ := by
  have h : ⁅a, b, c⁆ + ⁅b, a, c⁆ = 0 := by
    have h0 := lie3_self_left_mid (a + b) c
    rw [add_lie3, lie3_add_mid, lie3_add_mid, lie3_self_left_mid, lie3_self_left_mid,
      zero_add, add_zero] at h0
    exact h0
  exact eq_neg_of_add_eq_zero_right h

theorem lie3_swap_left_right (a b c : L) : ⁅c, b, a⁆ = -⁅a, b, c⁆ := by
  have h : ⁅a, b, c⁆ + ⁅c, b, a⁆ = 0 := by
    have h0 := lie3_self_left_right (a + c) b
    rw [add_lie3, lie3_add_right, lie3_add_right, lie3_self_left_right, lie3_self_left_right,
      zero_add, add_zero] at h0
    exact h0
  exact eq_neg_of_add_eq_zero_right h

theorem lie3_swap_mid_right (a b c : L) : ⁅a, c, b⁆ = -⁅a, b, c⁆ := by
  have h : ⁅a, b, c⁆ + ⁅a, c, b⁆ = 0 := by
    have h0 := lie3_self_mid_right a (b + c)
    rw [lie3_add_mid, lie3_add_right, lie3_add_right, lie3_self_mid_right, lie3_self_mid_right,
      zero_add, add_zero] at h0
    exact h0
  exact eq_neg_of_add_eq_zero_right h

theorem lie3_cyclic (a b c : L) : ⁅b, c, a⁆ = ⁅a, b, c⁆ := by
  rw [lie3_swap_mid_right b a c, lie3_swap_left_mid a b c, neg_neg]

theorem lie3_cyclic_twice (a b c : L) : ⁅c, a, b⁆ = ⁅a, b, c⁆ := by
  rw [lie3_cyclic, lie3_cyclic]

theorem sum_lie3 {ι : Type*} (s : Finset ι) (f : ι → L) (b c : L) :
    ⁅∑ i ∈ s, f i, b, c⁆ = ∑ i ∈ s, ⁅f i, b, c⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_lie3, ih, Finset.sum_insert ha]

theorem lie3_sum_mid {ι : Type*} (a : L) (s : Finset ι) (f : ι → L) (c : L) :
    ⁅a, ∑ i ∈ s, f i, c⁆ = ∑ i ∈ s, ⁅a, f i, c⁆ := by
  rw [← lie3_cyclic, sum_lie3]
  exact Finset.sum_congr rfl fun i _ ↦ lie3_cyclic _ _ _

theorem lie3_sum_right {ι : Type*} (a b : L) (s : Finset ι) (f : ι → L) :
    ⁅a, b, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅a, b, f i⁆ := by
  rw [← lie3_cyclic_twice, sum_lie3]
  exact Finset.sum_congr rfl fun i _ ↦ lie3_cyclic_twice _ _ _

end BasicIdentities

section AlgebraIdentities

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [TernaryBracket L] [IsLie3Algebra R L]

theorem smul_lie3 (r : R) (a b c : L) : ⁅r • a, b, c⁆ = r • ⁅a, b, c⁆ :=
  IsLie3Algebra.smul_lie3 r a b c

theorem lie3_smul_mid (r : R) (a b c : L) : ⁅a, r • b, c⁆ = r • ⁅a, b, c⁆ := by
  rw [← lie3_cyclic, smul_lie3, lie3_cyclic]

theorem lie3_smul_right (r : R) (a b c : L) : ⁅a, b, r • c⁆ = r • ⁅a, b, c⁆ := by
  rw [← lie3_cyclic_twice, smul_lie3, lie3_cyclic_twice]

end AlgebraIdentities

/-! ### 2. $3$-Lie Ideals, Quotients, Center, and Derived Ideal -/

/-- An ideal of a Filippov $3$-Lie algebra `L` over `R`. -/
structure Lie3Ideal (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L]
    [TernaryBracket L] extends Submodule R L where
  lie3_mem' : ∀ {x} (y z : L), x ∈ toSubmodule → ⁅x, y, z⁆ ∈ toSubmodule

namespace Lie3Ideal

section Basic

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] [TernaryBracket L]

instance : SetLike (Lie3Ideal R L) L where
  coe I := I.toSubmodule
  coe_injective I J h := by
    cases I
    cases J
    congr
    exact SetLike.coe_injective h

instance : AddSubgroupClass (Lie3Ideal R L) L where
  add_mem {I} := I.toSubmodule.add_mem
  zero_mem {I} := I.toSubmodule.zero_mem
  neg_mem {I} := I.toSubmodule.neg_mem

instance : SMulMemClass (Lie3Ideal R L) R L where
  smul_mem {I} r _ hx := I.toSubmodule.smul_mem r hx

@[simp] theorem mem_toSubmodule {I : Lie3Ideal R L} {x : L} :
    x ∈ I.toSubmodule ↔ x ∈ I := Iff.rfl

@[simp] theorem toSubmodule_inj {I J : Lie3Ideal R L} :
    I.toSubmodule = J.toSubmodule ↔ I = J :=
  ⟨fun h ↦ by cases I; cases J; congr, fun h ↦ by rw [h]⟩

instance : PartialOrder (Lie3Ideal R L) :=
  PartialOrder.lift (fun I : Lie3Ideal R L ↦ I.toSubmodule) (fun _ _ h ↦ toSubmodule_inj.mp h)

theorem lie3_mem (I : Lie3Ideal R L) {x : L} (y z : L) (hx : x ∈ I) : ⁅x, y, z⁆ ∈ I :=
  I.lie3_mem' y z hx

theorem lie3_mem_mid [IsLie3Ring L] (I : Lie3Ideal R L) (x : L) {y : L} (z : L) (hy : y ∈ I) :
    ⁅x, y, z⁆ ∈ I := by
  rw [← lie3_cyclic]
  exact I.lie3_mem z x hy

theorem lie3_mem_right [IsLie3Ring L] (I : Lie3Ideal R L) (x y : L) {z : L} (hz : z ∈ I) :
    ⁅x, y, z⁆ ∈ I := by
  rw [← lie3_cyclic_twice]
  exact I.lie3_mem x y hz

instance [IsLie3Ring L] : Bot (Lie3Ideal R L) where
  bot :=
    { toSubmodule := ⊥
      lie3_mem' := fun y z hx ↦ by
        rw [Submodule.mem_bot] at hx ⊢
        rw [hx, zero_lie3] }

@[simp] theorem bot_toSubmodule [IsLie3Ring L] : (⊥ : Lie3Ideal R L).toSubmodule = ⊥ := rfl

@[simp] theorem mem_bot [IsLie3Ring L] {x : L} : x ∈ (⊥ : Lie3Ideal R L) ↔ x = 0 :=
  Submodule.mem_bot R

instance [IsLie3Ring L] : OrderBot (Lie3Ideal R L) where
  bot_le I := bot_le (a := I.toSubmodule)

instance [IsLie3Ring L] : Top (Lie3Ideal R L) where
  top :=
    { toSubmodule := ⊤
      lie3_mem' := fun _ _ _ ↦ trivial }

@[simp] theorem top_toSubmodule [IsLie3Ring L] : (⊤ : Lie3Ideal R L).toSubmodule = ⊤ := rfl

end Basic

section Quotient

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] [TernaryBracket L]

/-- The quotient of a $3$-Lie algebra `L` by a `Lie3Ideal R L`. -/
def Quotient (I : Lie3Ideal R L) : Type _ := L ⧸ I.toSubmodule

instance : HasQuotient L (Lie3Ideal R L) := ⟨fun I ↦ Quotient I⟩

namespace Quotient

variable (I : Lie3Ideal R L)

instance : AddCommGroup (L ⧸ I) :=
  inferInstanceAs (AddCommGroup (L ⧸ I.toSubmodule))

instance : Module R (L ⧸ I) :=
  inferInstanceAs (Module R (L ⧸ I.toSubmodule))

/-- The canonical quotient map `L → L ⧸ I`. -/
def mk : L → (L ⧸ I) := Submodule.Quotient.mk

theorem mk_surjective : Function.Surjective (mk I) :=
  Submodule.Quotient.mk_surjective I.toSubmodule

@[simp] theorem mk_zero : mk I 0 = 0 := rfl

@[simp] theorem mk_add (a b : L) : mk I (a + b) = mk I a + mk I b := rfl

@[simp] theorem mk_neg (a : L) : mk I (-a) = -mk I a := rfl

@[simp] theorem mk_sub (a b : L) : mk I (a - b) = mk I a - mk I b := rfl

@[simp] theorem mk_smul (r : R) (a : L) : mk I (r • a) = r • mk I a := rfl

theorem mk_eq_zero {a : L} : mk I a = 0 ↔ a ∈ I :=
  Submodule.Quotient.mk_eq_zero I.toSubmodule

/-- The canonical linear equivalence between `L ⧸ I` and `L ⧸ I.toSubmodule`. -/
def linearEquiv : (L ⧸ I) ≃ₗ[R] (L ⧸ I.toSubmodule) := LinearEquiv.refl R (L ⧸ I.toSubmodule)

@[simp] theorem linearEquiv_symm_mk (x : L) :
    (linearEquiv I).symm (Submodule.Quotient.mk x) = mk I x := rfl

section Bracket

variable [IsLie3Algebra R L]

theorem lie3_rel {a₁ a₂ b₁ b₂ c₁ c₂ : L}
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

instance : TernaryBracket (L ⧸ I) where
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

@[simp] theorem mk_lie3 (a b c : L) : ⁅mk I a, mk I b, mk I c⁆ = mk I ⁅a, b, c⁆ := rfl

instance : IsLie3Algebra R (L ⧸ I) where
  add_lie3 := fun x₁ x₂ y z ↦ by
    obtain ⟨a₁, rfl⟩ := mk_surjective I x₁
    obtain ⟨a₂, rfl⟩ := mk_surjective I x₂
    obtain ⟨b, rfl⟩ := mk_surjective I y
    obtain ⟨c, rfl⟩ := mk_surjective I z
    simp [← mk_add, add_lie3]
  lie3_add_mid := fun x y₁ y₂ z ↦ by
    obtain ⟨a, rfl⟩ := mk_surjective I x
    obtain ⟨b₁, rfl⟩ := mk_surjective I y₁
    obtain ⟨b₂, rfl⟩ := mk_surjective I y₂
    obtain ⟨c, rfl⟩ := mk_surjective I z
    simp [← mk_add, lie3_add_mid]
  lie3_add_right := fun x y z₁ z₂ ↦ by
    obtain ⟨a, rfl⟩ := mk_surjective I x
    obtain ⟨b, rfl⟩ := mk_surjective I y
    obtain ⟨c₁, rfl⟩ := mk_surjective I z₁
    obtain ⟨c₂, rfl⟩ := mk_surjective I z₂
    simp [← mk_add, lie3_add_right]
  lie3_self_left_mid := fun x y ↦ by
    obtain ⟨a, rfl⟩ := mk_surjective I x
    obtain ⟨b, rfl⟩ := mk_surjective I y
    simp [lie3_self_left_mid]
  lie3_self_left_right := fun x y ↦ by
    obtain ⟨a, rfl⟩ := mk_surjective I x
    obtain ⟨b, rfl⟩ := mk_surjective I y
    simp [lie3_self_left_right]
  lie3_self_mid_right := fun x y ↦ by
    obtain ⟨a, rfl⟩ := mk_surjective I x
    obtain ⟨b, rfl⟩ := mk_surjective I y
    simp [lie3_self_mid_right]
  lie3_jacobi := fun x₁ x₂ y₁ y₂ y₃ ↦ by
    obtain ⟨a, rfl⟩ := mk_surjective I x₁
    obtain ⟨b, rfl⟩ := mk_surjective I x₂
    obtain ⟨u, rfl⟩ := mk_surjective I y₁
    obtain ⟨v, rfl⟩ := mk_surjective I y₂
    obtain ⟨w, rfl⟩ := mk_surjective I y₃
    simp only [mk_lie3, ← mk_add]
    rw [lie3_jacobi]
  smul_lie3 := fun r x y z ↦ by
    obtain ⟨a, rfl⟩ := mk_surjective I x
    obtain ⟨b, rfl⟩ := mk_surjective I y
    obtain ⟨c, rfl⟩ := mk_surjective I z
    simp [← mk_smul, smul_lie3]

end Bracket

end Quotient

end Quotient

end Lie3Ideal

namespace Lie3Algebra

section BracketSubmodule

variable (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L] [TernaryBracket L]

/-- The `R`-submodule spanned by ternary brackets `⁅a, b, c⁆` with `a ∈ A`, `b ∈ B`, `c ∈ C`. -/
def bracketSubmodule (A B C : Submodule R L) : Submodule R L :=
  Submodule.span R {x : L | ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ⁅a, b, c⁆ = x}

variable {R}

theorem lie3_mem_bracketSubmodule {A B C : Submodule R L} {a b c : L}
    (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) :
    ⁅a, b, c⁆ ∈ bracketSubmodule R A B C :=
  Submodule.subset_span ⟨a, ha, b, hb, c, hc, rfl⟩

theorem bracketSubmodule_le {A B C S : Submodule R L} :
    bracketSubmodule R A B C ≤ S ↔ ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ⁅a, b, c⁆ ∈ S := by
  rw [bracketSubmodule, Submodule.span_le]
  constructor
  · intro h a ha b hb c hc
    exact h ⟨a, ha, b, hb, c, hc, rfl⟩
  · rintro h _ ⟨a, ha, b, hb, c, hc, rfl⟩
    exact h a ha b hb c hc

end BracketSubmodule

section CenterAndDerived

variable (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L]
  [TernaryBracket L] [IsLie3Algebra R L]

/-- The center `{a : L | ∀ b c : L, ⁅a, b, c⁆ = 0}` as a `Lie3Ideal R L`. -/
def center : Lie3Ideal R L where
  carrier := {a : L | ∀ b c : L, ⁅a, b, c⁆ = 0}
  add_mem' ha₁ ha₂ b c := by rw [add_lie3, ha₁, ha₂, add_zero]
  zero_mem' b c := zero_lie3 b c
  smul_mem' r _ ha b c := by rw [smul_lie3, ha, smul_zero]
  lie3_mem' y z hx b c := by rw [hx y z, zero_lie3]

variable {R L}

@[simp] theorem mem_center_iff {a : L} : a ∈ center R L ↔ ∀ b c : L, ⁅a, b, c⁆ = 0 := Iff.rfl

theorem lie3_eq_zero_of_mem_center_mid {y : L} (hy : y ∈ center R L) (x z : L) :
    ⁅x, y, z⁆ = 0 := by
  rw [← lie3_cyclic, mem_center_iff.mp hy]

theorem lie3_eq_zero_of_mem_center_right {z : L} (hz : z ∈ center R L) (x y : L) :
    ⁅x, y, z⁆ = 0 := by
  rw [← lie3_cyclic_twice, mem_center_iff.mp hz]

variable (R L)

omit [IsLie3Algebra R L] in
/-- The derived $3$-Lie ideal `[L, L, L]`. -/
def derivedIdeal : Lie3Ideal R L where
  toSubmodule := bracketSubmodule R ⊤ ⊤ ⊤
  lie3_mem' _ _ _ := lie3_mem_bracketSubmodule trivial trivial trivial

variable {R L}

omit [IsLie3Algebra R L] in
theorem lie3_mem_derivedIdeal (a b c : L) : ⁅a, b, c⁆ ∈ derivedIdeal R L :=
  lie3_mem_bracketSubmodule trivial trivial trivial

theorem isLie3Abelian_iff_derivedIdeal_eq_bot : IsLie3Abelian L ↔ derivedIdeal R L = ⊥ := by
  rw [isLie3Abelian_iff, ← Lie3Ideal.toSubmodule_inj, Lie3Ideal.bot_toSubmodule,
    derivedIdeal, ← le_bot_iff, bracketSubmodule_le]
  simp only [Submodule.mem_top, Submodule.mem_bot, forall_true_left]

private lemma sub_sum_mem_center_of_basis {d : ℕ} {e : Fin d → L}
    (b : Module.Basis (Fin d) R (L ⧸ center R L))
    (he : ∀ i, Lie3Ideal.Quotient.mk (center R L) (e i) = b i) (x : L) :
    x - ∑ s : Fin d, b.equivFun (Lie3Ideal.Quotient.mk (center R L) x) s • e s ∈ center R L := by
  rw [← Lie3Ideal.Quotient.mk_eq_zero, Lie3Ideal.Quotient.mk_sub, sub_eq_zero]
  have hsum : Lie3Ideal.Quotient.mk (center R L)
      (∑ s : Fin d, b.equivFun (Lie3Ideal.Quotient.mk (center R L) x) s • e s) =
      ∑ s : Fin d, b.equivFun (Lie3Ideal.Quotient.mk (center R L) x) s • b s := by
    change (center R L).toSubmodule.mkQ _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul]
    exact congrArg _ (he s)
  rw [hsum]
  exact (b.equivFun.symm_apply_apply _).symm.trans (b.equivFun_symm_apply _)

theorem derivedIdeal_toSubmodule_eq_span_of_basis {d : ℕ} {e : Fin d → L}
    (b : Module.Basis (Fin d) R (L ⧸ center R L))
    (he : ∀ i, Lie3Ideal.Quotient.mk (center R L) (e i) = b i) :
    (derivedIdeal R L).toSubmodule =
      Submodule.span R {x : L | ∃ i j k : Fin d, ⁅e i, e j, e k⁆ = x} := by
  apply le_antisymm
  · rw [derivedIdeal, bracketSubmodule_le]
    intro x _ y _ w _
    let cx := b.equivFun (Lie3Ideal.Quotient.mk (center R L) x)
    let cy := b.equivFun (Lie3Ideal.Quotient.mk (center R L) y)
    let cw := b.equivFun (Lie3Ideal.Quotient.mk (center R L) w)
    let x' := ∑ i : Fin d, cx i • e i
    let y' := ∑ j : Fin d, cy j • e j
    let w' := ∑ k : Fin d, cw k • e k
    have hx : x - x' ∈ center R L := sub_sum_mem_center_of_basis b he x
    have hy : y - y' ∈ center R L := sub_sum_mem_center_of_basis b he y
    have hw : w - w' ∈ center R L := sub_sum_mem_center_of_basis b he w
    have hxyw : ⁅x, y, w⁆ = ⁅x', y', w'⁆ := by
      rw [← add_sub_cancel x' x, add_lie3, mem_center_iff.mp hx, add_zero,
        ← add_sub_cancel y' y, lie3_add_mid, lie3_eq_zero_of_mem_center_mid hy, add_zero,
        ← add_sub_cancel w' w, lie3_add_right, lie3_eq_zero_of_mem_center_right hw, add_zero]
    rw [hxyw]
    dsimp only [x', y', w']
    rw [sum_lie3]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [smul_lie3, lie3_sum_mid]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ ?_)
    rw [lie3_smul_mid, lie3_sum_right]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦ ?_)
    rw [lie3_smul_right]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, j, k, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, j, k, rfl⟩
    exact lie3_mem_derivedIdeal (e i) (e j) (e k)

private lemma lie3_mem_span_strictMono {d : ℕ} (e : Fin d → L) (i j k : Fin d) :
    ⁅e i, e j, e k⁆ ∈
      Submodule.span R {x : L | ∃ a b c : Fin d, a < b ∧ b < c ∧ ⁅e a, e b, e c⁆ = x} := by
  let S := Submodule.span R {x : L | ∃ a b c : Fin d, a < b ∧ b < c ∧ ⁅e a, e b, e c⁆ = x}
  rcases lt_trichotomy i j with hij | rfl | hji
  · rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact Submodule.subset_span ⟨i, j, k, hij, hjk, rfl⟩
    · rw [lie3_self_mid_right]; exact S.zero_mem
    · rcases lt_trichotomy i k with hik | rfl | hki
      · rw [lie3_swap_mid_right]
        exact S.neg_mem (Submodule.subset_span ⟨i, k, j, hik, hkj, rfl⟩)
      · rw [lie3_self_left_right]; exact S.zero_mem
      · rw [← lie3_cyclic_twice]
        exact Submodule.subset_span ⟨k, i, j, hki, hij, rfl⟩
  · rw [lie3_self_left_mid]; exact S.zero_mem
  · rcases lt_trichotomy i k with hik | rfl | hki
    · rw [lie3_swap_left_mid]
      exact S.neg_mem (Submodule.subset_span ⟨j, i, k, hji, hik, rfl⟩)
    · rw [lie3_self_left_right]; exact S.zero_mem
    · rcases lt_trichotomy j k with hjk | rfl | hkj
      · rw [← lie3_cyclic]
        exact Submodule.subset_span ⟨j, k, i, hjk, hki, rfl⟩
      · rw [lie3_self_mid_right]; exact S.zero_mem
      · rw [lie3_swap_left_right]
        exact S.neg_mem (Submodule.subset_span ⟨k, j, i, hkj, hji, rfl⟩)

theorem derivedIdeal_toSubmodule_eq_span_strictMono_of_basis {d : ℕ} {e : Fin d → L}
    (b : Module.Basis (Fin d) R (L ⧸ center R L))
    (he : ∀ i, Lie3Ideal.Quotient.mk (center R L) (e i) = b i) :
    (derivedIdeal R L).toSubmodule =
      Submodule.span R {x : L | ∃ i j k : Fin d, i < j ∧ j < k ∧ ⁅e i, e j, e k⁆ = x} := by
  rw [derivedIdeal_toSubmodule_eq_span_of_basis b he]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, j, k, rfl⟩
    exact lie3_mem_span_strictMono e i j k
  · exact Submodule.span_mono fun _ ⟨i, j, k, _, _, h⟩ ↦ ⟨i, j, k, h⟩

theorem isLie3Abelian_of_basis_le_two {d : ℕ}
    (b : Module.Basis (Fin d) R (L ⧸ center R L)) (hd : d ≤ 2) :
    IsLie3Abelian L := by
  rw [isLie3Abelian_iff_derivedIdeal_eq_bot (R := R), ← Lie3Ideal.toSubmodule_inj,
    Lie3Ideal.bot_toSubmodule]
  let hsurj := Lie3Ideal.Quotient.mk_surjective (center R L)
  let e : Fin d → L := fun i ↦ Function.surjInv hsurj (b i)
  have he : ∀ i, Lie3Ideal.Quotient.mk (center R L) (e i) = b i :=
    fun i ↦ Function.surjInv_eq hsurj (b i)
  rw [derivedIdeal_toSubmodule_eq_span_strictMono_of_basis b he, Submodule.span_eq_bot]
  rintro _ ⟨i, j, k, hij, hjk, _⟩
  omega

end CenterAndDerived

end Lie3Algebra
