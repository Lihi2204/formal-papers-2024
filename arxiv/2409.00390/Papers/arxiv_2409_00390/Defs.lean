module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabete Barreiro, Saïd Benayadi, Carla
   Rizzo, "Bialgebra theory for nearly associative algebras and LR-algebras: Equivalence,
   characterization, and LR-Yang-Baxter equation", arXiv:2409.00390v2,
   https://arxiv.org/abs/2409.00390v2, DOI: https://doi.org/10.1016/j.laa.2025.02.017. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.NonAssociative.NearlyAssociative.Admissible
public import PaperLib.Algebra.NonAssociative.NearlyAssociative.Basic
public import PaperLib.Algebra.NonAssociative.NearlyAssociative.Quadratic
public import Mathlib.Algebra.GroupWithZero.Invertible

/-!
# Shared Definitions for `arXiv:2409.00390v2`

Shared algebraic submodules (`skewSquareSubmodule`, `skewCenter`), admissibility predicates,
`NAL`-algebras, representations, and dual action maps for E. Barreiro, S. Benayadi, and C. Rizzo,
*Bialgebra theory for nearly associative algebras and $LR$-algebras: Equivalence,
characterization, and $LR$-Yang-Baxter equation* (`arXiv:2409.00390v2`), under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2409_00390

open NearlyAssociative
open PaperLib (NormSymAlg)
open scoped NearlyAssociative

/-! ### 1. Submodules of symmetrized and skew-symmetrized algebras -/

section Submodules

/-- The `K`-submodule `[A, A] ⊆ NormSymAlg K A` spanned by normalized commutators. -/
def skewSquareSubmodule (K A : Type*) [CommRing K] [Invertible (2 : K)]
    [NonUnitalNonAssocRing A] [Module K A] : Submodule K (NormSymAlg K A) :=
  Submodule.span K
    { z : NormSymAlg K A | ∃ x y : A,
      z = NormSymAlg.toNormSym K
        (NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew K x, NormSkewAlg.toNormSkew K y⁆) }

theorem skewSquareSubmodule_def (K A : Type*) [CommRing K] [Invertible (2 : K)]
    [NonUnitalNonAssocRing A] [Module K A] :
    skewSquareSubmodule K A = Submodule.span K
      { z : NormSymAlg K A | ∃ x y : A,
        z = NormSymAlg.toNormSym K
          (NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew K x, NormSkewAlg.toNormSkew K y⁆) } :=
  by rfl

theorem skew_mul_mem_skewSquareSubmodule {K A : Type*} [CommRing K]
    [Invertible (2 : K)] [NonUnitalNonAssocRing A] [Module K A] (x y : A) :
    NormSymAlg.toNormSym K
        (NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew K x, NormSkewAlg.toNormSkew K y⁆) ∈
      skewSquareSubmodule K A :=
  Submodule.subset_span ⟨x, y, rfl⟩

/-- The bracket center `{m : NormSkewAlg K A | ∀ z, ⁅m, z⁆ = 0}`. -/
def skewCenter (K A : Type*) [CommRing K] [Invertible (2 : K)]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] :
    Submodule K (NormSkewAlg K A) where
  carrier := { m : NormSkewAlg K A | ∀ z : NormSkewAlg K A, ⁅m, z⁆ = 0 }
  zero_mem' z := by
    apply NormSkewAlg.ext
    rw [NormSkewAlg.ofNormSkew_bracket, NormSkewAlg.ofNormSkew_zero, zero_mul, mul_zero,
      sub_self, smul_zero]
  add_mem' {a b} ha hb z := by rw [NormSkewAlg.add_bracket, ha z, hb z, add_zero]
  smul_mem' r {a} ha z := by rw [NormSkewAlg.smul_bracket, ha z, smul_zero]

theorem skewCenter_def (K A : Type*) [CommRing K] [Invertible (2 : K)]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] :
    (skewCenter K A : Set (NormSkewAlg K A)) =
      { m : NormSkewAlg K A | ∀ z : NormSkewAlg K A, ⁅m, z⁆ = 0 } := by rfl

@[simp, grind =] theorem mem_skewCenter_iff {K A : Type*} [CommRing K] [Invertible (2 : K)]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    {m : NormSkewAlg K A} : m ∈ skewCenter K A ↔ ∀ z : NormSkewAlg K A, ⁅m, z⁆ = 0 := by rfl

end Submodules

/-! ### 2. Lie-admissibility, `NAL`-algebras, representations, and dual maps -/

/-- A nonassociative `K`-algebra `A` (with `2` invertible) is *Lie-admissible* if
`NormSkewAlg K A` satisfies Jacobi. -/
structure IsLieAdmissible (K : Type*) (A : Type*) [CommRing K] [Invertible (2 : K)]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] : Prop where
  /-- The normalized skew bracket satisfies the Leibniz (Jacobi) identity on `NormSkewAlg K A`. -/
  leibniz_lie : ∀ x y z : NormSkewAlg K A, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆

namespace IsLieAdmissible
variable {K A : Type*} [CommRing K] [Invertible (2 : K)] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]
/-- Bundled `LieRing` structure on `NormSkewAlg K A` from `IsLieAdmissible K A`. -/
abbrev normSkewAlgLieRing (h : IsLieAdmissible K A) : LieRing (NormSkewAlg K A) :=
  { (inferInstance : AddCommGroup (NormSkewAlg K A)),
    (inferInstance : Bracket (NormSkewAlg K A) (NormSkewAlg K A)) with
    add_lie := NormSkewAlg.add_bracket, lie_add := NormSkewAlg.bracket_add,
    lie_self := NormSkewAlg.bracket_self, leibniz_lie := h.leibniz_lie }
/-- Bundled `LieAlgebra K` structure on `NormSkewAlg K A` from `IsLieAdmissible K A`. -/
abbrev normSkewAlgLieAlgebra (h : IsLieAdmissible K A) :
    @LieAlgebra K (NormSkewAlg K A) _ (normSkewAlgLieRing h) :=
  @LieAlgebra.mk K (NormSkewAlg K A) _ (normSkewAlgLieRing h)
    (inferInstance : Module K (NormSkewAlg K A)) NormSkewAlg.bracket_smul
end IsLieAdmissible

@[simp, grind =] theorem isLieAdmissible_iff (K A : Type*) [CommRing K] [Invertible (2 : K)]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] :
    IsLieAdmissible K A ↔
      ∀ x y z : NormSkewAlg K A, ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ :=
  ⟨fun h ↦ h.leibniz_lie, fun h ↦ ⟨h⟩⟩

/-- A magma or nonassociative algebra `A` is a *nearly associative `L`-algebra* (`NAL`-algebra,
Definition 4.1) if it is both nearly associative and an `L`-algebra. -/
class IsNALAlgebra (A : Type*) [Mul A] : Prop extends IsNearlyAssociative A, IsLAlgebra A

theorem isNALAlgebra_iff (A : Type*) [Mul A] :
    IsNALAlgebra A ↔ IsNearlyAssociative A ∧ IsLAlgebra A :=
  ⟨fun h ↦ ⟨h.toIsNearlyAssociative, h.toIsLAlgebra⟩, fun ⟨hna, hl⟩ ↦ { hna, hl with }⟩

namespace IsNALAlgebra
instance (priority := 100) toIsRAlgebra {A : Type*} [Mul A] [IsNALAlgebra A] : IsRAlgebra A where
  right_comm_mul x y z := calc
    x * y * z = y * (z * x) := IsNearlyAssociative.nearly_assoc x y z
    _ = z * (y * x) := IsLAlgebra.left_comm_mul y z x
    _ = x * z * y := (IsNearlyAssociative.nearly_assoc x z y).symm
instance (priority := 100) toIsLRAlgebra {A : Type*} [Mul A] [IsNALAlgebra A] : IsLRAlgebra A where
theorem quasi_comm {A : Type*} [Mul A] [IsNALAlgebra A] (x y z : A) :
    x * y * z = z * (y * x) :=
  (IsNearlyAssociative.nearly_assoc x y z).trans (IsLAlgebra.left_comm_mul y z x)
instance (priority := 100) toIsFlexible {A : Type*} [Mul A] [IsNALAlgebra A] : IsFlexible A where
  flexible x y := quasi_comm x y x
end IsNALAlgebra

/-- Definition 3.2: a pair `(l, r)` of `R`-linear maps `A →ₗ[R] Module.End R V` is a
*representation* of `A` on `V`. -/
def IsRepresentation {R A V : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [Mul A]
    [AddCommMonoid V] [Module R V] (l r : A →ₗ[R] Module.End R V) : Prop :=
  ∀ x y : A, l x ∘ₗ l y = r y ∘ₗ r x ∧ l x ∘ₗ r y = l (y * x) ∧ r x ∘ₗ l y = r (x * y)

theorem isRepresentation_def {R A V : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [Mul A] [AddCommMonoid V] [Module R V] (l r : A →ₗ[R] Module.End R V) :
    IsRepresentation l r =
      (∀ x y : A,
        l x ∘ₗ l y = r y ∘ₗ r x ∧ l x ∘ₗ r y = l (y * x) ∧ r x ∘ₗ l y = r (x * y)) := by rfl

@[simp, grind =] theorem isRepresentation_iff {R A V : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] [Mul A] [AddCommMonoid V] [Module R V] (l r : A →ₗ[R] Module.End R V) :
    IsRepresentation l r ↔
      ∀ x y : A,
        l x ∘ₗ l y = r y ∘ₗ r x ∧ l x ∘ₗ r y = l (y * x) ∧ r x ∘ₗ l y = r (x * y) := by rfl

/-- Dual left map `l*(x)(f) = f ∘ r(x)` (`eq: def dual maps`, line 727). -/
def dualLeftMap {R A V : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid V] [Module R V] (r : A →ₗ[R] Module.End R V) :
    A →ₗ[R] Module.End R (Module.Dual R V) :=
  Module.Dual.transpose ∘ₗ r

theorem dualLeftMap_def {R A V : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid V] [Module R V] (r : A →ₗ[R] Module.End R V) :
    dualLeftMap r = Module.Dual.transpose ∘ₗ r := by rfl

theorem dualLeftMap_apply' {R A V : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid V] [Module R V] (r : A →ₗ[R] Module.End R V) (x : A) (f : Module.Dual R V) :
    dualLeftMap r x f = f ∘ₗ r x := by rfl

@[simp, grind =] theorem dualLeftMap_apply {R A V : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] [AddCommMonoid V] [Module R V] (r : A →ₗ[R] Module.End R V) (x : A)
    (f : Module.Dual R V) (v : V) : dualLeftMap r x f v = f (r x v) := by rfl

/-- Dual right map `r*(x)(f) = f ∘ l(x)` (`eq: def dual maps`, line 727). -/
def dualRightMap {R A V : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid V] [Module R V] (l : A →ₗ[R] Module.End R V) :
    A →ₗ[R] Module.End R (Module.Dual R V) :=
  Module.Dual.transpose ∘ₗ l

theorem dualRightMap_def {R A V : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid V] [Module R V] (l : A →ₗ[R] Module.End R V) :
    dualRightMap l = Module.Dual.transpose ∘ₗ l := by rfl

theorem dualRightMap_apply' {R A V : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid V] [Module R V] (l : A →ₗ[R] Module.End R V) (x : A) (f : Module.Dual R V) :
    dualRightMap l x f = f ∘ₗ l x := by rfl

@[simp, grind =] theorem dualRightMap_apply {R A V : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] [AddCommMonoid V] [Module R V] (l : A →ₗ[R] Module.End R V) (x : A)
    (f : Module.Dual R V) (v : V) : dualRightMap l x f v = f (l x v) := by rfl

end Papers.arxiv_2409_00390

end
