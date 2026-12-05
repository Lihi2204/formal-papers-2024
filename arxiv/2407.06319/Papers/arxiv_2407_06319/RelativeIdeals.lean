module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahir Bilen Can, Naufil Sakran,
   "Irreducible Unipotent Numerical Monoids", arXiv:2407.06319,
   https://arxiv.org/abs/2407.06319. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Order.Lattice
public import Papers.arxiv_2407_06319.UnipotentMonoid

import Mathlib.Basic.Finite.Set
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Semigroups of Relative Ideals, Torsion Monoids, and Idempotent Lattices

Relative right, left, and two-sided ideals of a submonoid `S ≤ G(ℕ)` inside `U(n, ℤ)`, their
semigroup, monoid, and lattice structures, the finite torsion monoid `Rel_T(S, ⊆)`, the
characterization of its idempotents as unipotent numerical monoids containing `S`, the lattice
structure on `E(Rel_T(S, ⊆))`, and the commutative band property when `S` is commutative. All
results are proved under standard Lean axioms.

## Source correspondence

Formalizes Section 3 (`S:Relative`, including Example `E1:SandS^*`, Proposition `P:rightidentity`,
Theorem `P:identity`, Lemma `L:unmiffidempotent`, Theorem `T:closedunderunions`, Corollary
`C:intersections`, Proposition `P:itisaband`, and the accompanying remarks) together with
Theorem `intro:T1` of Mahir Bilen Can and Naufil Sakran,
*Irreducible Unipotent Numerical Monoids*, `arXiv:2407.06319`.

## Formalization Notes

Example `E2:fundamental` claims that `U(n, ℕ)_k` is an ideal of `S` for `k ≥ r(S)`; since
`1 ∈ U(n, ℕ)_k`, multiplying by `S \ U(n, ℕ)_k` leaves `U(n, ℕ)_k`. We prove the repaired result
`fundamentalMonoid_star_ideal` for the punctured set `U(n, ℕ)_k* = U(n, ℕ)_k \ {1}`.
-/

public section

namespace Papers.arxiv_2407_06319

open TauCeti
open scoped Pointwise

/-! ### Relative right, left, and two-sided ideals -/

/-- A relative right ideal of `S` in `G(ℕ)`: a subset `I ⊆ G(ℕ)` with `I * S ⊆ I`. -/
structure RelRightIdeal {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) where
  /-- The underlying carrier set in `U(n, ℤ)`. -/
  carrier : Set (upperUnitriangularGroup (Fin n) ℤ)
  /-- Every element lies in `G(ℕ)`. -/
  subset_natPoints' : carrier ⊆ (natPoints G : Set (upperUnitriangularGroup (Fin n) ℤ))
  /-- Closure under right multiplication by `S`. -/
  mul_right_mem' : ∀ ⦃A B⦄, A ∈ carrier → B ∈ S → A * B ∈ carrier

/-- A relative left ideal of `S` in `G(ℕ)`: a subset `I ⊆ G(ℕ)` with `S * I ⊆ I`. -/
structure RelLeftIdeal {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) where
  /-- The underlying carrier set in `U(n, ℤ)`. -/
  carrier : Set (upperUnitriangularGroup (Fin n) ℤ)
  /-- Every element lies in `G(ℕ)`. -/
  subset_natPoints' : carrier ⊆ (natPoints G : Set (upperUnitriangularGroup (Fin n) ℤ))
  /-- Closure under left multiplication by `S`. -/
  mul_left_mem' : ∀ ⦃A B⦄, A ∈ S → B ∈ carrier → A * B ∈ carrier

/-- A relative two-sided ideal of `S` in `G(ℕ)`: a subset `I ⊆ G(ℕ)` with `I * S ⊆ I` and
`S * I ⊆ I`. -/
structure RelTwoSidedIdeal {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) where
  /-- The underlying carrier set in `U(n, ℤ)`. -/
  carrier : Set (upperUnitriangularGroup (Fin n) ℤ)
  /-- Every element lies in `G(ℕ)`. -/
  subset_natPoints' : carrier ⊆ (natPoints G : Set (upperUnitriangularGroup (Fin n) ℤ))
  /-- Closure under right multiplication by `S`. -/
  mul_right_mem' : ∀ ⦃A B⦄, A ∈ carrier → B ∈ S → A * B ∈ carrier
  /-- Closure under left multiplication by `S`. -/
  mul_left_mem' : ∀ ⦃A B⦄, A ∈ S → B ∈ carrier → A * B ∈ carrier

section SetLikeAPI

variable {n : ℕ} {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
  {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}

instance : SetLike (RelRightIdeal G S) (upperUnitriangularGroup (Fin n) ℤ) :=
  ⟨RelRightIdeal.carrier, fun I J h ↦ by cases I; cases J; congr⟩
instance : SetLike (RelLeftIdeal G S) (upperUnitriangularGroup (Fin n) ℤ) :=
  ⟨RelLeftIdeal.carrier, fun I J h ↦ by cases I; cases J; congr⟩
instance : SetLike (RelTwoSidedIdeal G S) (upperUnitriangularGroup (Fin n) ℤ) :=
  ⟨RelTwoSidedIdeal.carrier, fun I J h ↦ by cases I; cases J; congr⟩

namespace RelRightIdeal
@[ext] theorem ext {I J : RelRightIdeal G S} (h : ∀ A, A ∈ I ↔ A ∈ J) : I = J := SetLike.ext h
@[simp] theorem coe_mk (c : Set (upperUnitriangularGroup (Fin n) ℤ)) (h1 h2) :
    ((⟨c, h1, h2⟩ : RelRightIdeal G S) : Set (upperUnitriangularGroup (Fin n) ℤ)) = c := by rfl
@[simp] theorem mem_mk {c : Set (upperUnitriangularGroup (Fin n) ℤ)} {h1 h2} {A} :
    A ∈ (⟨c, h1, h2⟩ : RelRightIdeal G S) ↔ A ∈ c := by rfl
theorem subset_natPoints (I : RelRightIdeal G S) :
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) ⊆ natPoints G := I.subset_natPoints'
theorem mul_right_mem (I : RelRightIdeal G S) {A B : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ I) (hB : B ∈ S) : A * B ∈ I := I.mul_right_mem' hA hB
theorem mul_subset_self (I : RelRightIdeal G S) :
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) * S ⊆ I := by
  rintro _ ⟨A, hA, B, hB, rfl⟩; exact I.mul_right_mem hA hB
end RelRightIdeal

namespace RelLeftIdeal
@[ext] theorem ext {I J : RelLeftIdeal G S} (h : ∀ A, A ∈ I ↔ A ∈ J) : I = J := SetLike.ext h
@[simp] theorem coe_mk (c : Set (upperUnitriangularGroup (Fin n) ℤ)) (h1 h2) :
    ((⟨c, h1, h2⟩ : RelLeftIdeal G S) : Set (upperUnitriangularGroup (Fin n) ℤ)) = c := by rfl
@[simp] theorem mem_mk {c : Set (upperUnitriangularGroup (Fin n) ℤ)} {h1 h2} {A} :
    A ∈ (⟨c, h1, h2⟩ : RelLeftIdeal G S) ↔ A ∈ c := by rfl
theorem subset_natPoints (I : RelLeftIdeal G S) :
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) ⊆ natPoints G := I.subset_natPoints'
theorem mul_left_mem (I : RelLeftIdeal G S) {A B : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ S) (hB : B ∈ I) : A * B ∈ I := I.mul_left_mem' hA hB
theorem mul_subset_self (I : RelLeftIdeal G S) :
    (S : Set (upperUnitriangularGroup (Fin n) ℤ)) * I ⊆ I := by
  rintro _ ⟨A, hA, B, hB, rfl⟩; exact I.mul_left_mem hA hB
end RelLeftIdeal

namespace RelTwoSidedIdeal
@[ext] theorem ext {I J : RelTwoSidedIdeal G S} (h : ∀ A, A ∈ I ↔ A ∈ J) : I = J := SetLike.ext h
@[simp] theorem coe_mk (c : Set (upperUnitriangularGroup (Fin n) ℤ)) (h1 h2 h3) :
    ((⟨c, h1, h2, h3⟩ : RelTwoSidedIdeal G S) : Set (upperUnitriangularGroup (Fin n) ℤ)) =
      c := by rfl
@[simp] theorem mem_mk {c : Set (upperUnitriangularGroup (Fin n) ℤ)} {h1 h2 h3} {A} :
    A ∈ (⟨c, h1, h2, h3⟩ : RelTwoSidedIdeal G S) ↔ A ∈ c := by rfl
theorem subset_natPoints (I : RelTwoSidedIdeal G S) :
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) ⊆ natPoints G := I.subset_natPoints'
theorem mul_right_mem (I : RelTwoSidedIdeal G S) {A B : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ I) (hB : B ∈ S) : A * B ∈ I := I.mul_right_mem' hA hB
theorem mul_left_mem (I : RelTwoSidedIdeal G S) {A B : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ S) (hB : B ∈ I) : A * B ∈ I := I.mul_left_mem' hA hB
theorem mul_subset_self (I : RelTwoSidedIdeal G S) :
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) * S ⊆ I := by
  rintro _ ⟨A, hA, B, hB, rfl⟩; exact I.mul_right_mem hA hB
theorem left_mul_subset_self (I : RelTwoSidedIdeal G S) :
    (S : Set (upperUnitriangularGroup (Fin n) ℤ)) * I ⊆ I := by
  rintro _ ⟨A, hA, B, hB, rfl⟩; exact I.mul_left_mem hA hB
end RelTwoSidedIdeal

/-- A relative right ideal `I` of `S` is a right ideal of `S` when `I ⊆ S`. -/
def IsRightIdeal (I : RelRightIdeal G S) : Prop :=
  (I : Set (upperUnitriangularGroup (Fin n) ℤ)) ⊆ S
/-- A relative left ideal `I` of `S` is a left ideal of `S` when `I ⊆ S`. -/
def IsLeftIdeal (I : RelLeftIdeal G S) : Prop :=
  (I : Set (upperUnitriangularGroup (Fin n) ℤ)) ⊆ S
/-- A relative two-sided ideal `I` of `S` is an ideal of `S` when `I ⊆ S`. -/
def IsIdeal (I : RelTwoSidedIdeal G S) : Prop :=
  (I : Set (upperUnitriangularGroup (Fin n) ℤ)) ⊆ S
/-- A relative right ideal `I` of `S` is a proper right ideal when `I ⊆ S` and `I ≠ S`. -/
def IsProperRightIdeal (I : RelRightIdeal G S) : Prop :=
  IsRightIdeal I ∧ (I : Set (upperUnitriangularGroup (Fin n) ℤ)) ≠ S
/-- A relative left ideal `I` of `S` is a proper left ideal when `I ⊆ S` and `I ≠ S`. -/
def IsProperLeftIdeal (I : RelLeftIdeal G S) : Prop :=
  IsLeftIdeal I ∧ (I : Set (upperUnitriangularGroup (Fin n) ℤ)) ≠ S
/-- A relative two-sided ideal `I` of `S` is a proper ideal when `I ⊆ S` and `I ≠ S`. -/
def IsProperIdeal (I : RelTwoSidedIdeal G S) : Prop :=
  IsIdeal I ∧ (I : Set (upperUnitriangularGroup (Fin n) ℤ)) ≠ S

@[simp] theorem isRightIdeal_iff (I : RelRightIdeal G S) :
    IsRightIdeal I ↔ (I : Set (upperUnitriangularGroup (Fin n) ℤ)) ⊆ S := by rfl
@[simp] theorem isLeftIdeal_iff (I : RelLeftIdeal G S) :
    IsLeftIdeal I ↔ (I : Set (upperUnitriangularGroup (Fin n) ℤ)) ⊆ S := by rfl
@[simp] theorem isIdeal_iff (I : RelTwoSidedIdeal G S) :
    IsIdeal I ↔ (I : Set (upperUnitriangularGroup (Fin n) ℤ)) ⊆ S := by rfl
@[simp] theorem isProperRightIdeal_iff (I : RelRightIdeal G S) :
    IsProperRightIdeal I ↔ (I : Set (upperUnitriangularGroup (Fin n) ℤ)) ⊆ S ∧
      (I : Set (upperUnitriangularGroup (Fin n) ℤ)) ≠ S := by rfl
@[simp] theorem isProperLeftIdeal_iff (I : RelLeftIdeal G S) :
    IsProperLeftIdeal I ↔ (I : Set (upperUnitriangularGroup (Fin n) ℤ)) ⊆ S ∧
      (I : Set (upperUnitriangularGroup (Fin n) ℤ)) ≠ S := by rfl
@[simp] theorem isProperIdeal_iff (I : RelTwoSidedIdeal G S) :
    IsProperIdeal I ↔ (I : Set (upperUnitriangularGroup (Fin n) ℤ)) ⊆ S ∧
      (I : Set (upperUnitriangularGroup (Fin n) ℤ)) ≠ S := by rfl

end SetLikeAPI

/-! ### Semigroup and monoid structures on relative ideals -/

section SemigroupMonoid

variable {n : ℕ} {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
  {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}

instance : Semigroup (RelRightIdeal G S) where
  mul I J :=
    { carrier := (I : Set _) * (J : Set _)
      subset_natPoints' := by
        rintro _ ⟨A, hA, B, hB, rfl⟩
        exact mul_mem (I.subset_natPoints hA) (J.subset_natPoints hB)
      mul_right_mem' := by
        rintro _ C ⟨A, hA, B, hB, rfl⟩ hC
        exact ⟨A, hA, B * C, J.mul_right_mem hB hC, (mul_assoc _ _ _).symm⟩ }
  mul_assoc I J K := SetLike.coe_injective
    (mul_assoc (I : Set (upperUnitriangularGroup (Fin n) ℤ)) J K)

instance : Semigroup (RelLeftIdeal G S) where
  mul I J :=
    { carrier := (I : Set _) * (J : Set _)
      subset_natPoints' := by
        rintro _ ⟨A, hA, B, hB, rfl⟩
        exact mul_mem (I.subset_natPoints hA) (J.subset_natPoints hB)
      mul_left_mem' := by
        rintro C _ hC ⟨A, hA, B, hB, rfl⟩
        exact ⟨C * A, I.mul_left_mem hC hA, B, hB, mul_assoc _ _ _⟩ }
  mul_assoc I J K := SetLike.coe_injective
    (mul_assoc (I : Set (upperUnitriangularGroup (Fin n) ℤ)) J K)

instance : Semigroup (RelTwoSidedIdeal G S) where
  mul I J :=
    { carrier := (I : Set _) * (J : Set _)
      subset_natPoints' := by
        rintro _ ⟨A, hA, B, hB, rfl⟩
        exact mul_mem (I.subset_natPoints hA) (J.subset_natPoints hB)
      mul_right_mem' := by
        rintro _ C ⟨A, hA, B, hB, rfl⟩ hC
        exact ⟨A, hA, B * C, J.mul_right_mem hB hC, (mul_assoc _ _ _).symm⟩
      mul_left_mem' := by
        rintro C _ hC ⟨A, hA, B, hB, rfl⟩
        exact ⟨C * A, I.mul_left_mem hC hA, B, hB, mul_assoc _ _ _⟩ }
  mul_assoc I J K := SetLike.coe_injective
    (mul_assoc (I : Set (upperUnitriangularGroup (Fin n) ℤ)) J K)

@[simp] theorem RelRightIdeal.coe_mul (I J : RelRightIdeal G S) :
    ((I * J : RelRightIdeal G S) : Set (upperUnitriangularGroup (Fin n) ℤ)) =
      (I : Set _) * (J : Set _) := by rfl
@[simp] theorem RelLeftIdeal.coe_mul (I J : RelLeftIdeal G S) :
    ((I * J : RelLeftIdeal G S) : Set (upperUnitriangularGroup (Fin n) ℤ)) =
      (I : Set _) * (J : Set _) := by rfl
@[simp] theorem RelTwoSidedIdeal.coe_mul (I J : RelTwoSidedIdeal G S) :
    ((I * J : RelTwoSidedIdeal G S) : Set (upperUnitriangularGroup (Fin n) ℤ)) =
      (I : Set _) * (J : Set _) := by rfl

theorem RelTwoSidedIdeal.mem_mul {I J : RelTwoSidedIdeal G S}
    {X : upperUnitriangularGroup (Fin n) ℤ} :
    X ∈ I * J ↔ ∃ A ∈ I, ∃ B ∈ J, A * B = X := by
  rw [← SetLike.mem_coe, RelTwoSidedIdeal.coe_mul, Set.mem_mul]; rfl

/-- The submonoid `S` viewed as a relative right ideal of itself. -/
def selfRightIdeal (hS : S ≤ natPoints G) : RelRightIdeal G S :=
  ⟨S, hS, fun _ _ hA hB ↦ S.mul_mem hA hB⟩
/-- The punctured subsemigroup `S* = S \ {1}` viewed as a relative right ideal of `S`. -/
def starRightIdeal (hS : S ≤ natPoints G) : RelRightIdeal G S :=
  ⟨starSet (S : Set _), (starSet_subset _).trans hS,
    fun _ _ hA hB ↦ mul_mem_starSet_right (hS.trans fun _ h ↦ (mem_natPoints.mp h).2) hA hB⟩
/-- The submonoid `S` viewed as a relative left ideal of itself. -/
def selfLeftIdeal (hS : S ≤ natPoints G) : RelLeftIdeal G S :=
  ⟨S, hS, fun _ _ hA hB ↦ S.mul_mem hA hB⟩
/-- The punctured subsemigroup `S* = S \ {1}` viewed as a relative left ideal of `S`. -/
def starLeftIdeal (hS : S ≤ natPoints G) : RelLeftIdeal G S :=
  ⟨starSet (S : Set _), (starSet_subset _).trans hS,
    fun _ _ hA hB ↦ mul_mem_starSet_left (hS.trans fun _ h ↦ (mem_natPoints.mp h).2) hA hB⟩
/-- The submonoid `S` viewed as a relative two-sided ideal of itself. -/
def selfTwoSidedIdeal (hS : S ≤ natPoints G) : RelTwoSidedIdeal G S :=
  ⟨S, hS, fun _ _ hA hB ↦ S.mul_mem hA hB, fun _ _ hA hB ↦ S.mul_mem hA hB⟩
/-- The punctured subsemigroup `S* = S \ {1}` viewed as a relative two-sided ideal of `S`. -/
def starTwoSidedIdeal (hS : S ≤ natPoints G) : RelTwoSidedIdeal G S :=
  ⟨starSet (S : Set _), (starSet_subset _).trans hS,
    fun _ _ hA hB ↦ mul_mem_starSet_right (hS.trans fun _ h ↦ (mem_natPoints.mp h).2) hA hB,
    fun _ _ hA hB ↦ mul_mem_starSet_left (hS.trans fun _ h ↦ (mem_natPoints.mp h).2) hA hB⟩

@[simp] theorem coe_selfRightIdeal (hS : S ≤ natPoints G) :
    (selfRightIdeal hS : Set (upperUnitriangularGroup (Fin n) ℤ)) = S := by rfl
@[simp] theorem coe_starRightIdeal (hS : S ≤ natPoints G) :
    (starRightIdeal hS : Set (upperUnitriangularGroup (Fin n) ℤ)) = starSet (S : Set _) := by rfl
@[simp] theorem coe_selfLeftIdeal (hS : S ≤ natPoints G) :
    (selfLeftIdeal hS : Set (upperUnitriangularGroup (Fin n) ℤ)) = S := by rfl
@[simp] theorem coe_starLeftIdeal (hS : S ≤ natPoints G) :
    (starLeftIdeal hS : Set (upperUnitriangularGroup (Fin n) ℤ)) = starSet (S : Set _) := by rfl
@[simp] theorem coe_selfTwoSidedIdeal (hS : S ≤ natPoints G) :
    (selfTwoSidedIdeal hS : Set (upperUnitriangularGroup (Fin n) ℤ)) = S := by rfl
@[simp] theorem coe_starTwoSidedIdeal (hS : S ≤ natPoints G) :
    (starTwoSidedIdeal hS : Set (upperUnitriangularGroup (Fin n) ℤ)) =
      starSet (S : Set _) := by rfl

/-- `S` is a right identity element of the semigroup of relative right ideals of `S`. -/
theorem mul_selfRightIdeal (hS : S ≤ natPoints G) (I : RelRightIdeal G S) :
    I * selfRightIdeal hS = I := by
  ext X; rw [← SetLike.mem_coe, RelRightIdeal.coe_mul, Set.mem_mul]
  exact ⟨fun ⟨_, hA, _, hB, h⟩ ↦ h ▸ I.mul_right_mem hA hB,
    fun hX ↦ ⟨X, hX, 1, S.one_mem, mul_one X⟩⟩

/-- `S` is a left identity element of the semigroup of relative left ideals of `S`. -/
theorem selfLeftIdeal_mul (hS : S ≤ natPoints G) (I : RelLeftIdeal G S) :
    selfLeftIdeal hS * I = I := by
  ext X; rw [← SetLike.mem_coe, RelLeftIdeal.coe_mul, Set.mem_mul]
  exact ⟨fun ⟨_, hA, _, hB, h⟩ ↦ h ▸ I.mul_left_mem hA hB,
    fun hX ↦ ⟨1, S.one_mem, X, hX, one_mul X⟩⟩

/-- `S` is a left identity element of the semigroup of relative two-sided ideals of `S`. -/
theorem selfTwoSidedIdeal_mul (hS : S ≤ natPoints G) (I : RelTwoSidedIdeal G S) :
    selfTwoSidedIdeal hS * I = I := by
  ext X; rw [RelTwoSidedIdeal.mem_mul]
  exact ⟨fun ⟨_, hA, _, hB, h⟩ ↦ h ▸ I.mul_left_mem hA hB,
    fun hX ↦ ⟨1, S.one_mem, X, hX, one_mul X⟩⟩

/-- `S` is a right identity element of the semigroup of relative two-sided ideals of `S`. -/
theorem mul_selfTwoSidedIdeal (hS : S ≤ natPoints G) (I : RelTwoSidedIdeal G S) :
    I * selfTwoSidedIdeal hS = I := by
  ext X; rw [RelTwoSidedIdeal.mem_mul]
  exact ⟨fun ⟨_, hA, _, hB, h⟩ ↦ h ▸ I.mul_right_mem hA hB,
    fun hX ↦ ⟨X, hX, 1, S.one_mem, mul_one X⟩⟩

/-- The monoid structure on `RelTwoSidedIdeal G S` with neutral element `S`. -/
@[instance_reducible]
def monoidRelTwoSidedIdeal (hS : S ≤ natPoints G) : Monoid (RelTwoSidedIdeal G S) where
  __ := (inferInstance : Semigroup (RelTwoSidedIdeal G S))
  one := selfTwoSidedIdeal hS
  one_mul := selfTwoSidedIdeal_mul hS
  mul_one := mul_selfTwoSidedIdeal hS

/-- For a unipotent numerical monoid `S` in `U(n, ℕ)` and `k ≥ r(S)`, the punctured `k`-th
fundamental monoid `U(n, ℕ)_k*` is the carrier of a two-sided ideal of `S`. -/
theorem fundamentalMonoid_star_ideal {k : ℕ}
    (hS : IsUnipotentNumericalMonoid (⊤ : Subgroup (upperUnitriangularGroup (Fin n) ℤ)) S)
    (hk : generatingNumber ⊤ S ≤ k) :
    ∃ I : RelTwoSidedIdeal ⊤ S,
      (I : Set (upperUnitriangularGroup (Fin n) ℤ)) = starSet (fundamentalMonoid n k : Set _) ∧
      IsIdeal I := by
  have hfle : fundamentalMonoid n k ≤ S := by
    have hinf := (generatingNumber_le_iff hS (lt_of_lt_of_le (generatingNumber_pos hS) hk)).mp hk
    exact fun A hA ↦ hinf ⟨hA, Subgroup.mem_top A⟩
  have hSnat : S ≤ unipotentNatMonoid n := by simpa [natPoints_top] using hS.le_natPoints
  refine ⟨⟨starSet (fundamentalMonoid n k : Set _), ?_, ?_, ?_⟩, rfl,
    (starSet_subset _).trans hfle⟩
  · intro A hA
    rw [SetLike.mem_coe, natPoints_top]
    exact fundamentalMonoid_le_unipotentNatMonoid n k (starSet_subset _ hA)
  · intro A B hA hB
    rcases mem_starSet.mp hA with ⟨hAf, hA1⟩
    rcases mem_fundamentalMonoid.mp hAf with ⟨hAU, rfl | ⟨i, j, hij⟩⟩
    · exact absurd rfl hA1
    · have hBU := hSnat hB
      refine mem_starSet.mpr ⟨mem_fundamentalMonoid.mpr ⟨mul_mem hAU hBU, Or.inr ⟨i, j, ?_⟩⟩, ?_⟩
      · exact hij.trans ((entrywiseLE_def _ _).mp (entrywiseLE_mul_right hAU hBU) i j)
      · exact fun hEq ↦ hA1 ((mul_eq_one_iff hAU hBU).mp hEq).1
  · intro A B hA hB
    rcases mem_starSet.mp hB with ⟨hBf, hB1⟩
    rcases mem_fundamentalMonoid.mp hBf with ⟨hBU, rfl | ⟨i, j, hij⟩⟩
    · exact absurd rfl hB1
    · have hAU := hSnat hA
      refine mem_starSet.mpr ⟨mem_fundamentalMonoid.mpr ⟨mul_mem hAU hBU, Or.inr ⟨i, j, ?_⟩⟩, ?_⟩
      · exact hij.trans ((entrywiseLE_def _ _).mp (entrywiseLE_mul_left hAU hBU) i j)
      · exact fun hEq ↦ hB1 ((mul_eq_one_iff hAU hBU).mp hEq).2

/-- There are no nontrivial invertible elements in the monoid `RelTwoSidedIdeal G S`. -/
theorem no_nontrivial_units_relTwoSidedIdeal (hS : S ≤ natPoints G)
    {I J : RelTwoSidedIdeal G S} (hIJ : I * J = selfTwoSidedIdeal hS) :
    I = selfTwoSidedIdeal hS ∧ J = selfTwoSidedIdeal hS := by
  have h1 : (1 : upperUnitriangularGroup (Fin n) ℤ) ∈ I * J := by rw [hIJ]; exact S.one_mem
  rcases RelTwoSidedIdeal.mem_mul.mp h1 with ⟨A, hA, B, hB, hAB⟩
  have hAU := (mem_natPoints.mp (I.subset_natPoints hA)).2
  have hBU := (mem_natPoints.mp (J.subset_natPoints hB)).2
  rcases (mul_eq_one_iff hAU hBU).mp hAB with ⟨rfl, rfl⟩
  constructor
  · ext X
    refine ⟨fun hX ↦ ?_, fun hX ↦ by simpa only [one_mul] using I.mul_right_mem hA hX⟩
    have hX1 : X ∈ I * J := RelTwoSidedIdeal.mem_mul.mpr ⟨X, hX, 1, hB, mul_one X⟩
    rwa [hIJ] at hX1
  · ext X
    refine ⟨fun hX ↦ ?_, fun hX ↦ by simpa only [mul_one] using J.mul_left_mem hX hB⟩
    have h1X : X ∈ I * J := RelTwoSidedIdeal.mem_mul.mpr ⟨1, hA, X, hX, one_mul X⟩
    rwa [hIJ] at h1X

/-- When `S` is a commutative unipotent numerical monoid in `G`, right and left relative ideal
closure coincide for every subset of `G(ℕ)`. -/
theorem relRight_iff_relLeft_of_comm (hS : IsUnipotentNumericalMonoid G S)
    (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A)
    {I : Set (upperUnitriangularGroup (Fin n) ℤ)} (hI : I ⊆ natPoints G) :
    (∀ A ∈ I, ∀ B ∈ S, A * B ∈ I) ↔ (∀ A ∈ S, ∀ B ∈ I, A * B ∈ I) := by
  have hGcomm := comm_natPoints_of_comm hS hcomm
  refine ⟨fun h A hA B hB ↦ ?_, fun h A hA B hB ↦ ?_⟩
  · rw [hGcomm A (hS.le_natPoints hA) B (hI hB)]; exact h B hB A hA
  · rw [hGcomm A (hI hA) B (hS.le_natPoints hB)]; exact h B hB A hA

end SemigroupMonoid

/-! ### Lattice structures and finite unions/intersections -/

section Lattices

variable {n : ℕ} {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
  {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}

instance : Lattice (RelRightIdeal G S) where
  __ := PartialOrder.ofSetLike (RelRightIdeal G S)
  sup I J := ⟨(I : Set _) ∪ J, Set.union_subset I.subset_natPoints J.subset_natPoints,
    fun _ _ hA hB ↦ hA.elim (fun h ↦ Or.inl (I.mul_right_mem h hB))
      (fun h ↦ Or.inr (J.mul_right_mem h hB))⟩
  inf I J := ⟨(I : Set _) ∩ J, Set.inter_subset_left.trans I.subset_natPoints,
    fun _ _ hA hB ↦ ⟨I.mul_right_mem hA.1 hB, J.mul_right_mem hA.2 hB⟩⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter

instance : Lattice (RelLeftIdeal G S) where
  __ := PartialOrder.ofSetLike (RelLeftIdeal G S)
  sup I J := ⟨(I : Set _) ∪ J, Set.union_subset I.subset_natPoints J.subset_natPoints,
    fun _ _ hA hB ↦ hB.elim (fun h ↦ Or.inl (I.mul_left_mem hA h))
      (fun h ↦ Or.inr (J.mul_left_mem hA h))⟩
  inf I J := ⟨(I : Set _) ∩ J, Set.inter_subset_left.trans I.subset_natPoints,
    fun _ _ hA hB ↦ ⟨I.mul_left_mem hA hB.1, J.mul_left_mem hA hB.2⟩⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter

instance : Lattice (RelTwoSidedIdeal G S) where
  __ := PartialOrder.ofSetLike (RelTwoSidedIdeal G S)
  sup I J := ⟨(I : Set _) ∪ J, Set.union_subset I.subset_natPoints J.subset_natPoints,
    fun _ _ hA hB ↦ hA.elim (fun h ↦ Or.inl (I.mul_right_mem h hB))
      (fun h ↦ Or.inr (J.mul_right_mem h hB)),
    fun _ _ hA hB ↦ hB.elim (fun h ↦ Or.inl (I.mul_left_mem hA h))
      (fun h ↦ Or.inr (J.mul_left_mem hA h))⟩
  inf I J := ⟨(I : Set _) ∩ J, Set.inter_subset_left.trans I.subset_natPoints,
    fun _ _ hA hB ↦ ⟨I.mul_right_mem hA.1 hB, J.mul_right_mem hA.2 hB⟩,
    fun _ _ hA hB ↦ ⟨I.mul_left_mem hA hB.1, J.mul_left_mem hA hB.2⟩⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter

@[simp] theorem RelRightIdeal.coe_sup (I J : RelRightIdeal G S) :
    ((I ⊔ J : RelRightIdeal G S) : Set (upperUnitriangularGroup (Fin n) ℤ)) =
      (I : Set _) ∪ J := by rfl
@[simp] theorem RelRightIdeal.coe_inf (I J : RelRightIdeal G S) :
    ((I ⊓ J : RelRightIdeal G S) : Set (upperUnitriangularGroup (Fin n) ℤ)) =
      (I : Set _) ∩ J := by rfl
@[simp] theorem RelLeftIdeal.coe_sup (I J : RelLeftIdeal G S) :
    ((I ⊔ J : RelLeftIdeal G S) : Set (upperUnitriangularGroup (Fin n) ℤ)) =
      (I : Set _) ∪ J := by rfl
@[simp] theorem RelLeftIdeal.coe_inf (I J : RelLeftIdeal G S) :
    ((I ⊓ J : RelLeftIdeal G S) : Set (upperUnitriangularGroup (Fin n) ℤ)) =
      (I : Set _) ∩ J := by rfl
@[simp] theorem RelTwoSidedIdeal.coe_sup (I J : RelTwoSidedIdeal G S) :
    ((I ⊔ J : RelTwoSidedIdeal G S) : Set (upperUnitriangularGroup (Fin n) ℤ)) =
      (I : Set _) ∪ J := by rfl
@[simp] theorem RelTwoSidedIdeal.coe_inf (I J : RelTwoSidedIdeal G S) :
    ((I ⊓ J : RelTwoSidedIdeal G S) : Set (upperUnitriangularGroup (Fin n) ℤ)) =
      (I : Set _) ∩ J := by rfl

/-- Finite union of a family of relative right ideals. -/
def RelRightIdeal.biUnion {ι : Type*} (s : Finset ι) (f : ι → RelRightIdeal G S) :
    RelRightIdeal G S :=
  ⟨{A | ∃ i ∈ s, A ∈ f i}, fun _ ⟨i, _, hAi⟩ ↦ (f i).subset_natPoints hAi,
    fun _ _ ⟨i, hi, hAi⟩ hB ↦ ⟨i, hi, (f i).mul_right_mem hAi hB⟩⟩
/-- Nonempty finite intersection of a family of relative right ideals. -/
def RelRightIdeal.biInter {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → RelRightIdeal G S) : RelRightIdeal G S :=
  ⟨{A | ∀ i ∈ s, A ∈ f i}, fun _ hA ↦ let ⟨i₀, hi₀⟩ := hs; (f i₀).subset_natPoints (hA i₀ hi₀),
    fun _ _ hA hB i hi ↦ (f i).mul_right_mem (hA i hi) hB⟩
/-- Finite union of a family of relative left ideals. -/
def RelLeftIdeal.biUnion {ι : Type*} (s : Finset ι) (f : ι → RelLeftIdeal G S) :
    RelLeftIdeal G S :=
  ⟨{A | ∃ i ∈ s, A ∈ f i}, fun _ ⟨i, _, hAi⟩ ↦ (f i).subset_natPoints hAi,
    fun _ _ hA ⟨i, hi, hBi⟩ ↦ ⟨i, hi, (f i).mul_left_mem hA hBi⟩⟩
/-- Nonempty finite intersection of a family of relative left ideals. -/
def RelLeftIdeal.biInter {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → RelLeftIdeal G S) : RelLeftIdeal G S :=
  ⟨{A | ∀ i ∈ s, A ∈ f i}, fun _ hA ↦ let ⟨i₀, hi₀⟩ := hs; (f i₀).subset_natPoints (hA i₀ hi₀),
    fun _ _ hA hB i hi ↦ (f i).mul_left_mem hA (hB i hi)⟩
/-- Finite union of a family of relative two-sided ideals. -/
def RelTwoSidedIdeal.biUnion {ι : Type*} (s : Finset ι) (f : ι → RelTwoSidedIdeal G S) :
    RelTwoSidedIdeal G S :=
  ⟨{A | ∃ i ∈ s, A ∈ f i}, fun _ ⟨i, _, hAi⟩ ↦ (f i).subset_natPoints hAi,
    fun _ _ ⟨i, hi, hAi⟩ hB ↦ ⟨i, hi, (f i).mul_right_mem hAi hB⟩,
    fun _ _ hA ⟨i, hi, hBi⟩ ↦ ⟨i, hi, (f i).mul_left_mem hA hBi⟩⟩
/-- Nonempty finite intersection of a family of relative two-sided ideals. -/
def RelTwoSidedIdeal.biInter {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → RelTwoSidedIdeal G S) : RelTwoSidedIdeal G S :=
  ⟨{A | ∀ i ∈ s, A ∈ f i}, fun _ hA ↦ let ⟨i₀, hi₀⟩ := hs; (f i₀).subset_natPoints (hA i₀ hi₀),
    fun _ _ hA hB i hi ↦ (f i).mul_right_mem (hA i hi) hB,
    fun _ _ hA hB i hi ↦ (f i).mul_left_mem hA (hB i hi)⟩

@[simp] theorem RelRightIdeal.coe_biUnion {ι : Type*} (s : Finset ι) (f : ι → RelRightIdeal G S) :
    ((RelRightIdeal.biUnion s f : RelRightIdeal G S) : Set (upperUnitriangularGroup (Fin n) ℤ)) =
      ⋃ i ∈ s, (f i : Set _) := by
  ext A; simp only [SetLike.mem_coe, Set.mem_iUnion, exists_prop]; rfl
@[simp] theorem RelRightIdeal.coe_biInter {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → RelRightIdeal G S) :
    ((RelRightIdeal.biInter s hs f : RelRightIdeal G S) :
      Set (upperUnitriangularGroup (Fin n) ℤ)) = ⋂ i ∈ s, (f i : Set _) := by
  ext A; simp only [SetLike.mem_coe, Set.mem_iInter]; rfl
@[simp] theorem RelLeftIdeal.coe_biUnion {ι : Type*} (s : Finset ι) (f : ι → RelLeftIdeal G S) :
    ((RelLeftIdeal.biUnion s f : RelLeftIdeal G S) : Set (upperUnitriangularGroup (Fin n) ℤ)) =
      ⋃ i ∈ s, (f i : Set _) := by
  ext A; simp only [SetLike.mem_coe, Set.mem_iUnion, exists_prop]; rfl
@[simp] theorem RelLeftIdeal.coe_biInter {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → RelLeftIdeal G S) :
    ((RelLeftIdeal.biInter s hs f : RelLeftIdeal G S) :
      Set (upperUnitriangularGroup (Fin n) ℤ)) = ⋂ i ∈ s, (f i : Set _) := by
  ext A; simp only [SetLike.mem_coe, Set.mem_iInter]; rfl
@[simp] theorem RelTwoSidedIdeal.coe_biUnion {ι : Type*} (s : Finset ι)
    (f : ι → RelTwoSidedIdeal G S) :
    ((RelTwoSidedIdeal.biUnion s f : RelTwoSidedIdeal G S) :
      Set (upperUnitriangularGroup (Fin n) ℤ)) = ⋃ i ∈ s, (f i : Set _) := by
  ext A; simp only [SetLike.mem_coe, Set.mem_iUnion, exists_prop]; rfl
@[simp] theorem RelTwoSidedIdeal.coe_biInter {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → RelTwoSidedIdeal G S) :
    ((RelTwoSidedIdeal.biInter s hs f : RelTwoSidedIdeal G S) :
      Set (upperUnitriangularGroup (Fin n) ℤ)) = ⋂ i ∈ s, (f i : Set _) := by
  ext A; simp only [SetLike.mem_coe, Set.mem_iInter]; rfl

end Lattices

/-! ### Torsion monoid and lattice of idempotents -/

/-- An element of the torsion monoid `Rel_T(S, ⊆)`: a relative two-sided ideal containing `S`. -/
structure TorsionIdeal {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) where
  /-- The underlying relative two-sided ideal of `S`. -/
  val : RelTwoSidedIdeal G S
  /-- Containment of `S` inside the relative ideal. -/
  subset_val : (S : Set (upperUnitriangularGroup (Fin n) ℤ)) ⊆ val

section Torsion

variable {n : ℕ} {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
  {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}

instance : SetLike (TorsionIdeal G S) (upperUnitriangularGroup (Fin n) ℤ) :=
  ⟨fun I ↦ (I.val : Set _), fun I J h ↦ by cases I; cases J; congr; exact SetLike.coe_injective h⟩

namespace TorsionIdeal
@[ext] theorem ext {I J : TorsionIdeal G S} (h : ∀ A, A ∈ I ↔ A ∈ J) : I = J := SetLike.ext h
@[simp] theorem coe_mk (I : RelTwoSidedIdeal G S) (h) :
    ((⟨I, h⟩ : TorsionIdeal G S) : Set (upperUnitriangularGroup (Fin n) ℤ)) = I := by rfl
@[simp] theorem mem_mk {I : RelTwoSidedIdeal G S} {h} {A} :
    A ∈ (⟨I, h⟩ : TorsionIdeal G S) ↔ A ∈ I := by rfl
end TorsionIdeal

/-- A relative two-sided ideal contains `1` if and only if it contains `S`. -/
theorem one_mem_relTwoSidedIdeal_iff_subset (I : RelTwoSidedIdeal G S) :
    (1 : upperUnitriangularGroup (Fin n) ℤ) ∈ I ↔
      (S : Set (upperUnitriangularGroup (Fin n) ℤ)) ⊆ I :=
  ⟨fun h1 _ hA ↦ by simpa only [one_mul, SetLike.mem_coe] using I.mul_right_mem h1 hA,
    fun hsub ↦ hsub S.one_mem⟩

/-- Every element of `Rel_T(S, ⊆)` contains the identity matrix `1`. -/
theorem one_mem_torsionIdeal (I : TorsionIdeal G S) :
    (1 : upperUnitriangularGroup (Fin n) ℤ) ∈ I := I.subset_val S.one_mem

instance : Semigroup (TorsionIdeal G S) where
  mul I J := ⟨I.val * J.val, fun A hA ↦
    RelTwoSidedIdeal.mem_mul.mpr ⟨A, I.subset_val hA, 1, one_mem_torsionIdeal J, mul_one A⟩⟩
  mul_assoc I J K := SetLike.coe_injective
    (mul_assoc (I.val : Set (upperUnitriangularGroup (Fin n) ℤ)) J.val K.val)

@[simp] theorem TorsionIdeal.val_mul (I J : TorsionIdeal G S) : (I * J).val = I.val * J.val := by
  rfl
@[simp] theorem TorsionIdeal.coe_mul (I J : TorsionIdeal G S) :
    ((I * J : TorsionIdeal G S) : Set (upperUnitriangularGroup (Fin n) ℤ)) =
      (I : Set _) * (J : Set _) := by rfl

/-- For `I, J ∈ Rel_T(S, ⊆)`, we have `I ∪ J ⊆ I * J`. -/
theorem subset_mul_torsionIdeal (I J : TorsionIdeal G S) :
    (I : Set (upperUnitriangularGroup (Fin n) ℤ)) ∪ J ⊆ (I * J : TorsionIdeal G S) := by
  rintro A (hA | hA)
  · exact Set.mem_mul.mpr ⟨A, hA, 1, one_mem_torsionIdeal J, mul_one A⟩
  · exact Set.mem_mul.mpr ⟨1, one_mem_torsionIdeal I, A, hA, one_mul A⟩

instance : Lattice (TorsionIdeal G S) where
  __ := PartialOrder.ofSetLike (TorsionIdeal G S)
  sup I J := ⟨I.val ⊔ J.val, I.subset_val.trans Set.subset_union_left⟩
  inf I J := ⟨I.val ⊓ J.val, Set.subset_inter I.subset_val J.subset_val⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter

@[simp] theorem TorsionIdeal.val_sup (I J : TorsionIdeal G S) : (I ⊔ J).val = I.val ⊔ J.val := by
  rfl
@[simp] theorem TorsionIdeal.val_inf (I J : TorsionIdeal G S) : (I ⊓ J).val = I.val ⊓ J.val := by
  rfl
@[simp] theorem TorsionIdeal.coe_sup (I J : TorsionIdeal G S) :
    ((I ⊔ J : TorsionIdeal G S) : Set (upperUnitriangularGroup (Fin n) ℤ)) =
      (I : Set _) ∪ J := by rfl
@[simp] theorem TorsionIdeal.coe_inf (I J : TorsionIdeal G S) :
    ((I ⊓ J : TorsionIdeal G S) : Set (upperUnitriangularGroup (Fin n) ℤ)) =
      (I : Set _) ∩ J := by rfl

/-- The monoid structure on the torsion monoid `Rel_T(S, ⊆)` with neutral element `S`. -/
@[instance_reducible]
def monoidTorsionIdeal (hS : S ≤ natPoints G) : Monoid (TorsionIdeal G S) where
  __ := (inferInstance : Semigroup (TorsionIdeal G S))
  one := ⟨selfTwoSidedIdeal hS, by rw [coe_selfTwoSidedIdeal]⟩
  one_mul I := TorsionIdeal.ext fun A ↦ by
    change A ∈ selfTwoSidedIdeal hS * I.val ↔ A ∈ I.val; rw [selfTwoSidedIdeal_mul hS]
  mul_one I := TorsionIdeal.ext fun A ↦ by
    change A ∈ I.val * selfTwoSidedIdeal hS ↔ A ∈ I.val; rw [mul_selfTwoSidedIdeal hS]

/-- When `S` is a unipotent numerical monoid in `G`, its torsion monoid `Rel_T(S, ⊆)` is
finite. -/
theorem finite_torsionIdeal (hS : IsUnipotentNumericalMonoid G S) :
    Finite (TorsionIdeal G S) := by
  have hgapsEq : gaps G S = (natPoints G : Set _) \ (S : Set _) := Set.ext fun _ ↦ mem_gaps
  have : Finite (gaps G S) := (hgapsEq ▸ hS.finite_gaps).to_subtype
  let f : TorsionIdeal G S → Set (gaps G S) :=
    fun I ↦ {A : gaps G S | (A : upperUnitriangularGroup (Fin n) ℤ) ∈ I}
  refine Finite.of_injective f fun I J hEq ↦ ?_
  ext A
  by_cases hAS : A ∈ S
  · exact ⟨fun _ ↦ J.subset_val hAS, fun _ ↦ I.subset_val hAS⟩
  · by_cases hAN : A ∈ natPoints G
    · exact Set.ext_iff.mp hEq ⟨A, mem_gaps.mpr ⟨hAN, hAS⟩⟩
    · exact ⟨fun h ↦ absurd (I.val.subset_natPoints h) hAN,
        fun h ↦ absurd (J.val.subset_natPoints h) hAN⟩

/-- An element `I` of `Rel_T(S, ⊆)` is the carrier of a unipotent numerical monoid in `G` if and
only if `I` is an idempotent in `Rel_T(S)`. -/
theorem isUnipotentNumericalMonoid_iff_isIdempotentElem (hS : IsUnipotentNumericalMonoid G S)
    (I : TorsionIdeal G S) :
    (∃ T : Submonoid (upperUnitriangularGroup (Fin n) ℤ),
      (T : Set (upperUnitriangularGroup (Fin n) ℤ)) = I.1 ∧ IsUnipotentNumericalMonoid G T) ↔
      IsIdempotentElem I.1 := by
  constructor
  · rintro ⟨T, hT, _⟩
    change I.1 * I.1 = I.1
    ext A; rw [RelTwoSidedIdeal.mem_mul]
    constructor
    · rintro ⟨X, hX, Y, hY, rfl⟩
      have hXT : X ∈ T := by rw [← SetLike.mem_coe, hT]; exact hX
      have hYT : Y ∈ T := by rw [← SetLike.mem_coe, hT]; exact hY
      have hXY : X * Y ∈ (T : Set _) := T.mul_mem hXT hYT
      rwa [hT] at hXY
    · exact fun hA ↦ ⟨A, hA, 1, one_mem_torsionIdeal I, mul_one A⟩
  · intro hidem
    let T : Submonoid (upperUnitriangularGroup (Fin n) ℤ) :=
      { carrier := (I.1 : Set _)
        one_mem' := one_mem_torsionIdeal I
        mul_mem' := fun {A B} hA hB ↦ by
          have hAB : A * B ∈ I.1 * I.1 := RelTwoSidedIdeal.mem_mul.mpr ⟨A, hA, B, hB, rfl⟩
          rwa [hidem.eq] at hAB }
    exact ⟨T, rfl, isUnipotentNumericalMonoid_of_le hS I.subset_val I.1.subset_natPoints⟩

/-- The intersection of two idempotent torsion ideals is idempotent. -/
theorem isIdempotentElem_inf {I J : TorsionIdeal G S}
    (hI : IsIdempotentElem I.1) (hJ : IsIdempotentElem J.1) :
    IsIdempotentElem (I.1 ⊓ J.1) := by
  change (I.1 ⊓ J.1) * (I.1 ⊓ J.1) = I.1 ⊓ J.1
  ext A; rw [RelTwoSidedIdeal.mem_mul]
  constructor
  · rintro ⟨X, hX, Y, hY, rfl⟩
    rw [← SetLike.mem_coe, RelTwoSidedIdeal.coe_inf] at hX hY ⊢
    refine ⟨?_, ?_⟩
    · have hXY : X * Y ∈ I.1 * I.1 := RelTwoSidedIdeal.mem_mul.mpr ⟨X, hX.1, Y, hY.1, rfl⟩
      rwa [hI.eq] at hXY
    · have hXY : X * Y ∈ J.1 * J.1 := RelTwoSidedIdeal.mem_mul.mpr ⟨X, hX.2, Y, hY.2, rfl⟩
      rwa [hJ.eq] at hXY
  · intro hA
    refine ⟨A, hA, 1, ?_, mul_one A⟩
    rw [← SetLike.mem_coe, RelTwoSidedIdeal.coe_inf]
    exact ⟨one_mem_torsionIdeal I, one_mem_torsionIdeal J⟩

/-- An idempotent element of the torsion monoid `Rel_T(S, ⊆)`. -/
structure IdempotentTorsion {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) where
  /-- The underlying torsion ideal in `Rel_T(S, ⊆)`. -/
  val : TorsionIdeal G S
  /-- Idempotency of the underlying relative two-sided ideal. -/
  isIdempotent : IsIdempotentElem val.1

instance : SetLike (IdempotentTorsion G S) (upperUnitriangularGroup (Fin n) ℤ) :=
  ⟨fun I ↦ (I.val : Set _), fun I J h ↦ by cases I; cases J; congr; exact SetLike.coe_injective h⟩

namespace IdempotentTorsion
@[ext] theorem ext {I J : IdempotentTorsion G S} (h : ∀ A, A ∈ I ↔ A ∈ J) : I = J := SetLike.ext h
@[simp] theorem coe_mk (I : TorsionIdeal G S) (h) :
    ((⟨I, h⟩ : IdempotentTorsion G S) : Set (upperUnitriangularGroup (Fin n) ℤ)) = I := by rfl
@[simp] theorem mem_mk {I : TorsionIdeal G S} {h} {A} :
    A ∈ (⟨I, h⟩ : IdempotentTorsion G S) ↔ A ∈ I := by rfl
end IdempotentTorsion

instance : Lattice (IdempotentTorsion G S) where
  __ := PartialOrder.ofSetLike (IdempotentTorsion G S)
  sup I J :=
    { val :=
        { val :=
            { carrier := (Submonoid.closure ((I.1 : Set (upperUnitriangularGroup (Fin n) ℤ)) ∪
                J.1) : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
              subset_natPoints' := by
                change Submonoid.closure ((I.1 : Set (upperUnitriangularGroup (Fin n) ℤ)) ∪ J.1) ≤
                  natPoints G
                rw [Submonoid.closure_le]
                exact Set.union_subset I.1.1.subset_natPoints J.1.1.subset_natPoints
              mul_right_mem' := fun _ _ hA hB ↦
                Submonoid.mul_mem _ hA (Submonoid.subset_closure (Or.inl (I.1.subset_val hB)))
              mul_left_mem' := fun _ _ hA hB ↦
                Submonoid.mul_mem _ (Submonoid.subset_closure (Or.inl (I.1.subset_val hA))) hB }
          subset_val :=
            I.1.subset_val.trans (Set.subset_union_left.trans Submonoid.subset_closure) }
      isIdempotent := by
        change _ * _ = _
        ext A; rw [RelTwoSidedIdeal.mem_mul]
        exact ⟨fun ⟨_, hX, _, hY, h⟩ ↦ h ▸ Submonoid.mul_mem (Submonoid.closure _) hX hY,
          fun hA ↦ ⟨A, hA, 1, Submonoid.one_mem (Submonoid.closure _), mul_one A⟩⟩ }
  inf I J := ⟨I.1 ⊓ J.1, isIdempotentElem_inf I.isIdempotent J.isIdempotent⟩
  le_sup_left _ _ := Set.subset_union_left.trans Submonoid.subset_closure
  le_sup_right _ _ := Set.subset_union_right.trans Submonoid.subset_closure
  sup_le I J K hIK hJK := by
    let TK : Submonoid (upperUnitriangularGroup (Fin n) ℤ) :=
      { carrier := (K.1.1 : Set _)
        one_mem' := one_mem_torsionIdeal K.1
        mul_mem' := fun {A B} hA hB ↦ by
          have hAB : A * B ∈ K.1.1 * K.1.1 := RelTwoSidedIdeal.mem_mul.mpr ⟨A, hA, B, hB, rfl⟩
          rwa [K.isIdempotent.eq] at hAB }
    change Submonoid.closure ((I.1 : Set (upperUnitriangularGroup (Fin n) ℤ)) ∪ J.1) ≤ TK
    rw [Submonoid.closure_le]
    exact Set.union_subset hIK hJK
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter

@[simp] theorem IdempotentTorsion.coe_inf (I J : IdempotentTorsion G S) :
    ((I ⊓ J : IdempotentTorsion G S) : Set (upperUnitriangularGroup (Fin n) ℤ)) =
      (I : Set _) ∩ J := by rfl
@[simp] theorem IdempotentTorsion.coe_sup (I J : IdempotentTorsion G S) :
    ((I ⊔ J : IdempotentTorsion G S) : Set (upperUnitriangularGroup (Fin n) ℤ)) =
      (Submonoid.closure ((I : Set (upperUnitriangularGroup (Fin n) ℤ)) ∪ J) :
        Submonoid (upperUnitriangularGroup (Fin n) ℤ)) := by rfl

/-- When `S` is a commutative unipotent numerical monoid in `G`, the product of relative
two-sided ideals is commutative. -/
theorem relTwoSidedIdeal_mul_comm_of_comm (hS : IsUnipotentNumericalMonoid G S)
    (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A) (I J : RelTwoSidedIdeal G S) :
    I * J = J * I := by
  have hGcomm := comm_natPoints_of_comm hS hcomm
  ext X; rw [RelTwoSidedIdeal.mem_mul, RelTwoSidedIdeal.mem_mul]
  exact ⟨fun ⟨A, hA, B, hB, h⟩ ↦ ⟨B, hB, A, hA,
      (hGcomm A (I.subset_natPoints hA) B (J.subset_natPoints hB)).symm.trans h⟩,
    fun ⟨B, hB, A, hA, h⟩ ↦ ⟨A, hA, B, hB,
      (hGcomm A (I.subset_natPoints hA) B (J.subset_natPoints hB)).trans h⟩⟩

/-- When `S` is a commutative unipotent numerical monoid in `G`, the idempotents of
`RelTwoSidedIdeal G S` form a commutative band. -/
theorem idempotent_relTwoSided_comm_band (hS : IsUnipotentNumericalMonoid G S)
    (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A)
    {I J : RelTwoSidedIdeal G S} (hI : IsIdempotentElem I) (hJ : IsIdempotentElem J) :
    I * J = J * I ∧ IsIdempotentElem (I * J) := by
  have hIJ : I * J = J * I := relTwoSidedIdeal_mul_comm_of_comm hS hcomm I J
  refine ⟨hIJ, ?_⟩
  change (I * J) * (I * J) = I * J
  calc (I * J) * (I * J) = I * (J * (I * J)) := mul_assoc I J (I * J)
    _ = I * ((J * I) * J) := by rw [← mul_assoc J I J]
    _ = I * ((I * J) * J) := by rw [← hIJ]
    _ = (I * I) * (J * J) := by simp only [mul_assoc]
    _ = I * J := by rw [hI.eq, hJ.eq]

/-- When `S` is a commutative unipotent numerical monoid in `G`, the idempotents of the torsion
monoid `Rel_T(S, ⊆)` form a commutative band. -/
theorem idempotentTorsion_comm_band (hS : IsUnipotentNumericalMonoid G S)
    (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A) (I J : IdempotentTorsion G S) :
    I.1.1 * J.1.1 = J.1.1 * I.1.1 ∧ IsIdempotentElem (I.1.1 * J.1.1) :=
  idempotent_relTwoSided_comm_band hS hcomm I.isIdempotent J.isIdempotent

/-- Characterization of idempotents in the torsion monoid `Rel_T(S, ⊆)` as unipotent numerical
monoids containing `S`, together with the commutative band property for commutative `S`. -/
theorem theorem_intro_T1 (hS : IsUnipotentNumericalMonoid G S) :
    (∀ I : TorsionIdeal G S,
      (∃ T : Submonoid (upperUnitriangularGroup (Fin n) ℤ),
        (T : Set (upperUnitriangularGroup (Fin n) ℤ)) = I.1 ∧ IsUnipotentNumericalMonoid G T) ↔
        IsIdempotentElem I.1) ∧
    ((∀ A ∈ S, ∀ B ∈ S, A * B = B * A) →
      ∀ I J : IdempotentTorsion G S,
        I.1.1 * J.1.1 = J.1.1 * I.1.1 ∧ IsIdempotentElem (I.1.1 * J.1.1)) :=
  ⟨fun I ↦ isUnipotentNumericalMonoid_iff_isIdempotentElem hS I,
   fun hcomm I J ↦ idempotentTorsion_comm_band hS hcomm I J⟩

end Torsion

end Papers.arxiv_2407_06319
