module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Lichter, Benedikt Pago, "Limitations
   of Affine Integer Relaxations for Solving Constraint Satisfaction Problems",
   arXiv:2407.09097, https://arxiv.org/abs/2407.09097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Polymorphism
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.ModelTheory.Substructures
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core CSP, Polymorphism, and Affine Relaxation Definitions

This module formalizes the foundational definitions and Section 2 / Section 5 preliminaries of
Lichter and Pago (`arXiv:2407.09097`, `journalVersion.tex`):

- Finite relational structures over `FirstOrder.Language`, partial homomorphisms, and `CSP(A)`.
- Polymorphisms (`Cslib.Logic.IsPolymorphism`), Maltsev polymorphisms, group coset-CSP templates
  `CosetTemplate Γ r`, and Lemma 2.4 (`lem:group-csp-maltsev`) together with an empty-relation
  counterexample to the unguarded statement.
- Linear equation systems over `ℚ`, `p`-solutions (Definition 2.1), and Lemma 2.2
  (`lem:p-q-solution-implies-integral`).
- The width-`k` affine relaxation `L^{k, A}_CSP(B)` and Lemma 2.3 (`lem:csp-iso-subsets`).
- The `k`-consistency greatest fixed point `κ_k^A[B]`, `ℤ`-affine `k`-consistency,
  `BLP+AIP` / `BA^k` (with Lemma 5.4 `lem:cspiso-implies-aip`), `CLAP` / `CLAP'`
  (with Lemma 5.6 `lem:clap-iff-weak`), and cohomological `k`-consistency.
-/

public section

namespace Papers.arxiv_2407_09097

universe u v

open FirstOrder Language Structure Finset

/-! ### Relational Structures, Partial Homomorphisms, and CSP -/

/-- A partial homomorphism from the induced substructure `B[X]` of a relational `L`-structure `B`
into a relational `L`-structure `A`. -/
@[ext]
structure PartialHom (L : Language.{u, v}) {B A : Type*} [L.Structure B] [L.Structure A]
    (X : Finset B) where
  /-- The underlying map from `X` to `A`. -/
  toFun : X → A
  /-- Preservation of every relation symbol of `L` on tuples contained in `X`. -/
  map_rel' : ∀ {n : ℕ} (R : L.Relations n) (t : Fin n → X),
    RelMap R (fun i ↦ (t i).1) → RelMap R (fun i ↦ toFun (t i))

namespace PartialHom

variable {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]

instance instFunLike (X : Finset B) : FunLike (PartialHom L (B := B) (A := A) X) X A where
  coe f := f.toFun
  coe_injective f g h := by
    cases f; cases g; simp only [mk.injEq]; exact h

/-- Evaluating a partial homomorphism as a function agrees with its `toFun` field. -/
@[simp]
theorem coe_mk {X : Finset B} (toFun : X → A)
    (map_rel' : ∀ {n : ℕ} (R : L.Relations n) (t : Fin n → X),
      RelMap R (fun i ↦ (t i).1) → RelMap R (fun i ↦ toFun (t i))) :
    ((⟨toFun, map_rel'⟩ : PartialHom L X) : X → A) = toFun := rfl

/-- A partial homomorphism preserves every relation on tuples in `X`. -/
theorem map_rel {X : Finset B} (f : PartialHom L (B := B) (A := A) X) {n : ℕ}
    (R : L.Relations n) (t : Fin n → X) (ht : RelMap R (fun i ↦ (t i).1)) :
    RelMap R (fun i ↦ f (t i)) :=
  f.map_rel' R t ht

/-- Restrict a partial homomorphism on `X` to a subset `Y ⊆ X`. -/
@[expose]
def restrict {X Y : Finset B} (f : PartialHom L (B := B) (A := A) X) (hYX : Y ⊆ X) :
    PartialHom L (B := B) (A := A) Y where
  toFun y := f ⟨y.1, hYX y.2⟩
  map_rel' R t ht := f.map_rel' R (fun i ↦ ⟨(t i).1, hYX (t i).2⟩) ht

/-- Evaluation of a restricted partial homomorphism. -/
@[simp]
theorem restrict_apply {X Y : Finset B} (f : PartialHom L (B := B) (A := A) X) (hYX : Y ⊆ X)
    (y : Y) : f.restrict hYX y = f ⟨y.1, hYX y.2⟩ := rfl

/-- Restricting to the same set is the identity. -/
@[simp]
theorem restrict_self {X : Finset B} (f : PartialHom L (B := B) (A := A) X) :
    f.restrict (Subset.refl X) = f := by
  ext y; rfl

/-- Iterated restriction composes. -/
@[simp]
theorem restrict_restrict {X Y Z : Finset B} (f : PartialHom L (B := B) (A := A) X)
    (hYX : Y ⊆ X) (hZY : Z ⊆ Y) :
    (f.restrict hYX).restrict hZY = f.restrict (hZY.trans hYX) := by
  ext z; rfl

/-- The unique partial homomorphism with empty domain, when `L` has no nullary relations. -/
def empty [IsEmpty (L.Relations 0)] : PartialHom L (B := B) (A := A) ∅ where
  toFun x := nomatch x.2
  map_rel' {n} R t _ := by
    cases n with
    | zero => exact isEmptyElim R
    | succ m => exact nomatch (t 0).2

instance instUniqueEmpty [IsEmpty (L.Relations 0)] :
    Unique (PartialHom L (B := B) (A := A) ∅) where
  default := empty
  uniq f := by ext x; exact nomatch x.2

/-- Construct a partial homomorphism on `X` from a global homomorphism `B →[L] A`. -/
@[expose]
def ofHom (f : B →[L] A) (X : Finset B) : PartialHom L (B := B) (A := A) X where
  toFun x := f x.1
  map_rel' R t ht := f.map_rel' R (fun i ↦ (t i).1) ht

/-- Evaluation of `ofHom`. -/
@[simp]
theorem ofHom_apply (f : B →[L] A) (X : Finset B) (x : X) : ofHom f X x = f x.1 := rfl

/-- Restricting `ofHom` agrees with `ofHom` on the smaller set. -/
@[simp]
theorem restrict_ofHom (f : B →[L] A) {X Y : Finset B} (hYX : Y ⊆ X) :
    (ofHom f X).restrict hYX = ofHom f Y := by
  ext y; rfl

/-- Convert a partial homomorphism on `Finset.univ` into a global homomorphism `B →[L] A`. -/
@[expose]
def toHom [L.IsRelational] [Fintype B] (f : PartialHom L (B := B) (A := A) Finset.univ) :
    B →[L] A where
  toFun b := f ⟨b, Finset.mem_univ b⟩
  map_fun' fn := isEmptyElim fn
  map_rel' R t ht := f.map_rel' R (fun i ↦ ⟨t i, Finset.mem_univ (t i)⟩) ht

/-- Evaluation of `toHom`. -/
@[simp]
theorem toHom_apply [L.IsRelational] [Fintype B]
    (f : PartialHom L (B := B) (A := A) Finset.univ) (b : B) :
    f.toHom b = f ⟨b, Finset.mem_univ b⟩ := rfl

/-- Equivalence between partial homomorphisms on `Finset.univ` and global homomorphisms. -/
def equivHom [L.IsRelational] [Fintype B] :
    PartialHom L (B := B) (A := A) Finset.univ ≃ (B →[L] A) where
  toFun := toHom
  invFun f := ofHom f Finset.univ
  left_inv f := by ext x; rfl
  right_inv f := by ext b; rfl

/-- Equivalence between `PartialHom L X` and homomorphisms from `Substructure.closure L X`. -/
def equivSubstructureHom [L.IsRelational] (X : Finset B) :
    PartialHom L (B := B) (A := A) X ≃ (Substructure.closure L (X : Set B) →[L] A) where
  toFun f :=
    { toFun := fun x ↦ f ⟨x.1, (Substructure.mem_closure_iff_of_isRelational L _ x.1).mp x.2⟩
      map_fun' := fun fn ↦ isEmptyElim fn
      map_rel' := fun R t ht ↦ f.map_rel' R (fun i ↦
        ⟨(t i).1, (Substructure.mem_closure_iff_of_isRelational L _ (t i).1).mp (t i).2⟩) ht }
  invFun g :=
    { toFun := fun x ↦ g ⟨x.1, (Substructure.mem_closure_iff_of_isRelational L _ x.1).mpr x.2⟩
      map_rel' := fun R t ht ↦ g.map_rel' R (fun i ↦
        ⟨(t i).1, (Substructure.mem_closure_iff_of_isRelational L _ (t i).1).mpr (t i).2⟩) ht }
  left_inv f := by ext x; rfl
  right_inv g := by ext x; rfl

/-- `PartialHom L X` is finite whenever `A` is finite. -/
instance instFinite [Finite A] (X : Finset B) :
    Finite (PartialHom L (B := B) (A := A) X) :=
  Finite.of_injective (fun f : PartialHom L X ↦ (f : X → A)) DFunLike.coe_injective

end PartialHom

/-- Membership in `CSP(A)`: there exists an `L`-homomorphism from `B` to `A`. -/
def InCSP (L : Language.{u, v}) (A B : Type*) [L.Structure A] [L.Structure B] : Prop :=
  Nonempty (B →[L] A)

/-- Characterization of `InCSP` by existence of a homomorphism. -/
theorem inCSP_iff {L : Language.{u, v}} {A B : Type*} [L.Structure A] [L.Structure B] :
    InCSP L A B ↔ Nonempty (B →[L] A) := Iff.rfl

/-- `InCSP` is preserved under `L`-isomorphism of instances. -/
theorem InCSP.of_equiv {L : Language.{u, v}} {A B C : Type*}
    [L.Structure A] [L.Structure B] [L.Structure C]
    (e : B ≃[L] C) (h : InCSP L A C) : InCSP L A B :=
  let ⟨f⟩ := h; ⟨f.comp e.toHom⟩

/-! ### Polymorphisms, Maltsev Operations, and Group Coset-CSPs (Section 2) -/

/-- A function `f : (J → A) → A` is a polymorphism of a relational `L`-structure `A` if it is a
polymorphism (`Cslib.Logic.IsPolymorphism`) of every relation interpretation `R^A`. -/
def IsStructurePolymorphism {L : Language.{u, v}} {A : Type*} [L.Structure A]
    {J : Type*} (f : (J → A) → A) : Prop :=
  ∀ {r : ℕ} (R : L.Relations r),
    Cslib.Logic.IsPolymorphism f {t : Fin r → A | RelMap R t}

/-- Unfolding lemma for `IsStructurePolymorphism`. -/
theorem isStructurePolymorphism_iff {L : Language.{u, v}} {A : Type*} [L.Structure A]
    {J : Type*} {f : (J → A) → A} :
    IsStructurePolymorphism (L := L) f ↔
      ∀ {r : ℕ} (R : L.Relations r),
        Cslib.Logic.IsPolymorphism f {t : Fin r → A | RelMap R t} := Iff.rfl

/-- A ternary operation `p : (Fin 3 → A) → A` is Maltsev if `p(x, x, y) = y` and
`p(y, x, x) = y` for all `x, y : A`. -/
def IsMaltsev {A : Type*} (p : (Fin 3 → A) → A) : Prop :=
  (∀ x y : A, p ![x, x, y] = y) ∧ (∀ x y : A, p ![y, x, x] = y)

/-- Unfolding lemma for `IsMaltsev`. -/
theorem isMaltsev_iff {A : Type*} {p : (Fin 3 → A) → A} :
    IsMaltsev p ↔ (∀ x y : A, p ![x, x, y] = y) ∧ (∀ x y : A, p ![y, x, x] = y) := Iff.rfl

/-- A relational structure `A` admits a Maltsev polymorphism. -/
def HasMaltsevPolymorphism (L : Language.{u, v}) (A : Type*) [L.Structure A] : Prop :=
  ∃ p : (Fin 3 → A) → A, IsMaltsev p ∧ IsStructurePolymorphism (L := L) p

/-- Unfolding lemma for `HasMaltsevPolymorphism`. -/
theorem hasMaltsevPolymorphism_iff {L : Language.{u, v}} {A : Type*} [L.Structure A] :
    HasMaltsevPolymorphism L A ↔
      ∃ p : (Fin 3 → A) → A, IsMaltsev p ∧ IsStructurePolymorphism (L := L) p := Iff.rfl

/-- A subset `S ⊆ Γ^r` is a right coset of a subgroup `Δ ≤ Γ^r`. -/
def IsRightCoset {Γ : Type*} [Group Γ] {r : ℕ} (S : Set (Fin r → Γ)) : Prop :=
  ∃ (Δ : Subgroup (Fin r → Γ)) (δ : Fin r → Γ),
    S = (fun x ↦ x * δ) '' (Δ : Set (Fin r → Γ))

/-- Unfolding lemma for `IsRightCoset`. -/
theorem isRightCoset_iff {Γ : Type*} [Group Γ] {r : ℕ} {S : Set (Fin r → Γ)} :
    IsRightCoset S ↔
      ∃ (Δ : Subgroup (Fin r → Γ)) (δ : Fin r → Γ),
        S = (fun x ↦ x * δ) '' (Δ : Set (Fin r → Γ)) := Iff.rfl

/-- The group Maltsev operation `(x, y, z) ↦ x * y⁻¹ * z`. -/
def groupMaltsevOp (Γ : Type*) [Group Γ] : (Fin 3 → Γ) → Γ :=
  fun t ↦ t 0 * (t 1)⁻¹ * t 2

/-- `groupMaltsevOp` is a Maltsev operation on any group `Γ`. -/
theorem isMaltsev_groupMaltsevOp (Γ : Type*) [Group Γ] :
    IsMaltsev (groupMaltsevOp Γ) := by
  constructor
  · intro x y; simp [groupMaltsevOp]
  · intro x y; simp [groupMaltsevOp]

/-- **Lemma 2.4 (`lem:group-csp-maltsev`, repaired for possibly empty relations)**:
For any group `Γ` and relational structure on `Γ`, the Maltsev operation `x * y⁻¹ * z` is a
polymorphism of a relation `R` if and only if `R` is either empty or a right coset of a subgroup
of `Γ^r`. -/
theorem isPolymorphism_groupMaltsevOp_iff {Γ : Type*} [Group Γ] {r : ℕ}
    (R : Set (Fin r → Γ)) :
    Cslib.Logic.IsPolymorphism (groupMaltsevOp Γ) R ↔ R = ∅ ∨ IsRightCoset R := by
  constructor
  · intro hpoly
    by_cases hne : R.Nonempty
    · right
      obtain ⟨γ, hγ⟩ := hne
      let K : Set (Fin r → Γ) := {α | α * γ ∈ R}
      have hone : (1 : Fin r → Γ) ∈ K := by simpa [K] using hγ
      have hmul : ∀ {a b : Fin r → Γ}, a ∈ K → b ∈ K → a * b ∈ K := by
        intro a b ha hb
        have h := hpoly (a := ![a * γ, γ, b * γ]) (fun j ↦ by
          fin_cases j
          · exact ha
          · exact hγ
          · exact hb)
        have hEq : (fun i ↦ groupMaltsevOp Γ (fun j ↦ (![a * γ, γ, b * γ] : Fin 3 → _) j i)) =
            (a * b) * γ := by
          ext i
          simp [groupMaltsevOp, mul_assoc]
        rw [hEq] at h
        exact h
      have hinv : ∀ {a : Fin r → Γ}, a ∈ K → a⁻¹ ∈ K := by
        intro a ha
        have h := hpoly (a := ![γ, a * γ, γ]) (fun j ↦ by
          fin_cases j
          · exact hγ
          · exact ha
          · exact hγ)
        have hEq : (fun i ↦ groupMaltsevOp Γ (fun j ↦ (![γ, a * γ, γ] : Fin 3 → _) j i)) =
            a⁻¹ * γ := by
          ext i
          simp [groupMaltsevOp]
        rw [hEq] at h
        exact h
      let Δ : Subgroup (Fin r → Γ) :=
        { carrier := K
          one_mem' := hone
          mul_mem' := hmul
          inv_mem' := hinv }
      refine ⟨Δ, γ, ?_⟩
      ext x
      simp only [Set.mem_image, Δ, K]
      constructor
      · intro hx
        exact ⟨x * γ⁻¹, by simpa [mul_assoc] using hx, by simp [mul_assoc]⟩
      · rintro ⟨a, ha, rfl⟩
        exact ha
    · left
      exact Set.not_nonempty_iff_eq_empty.mp hne
  · rintro (rfl | ⟨Δ, δ, rfl⟩)
    · intro a ha
      exact nomatch ha 0
    · intro a ha
      have h0 : ∃ d₀ ∈ Δ, d₀ * δ = a 0 := ha 0
      have h1 : ∃ d₁ ∈ Δ, d₁ * δ = a 1 := ha 1
      have h2 : ∃ d₂ ∈ Δ, d₂ * δ = a 2 := ha 2
      obtain ⟨d₀, hd₀, he₀⟩ := h0
      obtain ⟨d₁, hd₁, he₁⟩ := h1
      obtain ⟨d₂, hd₂, he₂⟩ := h2
      refine ⟨d₀ * d₁⁻¹ * d₂, Δ.mul_mem (Δ.mul_mem hd₀ (Δ.inv_mem hd₁)) hd₂, ?_⟩
      ext i
      have e0 : a 0 i = d₀ i * δ i := by simpa using congrFun he₀.symm i
      have e1 : a 1 i = d₁ i * δ i := by simpa using congrFun he₁.symm i
      have e2 : a 2 i = d₂ i * δ i := by simpa using congrFun he₂.symm i
      simp [groupMaltsevOp, e0, e1, e2, mul_assoc]

/-- **Lemma 2.4 (`lem:group-csp-maltsev`)** on structures whose relations are all nonempty:
`groupMaltsevOp Γ` is a polymorphism of `A` iff every relation `R^A` is a right coset of a
subgroup of `Γ^(ar R)`. -/
theorem lem_group_csp_maltsev {L : Language.{u, v}} {Γ : Type*} [Group Γ] [L.Structure Γ]
    (hne : ∀ {r : ℕ} (R : L.Relations r), ({t : Fin r → Γ | RelMap R t}).Nonempty) :
    IsStructurePolymorphism (L := L) (groupMaltsevOp Γ) ↔
      ∀ {r : ℕ} (R : L.Relations r), IsRightCoset {t : Fin r → Γ | RelMap R t} := by
  constructor
  · intro h r R
    rcases (isPolymorphism_groupMaltsevOp_iff _).mp (h R) with hEmpty | hCoset
    · exact absurd hEmpty (hne R).ne_empty
    · exact hCoset
  · intro h r R
    exact (isPolymorphism_groupMaltsevOp_iff _).mpr (Or.inr (h R))

/-- Counterexample witnessing that Lemma 2.4 (`lem:group-csp-maltsev`) requires nonemptiness of
relations: on `ℤ/2ℤ` with a single empty unary relation, `x * y⁻¹ * z` is vacuously a
polymorphism, while the empty relation is not a right coset of any subgroup. -/
theorem lem_group_csp_maltsev_empty_counterexample :
    Cslib.Logic.IsPolymorphism (groupMaltsevOp (Multiplicative (ZMod 2)))
      (∅ : Set (Fin 1 → Multiplicative (ZMod 2))) ∧
    ¬ IsRightCoset (∅ : Set (Fin 1 → Multiplicative (ZMod 2))) := by
  refine ⟨(isPolymorphism_groupMaltsevOp_iff _).mpr (Or.inl rfl), ?_⟩
  rintro ⟨Δ, δ, h⟩
  have hmem : δ ∈ (fun x ↦ x * δ) '' (Δ : Set (Fin 1 → Multiplicative (ZMod 2))) :=
    ⟨1, Δ.one_mem, one_mul δ⟩
  rw [← h] at hmem
  exact hmem

/-- The relational language of `r`-ary `Γ`-coset-CSPs (`Γ^[r]`): for each `1 ≤ k ≤ r`,
a relation symbol for every right coset of a subgroup of `Γ^k`. -/
@[expose]
def CosetLang (Γ : Type u) [Group Γ] (r : ℕ) : Language.{0, u} where
  Functions _ := PEmpty
  Relations k := {S : Set (Fin k → Γ) // 1 ≤ k ∧ k ≤ r ∧ IsRightCoset S}

instance instIsRelationalCosetLang (Γ : Type u) [Group Γ] (r : ℕ) :
    (CosetLang Γ r).IsRelational :=
  fun _ ↦ (inferInstance : IsEmpty PEmpty)

instance instIsEmptyNullaryCosetLang (Γ : Type u) [Group Γ] (r : ℕ) :
    IsEmpty ((CosetLang Γ r).Relations 0) :=
  ⟨fun R ↦ Nat.not_succ_le_zero 0 R.2.1⟩

/-- The canonical `Γ`-coset-CSP template structure `Γ^[r]` (`\CosetGrpTmplt{\Gamma}{r}`). -/
@[instance_reducible, expose]
def cosetTemplate (Γ : Type u) [Group Γ] (r : ℕ) : (CosetLang Γ r).Structure Γ where
  funMap fn := isEmptyElim fn
  RelMap R t := t ∈ R.1

/-- Relation interpretation in `cosetTemplate Γ r`. -/
@[simp]
theorem cosetTemplate_relMap {Γ : Type u} [Group Γ] {r k : ℕ}
    (R : (CosetLang Γ r).Relations k) (t : Fin k → Γ) :
    (cosetTemplate Γ r).RelMap R t ↔ t ∈ R.1 := Iff.rfl

/-- Every group coset-CSP template `Γ^[r]` has a Maltsev polymorphism. -/
theorem cosetTemplate_hasMaltsevPolymorphism (Γ : Type u) [Group Γ] (r : ℕ) :
    @HasMaltsevPolymorphism (CosetLang Γ r) Γ (cosetTemplate Γ r) := by
  let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
  refine ⟨groupMaltsevOp Γ, isMaltsev_groupMaltsevOp Γ, fun {k} R ↦ ?_⟩
  exact (isPolymorphism_groupMaltsevOp_iff R.1).mpr (Or.inr R.2.2.2)

/-! ### Linear Equation Systems and `p`-Solutions (Definition 2.1, Lemma 2.2) -/

/-- A single linear equation `∑ v, coeffs v * x_v = rhs` over `ℚ`. -/
@[ext]
structure LinearEquation (V : Type*) where
  /-- Rational coefficient vector with finite support. -/
  coeffs : V →₀ ℚ
  /-- Right-hand side constant. -/
  rhs : ℚ

/-- A system of linear equations over `ℚ` with variable set `V`. -/
abbrev LinearSystem (V : Type*) : Type _ := Set (LinearEquation V)

/-- An assignment `Φ : V → ℚ` solves a linear system `S`. -/
def IsSolution {V : Type*} (S : LinearSystem V) (Φ : V → ℚ) : Prop :=
  ∀ e ∈ S, e.coeffs.sum (fun v c ↦ c * Φ v) = e.rhs

/-- Unfolding lemma for `IsSolution`. -/
theorem isSolution_iff {V : Type*} {S : LinearSystem V} {Φ : V → ℚ} :
    IsSolution S Φ ↔ ∀ e ∈ S, e.coeffs.sum (fun v c ↦ c * Φ v) = e.rhs := Iff.rfl

/-- An integral solution `Φ : V → ℚ` takes integer values on every variable. -/
def IsIntegralSolution {V : Type*} (S : LinearSystem V) (Φ : V → ℚ) : Prop :=
  IsSolution S Φ ∧ ∀ v : V, ∃ z : ℤ, Φ v = (z : ℚ)

/-- Unfolding lemma for `IsIntegralSolution`. -/
theorem isIntegralSolution_iff {V : Type*} {S : LinearSystem V} {Φ : V → ℚ} :
    IsIntegralSolution S Φ ↔ IsSolution S Φ ∧ ∀ v : V, ∃ z : ℤ, Φ v = (z : ℚ) := Iff.rfl

/-- **Definition 2.1**: A `p`-solution of a linear system `S` takes values in
`{0} ∪ {p^i | i ∈ ℤ}`. -/
def IsPSolution {V : Type*} (p : ℕ) (S : LinearSystem V) (Φ : V → ℚ) : Prop :=
  IsSolution S Φ ∧ ∀ v : V, Φ v = 0 ∨ ∃ i : ℤ, Φ v = (p : ℚ) ^ i

/-- Unfolding lemma for `IsPSolution`. -/
theorem isPSolution_iff {V : Type*} {p : ℕ} {S : LinearSystem V} {Φ : V → ℚ} :
    IsPSolution p S Φ ↔ IsSolution S Φ ∧ ∀ v : V, Φ v = 0 ∨ ∃ i : ℤ, Φ v = (p : ℚ) ^ i := Iff.rfl

/-- A nonnegative rational solution of a linear system `S`. -/
def IsNonnegSolution {V : Type*} (S : LinearSystem V) (Φ : V → ℚ) : Prop :=
  IsSolution S Φ ∧ ∀ v : V, 0 ≤ Φ v

/-- Unfolding lemma for `IsNonnegSolution`. -/
theorem isNonnegSolution_iff {V : Type*} {S : LinearSystem V} {Φ : V → ℚ} :
    IsNonnegSolution S Φ ↔ IsSolution S Φ ∧ ∀ v : V, 0 ≤ Φ v := Iff.rfl

/-- Affine combinations of solutions of a linear system are solutions. -/
theorem IsSolution.affine_comb {V : Type*} {S : LinearSystem V} {Φ₁ Φ₂ : V → ℚ}
    (h₁ : IsSolution S Φ₁) (h₂ : IsSolution S Φ₂) {a b : ℚ} (hab : a + b = 1) :
    IsSolution S (fun v ↦ a * Φ₁ v + b * Φ₂ v) := by
  intro e he
  have h1 := h₁ e he
  have h2 := h₂ e he
  simp only [Finsupp.sum] at h1 h2 ⊢
  calc ∑ v ∈ e.coeffs.support, e.coeffs v * (a * Φ₁ v + b * Φ₂ v)
      = a * (∑ v ∈ e.coeffs.support, e.coeffs v * Φ₁ v) +
        b * (∑ v ∈ e.coeffs.support, e.coeffs v * Φ₂ v) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
    _ = a * e.rhs + b * e.rhs := by rw [h1, h2]
    _ = (a + b) * e.rhs := by ring
    _ = e.rhs := by rw [hab, one_mul]

/-- Helper: multiplying a `p`-valued function on a finite set by a sufficiently high power `p^m`
yields integer values everywhere. -/
private theorem exists_pow_mul_int {V : Type*} [Finite V] {p : ℕ} (hp : 0 < p) {Φ : V → ℚ}
    (hΦ : ∀ v, Φ v = 0 ∨ ∃ i : ℤ, Φ v = (p : ℚ) ^ i) :
    ∃ m : ℕ, ∀ v : V, ∃ z : ℤ, (p : ℚ) ^ m * Φ v = (z : ℚ) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hbound : ∀ v : V, ∃ m : ℕ, ∀ m' ≥ m, ∃ z : ℤ, (p : ℚ) ^ m' * Φ v = (z : ℚ) := by
    intro v
    rcases hΦ v with h0 | ⟨i, hi⟩
    · exact ⟨0, fun m' _ ↦ ⟨0, by simp [h0]⟩⟩
    · refine ⟨i.natAbs, fun m' hm' ↦ ?_⟩
      have hge : 0 ≤ (m' : ℤ) + i := by omega
      lift (m' : ℤ) + i to ℕ using hge with k hk
      refine ⟨(p : ℤ) ^ k, ?_⟩
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      rw [hi, ← zpow_natCast (p : ℚ) m', ← zpow_add₀ hp0, ← hk, zpow_natCast]
      norm_cast
  choose m hm using hbound
  refine ⟨Finset.univ.sup m, fun v ↦ hm v _ (Finset.le_sup (Finset.mem_univ v))⟩

/-- **Lemma 2.2 (`lem:p-q-solution-implies-integral`)** ([Berkholz–Grohe 2017, Lemma 2.1]):
If `p` and `q` are coprime natural numbers and a system `S` of linear equations over `ℚ` on a
finite variable set `V` has a `p`-solution `Φ_p` and a `q`-solution `Φ_q`, then `S` has an integral
solution `Ψ` that vanishes wherever both `Φ_p` and `Φ_q` vanish. -/
theorem lem_p_q_solution_implies_integral {V : Type*} [Finite V] {p q : ℕ}
    (hcop : Nat.Coprime p q) {S : LinearSystem V} {Φp Φq : V → ℚ}
    (hp : IsPSolution p S Φp) (hq : IsPSolution q S Φq) :
    ∃ Ψ : V → ℚ, IsIntegralSolution S Ψ ∧ ∀ v : V, Φp v = 0 → Φq v = 0 → Ψ v = 0 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · refine ⟨Φp, ⟨hp.1, fun v ↦ ?_⟩, fun v hv _ ↦ hv⟩
    rcases hp.2 v with h0 | ⟨i, hi⟩
    · exact ⟨0, by simpa using h0⟩
    · rw [hi]
      rcases eq_or_ne i 0 with rfl | hi0
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp [zero_zpow i hi0]⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · refine ⟨Φq, ⟨hq.1, fun v ↦ ?_⟩, fun v _ hv ↦ hv⟩
    rcases hq.2 v with h0 | ⟨i, hi⟩
    · exact ⟨0, by simpa using h0⟩
    · rw [hi]
      rcases eq_or_ne i 0 with rfl | hi0
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp [zero_zpow i hi0]⟩
  obtain ⟨m, hm⟩ := exists_pow_mul_int hp_pos hp.2
  obtain ⟨n, hn⟩ := exists_pow_mul_int hq_pos hq.2
  have hcop' : Nat.Coprime (p ^ m) (q ^ n) := hcop.pow m n
  have hgcd : (Nat.gcd (p ^ m) (q ^ n) : ℤ) = 1 := by
    exact_mod_cast hcop'.gcd_eq_one
  have hbez := Nat.gcd_eq_gcd_ab (p ^ m) (q ^ n)
  rw [hgcd] at hbez
  set a : ℤ := Nat.gcdA (p ^ m) (q ^ n)
  set b : ℤ := Nat.gcdB (p ^ m) (q ^ n)
  have hab : (a : ℚ) * (p : ℚ) ^ m + (b : ℚ) * (q : ℚ) ^ n = 1 := by
    have h1 : ((p ^ m : ℕ) : ℚ) * (a : ℚ) + ((q ^ n : ℕ) : ℚ) * (b : ℚ) = 1 := by
      exact_mod_cast hbez.symm
    push_cast at h1
    linarith
  refine ⟨fun v ↦ ((a : ℚ) * (p : ℚ) ^ m) * Φp v + ((b : ℚ) * (q : ℚ) ^ n) * Φq v,
    ⟨hp.1.affine_comb hq.1 hab, fun v ↦ ?_⟩, fun v hvp hvq ↦ by simp [hvp, hvq]⟩
  obtain ⟨zp, hzp⟩ := hm v
  obtain ⟨zq, hzq⟩ := hn v
  refine ⟨a * zp + b * zq, ?_⟩
  calc ((a : ℚ) * (p : ℚ) ^ m) * Φp v + ((b : ℚ) * (q : ℚ) ^ n) * Φq v
      = (a : ℚ) * ((p : ℚ) ^ m * Φp v) + (b : ℚ) * ((q : ℚ) ^ n * Φq v) := by ring
    _ = (a : ℚ) * (zp : ℚ) + (b : ℚ) * (zq : ℚ) := by rw [hzp, hzq]
    _ = ((a * zp + b * zq : ℤ) : ℚ) := by push_cast; ring

/-! ### Width-`k` Affine Relaxation `L^{k, A}_CSP(B)` (Equations L1–L2, Lemma 2.3) -/

/-- The canonical `Finset` of all partial homomorphisms `B[X] → A` when `A` is finite. -/
noncomputable def partialHomFinset {L : Language.{u, v}} {B A : Type*}
    [L.Structure B] [L.Structure A] [Finite A] (X : Finset B) :
    Finset (PartialHom L (B := B) (A := A) X) :=
  (Fintype.ofFinite (PartialHom L (B := B) (A := A) X)).elems

/-- Every partial homomorphism belongs to `partialHomFinset X`. -/
@[simp]
theorem mem_partialHomFinset {L : Language.{u, v}} {B A : Type*}
    [L.Structure B] [L.Structure A] [Finite A] {X : Finset B}
    (f : PartialHom L (B := B) (A := A) X) :
    f ∈ partialHomFinset (L := L) (B := B) (A := A) X :=
  (Fintype.ofFinite (PartialHom L (B := B) (A := A) X)).complete f

/-- Variable index `x_{X, f}` of the width-`k` affine relaxation `L^{k, A}_CSP(B)`. -/
abbrev CSPVar (L : Language.{u, v}) (B A : Type*) [L.Structure B] [L.Structure A] (k : ℕ) :
    Type _ :=
  Σ X : {X : Finset B // X.card ≤ k}, PartialHom L (B := B) (A := A) X.1

/-- An assignment `Φ : CSPVar L B A k → ℚ` solves the width-`k` affine relaxation
`L^{k, A}_CSP(B)` (Equations (L1) and (L2)). -/
def IsWidthKSolution {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    [Fintype A] (k : ℕ) (Φ : CSPVar L B A k → ℚ) : Prop :=
  (∀ (X : Finset B) (hX : X.card ≤ k) (b : B) (_hb : b ∈ X),
      let _ : DecidableEq B := Classical.decEq B
      ∀ (g : PartialHom L (B := B) (A := A) (X.erase b)),
      let _ : DecidablePred (fun f : PartialHom L (B := B) (A := A) X ↦
        f.restrict (Finset.erase_subset b X) = g) := Classical.decPred _
      ∑ f ∈ (partialHomFinset (L := L) (B := B) (A := A) X).filter
          (fun f ↦ f.restrict (Finset.erase_subset b X) = g), Φ ⟨⟨X, hX⟩, f⟩ =
      Φ ⟨⟨X.erase b, Finset.card_erase_le.trans hX⟩, g⟩) ∧
  (∑ f ∈ partialHomFinset (L := L) (B := B) (A := A) ∅, Φ ⟨⟨∅, Nat.zero_le k⟩, f⟩ = 1)

/-- Characterization of `IsWidthKSolution` by equations (L1) and (L2). -/
theorem isWidthKSolution_iff {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    [Fintype A] {k : ℕ} {Φ : CSPVar L B A k → ℚ} :
    IsWidthKSolution k Φ ↔
      (∀ (X : Finset B) (hX : X.card ≤ k) (b : B) (_hb : b ∈ X),
        let _ : DecidableEq B := Classical.decEq B
        ∀ (g : PartialHom L (B := B) (A := A) (X.erase b)),
        let _ : DecidablePred (fun f : PartialHom L (B := B) (A := A) X ↦
          f.restrict (Finset.erase_subset b X) = g) := Classical.decPred _
        ∑ f ∈ (partialHomFinset (L := L) (B := B) (A := A) X).filter
            (fun f ↦ f.restrict (Finset.erase_subset b X) = g), Φ ⟨⟨X, hX⟩, f⟩ =
        Φ ⟨⟨X.erase b, Finset.card_erase_le.trans hX⟩, g⟩) ∧
      (∑ f ∈ partialHomFinset (L := L) (B := B) (A := A) ∅, Φ ⟨⟨∅, Nat.zero_le k⟩, f⟩ = 1) :=
  Iff.rfl

/-- Explicit `LinearSystem` encoding of `L^{k, A}_CSP(B)` so Lemma 2.2 applies directly. -/
noncomputable def widthKSystem (L : Language.{u, v}) (B A : Type*) [L.Structure B] [L.Structure A]
    [Fintype A] (k : ℕ) : LinearSystem (CSPVar L B A k) :=
  let _ : DecidableEq B := Classical.decEq B
  let l1Eq (X : Finset B) (hX : X.card ≤ k) (b : B) (_hb : b ∈ X)
      (g : PartialHom L (B := B) (A := A) (X.erase b)) : LinearEquation (CSPVar L B A k) :=
    let _ : DecidablePred (fun f : PartialHom L (B := B) (A := A) X ↦
      f.restrict (Finset.erase_subset b X) = g) := Classical.decPred _
    { coeffs :=
        (∑ f ∈ (partialHomFinset (L := L) (B := B) (A := A) X).filter
            (fun f ↦ f.restrict (Finset.erase_subset b X) = g),
          Finsupp.single (⟨⟨X, hX⟩, f⟩ : CSPVar L B A k) (1 : ℚ)) -
        Finsupp.single (⟨⟨X.erase b, Finset.card_erase_le.trans hX⟩, g⟩ : CSPVar L B A k) (1 : ℚ)
      rhs := 0 }
  let l2Eq : LinearEquation (CSPVar L B A k) :=
    { coeffs := ∑ f ∈ partialHomFinset (L := L) (B := B) (A := A) ∅,
        Finsupp.single (⟨⟨∅, Nat.zero_le k⟩, f⟩ : CSPVar L B A k) (1 : ℚ)
      rhs := 1 }
  {e | (∃ X hX b hb g, e = l1Eq X hX b hb g) ∨ e = l2Eq}

/-- Solving `widthKSystem L B A k` is equivalent to `IsWidthKSolution k`. -/
theorem isSolution_widthKSystem_iff {L : Language.{u, v}} {B A : Type*}
    [L.Structure B] [L.Structure A] [Fintype A] (k : ℕ) (Φ : CSPVar L B A k → ℚ) :
    IsSolution (widthKSystem L B A k) Φ ↔ IsWidthKSolution k Φ := by
  classical
  have hsum_linear : ∀ (s : Finset (CSPVar L B A k)),
      (∑ x ∈ s, Finsupp.single x (1 : ℚ)).sum (fun v c ↦ c * Φ v) = ∑ x ∈ s, Φ x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finsupp.sum_add_index' (by simp) (by intros; ring),
        Finsupp.sum_single_index (by simp), one_mul, ih, Finset.sum_insert hx]
  have hsum_sub : ∀ (a b : CSPVar L B A k →₀ ℚ),
      (a - b).sum (fun v c ↦ c * Φ v) =
        a.sum (fun v c ↦ c * Φ v) - b.sum (fun v c ↦ c * Φ v) := by
    intro a b
    rw [sub_eq_add_neg, Finsupp.sum_add_index' (by simp) (by intros; ring),
      Finsupp.sum_neg_index (by simp)]
    simp [sub_eq_add_neg]
  have hl1 : ∀ (X : Finset B) (hX : X.card ≤ k) (b : B) (_hb : b ∈ X)
      (g : PartialHom L (B := B) (A := A) (X.erase b)),
      ((∑ f ∈ (partialHomFinset (L := L) (B := B) (A := A) X).filter
          (fun f ↦ f.restrict (Finset.erase_subset b X) = g),
        Finsupp.single (⟨⟨X, hX⟩, f⟩ : CSPVar L B A k) (1 : ℚ)) -
        Finsupp.single (⟨⟨X.erase b, Finset.card_erase_le.trans hX⟩, g⟩ : CSPVar L B A k)
          (1 : ℚ)).sum (fun v c ↦ c * Φ v) = 0 ↔
      ∑ f ∈ (partialHomFinset (L := L) (B := B) (A := A) X).filter
        (fun f ↦ f.restrict (Finset.erase_subset b X) = g), Φ ⟨⟨X, hX⟩, f⟩ =
      Φ ⟨⟨X.erase b, Finset.card_erase_le.trans hX⟩, g⟩ := by
    intro X hX b _hb g
    rw [hsum_sub, Finsupp.sum_single_index (by simp), one_mul]
    have hinj : Function.Injective (fun f : PartialHom L (B := B) (A := A) X ↦
        (⟨⟨X, hX⟩, f⟩ : CSPVar L B A k)) := fun _ _ h ↦ by cases h; rfl
    rw [← Finset.sum_image (f := fun x ↦ Finsupp.single x (1 : ℚ)) (fun _ _ _ _ h ↦ hinj h),
      hsum_linear, Finset.sum_image (fun _ _ _ _ h ↦ hinj h), sub_eq_zero]
  have hl2 : (∑ f ∈ partialHomFinset (L := L) (B := B) (A := A) ∅,
      Finsupp.single (⟨⟨∅, Nat.zero_le k⟩, f⟩ : CSPVar L B A k) (1 : ℚ)).sum
        (fun v c ↦ c * Φ v) = 1 ↔
      ∑ f ∈ partialHomFinset (L := L) (B := B) (A := A) ∅, Φ ⟨⟨∅, Nat.zero_le k⟩, f⟩ = 1 := by
    have hinj : Function.Injective (fun f : PartialHom L (B := B) (A := A) ∅ ↦
        (⟨⟨∅, Nat.zero_le k⟩, f⟩ : CSPVar L B A k)) := fun _ _ h ↦ by cases h; rfl
    rw [← Finset.sum_image (f := fun x ↦ Finsupp.single x (1 : ℚ)) (fun _ _ _ _ h ↦ hinj h),
      hsum_linear, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  constructor
  · intro h
    refine ⟨fun X hX b hb g ↦ ?_, ?_⟩
    · exact (hl1 X hX b hb g).mp (h _ (Or.inl ⟨X, hX, b, hb, g, rfl⟩))
    · exact hl2.mp (h _ (Or.inr rfl))
  · rintro ⟨h1, h2⟩ e (⟨X, hX, b, hb, g, rfl⟩ | rfl)
    · exact (hl1 X hX b hb g).mpr (h1 X hX b hb g)
    · exact hl2.mpr h2

/-- **Lemma 2.3 (`lem:csp-iso-subsets`)**: For every solution `Φ` of `L^{k, A}_CSP(B)`,
every `X` with `|X| ≤ k`, every `Y ⊆ X`, and every `g ∈ Hom(B[Y], A)`, the sum of `Φ(x_{X, f})`
over extensions `f` of `g` to `X` equals `Φ(x_{Y, g})`. -/
theorem lem_csp_iso_subsets {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    [Fintype A] {k : ℕ} {Φ : CSPVar L B A k → ℚ} (hΦ : IsWidthKSolution k Φ)
    {X Y : Finset B} (hX : X.card ≤ k) (hYX : Y ⊆ X) (g : PartialHom L (B := B) (A := A) Y) :
    let _ : DecidablePred (fun f : PartialHom L (B := B) (A := A) X ↦ f.restrict hYX = g) :=
      Classical.decPred _
    ∑ f ∈ (partialHomFinset (L := L) (B := B) (A := A) X).filter (fun f ↦ f.restrict hYX = g),
      Φ ⟨⟨X, hX⟩, f⟩ = Φ ⟨⟨Y, (Finset.card_le_card hYX).trans hX⟩, g⟩ := by
  classical
  suffices h : ∀ (d : ℕ) (X Y : Finset B) (hX : X.card ≤ k) (hYX : Y ⊆ X)
      (_ : (X \ Y).card = d) (g : PartialHom L (B := B) (A := A) Y),
      ∑ f ∈ (partialHomFinset (L := L) (B := B) (A := A) X).filter (fun f ↦ f.restrict hYX = g),
        Φ ⟨⟨X, hX⟩, f⟩ = Φ ⟨⟨Y, (Finset.card_le_card hYX).trans hX⟩, g⟩ by
    exact h (X \ Y).card X Y hX hYX rfl g
  intro d
  induction d with
  | zero =>
    intro X Y hX hYX hd g
    have hXY : X = Y := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp hd)) hYX
    subst hXY
    have hfilt : (partialHomFinset (L := L) (B := B) (A := A) X).filter
        (fun f ↦ f.restrict hYX = g) = {g} := by
      ext f; simp
    rw [hfilt, Finset.sum_singleton]
  | succ d ih =>
    intro X Y hX hYX hd g
    have hne : (X \ Y).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, hb⟩ := hne
    have hbX : b ∈ X := (Finset.mem_sdiff.mp hb).1
    have hbY : b ∉ Y := (Finset.mem_sdiff.mp hb).2
    have hYX' : Y ⊆ X.erase b := Finset.subset_erase.mpr ⟨hYX, hbY⟩
    have hX' : (X.erase b).card ≤ k := Finset.card_erase_le.trans hX
    have hd' : ((X.erase b) \ Y).card = d := by
      have hEq : (X.erase b) \ Y = (X \ Y).erase b := by ext x; simp; tauto
      rw [hEq, Finset.card_erase_of_mem hb, hd]; rfl
    have hstep : ∑ h ∈ (partialHomFinset (L := L) (B := B) (A := A) (X.erase b)).filter
          (fun h ↦ h.restrict hYX' = g), Φ ⟨⟨X.erase b, hX'⟩, h⟩ =
        Φ ⟨⟨Y, (Finset.card_le_card hYX').trans hX'⟩, g⟩ :=
      ih (X.erase b) Y hX' hYX' hd' g
    rw [← hstep]
    have hl1 : ∀ h ∈ (partialHomFinset (L := L) (B := B) (A := A) (X.erase b)).filter
          (fun h ↦ h.restrict hYX' = g),
        Φ ⟨⟨X.erase b, hX'⟩, h⟩ =
        ∑ f ∈ (partialHomFinset (L := L) (B := B) (A := A) X).filter
          (fun f ↦ f.restrict (Finset.erase_subset b X) = h), Φ ⟨⟨X, hX⟩, f⟩ := by
      intro h _
      exact (hΦ.1 X hX b hbX h).symm
    rw [Finset.sum_congr rfl hl1]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext f
      simp only [Finset.mem_filter, mem_partialHomFinset, true_and, Finset.mem_biUnion]
      constructor
      · intro hf
        refine ⟨f.restrict (Finset.erase_subset b X), ?_, rfl⟩
        simpa using hf
      · rintro ⟨h, hh, rfl⟩
        simpa using hh
    · intro h₁ _ h₂ _ hne'
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro f hf₁ hf₂
      simp only [Finset.mem_filter, mem_partialHomFinset, true_and] at hf₁ hf₂
      exact hne' (hf₁.symm.trans hf₂)

/-- Second part of **Lemma 2.3 (`lem:csp-iso-subsets`)**: for every `X` with `|X| ≤ k`,
the weights of all partial homomorphisms on `X` sum to `1`. -/
theorem lem_csp_iso_sum_eq_one {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    [Fintype A] {k : ℕ} {Φ : CSPVar L B A k → ℚ} (hΦ : IsWidthKSolution k Φ)
    {X : Finset B} (hX : X.card ≤ k) :
    ∑ f ∈ partialHomFinset (L := L) (B := B) (A := A) X, Φ ⟨⟨X, hX⟩, f⟩ = 1 := by
  classical
  rw [← hΦ.2]
  have hpart : ∀ g ∈ partialHomFinset (L := L) (B := B) (A := A) ∅,
      Φ ⟨⟨∅, Nat.zero_le k⟩, g⟩ =
      ∑ f ∈ (partialHomFinset (L := L) (B := B) (A := A) X).filter
        (fun f ↦ f.restrict (Finset.empty_subset X) = g), Φ ⟨⟨X, hX⟩, f⟩ :=
    fun g _ ↦ (lem_csp_iso_subsets hΦ hX (Finset.empty_subset X) g).symm
  rw [Finset.sum_congr rfl hpart, ← Finset.sum_biUnion]
  · congr 1
    ext f
    simp only [mem_partialHomFinset, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact ⟨f.restrict (Finset.empty_subset X), rfl⟩
  · intro g₁ _ g₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    simp only [Finset.mem_filter, mem_partialHomFinset, true_and] at hf₁ hf₂
    exact hne (hf₁.symm.trans hf₂)

/-! ### The `k`-Consistency Algorithm (Section 2) -/

/-- A family of sets of partial homomorphisms `X ↦ H(X) ⊆ Hom(B[X], A)` for `|X| ≤ k`. -/
abbrev KConsistencyFamily (L : Language.{u, v}) (B A : Type*) [L.Structure B] [L.Structure A]
    (k : ℕ) : Type _ :=
  (X : {X : Finset B // X.card ≤ k}) → Set (PartialHom L (B := B) (A := A) X.1)

/-- A family `H` is `k`-consistent if it satisfies both the Forth-Condition and Down-Closure. -/
def IsKConsistent {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A] {k : ℕ}
    (H : KConsistencyFamily L B A k) : Prop :=
  (∀ (X Y : {Z : Finset B // Z.card ≤ k}) (hYX : Y.1 ⊆ X.1)
      (f : PartialHom L (B := B) (A := A) Y.1),
      f ∈ H Y → ∃ g ∈ H X, g.restrict hYX = f) ∧
  (∀ (X Y : {Z : Finset B // Z.card ≤ k}) (hYX : Y.1 ⊆ X.1)
      (g : PartialHom L (B := B) (A := A) X.1),
      g ∈ H X → g.restrict hYX ∈ H Y)

/-- Characterization of `IsKConsistent` by the Forth-Condition and Down-Closure. -/
theorem isKConsistent_iff {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    {k : ℕ} {H : KConsistencyFamily L B A k} :
    IsKConsistent H ↔
      (∀ (X Y : {Z : Finset B // Z.card ≤ k}) (hYX : Y.1 ⊆ X.1)
          (f : PartialHom L (B := B) (A := A) Y.1),
          f ∈ H Y → ∃ g ∈ H X, g.restrict hYX = f) ∧
      (∀ (X Y : {Z : Finset B // Z.card ≤ k}) (hYX : Y.1 ⊆ X.1)
          (g : PartialHom L (B := B) (A := A) X.1),
          g ∈ H X → g.restrict hYX ∈ H Y) :=
  Iff.rfl

/-- Any pointwise union of `k`-consistent families is `k`-consistent. -/
theorem isKConsistent_sSup {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    {k : ℕ} (S : Set (KConsistencyFamily L B A k)) (hS : ∀ H ∈ S, IsKConsistent H) :
    IsKConsistent (sSup S) := by
  constructor
  · intro X Y hYX f hf
    rw [sSup_apply] at hf
    rcases Set.mem_iUnion.mp hf with ⟨⟨H, hHS⟩, hfH⟩
    obtain ⟨g, hgH, hgf⟩ := (hS H hHS).1 X Y hYX f hfH
    refine ⟨g, ?_, hgf⟩
    rw [sSup_apply]
    exact Set.mem_iUnion.mpr ⟨⟨H, hHS⟩, hgH⟩
  · intro X Y hYX g hg
    rw [sSup_apply] at hg
    rcases Set.mem_iUnion.mp hg with ⟨⟨H, hHS⟩, hgH⟩
    rw [sSup_apply]
    exact Set.mem_iUnion.mpr ⟨⟨H, hHS⟩, (hS H hHS).2 X Y hYX g hgH⟩

/-- The unique greatest `k`-consistent family `κ_k^A[B]` computed by the `k`-consistency
algorithm. -/
def kConsistency (L : Language.{u, v}) (B A : Type*) [L.Structure B] [L.Structure A] (k : ℕ) :
    KConsistencyFamily L B A k :=
  sSup {H : KConsistencyFamily L B A k | IsKConsistent H}

/-- `κ_k^A[B]` is `k`-consistent. -/
theorem isKConsistent_kConsistency (L : Language.{u, v}) (B A : Type*)
    [L.Structure B] [L.Structure A] (k : ℕ) :
    IsKConsistent (kConsistency L B A k) :=
  isKConsistent_sSup _ (fun _ h ↦ h)

/-- Every `k`-consistent family is pointwise contained in `κ_k^A[B]`. -/
theorem le_kConsistency_of_isKConsistent {L : Language.{u, v}} {B A : Type*}
    [L.Structure B] [L.Structure A] {k : ℕ} {H : KConsistencyFamily L B A k}
    (hH : IsKConsistent H) : H ≤ kConsistency L B A k :=
  le_sSup hH

/-- Every restriction of a global homomorphism survives `k`-consistency. -/
theorem ofHom_mem_kConsistency {L : Language.{u, v}} {B A : Type*}
    [L.Structure B] [L.Structure A] (k : ℕ) (h : B →[L] A)
    (X : {Z : Finset B // Z.card ≤ k}) :
    PartialHom.ofHom h X.1 ∈ kConsistency L B A k X := by
  let H : KConsistencyFamily L B A k := fun Z ↦ {PartialHom.ofHom h Z.1}
  have hH : IsKConsistent H :=
    ⟨fun X Y hYX f hf ↦ ⟨PartialHom.ofHom h X.1, rfl, by
        have : f = PartialHom.ofHom h Y.1 := hf
        subst this; simp⟩,
      fun X Y hYX g hg ↦ by
        have : g = PartialHom.ofHom h X.1 := hg
        subst this; simp [H]⟩
  exact le_kConsistency_of_isKConsistent hH X rfl

/-- The `k`-consistency algorithm accepts `B` iff `κ_k^A[B](X)` is nonempty for all `|X| ≤ k`. -/
def KConsistencyAccepts (L : Language.{u, v}) (A B : Type*) [L.Structure A] [L.Structure B]
    (k : ℕ) : Prop :=
  ∀ X : {Z : Finset B // Z.card ≤ k}, (kConsistency L B A k X).Nonempty

/-- Characterization of `KConsistencyAccepts`. -/
theorem kConsistencyAccepts_iff {L : Language.{u, v}} {A B : Type*}
    [L.Structure A] [L.Structure B] {k : ℕ} :
    KConsistencyAccepts L A B k ↔
      ∀ X : {Z : Finset B // Z.card ≤ k}, (kConsistency L B A k X).Nonempty :=
  Iff.rfl

/-! ### `ℤ`-Affine `k`-Consistency Relaxation (Section 5.1) -/

/-- An integer solution to `L^{k, A}_{ℤ-aff}(B, κ)` for a family `κ` of partial homomorphisms:
an integer-valued assignment `z` on `CSPVar L B A k` supported on `κ` satisfying the sum-to-1
and subset-marginal equations. -/
def IsZAffineSolution {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    [Fintype A] {k : ℕ} (κ : KConsistencyFamily L B A k) (z : CSPVar L B A k → ℤ) : Prop :=
  (∀ X f, f ∉ κ X → z ⟨X, f⟩ = 0) ∧
  (∀ X : {Z : Finset B // Z.card ≤ k},
    ∑ f ∈ partialHomFinset (L := L) (B := B) (A := A) X.1, z ⟨X, f⟩ = 1) ∧
  (∀ (X Y : {Z : Finset B // Z.card ≤ k}) (hYX : Y.1 ⊆ X.1)
      (g : PartialHom L (B := B) (A := A) Y.1),
      g ∈ κ Y →
      let _ : DecidablePred (fun f : PartialHom L (B := B) (A := A) X.1 ↦
        f.restrict hYX = g) := Classical.decPred _
      ∑ f ∈ (partialHomFinset (L := L) (B := B) (A := A) X.1).filter
        (fun f ↦ f.restrict hYX = g), z ⟨X, f⟩ = z ⟨Y, g⟩)

/-- Characterization of `IsZAffineSolution`. -/
theorem isZAffineSolution_iff {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    [Fintype A] {k : ℕ} {κ : KConsistencyFamily L B A k} {z : CSPVar L B A k → ℤ} :
    IsZAffineSolution κ z ↔
      (∀ X f, f ∉ κ X → z ⟨X, f⟩ = 0) ∧
      (∀ X : {Z : Finset B // Z.card ≤ k},
        ∑ f ∈ partialHomFinset (L := L) (B := B) (A := A) X.1, z ⟨X, f⟩ = 1) ∧
      (∀ (X Y : {Z : Finset B // Z.card ≤ k}) (hYX : Y.1 ⊆ X.1)
          (g : PartialHom L (B := B) (A := A) Y.1),
          g ∈ κ Y →
          let _ : DecidablePred (fun f : PartialHom L (B := B) (A := A) X.1 ↦
            f.restrict hYX = g) := Classical.decPred _
          ∑ f ∈ (partialHomFinset (L := L) (B := B) (A := A) X.1).filter
            (fun f ↦ f.restrict hYX = g), z ⟨X, f⟩ = z ⟨Y, g⟩) :=
  Iff.rfl

/-- An integral solution of `L^{k, A}_CSP(B)` whose support lies inside `κ` yields a solution
of `L^{k, A}_{ℤ-aff}(B, κ)`. -/
theorem isZAffineSolution_of_widthKSolution {L : Language.{u, v}} {B A : Type*}
    [L.Structure B] [L.Structure A] [Fintype A] {k : ℕ}
    {κ : KConsistencyFamily L B A k} {Φ : CSPVar L B A k → ℚ}
    (hΦ : IsWidthKSolution k Φ) (hint : ∀ v, ∃ z : ℤ, Φ v = (z : ℚ))
    (hsupp : ∀ X f, f ∉ κ X → Φ ⟨X, f⟩ = 0) :
    ∃ z : CSPVar L B A k → ℤ, IsZAffineSolution κ z ∧ ∀ v, (z v : ℚ) = Φ v := by
  classical
  choose z hz using hint
  refine ⟨z, ⟨?_, ?_, ?_⟩, fun v ↦ (hz v).symm⟩
  · intro X f hf
    have h0 : (z ⟨X, f⟩ : ℚ) = 0 := by rw [← hz, hsupp X f hf]
    exact Int.cast_eq_zero.mp h0
  · intro X
    have h1 := lem_csp_iso_sum_eq_one hΦ X.2
    have hcast : ((∑ f ∈ partialHomFinset (L := L) (B := B) (A := A) X.1, z ⟨X, f⟩ : ℤ) : ℚ) =
        1 := by
      push_cast
      have : ∀ f : PartialHom L (B := B) (A := A) X.1, (z ⟨X, f⟩ : ℚ) = Φ ⟨X, f⟩ :=
        fun f ↦ (hz ⟨X, f⟩).symm
      simp_rw [this]
      exact h1
    exact_mod_cast hcast
  · intro X Y hYX g _
    have hsub := lem_csp_iso_subsets hΦ X.2 hYX g
    have hcast : ((∑ f ∈ (partialHomFinset (L := L) (B := B) (A := A) X.1).filter
          (fun f ↦ f.restrict hYX = g), z ⟨X, f⟩ : ℤ) : ℚ) = (z ⟨Y, g⟩ : ℚ) := by
      push_cast
      have : ∀ f : PartialHom L (B := B) (A := A) X.1, (z ⟨X, f⟩ : ℚ) = Φ ⟨X, f⟩ :=
        fun f ↦ (hz ⟨X, f⟩).symm
      simp_rw [this, ← hz ⟨Y, g⟩]
      exact hsub
    exact Int.cast_injective hcast

/-- The `ℤ`-affine `k`-consistency algorithm accepts `B` iff `L^{k, A}_{ℤ-aff}(B, κ_k^A[B])`
has a solution. -/
def ZAffineAccepts (L : Language.{u, v}) (A B : Type*) [L.Structure A] [L.Structure B]
    [Fintype A] (k : ℕ) : Prop :=
  ∃ z : CSPVar L B A k → ℤ, IsZAffineSolution (kConsistency L B A k) z

/-- Characterization of `ZAffineAccepts`. -/
theorem zAffineAccepts_iff {L : Language.{u, v}} {A B : Type*} [L.Structure A] [L.Structure B]
    [Fintype A] {k : ℕ} :
    ZAffineAccepts L A B k ↔
      ∃ z : CSPVar L B A k → ℤ, IsZAffineSolution (kConsistency L B A k) z :=
  Iff.rfl

/-- Soundness of `ℤ`-affine `k`-consistency: every yes-instance is accepted. -/
theorem zAffineAccepts_of_inCSP {L : Language.{u, v}} {A B : Type*}
    [L.Structure A] [L.Structure B] [Fintype A] (k : ℕ) (h : InCSP L A B) :
    ZAffineAccepts L A B k := by
  classical
  obtain ⟨hBA⟩ := h
  refine ⟨fun v ↦ if v.2 = PartialHom.ofHom hBA v.1.1 then 1 else 0, ?_, ?_, ?_⟩
  · intro X f hf
    have hne : f ≠ PartialHom.ofHom hBA X.1 := fun heq ↦
      hf (heq ▸ ofHom_mem_kConsistency k hBA X)
    simp [hne]
  · intro X
    simp
  · intro X Y hYX g _
    by_cases hg : g = PartialHom.ofHom hBA Y.1
    · subst hg
      have hmem : PartialHom.ofHom hBA X.1 ∈
          (partialHomFinset (L := L) (B := B) (A := A) X.1).filter
            (fun f ↦ f.restrict hYX = PartialHom.ofHom hBA Y.1) := by
        simp
      dsimp only
      rw [Finset.sum_ite_eq' _ (PartialHom.ofHom hBA X.1) (fun _ ↦ (1 : ℤ))]
      simp [hmem]
    · have hnot : PartialHom.ofHom hBA X.1 ∉
          (partialHomFinset (L := L) (B := B) (A := A) X.1).filter
            (fun f ↦ f.restrict hYX = g) := by
        simp [Ne.symm hg]
      dsimp only
      rw [Finset.sum_ite_eq' _ (PartialHom.ofHom hBA X.1) (fun _ ↦ (1 : ℤ))]
      simp [hnot, hg]

/-- `ℤ`-affine `k`-consistency (with width function `k : ℕ → ℕ` of instance size `|B|`) solves
`CSP(A)` if it accepts exactly the yes-instances across all finite `L`-structures `B`. -/
def ZAffineSolves (L : Language.{0, 0}) (A : Type) [L.Structure A] [Fintype A]
    (k : ℕ → ℕ) : Prop :=
  ∀ (B : Type) [Fintype B] [L.Structure B],
    ZAffineAccepts L A B (k (Fintype.card B)) ↔ InCSP L A B

/-- Characterization of `ZAffineSolves`. -/
theorem zAffineSolves_iff {L : Language.{0, 0}} {A : Type} [L.Structure A] [Fintype A]
    {k : ℕ → ℕ} :
    ZAffineSolves L A k ↔
      ∀ (B : Type) [Fintype B] [L.Structure B],
        ZAffineAccepts L A B (k (Fintype.card B)) ↔ InCSP L A B :=
  Iff.rfl

/-! ### Sublinear Growth `o(n)` -/

/-- A width function `k : ℕ → ℕ` is sublinear (`k ∈ o(n)`). -/
def IsSublinear (k : ℕ → ℕ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop (fun n : ℕ ↦ (k n : ℝ)) (fun n : ℕ ↦ (n : ℝ))

/-- Characterization of `IsSublinear` in terms of `ε`-bounds. -/
theorem isSublinear_iff (k : ℕ → ℕ) :
    IsSublinear k ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, (k n : ℝ) ≤ ε * (n : ℝ) := by
  rw [IsSublinear, Asymptotics.isLittleO_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have := hN n hn
    simpa [Real.norm_eq_abs] using this
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    simpa [Real.norm_eq_abs] using hN n hn

/-- Every constant function `fun _ ↦ c` is sublinear. -/
theorem isSublinear_const (c : ℕ) : IsSublinear (fun _ ↦ c) := by
  rw [isSublinear_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((c : ℝ) / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 : (c : ℝ) / ε < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
  have h2 := (div_lt_iff₀ hε).mp h1
  linarith


end Papers.arxiv_2407_09097
