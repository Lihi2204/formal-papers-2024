module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Hridesh Kumar, "Local
   permutation polynomials and their companions", arXiv:2408.03382,
   https://arxiv.org/abs/2408.03382, DOI: https://doi.org/10.1016/j.ffa.2025.102717. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import PaperLib.Combinatorics.LatinSquare.Basic
public import PaperLib.FieldTheory.Finite.PermutationPolynomial

/-!
# Core Definitions for Local Permutation Polynomials and Companions

This module defines the objects studied in Sections 1, 2, and 4 of Hasan–Kumar
(`arXiv:2408.03382`), using canonical `Mathlib` and `PaperLib` carriers:
- reduced bivariate polynomials `f : MvPolynomial (Fin 2) F` with `f.degreeOf i < |F|`,
- local permutation polynomials (`IsLocalPermPoly`) and their Latin squares (`lppLatinSquare`),
- permutation polynomial tuples (`IsPermPolyTuple`) and their association (`AssociatedTuple`),
- permutation group polynomials (`IsPermGroupPoly`, `IsPermGroupPolyFor`),
- equivalence (`LPPEquiv`) and orthogonality / companions (`AreOrthogonalLPPs`, `IsCompanion`),
- simple intersection of permutations and univariate permutation polynomials (Definitions 4.1–4.2),
- fixed-point-free subgroups (`HasNoNonIdFixedPoints`) and the shared involution `pairSwapPerm`.
-/

namespace Papers.arxiv_2408_03382

public section

open MvPolynomial Polynomial

section Bivariate

variable {F : Type*} [Field F]

/-- Evaluation of a bivariate polynomial `f ∈ F[X, Y]` at `(x, y) ∈ F × F`. -/
def evalBivariate (f : MvPolynomial (Fin 2) F) (x y : F) : F :=
  MvPolynomial.eval ![x, y] f

lemma evalBivariate_def (f : MvPolynomial (Fin 2) F) :
    evalBivariate f = fun x y ↦ MvPolynomial.eval ![x, y] f := by rfl

@[simp]
lemma evalBivariate_apply (f : MvPolynomial (Fin 2) F) (x y : F) :
    evalBivariate f x y = MvPolynomial.eval ![x, y] f := by rfl

end Bivariate

section FiniteFieldDefs

variable {F : Type*} [Field F] [Fintype F]

/-- A bivariate polynomial `f ∈ F[X, Y]` is reduced over the finite field `F` if its degree in
each variable is strictly less than `|F|`. -/
def IsReducedBivariate (f : MvPolynomial (Fin 2) F) : Prop :=
  ∀ i : Fin 2, f.degreeOf i < Fintype.card F

lemma isReducedBivariate_iff {f : MvPolynomial (Fin 2) F} :
    IsReducedBivariate f ↔ ∀ i : Fin 2, f.degreeOf i < Fintype.card F := by rfl

/-- A bivariate polynomial `f ∈ F[X, Y]` is a local permutation polynomial (LPP) over `F` if it
is reduced and induces a Latin square on `F`, i.e., fixing either coordinate yields a bijection
on `F`. -/
def IsLocalPermPoly (f : MvPolynomial (Fin 2) F) : Prop :=
  IsReducedBivariate f ∧ IsLatinSquare (evalBivariate f)

lemma isLocalPermPoly_iff {f : MvPolynomial (Fin 2) F} :
    IsLocalPermPoly f ↔ IsReducedBivariate f ∧ IsLatinSquare (evalBivariate f) := by rfl

/-- The Latin square on `F` associated to a local permutation polynomial `f`. -/
def lppLatinSquare {f : MvPolynomial (Fin 2) F} (hf : IsLocalPermPoly f) : LatinSquare F :=
  ⟨evalBivariate f, hf.2.1, hf.2.2⟩

@[simp]
lemma lppLatinSquare_apply {f : MvPolynomial (Fin 2) F} (hf : IsLocalPermPoly f) (x y : F) :
    lppLatinSquare hf x y = evalBivariate f x y := by rfl

/-- A `q`-tuple `β = (β_0, …, β_{q-1}) ∈ S_q^q` is a permutation polynomial tuple if for every
`i ≠ j`, the permutation `β_i⁻¹ * β_j` has no fixed points. -/
def IsPermPolyTuple {α : Type*} [Fintype α] (β : Fin (Fintype.card α) → Equiv.Perm α) : Prop :=
  ∀ i j : Fin (Fintype.card α), i ≠ j → ∀ x : α, ((β i)⁻¹ * β j) x ≠ x

lemma isPermPolyTuple_iff {α : Type*} [Fintype α] {β : Fin (Fintype.card α) → Equiv.Perm α} :
    IsPermPolyTuple β ↔
      ∀ i j : Fin (Fintype.card α), i ≠ j → ∀ x : α, ((β i)⁻¹ * β j) x ≠ x := by rfl

/-- Equivalent pointwise characterization of `IsPermPolyTuple`: distinct entries disagree at
every point of `α`. -/
lemma isPermPolyTuple_iff_ne {α : Type*} [Fintype α] {β : Fin (Fintype.card α) → Equiv.Perm α} :
    IsPermPolyTuple β ↔ ∀ i j, i ≠ j → ∀ x : α, β i x ≠ β j x := by
  constructor
  · intro h i j hij x hEq
    have hne := h i j hij x
    rw [Equiv.Perm.mul_apply, ← hEq, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hne
    exact hne rfl
  · intro h i j hij x hEq
    apply h i j hij x
    have h1 := congrArg (β i) hEq
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
    exact h1.symm

/-- For any permutation polynomial tuple `β` and any `x ∈ α`, the map `i ↦ β i x` is bijective. -/
lemma IsPermPolyTuple.eval_bijective {α : Type*} [Fintype α]
    {β : Fin (Fintype.card α) → Equiv.Perm α}
    (hβ : IsPermPolyTuple β) (x : α) : Function.Bijective (fun i ↦ β i x) := by
  have hinj : Function.Injective (fun i ↦ β i x) := by
    intro i j hij
    by_contra hne
    exact (isPermPolyTuple_iff_ne.mp hβ) i j hne x hij
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, Fintype.card_fin _⟩

/-- Every permutation polynomial tuple over a field is injective as a map into `Equiv.Perm F`. -/
lemma IsPermPolyTuple.injective {β : Fin (Fintype.card F) → Equiv.Perm F}
    (hβ : IsPermPolyTuple β) : Function.Injective β := by
  intro i j hij
  by_contra hne
  exact (isPermPolyTuple_iff_ne.mp hβ) i j hne 0 (by rw [hij])

/-- Association relation of Lemma 2.1: `f(x, β_i(x)) = c_i` for all `i` and `x`,
with respect to the enumeration `c : Fin |F| ≃ F`. -/
def AssociatedTuple (c : Fin (Fintype.card F) ≃ F) (f : MvPolynomial (Fin 2) F)
    (β : Fin (Fintype.card F) → Equiv.Perm F) : Prop :=
  ∀ i : Fin (Fintype.card F), ∀ x : F, evalBivariate f x (β i x) = c i

lemma associatedTuple_iff {c : Fin (Fintype.card F) ≃ F} {f : MvPolynomial (Fin 2) F}
    {β : Fin (Fintype.card F) → Equiv.Perm F} :
    AssociatedTuple c f β ↔
      ∀ i : Fin (Fintype.card F), ∀ x : F, evalBivariate f x (β i x) = c i := by rfl

/-- A subgroup `G ≤ Equiv.Perm α` is fixed-point-free (every non-identity element has no fixed
point). -/
def HasNoNonIdFixedPoints {α : Type*} (G : Subgroup (Equiv.Perm α)) : Prop :=
  ∀ g ∈ G, g ≠ 1 → ∀ x : α, g x ≠ x

lemma hasNoNonIdFixedPoints_iff {α : Type*} {G : Subgroup (Equiv.Perm α)} :
    HasNoNonIdFixedPoints G ↔ ∀ g ∈ G, g ≠ 1 → ∀ x : α, g x ≠ x := by rfl

/-- An LPP `f` is a permutation group polynomial corresponding to a subgroup `G ≤ Equiv.Perm F`
if its associated permutation polynomial tuple has range equal to `G`. -/
def IsPermGroupPolyFor (c : Fin (Fintype.card F) ≃ F) (G : Subgroup (Equiv.Perm F))
    (f : MvPolynomial (Fin 2) F) : Prop :=
  IsLocalPermPoly f ∧
    ∃ β : Fin (Fintype.card F) → Equiv.Perm F,
      IsPermPolyTuple β ∧ AssociatedTuple c f β ∧ Set.range β = (G : Set (Equiv.Perm F))

lemma isPermGroupPolyFor_iff {c : Fin (Fintype.card F) ≃ F} {G : Subgroup (Equiv.Perm F)}
    {f : MvPolynomial (Fin 2) F} :
    IsPermGroupPolyFor c G f ↔
      IsLocalPermPoly f ∧
        ∃ β : Fin (Fintype.card F) → Equiv.Perm F,
          IsPermPolyTuple β ∧ AssociatedTuple c f β ∧
            Set.range β = (G : Set (Equiv.Perm F)) := by rfl

/-- An LPP `f` is a permutation group polynomial if its associated permutation polynomial tuple
forms a subgroup of `Equiv.Perm F`. -/
def IsPermGroupPoly (c : Fin (Fintype.card F) ≃ F) (f : MvPolynomial (Fin 2) F) : Prop :=
  ∃ G : Subgroup (Equiv.Perm F), IsPermGroupPolyFor c G f

lemma isPermGroupPoly_iff {c : Fin (Fintype.card F) ≃ F} {f : MvPolynomial (Fin 2) F} :
    IsPermGroupPoly c f ↔ ∃ G : Subgroup (Equiv.Perm F), IsPermGroupPolyFor c G f := by rfl

/-- Two LPPs `f, g ∈ F[X, Y]` are equivalent (Section 2) if their associated permutation polynomial
tuples `β, γ` satisfy `γ_i = σ * β_i * λ` for all `i`, for some `σ, λ ∈ Equiv.Perm F`. -/
def LPPEquiv (c : Fin (Fintype.card F) ≃ F) (f g : MvPolynomial (Fin 2) F) : Prop :=
  IsLocalPermPoly f ∧ IsLocalPermPoly g ∧
    ∃ (β γ : Fin (Fintype.card F) → Equiv.Perm F) (σ τ : Equiv.Perm F),
      IsPermPolyTuple β ∧ AssociatedTuple c f β ∧
      IsPermPolyTuple γ ∧ AssociatedTuple c g γ ∧
      ∀ i, γ i = σ * β i * τ

lemma lppEquiv_iff {c : Fin (Fintype.card F) ≃ F} {f g : MvPolynomial (Fin 2) F} :
    LPPEquiv c f g ↔
      IsLocalPermPoly f ∧ IsLocalPermPoly g ∧
        ∃ (β γ : Fin (Fintype.card F) → Equiv.Perm F) (σ τ : Equiv.Perm F),
          IsPermPolyTuple β ∧ AssociatedTuple c f β ∧
          IsPermPolyTuple γ ∧ AssociatedTuple c g γ ∧
          ∀ i, γ i = σ * β i * τ := by rfl

/-- Two bivariate LPPs `f, g ∈ F[X, Y]` are orthogonal (companions of each other) if the map
`(x, y) ↦ (f(x, y), g(x, y))` is a bijection on `F × F`. -/
def AreOrthogonalLPPs (f g : MvPolynomial (Fin 2) F) : Prop :=
  IsLocalPermPoly f ∧ IsLocalPermPoly g ∧
    Function.Bijective (fun p : F × F ↦ (evalBivariate f p.1 p.2, evalBivariate g p.1 p.2))

lemma areOrthogonalLPPs_iff {f g : MvPolynomial (Fin 2) F} :
    AreOrthogonalLPPs f g ↔
      IsLocalPermPoly f ∧ IsLocalPermPoly g ∧
        Function.Bijective
          (fun p : F × F ↦ (evalBivariate f p.1 p.2, evalBivariate g p.1 p.2)) := by rfl

/-- A companion of an LPP `f` is an LPP `g` orthogonal to `f`. -/
def IsCompanion (f g : MvPolynomial (Fin 2) F) : Prop :=
  AreOrthogonalLPPs f g

lemma isCompanion_iff {f g : MvPolynomial (Fin 2) F} :
    IsCompanion f g ↔ AreOrthogonalLPPs f g := by rfl

/-- An LPP `f` has a companion if there exists an LPP `g` orthogonal to `f`. -/
def HasCompanion (f : MvPolynomial (Fin 2) F) : Prop :=
  ∃ g : MvPolynomial (Fin 2) F, IsCompanion f g

lemma hasCompanion_iff {f : MvPolynomial (Fin 2) F} :
    HasCompanion f ↔ ∃ g : MvPolynomial (Fin 2) F, IsCompanion f g := by rfl

end FiniteFieldDefs

section SimpleIntersection

/-- Two permutations `σ, τ ∈ Equiv.Perm α` intersect simply if their graphs intersect in a
unique point, i.e., there is a unique `x` with `σ x = τ x`. -/
def IntersectsSimply {α : Type*} (σ τ : Equiv.Perm α) : Prop :=
  ∃! x : α, σ x = τ x

lemma intersectsSimply_iff_existsUnique {α : Type*} {σ τ : Equiv.Perm α} :
    IntersectsSimply σ τ ↔ ∃! x : α, σ x = τ x := by rfl

/-- Graph-cardinality characterization of `IntersectsSimply` matching Definition 4.1: `|{(c,
σ(c)) : c ∈ α} ∩ {(c, τ(c)) : c ∈ α}| = 1`. -/
lemma intersectsSimply_iff_card_graph_inter {α : Type*} [Fintype α] [DecidableEq α]
    {σ τ : Equiv.Perm α} :
    IntersectsSimply σ τ ↔
      ((Finset.univ.image (fun x : α ↦ (x, σ x))) ∩
        (Finset.univ.image (fun x : α ↦ (x, τ x)))).card = 1 := by
  have hEq :
      (Finset.univ.image (fun x : α ↦ (x, σ x))) ∩
          (Finset.univ.image (fun x : α ↦ (x, τ x))) =
        (Finset.univ.filter (fun x : α ↦ σ x = τ x)).image (fun x : α ↦ (x, σ x)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨x₁, rfl, rfl⟩, ⟨x₂, hx₂, hy⟩⟩
      exact ⟨x₁, by rw [← hy, hx₂], rfl, rfl⟩
    · rintro ⟨x₁, hx₁, rfl, rfl⟩
      exact ⟨⟨x₁, rfl, rfl⟩, ⟨x₁, rfl, hx₁.symm⟩⟩
  rw [hEq, Finset.card_image_of_injective _ (fun x₁ x₂ h ↦ congrArg Prod.fst h),
    Finset.card_eq_one]
  constructor
  · rintro ⟨x, hx, huniq⟩
    refine ⟨x, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hy ↦ huniq y hy, fun hy ↦ hy ▸ hx⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_, ?_⟩
    · have hmem : x ∈ Finset.univ.filter (fun y : α ↦ σ y = τ y) := by rw [hx]; simp
      exact (Finset.mem_filter.mp hmem).2
    · intro y hy
      have hmem : y ∈ ({x} : Finset α) := by
        rw [← hx]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
      exact Finset.mem_singleton.mp hmem

/-- Simple intersection is equivalent to `σ * τ⁻¹` having a unique fixed point. -/
lemma intersectsSimply_iff_unique_fixedPt {α : Type*} {σ τ : Equiv.Perm α} :
    IntersectsSimply σ τ ↔ ∃! y : α, (σ * τ⁻¹) y = y := by
  rw [intersectsSimply_iff_existsUnique]
  constructor
  · rintro ⟨x, hx, huniq⟩
    refine ⟨τ x, ?_, ?_⟩
    · dsimp only
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply, hx]
    · intro y hy
      have h1 : σ (τ.symm y) = τ (τ.symm y) := by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] at hy
        rw [Equiv.apply_symm_apply]
        exact hy
      have h2 := huniq (τ.symm y) h1
      simpa using congrArg τ h2
  · rintro ⟨y, hy, huniq⟩
    refine ⟨τ.symm y, ?_, ?_⟩
    · dsimp only
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] at hy
      rw [Equiv.apply_symm_apply]
      exact hy
    · intro x hx
      have h1 : (σ * τ⁻¹) (τ x) = τ x := by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply, hx]
      have h2 := huniq (τ x) h1
      simpa using congrArg τ.symm h2

/-- Conjugation by an equivalence preserves simple intersection. -/
lemma intersectsSimply_permCongr_iff {α β : Type*} (e : α ≃ β) (σ τ : Equiv.Perm α) :
    IntersectsSimply (e.permCongr σ) (e.permCongr τ) ↔ IntersectsSimply σ τ := by
  rw [intersectsSimply_iff_existsUnique, intersectsSimply_iff_existsUnique]
  constructor
  · rintro ⟨y, hy, huniq⟩
    refine ⟨e.symm y, ?_, ?_⟩
    · apply e.injective
      simpa [Equiv.permCongr_apply] using hy
    · intro x hx
      have h1 : (e.permCongr σ) (e x) = (e.permCongr τ) (e x) := by
        simp [Equiv.permCongr_apply, hx]
      exact (e.symm_apply_eq.mpr (huniq (e x) h1).symm).symm
  · rintro ⟨x, hx, huniq⟩
    refine ⟨e x, ?_, ?_⟩
    · simp [Equiv.permCongr_apply, hx]
    · intro y hy
      have h1 : σ (e.symm y) = τ (e.symm y) :=
        e.injective (by simpa [Equiv.permCongr_apply] using hy)
      exact e.symm_apply_eq.mp (huniq (e.symm y) h1)

/-- Definition 4.1: two univariate permutation polynomials `h₁, h₂ ∈ F[X]`
intersect simply if `|{(c, h₁(c)) : c ∈ F} ∩ {(c, h₂(c)) : c ∈ F}| = 1`. -/
def PolyIntersectsSimply {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h₁ h₂ : Polynomial F) : Prop :=
  h₁.IsPermutation ∧ h₂.IsPermutation ∧
    ((Finset.univ.image (fun x : F ↦ (x, h₁.eval x))) ∩
      (Finset.univ.image (fun x : F ↦ (x, h₂.eval x)))).card = 1

lemma polyIntersectsSimply_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {h₁ h₂ : Polynomial F} :
    PolyIntersectsSimply h₁ h₂ ↔
      ∃ (hh₁ : h₁.IsPermutation) (hh₂ : h₂.IsPermutation),
        IntersectsSimply hh₁.toEquiv hh₂.toEquiv := by
  unfold PolyIntersectsSimply
  constructor
  · rintro ⟨hh₁, hh₂, hcard⟩
    refine ⟨hh₁, hh₂, intersectsSimply_iff_card_graph_inter.mpr ?_⟩
    simpa [Polynomial.IsPermutation.toEquiv_apply] using hcard
  · rintro ⟨hh₁, hh₂, hinter⟩
    refine ⟨hh₁, hh₂, ?_⟩
    have hcard := intersectsSimply_iff_card_graph_inter.mp hinter
    simpa [Polynomial.IsPermutation.toEquiv_apply] using hcard

/-- Definition 4.2: a univariate permutation polynomial `h ∈ F[X]` intersects a bivariate LPP
`f ∈ F[X, Y]` simply if `h` intersects every component `β_i` of `f`'s permutation polynomial
tuple simply. -/
def PolyIntersectsLPPSimply {F : Type*} [Field F] [Fintype F] (c : Fin (Fintype.card F) ≃ F)
    (h : Polynomial F) (f : MvPolynomial (Fin 2) F) : Prop :=
  ∃ (hh : h.IsPermutation), IsLocalPermPoly f ∧
    ∃ β : Fin (Fintype.card F) → Equiv.Perm F,
      IsPermPolyTuple β ∧ AssociatedTuple c f β ∧
      ∀ i, IntersectsSimply hh.toEquiv (β i)

lemma polyIntersectsLPPSimply_iff {F : Type*} [Field F] [Fintype F]
    {c : Fin (Fintype.card F) ≃ F} {h : Polynomial F} {f : MvPolynomial (Fin 2) F} :
    PolyIntersectsLPPSimply c h f ↔
      ∃ (hh : h.IsPermutation), IsLocalPermPoly f ∧
        ∃ β : Fin (Fintype.card F) → Equiv.Perm F,
          IsPermPolyTuple β ∧ AssociatedTuple c f β ∧
          ∀ i, IntersectsSimply hh.toEquiv (β i) := Iff.rfl

end SimpleIntersection

section PairSwap

/-- The involution `a = (0, 1)(2, 3)⋯(2n - 2, 2n - 1)` on `Fin (2 * n)` used in Theorems 3.1,
3.2, and 3.3. -/
def pairSwapPerm (n : ℕ) : Equiv.Perm (Fin (2 * n)) where
  toFun x :=
    if h : x.val % 2 = 0 then
      ⟨x.val + 1, by omega⟩
    else
      ⟨x.val - 1, by omega⟩
  invFun x :=
    if h : x.val % 2 = 0 then
      ⟨x.val + 1, by omega⟩
    else
      ⟨x.val - 1, by omega⟩
  left_inv x := by
    ext
    by_cases hx : x.val % 2 = 0
    · have h1 : (x.val + 1) % 2 ≠ 0 := by omega
      simp [hx, h1]
    · have h1 : (x.val - 1) % 2 = 0 := by omega
      simp [hx, h1]
      omega
  right_inv x := by
    ext
    by_cases hx : x.val % 2 = 0
    · have h1 : (x.val + 1) % 2 ≠ 0 := by omega
      simp [hx, h1]
    · have h1 : (x.val - 1) % 2 = 0 := by omega
      simp [hx, h1]
      omega

lemma pairSwapPerm_apply_even {n : ℕ} (x : Fin (2 * n)) (hx : x.val % 2 = 0) :
    (pairSwapPerm n x).val = x.val + 1 := by
  simp [pairSwapPerm, hx]

lemma pairSwapPerm_apply_odd {n : ℕ} (x : Fin (2 * n)) (hx : x.val % 2 = 1) :
    (pairSwapPerm n x).val = x.val - 1 := by
  have hne : x.val % 2 ≠ 0 := by omega
  simp [pairSwapPerm, hne]

@[simp]
lemma pairSwapPerm_sq (n : ℕ) : pairSwapPerm n * pairSwapPerm n = 1 := by
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  by_cases hx : x.val % 2 = 0
  · have h1 : (pairSwapPerm n x).val = x.val + 1 := pairSwapPerm_apply_even x hx
    have h2 : (pairSwapPerm n x).val % 2 = 1 := by omega
    rw [pairSwapPerm_apply_odd _ h2, h1]
    omega
  · have hx1 : x.val % 2 = 1 := by omega
    have h1 : (pairSwapPerm n x).val = x.val - 1 := pairSwapPerm_apply_odd x hx1
    have h2 : (pairSwapPerm n x).val % 2 = 0 := by omega
    rw [pairSwapPerm_apply_even _ h2, h1]
    omega

@[simp]
lemma pairSwapPerm_inv (n : ℕ) : (pairSwapPerm n)⁻¹ = pairSwapPerm n := by
  rw [inv_eq_iff_mul_eq_one, pairSwapPerm_sq]

/-- For `n ≥ 1`, `pairSwapPerm n` has order `2`. -/
lemma orderOf_pairSwapPerm {n : ℕ} (hn : 0 < n) : orderOf (pairSwapPerm n) = 2 := by
  refine orderOf_eq_prime (by rw [sq, pairSwapPerm_sq]) ?_
  intro h1
  have h0 : (pairSwapPerm n ⟨0, by omega⟩).val = (⟨0, by omega⟩ : Fin (2 * n)).val :=
    congrArg Fin.val (Equiv.Perm.congr_fun h1 ⟨0, by omega⟩)
  simp [pairSwapPerm] at h0

/-- The explicit list of adjacent transpositions `[(0, 1), (2, 3), …, (2n - 2, 2n - 1)]` on
`Fin (2 * n)`. -/
def pairSwapList (n : ℕ) : List (Equiv.Perm (Fin (2 * n))) :=
  (List.finRange n).map fun i ↦
    Equiv.swap (⟨2 * i.val, by omega⟩ : Fin (2 * n)) ⟨2 * i.val + 1, by omega⟩

/-- `pairSwapPerm n` equals the product of the disjoint transpositions
`(0, 1)(2, 3)⋯(2n - 2, 2n - 1)`. -/
theorem pairSwapPerm_eq_prod_swaps (n : ℕ) :
    pairSwapPerm n = (pairSwapList n).prod := by
  have hgen : ∀ (L : List (Fin n)), L.Nodup → ∀ (x : Fin (2 * n)),
      (L.map fun i ↦
        Equiv.swap (⟨2 * i.val, by omega⟩ : Fin (2 * n)) ⟨2 * i.val + 1, by omega⟩).prod x =
        if (⟨x.val / 2, by omega⟩ : Fin n) ∈ L then pairSwapPerm n x else x := by
    intro L hnd
    induction L with
    | nil =>
      intro x
      simp
    | cons a tl ih =>
      rcases List.nodup_cons.mp hnd with ⟨ha_not_mem, htl⟩
      intro x
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih htl, List.mem_cons]
      by_cases hmem : (⟨x.val / 2, by omega⟩ : Fin n) ∈ tl
      · have hne : x.val / 2 ≠ a.val := by
          intro hEq
          have hfin : (⟨x.val / 2, by omega⟩ : Fin n) = a := Fin.ext hEq
          exact ha_not_mem (hfin ▸ hmem)
        have hpx : (pairSwapPerm n x).val / 2 = x.val / 2 := by
          by_cases hx : x.val % 2 = 0
          · rw [pairSwapPerm_apply_even x hx]; omega
          · rw [pairSwapPerm_apply_odd x (by omega)]; omega
        have h1 : pairSwapPerm n x ≠ ⟨2 * a.val, by omega⟩ := by
          intro hEq
          have hval : (pairSwapPerm n x).val = 2 * a.val := congrArg Fin.val hEq
          omega
        have h2 : pairSwapPerm n x ≠ ⟨2 * a.val + 1, by omega⟩ := by
          intro hEq
          have hval : (pairSwapPerm n x).val = 2 * a.val + 1 := congrArg Fin.val hEq
          omega
        simp only [hmem, ↓reduceIte, or_true, Equiv.swap_apply_of_ne_of_ne h1 h2]
      · simp only [hmem, ↓reduceIte, or_false]
        by_cases hxa : (⟨x.val / 2, by omega⟩ : Fin n) = a
        · simp only [hxa, ↓reduceIte]
          have hval : x.val / 2 = a.val := congrArg Fin.val hxa
          by_cases hev : x.val % 2 = 0
          · have hx0 : x = ⟨2 * a.val, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hx0, Equiv.swap_apply_left]
            exact Fin.ext (by
              rw [pairSwapPerm_apply_even ⟨2 * a.val, by omega⟩ (by dsimp; omega)])
          · have hx1 : x = ⟨2 * a.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hx1, Equiv.swap_apply_right]
            exact Fin.ext (by
              rw [pairSwapPerm_apply_odd ⟨2 * a.val + 1, by omega⟩ (by dsimp; omega)]
              rfl)
        · simp only [hxa, ↓reduceIte]
          have hne : x.val / 2 ≠ a.val := fun h ↦ hxa (Fin.ext h)
          have h1 : x ≠ ⟨2 * a.val, by omega⟩ := by
            intro hEq; have hv : x.val = 2 * a.val := congrArg Fin.val hEq; omega
          have h2 : x ≠ ⟨2 * a.val + 1, by omega⟩ := by
            intro hEq; have hv : x.val = 2 * a.val + 1 := congrArg Fin.val hEq; omega
          exact Equiv.swap_apply_of_ne_of_ne h1 h2
  ext x
  have hx := hgen (List.finRange n) (List.nodup_finRange n) x
  have hmem : (⟨x.val / 2, by omega⟩ : Fin n) ∈ List.finRange n := List.mem_finRange _
  simp only [hmem, ↓reduceIte] at hx
  exact congrArg Fin.val hx.symm

end PairSwap

end

end Papers.arxiv_2408_03382
