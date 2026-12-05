module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Shiyuan, Liu Dong, Zhao Yueqiang,
   "Symmetric Biderivations on Complex Semisimple Lie Algebras", arXiv:2407.05581,
   https://arxiv.org/abs/2407.05581v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05581.SuperBiderivations
public import Mathlib.Order.Disjoint
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.Algebra.Lie.Submodule.Decomposition
import TauCeti.Algebra.Lie.Submodule.Interval

/-!
# Structure of Classical Simple Lie Superalgebras (`arXiv:2407.05581` §4.6)

Develops the structural definitions and Kac-style properties of classical simple Lie superalgebras
supporting the Section 4.6 Corollary of Shiyuan Liu, Dong Liu, and Yueqiang Zhao,
*Symmetric Biderivations on Complex Semisimple Lie Algebras*, `arXiv:2407.05581`
(`main.tex`, lines 797–801).

## Main declarations

- `Papers.arxiv_2407_05581.IsGradedIdeal`: `ZMod 2`-graded ideals of a Lie superalgebra.
- `Papers.arxiv_2407_05581.IsSimpleLieSuperalgebra`: simple Lie superalgebras
  (`[L, L] ≠ ⊥` with only `⊥` and `⊤` as graded ideals).
- `Papers.arxiv_2407_05581.IsClassicalSimpleLieSuperalgebra`: classical simple Lie
  superalgebras (simple with completely reducible `↥(ℒ 0)`-module `↥(ℒ 1)`).
- `Papers.arxiv_2407_05581.hasCentralRadical_even_of_isClassicalSimple`: reductivity of the
  even part `↥(ℒ 0)` (`LieAlgebra.HasCentralRadical ℂ ↥(ℒ 0)`).
- `Papers.arxiv_2407_05581.oddMaxTrivFull`,
  `Papers.arxiv_2407_05581.centralWeightSub`,
  `Papers.arxiv_2407_05581.centralWeightSub_oddMaxTrivFull_zero_eq_bot`,
  `Papers.arxiv_2407_05581.bracket_Z_W_mem_derivedSeries`: central-weight decomposition and
  bracket infrastructure for `Z_{ℒ 1}([ℒ 0, ℒ 0])`.

## Source correspondence

- Section 4.6 (`main.tex`, lines 797–801):
  `IsGradedIdeal`, `IsSimpleLieSuperalgebra`, `IsClassicalSimpleLieSuperalgebra`, and
  `hasCentralRadical_even_of_isClassicalSimple`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_05581

open LieAlgebra LieModule TauCeti Superalgebra

open scoped Papers.arxiv_2407_05581

/-! ### Graded ideals, simple, and classical simple Lie superalgebras -/

section Definitions

/-- A submodule `I` of a Lie superalgebra `(L, ℒ)` is a **graded ideal** if it is a graded
submodule (`Superalgebra.IsGradedSubmodule ℒ I`) preserved under left superbracketing by `L`. -/
def IsGradedIdeal {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (I : Submodule R L) : Prop :=
  IsGradedSubmodule ℒ I ∧ ∀ x : L, ∀ y ∈ I, LieSuperalgebra.bracket ℒ x y ∈ I

/-- Definitional unfolding of `IsGradedIdeal`. -/
theorem isGradedIdeal_def {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (I : Submodule R L) :
    IsGradedIdeal ℒ I =
      (IsGradedSubmodule ℒ I ∧ ∀ x : L, ∀ y ∈ I, LieSuperalgebra.bracket ℒ x y ∈ I) := by rfl

/-- Characterization of graded ideals via `IsGradedSubmodule` and left bracket closure. -/
@[simp, grind =]
theorem isGradedIdeal_iff {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {I : Submodule R L} :
    IsGradedIdeal ℒ I ↔
      IsGradedSubmodule ℒ I ∧ ∀ x : L, ∀ y ∈ I, LieSuperalgebra.bracket ℒ x y ∈ I :=
  Iff.rfl

/-- A graded ideal is a graded submodule. -/
theorem IsGradedIdeal.isGradedSubmodule {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {I : Submodule R L} (hI : IsGradedIdeal ℒ I) : IsGradedSubmodule ℒ I :=
  hI.1

/-- Left superbracketing preserves a graded ideal. -/
theorem IsGradedIdeal.bracket_mem_left {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {I : Submodule R L} (hI : IsGradedIdeal ℒ I) (x : L) {y : L} (hy : y ∈ I) :
    LieSuperalgebra.bracket ℒ x y ∈ I :=
  hI.2 x y hy

/-- Right superbracketing preserves a graded ideal. -/
theorem IsGradedIdeal.bracket_mem_right {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {I : Submodule R L} (hI : IsGradedIdeal ℒ I) {y : L} (hy : y ∈ I) (x : L) :
    LieSuperalgebra.bracket ℒ y x ∈ I := by
  have hhom : ∀ {i j : ZMod 2} {a b : L}, a ∈ ℒ i → b ∈ ℒ j → a ∈ I →
      LieSuperalgebra.bracket ℒ a b ∈ I := fun {i j a b} ha hb haI ↦ by
    rw [LieSuperalgebra.bracket_skew ha hb]
    rcases Int.units_eq_one_or (koszulSign i j) with h | h
    · simp [h, hI.bracket_mem_left b haI]
    · simp [Units.smul_def, h, hI.bracket_mem_left b haI]
  have h00 := hhom (proj_mem ℒ 0 y) (proj_mem ℒ 0 x) (hI.isGradedSubmodule 0 y hy)
  have h01 := hhom (proj_mem ℒ 0 y) (proj_mem ℒ 1 x) (hI.isGradedSubmodule 0 y hy)
  have h10 := hhom (proj_mem ℒ 1 y) (proj_mem ℒ 0 x) (hI.isGradedSubmodule 1 y hy)
  have h11 := hhom (proj_mem ℒ 1 y) (proj_mem ℒ 1 x) (hI.isGradedSubmodule 1 y hy)
  have hx0 : LieSuperalgebra.bracket ℒ y (proj ℒ 0 x) ∈ I := by
    rw [← proj_zero_add_proj_one ℒ y, map_add, LinearMap.add_apply]
    exact add_mem h00 h10
  have hx1 : LieSuperalgebra.bracket ℒ y (proj ℒ 1 x) ∈ I := by
    rw [← proj_zero_add_proj_one ℒ y, map_add, LinearMap.add_apply]
    exact add_mem h01 h11
  rw [← proj_zero_add_proj_one ℒ x, map_add]
  exact add_mem hx0 hx1

/-- Constructing a graded ideal from an even submodule `I₀ ≤ ℒ 0` and an odd submodule `I₁ ≤ ℒ 1`
stable under bracketing by `ℒ 0` and `ℒ 1`. -/
theorem isGradedIdeal_of_parts {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {I₀ I₁ : Submodule R L} (hI₀ : I₀ ≤ ℒ 0) (hI₁ : I₁ ≤ ℒ 1)
    (h00 : ∀ x ∈ ℒ 0, ∀ a ∈ I₀, LieSuperalgebra.bracket ℒ x a ∈ I₀)
    (h01 : ∀ x ∈ ℒ 0, ∀ b ∈ I₁, LieSuperalgebra.bracket ℒ x b ∈ I₁)
    (h10 : ∀ y ∈ ℒ 1, ∀ a ∈ I₀, LieSuperalgebra.bracket ℒ y a ∈ I₁)
    (h11 : ∀ y ∈ ℒ 1, ∀ b ∈ I₁, LieSuperalgebra.bracket ℒ y b ∈ I₀) :
    IsGradedIdeal ℒ (I₀ ⊔ I₁) := by
  refine ⟨fun i x hx ↦ ?_, fun x z hz ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [proj_of_mem_same ℒ (hI₀ ha), proj_of_mem_ne ℒ (hI₁ hb) (by decide), add_zero]
      exact Submodule.mem_sup_left ha
    · rw [proj_of_mem_ne ℒ (hI₀ ha) (by decide), proj_of_mem_same ℒ (hI₁ hb), zero_add]
      exact Submodule.mem_sup_right hb
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
    have ha0 := h00 _ (proj_mem ℒ 0 x) a ha
    have hb0 := h01 _ (proj_mem ℒ 0 x) b hb
    have ha1 := h10 _ (proj_mem ℒ 1 x) a ha
    have hb1 := h11 _ (proj_mem ℒ 1 x) b hb
    have ha' : LieSuperalgebra.bracket ℒ x a ∈ I₀ ⊔ I₁ := by
      rw [← proj_zero_add_proj_one ℒ x, map_add, LinearMap.add_apply]
      exact add_mem (Submodule.mem_sup_left ha0) (Submodule.mem_sup_right ha1)
    have hb' : LieSuperalgebra.bracket ℒ x b ∈ I₀ ⊔ I₁ := by
      rw [← proj_zero_add_proj_one ℒ x, map_add, LinearMap.add_apply]
      exact add_mem (Submodule.mem_sup_right hb0) (Submodule.mem_sup_left hb1)
    rw [map_add]
    exact add_mem ha' hb'

/-- The derived submodule `LieSuperalgebra.derivedSubmodule ℒ` is a graded ideal. -/
theorem isGradedIdeal_derivedSubmodule {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    IsGradedIdeal ℒ (LieSuperalgebra.derivedSubmodule ℒ) :=
  ⟨LieSuperalgebra.isGradedSubmodule_derivedSubmodule ℒ,
    fun x y _ ↦ LieSuperalgebra.bracket_mem_derivedSubmodule ℒ x y⟩

/-- The center `LieSuperalgebra.centerSubmodule ℒ` is a graded ideal. -/
theorem isGradedIdeal_centerSubmodule {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] :
    IsGradedIdeal ℒ (LieSuperalgebra.centerSubmodule ℒ) :=
  ⟨LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ, fun x y hy ↦ by
    rw [← proj_zero_add_proj_one ℒ x, map_add, LinearMap.add_apply]
    rw [LieSuperalgebra.bracket_skew_of_mem_zero_left ℒ (proj_mem ℒ 0 x) y,
      (LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp hy (proj ℒ 0 x), neg_zero, zero_add]
    have hy0c : proj ℒ 0 y ∈ LieSuperalgebra.centerSubmodule ℒ :=
      LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ 0 y hy
    have hy1c : proj ℒ 1 y ∈ LieSuperalgebra.centerSubmodule ℒ :=
      LieSuperalgebra.isGradedSubmodule_centerSubmodule ℒ 1 y hy
    rw [← proj_zero_add_proj_one ℒ y, map_add,
      LieSuperalgebra.bracket_skew (proj_mem ℒ 1 x) (proj_mem ℒ 0 y),
      (LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp hy0c (proj ℒ 1 x), smul_zero, neg_zero,
      LieSuperalgebra.bracket_skew (proj_mem ℒ 1 x) (proj_mem ℒ 1 y),
      (LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp hy1c (proj ℒ 1 x), smul_zero, neg_zero,
      add_zero]
    exact zero_mem _⟩

/-- A Lie superalgebra `(L, ℒ)` over `R` is **simple** if `[L, L] ≠ ⊥` and its only graded
ideals are `⊥` and `⊤`. -/
class IsSimpleLieSuperalgebra (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] : Prop where
  /-- The derived submodule `[L, L]` is nonzero. -/
  derivedSubmodule_ne_bot : LieSuperalgebra.derivedSubmodule ℒ ≠ ⊥
  /-- Every graded ideal of `(L, ℒ)` is trivial (`⊥`) or whole (`⊤`). -/
  eq_bot_or_eq_top : ∀ I : Submodule R L, IsGradedIdeal ℒ I → I = ⊥ ∨ I = ⊤

/-- A Lie superalgebra `(L, ℒ)` over `K` (with `2` invertible) is **classical simple** if it is
simple and `↥(ℒ 1)` is a completely reducible `↥(ℒ 0)`-module (`ComplementedLattice`), following
Kac's classification criterion. -/
class IsClassicalSimpleLieSuperalgebra (K : Type*) {L : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup L] [Module K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] : Prop extends IsSimpleLieSuperalgebra K ℒ where
  /-- The odd subspace `↥(ℒ 1)` is a completely reducible `↥(ℒ 0)`-module. -/
  complementedLattice_odd : ComplementedLattice (LieSubmodule K ↥(ℒ 0) ↥(ℒ 1))

scoped instance instComplementedLatticeOddOfIsClassicalSimple
    {K L : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [IsClassicalSimpleLieSuperalgebra K ℒ] :
    ComplementedLattice (LieSubmodule K ↥(ℒ 0) ↥(ℒ 1)) :=
  IsClassicalSimpleLieSuperalgebra.complementedLattice_odd

end Definitions

/-! ### Structural properties of classical simple Lie superalgebras over `ℂ` -/

section KacStructure

/-- Every simple Lie superalgebra is perfect: `[L, L] = ⊤`. -/
theorem derivedSubmodule_eq_top_of_isSimple {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    [IsSimpleLieSuperalgebra R ℒ] :
    LieSuperalgebra.derivedSubmodule ℒ = ⊤ :=
  (IsSimpleLieSuperalgebra.eq_bot_or_eq_top _ (isGradedIdeal_derivedSubmodule ℒ)).resolve_left
    IsSimpleLieSuperalgebra.derivedSubmodule_ne_bot

/-- Every simple Lie superalgebra has trivial center `centerSubmodule ℒ = ⊥`. -/
theorem centerSubmodule_eq_bot_of_isSimple {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    [IsSimpleLieSuperalgebra R ℒ] :
    LieSuperalgebra.centerSubmodule ℒ = ⊥ := by
  refine (IsSimpleLieSuperalgebra.eq_bot_or_eq_top _
    (isGradedIdeal_centerSubmodule ℒ)).resolve_right ?_
  intro htop
  have hder : LieSuperalgebra.derivedSubmodule ℒ = ⊥ := by
    rw [eq_bot_iff, LieSuperalgebra.derivedSubmodule_le_iff]
    intro x y
    have hx : x ∈ LieSuperalgebra.centerSubmodule ℒ := by rw [htop]; trivial
    rw [Submodule.mem_bot]
    exact (LieSuperalgebra.mem_centerSubmodule_iff ℒ).mp hx y
  exact IsSimpleLieSuperalgebra.derivedSubmodule_ne_bot hder

/-- When the odd part `ℒ 1` of a `ZMod 2`-graded module vanishes, the even part `ℒ 0` is `⊤`. -/
theorem even_eq_top_of_odd_eq_bot {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] (hodd : ℒ 1 = ⊥) :
    ℒ 0 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx1 : proj ℒ 1 x = 0 := by
    have hmem : proj ℒ 1 x ∈ ℒ 1 := proj_mem ℒ 1 x
    rwa [hodd, Submodule.mem_bot] at hmem
  have hx0 := proj_zero_add_proj_one ℒ x
  rw [hx1, add_zero] at hx0
  rw [← hx0]
  exact proj_mem ℒ 0 x

/-- The even part `↥(ℒ 0)` of a simple Lie superalgebra is nontrivial. -/
theorem nontrivial_even_of_isSimple {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    [IsSimpleLieSuperalgebra R ℒ] :
    Nontrivial ↥(ℒ 0) := by
  rw [nontrivial_iff]
  by_contra hcon
  push Not at hcon
  have hev : ℒ 0 = ⊥ := eq_bot_iff.mpr fun x hx ↦
    (Submodule.mem_bot R).mpr (congrArg Subtype.val (hcon ⟨x, hx⟩ 0))
  have hder : LieSuperalgebra.derivedSubmodule ℒ = ⊥ := by
    rw [eq_bot_iff, LieSuperalgebra.derivedSubmodule_le_iff]
    intro x y
    have hm0 (z : L) : proj ℒ 0 z = 0 := (Submodule.mem_bot R).mp (hev ▸ proj_mem ℒ 0 z)
    have h11 : LieSuperalgebra.bracket ℒ (proj ℒ 1 x) (proj ℒ 1 y) = 0 := by
      have hm : LieSuperalgebra.bracket ℒ (proj ℒ 1 x) (proj ℒ 1 y) ∈ ℒ 0 := by
        simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using
          LieSuperalgebra.bracket_mem_grading (proj_mem ℒ 1 x) (proj_mem ℒ 1 y)
      rwa [hev, Submodule.mem_bot] at hm
    rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
    simp only [map_add, LinearMap.add_apply, hm0, map_zero, LinearMap.zero_apply, h11, add_zero,
      Submodule.mem_bot]
  exact IsSimpleLieSuperalgebra.derivedSubmodule_ne_bot hder

private theorem ker_even_odd_eq_bot {K L : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup L]
    [Module K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    [IsSimpleLieSuperalgebra K ℒ] (hodd : ℒ 1 ≠ ⊥) :
    LieModule.ker K ↥(ℒ 0) ↥(ℒ 1) = ⊥ := by
  let K₀ := LieModule.ker K ↥(ℒ 0) ↥(ℒ 1)
  let I : Submodule K L := K₀.toSubmodule.map (ℒ 0).subtype
  have hI : IsGradedIdeal ℒ I := by
    rw [← sup_bot_eq I]
    refine isGradedIdeal_of_parts ℒ (I₀ := I) (I₁ := ⊥) ?_ bot_le ?_ ?_ ?_ ?_
    · rintro _ ⟨a, _, rfl⟩; exact a.2
    · rintro x hx _ ⟨a, ha, rfl⟩
      exact ⟨⁅(⟨x, hx⟩ : ↥(ℒ 0)), a⁆, K₀.lie_mem ha, rfl⟩
    · rintro _ _ _ h; simp only [Submodule.mem_bot] at h; simp [h]
    · rintro y hy _ ⟨a, ha, rfl⟩
      have h0 : ⁅a, (⟨y, hy⟩ : ↥(ℒ 1))⁆ = 0 := (LieModule.mem_ker K _ _ a).mp ha ⟨y, hy⟩
      have h1 : LieSuperalgebra.bracket ℒ a.1 y = 0 := congrArg Subtype.val h0
      change LieSuperalgebra.bracket ℒ y a.1 ∈ (⊥ : Submodule K L)
      rw [LieSuperalgebra.bracket_skew_of_mem_zero_right ℒ y a.2, h1, neg_zero]
      exact Submodule.zero_mem _
    · rintro _ _ _ h; simp only [Submodule.mem_bot] at h; simp [h]
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have h0top : ℒ 0 = ⊤ := top_unique fun x hx ↦ by
      have : x ∈ I := by rw [htop]; trivial
      obtain ⟨a, _, rfl⟩ := this
      exact a.2
    apply hodd
    rw [eq_bot_iff]
    intro v hv
    have hv0 : v ∈ ℒ 0 := by rw [h0top]; trivial
    rw [Submodule.mem_bot]
    exact eq_zero_of_mem_of_mem_add_one ℒ (i := 0) hv0 (by simpa only [zero_add] using hv)
  have hI_bot : I = ⊥ := (IsSimpleLieSuperalgebra.eq_bot_or_eq_top I hI).resolve_right hI_ne_top
  rw [eq_bot_iff]
  intro a ha
  rw [LieSubmodule.mem_bot]
  have haI : (a : L) ∈ I := ⟨a, ha, rfl⟩
  rw [hI_bot, Submodule.mem_bot] at haI
  exact Subtype.ext haI

/-- Every Lie submodule `N` of a completely reducible Lie module `M` has a complemented Lie
submodule lattice. -/
theorem complementedLattice_lieSubmodule_sub {K L M : Type*} [Field K] [LieRing L]
    [AddCommGroup M] [Module K M] [LieRingModule L M]
    [ComplementedLattice (LieSubmodule K L M)] (N : LieSubmodule K L M) :
    ComplementedLattice (LieSubmodule K L N) := by
  refine (OrderIso.complementedLattice_iff N.mapIic).mpr ?_
  rw [Set.Iic.complementedLattice_iff]
  intro B hBN
  obtain ⟨Q, hQ⟩ := (complementedLattice_iff (LieSubmodule K L M)).mp inferInstance B
  refine ⟨N ⊓ Q, inf_le_left, ?_, ?_⟩
  · exact le_bot_iff.mp ((inf_le_inf_left B inf_le_right).trans hQ.inf_eq_bot.le)
  · apply LieSubmodule.toSubmodule_injective
    rw [LieSubmodule.sup_toSubmodule, LieSubmodule.inf_toSubmodule]
    have htop := congrArg LieSubmodule.toSubmodule hQ.sup_eq_top
    rw [LieSubmodule.sup_toSubmodule, LieSubmodule.top_toSubmodule] at htop
    rw [inf_comm N.toSubmodule Q.toSubmodule,
      ← sup_inf_assoc_of_le Q.toSubmodule (show B.toSubmodule ≤ N.toSubmodule from hBN),
      htop, top_inf_eq]

private theorem hasCentralRadical_even_of_odd_eq_bot {L : Type*} [AddCommGroup L] [Module ℂ L]
    [FiniteDimensional ℂ L] (ℒ : ZMod 2 → Submodule ℂ L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra ℂ ℒ] [IsSimpleLieSuperalgebra ℂ ℒ] (hodd : ℒ 1 = ⊥) :
    LieAlgebra.HasCentralRadical ℂ ↥(ℒ 0) := by
  have hev_top : ℒ 0 = ⊤ := even_eq_top_of_odd_eq_bot ℒ hodd
  have hder_L : LieSuperalgebra.derivedSubmodule ℒ = ⊤ := derivedSubmodule_eq_top_of_isSimple ℒ
  have hder_even : LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x.1 ∈ LieSuperalgebra.derivedSubmodule ℒ := by rw [hder_L]; trivial
    rw [LieSuperalgebra.derivedSubmodule_def] at hx
    change x ∈ (LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1 : Submodule ℂ ↥(ℒ 0))
    have hmap : ∀ z ∈ LieSuperalgebra.derivedSubmodule ℒ,
        ∃ y ∈ (LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1 : Submodule ℂ ↥(ℒ 0)), y.1 = z := by
      intro z hz
      rw [LieSuperalgebra.derivedSubmodule_def] at hz
      induction hz using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨a, b, rfl⟩ := h
        have ha : a ∈ ℒ 0 := by rw [hev_top]; trivial
        have hb : b ∈ ℒ 0 := by rw [hev_top]; trivial
        refine ⟨⁅(⟨a, ha⟩ : ↥(ℒ 0)), ⟨b, hb⟩⁆, ?_, rfl⟩
        rw [LieAlgebra.coe_derivedSeries_one_eq]
        exact Submodule.subset_span ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
      | zero => exact ⟨0, Submodule.zero_mem _, rfl⟩
      | add _ _ _ _ ha hb =>
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        exact ⟨a' + b', Submodule.add_mem _ ha' hb', rfl⟩
      | smul c _ _ ha =>
        obtain ⟨a', ha', rfl⟩ := ha
        exact ⟨c • a', Submodule.smul_mem _ c ha', rfl⟩
    obtain ⟨y, hy, hy1⟩ := hmap x.1 hx
    rwa [show x = y from Subtype.ext hy1.symm]
  let R := LieAlgebra.radical ℂ ↥(ℒ 0)
  let I : Submodule ℂ L := R.toSubmodule.map (ℒ 0).subtype
  have hI : IsGradedIdeal ℒ I := by
    rw [← sup_bot_eq I]
    refine isGradedIdeal_of_parts ℒ (I₀ := I) (I₁ := ⊥) ?_ bot_le ?_ ?_ ?_ ?_
    · rintro _ ⟨r, _, rfl⟩; exact r.2
    · rintro x hx _ ⟨r, hr, rfl⟩
      exact ⟨⁅(⟨x, hx⟩ : ↥(ℒ 0)), r⁆, R.lie_mem hr, rfl⟩
    · rintro _ _ _ h; simp only [Submodule.mem_bot] at h; simp [h]
    · intro y hy
      rw [hodd, Submodule.mem_bot] at hy
      intro a _
      rw [hy, map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    · rintro _ _ _ h; simp only [Submodule.mem_bot] at h; simp [h]
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have hR_top : R = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x.1 ∈ I := by rw [htop]; trivial
      obtain ⟨r, hr, hrx⟩ := hx
      rwa [show x = r from Subtype.ext hrx.symm]
    have _instSolv : LieAlgebra.IsSolvable ↥(ℒ 0) := by
      obtain ⟨k, hk⟩ := (LieAlgebra.isSolvable_iff ℂ R).mp (LieAlgebra.radicalIsSolvable ℂ ↥(ℒ 0))
      rw [LieIdeal.derivedSeries_eq_bot_iff, hR_top, ← LieAlgebra.derivedSeries_def] at hk
      exact (LieAlgebra.isSolvable_iff ℂ ↥(ℒ 0)).mpr ⟨k, hk⟩
    have _instNt : Nontrivial ↥(ℒ 0) := nontrivial_even_of_isSimple ℒ
    exact (LieAlgebra.derivedSeries_lt_top_of_solvable ℂ ↥(ℒ 0)).ne hder_even
  have hR_bot : R = ⊥ := by
    have hI_bot : I = ⊥ := (IsSimpleLieSuperalgebra.eq_bot_or_eq_top I hI).resolve_right hI_ne_top
    rw [eq_bot_iff]
    intro r hr
    rw [LieSubmodule.mem_bot]
    have hrI : (r : L) ∈ I := ⟨r, hr, rfl⟩
    rw [hI_bot, Submodule.mem_bot] at hrI
    exact Subtype.ext hrI
  exact LieAlgebra.hasCentralRadical_of_radical_le ℂ ↥(ℒ 0)
    (by change R ≤ LieAlgebra.center ℂ ↥(ℒ 0); rw [hR_bot]; exact bot_le)

/-- For any finite-dimensional complex classical simple Lie superalgebra `(L, ℒ)`, the even
part `↥(ℒ 0)` is reductive (`LieAlgebra.HasCentralRadical ℂ ↥(ℒ 0)`). -/
theorem hasCentralRadical_even_of_isClassicalSimple {L : Type*} [AddCommGroup L] [Module ℂ L]
    [FiniteDimensional ℂ L] (ℒ : ZMod 2 → Submodule ℂ L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra ℂ ℒ] [IsClassicalSimpleLieSuperalgebra ℂ ℒ] :
    LieAlgebra.HasCentralRadical ℂ ↥(ℒ 0) := by
  by_cases hodd : ℒ 1 = ⊥
  · exact hasCentralRadical_even_of_odd_eq_bot ℒ hodd
  have hker_bot : LieModule.ker ℂ ↥(ℒ 0) ↥(ℒ 1) = ⊥ := ker_even_odd_eq_bot ℒ hodd
  obtain ⟨k, V, hV_int, hV_irr⟩ :=
    TauCeti.exists_isInternal_isIrreducible (K := ℂ) (L := ↥(ℒ 0)) (M := ↥(ℒ 1))
  let R := LieAlgebra.radical ℂ ↥(ℒ 0)
  have hrad_acts_scalar (i : Fin k) :
      ∃ χ : Module.Dual ℂ R, ∀ (r : R) (v : V i), ⁅r, v⁆ = χ r • v := by
    have _instIrr : LieModule.IsIrreducible ℂ ↥(ℒ 0) (V i) := hV_irr i
    have _instNt : Nontrivial (V i) := LieModule.nontrivial_of_isIrreducible ℂ ↥(ℒ 0) (V i)
    obtain ⟨χ, hχ_nt⟩ :=
      LieModule.exists_nontrivial_weightSpace_of_isSolvable (k := ℂ) (L := R) (V := V i)
    let W : LieSubmodule ℂ ↥(ℒ 0) (V i) := LieModule.weightSpaceOfIsLieTower ℂ (V i) χ
    have _instNtW : Nontrivial W := hχ_nt
    have hW_top : W = ⊤ := LieSubmodule.eq_top_of_isIrreducible (R := ℂ) (L := ↥(ℒ 0)) (M := V i) W
    refine ⟨χ, fun r v ↦ ?_⟩
    have hv : v ∈ LieModule.weightSpace (V i) χ := by
      change v ∈ W
      rw [hW_top]
      trivial
    exact (LieModule.mem_weightSpace χ v).mp hv r
  have hbr_zero (x : ↥(ℒ 0)) {r : ↥(ℒ 0)} (hr : r ∈ R) : ⁅x, r⁆ = 0 := by
    have hmem : ⁅x, r⁆ ∈ LieModule.ker ℂ ↥(ℒ 0) ↥(ℒ 1) := by
      rw [LieModule.mem_ker]
      intro v
      have hv_sum := (DirectSum.IsInternal.sum_lieModuleProjection_apply hV_int v).symm
      rw [hv_sum, lie_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      obtain ⟨χ, hχ⟩ := hrad_acts_scalar i
      have hm : hV_int.lieModuleProjection i v ∈ V i := by
        rw [← DirectSum.IsInternal.lieModuleProjection_range hV_int i]
        exact ⟨v, rfl⟩
      let vi : V i := ⟨hV_int.lieModuleProjection i v, hm⟩
      let xvi : V i := ⟨⁅x, (vi : ↥(ℒ 1))⁆, (V i).lie_mem vi.2⟩
      have h1 : ⁅(⟨⁅x, r⁆, R.lie_mem hr⟩ : R), vi⁆ =
          ⁅x, ⁅(⟨r, hr⟩ : R), vi⁆⁆ - ⁅(⟨r, hr⟩ : R), xvi⁆ := by
        apply Subtype.ext
        change ⁅⁅x, r⁆, (vi : ↥(ℒ 1))⁆ = ⁅x, ⁅r, (vi : ↥(ℒ 1))⁆⁆ - ⁅r, ⁅x, (vi : ↥(ℒ 1))⁆⁆
        exact eq_sub_of_add_eq (leibniz_lie x r (vi : ↥(ℒ 1))).symm
      have h2 : ⁅(⟨r, hr⟩ : R), vi⁆ = χ ⟨r, hr⟩ • vi := hχ ⟨r, hr⟩ vi
      have h3 : ⁅(⟨r, hr⟩ : R), xvi⁆ = χ ⟨r, hr⟩ • xvi := hχ ⟨r, hr⟩ xvi
      rw [h2, h3, lie_smul] at h1
      change ⁅(⟨⁅x, r⁆, R.lie_mem hr⟩ : R), vi⁆ = χ ⟨r, hr⟩ • xvi - χ ⟨r, hr⟩ • xvi at h1
      rw [sub_self] at h1
      exact congrArg Subtype.val h1
    rwa [hker_bot, LieSubmodule.mem_bot] at hmem
  refine LieAlgebra.hasCentralRadical_of_radical_le ℂ ↥(ℒ 0) fun r hr ↦ ?_
  rw [LieModule.mem_maxTrivSubmodule]
  intro x
  exact hbr_zero x hr

/-- The `[ℒ 0, ℒ 0]`-invariants inside `↥(ℒ 1)`, promoted to a `↥(ℒ 0)`-Lie submodule. -/
noncomputable def oddMaxTrivFull {L : Type*} [AddCommGroup L] [Module ℂ L]
    (ℒ : ZMod 2 → Submodule ℂ L) [DirectSum.Decomposition ℒ] [LieSuperalgebra ℂ ℒ] :
    LieSubmodule ℂ ↥(ℒ 0) ↥(ℒ 1) where
  toSubmodule :=
    (LieModule.maxTrivSubmodule ℂ (LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1) ↥(ℒ 1)).toSubmodule
  lie_mem {x v} hv := by
    change v ∈ LieModule.maxTrivSubmodule ℂ (LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1) ↥(ℒ 1) at hv
    change ⁅x, v⁆ ∈ LieModule.maxTrivSubmodule ℂ (LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1) ↥(ℒ 1)
    rw [LieModule.mem_maxTrivSubmodule] at hv ⊢
    intro y
    have hbr : ⁅(y : ↥(ℒ 0)), x⁆ ∈ LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1 := by
      rw [← lie_skew (y : ↥(ℒ 0)) x]
      exact neg_mem ((LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1).lie_mem (x := x) y.2)
    have hleib : ⁅(y : ↥(ℒ 0)), ⁅x, v⁆⁆ = ⁅⁅(y : ↥(ℒ 0)), x⁆, v⁆ + ⁅x, ⁅(y : ↥(ℒ 0)), v⁆⁆ :=
      leibniz_lie _ _ _
    have hyx : ⁅(⟨⁅(y : ↥(ℒ 0)), x⁆, hbr⟩ : LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1), v⁆ = 0 :=
      hv ⟨⁅(y : ↥(ℒ 0)), x⁆, hbr⟩
    have hyx' : ⁅⁅(y : ↥(ℒ 0)), x⁆, v⁆ = 0 := hyx
    have hy_v : ⁅(y : ↥(ℒ 0)), v⁆ = 0 := hv y
    change ⁅(y : ↥(ℒ 0)), ⁅x, v⁆⁆ = 0
    rw [hleib, hyx', hy_v, lie_zero, add_zero]

/-- Membership characterization for `oddMaxTrivFull ℒ`. -/
@[simp, grind =]
theorem mem_oddMaxTrivFull_iff {L : Type*} [AddCommGroup L] [Module ℂ L]
    {ℒ : ZMod 2 → Submodule ℂ L} [DirectSum.Decomposition ℒ]
    [LieSuperalgebra ℂ ℒ] {v : ↥(ℒ 1)} :
    v ∈ oddMaxTrivFull ℒ ↔
      ∀ y : LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1, ⁅(y : ↥(ℒ 0)), v⁆ = 0 :=
  LieModule.mem_maxTrivSubmodule ℂ (LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1) ↥(ℒ 1) v

/-- Weight space of a `↥(ℒ 0)`-Lie submodule `N ≤ ↥(ℒ 1)` with respect to a linear functional
`α` on `LieAlgebra.center ℂ ↥(ℒ 0)`. -/
def centralWeightSub {L : Type*} [AddCommGroup L] [Module ℂ L]
    (ℒ : ZMod 2 → Submodule ℂ L) [DirectSum.Decomposition ℒ] [LieSuperalgebra ℂ ℒ]
    (N : LieSubmodule ℂ ↥(ℒ 0) ↥(ℒ 1))
    (α : Module.Dual ℂ (LieAlgebra.center ℂ ↥(ℒ 0))) :
    LieSubmodule ℂ ↥(ℒ 0) ↥(ℒ 1) where
  carrier := {v : ↥(ℒ 1) | v ∈ N ∧ ∀ c : LieAlgebra.center ℂ ↥(ℒ 0), ⁅(c : ↥(ℒ 0)), v⁆ = α c • v}
  zero_mem' := ⟨N.zero_mem, fun _ ↦ by simp⟩
  add_mem' := fun ⟨haN, haW⟩ ⟨hbN, hbW⟩ ↦ ⟨N.add_mem haN hbN, fun c ↦ by
    rw [lie_add, haW c, hbW c, smul_add]⟩
  smul_mem' := fun t _ ⟨haN, haW⟩ ↦ ⟨N.smul_mem t haN, fun c ↦ by
    rw [lie_smul, haW c, smul_comm]⟩
  lie_mem := fun {x v} ⟨hvN, hvW⟩ ↦ ⟨N.lie_mem hvN, fun c ↦ by
    have hcx : ⁅(c : ↥(ℒ 0)), x⁆ = 0 := by
      rw [← lie_skew]
      simp [(LieModule.mem_maxTrivSubmodule ℂ ↥(ℒ 0) ↥(ℒ 0) c).mp c.2 x]
    rw [leibniz_lie (c : ↥(ℒ 0)) x v, hcx, zero_lie, zero_add, hvW c, lie_smul]⟩

/-- Membership characterization for `centralWeightSub ℒ N α`. -/
@[simp, grind =]
theorem mem_centralWeightSub_iff {L : Type*} [AddCommGroup L] [Module ℂ L]
    {ℒ : ZMod 2 → Submodule ℂ L} [DirectSum.Decomposition ℒ] [LieSuperalgebra ℂ ℒ]
    {N : LieSubmodule ℂ ↥(ℒ 0) ↥(ℒ 1)} {α : Module.Dual ℂ (LieAlgebra.center ℂ ↥(ℒ 0))}
    {v : ↥(ℒ 1)} :
    v ∈ centralWeightSub ℒ N α ↔
      v ∈ N ∧ ∀ c : LieAlgebra.center ℂ ↥(ℒ 0), ⁅(c : ↥(ℒ 0)), v⁆ = α c • v :=
  Iff.rfl

/-- In a finite-dimensional complex classical simple Lie superalgebra, the invariants of `↥(ℒ 0)`
inside `↥(ℒ 1)` vanish. -/
theorem maxTrivSubmodule_even_odd_eq_bot {L : Type*} [AddCommGroup L] [Module ℂ L]
    (ℒ : ZMod 2 → Submodule ℂ L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra ℂ ℒ] [IsClassicalSimpleLieSuperalgebra ℂ ℒ] :
    LieModule.maxTrivSubmodule ℂ ↥(ℒ 0) ↥(ℒ 1) = ⊥ := by
  let M := LieModule.maxTrivSubmodule ℂ ↥(ℒ 0) ↥(ℒ 1)
  obtain ⟨M', hM'⟩ :=
    (complementedLattice_iff (LieSubmodule ℂ ↥(ℒ 0) ↥(ℒ 1))).mp inferInstance M
  have hbr_mem (x : ↥(ℒ 0)) (v : ↥(ℒ 1)) : ⁅x, v⁆ ∈ M' := by
    have hv : v ∈ M ⊔ M' := by rw [hM'.sup_eq_top]; trivial
    obtain ⟨m, hm, m', hm', rfl⟩ := (LieSubmodule.mem_sup _ _ _).mp hv
    have hm0 : ⁅x, m⁆ = 0 := (LieModule.mem_maxTrivSubmodule ℂ _ _ m).mp hm x
    rw [lie_add, hm0, zero_add]
    exact M'.lie_mem hm'
  have hM'_top : M' = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hproj_mem : ∀ z ∈ LieSuperalgebra.derivedSubmodule ℒ,
        ∀ h1 : proj ℒ 1 z ∈ ℒ 1, (⟨proj ℒ 1 z, h1⟩ : ↥(ℒ 1)) ∈ M' := by
      intro z hz
      rw [LieSuperalgebra.derivedSubmodule_def] at hz
      induction hz using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨a, b, rfl⟩ := h
        intro h1
        have hsum : (⟨proj ℒ 1 (LieSuperalgebra.bracket ℒ a b), h1⟩ : ↥(ℒ 1)) =
            ⁅(⟨proj ℒ 0 a, proj_mem ℒ 0 a⟩ : ↥(ℒ 0)), ⟨proj ℒ 1 b, proj_mem ℒ 1 b⟩⁆ -
            ⁅(⟨proj ℒ 0 b, proj_mem ℒ 0 b⟩ : ↥(ℒ 0)), ⟨proj ℒ 1 a, proj_mem ℒ 1 a⟩⁆ := by
          apply Subtype.ext
          change proj ℒ 1 (LieSuperalgebra.bracket ℒ a b) =
            LieSuperalgebra.bracket ℒ (proj ℒ 0 a) (proj ℒ 1 b) -
              LieSuperalgebra.bracket ℒ (proj ℒ 0 b) (proj ℒ 1 a)
          have h00 : proj ℒ 1 (LieSuperalgebra.bracket ℒ (proj ℒ 0 a) (proj ℒ 0 b)) = 0 :=
            proj_of_mem_ne ℒ (by simpa only [zero_add] using
              LieSuperalgebra.bracket_mem_grading (proj_mem ℒ 0 a) (proj_mem ℒ 0 b)) (by decide)
          have h11 : proj ℒ 1 (LieSuperalgebra.bracket ℒ (proj ℒ 1 a) (proj ℒ 1 b)) = 0 :=
            proj_of_mem_ne ℒ (by simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using
              LieSuperalgebra.bracket_mem_grading (proj_mem ℒ 1 a) (proj_mem ℒ 1 b)) (by decide)
          have h01 : proj ℒ 1 (LieSuperalgebra.bracket ℒ (proj ℒ 0 a) (proj ℒ 1 b)) =
              LieSuperalgebra.bracket ℒ (proj ℒ 0 a) (proj ℒ 1 b) :=
            proj_of_mem_same ℒ (by simpa only [zero_add] using
              LieSuperalgebra.bracket_mem_grading (proj_mem ℒ 0 a) (proj_mem ℒ 1 b))
          have h10 : proj ℒ 1 (LieSuperalgebra.bracket ℒ (proj ℒ 1 a) (proj ℒ 0 b)) =
              -LieSuperalgebra.bracket ℒ (proj ℒ 0 b) (proj ℒ 1 a) := by
            rw [proj_of_mem_same ℒ (by simpa only [add_zero] using
              LieSuperalgebra.bracket_mem_grading (proj_mem ℒ 1 a) (proj_mem ℒ 0 b))]
            exact LieSuperalgebra.bracket_skew_of_mem_zero_right ℒ (proj ℒ 1 a) (proj_mem ℒ 0 b)
          conv_lhs => rw [← proj_zero_add_proj_one ℒ a, ← proj_zero_add_proj_one ℒ b]
          simp only [map_add, LinearMap.add_apply, h00, h11, h01, h10]
          abel
        rw [hsum]
        exact M'.sub_mem (hbr_mem _ _) (hbr_mem _ _)
      | zero =>
        intro h1
        rw [show (⟨proj ℒ 1 0, h1⟩ : ↥(ℒ 1)) = 0 from Subtype.ext (by simp)]
        exact M'.zero_mem
      | add x y _ _ hx hy =>
        intro h1
        have hsum : (⟨proj ℒ 1 (x + y), h1⟩ : ↥(ℒ 1)) =
            ⟨proj ℒ 1 x, proj_mem ℒ 1 x⟩ + ⟨proj ℒ 1 y, proj_mem ℒ 1 y⟩ :=
          Subtype.ext (by simp)
        rw [hsum]
        exact M'.add_mem (hx _) (hy _)
      | smul c x _ hx =>
        intro h1
        have hsm : (⟨proj ℒ 1 (c • x), h1⟩ : ↥(ℒ 1)) = c • ⟨proj ℒ 1 x, proj_mem ℒ 1 x⟩ :=
          Subtype.ext (by simp)
        rw [hsm]
        exact M'.smul_mem c (hx _)
    have hfinal := hproj_mem v.1 (by rw [derivedSubmodule_eq_top_of_isSimple ℒ]; trivial)
      (proj_mem ℒ 1 v.1)
    rwa [show (⟨proj ℒ 1 v.1, proj_mem ℒ 1 v.1⟩ : ↥(ℒ 1)) = v from
      Subtype.ext (proj_of_mem_same ℒ v.2)] at hfinal
  have hbot := hM'.inf_eq_bot
  rwa [hM'_top, inf_top_eq] at hbot

/-- The zero central-weight subspace of `oddMaxTrivFull ℒ` vanishes for classical simple `L`. -/
theorem centralWeightSub_oddMaxTrivFull_zero_eq_bot {L : Type*} [AddCommGroup L]
    [Module ℂ L] [FiniteDimensional ℂ L] (ℒ : ZMod 2 → Submodule ℂ L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra ℂ ℒ] [IsClassicalSimpleLieSuperalgebra ℂ ℒ] :
    centralWeightSub ℒ (oddMaxTrivFull ℒ) 0 = ⊥ := by
  have _instRed : LieAlgebra.HasCentralRadical ℂ ↥(ℒ 0) :=
    hasCentralRadical_even_of_isClassicalSimple ℒ
  have hsup := TauCeti.sup_center_derivedSeries_eq_top ℂ ↥(ℒ 0)
  rw [eq_bot_iff]
  rintro v ⟨hvZ, hv0⟩
  have htriv : v ∈ LieModule.maxTrivSubmodule ℂ ↥(ℒ 0) ↥(ℒ 1) := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro x
    have hx : x ∈ LieAlgebra.center ℂ ↥(ℒ 0) ⊔ LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1 := by
      rw [hsup]; trivial
    obtain ⟨c, hc, d, hd, rfl⟩ := (LieSubmodule.mem_sup _ _ _).mp hx
    rw [add_lie]
    have hcv : ⁅c, v⁆ = 0 := by simpa using hv0 ⟨c, hc⟩
    have hdv : ⁅d, v⁆ = 0 := (mem_oddMaxTrivFull_iff.mp hvZ) ⟨d, hd⟩
    rw [hcv, hdv, add_zero]
  rwa [maxTrivSubmodule_even_odd_eq_bot ℒ] at htriv

/-- An element of a reductive even part `↥(ℒ 0)` that centralizes `[ℒ 0, ℒ 0]` lies in the
center of `↥(ℒ 0)`. -/
theorem mem_center_of_forall_derivedSeries_lie_eq_zero {L : Type*} [AddCommGroup L]
    [Module ℂ L] [FiniteDimensional ℂ L] (ℒ : ZMod 2 → Submodule ℂ L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra ℂ ℒ] [LieAlgebra.HasCentralRadical ℂ ↥(ℒ 0)]
    {x : ↥(ℒ 0)} (hx : ∀ y ∈ LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1, ⁅y, x⁆ = 0) :
    x ∈ LieAlgebra.center ℂ ↥(ℒ 0) := by
  have hcompl := TauCeti.isCompl_center_derivedSeries ℂ ↥(ℒ 0)
  have hxm : x ∈ LieAlgebra.center ℂ ↥(ℒ 0) ⊔ LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1 := by
    rw [hcompl.sup_eq_top]; trivial
  obtain ⟨c, hc, d, hd, rfl⟩ := (LieSubmodule.mem_sup _ _ _).mp hxm
  let d' : LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1 := ⟨d, hd⟩
  have _instKill : LieAlgebra.IsKilling ℂ (LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1) :=
    TauCeti.isKilling_derivedSeries
  have hd_cent : d' ∈ LieAlgebra.center ℂ (LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1) := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro y
    apply Subtype.ext
    have h := hx y.1 y.2
    have hcy : ⁅(y : ↥(ℒ 0)), c⁆ = 0 := by
      rw [← lie_skew]
      simp [(LieModule.mem_maxTrivSubmodule ℂ ↥(ℒ 0) ↥(ℒ 0) c).mp hc y.1]
    change ⁅(y : ↥(ℒ 0)), d⁆ = 0
    simpa [add_lie, hcy] using h
  have hd0 : d = 0 := by
    have _instSemi : LieAlgebra.IsSemisimple ℂ (LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1) :=
      inferInstance
    have _instTriv : LieAlgebra.HasTrivialRadical ℂ (LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1) :=
      inferInstance
    rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at hd_cent
    exact congrArg Subtype.val hd_cent
  rwa [hd0, add_zero]

/-- For a complement `W_full` to `oddMaxTrivFull ℒ` in `↥(ℒ 1)`, the superbracket of an element
of `oddMaxTrivFull ℒ` with an element of `W_full` lies in `[ℒ 0, ℒ 0]`. -/
theorem bracket_Z_W_mem_derivedSeries {L : Type*} [AddCommGroup L] [Module ℂ L]
    [FiniteDimensional ℂ L] (ℒ : ZMod 2 → Submodule ℂ L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra ℂ ℒ] [IsClassicalSimpleLieSuperalgebra ℂ ℒ]
    {W_full : LieSubmodule ℂ ↥(ℒ 0) ↥(ℒ 1)} (hcompl : IsCompl (oddMaxTrivFull ℒ) W_full)
    (u : ↥(ℒ 1)) (hu : u ∈ oddMaxTrivFull ℒ) (w : ↥(ℒ 1)) (hw : w ∈ W_full) :
    ∃ d ∈ LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1,
      LieSuperalgebra.bracket ℒ u.1 w.1 = d.1 := by
  have _instCompW : ComplementedLattice (LieSubmodule ℂ ↥(ℒ 0) W_full) :=
    complementedLattice_lieSubmodule_sub W_full
  obtain ⟨k, V, hV_int, hV_irr⟩ :=
    TauCeti.exists_isInternal_isIrreducible (K := ℂ) (L := ↥(ℒ 0)) (M := W_full)
  let g₀ := LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1
  let G : LieSubmodule ℂ ↥(ℒ 0) W_full :=
    { Submodule.span ℂ {v : W_full | ∃ y : g₀, ∃ z : W_full,
        (v : ↥(ℒ 1)) = ⁅(y : ↥(ℒ 0)), (z : ↥(ℒ 1))⁆} with
      lie_mem := fun {x v} hv ↦ by
        change _ ∈ Submodule.span ℂ _
        induction hv using Submodule.span_induction with
        | mem v' h =>
          obtain ⟨y, z, hzv⟩ := h
          have hx_eq : ⁅x, v'⁆ =
              ⟨⁅⁅x, (y : ↥(ℒ 0))⁆, (z : ↥(ℒ 1))⁆, W_full.lie_mem z.2⟩ +
              ⟨⁅(y : ↥(ℒ 0)), ⁅x, (z : ↥(ℒ 1))⁆⁆,
                W_full.lie_mem (W_full.lie_mem z.2)⟩ := by
            apply Subtype.ext
            change ⁅x, (v' : ↥(ℒ 1))⁆ = _
            rw [hzv]
            exact leibniz_lie x (y : ↥(ℒ 0)) (z : ↥(ℒ 1))
          rw [hx_eq]
          refine Submodule.add_mem _ (Submodule.subset_span ?_) (Submodule.subset_span ?_)
          · exact ⟨⟨⁅x, y.1⁆, g₀.lie_mem y.2⟩, z, rfl⟩
          · exact ⟨y, ⟨⁅x, (z : ↥(ℒ 1))⁆, W_full.lie_mem z.2⟩, rfl⟩
        | zero => rw [lie_zero]; exact Submodule.zero_mem _
        | add _ _ _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
        | smul c _ _ ha => rw [lie_smul]; exact Submodule.smul_mem _ c ha }
  have hG_top : G = ⊤ := by
    rw [eq_top_iff]
    intro w' _
    have hw_sum := (DirectSum.IsInternal.sum_lieModuleProjection_apply hV_int w').symm
    rw [hw_sum]
    refine G.sum_mem fun j _ ↦ ?_
    let S : LieSubmodule ℂ ↥(ℒ 0) (V j) :=
      { Submodule.span ℂ {v : V j | ∃ y : g₀, ∃ z : V j,
          (v : W_full) = ⟨⁅(y : ↥(ℒ 0)), (z.1 : ↥(ℒ 1))⁆, W_full.lie_mem z.1.2⟩} with
        lie_mem := fun {x v} hv ↦ by
          change _ ∈ Submodule.span ℂ _
          induction hv using Submodule.span_induction with
          | mem v' h =>
            obtain ⟨y, z, hzv⟩ := h
            have hx_eq : ⁅x, v'⁆ =
                ⟨⟨⁅⁅x, (y : ↥(ℒ 0))⁆, (z.1 : ↥(ℒ 1))⁆, W_full.lie_mem z.1.2⟩,
                  (V j).lie_mem z.2⟩ +
                ⟨⟨⁅(y : ↥(ℒ 0)), ⁅x, (z.1 : ↥(ℒ 1))⁆⁆, W_full.lie_mem (W_full.lie_mem z.1.2)⟩,
                  (V j).lie_mem ((V j).lie_mem z.2)⟩ := by
              apply Subtype.ext; apply Subtype.ext
              change ⁅x, ((v' : W_full) : ↥(ℒ 1))⁆ = _
              rw [congrArg Subtype.val hzv]
              exact leibniz_lie x (y : ↥(ℒ 0)) (z.1 : ↥(ℒ 1))
            rw [hx_eq]
            refine Submodule.add_mem _ (Submodule.subset_span ?_) (Submodule.subset_span ?_)
            · exact ⟨⟨⁅x, y.1⁆, g₀.lie_mem y.2⟩, z, rfl⟩
            · exact ⟨y, ⟨⟨⁅x, (z.1 : ↥(ℒ 1))⁆, W_full.lie_mem z.1.2⟩, (V j).lie_mem z.2⟩, rfl⟩
          | zero => rw [lie_zero]; exact Submodule.zero_mem _
          | add _ _ _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
          | smul c _ _ ha => rw [lie_smul]; exact Submodule.smul_mem _ c ha }
    have hS_ne_bot : S ≠ ⊥ := by
      intro hbot
      have _instIrr : LieModule.IsIrreducible ℂ ↥(ℒ 0) (V j) := hV_irr j
      have _instNt : Nontrivial (V j) := LieModule.nontrivial_of_isIrreducible ℂ ↥(ℒ 0) (V j)
      obtain ⟨z, hz0⟩ := exists_ne (0 : V j)
      have hz_in_Z : (z.1 : ↥(ℒ 1)) ∈ oddMaxTrivFull ℒ := by
        rw [mem_oddMaxTrivFull_iff]
        intro y
        have hmem : (⟨⟨⁅(y : ↥(ℒ 0)), (z.1 : ↥(ℒ 1))⁆, W_full.lie_mem z.1.2⟩,
            (V j).lie_mem z.2⟩ : V j) ∈ S := Submodule.subset_span ⟨y, z, rfl⟩
        rw [hbot, LieSubmodule.mem_bot] at hmem
        exact congrArg (fun a : V j ↦ (a.1 : ↥(ℒ 1))) hmem
      have hz_both : (z.1 : ↥(ℒ 1)) ∈ oddMaxTrivFull ℒ ⊓ W_full := ⟨hz_in_Z, z.1.2⟩
      rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at hz_both
      exact hz0 (Subtype.ext (Subtype.ext hz_both))
    have hS_top : S = ⊤ := by
      have _instIrr : LieModule.IsIrreducible ℂ ↥(ℒ 0) (V j) := hV_irr j
      exact (_instIrr.eq_bot_or_eq_top S).resolve_left hS_ne_bot
    have hm : hV_int.lieModuleProjection j w' ∈ V j := by
      rw [← DirectSum.IsInternal.lieModuleProjection_range hV_int j]
      exact ⟨w', rfl⟩
    have hS_sub : ∀ vj : V j, vj ∈ S → (vj : W_full) ∈ G := by
      intro vj hvj
      change (vj : W_full) ∈ Submodule.span ℂ _
      change vj ∈ Submodule.span ℂ _ at hvj
      induction hvj using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨y, z, hyz⟩ := h
        exact Submodule.subset_span ⟨y, (z : W_full), congrArg Subtype.val hyz⟩
      | zero => exact G.zero_mem
      | add _ _ _ _ ha hb => exact G.add_mem ha hb
      | smul c _ _ ha => exact G.smul_mem c ha
    exact hS_sub ⟨hV_int.lieModuleProjection j w', hm⟩ (by rw [hS_top]; trivial)
  have hG_sub : ∀ w'' : W_full, w'' ∈ G →
      ∃ d ∈ LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1,
        LieSuperalgebra.bracket ℒ u.1 (w'' : ↥(ℒ 1)).1 = d.1 := by
    intro w'' hw''
    change w'' ∈ Submodule.span ℂ _ at hw''
    induction hw'' using Submodule.span_induction with
    | mem w' h =>
      obtain ⟨y, z, hyz⟩ := h
      have hbr_mem : LieSuperalgebra.bracket ℒ u.1 (z : ↥(ℒ 1)).1 ∈ ℒ 0 := by
        simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using
          LieSuperalgebra.bracket_mem_grading u.2 (z : ↥(ℒ 1)).2
      let br0 : ↥(ℒ 0) := ⟨LieSuperalgebra.bracket ℒ u.1 (z : ↥(ℒ 1)).1, hbr_mem⟩
      have hjac := LieSuperalgebra.bracket_jacobi (z : ↥(ℒ 1)).1 (ℒ := ℒ) y.1.2 u.2
      have hyu0 : LieSuperalgebra.bracket ℒ y.1.1 u.1 = 0 :=
        congrArg Subtype.val ((mem_oddMaxTrivFull_iff.mp hu) y)
      rw [hyu0, map_zero, LinearMap.zero_apply, zero_add, koszulSign_zero_left, one_smul] at hjac
      refine ⟨⁅(y : ↥(ℒ 0)), br0⁆, ?_, ?_⟩
      · rw [← lie_skew (y : ↥(ℒ 0)) br0]
        exact g₀.neg_mem (g₀.lie_mem y.2)
      · change LieSuperalgebra.bracket ℒ u.1 (w' : ↥(ℒ 1)).1 =
          LieSuperalgebra.bracket ℒ y.1.1 (LieSuperalgebra.bracket ℒ u.1 (z : ↥(ℒ 1)).1)
        rw [congrArg (fun a : ↥(ℒ 1) ↦ a.1) hyz]
        exact hjac.symm
    | zero => exact ⟨0, g₀.zero_mem, by simp⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨da, hda, haeq⟩ := ha
      obtain ⟨db, hdb, hbeq⟩ := hb
      exact ⟨da + db, g₀.add_mem hda hdb, by simp [haeq, hbeq]⟩
    | smul c _ _ ha =>
      obtain ⟨da, hda, haeq⟩ := ha
      exact ⟨c • da, g₀.smul_mem c hda, by simp [haeq]⟩
  exact hG_sub ⟨w, hw⟩ (by rw [hG_top]; trivial)

end KacStructure

end Papers.arxiv_2407_05581
