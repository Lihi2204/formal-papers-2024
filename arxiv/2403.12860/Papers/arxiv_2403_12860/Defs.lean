module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Saaltink, "Mutually orthogoval
   projective and affine spaces", arXiv:2403.12860 (v1), https://arxiv.org/abs/2403.12860. Original
   paper copyright (c) 2024 Mark Saaltink, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.AffineLines
public import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
public import PaperLib.LinearAlgebra.Projectivization.Frame
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import PaperLib.LinearAlgebra.Projectivization.Subspace

/-!
# Extensional Affine and Projective Space Carriers

Foundational geometric carriers and subspace cardinality APIs for Mark Saaltink,
*Mutually orthogoval projective and affine spaces* (`arXiv:2403.12860v1`), formalized under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.12860».stdAffineFlatsOfDim`, `Papers.«arxiv-2403.12860».AffineSpaceOn`,
  `Papers.«arxiv-2403.12860».AffineSpaceOn.subspaces`,
  `Papers.«arxiv-2403.12860».AffineSpaceOn.lines`,
  `Papers.«arxiv-2403.12860».AffineSpaceOn.hyperplanes`,
  `Papers.«arxiv-2403.12860».AffineSpaceOn.ofEquiv`,
  `Papers.«arxiv-2403.12860».AffineSpaceOn.std`,
  `Papers.«arxiv-2403.12860».AffineSpaceOn.map`,
  `Papers.«arxiv-2403.12860».AffineSpaceOn.instMulActionPerm`,
  `Papers.«arxiv-2403.12860».AffineSpaceOn.existsUnique_line_of_ne`,
  `Papers.«arxiv-2403.12860».AffineSpaceOn.subsingleton_of_natCard_eq_two`.
- `Papers.«arxiv-2403.12860».stdProjectiveFlatsOfRank`,
  `Papers.«arxiv-2403.12860».ProjectiveSpaceOn`,
  `Papers.«arxiv-2403.12860».ProjectiveSpaceOn.flatsOfRank`,
  `Papers.«arxiv-2403.12860».ProjectiveSpaceOn.subspaces`,
  `Papers.«arxiv-2403.12860».ProjectiveSpaceOn.lines`,
  `Papers.«arxiv-2403.12860».ProjectiveSpaceOn.hyperplanes`,
  `Papers.«arxiv-2403.12860».ProjectiveSpaceOn.ofEquiv`,
  `Papers.«arxiv-2403.12860».ProjectiveSpaceOn.ofLinearEquiv`,
  `Papers.«arxiv-2403.12860».ProjectiveSpaceOn.std`,
  `Papers.«arxiv-2403.12860».ProjectiveSpaceOn.map`,
  `Papers.«arxiv-2403.12860».ProjectiveSpaceOn.instMulActionPerm`,
  `Papers.«arxiv-2403.12860».ProjectiveSpaceOn.existsUnique_line_of_ne`,
  `Papers.«arxiv-2403.12860».ProjectiveSpaceOn.instSubsingletonDimOne`.

## Source correspondence

- `higher-dimensions.tex`: Section 1 ambient $\mathrm{AG}(d, K)$
  and $\mathrm{PG}(d, K)$ point-set and flat-pushforward structures.

-/

@[expose] public section

namespace Papers.arxiv_2403_12860

open scoped Affine LinearAlgebra.Projectivization

/-! ### 1. Standard Affine Flats and Extensional `AffineSpaceOn` Carrier -/

/-- The family of nonempty $j$-dimensional affine subspaces of `Fin d → K`. -/
def stdAffineFlatsOfDim (K : Type*) [DivisionRing K] (d j : ℕ) : Set (Set (Fin d → K)) :=
  { s : Set (Fin d → K) | ∃ W : AffineSubspace K (Fin d → K),
    (W : Set (Fin d → K)).Nonempty ∧ Module.finrank K W.direction = j ∧
    (W : Set (Fin d → K)) = s }

lemma stdAffineFlatsOfDim_def (K : Type*) [DivisionRing K] (d j : ℕ) :
    stdAffineFlatsOfDim K d j =
      { s : Set (Fin d → K) | ∃ W : AffineSubspace K (Fin d → K),
        (W : Set (Fin d → K)).Nonempty ∧ Module.finrank K W.direction = j ∧
        (W : Set (Fin d → K)) = s } := rfl

@[simp, grind =]
lemma mem_stdAffineFlatsOfDim_iff {K : Type*} [DivisionRing K] {d j : ℕ}
    {s : Set (Fin d → K)} :
    s ∈ stdAffineFlatsOfDim K d j ↔
      ∃ W : AffineSubspace K (Fin d → K),
        (W : Set (Fin d → K)).Nonempty ∧ Module.finrank K W.direction = j ∧
        (W : Set (Fin d → K)) = s := Iff.rfl

/-- An extensional $d$-dimensional affine space structure over $K$ on a point set $X$, modeled by
its graded collection of $j$-dimensional flats pushed forward from `Fin d → K` along a bijection. -/
def AffineSpaceOn (K : Type*) [DivisionRing K] (d : ℕ) (X : Type*) : Type _ :=
  { flats : ℕ → Set (Set X) // ∃ e : (Fin d → K) ≃ X,
    ∀ j : ℕ, flats j = (Set.image e) '' stdAffineFlatsOfDim K d j }

namespace AffineSpaceOn

section Core

variable {K : Type*} [DivisionRing K] {d : ℕ} {X Y Z : Type*}

@[ext] theorem ext {S₁ S₂ : AffineSpaceOn K d X} (h : ∀ j, S₁.val j = S₂.val j) : S₁ = S₂ :=
  Subtype.ext (funext h)

/-- The set of $j$-dimensional affine subspaces of `S : AffineSpaceOn K d X`. -/
def subspaces (S : AffineSpaceOn K d X) (j : ℕ) : Set (Set X) := S.val j

lemma subspaces_def (S : AffineSpaceOn K d X) (j : ℕ) : S.subspaces j = S.val j := rfl

@[ext] theorem ext_subspaces {S₁ S₂ : AffineSpaceOn K d X}
    (h : ∀ j, S₁.subspaces j = S₂.subspaces j) : S₁ = S₂ := ext h

/-- The set of affine lines ($1$-dimensional subspaces) of `S : AffineSpaceOn K d X`. -/
def lines (S : AffineSpaceOn K d X) : Set (Set X) := S.subspaces 1

lemma lines_def (S : AffineSpaceOn K d X) : S.lines = S.subspaces 1 := rfl

/-- The set of affine hyperplanes ($(d - 1)$-dimensional subspaces) of `S : AffineSpaceOn K d X`. -/
def hyperplanes (S : AffineSpaceOn K d X) : Set (Set X) := S.subspaces (d - 1)

lemma hyperplanes_def (S : AffineSpaceOn K d X) : S.hyperplanes = S.subspaces (d - 1) := rfl

variable (K d) in
/-- The $d$-dimensional affine space on `X` induced by a bijection `e : (Fin d → K) ≃ X`. -/
def ofEquiv (e : (Fin d → K) ≃ X) : AffineSpaceOn K d X :=
  ⟨fun j ↦ (Set.image e) '' stdAffineFlatsOfDim K d j, e, fun _ ↦ rfl⟩

lemma ofEquiv_def (e : (Fin d → K) ≃ X) :
    ofEquiv K d e = ⟨fun j ↦ (Set.image e) '' stdAffineFlatsOfDim K d j, e, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] lemma subspaces_ofEquiv (e : (Fin d → K) ≃ X) (j : ℕ) :
    (ofEquiv K d e).subspaces j = (Set.image e) '' stdAffineFlatsOfDim K d j := rfl

@[simp, grind =] lemma lines_ofEquiv (e : (Fin d → K) ≃ X) :
    (ofEquiv K d e).lines = (Set.image e) '' stdAffineFlatsOfDim K d 1 := rfl

@[simp, grind =] lemma hyperplanes_ofEquiv (e : (Fin d → K) ≃ X) :
    (ofEquiv K d e).hyperplanes = (Set.image e) '' stdAffineFlatsOfDim K d (d - 1) := rfl

/-- Every `S : AffineSpaceOn K d X` arises as `ofEquiv K d e` for some chart `e`. -/
theorem exists_equiv (S : AffineSpaceOn K d X) : ∃ e : (Fin d → K) ≃ X, S = ofEquiv K d e :=
  let ⟨e, he⟩ := S.property; ⟨e, ext he⟩

variable (K d) in
/-- The standard $d$-dimensional affine space $\mathrm{AG}(d, K)$ on `Fin d → K`. -/
def std : AffineSpaceOn K d (Fin d → K) := ofEquiv K d (Equiv.refl _)

lemma std_def : std K d = ofEquiv K d (Equiv.refl _) := rfl

@[simp, grind =] lemma subspaces_std (j : ℕ) :
    (std K d).subspaces j = stdAffineFlatsOfDim K d j := by ext s; simp [std_def]

@[simp, grind =] lemma lines_std : (std K d).lines = stdAffineFlatsOfDim K d 1 := by
  rw [lines_def, subspaces_std]

@[simp, grind =] lemma hyperplanes_std :
    (std K d).hyperplanes = stdAffineFlatsOfDim K d (d - 1) := by
  rw [hyperplanes_def, subspaces_std]

/-- A subset `s` of `Fin d → K` is a line of `AffineSpaceOn.std K d` iff it is the underlying point
set of an `AffineSubspace.IsAffineLine`. -/
theorem mem_lines_std_iff {s : Set (Fin d → K)} :
    s ∈ (std K d).lines ↔
      ∃ L : AffineSubspace K (Fin d → K), L.IsAffineLine ∧ (L : Set (Fin d → K)) = s := by
  simp [AffineSubspace.isAffineLine_iff, and_assoc]

/-- Pushforward of an `AffineSpaceOn K d X` along a bijection `f : X ≃ Y`. -/
def map (f : X ≃ Y) (S : AffineSpaceOn K d X) : AffineSpaceOn K d Y :=
  ⟨fun j ↦ (Set.image f) '' S.subspaces j, by
    obtain ⟨e, he⟩ := S.property; refine ⟨e.trans f, fun j ↦ ?_⟩
    dsimp only [subspaces]; rw [he j, Set.image_image]
    exact Set.image_congr fun s _ ↦ Set.image_image f e s⟩

lemma map_def (f : X ≃ Y) (S : AffineSpaceOn K d X) :
    S.map f = ⟨fun j ↦ (Set.image f) '' S.subspaces j, (S.map f).property⟩ := rfl

@[simp, grind =] lemma subspaces_map (f : X ≃ Y) (S : AffineSpaceOn K d X) (j : ℕ) :
    (S.map f).subspaces j = (Set.image f) '' S.subspaces j := rfl

@[simp, grind =] lemma lines_map (f : X ≃ Y) (S : AffineSpaceOn K d X) :
    (S.map f).lines = (Set.image f) '' S.lines := rfl

@[simp, grind =] lemma hyperplanes_map (f : X ≃ Y) (S : AffineSpaceOn K d X) :
    (S.map f).hyperplanes = (Set.image f) '' S.hyperplanes := rfl

@[simp] theorem map_refl (S : AffineSpaceOn K d X) : S.map (Equiv.refl X) = S := by
  ext j s; simp

theorem map_trans (f : X ≃ Y) (g : Y ≃ Z) (S : AffineSpaceOn K d X) :
    (S.map f).map g = S.map (f.trans g) := by
  ext j s; simp only [subspaces_map, Set.mem_image, exists_exists_and_eq_and]
  exact exists_congr fun u ↦ and_congr_right fun _ ↦ by rw [Set.image_image]; rfl

@[simp] theorem map_ofEquiv (f : X ≃ Y) (e : (Fin d → K) ≃ X) :
    (ofEquiv K d e).map f = ofEquiv K d (e.trans f) := by
  ext j s; simp only [subspaces_map, subspaces_ofEquiv, Set.mem_image, exists_exists_and_eq_and]
  exact exists_congr fun u ↦ and_congr_right fun _ ↦ by rw [Set.image_image]; rfl

theorem map_injective (f : X ≃ Y) :
    Function.Injective (map f : AffineSpaceOn K d X → AffineSpaceOn K d Y) := fun _ _ h ↦ by
  simpa [map_trans] using congrArg (map f.symm) h

/-- Left action of `Equiv.Perm X` on `AffineSpaceOn K d X` by pushing forward all flats. -/
instance instMulActionPerm : MulAction (Equiv.Perm X) (AffineSpaceOn K d X) where
  smul f S := S.map f
  one_smul := map_refl
  mul_smul f g S := (map_trans g f S).symm

lemma smul_def (f : Equiv.Perm X) (S : AffineSpaceOn K d X) : f • S = S.map f := rfl

@[simp, grind =] lemma subspaces_smul (f : Equiv.Perm X) (S : AffineSpaceOn K d X) (j : ℕ) :
    (f • S).subspaces j = (Set.image f) '' S.subspaces j := rfl

@[simp, grind =] lemma lines_smul (f : Equiv.Perm X) (S : AffineSpaceOn K d X) :
    (f • S).lines = (Set.image f) '' S.lines := rfl

@[simp, grind =] lemma hyperplanes_smul (f : Equiv.Perm X) (S : AffineSpaceOn K d X) :
    (f • S).hyperplanes = (Set.image f) '' S.hyperplanes := rfl

@[simp] theorem smul_ofEquiv (f : Equiv.Perm X) (e : (Fin d → K) ≃ X) :
    f • ofEquiv K d e = ofEquiv K d (e.trans f) := map_ofEquiv f e

@[simp] theorem smul_std (f : Equiv.Perm (Fin d → K)) : f • std K d = ofEquiv K d f := by
  rw [std_def, smul_ofEquiv, Equiv.refl_trans]

@[grind =] lemma mem_subspaces_smul_iff {f : Equiv.Perm X} {S : AffineSpaceOn K d X}
    {j : ℕ} {U : Set X} : U ∈ (f • S).subspaces j ↔ f.symm '' U ∈ S.subspaces j := by
  rw [subspaces_smul, Set.mem_image]
  exact ⟨by rintro ⟨V, hV, rfl⟩; convert hV using 1; ext x; simp,
    fun h ↦ ⟨f.symm '' U, h, by ext x; simp⟩⟩

@[grind =] lemma mem_lines_smul_iff {f : Equiv.Perm X} {S : AffineSpaceOn K d X}
    {l : Set X} : l ∈ (f • S).lines ↔ f.symm '' l ∈ S.lines := mem_subspaces_smul_iff

/-! ### Structural and Finite Properties of `AffineSpaceOn` -/

/-- No affine flat of `S : AffineSpaceOn K d X` has dimension strictly larger than `d`. -/
theorem subspaces_eq_empty_of_gt (S : AffineSpaceOn K d X) {j : ℕ} (hj : d < j) :
    S.subspaces j = ∅ := by
  obtain ⟨e, rfl⟩ := S.exists_equiv
  rw [subspaces_ofEquiv, Set.eq_empty_iff_forall_notMem]
  rintro _ ⟨_, ⟨W, -, hdim, -⟩, -⟩
  have hle : Module.finrank K W.direction ≤ d := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le W.direction
  omega

/-- On a finite point set `X`, there are only finitely many `AffineSpaceOn K d X` structures. -/
instance instFinite [Finite X] : Finite (AffineSpaceOn K d X) := by
  refine Finite.of_injective (fun S : AffineSpaceOn K d X ↦ fun i : Fin (d + 1) ↦ S.subspaces i) ?_
  intro S₁ S₂ h; apply ext_subspaces; intro j
  by_cases hj : j ≤ d
  · exact congrFun h ⟨j, Nat.lt_succ_of_le hj⟩
  · rw [S₁.subspaces_eq_empty_of_gt (by omega), S₂.subspaces_eq_empty_of_gt (by omega)]

/-- The ambient set `X` of `S : AffineSpaceOn K d X` has `Nat.card K ^ d` points. -/
theorem natCard_points (S : AffineSpaceOn K d X) :
    Nat.card X = Nat.card K ^ d := by
  obtain ⟨e, _⟩ := S.exists_equiv; rw [Nat.card_congr e.symm, Nat.card_fun, Nat.card_fin]

/-- Every `U ∈ S.subspaces j` has `U.ncard = Nat.card K ^ j`. -/
theorem ncard_of_mem_subspaces {S : AffineSpaceOn K d X} {j : ℕ} {U : Set X}
    (hU : U ∈ S.subspaces j) : U.ncard = Nat.card K ^ j := by
  obtain ⟨e, rfl⟩ := S.exists_equiv
  rcases hU with ⟨_, ⟨W, hWne, hWdim, rfl⟩, rfl⟩
  rw [Set.ncard_image_of_injective _ e.injective, ← Nat.card_coe_set_eq]
  change Nat.card W = Nat.card K ^ j
  rw [AffineSubspace.natCard_eq_pow_finrank_direction hWne, hWdim]

/-- Every line `l ∈ S.lines` has `l.ncard = Nat.card K`. -/
theorem ncard_of_mem_lines {S : AffineSpaceOn K d X} {l : Set X} (hl : l ∈ S.lines) :
    l.ncard = Nat.card K := by simpa using ncard_of_mem_subspaces hl

/-- For every `j ≤ d`, `S : AffineSpaceOn K d X` possesses at least one $j$-dimensional subspace. -/
theorem subspaces_nonempty_of_le (S : AffineSpaceOn K d X) {j : ℕ} (hj : j ≤ d) :
    (S.subspaces j).Nonempty := by
  obtain ⟨e, rfl⟩ := S.exists_equiv
  obtain ⟨V, -, hV⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule K (Fin d → K))
    (h := j) (by simpa [Module.finrank_fin_fun] using hj)
  let W : AffineSubspace K (Fin d → K) := AffineSubspace.mk' (0 : Fin d → K) V
  exact ⟨e '' (W : Set (Fin d → K)), ⟨(W : Set (Fin d → K)),
    ⟨W, ⟨0, AffineSubspace.self_mem_mk' _ _⟩,
      by rw [AffineSubspace.direction_mk', hV], rfl⟩, rfl⟩⟩

/-- When `1 ≤ d`, `S : AffineSpaceOn K d X` has at least one affine line. -/
theorem lines_nonempty_of_one_le (S : AffineSpaceOn K d X) (hd : 1 ≤ d) : S.lines.Nonempty :=
  S.subspaces_nonempty_of_le hd

/-- Through any two distinct points `x ≠ y` in `X`, there is a unique affine line of `S` containing
both `x` and `y`. -/
theorem existsUnique_line_of_ne (S : AffineSpaceOn K d X) {x y : X} (hxy : x ≠ y) :
    ∃! l : Set X, l ∈ S.lines ∧ x ∈ l ∧ y ∈ l := by
  obtain ⟨e, rfl⟩ := S.exists_equiv
  set a : Fin d → K := e.symm x; set b : Fin d → K := e.symm y
  have hv : b - a ≠ 0 := sub_ne_zero.mpr (e.symm.injective.ne hxy).symm
  let L₀ : AffineSubspace K (Fin d → K) := AffineSubspace.mk' a (K ∙ (b - a))
  have haL₀ : a ∈ L₀ := AffineSubspace.self_mem_mk' a _
  have hbL₀ : b ∈ L₀ := by
    change b ∈ AffineSubspace.mk' a (K ∙ (b - a))
    rw [AffineSubspace.mem_mk']; exact Submodule.mem_span_singleton_self _
  refine ⟨e '' (L₀ : Set (Fin d → K)), ⟨⟨_, ⟨L₀, ⟨a, haL₀⟩,
    by rw [AffineSubspace.direction_mk', finrank_span_singleton hv], rfl⟩, rfl⟩,
    ⟨a, haL₀, e.apply_symm_apply x⟩, ⟨b, hbL₀, e.apply_symm_apply y⟩⟩, ?_⟩
  rintro l ⟨⟨_, ⟨W, -, hWdim, rfl⟩, rfl⟩, ⟨u₁, hu₁, hu₁x⟩, ⟨u₂, hu₂, hu₂y⟩⟩
  have haW : a ∈ W := (show u₁ = a by simpa [a] using congrArg e.symm hu₁x) ▸ hu₁
  have hbW : b ∈ W := (show u₂ = b by simpa [b] using congrArg e.symm hu₂y) ▸ hu₂
  have hdir_eq : (K ∙ (b - a)) = W.direction := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (AffineSubspace.vsub_mem_direction hbW haW))
    (by rw [finrank_span_singleton hv, hWdim])
  rw [AffineSubspace.ext_of_direction_eq
    (by rw [AffineSubspace.direction_mk', hdir_eq]) ⟨a, haW, haL₀⟩]

/-- Over any division ring `K` with `Nat.card K = 2`, `AffineSpaceOn K 2 X` is a subsingleton. -/
theorem subsingleton_of_natCard_eq_two (hK : Nat.card K = 2) :
    Subsingleton (AffineSpaceOn K 2 X) := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨fun S₁ S₂ ↦ ext_subspaces fun j ↦ ?_⟩
  have h0 : ∀ S : AffineSpaceOn K 2 X, S.subspaces 0 = { u : Set X | u.ncard = 1 } := fun S ↦ by
    ext u; refine ⟨fun hu ↦ by simpa using ncard_of_mem_subspaces hu, fun hu ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp hu; obtain ⟨e, rfl⟩ := S.exists_equiv
    let W : AffineSubspace K (Fin 2 → K) := AffineSubspace.mk' (e.symm x) ⊥
    refine ⟨{e.symm x}, ⟨W, ⟨e.symm x, AffineSubspace.self_mem_mk' _ _⟩,
      by rw [AffineSubspace.direction_mk', finrank_bot], ?_⟩, by simp⟩
    ext z; simp [W, AffineSubspace.mem_mk', vsub_eq_sub, sub_eq_zero]
  have h1 : ∀ S : AffineSpaceOn K 2 X, S.subspaces 1 = { u : Set X | u.ncard = 2 } := fun S ↦ by
    ext u; refine ⟨fun hu ↦ by simpa [hK] using ncard_of_mem_subspaces hu, fun hu ↦ ?_⟩
    obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.mp hu
    obtain ⟨l, ⟨hl, hxl, hyl⟩, -⟩ := S.existsUnique_line_of_ne hxy
    have hlcard : l.ncard = 2 := by simpa [hK] using ncard_of_mem_lines hl
    have heq : ({x, y} : Set X) = l :=
      Set.eq_of_subset_of_ncard_le (Set.insert_subset hxl (Set.singleton_subset_iff.mpr hyl))
        (by rw [hlcard, Set.ncard_pair hxy]) (Set.finite_of_ncard_pos (by omega))
    rwa [heq]
  have h2 : ∀ S : AffineSpaceOn K 2 X, S.subspaces 2 = {Set.univ} := fun S ↦ by
    have : Finite X := by obtain ⟨e, _⟩ := S.exists_equiv; exact Finite.of_equiv _ e
    ext u
    refine ⟨fun hu ↦ Set.mem_singleton_iff.mpr ((Set.eq_univ_iff_ncard u).mpr
      (by rw [ncard_of_mem_subspaces hu, natCard_points S])), ?_⟩
    rintro rfl; obtain ⟨e, rfl⟩ := S.exists_equiv
    refine ⟨Set.univ, ⟨⊤, ⟨0, trivial⟩, ?_, AffineSubspace.top_coe _ _ _⟩, by ext x; simp⟩
    rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun]
  match j with
  | 0 => rw [h0 S₁, h0 S₂]
  | 1 => rw [h1 S₁, h1 S₂]
  | 2 => rw [h2 S₁, h2 S₂]
  | j + 3 => rw [S₁.subspaces_eq_empty_of_gt (by omega), S₂.subspaces_eq_empty_of_gt (by omega)]

/-- On any point set `X`, there is at most one `AffineSpaceOn (ZMod 2) 2 X`. -/
instance instSubsingletonZModTwo : Subsingleton (AffineSpaceOn (ZMod 2) 2 X) :=
  subsingleton_of_natCard_eq_two (by simp)

/-- On any point set `X`, there is at most one `AffineSpaceOn (GaloisField 2 1) 2 X`. -/
instance instSubsingletonGaloisFieldTwoOne : Subsingleton (AffineSpaceOn (GaloisField 2 1) 2 X) :=
  subsingleton_of_natCard_eq_two (by rw [GaloisField.card 2 1 one_ne_zero, pow_one])

end Core

end AffineSpaceOn

/-! ### 2. Standard Projective Flats and Extensional `ProjectiveSpaceOn` Carrier -/

/-- The family of projective subspaces of `ℙ K (Fin (d + 1) → K)` of vector-space rank `r`. -/
def stdProjectiveFlatsOfRank (K : Type*) [DivisionRing K] (d r : ℕ) :
    Set (Set (ℙ K (Fin (d + 1) → K))) :=
  { s : Set (ℙ K (Fin (d + 1) → K)) |
    ∃ W : Projectivization.Subspace K (Fin (d + 1) → K),
      Module.finrank K W.submodule = r ∧ (W : Set (ℙ K (Fin (d + 1) → K))) = s }

lemma stdProjectiveFlatsOfRank_def (K : Type*) [DivisionRing K] (d r : ℕ) :
    stdProjectiveFlatsOfRank K d r =
      { s : Set (ℙ K (Fin (d + 1) → K)) |
        ∃ W : Projectivization.Subspace K (Fin (d + 1) → K),
          Module.finrank K W.submodule = r ∧ (W : Set (ℙ K (Fin (d + 1) → K))) = s } := rfl

@[simp, grind =]
lemma mem_stdProjectiveFlatsOfRank_iff {K : Type*} [DivisionRing K] {d r : ℕ}
    {s : Set (ℙ K (Fin (d + 1) → K))} :
    s ∈ stdProjectiveFlatsOfRank K d r ↔
      ∃ W : Projectivization.Subspace K (Fin (d + 1) → K),
        Module.finrank K W.submodule = r ∧ (W : Set (ℙ K (Fin (d + 1) → K))) = s := Iff.rfl

/-- An extensional $d$-dimensional projective space structure over $K$ on a point set $X$,
represented by its rank-graded family of projective flats pushed forward from
`ℙ K (Fin (d + 1) → K)` along a bijection. -/
def ProjectiveSpaceOn (K : Type*) [DivisionRing K] (d : ℕ) (X : Type*) : Type _ :=
  { flats : ℕ → Set (Set X) // ∃ e : ℙ K (Fin (d + 1) → K) ≃ X,
    ∀ r : ℕ, flats r = (Set.image e) '' stdProjectiveFlatsOfRank K d r }

namespace ProjectiveSpaceOn

section Core

variable {K : Type*} [DivisionRing K] {d : ℕ} {X Y Z : Type*}

@[ext] theorem ext {S₁ S₂ : ProjectiveSpaceOn K d X} (h : ∀ r, S₁.val r = S₂.val r) :
    S₁ = S₂ := Subtype.ext (funext h)

/-- The set of projective flats of `S` whose underlying vector subspace has rank `r`. -/
def flatsOfRank (S : ProjectiveSpaceOn K d X) (r : ℕ) : Set (Set X) := S.val r

lemma flatsOfRank_def (S : ProjectiveSpaceOn K d X) (r : ℕ) : S.flatsOfRank r = S.val r := rfl

@[ext] theorem ext_flatsOfRank {S₁ S₂ : ProjectiveSpaceOn K d X}
    (h : ∀ r, S₁.flatsOfRank r = S₂.flatsOfRank r) : S₁ = S₂ := ext h

/-- The set of $j$-dimensional projective subspaces of `S` (vector-space rank `j + 1`). -/
def subspaces (S : ProjectiveSpaceOn K d X) (j : ℕ) : Set (Set X) := S.flatsOfRank (j + 1)

lemma subspaces_def (S : ProjectiveSpaceOn K d X) (j : ℕ) :
    S.subspaces j = S.flatsOfRank (j + 1) := rfl

/-- The set of projective lines ($1$-dimensional subspaces, rank `2`) of `S`. -/
def lines (S : ProjectiveSpaceOn K d X) : Set (Set X) := S.subspaces 1

lemma lines_def (S : ProjectiveSpaceOn K d X) : S.lines = S.subspaces 1 := rfl

lemma lines_eq_flatsOfRank_two (S : ProjectiveSpaceOn K d X) : S.lines = S.flatsOfRank 2 := rfl

/-- The set of projective hyperplanes ($(d - 1)$-dimensional subspaces) of `S`. -/
def hyperplanes (S : ProjectiveSpaceOn K d X) : Set (Set X) := S.subspaces (d - 1)

lemma hyperplanes_def (S : ProjectiveSpaceOn K d X) : S.hyperplanes = S.subspaces (d - 1) := rfl

lemma hyperplanes_eq_flatsOfRank (S : ProjectiveSpaceOn K d X) (hd : 1 ≤ d) :
    S.hyperplanes = S.flatsOfRank d := by rw [hyperplanes_def, subspaces_def, Nat.sub_add_cancel hd]

variable (K d) in
/-- The $d$-dimensional projective space on `X` induced by `e : ℙ K (Fin (d + 1) → K) ≃ X`. -/
def ofEquiv (e : ℙ K (Fin (d + 1) → K) ≃ X) : ProjectiveSpaceOn K d X :=
  ⟨fun r ↦ (Set.image e) '' stdProjectiveFlatsOfRank K d r, e, fun _ ↦ rfl⟩

lemma ofEquiv_def (e : ℙ K (Fin (d + 1) → K) ≃ X) :
    ofEquiv K d e = ⟨fun r ↦ (Set.image e) '' stdProjectiveFlatsOfRank K d r, e, fun _ ↦ rfl⟩ :=
  rfl

@[simp, grind =] lemma flatsOfRank_ofEquiv (e : ℙ K (Fin (d + 1) → K) ≃ X) (r : ℕ) :
    (ofEquiv K d e).flatsOfRank r = (Set.image e) '' stdProjectiveFlatsOfRank K d r := rfl

@[simp, grind =] lemma subspaces_ofEquiv (e : ℙ K (Fin (d + 1) → K) ≃ X) (j : ℕ) :
    (ofEquiv K d e).subspaces j = (Set.image e) '' stdProjectiveFlatsOfRank K d (j + 1) := rfl

@[simp, grind =] lemma lines_ofEquiv (e : ℙ K (Fin (d + 1) → K) ≃ X) :
    (ofEquiv K d e).lines = (Set.image e) '' stdProjectiveFlatsOfRank K d 2 := rfl

@[simp, grind =] lemma hyperplanes_ofEquiv (e : ℙ K (Fin (d + 1) → K) ≃ X) :
    (ofEquiv K d e).hyperplanes = (Set.image e) '' stdProjectiveFlatsOfRank K d (d - 1 + 1) := rfl

/-- Coordinate-free constructor of `ProjectiveSpaceOn K d X` from any $(d + 1)$-dimensional
$K$-module `V` via `eV : (Fin (d + 1) → K) ≃ₗ[K] V` and `eX : ℙ K V ≃ X`. -/
def ofLinearEquiv {V : Type*} [AddCommGroup V] [Module K V]
    (eV : (Fin (d + 1) → K) ≃ₗ[K] V) (eX : ℙ K V ≃ X) : ProjectiveSpaceOn K d X :=
  ofEquiv K d ((Projectivization.mapEquiv eV).trans eX)

lemma ofLinearEquiv_def {V : Type*} [AddCommGroup V] [Module K V]
    (eV : (Fin (d + 1) → K) ≃ₗ[K] V) (eX : ℙ K V ≃ X) :
    ofLinearEquiv eV eX = ofEquiv K d ((Projectivization.mapEquiv eV).trans eX) := rfl

/-- Characterization of the rank-`r` flats of `ofLinearEquiv eV eX` directly via projective
subspaces of `ℙ K V`. -/
theorem mem_flatsOfRank_ofLinearEquiv_iff {V : Type*} [AddCommGroup V] [Module K V]
    (eV : (Fin (d + 1) → K) ≃ₗ[K] V) (eX : ℙ K V ≃ X) {r : ℕ} {U : Set X} :
    U ∈ (ofLinearEquiv eV eX).flatsOfRank r ↔
      ∃ W : Projectivization.Subspace K V,
        Module.finrank K W.submodule = r ∧ eX '' (W : Set (ℙ K V)) = U := by
  rw [ofLinearEquiv_def, flatsOfRank_ofEquiv]
  constructor
  · rintro ⟨_, ⟨W₀, hW₀, rfl⟩, rfl⟩
    refine ⟨Projectivization.Subspace.map eV.toLinearMap eV.injective W₀, ?_, ?_⟩
    · rw [Projectivization.Subspace.submodule_map]
      exact (eV.submoduleMap W₀.submodule).symm.finrank_eq.trans hW₀
    · rw [Projectivization.Subspace.coe_map, Set.image_image]; ext x; simp
  · rintro ⟨W, hW, rfl⟩
    refine ⟨Projectivization.Subspace.comap eV.toLinearMap eV.injective W, ?_, ?_⟩
    · refine ⟨Projectivization.Subspace.comap eV.toLinearMap eV.injective W, ?_, rfl⟩
      rw [Projectivization.Subspace.submodule_comap]
      have heq : W.submodule.comap eV.toLinearMap = W.submodule.map eV.symm.toLinearMap := by
        ext v; exact ⟨fun hv ↦ ⟨eV v, hv, eV.symm_apply_apply v⟩,
          by rintro ⟨w, hw, rfl⟩; simpa using hw⟩
      rw [heq]; exact (eV.symm.submoduleMap W.submodule).symm.finrank_eq.trans hW
    · rw [Projectivization.Subspace.coe_comap]
      ext x; simp only [Set.mem_image, Equiv.trans_apply, Set.mem_preimage, SetLike.mem_coe]
      constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨Projectivization.mapEquiv eV p, hp, rfl⟩
      · rintro ⟨q, hq, hqx⟩
        refine ⟨(Projectivization.mapEquiv eV).symm q, ?_, ?_⟩
        · change Projectivization.mapEquiv eV ((Projectivization.mapEquiv eV).symm q) ∈ W
          rw [(Projectivization.mapEquiv eV).apply_symm_apply]; exact hq
        · change eX (Projectivization.mapEquiv eV ((Projectivization.mapEquiv eV).symm q)) = x
          rw [(Projectivization.mapEquiv eV).apply_symm_apply]; exact hqx

/-- Every `S : ProjectiveSpaceOn K d X` arises as `ofEquiv K d e` for some chart `e`. -/
theorem exists_equiv (S : ProjectiveSpaceOn K d X) :
    ∃ e : ℙ K (Fin (d + 1) → K) ≃ X, S = ofEquiv K d e :=
  let ⟨e, he⟩ := S.property; ⟨e, ext he⟩

variable (K d) in
/-- The standard $d$-dimensional projective space $\mathrm{PG}(d, K)$ on
`ℙ K (Fin (d + 1) → K)`. -/
def std : ProjectiveSpaceOn K d (ℙ K (Fin (d + 1) → K)) := ofEquiv K d (Equiv.refl _)

lemma std_def : std K d = ofEquiv K d (Equiv.refl _) := rfl

@[simp, grind =] lemma flatsOfRank_std (r : ℕ) :
    (std K d).flatsOfRank r = stdProjectiveFlatsOfRank K d r := by ext s; simp [std_def]

@[simp, grind =] lemma subspaces_std (j : ℕ) :
    (std K d).subspaces j = stdProjectiveFlatsOfRank K d (j + 1) := by
  rw [subspaces_def, flatsOfRank_std]

@[simp, grind =] lemma lines_std : (std K d).lines = stdProjectiveFlatsOfRank K d 2 := by
  rw [lines_def, subspaces_std]

@[simp, grind =] lemma hyperplanes_std :
    (std K d).hyperplanes = stdProjectiveFlatsOfRank K d (d - 1 + 1) := by
  rw [hyperplanes_def, subspaces_std]

/-- Pushforward of a `ProjectiveSpaceOn K d X` along a bijection `f : X ≃ Y`. -/
def map (f : X ≃ Y) (S : ProjectiveSpaceOn K d X) : ProjectiveSpaceOn K d Y :=
  ⟨fun r ↦ (Set.image f) '' S.flatsOfRank r, by
    obtain ⟨e, he⟩ := S.property; refine ⟨e.trans f, fun r ↦ ?_⟩
    dsimp only [flatsOfRank]; rw [he r, Set.image_image]
    exact Set.image_congr fun s _ ↦ Set.image_image f e s⟩

lemma map_def (f : X ≃ Y) (S : ProjectiveSpaceOn K d X) :
    S.map f = ⟨fun r ↦ (Set.image f) '' S.flatsOfRank r, (S.map f).property⟩ := rfl

@[simp, grind =] lemma flatsOfRank_map (f : X ≃ Y) (S : ProjectiveSpaceOn K d X) (r : ℕ) :
    (S.map f).flatsOfRank r = (Set.image f) '' S.flatsOfRank r := rfl

@[simp, grind =] lemma subspaces_map (f : X ≃ Y) (S : ProjectiveSpaceOn K d X) (j : ℕ) :
    (S.map f).subspaces j = (Set.image f) '' S.subspaces j := rfl

@[simp, grind =] lemma lines_map (f : X ≃ Y) (S : ProjectiveSpaceOn K d X) :
    (S.map f).lines = (Set.image f) '' S.lines := rfl

@[simp, grind =] lemma hyperplanes_map (f : X ≃ Y) (S : ProjectiveSpaceOn K d X) :
    (S.map f).hyperplanes = (Set.image f) '' S.hyperplanes := rfl

@[simp] theorem map_refl (S : ProjectiveSpaceOn K d X) : S.map (Equiv.refl X) = S := by
  ext r s; simp

theorem map_trans (f : X ≃ Y) (g : Y ≃ Z) (S : ProjectiveSpaceOn K d X) :
    (S.map f).map g = S.map (f.trans g) := by
  ext r s; simp only [flatsOfRank_map, Set.mem_image, exists_exists_and_eq_and]
  exact exists_congr fun u ↦ and_congr_right fun _ ↦ by rw [Set.image_image]; rfl

@[simp] theorem map_ofEquiv (f : X ≃ Y) (e : ℙ K (Fin (d + 1) → K) ≃ X) :
    (ofEquiv K d e).map f = ofEquiv K d (e.trans f) := by
  ext r s; simp only [flatsOfRank_map, flatsOfRank_ofEquiv, Set.mem_image, exists_exists_and_eq_and]
  exact exists_congr fun u ↦ and_congr_right fun _ ↦ by rw [Set.image_image]; rfl

theorem map_injective (f : X ≃ Y) :
    Function.Injective (map f : ProjectiveSpaceOn K d X → ProjectiveSpaceOn K d Y) := fun _ _ h ↦ by
  simpa [map_trans] using congrArg (map f.symm) h

/-- Left action of `Equiv.Perm X` on `ProjectiveSpaceOn K d X` by pushing forward all flats. -/
instance instMulActionPerm : MulAction (Equiv.Perm X) (ProjectiveSpaceOn K d X) where
  smul f S := S.map f
  one_smul := map_refl
  mul_smul f g S := (map_trans g f S).symm

lemma smul_def (f : Equiv.Perm X) (S : ProjectiveSpaceOn K d X) : f • S = S.map f := rfl

@[simp, grind =] lemma flatsOfRank_smul (f : Equiv.Perm X) (S : ProjectiveSpaceOn K d X) (r : ℕ) :
    (f • S).flatsOfRank r = (Set.image f) '' S.flatsOfRank r := rfl

@[simp, grind =] lemma subspaces_smul (f : Equiv.Perm X) (S : ProjectiveSpaceOn K d X) (j : ℕ) :
    (f • S).subspaces j = (Set.image f) '' S.subspaces j := rfl

@[simp, grind =] lemma lines_smul (f : Equiv.Perm X) (S : ProjectiveSpaceOn K d X) :
    (f • S).lines = (Set.image f) '' S.lines := rfl

@[simp, grind =] lemma hyperplanes_smul (f : Equiv.Perm X) (S : ProjectiveSpaceOn K d X) :
    (f • S).hyperplanes = (Set.image f) '' S.hyperplanes := rfl

@[simp] theorem smul_ofEquiv (f : Equiv.Perm X) (e : ℙ K (Fin (d + 1) → K) ≃ X) :
    f • ofEquiv K d e = ofEquiv K d (e.trans f) := map_ofEquiv f e

@[simp] theorem smul_std (f : Equiv.Perm (ℙ K (Fin (d + 1) → K))) :
    f • std K d = ofEquiv K d f := by rw [std_def, smul_ofEquiv, Equiv.refl_trans]

@[grind =] lemma mem_flatsOfRank_smul_iff {f : Equiv.Perm X} {S : ProjectiveSpaceOn K d X}
    {r : ℕ} {U : Set X} : U ∈ (f • S).flatsOfRank r ↔ f.symm '' U ∈ S.flatsOfRank r := by
  rw [flatsOfRank_smul, Set.mem_image]
  exact ⟨by rintro ⟨V, hV, rfl⟩; convert hV using 1; ext x; simp,
    fun h ↦ ⟨f.symm '' U, h, by ext x; simp⟩⟩

@[grind =] lemma mem_subspaces_smul_iff {f : Equiv.Perm X} {S : ProjectiveSpaceOn K d X}
    {j : ℕ} {U : Set X} : U ∈ (f • S).subspaces j ↔ f.symm '' U ∈ S.subspaces j :=
  mem_flatsOfRank_smul_iff

@[grind =] lemma mem_lines_smul_iff {f : Equiv.Perm X} {S : ProjectiveSpaceOn K d X}
    {l : Set X} : l ∈ (f • S).lines ↔ f.symm '' l ∈ S.lines := mem_flatsOfRank_smul_iff

/-! ### Structural and Finite Properties of `ProjectiveSpaceOn` -/

/-- No projective flat of `S : ProjectiveSpaceOn K d X` has underlying rank exceeding `d + 1`. -/
theorem flatsOfRank_eq_empty_of_gt (S : ProjectiveSpaceOn K d X) {r : ℕ} (hr : d + 1 < r) :
    S.flatsOfRank r = ∅ := by
  obtain ⟨e, rfl⟩ := S.exists_equiv
  rw [flatsOfRank_ofEquiv, Set.eq_empty_iff_forall_notMem]
  rintro _ ⟨_, ⟨W, hdim, -⟩, -⟩
  have hle : Module.finrank K W.submodule ≤ d + 1 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le W.submodule
  omega

/-- No projective subspace of `S : ProjectiveSpaceOn K d X` has dimension exceeding `d`. -/
theorem subspaces_eq_empty_of_gt (S : ProjectiveSpaceOn K d X) {j : ℕ} (hj : d < j) :
    S.subspaces j = ∅ := S.flatsOfRank_eq_empty_of_gt (Nat.add_lt_add_right hj 1)

/-- On a finite point set `X`, there are only finitely many `ProjectiveSpaceOn K d X` structures. -/
instance instFinite [Finite X] : Finite (ProjectiveSpaceOn K d X) := by
  refine Finite.of_injective
    (fun S : ProjectiveSpaceOn K d X ↦ fun i : Fin (d + 2) ↦ S.flatsOfRank i) ?_
  intro S₁ S₂ h; apply ext_flatsOfRank; intro r
  by_cases hr : r ≤ d + 1
  · exact congrFun h ⟨r, Nat.lt_succ_of_le hr⟩
  · rw [S₁.flatsOfRank_eq_empty_of_gt (by omega), S₂.flatsOfRank_eq_empty_of_gt (by omega)]

/-- For every `r ≤ d + 1`, `S : ProjectiveSpaceOn K d X` has at least one flat of rank `r`. -/
theorem flatsOfRank_nonempty_of_le (S : ProjectiveSpaceOn K d X) {r : ℕ} (hr : r ≤ d + 1) :
    (S.flatsOfRank r).Nonempty := by
  obtain ⟨e, rfl⟩ := S.exists_equiv
  obtain ⟨V, -, hV⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule K (Fin (d + 1) → K))
    (h := r) (by simpa [Module.finrank_fin_fun] using hr)
  exact ⟨e '' (V.projectivization : Set (ℙ K (Fin (d + 1) → K))),
    ⟨(V.projectivization : Set (ℙ K (Fin (d + 1) → K))),
      ⟨V.projectivization, by rw [Projectivization.Subspace.submodule.apply_symm_apply, hV], rfl⟩,
      rfl⟩⟩

/-- For every `j ≤ d`, `S : ProjectiveSpaceOn K d X` has at least one $j$-dimensional subspace. -/
theorem subspaces_nonempty_of_le (S : ProjectiveSpaceOn K d X) {j : ℕ} (hj : j ≤ d) :
    (S.subspaces j).Nonempty := S.flatsOfRank_nonempty_of_le (Nat.add_le_add_right hj 1)

/-- When `1 ≤ d`, `S : ProjectiveSpaceOn K d X` has at least one projective line. -/
theorem lines_nonempty_of_one_le (S : ProjectiveSpaceOn K d X) (hd : 1 ≤ d) : S.lines.Nonempty :=
  S.subspaces_nonempty_of_le hd

/-- Through any two distinct points `x ≠ y` in `X`, there is a unique projective line of `S`
containing both `x` and `y`. -/
theorem existsUnique_line_of_ne (S : ProjectiveSpaceOn K d X) {x y : X} (hxy : x ≠ y) :
    ∃! l : Set X, l ∈ S.lines ∧ x ∈ l ∧ y ∈ l := by
  obtain ⟨e, rfl⟩ := S.exists_equiv
  set p : ℙ K (Fin (d + 1) → K) := e.symm x; set q : ℙ K (Fin (d + 1) → K) := e.symm y
  let L₀ : Projectivization.Subspace K (Fin (d + 1) → K) := Projectivization.joinLine p q
  have hL₀_dim : Module.finrank K L₀.submodule = 2 :=
    Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr (e.symm.injective.ne hxy)
  refine ⟨e '' (L₀ : Set _), ⟨⟨_, ⟨L₀, hL₀_dim, rfl⟩, rfl⟩,
    ⟨p, Projectivization.mem_joinLine_left p q, e.apply_symm_apply x⟩,
    ⟨q, Projectivization.mem_joinLine_right p q, e.apply_symm_apply y⟩⟩, ?_⟩
  rintro l ⟨⟨_, ⟨W, hWdim, rfl⟩, rfl⟩, ⟨u₁, hu₁, hu₁x⟩, ⟨u₂, hu₂, hu₂y⟩⟩
  have hpW : p ∈ W := (show u₁ = p by simpa [p] using congrArg e.symm hu₁x) ▸ hu₁
  have hqW : q ∈ W := (show u₂ = q by simpa [q] using congrArg e.symm hu₂y) ▸ hu₂
  have hsub_eq : L₀.submodule = W.submodule := Submodule.eq_of_le_of_finrank_eq
    (Projectivization.Subspace.submodule.monotone (Projectivization.joinLine_le_iff.mpr ⟨hpW, hqW⟩))
    (hL₀_dim.trans hWdim.symm)
  rw [Projectivization.Subspace.submodule.injective hsub_eq.symm]

private lemma coe_span_singleton_eq {V : Type*} [AddCommGroup V] [Module K V] (p : ℙ K V) :
    (Projectivization.Subspace.span {p} : Set (ℙ K V)) = {p} := by
  ext q
  refine ⟨fun hq ↦ ?_, fun hq ↦ Projectivization.Subspace.subset_span _ hq⟩
  have hq' : q ∈ (Projectivization.Subspace.span {p}).submodule.projectivization := by
    change q ∈ Projectivization.Subspace.submodule.symm
      (Projectivization.Subspace.submodule (Projectivization.Subspace.span {p}))
    rw [Projectivization.Subspace.submodule.symm_apply_apply]; exact hq
  have hqle : q.submodule ≤ p.submodule := by
    simpa [Projectivization.Subspace.submodule_span_singleton] using
      (Submodule.mem_projectivization_iff_submodule_le _ q).mp hq'
  exact Set.mem_singleton_iff.mpr (Projectivization.submodule_injective
    (Submodule.eq_of_le_of_finrank_eq hqle (q.finrank_submodule.trans p.finrank_submodule.symm)))

/-- Over **any** division ring `K` and on any point set `X`, `ProjectiveSpaceOn K 1 X` is a
subsingleton (`r = 0` is `{∅}`, `r = 1` is all singletons, `r = 2` is `{Set.univ}`, `r > 2` is
`∅`). -/
instance instSubsingletonDimOne : Subsingleton (ProjectiveSpaceOn K 1 X) := by
  refine ⟨fun S₁ S₂ ↦ ext_flatsOfRank fun r ↦ ?_⟩
  have h0 : ∀ S : ProjectiveSpaceOn K 1 X, S.flatsOfRank 0 = {∅} := fun S ↦ by
    obtain ⟨e, rfl⟩ := S.exists_equiv; ext u; rw [flatsOfRank_ofEquiv, Set.mem_singleton_iff]
    refine ⟨?_, fun hu ↦ hu ▸ ⟨∅, ⟨⊥, by simp, Projectivization.Subspace.bot_coe⟩, by simp⟩⟩
    rintro ⟨_, ⟨W, hdim, rfl⟩, rfl⟩
    have hW : W = ⊥ := Projectivization.Subspace.submodule.injective
      (by rw [Submodule.finrank_eq_zero.mp hdim, Projectivization.Subspace.submodule.map_bot])
    simp [hW]
  have h1 : ∀ S : ProjectiveSpaceOn K 1 X, S.flatsOfRank 1 = { u : Set X | ∃ x, u = {x} } :=
    fun S ↦ by
      obtain ⟨e, rfl⟩ := S.exists_equiv; ext u; rw [flatsOfRank_ofEquiv]
      refine ⟨?_, fun ⟨x, hx⟩ ↦ hx ▸ ⟨{e.symm x}, ⟨Projectivization.Subspace.span {e.symm x},
        by rw [Projectivization.Subspace.submodule_span_singleton,
          Projectivization.finrank_submodule],
        coe_span_singleton_eq _⟩, by simp⟩⟩
      rintro ⟨_, ⟨W, hdim, rfl⟩, rfl⟩
      obtain ⟨⟨v, hvW⟩, hv0, _⟩ := finrank_eq_one_iff'.mp hdim
      have hv : v ≠ 0 := Subtype.coe_injective.ne hv0
      let p : ℙ K (Fin 2 → K) := Projectivization.mk K v hv
      have hW_eq : W = Projectivization.Subspace.span {p} :=
        (Projectivization.Subspace.submodule.injective <| Submodule.eq_of_le_of_finrank_eq
          (Projectivization.Subspace.submodule.monotone <|
            Projectivization.Subspace.span_le_subspace_iff.mpr
              (Set.singleton_subset_iff.mpr ((Projectivization.Subspace.mem_submodule_iff W hv).mp
                hvW)))
          (by rw [Projectivization.Subspace.submodule_span_singleton,
            Projectivization.finrank_submodule, hdim])).symm
      exact ⟨e p, by rw [hW_eq, coe_span_singleton_eq, Set.image_singleton]⟩
  have h2 : ∀ S : ProjectiveSpaceOn K 1 X, S.flatsOfRank 2 = {Set.univ} := fun S ↦ by
    obtain ⟨e, rfl⟩ := S.exists_equiv; ext u; rw [flatsOfRank_ofEquiv, Set.mem_singleton_iff]
    refine ⟨?_, fun hu ↦ hu ▸ ⟨Set.univ, ⟨⊤, ?_, Projectivization.Subspace.coe_top⟩,
      by ext x; simp⟩⟩
    · rintro ⟨_, ⟨W, hdim, rfl⟩, rfl⟩
      have hsub : W.submodule = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hdim, Module.finrank_fin_fun])
      have htop : W = ⊤ := Projectivization.Subspace.submodule.injective
        (hsub.trans Projectivization.Subspace.submodule.map_top.symm)
      rw [htop, Projectivization.Subspace.coe_top]; ext x; simp
    · rw [Projectivization.Subspace.submodule.map_top, finrank_top, Module.finrank_fin_fun]
  match r with
  | 0 => rw [h0 S₁, h0 S₂]
  | 1 => rw [h1 S₁, h1 S₂]
  | 2 => rw [h2 S₁, h2 S₂]
  | r + 3 => rw [S₁.flatsOfRank_eq_empty_of_gt (by omega), S₂.flatsOfRank_eq_empty_of_gt (by omega)]

end Core

section FiniteField

variable {K : Type*} [Field K] [Finite K] {d : ℕ} {X : Type*}

/-- Point count of the ambient set `X` for any `S : ProjectiveSpaceOn K d X` over `[Field K]
[Finite K]`. -/
theorem natCard_points (S : ProjectiveSpaceOn K d X) :
    Nat.card X = ∑ i ∈ Finset.range (d + 1), Nat.card K ^ i := by
  obtain ⟨e, _⟩ := S.exists_equiv
  rw [Nat.card_congr e.symm,
    Projectivization.card_of_finrank K (Fin (d + 1) → K) (Module.finrank_fin_fun K)]

private noncomputable def subspaceCarrierEquiv {V : Type*} [AddCommGroup V] [Module K V]
    (W : Projectivization.Subspace K V) : (W : Set (ℙ K V)) ≃ ℙ K W.submodule where
  toFun p :=
    have hvW : p.1.rep ∈ W.submodule :=
      (Projectivization.Subspace.mem_submodule_iff W p.1.rep_ne_zero).mpr
        (by rw [p.1.mk_rep]; exact p.2)
    Projectivization.mk K (⟨p.1.rep, hvW⟩ : W.submodule)
      (fun h ↦ p.1.rep_ne_zero (congrArg Subtype.val h))
  invFun q :=
    ⟨Projectivization.map W.submodule.subtype Subtype.coe_injective q, by
      induction q using Projectivization.ind with | h w hw =>
      have hwV : (w : V) ≠ 0 := Subtype.coe_injective.ne hw
      change Projectivization.map W.submodule.subtype Subtype.coe_injective
        (Projectivization.mk K w hw) ∈ W
      change Projectivization.mk K (W.submodule.subtype w) (Subtype.coe_injective.ne hw) ∈ W
      exact (Projectivization.Subspace.mem_submodule_iff W hwV).mp w.2⟩
  left_inv p := by
    apply Subtype.ext; dsimp only
    change Projectivization.mk K (p.1.rep) p.1.rep_ne_zero = p.1
    exact p.1.mk_rep
  right_inv q := by
    induction q using Projectivization.ind with | h w hw =>
    dsimp only
    have hwV : (w : V) ≠ 0 := Subtype.coe_injective.ne hw
    obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K (w : V) hwV
    refine (Projectivization.mk_eq_mk_iff' K _ _ _ hw).mpr ⟨(u : K), ?_⟩
    apply Subtype.ext
    change (u : K) • (w : V) =
      (Projectivization.mk K (W.submodule.subtype w) (Subtype.coe_injective.ne hw)).rep
    rw [← Units.smul_def]; exact hu

/-- Every projective flat `U ∈ S.flatsOfRank r` over `[Field K] [Finite K]` has
`U.ncard = ∑ i ∈ Finset.range r, Nat.card K ^ i`. -/
theorem ncard_of_mem_flatsOfRank {S : ProjectiveSpaceOn K d X} {r : ℕ} {U : Set X}
    (hU : U ∈ S.flatsOfRank r) : U.ncard = ∑ i ∈ Finset.range r, Nat.card K ^ i := by
  obtain ⟨e, rfl⟩ := S.exists_equiv; rcases hU with ⟨_, ⟨W, hWdim, rfl⟩, rfl⟩
  rw [Set.ncard_image_of_injective _ e.injective, ← Nat.card_coe_set_eq,
    Nat.card_congr (subspaceCarrierEquiv W),
    Projectivization.card_of_finrank K W.submodule hWdim]

/-- Every $j$-dimensional projective subspace `U ∈ S.subspaces j` over `[Field K] [Finite K]` has
`U.ncard = ∑ i ∈ Finset.range (j + 1), Nat.card K ^ i`. -/
theorem ncard_of_mem_subspaces {S : ProjectiveSpaceOn K d X} {j : ℕ} {U : Set X}
    (hU : U ∈ S.subspaces j) : U.ncard = ∑ i ∈ Finset.range (j + 1), Nat.card K ^ i :=
  ncard_of_mem_flatsOfRank hU

/-- Every projective line `l ∈ S.lines` over `[Field K] [Finite K]` has `Nat.card K + 1` points. -/
theorem ncard_of_mem_lines {S : ProjectiveSpaceOn K d X} {l : Set X} (hl : l ∈ S.lines) :
    l.ncard = Nat.card K + 1 := by
  rw [ncard_of_mem_subspaces hl, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    add_comm]

end FiniteField

end ProjectiveSpaceOn

end Papers.arxiv_2403_12860
