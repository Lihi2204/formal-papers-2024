module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Michel, Pierre Mathonet, Naïm
   Zénaïdi, "On Minimal and Minimum Cylindrical Algebraic Decompositions", arXiv:2411.13218,
   https://arxiv.org/abs/2411.13218, DOI: https://doi.org/10.1145/3666000.3669704. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Geometry.RealAlgebraic.CAD.Basic
public import TauCeti.Geometry.RealAlgebraic.CAD.Existence
public import TauCeti.Geometry.RealAlgebraic.CAD.Partition
public import TauCeti.Geometry.RealAlgebraic.CAD.Restrict
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.Order.Field

/-!
# Core Definitions for Minimal and Minimum Cylindrical Algebraic Decompositions

This module sets up the core objects of Section 2 of Michel, Mathonet, and Zénaïdi,
*On Minimal and Minimum Cylindrical Algebraic Decompositions* (`arXiv:2411.13218`):

* `IsCAD`, `CAD`: cylindrical algebraic decompositions of `ℝⁿ` in the standard variable ordering
  `(x₁, …, xₙ)`, bridged via coordinate reversal to `TauCeti.IsCAD`.
* `PartialOrder (CAD n)`: the refinement order `𝒞 ≤ 𝒞'` (every cell of `𝒞` is a union of cells
  of `𝒞'`; Definition `\ref{def:order}`).
* `CAD.IsAdapted`, `AdaptedCAD`: CADs adapted to a subset `S ⊆ ℝⁿ` (Definition at `main.tex:292`).
* `IsMinimalCAD`, `IsMinimumCAD`: minimal and minimum elements of `(AdaptedCAD S, ≤)`.
* Canonical stack extraction (`CAD.stackCount`, `CAD.stackFun`, `CAD.stackCell`) and uniqueness of
  stack representations over any base cell.
* Common adapted CAD existence (`exists_common_adaptedCAD`, Remark `\ref{rem:Collins}`) and
  existence of common refinements (`exists_common_refinement`), derived from Collins's CAD
  existence theorem (`TauCeti.exists_isCAD_signInvariant`).
-/

public section

open Function Set Topology

namespace Papers.arxiv_2411_13218

/-! ### Coordinate reversal bridge to `TauCeti.IsCAD` -/

/-- Reversing the coordinates of a point in `ℝⁿ`, translating between the paper's variable
ordering `(x₁, …, xₙ)` (appending on the right via `Fin.snoc` / projecting via `Fin.init`) and
`TauCeti.IsCAD`'s convention (prepending on the left via `Fin.cons` / projecting via
`Fin.tail`). -/
def revCoords {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ x i.rev

/-- `revCoords` is an involution. -/
@[simp]
theorem revCoords_revCoords {n : ℕ} (x : Fin n → ℝ) : revCoords (revCoords x) = x := by
  funext i
  simp [revCoords]

/-- `revCoords` is involutive. -/
theorem revCoords_involutive (n : ℕ) : Involutive (@revCoords n) :=
  revCoords_revCoords

/-- `revCoords` is bijective. -/
theorem revCoords_bijective (n : ℕ) : Bijective (@revCoords n) :=
  (revCoords_involutive n).bijective

/-- `revCoords` is injective. -/
theorem revCoords_injective (n : ℕ) : Injective (@revCoords n) :=
  (revCoords_involutive n).injective

/-- `revCoords` is continuous. -/
@[fun_prop]
theorem continuous_revCoords (n : ℕ) : Continuous (@revCoords n) :=
  continuous_pi fun i ↦ continuous_apply i.rev

/-- `revCoords` as a self-homeomorphism of `ℝⁿ`. -/
def revCoordsHomeomorph (n : ℕ) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toFun := revCoords
  invFun := revCoords
  left_inv := revCoords_revCoords
  right_inv := revCoords_revCoords
  continuous_toFun := continuous_revCoords n
  continuous_invFun := continuous_revCoords n

/-- Reversing coordinates turns `Fin.snoc` into `Fin.cons`. -/
theorem revCoords_snoc {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    revCoords (Fin.snoc x t) = Fin.cons t (revCoords x) := by
  funext j
  cases j using Fin.cases with
  | zero =>
    simp [revCoords]
  | succ i =>
    simp [revCoords, Fin.rev_succ]

/-- Reversing coordinates turns `Fin.init` into `Fin.tail`. -/
theorem revCoords_init {n : ℕ} (x : Fin (n + 1) → ℝ) :
    revCoords (Fin.init x) = Fin.tail (revCoords x) := by
  funext i
  simp [revCoords, Fin.init, Fin.tail, Fin.rev_succ]

/-- Reversing coordinates turns `Fin.tail` into `Fin.init`. -/
theorem revCoords_tail {n : ℕ} (y : Fin (n + 1) → ℝ) :
    revCoords (Fin.tail y) = Fin.init (revCoords y) := by
  apply revCoords_injective n
  rw [revCoords_revCoords, revCoords_init, revCoords_revCoords]

/-- The `0`-th coordinate of `revCoords x` is the last coordinate of `x`. -/
theorem revCoords_apply_zero {n : ℕ} (x : Fin (n + 1) → ℝ) :
    revCoords x 0 = x (Fin.last n) := by
  simp [revCoords]

/-- Image under `revCoords` equals preimage under `revCoords`. -/
theorem image_revCoords_eq_preimage {n : ℕ} (s : Set (Fin n → ℝ)) :
    revCoords '' s = revCoords ⁻¹' s :=
  congrFun (revCoords_involutive n).image_eq_preimage_symm s

/-- Applying `Set.image revCoords` twice to a set is the identity. -/
@[simp]
theorem image_revCoords_image_revCoords {n : ℕ} (s : Set (Fin n → ℝ)) :
    revCoords '' (revCoords '' s) = s := by
  rw [image_image]
  simp [revCoords_revCoords]

/-- Applying `Set.image (Set.image revCoords)` twice to a family of sets is the identity. -/
@[simp]
theorem image_image_revCoords_involutive {n : ℕ} (𝒞 : Set (Set (Fin n → ℝ))) :
    Set.image revCoords '' (Set.image revCoords '' 𝒞) = 𝒞 := by
  rw [image_image]
  simp [image_revCoords_image_revCoords]

/-- `revCoords` preserves semialgebraicity. -/
theorem isSemialgebraic_image_revCoords_iff {n : ℕ} {s : Set (Fin n → ℝ)} :
    TauCeti.IsSemialgebraic (revCoords '' s) ↔ TauCeti.IsSemialgebraic s := by
  rw [image_revCoords_eq_preimage]
  exact TauCeti.isSemialgebraic_preimage_comp_equiv Fin.revPerm

/-! ### Stacks with last-coordinate lifting (`Fin.snoc` / `Fin.init`) -/

/-- The cylinder `C × ℝ` embedded into `ℝⁿ⁺¹` by appending the height as the last coordinate. -/
def snocCylinder {n : ℕ} (C : Set (Fin n → ℝ)) (z : C × ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc z.1.val z.2

/-- The `0`-through-`n-1` projection of `snocCylinder C z` is `z.1`. -/
@[simp]
theorem init_snocCylinder {n : ℕ} {C : Set (Fin n → ℝ)} (z : C × ℝ) :
    Fin.init (snocCylinder C z) = z.1.val := by
  simp [snocCylinder]

/-- The last coordinate of `snocCylinder C z` is `z.2`. -/
@[simp]
theorem last_snocCylinder {n : ℕ} {C : Set (Fin n → ℝ)} (z : C × ℝ) :
    snocCylinder C z (Fin.last n) = z.2 := by
  simp [snocCylinder]

/-- `snocCylinder` is injective. -/
theorem snocCylinder_injective {n : ℕ} (C : Set (Fin n → ℝ)) : Injective (snocCylinder C) := by
  intro z z' h
  have hinit := congrArg Fin.init h
  have hlast := congrFun h (Fin.last n)
  simp only [init_snocCylinder, last_snocCylinder] at hinit hlast
  exact Prod.ext (Subtype.ext hinit) hlast

/-- Membership in `snocCylinder C '' A`. -/
theorem mem_image_snocCylinder {n : ℕ} {C : Set (Fin n → ℝ)} {A : Set (C × ℝ)}
    {y : Fin (n + 1) → ℝ} :
    y ∈ snocCylinder C '' A ↔ ∃ h : Fin.init y ∈ C, (⟨Fin.init y, h⟩, y (Fin.last n)) ∈ A := by
  refine ⟨?_, fun ⟨h, hA⟩ ↦ ⟨_, hA, Fin.snoc_init_self y⟩⟩
  rintro ⟨z, hz, rfl⟩
  exact ⟨by simp, by simpa using hz⟩

/-- The `i`-th section cell of a stack `θ` over `C ⊆ ℝⁿ`, placed in `ℝⁿ⁺¹` via `snocCylinder`. -/
def snocSection {n k : ℕ} (C : Set (Fin n → ℝ)) (θ : Fin k → C → ℝ) (i : Fin k) :
    Set (Fin (n + 1) → ℝ) :=
  snocCylinder C '' TauCeti.sectionSet θ i

/-- The `j`-th sector cell of a stack `θ` over `C ⊆ ℝⁿ`, placed in `ℝⁿ⁺¹` via `snocCylinder`. -/
noncomputable def snocSector {n k : ℕ} (C : Set (Fin n → ℝ)) (θ : Fin k → C → ℝ)
    (j : Fin (k + 1)) : Set (Fin (n + 1) → ℝ) :=
  snocCylinder C '' TauCeti.sectorSet θ j

/-- All cells (`k` sections and `k + 1` sectors) of a stack `θ` over `C`. -/
noncomputable def snocStackCells {n k : ℕ} (C : Set (Fin n → ℝ)) (θ : Fin k → C → ℝ) :
    Set (Set (Fin (n + 1) → ℝ)) :=
  range (snocSection C θ) ∪ range (snocSector C θ)

/-- Membership in `snocSection C θ i`. -/
theorem mem_snocSection {n k : ℕ} {C : Set (Fin n → ℝ)} {θ : Fin k → C → ℝ} {i : Fin k}
    {y : Fin (n + 1) → ℝ} :
    y ∈ snocSection C θ i ↔ ∃ h : Fin.init y ∈ C, θ i ⟨Fin.init y, h⟩ = y (Fin.last n) := by
  rw [snocSection, mem_image_snocCylinder]
  simp only [TauCeti.mem_sectionSet]

/-- Membership in `snocSector C θ j`. -/
theorem mem_snocSector {n k : ℕ} {C : Set (Fin n → ℝ)} {θ : Fin k → C → ℝ} {j : Fin (k + 1)}
    {y : Fin (n + 1) → ℝ} :
    y ∈ snocSector C θ j ↔
      ∃ h : Fin.init y ∈ C,
        (∀ i : Fin k, i.castSucc < j → θ i ⟨Fin.init y, h⟩ < y (Fin.last n)) ∧
        (∀ i : Fin k, j ≤ i.castSucc → y (Fin.last n) < θ i ⟨Fin.init y, h⟩) := by
  rw [snocSector, mem_image_snocCylinder]
  simp only [TauCeti.mem_sectorSet]

/-- Membership in `snocStackCells C θ`. -/
theorem mem_snocStackCells {n k : ℕ} {C : Set (Fin n → ℝ)} {θ : Fin k → C → ℝ}
    {E : Set (Fin (n + 1) → ℝ)} :
    E ∈ snocStackCells C θ ↔ (∃ i, snocSection C θ i = E) ∨ (∃ j, snocSector C θ j = E) :=
  Iff.rfl

/-- Every section cell belongs to `snocStackCells C θ`. -/
theorem snocSection_mem_snocStackCells {n k : ℕ} {C : Set (Fin n → ℝ)} (θ : Fin k → C → ℝ)
    (i : Fin k) : snocSection C θ i ∈ snocStackCells C θ :=
  Or.inl ⟨i, rfl⟩

/-- Every sector cell belongs to `snocStackCells C θ`. -/
theorem snocSector_mem_snocStackCells {n k : ℕ} {C : Set (Fin n → ℝ)} (θ : Fin k → C → ℝ)
    (j : Fin (k + 1)) : snocSector C θ j ∈ snocStackCells C θ :=
  Or.inr ⟨j, rfl⟩

/-- A semialgebraic stack over `C ⊆ ℝⁿ` in the standard last-coordinate lifting convention. -/
structure IsSnocSemialgebraicStack {n k : ℕ} (C : Set (Fin n → ℝ))
    (θ : Fin k → C → ℝ) : Prop where
  /-- Each section function is continuous on `C`. -/
  continuous : ∀ i, Continuous (θ i)
  /-- The section functions are strictly increasing at each point of `C`. -/
  strictMono : ∀ x, StrictMono fun i ↦ θ i x
  /-- Each section cell is semialgebraic. -/
  isSemialgebraic_section : ∀ i, TauCeti.IsSemialgebraic (snocSection C θ i)
  /-- Each sector cell is semialgebraic. -/
  isSemialgebraic_sector : ∀ j, TauCeti.IsSemialgebraic (snocSector C θ j)

/-- Reindexing the stack count along an equality `k₁ = k₂` preserves `snocSector`. -/
theorem snocSector_cast {n k₁ k₂ : ℕ} (h : k₁ = k₂) (C : Set (Fin n → ℝ))
    (θ : Fin k₁ → C → ℝ) (j : Fin (k₂ + 1)) :
    snocSector C (fun i : Fin k₂ ↦ θ (i.cast h.symm)) j =
      snocSector C θ (j.cast (congrArg (· + 1) h.symm)) := by
  subst h
  rfl

/-- Reindexing the stack count along an equality `k₁ = k₂` preserves `snocStackCells`. -/
theorem snocStackCells_cast {n k₁ k₂ : ℕ} (h : k₁ = k₂) (C : Set (Fin n → ℝ))
    (θ : Fin k₁ → C → ℝ) :
    snocStackCells C (fun i : Fin k₂ ↦ θ (i.cast h.symm)) = snocStackCells C θ := by
  subst h
  rfl

/-- Reindexing the stack count along an equality `k₁ = k₂` preserves
`IsSnocSemialgebraicStack`. -/
theorem IsSnocSemialgebraicStack.cast {n k₁ k₂ : ℕ} (h : k₁ = k₂) {C : Set (Fin n → ℝ)}
    {θ : Fin k₁ → C → ℝ} (hθ : IsSnocSemialgebraicStack C θ) :
    IsSnocSemialgebraicStack C (fun i : Fin k₂ ↦ θ (i.cast h.symm)) := by
  subst h
  exact hθ

/-- Homeomorphism between `C ⊆ ℝⁿ` and `revCoords '' C`. -/
private def revCoordsSubtypeEquiv {n : ℕ} (C : Set (Fin n → ℝ)) :
    C ≃ₜ (revCoords '' C : Set (Fin n → ℝ)) where
  toFun x := ⟨revCoords x.1, mem_image_of_mem _ x.2⟩
  invFun x := ⟨revCoords x.1, by
    rcases x.2 with ⟨y, hy, hxy⟩
    simpa [← hxy] using hy⟩
  left_inv x := Subtype.ext (revCoords_revCoords x.1)
  right_inv x := Subtype.ext (revCoords_revCoords x.1)
  continuous_toFun := ((continuous_revCoords n).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_revCoords n).comp continuous_subtype_val).subtype_mk _

private theorem image_revCoords_snocSection {n k : ℕ} (C : Set (Fin n → ℝ))
    (θ : Fin k → C → ℝ) (i : Fin k) :
    revCoords '' snocSection C θ i =
      TauCeti.cylinder (revCoords '' C) ''
        TauCeti.sectionSet (fun i x ↦ θ i ((revCoordsSubtypeEquiv C).symm x)) i := by
  ext y
  rw [image_revCoords_eq_preimage, mem_preimage, mem_snocSection, TauCeti.mem_image_cylinder]
  simp only [TauCeti.mem_sectionSet]
  constructor
  · rintro ⟨h, hθ⟩
    have htail : Fin.tail y ∈ revCoords '' C := by
      refine ⟨Fin.init (revCoords y), h, ?_⟩
      rw [revCoords_init, revCoords_revCoords]
    refine ⟨htail, ?_⟩
    convert hθ using 2
    · apply Subtype.ext
      exact revCoords_tail y
    · simp [revCoords]
  · rintro ⟨htail, hθ⟩
    have hinit : Fin.init (revCoords y) ∈ C := by
      rcases htail with ⟨x, hx, hxy⟩
      have : Fin.init (revCoords y) = x := by
        rw [← revCoords_tail, ← hxy, revCoords_revCoords]
      rwa [this]
    refine ⟨hinit, ?_⟩
    convert hθ using 2
    · apply Subtype.ext
      exact (revCoords_tail y).symm
    · simp [revCoords]

private theorem image_revCoords_snocSector {n k : ℕ} (C : Set (Fin n → ℝ))
    (θ : Fin k → C → ℝ) (j : Fin (k + 1)) :
    revCoords '' snocSector C θ j =
      TauCeti.cylinder (revCoords '' C) ''
        TauCeti.sectorSet (fun i x ↦ θ i ((revCoordsSubtypeEquiv C).symm x)) j := by
  ext y
  rw [image_revCoords_eq_preimage, mem_preimage, mem_snocSector, TauCeti.mem_image_cylinder]
  simp only [TauCeti.mem_sectorSet]
  have hlast : revCoords y (Fin.last n) = y 0 := by simp [revCoords]
  have hsub (h : Fin.tail y ∈ revCoords '' C) :
      ((revCoordsSubtypeEquiv C).symm ⟨Fin.tail y, h⟩).1 = Fin.init (revCoords y) :=
    revCoords_tail y
  constructor
  · rintro ⟨h, h1, h2⟩
    have htail : Fin.tail y ∈ revCoords '' C := by
      refine ⟨Fin.init (revCoords y), h, ?_⟩
      rw [revCoords_init, revCoords_revCoords]
    refine ⟨htail, ?_, ?_⟩
    · intro i hi
      have heq : (revCoordsSubtypeEquiv C).symm ⟨Fin.tail y, htail⟩ =
          ⟨Fin.init (revCoords y), h⟩ := Subtype.ext (hsub htail)
      rw [heq, ← hlast]
      exact h1 i hi
    · intro i hi
      have heq : (revCoordsSubtypeEquiv C).symm ⟨Fin.tail y, htail⟩ =
          ⟨Fin.init (revCoords y), h⟩ := Subtype.ext (hsub htail)
      rw [heq, ← hlast]
      exact h2 i hi
  · rintro ⟨htail, h1, h2⟩
    have hinit : Fin.init (revCoords y) ∈ C := by
      rcases htail with ⟨x, hx, hxy⟩
      have : Fin.init (revCoords y) = x := by
        rw [← revCoords_tail, ← hxy, revCoords_revCoords]
      rwa [this]
    have heq : (revCoordsSubtypeEquiv C).symm ⟨Fin.tail y, htail⟩ =
        ⟨Fin.init (revCoords y), hinit⟩ := Subtype.ext (hsub htail)
    refine ⟨hinit, ?_, ?_⟩
    · intro i hi
      rw [hlast, ← heq]
      exact h1 i hi
    · intro i hi
      rw [hlast, ← heq]
      exact h2 i hi

private theorem image_image_revCoords_snocStackCells {n k : ℕ} (C : Set (Fin n → ℝ))
    (θ : Fin k → C → ℝ) :
    Set.image revCoords '' snocStackCells C θ =
      TauCeti.stackCells (revCoords '' C)
        (fun i x ↦ θ i ((revCoordsSubtypeEquiv C).symm x)) := by
  ext E
  simp only [mem_image, TauCeti.mem_stackCells, mem_snocStackCells]
  constructor
  · rintro ⟨E', (⟨i, rfl⟩ | ⟨j, rfl⟩), rfl⟩
    · exact Or.inl ⟨i, (image_revCoords_snocSection C θ i).symm⟩
    · exact Or.inr ⟨j, (image_revCoords_snocSector C θ j).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨snocSection C θ i, Or.inl ⟨i, rfl⟩, image_revCoords_snocSection C θ i⟩
    · exact ⟨snocSector C θ j, Or.inr ⟨j, rfl⟩, image_revCoords_snocSector C θ j⟩

private theorem isSnocSemialgebraicStack_iff_tauCeti {n k : ℕ} (C : Set (Fin n → ℝ))
    (θ : Fin k → C → ℝ) :
    IsSnocSemialgebraicStack C θ ↔
      TauCeti.IsSemialgebraicStack (revCoords '' C)
        (fun i x ↦ θ i ((revCoordsSubtypeEquiv C).symm x)) := by
  constructor
  · intro h
    refine ⟨fun i ↦ (h.continuous i).comp (revCoordsSubtypeEquiv C).symm.continuous,
      fun x ↦ h.strictMono _, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [← image_revCoords_snocSection]
      exact isSemialgebraic_image_revCoords_iff.mpr (h.isSemialgebraic_section i)
    · rw [← image_revCoords_snocSector]
      exact isSemialgebraic_image_revCoords_iff.mpr (h.isSemialgebraic_sector j)
  · intro h
    refine ⟨fun i ↦ ?_, fun x ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hc := (h.continuous i).comp (revCoordsSubtypeEquiv C).continuous
      simpa [Function.comp_def] using hc
    · simpa using h.strictMono (revCoordsSubtypeEquiv C x)
    · rw [← isSemialgebraic_image_revCoords_iff, image_revCoords_snocSection]
      exact h.isSemialgebraic_sectionSet i
    · rw [← isSemialgebraic_image_revCoords_iff, image_revCoords_snocSector]
      exact h.isSemialgebraic_sectorSet j

/-- Every cell of a strictly ordered stack projects onto the base cell `C`. -/
theorem image_init_of_mem_snocStackCells {n k : ℕ} {C : Set (Fin n → ℝ)} {θ : Fin k → C → ℝ}
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) {E : Set (Fin (n + 1) → ℝ)}
    (hE : E ∈ snocStackCells C θ) : Fin.init '' E = C := by
  apply revCoords_injective n |>.image_injective
  rw [image_image]
  have h1 : (fun x ↦ revCoords (Fin.init x)) '' E = Fin.tail '' (revCoords '' E) := by
    rw [image_image]
    congr 1
    funext x
    exact revCoords_init x
  rw [h1]
  have hE' : revCoords '' E ∈ TauCeti.stackCells (revCoords '' C)
      (fun i x ↦ θ i ((revCoordsSubtypeEquiv C).symm x)) := by
    rw [← image_image_revCoords_snocStackCells]
    exact mem_image_of_mem _ hE
  exact TauCeti.image_tail_of_mem_stackCells (fun x ↦ hθ _) hE'

/-- The cells of a monotone stack cover `Fin.init ⁻¹' C`. -/
theorem sUnion_snocStackCells {n k : ℕ} {C : Set (Fin n → ℝ)} {θ : Fin k → C → ℝ}
    (hθ : ∀ x, Monotone fun i ↦ θ i x) :
    ⋃₀ snocStackCells C θ = Fin.init ⁻¹' C := by
  apply revCoords_injective (n + 1) |>.image_injective
  rw [image_sUnion, image_image_revCoords_snocStackCells,
    TauCeti.sUnion_stackCells (fun x ↦ hθ _)]
  ext y
  simp only [image_revCoords_eq_preimage, mem_preimage, revCoords_tail]

/-- Distinct sectors of a stack are disjoint. -/
theorem pairwise_disjoint_snocSector {n k : ℕ} (C : Set (Fin n → ℝ)) (θ : Fin k → C → ℝ) :
    Pairwise (Disjoint on snocSector C θ) :=
  fun _ _ hne ↦ (disjoint_image_iff (snocCylinder_injective C)).2
    (TauCeti.pairwise_disjoint_sectorSet θ hne)

/-- A section and a sector of a stack are disjoint. -/
theorem disjoint_snocSection_snocSector {n k : ℕ} (C : Set (Fin n → ℝ)) (θ : Fin k → C → ℝ)
    (i : Fin k) (j : Fin (k + 1)) : Disjoint (snocSection C θ i) (snocSector C θ j) :=
  (disjoint_image_iff (snocCylinder_injective C)).2 (TauCeti.disjoint_sectionSet_sectorSet θ i j)

/-- Distinct cells of a pointwise injective stack are disjoint. -/
theorem pairwiseDisjoint_snocStackCells {n k : ℕ} {C : Set (Fin n → ℝ)} {θ : Fin k → C → ℝ}
    (hθ : ∀ x, Injective fun i ↦ θ i x) :
    (snocStackCells C θ).PairwiseDisjoint id := by
  rintro E₁ hE₁ E₂ hE₂ hne
  have hpd := TauCeti.pairwiseDisjoint_stackCells (C := revCoords '' C)
    (θ := fun i x ↦ θ i ((revCoordsSubtypeEquiv C).symm x)) (fun x ↦ hθ _)
  have h1 : revCoords '' E₁ ∈ TauCeti.stackCells (revCoords '' C)
      (fun i x ↦ θ i ((revCoordsSubtypeEquiv C).symm x)) := by
    rw [← image_image_revCoords_snocStackCells]
    exact mem_image_of_mem _ hE₁
  have h2 : revCoords '' E₂ ∈ TauCeti.stackCells (revCoords '' C)
      (fun i x ↦ θ i ((revCoordsSubtypeEquiv C).symm x)) := by
    rw [← image_image_revCoords_snocStackCells]
    exact mem_image_of_mem _ hE₂
  have hne' : revCoords '' E₁ ≠ revCoords '' E₂ :=
    fun h ↦ hne ((revCoords_injective _).image_injective h)
  exact (disjoint_image_iff (revCoords_injective _)).mp (hpd h1 h2 hne')

/-- Numbered cell `idx ∈ Fin (2 * k + 1)` of a stack `θ` over `C`: even `idx.val` (1-based odd)
gives sectors `snocSector C θ (idx / 2)`, odd `idx.val` (1-based even) gives sections
`snocSection C θ (idx / 2)`. -/
noncomputable def snocStackCell {n k : ℕ} (C : Set (Fin n → ℝ)) (θ : Fin k → C → ℝ)
    (idx : Fin (2 * k + 1)) : Set (Fin (n + 1) → ℝ) :=
  if h : idx.val % 2 = 0 then
    snocSector C θ ⟨idx.val / 2, by omega⟩
  else
    snocSection C θ ⟨idx.val / 2, by omega⟩

/-- Every numbered cell belongs to `snocStackCells C θ`. -/
theorem snocStackCell_mem {n k : ℕ} (C : Set (Fin n → ℝ)) (θ : Fin k → C → ℝ)
    (idx : Fin (2 * k + 1)) : snocStackCell C θ idx ∈ snocStackCells C θ := by
  unfold snocStackCell
  split_ifs
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩

/-- `snocStackCell` at even 0-based index `2 * j` is sector `j`. -/
theorem snocStackCell_even {n k : ℕ} (C : Set (Fin n → ℝ)) (θ : Fin k → C → ℝ)
    (j : Fin (k + 1)) :
    snocStackCell C θ ⟨2 * j.val, by omega⟩ = snocSector C θ j := by
  have h : (2 * j.val) % 2 = 0 := by omega
  simp only [snocStackCell, h, ↓reduceDIte]
  congr 1
  ext
  simp

/-- `snocStackCell` at odd 0-based index `2 * i + 1` is section `i`. -/
theorem snocStackCell_odd {n k : ℕ} (C : Set (Fin n → ℝ)) (θ : Fin k → C → ℝ)
    (i : Fin k) :
    snocStackCell C θ ⟨2 * i.val + 1, by omega⟩ = snocSection C θ i := by
  have h : ¬ ((2 * i.val + 1) % 2 = 0) := by omega
  simp only [snocStackCell, h, ↓reduceDIte]
  congr 1
  ext
  simp [Nat.mul_add_div]

/-- `snocStackCell` at any even index `idx` is `snocSector C θ ⟨idx / 2, _⟩`. -/
theorem snocStackCell_of_even {n k : ℕ} (C : Set (Fin n → ℝ)) (θ : Fin k → C → ℝ)
    (idx : Fin (2 * k + 1)) (h : idx.val % 2 = 0) :
    snocStackCell C θ idx = snocSector C θ ⟨idx.val / 2, by omega⟩ := by
  have hidx : idx = ⟨2 * (idx.val / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
  conv_lhs => rw [hidx]
  exact snocStackCell_even C θ ⟨idx.val / 2, by omega⟩

/-- `snocStackCell` at any odd index `idx` is `snocSection C θ ⟨idx / 2, _⟩`. -/
theorem snocStackCell_of_odd {n k : ℕ} (C : Set (Fin n → ℝ)) (θ : Fin k → C → ℝ)
    (idx : Fin (2 * k + 1)) (h : idx.val % 2 ≠ 0) :
    snocStackCell C θ idx = snocSection C θ ⟨idx.val / 2, by omega⟩ := by
  have hidx : idx = ⟨2 * (idx.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
  conv_lhs => rw [hidx]
  exact snocStackCell_odd C θ ⟨idx.val / 2, by omega⟩

/-- The range of `snocStackCell C θ` equals `snocStackCells C θ`. -/
theorem range_snocStackCell {n k : ℕ} (C : Set (Fin n → ℝ)) (θ : Fin k → C → ℝ) :
    range (snocStackCell C θ) = snocStackCells C θ := by
  ext E
  refine ⟨?_, ?_⟩
  · rintro ⟨idx, rfl⟩
    exact snocStackCell_mem C θ idx
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨⟨2 * i.val + 1, by omega⟩, snocStackCell_odd C θ i⟩
    · exact ⟨⟨2 * j.val, by omega⟩, snocStackCell_even C θ j⟩

/-- Over a nonempty base with strictly increasing `θ`, `snocStackCell C θ` is injective. -/
theorem snocStackCell_injective {n k : ℕ} {C : Set (Fin n → ℝ)} (hC : C.Nonempty)
    {θ : Fin k → C → ℝ} (hθ : ∀ x, StrictMono fun i ↦ θ i x) :
    Injective (snocStackCell C θ) := by
  have : Nonempty C := hC.to_subtype
  have hsec_ne (i : Fin k) : (snocSection C θ i).Nonempty :=
    (TauCeti.sectionSet_nonempty θ i).image _
  have hsect_ne (j : Fin (k + 1)) : (snocSector C θ j).Nonempty :=
    (TauCeti.sectorSet_nonempty hθ j).image _
  intro a b hab
  unfold snocStackCell at hab
  split_ifs at hab with ha hb hb
  · have hja : (⟨a.val / 2, by omega⟩ : Fin (k + 1)) = ⟨b.val / 2, by omega⟩ := by
      by_contra hne
      have hd : Disjoint (snocSector C θ ⟨a.val / 2, by omega⟩)
          (snocSector C θ ⟨b.val / 2, by omega⟩) :=
        (disjoint_image_iff (snocCylinder_injective C)).2
          (TauCeti.pairwise_disjoint_sectorSet θ hne)
      rw [hab] at hd
      exact (hsect_ne _).ne_empty (disjoint_self.1 hd)
    have hval : a.val / 2 = b.val / 2 := congrArg Fin.val hja
    ext
    omega
  · exfalso
    have hd : Disjoint (snocSection C θ ⟨b.val / 2, by omega⟩)
        (snocSector C θ ⟨a.val / 2, by omega⟩) :=
      (disjoint_image_iff (snocCylinder_injective C)).2
        (TauCeti.disjoint_sectionSet_sectorSet θ _ _)
    rw [← hab] at hd
    exact (hsect_ne _).ne_empty (disjoint_self.1 hd)
  · exfalso
    have hd : Disjoint (snocSection C θ ⟨a.val / 2, by omega⟩)
        (snocSector C θ ⟨b.val / 2, by omega⟩) :=
      (disjoint_image_iff (snocCylinder_injective C)).2
        (TauCeti.disjoint_sectionSet_sectorSet θ _ _)
    rw [hab] at hd
    exact (hsect_ne _).ne_empty (disjoint_self.1 hd)
  · have hia : (⟨a.val / 2, by omega⟩ : Fin k) = ⟨b.val / 2, by omega⟩ := by
      by_contra hne
      have hd : Disjoint (snocSection C θ ⟨a.val / 2, by omega⟩)
          (snocSection C θ ⟨b.val / 2, by omega⟩) :=
        (disjoint_image_iff (snocCylinder_injective C)).2
          (TauCeti.pairwise_disjoint_sectionSet (fun x ↦ (hθ x).injective) hne)
      rw [hab] at hd
      exact (hsec_ne _).ne_empty (disjoint_self.1 hd)
    have hval : a.val / 2 = b.val / 2 := congrArg Fin.val hia
    ext
    omega

/-- Vertical fiber of a set `E ⊆ ℝⁿ⁺¹` over `x ∈ ℝⁿ`. -/
def fiber {n : ℕ} (E : Set (Fin (n + 1) → ℝ)) (x : Fin n → ℝ) : Set ℝ :=
  {y : ℝ | Fin.snoc x y ∈ E}

/-- Membership in `fiber E x`. -/
@[simp]
theorem mem_fiber {n : ℕ} {E : Set (Fin (n + 1) → ℝ)} {x : Fin n → ℝ} {y : ℝ} :
    y ∈ fiber E x ↔ Fin.snoc x y ∈ E :=
  Iff.rfl

/-- The fiber of `snocSection C θ i` over `x ∈ C` is the singleton `{θ i ⟨x, hx⟩}`. -/
theorem fiber_snocSection {n k : ℕ} {C : Set (Fin n → ℝ)} (θ : Fin k → C → ℝ) (i : Fin k)
    {x : Fin n → ℝ} (hx : x ∈ C) :
    fiber (snocSection C θ i) x = {θ i ⟨x, hx⟩} := by
  ext y
  simp [mem_fiber, mem_snocSection, hx, eq_comm]

/-- The fiber of `snocSector C θ j` over `x ∈ C` is infinite (a nonempty open interval). -/
theorem fiber_snocSector_infinite {n k : ℕ} {C : Set (Fin n → ℝ)} {θ : Fin k → C → ℝ}
    (hθ : ∀ x, StrictMono fun i ↦ θ i x) (j : Fin (k + 1)) {x : Fin n → ℝ} (hx : x ∈ C) :
    (fiber (snocSector C θ j) x).Infinite := by
  have hm : ∀ z, Monotone fun i ↦ θ i z := fun z ↦ (hθ z).monotone
  cases k with
  | zero =>
    have heq : fiber (snocSector C θ j) x = univ := by
      ext y
      simp [mem_fiber, mem_snocSector, hx]
    rw [heq]
    exact infinite_univ
  | succ k =>
    cases j using Fin.cases with
    | zero =>
      have heq : fiber (snocSector C θ 0) x = Iio (θ 0 ⟨x, hx⟩) := by
        ext y
        simp only [mem_fiber, snocSector, mem_image_snocCylinder, Fin.init_snoc, Fin.snoc_last,
          TauCeti.sectorSet_zero hm, mem_ofPred_eq, mem_Iio]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩
      rw [heq]
      exact Iio_infinite _
    | succ j =>
      cases j using Fin.lastCases with
      | last =>
        have heq : fiber (snocSector C θ (Fin.last (k + 1))) x = Ioi (θ (Fin.last k) ⟨x, hx⟩) := by
          ext y
          simp only [mem_fiber, snocSector, mem_image_snocCylinder, Fin.init_snoc, Fin.snoc_last,
            TauCeti.sectorSet_last hm, mem_ofPred_eq, mem_Ioi]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩
        rw [Fin.succ_last, heq]
        exact Ioi_infinite _
      | cast i =>
        have heq : fiber (snocSector C θ i.castSucc.succ) x =
            Ioo (θ i.castSucc ⟨x, hx⟩) (θ i.succ ⟨x, hx⟩) := by
          ext y
          simp only [mem_fiber, snocSector, mem_image_snocCylinder, Fin.init_snoc, Fin.snoc_last,
            TauCeti.sectorSet_castSucc_succ hm, mem_ofPred_eq, mem_Ioo]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩
        rw [heq]
        exact Ioo_infinite (hθ ⟨x, hx⟩ i.castSucc_lt_succ)

/-- **Uniqueness of stack representations**: if two strictly ordered stacks over a nonempty base
`C` produce the same set of cells, they have the exact same count and section functions. -/
theorem snocStack_unique {n k₁ k₂ : ℕ} {C : Set (Fin n → ℝ)} (hC : C.Nonempty)
    {θ₁ : Fin k₁ → C → ℝ} {θ₂ : Fin k₂ → C → ℝ}
    (hθ₁ : ∀ x, StrictMono fun i ↦ θ₁ i x) (hθ₂ : ∀ x, StrictMono fun i ↦ θ₂ i x)
    (heq : snocStackCells C θ₁ = snocStackCells C θ₂) :
    ∃ h : k₁ = k₂, ∀ (i : Fin k₁) (x : C), θ₁ i x = θ₂ (i.cast h) x := by
  -- A cell of a stack is a section iff its vertical fiber over a base point is finite.
  have hsec_eq : range (snocSection C θ₁) = range (snocSection C θ₂) := by
    obtain ⟨x₀, hx₀⟩ := hC
    ext E
    constructor
    · rintro ⟨i, rfl⟩
      have hmem : snocSection C θ₁ i ∈ snocStackCells C θ₂ := heq ▸ Or.inl ⟨i, rfl⟩
      rcases hmem with h | ⟨j, hj⟩
      · exact h
      · exfalso
        have hfin : (fiber (snocSection C θ₁ i) x₀).Finite := by
          rw [fiber_snocSection θ₁ i hx₀]
          exact finite_singleton _
        rw [← hj] at hfin
        exact fiber_snocSector_infinite hθ₂ j hx₀ hfin
    · rintro ⟨i, rfl⟩
      have hmem : snocSection C θ₂ i ∈ snocStackCells C θ₁ := heq.symm ▸ Or.inl ⟨i, rfl⟩
      rcases hmem with h | ⟨j, hj⟩
      · exact h
      · exfalso
        have hfin : (fiber (snocSection C θ₂ i) x₀).Finite := by
          rw [fiber_snocSection θ₂ i hx₀]
          exact finite_singleton _
        rw [← hj] at hfin
        exact fiber_snocSector_infinite hθ₁ j hx₀ hfin
  -- Evaluating sections at any point `x : C` gives identical ranges of two `StrictMono` functions.
  have hrange (x : C) : range (fun i ↦ θ₁ i x) = range (fun j ↦ θ₂ j x) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      have hmem : snocSection C θ₁ i ∈ range (snocSection C θ₂) := hsec_eq ▸ ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hmem
      have hfib : fiber (snocSection C θ₂ j) x.1 = fiber (snocSection C θ₁ i) x.1 :=
        congrArg (fun E ↦ fiber E x.1) hj
      rw [fiber_snocSection θ₂ j x.2, fiber_snocSection θ₁ i x.2, singleton_eq_singleton_iff]
        at hfib
      exact ⟨j, hfib⟩
    · rintro ⟨j, rfl⟩
      have hmem : snocSection C θ₂ j ∈ range (snocSection C θ₁) := hsec_eq.symm ▸ ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := hmem
      have hfib : fiber (snocSection C θ₁ i) x.1 = fiber (snocSection C θ₂ j) x.1 :=
        congrArg (fun E ↦ fiber E x.1) hi
      rw [fiber_snocSection θ₁ i x.2, fiber_snocSection θ₂ j x.2, singleton_eq_singleton_iff]
        at hfib
      exact ⟨i, hfib⟩
  obtain ⟨x₀, hx₀⟩ := hC
  have hk : k₁ = k₂ := by
    have h1 := Set.ncard_range_of_injective (hθ₁ ⟨x₀, hx₀⟩).injective
    have h2 := Set.ncard_range_of_injective (hθ₂ ⟨x₀, hx₀⟩).injective
    rw [hrange ⟨x₀, hx₀⟩] at h1
    simpa [Nat.card_eq_fintype_card] using h1.symm.trans h2
  refine ⟨hk, fun i x ↦ ?_⟩
  subst hk
  suffices h : ∀ (m : ℕ) (i : Fin k₁), i.val = m → θ₁ i x = θ₂ i x from h i.val i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i him
    have hle1 : θ₂ i x ≤ θ₁ i x := by
      have hmem : θ₁ i x ∈ range (fun j ↦ θ₂ j x) := hrange x ▸ mem_range_self i
      obtain ⟨j, hj⟩ := hmem
      have hij : i ≤ j := by
        by_contra hlt
        push Not at hlt
        have heq := ih j.val (him ▸ hlt) j rfl
        exact ((hθ₁ x hlt).ne (heq.trans hj)).elim
      exact (hθ₂ x).monotone hij |>.trans hj.le
    have hle2 : θ₁ i x ≤ θ₂ i x := by
      have hmem : θ₂ i x ∈ range (fun j ↦ θ₁ j x) := (hrange x).symm ▸ mem_range_self i
      obtain ⟨j, hj⟩ := hmem
      have hij : i ≤ j := by
        by_contra hlt
        push Not at hlt
        have heq := ih j.val (him ▸ hlt) j rfl
        exact ((hθ₂ x hlt).ne (heq.symm.trans hj)).elim
      exact (hθ₁ x).monotone hij |>.trans hj.le
    exact le_antisymm hle2 hle1

/-! ### Cylindrical Algebraic Decompositions (`IsCAD`, `CAD`, `AdaptedCAD`) -/

/-- A set `𝒞` of subsets of `ℝⁿ` is a *cylindrical algebraic decomposition* (CAD) in the paper's
variable ordering `(x₁, …, xₙ)` if its image under coordinate reversal is a `TauCeti.IsCAD`.
This matches Definition `\ref{def:cad}` (`main.tex:262–288`) over `ℝ` (where level-1 sections are
real numbers, i.e., semialgebraic functions on `ℝ⁰ ≅ {0}` as noted at `main.tex:338`). -/
def IsCAD (n : ℕ) (𝒞 : Set (Set (Fin n → ℝ))) : Prop :=
  TauCeti.IsCAD n (Set.image revCoords '' 𝒞)

/-- The only CAD of `ℝ⁰` is `{Set.univ}`. -/
theorem isCAD_zero_iff {𝒞 : Set (Set (Fin 0 → ℝ))} : IsCAD 0 𝒞 ↔ 𝒞 = {univ} := by
  unfold IsCAD
  rw [TauCeti.isCAD_zero_iff]
  constructor
  · intro h
    have := congrArg (Set.image (Set.image revCoords)) h
    rw [image_image_revCoords_involutive] at this
    rw [this, image_singleton, image_revCoords_eq_preimage, preimage_univ]
  · rintro rfl
    rw [image_singleton, image_revCoords_eq_preimage, preimage_univ]

/-- Inductive stack characterization of `IsCAD (n + 1) 𝒞`. -/
theorem isCAD_succ_iff_exists_stack {n : ℕ} {𝒞 : Set (Set (Fin (n + 1) → ℝ))} :
    IsCAD (n + 1) 𝒞 ↔
      IsCAD n (Set.image Fin.init '' 𝒞) ∧
      ∀ C ∈ Set.image Fin.init '' 𝒞,
        ∃ k, ∃ θ : Fin k → C → ℝ,
          IsSnocSemialgebraicStack C θ ∧ {E ∈ 𝒞 | Fin.init '' E = C} = snocStackCells C θ := by
  unfold IsCAD
  rw [TauCeti.isCAD_succ_iff_exists_isSemialgebraicStack]
  have hproj : Set.image Fin.tail '' (Set.image revCoords '' 𝒞) =
      Set.image revCoords '' (Set.image Fin.init '' 𝒞) := by
    ext D
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨E, hE, rfl⟩, rfl⟩
      refine ⟨Fin.init '' E, ⟨E, hE, rfl⟩, ?_⟩
      rw [image_image, image_image]
      congr 1
      funext x
      exact revCoords_init x
    · rintro ⟨_, ⟨E, hE, rfl⟩, rfl⟩
      refine ⟨revCoords '' E, ⟨E, hE, rfl⟩, ?_⟩
      rw [image_image, image_image]
      congr 1
      funext x
      exact (revCoords_init x).symm
  rw [hproj]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h C hC
    obtain ⟨k, θ', hθ', hcells⟩ := h (revCoords '' C) (mem_image_of_mem _ hC)
    let θ : Fin k → C → ℝ := fun i x ↦ θ' i (revCoordsSubtypeEquiv C x)
    refine ⟨k, θ, ?_, ?_⟩
    · rw [isSnocSemialgebraicStack_iff_tauCeti]
      convert hθ' using 1
      funext i x
      simp [θ]
    · apply (revCoords_injective (n + 1)).image_injective.image_injective
      rw [image_image_revCoords_snocStackCells]
      have hθeq : (fun i x ↦ θ i ((revCoordsSubtypeEquiv C).symm x)) = θ' := by
        funext i x
        simp [θ]
      rw [hθeq, ← hcells]
      ext F
      simp only [mem_image, mem_sep_iff]
      constructor
      · rintro ⟨E, ⟨hE, hEC⟩, rfl⟩
        refine ⟨⟨E, hE, rfl⟩, ?_⟩
        rw [image_image, ← hEC, image_image]
        congr 1
        funext x
        exact (revCoords_init x).symm
      · rintro ⟨⟨E, hE, rfl⟩, htail⟩
        refine ⟨E, ⟨hE, ?_⟩, rfl⟩
        apply (revCoords_injective n).image_injective
        rw [← htail, image_image, image_image]
        congr 1
        funext x
        exact revCoords_init x
  · rintro h _ ⟨C, hC, rfl⟩
    obtain ⟨k, θ, hθ, hcells⟩ := h C hC
    refine ⟨k, fun i x ↦ θ i ((revCoordsSubtypeEquiv C).symm x),
      (isSnocSemialgebraicStack_iff_tauCeti C θ).1 hθ, ?_⟩
    rw [← image_image_revCoords_snocStackCells, ← hcells]
    ext F
    simp only [mem_image, mem_sep_iff]
    constructor
    · rintro ⟨⟨E, hE, rfl⟩, htail⟩
      refine ⟨E, ⟨hE, ?_⟩, rfl⟩
      apply (revCoords_injective n).image_injective
      rw [← htail, image_image, image_image]
      congr 1
      funext x
      exact revCoords_init x
    · rintro ⟨E, ⟨hE, hEC⟩, rfl⟩
      refine ⟨⟨E, hE, rfl⟩, ?_⟩
      rw [image_image, ← hEC, image_image]
      congr 1
      funext x
      exact (revCoords_init x).symm

/-- Every CAD has finitely many cells. -/
theorem IsCAD.finite {n : ℕ} {𝒞 : Set (Set (Fin n → ℝ))} (h : IsCAD n 𝒞) : 𝒞.Finite := by
  have hf := TauCeti.IsCAD.finite h
  have hinv := hf.image (Set.image revCoords)
  rwa [image_image_revCoords_involutive] at hinv

/-- Every CAD is a partition of `ℝⁿ`. -/
theorem IsCAD.isPartition {n : ℕ} {𝒞 : Set (Set (Fin n → ℝ))} (h : IsCAD n 𝒞) :
    Setoid.IsPartition 𝒞 := by
  have hp := TauCeti.IsCAD.isPartition h
  refine ⟨fun hne ↦ hp.1 ?_, fun x ↦ ?_⟩
  · refine ⟨∅, hne, image_empty _⟩
  · obtain ⟨F, ⟨⟨E, hE, rfl⟩, hxF⟩, huniq⟩ := hp.2 (revCoords x)
    refine ⟨E, ⟨hE, ?_⟩, ?_⟩
    · rw [image_revCoords_eq_preimage, mem_preimage, revCoords_revCoords] at hxF
      exact hxF
    · rintro E' ⟨hE', hxE'⟩
      have hEq : revCoords '' E' = revCoords '' E :=
        huniq (revCoords '' E') ⟨mem_image_of_mem _ hE', by
          rw [image_revCoords_eq_preimage, mem_preimage, revCoords_revCoords]
          exact hxE'⟩
      exact (revCoords_injective n).image_injective hEq

/-- Every cell of a CAD is semialgebraic. -/
theorem IsCAD.isSemialgebraic {n : ℕ} {𝒞 : Set (Set (Fin n → ℝ))} (h : IsCAD n 𝒞)
    {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞) : TauCeti.IsSemialgebraic E :=
  isSemialgebraic_image_revCoords_iff.mp (TauCeti.IsCAD.isSemialgebraic h (mem_image_of_mem _ hE))

/-- Every cell of a CAD is connected (in particular nonempty). -/
theorem IsCAD.isConnected {n : ℕ} {𝒞 : Set (Set (Fin n → ℝ))} (h : IsCAD n 𝒞)
    {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞) : IsConnected E := by
  have hc := TauCeti.IsCAD.isConnected h (mem_image_of_mem _ hE)
  have hc' := hc.image revCoords (continuous_revCoords n).continuousOn
  rwa [image_revCoords_image_revCoords] at hc'

/-- Every cell of a CAD is nonempty. -/
theorem IsCAD.nonempty_of_mem {n : ℕ} {𝒞 : Set (Set (Fin n → ℝ))} (h : IsCAD n 𝒞)
    {E : Set (Fin n → ℝ)} (hE : E ∈ 𝒞) : E.Nonempty :=
  (h.isConnected hE).nonempty

/-- Projecting a CAD of `ℝⁿ⁺¹` along `Fin.init` gives a CAD of `ℝⁿ`. -/
theorem IsCAD.image_init {n : ℕ} {𝒞 : Set (Set (Fin (n + 1) → ℝ))} (h : IsCAD (n + 1) 𝒞) :
    IsCAD n (Set.image Fin.init '' 𝒞) :=
  (isCAD_succ_iff_exists_stack.1 h).1

/-- The trivial one-cell CAD `{Set.univ}` of `ℝⁿ`. -/
theorem isCAD_singleton_univ (n : ℕ) : IsCAD n {univ} := by
  unfold IsCAD
  rw [image_singleton, image_revCoords_eq_preimage, preimage_univ]
  exact TauCeti.isCAD_singleton_univ n

/-- Restricting the cells of `𝒞` over a finer base `𝒟` (with last-coordinate projection
`Fin.init`). -/
def restrictSnocCells {n : ℕ} (𝒞 : Set (Set (Fin (n + 1) → ℝ))) (𝒟 : Set (Set (Fin n → ℝ))) :
    Set (Set (Fin (n + 1) → ℝ)) :=
  {E' | ∃ E ∈ 𝒞, ∃ D ∈ 𝒟, D ⊆ Fin.init '' E ∧ E ∩ Fin.init ⁻¹' D = E'}

/-- Membership in `restrictSnocCells 𝒞 𝒟`. -/
theorem mem_restrictSnocCells {n : ℕ} {𝒞 : Set (Set (Fin (n + 1) → ℝ))}
    {𝒟 : Set (Set (Fin n → ℝ))} {E' : Set (Fin (n + 1) → ℝ)} :
    E' ∈ restrictSnocCells 𝒞 𝒟 ↔
      ∃ E ∈ 𝒞, ∃ D ∈ 𝒟, D ⊆ Fin.init '' E ∧ E ∩ Fin.init ⁻¹' D = E' := by
  rfl

/-- Restricting a CAD of `ℝⁿ⁺¹` over a CAD of `ℝⁿ` refining its projection produces a CAD. -/
theorem isCAD_restrictSnocCells {n : ℕ} {𝒞 : Set (Set (Fin (n + 1) → ℝ))}
    {𝒟 : Set (Set (Fin n → ℝ))} (h𝒞 : IsCAD (n + 1) 𝒞) (h𝒟 : IsCAD n 𝒟)
    (h : ∀ D ∈ 𝒟, ∃ E ∈ 𝒞, D ⊆ Fin.init '' E) :
    IsCAD (n + 1) (restrictSnocCells 𝒞 𝒟) := by
  unfold IsCAD at h𝒞 h𝒟 ⊢
  have heq : Set.image revCoords '' restrictSnocCells 𝒞 𝒟 =
      TauCeti.restrictCells (Set.image revCoords '' 𝒞) (Set.image revCoords '' 𝒟) := by
    ext F
    simp only [restrictSnocCells, TauCeti.mem_restrictCells, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨E, hE, D, hD, hDE, rfl⟩, rfl⟩
      refine ⟨revCoords '' E, ⟨E, hE, rfl⟩, revCoords '' D, ⟨D, hD, rfl⟩, ?_, ?_⟩
      · have hproj : Fin.tail '' (revCoords '' E) = revCoords '' (Fin.init '' E) := by
          rw [image_image, image_image]
          congr 1; funext x; exact (revCoords_init x).symm
        rw [hproj]
        exact image_mono hDE
      · ext y
        simp only [image_revCoords_eq_preimage, mem_inter_iff, mem_preimage]
        rw [revCoords_tail]
    · rintro ⟨_, ⟨E, hE, rfl⟩, _, ⟨D, hD, rfl⟩, hDE, rfl⟩
      refine ⟨E ∩ Fin.init ⁻¹' D, ⟨E, hE, D, hD, ?_, rfl⟩, ?_⟩
      · have hproj : Fin.tail '' (revCoords '' E) = revCoords '' (Fin.init '' E) := by
          rw [image_image, image_image]
          congr 1; funext x; exact (revCoords_init x).symm
        rw [hproj] at hDE
        intro x hx
        have hmem := hDE (mem_image_of_mem revCoords hx)
        rcases hmem with ⟨z, hz, hzx⟩
        rwa [revCoords_injective n hzx] at hz
      · ext y
        simp only [image_revCoords_eq_preimage, mem_inter_iff, mem_preimage]
        rw [revCoords_tail]
  rw [heq]
  refine TauCeti.isCAD_restrictCells h𝒞 h𝒟 ?_
  rintro _ ⟨D, hD, rfl⟩
  obtain ⟨E, hE, hDE⟩ := h D hD
  refine ⟨revCoords '' E, mem_image_of_mem _ hE, ?_⟩
  have hproj : Fin.tail '' (revCoords '' E) = revCoords '' (Fin.init '' E) := by
    rw [image_image, image_image]
    congr 1; funext x; exact (revCoords_init x).symm
  rw [hproj]
  exact image_mono hDE

/-! ### Bundled `CAD`, refinement partial order, and `AdaptedCAD` -/

/-- A cylindrical algebraic decomposition of `ℝⁿ`, identified with its top-level cell partition
`cells` (Definition `\ref{def:cad}`). -/
@[ext]
structure CAD (n : ℕ) where
  /-- The top-level partition of `ℝⁿ` into semialgebraic cells. -/
  cells : Set (Set (Fin n → ℝ))
  /-- Proof that `cells` is a CAD of `ℝⁿ`. -/
  isCAD : IsCAD n cells

/-- The trivial one-cell CAD of `ℝⁿ`. -/
def CAD.trivial (n : ℕ) : CAD n :=
  ⟨{univ}, isCAD_singleton_univ n⟩

/-- The cells of `CAD.trivial n` are `{univ}`. -/
theorem CAD.trivial_cells (n : ℕ) : (CAD.trivial n).cells = {univ} := by
  rfl

/-- Projecting a CAD of `ℝⁿ⁺¹` to `ℝⁿ` by forgetting the last coordinate `Fin.init`. -/
def CAD.project {n : ℕ} (𝒞 : CAD (n + 1)) : CAD n :=
  ⟨Set.image Fin.init '' 𝒞.cells, 𝒞.isCAD.image_init⟩

/-- The cells of `𝒞.project` are the `Fin.init` images of the cells of `𝒞`. -/
theorem CAD.project_cells {n : ℕ} (𝒞 : CAD (n + 1)) :
    𝒞.project.cells = Set.image Fin.init '' 𝒞.cells := by
  rfl

/-- Refinement order on CADs of `ℝⁿ` (Definition `\ref{def:order}`): `𝒞 ≤ 𝒞'` holds when every
cell of `𝒞` is a union of cells of `𝒞'`. -/
def CAD.Refines {n : ℕ} (𝒞 𝒞' : CAD n) : Prop :=
  ∀ C ∈ 𝒞.cells, ∃ ℱ ⊆ 𝒞'.cells, C = ⋃₀ ℱ

/-- Characterization of the refinement order by cell containment: `𝒞` is coarser than `𝒞'` iff
every cell of `𝒞'` is contained in some cell of `𝒞`. -/
theorem CAD.refines_iff_forall_exists_subset {n : ℕ} {𝒞 𝒞' : CAD n} :
    𝒞.Refines 𝒞' ↔ ∀ C' ∈ 𝒞'.cells, ∃ C ∈ 𝒞.cells, C' ⊆ C := by
  constructor
  · intro h C' hC'
    obtain ⟨x, hx⟩ := 𝒞'.isCAD.nonempty_of_mem hC'
    obtain ⟨C, ⟨hC, hxC⟩, -⟩ := 𝒞.isCAD.isPartition.2 x
    obtain ⟨ℱ, hℱsub, rfl⟩ := h C hC
    obtain ⟨D, hDℱ, hxD⟩ := mem_sUnion.1 hxC
    have hEq : C' = D :=
      𝒞'.isCAD.isPartition.pairwiseDisjoint.elim hC' (hℱsub hDℱ)
        (not_disjoint_iff.2 ⟨x, hx, hxD⟩)
    exact ⟨⋃₀ ℱ, hC, hEq ▸ subset_sUnion_of_mem hDℱ⟩
  · intro h C hC
    refine ⟨{C' ∈ 𝒞'.cells | C' ⊆ C}, sep_subset _ _,
      Subset.antisymm ?_ (sUnion_subset fun _ h ↦ h.2)⟩
    intro x hxC
    obtain ⟨C', ⟨hC', hxC'⟩, -⟩ := 𝒞'.isCAD.isPartition.2 x
    obtain ⟨D, hD, hC'D⟩ := h C' hC'
    have hEq : D = C :=
      𝒞.isCAD.isPartition.pairwiseDisjoint.elim hD hC
        (not_disjoint_iff.2 ⟨x, hC'D hxC', hxC⟩)
    exact mem_sUnion.2 ⟨C', ⟨hC', hEq ▸ hC'D⟩, hxC'⟩

instance (n : ℕ) : PartialOrder (CAD n) where
  le := CAD.Refines
  le_refl 𝒞 := by
    intro C hC
    exact ⟨{C}, singleton_subset_iff.2 hC, (sUnion_singleton C).symm⟩
  le_trans 𝒞₁ 𝒞₂ 𝒞₃ h₁₂ h₂₃ := by
    rw [CAD.refines_iff_forall_exists_subset] at h₁₂ h₂₃ ⊢
    intro C₃ hC₃
    obtain ⟨C₂, hC₂, h₃₂⟩ := h₂₃ C₃ hC₃
    obtain ⟨C₁, hC₁, h₂₁⟩ := h₁₂ C₂ hC₂
    exact ⟨C₁, hC₁, h₃₂.trans h₂₁⟩
  le_antisymm 𝒞₁ 𝒞₂ h₁₂ h₂₁ := by
    rw [CAD.refines_iff_forall_exists_subset] at h₁₂ h₂₁
    ext C
    constructor
    · intro hC
      obtain ⟨C₂, hC₂, h₁⟩ := h₂₁ C hC
      obtain ⟨C₁', hC₁', h₂⟩ := h₁₂ C₂ hC₂
      obtain ⟨x, hx⟩ := 𝒞₁.isCAD.nonempty_of_mem hC
      have hEq : C = C₁' :=
        𝒞₁.isCAD.isPartition.pairwiseDisjoint.elim hC hC₁'
          (not_disjoint_iff.2 ⟨x, hx, h₂ (h₁ hx)⟩)
      have hCC₂ : C = C₂ := Subset.antisymm h₁ (hEq ▸ h₂)
      exact hCC₂ ▸ hC₂
    · intro hC
      obtain ⟨C₁, hC₁, h₁⟩ := h₁₂ C hC
      obtain ⟨C₂', hC₂', h₂⟩ := h₂₁ C₁ hC₁
      obtain ⟨x, hx⟩ := 𝒞₂.isCAD.nonempty_of_mem hC
      have hEq : C = C₂' :=
        𝒞₂.isCAD.isPartition.pairwiseDisjoint.elim hC hC₂'
          (not_disjoint_iff.2 ⟨x, hx, h₂ (h₁ hx)⟩)
      have hCC₁ : C = C₁ := Subset.antisymm h₁ (hEq ▸ h₂)
      exact hCC₁ ▸ hC₁

/-- The refinement order `𝒞 ≤ 𝒞'` holds iff every cell of `𝒞` is a union of cells of `𝒞'`. -/
theorem CAD.le_iff_exists_sUnion {n : ℕ} {𝒞 𝒞' : CAD n} :
    𝒞 ≤ 𝒞' ↔ ∀ C ∈ 𝒞.cells, ∃ ℱ ⊆ 𝒞'.cells, C = ⋃₀ ℱ := by
  rfl

/-- The refinement order `𝒞 ≤ 𝒞'` holds iff every cell of `𝒞'` is contained in a cell of `𝒞`. -/
theorem CAD.le_iff_forall_exists_subset {n : ℕ} {𝒞 𝒞' : CAD n} :
    𝒞 ≤ 𝒞' ↔ ∀ C' ∈ 𝒞'.cells, ∃ C ∈ 𝒞.cells, C' ⊆ C :=
  CAD.refines_iff_forall_exists_subset

/-- Projection is monotone with respect to the refinement order. -/
theorem CAD.project_mono {n : ℕ} {𝒞 𝒞' : CAD (n + 1)} (h : 𝒞 ≤ 𝒞') :
    𝒞.project ≤ 𝒞'.project := by
  rw [CAD.le_iff_forall_exists_subset] at h ⊢
  rintro _ ⟨E', hE', rfl⟩
  obtain ⟨E, hE, hEE'⟩ := h E' hE'
  exact ⟨Fin.init '' E, mem_image_of_mem _ hE, image_mono hEE'⟩

/-- A CAD `𝒞` is *adapted* to `S ⊆ ℝⁿ` if `S` is a union of cells of `𝒞` (Definition at
`main.tex:292`). -/
def CAD.IsAdapted {n : ℕ} (𝒞 : CAD n) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ ℱ ⊆ 𝒞.cells, S = ⋃₀ ℱ

/-- A CAD is adapted to `S` iff every cell is either contained in `S` or disjoint from `S`. -/
theorem CAD.isAdapted_iff_subset_or_disjoint {n : ℕ} {𝒞 : CAD n} {S : Set (Fin n → ℝ)} :
    𝒞.IsAdapted S ↔ ∀ C ∈ 𝒞.cells, C ⊆ S ∨ Disjoint C S := by
  constructor
  · rintro ⟨ℱ, hℱ, rfl⟩ C hC
    by_cases hCℱ : C ∈ ℱ
    · exact Or.inl (subset_sUnion_of_mem hCℱ)
    · refine Or.inr (disjoint_sUnion_right.2 fun D hDℱ ↦ ?_)
      exact 𝒞.isCAD.isPartition.pairwiseDisjoint hC (hℱ hDℱ) (fun h ↦ hCℱ (h ▸ hDℱ))
  · intro h
    refine ⟨{C ∈ 𝒞.cells | C ⊆ S}, sep_subset _ _,
      Subset.antisymm ?_ (sUnion_subset fun _ hc ↦ hc.2)⟩
    intro x hxS
    obtain ⟨C, ⟨hC, hxC⟩, -⟩ := 𝒞.isCAD.isPartition.2 x
    exact mem_sUnion.2 ⟨C, ⟨hC, (h C hC).resolve_right (not_disjoint_iff.2 ⟨x, hxC, hxS⟩)⟩, hxC⟩

/-- Refinements of an adapted CAD remain adapted. -/
theorem CAD.IsAdapted.of_le {n : ℕ} {𝒞 𝒞' : CAD n} {S : Set (Fin n → ℝ)}
    (h : 𝒞.IsAdapted S) (hle : 𝒞 ≤ 𝒞') : 𝒞'.IsAdapted S := by
  rw [CAD.isAdapted_iff_subset_or_disjoint] at h ⊢
  rw [CAD.le_iff_forall_exists_subset] at hle
  intro C' hC'
  obtain ⟨C, hC, hsub⟩ := hle C' hC'
  rcases h C hC with hCS | hdisj
  · exact Or.inl (hsub.trans hCS)
  · exact Or.inr (hdisj.mono_left hsub)

/-- The poset `CAD(S)` of CADs of `ℝⁿ` adapted to `S`. -/
@[ext]
structure AdaptedCAD {n : ℕ} (S : Set (Fin n → ℝ)) where
  /-- The underlying CAD of `ℝⁿ`. -/
  toCAD : CAD n
  /-- Proof that `toCAD` is adapted to `S`. -/
  adapted : toCAD.IsAdapted S

instance {n : ℕ} (S : Set (Fin n → ℝ)) : PartialOrder (AdaptedCAD S) :=
  PartialOrder.lift AdaptedCAD.toCAD fun _ _ h ↦ AdaptedCAD.ext h

/-- Order on `AdaptedCAD S` agrees with the order on underlying `CAD n`. -/
@[simp]
theorem AdaptedCAD.le_iff {n : ℕ} {S : Set (Fin n → ℝ)} {𝒞 𝒞' : AdaptedCAD S} :
    𝒞 ≤ 𝒞' ↔ 𝒞.toCAD ≤ 𝒞'.toCAD :=
  Iff.rfl

/-- Strict order on `AdaptedCAD S` agrees with strict order on underlying `CAD n`. -/
@[simp]
theorem AdaptedCAD.lt_iff {n : ℕ} {S : Set (Fin n → ℝ)} {𝒞 𝒞' : AdaptedCAD S} :
    𝒞 < 𝒞' ↔ 𝒞.toCAD < 𝒞'.toCAD :=
  Iff.rfl

/-- A CAD adapted to `S` is *minimal* if no strictly coarser CAD is adapted to `S`
(Definition at `main.tex:306`). -/
def IsMinimalCAD {n : ℕ} {S : Set (Fin n → ℝ)} (𝒞 : AdaptedCAD S) : Prop :=
  ∀ 𝒞' : AdaptedCAD S, 𝒞' ≤ 𝒞 → 𝒞' = 𝒞

/-- Unfolding characterization of `IsMinimalCAD`. -/
theorem isMinimalCAD_iff {n : ℕ} {S : Set (Fin n → ℝ)} {𝒞 : AdaptedCAD S} :
    IsMinimalCAD 𝒞 ↔ ∀ 𝒞' : AdaptedCAD S, 𝒞' ≤ 𝒞 → 𝒞' = 𝒞 := by
  rfl

/-- A CAD adapted to `S` is a *minimum* if it is coarser than or equal to every CAD adapted to `S`
(Definition at `main.tex:309`). -/
def IsMinimumCAD {n : ℕ} {S : Set (Fin n → ℝ)} (𝒞 : AdaptedCAD S) : Prop :=
  ∀ 𝒞' : AdaptedCAD S, 𝒞 ≤ 𝒞'

/-- Unfolding characterization of `IsMinimumCAD`. -/
theorem isMinimumCAD_iff {n : ℕ} {S : Set (Fin n → ℝ)} {𝒞 : AdaptedCAD S} :
    IsMinimumCAD 𝒞 ↔ ∀ 𝒞' : AdaptedCAD S, 𝒞 ≤ 𝒞' := by
  rfl

/-! ### Canonical stack extraction over base cells -/

private theorem CAD.exists_stack_over {n : ℕ} (𝒞 : CAD (n + 1)) (C : Set (Fin n → ℝ)) :
    ∃ k : ℕ, ∃ θ : Fin k → C → ℝ,
      C ∈ 𝒞.project.cells →
        IsSnocSemialgebraicStack C θ ∧
        {E ∈ 𝒞.cells | Fin.init '' E = C} = snocStackCells C θ := by
  classical
  by_cases hC : C ∈ 𝒞.project.cells
  · obtain ⟨k, θ, hstack, hcells⟩ := (isCAD_succ_iff_exists_stack.1 𝒞.isCAD).2 C hC
    exact ⟨k, θ, fun _ ↦ ⟨hstack, hcells⟩⟩
  · exact ⟨0, Fin.elim0, fun h ↦ (hC h).elim⟩

/-- The canonical number of sections `u_I` of `𝒞` over a base cell `C ∈ 𝒞.project.cells`
(returning `0` if `C ∉ 𝒞.project.cells`). -/
noncomputable def CAD.stackCount {n : ℕ} (𝒞 : CAD (n + 1)) (C : Set (Fin n → ℝ)) : ℕ :=
  (𝒞.exists_stack_over C).choose

/-- The canonical strictly increasing continuous semialgebraic section functions
`ξ_{I:2} < … < ξ_{I:2u_I}` of `𝒞` over a base cell `C ∈ 𝒞.project.cells`. -/
noncomputable def CAD.stackFun {n : ℕ} (𝒞 : CAD (n + 1)) (C : Set (Fin n → ℝ)) :
    Fin (𝒞.stackCount C) → C → ℝ :=
  (𝒞.exists_stack_over C).choose_spec.choose

/-- Over any base cell `C ∈ 𝒞.project.cells`, `𝒞.stackFun C` forms a semialgebraic stack. -/
theorem CAD.isSnocSemialgebraicStack_stackFun {n : ℕ} (𝒞 : CAD (n + 1))
    {C : Set (Fin n → ℝ)} (hC : C ∈ 𝒞.project.cells) :
    IsSnocSemialgebraicStack C (𝒞.stackFun C) :=
  ((𝒞.exists_stack_over C).choose_spec.choose_spec hC).1

/-- Over any base cell `C ∈ 𝒞.project.cells`, the cells of `𝒞` projecting to `C` are precisely
`snocStackCells C (𝒞.stackFun C)`. -/
theorem CAD.cells_over_eq_snocStackCells {n : ℕ} (𝒞 : CAD (n + 1))
    {C : Set (Fin n → ℝ)} (hC : C ∈ 𝒞.project.cells) :
    {E ∈ 𝒞.cells | Fin.init '' E = C} = snocStackCells C (𝒞.stackFun C) :=
  ((𝒞.exists_stack_over C).choose_spec.choose_spec hC).2

/-- The `idx`-th cell (`0`-based, matching `1`-based `idx + 1`) of `𝒞` above base cell `C`. -/
noncomputable def CAD.stackCell {n : ℕ} (𝒞 : CAD (n + 1)) (C : Set (Fin n → ℝ))
    (idx : Fin (2 * 𝒞.stackCount C + 1)) : Set (Fin (n + 1) → ℝ) :=
  snocStackCell C (𝒞.stackFun C) idx

/-- Unfolding equality for `CAD.stackCell`. -/
theorem CAD.stackCell_eq_snocStackCell {n : ℕ} (𝒞 : CAD (n + 1)) (C : Set (Fin n → ℝ))
    (idx : Fin (2 * 𝒞.stackCount C + 1)) :
    𝒞.stackCell C idx = snocStackCell C (𝒞.stackFun C) idx := by
  rfl

/-- Every `𝒞.stackCell C idx` belongs to `𝒞.cells` when `C ∈ 𝒞.project.cells`. -/
theorem CAD.stackCell_mem {n : ℕ} (𝒞 : CAD (n + 1)) {C : Set (Fin n → ℝ)}
    (hC : C ∈ 𝒞.project.cells) (idx : Fin (2 * 𝒞.stackCount C + 1)) :
    𝒞.stackCell C idx ∈ 𝒞.cells := by
  have hmem : 𝒞.stackCell C idx ∈ snocStackCells C (𝒞.stackFun C) :=
    snocStackCell_mem C (𝒞.stackFun C) idx
  rw [← 𝒞.cells_over_eq_snocStackCells hC] at hmem
  exact hmem.1

/-- Every `𝒞.stackCell C idx` projects onto `C` when `C ∈ 𝒞.project.cells`. -/
theorem CAD.image_init_stackCell {n : ℕ} (𝒞 : CAD (n + 1)) {C : Set (Fin n → ℝ)}
    (hC : C ∈ 𝒞.project.cells) (idx : Fin (2 * 𝒞.stackCount C + 1)) :
    Fin.init '' 𝒞.stackCell C idx = C := by
  have hmem : 𝒞.stackCell C idx ∈ snocStackCells C (𝒞.stackFun C) :=
    snocStackCell_mem C (𝒞.stackFun C) idx
  rw [← 𝒞.cells_over_eq_snocStackCells hC] at hmem
  exact hmem.2

/-- Uniqueness of `stackCount` and `stackFun` when `𝒞`'s cells over `C` match an explicit stack. -/
theorem CAD.stackFun_unique {n k : ℕ} (𝒞 : CAD (n + 1)) {C : Set (Fin n → ℝ)}
    (hC : C ∈ 𝒞.project.cells) {θ : Fin k → C → ℝ}
    (hθ : ∀ x, StrictMono fun i ↦ θ i x)
    (hcells : {E ∈ 𝒞.cells | Fin.init '' E = C} = snocStackCells C θ) :
    ∃ h : 𝒞.stackCount C = k, ∀ (i : Fin (𝒞.stackCount C)) (x : C),
      𝒞.stackFun C i x = θ (i.cast h) x :=
  snocStack_unique (𝒞.project.isCAD.nonempty_of_mem hC)
    (𝒞.isSnocSemialgebraicStack_stackFun hC).strictMono hθ
    ((𝒞.cells_over_eq_snocStackCells hC).symm.trans hcells)

/-! ### Collins's common adapted CAD and common refinements (Remark `\ref{rem:Collins}`) -/

/-- **Remark `\ref{rem:Collins}` (Common adapted CAD)**: for any finite family of semialgebraic
subsets `S₁, …, Sₚ ⊆ ℝⁿ`, there exists a CAD simultaneously adapted to all of them. -/
theorem exists_common_adaptedCAD {n : ℕ} {ι : Type*} [Finite ι]
    (S : ι → Set (Fin n → ℝ)) (hS : ∀ i, TauCeti.IsSemialgebraic (S i)) :
    ∃ 𝒞 : CAD n, ∀ i, 𝒞.IsAdapted (S i) := by
  classical
  have := Fintype.ofFinite ι
  have hrev (i : ι) : TauCeti.IsSemialgebraic (revCoords '' S i) :=
    isSemialgebraic_image_revCoords_iff.2 (hS i)
  have hsign (i : ι) : ∃ (m : ℕ) (p : Fin m → MvPolynomial (Fin n) ℝ)
      (Φ : (Fin m → SignType) → Prop),
      revCoords '' S i = {x | Φ fun j ↦ SignType.sign (MvPolynomial.eval x (p j))} :=
    (hrev i).exists_eq_setOf_sign_eval
  choose m p Φ hΦ using hsign
  let F : Finset (MvPolynomial (Fin n) ℝ) :=
    Finset.univ.biUnion fun i ↦ Finset.univ.image (p i)
  obtain ⟨𝒟, h𝒟, h𝒟sign⟩ := TauCeti.exists_isCAD_signInvariant F
  have h𝒞isCAD : IsCAD n (Set.image revCoords '' 𝒟) := by
    unfold IsCAD
    rwa [image_image_revCoords_involutive]
  refine ⟨⟨Set.image revCoords '' 𝒟, h𝒞isCAD⟩, fun i ↦ ?_⟩
  rw [CAD.isAdapted_iff_subset_or_disjoint]
  rintro _ ⟨E, hE, rfl⟩
  have hsub_or_disj : E ⊆ revCoords '' S i ∨ Disjoint E (revCoords '' S i) := by
    rw [hΦ i]
    refine TauCeti.subset_or_disjoint_setOf_sign (f := fun j x ↦ MvPolynomial.eval x (p i j))
      (fun j ↦ h𝒟sign (p i j) ?_ E hE) (Φ i)
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  rcases hsub_or_disj with hsub | hdisj
  · left
    have h' := image_mono (f := revCoords) hsub
    rwa [image_revCoords_image_revCoords] at h'
  · right
    have h' := (disjoint_image_iff (revCoords_injective n)).2 hdisj
    rwa [image_revCoords_image_revCoords] at h'

/-- Every semialgebraic subset `S ⊆ ℝⁿ` admits at least one adapted CAD. -/
theorem exists_adaptedCAD {n : ℕ} {S : Set (Fin n → ℝ)} (hS : TauCeti.IsSemialgebraic S) :
    Nonempty (AdaptedCAD S) := by
  obtain ⟨𝒞, h𝒞⟩ := exists_common_adaptedCAD (fun _ : Unit ↦ S) (fun _ ↦ hS)
  exact ⟨⟨𝒞, h𝒞 ()⟩⟩

/-- Any two CADs adapted to `S` admit a common finer CAD adapted to `S`
(used in the proof of the confluence theorem at `main.tex:723`). -/
theorem exists_common_refinement {n : ℕ} {S : Set (Fin n → ℝ)} (𝒞₁ 𝒞₂ : AdaptedCAD S) :
    ∃ 𝒞 : AdaptedCAD S, 𝒞₁ ≤ 𝒞 ∧ 𝒞₂ ≤ 𝒞 := by
  classical
  have hfin : (𝒞₁.toCAD.cells ∪ 𝒞₂.toCAD.cells).Finite :=
    𝒞₁.toCAD.isCAD.finite.union 𝒞₂.toCAD.isCAD.finite
  have : Finite (𝒞₁.toCAD.cells ∪ 𝒞₂.toCAD.cells : Set (Set (Fin n → ℝ))) := hfin.to_subtype
  obtain ⟨𝒞, h𝒞⟩ := exists_common_adaptedCAD
    (fun E : (𝒞₁.toCAD.cells ∪ 𝒞₂.toCAD.cells : Set (Set (Fin n → ℝ))) ↦ E.1)
    (fun E ↦ by
      rcases E.2 with h1 | h2
      · exact 𝒞₁.toCAD.isCAD.isSemialgebraic h1
      · exact 𝒞₂.toCAD.isCAD.isSemialgebraic h2)
  have hle1 : 𝒞₁.toCAD ≤ 𝒞 := by
    intro C hC
    exact h𝒞 ⟨C, Or.inl hC⟩
  have hle2 : 𝒞₂.toCAD ≤ 𝒞 := by
    intro C hC
    exact h𝒞 ⟨C, Or.inr hC⟩
  exact ⟨⟨𝒞, 𝒞₁.adapted.of_le hle1⟩, hle1, hle2⟩

end Papers.arxiv_2411_13218
