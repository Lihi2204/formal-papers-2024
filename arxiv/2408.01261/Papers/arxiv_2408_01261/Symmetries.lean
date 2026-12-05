module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assaf Shani, "Generic dichotomy for
   homomorphisms for $E_0^\mathbb{N}$", arXiv:2408.01261, https://arxiv.org/abs/2408.01261v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.BorelHomomorphism
public import Mathlib.Topology.GDelta.Basic

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Symmetries of $E_0^{\mathbb{N}}$

This module formalizes Section 3.1 ("Symmetries of $E_0^{\mathbb{N}}$") of Assaf Shani's
*Generic dichotomy for homomorphisms for $E_0^{\mathbb{N}}$* (`arXiv:2408.01261v1`) in Lean
with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Product splitting and fiber slices**: `restrictOn`, `restrictCompl`, `spliceOn`,
   `spliceHomeomorph`, and `fiberSlice` on product spaces `Y → α` and `Y → X → Bool`.
2. **Dense open Vaught-transform lemma (Lemma 3.1, Part 1)**:
   `isOpen_and_dense_smul_mem_of_isOpen` proves that for an open set `D ⊆ Y → X → Bool` and
   `ζ : Y → X → Bool` whose finite-complement slices along `Descriptive.finSuppBitFlip X Y • ζ`
   are nonempty, `{g : Y → Descriptive.BitFlip X | g • ζ ∈ D}` is dense open.
3. **Repaired $G_\delta$ comeager Vaught-transform lemma (Lemma 3.1, Part 2)**:
   `mem_residual_smul_mem_of_isGδ`, `mem_residual_smul_mem_of_isGδ_subset`, and
   `mem_residual_smul_mem_of_isGδ_forall_mem_residual` prove comeagerness of
   `{g : Y → Descriptive.BitFlip X | g • ζ ∈ D}` when `D` is $G_\delta$ (or contains a $G_\delta$
   subset) with nonempty or comeager finite-complement slices.
4. **Errata counterexample (`README.md#formalization-notes`)**:
   `exists_borel_mem_residual_forall_fiberSlice_mem_residual_smul_mem_empty` exhibits an explicit
   Borel ($\boldsymbol{\Sigma}^0_3$) comeager set `D ⊆ ℕ → ℕ → Bool` and `ζ = 0` all of whose
   finite-complement slices along `finSuppBitFlip ℕ ℕ • ζ` are comeager and nonempty while
   `{g : ℕ → Descriptive.BitFlip ℕ | g • ζ ∈ D} = ∅ ∉ residual (ℕ → Descriptive.BitFlip ℕ)`.
-/

public section

namespace Papers.arxiv_2408_01261

open Filter Function Set Topology

/-! ### 1. Product splitting, restriction, splicing, and fiber slices -/

section ProductSplit

variable {Y α M : Type*}

/-- Restrict a function `z : Y → α` to a subset `Y₀ : Set Y`. -/
def restrictOn (Y₀ : Set Y) (z : Y → α) : Y₀ → α :=
  fun y ↦ z y.1

/-- Definitional equation for `restrictOn`. -/
lemma restrictOn_def (Y₀ : Set Y) (z : Y → α) :
    restrictOn Y₀ z = fun y ↦ z y.1 := by rfl

/-- Evaluation of `restrictOn` at a subtype point `y : Y₀`. -/
@[simp, grind =]
lemma restrictOn_apply (Y₀ : Set Y) (z : Y → α) (y : Y₀) :
    restrictOn Y₀ z y = z y.1 := by rfl

/-- Continuity of `restrictOn Y₀ : (Y → α) → (Y₀ → α)`. -/
@[fun_prop]
lemma continuous_restrictOn [TopologicalSpace α] (Y₀ : Set Y) :
    Continuous (restrictOn (α := α) Y₀) :=
  continuous_pi fun y ↦ continuous_apply y.1

/-- `restrictOn` commutes with pointwise scalar multiplication on `Y → α`. -/
@[simp]
lemma restrictOn_smul [SMul M α] (Y₀ : Set Y) (g : Y → M) (z : Y → α) :
    restrictOn Y₀ (g • z) = restrictOn Y₀ g • restrictOn Y₀ z := by rfl

/-- Restrict a function `z : Y → α` to the complement `{y : Y // y ∉ Y₀}`. -/
def restrictCompl (Y₀ : Set Y) (z : Y → α) : {y : Y // y ∉ Y₀} → α :=
  fun y ↦ z y.1

/-- Definitional equation for `restrictCompl`. -/
lemma restrictCompl_def (Y₀ : Set Y) (z : Y → α) :
    restrictCompl Y₀ z = fun y ↦ z y.1 := by rfl

/-- Evaluation of `restrictCompl` at a subtype point `y : {y : Y // y ∉ Y₀}`. -/
@[simp, grind =]
lemma restrictCompl_apply (Y₀ : Set Y) (z : Y → α) (y : {y : Y // y ∉ Y₀}) :
    restrictCompl Y₀ z y = z y.1 := by rfl

/-- Continuity of `restrictCompl Y₀ : (Y → α) → ({y : Y // y ∉ Y₀} → α)`. -/
@[fun_prop]
lemma continuous_restrictCompl [TopologicalSpace α] (Y₀ : Set Y) :
    Continuous (restrictCompl (α := α) Y₀) :=
  continuous_pi fun y ↦ continuous_apply y.1

/-- `restrictCompl` commutes with pointwise scalar multiplication on `Y → α`. -/
@[simp]
lemma restrictCompl_smul [SMul M α] (Y₀ : Set Y) (g : Y → M) (z : Y → α) :
    restrictCompl Y₀ (g • z) = restrictCompl Y₀ g • restrictCompl Y₀ z := by rfl

/-- Splice functions `a : Y₀ → α` and `b : {y : Y // y ∉ Y₀} → α` along `Y₀ : Set Y` into
a total function `Y → α`. -/
noncomputable def spliceOn (Y₀ : Set Y)
    (a : Y₀ → α) (b : {y : Y // y ∉ Y₀} → α) : Y → α :=
  fun y ↦
    let _ := Classical.propDecidable (y ∈ Y₀)
    if hy : y ∈ Y₀ then a ⟨y, hy⟩ else b ⟨y, hy⟩

/-- Definitional equation for `spliceOn`. -/
lemma spliceOn_def (Y₀ : Set Y) (a : Y₀ → α) (b : {y : Y // y ∉ Y₀} → α) :
    spliceOn Y₀ a b = fun y ↦
      let _ := Classical.propDecidable (y ∈ Y₀)
      if hy : y ∈ Y₀ then a ⟨y, hy⟩ else b ⟨y, hy⟩ := by rfl

/-- Evaluating `spliceOn Y₀ a b` at `y ∈ Y₀` returns `a ⟨y, hy⟩`. -/
@[simp, grind =]
lemma spliceOn_of_mem {Y₀ : Set Y}
    (a : Y₀ → α) (b : {y : Y // y ∉ Y₀} → α) {y : Y} (hy : y ∈ Y₀) :
    spliceOn Y₀ a b y = a ⟨y, hy⟩ := by
  rw [spliceOn_def]; dsimp only; split_ifs; rfl

/-- Evaluating `spliceOn Y₀ a b` at `y ∉ Y₀` returns `b ⟨y, hy⟩`. -/
@[simp, grind =]
lemma spliceOn_of_notMem {Y₀ : Set Y}
    (a : Y₀ → α) (b : {y : Y // y ∉ Y₀} → α) {y : Y} (hy : y ∉ Y₀) :
    spliceOn Y₀ a b y = b ⟨y, hy⟩ := by
  rw [spliceOn_def]; dsimp only; split_ifs; rfl

/-- Restricting `spliceOn Y₀ a b` to `Y₀` recovers `a`. -/
@[simp, grind =]
lemma restrictOn_spliceOn (Y₀ : Set Y)
    (a : Y₀ → α) (b : {y : Y // y ∉ Y₀} → α) :
    restrictOn Y₀ (spliceOn Y₀ a b) = a := by ext y; exact spliceOn_of_mem a b y.2

/-- Restricting `spliceOn Y₀ a b` to the complement of `Y₀` recovers `b`. -/
@[simp, grind =]
lemma restrictCompl_spliceOn (Y₀ : Set Y)
    (a : Y₀ → α) (b : {y : Y // y ∉ Y₀} → α) :
    restrictCompl Y₀ (spliceOn Y₀ a b) = b := by ext y; exact spliceOn_of_notMem a b y.2

/-- Splicing the restrictions of `z : Y → α` to `Y₀` and its complement recovers `z`. -/
@[simp, grind =]
lemma spliceOn_restrictOn_restrictCompl (Y₀ : Set Y) (z : Y → α) :
    spliceOn Y₀ (restrictOn Y₀ z) (restrictCompl Y₀ z) = z := by
  ext y; by_cases hy : y ∈ Y₀
  · exact spliceOn_of_mem _ _ hy
  · exact spliceOn_of_notMem _ _ hy

/-- Pointwise scalar multiplication distributes over `spliceOn`. -/
@[simp]
lemma spliceOn_smul [SMul M α] (Y₀ : Set Y)
    (g₁ : Y₀ → M) (g₂ : {y : Y // y ∉ Y₀} → M)
    (a : Y₀ → α) (b : {y : Y // y ∉ Y₀} → α) :
    spliceOn Y₀ g₁ g₂ • spliceOn Y₀ a b = spliceOn Y₀ (g₁ • a) (g₂ • b) := by
  ext y
  change spliceOn Y₀ g₁ g₂ y • spliceOn Y₀ a b y = spliceOn Y₀ (g₁ • a) (g₂ • b) y
  by_cases hy : y ∈ Y₀ <;> simp [hy]

/-- Continuity of `b ↦ spliceOn Y₀ a b` for fixed `a : Y₀ → α`. -/
@[fun_prop]
lemma continuous_spliceOn_right [TopologicalSpace α] (Y₀ : Set Y) (a : Y₀ → α) :
    Continuous (spliceOn Y₀ a) :=
  continuous_pi fun y ↦ by
    by_cases hy : y ∈ Y₀
    · simp only [spliceOn_of_mem _ _ hy]; exact continuous_const
    · simp only [spliceOn_of_notMem _ _ hy]; exact continuous_apply (⟨y, hy⟩ : {y : Y // y ∉ Y₀})

/-- Continuity of `a ↦ spliceOn Y₀ a b` for fixed `b : {y : Y // y ∉ Y₀} → α`. -/
@[fun_prop]
lemma continuous_spliceOn_left [TopologicalSpace α] (Y₀ : Set Y)
    (b : {y : Y // y ∉ Y₀} → α) :
    Continuous (fun a ↦ spliceOn Y₀ a b) :=
  continuous_pi fun y ↦ by
    by_cases hy : y ∈ Y₀
    · simp only [spliceOn_of_mem _ _ hy]; exact continuous_apply (⟨y, hy⟩ : Y₀)
    · simp only [spliceOn_of_notMem _ _ hy]; exact continuous_const

/-- Product-splitting homeomorphism `(Y₀ → α) × ({y : Y // y ∉ Y₀} → α) ≃ₜ (Y → α)`
determined by `spliceOn Y₀`. -/
noncomputable def spliceHomeomorph [TopologicalSpace α] (Y₀ : Set Y) :
    ((Y₀ → α) × ({y : Y // y ∉ Y₀} → α)) ≃ₜ (Y → α) where
  toFun p := spliceOn Y₀ p.1 p.2
  invFun z := (restrictOn Y₀ z, restrictCompl Y₀ z)
  left_inv p := Prod.ext (restrictOn_spliceOn Y₀ p.1 p.2) (restrictCompl_spliceOn Y₀ p.1 p.2)
  right_inv z := spliceOn_restrictOn_restrictCompl Y₀ z
  continuous_toFun := continuous_pi fun y ↦ by
    by_cases hy : y ∈ Y₀
    · simp only [spliceOn_of_mem _ _ hy]
      exact (continuous_apply (⟨y, hy⟩ : Y₀)).comp continuous_fst
    · simp only [spliceOn_of_notMem _ _ hy]
      exact (continuous_apply (⟨y, hy⟩ : {y : Y // y ∉ Y₀})).comp continuous_snd
  continuous_invFun := (continuous_restrictOn Y₀).prodMk (continuous_restrictCompl Y₀)

/-- Definitional equation for `spliceHomeomorph`. -/
lemma spliceHomeomorph_def [TopologicalSpace α] (Y₀ : Set Y) :
    (spliceHomeomorph (α := α) Y₀ :
      ((Y₀ → α) × ({y : Y // y ∉ Y₀} → α)) → (Y → α)) =
      fun p ↦ spliceOn Y₀ p.1 p.2 := by rfl

/-- Forward application formula for `spliceHomeomorph`. -/
@[simp, grind =]
lemma spliceHomeomorph_apply [TopologicalSpace α] (Y₀ : Set Y)
    (p : (Y₀ → α) × ({y : Y // y ∉ Y₀} → α)) :
    spliceHomeomorph Y₀ p = spliceOn Y₀ p.1 p.2 := by rfl

/-- Inverse application formula for `spliceHomeomorph`. -/
@[simp, grind =]
lemma spliceHomeomorph_symm_apply [TopologicalSpace α] (Y₀ : Set Y) (z : Y → α) :
    (spliceHomeomorph Y₀).symm z = (restrictOn Y₀ z, restrictCompl Y₀ z) := by rfl

/-- Fiber slice `fiberSlice D Y₀ a` in `{y : Y // y ∉ Y₀} → α` above `a : Y₀ → α`. -/
def fiberSlice (D : Set (Y → α)) (Y₀ : Set Y) (a : Y₀ → α) :
    Set ({y : Y // y ∉ Y₀} → α) :=
  {b | spliceOn Y₀ a b ∈ D}

/-- Definitional equation for `fiberSlice`. -/
lemma fiberSlice_def (D : Set (Y → α)) (Y₀ : Set Y) (a : Y₀ → α) :
    fiberSlice D Y₀ a = {b | spliceOn Y₀ a b ∈ D} := by rfl

/-- Membership characterization for `fiberSlice`. -/
@[simp, grind =]
lemma mem_fiberSlice_iff {D : Set (Y → α)} {Y₀ : Set Y} {a : Y₀ → α}
    {b : {y : Y // y ∉ Y₀} → α} :
    b ∈ fiberSlice D Y₀ a ↔ spliceOn Y₀ a b ∈ D := by rfl

/-- Every fiber slice of an open set `D` is open. -/
lemma isOpen_fiberSlice [TopologicalSpace α] {D : Set (Y → α)} (hD : IsOpen D)
    (Y₀ : Set Y) (a : Y₀ → α) : IsOpen (fiberSlice D Y₀ a) :=
  hD.preimage (continuous_spliceOn_right Y₀ a)

/-- Every fiber slice of a $G_\delta$ set `D` is $G_\delta$. -/
lemma isGδ_fiberSlice [TopologicalSpace α] {D : Set (Y → α)} (hD : IsGδ D)
    (Y₀ : Set Y) (a : Y₀ → α) : IsGδ (fiberSlice D Y₀ a) :=
  hD.preimage (continuous_spliceOn_right Y₀ a)

/-- Monotonicity of `fiberSlice` with respect to set inclusion. -/
lemma fiberSlice_mono {D₁ D₂ : Set (Y → α)} (h : D₁ ⊆ D₂) (Y₀ : Set Y) (a : Y₀ → α) :
    fiberSlice D₁ Y₀ a ⊆ fiberSlice D₂ Y₀ a := fun _ hb ↦ h hb

/-- `fiberSlice` distributes over intersections. -/
lemma fiberSlice_inter (D₁ D₂ : Set (Y → α)) (Y₀ : Set Y) (a : Y₀ → α) :
    fiberSlice (D₁ ∩ D₂) Y₀ a = fiberSlice D₁ Y₀ a ∩ fiberSlice D₂ Y₀ a := by rfl

/-- `fiberSlice` distributes over indexed intersections. -/
lemma fiberSlice_iInter {ι : Type*} (D : ι → Set (Y → α)) (Y₀ : Set Y) (a : Y₀ → α) :
    fiberSlice (⋂ i, D i) Y₀ a = ⋂ i, fiberSlice (D i) Y₀ a := by ext b; simp

/-- Extending a coordinate restriction to a superset preserves slice nonemptiness:
if `Y₀ ⊆ Y₁` and `fiberSlice D Y₁ (restrictOn Y₁ z)` is nonempty, then so is
`fiberSlice D Y₀ (restrictOn Y₀ z)`. -/
lemma nonempty_fiberSlice_of_subset {D : Set (Y → α)} {Y₀ Y₁ : Set Y}
    (hY : Y₀ ⊆ Y₁) (z : Y → α)
    (hne : (fiberSlice D Y₁ (restrictOn Y₁ z)).Nonempty) :
    (fiberSlice D Y₀ (restrictOn Y₀ z)).Nonempty := by
  classical
  obtain ⟨b₁, hb₁⟩ := hne
  refine ⟨fun y ↦ if hy : y.1 ∈ Y₁ then z y.1 else b₁ ⟨y.1, hy⟩, ?_⟩
  rw [mem_fiberSlice_iff] at hb₁ ⊢
  convert hb₁ using 1
  ext y
  by_cases hy₀ : y ∈ Y₀
  · have hy₁ : y ∈ Y₁ := hY hy₀
    rw [spliceOn_of_mem _ _ hy₀, spliceOn_of_mem _ _ hy₁]; rfl
  · by_cases hy₁ : y ∈ Y₁
    · rw [spliceOn_of_notMem _ _ hy₀, spliceOn_of_mem _ _ hy₁]; simp [hy₁]
    · rw [spliceOn_of_notMem _ _ hy₀, spliceOn_of_notMem _ _ hy₁]; simp [hy₁]

end ProductSplit

/-! ### 2. Lemma 3.1 (Part 1): Dense open Vaught-transform lemma -/

section OpenCase

variable {X Y : Type*}

/-- Continuity of the action map `g ↦ g • ζ` from `Y → Descriptive.BitFlip X` to
`Y → X → Bool`. -/
@[fun_prop]
lemma continuous_smul_const (ζ : Y → X → Bool) :
    Continuous (fun g : Y → Descriptive.BitFlip X ↦ g • ζ) :=
  continuous_id.smul continuous_const

/-- For any open set `D ⊆ Y → X → Bool` and `ζ : Y → X → Bool`, the Vaught-transform set
`{g : Y → Descriptive.BitFlip X | g • ζ ∈ D}` is open. -/
theorem isOpen_smul_mem_of_isOpen {D : Set (Y → X → Bool)} {ζ : Y → X → Bool}
    (hD : IsOpen D) :
    IsOpen {g : Y → Descriptive.BitFlip X | g • ζ ∈ D} :=
  hD.preimage (continuous_smul_const ζ)

/-- **Lemma 3.1 (Part 1, density).** If `D ⊆ Y → X → Bool` is open and every finite-complement
slice `fiberSlice D Y₀ (restrictOn Y₀ (γ.1 • ζ))` (`Y₀` finite, `γ ∈ finSuppBitFlip X Y`) is
nonempty, then `{g : Y → Descriptive.BitFlip X | g • ζ ∈ D}` is dense in
`Y → Descriptive.BitFlip X`. -/
theorem dense_smul_mem_of_isOpen {D : Set (Y → X → Bool)} {ζ : Y → X → Bool}
    (hD : IsOpen D)
    (hslice : ∀ (Y₀ : Set Y), Y₀.Finite → ∀ γ : Descriptive.finSuppBitFlip X Y,
      (fiberSlice D Y₀ (restrictOn Y₀ (γ.1 • ζ))).Nonempty) :
    Dense {g : Y → Descriptive.BitFlip X | g • ζ ∈ D} := by
  classical
  refine dense_iff_inter_open.mpr fun U hUo ⟨g₀, hg₀⟩ ↦ ?_
  obtain ⟨J, W, hJW, hWU⟩ := isOpen_pi_iff.mp hUo g₀ hg₀
  let Y₀ : Set Y := (J : Set Y)
  have hY₀ : Y₀.Finite := J.finite_toSet
  let γ₀ : Y → Descriptive.BitFlip X := fun y ↦ if y ∈ Y₀ then g₀ y else 1
  have hγ₀_mem : γ₀ ∈ Descriptive.finSuppBitFlip X Y :=
    (Descriptive.mem_finSuppBitFlip_iff).mpr <| hY₀.subset fun y hy ↦ by
      by_contra hy₀
      exact hy (ite_eq_right_iff.mpr fun _ ↦ False.elim (hy₀ ‹_›))
  let γ : Descriptive.finSuppBitFlip X Y := ⟨γ₀, hγ₀_mem⟩
  obtain ⟨b, hb⟩ := hslice Y₀ hY₀ γ
  have hslice_open : IsOpen (fiberSlice D Y₀ (restrictOn Y₀ (γ.1 • ζ))) :=
    isOpen_fiberSlice hD Y₀ (restrictOn Y₀ (γ.1 • ζ))
  obtain ⟨w, hw_slice, hw_orb⟩ :=
    (Descriptive.dense_orbit_finSuppBitFlip (X := X) (Y := {y : Y // y ∉ Y₀})
      (restrictCompl Y₀ ζ)).inter_open_nonempty _ hslice_open ⟨b, hb⟩
  obtain ⟨δ, rfl⟩ := hw_orb
  let g : Y → Descriptive.BitFlip X := spliceOn Y₀ (restrictOn Y₀ γ.1) δ.1
  have hgU : g ∈ U := hWU fun y hyJ ↦ by
    have hy₀ : y ∈ Y₀ := Finset.mem_coe.mpr hyJ
    have hgy : g y = g₀ y := by
      simp only [g, spliceOn_of_mem _ _ hy₀, restrictOn_apply, γ, γ₀, ite_eq_left_iff]
      exact fun hnot ↦ False.elim (hnot hy₀)
    simpa only [hgy] using (hJW y hyJ).2
  have hgD : g • ζ ∈ D := by
    have hsmul : g • ζ =
        spliceOn Y₀ (restrictOn Y₀ (γ.1 • ζ)) (δ.1 • restrictCompl Y₀ ζ) := by
      calc
        g • ζ = spliceOn Y₀ (restrictOn Y₀ γ.1) δ.1 •
            spliceOn Y₀ (restrictOn Y₀ ζ) (restrictCompl Y₀ ζ) := by
          rw [spliceOn_restrictOn_restrictCompl]
        _ = spliceOn Y₀ (restrictOn Y₀ γ.1 • restrictOn Y₀ ζ)
            (δ.1 • restrictCompl Y₀ ζ) := spliceOn_smul Y₀ _ _ _ _
        _ = spliceOn Y₀ (restrictOn Y₀ (γ.1 • ζ)) (δ.1 • restrictCompl Y₀ ζ) := by
          rw [restrictOn_smul]
    rw [hsmul]
    exact (mem_fiberSlice_iff).mp hw_slice
  exact ⟨g, hgU, hgD⟩

/-- **Lemma 3.1 (Part 1, dense open case).** For an open set `D ⊆ Y → X → Bool` and
`ζ : Y → X → Bool`, if every finite-complement slice
`fiberSlice D Y₀ (restrictOn Y₀ (γ.1 • ζ))` is nonempty for all finite `Y₀ : Set Y` and
`γ : Descriptive.finSuppBitFlip X Y`, then `{g : Y → Descriptive.BitFlip X | g • ζ ∈ D}` is
open and dense in `Y → Descriptive.BitFlip X`. -/
theorem isOpen_and_dense_smul_mem_of_isOpen {D : Set (Y → X → Bool)} {ζ : Y → X → Bool}
    (hD : IsOpen D)
    (hslice : ∀ (Y₀ : Set Y), Y₀.Finite → ∀ γ : Descriptive.finSuppBitFlip X Y,
      (fiberSlice D Y₀ (restrictOn Y₀ (γ.1 • ζ))).Nonempty) :
    IsOpen {g : Y → Descriptive.BitFlip X | g • ζ ∈ D} ∧
      Dense {g : Y → Descriptive.BitFlip X | g • ζ ∈ D} :=
  ⟨isOpen_smul_mem_of_isOpen hD, dense_smul_mem_of_isOpen hD hslice⟩

/-- Nonemptiness of all finite-complement slices along `finSuppBitFlip X Y • ζ` already implies
that `D ⊆ Y → X → Bool` is dense (explaining why `Dense D` is redundant in Lemma 3.1). -/
theorem dense_of_forall_fiberSlice_nonempty {D : Set (Y → X → Bool)} {ζ : Y → X → Bool}
    (hslice : ∀ (Y₀ : Set Y), Y₀.Finite → ∀ γ : Descriptive.finSuppBitFlip X Y,
      (fiberSlice D Y₀ (restrictOn Y₀ (γ.1 • ζ))).Nonempty) :
    Dense D := by
  refine dense_iff_inter_open.mpr fun U hUo ⟨u, hu⟩ ↦ ?_
  obtain ⟨J, W, hJW, hWU⟩ := isOpen_pi_iff.mp hUo u hu
  have hU₀o : IsOpen ((J : Set Y).pi W) := isOpen_set_pi J.finite_toSet fun y hy ↦ (hJW y hy).1
  have hu₀ : u ∈ (J : Set Y).pi W := fun y hy ↦ (hJW y hy).2
  obtain ⟨_, hvU, γ, rfl⟩ :=
    (Descriptive.dense_orbit_finSuppBitFlip (X := X) (Y := Y) ζ).inter_open_nonempty
      ((J : Set Y).pi W) hU₀o ⟨u, hu₀⟩
  obtain ⟨b, hb⟩ := hslice (J : Set Y) J.finite_toSet γ
  refine ⟨spliceOn (J : Set Y) (restrictOn (J : Set Y) (γ.1 • ζ)) b, hWU fun y hy ↦ ?_, hb⟩
  have hyJ : y ∈ (J : Set Y) := Finset.mem_coe.mpr hy
  rw [spliceOn_of_mem _ _ hyJ, restrictOn_apply]
  exact hvU y hy

/-- Open case of Lemma 3.1 as a `residual` membership statement. -/
theorem mem_residual_smul_mem_of_isOpen {D : Set (Y → X → Bool)} {ζ : Y → X → Bool}
    (hD : IsOpen D)
    (hslice : ∀ (Y₀ : Set Y), Y₀.Finite → ∀ γ : Descriptive.finSuppBitFlip X Y,
      (fiberSlice D Y₀ (restrictOn Y₀ (γ.1 • ζ))).Nonempty) :
    {g : Y → Descriptive.BitFlip X | g • ζ ∈ D} ∈ residual (Y → Descriptive.BitFlip X) :=
  residual_of_dense_open (isOpen_smul_mem_of_isOpen hD) (dense_smul_mem_of_isOpen hD hslice)

end OpenCase

/-! ### 3. Lemma 3.1 (Part 2): Repaired $G_\delta$ comeager Vaught-transform lemma -/

section GDeltaCase

variable {X Y : Type*}

/-- **Lemma 3.1 (Part 2, repaired $G_\delta$ case).** If `D ⊆ Y → X → Bool` is $G_\delta$ and
every finite-complement slice `fiberSlice D Y₀ (restrictOn Y₀ (γ.1 • ζ))` (`Y₀` finite,
`γ : Descriptive.finSuppBitFlip X Y`) is nonempty, then
`{g : Y → Descriptive.BitFlip X | g • ζ ∈ D}` is comeager in `Y → Descriptive.BitFlip X`. -/
theorem mem_residual_smul_mem_of_isGδ {D : Set (Y → X → Bool)} {ζ : Y → X → Bool}
    (hD : IsGδ D)
    (hslice : ∀ (Y₀ : Set Y), Y₀.Finite → ∀ γ : Descriptive.finSuppBitFlip X Y,
      (fiberSlice D Y₀ (restrictOn Y₀ (γ.1 • ζ))).Nonempty) :
    {g : Y → Descriptive.BitFlip X | g • ζ ∈ D} ∈ residual (Y → Descriptive.BitFlip X) := by
  obtain ⟨U, hUo, rfl⟩ := hD.eq_iInter_nat
  have heq : {g : Y → Descriptive.BitFlip X | g • ζ ∈ ⋂ n, U n} =
      ⋂ n : ℕ, {g : Y → Descriptive.BitFlip X | g • ζ ∈ U n} := by
    ext g
    simp
  rw [heq]
  refine countable_iInter_mem.mpr fun n ↦ mem_residual_smul_mem_of_isOpen (hUo n) ?_
  exact fun Y₀ hY₀ γ ↦ (hslice Y₀ hY₀ γ).mono (fiberSlice_mono (iInter_subset U n) Y₀ _)

/-- **Lemma 3.1 (Part 2, subset $G_\delta$ variant).** If `D' ⊆ D` is $G_\delta$ and every
finite-complement slice of `D'` along `finSuppBitFlip X Y • ζ` is nonempty, then
`{g : Y → Descriptive.BitFlip X | g • ζ ∈ D}` is comeager in `Y → Descriptive.BitFlip X`. -/
theorem mem_residual_smul_mem_of_isGδ_subset {D D' : Set (Y → X → Bool)} {ζ : Y → X → Bool}
    (hsub : D' ⊆ D) (hD' : IsGδ D')
    (hslice : ∀ (Y₀ : Set Y), Y₀.Finite → ∀ γ : Descriptive.finSuppBitFlip X Y,
      (fiberSlice D' Y₀ (restrictOn Y₀ (γ.1 • ζ))).Nonempty) :
    {g : Y → Descriptive.BitFlip X | g • ζ ∈ D} ∈ residual (Y → Descriptive.BitFlip X) :=
  mem_of_superset (mem_residual_smul_mem_of_isGδ hD' hslice) fun _ hg ↦ hsub hg

/-- **Lemma 3.1 (Part 2, slice-comeager $G_\delta$ variant).** If `D ⊆ Y → X → Bool` is $G_\delta$
and every finite-complement slice `fiberSlice D Y₀ (restrictOn Y₀ (γ.1 • ζ))` is comeager in
`{y : Y // y ∉ Y₀} → X → Bool`, then `{g : Y → Descriptive.BitFlip X | g • ζ ∈ D}` is comeager
in `Y → Descriptive.BitFlip X`. -/
theorem mem_residual_smul_mem_of_isGδ_forall_mem_residual
    {D : Set (Y → X → Bool)} {ζ : Y → X → Bool} (hD : IsGδ D)
    (hslice : ∀ (Y₀ : Set Y), Y₀.Finite → ∀ γ : Descriptive.finSuppBitFlip X Y,
      fiberSlice D Y₀ (restrictOn Y₀ (γ.1 • ζ)) ∈
        residual ({y : Y // y ∉ Y₀} → X → Bool)) :
    {g : Y → Descriptive.BitFlip X | g • ζ ∈ D} ∈ residual (Y → Descriptive.BitFlip X) :=
  mem_residual_smul_mem_of_isGδ hD fun Y₀ hY₀ γ ↦ by
    have : Nonempty ({y : Y // y ∉ Y₀} → X → Bool) := ⟨fun _ _ ↦ false⟩
    exact (dense_of_mem_residual (hslice Y₀ hY₀ γ)).nonempty

/-- **Lemma 3.1 (Part 2, subset + slice-comeager $G_\delta$ variant).** Combines inclusion
`D' ⊆ D` with slice-comeagerness on the $G_\delta$ subset `D'`. -/
theorem mem_residual_smul_mem_of_isGδ_subset_forall_mem_residual
    {D D' : Set (Y → X → Bool)} {ζ : Y → X → Bool} (hsub : D' ⊆ D) (hD' : IsGδ D')
    (hslice : ∀ (Y₀ : Set Y), Y₀.Finite → ∀ γ : Descriptive.finSuppBitFlip X Y,
      fiberSlice D' Y₀ (restrictOn Y₀ (γ.1 • ζ)) ∈
        residual ({y : Y // y ∉ Y₀} → X → Bool)) :
    {g : Y → Descriptive.BitFlip X | g • ζ ∈ D} ∈ residual (Y → Descriptive.BitFlip X) :=
  mem_of_superset (mem_residual_smul_mem_of_isGδ_forall_mem_residual hD' hslice)
    fun _ hg ↦ hsub hg

/-- Existence of a symmetry `g : Y → Descriptive.BitFlip X` sending `ζ` into a $G_\delta$ set
`D` with nonempty finite-complement slices when `X` and `Y` are countable. -/
theorem exists_smul_mem_of_isGδ [Countable X] [Countable Y]
    {D : Set (Y → X → Bool)} {ζ : Y → X → Bool} (hD : IsGδ D)
    (hslice : ∀ (Y₀ : Set Y), Y₀.Finite → ∀ γ : Descriptive.finSuppBitFlip X Y,
      (fiberSlice D Y₀ (restrictOn Y₀ (γ.1 • ζ))).Nonempty) :
    ∃ g : Y → Descriptive.BitFlip X, g • ζ ∈ D := by
  have : PolishSpace (Y → Descriptive.BitFlip X) := Descriptive.polishSpace_pi_bitFlip X Y
  exact (dense_of_mem_residual (mem_residual_smul_mem_of_isGδ hD hslice)).nonempty

end GDeltaCase

/-! ### 4. Errata counterexample for the un-repaired comeager statement -/

section Counterexample

private lemma residual_forall_not_eZero_const_false (Y' : Type*) [Countable Y'] :
    {b : Y' → ℕ → Bool | ∀ y : Y', ¬ TauCeti.eZero (b y) (fun _ ↦ false)} ∈
      residual (Y' → ℕ → Bool) := by
  classical
  let U : Y' → ℕ → Set (Y' → ℕ → Bool) :=
    fun y N ↦ {b : Y' → ℕ → Bool | ∃ n ≥ N, b y n = true}
  have heq : {b : Y' → ℕ → Bool | ∀ y : Y', ¬ TauCeti.eZero (b y) (fun _ ↦ false)} =
      ⋂ (y : Y') (N : ℕ), U y N := by
    ext b
    simp only [mem_ofPred_eq, mem_iInter, U]
    constructor
    · intro h y N
      by_contra! hfalse
      apply h y
      refine TauCeti.eZero_iff.mpr (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      cases hval : b y n
      · rfl
      · exact False.elim (hfalse n hn hval)
    · intro h y hez
      obtain ⟨N, hN⟩ := eventually_atTop.mp (TauCeti.eZero_iff.mp hez)
      obtain ⟨n, hn, htrue⟩ := h y N
      have hfalse := hN n hn
      rw [htrue] at hfalse
      cases hfalse
  rw [heq]
  refine countable_iInter_mem.mpr fun y ↦ countable_iInter_mem.mpr fun N ↦
    residual_of_dense_open ?_ ?_
  · have hU_eq : U y N = ⋃ (n : ℕ) (_ : N ≤ n),
        (fun b : Y' → ℕ → Bool ↦ b y n) ⁻¹' {true} := by
      ext b
      simp [U]
    rw [hU_eq]
    refine isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦ (isOpen_discrete _).preimage ?_
    exact (continuous_apply n).comp (continuous_apply y)
  · refine dense_iff_inter_open.mpr fun V hVo ⟨b₀, hb₀⟩ ↦ ?_
    obtain ⟨J, W, hJW, hWU⟩ := isOpen_pi_iff.mp hVo b₀ hb₀
    by_cases hy : y ∈ J
    · obtain ⟨I, O, hO, hOW⟩ := isOpen_pi_iff.mp (hJW y hy).1 (b₀ y) (hJW y hy).2
      let m : ℕ := max N (I.sup id + 1)
      let b₁ : Y' → ℕ → Bool := fun y' n ↦ if y' = y ∧ n = m then true else b₀ y' n
      have hb₁U : b₁ ∈ U y N := ⟨m, le_max_left _ _, by simp [b₁]⟩
      have hb₁V : b₁ ∈ V := hWU fun y' hy' ↦ by
        by_cases hy'y : y' = y
        · subst hy'y
          refine hOW fun n hn ↦ ?_
          have hnm : n ≠ m := fun hne ↦ by
            have hle : n ≤ I.sup id := Finset.le_sup (f := id) hn
            have hlt : I.sup id < m := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
            omega
          have hbeq : b₁ y' n = b₀ y' n :=
            ite_eq_right_iff.mpr fun hpair ↦ False.elim (hnm hpair.2)
          rw [hbeq]
          exact (hO n hn).2
        · have hbeq : b₁ y' = b₀ y' :=
            funext fun n ↦ ite_eq_right_iff.mpr fun hpair ↦ False.elim (hy'y hpair.1)
          rw [hbeq]
          exact (hJW y' hy').2
      exact ⟨b₁, hb₁V, hb₁U⟩
    · let b₁ : Y' → ℕ → Bool := fun y' n ↦ if y' = y ∧ n = N then true else b₀ y' n
      have hb₁U : b₁ ∈ U y N := ⟨N, le_rfl, by simp [b₁]⟩
      have hb₁V : b₁ ∈ V := hWU fun y' hy' ↦ by
        have hy'y : y' ≠ y := fun hne ↦ hy (hne ▸ hy')
        have hbeq : b₁ y' = b₀ y' :=
          funext fun n ↦ ite_eq_right_iff.mpr fun hpair ↦ False.elim (hy'y hpair.1)
        rw [hbeq]
        exact (hJW y' hy').2
      exact ⟨b₁, hb₁V, hb₁U⟩

/-- **Compiling errata counterexample for Lemma 3.1 Part 2 (`README.md#formalization-notes`).**
On `X = ℕ`, `Y = ℕ`, with `ζ := fun _ _ ↦ false` and
`D := {z : ℕ → ℕ → Bool | ∃ N : ℕ, ∀ y ≥ N, ¬ TauCeti.eZero (z y) (fun _ ↦ false)}`,
`D` is Borel and comeager in `ℕ → ℕ → Bool` and every finite-complement slice
`fiberSlice D Y₀ (restrictOn Y₀ (γ.1 • ζ))` is comeager and nonempty, yet
`{g : ℕ → Descriptive.BitFlip ℕ | g • ζ ∈ D} = ∅ ∉ residual (ℕ → Descriptive.BitFlip ℕ)`. -/
theorem exists_borel_mem_residual_forall_fiberSlice_mem_residual_smul_mem_empty :
    ∃ (D : Set (ℕ → ℕ → Bool)) (ζ : ℕ → ℕ → Bool),
      MeasurableSet D ∧
      D ∈ residual (ℕ → ℕ → Bool) ∧
      (∀ (Y₀ : Set ℕ), Y₀.Finite → ∀ γ : Descriptive.finSuppBitFlip ℕ ℕ,
        fiberSlice D Y₀ (restrictOn Y₀ (γ.1 • ζ)) ∈
          residual ({y : ℕ // y ∉ Y₀} → ℕ → Bool) ∧
        (fiberSlice D Y₀ (restrictOn Y₀ (γ.1 • ζ))).Nonempty) ∧
      {g : ℕ → Descriptive.BitFlip ℕ | g • ζ ∈ D} = ∅ ∧
      (∅ : Set (ℕ → Descriptive.BitFlip ℕ)) ∉ residual (ℕ → Descriptive.BitFlip ℕ) := by
  let ζ : ℕ → ℕ → Bool := fun _ _ ↦ false
  let D : Set (ℕ → ℕ → Bool) :=
    {z : ℕ → ℕ → Bool | ∃ N : ℕ, ∀ y ≥ N, ¬ TauCeti.eZero (z y) (fun _ ↦ false)}
  refine ⟨D, ζ, ?_, ?_, ?_, ?_, ?_⟩
  · have hD_eq : D = ⋃ N : ℕ, ⋂ (y : ℕ) (_ : N ≤ y),
        (fun z : ℕ → ℕ → Bool ↦ z y) ⁻¹'
          {w : ℕ → Bool | TauCeti.eZero w (fun _ ↦ false)}ᶜ := by
      ext z
      simp [D]
    rw [hD_eq]
    refine MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun y ↦
      MeasurableSet.iInter fun _ ↦ ?_
    have heZ : MeasurableSet {w : ℕ → Bool | TauCeti.eZero w (fun _ ↦ false)} :=
      TauCeti.measurableSet_eZero.preimage (measurable_id.prodMk measurable_const)
    exact heZ.compl.preimage (measurable_pi_apply y)
  · refine mem_of_superset (residual_forall_not_eZero_const_false ℕ) fun z hz ↦ ?_
    exact ⟨0, fun y _ ↦ hz y⟩
  · intro Y₀ hY₀ γ
    let N₀ : ℕ := hY₀.toFinset.sup id + 1
    have hsub : {b : {y : ℕ // y ∉ Y₀} → ℕ → Bool |
          ∀ y : {y : ℕ // y ∉ Y₀}, ¬ TauCeti.eZero (b y) (fun _ ↦ false)} ⊆
        fiberSlice D Y₀ (restrictOn Y₀ (γ.1 • ζ)) := fun b hb ↦ by
      rw [mem_fiberSlice_iff]
      refine ⟨N₀, fun y hy ↦ ?_⟩
      have hy_not : y ∉ Y₀ := fun hy₀ ↦ by
        have hle : y ≤ hY₀.toFinset.sup id := Finset.le_sup (f := id) (hY₀.mem_toFinset.mpr hy₀)
        omega
      rw [spliceOn_of_notMem _ _ hy_not]
      exact hb ⟨y, hy_not⟩
    have hres : fiberSlice D Y₀ (restrictOn Y₀ (γ.1 • ζ)) ∈
        residual ({y : ℕ // y ∉ Y₀} → ℕ → Bool) :=
      mem_of_superset (residual_forall_not_eZero_const_false {y : ℕ // y ∉ Y₀}) hsub
    have : Nonempty ({y : ℕ // y ∉ Y₀} → ℕ → Bool) := ⟨fun _ _ ↦ false⟩
    exact ⟨hres, (dense_of_mem_residual hres).nonempty⟩
  · ext g
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨N, hN⟩
    have horb : (MulAction.orbitRel (Descriptive.BitFlip ℕ) (ℕ → Bool))
        (g N • (fun _ ↦ false)) (fun _ ↦ false) :=
      MulAction.mem_orbit (fun _ ↦ false) (g N)
    rw [Descriptive.orbitRel_bitFlip_nat_eq_eZero] at horb
    exact hN N le_rfl horb
  · intro h_empty
    have : PolishSpace (ℕ → Descriptive.BitFlip ℕ) := Descriptive.polishSpace_pi_bitFlip ℕ ℕ
    have hne : (∅ : Set (ℕ → Descriptive.BitFlip ℕ)).Nonempty :=
      (dense_of_mem_residual h_empty).nonempty
    exact notMem_empty _ hne.some_mem

end Counterexample

end Papers.arxiv_2408_01261
