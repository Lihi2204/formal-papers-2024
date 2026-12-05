module
/- Source paper attribution (adapted work): "The distilled Vietoris Rips filtration for
   persistent homology and a new memory efficient algorithm" by Musashi Ayrton Koyama, Vanessa
   Robins, Katharine Turner (2024), https://arxiv.org/abs/2412.07805.
   Copyright (c) 2024 The Authors. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/).
   Modifications: adapted into Lean 4 formal statements and proofs; provided without
   warranties, and no endorsement by the original authors is implied. See
   Papers/arxiv_2412_07805/README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2412_07805.VietorisRips

/-!
# Section 2.4: Lunes, Lune Functions, Reduced Vietoris-Rips Filtrations, and Homology Equivalence

This module formalizes Subsection 2.4 (`Reduced Vietoris-Rips Filtrations`, lines 457–520 of
`arxiv_copy.tex`):
- Definition 2.36 (`lune`, `notMem_of_mem_lune`, `simplexDiam_insert_eq_of_mem_lune`),
- Definition 2.37 (`luneGraph`, `luneConnectedComponentsCount`),
- Definition 2.38 (`IsLuneFunction`, canonical `luneFunction`),
- Definition 2.39 (`reducedVietorisRipsComplex`),
- Definition 2.40 (`reducedVietorisRipsFiltration`),
- Theorem 2.41 (`reducedVietorisRips_persistentHomology_iso`), proved from first principles.
-/

@[expose] public section

namespace Papers.arxiv_2412_07805

open Finset

/-- **Definition 2.36** (`Lune`, `arxiv_copy.tex` lines 460–467):
For a simplex `σ = ⟨y_0 ... y_p⟩`, `lune(σ)` is the set of points `x ∈ X` such that
`⟨x y_0 ... ŷ_i ... y_p⟩ < σ` for every `y_i ∈ σ`. -/
noncomputable def lune {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (σ : Finset X) : Finset X := by
  classical
  exact Finset.univ.filter fun x => ∀ y ∈ σ, simplexLT ψ (insert x (σ.erase y)) σ

@[simp]
theorem mem_lune_iff {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) {σ : Finset X} {x : X} :
    x ∈ lune ψ σ ↔ ∀ y ∈ σ, simplexLT ψ (insert x (σ.erase y)) σ := by
  unfold lune
  simp

/-- No vertex of a nonempty simplex `σ` can belong to `lune(σ)`. -/
theorem notMem_of_mem_lune {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) {σ : Finset X} {x : X} (hx : x ∈ lune ψ σ) :
    x ∉ σ := by
  intro hxσ
  have hlt := (mem_lune_iff ψ).mp hx x hxσ
  rw [Finset.insert_erase hxσ] at hlt
  exact simplexLT_irrefl ψ ⟨x, hxσ⟩ hlt

/-- For any simplex `σ` of dimension `q ≥ 1` (`2 ≤ σ.card`) and any `x ∈ lune(σ)`, adjoining `x`
preserves the diameter: `diam(insert x σ) = diam(σ)`. -/
theorem simplexDiam_insert_eq_of_mem_lune {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) {σ : Finset X}
    (hcard : 2 ≤ σ.card) {x : X} (hx : x ∈ lune ψ σ) :
    simplexDiam (insert x σ) = simplexDiam σ := by
  apply le_antisymm
  · rw [simplexDiam_le_iff (simplexDiam_nonneg σ)]
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | haσ
    · rcases Finset.mem_insert.mp hb with rfl | hbσ
      · rw [dist_self]
        exact simplexDiam_nonneg σ
      · have hcard_er : 0 < (σ.erase b).card := by
          rw [Finset.card_erase_of_mem hbσ]
          omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard_er
        have hy_ne : y ≠ b := (Finset.mem_erase.mp hy).1
        have hyσ : y ∈ σ := (Finset.mem_erase.mp hy).2
        have hb_mem : b ∈ insert a (σ.erase y) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hy_ne.symm, hbσ⟩)
        have ha_mem : a ∈ insert a (σ.erase y) := Finset.mem_insert_self a _
        exact le_trans (dist_le_simplexDiam_of_mem ha_mem hb_mem)
          (simplexDiam_le_of_simplexLT ψ ((mem_lune_iff ψ).mp hx y hyσ))
    · rcases Finset.mem_insert.mp hb with rfl | hbσ
      · rw [dist_comm]
        have hcard_er : 0 < (σ.erase a).card := by
          rw [Finset.card_erase_of_mem haσ]
          omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard_er
        have hy_ne : y ≠ a := (Finset.mem_erase.mp hy).1
        have hyσ : y ∈ σ := (Finset.mem_erase.mp hy).2
        have ha_mem : a ∈ insert b (σ.erase y) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hy_ne.symm, haσ⟩)
        have hb_mem : b ∈ insert b (σ.erase y) := Finset.mem_insert_self b _
        exact le_trans (dist_le_simplexDiam_of_mem hb_mem ha_mem)
          (simplexDiam_le_of_simplexLT ψ ((mem_lune_iff ψ).mp hx y hyσ))
      · exact dist_le_simplexDiam_of_mem haσ hbσ
  · exact simplexDiam_mono (Finset.subset_insert x σ)

/-- **Definition 2.37** (`Graph on lune(σ)`,
`arxiv_copy.tex` lines 471–475):
Two distinct points `p, w ∈ lune(σ)` are joined by an edge if
`⟨p w y_0 ... ŷ_i ... ŷ_j ... y_q⟩ < σ` for every pair of distinct vertices `y_i ≠ y_j` of `σ`. -/
def luneGraph {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (σ : Finset X) :
    SimpleGraph ↥(lune ψ σ) where
  Adj p w :=
    p ≠ w ∧ ∀ y₁ ∈ σ, ∀ y₂ ∈ σ, y₁ ≠ y₂ →
      simplexLT ψ (insert p.1 (insert w.1 ((σ.erase y₁).erase y₂))) σ
  symm := ⟨fun p w h => by
    refine ⟨h.1.symm, fun y₁ hy₁ y₂ hy₂ hne => ?_⟩
    rw [Finset.insert_comm]
    exact h.2 y₁ hy₁ y₂ hy₂ hne⟩
  loopless := ⟨fun p h => h.1 rfl⟩

/-- Finite connected components instance for `luneGraph ψ σ`. -/
noncomputable scoped instance instFintypeLuneConnectedComponent
    {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (σ : Finset X) :
    Fintype (luneGraph ψ σ).ConnectedComponent := by
  have hfin : Finite (luneGraph ψ σ).ConnectedComponent :=
    Finite.of_surjective (luneGraph ψ σ).connectedComponentMk Quot.exists_rep
  exact Fintype.ofFinite (luneGraph ψ σ).ConnectedComponent

/-- **Definition 2.37** (`Connected components of a lune`, `arxiv_copy.tex` lines 473–474):
Number of connected components `c_σ` of `luneGraph ψ σ`. -/
noncomputable def luneConnectedComponentsCount {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (σ : Finset X) : ℕ :=
  Fintype.card (luneGraph ψ σ).ConnectedComponent

/-- Earliest point (with respect to `0`-simplex filtration order `ψ`) inside a connected component
`C` of `luneGraph ψ σ`. -/
noncomputable def componentEarliestPoint {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (σ : Finset X)
    (C : (luneGraph ψ σ).ConnectedComponent) : ↥(lune ψ σ) := by
  classical
  let members : Finset ↥(lune ψ σ) :=
    Finset.univ.filter fun u => (luneGraph ψ σ).connectedComponentMk u = C
  have hne : members.Nonempty := by
    rcases Quot.exists_rep C with ⟨u, rfl⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩
  let labels : Finset (Fin (Fintype.card X)) := members.image fun u => ψ u.1
  let minLabel : Fin (Fintype.card X) := labels.min' (hne.image _)
  have hmem_min : minLabel ∈ labels := Finset.min'_mem labels (hne.image _)
  have hex : ∃ u ∈ members, ψ u.1 = minLabel := Finset.mem_image.mp hmem_min
  exact ⟨ψ.symm minLabel, by
    obtain ⟨u, _, hu_eq⟩ := hex
    have hval : ψ.symm minLabel = u.1 := by
      rw [← hu_eq, ψ.symm_apply_apply]
    rw [hval]
    exact u.2⟩

theorem componentEarliestPoint_mk {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (σ : Finset X)
    (C : (luneGraph ψ σ).ConnectedComponent) :
    (luneGraph ψ σ).connectedComponentMk (componentEarliestPoint ψ σ C) = C := by
  classical
  unfold componentEarliestPoint
  let members : Finset ↥(lune ψ σ) :=
    Finset.univ.filter fun u => (luneGraph ψ σ).connectedComponentMk u = C
  have hne : members.Nonempty := by
    rcases Quot.exists_rep C with ⟨u, rfl⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩
  let labels : Finset (Fin (Fintype.card X)) := members.image fun u => ψ u.1
  obtain ⟨u, hu_mem, hu_eq⟩ := Finset.mem_image.mp (Finset.min'_mem labels (hne.image _))
  have hval : ψ.symm (labels.min' (hne.image _)) = u.1 := by
    rw [← hu_eq, ψ.symm_apply_apply]
  have hsub :
      (⟨ψ.symm (labels.min' (hne.image _)), by
          rw [hval]
          exact u.2⟩ : ↥(lune ψ σ)) = u :=
    Subtype.ext hval
  change (luneGraph ψ σ).connectedComponentMk
      ⟨ψ.symm (labels.min' (hne.image _)), _⟩ = C
  rw [hsub]
  exact (Finset.mem_filter.mp hu_mem).2

theorem componentEarliestPoint_le {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (σ : Finset X)
    (C : (luneGraph ψ σ).ConnectedComponent) (v : ↥(lune ψ σ))
    (hv : (luneGraph ψ σ).connectedComponentMk v = C) :
    ψ (componentEarliestPoint ψ σ C).1 ≤ ψ v.1 := by
  classical
  unfold componentEarliestPoint
  dsimp only
  rw [ψ.apply_symm_apply]
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩

/-- **Definition 2.38** (`Degree-q lune function`,
`arxiv_copy.tex` lines 478–481):
`L : Simplex X q → Finset X` is a degree-`q` lune function if `L(σ) ⊆ lune(σ)` selects exactly
the earliest-filtration point from each connected component of `lune(σ)`. -/
structure IsLuneFunction {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) (L : Simplex X q → Finset X) : Prop where
  /-- Every selected point lies in `lune ψ σ.1`. -/
  subset_lune : ∀ σ : Simplex X q, L σ ⊆ lune ψ σ.1
  /-- `L σ` consists precisely of the earliest-filtration point from each connected component. -/
  mem_iff_component_earliest :
    ∀ (σ : Simplex X q) (x : X),
      x ∈ L σ ↔ ∃ C : (luneGraph ψ σ.1).ConnectedComponent,
        (componentEarliestPoint ψ σ.1 C).1 = x

/-- Canonical degree-`q` lune function `L^q` selecting the earliest point of each connected
component of `lune(σ)`. -/
noncomputable def luneFunction {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) (σ : Simplex X q) : Finset X :=
  Finset.univ.image fun C : (luneGraph ψ σ.1).ConnectedComponent =>
    (componentEarliestPoint ψ σ.1 C).1

theorem luneFunction_def {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) (σ : Simplex X q) :
    luneFunction ψ q σ =
      Finset.univ.image fun C : (luneGraph ψ σ.1).ConnectedComponent =>
        (componentEarliestPoint ψ σ.1 C).1 :=
  rfl

/-- Unconditional producer: `luneFunction ψ q` satisfies `IsLuneFunction ψ q`. -/
theorem luneFunction_isLuneFunction {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) :
    IsLuneFunction ψ q (luneFunction ψ q) where
  subset_lune σ x hx := by
    unfold luneFunction at hx
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hx
    exact (componentEarliestPoint ψ σ.1 C).2
  mem_iff_component_earliest σ x := by
    unfold luneFunction
    simp

theorem eq_luneFunction_of_isLuneFunction {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] {ψ : X ≃ Fin (Fintype.card X)} {q : ℕ}
    {L : Simplex X q → Finset X} (hL : IsLuneFunction ψ q L) :
    L = luneFunction ψ q := by
  funext σ
  ext x
  rw [hL.mem_iff_component_earliest, (luneFunction_isLuneFunction ψ q).mem_iff_component_earliest]

theorem card_luneFunction_eq_components {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) (σ : Simplex X q) :
    (luneFunction ψ q σ).card = luneConnectedComponentsCount ψ σ.1 := by
  unfold luneFunction luneConnectedComponentsCount
  rw [Finset.card_image_of_injective]
  · exact Finset.card_univ
  · intro C₁ C₂ h
    have hsub : componentEarliestPoint ψ σ.1 C₁ = componentEarliestPoint ψ σ.1 C₂ :=
      Subtype.ext h
    rw [← componentEarliestPoint_mk ψ σ.1 C₁, ← componentEarliestPoint_mk ψ σ.1 C₂, hsub]

theorem luneFunction_nonempty_iff_lune_nonempty {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] {ψ : X ≃ Fin (Fintype.card X)} {q : ℕ}
    {L : Simplex X q → Finset X} (hL : IsLuneFunction ψ q L) (σ : Simplex X q) :
    (L σ).Nonempty ↔ (lune ψ σ.1).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, hL.subset_lune σ hx⟩
  · rintro ⟨x, hx⟩
    let C := (luneGraph ψ σ.1).connectedComponentMk ⟨x, hx⟩
    exact ⟨(componentEarliestPoint ψ σ.1 C).1,
      (hL.mem_iff_component_earliest σ _).mpr ⟨C, rfl⟩⟩

/-- **Definition 2.39** (`Degree-q reduced Vietoris-Rips complex at scale r`, `arxiv_copy.tex`
lines 485–495):
`ℛ_r^{L^q}(X)` consists of all `i`-simplices of `𝒱_r(X)` for `0 ≤ i ≤ q`, together with the
`(q + 1)`-simplices `⟨y_0 ... y_q x⟩` for `σ ∈ 𝒱_r^q(X)` and `x ∈ L^q(σ)`. -/
def reducedVietorisRipsComplex {X : Type*} [DecidableEq X] [PseudoMetricSpace X]
    (q : ℕ) (L : Simplex X q → Finset X) (r : ℝ) :
    PreAbstractSimplicialComplex X where
  faces :=
    {τ : Finset X |
      τ.Nonempty ∧ simplexDiam τ ≤ r ∧
        (τ.card ≤ q + 1 ∨ ∃ σ : Simplex X q, simplexDiam σ.1 ≤ r ∧ ∃ x ∈ L σ, τ = insert x σ.1)}
  isRelLowerSet_faces := fun {τ} ⟨hτne, hτdiam, hτkind⟩ => by
    refine ⟨hτne, fun η hητ hηne => ⟨hηne, le_trans (simplexDiam_mono hητ) hτdiam, ?_⟩⟩
    rcases hτkind with hle | ⟨σ, hσdiam, x, hxL, rfl⟩
    · exact Or.inl (le_trans (Finset.card_le_card hητ) hle)
    · rcases eq_or_ne η (insert x σ.1) with rfl | hne
      · exact Or.inr ⟨σ, hσdiam, x, hxL, rfl⟩
      · left
        have hlt : η.card < (insert x σ.1).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hητ, hne⟩)
        have hins : (insert x σ.1).card ≤ σ.1.card + 1 := Finset.card_insert_le x σ.1
        rw [σ.2] at hins
        omega

/-- Shorthand `ℛ_r^q(X)` using the canonical lune function `luneFunction ψ q`
(`arxiv_copy.tex` line 504). -/
noncomputable def canonicalReducedVRComplex (X : Type*) [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) (q : ℕ) (r : ℝ) :
    PreAbstractSimplicialComplex X :=
  reducedVietorisRipsComplex q (luneFunction ψ q) r

theorem reducedVietorisRipsComplex_le_vietorisRips {X : Type*} [DecidableEq X]
    [PseudoMetricSpace X] (q : ℕ) (L : Simplex X q → Finset X) (r : ℝ) :
    reducedVietorisRipsComplex q L r ≤ vietorisRipsComplex X r :=
  fun _ h => ⟨h.1, h.2.1⟩

theorem reducedVietorisRipsComplex_mono {X : Type*} [DecidableEq X]
    [PseudoMetricSpace X] (q : ℕ) (L : Simplex X q → Finset X) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    reducedVietorisRipsComplex q L r₁ ≤ reducedVietorisRipsComplex q L r₂ := by
  rintro τ ⟨hne, hdiam, hle | ⟨σ, hσd, x, hxL, rfl⟩⟩
  · exact ⟨hne, le_trans hdiam hr, Or.inl hle⟩
  · exact ⟨hne, le_trans hdiam hr, Or.inr ⟨σ, le_trans hσd hr, x, hxL, rfl⟩⟩

/-- **Definition 2.40** (`Degree-q reduced Vietoris-Rips filtration`, `arxiv_copy.tex` lines
499–503):
The scale-indexed filtration `r ↦ ℛ_r^{L^q}(X)`. -/
abbrev reducedVietorisRipsFiltration {X : Type*} [DecidableEq X] [PseudoMetricSpace X]
    (q : ℕ) (L : Simplex X q → Finset X) :
    ℝ → PreAbstractSimplicialComplex X :=
  reducedVietorisRipsComplex q L

theorem reducedVietorisRipsFiltration_isFiltration {X : Type*} [DecidableEq X]
    [PseudoMetricSpace X] (q : ℕ) (L : Simplex X q → Finset X) :
    IsFiltration (reducedVietorisRipsFiltration q L) :=
  fun _ _ hr => reducedVietorisRipsComplex_mono q L hr

/-- In all degrees `i ≤ q`, `ℛ_r^{L^q}(X)` and `𝒱_r(X)` have the exact same chain groups. -/
theorem chainGroup_reducedVR_eq_of_le {X : Type*} [DecidableEq X]
    [PseudoMetricSpace X] (q : ℕ) (L : Simplex X q → Finset X) (r : ℝ) {i : ℕ} (hi : i ≤ q) :
    chainGroup (reducedVietorisRipsComplex q L r) i = chainGroup (vietorisRipsComplex X r) i := by
  apply le_antisymm
  · exact chainGroup_mono (reducedVietorisRipsComplex_le_vietorisRips q L r) i
  · intro c hc τ hτ
    obtain ⟨hne, hdiam⟩ := hc τ hτ
    refine ⟨hne, hdiam, Or.inl ?_⟩
    rw [τ.2]
    omega

/-- Consequently, `Z_q(ℛ_r^{L^q}(X)) = Z_q(𝒱_r(X))` holds as an exact submodule equality. -/
theorem cycles_reducedVR_eq {X : Type*} [DecidableEq X] [PseudoMetricSpace X]
    (q : ℕ) (L : Simplex X q → Finset X) (r : ℝ) :
    cycles (reducedVietorisRipsComplex q L r) q = cycles (vietorisRipsComplex X r) q := by
  rw [cycles_def, cycles_def, chainGroup_reducedVR_eq_of_le q L r le_rfl]

/-- For `q ≥ 1` (`1 ≤ q`), if `σ ∈ 𝒱_r^q(X)` and `x ∈ L(σ)`, then `insert x σ ∈ ℛ_r^{L^q}(X)`. -/
theorem insert_mem_reducedVR_of_mem_luneFunction {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] {ψ : X ≃ Fin (Fintype.card X)} {q : ℕ} (hq : 1 ≤ q)
    {L : Simplex X q → Finset X} (hL : IsLuneFunction ψ q L) {r : ℝ} (σ : Simplex X q)
    (hσ : simplexDiam σ.1 ≤ r) {x : X} (hx : x ∈ L σ) :
    insert x σ.1 ∈ reducedVietorisRipsComplex q L r := by
  have hx_lune : x ∈ lune ψ σ.1 := hL.subset_lune σ hx
  have hcard2 : 2 ≤ σ.1.card := by
    rw [σ.2]
    omega
  refine ⟨Finset.insert_nonempty x σ.1, ?_, Or.inr ⟨σ, hσ, x, hx, rfl⟩⟩
  rw [simplexDiam_insert_eq_of_mem_lune ψ hcard2 hx_lune]
  exact hσ

/-- The `<`-maximum `q`-facet of a `(q + 1)`-simplex `τ`. -/
noncomputable def maxQFacet {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) {q : ℕ} (τ : Simplex X (q + 1)) : Simplex X q := by
  classical
  let facets : Finset (Simplex X q) :=
    τ.1.attach.image fun v => eraseVertex τ v.1 v.2
  have hne : facets.Nonempty := τ.nonempty.attach.image _
  let keys := facets.image fun s => simplexOrderKey ψ ⟨s.1, s.nonempty⟩
  let maxKey := keys.max' (hne.image _)
  have hmem : maxKey ∈ keys := Finset.max'_mem keys (hne.image _)
  exact Classical.choose (Finset.mem_image.mp hmem)

theorem maxQFacet_spec {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) {q : ℕ} (τ : Simplex X (q + 1)) :
    ∃ (z : X) (hz : z ∈ τ.1), eraseVertex τ z hz = maxQFacet ψ τ ∧
      ∀ v : {x // x ∈ τ.1},
        simplexOrderKey ψ ⟨(eraseVertex τ v.1 v.2).1, (eraseVertex τ v.1 v.2).nonempty⟩ ≤
          simplexOrderKey ψ ⟨(maxQFacet ψ τ).1, (maxQFacet ψ τ).nonempty⟩ := by
  classical
  unfold maxQFacet
  let facets : Finset (Simplex X q) :=
    τ.1.attach.image fun v => eraseVertex τ v.1 v.2
  have hne : facets.Nonempty := τ.nonempty.attach.image _
  let keys := facets.image fun s => simplexOrderKey ψ ⟨s.1, s.nonempty⟩
  let maxKey := keys.max' (hne.image _)
  have hmem : maxKey ∈ keys := Finset.max'_mem keys (hne.image _)
  have hchoose := Classical.choose_spec (Finset.mem_image.mp hmem)
  obtain ⟨s_mem, hs_key⟩ := hchoose
  obtain ⟨v, _, hv_eq⟩ := Finset.mem_image.mp s_mem
  refine ⟨v.1, v.2, hv_eq, fun w => ?_⟩
  rw [hs_key]
  apply Finset.le_max'
  exact Finset.mem_image.mpr
    ⟨eraseVertex τ w.1 w.2, Finset.mem_image.mpr ⟨w, Finset.mem_attach _ w, rfl⟩, rfl⟩

/-- `(q + 1)`-simplex obtained by inserting `u ∈ lune ψ σ.1` into `σ`. -/
def luneInsertSimplex {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (ψ : X ≃ Fin (Fintype.card X)) {q : ℕ} (σ : Simplex X q) (u : ↥(lune ψ σ.1)) :
    Simplex X (q + 1) :=
  ⟨insert u.1 σ.1, by rw [Finset.card_insert_of_notMem (notMem_of_mem_lune ψ u.2), σ.2]⟩

/-- Adjacent points `u, w` in `luneGraph ψ σ` yield homologous `(q + 1)`-boundaries modulo
`(q + 1)`-simplices with strictly smaller `maxQFacet` under `simplexOrderKey ψ`. -/
theorem boundary_insert_eq_mod_smaller_facets {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) {q : ℕ} (hq : 1 ≤ q) {r : ℝ}
    {L : Simplex X q → Finset X} (σ : Simplex X q) (hσ_diam : simplexDiam σ.1 ≤ r)
    (ih : ∀ τ' : Simplex X (q + 1),
      simplexOrderKey ψ ⟨(maxQFacet ψ τ').1, (maxQFacet ψ τ').nonempty⟩ <
        simplexOrderKey ψ ⟨σ.1, σ.nonempty⟩ →
      simplexDiam τ'.1 ≤ r →
      boundarySucc X q (simplexChain τ') ∈ boundaries (reducedVietorisRipsComplex q L r) q)
    {u w : ↥(lune ψ σ.1)} (hadj : (luneGraph ψ σ.1).Adj u w) :
    boundarySucc X q (simplexChain (luneInsertSimplex ψ σ u)) +
      boundarySucc X q (simplexChain (luneInsertSimplex ψ σ w)) ∈
        boundaries (reducedVietorisRipsComplex q L r) q := by
  let su := luneInsertSimplex ψ σ u
  let sw := luneInsertSimplex ψ σ w
  obtain ⟨hadj_ne, hadj_lt⟩ := hadj
  have hu_not_σ : u.1 ∉ σ.1 := notMem_of_mem_lune ψ u.2
  have hw_not_σ : w.1 ∉ σ.1 := notMem_of_mem_lune ψ w.2
  have huw_ne : u.1 ≠ w.1 := fun heq => hadj_ne (Subtype.ext heq)
  have hu_not_ins : u.1 ∉ insert w.1 σ.1 := by
    simp [huw_ne, hu_not_σ]
  let ω : Simplex X (q + 2) :=
    ⟨insert u.1 (insert w.1 σ.1), by
      rw [Finset.card_insert_of_notMem hu_not_ins, Finset.card_insert_of_notMem hw_not_σ, σ.2]⟩
  have hzero : boundarySucc X q (boundarySucc X (q + 1) (simplexChain ω)) = 0 :=
    boundarySucc_boundarySucc_apply q (simplexChain ω)
  rw [boundarySucc_simplexChain, map_sum] at hzero
  have hu_mem : u.1 ∈ ω.1 := Finset.mem_insert_self u.1 _
  have hw_mem : w.1 ∈ ω.1 := Finset.mem_insert_of_mem (Finset.mem_insert_self w.1 _)
  have herase_u : eraseVertex ω u.1 hu_mem = sw := by
    apply Subtype.ext
    change (insert u.1 (insert w.1 σ.1)).erase u.1 = insert w.1 σ.1
    exact Finset.erase_insert hu_not_ins
  have herase_w : eraseVertex ω w.1 hw_mem = su := by
    apply Subtype.ext
    change (insert u.1 (insert w.1 σ.1)).erase w.1 = insert u.1 σ.1
    ext z
    simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hzw, rfl | rfl | hzσ⟩
      · exact Or.inl rfl
      · exact False.elim (hzw rfl)
      · exact Or.inr hzσ
    · rintro (rfl | hzσ)
      · exact ⟨huw_ne, Or.inl rfl⟩
      · exact ⟨fun hzw => hw_not_σ (hzw ▸ hzσ), Or.inr (Or.inr hzσ)⟩
  let rest : Finset {x // x ∈ ω.1} :=
    (ω.1.attach.erase ⟨u.1, hu_mem⟩).erase ⟨w.1, hw_mem⟩
  have hw_in_er : (⟨w.1, hw_mem⟩ : {x // x ∈ ω.1}) ∈ ω.1.attach.erase ⟨u.1, hu_mem⟩ := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_attach _ _⟩
    intro heq
    exact huw_ne (congrArg Subtype.val heq).symm
  have hsplit :
      (∑ v ∈ ω.1.attach, boundarySucc X q (simplexChain (eraseVertex ω v.1 v.2))) =
        boundarySucc X q (simplexChain sw) +
          (boundarySucc X q (simplexChain su) +
            ∑ v ∈ rest, boundarySucc X q (simplexChain (eraseVertex ω v.1 v.2))) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ ⟨u.1, hu_mem⟩), herase_u]
    rw [← Finset.add_sum_erase _ _ hw_in_er, herase_w]
  rw [hsplit] at hzero
  let bsu := boundarySucc X q (simplexChain su)
  let bsw := boundarySucc X q (simplexChain sw)
  let bsum := ∑ v ∈ rest, boundarySucc X q (simplexChain (eraseVertex ω v.1 v.2))
  have hzero' : (bsu + bsw) + bsum = 0 := by
    calc
      (bsu + bsw) + bsum = (bsw + bsu) + bsum := by rw [add_comm bsu bsw]
      _ = bsw + (bsu + bsum) := add_assoc bsw bsu bsum
      _ = 0 := hzero
  have hsum_eq : bsu + bsw = bsum := by
    calc
      bsu + bsw = (bsu + bsw) + ((bsu + bsw) + bsum) := by rw [hzero', add_zero]
      _ = ((bsu + bsw) + (bsu + bsw)) + bsum := (add_assoc _ _ _).symm
      _ = bsum := by rw [zmod2_add_self, zero_add]
  rw [hsum_eq]
  refine Submodule.sum_mem _ ?_
  intro v hv_rest
  have hvw : v ≠ ⟨w.1, hw_mem⟩ := (Finset.mem_erase.mp hv_rest).1
  have hvu : v ≠ ⟨u.1, hu_mem⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv_rest).2).1
  have hv_ne_u : v.1 ≠ u.1 := fun h => hvu (Subtype.ext h)
  have hv_ne_w : v.1 ≠ w.1 := fun h => hvw (Subtype.ext h)
  have hvσ : v.1 ∈ σ.1 := by
    rcases Finset.mem_insert.mp v.2 with h1 | h2
    · exact False.elim (hv_ne_u h1)
    · rcases Finset.mem_insert.mp h2 with h3 | h4
      · exact False.elim (hv_ne_w h3)
      · exact h4
  let τ' : Simplex X (q + 1) := eraseVertex ω v.1 v.2
  have hτ'_val : τ'.1 = insert u.1 (insert w.1 (σ.1.erase v.1)) := by
    ext z
    change z ∈ (insert u.1 (insert w.1 σ.1)).erase v.1 ↔
      z ∈ insert u.1 (insert w.1 (σ.1.erase v.1))
    simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hzv, rfl | rfl | hzσ⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hzv, hzσ⟩)
    · rintro (rfl | rfl | ⟨hzv, hzσ⟩)
      · exact ⟨hv_ne_u.symm, Or.inl rfl⟩
      · exact ⟨hv_ne_w.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hzv, Or.inr (Or.inr hzσ)⟩
  have hfacets_lt : ∀ z : {x // x ∈ τ'.1}, simplexLT ψ (eraseVertex τ' z.1 z.2).1 σ.1 := by
    intro z
    let zv : X := z.1
    have hzv_eq : z.1 = zv := rfl
    have hz_in : zv ∈ insert u.1 (insert w.1 (σ.1.erase v.1)) := hτ'_val ▸ z.2
    rcases Finset.mem_insert.mp hz_in with hzu | hz2
    · have her : (eraseVertex τ' z.1 z.2).1 = insert w.1 (σ.1.erase v.1) := by
        change τ'.1.erase zv = insert w.1 (σ.1.erase v.1)
        rw [hτ'_val, hzu, Finset.erase_insert]
        simp [huw_ne, hu_not_σ]
      rw [her]
      exact (mem_lune_iff ψ).mp w.2 v.1 hvσ
    · rcases Finset.mem_insert.mp hz2 with hzw | hzv_er
      · have her : (eraseVertex τ' z.1 z.2).1 = insert u.1 (σ.1.erase v.1) := by
          change τ'.1.erase zv = insert u.1 (σ.1.erase v.1)
          rw [hτ'_val, hzw]
          ext a
          simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨haw, rfl | rfl | ⟨hav, haσ⟩⟩
            · exact Or.inl rfl
            · exact False.elim (haw rfl)
            · exact Or.inr ⟨hav, haσ⟩
          · rintro (rfl | ⟨hav, haσ⟩)
            · exact ⟨huw_ne, Or.inl rfl⟩
            · exact ⟨fun haw => hw_not_σ (haw ▸ haσ), Or.inr (Or.inr ⟨hav, haσ⟩)⟩
        rw [her]
        exact (mem_lune_iff ψ).mp u.2 v.1 hvσ
      · obtain ⟨hz_ne_v, hzσ⟩ := Finset.mem_erase.mp hzv_er
        have her :
            (eraseVertex τ' z.1 z.2).1 =
              insert u.1 (insert w.1 ((σ.1.erase v.1).erase zv)) := by
          change τ'.1.erase zv = insert u.1 (insert w.1 ((σ.1.erase v.1).erase zv))
          rw [hτ'_val]
          ext a
          simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨haz, rfl | rfl | ⟨hav, haσ⟩⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨haz, hav, haσ⟩)
          · rintro (rfl | rfl | ⟨haz, hav, haσ⟩)
            · exact ⟨fun h => hu_not_σ (h ▸ hzσ), Or.inl rfl⟩
            · exact ⟨fun h => hw_not_σ (h ▸ hzσ), Or.inr (Or.inl rfl)⟩
            · exact ⟨haz, Or.inr (Or.inr ⟨hav, haσ⟩)⟩
        rw [her]
        exact hadj_lt v.1 hvσ zv hzσ hz_ne_v.symm
  obtain ⟨z₀, hz₀, hz₀_eq, _⟩ := maxQFacet_spec ψ τ'
  have hmax_lt :
      simplexOrderKey ψ ⟨(maxQFacet ψ τ').1, (maxQFacet ψ τ').nonempty⟩ <
        simplexOrderKey ψ ⟨σ.1, σ.nonempty⟩ := by
    rw [simplexOrderKey_lt_iff, ← hz₀_eq]
    exact hfacets_lt ⟨z₀, hz₀⟩
  have hτ'_diam : simplexDiam τ'.1 ≤ r := by
    refine le_trans ?_ hσ_diam
    rw [simplexDiam_le_iff (simplexDiam_nonneg σ.1)]
    intro a ha b hb
    have hcard3 : 3 ≤ τ'.1.card := by
      rw [τ'.2]
      omega
    have hrem_pos : 0 < ((τ'.1.erase a).erase b).card := by
      have ha_pos : 2 ≤ (τ'.1.erase a).card := by
        rw [Finset.card_erase_of_mem ha]
        omega
      by_cases hab : b ∈ τ'.1.erase a
      · rw [Finset.card_erase_of_mem hab]
        omega
      · rw [Finset.erase_eq_of_notMem hab]
        omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hrem_pos
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    have hcτ : c ∈ τ'.1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
    have ha_er : a ∈ (eraseVertex τ' c hcτ).1 := Finset.mem_erase.mpr ⟨hca.symm, ha⟩
    have hb_er : b ∈ (eraseVertex τ' c hcτ).1 := Finset.mem_erase.mpr ⟨hcb.symm, hb⟩
    exact le_trans (dist_le_simplexDiam_of_mem ha_er hb_er)
      (simplexDiam_le_of_simplexLT ψ (hfacets_lt ⟨c, hcτ⟩))
  exact ih τ' hmax_lt hτ'_diam

theorem luneWalk_boundary_add_mem {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) {q : ℕ} (hq : 1 ≤ q) {r : ℝ}
    {L : Simplex X q → Finset X} (σ : Simplex X q) (hσ_diam : simplexDiam σ.1 ≤ r)
    (ih : ∀ τ' : Simplex X (q + 1),
      simplexOrderKey ψ ⟨(maxQFacet ψ τ').1, (maxQFacet ψ τ').nonempty⟩ <
        simplexOrderKey ψ ⟨σ.1, σ.nonempty⟩ →
      simplexDiam τ'.1 ≤ r →
      boundarySucc X q (simplexChain τ') ∈ boundaries (reducedVietorisRipsComplex q L r) q)
    {a b : ↥(lune ψ σ.1)} (wp : (luneGraph ψ σ.1).Walk a b) :
    boundarySucc X q (simplexChain (luneInsertSimplex ψ σ a)) +
      boundarySucc X q (simplexChain (luneInsertSimplex ψ σ b)) ∈
        boundaries (reducedVietorisRipsComplex q L r) q := by
  induction wp with
  | nil =>
    rw [zmod2_add_self]
    exact Submodule.zero_mem _
  | @cons u v w hadj _ ih_w =>
    have huv := boundary_insert_eq_mod_smaller_facets ψ hq σ hσ_diam ih hadj
    have hsum :
        boundarySucc X q (simplexChain (luneInsertSimplex ψ σ u)) +
            boundarySucc X q (simplexChain (luneInsertSimplex ψ σ w)) =
          (boundarySucc X q (simplexChain (luneInsertSimplex ψ σ u)) +
            boundarySucc X q (simplexChain (luneInsertSimplex ψ σ v))) +
          (boundarySucc X q (simplexChain (luneInsertSimplex ψ σ v)) +
            boundarySucc X q (simplexChain (luneInsertSimplex ψ σ w))) := by
      calc
        boundarySucc X q (simplexChain (luneInsertSimplex ψ σ u)) +
            boundarySucc X q (simplexChain (luneInsertSimplex ψ σ w)) =
          boundarySucc X q (simplexChain (luneInsertSimplex ψ σ u)) +
            (boundarySucc X q (simplexChain (luneInsertSimplex ψ σ v)) +
              boundarySucc X q (simplexChain (luneInsertSimplex ψ σ v))) +
            boundarySucc X q (simplexChain (luneInsertSimplex ψ σ w)) := by
          rw [zmod2_add_self, add_zero]
        _ = (boundarySucc X q (simplexChain (luneInsertSimplex ψ σ u)) +
              boundarySucc X q (simplexChain (luneInsertSimplex ψ σ v))) +
            (boundarySucc X q (simplexChain (luneInsertSimplex ψ σ v)) +
              boundarySucc X q (simplexChain (luneInsertSimplex ψ σ w))) := by
          abel
    rw [hsum]
    exact Submodule.add_mem _ huv ih_w

/-- Every `(q + 1)`-simplex in `𝒱_r(X)` (`q ≥ 1`) has boundary in `B_q(ℛ_r^{L^q}(X))`. -/
theorem boundary_simplex_mem_boundaries_reducedVR {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] {ψ : X ≃ Fin (Fintype.card X)} {q : ℕ} (hq : 1 ≤ q)
    {L : Simplex X q → Finset X} (hL : IsLuneFunction ψ q L) {r : ℝ}
    (τ : Simplex X (q + 1)) (hτ : simplexDiam τ.1 ≤ r) :
    boundarySucc X q (simplexChain τ) ∈ boundaries (reducedVietorisRipsComplex q L r) q := by
  let r_q : Simplex X q → Simplex X q → Prop := fun a b =>
    simplexOrderKey ψ ⟨a.1, a.nonempty⟩ < simplexOrderKey ψ ⟨b.1, b.nonempty⟩
  have htrans_q : IsTrans (Simplex X q) r_q := ⟨fun _ _ _ h₁ h₂ => lt_trans h₁ h₂⟩
  have hirrefl_q : Std.Irrefl r_q := ⟨fun _ h => lt_irrefl _ h⟩
  have hwf : WellFounded r_q := Finite.wellFounded_of_trans_of_irrefl r_q
  have hby_facet :
      ∀ (σ : Simplex X q) (τ₀ : Simplex X (q + 1)),
        maxQFacet ψ τ₀ = σ →
        simplexDiam τ₀.1 ≤ r →
        boundarySucc X q (simplexChain τ₀) ∈
          boundaries (reducedVietorisRipsComplex q L r) q := by
    intro σ
    refine WellFounded.induction
      (C := fun s => ∀ τ₀ : Simplex X (q + 1), maxQFacet ψ τ₀ = s →
        simplexDiam τ₀.1 ≤ r →
        boundarySucc X q (simplexChain τ₀) ∈
          boundaries (reducedVietorisRipsComplex q L r) q) hwf σ ?_
    intro σ₀ ih_σ τ₀ hmax_eq hτ₀_diam
    obtain ⟨z, hz_mem, hz_eq, hz_max⟩ := maxQFacet_spec ψ τ₀
    rw [hmax_eq] at hz_eq hz_max
    have hz_not_σ : z ∉ σ₀.1 := by
      rw [← hz_eq]
      simp [eraseVertex_def]
    have hτ₀_eq_ins : τ₀.1 = insert z σ₀.1 := by
      rw [← hz_eq]
      exact (Finset.insert_erase hz_mem).symm
    have hz_lune : z ∈ lune ψ σ₀.1 := by
      rw [mem_lune_iff]
      intro y hy
      have hy_τ : y ∈ τ₀.1 := by
        rw [hτ₀_eq_ins]
        exact Finset.mem_insert_of_mem hy
      have hy_ne_z : y ≠ z := fun heq => hz_not_σ (heq ▸ hy)
      have her_y : (eraseVertex τ₀ y hy_τ).1 = insert z (σ₀.1.erase y) := by
        change τ₀.1.erase y = insert z (σ₀.1.erase y)
        rw [hτ₀_eq_ins]
        ext a
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hay, rfl | haσ⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hay, haσ⟩
        · rintro (rfl | ⟨hay, haσ⟩)
          · exact ⟨hy_ne_z.symm, Or.inl rfl⟩
          · exact ⟨hay, Or.inr haσ⟩
      have hle_key := hz_max ⟨y, hy_τ⟩
      have hne_facet : (eraseVertex τ₀ y hy_τ).1 ≠ σ₀.1 := by
        intro heq
        have hy_in : y ∈ (eraseVertex τ₀ y hy_τ).1 := heq ▸ hy
        exact (Finset.mem_erase.mp hy_in).1 rfl
      have hlt_key :
          simplexOrderKey ψ ⟨(eraseVertex τ₀ y hy_τ).1, (eraseVertex τ₀ y hy_τ).nonempty⟩ <
            simplexOrderKey ψ ⟨σ₀.1, σ₀.nonempty⟩ :=
        lt_of_le_of_ne hle_key fun heq =>
          hne_facet
            (congrArg (Subtype.val : NonemptySimplex X → Finset X)
              (simplexOrderKey_injective ψ heq))
      rw [← her_y]
      exact (simplexOrderKey_lt_iff ψ
        ⟨(eraseVertex τ₀ y hy_τ).1, (eraseVertex τ₀ y hy_τ).nonempty⟩
        ⟨σ₀.1, σ₀.nonempty⟩).mp hlt_key
    obtain ⟨C, hC_eq⟩ : ∃ C, (luneGraph ψ σ₀.1).connectedComponentMk ⟨z, hz_lune⟩ = C :=
      ⟨_, rfl⟩
    obtain ⟨x_pt, hx_pt_eq⟩ : ∃ x_pt, componentEarliestPoint ψ σ₀.1 C = x_pt :=
      ⟨_, rfl⟩
    have hx_mem_L : x_pt.1 ∈ L σ₀ :=
      (hL.mem_iff_component_earliest σ₀ x_pt.1).mpr ⟨C, congrArg Subtype.val hx_pt_eq⟩
    have hσ₀_diam : simplexDiam σ₀.1 ≤ r := by
      have hsub : σ₀.1 ⊆ τ₀.1 := by
        rw [hτ₀_eq_ins]
        exact Finset.subset_insert z σ₀.1
      exact le_trans (simplexDiam_mono hsub) hτ₀_diam
    have hreach : (luneGraph ψ σ₀.1).Reachable x_pt ⟨z, hz_lune⟩ := by
      apply SimpleGraph.ConnectedComponent.exact
      rw [← hx_pt_eq, componentEarliestPoint_mk, hC_eq]
    obtain ⟨walk⟩ := hreach
    have hsx_mem :
        boundarySucc X q (simplexChain (luneInsertSimplex ψ σ₀ x_pt)) ∈
          boundaries (reducedVietorisRipsComplex q L r) q :=
      ⟨simplexChain (luneInsertSimplex ψ σ₀ x_pt),
        simplexChain_mem_chainGroup (luneInsertSimplex ψ σ₀ x_pt)
          (insert_mem_reducedVR_of_mem_luneFunction hq hL σ₀ hσ₀_diam hx_mem_L),
        rfl⟩
    have hdiff_mem :
        boundarySucc X q (simplexChain (luneInsertSimplex ψ σ₀ x_pt)) +
          boundarySucc X q (simplexChain (luneInsertSimplex ψ σ₀ ⟨z, hz_lune⟩)) ∈
            boundaries (reducedVietorisRipsComplex q L r) q :=
      luneWalk_boundary_add_mem ψ hq σ₀ hσ₀_diam
        (fun τ' hlt htr => ih_σ (maxQFacet ψ τ') hlt τ' rfl htr) walk
    have hτ₀_sub : τ₀ = luneInsertSimplex ψ σ₀ ⟨z, hz_lune⟩ := Subtype.ext hτ₀_eq_ins
    have hsz_eq :
        boundarySucc X q (simplexChain (luneInsertSimplex ψ σ₀ ⟨z, hz_lune⟩)) =
          boundarySucc X q (simplexChain (luneInsertSimplex ψ σ₀ x_pt)) +
            (boundarySucc X q (simplexChain (luneInsertSimplex ψ σ₀ x_pt)) +
              boundarySucc X q (simplexChain (luneInsertSimplex ψ σ₀ ⟨z, hz_lune⟩))) := by
      rw [← add_assoc, zmod2_add_self, zero_add]
    rw [hτ₀_sub, hsz_eq]
    exact Submodule.add_mem _ hsx_mem hdiff_mem
  exact hby_facet (maxQFacet ψ τ) τ rfl hτ

/-- Key boundary equality for **Theorem 2.41**: for `q ≥ 1` and any degree-`q` lune function `L`,
`B_q(ℛ_r^{L^q}(X)) = B_q(𝒱_r(X))`. -/
theorem boundaries_reducedVR_eq {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    {ψ : X ≃ Fin (Fintype.card X)} {q : ℕ} (hq : 1 ≤ q)
    {L : Simplex X q → Finset X} (hL : IsLuneFunction ψ q L) (r : ℝ) :
    boundaries (reducedVietorisRipsComplex q L r) q = boundaries (vietorisRipsComplex X r) q := by
  apply le_antisymm
  · exact boundaries_mono (reducedVietorisRipsComplex_le_vietorisRips q L r) q
  · rintro c ⟨d, hd, rfl⟩
    have hd_sum : d = ∑ τ ∈ d.support, d τ • simplexChain τ := by
      ext ρ
      rw [finset_sum_finsupp_apply]
      by_cases hρ : ρ ∈ d.support
      · rw [Finset.sum_eq_single ρ]
        · simp [simplexChain_def]
        · intro ν _ hνρ
          simp [simplexChain_def, Ne.symm hνρ]
        · intro habs
          exact False.elim (habs hρ)
      · rw [Finset.sum_eq_zero]
        · exact Finsupp.notMem_support_iff.mp hρ
        · intro ν hν
          have hνρ : ν ≠ ρ := fun heq => hρ (heq ▸ hν)
          simp [simplexChain_def, hνρ]
    rw [hd_sum, map_sum]
    refine Submodule.sum_mem _ ?_
    intro τ hτ
    rw [map_smul]
    refine Submodule.smul_mem _ (d τ) ?_
    exact boundary_simplex_mem_boundaries_reducedVR hq hL τ (hd τ hτ).2

/-- Linear equivalence on subquotients induced by `Z₁ = Z₂` and `B₁ = B₂`. -/
noncomputable def subquotientLinearEquivOfEq {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {Z₁ B₁ Z₂ B₂ : Submodule (ZMod 2) M} (hZ : Z₁ = Z₂) (hB : B₁ = B₂) :
    homologySubquotient Z₁ B₁ ≃ₗ[ZMod 2] homologySubquotient Z₂ B₂ :=
  LinearEquiv.ofLinearMap
    (subquotientMap (le_of_eq hZ) (le_of_eq hB))
    (subquotientMap (le_of_eq hZ.symm) (le_of_eq hB.symm))
    (by
      ext ⟨c, hc⟩
      rfl)
    (by
      ext ⟨c, hc⟩
      rfl)

/-- **Theorem 2.41** (`\label{deg-q-theorem-VR-RVR-isomorphism}`, `arxiv_copy.tex` lines 506–519):
For any finite metric space `X`, degree `q ≥ 1`, and degree-`q` lune function `L`, the inclusion
`ℛ_r^{L^q}(X) ⊆ 𝒱_r(X)` induces a family of `ZMod 2`-linear isomorphisms `θ_r^q` making the
persistence diagram commute for all `0 ≤ r₁ ≤ r₂`. -/
theorem reducedVietorisRips_persistentHomology_iso {X : Type*} [Fintype X] [DecidableEq X]
    [PseudoMetricSpace X] (ψ : X ≃ Fin (Fintype.card X)) {q : ℕ} (hq : 1 ≤ q)
    {L : Simplex X q → Finset X} (hL : IsLuneFunction ψ q L) :
    ∃ θ : ∀ r : ℝ,
        homology (reducedVietorisRipsComplex q L r) q ≃ₗ[ZMod 2]
          homology (vietorisRipsComplex X r) q,
      ∀ ⦃r₁ r₂ : ℝ⦄ (hr : r₁ ≤ r₂),
        (inducedHomologyMap (vietorisRipsComplex_mono hr) q).comp (θ r₁).toLinearMap =
          (θ r₂).toLinearMap.comp
            (inducedHomologyMap (reducedVietorisRipsComplex_mono q L hr) q) := by
  refine ⟨fun r =>
    subquotientLinearEquivOfEq (cycles_reducedVR_eq q L r) (boundaries_reducedVR_eq hq hL r), ?_⟩
  intro r₁ r₂ hr
  ext ⟨c, hc⟩
  rfl

end Papers.arxiv_2412_07805
