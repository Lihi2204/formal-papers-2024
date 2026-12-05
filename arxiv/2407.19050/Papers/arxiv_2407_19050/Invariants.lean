module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Pilsniak, Mariusz Wozniak, "A note
   on edge colorings distinguishing all triangles in a graph", arXiv:2407.19050,
   https://arxiv.org/abs/2407.19050. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Lattice
public import Papers.arxiv_2407_19050.Palettes

/-!
# Triangle-Distinguishing Edge Colorings and Graph Invariants

This module defines the three triangle-distinguishing coloring predicates (by multisets, by sets,
and proper), the corresponding `k`-colorability predicates, and the graph invariants `τ_m(G)`,
`τ_s(G)`, and `τ'(G)` (together with their complete-graph specializations `τ_m(n)`, `τ_s(n)`,
and `τ'(n)`). It establishes subgraph monotonicity, graph-isomorphism invariance, and the chain
of inequalities `τ_m(G) ≤ τ_s(G) ≤ τ'(G)`.

## Main declarations

- **Distinguishing predicates**: `IsMultisetTriangleDistinguishing`,
  `IsSetTriangleDistinguishing`, `IsProperTriangleDistinguishing`,
  `isProperTriangleDistinguishing_iff_multiset`, and subgraph monotonicity.
- **Colorability**: `MultisetTriangleColorable`, `SetTriangleColorable`,
  `ProperTriangleColorable`, color monotonicity, subgraph monotonicity, and isomorphism invariance.
- **Invariants**: `tauMultiset`, `tauSet`, `tauPrime`, `tauMultisetComplete`, `tauSetComplete`,
  `tauPrimeComplete`, `tauMultiset_le_tauSet`, `tauSet_le_tauPrime`, and
  `tauMultisetComplete_le_tauSetComplete_le_tauPrimeComplete`.

## Source correspondence

- `main.tex` (`arXiv:2407.19050`), Section 1 (definitions of
  triangle-distinguishing colorings, subgraph monotonicity, and `τ'`, `τ_m`, `τ_s`) and
  Section 3 (the inequality `τ_m(n) ≤ τ_s(n) ≤ τ'(n)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19050

open SimpleGraph

/-! ### Triangle-distinguishing coloring predicates -/

section Distinguishing

variable {V W K K' : Type*}

/-- An edge labeling `c` of `G` distinguishes triangles by multisets if distinct triangles have
distinct multiset palettes. -/
def IsMultisetTriangleDistinguishing (G : SimpleGraph V) (c : G.EdgeLabeling K) : Prop :=
  ∀ ⦃T₁ T₂ : Finset V⦄ (h₁ : G.IsNClique 3 T₁) (h₂ : G.IsNClique 3 T₂),
    triangleMultisetPalette c T₁ h₁ = triangleMultisetPalette c T₂ h₂ → T₁ = T₂

lemma isMultisetTriangleDistinguishing_def (G : SimpleGraph V) (c : G.EdgeLabeling K) :
    IsMultisetTriangleDistinguishing G c =
      ∀ ⦃T₁ T₂ : Finset V⦄ (h₁ : G.IsNClique 3 T₁) (h₂ : G.IsNClique 3 T₂),
        triangleMultisetPalette c T₁ h₁ = triangleMultisetPalette c T₂ h₂ → T₁ = T₂ := by
  rfl

@[simp, grind =]
theorem isMultisetTriangleDistinguishing_iff {G : SimpleGraph V} {c : G.EdgeLabeling K} :
    IsMultisetTriangleDistinguishing G c ↔
      ∀ ⦃T₁ T₂ : Finset V⦄ (h₁ : G.IsNClique 3 T₁) (h₂ : G.IsNClique 3 T₂),
        triangleMultisetPalette c T₁ h₁ = triangleMultisetPalette c T₂ h₂ → T₁ = T₂ := Iff.rfl

/-- An edge labeling `c` of `G` distinguishes triangles by sets if distinct triangles have distinct
set palettes. -/
def IsSetTriangleDistinguishing (G : SimpleGraph V) (c : G.EdgeLabeling K) : Prop :=
  ∀ ⦃T₁ T₂ : Finset V⦄ (h₁ : G.IsNClique 3 T₁) (h₂ : G.IsNClique 3 T₂),
    triangleSetPalette c T₁ h₁ = triangleSetPalette c T₂ h₂ → T₁ = T₂

lemma isSetTriangleDistinguishing_def (G : SimpleGraph V) (c : G.EdgeLabeling K) :
    IsSetTriangleDistinguishing G c =
      ∀ ⦃T₁ T₂ : Finset V⦄ (h₁ : G.IsNClique 3 T₁) (h₂ : G.IsNClique 3 T₂),
        triangleSetPalette c T₁ h₁ = triangleSetPalette c T₂ h₂ → T₁ = T₂ := by
  rfl

@[simp, grind =]
theorem isSetTriangleDistinguishing_iff {G : SimpleGraph V} {c : G.EdgeLabeling K} :
    IsSetTriangleDistinguishing G c ↔
      ∀ ⦃T₁ T₂ : Finset V⦄ (h₁ : G.IsNClique 3 T₁) (h₂ : G.IsNClique 3 T₂),
        triangleSetPalette c T₁ h₁ = triangleSetPalette c T₂ h₂ → T₁ = T₂ := Iff.rfl

/-- A proper edge coloring `c` of `G` distinguishes triangles if it is proper and assigns distinct
palettes to distinct triangles. -/
def IsProperTriangleDistinguishing (G : SimpleGraph V) (c : G.EdgeLabeling K) : Prop :=
  G.IsProperEdgeColoring c ∧ IsSetTriangleDistinguishing G c

lemma isProperTriangleDistinguishing_def (G : SimpleGraph V) (c : G.EdgeLabeling K) :
    IsProperTriangleDistinguishing G c =
      (G.IsProperEdgeColoring c ∧ IsSetTriangleDistinguishing G c) := by
  rfl

@[simp, grind =]
theorem isProperTriangleDistinguishing_iff {G : SimpleGraph V} {c : G.EdgeLabeling K} :
    IsProperTriangleDistinguishing G c ↔
      G.IsProperEdgeColoring c ∧ IsSetTriangleDistinguishing G c := Iff.rfl

/-- For proper edge colorings, set-distinguishing and multiset-distinguishing are equivalent. -/
theorem isProperTriangleDistinguishing_iff_multiset {G : SimpleGraph V} {c : G.EdgeLabeling K} :
    IsProperTriangleDistinguishing G c ↔
      G.IsProperEdgeColoring c ∧ IsMultisetTriangleDistinguishing G c := by
  constructor
  · rintro ⟨hp, hs⟩
    exact ⟨hp, fun _ _ h₁ h₂ hm ↦ hs h₁ h₂ (triangleSetPalette_eq_of_multiset_eq hm)⟩
  · rintro ⟨hp, hm⟩
    exact ⟨hp, fun _ _ h₁ h₂ hs ↦
      hm h₁ h₂ ((triangleMultisetPalette_eq_iff_set_eq_of_isProper hp).mpr hs)⟩

/-- Every set-triangle-distinguishing coloring is also multiset-triangle-distinguishing. -/
theorem IsSetTriangleDistinguishing.isMultiset {G : SimpleGraph V} {c : G.EdgeLabeling K}
    (hc : IsSetTriangleDistinguishing G c) : IsMultisetTriangleDistinguishing G c :=
  fun _ _ h₁ h₂ hm ↦ hc h₁ h₂ (triangleSetPalette_eq_of_multiset_eq hm)

/-- Every proper triangle-distinguishing coloring distinguishes triangles by sets. -/
theorem IsProperTriangleDistinguishing.isSet {G : SimpleGraph V} {c : G.EdgeLabeling K}
    (hc : IsProperTriangleDistinguishing G c) : IsSetTriangleDistinguishing G c := hc.2

/-- Every proper triangle-distinguishing coloring distinguishes triangles by multisets. -/
theorem IsProperTriangleDistinguishing.isMultiset {G : SimpleGraph V} {c : G.EdgeLabeling K}
    (hc : IsProperTriangleDistinguishing G c) : IsMultisetTriangleDistinguishing G c :=
  hc.2.isMultiset

/-- Post-composing with an injective color map preserves `IsMultisetTriangleDistinguishing`. -/
theorem IsMultisetTriangleDistinguishing.compRight_of_injective {G : SimpleGraph V}
    {c : G.EdgeLabeling K} (hc : IsMultisetTriangleDistinguishing G c) {g : K → K'}
    (hg : Function.Injective g) : IsMultisetTriangleDistinguishing G (c.compRight g) := by
  intro T₁ T₂ h₁ h₂ heq
  rw [triangleMultisetPalette_compRight, triangleMultisetPalette_compRight] at heq
  exact hc h₁ h₂ (Multiset.map_injective hg heq)

/-- Post-composing with an injective color map preserves `IsSetTriangleDistinguishing`. -/
theorem IsSetTriangleDistinguishing.compRight_of_injective {G : SimpleGraph V}
    {c : G.EdgeLabeling K} (hc : IsSetTriangleDistinguishing G c) {g : K → K'}
    (hg : Function.Injective g) : IsSetTriangleDistinguishing G (c.compRight g) := by
  intro T₁ T₂ h₁ h₂ heq
  rw [triangleSetPalette_compRight, triangleSetPalette_compRight] at heq
  exact hc h₁ h₂ (Set.image_injective.mpr hg heq)

/-- Post-composing with an injective color map preserves `IsProperTriangleDistinguishing`. -/
theorem IsProperTriangleDistinguishing.compRight_of_injective {G : SimpleGraph V}
    {c : G.EdgeLabeling K} (hc : IsProperTriangleDistinguishing G c) {g : K → K'}
    (hg : Function.Injective g) : IsProperTriangleDistinguishing G (c.compRight g) :=
  ⟨hc.1.compRight_of_injective hg, hc.2.compRight_of_injective hg⟩

/-- Pulling back along an injective graph homomorphism preserves
`IsMultisetTriangleDistinguishing`. -/
theorem IsMultisetTriangleDistinguishing.pullback_of_injective {G' : SimpleGraph W}
    {G : SimpleGraph V} {c : G.EdgeLabeling K} (hc : IsMultisetTriangleDistinguishing G c)
    (f : G' →g G) (hf : Function.Injective f) :
    IsMultisetTriangleDistinguishing G' (c.pullback f) := by
  intro T₁ T₂ h₁ h₂ heq
  rw [triangleMultisetPalette_pullback c f hf h₁, triangleMultisetPalette_pullback c f hf h₂] at heq
  exact Finset.map_injective ⟨f, hf⟩ (hc _ _ heq)

/-- Pulling back along an injective graph homomorphism preserves
`IsSetTriangleDistinguishing`. -/
theorem IsSetTriangleDistinguishing.pullback_of_injective {G' : SimpleGraph W}
    {G : SimpleGraph V} {c : G.EdgeLabeling K} (hc : IsSetTriangleDistinguishing G c)
    (f : G' →g G) (hf : Function.Injective f) :
    IsSetTriangleDistinguishing G' (c.pullback f) := by
  intro T₁ T₂ h₁ h₂ heq
  rw [triangleSetPalette_pullback c f hf h₁, triangleSetPalette_pullback c f hf h₂] at heq
  exact Finset.map_injective ⟨f, hf⟩ (hc _ _ heq)

/-- Pulling back along an injective graph homomorphism preserves
`IsProperTriangleDistinguishing`. -/
theorem IsProperTriangleDistinguishing.pullback_of_injective {G' : SimpleGraph W}
    {G : SimpleGraph V} {c : G.EdgeLabeling K} (hc : IsProperTriangleDistinguishing G c)
    (f : G' →g G) (hf : Function.Injective f) :
    IsProperTriangleDistinguishing G' (c.pullback f) :=
  ⟨hc.1.pullback_of_injective f hf, hc.2.pullback_of_injective f hf⟩

/-- Deleting edges preserves `IsMultisetTriangleDistinguishing`. -/
theorem IsMultisetTriangleDistinguishing.mono {G H : SimpleGraph V} (h : H ≤ G)
    {c : G.EdgeLabeling K} (hc : IsMultisetTriangleDistinguishing G c) :
    IsMultisetTriangleDistinguishing H (c.pullback (Hom.ofLE h)) :=
  hc.pullback_of_injective (Hom.ofLE h) Function.injective_id

/-- Deleting edges preserves `IsSetTriangleDistinguishing`. -/
theorem IsSetTriangleDistinguishing.mono {G H : SimpleGraph V} (h : H ≤ G)
    {c : G.EdgeLabeling K} (hc : IsSetTriangleDistinguishing G c) :
    IsSetTriangleDistinguishing H (c.pullback (Hom.ofLE h)) :=
  hc.pullback_of_injective (Hom.ofLE h) Function.injective_id

/-- Deleting edges preserves `IsProperTriangleDistinguishing`. -/
theorem IsProperTriangleDistinguishing.mono {G H : SimpleGraph V} (h : H ≤ G)
    {c : G.EdgeLabeling K} (hc : IsProperTriangleDistinguishing G c) :
    IsProperTriangleDistinguishing H (c.pullback (Hom.ofLE h)) :=
  hc.pullback_of_injective (Hom.ofLE h) Function.injective_id

end Distinguishing

/-! ### Triangle-distinguishing `k`-colorability -/

section Colorable

variable {V W K : Type*}

/-- `G` admits a multiset-triangle-distinguishing edge coloring using `k` colors. -/
def MultisetTriangleColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : G.EdgeLabeling (Fin k), IsMultisetTriangleDistinguishing G c

lemma multisetTriangleColorable_def (G : SimpleGraph V) (k : ℕ) :
    MultisetTriangleColorable G k =
      ∃ c : G.EdgeLabeling (Fin k), IsMultisetTriangleDistinguishing G c := by
  rfl

theorem multisetTriangleColorable_iff {G : SimpleGraph V} {k : ℕ} :
    MultisetTriangleColorable G k ↔
      ∃ c : G.EdgeLabeling (Fin k), IsMultisetTriangleDistinguishing G c := Iff.rfl

/-- `G` admits a set-triangle-distinguishing edge coloring using `k` colors. -/
def SetTriangleColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : G.EdgeLabeling (Fin k), IsSetTriangleDistinguishing G c

lemma setTriangleColorable_def (G : SimpleGraph V) (k : ℕ) :
    SetTriangleColorable G k =
      ∃ c : G.EdgeLabeling (Fin k), IsSetTriangleDistinguishing G c := by
  rfl

theorem setTriangleColorable_iff {G : SimpleGraph V} {k : ℕ} :
    SetTriangleColorable G k ↔
      ∃ c : G.EdgeLabeling (Fin k), IsSetTriangleDistinguishing G c := Iff.rfl

/-- `G` admits a proper triangle-distinguishing edge coloring using `k` colors. -/
def ProperTriangleColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : G.EdgeLabeling (Fin k), IsProperTriangleDistinguishing G c

lemma properTriangleColorable_def (G : SimpleGraph V) (k : ℕ) :
    ProperTriangleColorable G k =
      ∃ c : G.EdgeLabeling (Fin k), IsProperTriangleDistinguishing G c := by
  rfl

theorem properTriangleColorable_iff {G : SimpleGraph V} {k : ℕ} :
    ProperTriangleColorable G k ↔
      ∃ c : G.EdgeLabeling (Fin k), IsProperTriangleDistinguishing G c := Iff.rfl

/-- Monotonicity of `MultisetTriangleColorable` in the number of colors. -/
theorem MultisetTriangleColorable.mono_colors {G : SimpleGraph V} {k m : ℕ} (hkm : k ≤ m)
    (h : MultisetTriangleColorable G k) : MultisetTriangleColorable G m :=
  let ⟨c, hc⟩ := h
  ⟨c.compRight (Fin.castLE hkm), hc.compRight_of_injective (Fin.castLE_injective hkm)⟩

/-- Monotonicity of `SetTriangleColorable` in the number of colors. -/
theorem SetTriangleColorable.mono_colors {G : SimpleGraph V} {k m : ℕ} (hkm : k ≤ m)
    (h : SetTriangleColorable G k) : SetTriangleColorable G m :=
  let ⟨c, hc⟩ := h
  ⟨c.compRight (Fin.castLE hkm), hc.compRight_of_injective (Fin.castLE_injective hkm)⟩

/-- Monotonicity of `ProperTriangleColorable` in the number of colors. -/
theorem ProperTriangleColorable.mono_colors {G : SimpleGraph V} {k m : ℕ} (hkm : k ≤ m)
    (h : ProperTriangleColorable G k) : ProperTriangleColorable G m :=
  let ⟨c, hc⟩ := h
  ⟨c.compRight (Fin.castLE hkm), hc.compRight_of_injective (Fin.castLE_injective hkm)⟩

/-- Pulling back `MultisetTriangleColorable` along an injective graph homomorphism. -/
theorem MultisetTriangleColorable.pullback_of_injective {G' : SimpleGraph W} {G : SimpleGraph V}
    {k : ℕ} (h : MultisetTriangleColorable G k) (f : G' →g G) (hf : Function.Injective f) :
    MultisetTriangleColorable G' k :=
  let ⟨c, hc⟩ := h; ⟨c.pullback f, hc.pullback_of_injective f hf⟩

/-- Pulling back `SetTriangleColorable` along an injective graph homomorphism. -/
theorem SetTriangleColorable.pullback_of_injective {G' : SimpleGraph W} {G : SimpleGraph V}
    {k : ℕ} (h : SetTriangleColorable G k) (f : G' →g G) (hf : Function.Injective f) :
    SetTriangleColorable G' k :=
  let ⟨c, hc⟩ := h; ⟨c.pullback f, hc.pullback_of_injective f hf⟩

/-- Pulling back `ProperTriangleColorable` along an injective graph homomorphism. -/
theorem ProperTriangleColorable.pullback_of_injective {G' : SimpleGraph W} {G : SimpleGraph V}
    {k : ℕ} (h : ProperTriangleColorable G k) (f : G' →g G) (hf : Function.Injective f) :
    ProperTriangleColorable G' k :=
  let ⟨c, hc⟩ := h; ⟨c.pullback f, hc.pullback_of_injective f hf⟩

/-- Subgraph monotonicity for `MultisetTriangleColorable`. -/
theorem MultisetTriangleColorable.mono_graph {G H : SimpleGraph V} (hle : H ≤ G) {k : ℕ}
    (h : MultisetTriangleColorable G k) : MultisetTriangleColorable H k :=
  h.pullback_of_injective (Hom.ofLE hle) Function.injective_id

/-- Subgraph monotonicity for `SetTriangleColorable`. -/
theorem SetTriangleColorable.mono_graph {G H : SimpleGraph V} (hle : H ≤ G) {k : ℕ}
    (h : SetTriangleColorable G k) : SetTriangleColorable H k :=
  h.pullback_of_injective (Hom.ofLE hle) Function.injective_id

/-- Subgraph monotonicity for `ProperTriangleColorable`. -/
theorem ProperTriangleColorable.mono_graph {G H : SimpleGraph V} (hle : H ≤ G) {k : ℕ}
    (h : ProperTriangleColorable G k) : ProperTriangleColorable H k :=
  h.pullback_of_injective (Hom.ofLE hle) Function.injective_id

/-- Set-triangle-colorability implies multiset-triangle-colorability. -/
theorem SetTriangleColorable.toMultiset {G : SimpleGraph V} {k : ℕ}
    (h : SetTriangleColorable G k) : MultisetTriangleColorable G k :=
  let ⟨c, hc⟩ := h; ⟨c, hc.isMultiset⟩

/-- Proper triangle-colorability implies set-triangle-colorability. -/
theorem ProperTriangleColorable.toSet {G : SimpleGraph V} {k : ℕ}
    (h : ProperTriangleColorable G k) : SetTriangleColorable G k :=
  let ⟨c, hc⟩ := h; ⟨c, hc.isSet⟩

/-- Any multiset-triangle-distinguishing coloring with a finite color type `K` yields
`MultisetTriangleColorable G (Fintype.card K)`. -/
theorem IsMultisetTriangleDistinguishing.colorable [Fintype K] {G : SimpleGraph V}
    {c : G.EdgeLabeling K} (hc : IsMultisetTriangleDistinguishing G c) :
    MultisetTriangleColorable G (Fintype.card K) :=
  ⟨c.compRight (Fintype.equivFin K), hc.compRight_of_injective (Fintype.equivFin K).injective⟩

/-- Any set-triangle-distinguishing coloring with a finite color type `K` yields
`SetTriangleColorable G (Fintype.card K)`. -/
theorem IsSetTriangleDistinguishing.colorable [Fintype K] {G : SimpleGraph V}
    {c : G.EdgeLabeling K} (hc : IsSetTriangleDistinguishing G c) :
    SetTriangleColorable G (Fintype.card K) :=
  ⟨c.compRight (Fintype.equivFin K), hc.compRight_of_injective (Fintype.equivFin K).injective⟩

/-- Any proper triangle-distinguishing coloring with a finite color type `K` yields
`ProperTriangleColorable G (Fintype.card K)`. -/
theorem IsProperTriangleDistinguishing.colorable [Fintype K] {G : SimpleGraph V}
    {c : G.EdgeLabeling K} (hc : IsProperTriangleDistinguishing G c) :
    ProperTriangleColorable G (Fintype.card K) :=
  ⟨c.compRight (Fintype.equivFin K), hc.compRight_of_injective (Fintype.equivFin K).injective⟩

/-- Graph isomorphisms preserve `MultisetTriangleColorable`. -/
theorem iso_multisetTriangleColorable_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G ≃g G') {k : ℕ} : MultisetTriangleColorable G k ↔ MultisetTriangleColorable G' k :=
  ⟨fun h ↦ h.pullback_of_injective f.symm.toHom f.symm.injective,
    fun h ↦ h.pullback_of_injective f.toHom f.injective⟩

/-- Graph isomorphisms preserve `SetTriangleColorable`. -/
theorem iso_setTriangleColorable_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G ≃g G') {k : ℕ} : SetTriangleColorable G k ↔ SetTriangleColorable G' k :=
  ⟨fun h ↦ h.pullback_of_injective f.symm.toHom f.symm.injective,
    fun h ↦ h.pullback_of_injective f.toHom f.injective⟩

/-- Graph isomorphisms preserve `ProperTriangleColorable`. -/
theorem iso_properTriangleColorable_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G ≃g G') {k : ℕ} : ProperTriangleColorable G k ↔ ProperTriangleColorable G' k :=
  ⟨fun h ↦ h.pullback_of_injective f.symm.toHom f.symm.injective,
    fun h ↦ h.pullback_of_injective f.toHom f.injective⟩

end Colorable

/-! ### The invariants `τ_m`, `τ_s`, and `τ'` -/

section Invariants

variable {V W : Type*}

/-- The smallest number of colors in a general edge coloring of `G` distinguishing all triangles
by multisets (`τ_m(G)`), valued in `ℕ∞`. -/
noncomputable def tauMultiset (G : SimpleGraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred (MultisetTriangleColorable G), (n : ℕ∞)

lemma tauMultiset_def (G : SimpleGraph V) :
    tauMultiset G = ⨅ n ∈ Set.ofPred (MultisetTriangleColorable G), (n : ℕ∞) := by
  rfl

/-- The smallest number of colors in a general edge coloring of `G` distinguishing all triangles
by sets (`τ_s(G)`), valued in `ℕ∞`. -/
noncomputable def tauSet (G : SimpleGraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred (SetTriangleColorable G), (n : ℕ∞)

lemma tauSet_def (G : SimpleGraph V) :
    tauSet G = ⨅ n ∈ Set.ofPred (SetTriangleColorable G), (n : ℕ∞) := by
  rfl

/-- The smallest number of colors in a proper edge coloring of `G` distinguishing all triangles
(`τ'(G)`), valued in `ℕ∞`. -/
noncomputable def tauPrime (G : SimpleGraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred (ProperTriangleColorable G), (n : ℕ∞)

lemma tauPrime_def (G : SimpleGraph V) :
    tauPrime G = ⨅ n ∈ Set.ofPred (ProperTriangleColorable G), (n : ℕ∞) := by
  rfl

/-- Complete-graph specialization `τ_m(n) := τ_m(K_n)`. -/
noncomputable def tauMultisetComplete (n : ℕ) : ℕ∞ :=
  tauMultiset (⊤ : SimpleGraph (Fin n))

lemma tauMultisetComplete_def (n : ℕ) :
    tauMultisetComplete n = tauMultiset (⊤ : SimpleGraph (Fin n)) := by
  rfl

/-- Complete-graph specialization `τ_s(n) := τ_s(K_n)`. -/
noncomputable def tauSetComplete (n : ℕ) : ℕ∞ :=
  tauSet (⊤ : SimpleGraph (Fin n))

lemma tauSetComplete_def (n : ℕ) :
    tauSetComplete n = tauSet (⊤ : SimpleGraph (Fin n)) := by
  rfl

/-- Complete-graph specialization `τ'(n) := τ'(K_n)`. -/
noncomputable def tauPrimeComplete (n : ℕ) : ℕ∞ :=
  tauPrime (⊤ : SimpleGraph (Fin n))

lemma tauPrimeComplete_def (n : ℕ) :
    tauPrimeComplete n = tauPrime (⊤ : SimpleGraph (Fin n)) := by
  rfl

private theorem le_iInf_colorable_iff {P : ℕ → Prop} {k : ℕ} :
    (k : ℕ∞) ≤ (⨅ n ∈ Set.ofPred P, (n : ℕ∞)) ↔ ∀ m, P m → k ≤ m := by
  simp

private theorem iInf_colorable_le_iff {P : ℕ → Prop} (hmono : ∀ {a b}, a ≤ b → P a → P b)
    {k : ℕ} : (⨅ n ∈ Set.ofPred P, (n : ℕ∞)) ≤ k ↔ P k := by
  refine ⟨fun h ↦ ?_, fun hk ↦ iInf₂_le k hk⟩
  have hne : (⨅ n ∈ Set.ofPred P, (n : ℕ∞)) ≠ ⊤ := (lt_of_le_of_lt h (ENat.natCast_lt_top k)).ne
  obtain ⟨m, hm⟩ : ∃ n, P n := by
    by_contra! hall
    exact hne (by simp [hall])
  have hne_set : {n' : ℕ | P n'}.Nonempty := ⟨m, hm⟩
  have hs : (⨅ n ∈ Set.ofPred P, (n : ℕ∞)) = ((sInf {n' : ℕ | P n'} : ℕ) : ℕ∞) :=
    (ENat.natCast_sInf hne_set).symm
  rw [hs, Nat.cast_le] at h
  exact hmono h (Nat.sInf_mem hne_set)

theorem le_tauMultiset_iff {G : SimpleGraph V} {k : ℕ} :
    (k : ℕ∞) ≤ tauMultiset G ↔ ∀ m, MultisetTriangleColorable G m → k ≤ m :=
  le_iInf_colorable_iff

theorem tauMultiset_le_iff {G : SimpleGraph V} {k : ℕ} :
    tauMultiset G ≤ k ↔ MultisetTriangleColorable G k :=
  iInf_colorable_le_iff (fun hkm h ↦ h.mono_colors hkm)

theorem tauMultiset_eq_succ_iff {G : SimpleGraph V} {k : ℕ} :
    tauMultiset G = ((k + 1 : ℕ) : ℕ∞) ↔
      MultisetTriangleColorable G (k + 1) ∧ ¬ MultisetTriangleColorable G k := by
  constructor
  · intro heq
    refine ⟨tauMultiset_le_iff.mp heq.le, fun hk ↦ ?_⟩
    have hle : ((k + 1 : ℕ) : ℕ∞) ≤ k := heq ▸ tauMultiset_le_iff.mpr hk
    exact Nat.not_succ_le_self k (Nat.cast_le.mp hle)
  · rintro ⟨h1, h0⟩
    refine le_antisymm (tauMultiset_le_iff.mpr h1) (le_tauMultiset_iff.mpr fun m hm ↦ ?_)
    by_contra! hlt
    exact h0 (hm.mono_colors (Nat.le_of_lt_succ hlt))

theorem le_tauSet_iff {G : SimpleGraph V} {k : ℕ} :
    (k : ℕ∞) ≤ tauSet G ↔ ∀ m, SetTriangleColorable G m → k ≤ m :=
  le_iInf_colorable_iff

theorem tauSet_le_iff {G : SimpleGraph V} {k : ℕ} :
    tauSet G ≤ k ↔ SetTriangleColorable G k :=
  iInf_colorable_le_iff (fun hkm h ↦ h.mono_colors hkm)

theorem tauSet_eq_succ_iff {G : SimpleGraph V} {k : ℕ} :
    tauSet G = ((k + 1 : ℕ) : ℕ∞) ↔
      SetTriangleColorable G (k + 1) ∧ ¬ SetTriangleColorable G k := by
  constructor
  · intro heq
    refine ⟨tauSet_le_iff.mp heq.le, fun hk ↦ ?_⟩
    have hle : ((k + 1 : ℕ) : ℕ∞) ≤ k := heq ▸ tauSet_le_iff.mpr hk
    exact Nat.not_succ_le_self k (Nat.cast_le.mp hle)
  · rintro ⟨h1, h0⟩
    refine le_antisymm (tauSet_le_iff.mpr h1) (le_tauSet_iff.mpr fun m hm ↦ ?_)
    by_contra! hlt
    exact h0 (hm.mono_colors (Nat.le_of_lt_succ hlt))

theorem le_tauPrime_iff {G : SimpleGraph V} {k : ℕ} :
    (k : ℕ∞) ≤ tauPrime G ↔ ∀ m, ProperTriangleColorable G m → k ≤ m :=
  le_iInf_colorable_iff

theorem tauPrime_le_iff {G : SimpleGraph V} {k : ℕ} :
    tauPrime G ≤ k ↔ ProperTriangleColorable G k :=
  iInf_colorable_le_iff (fun hkm h ↦ h.mono_colors hkm)

theorem tauPrime_eq_succ_iff {G : SimpleGraph V} {k : ℕ} :
    tauPrime G = ((k + 1 : ℕ) : ℕ∞) ↔
      ProperTriangleColorable G (k + 1) ∧ ¬ ProperTriangleColorable G k := by
  constructor
  · intro heq
    refine ⟨tauPrime_le_iff.mp heq.le, fun hk ↦ ?_⟩
    have hle : ((k + 1 : ℕ) : ℕ∞) ≤ k := heq ▸ tauPrime_le_iff.mpr hk
    exact Nat.not_succ_le_self k (Nat.cast_le.mp hle)
  · rintro ⟨h1, h0⟩
    refine le_antisymm (tauPrime_le_iff.mpr h1) (le_tauPrime_iff.mpr fun m hm ↦ ?_)
    by_contra! hlt
    exact h0 (hm.mono_colors (Nat.le_of_lt_succ hlt))

/-- Subgraph monotonicity for `τ_m`: removing edges cannot increase `τ_m(G)`. -/
theorem tauMultiset_mono {G H : SimpleGraph V} (hle : H ≤ G) :
    tauMultiset H ≤ tauMultiset G :=
  le_iInf₂ fun n hn ↦ iInf₂_le n (hn.mono_graph hle)

/-- Subgraph monotonicity for `τ_s`: removing edges cannot increase `τ_s(G)`. -/
theorem tauSet_mono {G H : SimpleGraph V} (hle : H ≤ G) :
    tauSet H ≤ tauSet G :=
  le_iInf₂ fun n hn ↦ iInf₂_le n (hn.mono_graph hle)

/-- Subgraph monotonicity for `τ'`: removing edges cannot increase `τ'(G)`. -/
theorem tauPrime_mono {G H : SimpleGraph V} (hle : H ≤ G) :
    tauPrime H ≤ tauPrime G :=
  le_iInf₂ fun n hn ↦ iInf₂_le n (hn.mono_graph hle)

/-- Graph isomorphisms preserve `τ_m`. -/
theorem iso_tauMultiset_eq {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G') :
    tauMultiset G = tauMultiset G' := by
  simp only [tauMultiset_def]
  exact iInf_congr fun k ↦ by simp only [Set.mem_ofPred_eq, iso_multisetTriangleColorable_iff f]

/-- Graph isomorphisms preserve `τ_s`. -/
theorem iso_tauSet_eq {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G') :
    tauSet G = tauSet G' := by
  simp only [tauSet_def]
  exact iInf_congr fun k ↦ by simp only [Set.mem_ofPred_eq, iso_setTriangleColorable_iff f]

/-- Graph isomorphisms preserve `τ'`. -/
theorem iso_tauPrime_eq {G : SimpleGraph V} {G' : SimpleGraph W} (f : G ≃g G') :
    tauPrime G = tauPrime G' := by
  simp only [tauPrime_def]
  exact iInf_congr fun k ↦ by simp only [Set.mem_ofPred_eq, iso_properTriangleColorable_iff f]

/-- Every finite graph `G` satisfies `τ_m(G) ≤ τ_m(|V|)`. -/
theorem tauMultiset_le_tauMultisetComplete [Fintype V] (G : SimpleGraph V) :
    tauMultiset G ≤ tauMultisetComplete (Fintype.card V) := by
  have h1 : tauMultiset G ≤ tauMultiset (⊤ : SimpleGraph V) := tauMultiset_mono le_top
  have h2 : tauMultiset (⊤ : SimpleGraph V) = tauMultisetComplete (Fintype.card V) :=
    iso_tauMultiset_eq (Iso.completeGraph (Fintype.equivFin V))
  exact h1.trans_eq h2

/-- Every finite graph `G` satisfies `τ_s(G) ≤ τ_s(|V|)`. -/
theorem tauSet_le_tauSetComplete [Fintype V] (G : SimpleGraph V) :
    tauSet G ≤ tauSetComplete (Fintype.card V) := by
  have h1 : tauSet G ≤ tauSet (⊤ : SimpleGraph V) := tauSet_mono le_top
  have h2 : tauSet (⊤ : SimpleGraph V) = tauSetComplete (Fintype.card V) :=
    iso_tauSet_eq (Iso.completeGraph (Fintype.equivFin V))
  exact h1.trans_eq h2

/-- Every finite graph `G` satisfies `τ'(G) ≤ τ'(|V|)`. -/
theorem tauPrime_le_tauPrimeComplete [Fintype V] (G : SimpleGraph V) :
    tauPrime G ≤ tauPrimeComplete (Fintype.card V) := by
  have h1 : tauPrime G ≤ tauPrime (⊤ : SimpleGraph V) := tauPrime_mono le_top
  have h2 : tauPrime (⊤ : SimpleGraph V) = tauPrimeComplete (Fintype.card V) :=
    iso_tauPrime_eq (Iso.completeGraph (Fintype.equivFin V))
  exact h1.trans_eq h2

/-- For every graph `G`, `τ_m(G) ≤ τ_s(G)`. -/
theorem tauMultiset_le_tauSet (G : SimpleGraph V) : tauMultiset G ≤ tauSet G :=
  le_iInf₂ fun n hn ↦ iInf₂_le n hn.toMultiset

/-- For every graph `G`, `τ_s(G) ≤ τ'(G)`. -/
theorem tauSet_le_tauPrime (G : SimpleGraph V) : tauSet G ≤ tauPrime G :=
  le_iInf₂ fun n hn ↦ iInf₂_le n hn.toSet

/-- For every graph `G`, `τ_m(G) ≤ τ'(G)`. -/
theorem tauMultiset_le_tauPrime (G : SimpleGraph V) : tauMultiset G ≤ tauPrime G :=
  (tauMultiset_le_tauSet G).trans (tauSet_le_tauPrime G)

/-- For every `n : ℕ`, `τ_m(n) ≤ τ_s(n) ≤ τ'(n)` (Section 3 of the paper). -/
theorem tauMultisetComplete_le_tauSetComplete_le_tauPrimeComplete (n : ℕ) :
    tauMultisetComplete n ≤ tauSetComplete n ∧ tauSetComplete n ≤ tauPrimeComplete n :=
  ⟨tauMultiset_le_tauSet _, tauSet_le_tauPrime _⟩

end Invariants

end Papers.arxiv_2407_19050
