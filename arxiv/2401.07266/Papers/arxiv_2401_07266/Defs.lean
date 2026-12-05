module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Dheer Noal Desai, Michael Tait,
   "A general theorem in spectral extremal graph theory", arXiv:2401.07266,
   https://arxiv.org/abs/2401.07266. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.FamilyExtremal
public import PaperLib.Combinatorics.SpectralGraph.BipartiteExtremal

/-!
# Arbitrary-Vertex Extremal Predicates and Linear Turán Bounds

Arbitrary-vertex-type extremal and spectral extremal membership predicates and linear Turán-growth
helpers supporting the formalization of Byrne, Desai, and Tait, *A general theorem in spectral
extremal graph theory* (`arXiv:2401.07266`, `main2.tex`, Section 1.1–1.2):

1. **Arbitrary-vertex-type extremal predicates**: `IsGraphInEX`, `IsGraphInEXConnected`,
   `IsGraphInEXContains`, `IsGraphInSPEX`, and `IsGraphInSPEXAlpha` on arbitrary `[Fintype V]`,
   with `SimpleGraph.Iso` invariance, `SimpleGraph.IsExtremal` bridges, spectral saturation
   bridges, and `@[simp]` identifications on `Fin n`.
2. **Asymptotic linear-growth characterization**: `exFamily_zero`, `exFamily_le_choose_two`, and
   `isBigO_exFamily_iff` equating `ex(n, ℱ) = O(n)` with a uniform positive linear bound
   `∃ C > 0, ∀ n, (exFamily n ℱ : ℝ) ≤ C * n`.

## Main declarations

- `Papers.«arxiv-2401.07266».IsGraphInEX`, `Papers.«arxiv-2401.07266».IsGraphInEXConnected`,
  `Papers.«arxiv-2401.07266».IsGraphInEXContains`, `Papers.«arxiv-2401.07266».IsGraphInSPEX`,
  `Papers.«arxiv-2401.07266».IsGraphInSPEXAlpha`
- `Papers.«arxiv-2401.07266».isGraphInEX_fin_iff`,
  `Papers.«arxiv-2401.07266».isGraphInEXConnected_fin_iff`,
  `Papers.«arxiv-2401.07266».isGraphInEXContains_fin_iff`,
  `Papers.«arxiv-2401.07266».isGraphInSPEX_fin_iff`,
  `Papers.«arxiv-2401.07266».isGraphInSPEXAlpha_fin_iff`
- `Papers.«arxiv-2401.07266».isGraphInEX_isExtremal_iff`,
  `Papers.«arxiv-2401.07266».isGraphInEXConnected_isExtremal_iff`,
  `Papers.«arxiv-2401.07266».isGraphInEXContains_isExtremal_iff`,
  `Papers.«arxiv-2401.07266».isGraphInSPEX_iff_forall_le`,
  `Papers.«arxiv-2401.07266».isGraphInSPEXAlpha_iff_forall_le`,
  `Papers.«arxiv-2401.07266».isFamilySaturated_of_isGraphInSPEX`,
  `Papers.«arxiv-2401.07266».isFamilySaturated_of_isGraphInSPEXAlpha`
- `Papers.«arxiv-2401.07266».isBigO_exFamily_iff`

## Source correspondence

Corresponds to `main2.tex` (`\label{Section Intro}`, Section 1.1
Notation and Section 1.2 Main results setup).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_07266

open Finset SimpleGraph

/-! ### 1. Arbitrary-Vertex-Type Extremal Membership Predicates -/

section ArbitraryVertexExtremal

private lemma card_edgeFinset_congr_dec {V : Type*} [Fintype V] {G : SimpleGraph V}
    (d₁ d₂ : DecidableRel G.Adj) :
    (@edgeFinset V G (@fintypeEdgeSet V G _ d₁)).card =
      (@edgeFinset V G (@fintypeEdgeSet V G _ d₂)).card := by
  have h : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _; subst h; rfl

private lemma adjSpectralRadius_congr_dec {V : Type*} [Fintype V] {G : SimpleGraph V}
    (d₁ d₂ : DecidableRel G.Adj) :
    @adjSpectralRadius V _ G d₁ = @adjSpectralRadius V _ G d₂ := by
  have h : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _; subst h; rfl

/-- Membership of an arbitrary finite simple graph `G` in `EX(n, ℱ)` (`n = Fintype.card V`). -/
def IsGraphInEX {V : Type*} [Fintype V] (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)))
    (G : SimpleGraph V) : Prop :=
  FamilyFree ℱ G ∧ (by classical exact G.edgeFinset.card) = exFamily (Fintype.card V) ℱ

/-- Membership of an arbitrary finite simple graph `G` in `EX_c(n, ℱ)` (`n = Fintype.card V`). -/
def IsGraphInEXConnected {V : Type*} [Fintype V] (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)))
    (G : SimpleGraph V) : Prop :=
  G.Connected ∧ FamilyFree ℱ G ∧
    (by classical exact G.edgeFinset.card) = exConnected (Fintype.card V) ℱ

/-- Membership of an arbitrary finite simple graph `G` in `EX^{H₀}(n, ℱ)` (`n = Fintype.card V`).
-/
def IsGraphInEXContains {V W : Type*} [Fintype V] (H₀ : SimpleGraph W)
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (G : SimpleGraph V) : Prop :=
  H₀ ⊑ G ∧ FamilyFree ℱ G ∧
    (by classical exact G.edgeFinset.card) = exContains (Fintype.card V) H₀ ℱ

/-- Membership of an arbitrary finite simple graph `G` in `SPEX(n, ℱ)` (`n = Fintype.card V`). -/
def IsGraphInSPEX {V : Type*} [Fintype V] (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)))
    (G : SimpleGraph V) : Prop :=
  FamilyFree ℱ G ∧ (by classical exact G.adjSpectralRadius) = spexFamily (Fintype.card V) ℱ

/-- Membership of an arbitrary finite simple graph `G` in `SPEX_α(n, ℱ)` (`n = Fintype.card V`). -/
def IsGraphInSPEXAlpha {V : Type*} [Fintype V] (α : ℝ)
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (G : SimpleGraph V) : Prop :=
  FamilyFree ℱ G ∧
    (by classical exact G.convexAdjSpectralRadius α) = spexAlphaFamily (Fintype.card V) α ℱ

theorem isGraphInEX_def {V : Type*} [Fintype V] (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)))
    (G : SimpleGraph V) : IsGraphInEX ℱ G = (FamilyFree ℱ G ∧
      (by classical exact G.edgeFinset.card) = exFamily (Fintype.card V) ℱ) := by rfl

theorem isGraphInEXConnected_def {V : Type*} [Fintype V]
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (G : SimpleGraph V) :
    IsGraphInEXConnected ℱ G = (G.Connected ∧ FamilyFree ℱ G ∧
      (by classical exact G.edgeFinset.card) = exConnected (Fintype.card V) ℱ) := by rfl

theorem isGraphInEXContains_def {V W : Type*} [Fintype V] (H₀ : SimpleGraph W)
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (G : SimpleGraph V) :
    IsGraphInEXContains H₀ ℱ G = (H₀ ⊑ G ∧ FamilyFree ℱ G ∧
      (by classical exact G.edgeFinset.card) = exContains (Fintype.card V) H₀ ℱ) := by rfl

theorem isGraphInSPEX_def {V : Type*} [Fintype V] (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)))
    (G : SimpleGraph V) : IsGraphInSPEX ℱ G = (FamilyFree ℱ G ∧
      (by classical exact G.adjSpectralRadius) = spexFamily (Fintype.card V) ℱ) := by rfl

theorem isGraphInSPEXAlpha_def {V : Type*} [Fintype V] (α : ℝ)
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (G : SimpleGraph V) :
    IsGraphInSPEXAlpha α ℱ G = (FamilyFree ℱ G ∧
      (by classical exact G.convexAdjSpectralRadius α) = spexAlphaFamily (Fintype.card V) α ℱ) := by
  rfl

@[grind =] theorem isGraphInEX_iff {V : Type*} [Fintype V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsGraphInEX ℱ G ↔ FamilyFree ℱ G ∧ G.edgeFinset.card = exFamily (Fintype.card V) ℱ := by
  classical exact and_congr_right fun _ ↦ by rw [card_edgeFinset_congr_dec]

@[grind =] theorem isGraphInEXConnected_iff {V : Type*} [Fintype V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsGraphInEXConnected ℱ G ↔
      G.Connected ∧ FamilyFree ℱ G ∧ G.edgeFinset.card = exConnected (Fintype.card V) ℱ := by
  classical exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by rw [card_edgeFinset_congr_dec]

@[grind =] theorem isGraphInEXContains_iff {V W : Type*} [Fintype V] {H₀ : SimpleGraph W}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsGraphInEXContains H₀ ℱ G ↔
      H₀ ⊑ G ∧ FamilyFree ℱ G ∧ G.edgeFinset.card = exContains (Fintype.card V) H₀ ℱ := by
  classical exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by rw [card_edgeFinset_congr_dec]

@[grind =] theorem isGraphInSPEX_iff {V : Type*} [Fintype V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsGraphInSPEX ℱ G ↔ FamilyFree ℱ G ∧ G.adjSpectralRadius = spexFamily (Fintype.card V) ℱ := by
  classical exact and_congr_right fun _ ↦ by rw [adjSpectralRadius_congr_dec]

@[grind =] theorem isGraphInSPEXAlpha_iff {V : Type*} [Fintype V] [DecidableEq V] {α : ℝ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsGraphInSPEXAlpha α ℱ G ↔
      FamilyFree ℱ G ∧ G.convexAdjSpectralRadius α = spexAlphaFamily (Fintype.card V) α ℱ := by
  classical exact and_congr_right fun _ ↦ by rw [convexAdjSpectralRadius_congr_decidable]

@[simp] theorem isGraphInEX_fin_iff {n : ℕ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G : SimpleGraph (Fin n)} : IsGraphInEX ℱ G ↔ G ∈ EXFamily n ℱ := by
  classical rw [isGraphInEX_iff, mem_EXFamily_iff, Fintype.card_fin]

@[simp] theorem isGraphInEXConnected_fin_iff {n : ℕ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G : SimpleGraph (Fin n)} : IsGraphInEXConnected ℱ G ↔ G ∈ EXConnected n ℱ := by
  classical rw [isGraphInEXConnected_iff, mem_EXConnected_iff, Fintype.card_fin]

@[simp] theorem isGraphInEXContains_fin_iff {n : ℕ} {W : Type*} {H₀ : SimpleGraph W}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph (Fin n)} :
    IsGraphInEXContains H₀ ℱ G ↔ G ∈ EXContains n H₀ ℱ := by
  classical rw [isGraphInEXContains_iff, mem_EXContains_iff, Fintype.card_fin]

@[simp] theorem isGraphInSPEX_fin_iff {n : ℕ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G : SimpleGraph (Fin n)} : IsGraphInSPEX ℱ G ↔ G ∈ SPEXFamily n ℱ := by
  classical rw [isGraphInSPEX_iff, mem_SPEXFamily_iff, Fintype.card_fin]

@[simp] theorem isGraphInSPEXAlpha_fin_iff {n : ℕ} {α : ℝ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph (Fin n)} :
    IsGraphInSPEXAlpha α ℱ G ↔ G ∈ SPEXAlphaFamily n α ℱ := by
  classical rw [isGraphInSPEXAlpha_iff, mem_SPEXAlphaFamily_iff, Fintype.card_fin]

@[simp] theorem isGraphInSPEXAlpha_zero {V : Type*} [Fintype V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} :
    IsGraphInSPEXAlpha 0 ℱ G ↔ IsGraphInSPEX ℱ G := by
  classical
  rw [isGraphInSPEXAlpha_iff, isGraphInSPEX_iff, convexAdjSpectralRadius_zero,
    spexAlphaFamily_zero]

/-- Isomorphism invariance of `IsGraphInEX`. -/
theorem isGraphInEX_iso_iff {V W : Type*} [Fintype V] [Fintype W]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsGraphInEX ℱ G ↔ IsGraphInEX ℱ H := by
  classical rw [isGraphInEX_def, isGraphInEX_def, e.familyFree_iff, e.card_edgeFinset_eq,
    Fintype.card_congr e.toEquiv]

/-- Isomorphism invariance of `IsGraphInEXConnected`. -/
theorem isGraphInEXConnected_iso_iff {V W : Type*} [Fintype V] [Fintype W]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsGraphInEXConnected ℱ G ↔ IsGraphInEXConnected ℱ H := by
  classical rw [isGraphInEXConnected_def, isGraphInEXConnected_def, e.connected_iff,
    e.familyFree_iff, e.card_edgeFinset_eq, Fintype.card_congr e.toEquiv]

/-- Isomorphism invariance of `IsGraphInEXContains`. -/
theorem isGraphInEXContains_iso_iff {V W U : Type*} [Fintype V] [Fintype W]
    {H₀ : SimpleGraph U} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    IsGraphInEXContains H₀ ℱ G ↔ IsGraphInEXContains H₀ ℱ H := by
  classical rw [isGraphInEXContains_def, isGraphInEXContains_def, isContained_congr_right e,
    e.familyFree_iff, e.card_edgeFinset_eq, Fintype.card_congr e.toEquiv]

/-- Isomorphism invariance of `IsGraphInSPEX`. -/
theorem isGraphInSPEX_iso_iff {V W : Type*} [Fintype V] [Fintype W]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsGraphInSPEX ℱ G ↔ IsGraphInSPEX ℱ H := by
  classical rw [isGraphInSPEX_def, isGraphInSPEX_def, e.familyFree_iff, e.adjSpectralRadius_eq,
    Fintype.card_congr e.toEquiv]

/-- Isomorphism invariance of `IsGraphInSPEXAlpha`. -/
theorem isGraphInSPEXAlpha_iso_iff {V W : Type*} [Fintype V] [Fintype W] {α : ℝ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsGraphInSPEXAlpha α ℱ G ↔ IsGraphInSPEXAlpha α ℱ H := by
  classical rw [isGraphInSPEXAlpha_def, isGraphInSPEXAlpha_def, e.familyFree_iff,
    e.convexAdjSpectralRadius_eq α, Fintype.card_congr e.toEquiv]

/-- Connected `ℱ`-free graphs on `V` have at most `exConnected (Fintype.card V) ℱ` edges. -/
theorem card_edgeFinset_le_exConnected_of_fintype {V : Type*} [Fintype V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hG : FamilyFree ℱ G) :
    G.edgeFinset.card ≤ exConnected (Fintype.card V) ℱ := by
  classical let φ := Iso.map (Fintype.equivFin V) G; rw [φ.card_edgeFinset_eq]
  exact card_edgeFinset_le_exConnected ((φ.connected_iff).mp hconn) ((φ.familyFree_iff).mp hG)

/-- `ℱ`-free graphs on `V` containing `H₀` have at most `exContains (Fintype.card V) H₀ ℱ` edges.
-/
theorem card_edgeFinset_le_exContains_of_fintype {V W : Type*} [Fintype V] {H₀ : SimpleGraph W}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hsub : H₀ ⊑ G) (hG : FamilyFree ℱ G) :
    G.edgeFinset.card ≤ exContains (Fintype.card V) H₀ ℱ := by
  classical let φ := Iso.map (Fintype.equivFin V) G; rw [φ.card_edgeFinset_eq]
  exact card_edgeFinset_le_exContains
    ((isContained_congr_right φ).mp hsub) ((φ.familyFree_iff).mp hG)

/-- `ℱ`-free graphs on `V` have adjacency spectral radius at most `spexFamily (Fintype.card V) ℱ`.
-/
theorem adjSpectralRadius_le_spexFamily_of_fintype {V : Type*} [Fintype V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : FamilyFree ℱ G) : G.adjSpectralRadius ≤ spexFamily (Fintype.card V) ℱ := by
  classical let φ := Iso.map (Fintype.equivFin V) G; rw [φ.adjSpectralRadius_eq]
  exact adjSpectralRadius_le_spexFamily ((φ.familyFree_iff).mp hG)

/-- `ℱ`-free graphs on `V` have `α`-spectral radius at most
`spexAlphaFamily (Fintype.card V) α ℱ`. -/
theorem convexAdjSpectralRadius_le_spexAlphaFamily_of_fintype {V : Type*} [Fintype V]
    [DecidableEq V] {α : ℝ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : FamilyFree ℱ G) :
    G.convexAdjSpectralRadius α ≤ spexAlphaFamily (Fintype.card V) α ℱ := by
  classical let φ := Iso.map (Fintype.equivFin V) G; rw [φ.convexAdjSpectralRadius_eq α]
  exact convexAdjSpectralRadius_le_spexAlphaFamily ((φ.familyFree_iff).mp hG)

private lemma isExtremal_fin_bridge {V : Type*} [Fintype V] (p : SimpleGraph V → Prop)
    (q : SimpleGraph (Fin (Fintype.card V)) → Prop) (supVal : ℕ)
    (hq : ∀ H : SimpleGraph (Fin (Fintype.card V)), q H ↔ p (H.comap (Fintype.equivFin V)))
    (hsup : ∀ ⦃G : SimpleGraph V⦄ [DecidableRel G.Adj], p G → G.edgeFinset.card ≤ supVal)
    (hsup_le : ∀ m : ℕ, (∀ ⦃H : SimpleGraph (Fin (Fintype.card V))⦄ [DecidableRel H.Adj],
      q H → H.edgeFinset.card ≤ m) → supVal ≤ m)
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    (p G ∧ G.edgeFinset.card = supVal) ↔ G.IsExtremal p := by
  refine ⟨fun ⟨hG, heq⟩ ↦ ⟨hG, fun K _ hK ↦ heq ▸ hsup hK⟩, fun ⟨hG, hmax⟩ ↦ ⟨hG, ?_⟩⟩
  refine le_antisymm (hsup hG) (hsup_le G.edgeFinset.card fun H _ hH ↦ ?_)
  let ψ := Iso.comap (Fintype.equivFin V) H; rw [← ψ.card_edgeFinset_eq]
  exact hmax ((hq H).mp hH)

private lemma realMax_fin_bridge {V : Type*} [Fintype V] (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)))
    (fV : ∀ G : SimpleGraph V, [DecidableRel G.Adj] → ℝ)
    (fFin : ∀ H : SimpleGraph (Fin (Fintype.card V)), [DecidableRel H.Adj] → ℝ)
    (hiso : ∀ (H : SimpleGraph (Fin (Fintype.card V))) [DecidableRel H.Adj]
      [DecidableRel (H.comap (Fintype.equivFin V)).Adj],
      fV (H.comap (Fintype.equivFin V)) = fFin H)
    (hub : ∀ ⦃G : SimpleGraph V⦄ [DecidableRel G.Adj], FamilyFree ℱ G → fV G ≤ (by
      classical
      exact if h : (Finset.univ.filter fun H : SimpleGraph (Fin (Fintype.card V)) ↦
          FamilyFree ℱ H).Nonempty
        then (Finset.univ.filter fun H : SimpleGraph (Fin (Fintype.card V)) ↦
          FamilyFree ℱ H).sup' h fun H ↦ fFin H else 0))
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    (FamilyFree ℱ G ∧ fV G = (by
      classical
      exact if h : (Finset.univ.filter fun H : SimpleGraph (Fin (Fintype.card V)) ↦
          FamilyFree ℱ H).Nonempty
        then (Finset.univ.filter fun H : SimpleGraph (Fin (Fintype.card V)) ↦
          FamilyFree ℱ H).sup' h fun H ↦ fFin H else 0)) ↔
      (FamilyFree ℱ G ∧ ∀ ⦃K : SimpleGraph V⦄ [DecidableRel K.Adj],
        FamilyFree ℱ K → fV K ≤ fV G) := by
  classical
  refine and_congr_right fun hG ↦ ⟨fun heq K _ hK ↦ heq ▸ hub hK, fun hmax ↦ ?_⟩
  refine le_antisymm (hub hG) ?_
  have hne : (Finset.univ.filter fun H : SimpleGraph (Fin (Fintype.card V)) ↦
      FamilyFree ℱ H).Nonempty := ⟨G.map (Fintype.equivFin V).toEmbedding, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ((Iso.map (Fintype.equivFin V) G).familyFree_iff).mp hG⟩⟩
  rw [dite_eq_left_of_eq_true (eq_true hne), Finset.sup'_le_iff]
  intro H hH; let ψ := Iso.comap (Fintype.equivFin V) H
  rw [← hiso H]; exact hmax ((ψ.familyFree_iff).mpr (Finset.mem_filter.mp hH).2)

/-- Equivalence between `IsGraphInEX ℱ G` and `G.IsExtremal (FamilyFree ℱ)`. -/
theorem isGraphInEX_isExtremal_iff {V : Type*} [Fintype V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsGraphInEX ℱ G ↔ G.IsExtremal (FamilyFree ℱ) := by
  rw [isGraphInEX_iff]
  exact isExtremal_fin_bridge (FamilyFree ℱ) (FamilyFree ℱ) (exFamily (Fintype.card V) ℱ)
    (fun H ↦ (Iso.comap (Fintype.equivFin V) H).familyFree_iff.symm)
    (fun _ _ h ↦ card_edgeFinset_le_exFamily_of_fintype h)
    (fun _ hm ↦ exFamily_le_iff.mpr fun H _ hH ↦ hm hH)

/-- Equivalence between `IsGraphInEXConnected ℱ G` and
`G.IsExtremal (fun K ↦ K.Connected ∧ FamilyFree ℱ K)`. -/
theorem isGraphInEXConnected_isExtremal_iff {V : Type*} [Fintype V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsGraphInEXConnected ℱ G ↔ G.IsExtremal (fun K ↦ K.Connected ∧ FamilyFree ℱ K) := by
  rw [isGraphInEXConnected_iff, ← and_assoc]
  exact isExtremal_fin_bridge (fun K ↦ K.Connected ∧ FamilyFree ℱ K)
    (fun H ↦ H.Connected ∧ FamilyFree ℱ H) (exConnected (Fintype.card V) ℱ)
    (fun H ↦ let ψ := Iso.comap (Fintype.equivFin V) H
      (and_congr ψ.connected_iff ψ.familyFree_iff).symm)
    (fun _ _ h ↦ card_edgeFinset_le_exConnected_of_fintype h.1 h.2)
    (fun _ hm ↦ by
      classical
      rw [exConnected_def, Finset.sup_le_iff]; intro H hH
      rw [card_edgeFinset_congr_dec _ (Classical.decRel H.Adj)]
      exact hm ⟨(Finset.mem_filter.mp hH).2.1, (Finset.mem_filter.mp hH).2.2⟩)

/-- Equivalence between `IsGraphInEXContains H₀ ℱ G` and
`G.IsExtremal (fun K ↦ H₀ ⊑ K ∧ FamilyFree ℱ K)`. -/
theorem isGraphInEXContains_isExtremal_iff {V W : Type*} [Fintype V] {H₀ : SimpleGraph W}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsGraphInEXContains H₀ ℱ G ↔ G.IsExtremal (fun K ↦ H₀ ⊑ K ∧ FamilyFree ℱ K) := by
  rw [isGraphInEXContains_iff, ← and_assoc]
  exact isExtremal_fin_bridge (fun K ↦ H₀ ⊑ K ∧ FamilyFree ℱ K)
    (fun H ↦ H₀ ⊑ H ∧ FamilyFree ℱ H) (exContains (Fintype.card V) H₀ ℱ)
    (fun H ↦ let ψ := Iso.comap (Fintype.equivFin V) H
      (and_congr (isContained_congr_right ψ) ψ.familyFree_iff).symm)
    (fun _ _ h ↦ card_edgeFinset_le_exContains_of_fintype h.1 h.2)
    (fun _ hm ↦ by
      classical
      rw [exContains_def, Finset.sup_le_iff]; intro H hH
      rw [card_edgeFinset_congr_dec _ (Classical.decRel H.Adj)]
      exact hm ⟨(Finset.mem_filter.mp hH).2.1, (Finset.mem_filter.mp hH).2.2⟩)

/-- Spectral maximality characterization of `IsGraphInSPEX`. -/
theorem isGraphInSPEX_iff_forall_le {V : Type*} [Fintype V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsGraphInSPEX ℱ G ↔ FamilyFree ℱ G ∧ ∀ ⦃K : SimpleGraph V⦄ [DecidableRel K.Adj],
      FamilyFree ℱ K → K.adjSpectralRadius ≤ G.adjSpectralRadius := by
  classical rw [isGraphInSPEX_iff, spexFamily_def]
  exact realMax_fin_bridge ℱ (fun K _ ↦ K.adjSpectralRadius) (fun H _ ↦ H.adjSpectralRadius)
    (fun H _ _ ↦ (Iso.comap (Fintype.equivFin V) H).adjSpectralRadius_eq)
    (fun _ _ hK ↦ (adjSpectralRadius_le_spexFamily_of_fintype hK).trans_eq
      (spexFamily_def (Fintype.card V) ℱ))

/-- `α`-spectral maximality characterization of `IsGraphInSPEXAlpha`. -/
theorem isGraphInSPEXAlpha_iff_forall_le {V : Type*} [Fintype V] [DecidableEq V] {α : ℝ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsGraphInSPEXAlpha α ℱ G ↔ FamilyFree ℱ G ∧ ∀ ⦃K : SimpleGraph V⦄ [DecidableRel K.Adj],
      FamilyFree ℱ K → K.convexAdjSpectralRadius α ≤ G.convexAdjSpectralRadius α := by
  classical rw [isGraphInSPEXAlpha_iff, spexAlphaFamily_def]
  exact realMax_fin_bridge ℱ (fun K _ ↦ K.convexAdjSpectralRadius α)
    (fun H _ ↦ H.convexAdjSpectralRadius α)
    (fun H _ _ ↦ (Iso.comap (Fintype.equivFin V) H).convexAdjSpectralRadius_eq α)
    (fun _ _ hK ↦ (convexAdjSpectralRadius_le_spexAlphaFamily_of_fintype hK).trans_eq
      (spexAlphaFamily_def (Fintype.card V) α ℱ))

/-- Every connected graph `G` satisfying `IsGraphInSPEX ℱ G` is `ℱ`-saturated. -/
theorem isFamilySaturated_of_isGraphInSPEX {V : Type*} [Fintype V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V}
    (hG : IsGraphInSPEX ℱ G) (hconn : G.Connected) : IsFamilySaturated ℱ G := by
  let φ := Iso.map (Fintype.equivFin V) G
  exact (φ.isFamilySaturated_iff).mpr (IsFamilySaturated.of_mem_SPEXFamily
    (isGraphInSPEX_fin_iff.mp ((isGraphInSPEX_iso_iff φ).mp hG)) ((φ.connected_iff).mp hconn))

/-- Every connected graph `G` satisfying `IsGraphInSPEXAlpha α ℱ G` with `0 ≤ α < 1` is
`ℱ`-saturated. -/
theorem isFamilySaturated_of_isGraphInSPEXAlpha {V : Type*} [Fintype V] {α : ℝ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V}
    (hG : IsGraphInSPEXAlpha α ℱ G) (hα0 : 0 ≤ α) (hα1 : α < 1) (hconn : G.Connected) :
    IsFamilySaturated ℱ G := by
  let φ := Iso.map (Fintype.equivFin V) G
  exact (φ.isFamilySaturated_iff).mpr (IsFamilySaturated.of_mem_SPEXAlphaFamily
    (isGraphInSPEXAlpha_fin_iff.mp ((isGraphInSPEXAlpha_iso_iff φ).mp hG)) hα0 hα1
    ((φ.connected_iff).mp hconn))

end ArbitraryVertexExtremal

/-! ### 2. Asymptotic Linear Turán Helper -/

section Asymptotics

/-- `exFamily 0 ℱ = 0` for every forbidden family `ℱ`. -/
theorem exFamily_zero (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) : exFamily 0 ℱ = 0 :=
  Nat.eq_zero_of_le_zero (exFamily_le_iff.mpr fun G _ _ ↦ by
    rw [Finset.eq_empty_of_isEmpty G.edgeFinset, Finset.card_empty])

/-- `exFamily n ℱ ≤ n.choose 2` for every `n : ℕ` and forbidden family `ℱ`. -/
theorem exFamily_le_choose_two (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    exFamily n ℱ ≤ n.choose 2 :=
  exFamily_le_iff.mpr fun G _ _ ↦ by
    simpa [Fintype.card_fin] using G.card_edgeFinset_le_card_choose_two

/-- Equivalence between `exFamily n ℱ = O(n)` and a global linear upper bound
`∃ C > 0, ∀ n, (exFamily n ℱ : ℝ) ≤ C * n`. -/
theorem isBigO_exFamily_iff (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    (fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (exFamily n ℱ : ℝ) ≤ C * (n : ℝ) := by
  constructor
  · intro h
    obtain ⟨c, hc, hev⟩ := Asymptotics.isBigO_iff'.mp h
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    refine ⟨max c (N : ℝ), lt_of_lt_of_le hc (le_max_left _ _), fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · have h1 := hN n hn
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    · have hlt : n < N := Nat.lt_of_not_ge hn
      have hch : n.choose 2 ≤ n * n := by
        have h2 : 2 * n.choose 2 = n * (n - 1) := by
          rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
        have hmul : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
        omega
      have hnat : exFamily n ℱ ≤ N * n :=
        (exFamily_le_choose_two n ℱ).trans (hch.trans (Nat.mul_le_mul_right n hlt.le))
      exact (Nat.cast_le (α := ℝ) |>.mpr hnat).trans (by
        push_cast; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  · rintro ⟨C, _, hC⟩
    exact Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun n ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact hC n)

end Asymptotics

end Papers.arxiv_2401_07266
