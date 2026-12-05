module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Krivelevich, Alan Lew, Peleg
   Michaeli, "Minimum degree conditions for graph rigidity", arXiv:2412.14364,
   https://arxiv.org/abs/2412.14364, DOI: https://doi.org/10.1112/blms.70279. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform

import PaperLib.Combinatorics.Regularity.CliqueRemoval
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma

/-!
# Bipartite Edit Distance, Pair Regularity, and Degree-Form Regularity Lemma

This module formalizes the bipartite edit-distance predicates, pair regularity and
super-regularity notions, super-regular sub-triple extraction, and the degree version of
Szemerédi's regularity lemma under standard Lean axioms on canonical `SimpleGraph` carriers:

1. **$\beta$-far and $\beta$-close to bipartite**: real-threshold predicates
   `IsBetaFarBipartite` and `IsBetaCloseBipartite` via `SimpleGraph.bipartiteDist`, with
   edge-deletion and vertex-bipartition characterizations.
2. **Pair density and regularity predicates**: `SimpleGraph.cutEdgeCount`, `pairDensity` (matching
   `SimpleGraph.edgeDensity`), and disjoint-pair predicates `IsEpsRegular`,
   `IsEpsDeltaRegular`, `IsEpsDeltaDense`, and `IsEpsDeltaSuperRegular`, together with symmetry,
   comparison with `SimpleGraph.IsUniform`, and density/super-regularity implications.
3. **Super-regular sub-triple extraction**: `exists_superRegular_subtriple` extracting an
   equi-sized `(2 * ε, δ - 4 * ε)`-super-regular sub-triple of size `M' ≥ (1 - 2 * ε) * M` from an
   `(ε, δ)`-regular triple of size `M`.
4. **Degree version of Szemerédi's regularity lemma**: `regularityBound` and
   `szemeredi_regularity_degree_version`, producing an equitable cluster family with small
   exceptional set and a cleaned spanning subgraph with controlled degree loss.

## Main declarations

- `Papers.«arxiv-2412.14364».IsBetaFarBipartite`,
  `Papers.«arxiv-2412.14364».IsBetaCloseBipartite`,
  `Papers.«arxiv-2412.14364».isBetaFarBipartite_iff_forall_deleteEdges`,
  `Papers.«arxiv-2412.14364».isBetaCloseBipartite_iff_exists_deleteEdges`,
  `Papers.«arxiv-2412.14364».exists_bipartition_of_isBetaCloseBipartite`.
- `Papers.«arxiv-2412.14364».pairDensity`,
  `Papers.«arxiv-2412.14364».IsEpsRegular`, `Papers.«arxiv-2412.14364».IsEpsDeltaRegular`,
  `Papers.«arxiv-2412.14364».IsEpsDeltaDense`, `Papers.«arxiv-2412.14364».IsEpsDeltaSuperRegular`.
- `Papers.«arxiv-2412.14364».exists_superRegular_subtriple`.
- `Papers.«arxiv-2412.14364».regularityBound`,
  `Papers.«arxiv-2412.14364».szemeredi_regularity_degree_version`.

## Source correspondence

Corresponds to `dirac.tex`:
- Section 4 (`\label{sec:large}`, lines 846–850): `IsBetaFarBipartite`, `IsBetaCloseBipartite`,
  and edge-deletion / bipartition characterizations.
- Subsection 4.2 (lines 1209–1243): `SimpleGraph.cutEdgeCount`, `pairDensity`, `IsEpsRegular`,
  `IsEpsDeltaRegular`, `IsEpsDeltaDense`, `IsEpsDeltaSuperRegular`, and the density /
  super-regularity notes.
- Lemma `\label{lem:superreg:3}`: `exists_superRegular_subtriple`.
- Lemma `\label{lem:reg}`: `regularityBound`, `szemeredi_regularity_degree_version`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2412_14364

/-! ### 1. $\beta$-Far and $\beta$-Close to Bipartite -/

section BipartiteDistance

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite graph `G` on `n` vertices is `β`-far from being bipartite if at least `β * n ^ 2`
edges must be deleted from `G` to make it bipartite. -/
def IsBetaFarBipartite (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) : Prop :=
  β * (Fintype.card V : ℝ) ^ 2 ≤ (G.bipartiteDist : ℝ)

theorem isBetaFarBipartite_def (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) :
    IsBetaFarBipartite G β ↔ β * (Fintype.card V : ℝ) ^ 2 ≤ (G.bipartiteDist : ℝ) := Iff.rfl

@[simp, grind =]
theorem isBetaFarBipartite_iff {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} :
    IsBetaFarBipartite G β ↔ β * (Fintype.card V : ℝ) ^ 2 ≤ (G.bipartiteDist : ℝ) := Iff.rfl

/-- A finite graph `G` on `n` vertices is `β`-close to being bipartite if strictly fewer than
`β * n ^ 2` edges suffice to be deleted from `G` to make it bipartite. -/
def IsBetaCloseBipartite (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) : Prop :=
  (G.bipartiteDist : ℝ) < β * (Fintype.card V : ℝ) ^ 2

theorem isBetaCloseBipartite_def (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) :
    IsBetaCloseBipartite G β ↔ (G.bipartiteDist : ℝ) < β * (Fintype.card V : ℝ) ^ 2 := Iff.rfl

@[simp, grind =]
theorem isBetaCloseBipartite_iff {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} :
    IsBetaCloseBipartite G β ↔ (G.bipartiteDist : ℝ) < β * (Fintype.card V : ℝ) ^ 2 := Iff.rfl

/-- Logical negation of `IsBetaFarBipartite` is `IsBetaCloseBipartite`. -/
@[grind =]
theorem not_isBetaFarBipartite_iff {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} :
    ¬ IsBetaFarBipartite G β ↔ IsBetaCloseBipartite G β := by
  rw [isBetaFarBipartite_def, isBetaCloseBipartite_def, not_le]

/-- Logical negation of `IsBetaCloseBipartite` is `IsBetaFarBipartite`. -/
@[grind =]
theorem not_isBetaCloseBipartite_iff {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} :
    ¬ IsBetaCloseBipartite G β ↔ IsBetaFarBipartite G β := by
  rw [isBetaCloseBipartite_def, isBetaFarBipartite_def, not_lt]

/-- Monotonicity of `IsBetaCloseBipartite` in the proximity parameter `β`. -/
theorem IsBetaCloseBipartite.mono {G : SimpleGraph V} [DecidableRel G.Adj] {β₁ β₂ : ℝ}
    (hβ : β₁ ≤ β₂) (h : IsBetaCloseBipartite G β₁) : IsBetaCloseBipartite G β₂ := by
  rw [isBetaCloseBipartite_def] at h ⊢
  exact h.trans_le (mul_le_mul_of_nonneg_right hβ (sq_nonneg _))

/-- Antitonicity of `IsBetaFarBipartite` in the threshold `β`. -/
theorem IsBetaFarBipartite.anti {G : SimpleGraph V} [DecidableRel G.Adj] {β₁ β₂ : ℝ}
    (hβ : β₁ ≤ β₂) (h : IsBetaFarBipartite G β₂) : IsBetaFarBipartite G β₁ := by
  rw [isBetaFarBipartite_def] at h ⊢
  exact (mul_le_mul_of_nonneg_right hβ (sq_nonneg _)).trans h

/-- Characterization of `IsBetaFarBipartite` via edge deletions: every edge set `F` whose deletion
makes `G` bipartite has size at least `β * n ^ 2`. -/
theorem isBetaFarBipartite_iff_forall_deleteEdges {G : SimpleGraph V} [DecidableRel G.Adj]
    {β : ℝ} :
    IsBetaFarBipartite G β ↔
      ∀ F : Finset (Sym2 V), (G.deleteEdges (F : Set (Sym2 V))).IsBipartite →
        β * (Fintype.card V : ℝ) ^ 2 ≤ (F.card : ℝ) := by
  rw [isBetaFarBipartite_def]
  constructor
  · intro h F hbip
    have hclose : G.IsCloseToBipartite F.card := ⟨F, le_rfl, hbip⟩
    have hdist : G.bipartiteDist ≤ F.card :=
      (G.isCloseToBipartite_iff_bipartiteDist_le F.card).mp hclose
    exact h.trans (Nat.cast_le.mpr hdist)
  · intro h
    obtain ⟨F, hF_le, hbip⟩ := G.isCloseToBipartite_bipartiteDist
    exact (h F hbip).trans (Nat.cast_le.mpr hF_le)

/-- Characterization of `IsBetaCloseBipartite` via edge deletions: there exists an edge set `F` of
size strictly less than `β * n ^ 2` whose deletion makes `G` bipartite. -/
theorem isBetaCloseBipartite_iff_exists_deleteEdges {G : SimpleGraph V} [DecidableRel G.Adj]
    {β : ℝ} :
    IsBetaCloseBipartite G β ↔
      ∃ F : Finset (Sym2 V), (F.card : ℝ) < β * (Fintype.card V : ℝ) ^ 2 ∧
        (G.deleteEdges (F : Set (Sym2 V))).IsBipartite := by
  rw [← not_isBetaFarBipartite_iff, isBetaFarBipartite_iff_forall_deleteEdges]
  push Not
  exact exists_congr fun _ ↦ and_comm

/-- Every graph `G` that is `β`-close to being bipartite admits a vertex bipartition `(A, B)` whose
internal edges in `A` and `B` total strictly fewer than `β * n ^ 2`. -/
theorem exists_bipartition_of_isBetaCloseBipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    {β : ℝ} (h : IsBetaCloseBipartite G β) :
    ∃ A B : Finset V, SimpleGraph.IsBipartition A B ∧
      ((G.induce (A : Set V)).edgeFinset.card : ℝ) +
        ((G.induce (B : Set V)).edgeFinset.card : ℝ) < β * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨A, B, hmax⟩ := G.exists_isMaxCut
  refine ⟨A, B, hmax.1, ?_⟩
  have heq : ((G.induce (A : Set V)).edgeFinset.card : ℝ) +
      ((G.induce (B : Set V)).edgeFinset.card : ℝ) = (G.bipartiteDist : ℝ) := by
    exact_mod_cast hmax.card_edgeFinset_induce_add_eq_bipartiteDist
  rwa [heq, ← isBetaCloseBipartite_def]

end BipartiteDistance

/-! ### 2. Pair Density and Regularity Predicates -/

section PairRegularity

variable {V : Type*}

/-- Real edge density `|E_G(X, Y)| / (|X| * |Y|)` between two finite vertex sets `X` and `Y`. -/
noncomputable def pairDensity (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : ℝ :=
  ((G.interedges X Y).card : ℝ) / ((X.card : ℝ) * (Y.card : ℝ))

theorem pairDensity_def (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    pairDensity G X Y = ((G.interedges X Y).card : ℝ) / ((X.card : ℝ) * (Y.card : ℝ)) := rfl

/-- `pairDensity` agrees with the real cast of `SimpleGraph.edgeDensity`. -/
@[simp, grind =]
theorem pairDensity_eq_edgeDensity (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    pairDensity G X Y = (G.edgeDensity X Y : ℝ) := by
  rw [pairDensity_def, SimpleGraph.edgeDensity_def]
  push_cast
  rfl

/-- Symmetry of `pairDensity` in its two vertex sets. -/
theorem pairDensity_comm (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    pairDensity G X Y = pairDensity G Y X := by
  rw [pairDensity_eq_edgeDensity, pairDensity_eq_edgeDensity, G.edgeDensity_comm]

/-- Nonnegativity of `pairDensity`. -/
theorem pairDensity_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    0 ≤ pairDensity G X Y := by
  rw [pairDensity_eq_edgeDensity]
  exact_mod_cast G.edgeDensity_nonneg X Y

/-- Upper bound `pairDensity G X Y ≤ 1`. -/
theorem pairDensity_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    pairDensity G X Y ≤ 1 := by
  rw [pairDensity_eq_edgeDensity]
  exact_mod_cast G.edgeDensity_le_one X Y

/-- Disjoint vertex sets `A` and `B` form an `ε`-regular pair in `G` if every `X ⊆ A` and `Y ⊆ B`
with `|X| ≥ ε |A|` and `|Y| ≥ ε |B|` satisfy `|d(X, Y) - d(A, B)| ≤ ε`. -/
def IsEpsRegular (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (A B : Finset V) : Prop :=
  Disjoint A B ∧ ∀ X ⊆ A, ∀ Y ⊆ B,
    ε * (A.card : ℝ) ≤ (X.card : ℝ) → ε * (B.card : ℝ) ≤ (Y.card : ℝ) →
      |pairDensity G X Y - pairDensity G A B| ≤ ε

theorem isEpsRegular_def (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (A B : Finset V) :
    IsEpsRegular G ε A B ↔
      Disjoint A B ∧ ∀ X ⊆ A, ∀ Y ⊆ B,
        ε * (A.card : ℝ) ≤ (X.card : ℝ) → ε * (B.card : ℝ) ≤ (Y.card : ℝ) →
          |pairDensity G X Y - pairDensity G A B| ≤ ε := Iff.rfl

@[simp, grind =]
theorem isEpsRegular_iff {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ} {A B : Finset V} :
    IsEpsRegular G ε A B ↔
      Disjoint A B ∧ ∀ X ⊆ A, ∀ Y ⊆ B,
        ε * (A.card : ℝ) ≤ (X.card : ℝ) → ε * (B.card : ℝ) ≤ (Y.card : ℝ) →
          |pairDensity G X Y - pairDensity G A B| ≤ ε := Iff.rfl

/-- Disjointness extracted from `IsEpsRegular`. -/
theorem IsEpsRegular.disjoint {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ} {A B : Finset V}
    (h : IsEpsRegular G ε A B) : Disjoint A B := h.1

/-- Symmetry of `IsEpsRegular`. -/
theorem IsEpsRegular.symm {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ} {A B : Finset V}
    (h : IsEpsRegular G ε A B) : IsEpsRegular G ε B A := by
  refine ⟨h.1.symm, fun X hX Y hY hXcard hYcard ↦ ?_⟩
  rw [pairDensity_comm G X Y, pairDensity_comm G B A]
  exact h.2 Y hY X hX hYcard hXcard

/-- Monotonicity of `IsEpsRegular` in `ε`. -/
theorem IsEpsRegular.mono {G : SimpleGraph V} [DecidableRel G.Adj] {ε₁ ε₂ : ℝ} {A B : Finset V}
    (hε : ε₁ ≤ ε₂) (h : IsEpsRegular G ε₁ A B) : IsEpsRegular G ε₂ A B := by
  refine ⟨h.1, fun X hX Y hY hXc hYc ↦ ?_⟩
  have hXc' : ε₁ * (A.card : ℝ) ≤ (X.card : ℝ) :=
    (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)).trans hXc
  have hYc' : ε₁ * (B.card : ℝ) ≤ (Y.card : ℝ) :=
    (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)).trans hYc
  exact (h.2 X hX Y hY hXc' hYc').trans hε

/-- Any disjoint pair that is `ε`-uniform in Mathlib's strict sense is `ε`-regular. -/
theorem isEpsRegular_of_isUniform {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ}
    {A B : Finset V} (hAB : Disjoint A B) (hunif : G.IsUniform ε A B) :
    IsEpsRegular G ε A B := by
  refine ⟨hAB, fun X hX Y hY hXc hYc ↦ ?_⟩
  rw [pairDensity_eq_edgeDensity, pairDensity_eq_edgeDensity]
  have hX' : (A.card : ℝ) * ε ≤ (X.card : ℝ) := by linarith
  have hY' : (B.card : ℝ) * ε ≤ (Y.card : ℝ) := by linarith
  exact (hunif hX hY hX' hY').le

/-- Disjoint vertex sets `A` and `B` form an `(ε, δ)`-regular pair in `G` if `(A, B)` is
`ε`-regular and `d(A, B) ≥ δ`. -/
def IsEpsDeltaRegular (G : SimpleGraph V) [DecidableRel G.Adj] (ε δ : ℝ) (A B : Finset V) : Prop :=
  IsEpsRegular G ε A B ∧ δ ≤ pairDensity G A B

theorem isEpsDeltaRegular_def (G : SimpleGraph V) [DecidableRel G.Adj] (ε δ : ℝ)
    (A B : Finset V) :
    IsEpsDeltaRegular G ε δ A B ↔ IsEpsRegular G ε A B ∧ δ ≤ pairDensity G A B := Iff.rfl

@[simp, grind =]
theorem isEpsDeltaRegular_iff {G : SimpleGraph V} [DecidableRel G.Adj] {ε δ : ℝ}
    {A B : Finset V} :
    IsEpsDeltaRegular G ε δ A B ↔ IsEpsRegular G ε A B ∧ δ ≤ pairDensity G A B := Iff.rfl

/-- Symmetry of `IsEpsDeltaRegular`. -/
theorem IsEpsDeltaRegular.symm {G : SimpleGraph V} [DecidableRel G.Adj] {ε δ : ℝ} {A B : Finset V}
    (h : IsEpsDeltaRegular G ε δ A B) : IsEpsDeltaRegular G ε δ B A :=
  ⟨h.1.symm, h.2.trans_eq (pairDensity_comm G A B)⟩

/-- Disjoint vertex sets `A` and `B` form an `(ε, δ)`-dense pair in `G` if every `X ⊆ A` and
`Y ⊆ B` with `|X| ≥ ε |A|` and `|Y| ≥ ε |B|` satisfy `d(X, Y) ≥ δ`. -/
def IsEpsDeltaDense (G : SimpleGraph V) [DecidableRel G.Adj] (ε δ : ℝ) (A B : Finset V) : Prop :=
  Disjoint A B ∧ ∀ X ⊆ A, ∀ Y ⊆ B,
    ε * (A.card : ℝ) ≤ (X.card : ℝ) → ε * (B.card : ℝ) ≤ (Y.card : ℝ) →
      δ ≤ pairDensity G X Y

theorem isEpsDeltaDense_def (G : SimpleGraph V) [DecidableRel G.Adj] (ε δ : ℝ) (A B : Finset V) :
    IsEpsDeltaDense G ε δ A B ↔
      Disjoint A B ∧ ∀ X ⊆ A, ∀ Y ⊆ B,
        ε * (A.card : ℝ) ≤ (X.card : ℝ) → ε * (B.card : ℝ) ≤ (Y.card : ℝ) →
          δ ≤ pairDensity G X Y := Iff.rfl

@[simp, grind =]
theorem isEpsDeltaDense_iff {G : SimpleGraph V} [DecidableRel G.Adj] {ε δ : ℝ} {A B : Finset V} :
    IsEpsDeltaDense G ε δ A B ↔
      Disjoint A B ∧ ∀ X ⊆ A, ∀ Y ⊆ B,
        ε * (A.card : ℝ) ≤ (X.card : ℝ) → ε * (B.card : ℝ) ≤ (Y.card : ℝ) →
          δ ≤ pairDensity G X Y := Iff.rfl

/-- Symmetry of `IsEpsDeltaDense`. -/
theorem IsEpsDeltaDense.symm {G : SimpleGraph V} [DecidableRel G.Adj] {ε δ : ℝ} {A B : Finset V}
    (h : IsEpsDeltaDense G ε δ A B) : IsEpsDeltaDense G ε δ B A := by
  refine ⟨h.1.symm, fun X hX Y hY hXc hYc ↦ ?_⟩
  rw [pairDensity_comm G X Y]
  exact h.2 Y hY X hX hYc hXc

/-- Disjoint vertex sets `A` and `B` form an `(ε, δ)`-super-regular pair in `G` if `(A, B)` is
`ε`-regular, every `x ∈ A` has at least `δ |B|` neighbors in `B`, and every `y ∈ B` has at least
`δ |A|` neighbors in `A`. -/
def IsEpsDeltaSuperRegular (G : SimpleGraph V) [DecidableRel G.Adj] (ε δ : ℝ)
    (A B : Finset V) : Prop :=
  IsEpsRegular G ε A B ∧
    (∀ x ∈ A, δ * (B.card : ℝ) ≤ (G.degreeIn B x : ℝ)) ∧
    (∀ y ∈ B, δ * (A.card : ℝ) ≤ (G.degreeIn A y : ℝ))

theorem isEpsDeltaSuperRegular_def (G : SimpleGraph V) [DecidableRel G.Adj] (ε δ : ℝ)
    (A B : Finset V) :
    IsEpsDeltaSuperRegular G ε δ A B ↔
      IsEpsRegular G ε A B ∧
        (∀ x ∈ A, δ * (B.card : ℝ) ≤ (G.degreeIn B x : ℝ)) ∧
        (∀ y ∈ B, δ * (A.card : ℝ) ≤ (G.degreeIn A y : ℝ)) := Iff.rfl

@[simp, grind =]
theorem isEpsDeltaSuperRegular_iff {G : SimpleGraph V} [DecidableRel G.Adj] {ε δ : ℝ}
    {A B : Finset V} :
    IsEpsDeltaSuperRegular G ε δ A B ↔
      IsEpsRegular G ε A B ∧
        (∀ x ∈ A, δ * (B.card : ℝ) ≤ (G.degreeIn B x : ℝ)) ∧
        (∀ y ∈ B, δ * (A.card : ℝ) ≤ (G.degreeIn A y : ℝ)) := Iff.rfl

/-- Symmetry of `IsEpsDeltaSuperRegular`. -/
theorem IsEpsDeltaSuperRegular.symm {G : SimpleGraph V} [DecidableRel G.Adj] {ε δ : ℝ}
    {A B : Finset V} (h : IsEpsDeltaSuperRegular G ε δ A B) :
    IsEpsDeltaSuperRegular G ε δ B A :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Every `(ε, δ)`-regular pair is `(ε, δ - ε)`-dense. -/
theorem IsEpsDeltaRegular.isEpsDeltaDense {G : SimpleGraph V} [DecidableRel G.Adj] {ε δ : ℝ}
    {A B : Finset V} (h : IsEpsDeltaRegular G ε δ A B) :
    IsEpsDeltaDense G ε (δ - ε) A B := by
  refine ⟨h.1.1, fun X hX Y hY hXc hYc ↦ ?_⟩
  have habs := h.1.2 X hX Y hY hXc hYc
  have hlow := (abs_sub_le_iff.mp habs).2
  linarith [h.2]

/-- Every `(ε, δ)`-super-regular pair of nonempty vertex sets is `(ε, δ)`-regular. -/
theorem IsEpsDeltaSuperRegular.isEpsDeltaRegular {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε δ : ℝ} {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty)
    (h : IsEpsDeltaSuperRegular G ε δ A B) :
    IsEpsDeltaRegular G ε δ A B := by
  refine ⟨h.1, ?_⟩
  have hAB_pos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hA.card_pos) (Nat.cast_pos.mpr hB.card_pos)
  rw [pairDensity_def, le_div_iff₀ hAB_pos]
  have hsum : ∑ x ∈ A, δ * (B.card : ℝ) ≤ ∑ x ∈ A, (G.degreeIn B x : ℝ) :=
    Finset.sum_le_sum h.2.1
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hedge : ((G.interedges A B).card : ℝ) = ∑ x ∈ A, (G.degreeIn B x : ℝ) := by
    exact_mod_cast G.cutEdgeCount_eq_sum_degreeIn_left A B
  linarith

/-- Every `(ε, δ)`-super-regular pair of nonempty vertex sets is `(ε, δ - ε)`-dense. -/
theorem IsEpsDeltaSuperRegular.isEpsDeltaDense {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε δ : ℝ} {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty)
    (h : IsEpsDeltaSuperRegular G ε δ A B) :
    IsEpsDeltaDense G ε (δ - ε) A B :=
  (h.isEpsDeltaRegular hA hB).isEpsDeltaDense

/-! ### 3. Super-Regular Sub-Triple Extraction -/

/-- Set of vertices in `A` having fewer than `(δ - 2 * ε) * |B|` neighbors in `B`. -/
private noncomputable def lowDegSubset (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε δ : ℝ) (A B : Finset V) : Finset V :=
  A.filter fun x ↦ (G.degreeIn B x : ℝ) < (δ - 2 * ε) * (B.card : ℝ)

private lemma card_lowDegSubset_le {G : SimpleGraph V} [DecidableRel G.Adj] {ε δ : ℝ}
    {A B : Finset V} (hε : 0 < ε) (hreg : IsEpsDeltaRegular G ε δ A B) :
    ((lowDegSubset G ε δ A B).card : ℝ) ≤ ε * (A.card : ℝ) := by
  by_contra! hgt
  let S := lowDegSubset G ε δ A B
  have hS_sub : S ⊆ A := Finset.filter_subset _ _
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := lt_of_le_of_lt (by positivity) hgt
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by
    have hle : (S.card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hS_sub)
    linarith
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hS_pos)
    have hx' : (G.degreeIn ∅ x : ℝ) < (δ - 2 * ε) * ((∅ : Finset V).card : ℝ) :=
      (Finset.mem_filter.mp hx).2
    simp only [SimpleGraph.degreeIn_empty, Nat.cast_zero, Finset.card_empty, mul_zero,
      lt_self_iff_false] at hx'
  · have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
    have hle : (S.card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hS_sub)
    have hε1 : ε ≤ 1 := by nlinarith
    have hB_card : ε * (B.card : ℝ) ≤ (B.card : ℝ) := by nlinarith
    have hd_ge : δ - ε ≤ pairDensity G S B :=
      hreg.isEpsDeltaDense.2 S hS_sub B Subset.rfl hgt.le hB_card
    have hsum_lt : ∑ x ∈ S, (G.degreeIn B x : ℝ) <
        (S.card : ℝ) * ((δ - 2 * ε) * (B.card : ℝ)) := by
      have h1 : ∑ x ∈ S, (G.degreeIn B x : ℝ) <
          ∑ _x ∈ S, (δ - 2 * ε) * (B.card : ℝ) :=
        Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (Nat.cast_pos.mp hS_pos))
          fun x hx ↦ (Finset.mem_filter.mp hx).2
      simpa [Finset.sum_const, nsmul_eq_mul] using h1
    have hedge : ((G.interedges S B).card : ℝ) = ∑ x ∈ S, (G.degreeIn B x : ℝ) := by
      exact_mod_cast G.cutEdgeCount_eq_sum_degreeIn_left S B
    have hSB_pos : (0 : ℝ) < (S.card : ℝ) * (B.card : ℝ) := mul_pos hS_pos hB_pos
    rw [pairDensity_def, le_div_iff₀ hSB_pos, hedge] at hd_ge
    nlinarith

private lemma isEpsDeltaSuperRegular_of_subpair {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε δ : ℝ} {M M' : ℕ} {A B A' B' : Finset V}
    (hε : 0 < ε) (hε4 : ε < 1 / 4) (hδ : 4 * ε < δ)
    (hAM : A.card = M) (hBM : B.card = M)
    (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    (hA'M : A'.card = M') (hB'M : B'.card = M')
    (hM' : (1 - 2 * ε) * (M : ℝ) ≤ (M' : ℝ))
    (hreg : IsEpsDeltaRegular G ε δ A B)
    (hdegA : ∀ x ∈ A', (δ - 2 * ε) * (B.card : ℝ) ≤ (G.degreeIn B x : ℝ))
    (hdegB : ∀ y ∈ B', (δ - 2 * ε) * (A.card : ℝ) ≤ (G.degreeIn A y : ℝ)) :
    IsEpsDeltaSuperRegular G (2 * ε) (δ - 4 * ε) A' B' := by
  classical
  have hdisj' : Disjoint A' B' := hreg.1.1.mono hA' hB'
  have h12 : (1 / 2 : ℝ) ≤ 1 - 2 * ε := by linarith
  have hεA' : ε * (A.card : ℝ) ≤ (A'.card : ℝ) := by
    rw [hAM, hA'M]; nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hεB' : ε * (B.card : ℝ) ≤ (B'.card : ℝ) := by
    rw [hBM, hB'M]; nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hd_A'B' : |pairDensity G A' B' - pairDensity G A B| ≤ ε :=
    hreg.1.2 A' hA' B' hB' hεA' hεB'
  have h2ε_reg : IsEpsRegular G (2 * ε) A' B' := by
    refine ⟨hdisj', fun X hX Y hY hXc hYc ↦ ?_⟩
    have hX_ε : ε * (A.card : ℝ) ≤ (X.card : ℝ) := by
      have h1 : ε * (M : ℝ) ≤ 2 * ε * ((1 - 2 * ε) * (M : ℝ)) := by
        have hpos : 0 ≤ ε * (M : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg M)
        nlinarith
      have h2 : 2 * ε * ((1 - 2 * ε) * (M : ℝ)) ≤ 2 * ε * (M' : ℝ) :=
        mul_le_mul_of_nonneg_left hM' (by positivity)
      rw [hAM]; rw [hA'M] at hXc
      exact (h1.trans h2).trans hXc
    have hY_ε : ε * (B.card : ℝ) ≤ (Y.card : ℝ) := by
      have h1 : ε * (M : ℝ) ≤ 2 * ε * ((1 - 2 * ε) * (M : ℝ)) := by
        have hpos : 0 ≤ ε * (M : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg M)
        nlinarith
      have h2 : 2 * ε * ((1 - 2 * ε) * (M : ℝ)) ≤ 2 * ε * (M' : ℝ) :=
        mul_le_mul_of_nonneg_left hM' (by positivity)
      rw [hBM]; rw [hB'M] at hYc
      exact (h1.trans h2).trans hYc
    have hd_XY : |pairDensity G X Y - pairDensity G A B| ≤ ε :=
      hreg.1.2 X (hX.trans hA') Y (hY.trans hB') hX_ε hY_ε
    calc |pairDensity G X Y - pairDensity G A' B'|
        = |(pairDensity G X Y - pairDensity G A B) -
            (pairDensity G A' B' - pairDensity G A B)| := by ring_nf
      _ ≤ |pairDensity G X Y - pairDensity G A B| +
            |pairDensity G A' B' - pairDensity G A B| := abs_sub _ _
      _ ≤ ε + ε := add_le_add hd_XY hd_A'B'
      _ = 2 * ε := by ring
  refine ⟨h2ε_reg, ?_, ?_⟩
  · intro x hx
    have hsplit : G.degreeIn B x = G.degreeIn B' x + G.degreeIn (B \ B') x := by
      conv_lhs => rw [← Finset.union_sdiff_of_subset hB']
      exact G.degreeIn_union disjoint_sdiff_self_right x
    have hsdiff_le : (G.degreeIn (B \ B') x : ℝ) ≤ 2 * ε * (B.card : ℝ) := by
      have hle1 : G.degreeIn (B \ B') x ≤ (B \ B').card := G.degreeIn_le_card _ _
      have hcard_sd : ((B \ B').card : ℝ) = (B.card : ℝ) - (B'.card : ℝ) := by
        rw [Finset.card_sdiff_of_subset hB', Nat.cast_sub (Finset.card_le_card hB')]
      have hle1' : (G.degreeIn (B \ B') x : ℝ) ≤ ((B \ B').card : ℝ) := Nat.cast_le.mpr hle1
      rw [hBM, hB'M] at hcard_sd
      rw [hBM]
      linarith
    have hM'_le_M : (B'.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hB')
    have hsplit' : (G.degreeIn B x : ℝ) =
        (G.degreeIn B' x : ℝ) + (G.degreeIn (B \ B') x : ℝ) := by exact_mod_cast hsplit
    have hdx := hdegA x hx
    have h4ε : 0 ≤ δ - 4 * ε := by linarith
    have hmul_le : (δ - 4 * ε) * (B'.card : ℝ) ≤ (δ - 4 * ε) * (B.card : ℝ) :=
      mul_le_mul_of_nonneg_left hM'_le_M h4ε
    linarith
  · intro y hy
    have hsplit : G.degreeIn A y = G.degreeIn A' y + G.degreeIn (A \ A') y := by
      conv_lhs => rw [← Finset.union_sdiff_of_subset hA']
      exact G.degreeIn_union disjoint_sdiff_self_right y
    have hsdiff_le : (G.degreeIn (A \ A') y : ℝ) ≤ 2 * ε * (A.card : ℝ) := by
      have hle1 : G.degreeIn (A \ A') y ≤ (A \ A').card := G.degreeIn_le_card _ _
      have hcard_sd : ((A \ A').card : ℝ) = (A.card : ℝ) - (A'.card : ℝ) := by
        rw [Finset.card_sdiff_of_subset hA', Nat.cast_sub (Finset.card_le_card hA')]
      have hle1' : (G.degreeIn (A \ A') y : ℝ) ≤ ((A \ A').card : ℝ) := Nat.cast_le.mpr hle1
      rw [hAM, hA'M] at hcard_sd
      rw [hAM]
      linarith
    have hM'_le_M : (A'.card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hA')
    have hsplit' : (G.degreeIn A y : ℝ) =
        (G.degreeIn A' y : ℝ) + (G.degreeIn (A \ A') y : ℝ) := by exact_mod_cast hsplit
    have hdy := hdegB y hy
    have h4ε : 0 ≤ δ - 4 * ε := by linarith
    have hmul_le : (δ - 4 * ε) * (A'.card : ℝ) ≤ (δ - 4 * ε) * (A.card : ℝ) :=
      mul_le_mul_of_nonneg_left hM'_le_M h4ε
    linarith

/-- Every `(ε, δ)`-regular triple `(A₁, A₂, A₃)` of pairwise disjoint vertex sets of size `M` with
`0 < ε < 1 / 4` and `4 * ε < δ` contains subsets `A₁' ⊆ A₁`, `A₂' ⊆ A₂`, `A₃' ⊆ A₃` of common
size `M' ≥ (1 - 2 * ε) * M` whose pairs are all `(2 * ε, δ - 4 * ε)`-super-regular. -/
theorem exists_superRegular_subtriple {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε δ : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4) (hδ : 4 * ε < δ)
    {M : ℕ} {A₁ A₂ A₃ : Finset V}
    (h12_disj : Disjoint A₁ A₂) (h13_disj : Disjoint A₁ A₃) (h23_disj : Disjoint A₂ A₃)
    (hA₁ : A₁.card = M) (hA₂ : A₂.card = M) (hA₃ : A₃.card = M)
    (hreg12 : IsEpsDeltaRegular G ε δ A₁ A₂)
    (hreg13 : IsEpsDeltaRegular G ε δ A₁ A₃)
    (hreg23 : IsEpsDeltaRegular G ε δ A₂ A₃) :
    ∃ (M' : ℕ) (A₁' A₂' A₃' : Finset V),
      Disjoint A₁' A₂' ∧ Disjoint A₁' A₃' ∧ Disjoint A₂' A₃' ∧
      A₁' ⊆ A₁ ∧ A₂' ⊆ A₂ ∧ A₃' ⊆ A₃ ∧
      (1 - 2 * ε) * (M : ℝ) ≤ (M' : ℝ) ∧
      A₁'.card = M' ∧ A₂'.card = M' ∧ A₃'.card = M' ∧
      IsEpsDeltaSuperRegular G (2 * ε) (δ - 4 * ε) A₁' A₂' ∧
      IsEpsDeltaSuperRegular G (2 * ε) (δ - 4 * ε) A₁' A₃' ∧
      IsEpsDeltaSuperRegular G (2 * ε) (δ - 4 * ε) A₂' A₃' := by
  classical
  let B₁₂ : Finset V := lowDegSubset G ε δ A₁ A₂
  let B₁₃ : Finset V := lowDegSubset G ε δ A₁ A₃
  let B₂₁ : Finset V := lowDegSubset G ε δ A₂ A₁
  let B₂₃ : Finset V := lowDegSubset G ε δ A₂ A₃
  let B₃₁ : Finset V := lowDegSubset G ε δ A₃ A₁
  let B₃₂ : Finset V := lowDegSubset G ε δ A₃ A₂
  let S₁ : Finset V := A₁ \ (B₁₂ ∪ B₁₃)
  let S₂ : Finset V := A₂ \ (B₂₁ ∪ B₂₃)
  let S₃ : Finset V := A₃ \ (B₃₁ ∪ B₃₂)
  have hS_bound : ∀ {A X Y : Finset V}, A.card = M →
      X ⊆ A → Y ⊆ A → (X.card : ℝ) ≤ ε * (A.card : ℝ) → (Y.card : ℝ) ≤ ε * (A.card : ℝ) →
      (1 - 2 * ε) * (M : ℝ) ≤ ((A \ (X ∪ Y)).card : ℝ) := by
    intro A X Y hAM hX hY hXc hYc
    have hXY : X ∪ Y ⊆ A := Finset.union_subset hX hY
    have hcard_u : ((X ∪ Y).card : ℝ) ≤ (X.card : ℝ) + (Y.card : ℝ) := by
      exact_mod_cast Finset.card_union_le X Y
    rw [Finset.card_sdiff_of_subset hXY, Nat.cast_sub (Finset.card_le_card hXY)]
    rw [hAM] at hXc hYc ⊢
    linarith
  have hS₁_ge : (1 - 2 * ε) * (M : ℝ) ≤ (S₁.card : ℝ) :=
    hS_bound hA₁ (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (card_lowDegSubset_le hε hreg12) (card_lowDegSubset_le hε hreg13)
  have hS₂_ge : (1 - 2 * ε) * (M : ℝ) ≤ (S₂.card : ℝ) :=
    hS_bound hA₂ (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (card_lowDegSubset_le hε hreg12.symm) (card_lowDegSubset_le hε hreg23)
  have hS₃_ge : (1 - 2 * ε) * (M : ℝ) ≤ (S₃.card : ℝ) :=
    hS_bound hA₃ (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (card_lowDegSubset_le hε hreg13.symm) (card_lowDegSubset_le hε hreg23.symm)
  let M' : ℕ := min S₁.card (min S₂.card S₃.card)
  have hM'_ge : (1 - 2 * ε) * (M : ℝ) ≤ (M' : ℝ) := by
    have hcast : (M' : ℝ) = min (S₁.card : ℝ) (min (S₂.card : ℝ) (S₃.card : ℝ)) := by
      simp only [M', Nat.cast_min]
    rw [hcast]
    exact le_min hS₁_ge (le_min hS₂_ge hS₃_ge)
  have hM'1 : M' ≤ S₁.card := min_le_left S₁.card (min S₂.card S₃.card)
  have hM'2 : M' ≤ S₂.card :=
    (min_le_right S₁.card (min S₂.card S₃.card)).trans (min_le_left S₂.card S₃.card)
  have hM'3 : M' ≤ S₃.card :=
    (min_le_right S₁.card (min S₂.card S₃.card)).trans (min_le_right S₂.card S₃.card)
  obtain ⟨A₁', hA₁'S, hA₁'c⟩ := Finset.exists_subset_card_eq hM'1
  obtain ⟨A₂', hA₂'S, hA₂'c⟩ := Finset.exists_subset_card_eq hM'2
  obtain ⟨A₃', hA₃'S, hA₃'c⟩ := Finset.exists_subset_card_eq hM'3
  have hA₁' : A₁' ⊆ A₁ := hA₁'S.trans sdiff_subset
  have hA₂' : A₂' ⊆ A₂ := hA₂'S.trans sdiff_subset
  have hA₃' : A₃' ⊆ A₃ := hA₃'S.trans sdiff_subset
  have hdeg_left : ∀ {A B Y A' : Finset V}, A' ⊆ A \ (lowDegSubset G ε δ A B ∪ Y) →
      ∀ x ∈ A', (δ - 2 * ε) * (B.card : ℝ) ≤ (G.degreeIn B x : ℝ) := by
    intro A B Y A' hsub x hx
    have hxS := hsub hx
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hxS
    have hnot : ¬ (G.degreeIn B x : ℝ) < (δ - 2 * ε) * (B.card : ℝ) :=
      fun hlt ↦ hxS.2.1 (Finset.mem_filter.mpr ⟨hxS.1, hlt⟩)
    exact not_lt.mp hnot
  have hdeg_right : ∀ {A B X A' : Finset V}, A' ⊆ A \ (X ∪ lowDegSubset G ε δ A B) →
      ∀ x ∈ A', (δ - 2 * ε) * (B.card : ℝ) ≤ (G.degreeIn B x : ℝ) := by
    intro A B X A' hsub x hx
    have hxS := hsub hx
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hxS
    have hnot : ¬ (G.degreeIn B x : ℝ) < (δ - 2 * ε) * (B.card : ℝ) :=
      fun hlt ↦ hxS.2.2 (Finset.mem_filter.mpr ⟨hxS.1, hlt⟩)
    exact not_lt.mp hnot
  refine ⟨M', A₁', A₂', A₃',
    h12_disj.mono hA₁' hA₂', h13_disj.mono hA₁' hA₃', h23_disj.mono hA₂' hA₃',
    hA₁', hA₂', hA₃', hM'_ge, hA₁'c, hA₂'c, hA₃'c, ?_, ?_, ?_⟩
  · exact isEpsDeltaSuperRegular_of_subpair hε hε4 hδ hA₁ hA₂ hA₁' hA₂' hA₁'c hA₂'c hM'_ge hreg12
      (hdeg_left hA₁'S) (hdeg_left hA₂'S)
  · exact isEpsDeltaSuperRegular_of_subpair hε hε4 hδ hA₁ hA₃ hA₁' hA₃' hA₁'c hA₃'c hM'_ge hreg13
      (hdeg_right hA₁'S) (hdeg_left hA₃'S)
  · exact isEpsDeltaSuperRegular_of_subpair hε hε4 hδ hA₂ hA₃ hA₂' hA₃' hA₂'c hA₃'c hM'_ge hreg23
      (hdeg_right hA₂'S) (hdeg_right hA₃'S)

end PairRegularity

/-! ### 4. Degree Version of Szemerédi's Regularity Lemma -/

section DegreeRegularity

/-- Upper bound `L(ε, ℓ₀)` on the number of clusters in the degree version of Szemerédi's
regularity lemma. -/
noncomputable def regularityBound (ε : ℝ) (ℓ₀ : ℕ) : ℕ :=
  if 0 < ε then
    let ε₁ : ℝ := min (ε / 5) (1 / 5)
    let k₀ : ℕ := 2 * ℓ₀ + ⌈4 / ε₁⌉₊ + 4
    max k₀ (SzemerediRegularity.bound (ε₁ ^ 2 / 4) k₀ * (⌈4 / ε₁⌉₊ + 6))
  else 1

theorem regularityBound_def (ε : ℝ) (ℓ₀ : ℕ) :
    regularityBound ε ℓ₀ =
      if 0 < ε then
        let ε₁ : ℝ := min (ε / 5) (1 / 5)
        let k₀ : ℕ := 2 * ℓ₀ + ⌈4 / ε₁⌉₊ + 4
        max k₀ (SzemerediRegularity.bound (ε₁ ^ 2 / 4) k₀ * (⌈4 / ε₁⌉₊ + 6))
      else 1 := rfl

/-- `regularityBound ε ℓ₀` is always strictly positive. -/
theorem regularityBound_pos (ε : ℝ) (ℓ₀ : ℕ) : 0 < regularityBound ε ℓ₀ := by
  rw [regularityBound_def]
  split_ifs with hε
  · dsimp only
    exact lt_max_of_lt_left (by omega)
  · exact Nat.zero_lt_one

/-- For `0 < ε`, `ℓ₀ ≤ regularityBound ε ℓ₀`. -/
theorem le_regularityBound {ε : ℝ} (hε : 0 < ε) (ℓ₀ : ℕ) : ℓ₀ ≤ regularityBound ε ℓ₀ := by
  rw [regularityBound_def, ite_eq_left hε]
  dsimp only
  exact (by omega : ℓ₀ ≤ 2 * ℓ₀ + ⌈4 / min (ε / 5) (1 / 5)⌉₊ + 4).trans (le_max_left _ _)

private lemma card_goodParts_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Q : Finpartition (Finset.univ : Finset V)}
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hunif : Q.IsUniform G (ε₁ ^ 2 / 4)) :
    (1 - ε₁ / 4) * (#Q.parts : ℝ) ≤
      (#(Q.parts.filter fun W ↦
        (#(Q.parts.filter fun U ↦ U ≠ W ∧ ¬ G.IsUniform (ε₁ ^ 2 / 4) W U) : ℝ) ≤
          ε₁ * (#Q.parts : ℝ)) : ℝ) := by
  let ε' : ℝ := ε₁ ^ 2 / 4
  let k : ℕ := #Q.parts
  let badCnt : Finset V → ℕ := fun W ↦ #(Q.parts.filter fun U ↦ U ≠ W ∧ ¬ G.IsUniform ε' W U)
  let good : Finset (Finset V) := Q.parts.filter fun W ↦ (badCnt W : ℝ) ≤ ε₁ * (k : ℝ)
  let bad : Finset (Finset V) := Q.parts.filter fun W ↦ ¬ (badCnt W : ℝ) ≤ ε₁ * (k : ℝ)
  have hpart_add : #good + #bad = k := Finset.card_filter_add_card_filter_not _
  have hbi : Q.nonUniforms G ε' =
      Q.parts.biUnion fun W ↦ (Q.parts.filter fun U ↦ U ≠ W ∧ ¬ G.IsUniform ε' W U).map
        ⟨(W, ·), Prod.mk_right_injective W⟩ := by
    ext ⟨W, U⟩
    simp only [Finpartition.mk_mem_nonUniforms, Finset.mem_biUnion, Finset.mem_map,
      Finset.mem_filter, Function.Embedding.coeFn_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨hW, hU, hWU, hn⟩
      exact ⟨W, hW, U, ⟨hU, hWU.symm, hn⟩, rfl, rfl⟩
    · rintro ⟨W', hW', U', ⟨hU', hUW, hn⟩, rfl, rfl⟩
      exact ⟨hW', hU', hUW.symm, hn⟩
  have hdisj_map : (Q.parts : Set (Finset V)).PairwiseDisjoint
      (fun W ↦ (Q.parts.filter fun U ↦ U ≠ W ∧ ¬ G.IsUniform ε' W U).map
        ⟨(W, ·), Prod.mk_right_injective W⟩) := by
    intro W₁ _ W₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    rw [Finset.mem_map] at hp1 hp2
    obtain ⟨U₁, -, hp1_eq⟩ := hp1
    obtain ⟨U₂, -, hp2_eq⟩ := hp2
    exact hne (congrArg Prod.fst (hp1_eq.trans hp2_eq.symm))
  have hsum_bad : ∑ W ∈ Q.parts, badCnt W = #(Q.nonUniforms G ε') := by
    rw [hbi, Finset.card_biUnion hdisj_map]
    exact Finset.sum_congr rfl fun W _ ↦ (Finset.card_map _).symm
  have hnonunif_le : (#(Q.nonUniforms G ε') : ℝ) ≤ (k : ℝ) ^ 2 * ε' := by
    have h1 : (#(Q.nonUniforms G ε') : ℝ) ≤ ((k * (k - 1) : ℕ) : ℝ) * ε' := hunif
    have h2 : ((k * (k - 1) : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hk_le : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
      have hsq : ((k * k : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; ring
      exact hsq ▸ Nat.cast_le.mpr hk_le
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hbad_sum : (#bad : ℝ) * (ε₁ * (k : ℝ)) ≤ ∑ W ∈ Q.parts, (badCnt W : ℝ) := by
    calc (#bad : ℝ) * (ε₁ * (k : ℝ))
        = ∑ _W ∈ bad, (ε₁ * (k : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ W ∈ bad, (badCnt W : ℝ) :=
          Finset.sum_le_sum fun W hW ↦ le_of_not_ge (Finset.mem_filter.mp hW).2
      _ ≤ ∑ W ∈ Q.parts, (badCnt W : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ Nat.cast_nonneg _
  have hsum_cast : ∑ W ∈ Q.parts, (badCnt W : ℝ) = (#(Q.nonUniforms G ε') : ℝ) := by
    exact_mod_cast hsum_bad
  have hbad_le : (#bad : ℝ) ≤ (ε₁ / 4) * (k : ℝ) := by
    rcases eq_or_ne k 0 with hk0 | hkne
    · have hbad0 : bad = ∅ := by
        refine Finset.card_eq_zero.mp ?_
        omega
      simp [hbad0, hk0]
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hkne)
      have hmul_pos : (0 : ℝ) < ε₁ * (k : ℝ) := mul_pos hε₁ hk_pos
      have hprod : (#bad : ℝ) * (ε₁ * (k : ℝ)) ≤ ((ε₁ / 4) * (k : ℝ)) * (ε₁ * (k : ℝ)) := by
        calc (#bad : ℝ) * (ε₁ * (k : ℝ))
            ≤ (k : ℝ) ^ 2 * ε' := by linarith [hbad_sum, hsum_cast, hnonunif_le]
          _ = ((ε₁ / 4) * (k : ℝ)) * (ε₁ * (k : ℝ)) := by
              change (k : ℝ) ^ 2 * (ε₁ ^ 2 / 4) = _; ring
      exact le_of_mul_le_mul_right hprod hmul_pos
  have hadd_real : (#good : ℝ) + (#bad : ℝ) = (k : ℝ) := by exact_mod_cast hpart_add
  change (1 - ε₁ / 4) * (k : ℝ) ≤ (#good : ℝ)
  linarith

private lemma card_sparseHighDeg_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ} {W : Fin ℓ → Finset V}
    (hW_disj : ∀ i j : Fin ℓ, i ≠ j → Disjoint (W i) (W j))
    {ε₁ δ : ℝ} (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 5)
    (hδ0 : 0 ≤ δ) (i : Fin ℓ) (hWi_ne : (W i).Nonempty) :
    let ε' : ℝ := ε₁ ^ 2 / 4
    let S : Finset (Fin ℓ) := Finset.univ.filter fun j ↦
      j ≠ i ∧ G.IsUniform ε' (W i) (W j) ∧ (G.edgeDensity (W i) (W j) : ℝ) < δ + ε₁
    let Z : Finset V := (W i).filter fun x ↦
      (δ + 2 * ε₁) * (Fintype.card V : ℝ) < ∑ j ∈ S, (G.degreeIn (W j) x : ℝ)
    (Z.card : ℝ) < (ε₁ ^ 2 / 4) * ((W i).card : ℝ) := by
  classical
  intro ε' S Z
  by_contra! hge
  have hε'_pos : 0 < ε' := by positivity
  have hε'_le1 : ε' ≤ 1 := by change ε₁ ^ 2 / 4 ≤ 1; nlinarith
  have hε'_le_ε₁ : ε' ≤ ε₁ := by change ε₁ ^ 2 / 4 ≤ ε₁; nlinarith
  have hZ_sub : Z ⊆ W i := Finset.filter_subset _ _
  have hWi_pos : (0 : ℝ) < ((W i).card : ℝ) := Nat.cast_pos.mpr hWi_ne.card_pos
  have hZ_pos : (0 : ℝ) < (Z.card : ℝ) := lt_of_lt_of_le (mul_pos hε'_pos hWi_pos) hge
  have hZ_ne : Z.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hZ_pos)
  have hper_j : ∀ j ∈ S,
      ((G.interedges Z (W j)).card : ℝ) ≤ (δ + 2 * ε₁) * (Z.card : ℝ) * ((W j).card : ℝ) := by
    intro j hj
    obtain ⟨_, hunif, hdens_lt⟩ := (Finset.mem_filter.mp hj).2
    rcases (W j).eq_empty_or_nonempty with hWj_emp | hWj_ne
    · have h0 : (G.interedges Z ∅).card = 0 := by
        rw [← SimpleGraph.cutEdgeCount_def, G.cutEdgeCount_comm, SimpleGraph.cutEdgeCount_def,
          G.interedges_empty_left, Finset.card_empty]
      simp [hWj_emp, h0]
    · have hZ_ε' : ((W i).card : ℝ) * ε' ≤ (Z.card : ℝ) := by
        calc ((W i).card : ℝ) * ε' = (ε₁ ^ 2 / 4) * ((W i).card : ℝ) := mul_comm _ _
          _ ≤ (Z.card : ℝ) := hge
      have hWj_ε' : ((W j).card : ℝ) * ε' ≤ ((W j).card : ℝ) :=
        mul_le_of_le_one_right (Nat.cast_nonneg _) hε'_le1
      have habs := hunif hZ_sub Subset.rfl hZ_ε' hWj_ε'
      have hd_upper : (G.edgeDensity Z (W j) : ℝ) ≤ δ + 2 * ε₁ := by
        have h1 := (abs_sub_lt_iff.mp habs).1
        linarith
      have hZW_pos : (0 : ℝ) < (Z.card : ℝ) * ((W j).card : ℝ) :=
        mul_pos hZ_pos (Nat.cast_pos.mpr hWj_ne.card_pos)
      rw [SimpleGraph.edgeDensity_def] at hd_upper
      push_cast at hd_upper
      have hmul := (div_le_iff₀ hZW_pos).mp hd_upper
      linarith
  have hsum_upper : ∑ j ∈ S, ((G.interedges Z (W j)).card : ℝ) ≤
      (Z.card : ℝ) * ((δ + 2 * ε₁) * (Fintype.card V : ℝ)) := by
    calc ∑ j ∈ S, ((G.interedges Z (W j)).card : ℝ)
        ≤ ∑ j ∈ S, (δ + 2 * ε₁) * (Z.card : ℝ) * ((W j).card : ℝ) := Finset.sum_le_sum hper_j
      _ = (δ + 2 * ε₁) * (Z.card : ℝ) * ∑ j ∈ S, ((W j).card : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (δ + 2 * ε₁) * (Z.card : ℝ) * (Fintype.card V : ℝ) := by
          have hdisj_S : (S : Set (Fin ℓ)).PairwiseDisjoint W :=
            fun j₁ _ j₂ _ hne ↦ hW_disj j₁ j₂ hne
          have hcard_S : ∑ j ∈ S, ((W j).card : ℝ) ≤ (Fintype.card V : ℝ) := by
            have hnat : ∑ j ∈ S, (W j).card ≤ Fintype.card V := by
              rw [← Finset.card_biUnion hdisj_S, ← Finset.card_univ]
              exact Finset.card_le_card (Finset.subset_univ _)
            exact_mod_cast hnat
          have hnn : 0 ≤ (δ + 2 * ε₁) * (Z.card : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left hcard_S hnn
      _ = (Z.card : ℝ) * ((δ + 2 * ε₁) * (Fintype.card V : ℝ)) := by ring
  have hsum_eq : ∑ j ∈ S, ((G.interedges Z (W j)).card : ℝ) =
      ∑ x ∈ Z, ∑ j ∈ S, (G.degreeIn (W j) x : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact_mod_cast G.cutEdgeCount_eq_sum_degreeIn_left Z (W j)
  have hsum_lower : (Z.card : ℝ) * ((δ + 2 * ε₁) * (Fintype.card V : ℝ)) <
      ∑ x ∈ Z, ∑ j ∈ S, (G.degreeIn (W j) x : ℝ) := by
    have hlt := Finset.sum_lt_sum_of_nonempty hZ_ne fun x hx ↦ (Finset.mem_filter.mp hx).2
    simpa [Finset.sum_const, nsmul_eq_mul] using hlt
  linarith

private lemma v0_size_arith {n k q ℓ M r : ℝ} {ε ε₁ : ℝ}
    (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 5) (h5ε₁ : 5 * ε₁ ≤ ε)
    (hk_nn : 0 ≤ k) (h4_ε₁q : 4 ≤ ε₁ * q)
    (hkq_le : k * q ≤ n) (hn_le : n ≤ k * (q + 1))
    (hgood : (1 - ε₁ / 4) * k ≤ ℓ) (hr_lt : r < ε₁ * q + 1)
    (hM_eq : M = q - r) (hM_nn : 0 ≤ M) :
    n - ℓ * M ≤ ε * n := by
  have hM_ge : (1 - ε₁) * q - 1 ≤ M := by linarith
  have hℓM_ge : (1 - ε₁ / 4) * k * ((1 - ε₁) * q - 1) ≤ ℓ * M := by
    have h1 : (1 - ε₁ / 4) * k * ((1 - ε₁) * q - 1) ≤ ((1 - ε₁ / 4) * k) * M := by
      have hpos : 0 ≤ (1 - ε₁ / 4) * k := by nlinarith
      exact mul_le_mul_of_nonneg_left hM_ge hpos
    have h2 : ((1 - ε₁ / 4) * k) * M ≤ ℓ * M := mul_le_mul_of_nonneg_right hgood hM_nn
    exact h1.trans h2
  have hstep2 : k * (q + 1) - (1 - ε₁ / 4) * k * ((1 - ε₁) * q - 1) ≤
      (5 / 4) * ε₁ * (k * q) + 2 * k := by
    have hq_nn : 0 ≤ q := by nlinarith
    have hsq : 0 ≤ (ε₁ ^ 2 / 4) * (k * q) := by positivity
    have h4 : 0 ≤ (ε₁ / 4) * k := by positivity
    linarith [show k * (q + 1) - (1 - ε₁ / 4) * k * ((1 - ε₁) * q - 1) =
      (5 / 4) * ε₁ * (k * q) - (ε₁ ^ 2 / 4) * (k * q) + (2 - ε₁ / 4) * k by ring]
  have h2k_le : 2 * k ≤ (1 / 2) * ε₁ * (k * q) := by
    have hmul := mul_le_mul_of_nonneg_left h4_ε₁q hk_nn
    linarith [show k * (ε₁ * q) = ε₁ * (k * q) by ring]
  have hkq_nn : 0 ≤ k * q := mul_nonneg hk_nn (by nlinarith)
  have htot : (7 / 4) * ε₁ * (k * q) ≤ ε * n := by
    calc (7 / 4) * ε₁ * (k * q) ≤ 5 * ε₁ * (k * q) := by nlinarith
      _ ≤ 5 * ε₁ * n := mul_le_mul_of_nonneg_left hkq_le (by positivity)
      _ ≤ ε * n := mul_le_mul_of_nonneg_right h5ε₁ (by linarith)
  linarith

/-- **Degree version of Szemerédi's regularity lemma.** For every `0 < ε` and `0 < ℓ₀`, every
graph `G` on `n ≥ regularityBound ε ℓ₀` vertices and every `δ ∈ [0, 1]` admits a vertex partition
`V₀, P 0, …, P (ℓ - 1)` with `ℓ₀ ≤ ℓ ≤ regularityBound ε ℓ₀` and a spanning subgraph `G' ≤ G`
satisfying the four standard degree-regularity properties. -/
theorem szemeredi_regularity_degree_version {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε δ : ℝ} {ℓ₀ : ℕ}
    (hε : 0 < ε) (hℓ₀ : 0 < ℓ₀) (hn : regularityBound ε ℓ₀ ≤ Fintype.card V)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (ℓ : ℕ) (V₀ : Finset V) (P : Fin ℓ → Finset V) (M : ℕ) (G' : SimpleGraph V),
      ∃ _ : DecidableRel G'.Adj,
        (ℓ₀ ≤ ℓ ∧ ℓ ≤ regularityBound ε ℓ₀) ∧
        G' ≤ G ∧
        (Disjoint V₀ (Finset.univ.biUnion P) ∧
          (∀ i j : Fin ℓ, i ≠ j → Disjoint (P i) (P j)) ∧
          V₀ ∪ Finset.univ.biUnion P = Finset.univ) ∧
        ((V₀.card : ℝ) ≤ ε * (Fintype.card V : ℝ) ∧ 0 < M ∧ ∀ i : Fin ℓ, (P i).card = M) ∧
        (∀ v : V, (G.degree v : ℝ) - (δ + ε) * (Fintype.card V : ℝ) ≤ (G'.degree v : ℝ)) ∧
        (∀ i : Fin ℓ, ∀ u ∈ P i, ∀ v ∈ P i, ¬ G'.Adj u v) ∧
        (∀ i j : Fin ℓ, i ≠ j →
          (∀ u ∈ P i, ∀ v ∈ P j, ¬ G'.Adj u v) ∨ IsEpsDeltaRegular G' ε δ (P i) (P j)) := by
  classical
  obtain ⟨ε₁, hε₁_def⟩ : ∃ x : ℝ, x = min (ε / 5) (1 / 5) := ⟨_, rfl⟩
  have hε₁_pos : 0 < ε₁ := hε₁_def ▸ lt_min (by positivity) (by norm_num)
  have hε₁_le_fifth : ε₁ ≤ 1 / 5 := hε₁_def ▸ min_le_right _ _
  have h5ε₁_le : 5 * ε₁ ≤ ε := by
    have h1 : ε₁ ≤ ε / 5 := hε₁_def ▸ min_le_left _ _
    linarith
  have hε'_pos : 0 < ε₁ ^ 2 / 4 := by positivity
  obtain ⟨c₀, hc₀_def⟩ : ∃ x : ℕ, x = ⌈4 / ε₁⌉₊ := ⟨_, rfl⟩
  obtain ⟨k₀, hk₀_def⟩ : ∃ x : ℕ, x = 2 * ℓ₀ + c₀ + 4 := ⟨_, rfl⟩
  obtain ⟨K_max, hK_def⟩ : ∃ x : ℕ, x = SzemerediRegularity.bound (ε₁ ^ 2 / 4) k₀ := ⟨_, rfl⟩
  have hbound_eq : regularityBound ε ℓ₀ = max k₀ (K_max * (c₀ + 6)) := by
    rw [regularityBound_def, ite_eq_left hε]
    dsimp only
    rw [← hε₁_def, ← hc₀_def, ← hk₀_def, ← hK_def]
  have hk₀_le_n : k₀ ≤ Fintype.card V := (le_max_left _ _).trans (hbound_eq ▸ hn)
  have hK_mul_le_n : K_max * (c₀ + 6) ≤ Fintype.card V :=
    (le_max_right _ _).trans (hbound_eq ▸ hn)
  obtain ⟨Q, hQ_eq, hk₀_le_k, hk_le_K_raw, hQ_unif⟩ :=
    szemeredi_regularity G hε'_pos hk₀_le_n
  have hk_le_K : #Q.parts ≤ K_max := hK_def ▸ hk_le_K_raw
  obtain ⟨k, hk_def⟩ : ∃ x : ℕ, x = #Q.parts := ⟨_, rfl⟩
  rw [← hk_def] at hk₀_le_k hk_le_K
  have hc₀_ge20 : 20 ≤ c₀ := by
    have h20 : (20 : ℝ) ≤ 4 / ε₁ := by rw [le_div_iff₀ hε₁_pos]; linarith
    rw [hc₀_def]
    exact (by norm_num : 20 = ⌈(20 : ℝ)⌉₊).trans_le (Nat.ceil_mono h20)
  have hk_pos : 0 < k := by omega
  obtain ⟨q, hq_def⟩ : ∃ x : ℕ, x = Fintype.card V / k := ⟨_, rfl⟩
  have hq_ge : c₀ + 6 ≤ q := by
    rw [hq_def, Nat.le_div_iff_mul_le hk_pos]
    calc (c₀ + 6) * k = k * (c₀ + 6) := Nat.mul_comm _ _
      _ ≤ K_max * (c₀ + 6) := Nat.mul_le_mul_right _ hk_le_K
      _ ≤ Fintype.card V := hK_mul_le_n
  have hq_ge26 : 26 ≤ q := by omega
  have h4_le_ε₁q : (4 : ℝ) ≤ ε₁ * (q : ℝ) := by
    have hc_le : 4 / ε₁ ≤ (c₀ : ℝ) := hc₀_def ▸ Nat.le_ceil (4 / ε₁)
    have hcq : (c₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : c₀ ≤ q)
    have h := (div_le_iff₀ hε₁_pos).mp (hc_le.trans hcq)
    linarith
  have h4_le_ε₁k : (4 : ℝ) ≤ ε₁ * (k : ℝ) := by
    have hc_le : 4 / ε₁ ≤ (c₀ : ℝ) := hc₀_def ▸ Nat.le_ceil (4 / ε₁)
    have hck : (c₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : c₀ ≤ k)
    have h := (div_le_iff₀ hε₁_pos).mp (hc_le.trans hck)
    linarith
  have hW_bounds : ∀ W ∈ Q.parts, q ≤ #W ∧ #W ≤ q + 1 := fun W hW ↦ by
    have h1 := hQ_eq.average_le_card_part hW
    have h2 := hQ_eq.card_part_le_average_add_one hW
    rw [Finset.card_univ, ← hk_def, ← hq_def] at h1 h2
    exact ⟨h1, h2⟩
  let goodParts : Finset (Finset V) := Q.parts.filter fun W ↦
    (#(Q.parts.filter fun U ↦ U ≠ W ∧ ¬ G.IsUniform (ε₁ ^ 2 / 4) W U) : ℝ) ≤ ε₁ * (k : ℝ)
  obtain ⟨ℓ, hℓ_def⟩ : ∃ x : ℕ, x = #goodParts := ⟨_, rfl⟩
  have hgood_ge : (1 - ε₁ / 4) * (k : ℝ) ≤ (ℓ : ℝ) := by
    have h := card_goodParts_ge hε₁_pos hQ_unif
    rwa [← hk_def, ← hℓ_def] at h
  have hℓ₀_le_ℓ : ℓ₀ ≤ ℓ := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hhalf : (1 / 2 : ℝ) * (k : ℝ) ≤ (1 - ε₁ / 4) * (k : ℝ) := by nlinarith
    have h2ℓ₀ : (2 * (ℓ₀ : ℝ)) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * ℓ₀ ≤ k)
    have hreal : (ℓ₀ : ℝ) ≤ (ℓ : ℝ) := by linarith
    exact_mod_cast hreal
  have hℓ_le_k : ℓ ≤ k := by
    rw [hℓ_def, hk_def]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hℓ_le_bound : ℓ ≤ regularityBound ε ℓ₀ := by
    rw [hbound_eq]
    exact ((hℓ_le_k.trans hk_le_K).trans
      (Nat.le_mul_of_pos_right K_max (by omega : 0 < c₀ + 6))).trans (le_max_right _ _)
  let eGood : Fin ℓ ≃ {W // W ∈ goodParts} :=
    (finCongr hℓ_def).trans (goodParts.equivFin).symm
  let W : Fin ℓ → Finset V := fun i ↦ (eGood i).1
  have hW_mem_good : ∀ i : Fin ℓ, W i ∈ goodParts := fun i ↦ (eGood i).2
  have hW_mem_Q : ∀ i : Fin ℓ, W i ∈ Q.parts :=
    fun i ↦ (Finset.mem_filter.mp (hW_mem_good i)).1
  have hW_inj : Function.Injective W := fun _ _ hij ↦ eGood.injective (Subtype.ext hij)
  have hW_disj : ∀ i j : Fin ℓ, i ≠ j → Disjoint (W i) (W j) := fun i j hij ↦
    Q.disjoint (hW_mem_Q i) (hW_mem_Q j) (hW_inj.ne hij)
  let S : Fin ℓ → Finset (Fin ℓ) := fun i ↦ Finset.univ.filter fun j ↦
    j ≠ i ∧ G.IsUniform (ε₁ ^ 2 / 4) (W i) (W j) ∧ (G.edgeDensity (W i) (W j) : ℝ) < δ + ε₁
  let Z : Fin ℓ → Finset V := fun i ↦ (W i).filter fun x ↦
    (δ + 2 * ε₁) * (Fintype.card V : ℝ) < ∑ j ∈ S i, (G.degreeIn (W j) x : ℝ)
  obtain ⟨r, hr_def⟩ : ∃ x : ℕ, x = ⌈ε₁ * (q : ℝ)⌉₊ := ⟨_, rfl⟩
  have hr_ge : ε₁ * (q : ℝ) ≤ (r : ℝ) := hr_def ▸ Nat.le_ceil _
  have hr_lt : (r : ℝ) < ε₁ * (q : ℝ) + 1 := hr_def ▸ Nat.ceil_lt_add_one (by positivity)
  have hr_le_q : r ≤ q := by
    have hq26 : (26 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge26
    have h1 : ε₁ * (q : ℝ) ≤ (1 / 5) * (q : ℝ) :=
      mul_le_mul_of_nonneg_right hε₁_le_fifth (by positivity)
    have hreal : (r : ℝ) < (q : ℝ) := by linarith
    exact_mod_cast hreal.le
  obtain ⟨M, hM_def⟩ : ∃ x : ℕ, x = q - r := ⟨_, rfl⟩
  have hM_cast : (M : ℝ) = (q : ℝ) - (r : ℝ) := hM_def ▸ Nat.cast_sub hr_le_q
  have hM_pos : 0 < M := by
    have hq26 : (26 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge26
    have h1 : ε₁ * (q : ℝ) ≤ (1 / 5) * (q : ℝ) :=
      mul_le_mul_of_nonneg_right hε₁_le_fifth (by positivity)
    have hreal : 2 * (r : ℝ) < (q : ℝ) := by linarith
    have h2r : 2 * r < q := by exact_mod_cast hreal
    omega
  have hM_ge_half : ∀ i : Fin ℓ, (1 / 2 : ℝ) * ((W i).card : ℝ) ≤ (M : ℝ) := fun i ↦ by
    have hWi_le : ((W i).card : ℝ) ≤ (q : ℝ) + 1 := by
      exact_mod_cast (hW_bounds (W i) (hW_mem_Q i)).2
    have hq26 : (26 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge26
    have h1 : ε₁ * (q : ℝ) ≤ (1 / 5) * (q : ℝ) :=
      mul_le_mul_of_nonneg_right hε₁_le_fifth (by positivity)
    linarith
  have hP_exists : ∀ i : Fin ℓ, ∃ P_i : Finset V, P_i ⊆ W i \ Z i ∧ P_i.card = M := fun i ↦ by
    have hWi_ge_q : q ≤ (W i).card := (hW_bounds (W i) (hW_mem_Q i)).1
    have hWi_ne : (W i).Nonempty := Finset.card_pos.mp (by omega)
    have hZ_lt : ((Z i).card : ℝ) < (ε₁ ^ 2 / 4) * ((W i).card : ℝ) :=
      card_sparseHighDeg_lt hW_disj hε₁_pos hε₁_le_fifth hδ.1 i hWi_ne
    have hWi_le : ((W i).card : ℝ) ≤ (q : ℝ) + 1 := by
      exact_mod_cast (hW_bounds (W i) (hW_mem_Q i)).2
    have hZ_lt_r : (Z i).card ≤ r := by
      have h1 : (ε₁ ^ 2 / 4) * ((W i).card : ℝ) ≤ (ε₁ ^ 2 / 4) * ((q : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hWi_le (by positivity)
      have hq26 : (26 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge26
      have h2 : (ε₁ ^ 2 / 4) * ((q : ℝ) + 1) ≤ ε₁ * (q : ℝ) := by
        have hεq : 0 ≤ ε₁ * (q : ℝ) := by positivity
        nlinarith
      have hreal : ((Z i).card : ℝ) < (r : ℝ) := by linarith
      exact_mod_cast hreal.le
    have hZ_sub : Z i ⊆ W i := Finset.filter_subset _ _
    have hsdiff_ge : M ≤ (W i \ Z i).card := by
      rw [Finset.card_sdiff_of_subset hZ_sub]
      omega
    exact Finset.exists_subset_card_eq hsdiff_ge
  let P : Fin ℓ → Finset V := fun i ↦ (hP_exists i).choose
  have hP_sub_WZ : ∀ i : Fin ℓ, P i ⊆ W i \ Z i := fun i ↦ (hP_exists i).choose_spec.1
  have hP_sub_W : ∀ i : Fin ℓ, P i ⊆ W i := fun i ↦ (hP_sub_WZ i).trans sdiff_subset
  have hP_card : ∀ i : Fin ℓ, (P i).card = M := fun i ↦ (hP_exists i).choose_spec.2
  have hP_disj : ∀ i j : Fin ℓ, i ≠ j → Disjoint (P i) (P j) := fun i j hij ↦
    (hW_disj i j hij).mono (hP_sub_W i) (hP_sub_W j)
  let V₀ : Finset V := Finset.univ \ Finset.univ.biUnion P
  have hV₀_disj : Disjoint V₀ (Finset.univ.biUnion P) := disjoint_sdiff_self_left
  have hV₀_union : V₀ ∪ Finset.univ.biUnion P = Finset.univ :=
    Finset.sdiff_union_of_subset (Finset.subset_univ _)
  have hk_mul_q_le : (k : ℝ) * (q : ℝ) ≤ (Fintype.card V : ℝ) := by
    rw [hq_def]
    exact_mod_cast Nat.mul_div_le (Fintype.card V) k
  have hk_q1_le : (k : ℝ) * ((q : ℝ) + 1) ≤ (27 / 26 : ℝ) * (Fintype.card V : ℝ) := by
    have hq26 : (26 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge26
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : (k : ℝ) * ((q : ℝ) + 1) ≤ (27 / 26 : ℝ) * ((k : ℝ) * (q : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hq26 hk_nn
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hk_mul_q_le (by norm_num))
  have hV₀_card_le : (V₀.card : ℝ) ≤ ε * (Fintype.card V : ℝ) := by
    have hP_union_card : (Finset.univ.biUnion P).card = ℓ * M := by
      have hpdisj : ((Finset.univ : Finset (Fin ℓ)) : Set (Fin ℓ)).PairwiseDisjoint P :=
        fun i _ j _ hij ↦ hP_disj i j hij
      rw [Finset.card_biUnion hpdisj, Finset.sum_congr rfl fun i _ ↦ hP_card i,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hℓM_le_n : ℓ * M ≤ Fintype.card V := by
      rw [← hP_union_card, ← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ _)
    have hV₀_eq : (V₀.card : ℝ) = (Fintype.card V : ℝ) - (ℓ : ℝ) * (M : ℝ) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        hP_union_card, Nat.cast_sub hℓM_le_n, Nat.cast_mul]
    have hn_le_kq1 : (Fintype.card V : ℝ) ≤ (k : ℝ) * ((q : ℝ) + 1) := by
      have hlt : Fintype.card V < k * (q + 1) := by
        rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hk_pos, ← hq_def]
        exact lt_add_one q
      exact_mod_cast hlt.le
    rw [hV₀_eq]
    exact v0_size_arith hε₁_pos hε₁_le_fifth h5ε₁_le (Nat.cast_nonneg k) h4_le_ε₁q
      hk_mul_q_le hn_le_kq1 hgood_ge hr_lt hM_cast (Nat.cast_nonneg M)
  let keepPair : Fin ℓ → Fin ℓ → Prop := fun i j ↦
    i ≠ j ∧ G.IsUniform (ε₁ ^ 2 / 4) (W i) (W j) ∧ δ + ε₁ ≤ (G.edgeDensity (W i) (W j) : ℝ)
  have hkeep_symm : ∀ {i j : Fin ℓ}, keepPair i j → keepPair j i := by
    rintro i j ⟨hij, hunif, hdens⟩
    exact ⟨hij.symm, hunif.symm, by rwa [G.edgeDensity_comm]⟩
  let G' : SimpleGraph V :=
    { Adj u v := G.Adj u v ∧
        ((u ∈ V₀ ∨ v ∈ V₀) ∨ ∃ i j : Fin ℓ, keepPair i j ∧ u ∈ P i ∧ v ∈ P j)
      symm := ⟨fun u v h ↦ by
        rcases h with ⟨hadj, hcond⟩
        refine ⟨hadj.symm, ?_⟩
        rcases hcond with hV | ⟨i, j, hkp, hu, hv⟩
        · exact Or.inl hV.symm
        · exact Or.inr ⟨j, i, hkeep_symm hkp, hv, hu⟩⟩
      loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩ }
  have hG'_le : G' ≤ G := fun _ _ h ↦ h.1
  have hP_not_V₀ : ∀ {i : Fin ℓ} {u : V}, u ∈ P i → u ∉ V₀ := fun {i u} hu hu0 ↦
    (Finset.mem_sdiff.mp hu0).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hu⟩)
  have hG'_indep : ∀ i : Fin ℓ, ∀ u ∈ P i, ∀ v ∈ P i, ¬ G'.Adj u v := by
    intro i u hu v hv hadj
    rcases hadj.2 with (hu0 | hv0) | ⟨i', j', hkp, hu', hv'⟩
    · exact hP_not_V₀ hu hu0
    · exact hP_not_V₀ hv hv0
    · have hi : i = i' := by
        by_contra hne
        exact Finset.disjoint_left.mp (hP_disj i i' hne) hu hu'
      have hj : i = j' := by
        by_contra hne
        exact Finset.disjoint_left.mp (hP_disj i j' hne) hv hv'
      exact hkp.1 (hi.symm.trans hj)
  have hG'_pair_iff : ∀ {i j : Fin ℓ} {u v : V}, u ∈ P i → v ∈ P j →
      (G'.Adj u v ↔ keepPair i j ∧ G.Adj u v) := by
    intro i j u v hu hv
    constructor
    · rintro ⟨hadj, (hu0 | hv0) | ⟨i', j', hkp, hu', hv'⟩⟩
      · exact (hP_not_V₀ hu hu0).elim
      · exact (hP_not_V₀ hv hv0).elim
      · have hi : i' = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hP_disj i' i hne) hu' hu
        have hj : j' = j := by
          by_contra hne
          exact Finset.disjoint_left.mp (hP_disj j' j hne) hv' hv
        subst hi hj
        exact ⟨hkp, hadj⟩
    · rintro ⟨hkp, hadj⟩
      exact ⟨hadj, Or.inr ⟨i, j, hkp, hu, hv⟩⟩
  have hG'_deg : ∀ v : V,
      (G.degree v : ℝ) - (δ + ε) * (Fintype.card V : ℝ) ≤ (G'.degree v : ℝ) := by
    intro v
    by_cases hv0 : v ∈ V₀
    · have heq : G'.degree v = G.degree v := by
        rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
        congr 1; ext w
        simp only [SimpleGraph.mem_neighborFinset]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inl (Or.inl hv0)⟩⟩
      rw [heq]
      have hnn : 0 ≤ (δ + ε) * (Fintype.card V : ℝ) :=
        mul_nonneg (by linarith [hδ.1]) (Nat.cast_nonneg _)
      linarith
    · have hvP : v ∈ Finset.univ.biUnion P := by
        have hmem : v ∈ V₀ ∪ Finset.univ.biUnion P := hV₀_union.symm ▸ Finset.mem_univ v
        exact (Finset.mem_union.mp hmem).resolve_left hv0
      obtain ⟨i, -, hvi⟩ := Finset.mem_biUnion.mp hvP
      have hvi_WZ : v ∈ W i \ Z i := hP_sub_WZ i hvi
      have hvi_W : v ∈ W i := (Finset.mem_sdiff.mp hvi_WZ).1
      have hvi_not_Z : v ∉ Z i := (Finset.mem_sdiff.mp hvi_WZ).2
      let delSet : Finset V := (G.neighborFinset v).filter fun u ↦ ¬ G'.Adj v u
      have hdeg_split : G.degree v = G'.degree v + delSet.card := by
        rw [← G.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
        have hkeep : G'.neighborFinset v = (G.neighborFinset v).filter (G'.Adj v) := by
          ext u
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
          exact ⟨fun h ↦ ⟨h.1, h⟩, fun h ↦ h.2⟩
        rw [hkeep]
        exact (Finset.card_filter_add_card_filter_not _).symm
      let badParts_i : Finset (Finset V) :=
        Q.parts.filter fun U ↦ U ≠ W i ∧ ¬ G.IsUniform (ε₁ ^ 2 / 4) (W i) U
      let D₁ : Finset V := W i
      let D₂ : Finset V := badParts_i.biUnion id
      let D₃ : Finset V := (S i).biUnion fun j ↦ G.neighborFinsetIn (W j) v
      have hdel_sub3 : delSet ⊆ D₁ ∪ D₂ ∪ D₃ := by
        intro u hu
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
        obtain ⟨hadj, hnot⟩ := hu
        have hu_not_V₀ : u ∉ V₀ := fun hu0 ↦ hnot ⟨hadj, Or.inl (Or.inr hu0)⟩
        have hu_in_P : u ∈ Finset.univ.biUnion P := by
          have hmem : u ∈ V₀ ∪ Finset.univ.biUnion P := hV₀_union.symm ▸ Finset.mem_univ u
          exact (Finset.mem_union.mp hmem).resolve_left hu_not_V₀
        obtain ⟨j, -, huj⟩ := Finset.mem_biUnion.mp hu_in_P
        by_cases hij : j = i
        · subst hij
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (hP_sub_W j huj))
        · by_cases hunif : G.IsUniform (ε₁ ^ 2 / 4) (W i) (W j)
          · by_cases hdens : δ + ε₁ ≤ (G.edgeDensity (W i) (W j) : ℝ)
            · exact (hnot ⟨hadj, Or.inr ⟨i, j, ⟨Ne.symm hij, hunif, hdens⟩, hvi, huj⟩⟩).elim
            · push Not at hdens
              have hjS : j ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij, hunif, hdens⟩
              have huN : u ∈ G.neighborFinsetIn (W j) v :=
                SimpleGraph.mem_neighborFinsetIn.mpr ⟨hP_sub_W j huj, hadj⟩
              exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjS, huN⟩)
          · have hWj_bad : W j ∈ badParts_i :=
              Finset.mem_filter.mpr ⟨hW_mem_Q j, hW_inj.ne hij, hunif⟩
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨W j, hWj_bad, hP_sub_W j huj⟩))
      have hD₁_le : (D₁.card : ℝ) ≤ ε₁ * (Fintype.card V : ℝ) := by
        have h1 : (D₁.card : ℝ) ≤ (q : ℝ) + 1 := by
          exact_mod_cast (hW_bounds (W i) (hW_mem_Q i)).2
        have hq_pos : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
        have hmul1 : (4 : ℝ) * (q : ℝ) ≤ (ε₁ * (k : ℝ)) * (q : ℝ) :=
          mul_le_mul_of_nonneg_right h4_le_ε₁k (by positivity)
        have hmul2 : ε₁ * ((k : ℝ) * (q : ℝ)) ≤ ε₁ * (Fintype.card V : ℝ) :=
          mul_le_mul_of_nonneg_left hk_mul_q_le hε₁_pos.le
        linarith [show (ε₁ * (k : ℝ)) * (q : ℝ) = ε₁ * ((k : ℝ) * (q : ℝ)) by ring]
      have hD₂_le : (D₂.card : ℝ) ≤ (2 : ℝ) * ε₁ * (Fintype.card V : ℝ) := by
        have hbad_card : (badParts_i.card : ℝ) ≤ ε₁ * (k : ℝ) :=
          (Finset.mem_filter.mp (hW_mem_good i)).2
        have hbi_le : D₂.card ≤ ∑ U ∈ badParts_i, U.card := Finset.card_biUnion_le
        have hsum_le : ∑ U ∈ badParts_i, (U.card : ℝ) ≤
            (badParts_i.card : ℝ) * ((q : ℝ) + 1) := by
          calc ∑ U ∈ badParts_i, (U.card : ℝ)
              ≤ ∑ _U ∈ badParts_i, ((q : ℝ) + 1) := by
                refine Finset.sum_le_sum fun U hU ↦ ?_
                exact_mod_cast (hW_bounds U (Finset.mem_filter.mp hU).1).2
            _ = (badParts_i.card : ℝ) * ((q : ℝ) + 1) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        have hbi_real : (D₂.card : ℝ) ≤ ∑ U ∈ badParts_i, (U.card : ℝ) := by
          exact_mod_cast hbi_le
        have hmul1 : (badParts_i.card : ℝ) * ((q : ℝ) + 1) ≤
            (ε₁ * (k : ℝ)) * ((q : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hbad_card (by positivity)
        have hmul2 : ε₁ * ((k : ℝ) * ((q : ℝ) + 1)) ≤
            ε₁ * ((27 / 26 : ℝ) * (Fintype.card V : ℝ)) :=
          mul_le_mul_of_nonneg_left hk_q1_le hε₁_pos.le
        have hmul3 : 0 ≤ ε₁ * (Fintype.card V : ℝ) := by positivity
        linarith [show (ε₁ * (k : ℝ)) * ((q : ℝ) + 1) = ε₁ * ((k : ℝ) * ((q : ℝ) + 1)) by ring]
      have hD₃_le : (D₃.card : ℝ) ≤ (δ + 2 * ε₁) * (Fintype.card V : ℝ) := by
        have hnot_lt : ¬ (δ + 2 * ε₁) * (Fintype.card V : ℝ) <
            ∑ j ∈ S i, (G.degreeIn (W j) v : ℝ) :=
          fun hlt ↦ hvi_not_Z (Finset.mem_filter.mpr ⟨hvi_W, hlt⟩)
        have hbi_le : (D₃.card : ℝ) ≤ ∑ j ∈ S i, (G.degreeIn (W j) v : ℝ) := by
          have h1 : D₃.card ≤ ∑ j ∈ S i, (G.neighborFinsetIn (W j) v).card :=
            Finset.card_biUnion_le
          exact_mod_cast h1
        linarith [not_lt.mp hnot_lt]
      have hdel_le : (delSet.card : ℝ) ≤ (δ + ε) * (Fintype.card V : ℝ) := by
        have hu1 : delSet.card ≤ (D₁ ∪ D₂ ∪ D₃).card := Finset.card_le_card hdel_sub3
        have hu2 : (D₁ ∪ D₂ ∪ D₃).card ≤ (D₁ ∪ D₂).card + D₃.card := Finset.card_union_le _ _
        have hu3 : (D₁ ∪ D₂).card ≤ D₁.card + D₂.card := Finset.card_union_le _ _
        have htot : (delSet.card : ℝ) ≤ (D₁.card : ℝ) + (D₂.card : ℝ) + (D₃.card : ℝ) := by
          exact_mod_cast hu1.trans (hu2.trans (Nat.add_le_add_right hu3 _))
        have h5n : 5 * ε₁ * (Fintype.card V : ℝ) ≤ ε * (Fintype.card V : ℝ) :=
          mul_le_mul_of_nonneg_right h5ε₁_le (Nat.cast_nonneg _)
        linarith
      have hdeg_real : (G.degree v : ℝ) = (G'.degree v : ℝ) + (delSet.card : ℝ) := by
        exact_mod_cast hdeg_split
      linarith
  have hε₁_sq_le : ε₁ ^ 2 ≤ ε₁ := by
    calc ε₁ ^ 2 = ε₁ * ε₁ := sq ε₁
      _ ≤ ε₁ * 1 := mul_le_mul_of_nonneg_left (hε₁_le_fifth.trans (by norm_num)) hε₁_pos.le
      _ = ε₁ := mul_one ε₁
  have hε'_half : ε₁ ^ 2 / 4 ≤ 1 / 2 := by linarith
  have hε'_le_ε₁ : ε₁ ^ 2 / 4 ≤ ε₁ := by linarith
  have h2ε'_le_ε : 2 * (ε₁ ^ 2 / 4) / (1 / 2) ≤ ε := by
    have heq : 2 * (ε₁ ^ 2 / 4) / (1 / 2) = ε₁ ^ 2 := by ring
    rw [heq]; linarith
  have hG'_reg_or_empty : ∀ i j : Fin ℓ, i ≠ j →
      (∀ u ∈ P i, ∀ v ∈ P j, ¬ G'.Adj u v) ∨ IsEpsDeltaRegular G' ε δ (P i) (P j) := by
    intro i j hij
    by_cases hkp : keepPair i j
    · right
      have hunif_W : G.IsUniform (ε₁ ^ 2 / 4) (W i) (W j) := hkp.2.1
      have hdens_W : δ + ε₁ ≤ (G.edgeDensity (W i) (W j) : ℝ) := hkp.2.2
      have hinter_eq : ∀ X ⊆ P i, ∀ Y ⊆ P j, G'.interedges X Y = G.interedges X Y := by
        intro X hX Y hY
        ext ⟨u, v⟩
        simp only [SimpleGraph.mk_mem_interedges_iff]
        exact and_congr_right fun huX ↦ and_congr_right fun hvY ↦
          (hG'_pair_iff (hX huX) (hY hvY)).trans (and_iff_right hkp)
      have hdens_eq : ∀ X ⊆ P i, ∀ Y ⊆ P j, pairDensity G' X Y = pairDensity G X Y := by
        intro X hX Y hY
        rw [pairDensity_def, pairDensity_def, hinter_eq X hX Y hY]
      have hPi_half : (1 / 2 : ℝ) * ((W i).card : ℝ) ≤ ((P i).card : ℝ) := by
        rw [hP_card i]; exact hM_ge_half i
      have hPj_half : (1 / 2 : ℝ) * ((W j).card : ℝ) ≤ ((P j).card : ℝ) := by
        rw [hP_card j]; exact hM_ge_half j
      have hunif_P_G : G.IsUniform (2 * (ε₁ ^ 2 / 4) / (1 / 2)) (P i) (P j) :=
        hunif_W.subset (hP_sub_W i) (hP_sub_W j) (by norm_num) hε'_half hPi_half hPj_half
      have hunif_P_ε : G.IsUniform ε (P i) (P j) := hunif_P_G.mono h2ε'_le_ε
      have hreg_G : IsEpsRegular G ε (P i) (P j) :=
        isEpsRegular_of_isUniform (hP_disj i j hij) hunif_P_ε
      have hreg_G' : IsEpsRegular G' ε (P i) (P j) := by
        refine ⟨hP_disj i j hij, fun X hX Y hY hXc hYc ↦ ?_⟩
        rw [hdens_eq X hX Y hY, hdens_eq (P i) Subset.rfl (P j) Subset.rfl]
        exact hreg_G.2 X hX Y hY hXc hYc
      have hdens_P_G : (G.edgeDensity (W i) (W j) : ℝ) - (ε₁ ^ 2 / 4) ≤
          (G.edgeDensity (P i) (P j) : ℝ) :=
        SimpleGraph.edgeDensity_sub_le_of_isUniform hunif_W (hP_sub_W i) (hP_sub_W j)
          hε'_half hPi_half hPj_half
      have hdens_P_G' : δ ≤ pairDensity G' (P i) (P j) := by
        rw [hdens_eq (P i) Subset.rfl (P j) Subset.rfl, pairDensity_eq_edgeDensity]
        linarith
      exact ⟨hreg_G', hdens_P_G'⟩
    · left
      intro u hu v hv hadj
      exact hkp ((hG'_pair_iff hu hv).mp hadj).1
  exact ⟨ℓ, V₀, P, M, G', inferInstance, ⟨hℓ₀_le_ℓ, hℓ_le_bound⟩, hG'_le,
    ⟨hV₀_disj, hP_disj, hV₀_union⟩, ⟨hV₀_card_le, hM_pos, hP_card⟩, hG'_deg,
    hG'_indep, hG'_reg_or_empty⟩

end DegreeRegularity

end Papers.arxiv_2412_14364
