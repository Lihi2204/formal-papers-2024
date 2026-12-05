module
/- Source paper attribution (adapted work): "The distilled Vietoris Rips filtration for
   persistent homology and a new memory efficient algorithm" by Musashi Ayrton Koyama, Vanessa
   Robins, Katharine Turner (2024), https://arxiv.org/abs/2412.07805.
   Copyright (c) 2024 The Authors. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/).
   Modifications: adapted into Lean 4 formal statements and proofs; provided without
   warranties, and no endorsement by the original authors is implied. See
   Papers/arxiv_2412_07805/README.md. -/

public import Mathlib.Data.List.Nodup
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Logic.Relation
public import Mathlib.Order.Cover
public import Papers.arxiv_2412_07805.VietorisRips

/-!
# Section 2.5 (Part I): Poset Matchings, Morse Digraphs, and the Closure Operator

This module formalizes Subsections 2.5.1–2.5.3 (`arxiv_copy.tex` lines 522–656) and Lemma 2.56:
- Definition 2.42 (`CoversInPoset`) & Examples 2.43–2.44 (`simplicialFacePoset_covers_iff`,
  `vrFacePoset_covers_iff`),
- Definition 2.45 (`PartialMatching`),
- Definition 2.46 (`IsGradientCycle`, `IsAcyclicMatching`),
- Definition 2.47 (`mUp`, `mDown`, `criticalSimplices`, `mUpQ`, `mDownQ`, `criticalSimplicesQ`),
- Definition 2.48 & Remark 2.49 (`MorseEdge`, acyclicity, and DAG layer decomposition),
- Definition 2.50 (`morseReach`),
- Definition 2.51 & Remark 2.52 (`closureMap`, `support_closureMap_subset_morseReach`),
- Kronecker pairing (`boundarySucc_closureMap_apply_pairDown`), basis sets (`basisR`, `basisUp`,
  `basisDown`, `morseNewBasisSet`), and Lemma 2.56 (`mUp_has_no_cycles`).
-/

@[expose] public section

namespace Papers.arxiv_2412_07805

open Finset

/-- **Definition 2.42** (`Covering in a partially ordered set`, `arxiv_copy.tex` lines 527–529):
In a poset `P`, `σ` covers `τ` (`τ ≺ σ`) if `τ < σ` and no `ν ∈ P` satisfies `τ < ν < σ`. -/
def CoversInPoset {P : Type*} [PartialOrder P] (σ τ : P) : Prop :=
  τ ⋖ σ

theorem coversInPoset_iff {P : Type*} [PartialOrder P] {σ τ : P} :
    CoversInPoset σ τ ↔ τ < σ ∧ ¬ ∃ ν : P, τ < ν ∧ ν < σ := by
  unfold CoversInPoset
  rw [covBy_iff_lt_and_eq_or_eq]
  constructor
  · rintro ⟨hlt, hmid⟩
    refine ⟨hlt, ?_⟩
    rintro ⟨ν, hτν, hνσ⟩
    rcases hmid ν (le_of_lt hτν) (le_of_lt hνσ) with rfl | rfl
    · exact lt_irrefl _ hτν
    · exact lt_irrefl _ hνσ
  · rintro ⟨hlt, hno⟩
    refine ⟨hlt, fun ν hτν hνσ => ?_⟩
    rcases eq_or_lt_of_le hτν with rfl | hlt₁
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hνσ with rfl | hlt₂
      · exact Or.inr rfl
      · exact False.elim (hno ⟨ν, hlt₁, hlt₂⟩)

/-- Concrete producer: in `Bool`, `true` covers `false`. -/
theorem coversInPoset_bool : CoversInPoset true false := by
  rw [coversInPoset_iff]
  refine ⟨by decide, ?_⟩
  rintro ⟨b, hb₁, hb₂⟩
  cases b
  · exact absurd hb₁ (by decide)
  · exact absurd hb₂ (by decide)

/-- Face poset `{σ : Finset X // σ ∈ K}` ordered by inclusion `⊆`. -/
abbrev FacePoset {X : Type*} (K : PreAbstractSimplicialComplex X) : Type _ :=
  {σ : Finset X // σ ∈ K}

/-- Simplicial covering relation `τ ≺ σ` (`τ ⊂ σ` of codimension `1`). -/
def SimplicialCovers {X : Type*} (τ σ : Finset X) : Prop :=
  τ ⊂ σ ∧ σ.card = τ.card + 1

/-- Concrete producer: `{x} ≺ {x, y}` for `x ≠ y`. -/
theorem simplicialCovers_singleton_pair {X : Type*} [DecidableEq X] {x y : X} (hxy : x ≠ y) :
    SimplicialCovers ({x} : Finset X) {x, y} := by
  refine ⟨(isProperFace_singleton_pair_top hxy).2.2, ?_⟩
  have hnx : x ∉ ({y} : Finset X) := by simpa using hxy
  rw [Finset.card_insert_of_notMem hnx, Finset.card_singleton, Finset.card_singleton]

/-- **Example 2.44** (`\label{poset-example}`, `arxiv_copy.tex` lines 535–538):
Viewing a simplicial complex `K` as a poset under face inclusion, `σ` covers `τ` iff `τ ⊂ σ` and
`dim(σ) = dim(τ) + 1` (equivalently `SimplicialCovers τ σ`). -/
theorem simplicialFacePoset_covers_iff {X : Type*}
    (K : PreAbstractSimplicialComplex X) (τ σ : FacePoset K) :
    CoversInPoset σ τ ↔ τ.1 ⊂ σ.1 ∧ simplexDim σ.1 = simplexDim τ.1 + 1 := by
  classical
  rw [coversInPoset_iff]
  have hτ_ne : τ.1.Nonempty := (K.isRelLowerSet_faces τ.2).1
  have hσ_ne : σ.1.Nonempty := (K.isRelLowerSet_faces σ.2).1
  have hτ_pos : 0 < τ.1.card := Finset.card_pos.mpr hτ_ne
  have hσ_pos : 0 < σ.1.card := Finset.card_pos.mpr hσ_ne
  change (τ.1 ⊂ σ.1 ∧ ¬ ∃ ν : FacePoset K, τ.1 ⊂ ν.1 ∧ ν.1 ⊂ σ.1) ↔
    τ.1 ⊂ σ.1 ∧ simplexDim σ.1 = simplexDim τ.1 + 1
  constructor
  · rintro ⟨hsub, hno⟩
    refine ⟨hsub, ?_⟩
    have hlt_c : τ.1.card < σ.1.card := Finset.card_lt_card hsub
    by_contra hdim_ne
    have hgt1 : 1 < (σ.1 \ τ.1).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub.subset]
      rw [simplexDim_def, simplexDim_def] at hdim_ne
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt1
    have hu_σ : u ∈ σ.1 := (Finset.mem_sdiff.mp hu).1
    have hu_nτ : u ∉ τ.1 := (Finset.mem_sdiff.mp hu).2
    have hv_σ : v ∈ σ.1 := (Finset.mem_sdiff.mp hv).1
    have hv_nτ : v ∉ τ.1 := (Finset.mem_sdiff.mp hv).2
    let η : Finset X := insert u τ.1
    have hη_ssub_σ : η ⊂ σ.1 := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.insert_subset hu_σ hsub.subset, fun heq => ?_⟩
      have hv_η : v ∈ η := heq ▸ hv_σ
      rcases Finset.mem_insert.mp hv_η with rfl | hvτ
      · exact huv rfl
      · exact hv_nτ hvτ
    have hη_mem : η ∈ K :=
      (K.isRelLowerSet_faces σ.2).2 hη_ssub_σ.subset (Finset.insert_nonempty u τ.1)
    have hτ_ssub_η : τ.1 ⊂ η := by
      rw [Finset.ssubset_iff_subset_ne]
      exact ⟨Finset.subset_insert u τ.1, fun heq => hu_nτ (heq ▸ Finset.mem_insert_self u τ.1)⟩
    exact hno ⟨⟨η, hη_mem⟩, hτ_ssub_η, hη_ssub_σ⟩
  · rintro ⟨hsub, hdim⟩
    refine ⟨hsub, ?_⟩
    rintro ⟨ν, h₁, h₂⟩
    have hc₁ : τ.1.card < ν.1.card := Finset.card_lt_card h₁
    have hc₂ : ν.1.card < σ.1.card := Finset.card_lt_card h₂
    rw [simplexDim_def, simplexDim_def] at hdim
    omega

/-- **Example 2.43** (`arxiv_copy.tex` lines 531–533):
Covering characterization in the Vietoris-Rips face poset `𝒱_∞(X)`. -/
theorem vrFacePoset_covers_iff {X : Type*}
    (τ σ : FacePoset (vietorisRipsTop X)) :
    CoversInPoset σ τ ↔ τ.1 ⊂ σ.1 ∧ simplexDim σ.1 = simplexDim τ.1 + 1 :=
  simplicialFacePoset_covers_iff (vietorisRipsTop X) τ σ

/-- **Definition 2.45** (`Partial matching`, `arxiv_copy.tex` lines 542–552):
A subset `M ⊆ K` equipped with an involution `μ : M → M` such that `μ(σ)` covers `σ` or `σ`
covers `μ(σ)` for every `σ ∈ M`. -/
structure PartialMatching {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) where
  /-- Subset `M ⊆ K` of matched simplices. -/
  matched : Finset (Finset X)
  /-- Pairing involution `μ : Finset X → Finset X` on `matched`. -/
  pair : Finset X → Finset X
  /-- Every matched simplex belongs to `K`. -/
  matched_mem : ∀ ⦃σ : Finset X⦄, σ ∈ matched → σ ∈ K
  /-- `pair` maps `matched` into `matched`. -/
  pair_mem : ∀ ⦃σ : Finset X⦄, σ ∈ matched → pair σ ∈ matched
  /-- `pair` is an involution on `matched`. -/
  pair_involutive : ∀ ⦃σ : Finset X⦄, σ ∈ matched → pair (pair σ) = σ
  /-- Every matched simplex either is covered by or covers its partner. -/
  pair_covers :
    ∀ ⦃σ : Finset X⦄, σ ∈ matched →
      SimplicialCovers σ (pair σ) ∨ SimplicialCovers (pair σ) σ

/-- Unconditional producer: the empty partial matching on any simplicial complex `K`. -/
def emptyPartialMatching {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) : PartialMatching K where
  matched := ∅
  pair := id
  matched_mem _ h := False.elim (Finset.notMem_empty _ h)
  pair_mem _ h := False.elim (Finset.notMem_empty _ h)
  pair_involutive _ _ := rfl
  pair_covers _ h := False.elim (Finset.notMem_empty _ h)

/-- Alternating cycle condition of **Definition 2.46** (`arxiv_copy.tex` equation (6), line 559):
`σ_1 ≻ μ(σ_1) ≺ σ_2 ≻ ... ≺ σ_l ≻ μ(σ_l) ≺ σ_1` with `l ≥ 2` and `σ_i` distinct. -/
def IsGradientCycle {X : Type*} [Fintype X] [DecidableEq X] {K : PreAbstractSimplicialComplex X}
    (μ : PartialMatching K) (cyc : List (Finset X)) : Prop :=
  ∃ _ : 2 ≤ cyc.length,
    cyc.Nodup ∧
      (∀ σ ∈ cyc, σ ∈ μ.matched ∧ SimplicialCovers (μ.pair σ) σ) ∧
      ∀ i : Fin cyc.length,
        SimplicialCovers (μ.pair (cyc.get i))
          (cyc.get ⟨(i.1 + 1) % cyc.length, Nat.mod_lt _ i.pos⟩)

/-- **Definition 2.46** (`Acyclic partial matching`, `arxiv_copy.tex` lines 556–562):
`μ` has no alternating gradient cycle of length `l ≥ 2`. -/
def IsAcyclicMatching {X : Type*} [Fintype X] [DecidableEq X] {K : PreAbstractSimplicialComplex X}
    (μ : PartialMatching K) : Prop :=
  ¬ ∃ cyc : List (Finset X), IsGradientCycle μ cyc

/-- Concrete producer: `emptyPartialMatching K` is acyclic. -/
theorem emptyPartialMatching_isAcyclic {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) :
    IsAcyclicMatching (emptyPartialMatching K) := by
  rintro ⟨cyc, hlen, _, hmem, _⟩
  cases cyc with
  | nil => simp at hlen
  | cons a _ =>
    have ha := (hmem a List.mem_cons_self).1
    exact Finset.notMem_empty a ha

/-- Finite set of all simplices of `K`. -/
noncomputable def allSimplices {X : Type*} [Fintype X]
    (K : PreAbstractSimplicialComplex X) : Finset (Finset X) := by
  classical
  exact Finset.univ.filter fun σ => σ ∈ K

@[simp]
theorem mem_allSimplices_iff {X : Type*} [Fintype X]
    {K : PreAbstractSimplicialComplex X} {σ : Finset X} :
    σ ∈ allSimplices K ↔ σ ∈ K := by
  unfold allSimplices
  simp

/-- Finite set of all `q`-simplices of `K`. -/
noncomputable def qSimplices {X : Type*} [Fintype X]
    (K : PreAbstractSimplicialComplex X) (q : ℕ) : Finset (Simplex X q) := by
  classical
  exact Finset.univ.filter fun σ => σ.1 ∈ K

@[simp]
theorem mem_qSimplices_iff {X : Type*} [Fintype X]
    {K : PreAbstractSimplicialComplex X} {q : ℕ} {σ : Simplex X q} :
    σ ∈ qSimplices K q ↔ σ.1 ∈ K := by
  unfold qSimplices
  simp

/-- **Definition 2.47** (`M^↑`, `arxiv_copy.tex` line 571):
Matched simplices `σ ∈ M` that cover `μ(σ)`. -/
noncomputable def mUp {X : Type*} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} (μ : PartialMatching K) : Finset (Finset X) := by
  classical
  exact μ.matched.filter fun σ => SimplicialCovers (μ.pair σ) σ

/-- **Definition 2.47** (`M^↓`, `arxiv_copy.tex` line 573):
Matched simplices `σ ∈ M` covered by `μ(σ)`. -/
noncomputable def mDown {X : Type*} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} (μ : PartialMatching K) : Finset (Finset X) := by
  classical
  exact μ.matched.filter fun σ => SimplicialCovers σ (μ.pair σ)

/-- **Definition 2.47** (`R(μ) := K \ M`, `arxiv_copy.tex` line 575):
Unmatched (critical) simplices of `K`. -/
noncomputable def criticalSimplices {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) (μ : PartialMatching K) : Finset (Finset X) :=
  allSimplices K \ μ.matched

/-- **Definition 2.47** (`M_q^↑`, `arxiv_copy.tex` line 582):
`q`-simplices in `M^↑`. -/
noncomputable def mUpQ {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) (μ : PartialMatching K) (q : ℕ) :
    Finset (Simplex X q) :=
  (qSimplices K q).filter fun σ => σ.1 ∈ mUp μ

theorem mUpQ_def {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) (μ : PartialMatching K) (q : ℕ) :
    mUpQ K μ q = (qSimplices K q).filter fun σ => σ.1 ∈ mUp μ :=
  rfl

/-- **Definition 2.47** (`M_q^↓`, `arxiv_copy.tex` line 584):
`q`-simplices in `M^↓`. -/
noncomputable def mDownQ {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) (μ : PartialMatching K) (q : ℕ) :
    Finset (Simplex X q) :=
  (qSimplices K q).filter fun σ => σ.1 ∈ mDown μ

/-- **Definition 2.47** (`R_q(μ)`, `arxiv_copy.tex` line 586):
Critical `q`-simplices of `K`, i.e., `q`-simplices in `K` not in `M_q^↑ ∪ M_q^↓`. -/
noncomputable def criticalSimplicesQ {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) (μ : PartialMatching K) (q : ℕ) :
    Finset (Simplex X q) :=
  qSimplices K q \ (mUpQ K μ q ∪ mDownQ K μ q)

theorem criticalSimplicesQ_def {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) (μ : PartialMatching K) (q : ℕ) :
    criticalSimplicesQ K μ q = qSimplices K q \ (mUpQ K μ q ∪ mDownQ K μ q) :=
  rfl

theorem mem_mUp_iff {X : Type*} [Fintype X] [DecidableEq X] {K : PreAbstractSimplicialComplex X}
    {μ : PartialMatching K} {σ : Finset X} :
    σ ∈ mUp μ ↔ σ ∈ μ.matched ∧ SimplicialCovers (μ.pair σ) σ := by
  unfold mUp
  simp

theorem mem_mDown_iff {X : Type*} [Fintype X] [DecidableEq X] {K : PreAbstractSimplicialComplex X}
    {μ : PartialMatching K} {σ : Finset X} :
    σ ∈ mDown μ ↔ σ ∈ μ.matched ∧ SimplicialCovers σ (μ.pair σ) := by
  unfold mDown
  simp

theorem disjoint_mUp_mDown {X : Type*} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} (μ : PartialMatching K) :
    Disjoint (mUp μ) (mDown μ) := by
  rw [Finset.disjoint_left]
  intro σ h₁ h₂
  have hc₁ := ((mem_mUp_iff.mp h₁).2).2
  have hc₂ := ((mem_mDown_iff.mp h₂).2).2
  omega

theorem mem_criticalSimplicesQ_iff {X : Type*} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} {μ : PartialMatching K} {q : ℕ} {σ : Simplex X q} :
    σ ∈ criticalSimplicesQ K μ q ↔ σ.1 ∈ K ∧ σ.1 ∉ μ.matched := by
  unfold criticalSimplicesQ mUpQ mDownQ
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, mem_qSimplices_iff,
    mem_mUp_iff, mem_mDown_iff]
  constructor
  · rintro ⟨hK, hnot⟩
    refine ⟨hK, fun hm => ?_⟩
    rcases μ.pair_covers hm with hcov | hcov
    · exact hnot (Or.inr ⟨hK, hm, hcov⟩)
    · exact hnot (Or.inl ⟨hK, hm, hcov⟩)
  · rintro ⟨hK, hnm⟩
    refine ⟨hK, ?_⟩
    rintro (⟨_, hm, _⟩ | ⟨_, hm, _⟩)
    · exact hnm hm
    · exact hnm hm

/-- No `0`-simplex can belong to `M_0^↑`, since `K` contains only nonempty simplices. -/
@[simp]
theorem mUpQ_zero_eq_empty {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) (μ : PartialMatching K) :
    mUpQ K μ 0 = ∅ := by
  ext σ
  simp only [mUpQ, Finset.mem_filter, mem_qSimplices_iff, mem_mUp_iff, Finset.notMem_empty,
    iff_false, not_and]
  intro _ hm hcov
  have hp_mem : μ.pair σ.1 ∈ K := μ.matched_mem (μ.pair_mem hm)
  have hp_pos : 0 < (μ.pair σ.1).card := Finset.card_pos.mpr (K.isRelLowerSet_faces hp_mem).1
  have hcard := hcov.2
  have hσ0 := σ.2
  omega

/-- Bijection `μ : M_{q+1}^↑ → M_q^↓` sending `τ ∈ M_{q+1}^↑` to its covered `q`-face `μ(τ)`. -/
def pairDownSimplex {X : Type*} [Fintype X] [DecidableEq X] {K : PreAbstractSimplicialComplex X}
    (μ : PartialMatching K) {q : ℕ} (τ : Simplex X (q + 1)) (hτ : τ ∈ mUpQ K μ (q + 1)) :
    Simplex X q :=
  ⟨μ.pair τ.1, by
    have hcov := (mem_mUp_iff.mp (Finset.mem_filter.mp hτ).2).2
    have hc := τ.2
    have h2 := hcov.2
    omega⟩

theorem pairDownSimplex_mem_mDownQ {X : Type*} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} (μ : PartialMatching K) {q : ℕ}
    (τ : Simplex X (q + 1)) (hτ : τ ∈ mUpQ K μ (q + 1)) :
    pairDownSimplex μ τ hτ ∈ mDownQ K μ q := by
  obtain ⟨hm, hcov⟩ := mem_mUp_iff.mp (Finset.mem_filter.mp hτ).2
  refine Finset.mem_filter.mpr ⟨mem_qSimplices_iff.mpr (μ.matched_mem (μ.pair_mem hm)), ?_⟩
  rw [mem_mDown_iff]
  refine ⟨μ.pair_mem hm, ?_⟩
  change SimplicialCovers (μ.pair τ.1) (μ.pair (μ.pair τ.1))
  rw [μ.pair_involutive hm]
  exact hcov

theorem pairDownSimplex_injective {X : Type*} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} (μ : PartialMatching K) {q : ℕ}
    {τ₁ τ₂ : Simplex X (q + 1)} (h₁ : τ₁ ∈ mUpQ K μ (q + 1)) (h₂ : τ₂ ∈ mUpQ K μ (q + 1))
    (heq : pairDownSimplex μ τ₁ h₁ = pairDownSimplex μ τ₂ h₂) :
    τ₁ = τ₂ := by
  have hm₁ := (mem_mUp_iff.mp (Finset.mem_filter.mp h₁).2).1
  have hm₂ := (mem_mUp_iff.mp (Finset.mem_filter.mp h₂).2).1
  have hval : μ.pair τ₁.1 = μ.pair τ₂.1 := congrArg Subtype.val heq
  apply Subtype.ext
  rw [← μ.pair_involutive hm₁, ← μ.pair_involutive hm₂, hval]

/-- Inverse `M_q^↓ → M_{q+1}^↑` sending `η ∈ M_q^↓` to its covering `(q + 1)`-coface `μ(η)`. -/
def pairUpSimplex {X : Type*} [Fintype X] [DecidableEq X] {K : PreAbstractSimplicialComplex X}
    (μ : PartialMatching K) {q : ℕ} (η : Simplex X q) (hη : η ∈ mDownQ K μ q) :
    Simplex X (q + 1) :=
  ⟨μ.pair η.1, by
    have hcov := (mem_mDown_iff.mp (Finset.mem_filter.mp hη).2).2
    rw [hcov.2, η.2]⟩

theorem pairUpSimplex_mem_mUpQ {X : Type*} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} (μ : PartialMatching K) {q : ℕ}
    (η : Simplex X q) (hη : η ∈ mDownQ K μ q) :
    pairUpSimplex μ η hη ∈ mUpQ K μ (q + 1) := by
  obtain ⟨hm, hcov⟩ := mem_mDown_iff.mp (Finset.mem_filter.mp hη).2
  refine Finset.mem_filter.mpr ⟨mem_qSimplices_iff.mpr (μ.matched_mem (μ.pair_mem hm)), ?_⟩
  rw [mem_mUp_iff]
  refine ⟨μ.pair_mem hm, ?_⟩
  change SimplicialCovers (μ.pair (μ.pair η.1)) (μ.pair η.1)
  rw [μ.pair_involutive hm]
  exact hcov

/-- **Definition 2.48** (`Directed graph G_q(μ)`,
`arxiv_copy.tex` lines 595–604):
Vertices are the `q`-simplices of `K`, with a directed edge `(σ, τ)` whenever `σ ≠ τ`, `μ(τ)` is
defined, and `σ ≻ μ(τ)` (which forces `τ ∈ M_q^↑`). -/
def MorseEdge {X : Type*} [Fintype X] [DecidableEq X] (K : PreAbstractSimplicialComplex X)
    (μ : PartialMatching K) (q : ℕ) (σ τ : Simplex X q) : Prop :=
  σ.1 ∈ K ∧ τ.1 ∈ K ∧ τ.1 ∈ μ.matched ∧ σ ≠ τ ∧ SimplicialCovers (μ.pair τ.1) σ.1

theorem morseEdge_def {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) (μ : PartialMatching K) (q : ℕ) (σ τ : Simplex X q) :
    MorseEdge K μ q σ τ ↔
      σ.1 ∈ K ∧ τ.1 ∈ K ∧ τ.1 ∈ μ.matched ∧ σ ≠ τ ∧ SimplicialCovers (μ.pair τ.1) σ.1 :=
  Iff.rfl

theorem morseEdge_mem_mUpQ {X : Type*} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} {μ : PartialMatching K} {q : ℕ} {σ τ : Simplex X q}
    (h : MorseEdge K μ q σ τ) :
    τ ∈ mUpQ K μ q := by
  obtain ⟨_, hτK, hm, _, hcov⟩ := h
  refine Finset.mem_filter.mpr ⟨mem_qSimplices_iff.mpr hτK, mem_mUp_iff.mpr ⟨hm, ?_⟩⟩
  rcases μ.pair_covers hm with hdown | hup
  · exfalso
    have hc₁ := hdown.2
    have hc₂ := hcov.2
    have hs := σ.2
    have ht := τ.2
    omega
  · exact hup

/-- Helper converting `TransGen R x y` into a nonempty list `[x, ..., z]` with `R z y`. -/
theorem exists_chain_of_transGen {α : Type*} {R : α → α → Prop} {x y : α}
    (h : Relation.TransGen R x y) :
    ∃ l : List α, ∃ hl : 1 ≤ l.length,
      l.head (List.ne_nil_of_length_pos (by omega)) = x ∧
      R (l.getLast (List.ne_nil_of_length_pos (by omega))) y ∧
      ∀ i : Fin (l.length - 1),
        R (l.get ⟨i.1, by omega⟩) (l.get ⟨i.1 + 1, by omega⟩) := by
  induction h with
  | single hxy =>
    refine ⟨[x], le_rfl, rfl, hxy, fun i => ?_⟩
    exact False.elim (Nat.not_lt_zero i.1 i.2)
  | @tail b c _ hbc ih =>
    obtain ⟨l, hl, hhead, hlast, hstep⟩ := ih
    have hlen_app : 1 ≤ (l ++ [b]).length := by simp
    refine ⟨l ++ [b], hlen_app, ?_, ?_, ?_⟩
    · rw [List.head_append_of_ne_nil (List.ne_nil_of_length_pos (by omega))]
      exact hhead
    · simp [hbc]
    · intro i
      have hlen : (l ++ [b]).length = l.length + 1 := by simp
      have hi_lt : i.1 < l.length := by omega
      rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hi_lt) with hlt_sub | heq_sub
      · have hg₁ : (l ++ [b]).get ⟨i.1, by omega⟩ = l.get ⟨i.1, hi_lt⟩ :=
          List.getElem_append_left hi_lt
        have hg₂ : (l ++ [b]).get ⟨i.1 + 1, by omega⟩ = l.get ⟨i.1 + 1, by omega⟩ :=
          List.getElem_append_left (by omega)
        rw [hg₁, hg₂]
        exact hstep ⟨i.1, hlt_sub⟩
      · have hg₁ :
            (l ++ [b]).get ⟨i.1, by omega⟩ =
              l.getLast (List.ne_nil_of_length_pos (by omega)) := by
          rw [List.getLast_eq_getElem]
          change (l ++ [b])[i.1] = l[l.length - 1]
          rw [List.getElem_append_left hi_lt]
          congr
        have hg₂ : (l ++ [b]).get ⟨i.1 + 1, by omega⟩ = b := by
          have heq_len : i.1 + 1 = l.length := by omega
          change (l ++ [b])[i.1 + 1] = b
          simp [heq_len]
        rw [hg₁, hg₂]
        exact hlast

/-- Any irreflexive relation admitting a `TransGen` self-loop admits a `Nodup` directed cycle of
length `≥ 2`. -/
theorem exists_nodup_cycle_of_transGen_self {α : Type*} {R : α → α → Prop}
    (hirr : ∀ a, ¬ R a a) {x₀ : α} (hloop : Relation.TransGen R x₀ x₀) :
    ∃ cyc : List α, ∃ _ : 2 ≤ cyc.length,
      cyc.Nodup ∧
      ∀ i : Fin cyc.length,
        R (cyc.get i) (cyc.get ⟨(i.1 + 1) % cyc.length, Nat.mod_lt _ i.pos⟩) := by
  classical
  let IsCyc : ℕ → Prop := fun n =>
    ∃ cyc : List α, cyc.length = n ∧ 1 ≤ n ∧
      ∀ i : Fin cyc.length,
        R (cyc.get i) (cyc.get ⟨(i.1 + 1) % cyc.length, Nat.mod_lt _ i.pos⟩)
  have hex_cyc : ∃ n, IsCyc n := by
    obtain ⟨l, hl, hhead, hlast, hstep⟩ := exists_chain_of_transGen hloop
    refine ⟨l.length, l, rfl, hl, fun i => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt i.2) with hlt | heq
    · have hmod : (i.1 + 1) % l.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hget :
          l.get ⟨(i.1 + 1) % l.length, Nat.mod_lt _ i.pos⟩ =
            l.get ⟨i.1 + 1, by omega⟩ :=
        congrArg l.get (Fin.ext hmod)
      rw [hget]
      exact hstep ⟨i.1, hlt⟩
    · have hmod : (i.1 + 1) % l.length = 0 := by
        have hsum : i.1 + 1 = l.length := by omega
        rw [hsum, Nat.mod_self]
      have hget0 :
          l.get ⟨(i.1 + 1) % l.length, Nat.mod_lt _ i.pos⟩ = x₀ := by
        have h0 :
            l.get ⟨(i.1 + 1) % l.length, Nat.mod_lt _ i.pos⟩ =
              l.get ⟨0, by omega⟩ :=
          congrArg l.get (Fin.ext hmod)
        rw [h0]
        change l[0] = x₀
        rw [← List.head_eq_getElem_zero (List.ne_nil_of_length_pos (by omega)), hhead]
      have hgeti : l.get i = l.getLast (List.ne_nil_of_length_pos (by omega)) := by
        rw [List.getLast_eq_getElem]
        change l[i.1] = l[l.length - 1]
        congr
      rw [hgeti, hget0]
      exact hlast
  obtain ⟨cyc, hlen_eq, hge1, hcyc_step⟩ := Nat.find_spec hex_cyc
  have hge2 : 2 ≤ cyc.length := by
    by_contra hlt2
    have h1 : cyc.length = 1 := by omega
    have hstep0 := hcyc_step ⟨0, by omega⟩
    have hmod0 : (0 + 1) % cyc.length = 0 := by rw [h1, Nat.mod_one]
    have hsame :
        cyc.get ⟨(0 + 1) % cyc.length, Nat.mod_lt _ (by omega)⟩ = cyc.get ⟨0, by omega⟩ :=
      congrArg cyc.get (Fin.ext hmod0)
    rw [hsame] at hstep0
    exact hirr _ hstep0
  refine ⟨cyc, hge2, ?_, hcyc_step⟩
  rw [List.nodup_iff_injective_get]
  intro i j hij
  by_contra hne_ij
  wlog hij_lt : i < j generalizing i j
  · exact this hij.symm (Ne.symm hne_ij) (lt_of_le_of_ne (le_of_not_gt hij_lt) (Ne.symm hne_ij))
  let sub := (cyc.drop i.1).take (j.1 - i.1)
  have hij_val : i.1 < j.1 := hij_lt
  have hj_lt : j.1 < cyc.length := j.2
  have hsub_len : sub.length = j.1 - i.1 := by
    simp only [sub, List.length_take, List.length_drop]
    omega
  have hlt_find : sub.length < Nat.find hex_cyc := by
    rw [hsub_len, ← hlen_eq]
    omega
  have hsub_ge1 : 1 ≤ sub.length := by
    rw [hsub_len]
    omega
  apply Nat.find_min hex_cyc hlt_find
  refine ⟨sub, rfl, hsub_ge1, fun k => ?_⟩
  have hk_lt : k.1 < j.1 - i.1 := by
    rw [← hsub_len]
    exact k.2
  have hsub_get : ∀ (m : ℕ) (hm : m < sub.length),
      sub.get ⟨m, hm⟩ = cyc.get ⟨i.1 + m, by omega⟩ := by
    intro m hm
    change ((cyc.drop i.1).take (j.1 - i.1))[m] = cyc[i.1 + m]
    rw [List.getElem_take, List.getElem_drop]
  rw [hsub_get k.1 k.2]
  rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hk_lt) with hk_in | hk_last
  · have hmod : (k.1 + 1) % sub.length = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
    have hrhs :
        sub.get ⟨(k.1 + 1) % sub.length, Nat.mod_lt _ k.pos⟩ =
          cyc.get ⟨i.1 + k.1 + 1, by omega⟩ := by
      have h1 :
          sub.get ⟨(k.1 + 1) % sub.length, Nat.mod_lt _ k.pos⟩ =
            sub.get ⟨k.1 + 1, by omega⟩ :=
        congrArg sub.get (Fin.ext hmod)
      rw [h1, hsub_get (k.1 + 1) (by omega)]
      exact congrArg cyc.get (Fin.ext (Nat.add_assoc i.1 k.1 1).symm)
    rw [hrhs]
    have hstep_ik := hcyc_step ⟨i.1 + k.1, by omega⟩
    have hmod_cyc : (i.1 + k.1 + 1) % cyc.length = i.1 + k.1 + 1 :=
      Nat.mod_eq_of_lt (by omega)
    convert hstep_ik using 2
    exact Fin.ext hmod_cyc.symm
  · have hmod : (k.1 + 1) % sub.length = 0 := by
      have hsum : k.1 + 1 = sub.length := by omega
      rw [hsum, Nat.mod_self]
    have hrhs :
        sub.get ⟨(k.1 + 1) % sub.length, Nat.mod_lt _ k.pos⟩ = cyc.get j := by
      have h1 :
          sub.get ⟨(k.1 + 1) % sub.length, Nat.mod_lt _ k.pos⟩ =
            sub.get ⟨0, by omega⟩ :=
        congrArg sub.get (Fin.ext hmod)
      rw [h1, hsub_get 0 (by omega)]
      have hi0 : (⟨i.1 + 0, by omega⟩ : Fin cyc.length) = i :=
        Fin.ext (Nat.add_zero i.1)
      rw [hi0, hij]
    rw [hrhs]
    have hstep_ik := hcyc_step ⟨i.1 + k.1, by omega⟩
    have hsum_j : i.1 + k.1 + 1 = j.1 := by omega
    have hmod_cyc : (i.1 + k.1 + 1) % cyc.length = j.1 := by
      rw [hsum_j]
      exact Nat.mod_eq_of_lt j.2
    convert hstep_ik using 2
    exact Fin.ext hmod_cyc.symm

/-- **Remark 2.49** (`arxiv_copy.tex` lines 606–608):
Acyclicity of the partial matching `μ` implies acyclicity of `G_q(μ)` for every `q ≥ 0`. -/
theorem morseDigraph_acyclic {X : Type*} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} {μ : PartialMatching K} (hμ : IsAcyclicMatching μ)
    (q : ℕ) (σ : Simplex X q) :
    ¬ Relation.TransGen (MorseEdge K μ q) σ σ := by
  intro hloop
  let R_rev : Simplex X q → Simplex X q → Prop := fun β α => MorseEdge K μ q α β
  have hrev_loop : Relation.TransGen R_rev σ σ := by
    have hgen :
        ∀ {a b : Simplex X q}, Relation.TransGen (MorseEdge K μ q) a b →
          Relation.TransGen R_rev b a := by
      intro a b hab
      induction hab with
      | single h1 => exact Relation.TransGen.single (r := R_rev) h1
      | tail _ h2 ih => exact Relation.TransGen.head (r := R_rev) h2 ih
    exact hgen hloop
  have hirr : ∀ a : Simplex X q, ¬ R_rev a a := fun a ha => ha.2.2.2.1 rfl
  obtain ⟨cyc, hlen, hnodup, hstep⟩ := exists_nodup_cycle_of_transGen_self hirr hrev_loop
  apply hμ
  refine ⟨cyc.map Subtype.val, ?_⟩
  have hmap_len : (cyc.map Subtype.val).length = cyc.length := List.length_map _
  have hlen_map : 2 ≤ (cyc.map Subtype.val).length := by
    rw [hmap_len]
    exact hlen
  refine ⟨hlen_map, hnodup.map Subtype.val_injective, ?_, ?_⟩
  · intro s hs
    obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hs
    obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hb_mem
    have hedge := hstep idx
    have hmup := morseEdge_mem_mUpQ hedge
    exact mem_mUp_iff.mp (Finset.mem_filter.mp hmup).2
  · intro i
    have hi_lt : i.1 < cyc.length := by
      rw [← hmap_len]
      exact i.2
    have hedge := hstep ⟨i.1, hi_lt⟩
    have hg₁ : (cyc.map Subtype.val).get i = (cyc.get ⟨i.1, hi_lt⟩).1 := by
      simp
    have hg₂ :
        (cyc.map Subtype.val).get
            ⟨(i.1 + 1) % (cyc.map Subtype.val).length, Nat.mod_lt _ i.pos⟩ =
          (cyc.get ⟨(i.1 + 1) % cyc.length, Nat.mod_lt _ (Nat.pos_of_ne_zero (by omega))⟩).1 := by
      simp
    rw [hg₁, hg₂]
    exact hedge.2.2.2.2

/-- Out-neighborhood relation `β ← α` (`MorseEdge K μ q α β`) is well-founded whenever `μ` is
acyclic. -/
theorem morseEdge_inv_wellFounded {X : Type*} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} {μ : PartialMatching K} (hμ : IsAcyclicMatching μ)
    (q : ℕ) :
    WellFounded (fun β α : Simplex X q => MorseEdge K μ q α β) := by
  let Rinv : Simplex X q → Simplex X q → Prop := fun β α => MorseEdge K μ q α β
  let Rplus : Simplex X q → Simplex X q → Prop := Relation.TransGen Rinv
  have htrans : IsTrans (Simplex X q) Rplus := ⟨fun _ _ _ h₁ h₂ => h₁.trans h₂⟩
  have hirrefl : Std.Irrefl Rplus := ⟨fun σ hloop => by
    have hfwd :
        ∀ {a b : Simplex X q},
          Relation.TransGen Rinv a b → Relation.TransGen (MorseEdge K μ q) b a := by
      intro a b hab
      induction hab with
      | single h1 => exact Relation.TransGen.single (r := MorseEdge K μ q) h1
      | tail _ h2 ih => exact Relation.TransGen.head (r := MorseEdge K μ q) h2 ih
    exact morseDigraph_acyclic hμ q σ (hfwd hloop)⟩
  have hwf_plus : WellFounded Rplus := Finite.wellFounded_of_trans_of_irrefl Rplus
  exact Subrelation.wf (r := Rplus) (q := Rinv) (fun h => Relation.TransGen.single h) hwf_plus

/-- Out-neighbors of `α` in `G_q(μ)`. -/
noncomputable def morseOutNeighbors {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) (μ : PartialMatching K) (q : ℕ)
    (α : Simplex X q) : Finset (Simplex X q) := by
  classical
  exact (qSimplices K q).filter fun β => MorseEdge K μ q α β

@[simp]
theorem mem_morseOutNeighbors_iff {X : Type*} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} {μ : PartialMatching K} {q : ℕ}
    {α β : Simplex X q} :
    β ∈ morseOutNeighbors K μ q α ↔ MorseEdge K μ q α β := by
  unfold morseOutNeighbors
  simp only [Finset.mem_filter, mem_qSimplices_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩

/-- Layer index of `α` in the finite acyclic digraph `G_q(μ)` (`arxiv_copy.tex` lines 610–616):
maximum length of an outgoing path starting at `α`. -/
noncomputable def morseLayer {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) (μ : PartialMatching K) (hμ : IsAcyclicMatching μ)
    (q : ℕ) : Simplex X q → ℕ :=
  WellFounded.fix (morseEdge_inv_wellFounded hμ q) fun α rec =>
    let out := morseOutNeighbors K μ q α
    if hout : out.Nonempty then
      (out.attach.image fun β => rec β.1 ((mem_morseOutNeighbors_iff).mp β.2)).max'
        (hout.attach.image _) + 1
    else 0

theorem morseLayer_eq {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) (μ : PartialMatching K) (hμ : IsAcyclicMatching μ)
    (q : ℕ) (α : Simplex X q) :
    morseLayer K μ hμ q α =
      if hout : (morseOutNeighbors K μ q α).Nonempty then
        ((morseOutNeighbors K μ q α).image (morseLayer K μ hμ q)).max' (hout.image _) + 1
      else 0 := by
  conv_lhs => unfold morseLayer
  rw [WellFounded.fix_eq (morseEdge_inv_wellFounded hμ q) _ α]
  dsimp only
  split_ifs with hout
  · congr 2
    ext n
    simp only [Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨⟨β, hβ⟩, hval⟩
      exact ⟨β, hβ, hval⟩
    · rintro ⟨β, hβ, hval⟩
      exact ⟨⟨β, hβ⟩, hval⟩
  · rfl

theorem morseLayer_lt_of_edge {X : Type*} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} {μ : PartialMatching K} (hμ : IsAcyclicMatching μ)
    {q : ℕ} {α β : Simplex X q} (hedge : MorseEdge K μ q α β) :
    morseLayer K μ hμ q β < morseLayer K μ hμ q α := by
  rw [morseLayer_eq K μ hμ q α]
  have hmem : β ∈ morseOutNeighbors K μ q α := mem_morseOutNeighbors_iff.mpr hedge
  have hout : (morseOutNeighbors K μ q α).Nonempty := ⟨β, hmem⟩
  simp only [hout, ↓reduceDIte]
  have hle :
      morseLayer K μ hμ q β ≤
        ((morseOutNeighbors K μ q α).image (morseLayer K μ hμ q)).max' (hout.image _) :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hmem)
  omega

/-- Layer sets `V_i` decomposing `G_q(μ)` (`arxiv_copy.tex` lines 610–616). -/
noncomputable def morseLayerSet {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) (μ : PartialMatching K) (hμ : IsAcyclicMatching μ)
    (q i : ℕ) : Finset (Simplex X q) :=
  (qSimplices K q).filter fun α => morseLayer K μ hμ q α = i

/-- **Definition 2.50** (`Reachable simplices`, `arxiv_copy.tex` lines 620–622):
`reach(σ)` is the set of `q`-simplices `τ` reachable from `σ` by a directed path in `G_q(μ)`. -/
noncomputable def morseReach {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) (μ : PartialMatching K) (q : ℕ)
    (σ : Simplex X q) : Finset (Simplex X q) := by
  classical
  exact (qSimplices K q).filter fun τ => Relation.ReflTransGen (MorseEdge K μ q) σ τ

@[simp]
theorem mem_morseReach_iff {X : Type*} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} {μ : PartialMatching K} {q : ℕ}
    {σ τ : Simplex X q} :
    τ ∈ morseReach K μ q σ ↔ τ.1 ∈ K ∧ Relation.ReflTransGen (MorseEdge K μ q) σ τ := by
  unfold morseReach
  simp

theorem self_mem_morseReach {X : Type*} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} (μ : PartialMatching K) {q : ℕ}
    {σ : Simplex X q} (hσ : σ.1 ∈ K) :
    σ ∈ morseReach K μ q σ :=
  mem_morseReach_iff.mpr ⟨hσ, Relation.ReflTransGen.refl⟩

/-- **Definition 2.51** (`Closure map φ_q`, `arxiv_copy.tex` lines 627–634):
Defined recursively on `G_q(μ)` by `φ_q(α) = α + ∑_{(α, β) ∈ E(G_q(μ))} φ_q(β)`. -/
noncomputable def closureMap {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) (μ : PartialMatching K) (hμ : IsAcyclicMatching μ)
    (q : ℕ) : Simplex X q → Chain X q :=
  WellFounded.fix (morseEdge_inv_wellFounded hμ q) fun α rec =>
    simplexChain α +
      ∑ β ∈ (morseOutNeighbors K μ q α).attach,
        rec β.1 (mem_morseOutNeighbors_iff.mp β.2)

theorem closureMap_eq {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) (μ : PartialMatching K) (hμ : IsAcyclicMatching μ)
    (q : ℕ) (α : Simplex X q) :
    closureMap K μ hμ q α =
      simplexChain α + ∑ β ∈ morseOutNeighbors K μ q α, closureMap K μ hμ q β := by
  conv_lhs => unfold closureMap
  rw [WellFounded.fix_eq (morseEdge_inv_wellFounded hμ q) _ α]
  congr 1
  exact Finset.sum_attach (morseOutNeighbors K μ q α) (closureMap K μ hμ q)

/-- **Remark 2.52** (`arxiv_copy.tex` lines 637–639):
For any `q`-simplex `σ` in `K`, `supp(φ_q(σ)) ⊆ reach(σ)`. -/
theorem support_closureMap_subset_morseReach {X : Type*} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} {μ : PartialMatching K} (hμ : IsAcyclicMatching μ)
    {q : ℕ} :
    ∀ {σ : Simplex X q}, σ.1 ∈ K → (closureMap K μ hμ q σ).support ⊆ morseReach K μ q σ := by
  intro σ
  refine WellFounded.induction
    (C := fun s => s.1 ∈ K → (closureMap K μ hμ q s).support ⊆ morseReach K μ q s)
    (morseEdge_inv_wellFounded hμ q) σ ?_
  intro α ih hαK τ hτ_supp
  rw [closureMap_eq] at hτ_supp
  rcases Finset.mem_union.mp (Finsupp.support_add hτ_supp) with hself | hsum
  · have hτα : τ = α := by
      by_contra hne
      have h0 : simplexChain α τ = 0 := by simp [simplexChain_def, Ne.symm hne]
      exact Finsupp.mem_support_iff.mp hself h0
    subst hτα
    exact self_mem_morseReach μ hαK
  · have hex : ∃ β ∈ morseOutNeighbors K μ q α, τ ∈ (closureMap K μ hμ q β).support := by
      by_contra hall
      have h0 : (∑ β ∈ morseOutNeighbors K μ q α, closureMap K μ hμ q β) τ = 0 := by
        rw [finset_sum_finsupp_apply]
        apply Finset.sum_eq_zero
        intro β hβ
        by_contra hne
        exact hall ⟨β, hβ, Finsupp.mem_support_iff.mpr hne⟩
      exact Finsupp.mem_support_iff.mp hsum h0
    obtain ⟨β, hβ_out, hτβ⟩ := hex
    have hedge : MorseEdge K μ q α β := mem_morseOutNeighbors_iff.mp hβ_out
    have hτ_reach_β := mem_morseReach_iff.mp (ih β hedge hedge.2.1 hτβ)
    exact mem_morseReach_iff.mpr
      ⟨hτ_reach_β.1, (Relation.ReflTransGen.single hedge).trans hτ_reach_β.2⟩

theorem closureMap_mem_chainGroup {X : Type*} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} {μ : PartialMatching K} (hμ : IsAcyclicMatching μ)
    {q : ℕ} {σ : Simplex X q} (hσ : σ.1 ∈ K) :
    closureMap K μ hμ q σ ∈ chainGroup K q :=
  fun _ hτ => (mem_morseReach_iff.mp (support_closureMap_subset_morseReach hμ hσ hτ)).1

/-- For every `α`, `φ_q(α) + ⟨α⟩` is supported strictly inside `M_q^↑`. -/
theorem support_closureMap_add_self_subset_mUpQ {X : Type*} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} {μ : PartialMatching K} (hμ : IsAcyclicMatching μ)
    {q : ℕ} (α : Simplex X q) :
    (closureMap K μ hμ q α + simplexChain α).support ⊆ mUpQ K μ q := by
  refine WellFounded.induction
    (C := fun s => (closureMap K μ hμ q s + simplexChain s).support ⊆ mUpQ K μ q)
    (morseEdge_inv_wellFounded hμ q) α ?_
  intro s ih τ hτ
  have heq :
      closureMap K μ hμ q s + simplexChain s =
        ∑ β ∈ morseOutNeighbors K μ q s, closureMap K μ hμ q β := by
    rw [closureMap_eq, add_comm (simplexChain s), add_assoc, zmod2_add_self, add_zero]
  rw [heq] at hτ
  have hex : ∃ β ∈ morseOutNeighbors K μ q s, closureMap K μ hμ q β τ ≠ 0 := by
    by_contra hall
    have h0 : (∑ β ∈ morseOutNeighbors K μ q s, closureMap K μ hμ q β) τ = 0 := by
      rw [finset_sum_finsupp_apply]
      apply Finset.sum_eq_zero
      intro β hβ
      by_contra hne
      exact hall ⟨β, hβ, hne⟩
    exact Finsupp.mem_support_iff.mp hτ h0
  obtain ⟨β, hβ_out, hβ_ne⟩ := hex
  have hedge := mem_morseOutNeighbors_iff.mp hβ_out
  by_cases hτβ : τ = β
  · subst hτβ
    exact morseEdge_mem_mUpQ hedge
  · have hsingle0 : simplexChain β τ = 0 := by simp [simplexChain_def, Ne.symm hτβ]
    have hadd_ne : (closureMap K μ hμ q β + simplexChain β) τ ≠ 0 := by
      rw [Finsupp.add_apply, hsingle0, add_zero]
      exact hβ_ne
    exact ih β hedge (Finsupp.mem_support_iff.mpr hadd_ne)

theorem closureMap_apply_of_notMem_mUpQ {X : Type*} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} {μ : PartialMatching K} (hμ : IsAcyclicMatching μ)
    {q : ℕ} (α τ : Simplex X q) (hτ : τ ∉ mUpQ K μ q) :
    closureMap K μ hμ q α τ = if α = τ then 1 else 0 := by
  have h0 : (closureMap K μ hμ q α + simplexChain α) τ = 0 := by
    by_contra hne
    exact hτ (support_closureMap_add_self_subset_mUpQ hμ α (Finsupp.mem_support_iff.mpr hne))
  rw [Finsupp.add_apply] at h0
  have heq : closureMap K μ hμ q α τ = simplexChain α τ := by
    calc
      closureMap K μ hμ q α τ =
          closureMap K μ hμ q α τ + (closureMap K μ hμ q α τ + simplexChain α τ) := by
        rw [h0, add_zero]
      _ = simplexChain α τ := by
        rw [← add_assoc, zmod2_add_self, zero_add]
  rw [heq, simplexChain_def, Finsupp.single_apply]

/-- **Kronecker pairing identity**: for any `α ∈ qSimplices K (q + 1)` and `τ ∈ M_{q+1}^↑`,
evaluating `∂_{q+1}(φ_{q+1}(α))` at `μ(τ) ∈ M_q^↓` yields `δ_{α, τ}`. -/
theorem boundarySucc_closureMap_apply_pairDown {X : Type*} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} {μ : PartialMatching K} (hμ : IsAcyclicMatching μ)
    {q : ℕ} {τ : Simplex X (q + 1)} (hτ : τ ∈ mUpQ K μ (q + 1)) :
    ∀ {α : Simplex X (q + 1)}, α.1 ∈ K →
      boundarySucc X q (closureMap K μ hμ (q + 1) α) (pairDownSimplex μ τ hτ) =
        if α = τ then 1 else 0 := by
  intro α
  refine WellFounded.induction
    (C := fun s => s.1 ∈ K →
      boundarySucc X q (closureMap K μ hμ (q + 1) s) (pairDownSimplex μ τ hτ) =
        if s = τ then 1 else 0)
    (morseEdge_inv_wellFounded hμ (q + 1)) α ?_
  intro s ih hsK
  classical
  have hτK : τ.1 ∈ K := mem_qSimplices_iff.mp (Finset.mem_filter.mp hτ).1
  obtain ⟨hmτ, hcovτ⟩ := mem_mUp_iff.mp (Finset.mem_filter.mp hτ).2
  rw [closureMap_eq, map_add, map_sum, Finsupp.add_apply, finset_sum_finsupp_apply]
  have hbd_s :
      boundarySucc X q (simplexChain s) (pairDownSimplex μ τ hτ) =
        if SimplicialCovers (μ.pair τ.1) s.1 then 1 else 0 := by
    rw [boundarySucc_simplexChain_apply]
    congr 1
    apply propext
    change μ.pair τ.1 ⊆ s.1 ↔ SimplicialCovers (μ.pair τ.1) s.1
    constructor
    · intro hsub
      have hcard_eq : s.1.card = (μ.pair τ.1).card + 1 := by
        have hs2 := s.2
        have ht2 := τ.2
        have hc2 := hcovτ.2
        omega
      refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩, hcard_eq⟩
      rw [heq] at hcard_eq
      omega
    · exact fun h => h.1.subset
  rw [hbd_s]
  have hsum_eq :
      (∑ β ∈ morseOutNeighbors K μ (q + 1) s,
        boundarySucc X q (closureMap K μ hμ (q + 1) β) (pairDownSimplex μ τ hτ)) =
        if τ ∈ morseOutNeighbors K μ (q + 1) s then 1 else 0 := by
    have hcongr :
        ∀ β ∈ morseOutNeighbors K μ (q + 1) s,
          boundarySucc X q (closureMap K μ hμ (q + 1) β) (pairDownSimplex μ τ hτ) =
            if β = τ then 1 else 0 := by
      intro β hβ
      have hedge := mem_morseOutNeighbors_iff.mp hβ
      exact ih β hedge hedge.2.1
    rw [Finset.sum_congr rfl hcongr]
    by_cases hmem : τ ∈ morseOutNeighbors K μ (q + 1) s
    · rw [Finset.sum_eq_single τ]
      · simp [hmem]
      · intro β _ hβτ
        simp [hβτ]
      · intro habs
        exact False.elim (habs hmem)
    · rw [Finset.sum_eq_zero]
      · simp [hmem]
      · intro β hβ
        have hne : β ≠ τ := fun heq => hmem (heq ▸ hβ)
        simp [hne]
  rw [hsum_eq]
  by_cases hsτ : s = τ
  · subst hsτ
    have hnmem : s ∉ morseOutNeighbors K μ (q + 1) s := by
      rw [mem_morseOutNeighbors_iff]
      intro h
      exact h.2.2.2.1 rfl
    simp [hcovτ, hnmem]
  · have hout_iff :
        τ ∈ morseOutNeighbors K μ (q + 1) s ↔ SimplicialCovers (μ.pair τ.1) s.1 := by
      rw [mem_morseOutNeighbors_iff]
      exact ⟨fun h => h.2.2.2.2, fun hc => ⟨hsK, hτK, hmτ, hsτ, hc⟩⟩
    by_cases hc : SimplicialCovers (μ.pair τ.1) s.1
    · have hm : τ ∈ morseOutNeighbors K μ (q + 1) s := hout_iff.mpr hc
      simp only [hc, hm, hsτ, ↓reduceIte]
      exact zmod2_add_self 1
    · have hnm : τ ∉ morseOutNeighbors K μ (q + 1) s := fun h => hc (hout_iff.mp h)
      simp [hc, hnm, hsτ]

/-- Basis sets `ℬ_q^R`, `ℬ_q^↑`, `ℬ_q^↓` of **Lemma 2.53** (`\label{lemma: new-basis}`,
`arxiv_copy.tex` lines 643–655). -/
noncomputable def basisR {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) (μ : PartialMatching K) (hμ : IsAcyclicMatching μ)
    (q : ℕ) : Set (Chain X q) :=
  closureMap K μ hμ q '' (criticalSimplicesQ K μ q : Set (Simplex X q))

/-- Upper matched basis set `ℬ_q^↑` of **Lemma 2.53**. -/
noncomputable def basisUp {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) (μ : PartialMatching K) (q : ℕ) : Set (Chain X q) :=
  simplexChain '' (mUpQ K μ q : Set (Simplex X q))

theorem basisUp_def {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) (μ : PartialMatching K) (q : ℕ) :
    basisUp K μ q = simplexChain '' (mUpQ K μ q : Set (Simplex X q)) :=
  rfl

/-- Lower matched boundary basis set `ℬ_q^↓` of **Lemma 2.53**. -/
noncomputable def basisDown {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) (μ : PartialMatching K) (q : ℕ) : Set (Chain X q) :=
  (fun β => boundarySucc X q (simplexChain β)) '' (mUpQ K μ (q + 1) : Set (Simplex X (q + 1)))

/-- Union `ℬ_q^R ∪ ℬ_q^↑ ∪ ℬ_q^↓` from **Lemma 2.53**. -/
noncomputable def morseNewBasisSet {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) (μ : PartialMatching K) (hμ : IsAcyclicMatching μ)
    (q : ℕ) : Set (Chain X q) :=
  basisR K μ hμ q ∪ basisUp K μ q ∪ basisDown K μ q

theorem morseNewBasisSet_def {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) (μ : PartialMatching K) (hμ : IsAcyclicMatching μ)
    (q : ℕ) :
    morseNewBasisSet K μ hμ q = basisR K μ hμ q ∪ basisUp K μ q ∪ basisDown K μ q :=
  rfl

/-- Every element in `Submodule.span (ZMod 2) (g '' s)` is an explicit `Finset` linear combination
`∑ a ∈ s, f a • g a`. -/
theorem exists_finset_linear_comb_of_mem_span_image {α M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] (s : Finset α) (g : α → M) {x : M}
    (hx : x ∈ Submodule.span (ZMod 2) (g '' (s : Set α))) :
    ∃ f : α → ZMod 2, (∑ a ∈ s, f a • g a) = x := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a₀, ha₀, rfl⟩
    refine ⟨fun a => if a = a₀ then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro b _ hb
      simp [hb]
    · intro habs
      exact False.elim (habs ha₀)
  · exact ⟨fun _ => 0, by simp⟩
  · rintro u v _ _ ⟨fu, hfu⟩ ⟨fv, hfv⟩
    refine ⟨fun a => fu a + fv a, ?_⟩
    simp_rw [add_smul]
    rw [Finset.sum_add_distrib, hfu, hfv]
  · rintro r u _ ⟨fu, hfu⟩
    refine ⟨fun a => r * fu a, ?_⟩
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, hfu]

/-- Every `φ_q(τ)` for `τ ∈ M_q^↑` lies in `span(ℬ_q^↑)`. -/
theorem closureMap_mem_span_basisUp {X : Type*} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} {μ : PartialMatching K} (hμ : IsAcyclicMatching μ)
    {q : ℕ} {τ : Simplex X q} (hτ : τ ∈ mUpQ K μ q) :
    closureMap K μ hμ q τ ∈ Submodule.span (ZMod 2) (basisUp K μ q) := by
  have hc :
      closureMap K μ hμ q τ = (closureMap K μ hμ q τ + simplexChain τ) + simplexChain τ := by
    rw [add_assoc, zmod2_add_self, add_zero]
  rw [hc]
  refine Submodule.add_mem _ ?_ (Submodule.subset_span ⟨τ, hτ, rfl⟩)
  let d := closureMap K μ hμ q τ + simplexChain τ
  have hd_sum : d = ∑ s ∈ d.support, d s • simplexChain s := by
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
  change d ∈ Submodule.span (ZMod 2) (basisUp K μ q)
  rw [hd_sum]
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨s, support_closureMap_add_self_subset_mUpQ hμ τ hs, rfl⟩

/-- Unitriangular inverse: every `⟨τ⟩` for `τ ∈ M_q^↑` lies in the span of
`{φ_q(β) | β ∈ M_q^↑}`. -/
theorem simplexChain_mem_span_closureMap_mUpQ {X : Type*} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} {μ : PartialMatching K} (hμ : IsAcyclicMatching μ)
    {q : ℕ} :
    ∀ {τ : Simplex X q}, τ ∈ mUpQ K μ q →
      simplexChain τ ∈
        Submodule.span (ZMod 2) (closureMap K μ hμ q '' (mUpQ K μ q : Set (Simplex X q))) := by
  intro τ
  refine WellFounded.induction
    (C := fun s => s ∈ mUpQ K μ q →
      simplexChain s ∈
        Submodule.span (ZMod 2) (closureMap K μ hμ q '' (mUpQ K μ q : Set (Simplex X q))))
    (morseEdge_inv_wellFounded hμ q) τ ?_
  intro s _ hs
  have heq :
      simplexChain s =
        closureMap K μ hμ q s + ∑ β ∈ morseOutNeighbors K μ q s, closureMap K μ hμ q β := by
    rw [closureMap_eq, add_assoc, zmod2_add_self, add_zero]
  rw [heq]
  refine Submodule.add_mem _ (Submodule.subset_span ⟨s, hs, rfl⟩) ?_
  refine Submodule.sum_mem _ fun β hβ => ?_
  have hedge := mem_morseOutNeighbors_iff.mp hβ
  exact Submodule.subset_span ⟨β, morseEdge_mem_mUpQ hedge, rfl⟩

/-- **Lemma 2.56** (`\label{m-up-has-no-cycles}`, `arxiv_copy.tex` lines 696–699):
If `c ∈ C_q(K)` has `supp(c) ⊆ M_q^↑` and `∂_q(c) = 0`, then `c = 0`. -/
theorem mUp_has_no_cycles {X : Type*} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} {μ : PartialMatching K} (hμ : IsAcyclicMatching μ)
    {q : ℕ} {c : Chain X q} (hsupp : ∀ σ ∈ c.support, σ ∈ mUpQ K μ q)
    (hker : c ∈ boundaryKer X q) :
    c = 0 := by
  cases q with
  | zero =>
    ext σ
    by_contra hne
    have hm := hsupp σ (Finsupp.mem_support_iff.mpr hne)
    rw [mUpQ_zero_eq_empty] at hm
    exact Finset.notMem_empty σ hm
  | succ d =>
    have hc_mem_span :
        c ∈ Submodule.span (ZMod 2)
          (closureMap K μ hμ (d + 1) '' (mUpQ K μ (d + 1) : Set (Simplex X (d + 1)))) := by
      have hc_sum : c = ∑ s ∈ c.support, c s • simplexChain s := by
        ext ρ
        rw [finset_sum_finsupp_apply]
        by_cases hρ : ρ ∈ c.support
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
      rw [hc_sum]
      refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
      exact simplexChain_mem_span_closureMap_mUpQ hμ (hsupp s hs)
    obtain ⟨f, hf_sum⟩ :=
      exists_finset_linear_comb_of_mem_span_image (mUpQ K μ (d + 1)) (closureMap K μ hμ (d + 1))
        hc_mem_span
    have hf0 : ∀ τ ∈ mUpQ K μ (d + 1), f τ = 0 := by
      intro τ₀ hτ₀
      have hbd0 : boundarySucc X d c (pairDownSimplex μ τ₀ hτ₀) = 0 := by
        have hk : boundarySucc X d c = 0 := hker
        rw [hk]
        rfl
      rw [← hf_sum, map_sum, finset_sum_finsupp_apply] at hbd0
      have hcongr :
          ∀ τ ∈ mUpQ K μ (d + 1),
            boundarySucc X d (f τ • closureMap K μ hμ (d + 1) τ) (pairDownSimplex μ τ₀ hτ₀) =
              if τ = τ₀ then f τ else 0 := by
        intro τ hτ
        rw [map_smul, Finsupp.smul_apply,
          boundarySucc_closureMap_apply_pairDown hμ hτ₀
            (mem_qSimplices_iff.mp (Finset.mem_filter.mp hτ).1)]
        by_cases hτeq : τ = τ₀
        · simp [hτeq]
        · simp [hτeq]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_eq_single τ₀] at hbd0
      · simpa using hbd0
      · intro τ _ hne
        simp [hne]
      · intro habs
        exact False.elim (habs hτ₀)
    rw [← hf_sum]
    apply Finset.sum_eq_zero
    intro τ hτ
    rw [hf0 τ hτ, zero_smul]

/-- Every element of `span(ℬ_q^↓)` is `∂_{q+1}(u)` for some `u ∈ span(ℬ_{q+1}^↑)`. -/
theorem span_basisDown_eq_map_span_basisUp {X : Type*} [Fintype X] [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) (μ : PartialMatching K) (q : ℕ) :
    Submodule.span (ZMod 2) (basisDown K μ q) =
      (Submodule.span (ZMod 2) (basisUp K μ (q + 1))).map (boundarySucc X q) := by
  rw [Submodule.map_span]
  congr 1
  ext c
  simp [basisDown, basisUp]

/-- If `w ∈ span(ℬ_q^↓)` vanishes on all of `M_q^↓`, then `w = 0`. -/
theorem eq_zero_of_mem_span_basisDown_of_vanish_mDownQ {X : Type*} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} {μ : PartialMatching K} (hμ : IsAcyclicMatching μ)
    {q : ℕ} {w : Chain X q} (hw : w ∈ Submodule.span (ZMod 2) (basisDown K μ q))
    (hvan : ∀ η ∈ mDownQ K μ q, w η = 0) :
    w = 0 := by
  rw [span_basisDown_eq_map_span_basisUp] at hw
  obtain ⟨u, hu_up, rfl⟩ := Submodule.mem_map.mp hw
  have hu_cl :
      u ∈ Submodule.span (ZMod 2)
        (closureMap K μ hμ (q + 1) '' (mUpQ K μ (q + 1) : Set (Simplex X (q + 1)))) := by
    refine Submodule.span_le.mpr ?_ hu_up
    rintro _ ⟨τ, hτ, rfl⟩
    exact simplexChain_mem_span_closureMap_mUpQ hμ hτ
  obtain ⟨f, hf_sum⟩ :=
    exists_finset_linear_comb_of_mem_span_image (mUpQ K μ (q + 1)) (closureMap K μ hμ (q + 1))
      hu_cl
  have hf0 : ∀ τ ∈ mUpQ K μ (q + 1), f τ = 0 := by
    intro τ₀ hτ₀
    have h0 := hvan (pairDownSimplex μ τ₀ hτ₀) (pairDownSimplex_mem_mDownQ μ τ₀ hτ₀)
    rw [← hf_sum, map_sum, finset_sum_finsupp_apply] at h0
    have hcongr :
        ∀ τ ∈ mUpQ K μ (q + 1),
          boundarySucc X q (f τ • closureMap K μ hμ (q + 1) τ) (pairDownSimplex μ τ₀ hτ₀) =
            if τ = τ₀ then f τ else 0 := by
      intro τ hτ
      rw [map_smul, Finsupp.smul_apply,
        boundarySucc_closureMap_apply_pairDown hμ hτ₀
          (mem_qSimplices_iff.mp (Finset.mem_filter.mp hτ).1)]
      by_cases hτeq : τ = τ₀
      · simp [hτeq]
      · simp [hτeq]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_eq_single τ₀] at h0
    · simpa using h0
    · intro τ _ hne
      simp [hne]
    · intro habs
      exact False.elim (habs hτ₀)
  have hu0 : u = 0 := by
    rw [← hf_sum]
    apply Finset.sum_eq_zero
    intro τ hτ
    rw [hf0 τ hτ, zero_smul]
  rw [hu0, map_zero]

end Papers.arxiv_2412_07805
