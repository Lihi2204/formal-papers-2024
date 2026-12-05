module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samy Abbes, "Convergence of distributions
   on paths", arXiv:2410.01863, https://arxiv.org/abs/2410.01863, DOI:
   https://doi.org/10.1007/978-3-031-43587-4_1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Core Definitions for Convergence of Distributions on Paths

Core mathematical objects and foundational API for weighted digraphs, access classes, spectral
radii, umbrella and augmented umbrella digraphs, growth and residual matrices, dominant chains,
height, spanned umbrella sub-digraphs, and cocycles.

## Main declarations

* `WeightedDigraph`, `WeightedDigraph.adjMatrix`, `WeightedDigraph.Edge`,
  `WeightedDigraph.HasAccess`, `WeightedDigraph.Communicates`, `WeightedDigraph.accessClass`,
  `WeightedDigraph.IsAccessClass`, `WeightedDigraph.ClassAccess`,
  `WeightedDigraph.accessibleVertices`, `WeightedDigraph.subdigraph`,
  `WeightedDigraph.IsStronglyConnected`, `WeightedDigraph.IsFinalSet`,
  `WeightedDigraph.IsInitialSet`, `WeightedDigraph.IsFinalClass`.
* `WeightedDigraph.powDigraph`, `WeightedDigraph.spectralRadius`, `WeightedDigraph.gamma`,
  `WeightedDigraph.IsBasicClass`, `WeightedDigraph.IsAperiodicClass`,
  `WeightedDigraph.IsUmbrella`, `WeightedDigraph.IsAugmentedUmbrella`.
* `WeightedDigraph.growthMatrix`, `WeightedDigraph.summable_growthMatrix`,
  `WeightedDigraph.one_sub_smul_mul_growthMatrix`, `WeightedDigraph.growthMatrix_mul_one_sub_smul`,
  `WeightedDigraph.IsResidualTriple`, `WeightedDigraph.residualOrder`,
  `WeightedDigraph.residualMatrix`, `WeightedDigraph.subexpDegree`.
* `WeightedDigraph.IsBasicChain`, `WeightedDigraph.height`, `WeightedDigraph.IsDominantChain`,
  `WeightedDigraph.dominantAccessVertices`, `WeightedDigraph.spannedUmbrellaVertices`,
  `WeightedDigraph.spannedUmbrella`.
* `WeightedDigraph.IsCocycle`, `WeightedDigraph.IsPositiveCocycle`,
  `WeightedDigraph.cocycleKernel`.

## Source correspondence

Corresponds to `2024-FCT-arxiv.tex` (`arXiv:2410.01863`):
* Section `\label{sec:preliminaries}`: `\label{def:1}`, equations `\label{eq:6}`, `\label{eq:11}`.
* Section `\label{sec:umbrella-digraphs}`: `\label{def:6}`.
* Section `\label{sec:comp-asympt-matr}`: `\label{def:5}`.
* Section `\label{sec:conv-distr}`: `\label{def:7}`.

## Formalization Notes

None in definitions; statement discrepancies in downstream results are documented in
`README.md#formalization-notes`.
-/

public section

open Filter Matrix Topology
open scoped BigOperators

namespace Papers.arxiv_2410_01863

/-! ### 1. Weighted digraphs, access relation, and access classes -/

section WeightedDigraphs

/-- A weighted digraph `W = (V, w)` with nonnegative real edge weights `w : V × V → ℝ≥0`. -/
@[ext]
structure WeightedDigraph (V : Type*) where
  /-- Edge weight function `w(x, y) ≥ 0`. -/
  weight : V → V → ℝ
  /-- Nonnegativity of all edge weights. -/
  weight_nonneg : ∀ x y : V, 0 ≤ weight x y

variable {V : Type*}

namespace WeightedDigraph

/-- The adjacency matrix `F` of a weighted digraph `W`, with entry `F x y = W.weight x y`. -/
def adjMatrix (W : WeightedDigraph V) : Matrix V V ℝ :=
  Matrix.of W.weight

theorem adjMatrix_def (W : WeightedDigraph V) : W.adjMatrix = Matrix.of W.weight := by rfl

@[simp]
theorem adjMatrix_apply (W : WeightedDigraph V) (x y : V) :
    W.adjMatrix x y = W.weight x y := by rfl

theorem adjMatrix_nonneg (W : WeightedDigraph V) (x y : V) : 0 ≤ W.adjMatrix x y :=
  W.weight_nonneg x y

/-- The edge relation `E = {(x, y) | w(x, y) > 0}` of `W`. -/
def Edge (W : WeightedDigraph V) (x y : V) : Prop :=
  0 < W.weight x y

theorem edge_def (W : WeightedDigraph V) (x y : V) : W.Edge x y ↔ 0 < W.weight x y := by rfl

@[simp]
theorem edge_iff (W : WeightedDigraph V) (x y : V) : W.Edge x y ↔ 0 < W.weight x y := by rfl

/-- The access preorder `x ⇒ y`: reflexive-transitive closure of the edge relation `E`. -/
def HasAccess (W : WeightedDigraph V) (x y : V) : Prop :=
  Relation.ReflTransGen W.Edge x y

theorem hasAccess_def (W : WeightedDigraph V) (x y : V) :
    W.HasAccess x y ↔ Relation.ReflTransGen W.Edge x y := by rfl

@[simp]
theorem hasAccess_refl (W : WeightedDigraph V) (x : V) : W.HasAccess x x :=
  Relation.ReflTransGen.refl

theorem HasAccess.trans {W : WeightedDigraph V} {x y z : V}
    (hxy : W.HasAccess x y) (hyz : W.HasAccess y z) : W.HasAccess x z :=
  Relation.ReflTransGen.trans hxy hyz

theorem hasAccess_of_edge {W : WeightedDigraph V} {x y : V} (h : W.Edge x y) :
    W.HasAccess x y :=
  Relation.ReflTransGen.single h

/-- Communication equivalence relation `x ~ y`: `x ⇒ y` and `y ⇒ x`. -/
def Communicates (W : WeightedDigraph V) (x y : V) : Prop :=
  W.HasAccess x y ∧ W.HasAccess y x

theorem communicates_def (W : WeightedDigraph V) (x y : V) :
    W.Communicates x y ↔ W.HasAccess x y ∧ W.HasAccess y x := by rfl

@[simp]
theorem communicates_refl (W : WeightedDigraph V) (x : V) : W.Communicates x x :=
  ⟨W.hasAccess_refl x, W.hasAccess_refl x⟩

theorem Communicates.symm {W : WeightedDigraph V} {x y : V} (h : W.Communicates x y) :
    W.Communicates y x := ⟨h.2, h.1⟩

theorem Communicates.trans {W : WeightedDigraph V} {x y z : V}
    (hxy : W.Communicates x y) (hyz : W.Communicates y z) : W.Communicates x z :=
  ⟨hxy.1.trans hyz.1, hyz.2.trans hxy.2⟩

/-- The access equivalence class of a vertex `x`. -/
def accessClass (W : WeightedDigraph V) (x : V) : Set V :=
  {y : V | W.Communicates x y}

theorem accessClass_def (W : WeightedDigraph V) (x : V) :
    W.accessClass x = {y : V | W.Communicates x y} := by rfl

@[simp]
theorem mem_accessClass_iff (W : WeightedDigraph V) (x y : V) :
    y ∈ W.accessClass x ↔ W.Communicates x y := by rfl

theorem mem_accessClass_self (W : WeightedDigraph V) (x : V) : x ∈ W.accessClass x :=
  W.communicates_refl x

theorem accessClass_eq_of_mem {W : WeightedDigraph V} {x y : V} (h : y ∈ W.accessClass x) :
    W.accessClass y = W.accessClass x := by
  ext z
  exact ⟨fun hz ↦ h.trans hz, fun hz ↦ h.symm.trans hz⟩

/-- Predicate expressing that `D ⊆ V` is an access equivalence class of `W`. -/
def IsAccessClass (W : WeightedDigraph V) (D : Set V) : Prop :=
  ∃ x : V, D = W.accessClass x

theorem isAccessClass_def (W : WeightedDigraph V) (D : Set V) :
    W.IsAccessClass D ↔ ∃ x : V, D = W.accessClass x := by rfl

theorem isAccessClass_accessClass (W : WeightedDigraph V) (x : V) :
    W.IsAccessClass (W.accessClass x) := ⟨x, rfl⟩

theorem IsAccessClass.nonempty {W : WeightedDigraph V} {D : Set V} (hD : W.IsAccessClass D) :
    D.Nonempty := by
  rcases hD with ⟨x, rfl⟩
  exact ⟨x, W.mem_accessClass_self x⟩

theorem IsAccessClass.eq_accessClass {W : WeightedDigraph V} {D : Set V}
    (hD : W.IsAccessClass D) {x : V} (hx : x ∈ D) : D = W.accessClass x := by
  rcases hD with ⟨y, rfl⟩
  exact (accessClass_eq_of_mem hx).symm

theorem IsAccessClass.eq_of_mem_of_mem {W : WeightedDigraph V} {D₁ D₂ : Set V}
    (h₁ : W.IsAccessClass D₁) (h₂ : W.IsAccessClass D₂) {x : V} (hx₁ : x ∈ D₁) (hx₂ : x ∈ D₂) :
    D₁ = D₂ :=
  (h₁.eq_accessClass hx₁).trans (h₂.eq_accessClass hx₂).symm

/-- Induced partial order `D₁ ⇒ D₂` on access classes of `W`. -/
def ClassAccess (W : WeightedDigraph V) (D₁ D₂ : Set V) : Prop :=
  ∃ x ∈ D₁, ∃ y ∈ D₂, W.HasAccess x y

theorem classAccess_def (W : WeightedDigraph V) (D₁ D₂ : Set V) :
    W.ClassAccess D₁ D₂ ↔ ∃ x ∈ D₁, ∃ y ∈ D₂, W.HasAccess x y := by rfl

theorem classAccess_iff_forall {W : WeightedDigraph V} {D₁ D₂ : Set V}
    (h₁ : W.IsAccessClass D₁) (h₂ : W.IsAccessClass D₂) :
    W.ClassAccess D₁ D₂ ↔ ∀ x ∈ D₁, ∀ y ∈ D₂, W.HasAccess x y := by
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩ x hx y hy
    have hxa : W.Communicates x a := by
      rw [h₁.eq_accessClass hx] at ha; exact ha
    have hby : W.Communicates b y := by
      rw [h₂.eq_accessClass hb] at hy; exact hy
    exact (hxa.1.trans hab).trans hby.1
  · intro h
    obtain ⟨x, hx⟩ := h₁.nonempty
    obtain ⟨y, hy⟩ := h₂.nonempty
    exact ⟨x, hx, y, hy, h x hx y hy⟩

theorem ClassAccess.refl {W : WeightedDigraph V} {D : Set V} (hD : W.IsAccessClass D) :
    W.ClassAccess D D := by
  obtain ⟨x, hx⟩ := hD.nonempty
  exact ⟨x, hx, x, hx, W.hasAccess_refl x⟩

theorem ClassAccess.trans {W : WeightedDigraph V} {D₁ D₂ D₃ : Set V}
    (h₂ : W.IsAccessClass D₂) (h₁₂ : W.ClassAccess D₁ D₂) (h₂₃ : W.ClassAccess D₂ D₃) :
    W.ClassAccess D₁ D₃ := by
  rcases h₁₂ with ⟨x, hx, a, ha, hxa⟩
  rcases h₂₃ with ⟨b, hb, z, hz, hbz⟩
  have hab : W.HasAccess a b := by
    rw [h₂.eq_accessClass ha] at hb
    exact hb.1
  exact ⟨x, hx, z, hz, (hxa.trans hab).trans hbz⟩

theorem ClassAccess.antisymm {W : WeightedDigraph V} {D₁ D₂ : Set V}
    (h₁ : W.IsAccessClass D₁) (h₂ : W.IsAccessClass D₂)
    (h₁₂ : W.ClassAccess D₁ D₂) (h₂₁ : W.ClassAccess D₂ D₁) : D₁ = D₂ := by
  obtain ⟨x, hx⟩ := h₁.nonempty
  obtain ⟨y, hy⟩ := h₂.nonempty
  have hxy : W.HasAccess x y := (classAccess_iff_forall h₁ h₂).mp h₁₂ x hx y hy
  have hyx : W.HasAccess y x := (classAccess_iff_forall h₂ h₁).mp h₂₁ y hy x hx
  have hmem : y ∈ D₁ := by
    rw [h₁.eq_accessClass hx]
    exact ⟨hxy, hyx⟩
  exact h₁.eq_of_mem_of_mem h₂ hmem hy

/-- The set `V(x) = {y ∈ V | x ⇒ y}` of vertices accessible from `x`. -/
def accessibleVertices (W : WeightedDigraph V) (x : V) : Set V :=
  {y : V | W.HasAccess x y}

theorem accessibleVertices_def (W : WeightedDigraph V) (x : V) :
    W.accessibleVertices x = {y : V | W.HasAccess x y} := by rfl

@[simp]
theorem mem_accessibleVertices_iff (W : WeightedDigraph V) (x y : V) :
    y ∈ W.accessibleVertices x ↔ W.HasAccess x y := by rfl

theorem self_mem_accessibleVertices (W : WeightedDigraph V) (x : V) :
    x ∈ W.accessibleVertices x := W.hasAccess_refl x

/-- Induced weighted sub-digraph on a subset `S ⊆ V`. -/
def subdigraph (W : WeightedDigraph V) (S : Set V) : WeightedDigraph S where
  weight x y := W.weight x.1 y.1
  weight_nonneg x y := W.weight_nonneg x.1 y.1

theorem subdigraph_def (W : WeightedDigraph V) (S : Set V) :
    W.subdigraph S = ⟨fun x y ↦ W.weight x.1 y.1, fun x y ↦ W.weight_nonneg x.1 y.1⟩ := by rfl

@[simp]
theorem subdigraph_weight (W : WeightedDigraph V) (S : Set V) (x y : S) :
    (W.subdigraph S).weight x y = W.weight x.1 y.1 := by rfl

@[simp]
theorem subdigraph_adjMatrix (W : WeightedDigraph V) (S : Set V) :
    (W.subdigraph S).adjMatrix = Matrix.submatrixClass W.adjMatrix S := by rfl

/-- Strong connectivity of a weighted digraph: every vertex has access to every vertex. -/
def IsStronglyConnected (W : WeightedDigraph V) : Prop :=
  ∀ x y : V, W.HasAccess x y

theorem isStronglyConnected_def (W : WeightedDigraph V) :
    W.IsStronglyConnected ↔ ∀ x y : V, W.HasAccess x y := by rfl

/-- Final subset of `V`: upward closed under `⇒`. -/
def IsFinalSet (W : WeightedDigraph V) (T : Set V) : Prop :=
  ∀ x ∈ T, ∀ y : V, W.HasAccess x y → y ∈ T

theorem isFinalSet_def (W : WeightedDigraph V) (T : Set V) :
    W.IsFinalSet T ↔ ∀ x ∈ T, ∀ y : V, W.HasAccess x y → y ∈ T := by rfl

/-- Initial subset of `V`: downward closed under `⇒`. -/
def IsInitialSet (W : WeightedDigraph V) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y : V, W.HasAccess y x → y ∈ S

theorem isInitialSet_def (W : WeightedDigraph V) (S : Set V) :
    W.IsInitialSet S ↔ ∀ x ∈ S, ∀ y : V, W.HasAccess y x → y ∈ S := by rfl

theorem isInitialSet_compl_iff {W : WeightedDigraph V} {T : Set V} :
    W.IsInitialSet Tᶜ ↔ W.IsFinalSet T := by
  constructor
  · intro hS x hx y hxy
    by_contra hy
    exact hS y hy x hxy hx
  · intro hT x hx y hyx hy
    exact hx (hT y hy x hyx)

/-- Final access class: maximal in the poset `(𝒟, ⇒)` of access classes. -/
def IsFinalClass (W : WeightedDigraph V) (D : Set V) : Prop :=
  W.IsAccessClass D ∧ ∀ D' : Set V, W.IsAccessClass D' → W.ClassAccess D D' → D' = D

theorem isFinalClass_def (W : WeightedDigraph V) (D : Set V) :
    W.IsFinalClass D ↔
      W.IsAccessClass D ∧ ∀ D' : Set V, W.IsAccessClass D' → W.ClassAccess D D' → D' = D := by
  rfl

theorem isFinalClass_iff_isFinalSet {W : WeightedDigraph V} {D : Set V} :
    W.IsFinalClass D ↔ W.IsAccessClass D ∧ W.IsFinalSet D := by
  constructor
  · rintro ⟨hD, hmax⟩
    refine ⟨hD, fun x hx y hxy ↦ ?_⟩
    have hacc : W.ClassAccess D (W.accessClass y) :=
      ⟨x, hx, y, W.mem_accessClass_self y, hxy⟩
    have heq := hmax (W.accessClass y) (W.isAccessClass_accessClass y) hacc
    rw [← heq]
    exact W.mem_accessClass_self y
  · rintro ⟨hD, hfin⟩
    refine ⟨hD, fun D' hD' ⟨x, hx, y, hy, hxy⟩ ↦ ?_⟩
    exact hD'.eq_of_mem_of_mem hD hy (hfin x hx y hxy)

/-! ### 2. Spectral radius, basic classes, umbrella digraphs, and `W^(d)` -/

section Spectral

variable [Fintype V]

/-- The `d`-th power digraph `W^(d)` whose weight matrix is `F ^ d`. -/
def powDigraph [DecidableEq V] (W : WeightedDigraph V) (d : ℕ) : WeightedDigraph V where
  weight x y := (W.adjMatrix ^ d) x y
  weight_nonneg x y := by
    induction d generalizing x y with
    | zero =>
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (ih x z) (W.weight_nonneg z y)

theorem powDigraph_def [DecidableEq V] (W : WeightedDigraph V) (d : ℕ) :
    (W.powDigraph d).weight = fun x y ↦ (W.adjMatrix ^ d) x y := by rfl

@[simp]
theorem powDigraph_adjMatrix [DecidableEq V] (W : WeightedDigraph V) (d : ℕ) :
    (W.powDigraph d).adjMatrix = W.adjMatrix ^ d := by
  ext x y; rfl

/-- Spectral radius `ρ(W)` of a weighted digraph `W`, defined as `perronRoot` of its adjacency
matrix `F`. -/
noncomputable def spectralRadius (W : WeightedDigraph V) : ℝ :=
  Matrix.perronRoot W.adjMatrix

theorem spectralRadius_def (W : WeightedDigraph V) :
    W.spectralRadius = Matrix.perronRoot W.adjMatrix := by rfl

theorem spectralRadius_nonneg (W : WeightedDigraph V) : 0 ≤ W.spectralRadius :=
  Matrix.perronRoot_nonneg W.adjMatrix

/-- Spectral radius `γ(x) = ρ(V(x))` of the sub-digraph accessible from `x`. -/
noncomputable def gamma (W : WeightedDigraph V) (x : V) : ℝ := by
  classical exact (W.subdigraph (W.accessibleVertices x)).spectralRadius

theorem gamma_def (W : WeightedDigraph V) (x : V) :
    W.gamma x = by classical exact (W.subdigraph (W.accessibleVertices x)).spectralRadius := by
  rfl

theorem gamma_nonneg (W : WeightedDigraph V) (x : V) : 0 ≤ W.gamma x := by
  classical exact (W.subdigraph (W.accessibleVertices x)).spectralRadius_nonneg

theorem gamma_le_spectralRadius (W : WeightedDigraph V) (x : V) :
    W.gamma x ≤ W.spectralRadius := by
  classical
  exact Matrix.perronRoot_submatrixClass_le W.adjMatrix_nonneg (W.accessibleVertices x)

/-- An access class `D` is basic if its induced spectral radius equals `ρ(W)`. -/
def IsBasicClass (W : WeightedDigraph V) (D : Set V) : Prop :=
  W.IsAccessClass D ∧ ∀ [Fintype D], (W.subdigraph D).spectralRadius = W.spectralRadius

theorem isBasicClass_def (W : WeightedDigraph V) (D : Set V) :
    W.IsBasicClass D ↔
      W.IsAccessClass D ∧ ∀ [Fintype D], (W.subdigraph D).spectralRadius = W.spectralRadius := by
  rfl

theorem isBasicClass_iff_of_fintype (W : WeightedDigraph V) (D : Set V) [Fintype D] :
    W.IsBasicClass D ↔ W.IsAccessClass D ∧ (W.subdigraph D).spectralRadius = W.spectralRadius := by
  constructor
  · rintro ⟨hD, hρ⟩; exact ⟨hD, hρ⟩
  · rintro ⟨hD, hρ⟩
    refine ⟨hD, fun {_} ↦ ?_⟩
    convert hρ

omit [Fintype V] in
/-- An access class `D` is aperiodic if its induced adjacency matrix is primitive. -/
def IsAperiodicClass (W : WeightedDigraph V) (D : Set V) : Prop :=
  W.IsAccessClass D ∧ ∀ [Fintype D] [DecidableEq D], (W.subdigraph D).adjMatrix.IsPrimitive

omit [Fintype V] in
theorem isAperiodicClass_def (W : WeightedDigraph V) (D : Set V) :
    W.IsAperiodicClass D ↔
      W.IsAccessClass D ∧
        ∀ [Fintype D] [DecidableEq D], (W.subdigraph D).adjMatrix.IsPrimitive := by
  rfl

omit [Fintype V] in
theorem isAperiodicClass_iff_of_fintype (W : WeightedDigraph V) (D : Set V)
    [Fintype D] [DecidableEq D] :
    W.IsAperiodicClass D ↔ W.IsAccessClass D ∧ (W.subdigraph D).adjMatrix.IsPrimitive := by
  constructor
  · rintro ⟨hD, hp⟩; exact ⟨hD, hp⟩
  · rintro ⟨hD, hp⟩
    refine ⟨hD, fun {_} {_} ↦ ?_⟩
    convert hp

/-- An umbrella weighted digraph: `ρ(W) > 0` and basic access classes coincide with final access
classes (Definition 3.1.1). -/
def IsUmbrella (W : WeightedDigraph V) : Prop :=
  0 < W.spectralRadius ∧ ∀ D : Set V, W.IsBasicClass D ↔ W.IsFinalClass D

theorem isUmbrella_def (W : WeightedDigraph V) :
    W.IsUmbrella ↔ 0 < W.spectralRadius ∧ ∀ D : Set V, W.IsBasicClass D ↔ W.IsFinalClass D := by
  rfl

/-- An augmented umbrella weighted digraph: `ρ(W) > 0` and no two distinct basic classes have
access to each other (Definition 3.1.2). -/
def IsAugmentedUmbrella (W : WeightedDigraph V) : Prop :=
  0 < W.spectralRadius ∧
    ∀ D₁ D₂ : Set V, W.IsBasicClass D₁ → W.IsBasicClass D₂ → W.ClassAccess D₁ D₂ → D₁ = D₂

theorem isAugmentedUmbrella_def (W : WeightedDigraph V) :
    W.IsAugmentedUmbrella ↔
      0 < W.spectralRadius ∧
        ∀ D₁ D₂ : Set V, W.IsBasicClass D₁ → W.IsBasicClass D₂ → W.ClassAccess D₁ D₂ → D₁ = D₂ :=
  by rfl

theorem IsUmbrella.isAugmentedUmbrella {W : WeightedDigraph V} (hW : W.IsUmbrella) :
    W.IsAugmentedUmbrella := by
  refine ⟨hW.1, fun D₁ D₂ h₁ h₂ hacc ↦ ?_⟩
  have hf₁ : W.IsFinalClass D₁ := (hW.2 D₁).mp h₁
  exact (hf₁.2 D₂ h₂.1 hacc).symm

end Spectral

/-! ### 3. Growth matrix, residual matrix, dominant chains, height, and spanned umbrella -/

section GrowthAndHeight

variable [Fintype V]

/-- The growth matrix `H(s) = ∑_{k ≥ 0} s^k F^k` of a weighted digraph `W` (Definition 2.1). -/
noncomputable def growthMatrix [DecidableEq V] (W : WeightedDigraph V) (s : ℝ) : Matrix V V ℝ :=
  ∑' k : ℕ, s ^ k • (W.adjMatrix ^ k)

theorem growthMatrix_def [DecidableEq V] (W : WeightedDigraph V) (s : ℝ) :
    W.growthMatrix s = ∑' k : ℕ, s ^ k • (W.adjMatrix ^ k) := by rfl

/-- Entrywise power series formula for the growth matrix when summable. -/
theorem growthMatrix_apply_eq_tsum [DecidableEq V] (W : WeightedDigraph V) (s : ℝ)
    (hsum : Summable fun k : ℕ ↦ s ^ k • (W.adjMatrix ^ k)) (x y : V) :
    W.growthMatrix s x y = ∑' k : ℕ, (W.adjMatrix ^ k) x y * s ^ k := by
  rw [growthMatrix_def]
  have heval : Continuous (fun M : Matrix V V ℝ ↦ M x y) :=
    (continuous_apply y).comp (continuous_apply x)
  let φ : Matrix V V ℝ →+ ℝ := AddMonoidHom.mk' (fun M : Matrix V V ℝ ↦ M x y) (fun _ _ ↦ rfl)
  have hmap : HasSum (fun k : ℕ ↦ φ (s ^ k • (W.adjMatrix ^ k)))
      (φ (∑' k : ℕ, s ^ k • (W.adjMatrix ^ k))) :=
    hsum.hasSum.map φ heval
  have htsum : φ (∑' k : ℕ, s ^ k • (W.adjMatrix ^ k)) =
      ∑' k : ℕ, φ (s ^ k • (W.adjMatrix ^ k)) := hmap.tsum_eq.symm
  change φ (∑' k : ℕ, s ^ k • (W.adjMatrix ^ k)) = ∑' k : ℕ, (W.adjMatrix ^ k) x y * s ^ k
  rw [htsum]
  congr 1
  ext k
  change (s ^ k • (W.adjMatrix ^ k)) x y = (W.adjMatrix ^ k) x y * s ^ k
  simp [mul_comm]

/-- Summability of `∑ s^k F^k` for `0 ≤ s < ρ(W)⁻¹` (or any `s ≥ 0` when `ρ(W) = 0`). -/
theorem summable_growthMatrix [DecidableEq V] (W : WeightedDigraph V) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s * W.spectralRadius < 1) :
    Summable fun k : ℕ ↦ s ^ k • (W.adjMatrix ^ k) := by
  by_cases hs_zero : s = 0
  · subst hs_zero
    apply summable_of_ne_finset_zero (s := {0})
    intro k hk
    have hk0 : k ≠ 0 := by simpa using hk
    simp [zero_pow hk0]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
    have hlt : W.adjMatrix.perronRoot < s⁻¹ := by
      have hdiv : W.spectralRadius < 1 / s := (lt_div_iff₀' hs_pos).mpr hs
      simpa [spectralRadius, one_div] using hdiv
    obtain ⟨C, hC, r, hr, hbound⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hlt
    have hsr_lt : s * r < 1 := by
      have : s * r < s * s⁻¹ := mul_lt_mul_of_pos_left hr.2 hs_pos
      rwa [mul_inv_cancel₀ hs_zero] at this
    have hsr_nonneg : 0 ≤ s * r := mul_nonneg hs0 hr.1.le
    have hpi : Summable (fun k : ℕ ↦ (fun x y : V ↦ (s ^ k • (W.adjMatrix ^ k)) x y)) := by
      rw [Pi.summable]
      intro x
      rw [Pi.summable]
      intro y
      refine Summable.of_norm_bounded (g := fun k ↦ C * (s * r) ^ k)
        ((summable_geometric_of_lt_one hsr_nonneg hsr_lt).mul_left C) fun k ↦ ?_
      simp only [Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_nonneg hs0, mul_pow]
      calc s ^ k * |(W.adjMatrix ^ k) x y|
          ≤ s ^ k * (C * r ^ k) :=
            mul_le_mul_of_nonneg_left (hbound k x y) (pow_nonneg hs0 k)
        _ = C * (s ^ k * r ^ k) := by ring
    exact hpi

/-- Resolvent identity `(1 - s F) * H(s) = 1` for `0 ≤ s` with `s * ρ(W) < 1`. -/
theorem one_sub_smul_mul_growthMatrix [DecidableEq V] (W : WeightedDigraph V) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s * W.spectralRadius < 1) :
    (1 - s • W.adjMatrix) * W.growthMatrix s = 1 := by
  have hsum := W.summable_growthMatrix hs0 hs
  have hH : HasSum (fun k : ℕ ↦ s ^ k • W.adjMatrix ^ k) (W.growthMatrix s) := by
    rw [growthMatrix_def]; exact hsum.hasSum
  have hL : HasSum (fun k : ℕ ↦ (1 - s • W.adjMatrix) * (s ^ k • W.adjMatrix ^ k))
      ((1 - s • W.adjMatrix) * W.growthMatrix s) :=
    hH.mul_left (1 - s • W.adjMatrix)
  have hshift : HasSum (fun k : ℕ ↦ s ^ (k + 1) • W.adjMatrix ^ (k + 1))
      (W.growthMatrix s - 1) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hH
    simpa [Finset.sum_range_one] using h1
  have hterm : ∀ k : ℕ, (1 - s • W.adjMatrix) * (s ^ k • W.adjMatrix ^ k) =
      s ^ k • W.adjMatrix ^ k - s ^ (k + 1) • W.adjMatrix ^ (k + 1) := by
    intro k
    rw [sub_mul, one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ', pow_succ']
  have hdiff : HasSum (fun k : ℕ ↦ (1 - s • W.adjMatrix) * (s ^ k • W.adjMatrix ^ k)) 1 := by
    simp_rw [hterm]
    have hsub := hH.sub hshift
    simpa [sub_sub_cancel] using hsub
  exact hL.unique hdiff

/-- Right resolvent identity `H(s) * (1 - s F) = 1` for `0 ≤ s` with `s * ρ(W) < 1`. -/
theorem growthMatrix_mul_one_sub_smul [DecidableEq V] (W : WeightedDigraph V) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s * W.spectralRadius < 1) :
    W.growthMatrix s * (1 - s • W.adjMatrix) = 1 := by
  have hsum := W.summable_growthMatrix hs0 hs
  have hH : HasSum (fun k : ℕ ↦ s ^ k • W.adjMatrix ^ k) (W.growthMatrix s) := by
    rw [growthMatrix_def]; exact hsum.hasSum
  have hR : HasSum (fun k : ℕ ↦ (s ^ k • W.adjMatrix ^ k) * (1 - s • W.adjMatrix))
      (W.growthMatrix s * (1 - s • W.adjMatrix)) :=
    hH.mul_right (1 - s • W.adjMatrix)
  have hshift : HasSum (fun k : ℕ ↦ s ^ (k + 1) • W.adjMatrix ^ (k + 1))
      (W.growthMatrix s - 1) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hH
    simpa [Finset.sum_range_one] using h1
  have hterm : ∀ k : ℕ, (s ^ k • W.adjMatrix ^ k) * (1 - s • W.adjMatrix) =
      s ^ k • W.adjMatrix ^ k - s ^ (k + 1) • W.adjMatrix ^ (k + 1) := by
    intro k
    rw [mul_sub, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ, pow_succ]
  have hdiff : HasSum (fun k : ℕ ↦ (s ^ k • W.adjMatrix ^ k) * (1 - s • W.adjMatrix)) 1 := by
    simp_rw [hterm]
    have hsub := hH.sub hshift
    simpa [sub_sub_cancel] using hsub
  exact hR.unique hdiff

/-- Nonnegativity of `H(s)` for `0 ≤ s` with `s * ρ(W) < 1`. -/
theorem growthMatrix_nonneg [DecidableEq V] (W : WeightedDigraph V) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s * W.spectralRadius < 1) (x y : V) :
    0 ≤ W.growthMatrix s x y := by
  rw [W.growthMatrix_apply_eq_tsum s (W.summable_growthMatrix hs0 hs) x y]
  exact tsum_nonneg fun k ↦
    mul_nonneg ((W.powDigraph k).weight_nonneg x y) (pow_nonneg hs0 k)

/-- The characterizing relation (eq. (7)) for a residual triple `(λ, h, Θ)`. -/
def IsResidualTriple [DecidableEq V] (W : WeightedDigraph V) (lam : ℝ) (h : ℕ)
    (Θ : Matrix V V ℝ) : Prop :=
  0 < lam ∧ 0 < h ∧ (∀ x y : V, 0 ≤ Θ x y) ∧ Θ ≠ 0 ∧
    Tendsto (fun s : ℝ ↦ (1 - lam⁻¹ * s) ^ h • W.growthMatrix s)
      (nhdsWithin lam (Set.Ioo 0 lam)) (𝓝 Θ)

theorem isResidualTriple_def [DecidableEq V] (W : WeightedDigraph V) (lam : ℝ) (h : ℕ)
    (Θ : Matrix V V ℝ) :
    W.IsResidualTriple lam h Θ ↔
      0 < lam ∧ 0 < h ∧ (∀ x y : V, 0 ≤ Θ x y) ∧ Θ ≠ 0 ∧
        Tendsto (fun s : ℝ ↦ (1 - lam⁻¹ * s) ^ h • W.growthMatrix s)
          (nhdsWithin lam (Set.Ioo 0 lam)) (𝓝 Θ) := by rfl

/-- Residual order `h` of `W` (Definition 2.3), chosen from `IsResidualTriple` when it exists. -/
noncomputable def residualOrder [DecidableEq V] (W : WeightedDigraph V) : ℕ := by
  classical
  exact if hex : ∃ lam h Θ, W.IsResidualTriple lam h Θ then hex.choose_spec.choose else 0

/-- Residual matrix `Θ` of `W` (Definition 2.3), chosen from `IsResidualTriple` when it exists. -/
noncomputable def residualMatrix [DecidableEq V] (W : WeightedDigraph V) : Matrix V V ℝ := by
  classical
  exact
    if hex : ∃ lam h Θ, W.IsResidualTriple lam h Θ then
      hex.choose_spec.choose_spec.choose
    else 0

theorem residualOrder_def [DecidableEq V] (W : WeightedDigraph V) :
    W.residualOrder =
      by classical exact
        if hex : ∃ lam h Θ, W.IsResidualTriple lam h Θ then hex.choose_spec.choose else 0 := by
  rfl

theorem residualMatrix_def [DecidableEq V] (W : WeightedDigraph V) :
    W.residualMatrix =
      by classical exact
        if hex : ∃ lam h Θ, W.IsResidualTriple lam h Θ then
          hex.choose_spec.choose_spec.choose
        else 0 := by rfl

theorem exists_lam_isResidualTriple_of_exists [DecidableEq V] {W : WeightedDigraph V}
    (hex : ∃ lam h Θ, W.IsResidualTriple lam h Θ) :
    ∃ lam : ℝ, W.IsResidualTriple lam W.residualOrder W.residualMatrix := by
  classical
  refine ⟨hex.choose, ?_⟩
  have h1 : W.residualOrder = hex.choose_spec.choose := by
    rw [residualOrder_def]
    simp only [hex, ↓reduceDIte]
  have h2 : W.residualMatrix = hex.choose_spec.choose_spec.choose := by
    rw [residualMatrix_def]
    simp only [hex, ↓reduceDIte]
  rw [h1, h2]
  exact hex.choose_spec.choose_spec.choose_spec

/-- Subexponential degree `h - 1` of `W` (Definition 2.3). -/
noncomputable def subexpDegree [DecidableEq V] (W : WeightedDigraph V) : ℕ :=
  W.residualOrder - 1

theorem subexpDegree_def [DecidableEq V] (W : WeightedDigraph V) :
    W.subexpDegree = W.residualOrder - 1 := by rfl

/-- A chain of distinct basic access classes `L₁ ⇒ L₂ ⇒ … ⇒ L_k` in `(𝒟, ⇒)`. -/
def IsBasicChain (W : WeightedDigraph V) (L : List (Set V)) : Prop :=
  L ≠ [] ∧ (∀ D ∈ L, W.IsBasicClass D) ∧ L.IsChain (fun D₁ D₂ ↦ D₁ ≠ D₂ ∧ W.ClassAccess D₁ D₂)

theorem isBasicChain_def (W : WeightedDigraph V) (L : List (Set V)) :
    W.IsBasicChain L ↔
      L ≠ [] ∧ (∀ D ∈ L, W.IsBasicClass D) ∧
        L.IsChain (fun D₁ D₂ ↦ D₁ ≠ D₂ ∧ W.ClassAccess D₁ D₂) := by rfl

/-- Height of `W`: maximal length of a chain of basic access classes (Definition 4.2). -/
noncomputable def height (W : WeightedDigraph V) : ℕ :=
  sSup {n : ℕ | ∃ L : List (Set V), W.IsBasicChain L ∧ L.length = n}

theorem height_def (W : WeightedDigraph V) :
    W.height = sSup {n : ℕ | ∃ L : List (Set V), W.IsBasicChain L ∧ L.length = n} := by rfl

/-- A dominant chain of `W`: a basic chain of maximal length `W.height` (Definition 4.2). -/
def IsDominantChain (W : WeightedDigraph V) (L : List (Set V)) : Prop :=
  W.IsBasicChain L ∧ L.length = W.height

theorem isDominantChain_def (W : WeightedDigraph V) (L : List (Set V)) :
    W.IsDominantChain L ↔ W.IsBasicChain L ∧ L.length = W.height := by rfl

/-- Vertices `y ∈ V` having access to the first class `L₁` of some dominant chain of `W`. -/
def dominantAccessVertices (W : WeightedDigraph V) : Set V :=
  {y : V | ∃ L : List (Set V), W.IsDominantChain L ∧
    ∃ D ∈ L.head?, ∃ z ∈ D, W.HasAccess y z}

theorem dominantAccessVertices_def (W : WeightedDigraph V) :
    W.dominantAccessVertices =
      {y : V | ∃ L : List (Set V), W.IsDominantChain L ∧
        ∃ D ∈ L.head?, ∃ z ∈ D, W.HasAccess y z} := by rfl

@[simp]
theorem mem_dominantAccessVertices_iff (W : WeightedDigraph V) (y : V) :
    y ∈ W.dominantAccessVertices ↔
      ∃ L : List (Set V), W.IsDominantChain L ∧ ∃ D ∈ L.head?, ∃ z ∈ D, W.HasAccess y z := by
  rfl

/-- Vertex set of the umbrella digraph `U(x)` spanned by `x` (Definition 5.1). -/
noncomputable def spannedUmbrellaVertices (W : WeightedDigraph V) (x : V) : Set V := by
  classical
  exact Subtype.val '' (W.subdigraph (W.accessibleVertices x)).dominantAccessVertices

theorem spannedUmbrellaVertices_def (W : WeightedDigraph V) (x : V) :
    W.spannedUmbrellaVertices x =
      by classical exact
        Subtype.val '' (W.subdigraph (W.accessibleVertices x)).dominantAccessVertices := by rfl

/-- The umbrella digraph `U(x)` spanned by `x` (Definition 5.1). -/
noncomputable def spannedUmbrella (W : WeightedDigraph V) (x : V) :
    WeightedDigraph (W.spannedUmbrellaVertices x) :=
  W.subdigraph (W.spannedUmbrellaVertices x)

theorem spannedUmbrella_def (W : WeightedDigraph V) (x : V) :
    W.spannedUmbrella x = W.subdigraph (W.spannedUmbrellaVertices x) := by rfl

end GrowthAndHeight

/-! ### 4. Cocycles and cocycle transition kernels -/

section Cocycles

/-- A cocycle `Γ : [[⇒]] → ℝ≥0` satisfying `Γ(x, z) = Γ(x, y) Γ(y, z)` for `x ⇒ y ⇒ z`
(eq. (9)). -/
def IsCocycle (W : WeightedDigraph V) (Γ : V → V → ℝ) : Prop :=
  (∀ x y : V, W.HasAccess x y → 0 ≤ Γ x y) ∧
    (∀ x y z : V, W.HasAccess x y → W.HasAccess y z → Γ x z = Γ x y * Γ y z)

theorem isCocycle_def (W : WeightedDigraph V) (Γ : V → V → ℝ) :
    W.IsCocycle Γ ↔
      (∀ x y : V, W.HasAccess x y → 0 ≤ Γ x y) ∧
        (∀ x y z : V, W.HasAccess x y → W.HasAccess y z → Γ x z = Γ x y * Γ y z) := by rfl

/-- A positive cocycle: `Γ(x, y) > 0` for all `x ⇒ y`. -/
def IsPositiveCocycle (W : WeightedDigraph V) (Γ : V → V → ℝ) : Prop :=
  W.IsCocycle Γ ∧ ∀ x y : V, W.HasAccess x y → 0 < Γ x y

theorem isPositiveCocycle_def (W : WeightedDigraph V) (Γ : V → V → ℝ) :
    W.IsPositiveCocycle Γ ↔ W.IsCocycle Γ ∧ ∀ x y : V, W.HasAccess x y → 0 < Γ x y := by rfl

/-- Transition weight `q(x, y) = ρ⁻¹ w(x, y) Γ(x, y)` associated to a cocycle `Γ` (eq. (11)). -/
noncomputable def cocycleKernel (W : WeightedDigraph V) (ρ : ℝ) (Γ : V → V → ℝ) (x y : V) : ℝ :=
  ρ⁻¹ * W.weight x y * Γ x y

theorem cocycleKernel_def (W : WeightedDigraph V) (ρ : ℝ) (Γ : V → V → ℝ) (x y : V) :
    W.cocycleKernel ρ Γ x y = ρ⁻¹ * W.weight x y * Γ x y := by rfl

end Cocycles

end WeightedDigraph

end WeightedDigraphs

end Papers.arxiv_2410_01863
