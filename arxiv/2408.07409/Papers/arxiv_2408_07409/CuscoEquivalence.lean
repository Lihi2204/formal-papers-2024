module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serhii Bardyla, Branislav Novotný, Jaroslav
   Šupina, "Local and global properties of spaces of minimal usco maps", arXiv:2408.07409v1,
   https://arxiv.org/abs/2408.07409, DOI: https://doi.org/10.1016/j.jmaa.2025.129472. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Papers.arxiv_2408_07409.DenseSelection
public import Papers.arxiv_2408_07409.UniformSpaceMu

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Topology.Algebra.GroupCompletion
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Minimal Cusco Multifunctions and the Holá--Novotný Homeomorphism

This module develops the theory of upper semicontinuous, compact- and convex-valued (cusco) and
minimal cusco multifunctions `F : X → Set Y` into locally convex topological vector spaces over
`ℝ` or `ℂ`, constructs the space `MC(X, Y)` (`MinimalCuscoSpace X Y`) equipped with the uniformity
and topology `τ_uc` of uniform convergence on compact subsets of `X`, establishes the canonical
two-point minimal cusco maps `G_U^{a,b}` (Holá--Holý--Novotný 2023, Theorem 2), and proves the
Holá--Novotný homeomorphism `MU(X, Y) ≃ₜ MC(X, Y)` (`Hola2022a`, Theorem 4.5) together with
closedness of `MC(X, Y)` in `K(Y)^X` for locally compact Hausdorff `X` and complete metrizable
locally convex `Y`.

## Main declarations

- `Papers.arxiv_2408_07409.IsCusco`, `Papers.arxiv_2408_07409.IsMinimalCusco`: cusco and
  minimal cusco multifunctions `F : X → Set Y`.
- `Papers.arxiv_2408_07409.minimalCuscoSet`,
  `Papers.arxiv_2408_07409.MinimalCuscoSpace`: the subspace `MC(X, Y)` of `CompactMapSpace X Y`
  with its induced uniformity and topology `τ_uc`.
- `Papers.arxiv_2408_07409.constMinimalCusco`,
  `Papers.arxiv_2408_07409.isClosedEmbedding_constMinimalCusco`,
  `Papers.arxiv_2408_07409.discreteCuscoUniformEquiv`: constant-map embedding `Y ↪ MC(X, Y)`
  and discrete-domain identification `MC(X, Y) ≃ᵤ (X → Y)`.
- `Papers.arxiv_2408_07409.twoPointMinimalCusco`,
  `Papers.arxiv_2408_07409.isMinimalCusco_twoPointMinimalCusco`,
  `Papers.arxiv_2408_07409.twoPointMinimalCuscoSpace`: canonical two-point minimal cusco maps
  `G_U^{a,b}(x) = clco(F_U^{a,b}(x))` (Holá--Holý--Novotný 2023, Theorem 2).
- `Papers.arxiv_2408_07409.dense_setOf_subsingleton`,
  `Papers.arxiv_2408_07409.isMinimalCusco_closedConvexHull`,
  `Papers.arxiv_2408_07409.minimalUscoHomeomorphMinimalCusco`,
  `Papers.arxiv_2408_07409.isClosed_minimalCuscoSet`: dense single-valuedness on Baire spaces,
  closed convex hull correspondence between minimal USCO and minimal cusco maps, the
  Holá--Novotný homeomorphism `MU(X, Y) ≃ₜ MC(X, Y)`, and closedness of `MC(X, Y)` in `K(Y)^X`.

## Source correspondence

- `main.tex` (`arXiv:2408.07409v1`), Section 4:
  - Lines 602--606: `IsCusco`, `IsMinimalCusco`, `minimalCuscoSet`, `MinimalCuscoSpace`.
  - Line 608 (Holá--Novotný 2022, Theorem 4.5): `minimalUscoHomeomorphMinimalCusco`,
    `isClosed_minimalCuscoSet`.
  - Lines 620--623 (Holá--Holý--Novotný 2023, Theorem 2): `twoPointMinimalCusco`,
    `isMinimalCusco_twoPointMinimalCusco`, `twoPointMinimalCuscoSpace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_07409

open Set Filter Topology TopologicalSpace
open scoped Uniformity Pointwise

/-! ### Cusco and minimal cusco multifunctions -/

section CuscoDefs

variable {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- A multifunction `F : X → Set Y` into a real topological vector space is cusco if it is USCO
and `F x` is convex for every `x : X`. -/
@[nolint defsWithUnderscore] def IsCusco (F : X → Set Y) : Prop :=
  IsUsco F ∧ ∀ x : X, Convex ℝ (F x)

/-- Definitional unfolding of `IsCusco`. -/
theorem isCusco_def (F : X → Set Y) :
    IsCusco F = (IsUsco F ∧ ∀ x : X, Convex ℝ (F x)) := by rfl

@[simp, grind =]
theorem isCusco_iff {F : X → Set Y} :
    IsCusco F ↔ IsUsco F ∧ ∀ x : X, Convex ℝ (F x) := by rfl

/-- Every cusco multifunction is USCO. -/
theorem IsCusco.isUsco {F : X → Set Y} (hF : IsCusco F) :
    IsUsco F :=
  (isCusco_iff.mp hF).1

/-- Every value `F x` of a cusco multifunction is convex. -/
theorem IsCusco.convex {F : X → Set Y} (hF : IsCusco F) (x : X) :
    Convex ℝ (F x) :=
  (isCusco_iff.mp hF).2 x

/-- A multifunction `F : X → Set Y` is minimal cusco if it is minimal with respect to pointwise
inclusion among all cusco multifunctions from `X` to `Y`. -/
@[nolint defsWithUnderscore] def IsMinimalCusco (F : X → Set Y) : Prop :=
  IsCusco F ∧ ∀ ⦃G : X → Set Y⦄, IsCusco G → (∀ x, G x ⊆ F x) → G = F

/-- Definitional unfolding of `IsMinimalCusco`. -/
theorem isMinimalCusco_def (F : X → Set Y) :
    IsMinimalCusco F = (IsCusco F ∧ ∀ ⦃G : X → Set Y⦄, IsCusco G → (∀ x, G x ⊆ F x) → G = F) := by
  rfl

@[simp, grind =]
theorem isMinimalCusco_iff {F : X → Set Y} :
    IsMinimalCusco F ↔ IsCusco F ∧ ∀ ⦃G : X → Set Y⦄, IsCusco G → (∀ x, G x ⊆ F x) → G = F := by rfl

/-- Every minimal cusco multifunction is cusco. -/
theorem IsMinimalCusco.isCusco {F : X → Set Y} (hF : IsMinimalCusco F) :
    IsCusco F :=
  (isMinimalCusco_iff.mp hF).1

/-- Every minimal cusco multifunction is USCO. -/
theorem IsMinimalCusco.isUsco {F : X → Set Y} (hF : IsMinimalCusco F) :
    IsUsco F :=
  hF.isCusco.isUsco

/-- Every value `F x` of a minimal cusco multifunction is convex. -/
theorem IsMinimalCusco.convex {F : X → Set Y} (hF : IsMinimalCusco F) (x : X) :
    Convex ℝ (F x) :=
  hF.isCusco.convex x

/-- Any cusco multifunction pointwise contained in a minimal cusco multifunction equals it. -/
theorem IsMinimalCusco.eq_of_le {F G : X → Set Y} (hF : IsMinimalCusco F)
    (hG : IsCusco G) (hle : ∀ x, G x ⊆ F x) :
    G = F :=
  (isMinimalCusco_iff.mp hF).2 hG hle

end CuscoDefs

/-! ### The space `MC(X, Y)` of minimal cusco maps -/

section MinimalCuscoSpace

/-- The subset `MC(X, Y)` of `K(Y)^X` consisting of all minimal cusco multifunctions. -/
def minimalCuscoSet (X Y : Type*) [TopologicalSpace X] [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] : Set (CompactMapSpace X Y) :=
  {F | IsMinimalCusco (fun x ↦ (compactAt F x : Set Y))}

theorem minimalCuscoSet_def (X Y : Type*) [TopologicalSpace X] [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] :
    minimalCuscoSet X Y = {F | IsMinimalCusco (fun x ↦ (compactAt F x : Set Y))} := by rfl

@[simp, grind =]
theorem mem_minimalCuscoSet {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] {F : CompactMapSpace X Y} :
    F ∈ minimalCuscoSet X Y ↔ IsMinimalCusco (fun x ↦ (compactAt F x : Set Y)) := by rfl

/-- The space `MC(X, Y)` of minimal cusco maps from `X` to `Y`, equipped with the subspace
uniformity `U_uc` and subspace topology `τ_uc` inherited from `CompactMapSpace X Y`. -/
@[ext]
structure MinimalCuscoSpace (X Y : Type*) [TopologicalSpace X] [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] where
  /-- The underlying point of `CompactMapSpace X Y`. -/
  toCompactMap : CompactMapSpace X Y
  /-- Proof that the underlying multifunction is minimal cusco. -/
  isMinimalCusco' : IsMinimalCusco (fun x ↦ (compactAt toCompactMap x : Set Y))

instance instFunLikeMinimalCuscoSpace {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y]
    [Module ℝ Y] [TopologicalSpace Y] :
    FunLike (MinimalCuscoSpace X Y) X (Set Y) where
  coe F x := (compactAt F.toCompactMap x : Set Y)
  coe_injective F G h := by
    ext1
    apply CompactMapSpace.ext
    intro x
    exact congrFun h x

theorem MinimalCuscoSpace.coe_apply {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y]
    [Module ℝ Y] [TopologicalSpace Y] (F : MinimalCuscoSpace X Y) (x : X) :
    F x = (compactAt F.toCompactMap x : Set Y) := by rfl

@[simp]
theorem MinimalCuscoSpace.coe_compactAt_toCompactMap {X Y : Type*} [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (F : MinimalCuscoSpace X Y) (x : X) :
    (Papers.arxiv_2408_07409.compactAt F.toCompactMap x : Set Y) = F x := by rfl

/-- View the value of `F : MinimalCuscoSpace X Y` at `x : X` as a `NonemptyCompacts Y`. -/
def MinimalCuscoSpace.compactAt {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y]
    [Module ℝ Y] [TopologicalSpace Y] (F : MinimalCuscoSpace X Y) (x : X) : NonemptyCompacts Y :=
  Papers.arxiv_2408_07409.compactAt F.toCompactMap x

@[simp]
theorem MinimalCuscoSpace.coe_compactAt {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y]
    [Module ℝ Y] [TopologicalSpace Y] (F : MinimalCuscoSpace X Y) (x : X) :
    (F.compactAt x : Set Y) = F x := by rfl

theorem MinimalCuscoSpace.isMinimalCusco {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y]
    [Module ℝ Y] [TopologicalSpace Y] (F : MinimalCuscoSpace X Y) :
    IsMinimalCusco (F : X → Set Y) :=
  F.isMinimalCusco'

theorem MinimalCuscoSpace.isCusco {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y]
    [Module ℝ Y] [TopologicalSpace Y] (F : MinimalCuscoSpace X Y) :
    IsCusco (F : X → Set Y) :=
  F.isMinimalCusco.isCusco

theorem MinimalCuscoSpace.isUsco {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y]
    [Module ℝ Y] [TopologicalSpace Y] (F : MinimalCuscoSpace X Y) :
    IsUsco (F : X → Set Y) :=
  F.isMinimalCusco.isUsco

theorem MinimalCuscoSpace.convex {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y]
    [Module ℝ Y] [TopologicalSpace Y] (F : MinimalCuscoSpace X Y) (x : X) :
    Convex ℝ (F x) :=
  F.isMinimalCusco.convex x

theorem MinimalCuscoSpace.nonempty {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y]
    [Module ℝ Y] [TopologicalSpace Y] (F : MinimalCuscoSpace X Y) (x : X) :
    (F x).Nonempty :=
  (F.compactAt x).nonempty

theorem MinimalCuscoSpace.isCompact {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y]
    [Module ℝ Y] [TopologicalSpace Y] (F : MinimalCuscoSpace X Y) (x : X) :
    IsCompact (F x) :=
  (F.compactAt x).isCompact

/-- Build an element of `MinimalCuscoSpace X Y` from a minimal cusco multifunction `F : X → Set Y`.
-/
def MinimalCuscoSpace.ofMinimalCusco {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y]
    [Module ℝ Y] [TopologicalSpace Y] (F : X → Set Y) (hF : IsMinimalCusco F) :
    MinimalCuscoSpace X Y where
  toCompactMap := ofCompactMap fun x ↦ ⟨⟨F x, hF.isUsco.isCompact x⟩, hF.isUsco.nonempty x⟩
  isMinimalCusco' := by
    have heq : (fun x ↦ (Papers.arxiv_2408_07409.compactAt (ofCompactMap fun z ↦
        (⟨⟨F z, hF.isUsco.isCompact z⟩, hF.isUsco.nonempty z⟩ : NonemptyCompacts Y)) x :
        Set Y)) = F := by
      funext x
      simp only [compactAt_ofCompactMap]
      rfl
    rw [heq]
    exact hF

@[simp]
theorem MinimalCuscoSpace.ofMinimalCusco_apply {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y]
    [Module ℝ Y] [TopologicalSpace Y] (F : X → Set Y) (hF : IsMinimalCusco F) (x : X) :
    MinimalCuscoSpace.ofMinimalCusco F hF x = F x := by
  change (Papers.arxiv_2408_07409.compactAt (ofCompactMap fun z ↦
    (⟨⟨F z, hF.isUsco.isCompact z⟩, hF.isUsco.nonempty z⟩ : NonemptyCompacts Y)) x :
    Set Y) = F x
  simp only [compactAt_ofCompactMap]
  rfl

instance MinimalCuscoSpace.instUniformSpace {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y]
    [Module ℝ Y] [UniformSpace Y] :
    UniformSpace (MinimalCuscoSpace X Y) :=
  UniformSpace.comap MinimalCuscoSpace.toCompactMap inferInstance

theorem MinimalCuscoSpace.isUniformEmbedding_toCompactMap {X Y : Type*}
    [TopologicalSpace X] [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y] :
    IsUniformEmbedding
      (MinimalCuscoSpace.toCompactMap : MinimalCuscoSpace X Y → CompactMapSpace X Y) where
  injective _ _ h := by
    ext1
    exact h
  comap_uniformity := rfl

@[fun_prop]
theorem MinimalCuscoSpace.isEmbedding_toCompactMap {X Y : Type*}
    [TopologicalSpace X] [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y] :
    IsEmbedding (MinimalCuscoSpace.toCompactMap : MinimalCuscoSpace X Y → CompactMapSpace X Y) :=
  MinimalCuscoSpace.isUniformEmbedding_toCompactMap.isEmbedding

@[fun_prop]
theorem MinimalCuscoSpace.continuous_toCompactMap {X Y : Type*}
    [TopologicalSpace X] [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y] :
    Continuous (MinimalCuscoSpace.toCompactMap : MinimalCuscoSpace X Y → CompactMapSpace X Y) :=
  MinimalCuscoSpace.isEmbedding_toCompactMap.continuous

theorem MinimalCuscoSpace.range_toCompactMap (X Y : Type*)
    [TopologicalSpace X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] :
    Set.range (MinimalCuscoSpace.toCompactMap : MinimalCuscoSpace X Y → CompactMapSpace X Y) =
      minimalCuscoSet X Y := by
  ext F
  constructor
  · rintro ⟨M, rfl⟩
    exact M.isMinimalCusco'
  · intro hF
    exact ⟨⟨F, hF⟩, rfl⟩

instance MinimalCuscoSpace.instT2Space {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y]
    [Module ℝ Y] [UniformSpace Y] [T2Space Y] : T2Space (MinimalCuscoSpace X Y) :=
  let _ := t2Space_compactMapSpace X Y
  MinimalCuscoSpace.isEmbedding_toCompactMap.t2Space

/-- Basic `τ_uc`-neighborhood `W_MC(F, K, ε)` inside `MC(X, Y)`. -/
def MinimalCuscoSpace.ball {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y] [Module ℝ Y]
    [PseudoMetricSpace Y] (F : MinimalCuscoSpace X Y) (K : Set X) (ε : ℝ) :
    Set (MinimalCuscoSpace X Y) :=
  {G | ∀ x ∈ K, Metric.hausdorffDist (F x) (G x) < ε}

theorem MinimalCuscoSpace.ball_def {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y]
    [Module ℝ Y] [PseudoMetricSpace Y] (F : MinimalCuscoSpace X Y) (K : Set X) (ε : ℝ) :
    F.ball K ε = {G | ∀ x ∈ K, Metric.hausdorffDist (F x) (G x) < ε} := by rfl

@[simp, grind =]
theorem MinimalCuscoSpace.mem_ball {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y]
    [Module ℝ Y] [PseudoMetricSpace Y] {F G : MinimalCuscoSpace X Y} {K : Set X} {ε : ℝ} :
    G ∈ F.ball K ε ↔ ∀ x ∈ K, Metric.hausdorffDist (F x) (G x) < ε := by rfl

@[simp]
theorem MinimalCuscoSpace.preimage_compactConvergenceBall {X Y : Type*}
    [TopologicalSpace X] [AddCommGroup Y] [Module ℝ Y] [PseudoMetricSpace Y]
    (F : MinimalCuscoSpace X Y) (K : Set X) (ε : ℝ) :
    MinimalCuscoSpace.toCompactMap ⁻¹' compactConvergenceBall F.toCompactMap K ε = F.ball K ε := by
  ext G
  simp only [mem_preimage, mem_compactConvergenceBall, MinimalCuscoSpace.coe_compactAt_toCompactMap,
    MinimalCuscoSpace.mem_ball]

/-- The uniformity of `MC(X, Y)` has a basis consisting of `{p | ∀ x ∈ K, H_d(p.1 x, p.2 x) < ε}`
for compact `K ⊆ X` and `ε > 0`. -/
theorem MinimalCuscoSpace.hasBasis_uniformity {X Y : Type*}
    [TopologicalSpace X] [AddCommGroup Y] [Module ℝ Y] [PseudoMetricSpace Y] :
    (𝓤 (MinimalCuscoSpace X Y)).HasBasis (fun Kε : Set X × ℝ ↦ IsCompact Kε.1 ∧ 0 < Kε.2)
      (fun Kε ↦ {p : MinimalCuscoSpace X Y × MinimalCuscoSpace X Y |
        ∀ x ∈ Kε.1, Metric.hausdorffDist (p.1 x) (p.2 x) < Kε.2}) := by
  rw [← MinimalCuscoSpace.isUniformEmbedding_toCompactMap.comap_uniformity]
  refine ((hasBasis_uniformity_compactMapSpace X Y).comap _).congr
    (fun _ ↦ Iff.rfl) fun Kε _ ↦ ?_
  ext ⟨F, G⟩
  simp only [mem_preimage, mem_compactConvergenceEntourage,
    MinimalCuscoSpace.coe_compactAt_toCompactMap, mem_ofPred_eq]

/-- The neighborhood filter `𝓝 F` in `MC(X, Y)` has a basis consisting of `W(F, K, ε)` for
compact `K ⊆ X` and `ε > 0`. -/
theorem MinimalCuscoSpace.hasBasis_nhds {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y]
    [Module ℝ Y] [PseudoMetricSpace Y] (F : MinimalCuscoSpace X Y) :
    (𝓝 F).HasBasis (fun Kε : Set X × ℝ ↦ IsCompact Kε.1 ∧ 0 < Kε.2)
      (fun Kε ↦ F.ball Kε.1 Kε.2) := by
  rw [MinimalCuscoSpace.isEmbedding_toCompactMap.nhds_eq_comap]
  exact ((hasBasis_nhds_compactMapSpace F.toCompactMap).comap _).congr
    (fun _ ↦ Iff.rfl) fun Kε _ ↦ MinimalCuscoSpace.preimage_compactConvergenceBall F Kε.1 Kε.2

/-- The constant minimal cusco multifunction `c_a(x) = {a}` inside `MC(X, Y)`. -/
def constMinimalCusco (X : Type*) {Y : Type*} [TopologicalSpace X] [AddCommGroup Y]
    [Module ℝ Y] [TopologicalSpace Y] (a : Y) : MinimalCuscoSpace X Y :=
  MinimalCuscoSpace.ofMinimalCusco (fun _ : X ↦ ({a} : Set Y)) <| by
    have heq : (constMinimalUsco X a : X → Set Y) = fun _ : X ↦ ({a} : Set Y) :=
      funext fun x ↦ constMinimalUsco_apply X a x
    rw [isMinimalCusco_iff, ← heq]
    refine ⟨isCusco_iff.mpr ⟨(constMinimalUsco X a).isUsco, fun x ↦ ?_⟩, ?_⟩
    · rw [constMinimalUsco_apply]
      exact convex_singleton a
    · intro G hG hle
      exact (constMinimalUsco X a).isMinimalUsco.eq_of_le hG.isUsco
        fun x ↦ (constMinimalUsco_apply X a x).symm ▸ hle x

@[simp]
theorem constMinimalCusco_apply (X : Type*) {Y : Type*} [TopologicalSpace X] [AddCommGroup Y]
    [Module ℝ Y] [TopologicalSpace Y] (a : Y) (x : X) :
    constMinimalCusco X a x = {a} :=
  MinimalCuscoSpace.ofMinimalCusco_apply _ _ x

/-- On a nonempty space `X`, the constant-map embedding `a ↦ c_a` from `Y` into `MC(X, Y)` is a
uniform embedding. -/
theorem isUniformEmbedding_constMinimalCusco (X : Type*) {Y : Type*} [Nonempty X]
    [TopologicalSpace X] [AddCommGroup Y] [Module ℝ Y] [MetricSpace Y] :
    IsUniformEmbedding (constMinimalCusco X : Y → MinimalCuscoSpace X Y) := by
  refine ⟨⟨le_antisymm ?_ ?_⟩, fun a b hab ↦ ?_⟩
  · rw [(MinimalCuscoSpace.hasBasis_uniformity.comap _).le_basis_iff Metric.uniformity_basis_dist]
    intro ε hε
    let x₀ : X := Classical.arbitrary X
    refine ⟨({x₀}, ε), ⟨isCompact_singleton, hε⟩, fun ⟨a, b⟩ hab ↦ ?_⟩
    have hx := hab x₀ (mem_singleton x₀)
    simpa [constMinimalCusco_apply] using hx
  · rw [Metric.uniformity_basis_dist.le_basis_iff (MinimalCuscoSpace.hasBasis_uniformity.comap _)]
    intro ⟨K, ε⟩ ⟨_, hε⟩
    exact ⟨ε, hε, fun ⟨a, b⟩ hab x _ ↦ by
      simpa [constMinimalCusco_apply] using hab⟩
  · have := congrArg (fun M ↦ M (Classical.arbitrary X)) hab
    simpa [constMinimalCusco_apply] using this

/-- On a discrete space `X`, every minimal cusco map into a real TVS `Y` is single-valued. -/
theorem MinimalCuscoSpace.eq_singleton_of_discreteTopology {X Y : Type*}
    [TopologicalSpace X] [DiscreteTopology X] [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] (F : MinimalCuscoSpace X Y) (x : X) :
    ∃ y : Y, F x = {y} := by
  classical
  obtain ⟨y, hy⟩ := F.nonempty x
  let G : X → Set Y := fun z ↦ if z = x then {y} else F z
  have hGle : ∀ z, G z ⊆ F z := fun z ↦ by
    by_cases hzx : z = x
    · subst hzx
      simp [G, singleton_subset_iff.mpr hy]
    · simp [G, hzx]
  have hG_cusco : IsCusco G := by
    refine isCusco_iff.mpr ⟨isUsco_iff.mpr ⟨upperHemicontinuous_iff_exists_isOpen.mpr
        fun z V _ hGV ↦ ⟨{z}, isOpen_discrete {z}, mem_singleton z,
          iUnion₂_subset fun z' hz' ↦ (mem_singleton_iff.mp hz') ▸ hGV⟩,
      fun z ↦ ?_⟩, fun z ↦ ?_⟩
    · by_cases hzx : z = x
      · simp [G, hzx]
      · simp [G, hzx, F.nonempty z, F.isCompact z]
    · by_cases hzx : z = x
      · simp [G, hzx, convex_singleton y]
      · simp [G, hzx, F.convex z]
  have hGF : G = F := F.isMinimalCusco.eq_of_le hG_cusco hGle
  refine ⟨y, ?_⟩
  have hx := congrFun hGF x
  simpa [G] using hx.symm

/-- On a discrete space `X`, every single-valued function `f : X → Y` induces a minimal cusco map
`x ↦ {f x}`. -/
def MinimalCuscoSpace.ofFunDiscrete {X Y : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (f : X → Y) : MinimalCuscoSpace X Y :=
  MinimalCuscoSpace.ofMinimalCusco (fun x ↦ ({f x} : Set Y)) <| by
    have heq : (MinimalUscoSpace.ofFunDiscrete f : X → Set Y) = fun x ↦ ({f x} : Set Y) :=
      funext fun x ↦ MinimalUscoSpace.ofFunDiscrete_apply f x
    rw [isMinimalCusco_iff, ← heq]
    refine ⟨isCusco_iff.mpr ⟨(MinimalUscoSpace.ofFunDiscrete f).isUsco, fun x ↦ ?_⟩, ?_⟩
    · rw [MinimalUscoSpace.ofFunDiscrete_apply]
      exact convex_singleton (f x)
    · intro G hG hle
      exact (MinimalUscoSpace.ofFunDiscrete f).isMinimalUsco.eq_of_le hG.isUsco
        fun x ↦ (MinimalUscoSpace.ofFunDiscrete_apply f x).symm ▸ hle x

@[simp]
theorem MinimalCuscoSpace.ofFunDiscrete_apply {X Y : Type*} [TopologicalSpace X]
    [DiscreteTopology X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (f : X → Y) (x : X) :
    MinimalCuscoSpace.ofFunDiscrete f x = {f x} :=
  MinimalCuscoSpace.ofMinimalCusco_apply _ _ x

private lemma isUniformInducing_eval_compactMap_discrete {X Y : Type*} [TopologicalSpace X]
    [DiscreteTopology X] [UniformSpace Y] :
    IsUniformInducing (fun F : CompactMapSpace X Y ↦ fun x ↦ compactAt F x) := by
  have hS : ({K : Set X | IsCompact K}) = {K : Set X | K.Finite} := by
    ext K
    exact ⟨IsCompact.finite_of_discrete, Set.Finite.isCompact⟩
  have heq : (fun F : CompactMapSpace X Y ↦ fun x ↦ compactAt F x) =
      (UniformOnFun.toFun {K : Set X | IsCompact K} :
        CompactMapSpace X Y → (X → NonemptyCompacts Y)) := by
    funext F x
    exact compactAt_def F x
  rw [heq, hS]
  exact (UniformOnFun.isUniformEmbedding_toFun_finite X (NonemptyCompacts Y)).isUniformInducing

/-- When `X` is discrete and `Y` is a uniform real TVS, `MC(X, Y)` is uniformly isomorphic to the
Tychonoff product `X → Y`. -/
noncomputable def discreteCuscoUniformEquiv (X Y : Type*) [TopologicalSpace X] [DiscreteTopology X]
    [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y] :
    MinimalCuscoSpace X Y ≃ᵤ (X → Y) where
  toFun F x := (F.nonempty x).choose
  invFun f := MinimalCuscoSpace.ofFunDiscrete f
  left_inv F := by
    refine DFunLike.ext _ _ fun x ↦ ?_
    obtain ⟨y₀, hy₀⟩ := F.eq_singleton_of_discreteTopology x
    have hch : (F.nonempty x).choose = y₀ :=
      mem_singleton_iff.mp (hy₀ ▸ (F.nonempty x).choose_spec)
    dsimp only
    rw [MinimalCuscoSpace.ofFunDiscrete_apply, hch]
    exact hy₀.symm
  right_inv f := by
    ext x
    dsimp only
    exact mem_singleton_iff.mp
      (MinimalCuscoSpace.ofFunDiscrete_apply f x ▸
        ((MinimalCuscoSpace.ofFunDiscrete f).nonempty x).choose_spec)
  uniformContinuous_toFun := by
    have hpi : IsUniformInducing (fun (f : X → Y) (x : X) ↦ ({f x} : NonemptyCompacts Y)) := by
      rw [isUniformInducing_iff_uniformSpace, Pi.uniformSpace_eq, Pi.uniformSpace_eq,
        UniformSpace.comap_iInf]
      refine iInf_congr fun x ↦ ?_
      rw [← UniformSpace.comap_comap]
      change UniformSpace.comap (({·} : Y → NonemptyCompacts Y) ∘
          (Function.eval x : (X → Y) → Y)) NonemptyCompacts.uniformSpace =
        UniformSpace.comap (Function.eval x : (X → Y) → Y) inferInstance
      rw [UniformSpace.comap_comap,
        NonemptyCompacts.isUniformEmbedding_singleton.isUniformInducing.comap_uniformSpace]
    have hcomp : IsUniformInducing
        (fun (F : MinimalCuscoSpace X Y) (x : X) ↦ F.compactAt x) :=
      isUniformInducing_eval_compactMap_discrete.comp
        MinimalCuscoSpace.isUniformEmbedding_toCompactMap.isUniformInducing
    have heq : (fun (F : MinimalCuscoSpace X Y) (x : X) ↦
          ({(F.nonempty x).choose} : NonemptyCompacts Y)) =
        fun F x ↦ F.compactAt x := by
      funext F x
      apply SetLike.coe_injective
      obtain ⟨y₀, hy₀⟩ := F.eq_singleton_of_discreteTopology x
      have hch : (F.nonempty x).choose = y₀ :=
        mem_singleton_iff.mp (hy₀ ▸ (F.nonempty x).choose_spec)
      rw [NonemptyCompacts.coe_singleton, MinimalCuscoSpace.coe_compactAt, hch]
      exact hy₀.symm
    rw [hpi.uniformContinuous_iff]
    change UniformContinuous (fun (F : MinimalCuscoSpace X Y) (x : X) ↦
      ({(F.nonempty x).choose} : NonemptyCompacts Y))
    rw [heq]
    exact hcomp.uniformContinuous
  uniformContinuous_invFun := by
    have hcomp : IsUniformInducing
        (fun (F : MinimalCuscoSpace X Y) (x : X) ↦ F.compactAt x) :=
      isUniformInducing_eval_compactMap_discrete.comp
        MinimalCuscoSpace.isUniformEmbedding_toCompactMap.isUniformInducing
    have heq : (fun (f : X → Y) (x : X) ↦ (MinimalCuscoSpace.ofFunDiscrete f).compactAt x) =
        fun f x ↦ ({f x} : NonemptyCompacts Y) := by
      funext f x
      apply SetLike.coe_injective
      simp
    rw [hcomp.uniformContinuous_iff]
    change UniformContinuous fun f ↦ (MinimalCuscoSpace.ofFunDiscrete f).compactAt
    rw [heq]
    exact Pi.uniformContinuous_postcomp
      NonemptyCompacts.isUniformEmbedding_singleton.uniformContinuous

@[simp]
theorem discreteCuscoUniformEquiv_apply {X Y : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y]
    (F : MinimalCuscoSpace X Y) (x : X) :
    ({discreteCuscoUniformEquiv X Y F x} : Set Y) = F x := by
  obtain ⟨y₀, hy₀⟩ := F.eq_singleton_of_discreteTopology x
  have hch : (F.nonempty x).choose = y₀ :=
    mem_singleton_iff.mp (hy₀ ▸ (F.nonempty x).choose_spec)
  change ({(F.nonempty x).choose} : Set Y) = F x
  rw [hch]
  exact hy₀.symm

@[simp]
theorem discreteCuscoUniformEquiv_symm_apply {X Y : Type*} [TopologicalSpace X]
    [DiscreteTopology X] [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y]
    (f : X → Y) (x : X) :
    (discreteCuscoUniformEquiv X Y).symm f x = {f x} :=
  MinimalCuscoSpace.ofFunDiscrete_apply f x

end MinimalCuscoSpace

/-! ### Canonical two-point minimal cusco maps `G_U^{a,b}` (Holá--Holý--Novotný 2023, Theorem 2) -/

section TwoPointCusco

private lemma closedConvexHull_singleton {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] [T1Space Y] (a : Y) :
    closedConvexHull ℝ ({a} : Set Y) = {a} :=
  Subset.antisymm (closedConvexHull_min Subset.rfl (convex_singleton a) isClosed_singleton)
    subset_closedConvexHull

private lemma isCompact_segment_tvs {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] (a b : Y) :
    IsCompact (segment ℝ a b) := by
  have himg : segment ℝ a b = (fun t : ℝ ↦ (1 - t) • a + t • b) '' Set.Icc (0 : ℝ) 1 := by
    ext z
    simp only [segment_eq_image, mem_image, mem_Icc]
  rw [himg]
  exact isCompact_Icc.image (by fun_prop)

private lemma closedConvexHull_pair_eq_segment {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] [T2Space Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] (a b : Y) :
    closedConvexHull ℝ ({a, b} : Set Y) = segment ℝ a b := by
  rw [closedConvexHull_eq_closure_convexHull, convexHull_pair]
  exact (isCompact_segment_tvs a b).isClosed.closure_eq

/-- The canonical two-point cusco multifunction `G_U^{a,b}(x) = clco(F_U^{a,b}(x))` associated to
an open subset `U ⊆ X` and points `a, b ∈ Y`. -/
noncomputable def twoPointMinimalCusco {X Y : Type*} [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (U : Set X) (a b : Y) (x : X) : Set Y :=
  closedConvexHull ℝ (twoPointMinimalUsco U a b x)

theorem twoPointMinimalCusco_def {X Y : Type*} [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (U : Set X) (a b : Y) :
    twoPointMinimalCusco U a b = fun x ↦ closedConvexHull ℝ (twoPointMinimalUsco U a b x) := by
  rfl

@[simp]
theorem twoPointMinimalCusco_apply {X Y : Type*} [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (U : Set X) (a b : Y) (x : X) :
    twoPointMinimalCusco U a b x = closedConvexHull ℝ (twoPointMinimalUsco U a b x) := by
  rfl

/-- At interior points `x ∈ U` of an open set `U`, `G_U^{a,b}(x) = {a}`. -/
theorem twoPointMinimalCusco_of_mem {X Y : Type*} [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [T1Space Y]
    {U : Set X} (a b : Y) (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    twoPointMinimalCusco U a b x = {a} := by
  rw [twoPointMinimalCusco_apply, twoPointMinimalUsco_of_mem a b hU hx, closedConvexHull_singleton]

/-- Outside `closure U`, `G_U^{a,b}(x) = {b}`. -/
theorem twoPointMinimalCusco_of_notMem_closure {X Y : Type*} [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [T1Space Y]
    {U : Set X} (a b : Y) {x : X} (hx : x ∉ closure U) :
    twoPointMinimalCusco U a b x = {b} := by
  rw [twoPointMinimalCusco_apply, twoPointMinimalUsco_of_notMem_closure a b hx,
    closedConvexHull_singleton]

/-- At boundary points `x ∈ closure U ∩ closure (closure U)ᶜ`, `G_U^{a,b}(x)` equals the closed
line segment `segment ℝ a b`. -/
theorem twoPointMinimalCusco_of_mem_closure_and_closure_compl {X Y : Type*} [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [T2Space Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]
    {U : Set X} (a b : Y) (hU : IsOpen U)
    {x : X} (hx₁ : x ∈ closure U) (hx₂ : x ∈ closure (closure U)ᶜ) :
    twoPointMinimalCusco U a b x = segment ℝ a b := by
  rw [twoPointMinimalCusco_apply,
    twoPointMinimalUsco_of_mem_closure_and_closure_compl a b hU hx₁ hx₂,
    closedConvexHull_pair_eq_segment]

@[simp]
theorem twoPointMinimalCusco_same {X Y : Type*} [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [T1Space Y]
    {U : Set X} (hU : IsOpen U) (a : Y) :
    twoPointMinimalCusco U a a = fun _ ↦ {a} := by
  ext x y
  simp [twoPointMinimalCusco_apply, twoPointMinimalUsco_same hU a, closedConvexHull_singleton]

/-- Every value `G_U^{a,b}(x)` is `{a}`, `{b}`, or `segment ℝ a b` (Holá--Holý--Novotný 2023).
-/
theorem twoPointMinimalCusco_trichotomy {X Y : Type*} [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [T2Space Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]
    {U : Set X} (hU : IsOpen U) (a b : Y) (x : X) :
    twoPointMinimalCusco U a b x = {a} ∨
      twoPointMinimalCusco U a b x = {b} ∨
      twoPointMinimalCusco U a b x = segment ℝ a b := by
  have husco := isMinimalUsco_twoPointMinimalUsco hU a b
  have hsub := twoPointMinimalUsco_subset_pair U a b x
  obtain ⟨y, hy⟩ := husco.isUsco.nonempty x
  by_cases ha : a ∈ twoPointMinimalUsco U a b x
  · by_cases hb : b ∈ twoPointMinimalUsco U a b x
    · have heq : twoPointMinimalUsco U a b x = {a, b} :=
        Subset.antisymm hsub (pair_subset_iff.mpr ⟨ha, hb⟩)
      exact Or.inr (Or.inr
        (by rw [twoPointMinimalCusco_apply, heq, closedConvexHull_pair_eq_segment]))
    · have heq : twoPointMinimalUsco U a b x = {a} := by
        refine Subset.antisymm (fun z hz ↦ ?_) (singleton_subset_iff.mpr ha)
        rcases hsub hz with hza | hzb
        · exact hza
        · exact (hb (hzb ▸ hz)).elim
      exact Or.inl (by rw [twoPointMinimalCusco_apply, heq, closedConvexHull_singleton])
  · have hb : b ∈ twoPointMinimalUsco U a b x := by
      rcases hsub hy with hya | hyb
      · exact (ha (hya ▸ hy)).elim
      · exact hyb ▸ hy
    have heq : twoPointMinimalUsco U a b x = {b} := by
      refine Subset.antisymm (fun z hz ↦ ?_) (singleton_subset_iff.mpr hb)
      rcases hsub hz with hza | hzb
      · exact (ha (hza ▸ hz)).elim
      · exact hzb
    exact Or.inr (Or.inl (by rw [twoPointMinimalCusco_apply, heq, closedConvexHull_singleton]))

/-- For every open set `U ⊆ X` and points `a, b` in a Hausdorff real TVS `Y`,
`twoPointMinimalCusco U a b` is a minimal cusco multifunction (Holá--Holý--Novotný 2023,
Theorem 2). -/
theorem isMinimalCusco_twoPointMinimalCusco {X Y : Type*} [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [T2Space Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]
    {U : Set X} (hU : IsOpen U) (a b : Y) :
    IsMinimalCusco (twoPointMinimalCusco U a b) := by
  have hF_min := isMinimalUsco_twoPointMinimalUsco hU a b
  have hsub_seg : ∀ x : X, twoPointMinimalCusco U a b x ⊆ segment ℝ a b := fun x ↦ by
    rw [twoPointMinimalCusco_apply, ← closedConvexHull_pair_eq_segment]
    exact (closedConvexHull ℝ).monotone (twoPointMinimalUsco_subset_pair U a b x)
  have hcusco : IsCusco (twoPointMinimalCusco U a b) := by
    refine isCusco_iff.mpr ⟨isUsco_iff.mpr ⟨upperHemicontinuous_iff_exists_isOpen.mpr
        fun x V hV hGV ↦ ?_, fun x ↦ ?_⟩, fun x ↦ convex_closedConvexHull⟩
    · by_cases hxcl_compl : x ∈ closure (closure U)ᶜ
      · by_cases hxcl : x ∈ closure U
        · have hsegV : segment ℝ a b ⊆ V := by
            rwa [twoPointMinimalCusco_of_mem_closure_and_closure_compl a b hU hxcl hxcl_compl] at
              hGV
          exact ⟨Set.univ, isOpen_univ, trivial,
            iUnion₂_subset fun x' _ ↦ (hsub_seg x').trans hsegV⟩
        · refine ⟨(closure U)ᶜ, isClosed_closure.isOpen_compl, hxcl,
            iUnion₂_subset fun x' hx' ↦ ?_⟩
          rw [twoPointMinimalCusco_of_notMem_closure a b hx']
          rwa [twoPointMinimalCusco_of_notMem_closure a b hxcl] at hGV
      · let O : Set X := (closure (closure U)ᶜ)ᶜ
        have hO_open : IsOpen O := isClosed_closure.isOpen_compl
        have hO_sub_cl : O ⊆ closure U := fun z hz ↦ by_contra fun hzcl ↦ hz (subset_closure hzcl)
        have hG_O : ∀ x' ∈ O, twoPointMinimalCusco U a b x' = {a} := fun x' hx' ↦ by
          have heqU : twoPointMinimalUsco U a b x' = {a} := by
            refine Subset.antisymm (fun y hy ↦ ?_)
              (singleton_subset_iff.mpr
                (mem_twoPointMinimalUsco_left_of_mem_closure a b hU (hO_sub_cl hx')))
            by_contra hya
            have hnhds : O ×ˢ ({a} : Set Y)ᶜ ∈ 𝓝 (x', y) :=
              prod_mem_nhds (hO_open.mem_nhds hx') (isClosed_singleton.isOpen_compl.mem_nhds hya)
            rw [twoPointMinimalUsco_def, mem_graphClosureOn, mem_closure_iff_nhds] at hy
            obtain ⟨⟨z, w⟩, ⟨hzO, hza⟩, hp⟩ := hy _ hnhds
            rw [mem_partialGraph] at hp
            rcases hp with ⟨hzF, hfz⟩
            have hzU : z ∈ U := by
              have hcl := hO_sub_cl hzO
              by_contra hznotU
              exact hzF (hU.frontier_eq.symm ▸ ⟨hcl, hznotU⟩)
            exact hza (hfz.symm.trans (twoPointDenseFun_of_mem a b (x := ⟨z, hzF⟩) hzU))
          rw [twoPointMinimalCusco_apply, heqU, closedConvexHull_singleton]
        refine ⟨O, hO_open, hxcl_compl, iUnion₂_subset fun x' hx' ↦ ?_⟩
        rw [hG_O x' hx']
        rwa [hG_O x hxcl_compl] at hGV
    · rcases twoPointMinimalCusco_trichotomy hU a b x with h | h | h <;> rw [h]
      · exact ⟨singleton_nonempty a, isCompact_singleton⟩
      · exact ⟨singleton_nonempty b, isCompact_singleton⟩
      · exact ⟨⟨a, left_mem_segment ℝ a b⟩, isCompact_segment_tvs a b⟩
  rw [isMinimalCusco_iff]
  refine ⟨hcusco, fun H hH hle ↦ ?_⟩
  obtain ⟨M, hM_min, hMH⟩ := hH.isUsco.exists_minimalUsco_le
  have hMG : ∀ x, M x ⊆ twoPointMinimalCusco U a b x := fun x ↦ (hMH x).trans (hle x)
  have hp_sub : partialGraph (frontier U)ᶜ (twoPointDenseFun U a b) ⊆ multifunGraph M := by
    rintro ⟨z, y⟩ hp
    rw [mem_partialGraph] at hp
    rcases hp with ⟨hzF, hfy⟩
    rw [mem_multifunGraph, ← hfy]
    by_cases hzU : z ∈ U
    · rw [twoPointDenseFun_of_mem a b (x := ⟨z, hzF⟩) hzU]
      obtain ⟨w, hw⟩ := hM_min.isUsco.nonempty z
      have hwa : w = a := mem_singleton_iff.mp
        ((twoPointMinimalCusco_of_mem a b hU hzU) ▸ hMG z hw)
      exact hwa ▸ hw
    · have hzcl : z ∉ closure U := fun hcl ↦ hzF (hU.frontier_eq.symm ▸ ⟨hcl, hzU⟩)
      rw [twoPointDenseFun_of_notMem a b (x := ⟨z, hzF⟩) hzU]
      obtain ⟨w, hw⟩ := hM_min.isUsco.nonempty z
      have hwb : w = b := mem_singleton_iff.mp
        ((twoPointMinimalCusco_of_notMem_closure a b hzcl) ▸ hMG z hw)
      exact hwb ▸ hw
  have hF_le_M : ∀ x, twoPointMinimalUsco U a b x ⊆ M x := fun x y hy ↦ by
    have hcl := closure_minimal hp_sub hM_min.isUsco.isClosed_multifunGraph
    rw [twoPointMinimalUsco_def, mem_graphClosureOn] at hy
    exact (mem_multifunGraph (p := (x, y))).mp (hcl hy)
  have hFM : twoPointMinimalUsco U a b = M := hM_min.eq_of_le hF_min.isUsco hF_le_M
  ext x y
  refine ⟨fun hy ↦ hle x hy, fun hy ↦ ?_⟩
  have hsub : twoPointMinimalCusco U a b x ⊆ H x := by
    rw [twoPointMinimalCusco_apply]
    refine closedConvexHull_min (fun z hz ↦ hMH x (hFM ▸ hz)) (hH.convex x)
      (hH.isUsco.isCompact x).isClosed
  exact hsub hy

/-- The canonical two-point minimal cusco map `G_U^{a,b}` bundled as an element of `MC(X, Y)`. -/
noncomputable def twoPointMinimalCuscoSpace {X Y : Type*} [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [T2Space Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]
    {U : Set X} (hU : IsOpen U) (a b : Y) : MinimalCuscoSpace X Y :=
  MinimalCuscoSpace.ofMinimalCusco (twoPointMinimalCusco U a b)
    (isMinimalCusco_twoPointMinimalCusco hU a b)

@[simp]
theorem twoPointMinimalCuscoSpace_apply {X Y : Type*} [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [T2Space Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]
    {U : Set X} (hU : IsOpen U) (a b : Y) (x : X) :
    twoPointMinimalCuscoSpace hU a b x = twoPointMinimalCusco U a b x :=
  MinimalCuscoSpace.ofMinimalCusco_apply _ _ x

end TwoPointCusco

/-! ### Dense single-valuedness and closed convex hull correspondence -/

section ClosedConvexHullCorrespondence

/-- On a Baire space `X`, every minimal USCO multifunction `F : X → Set Y` into a metric space `Y`
is single-valued on a dense subset of `X`. -/
theorem dense_setOf_subsingleton {X Y : Type*} [TopologicalSpace X] [BaireSpace X]
    [MetricSpace Y] {F : X → Set Y} (hF : IsMinimalUsco F) :
    Dense {x : X | (F x).Subsingleton} := by
  let U : ℕ → Set X := fun n ↦
    ⋃ (O : Set X) (_ : IsOpen O)
      (_ : Bornology.IsBounded (⋃ z ∈ O, F z) ∧
        Metric.diam (⋃ z ∈ O, F z) < 1 / (n + 1 : ℝ)), O
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun _ ↦
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun hO ↦ isOpen_iUnion fun _ ↦ hO
  have hU_dense : ∀ n : ℕ, Dense (U n) := fun n ↦ by
    rw [dense_iff_inter_open]
    intro W hW ⟨x₀, hx₀W⟩
    obtain ⟨y₀, hy₀F⟩ := hF.isUsco.nonempty x₀
    let r : ℝ := 1 / (3 * (n + 1 : ℝ))
    have hr : 0 < r := by positivity
    obtain ⟨O, hO, ⟨x₁, hx₁O⟩, hOW, hFO⟩ :=
      hF.exists_isOpen_subset_of_inter_nonempty hW Metric.isOpen_ball
        ⟨x₀, hx₀W, y₀, hy₀F, Metric.mem_ball_self hr⟩
    have hdist : ∀ y₁ ∈ ⋃ z ∈ O, F z, ∀ y₂ ∈ ⋃ z ∈ O, F z, dist y₁ y₂ ≤ 2 * r := by
      intro y₁ hy₁ y₂ hy₂
      obtain ⟨z₁, hz₁O, hy₁F⟩ := mem_iUnion₂.mp hy₁
      obtain ⟨z₂, hz₂O, hy₂F⟩ := mem_iUnion₂.mp hy₂
      have hd₁ : dist y₁ y₀ < r := Metric.mem_ball.mp (hFO z₁ hz₁O hy₁F)
      have hd₂ : dist y₂ y₀ < r := Metric.mem_ball.mp (hFO z₂ hz₂O hy₂F)
      calc
        dist y₁ y₂ ≤ dist y₁ y₀ + dist y₀ y₂ := dist_triangle y₁ y₀ y₂
        _ = dist y₁ y₀ + dist y₂ y₀ := by rw [dist_comm y₀ y₂]
        _ ≤ r + r := add_le_add hd₁.le hd₂.le
        _ = 2 * r := by ring
    have hdiam : Bornology.IsBounded (⋃ z ∈ O, F z) ∧
        Metric.diam (⋃ z ∈ O, F z) < 1 / (n + 1 : ℝ) := by
      refine ⟨Metric.isBounded_iff.mpr ⟨2 * r, hdist⟩,
        (Metric.diam_le_of_forall_dist_le (by positivity) hdist).trans_lt ?_⟩
      simp only [r]
      have hn : (0 : ℝ) < n + 1 := by positivity
      have : 2 * (1 / (3 * (n + 1 : ℝ))) = (2 / 3) * (1 / (n + 1 : ℝ)) := by field_simp
      rw [this]
      nlinarith [one_div_pos.mpr hn]
    refine ⟨x₁, hOW hx₁O, ?_⟩
    exact mem_iUnion.mpr ⟨O, mem_iUnion.mpr ⟨hO, mem_iUnion.mpr ⟨hdiam, hx₁O⟩⟩⟩
  have hG_dense : Dense (⋂ n : ℕ, U n) := dense_iInter_of_isOpen_nat hU_open hU_dense
  refine hG_dense.mono fun x hx y₁ hy₁ y₂ hy₂ ↦ ?_
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨O, _, hdiam, hxO⟩ : ∃ O, IsOpen O ∧
      (Bornology.IsBounded (⋃ z ∈ O, F z) ∧
        Metric.diam (⋃ z ∈ O, F z) < 1 / (n + 1 : ℝ)) ∧ x ∈ O := by
    have hxn := mem_iInter.mp hx n
    rcases mem_iUnion.mp hxn with ⟨O, h1⟩
    rcases mem_iUnion.mp h1 with ⟨hO, h2⟩
    rcases mem_iUnion.mp h2 with ⟨hdiam, hxO⟩
    exact ⟨O, hO, hdiam, hxO⟩
  have hd : dist y₁ y₂ < 1 / (n + 1 : ℝ) :=
    (Metric.dist_le_diam_of_mem hdiam.1 (mem_biUnion hxO hy₁) (mem_biUnion hxO hy₂)).trans_lt
      hdiam.2
  exact (hd.trans hn).le

/-- Two minimal USCO multifunctions into a Hausdorff space that agree on a dense subset of `X`
are identical. -/
theorem IsMinimalUsco.eq_of_eqOn_dense {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {F G : X → Set Y} (hF : IsMinimalUsco F) (hG : IsMinimalUsco G)
    {D : Set X} (hD : Dense D) (heq : ∀ x ∈ D, F x = G x) :
    F = G := by
  suffices hle : ∀ x, F x ⊆ G x from hG.eq_of_le hF.isUsco hle
  intro x₀ y₀ hy₀F
  by_contra hy₀G
  obtain ⟨V, W, hV, hW, hGV, hy₀W, hdisj⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hG.isUsco.isCompact x₀) isCompact_singleton
      (disjoint_singleton_right.mpr hy₀G)
  obtain ⟨U, hU, hx₀U, hGU⟩ :=
    upperHemicontinuous_iff_exists_isOpen.mp hG.isUsco.upperHemicontinuous x₀ V hV hGV
  obtain ⟨O, hO, hOne, hOU, hFO⟩ :=
    hF.exists_isOpen_subset_of_inter_nonempty hU hW
      ⟨x₀, hx₀U, y₀, hy₀F, singleton_subset_iff.mp hy₀W⟩
  obtain ⟨x', hx'O, hx'D⟩ := hD.inter_open_nonempty O hO hOne
  obtain ⟨z, hzF⟩ := hF.isUsco.nonempty x'
  have hzG : z ∈ G x' := (heq x' hx'D) ▸ hzF
  exact disjoint_left.mp hdisj
    (iUnion₂_subset_iff.mp hGU x' (hOU hx'O) hzG) (hFO x' hx'O hzF)

private lemma isGδ_range_of_isDenseInducing_complete {Y Z : Type*} [MetricSpace Y]
    [CompleteSpace Y] [TopologicalSpace Z] [T2Space Z] {e : Y → Z} (he : IsDenseInducing e) :
    IsGδ (Set.range e) := by
  let U : ℕ → Set Z := fun n ↦ ⋃ (V : Set Z) (_ : IsOpen V)
    (_ : Bornology.IsBounded (e ⁻¹' V) ∧ Metric.diam (e ⁻¹' V) < 1 / (n + 1 : ℝ)), V
  have h_eq : Set.range e = ⋂ n : ℕ, U n := by
    refine Subset.antisymm (subset_iInter fun n z ⟨y, hy⟩ ↦ ?_) fun z hz ↦ ?_
    · subst hy
      let r : ℝ := 1 / (3 * (n + 1 : ℝ))
      have hr : 0 < r := by positivity
      obtain ⟨V, hV_open, hV_pre⟩ :=
        he.isInducing.isOpen_iff.mp (Metric.isOpen_ball (x := y) (ε := r))
      have hV_diam : Metric.diam (e ⁻¹' V) < 1 / (n + 1 : ℝ) := by
        rw [hV_pre]
        refine (Metric.diam_ball hr.le).trans_lt ?_
        have hn : (0 : ℝ) < n + 1 := by positivity
        dsimp only [r]; field_simp; linarith
      exact mem_iUnion.mpr ⟨V, mem_iUnion.mpr ⟨hV_open, mem_iUnion.mpr
        ⟨⟨hV_pre ▸ Metric.isBounded_ball, hV_diam⟩,
          show y ∈ e ⁻¹' V from hV_pre ▸ Metric.mem_ball_self hr⟩⟩⟩
    · let ℱ : Filter Y := Filter.comap e (𝓝 z)
      have : ℱ.NeBot := Filter.comap_neBot fun S hS ↦
        let ⟨_, hyS, y, hy⟩ := mem_closure_iff_nhds.mp (he.dense z) S hS; ⟨y, hy ▸ hyS⟩
      have hℱ_cauchy : Cauchy ℱ := by
        rw [Metric.cauchy_iff]
        refine ⟨‹ℱ.NeBot›, fun ε hε ↦ ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        obtain ⟨V, hV_open, ⟨hV_bdd, hV_diam⟩, hzV⟩ : ∃ V, IsOpen V ∧
            (Bornology.IsBounded (e ⁻¹' V) ∧ Metric.diam (e ⁻¹' V) < 1 / (n + 1 : ℝ)) ∧ z ∈ V := by
          rcases mem_iUnion.mp (mem_iInter.mp hz n) with ⟨V, h1⟩
          rcases mem_iUnion.mp h1 with ⟨h1, h2⟩
          rcases mem_iUnion.mp h2 with ⟨h2, h3⟩
          exact ⟨V, h1, h2, h3⟩
        exact ⟨e ⁻¹' V, Filter.preimage_mem_comap (hV_open.mem_nhds hzV), fun y₁ hy₁ y₂ hy₂ ↦
          (Metric.dist_le_diam_of_mem hV_bdd hy₁ hy₂).trans_lt (hV_diam.trans hn)⟩
      obtain ⟨y, hy⟩ := CompleteSpace.complete hℱ_cauchy
      have hle_y : Tendsto id (Filter.map e ℱ) (𝓝 (e y)) :=
        (Filter.map_mono hy).trans he.continuous.continuousAt
      exact ⟨y, tendsto_nhds_unique hle_y Filter.map_comap_le⟩
  exact h_eq ▸ IsGδ.iInter_of_isOpen fun _ ↦
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun hV ↦ isOpen_iUnion fun _ ↦ hV

private lemma completeSpace_rightUniformSpace_of_isCompletelyMetrizable {Y : Type*}
    [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [IsCompletelyMetrizableSpace Y] :
    @CompleteSpace Y (IsTopologicalAddGroup.rightUniformSpace Y) := by
  have h_gδ_compl : ∀ (Z : Type _) [TopologicalSpace Z] [T2Space Z] {e : Y → Z},
      IsDenseInducing e → IsGδ (Set.range e) := fun Z _ _ e he ↦ by
    let _ := TopologicalSpace.upgradeIsCompletelyMetrizable Y
    exact isGδ_range_of_isDenseInducing_complete he
  have _ : FirstCountableTopology Y :=
    let _ := TopologicalSpace.upgradeIsCompletelyMetrizable Y; inferInstance
  let _ : UniformSpace Y := IsTopologicalAddGroup.rightUniformSpace Y
  have _ : IsUniformAddGroup Y := isUniformAddGroup_of_addCommGroup
  have _ : (𝓤 Y).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  obtain ⟨V, hV⟩ := UniformSpace.has_seq_basis Y
  have _ : (𝓤 (UniformSpace.Completion Y)).IsCountablyGenerated :=
    ((_root_.CauchyFilter.basis_uniformity hV.1.toHasBasis).map
      (Prod.map SeparationQuotient.mk SeparationQuotient.mk)).isCountablyGenerated
  have _ : IsCompletelyMetrizableSpace (UniformSpace.Completion Y) := inferInstance
  have _ : BaireSpace (UniformSpace.Completion Y) := BaireSpace.of_completelyPseudoMetrizable
  have _ : T2Space (UniformSpace.Completion Y) := inferInstance
  have h_gδ : IsGδ (Set.range (UniformSpace.Completion.toCompl : Y →+ UniformSpace.Completion Y)) :=
    h_gδ_compl _ (UniformSpace.Completion.isDenseInducing_toCompl Y)
  have h_dense : Dense (Set.range (UniformSpace.Completion.toCompl :
      Y →+ UniformSpace.Completion Y)) :=
    (UniformSpace.Completion.isDenseInducing_toCompl Y).dense
  have hsurj : Function.Surjective ((↑) : Y → UniformSpace.Completion Y) := fun g ↦ by
    let φ : UniformSpace.Completion Y ≃ₜ UniformSpace.Completion Y :=
      (Homeomorph.neg _).trans (Homeomorph.addLeft g)
    obtain ⟨z, ⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ := (h_dense.inter_of_Gδ h_gδ (h_gδ.preimage φ.continuous)
      (dense_iff_inter_open.mpr fun U hUo ⟨u, hu⟩ ↦
        let ⟨v, ⟨x, hx, hxv⟩, hvr⟩ := h_dense.inter_open_nonempty (φ '' U) (φ.isOpenMap U hUo)
          ⟨φ u, mem_image_of_mem φ hu⟩
        ⟨x, hx, mem_preimage.mpr (hxv.symm ▸ hvr)⟩)).nonempty
    refine ⟨y₁ + y₂, ?_⟩
    have hy₁' : (y₁ : UniformSpace.Completion Y) = z := hy₁
    have hy₂' : (y₂ : UniformSpace.Completion Y) = g + -z := hy₂
    rw [UniformSpace.Completion.coe_add, hy₁', hy₂']
    abel
  exact ((UniformSpace.Completion.isUniformInducing_coe Y).completeSpace_congr hsurj).mpr
    inferInstance

private lemma isCompact_closedConvexHull_of_isCompact {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] [IsCompletelyMetrizableSpace Y] [IsTopologicalAddGroup Y]
    [LocallyConvexSpace ℝ Y] [ContinuousSMul ℝ Y] {K : Set Y} (hK : IsCompact K) :
    IsCompact (closedConvexHull ℝ K) := by
  let _ : UniformSpace Y := IsTopologicalAddGroup.rightUniformSpace Y
  have _ : IsUniformAddGroup Y := isUniformAddGroup_of_addCommGroup
  have _ : CompleteSpace Y := completeSpace_rightUniformSpace_of_isCompletelyMetrizable
  rw [closedConvexHull_eq_closure_convexHull]
  exact isCompact_iff_totallyBounded_isComplete.mpr
    ⟨hK.totallyBounded.convexHull.closure, isClosed_closure.isComplete⟩

private lemma exists_symm_convex_open_nhds_zero_add_subset {Y : Type*} [AddCommGroup Y]
    [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousConstSMul ℝ Y]
    [LocallyConvexSpace ℝ Y] {W₀ : Set Y} (hW₀ : W₀ ∈ 𝓝 (0 : Y)) :
    ∃ W : Set Y, IsOpen W ∧ (0 : Y) ∈ W ∧ Convex ℝ W ∧ (-W = W) ∧ W + W ⊆ W₀ := by
  obtain ⟨W₁, hW₁, hW₁_add⟩ := exists_nhds_zero_half hW₀
  obtain ⟨W₂, hW₂, hW₂_conv, hW₂_sub⟩ :=
    (locallyConvexSpace_iff_exists_convex_subset_zero ℝ Y).mp ‹_› W₁ hW₁
  let W : Set Y := interior (W₂ ∩ -W₂)
  refine ⟨W, isOpen_interior, mem_interior_iff_mem_nhds.mpr
      (Filter.inter_mem hW₂ (neg_mem_nhds_zero Y hW₂)),
    (hW₂_conv.inter hW₂_conv.neg).interior, ?_, ?_⟩
  · have hsymm_s : (Homeomorph.neg Y) ⁻¹' (W₂ ∩ -W₂) = W₂ ∩ -W₂ := by ext; simp [and_comm]
    change (Homeomorph.neg Y) ⁻¹' interior (W₂ ∩ -W₂) = interior (W₂ ∩ -W₂)
    rw [(Homeomorph.neg Y).preimage_interior, hsymm_s]
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    exact hW₁_add u (hW₂_sub (interior_subset hu).1) v (hW₂_sub (interior_subset hv).1)

private lemma exists_nhds_zero_add_subset_of_isCompact_subset_isOpen {Y : Type*} [AddCommGroup Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] {K V : Set Y} (hK : IsCompact K) (hV : IsOpen V)
    (hKV : K ⊆ V) :
    ∃ W₀ ∈ 𝓝 (0 : Y), ∀ z ∈ K, ∀ w ∈ W₀, z + w ∈ V := by
  have htube : K ×ˢ ({0} : Set Y) ⊆ {p : Y × Y | p.1 + p.2 ∈ V} := by
    rintro ⟨z, w⟩ ⟨hzK, hw⟩; rw [mem_singleton_iff] at hw; subst hw; simpa using hKV hzK
  obtain ⟨_, W₀, _, hW₀, hKU₁, h0W₀, hsub⟩ :=
    generalized_tube_lemma hK isCompact_singleton (hV.preimage continuous_add) htube
  exact ⟨W₀, hW₀.mem_nhds (singleton_subset_iff.mp h0W₀),
    fun z hzK w hwW₀ ↦ hsub (mk_mem_prod (hKU₁ hzK) hwW₀)⟩

private lemma closure_subset_add_of_isOpen_zero {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] {S W : Set Y} (hW : IsOpen W) (h0W : (0 : Y) ∈ W) (hsymm : -W = W) :
    closure S ⊆ S + W := by
  intro y hy
  have hyW : (y + ·) '' W ∈ 𝓝 y :=
    ((Homeomorph.addLeft y).isOpenMap _ hW).mem_nhds ⟨0, h0W, add_zero y⟩
  obtain ⟨s, ⟨w, hwW, hsw⟩, hsS⟩ := mem_closure_iff_nhds.mp hy ((y + ·) '' W) hyW
  refine ⟨s, hsS, -w, hsymm ▸ Set.neg_mem_neg.mpr hwW, ?_⟩
  dsimp only at hsw ⊢; rw [← hsw, add_neg_cancel_right]

/-- For any USCO multifunction `F : X → Set Y` into a complete metrizable locally convex real TVS,
`x ↦ closedConvexHull ℝ (F x)` is a cusco multifunction. -/
theorem isCusco_closedConvexHull_of_isUsco {X Y : Type*} [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [MetricSpace Y] [CompleteSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]
    [LocallyConvexSpace ℝ Y] {F : X → Set Y} (hF : IsUsco F) :
    IsCusco (fun x ↦ closedConvexHull ℝ (F x)) := by
  classical
  refine isCusco_iff.mpr ⟨isUsco_iff.mpr ⟨upperHemicontinuous_iff_exists_isOpen.mpr
      fun x V hV hGV ↦ ?_, fun x ↦ ⟨(hF.nonempty x).mono subset_closedConvexHull,
        isCompact_closedConvexHull_of_isCompact (hF.isCompact x)⟩⟩,
    fun _ ↦ convex_closedConvexHull⟩
  let K : Set Y := closedConvexHull ℝ (F x)
  have hK_comp : IsCompact K := isCompact_closedConvexHull_of_isCompact (hF.isCompact x)
  obtain ⟨W₀, hW₀, hKW₀⟩ := exists_nhds_zero_add_subset_of_isCompact_subset_isOpen hK_comp hV hGV
  obtain ⟨W, hW_open, h0W, hW_conv, hW_symm, hWW⟩ :=
    exists_symm_convex_open_nhds_zero_add_subset hW₀
  obtain ⟨t, hcov⟩ := hK_comp.elim_finite_subcover (fun z : K ↦ (z.1 + ·) '' W)
    (fun z ↦ (Homeomorph.addLeft z.1).isOpenMap _ hW_open) fun z hzK ↦
      mem_iUnion.mpr ⟨⟨z, hzK⟩, ⟨0, h0W, add_zero z⟩⟩
  let O : Set Y := ⋃ z ∈ t, (z.1 + ·) '' W
  have hO_open : IsOpen O := isOpen_biUnion fun z _ ↦ (Homeomorph.addLeft z.1).isOpenMap _ hW_open
  have hFO : F x ⊆ O := subset_closedConvexHull.trans hcov
  obtain ⟨U, hU, hxU, hFU⟩ :=
    upperHemicontinuous_iff_exists_isOpen.mp hF.upperHemicontinuous x O hO_open hFO
  refine ⟨U, hU, hxU, iUnion₂_subset fun x' hx'U ↦ ?_⟩
  let tY : Finset Y := t.image Subtype.val
  have htYK : (tY : Set Y) ⊆ K := by
    intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨z, -, rfl⟩
    exact z.2
  have hFx'_add : F x' ⊆ (tY : Set Y) + W := by
    intro y hy
    obtain ⟨z, hzt, w, hwW, hzy⟩ := mem_iUnion₂.mp (iUnion₂_subset_iff.mp hFU x' hx'U hy)
    exact ⟨z.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hzt), w, hwW, hzy⟩
  have hconv_sub : convexHull ℝ (F x') ⊆ K + W := by
    refine (convexHull_mono hFx'_add).trans (convexHull_add_subset.trans ?_)
    rw [hW_conv.convexHull_eq]
    exact Set.add_subset_add_right (convexHull_min htYK convex_closedConvexHull)
  have hcl_sub : closedConvexHull ℝ (F x') ⊆ K + W₀ := by
    rw [closedConvexHull_eq_closure_convexHull]
    refine (closure_mono hconv_sub).trans
      ((closure_subset_add_of_isOpen_zero hW_open h0W hW_symm).trans ?_)
    rw [add_assoc]
    exact Set.add_subset_add_left hWW
  intro y hy
  rcases hcl_sub hy with ⟨z, hzK, w, hwW₀, rfl⟩
  exact hKW₀ z hzK w hwW₀

/-- For locally compact Hausdorff `X` and complete metrizable locally convex `Y`, the closed
convex hull of a minimal USCO multifunction is a minimal cusco multifunction. -/
theorem isMinimalCusco_closedConvexHull {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [AddCommGroup Y] [Module ℝ Y]
    [MetricSpace Y] [CompleteSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y] {F : X → Set Y} (hF : IsMinimalUsco F) :
    IsMinimalCusco (fun x ↦ closedConvexHull ℝ (F x)) := by
  have hcusco := isCusco_closedConvexHull_of_isUsco hF.isUsco
  rw [isMinimalCusco_iff]
  refine ⟨hcusco, fun H hH hle ↦ ?_⟩
  obtain ⟨M, hM_min, hMH⟩ := hH.isUsco.exists_minimalUsco_le
  have hFM : F = M := by
    refine hF.eq_of_eqOn_dense hM_min (dense_setOf_subsingleton hF) fun x hx ↦ ?_
    obtain ⟨y, hyF⟩ := hF.isUsco.nonempty x
    have hFx : F x = {y} := Subset.antisymm (fun z hz ↦ mem_singleton_iff.mpr (hx hz hyF))
      (singleton_subset_iff.mpr hyF)
    have hGx : closedConvexHull ℝ (F x) = {y} := by
      rw [hFx, closedConvexHull_singleton]
    obtain ⟨w, hwM⟩ := hM_min.isUsco.nonempty x
    have hwy : w = y := mem_singleton_iff.mp (hGx ▸ hle x (hMH x hwM))
    have hMx : M x = {y} := Subset.antisymm
      (fun z hz ↦ hGx ▸ hle x (hMH x hz)) (singleton_subset_iff.mpr (hwy ▸ hwM))
    rw [hFx, hMx]
  ext x y
  refine ⟨fun hy ↦ hle x hy, fun hy ↦ ?_⟩
  have hsub : closedConvexHull ℝ (F x) ⊆ H x :=
    closedConvexHull_min (fun z hz ↦ hMH x (hFM ▸ hz)) (hH.convex x)
      (hH.isUsco.isCompact x).isClosed
  exact hsub hy

/-- Map `F ↦ clco ∘ F` from `MU(X, Y)` to `MC(X, Y)`. -/
def MinimalUscoSpace.toMinimalCuscoSpace {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [AddCommGroup Y] [Module ℝ Y]
    [MetricSpace Y] [CompleteSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y] (F : MinimalUscoSpace X Y) :
    MinimalCuscoSpace X Y :=
  MinimalCuscoSpace.ofMinimalCusco (fun x ↦ closedConvexHull ℝ (F x))
    (isMinimalCusco_closedConvexHull F.isMinimalUsco)

@[simp]
theorem MinimalUscoSpace.toMinimalCuscoSpace_apply {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [AddCommGroup Y] [Module ℝ Y]
    [MetricSpace Y] [CompleteSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y] (F : MinimalUscoSpace X Y) (x : X) :
    F.toMinimalCuscoSpace x = closedConvexHull ℝ (F x) :=
  MinimalCuscoSpace.ofMinimalCusco_apply (fun z ↦ closedConvexHull ℝ (F z)) _ x

/-- Every minimal cusco map `G ∈ MC(X, Y)` contains a unique minimal USCO map `F ∈ MU(X, Y)`
satisfying `clco ∘ F = G`. -/
theorem MinimalCuscoSpace.existsUnique_minimalUsco {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [AddCommGroup Y] [Module ℝ Y]
    [MetricSpace Y] [CompleteSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y] (G : MinimalCuscoSpace X Y) :
    ∃! F : MinimalUscoSpace X Y, F.toMinimalCuscoSpace = G := by
  obtain ⟨F₀, hF₀_min, hF₀G⟩ := G.isUsco.exists_minimalUsco_le
  let F : MinimalUscoSpace X Y := MinimalUscoSpace.ofMinimalUsco F₀ hF₀_min
  have hFG : F.toMinimalCuscoSpace = G := by
    refine DFunLike.ext _ _ fun x ↦ ?_
    have heq : (fun z ↦ closedConvexHull ℝ (F z)) = G :=
      G.isMinimalCusco.eq_of_le (isCusco_closedConvexHull_of_isUsco F.isUsco) fun z ↦ by
        rw [MinimalUscoSpace.ofMinimalUsco_apply]
        exact closedConvexHull_min (hF₀G z) (G.convex z) (G.isCompact z).isClosed
    rw [MinimalUscoSpace.toMinimalCuscoSpace_apply]
    exact congrFun heq x
  refine ⟨F, hFG, fun F' hF'G ↦ ?_⟩
  refine DFunLike.ext _ _ fun x ↦ ?_
  have heq : (F' : X → Set Y) = F := by
    refine F'.isMinimalUsco.eq_of_eqOn_dense F.isMinimalUsco
      (dense_setOf_subsingleton F'.isMinimalUsco) fun z hz ↦ ?_
    obtain ⟨y, hyF'⟩ := F'.nonempty z
    have hF'z : F' z = {y} := Subset.antisymm (fun w hw ↦ mem_singleton_iff.mpr (hz hw hyF'))
      (singleton_subset_iff.mpr hyF')
    have hGz : G z = {y} := by
      have h1 := congrFun (congrArg DFunLike.coe hF'G) z
      simp only [MinimalUscoSpace.toMinimalCuscoSpace_apply, hF'z, closedConvexHull_singleton] at h1
      exact h1.symm
    have hFsub : F z ⊆ {y} := by
      have h2 := congrFun (congrArg DFunLike.coe hFG) z
      rw [← hGz, ← h2, MinimalUscoSpace.toMinimalCuscoSpace_apply]
      exact subset_closedConvexHull
    obtain ⟨w, hwF⟩ := F.nonempty z
    have hwy : w = y := mem_singleton_iff.mp (hFsub hwF)
    rw [hF'z]
    exact Subset.antisymm (singleton_subset_iff.mpr (hwy ▸ hwF)) hFsub
  exact congrFun heq x

/-- The unique minimal USCO submap `F_G ∈ MU(X, Y)` whose closed convex hull equals `G ∈ MC(X, Y)`.
-/
noncomputable def MinimalCuscoSpace.toMinimalUscoSpace {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [AddCommGroup Y] [Module ℝ Y]
    [MetricSpace Y] [CompleteSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y] (G : MinimalCuscoSpace X Y) :
    MinimalUscoSpace X Y :=
  (G.existsUnique_minimalUsco).choose

@[simp]
theorem MinimalCuscoSpace.toMinimalCuscoSpace_toMinimalUscoSpace {X Y : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [AddCommGroup Y] [Module ℝ Y]
    [MetricSpace Y] [CompleteSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y] (G : MinimalCuscoSpace X Y) :
    G.toMinimalUscoSpace.toMinimalCuscoSpace = G :=
  (G.existsUnique_minimalUsco).choose_spec.1

@[simp]
theorem MinimalCuscoSpace.toMinimalUscoSpace_toMinimalCuscoSpace {X Y : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [AddCommGroup Y] [Module ℝ Y]
    [MetricSpace Y] [CompleteSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y] (F : MinimalUscoSpace X Y) :
    F.toMinimalCuscoSpace.toMinimalUscoSpace = F :=
  ((F.toMinimalCuscoSpace.existsUnique_minimalUsco).choose_spec.2 F rfl).symm

end ClosedConvexHullCorrespondence

/-! ### Holá--Novotný homeomorphism `MU(X, Y) ≃ₜ MC(X, Y)` (`Hola2022a` Theorem 4.5) -/

section HolaNovotnyHomeomorph

private lemma exists_dist_lt_of_isCompact_nhds_zero {Y : Type*} [AddCommGroup Y]
    [MetricSpace Y] [IsTopologicalAddGroup Y] {C : Set Y} (hC : IsCompact C) {W : Set Y}
    (hW : IsOpen W) (h0W : (0 : Y) ∈ W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ C, ∀ y : Y, dist z y < δ → y - z ∈ W := by
  by_cases hCne : C.Nonempty
  · let B : Set (Y × Y) := {p : Y × Y | p.2 - p.1 ∈ W}
    have hB_open : IsOpen B := hW.preimage (continuous_snd.sub continuous_fst)
    have hdiag : (fun z : Y ↦ (z, z)) '' C ⊆ B := by
      rintro _ ⟨z, _, rfl⟩; change z - z ∈ W; simpa using h0W
    by_cases hBc : Bᶜ.Nonempty
    · obtain ⟨p₀, hp₀, hp₀min⟩ := (hC.image (continuous_id.prodMk continuous_id)).exists_isMinOn
        (hCne.image _) (Metric.continuous_infDist_pt Bᶜ).continuousOn
      have hpos : 0 < Metric.infDist p₀ Bᶜ :=
        hB_open.isClosed_compl.notMem_iff_infDist_pos hBc |>.mp fun h ↦ h (hdiag hp₀)
      refine ⟨Metric.infDist p₀ Bᶜ, hpos, fun z hzC y hzy ↦ by_contra fun hyB ↦ ?_⟩
      have hd : dist (z, z) (z, y) = dist z y := by simp [Prod.dist_eq]
      exact not_lt_of_ge ((hp₀min (mem_image_of_mem _ hzC)).trans
        (hd ▸ Metric.infDist_le_dist_of_mem hyB)) hzy
    · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hBc
      exact ⟨1, zero_lt_one, fun z _ y _ ↦ show (z, y) ∈ B from hBc ▸ mem_univ _⟩
  · exact ⟨1, zero_lt_one, fun _ hz ↦ (not_nonempty_iff_eq_empty.mp hCne ▸ hz).elim⟩

private lemma hausdorffDist_closedConvexHull_lt_of_subset_isCompact {Y : Type*}
    [AddCommGroup Y] [Module ℝ Y] [MetricSpace Y] [CompleteSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]
    [LocallyConvexSpace ℝ Y] {K₀ : Set Y} (hK₀ : IsCompact K₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {A B : Set Y}, A.Nonempty → IsCompact A → B.Nonempty → IsCompact B →
      A ⊆ K₀ → Metric.hausdorffDist A B < δ →
      Metric.hausdorffDist (closedConvexHull ℝ A) (closedConvexHull ℝ B) < ε := by
  let C₀ : Set Y := closedConvexHull ℝ K₀
  have hC₀ : IsCompact C₀ := isCompact_closedConvexHull_of_isCompact hK₀
  have hW₀' : {w : Y | ∀ z ∈ C₀, dist (z + w) z < ε / 2} ∈ 𝓝 (0 : Y) := by
    have htube : C₀ ×ˢ ({0} : Set Y) ⊆ {p : Y × Y | dist (p.1 + p.2) p.1 < ε / 2} := by
      rintro ⟨z, w⟩ ⟨_, hw⟩
      rw [mem_singleton_iff] at hw
      subst hw
      simpa using half_pos hε
    have hopen : IsOpen {p : Y × Y | dist (p.1 + p.2) p.1 < ε / 2} :=
      isOpen_lt (continuous_dist.comp ((continuous_fst.add continuous_snd).prodMk continuous_fst))
        continuous_const
    obtain ⟨U₁, W₁, _, hW₁, hCU₁, h0W₁, hsub⟩ :=
      generalized_tube_lemma hC₀ isCompact_singleton hopen htube
    refine Filter.mem_of_superset (hW₁.mem_nhds (singleton_subset_iff.mp h0W₁))
      fun w hw z hzC ↦ ?_
    have hmem : (z, w) ∈ {p : Y × Y | dist (p.1 + p.2) p.1 < ε / 2} := hsub ⟨hCU₁ hzC, hw⟩
    exact hmem
  obtain ⟨W, hW_open, h0W, hW_conv, hW_symm, hWW⟩ :=
    exists_symm_convex_open_nhds_zero_add_subset hW₀'
  obtain ⟨δ, hδ, hδW⟩ := exists_dist_lt_of_isCompact_nhds_zero hC₀ hW_open h0W
  refine ⟨δ, hδ, fun {A B} hAne hA hBne hB hAK₀ hAB ↦ ?_⟩
  have hCA_sub : closedConvexHull ℝ A ⊆ C₀ := (closedConvexHull ℝ).monotone hAK₀
  have hCA_ne : (closedConvexHull ℝ A).Nonempty := hAne.mono subset_closedConvexHull
  have hCB_ne : (closedConvexHull ℝ B).Nonempty := hBne.mono subset_closedConvexHull
  have hCA_comp : IsCompact (closedConvexHull ℝ A) := isCompact_closedConvexHull_of_isCompact hA
  have hCB_comp : IsCompact (closedConvexHull ℝ B) := isCompact_closedConvexHull_of_isCompact hB
  have hfin : Metric.hausdorffEDist A B ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hAne hBne hA.isBounded hB.isBounded
  have hA_sub_CBW : A ⊆ closedConvexHull ℝ B + W := fun a ha ↦ by
    obtain ⟨b, hb, hab⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt ha hAB hfin
    have hbaW : b - a ∈ W := hδW a (hCA_sub (subset_closedConvexHull ha)) b hab
    have habW : a - b ∈ W := by
      have : -(b - a) ∈ -W := Set.neg_mem_neg.mpr hbaW
      rw [hW_symm, neg_sub] at this
      exact this
    exact ⟨b, subset_closedConvexHull hb, a - b, habW, add_sub_cancel b a⟩
  have hCA_sub_CBWW : closedConvexHull ℝ A ⊆ closedConvexHull ℝ B + (W + W) := by
    rw [closedConvexHull_eq_closure_convexHull]
    have hconv : Convex ℝ (closedConvexHull ℝ B + W) := convex_closedConvexHull.add hW_conv
    refine (closure_mono (convexHull_min hA_sub_CBW hconv)).trans
      ((closure_subset_add_of_isOpen_zero hW_open h0W hW_symm).trans ?_)
    rw [add_assoc]
  have hB_sub_CAW : B ⊆ closedConvexHull ℝ A + W := fun b hb ↦ by
    obtain ⟨a, ha, hab⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hb hAB hfin
    have hbaW : b - a ∈ W := hδW a (hCA_sub (subset_closedConvexHull ha)) b hab
    exact ⟨a, subset_closedConvexHull ha, b - a, hbaW, add_sub_cancel a b⟩
  have hCB_sub_CAWW : closedConvexHull ℝ B ⊆ closedConvexHull ℝ A + (W + W) := by
    rw [closedConvexHull_eq_closure_convexHull]
    have hconv : Convex ℝ (closedConvexHull ℝ A + W) := convex_closedConvexHull.add hW_conv
    refine (closure_mono (convexHull_min hB_sub_CAW hconv)).trans
      ((closure_subset_add_of_isOpen_zero hW_open h0W hW_symm).trans ?_)
    rw [add_assoc]
  have h1 : ∀ z ∈ closedConvexHull ℝ A, Metric.infDist z (closedConvexHull ℝ B) ≤ ε / 2 := by
    intro z hzA
    rcases hCA_sub_CBWW hzA with ⟨wB, hwB, u, hu, rfl⟩
    have hneg_u : -u ∈ W + W := by
      rcases hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      refine ⟨-u₁, ?_, -u₂, ?_, (neg_add u₁ u₂).symm⟩ <;>
        rw [← hW_symm] <;> exact Set.neg_mem_neg.mpr ‹_›
    have hdist : dist (wB + u) wB < ε / 2 := by
      have hzC : wB + u ∈ C₀ := hCA_sub hzA
      have h0 : dist ((wB + u) + (-u)) (wB + u) < ε / 2 := hWW hneg_u (wB + u) hzC
      simpa [add_assoc, dist_comm] using h0
    exact (Metric.infDist_le_dist_of_mem hwB).trans hdist.le
  have h2 : ∀ w ∈ closedConvexHull ℝ B, Metric.infDist w (closedConvexHull ℝ A) ≤ ε / 2 := by
    intro w hwB
    rcases hCB_sub_CAWW hwB with ⟨zA, hzA, u, hu, rfl⟩
    have hdist : dist (zA + u) zA < ε / 2 := hWW hu zA (hCA_sub hzA)
    exact (Metric.infDist_le_dist_of_mem hzA).trans hdist.le
  exact (Metric.hausdorffDist_le_of_infDist (half_pos hε).le h1 h2).trans_lt (half_lt_self hε)

private lemma exists_isOpen_convex_nhds_subset_ball {Y : Type*} [AddCommGroup Y]
    [Module ℝ Y] [MetricSpace Y] [IsTopologicalAddGroup Y] [ContinuousConstSMul ℝ Y]
    [LocallyConvexSpace ℝ Y] (y : Y) {r : ℝ} (hr : 0 < r) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ Convex ℝ V ∧ V ⊆ Metric.ball y r := by
  have hlc : LocallyConvexSpace ℝ Y := inferInstance
  obtain ⟨S, hS_nhds, hS_conv, hS_sub⟩ :=
    (locallyConvexSpace_iff_exists_convex_subset ℝ Y).mp hlc
      y (Metric.ball y r) (Metric.ball_mem_nhds y hr)
  exact ⟨interior S, isOpen_interior, mem_interior_iff_mem_nhds.mpr hS_nhds,
    hS_conv.interior, interior_subset.trans hS_sub⟩

private lemma continuous_toMinimalCuscoSpace {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [AddCommGroup Y] [Module ℝ Y]
    [MetricSpace Y] [CompleteSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y] :
    Continuous (MinimalUscoSpace.toMinimalCuscoSpace :
      MinimalUscoSpace X Y → MinimalCuscoSpace X Y) := by
  rw [continuous_iff_continuousAt]
  intro F₀
  have hbas := MinimalCuscoSpace.hasBasis_nhds F₀.toMinimalCuscoSpace
  rw [ContinuousAt, (MinimalUscoSpace.hasBasis_nhds F₀).tendsto_iff hbas]
  rintro ⟨K, ε⟩ ⟨hK, hε⟩
  let K₀ : Set Y := ⋃ x ∈ K, F₀ x
  have hK₀ : IsCompact K₀ := F₀.isUsco.isCompact_biUnion hK
  obtain ⟨δ, hδ, hδ_bound⟩ := hausdorffDist_closedConvexHull_lt_of_subset_isCompact hK₀ hε
  refine ⟨(K, δ), ⟨hK, hδ⟩, fun F hF x hxK ↦ ?_⟩
  rw [MinimalUscoSpace.mem_ball] at hF
  rw [MinimalUscoSpace.toMinimalCuscoSpace_apply, MinimalUscoSpace.toMinimalCuscoSpace_apply]
  exact hδ_bound (F₀.nonempty x) (F₀.isCompact x) (F.nonempty x) (F.isCompact x)
    (subset_biUnion_of_mem (u := fun z ↦ F₀ z) hxK) (hF x hxK)

private lemma uniformContinuous_toMinimalUscoSpace {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [AddCommGroup Y] [Module ℝ Y]
    [MetricSpace Y] [CompleteSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y] :
    UniformContinuous (MinimalCuscoSpace.toMinimalUscoSpace :
      MinimalCuscoSpace X Y → MinimalUscoSpace X Y) := by
  let ψ : MinimalCuscoSpace X Y → MinimalUscoSpace X Y := MinimalCuscoSpace.toMinimalUscoSpace
  change UniformContinuous ψ
  rw [MinimalCuscoSpace.hasBasis_uniformity.uniformContinuous_iff
    MinimalUscoSpace.hasBasis_uniformity]
  rintro ⟨K, ε⟩ ⟨hK, hε⟩
  obtain ⟨U₀, hU₀, hKU₀, hK'_comp⟩ := exists_isOpen_superset_isCompact_closure hK
  let K' : Set X := closure U₀
  refine ⟨(K', ε / 4), ⟨hK'_comp, by positivity⟩, ?_⟩
  intro G₀ G hG x₀ hx₀K
  let F₀ : MinimalUscoSpace X Y := G₀.toMinimalUscoSpace
  let F : MinimalUscoSpace X Y := G.toMinimalUscoSpace
  have hG₀_eq : ∀ z, G₀ z = closedConvexHull ℝ (F₀ z) := fun z ↦ by
    have h := congrFun (congrArg DFunLike.coe G₀.toMinimalCuscoSpace_toMinimalUscoSpace) z
    rw [MinimalUscoSpace.toMinimalCuscoSpace_apply] at h
    exact h.symm
  have hG_eq : ∀ z, G z = closedConvexHull ℝ (F z) := fun z ↦ by
    have h := congrFun (congrArg DFunLike.coe G.toMinimalCuscoSpace_toMinimalUscoSpace) z
    rw [MinimalUscoSpace.toMinimalCuscoSpace_apply] at h
    exact h.symm
  have hfwd : ∀ y₀ ∈ F₀ x₀, ∃ y ∈ F x₀, dist y₀ y ≤ 7 * ε / 8 := by
    intro y₀ hy₀
    let VF : Set Y := ⋃ y ∈ F x₀, Metric.ball y (ε / 4)
    have hVF_open : IsOpen VF := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    have hF_VF : F x₀ ⊆ VF := fun y hy ↦ mem_biUnion hy (Metric.mem_ball_self (by positivity))
    obtain ⟨UF, hUF_open, hx₀UF, hF_UF⟩ :=
      upperHemicontinuous_iff_exists_isOpen.mp F.isUsco.upperHemicontinuous x₀ VF hVF_open hF_VF
    obtain ⟨B₀, hB₀_open, hy₀B₀, hB₀_conv, hB₀_sub⟩ :=
      exists_isOpen_convex_nhds_subset_ball y₀ (by positivity : 0 < ε / 4)
    obtain ⟨O, hO_open, ⟨z, hzO⟩, hO_sub, hF₀_O⟩ :=
      F₀.isMinimalUsco.exists_isOpen_subset_of_inter_nonempty
        (hU₀.inter hUF_open) hB₀_open ⟨x₀, ⟨hKU₀ hx₀K, hx₀UF⟩, y₀, hy₀, hy₀B₀⟩
    have hG₀_z : G₀ z ⊆ Metric.closedBall y₀ (ε / 4) := by
      rw [hG₀_eq z]
      exact (closedConvexHull_min (fun u hu ↦ subset_closure (hF₀_O z hzO hu))
        hB₀_conv.closure isClosed_closure).trans
        (closure_minimal (hB₀_sub.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall)
    obtain ⟨w, hwF⟩ := F.nonempty z
    have hwG : w ∈ G z := by
      rw [hG_eq z]
      exact subset_closedConvexHull hwF
    have hfin : Metric.hausdorffEDist (G₀ z) (G z) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (G₀.nonempty z) (G.nonempty z) (G₀.isCompact z).isBounded (G.isCompact z).isBounded
    obtain ⟨g₀, hg₀G₀, hwg₀⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hwG
      (hG z (subset_closure (hO_sub hzO).1)) hfin
    have hy₀g₀ : dist y₀ g₀ ≤ ε / 4 := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp (hG₀_z hg₀G₀)
    have hwVF : w ∈ VF := iUnion₂_subset_iff.mp hF_UF z (hO_sub hzO).2 hwF
    obtain ⟨y, hyF, hwy⟩ := mem_iUnion₂.mp hwVF
    refine ⟨y, hyF, ?_⟩
    have hwy' : dist w y < ε / 4 := Metric.mem_ball.mp hwy
    calc
      dist y₀ y ≤ dist y₀ g₀ + dist g₀ w + dist w y := dist_triangle4 y₀ g₀ w y
      _ ≤ ε / 4 + ε / 4 + ε / 4 := add_le_add (add_le_add hy₀g₀ hwg₀.le) hwy'.le
      _ ≤ 7 * ε / 8 := by linarith
  have hbwd : ∀ y ∈ F x₀, ∃ y₀ ∈ F₀ x₀, dist y y₀ ≤ 7 * ε / 8 := by
    intro y hy
    let VF₀ : Set Y := ⋃ y₀ ∈ F₀ x₀, Metric.ball y₀ (ε / 4)
    have hVF₀_open : IsOpen VF₀ := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    have hF₀_VF₀ : F₀ x₀ ⊆ VF₀ :=
      fun y₀ hy₀ ↦ mem_biUnion hy₀ (Metric.mem_ball_self (by positivity))
    obtain ⟨UF₀, hUF₀_open, hx₀UF₀, hF₀_UF₀⟩ :=
      upperHemicontinuous_iff_exists_isOpen.mp F₀.isUsco.upperHemicontinuous x₀ VF₀ hVF₀_open
        hF₀_VF₀
    obtain ⟨By, hBy_open, hyBy, hBy_conv, hBy_sub⟩ :=
      exists_isOpen_convex_nhds_subset_ball y (by positivity : 0 < ε / 4)
    obtain ⟨O, hO_open, ⟨z₀, hz₀O⟩, hO_sub, hF_O⟩ :=
      F.isMinimalUsco.exists_isOpen_subset_of_inter_nonempty
        (hU₀.inter hUF₀_open) hBy_open ⟨x₀, ⟨hKU₀ hx₀K, hx₀UF₀⟩, y, hy, hyBy⟩
    obtain ⟨y₁, hy₁F₀⟩ := F₀.nonempty z₀
    have hy₁VF₀ : y₁ ∈ VF₀ := iUnion₂_subset_iff.mp hF₀_UF₀ z₀ (hO_sub hz₀O).2 hy₁F₀
    obtain ⟨y₀, hy₀F₀, hy₁y₀⟩ := mem_iUnion₂.mp hy₁VF₀
    obtain ⟨By₁, hBy₁_open, hy₁By₁, hBy₁_conv, hBy₁_sub⟩ :=
      exists_isOpen_convex_nhds_subset_ball y₁ (by positivity : 0 < ε / 8)
    obtain ⟨O', hO'_open, ⟨z, hzO'⟩, hO'O, hF₀_O'⟩ :=
      F₀.isMinimalUsco.exists_isOpen_subset_of_inter_nonempty
        hO_open hBy₁_open ⟨z₀, hz₀O, y₁, hy₁F₀, hy₁By₁⟩
    have hG_z : G z ⊆ Metric.closedBall y (ε / 4) := by
      rw [hG_eq z]
      exact (closedConvexHull_min (fun u hu ↦ subset_closure (hF_O z (hO'O hzO') hu))
        hBy_conv.closure isClosed_closure).trans
        (closure_minimal (hBy_sub.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall)
    have hG₀_z : G₀ z ⊆ Metric.closedBall y₁ (ε / 8) := by
      rw [hG₀_eq z]
      exact (closedConvexHull_min (fun u hu ↦ subset_closure (hF₀_O' z hzO' hu))
        hBy₁_conv.closure isClosed_closure).trans
        (closure_minimal (hBy₁_sub.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall)
    obtain ⟨g₀, hg₀G₀⟩ := G₀.nonempty z
    have hfin : Metric.hausdorffEDist (G₀ z) (G z) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (G₀.nonempty z) (G.nonempty z) (G₀.isCompact z).isBounded (G.isCompact z).isBounded
    obtain ⟨g, hgG, hg₀g⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hg₀G₀
      (hG z (subset_closure (hO_sub (hO'O hzO')).1)) hfin
    have hgy : dist g y ≤ ε / 4 := Metric.mem_closedBall.mp (hG_z hgG)
    have hg₀y₁ : dist g₀ y₁ ≤ ε / 8 := Metric.mem_closedBall.mp (hG₀_z hg₀G₀)
    have hy₁y₀' : dist y₁ y₀ < ε / 4 := Metric.mem_ball.mp hy₁y₀
    refine ⟨y₀, hy₀F₀, ?_⟩
    have hsum : dist y y₀ ≤ (dist y g + dist g g₀) + (dist g₀ y₁ + dist y₁ y₀) :=
      le_trans (dist_triangle y g₀ y₀) (add_le_add (dist_triangle y g g₀) (dist_triangle g₀ y₁ y₀))
    rw [dist_comm g g₀, dist_comm y g] at hsum
    dsimp only at hg₀g
    linarith
  have hinf₁ : ∀ y₀ ∈ F₀ x₀, Metric.infDist y₀ (F x₀) ≤ 7 * ε / 8 := fun y₀ hy₀ ↦ by
    obtain ⟨y, hyF, hdy⟩ := hfwd y₀ hy₀
    exact (Metric.infDist_le_dist_of_mem hyF).trans hdy
  have hinf₂ : ∀ y ∈ F x₀, Metric.infDist y (F₀ x₀) ≤ 7 * ε / 8 := fun y hy ↦ by
    obtain ⟨y₀, hy₀F₀, hdy⟩ := hbwd y hy
    exact (Metric.infDist_le_dist_of_mem hy₀F₀).trans hdy
  exact (Metric.hausdorffDist_le_of_infDist (by positivity) hinf₁ hinf₂).trans_lt (by linarith)

/-- The Holá--Novotný homeomorphism `MU(X, Y) ≃ₜ MC(X, Y)` mapping each minimal USCO multifunction
`F` to `x ↦ closedConvexHull ℝ (F x)` (`Hola2022a`, Theorem 4.5). -/
noncomputable def minimalUscoHomeomorphMinimalCusco (X Y : Type*) [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [AddCommGroup Y] [Module ℝ Y]
    [MetricSpace Y] [CompleteSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y] :
    MinimalUscoSpace X Y ≃ₜ MinimalCuscoSpace X Y where
  toFun := MinimalUscoSpace.toMinimalCuscoSpace
  invFun := MinimalCuscoSpace.toMinimalUscoSpace
  left_inv := MinimalCuscoSpace.toMinimalUscoSpace_toMinimalCuscoSpace
  right_inv := MinimalCuscoSpace.toMinimalCuscoSpace_toMinimalUscoSpace
  continuous_toFun := continuous_toMinimalCuscoSpace
  continuous_invFun := uniformContinuous_toMinimalUscoSpace.continuous

@[simp]
theorem minimalUscoHomeomorphMinimalCusco_apply {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [AddCommGroup Y] [Module ℝ Y]
    [MetricSpace Y] [CompleteSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y] (F : MinimalUscoSpace X Y) (x : X) :
    minimalUscoHomeomorphMinimalCusco X Y F x = closedConvexHull ℝ (F x) :=
  MinimalUscoSpace.toMinimalCuscoSpace_apply F x

@[simp]
theorem minimalUscoHomeomorphMinimalCusco_symm_apply {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [AddCommGroup Y] [Module ℝ Y]
    [MetricSpace Y] [CompleteSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y] (G : MinimalCuscoSpace X Y) :
    (minimalUscoHomeomorphMinimalCusco X Y).symm G = G.toMinimalUscoSpace := by rfl

/-- For locally compact Hausdorff `X` and complete metrizable locally convex `Y`, the subspace
`MC(X, Y)` of minimal cusco maps is closed in `K(Y)^X` (`CompactMapSpace X Y`). -/
theorem isClosed_minimalCuscoSet {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [AddCommGroup Y] [Module ℝ Y]
    [MetricSpace Y] [CompleteSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y] :
    IsClosed (minimalCuscoSet X Y) := by
  let _ : CompleteSpace (NonemptyCompacts Y) :=
    NonemptyCompacts.completeSpace_iff.mpr inferInstance
  have hcms_comp : CompleteSpace (CompactMapSpace X Y) := inferInstance
  have hmu_comp : CompleteSpace (MinimalUscoSpace X Y) := by
    refine ⟨fun {ℱ} hℱ ↦ ?_⟩
    have _ : ℱ.NeBot := hℱ.1
    have hℱ' : Cauchy (Filter.map MinimalUscoSpace.toCompactMap ℱ) :=
      hℱ.map MinimalUscoSpace.isUniformEmbedding_toCompactMap.uniformContinuous
    obtain ⟨C₀, hC₀⟩ := hcms_comp.complete hℱ'
    have hC₀_mem : C₀ ∈ Set.range (MinimalUscoSpace.toCompactMap :
        MinimalUscoSpace X Y → CompactMapSpace X Y) := by
      refine MinimalUscoSpace.isClosedEmbedding_toCompactMap.isClosed_range.mem_of_tendsto hC₀ ?_
      exact Filter.eventually_of_mem Filter.univ_mem fun F _ ↦ ⟨F, rfl⟩
    rcases hC₀_mem with ⟨F₀, rfl⟩
    refine ⟨F₀, ?_⟩
    rw [MinimalUscoSpace.isEmbedding_toCompactMap.nhds_eq_comap, ← Filter.map_le_iff_le_comap]
    exact hC₀
  have hmc_comp : CompleteSpace (MinimalCuscoSpace X Y) := by
    refine ⟨fun {ℱ} hℱ ↦ ?_⟩
    have _ : ℱ.NeBot := hℱ.1
    have hℱ' : Cauchy (Filter.map MinimalCuscoSpace.toMinimalUscoSpace ℱ) :=
      hℱ.map uniformContinuous_toMinimalUscoSpace
    obtain ⟨F₀, hF₀⟩ := hmu_comp.complete hℱ'
    refine ⟨F₀.toMinimalCuscoSpace, ?_⟩
    have hmap : Filter.map MinimalUscoSpace.toMinimalCuscoSpace
        (Filter.map MinimalCuscoSpace.toMinimalUscoSpace ℱ) = ℱ := by
      rw [Filter.map_map]
      simp [Function.comp_def]
    rw [← hmap]
    exact continuous_toMinimalCuscoSpace.continuousAt.tendsto.comp hF₀
  let _ := t2Space_compactMapSpace X Y
  rw [← MinimalCuscoSpace.range_toCompactMap]
  exact MinimalCuscoSpace.isUniformEmbedding_toCompactMap.isUniformInducing
    |>.isComplete_range.isClosed

/-- Concrete witness on `ℝ`: the minimal cusco multifunction
`twoPointMinimalCusco (Set.Ioi (0 : ℝ)) 0 1` evaluates at `0` to the closed interval `[0, 1]`. -/
theorem twoPointMinimalCusco_Ioi_zero_real :
    twoPointMinimalCusco (Set.Ioi (0 : ℝ)) (0 : ℝ) 1 0 = Set.Icc 0 1 := by
  rw [twoPointMinimalCusco_apply, twoPointMinimalUsco_Ioi_zero_real,
    closedConvexHull_pair_eq_segment, segment_eq_Icc zero_le_one]

/-- Concrete witness on `ℂ`: the minimal cusco multifunction
`twoPointMinimalCusco (Set.Ioi (0 : ℝ)) 0 1` evaluates at `0` to the complex line segment
`segment ℝ (0 : ℂ) 1`. -/
theorem twoPointMinimalCusco_Ioi_zero_complex :
    twoPointMinimalCusco (Set.Ioi (0 : ℝ)) (0 : ℂ) 1 0 = segment ℝ (0 : ℂ) 1 := by
  refine twoPointMinimalCusco_of_mem_closure_and_closure_compl (0 : ℂ) 1 isOpen_Ioi ?_ ?_
  · rw [closure_Ioi]
    exact show (0 : ℝ) ∈ Ici 0 from le_rfl
  · rw [closure_Ioi, compl_Ici, closure_Iio]
    exact show (0 : ℝ) ∈ Iic 0 from le_rfl

end HolaNovotnyHomeomorph

attribute [nolint defsWithUnderscore] minimalCuscoSet MinimalCuscoSpace.toCompactMap
  instFunLikeMinimalCuscoSpace MinimalCuscoSpace.compactAt MinimalCuscoSpace.ofMinimalCusco
  MinimalCuscoSpace.instUniformSpace MinimalCuscoSpace.ball constMinimalCusco
  MinimalCuscoSpace.ofFunDiscrete discreteCuscoUniformEquiv twoPointMinimalCusco
  twoPointMinimalCuscoSpace MinimalUscoSpace.toMinimalCuscoSpace
  MinimalCuscoSpace.toMinimalUscoSpace minimalUscoHomeomorphMinimalCusco

end Papers.arxiv_2408_07409
