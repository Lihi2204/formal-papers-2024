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

public import Papers.arxiv_2408_07409.UniformSpaceMu

import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Arzelà--Ascoli Theorem for Spaces of Minimal USCO Maps

This module defines bounded strict diameter `HasBoundedDiamLt`, dense equicontinuity at a point
and globally, and pointwise boundedness for families in `CompactMapSpace X Y` and
`MinimalUscoSpace X Y`. It proves the open-neighborhood refinement characterization of dense
equicontinuity and the full Holá--Holý Arzelà--Ascoli theorem characterizing compact subsets of
`MU(X, Y)` for locally compact `X` and
metric `Y`.

## Main declarations

- `Papers.arxiv_2408_07409.HasBoundedDiamLt`: boundedness-guarded strict diameter bound
  `Bornology.IsBounded S ∧ Metric.diam S < ε` (preventing Mathlib's `diam = 0` junk value on
  unbounded sets).
- `Papers.arxiv_2408_07409.IsDenselyEquicontinuousAt`,
  `Papers.arxiv_2408_07409.IsDenselyEquicontinuous`,
  `Papers.arxiv_2408_07409.IsPointwiseBounded`: dense equicontinuity and pointwise relative
  compactness on `K(Y)^X`.
- `Papers.arxiv_2408_07409.isDenselyEquicontinuousAt_iff_forall_isOpen_nhds`: open-neighborhood
  refinement characterization of dense equicontinuity.
- `Papers.arxiv_2408_07409.MinimalUscoSpace.IsDenselyEquicontinuousAt`,
  `Papers.arxiv_2408_07409.MinimalUscoSpace.IsDenselyEquicontinuous`,
  `Papers.arxiv_2408_07409.MinimalUscoSpace.IsPointwiseBounded`: induced predicates on `MU(X, Y)`.
- `Papers.arxiv_2408_07409.
    MinimalUscoSpace.isCompact_iff_isClosed_and_isDenselyEquicontinuous_and_isPointwiseBounded`:
  the Holá--Holý Arzelà--Ascoli theorem on `MU(X, Y)`.

## Source correspondence

- `main.tex` (`arXiv:2408.07409v1`):
  - Section 2, Definition 2.4 (lines 165--172): `IsDenselyEquicontinuousAt`,
    `IsDenselyEquicontinuous`, `IsPointwiseBounded`.
  - Section 2, Theorem 2.5 (Holá--Holý 2016 Theorem 3.1):
    `MinimalUscoSpace.isCompact_iff_isClosed_and_isDenselyEquicontinuous_and_isPointwiseBounded`.
  - Section 3, Lemma 3.2 (lines 215--230):
    `isDenselyEquicontinuousAt_iff_forall_isOpen_nhds`,
    `MinimalUscoSpace.isDenselyEquicontinuousAt_iff_forall_isOpen_nhds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_07409

open Set Filter Topology TopologicalSpace
open scoped Uniformity

/-! ### Guarded diameter bound, dense equicontinuity, and pointwise boundedness -/

section Definitions

/-- A subset `S` of a pseudometric space has guarded diameter strictly less than `ε` if `S` is
metrically bounded and `Metric.diam S < ε`. The explicit `Bornology.IsBounded S` conjunct prevents
Mathlib's totalized `Metric.diam S = 0` convention on unbounded sets from spuriously satisfying
`< ε` when `0 < ε`. -/
def HasBoundedDiamLt {Y : Type*} [PseudoMetricSpace Y] (S : Set Y) (ε : ℝ) : Prop :=
  Bornology.IsBounded S ∧ Metric.diam S < ε

theorem hasBoundedDiamLt_def {Y : Type*} [PseudoMetricSpace Y] (S : Set Y) (ε : ℝ) :
    HasBoundedDiamLt S ε = (Bornology.IsBounded S ∧ Metric.diam S < ε) := by
  rfl

@[simp, grind =]
theorem hasBoundedDiamLt_iff {Y : Type*} [PseudoMetricSpace Y] {S : Set Y} {ε : ℝ} :
    HasBoundedDiamLt S ε ↔ Bornology.IsBounded S ∧ Metric.diam S < ε := by
  rfl

theorem HasBoundedDiamLt.mono {Y : Type*} [PseudoMetricSpace Y] {S T : Set Y} {ε : ℝ}
    (hT : HasBoundedDiamLt T ε) (hST : S ⊆ T) :
    HasBoundedDiamLt S ε :=
  ⟨hT.1.subset hST, (Metric.diam_mono hST hT.1).trans_lt hT.2⟩

theorem HasBoundedDiamLt.dist_lt {Y : Type*} [PseudoMetricSpace Y] {S : Set Y} {ε : ℝ}
    (hS : HasBoundedDiamLt S ε) {y₁ y₂ : Y} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) :
    dist y₁ y₂ < ε :=
  (Metric.dist_le_diam_of_mem hS.1 hy₁ hy₂).trans_lt hS.2

theorem hasBoundedDiamLt_of_forall_dist_le {Y : Type*} [PseudoMetricSpace Y] {S : Set Y}
    {r ε : ℝ} (hr0 : 0 ≤ r) (hrε : r < ε) (hdist : ∀ y₁ ∈ S, ∀ y₂ ∈ S, dist y₁ y₂ ≤ r) :
    HasBoundedDiamLt S ε := by
  have hbnd : Bornology.IsBounded S := Metric.isBounded_iff.mpr ⟨r, hdist⟩
  exact ⟨hbnd, (Metric.diam_le_of_forall_dist_le hr0 hdist).trans_lt hrε⟩

/-- Image `F(U) = ⋃ x ∈ U, F(x)` of a subset `U ⊆ X` under `F : CompactMapSpace X Y`. -/
def compactSetImage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : CompactMapSpace X Y) (U : Set X) : Set Y :=
  ⋃ x ∈ U, (compactAt F x : Set Y)

theorem compactSetImage_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : CompactMapSpace X Y) (U : Set X) :
    compactSetImage F U = ⋃ x ∈ U, (compactAt F x : Set Y) := by
  rfl

@[simp, grind =]
theorem mem_compactSetImage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : CompactMapSpace X Y} {U : Set X} {y : Y} :
    y ∈ compactSetImage F U ↔ ∃ x ∈ U, y ∈ (compactAt F x : Set Y) := by
  simp [compactSetImage_def]

theorem compactSetImage_mono {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : CompactMapSpace X Y) {U V : Set X} (hUV : U ⊆ V) :
    compactSetImage F U ⊆ compactSetImage F V :=
  biUnion_mono hUV fun _ _ ↦ Subset.rfl

/-- A family `𝓕 ⊆ K(Y)^X` is densely equicontinuous at `x : X` if for every `ε > 0` there exists a
finite family `𝒰` of open subsets of `X` such that `x ∈ interior (closure (⋃₀ 𝒰))` and every
`F ∈ 𝓕` and `U ∈ 𝒰` satisfy `HasBoundedDiamLt (compactSetImage F U) ε`. -/
def IsDenselyEquicontinuousAt {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (𝓕 : Set (CompactMapSpace X Y)) (x : X) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ 𝒰 : Finset (Set X), (∀ U ∈ 𝒰, IsOpen U) ∧
      x ∈ interior (closure (⋃ U ∈ 𝒰, U)) ∧
      ∀ F ∈ 𝓕, ∀ U ∈ 𝒰, HasBoundedDiamLt (compactSetImage F U) ε

theorem isDenselyEquicontinuousAt_def {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (𝓕 : Set (CompactMapSpace X Y)) (x : X) :
    IsDenselyEquicontinuousAt 𝓕 x =
      (∀ ε : ℝ, 0 < ε →
        ∃ 𝒰 : Finset (Set X), (∀ U ∈ 𝒰, IsOpen U) ∧
          x ∈ interior (closure (⋃ U ∈ 𝒰, U)) ∧
          ∀ F ∈ 𝓕, ∀ U ∈ 𝒰, HasBoundedDiamLt (compactSetImage F U) ε) := by
  rfl

@[simp, grind =]
theorem isDenselyEquicontinuousAt_iff {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {𝓕 : Set (CompactMapSpace X Y)} {x : X} :
    IsDenselyEquicontinuousAt 𝓕 x ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ 𝒰 : Finset (Set X), (∀ U ∈ 𝒰, IsOpen U) ∧
          x ∈ interior (closure (⋃ U ∈ 𝒰, U)) ∧
          ∀ F ∈ 𝓕, ∀ U ∈ 𝒰, HasBoundedDiamLt (compactSetImage F U) ε := by
  rfl

/-- A family `𝓕 ⊆ K(Y)^X` is densely equicontinuous if it is densely equicontinuous at every point
`x : X`. -/
def IsDenselyEquicontinuous {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (𝓕 : Set (CompactMapSpace X Y)) : Prop :=
  ∀ x : X, IsDenselyEquicontinuousAt 𝓕 x

theorem isDenselyEquicontinuous_def {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (𝓕 : Set (CompactMapSpace X Y)) :
    IsDenselyEquicontinuous 𝓕 = ∀ x : X, IsDenselyEquicontinuousAt 𝓕 x := by
  rfl

@[simp, grind =]
theorem isDenselyEquicontinuous_iff {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {𝓕 : Set (CompactMapSpace X Y)} :
    IsDenselyEquicontinuous 𝓕 ↔ ∀ x : X, IsDenselyEquicontinuousAt 𝓕 x := by
  rfl

/-- A family `𝓕 ⊆ K(Y)^X` is pointwise bounded if for every `x : X`, the closure in `Y` of
`⋃ F ∈ 𝓕, F(x)` is compact. -/
def IsPointwiseBounded {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (𝓕 : Set (CompactMapSpace X Y)) : Prop :=
  ∀ x : X, IsCompact (closure (⋃ F ∈ 𝓕, (compactAt F x : Set Y)))

theorem isPointwiseBounded_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (𝓕 : Set (CompactMapSpace X Y)) :
    IsPointwiseBounded 𝓕 = ∀ x : X, IsCompact (closure (⋃ F ∈ 𝓕, (compactAt F x : Set Y))) := by
  rfl

@[simp, grind =]
theorem isPointwiseBounded_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {𝓕 : Set (CompactMapSpace X Y)} :
    IsPointwiseBounded 𝓕 ↔ ∀ x : X, IsCompact (closure (⋃ F ∈ 𝓕, (compactAt F x : Set Y))) := by
  rfl

end Definitions

/-! ### Open-neighborhood refinement lemma -/

section DenselyLemma

/-- Lemma 3.2: `𝓕 ⊆ K(Y)^X` is densely equicontinuous at `x : X` if and
only if for every `ε > 0` and every open neighborhood `O` of `x` there is a finite family `𝒰` of
open subsets of `X` such that `x ∈ interior (closure (⋃ U ∈ 𝒰, U))`, `x ∈ closure U` and `U ⊆ O`
for all `U ∈ 𝒰`, and `diam F(U) < ε` for all `F ∈ 𝓕` and `U ∈ 𝒰`. -/
theorem isDenselyEquicontinuousAt_iff_forall_isOpen_nhds {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {𝓕 : Set (CompactMapSpace X Y)} {x : X} :
    IsDenselyEquicontinuousAt 𝓕 x ↔
      ∀ ε : ℝ, 0 < ε → ∀ O : Set X, IsOpen O → x ∈ O →
        ∃ 𝒰 : Finset (Set X), (∀ U ∈ 𝒰, IsOpen U) ∧
          x ∈ interior (closure (⋃ U ∈ 𝒰, U)) ∧
          (∀ U ∈ 𝒰, x ∈ closure U ∧ U ⊆ O) ∧
          ∀ F ∈ 𝓕, ∀ U ∈ 𝒰, HasBoundedDiamLt (compactSetImage F U) ε := by
  classical
  constructor
  · intro h𝓕 ε hε O hO hxO
    obtain ⟨𝒰, h𝒰open, hxint, hdiam⟩ := h𝓕 ε hε
    obtain ⟨V, hVsub, hVo, hxV⟩ := mem_interior.mp hxint
    let B : Finset (Set X) := 𝒰.filter fun U ↦ x ∈ closure U
    let A : Finset (Set X) := 𝒰.filter fun U ↦ x ∉ closure U
    let 𝒰' : Finset (Set X) := B.image fun U ↦ O ∩ U
    refine ⟨𝒰', ?_, ?_, ?_, ?_⟩
    · intro W hW
      rcases Finset.mem_image.mp hW with ⟨U, hUB, rfl⟩
      exact hO.inter (h𝒰open U (Finset.mem_of_mem_filter U hUB))
    · rw [mem_interior]
      let W₀ : Set X := O ∩ V ∩ ⋂ U ∈ A, (closure U)ᶜ
      have hW₀_open : IsOpen W₀ :=
        (hO.inter hVo).inter (A.finite_toSet.isOpen_biInter fun _ _ ↦ isClosed_closure.isOpen_compl)
      have hxW₀ : x ∈ W₀ := ⟨⟨hxO, hxV⟩, mem_iInter₂.mpr fun U hUA ↦ (Finset.mem_filter.mp hUA).2⟩
      refine ⟨W₀, fun z hz ↦ ?_, hW₀_open, hxW₀⟩
      have hzO : z ∈ O := hz.1.1
      have hzcl : z ∈ closure (⋃ U ∈ (𝒰 : Set (Set X)), U) := hVsub hz.1.2
      rw [𝒰.finite_toSet.closure_biUnion] at hzcl
      obtain ⟨U, hU𝒰, hzU⟩ := mem_iUnion₂.mp hzcl
      have hxclU : x ∈ closure U := by
        by_contra hxnot
        have hzcompl : z ∈ (closure U)ᶜ :=
          mem_iInter₂.mp hz.2 U (Finset.mem_filter.mpr ⟨hU𝒰, hxnot⟩)
        exact hzcompl hzU
      have hUB : U ∈ B := Finset.mem_filter.mpr ⟨hU𝒰, hxclU⟩
      have hzOU : z ∈ closure (O ∩ U) := hO.inter_closure ⟨hzO, hzU⟩
      refine closure_mono ?_ hzOU
      exact subset_biUnion_of_mem (s := (𝒰' : Set (Set X))) (u := id)
        (Finset.mem_image_of_mem _ hUB)
    · intro W hW
      rcases Finset.mem_image.mp hW with ⟨U, hUB, rfl⟩
      exact ⟨hO.inter_closure ⟨hxO, (Finset.mem_filter.mp hUB).2⟩, inter_subset_left⟩
    · intro F hF W hW
      rcases Finset.mem_image.mp hW with ⟨U, hUB, rfl⟩
      exact (hdiam F hF U (Finset.mem_of_mem_filter U hUB)).mono
        (compactSetImage_mono F inter_subset_right)
  · intro h ε hε
    obtain ⟨𝒰, h𝒰open, hxint, -, hdiam⟩ := h ε hε Set.univ isOpen_univ (mem_univ x)
    exact ⟨𝒰, h𝒰open, hxint, hdiam⟩

end DenselyLemma

/-! ### `MU(X, Y)` predicates and the Holá--Holý Arzelà--Ascoli theorem -/

section MinimalUscoArzela

/-- Dense equicontinuity of `𝓕 ⊆ MU(X, Y)` at `x : X`, defined via the canonical embedding into
`CompactMapSpace X Y`. -/
def MinimalUscoSpace.IsDenselyEquicontinuousAt {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] (𝓕 : Set (MinimalUscoSpace X Y)) (x : X) : Prop :=
  Papers.arxiv_2408_07409.IsDenselyEquicontinuousAt (MinimalUscoSpace.toCompactMap '' 𝓕) x

theorem MinimalUscoSpace.isDenselyEquicontinuousAt_def {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] (𝓕 : Set (MinimalUscoSpace X Y)) (x : X) :
    MinimalUscoSpace.IsDenselyEquicontinuousAt 𝓕 x =
      Papers.arxiv_2408_07409.IsDenselyEquicontinuousAt
        (MinimalUscoSpace.toCompactMap '' 𝓕) x := by
  rfl

@[simp, grind =]
theorem MinimalUscoSpace.isDenselyEquicontinuousAt_iff {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {𝓕 : Set (MinimalUscoSpace X Y)} {x : X} :
    MinimalUscoSpace.IsDenselyEquicontinuousAt 𝓕 x ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ 𝒰 : Finset (Set X), (∀ U ∈ 𝒰, IsOpen U) ∧
          x ∈ interior (closure (⋃ U ∈ 𝒰, U)) ∧
          ∀ F ∈ 𝓕, ∀ U ∈ 𝒰, HasBoundedDiamLt (⋃ z ∈ U, F z) ε := by
  rw [MinimalUscoSpace.isDenselyEquicontinuousAt_def,
    Papers.arxiv_2408_07409.isDenselyEquicontinuousAt_iff]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    compactSetImage_def, MinimalUscoSpace.coe_compactAt_toCompactMap]

/-- Global dense equicontinuity of `𝓕 ⊆ MU(X, Y)`. -/
def MinimalUscoSpace.IsDenselyEquicontinuous {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] (𝓕 : Set (MinimalUscoSpace X Y)) : Prop :=
  ∀ x : X, MinimalUscoSpace.IsDenselyEquicontinuousAt 𝓕 x

theorem MinimalUscoSpace.isDenselyEquicontinuous_def {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] (𝓕 : Set (MinimalUscoSpace X Y)) :
    MinimalUscoSpace.IsDenselyEquicontinuous 𝓕 =
      ∀ x : X, MinimalUscoSpace.IsDenselyEquicontinuousAt 𝓕 x := by
  rfl

@[simp, grind =]
theorem MinimalUscoSpace.isDenselyEquicontinuous_iff {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {𝓕 : Set (MinimalUscoSpace X Y)} :
    MinimalUscoSpace.IsDenselyEquicontinuous 𝓕 ↔
      ∀ x : X, MinimalUscoSpace.IsDenselyEquicontinuousAt 𝓕 x := by
  rfl

/-- Pointwise relative compactness of `𝓕 ⊆ MU(X, Y)`. -/
def MinimalUscoSpace.IsPointwiseBounded {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (𝓕 : Set (MinimalUscoSpace X Y)) : Prop :=
  ∀ x : X, IsCompact (closure (⋃ F ∈ 𝓕, F x))

theorem MinimalUscoSpace.isPointwiseBounded_def {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (𝓕 : Set (MinimalUscoSpace X Y)) :
    MinimalUscoSpace.IsPointwiseBounded 𝓕 = ∀ x : X, IsCompact (closure (⋃ F ∈ 𝓕, F x)) := by
  rfl

@[simp, grind =]
theorem MinimalUscoSpace.isPointwiseBounded_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {𝓕 : Set (MinimalUscoSpace X Y)} :
    MinimalUscoSpace.IsPointwiseBounded 𝓕 ↔ ∀ x : X, IsCompact (closure (⋃ F ∈ 𝓕, F x)) := by
  rfl

/-- Open-neighborhood refinement characterization of dense equicontinuity for `𝓕 ⊆ MU(X, Y)`. -/
theorem MinimalUscoSpace.isDenselyEquicontinuousAt_iff_forall_isOpen_nhds {X Y : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Y] {𝓕 : Set (MinimalUscoSpace X Y)} {x : X} :
    MinimalUscoSpace.IsDenselyEquicontinuousAt 𝓕 x ↔
      ∀ ε : ℝ, 0 < ε → ∀ O : Set X, IsOpen O → x ∈ O →
        ∃ 𝒰 : Finset (Set X), (∀ U ∈ 𝒰, IsOpen U) ∧
          x ∈ interior (closure (⋃ U ∈ 𝒰, U)) ∧
          (∀ U ∈ 𝒰, x ∈ closure U ∧ U ⊆ O) ∧
          ∀ F ∈ 𝓕, ∀ U ∈ 𝒰, HasBoundedDiamLt (⋃ z ∈ U, F z) ε := by
  rw [MinimalUscoSpace.isDenselyEquicontinuousAt_def,
    Papers.arxiv_2408_07409.isDenselyEquicontinuousAt_iff_forall_isOpen_nhds]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    compactSetImage_def, MinimalUscoSpace.coe_compactAt_toCompactMap]

private lemma continuous_compactAt_eval {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    (x : X) :
    Continuous (fun F : MinimalUscoSpace X Y ↦ F.compactAt x) := by
  have heq : (fun F : MinimalUscoSpace X Y ↦ F.compactAt x) =
      ((Function.eval x : (X → NonemptyCompacts Y) → NonemptyCompacts Y) ∘
        UniformOnFun.toFun {K : Set X | IsCompact K}) ∘ MinimalUscoSpace.toCompactMap := by
    funext F
    dsimp only [Function.comp_apply, Function.eval]
    exact SetLike.coe_injective
      ((MinimalUscoSpace.coe_compactAt F x).trans
        ((MinimalUscoSpace.coe_compactAt_toCompactMap F x).symm.trans
          (by rw [compactAt_def])))
  rw [heq]
  have heval : UniformContinuous
      ((Function.eval x : (X → NonemptyCompacts Y) → NonemptyCompacts Y) ∘
        UniformOnFun.toFun {K : Set X | IsCompact K}) :=
    UniformOnFun.uniformContinuous_eval_of_mem _ _ (mem_singleton x) isCompact_singleton
  exact heval.continuous.comp MinimalUscoSpace.continuous_toCompactMap

/-- For a single minimal USCO map `G` into a metric space `Y`, any compact subset `K ⊆ X`, any open
subset `W ⊆ interior K`, and any `r > 0`, there exists a finite family `𝒱` of open subsets of `W`
whose union is dense in `W` and on each of which `G` has guarded diameter `< r`. -/
private lemma exists_finset_open_dense_diam_lt_single {X Y : Type*} [TopologicalSpace X]
    [MetricSpace Y] (G : MinimalUscoSpace X Y) {K W : Set X} (hK : IsCompact K) (hW : IsOpen W)
    (hWK : W ⊆ interior K) {r : ℝ} (hr : 0 < r) :
    ∃ 𝒱 : Finset (Set X), (∀ V ∈ 𝒱, IsOpen V ∧ V ⊆ W) ∧
      W ⊆ closure (⋃ V ∈ 𝒱, V) ∧
      ∀ V ∈ 𝒱, HasBoundedDiamLt (⋃ z ∈ V, G z) r := by
  classical
  have hGK : IsCompact (⋃ x ∈ K, G x) := G.isUsco.isCompact_biUnion hK
  obtain ⟨s, hs, hcov⟩ := Metric.totallyBounded_iff.mp hGK.totallyBounded (r / 4) (by positivity)
  let V_of : Y → Set X := fun y ↦
    W ∩ {z : X | G z ⊆ Metric.ball y (r / 3)}
  have hV_open : ∀ y : Y, IsOpen (V_of y) := fun y ↦ by
    refine hW.inter ?_
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨U, hU, hzU, hGU⟩ :=
      upperHemicontinuous_iff_exists_isOpen.mp G.isUsco.upperHemicontinuous
        z (Metric.ball y (r / 3)) Metric.isOpen_ball hz
    exact ⟨U, fun w hw ↦ iUnion₂_subset_iff.mp hGU w hw, hU, hzU⟩
  let 𝒱 : Finset (Set X) := hs.toFinset.image V_of
  refine ⟨𝒱, ?_, ?_, ?_⟩
  · intro V hV
    rcases Finset.mem_image.mp hV with ⟨y, -, rfl⟩
    exact ⟨hV_open y, inter_subset_left⟩
  · intro x hxW
    rw [mem_closure_iff]
    intro O hO hxO
    obtain ⟨z₀, hz₀G⟩ := G.nonempty x
    have hz₀GK : z₀ ∈ ⋃ z ∈ K, G z := mem_biUnion (interior_subset (hWK hxW)) hz₀G
    obtain ⟨y, hys, hz₀y⟩ := mem_iUnion₂.mp (hcov hz₀GK)
    obtain ⟨O', hO', ⟨x', hx'O'⟩, hO'sub, hGO'⟩ :=
      G.isMinimalUsco.exists_isOpen_subset_of_inter_nonempty (hO.inter hW)
        (Metric.isOpen_ball (x := y) (ε := r / 3))
        ⟨x, ⟨hxO, hxW⟩, z₀, hz₀G,
          Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hz₀y) (by linarith))⟩
    refine ⟨x', (hO'sub hx'O').1, ?_⟩
    refine mem_biUnion (Finset.mem_image_of_mem V_of (hs.mem_toFinset.mpr hys)) ?_
    exact ⟨(hO'sub hx'O').2, hGO' x' hx'O'⟩
  · intro V hV
    rcases Finset.mem_image.mp hV with ⟨y, -, rfl⟩
    refine hasBoundedDiamLt_of_forall_dist_le (r := 2 * (r / 3)) (by positivity) (by linarith) ?_
    intro y₁ hy₁ y₂ hy₂
    obtain ⟨z₁, hz₁, hy₁G⟩ := mem_iUnion₂.mp hy₁
    obtain ⟨z₂, hz₂, hy₂G⟩ := mem_iUnion₂.mp hy₂
    have hd₁ : dist y₁ y < r / 3 := Metric.mem_ball.mp (hz₁.2 hy₁G)
    have hd₂ : dist y₂ y < r / 3 := Metric.mem_ball.mp (hz₂.2 hy₂G)
    calc
      dist y₁ y₂ ≤ dist y₁ y + dist y y₂ := dist_triangle y₁ y y₂
      _ = dist y₁ y + dist y₂ y := by rw [dist_comm y y₂]
      _ ≤ r / 3 + r / 3 := add_le_add hd₁.le hd₂.le
      _ = 2 * (r / 3) := by ring

/-- A finite family of minimal USCO maps on a locally compact space `X` into a metric space `Y` is
densely equicontinuous at every point `x : X`. -/
private lemma isDenselyEquicontinuousAt_finset {X Y : Type*} [TopologicalSpace X]
    [MetricSpace Y]
    (t : Finset (MinimalUscoSpace X Y)) (x : X) {K : Set X} (hK : IsCompact K)
    (hxK : x ∈ interior K) {r : ℝ} (hr : 0 < r) :
    ∃ 𝒰 : Finset (Set X), (∀ U ∈ 𝒰, IsOpen U ∧ U ⊆ interior K) ∧
      x ∈ interior (closure (⋃ U ∈ 𝒰, U)) ∧
      ∀ G ∈ t, ∀ U ∈ 𝒰, HasBoundedDiamLt (⋃ z ∈ U, G z) r := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨{interior K}, ?_, ?_, fun _ hG ↦ False.elim (by simp at hG)⟩
    · intro U hU
      rw [Finset.mem_singleton] at hU
      subst hU
      exact ⟨isOpen_interior, Subset.rfl⟩
    · simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
      exact interior_mono subset_closure (by simpa only [interior_interior] using hxK)
  | @insert G s hGs ih =>
    obtain ⟨𝒰₀, h𝒰₀_open, hxint₀, hdiam₀⟩ := ih
    have hV_ex : ∀ U : 𝒰₀, ∃ 𝒱 : Finset (Set X),
        (∀ V ∈ 𝒱, IsOpen V ∧ V ⊆ U.1) ∧ U.1 ⊆ closure (⋃ V ∈ 𝒱, V) ∧
        ∀ V ∈ 𝒱, HasBoundedDiamLt (⋃ z ∈ V, G z) r :=
      fun U ↦ exists_finset_open_dense_diam_lt_single G hK (h𝒰₀_open U.1 U.2).1
        (h𝒰₀_open U.1 U.2).2 hr
    choose 𝒱 h𝒱_open h𝒱_dense h𝒱_diam using hV_ex
    let 𝒰 : Finset (Set X) := 𝒰₀.attach.biUnion 𝒱
    refine ⟨𝒰, ?_, ?_, ?_⟩
    · intro V hV
      rcases Finset.mem_biUnion.mp hV with ⟨U, -, hV𝒱⟩
      exact ⟨(h𝒱_open U V hV𝒱).1, (h𝒱_open U V hV𝒱).2.trans (h𝒰₀_open U.1 U.2).2⟩
    · refine interior_mono (closure_minimal ?_ isClosed_closure) hxint₀
      refine iUnion₂_subset fun U hU ↦ (h𝒱_dense ⟨U, hU⟩).trans (closure_mono ?_)
      refine iUnion₂_subset fun V hV ↦
        subset_biUnion_of_mem (s := (𝒰 : Set (Set X))) (u := id) ?_
      exact Finset.mem_biUnion.mpr ⟨⟨U, hU⟩, Finset.mem_attach _ _, hV⟩
    · intro F hF V hV
      rcases Finset.mem_biUnion.mp hV with ⟨U, -, hV𝒱⟩
      rcases Finset.mem_insert.mp hF with rfl | hFs
      · exact h𝒱_diam U V hV𝒱
      · exact (hdiam₀ F hFs U.1 U.2).mono
          (biUnion_mono (h𝒱_open U V hV𝒱).2 fun _ _ ↦ Subset.rfl)

private lemma isDenselyEquicontinuous_of_isCompact {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [MetricSpace Y] {𝓕 : Set (MinimalUscoSpace X Y)}
    (h𝓕 : IsCompact 𝓕) :
    MinimalUscoSpace.IsDenselyEquicontinuous 𝓕 := by
  classical
  rw [MinimalUscoSpace.isDenselyEquicontinuous_iff]
  intro x
  rw [MinimalUscoSpace.isDenselyEquicontinuousAt_iff]
  intro ε hε
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  have hxintK : x ∈ interior K := mem_interior_iff_mem_nhds.mpr hxK
  have htb : TotallyBounded 𝓕 := h𝓕.totallyBounded
  have hent : {p : MinimalUscoSpace X Y × MinimalUscoSpace X Y |
      ∀ z ∈ K, Metric.hausdorffDist (p.1 z) (p.2 z) < ε / 4} ∈
      𝓤 (MinimalUscoSpace X Y) :=
    MinimalUscoSpace.hasBasis_uniformity.mem_of_mem (i := (K, ε / 4))
      ⟨hK, by positivity⟩
  obtain ⟨t, ht𝓕, htfin, hcov⟩ := totallyBounded_iff_subset.mp htb _ hent
  obtain ⟨𝒰, h𝒰open, hxint, hdiam⟩ :=
    isDenselyEquicontinuousAt_finset htfin.toFinset x hK hxintK (r := ε / 4) (by positivity)
  refine ⟨𝒰, fun U hU ↦ (h𝒰open U hU).1, hxint, fun F hF U hU ↦ ?_⟩
  obtain ⟨G, hGt, hFG⟩ := mem_iUnion₂.mp (hcov hF)
  have hGdiam := hdiam G (htfin.mem_toFinset.mpr hGt) U hU
  refine hasBoundedDiamLt_of_forall_dist_le (r := 3 * (ε / 4)) (by positivity) (by linarith) ?_
  intro y₁ hy₁ y₂ hy₂
  obtain ⟨z₁, hz₁U, hy₁F⟩ := mem_iUnion₂.mp hy₁
  obtain ⟨z₂, hz₂U, hy₂F⟩ := mem_iUnion₂.mp hy₂
  have hz₁K : z₁ ∈ K := interior_subset ((h𝒰open U hU).2 hz₁U)
  have hz₂K : z₂ ∈ K := interior_subset ((h𝒰open U hU).2 hz₂U)
  have hfin₁ : Metric.hausdorffEDist (F z₁) (G z₁) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (F.nonempty z₁) (G.nonempty z₁) (F.isCompact z₁).isBounded (G.isCompact z₁).isBounded
  have hfin₂ : Metric.hausdorffEDist (F z₂) (G z₂) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (F.nonempty z₂) (G.nonempty z₂) (F.isCompact z₂).isBounded (G.isCompact z₂).isBounded
  obtain ⟨w₁, hw₁G, hdw₁⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt hy₁F (hFG z₁ hz₁K) hfin₁
  obtain ⟨w₂, hw₂G, hdw₂⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt hy₂F (hFG z₂ hz₂K) hfin₂
  have hw₁U : w₁ ∈ ⋃ z ∈ U, G z := mem_biUnion hz₁U hw₁G
  have hw₂U : w₂ ∈ ⋃ z ∈ U, G z := mem_biUnion hz₂U hw₂G
  have hw₁₂ : dist w₁ w₂ < ε / 4 := hGdiam.dist_lt hw₁U hw₂U
  calc
    dist y₁ y₂ ≤ dist y₁ w₁ + dist w₁ w₂ + dist w₂ y₂ := dist_triangle4 y₁ w₁ w₂ y₂
    _ = dist y₁ w₁ + dist w₁ w₂ + dist y₂ w₂ := by rw [dist_comm w₂ y₂]
    _ ≤ ε / 4 + ε / 4 + ε / 4 := add_le_add (add_le_add hdw₁.le hw₁₂.le) hdw₂.le
    _ = 3 * (ε / 4) := by ring

private lemma isPointwiseBounded_of_isCompact {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    {𝓕 : Set (MinimalUscoSpace X Y)} (h𝓕 : IsCompact 𝓕) :
    MinimalUscoSpace.IsPointwiseBounded 𝓕 := by
  rw [MinimalUscoSpace.isPointwiseBounded_iff]
  intro x
  let S : Set (NonemptyCompacts Y) := (fun F : MinimalUscoSpace X Y ↦ F.compactAt x) '' 𝓕
  have hS : IsCompact S := h𝓕.image (continuous_compactAt_eval x)
  have hU : IsCompact (⋃ K ∈ S, (K : Set Y)) :=
    NonemptyCompacts.isCompact_biUnion_coe_of_isCompact hS
  have heq : (⋃ K ∈ S, (K : Set Y)) = ⋃ F ∈ 𝓕, F x := by
    ext y
    simp [S]
  rw [← heq, hU.isClosed.closure_eq]
  exact hU

private lemma totallyBounded_of_isDenselyEquicontinuous_of_isPointwiseBounded {X Y : Type*}
    [TopologicalSpace X] [MetricSpace Y]
    {𝓕 : Set (MinimalUscoSpace X Y)} (heq : MinimalUscoSpace.IsDenselyEquicontinuous 𝓕)
    (hpb : MinimalUscoSpace.IsPointwiseBounded 𝓕) :
    TotallyBounded (MinimalUscoSpace.toCompactMap '' 𝓕) := by
  classical
  rw [MinimalUscoSpace.isDenselyEquicontinuous_iff] at heq
  rw [MinimalUscoSpace.isPointwiseBounded_iff] at hpb
  rw [(hasBasis_uniformity_compactMapSpace X Y).totallyBounded_iff]
  rintro ⟨K, ε⟩ ⟨hK, hε⟩
  have hcov_x : ∀ x : K, ∃ 𝒰 : Finset (Set X), (∀ U ∈ 𝒰, IsOpen U) ∧
      x.1 ∈ interior (closure (⋃ U ∈ 𝒰, U)) ∧
      ∀ F ∈ 𝓕, ∀ U ∈ 𝒰, HasBoundedDiamLt (⋃ z ∈ U, F z) (ε / 6) :=
    fun x ↦ MinimalUscoSpace.isDenselyEquicontinuousAt_iff.mp (heq x.1) (ε / 6) (by positivity)
  choose 𝒰 h𝒰open hxint hdiam using hcov_x
  let O_of : K → Set X := fun x ↦ interior (closure (⋃ U ∈ 𝒰 x, U))
  obtain ⟨sK, hsK⟩ := hK.elim_finite_subcover O_of (fun _ ↦ isOpen_interior)
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxint ⟨x, hx⟩⟩
  let 𝒲 : Finset (Set X) := (sK.biUnion 𝒰).filter Set.Nonempty
  have h𝒲_open : ∀ W ∈ 𝒲, IsOpen W := fun W hW ↦ by
    rcases Finset.mem_biUnion.mp (Finset.mem_of_mem_filter W hW) with ⟨x, -, hW𝒰⟩
    exact h𝒰open x W hW𝒰
  have h𝒲_diam : ∀ F ∈ 𝓕, ∀ W ∈ 𝒲, HasBoundedDiamLt (⋃ z ∈ W, F z) (ε / 6) := fun F hF W hW ↦ by
    rcases Finset.mem_biUnion.mp (Finset.mem_of_mem_filter W hW) with ⟨x, -, hW𝒰⟩
    exact hdiam x F hF W hW𝒰
  choose xW hxW using fun W : 𝒲 ↦ (Finset.mem_filter.mp W.2).2
  have htb_W : ∀ W : 𝒲, ∃ tW : Finset (NonemptyCompacts Y),
      ∀ F ∈ 𝓕, ∃ L ∈ tW, Metric.hausdorffDist (F (xW W)) (L : Set Y) < ε / 6 := by
    intro W
    have hcomp_W : IsCompact {L : NonemptyCompacts Y |
        (L : Set Y) ⊆ closure (⋃ F ∈ 𝓕, F (xW W))} :=
      NonemptyCompacts.isCompact_subsets_of_isCompact (hpb (xW W))
    have hent_Y : Prod.map (↑) (↑) ⁻¹'
        hausdorffEntourage {p : Y × Y | dist p.1 p.2 < ε / 6} ∈ 𝓤 (NonemptyCompacts Y) :=
      Metric.uniformity_basis_dist.uniformity_nonemptyCompacts.mem_of_mem (i := ε / 6)
        (by positivity)
    obtain ⟨t₀, -, ht₀_fin, ht₀_cov⟩ :=
      totallyBounded_iff_subset.mp hcomp_W.totallyBounded _ hent_Y
    refine ⟨ht₀_fin.toFinset, fun F hF ↦ ?_⟩
    have hmem : F.compactAt (xW W) ∈ {L : NonemptyCompacts Y |
        (L : Set Y) ⊆ closure (⋃ G ∈ 𝓕, G (xW W))} := by
      rw [Set.mem_ofPred_eq, MinimalUscoSpace.coe_compactAt]
      exact (subset_biUnion_of_mem (u := fun G : MinimalUscoSpace X Y ↦ G (xW W)) hF).trans
        subset_closure
    obtain ⟨L, hLt₀, hFL⟩ := mem_iUnion₂.mp (ht₀_cov hmem)
    rw [Set.mem_ofPred_eq, Set.mem_preimage, Prod.map_apply] at hFL
    refine ⟨L, ht₀_fin.mem_toFinset.mpr hLt₀, ?_⟩
    have hdistL : Metric.hausdorffDist (F.compactAt (xW W) : Set Y) (L : Set Y) < ε / 6 :=
      mem_hausdorffEntourage_dist_iff.mp hFL
    rwa [MinimalUscoSpace.coe_compactAt] at hdistL
  choose tW htW using htb_W
  let P := ∀ W : 𝒲, {L // L ∈ tW W}
  have : Fintype P := Pi.instFintype
  let cell : P → Set (MinimalUscoSpace X Y) := fun p ↦
    {F ∈ 𝓕 | ∀ W : 𝒲, Metric.hausdorffDist (F (xW W)) ((p W).1 : Set Y) < ε / 6}
  let P_ne : Finset P := Finset.univ.filter fun p ↦ (cell p).Nonempty
  choose rep hrep using fun p : P_ne ↦ (Finset.mem_filter.mp p.2).2
  let T : Set (CompactMapSpace X Y) :=
    Set.range fun p : P_ne ↦ (rep p).toCompactMap
  refine ⟨T, Set.finite_range _, fun G hG ↦ ?_⟩
  rcases hG with ⟨F, hF, rfl⟩
  choose L_of hL_mem hL_dist using fun W : 𝒲 ↦ htW W F hF
  let pF : P := fun W ↦ ⟨L_of W, hL_mem W⟩
  have hpF_ne : pF ∈ P_ne := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ pF, ⟨F, hF, fun W ↦ hL_dist W⟩⟩
  let q : P_ne := ⟨pF, hpF_ne⟩
  have hrep_q := hrep q
  refine mem_iUnion₂.mpr ⟨(rep q).toCompactMap, ⟨q, rfl⟩, ?_⟩
  rw [Set.mem_ofPred_eq, mem_compactConvergenceEntourage]
  intro x hxK
  obtain ⟨x₀, hx₀_sK, hx_int⟩ := mem_iUnion₂.mp (hsK hxK)
  have hclose : ∀ M₁ M₂ : MinimalUscoSpace X Y,
      M₁ ∈ cell pF → M₂ ∈ cell pF → ∀ y₁ ∈ M₁ x, ∃ y₂ ∈ M₂ x, dist y₁ y₂ < ε := by
    intro M₁ M₂ hM₁ hM₂ y₁ hy₁
    let U₂_set : Set Y := ⋃ y₂ ∈ M₂ x, Metric.ball y₂ (ε / 8)
    have hU₂_open : IsOpen U₂_set := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    have hM₂_sub : M₂ x ⊆ U₂_set := fun y₂ hy₂ ↦
      mem_biUnion hy₂ (Metric.mem_ball_self (by positivity))
    obtain ⟨U₂, hU₂o, hxU₂, hM₂U₂⟩ :=
      upperHemicontinuous_iff_exists_isOpen.mp M₂.isUsco.upperHemicontinuous x U₂_set
        hU₂_open hM₂_sub
    obtain ⟨O', hO'o, ⟨x', hx'O'⟩, hO'sub, hM₁O'⟩ :=
      M₁.isMinimalUsco.exists_isOpen_subset_of_inter_nonempty
        (isOpen_interior.inter hU₂o) (Metric.isOpen_ball (x := y₁) (ε := ε / 8))
        ⟨x, ⟨hx_int, hxU₂⟩, y₁, hy₁, Metric.mem_ball_self (by positivity)⟩
    obtain ⟨z, hzO', hzU_union⟩ :=
      mem_closure_iff.mp (interior_subset (hO'sub hx'O').1) O' hO'o hx'O'
    obtain ⟨U, hU_mem, hzU⟩ := mem_iUnion₂.mp hzU_union
    have hW : U ∈ 𝒲 :=
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x₀, hx₀_sK, hU_mem⟩, ⟨z, hzU⟩⟩
    let W : 𝒲 := ⟨U, hW⟩
    obtain ⟨w₁, hw₁⟩ := M₁.nonempty z
    obtain ⟨w₁', hw₁'⟩ := M₁.nonempty (xW W)
    have hd1 : dist y₁ w₁ < ε / 8 := by
      rw [dist_comm]
      exact Metric.mem_ball.mp (hM₁O' z hzO' hw₁)
    have hd2 : dist w₁ w₁' < ε / 6 :=
      (h𝒲_diam M₁ hM₁.1 U hW).dist_lt (mem_biUnion hzU hw₁) (mem_biUnion (hxW W) hw₁')
    have hfin₁ : Metric.hausdorffEDist (M₁ (xW W)) ((pF W).1 : Set Y) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (M₁.nonempty _) (pF W).1.nonempty (M₁.isCompact _).isBounded (pF W).1.isCompact.isBounded
    obtain ⟨l, hl, hd3⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hw₁' (hM₁.2 W) hfin₁
    have hM₂_W : Metric.hausdorffDist ((pF W).1 : Set Y) (M₂ (xW W)) < ε / 6 := by
      rw [Metric.hausdorffDist_comm]
      exact hM₂.2 W
    have hfin₂ : Metric.hausdorffEDist ((pF W).1 : Set Y) (M₂ (xW W)) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (pF W).1.nonempty (M₂.nonempty _) (pF W).1.isCompact.isBounded (M₂.isCompact _).isBounded
    obtain ⟨w₂', hw₂', hd4⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hl hM₂_W hfin₂
    obtain ⟨w₂'', hw₂''⟩ := M₂.nonempty z
    have hd5 : dist w₂' w₂'' < ε / 6 :=
      (h𝒲_diam M₂ hM₂.1 U hW).dist_lt (mem_biUnion (hxW W) hw₂') (mem_biUnion hzU hw₂'')
    have hw₂''_U₂ : w₂'' ∈ U₂_set := hM₂U₂ (mem_biUnion (hO'sub hzO').2 hw₂'')
    obtain ⟨y₂, hy₂, hd6'⟩ := mem_iUnion₂.mp hw₂''_U₂
    have hd6 : dist w₂'' y₂ < ε / 8 := Metric.mem_ball.mp hd6'
    refine ⟨y₂, hy₂, ?_⟩
    have hsum : dist y₁ y₂ ≤
        (dist y₁ w₁ + dist w₁ w₁' + dist w₁' l) + (dist l w₂' + dist w₂' w₂'' + dist w₂'' y₂) :=
      le_trans (dist_triangle y₁ l y₂)
        (add_le_add (dist_triangle4 y₁ w₁ w₁' l) (dist_triangle4 l w₂' w₂'' y₂))
    linarith
  have hF_cell : F ∈ cell pF := ⟨hF, fun W ↦ hL_dist W⟩
  obtain ⟨a₁, ha₁, hmax₁⟩ :=
    ((rep q).isCompact x).exists_isMaxOn ((rep q).nonempty x)
      (Metric.continuous_infDist_pt (F x)).continuousOn
  obtain ⟨b₂, hb₂, hmax₂⟩ :=
    (F.isCompact x).exists_isMaxOn (F.nonempty x)
      (Metric.continuous_infDist_pt ((rep q) x)).continuousOn
  obtain ⟨a₂, ha₂, hda⟩ := hclose (rep q) F hrep_q hF_cell a₁ ha₁
  obtain ⟨b₁, hb₁, hdb⟩ := hclose F (rep q) hF_cell hrep_q b₂ hb₂
  have ha₁_lt : Metric.infDist a₁ (F x) < ε :=
    (Metric.infDist_le_dist_of_mem ha₂).trans_lt hda
  have hb₂_lt : Metric.infDist b₂ ((rep q) x) < ε :=
    (Metric.infDist_le_dist_of_mem hb₁).trans_lt (by simpa [dist_comm] using hdb)
  let r : ℝ := max (Metric.infDist a₁ (F x)) (Metric.infDist b₂ ((rep q) x))
  have hr0 : 0 ≤ r := le_max_of_le_left Metric.infDist_nonneg
  have hle : Metric.hausdorffDist ((rep q) x) (F x) ≤ r :=
    Metric.hausdorffDist_le_of_infDist hr0
      (fun a ha ↦ (hmax₁ ha).trans (le_max_left _ _))
      (fun b hb ↦ (hmax₂ hb).trans (le_max_right _ _))
  rw [MinimalUscoSpace.coe_compactAt_toCompactMap, MinimalUscoSpace.coe_compactAt_toCompactMap,
    Metric.hausdorffDist_comm]
  exact lt_of_le_of_lt hle (max_lt ha₁_lt hb₂_lt)

/-- **Holá--Holý Arzelà--Ascoli Theorem (Theorem 2.5, Holá--Holý 2016, Theorem 3.1)**:
for a locally compact topological space `X` and a metric space `Y`, a subset `𝓕 ⊆ MU(X, Y)` is
compact if and only if `𝓕` is closed, densely equicontinuous, and pointwise bounded. -/
theorem MinimalUscoSpace.isCompact_iff_isClosed_and_isDenselyEquicontinuous_and_isPointwiseBounded
    {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [MetricSpace Y]
    {𝓕 : Set (MinimalUscoSpace X Y)} :
    IsCompact 𝓕 ↔
      IsClosed 𝓕 ∧ MinimalUscoSpace.IsDenselyEquicontinuous 𝓕 ∧
        MinimalUscoSpace.IsPointwiseBounded 𝓕 := by
  constructor
  · intro h𝓕
    exact ⟨h𝓕.isClosed, isDenselyEquicontinuous_of_isCompact h𝓕,
      isPointwiseBounded_of_isCompact h𝓕⟩
  · rintro ⟨hclosed, heq, hpb⟩
    let S : Set (CompactMapSpace X Y) := MinimalUscoSpace.toCompactMap '' 𝓕
    have hS_comp : IsCompact S := by
      rw [isCompact_iff_totallyBounded_isComplete]
      refine ⟨totallyBounded_of_isDenselyEquicontinuous_of_isPointwiseBounded heq hpb, ?_⟩
      intro ℱ' hℱ'_cauchy hℱ'_S
      have hℱ'_ne : ℱ'.NeBot := hℱ'_cauchy.1
      let K_x : ∀ x : X, Set (NonemptyCompacts Y) := fun x ↦
        {L : NonemptyCompacts Y | (L : Set Y) ⊆ closure (⋃ F ∈ 𝓕, F x)}
      have hex_pt : ∀ x : X, ∃ L : NonemptyCompacts Y,
          L ∈ K_x x ∧
          Filter.map (fun G : CompactMapSpace X Y ↦
            Papers.arxiv_2408_07409.compactAt G x) ℱ' ≤ 𝓝 L := fun x ↦ by
        have hev :
            UniformContinuous (fun G : CompactMapSpace X Y ↦
              Papers.arxiv_2408_07409.compactAt G x) := by
          simp only [compactAt_def]
          exact UniformOnFun.uniformContinuous_eval_of_mem _ _ (mem_singleton x) isCompact_singleton
        have hmap_cauchy :
            Cauchy (Filter.map (fun G : CompactMapSpace X Y ↦
              Papers.arxiv_2408_07409.compactAt G x) ℱ') :=
          hℱ'_cauchy.map hev
        have hmap_le :
            Filter.map (fun G : CompactMapSpace X Y ↦
              Papers.arxiv_2408_07409.compactAt G x) ℱ' ≤ 𝓟 (K_x x) := by
          rw [Filter.le_principal_iff, Filter.mem_map]
          refine Filter.mem_of_superset (Filter.le_principal_iff.mp hℱ'_S) ?_
          rintro _ ⟨F, hF, rfl⟩
          change (Papers.arxiv_2408_07409.compactAt F.toCompactMap x : Set Y) ⊆
            closure (⋃ G ∈ 𝓕, G x)
          rw [MinimalUscoSpace.coe_compactAt_toCompactMap]
          exact (subset_biUnion_of_mem (u := fun G : MinimalUscoSpace X Y ↦ G x) hF).trans
            subset_closure
        exact (NonemptyCompacts.isCompact_subsets_of_isCompact (hpb x)).isComplete _
          hmap_cauchy hmap_le
      choose L hLK hL_tend using hex_pt
      let G₀ : CompactMapSpace X Y := ofCompactMap L
      have hG₀_tend : ℱ' ≤ 𝓝 G₀ := by
        rw [(hasBasis_nhds_compactMapSpace G₀).ge_iff]
        rintro ⟨K, ε⟩ ⟨hKc, hε⟩
        have hent : compactConvergenceEntourage K (ε / 2) ∈ 𝓤 (CompactMapSpace X Y) :=
          (hasBasis_uniformity_compactMapSpace X Y).mem_of_mem (i := (K, ε / 2))
            ⟨hKc, half_pos hε⟩
        obtain ⟨A, hA_mem, hA_pair⟩ := (cauchy_iff.mp hℱ'_cauchy).2 _ hent
        refine Filter.mem_of_superset hA_mem fun H hHA ↦ ?_
        rw [mem_compactConvergenceBall]
        intro x hxK
        have hL_nhds : {M : NonemptyCompacts Y |
            Metric.hausdorffDist (M : Set Y) (L x : Set Y) < ε / 2} ∈ 𝓝 (L x) := by
          have hb := nhds_basis_uniformity (x := L x)
            (Metric.uniformity_basis_dist (α := Y)).uniformity_nonemptyCompacts
          refine Filter.mem_of_superset (hb.mem_of_mem (i := ε / 2) (half_pos hε)) fun M hM ↦ ?_
          rw [SetRel.mem_ball, Set.mem_preimage, Prod.map_apply,
            mem_hausdorffEntourage_dist_iff] at hM
          exact hM
        have hHx_mem : {G : CompactMapSpace X Y |
            Metric.hausdorffDist (Papers.arxiv_2408_07409.compactAt G x : Set Y) (L x : Set Y) <
              ε / 2} ∈ ℱ' :=
          hL_tend x hL_nhds
        obtain ⟨Hx, hHxA, hHxL⟩ := Filter.nonempty_of_mem (Filter.inter_mem hA_mem hHx_mem)
        have hHHx :
            Metric.hausdorffDist (Papers.arxiv_2408_07409.compactAt H x : Set Y)
              (Papers.arxiv_2408_07409.compactAt Hx x : Set Y) < ε / 2 :=
          mem_compactConvergenceEntourage.mp (hA_pair (Set.mk_mem_prod hHA hHxA)) x hxK
        have hfin :
            Metric.hausdorffEDist (Papers.arxiv_2408_07409.compactAt H x : Set Y)
              (Papers.arxiv_2408_07409.compactAt Hx x : Set Y) ≠ ⊤ :=
          Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
            (Papers.arxiv_2408_07409.compactAt H x).nonempty
            (Papers.arxiv_2408_07409.compactAt Hx x).nonempty
            (Papers.arxiv_2408_07409.compactAt H x).isCompact.isBounded
            (Papers.arxiv_2408_07409.compactAt Hx x).isCompact.isBounded
        rw [compactAt_ofCompactMap, Metric.hausdorffDist_comm]
        calc
          Metric.hausdorffDist (Papers.arxiv_2408_07409.compactAt H x : Set Y) (L x : Set Y) ≤
              Metric.hausdorffDist (Papers.arxiv_2408_07409.compactAt H x : Set Y)
                (Papers.arxiv_2408_07409.compactAt Hx x : Set Y) +
                Metric.hausdorffDist (Papers.arxiv_2408_07409.compactAt Hx x : Set Y)
                  (L x : Set Y) :=
            Metric.hausdorffDist_triangle hfin
          _ < ε / 2 + ε / 2 := add_lt_add hHHx hHxL
          _ = ε := add_halves ε
      have hG₀_cl : G₀ ∈ closure S :=
        mem_closure_iff_clusterPt.mpr
          ((ClusterPt.of_le_nhds' hG₀_tend hℱ'_ne).mono hℱ'_S)
      have hS_closed : IsClosed S :=
        MinimalUscoSpace.isClosedEmbedding_toCompactMap.isClosedMap 𝓕 hclosed
      exact ⟨G₀, hS_closed.closure_eq ▸ hG₀_cl, hG₀_tend⟩
    exact MinimalUscoSpace.isEmbedding_toCompactMap.isCompact_iff.mpr hS_comp

end MinimalUscoArzela

attribute [nolint defsWithUnderscore] HasBoundedDiamLt compactSetImage IsDenselyEquicontinuousAt
  IsDenselyEquicontinuous IsPointwiseBounded MinimalUscoSpace.IsDenselyEquicontinuousAt
  MinimalUscoSpace.IsDenselyEquicontinuous MinimalUscoSpace.IsPointwiseBounded

end Papers.arxiv_2408_07409
