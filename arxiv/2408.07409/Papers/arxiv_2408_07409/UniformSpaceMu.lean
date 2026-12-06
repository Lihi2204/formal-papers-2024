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

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.Topology.UniformSpace.Closeds
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import Papers.arxiv_2408_07409.MinimalUsco

import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Regular

/-!
# The Uniform Space `MU(X, Y)` of Uniform Convergence on Compact Sets

This module equips `CompactMapSpace X Y` (canonical Mathlib `UniformOnFun` into
`TopologicalSpace.NonemptyCompacts Y` over compact subsets of `X`) with the uniformity
`U_uc` and topology `tau_uc` of uniform convergence on compact sets, defines the subspace
`MinimalUscoSpace X Y` (`MU(X, Y)`), establishes the locally compact open-superset lemma, proves
closedness of `MU(X, Y)` in `K(Y)^X` (Holá--Holý Lemma 3.3), embeds `Y` into `MU(X, Y)` as a
closed isometry of constant maps, identifies `MU(X, Y)` with `X → Y` for discrete `X`, and proves
the topological-sum homeomorphism `MU(X₁ ⊕ X₂, Y) ≃ₜ MU(X₁, Y) × MU(X₂, Y)`.

## Main declarations

- `Papers.arxiv_2408_07409.CompactMapSpace`,
  `Papers.arxiv_2408_07409.compactConvergenceEntourage`,
  `Papers.arxiv_2408_07409.compactConvergenceBall`,
  `Papers.arxiv_2408_07409.hasBasis_uniformity_compactMapSpace`,
  `Papers.arxiv_2408_07409.hasBasis_nhds_compactMapSpace`,
  `Papers.arxiv_2408_07409.t2Space_compactMapSpace`: the space `K(Y)^X` with the Hausdorff
  uniformity of uniform convergence on compact subsets of `X`.
- `Papers.arxiv_2408_07409.minimalUscoSet`,
  `Papers.arxiv_2408_07409.MinimalUscoSpace`,
  `Papers.arxiv_2408_07409.isClosed_minimalUscoSet`,
  `Papers.arxiv_2408_07409.isClosedEmbedding_toCompactMap`: the closed subspace `MU(X, Y)`
  inside `K(Y)^X` (Holá--Holý 2016, Lemma 3.3).
- `Papers.arxiv_2408_07409.exists_isOpen_superset_isCompact_closure`: compact-to-relatively-
  compact open neighborhoods in locally compact regular spaces.
- `Papers.arxiv_2408_07409.constMinimalUsco`,
  `Papers.arxiv_2408_07409.isClosedEmbedding_constMinimalUsco`,
  `Papers.arxiv_2408_07409.hausdorffDist_constMinimalUsco`: closed isometric embedding of `Y` into
  `MU(X, Y)` via constant maps.
- `Papers.arxiv_2408_07409.discreteUniformEquiv`: uniform identification `MU(X, Y) ≃ᵤ (X → Y)`
  for discrete `X`.
- `Papers.arxiv_2408_07409.sumUniformEquiv`,
  `Papers.arxiv_2408_07409.clopenHomeomorph`: topological-sum factorization
  `MU(X₁ ⊕ X₂, Y) ≃ₜ MU(X₁, Y) × MU(X₂, Y)`.

## Source correspondence

- `main.tex` (`arXiv:2408.07409v1`):
  - Section 2, Definition: `CompactMapSpace`,
    `compactConvergenceEntourage`, `compactConvergenceBall`,
    `hasBasis_uniformity_compactMapSpace`, `hasBasis_nhds_compactMapSpace`.
  - Section 2, Lemma: `exists_isOpen_superset_isCompact_closure`.
  - Section 2, closedness of `MU(X, Y)` (`Hola2016` Lemma 3.3): `isClosed_minimalUscoSet`,
    `isClosedEmbedding_toCompactMap`.
  - Section 2, Lemma: `constMinimalUsco`,
    `isClosedEmbedding_constMinimalUsco`, `hausdorffDist_constMinimalUsco`.
  - Section 2, Lemma: `discreteUniformEquiv`.
  - Section 3, Lemma: `sumUniformEquiv`, `sumHomeomorphOfHomeomorph`,
    `clopenHomeomorph`.

## Formalization Notes

- In `main.tex` line 192, `MU(X, Y)` is only a uniform space (`U_uc`) rather
  than a metric space in general; `trivial1` is formalized cleanly via `IsUniformEmbedding`,
  `IsClosedEmbedding`, and exact pointwise/compact-supremum Hausdorff distance preservation
  `hausdorffDist_constMinimalUsco`.
-/

public section

namespace Papers.arxiv_2408_07409

open Set Filter Topology TopologicalSpace
open scoped Uniformity

/-! ### `K(Y)^X` with the topology `τ_uc` of uniform convergence on compacta -/

section CompactMapSpace

/-- The space `K(Y)^X` of functions from `X` to `NonemptyCompacts Y` equipped with the uniformity
and topology of uniform convergence on compact subsets of `X`. -/
abbrev CompactMapSpace (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Type _ :=
  UniformOnFun X (NonemptyCompacts Y) {K : Set X | IsCompact K}

/-- View a point of `CompactMapSpace X Y` at `x : X` as a `NonemptyCompacts Y`. -/
def compactAt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : CompactMapSpace X Y) (x : X) : NonemptyCompacts Y :=
  UniformOnFun.toFun {K : Set X | IsCompact K} F x

theorem compactAt_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : CompactMapSpace X Y) (x : X) :
    compactAt F x = UniformOnFun.toFun {K : Set X | IsCompact K} F x := by
  rfl

@[simp]
theorem compactAt_ofFun {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → NonemptyCompacts Y) (x : X) :
    compactAt (UniformOnFun.ofFun {K : Set X | IsCompact K} f) x = f x := by
  rfl

/-- Construct a point of `CompactMapSpace X Y` from a map `X → NonemptyCompacts Y`. -/
def ofCompactMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → NonemptyCompacts Y) : CompactMapSpace X Y :=
  UniformOnFun.ofFun {K : Set X | IsCompact K} f

theorem ofCompactMap_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → NonemptyCompacts Y) :
    ofCompactMap f = UniformOnFun.ofFun {K : Set X | IsCompact K} f := by
  rfl

@[simp]
theorem compactAt_ofCompactMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → NonemptyCompacts Y) (x : X) :
    compactAt (ofCompactMap f) x = f x := by
  rfl

@[ext]
theorem CompactMapSpace.ext {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F G : CompactMapSpace X Y} (h : ∀ x, (compactAt F x : Set Y) = (compactAt G x : Set Y)) :
    F = G := by
  exact (UniformOnFun.toFun {K : Set X | IsCompact K}).injective
    (funext fun x ↦ SetLike.coe_injective (h x))

/-- Basic entourage `W[K, ε]` of the uniformity `U_uc` on `K(Y)^X`. -/
def compactConvergenceEntourage {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (K : Set X) (ε : ℝ) : Set (CompactMapSpace X Y × CompactMapSpace X Y) :=
  {p | ∀ x ∈ K, Metric.hausdorffDist (compactAt p.1 x : Set Y) (compactAt p.2 x : Set Y) < ε}

theorem compactConvergenceEntourage_def {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (K : Set X) (ε : ℝ) :
    compactConvergenceEntourage (Y := Y) K ε =
      {p | ∀ x ∈ K,
        Metric.hausdorffDist (compactAt p.1 x : Set Y) (compactAt p.2 x : Set Y) < ε} := by
  rfl

@[simp, grind =]
theorem mem_compactConvergenceEntourage {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {K : Set X} {ε : ℝ} {p : CompactMapSpace X Y × CompactMapSpace X Y} :
    p ∈ compactConvergenceEntourage K ε ↔
      ∀ x ∈ K, Metric.hausdorffDist (compactAt p.1 x : Set Y) (compactAt p.2 x : Set Y) < ε := by
  rfl

/-- Basic `τ_uc`-neighborhood `W(F, K, ε)` around `F ∈ K(Y)^X`. -/
def compactConvergenceBall {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (F : CompactMapSpace X Y) (K : Set X) (ε : ℝ) : Set (CompactMapSpace X Y) :=
  {G | ∀ x ∈ K, Metric.hausdorffDist (compactAt F x : Set Y) (compactAt G x : Set Y) < ε}

theorem compactConvergenceBall_def {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (F : CompactMapSpace X Y) (K : Set X) (ε : ℝ) :
    compactConvergenceBall F K ε =
      {G | ∀ x ∈ K, Metric.hausdorffDist (compactAt F x : Set Y) (compactAt G x : Set Y) < ε} := by
  rfl

@[simp, grind =]
theorem mem_compactConvergenceBall {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {F G : CompactMapSpace X Y} {K : Set X} {ε : ℝ} :
    G ∈ compactConvergenceBall F K ε ↔
      ∀ x ∈ K, Metric.hausdorffDist (compactAt F x : Set Y) (compactAt G x : Set Y) < ε := by
  rfl

/-- Exact equivalence between membership in `hausdorffEntourage` for the open metric entourage
`{p | dist p.1 p.2 < ε}` and strict Hausdorff distance `< ε` on nonempty compact sets. -/
theorem mem_hausdorffEntourage_dist_iff {Y : Type*} [PseudoMetricSpace Y]
    {s t : NonemptyCompacts Y} {ε : ℝ} :
    ((s : Set Y), (t : Set Y)) ∈ hausdorffEntourage {p : Y × Y | dist p.1 p.2 < ε} ↔
      Metric.hausdorffDist (s : Set Y) (t : Set Y) < ε := by
  constructor
  · intro h
    rw [mem_hausdorffEntourage] at h
    obtain ⟨x₀, hx₀, hxmax⟩ :=
      s.isCompact.exists_isMaxOn s.nonempty (Metric.continuous_infDist_pt (t : Set Y)).continuousOn
    obtain ⟨y₀, hy₀, hymax⟩ :=
      t.isCompact.exists_isMaxOn t.nonempty (Metric.continuous_infDist_pt (s : Set Y)).continuousOn
    have hx₀_lt : Metric.infDist x₀ (t : Set Y) < ε := by
      obtain ⟨y, hy, hxy⟩ := SetRel.mem_preimage.mp (h.1 hx₀)
      exact (Metric.infDist_lt_iff t.nonempty).mpr ⟨y, hy, hxy⟩
    have hy₀_lt : Metric.infDist y₀ (s : Set Y) < ε := by
      obtain ⟨x, hx, hxy⟩ := SetRel.mem_image.mp (h.2 hy₀)
      exact (Metric.infDist_lt_iff s.nonempty).mpr ⟨x, hx, by simpa [dist_comm] using hxy⟩
    let r : ℝ := max (Metric.infDist x₀ (t : Set Y)) (Metric.infDist y₀ (s : Set Y))
    have hr0 : 0 ≤ r := le_max_of_le_left Metric.infDist_nonneg
    have hle : Metric.hausdorffDist (s : Set Y) (t : Set Y) ≤ r :=
      Metric.hausdorffDist_le_of_infDist hr0
        (fun x hx ↦ (hxmax hx).trans (le_max_left _ _))
        (fun y hy ↦ (hymax hy).trans (le_max_right _ _))
    exact lt_of_le_of_lt hle (max_lt hx₀_lt hy₀_lt)
  · intro hdist
    have hfin : Metric.hausdorffEDist (s : Set Y) (t : Set Y) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        s.nonempty t.nonempty s.isCompact.isBounded t.isCompact.isBounded
    rw [mem_hausdorffEntourage]
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨y, hy, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx hdist hfin
      exact SetRel.mem_preimage.mpr ⟨y, hy, hxy⟩
    · obtain ⟨x, hx, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hy hdist hfin
      exact SetRel.mem_image.mpr ⟨x, hx, hxy⟩

private lemma compactConvergenceEntourage_eq_gen {X Y : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Y] (K : Set X) (ε : ℝ) :
    compactConvergenceEntourage (Y := Y) K ε =
      UniformOnFun.gen {K : Set X | IsCompact K} K
        (Prod.map (↑) (↑) ⁻¹' hausdorffEntourage {p : Y × Y | dist p.1 p.2 < ε}) := by
  ext ⟨F, G⟩
  simp only [mem_compactConvergenceEntourage, UniformOnFun.gen, mem_ofPred_eq, mem_preimage,
    Prod.map_apply, mem_hausdorffEntourage_dist_iff]
  rfl

/-- The uniformity of `CompactMapSpace X Y` has a basis consisting of the sets `W[K, ε]` for
compact `K ⊆ X` and `ε > 0`. -/
theorem hasBasis_uniformity_compactMapSpace (X Y : Type*)
    [TopologicalSpace X] [PseudoMetricSpace Y] :
    (𝓤 (CompactMapSpace X Y)).HasBasis (fun Kε : Set X × ℝ ↦ IsCompact Kε.1 ∧ 0 < Kε.2)
      (fun Kε ↦ compactConvergenceEntourage Kε.1 Kε.2) := by
  have hne : ({K : Set X | IsCompact K}).Nonempty := ⟨∅, isCompact_empty⟩
  have hdir : DirectedOn (· ⊆ ·) {K : Set X | IsCompact K} := fun _ h₁ _ h₂ ↦
    ⟨_, h₁.union h₂, subset_union_left, subset_union_right⟩
  have hb : (𝓤 (NonemptyCompacts Y)).HasBasis (fun ε : ℝ ↦ 0 < ε)
      (fun ε ↦ Prod.map (↑) (↑) ⁻¹' hausdorffEntourage {p : Y × Y | dist p.1 p.2 < ε}) :=
    Metric.uniformity_basis_dist.uniformity_nonemptyCompacts
  exact (UniformOnFun.hasBasis_uniformity_of_basis X (NonemptyCompacts Y)
      {K : Set X | IsCompact K} hne hdir hb).congr
    (fun Kε ↦ by simp only [Set.mem_ofPred_eq])
    fun Kε _ ↦ (compactConvergenceEntourage_eq_gen Kε.1 Kε.2).symm

/-- The neighborhood filter `𝓝 F` in `CompactMapSpace X Y` has a basis consisting of `W(F, K, ε)`
for compact `K ⊆ X` and `ε > 0`. -/
theorem hasBasis_nhds_compactMapSpace {X Y : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Y] (F : CompactMapSpace X Y) :
    (𝓝 F).HasBasis (fun Kε : Set X × ℝ ↦ IsCompact Kε.1 ∧ 0 < Kε.2)
      (fun Kε ↦ compactConvergenceBall F Kε.1 Kε.2) := by
  refine (nhds_basis_uniformity (hasBasis_uniformity_compactMapSpace X Y)).congr
    (fun _ ↦ Iff.rfl) fun Kε _ ↦ ?_
  ext G
  simp only [SetRel.mem_ball, mem_compactConvergenceEntourage, mem_compactConvergenceBall,
    Metric.hausdorffDist_comm]

/-- For a Hausdorff space `Y`, `CompactMapSpace X Y` is Hausdorff (`T2Space`). -/
theorem t2Space_compactMapSpace (X Y : Type*)
    [TopologicalSpace X] [UniformSpace Y] [T2Space Y] :
    T2Space (CompactMapSpace X Y) := by
  refine UniformOnFun.t2Space_of_covering ?_
  ext x
  simp only [mem_sUnion, mem_ofPred_eq, mem_univ, iff_true]
  exact ⟨{x}, isCompact_singleton, mem_singleton x⟩

end CompactMapSpace

/-! ### Locally compact open-superset lemma (`lc`) -/

/-- In a locally compact Hausdorff (more generally `R1Space`) topological space `X`, every compact
subset `K` is contained in an open set `U` whose closure `closure U` is compact. -/
theorem exists_isOpen_superset_isCompact_closure {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [R1Space X] {K : Set X} (hK : IsCompact K) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ IsCompact (closure U) := by
  obtain ⟨U, hUo, hKU, -, hcl⟩ :=
    exists_open_between_and_isCompact_closure hK isOpen_univ (subset_univ K)
  exact ⟨U, hUo, hKU, hcl⟩

/-! ### The space `MU(X, Y)` of minimal USCO maps -/

section MinimalUscoSpace

/-- The subset `MU(X, Y)` of `K(Y)^X` consisting of all minimal USCO multifunctions. -/
def minimalUscoSet (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Set (CompactMapSpace X Y) :=
  {F | IsMinimalUsco (fun x ↦ (compactAt F x : Set Y))}

theorem minimalUscoSet_def (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    minimalUscoSet X Y = {F | IsMinimalUsco (fun x ↦ (compactAt F x : Set Y))} := by
  rfl

@[simp, grind =]
theorem mem_minimalUscoSet {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : CompactMapSpace X Y} :
    F ∈ minimalUscoSet X Y ↔ IsMinimalUsco (fun x ↦ (compactAt F x : Set Y)) := by
  rfl

/-- The space `MU(X, Y)` of minimal USCO maps from `X` to `Y`, equipped with the subspace
uniformity `U_uc` and subspace topology `τ_uc` inherited from `CompactMapSpace X Y`. -/
@[ext]
structure MinimalUscoSpace (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  /-- The underlying point of `CompactMapSpace X Y`. -/
  toCompactMap : CompactMapSpace X Y
  /-- Proof that the underlying multifunction is minimal USCO. -/
  isMinimalUsco' : IsMinimalUsco (fun x ↦ (compactAt toCompactMap x : Set Y))

instance instFunLikeMinimalUscoSpace {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] :
    FunLike (MinimalUscoSpace X Y) X (Set Y) where
  coe F x := (compactAt F.toCompactMap x : Set Y)
  coe_injective F G h := by
    ext1
    apply CompactMapSpace.ext
    intro x
    exact congrFun h x

theorem MinimalUscoSpace.coe_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : MinimalUscoSpace X Y) (x : X) :
    F x = (compactAt F.toCompactMap x : Set Y) := by rfl

@[simp]
theorem MinimalUscoSpace.coe_compactAt_toCompactMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (F : MinimalUscoSpace X Y) (x : X) :
    (Papers.arxiv_2408_07409.compactAt F.toCompactMap x : Set Y) = F x := by rfl

/-- View the value of `F : MinimalUscoSpace X Y` at `x : X` as a `NonemptyCompacts Y`. -/
def MinimalUscoSpace.compactAt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : MinimalUscoSpace X Y) (x : X) : NonemptyCompacts Y :=
  Papers.arxiv_2408_07409.compactAt F.toCompactMap x

@[simp]
theorem MinimalUscoSpace.coe_compactAt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : MinimalUscoSpace X Y) (x : X) :
    (F.compactAt x : Set Y) = F x := by rfl

theorem MinimalUscoSpace.isMinimalUsco {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : MinimalUscoSpace X Y) : IsMinimalUsco (F : X → Set Y) :=
  F.isMinimalUsco'

theorem MinimalUscoSpace.isUsco {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : MinimalUscoSpace X Y) : IsUsco (F : X → Set Y) :=
  F.isMinimalUsco.isUsco

theorem MinimalUscoSpace.nonempty {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : MinimalUscoSpace X Y) (x : X) : (F x).Nonempty :=
  (F.compactAt x).nonempty

theorem MinimalUscoSpace.isCompact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : MinimalUscoSpace X Y) (x : X) : IsCompact (F x) :=
  (F.compactAt x).isCompact

/-- Build an element of `MinimalUscoSpace X Y` from a minimal USCO multifunction `F : X → Set Y`.
-/
def MinimalUscoSpace.ofMinimalUsco {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : X → Set Y) (hF : IsMinimalUsco F) : MinimalUscoSpace X Y where
  toCompactMap := ofCompactMap fun x ↦ ⟨⟨F x, hF.isUsco.isCompact x⟩, hF.isUsco.nonempty x⟩
  isMinimalUsco' := by
    change IsMinimalUsco fun x ↦ (⟨⟨F x, hF.isUsco.isCompact x⟩, hF.isUsco.nonempty x⟩ :
      NonemptyCompacts Y).carrier
    exact hF

@[simp]
theorem MinimalUscoSpace.ofMinimalUsco_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : X → Set Y) (hF : IsMinimalUsco F) (x : X) :
    MinimalUscoSpace.ofMinimalUsco F hF x = F x := by
  rfl

instance MinimalUscoSpace.instUniformSpace {X Y : Type*} [TopologicalSpace X] [UniformSpace Y] :
    UniformSpace (MinimalUscoSpace X Y) :=
  UniformSpace.comap MinimalUscoSpace.toCompactMap inferInstance

theorem MinimalUscoSpace.isUniformEmbedding_toCompactMap {X Y : Type*}
    [TopologicalSpace X] [UniformSpace Y] :
    IsUniformEmbedding
      (MinimalUscoSpace.toCompactMap : MinimalUscoSpace X Y → CompactMapSpace X Y) where
  injective _ _ h := by
    ext1
    exact h
  comap_uniformity := rfl

@[fun_prop]
theorem MinimalUscoSpace.isEmbedding_toCompactMap {X Y : Type*}
    [TopologicalSpace X] [UniformSpace Y] :
    IsEmbedding (MinimalUscoSpace.toCompactMap : MinimalUscoSpace X Y → CompactMapSpace X Y) :=
  MinimalUscoSpace.isUniformEmbedding_toCompactMap.isEmbedding

@[fun_prop]
theorem MinimalUscoSpace.continuous_toCompactMap {X Y : Type*}
    [TopologicalSpace X] [UniformSpace Y] :
    Continuous (MinimalUscoSpace.toCompactMap : MinimalUscoSpace X Y → CompactMapSpace X Y) :=
  MinimalUscoSpace.isEmbedding_toCompactMap.continuous

theorem MinimalUscoSpace.range_toCompactMap (X Y : Type*)
    [TopologicalSpace X] [TopologicalSpace Y] :
    Set.range (MinimalUscoSpace.toCompactMap : MinimalUscoSpace X Y → CompactMapSpace X Y) =
      minimalUscoSet X Y := by
  ext F
  constructor
  · rintro ⟨M, rfl⟩
    exact M.isMinimalUsco'
  · intro hF
    exact ⟨⟨F, hF⟩, rfl⟩

instance MinimalUscoSpace.instT2Space {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    [T2Space Y] : T2Space (MinimalUscoSpace X Y) :=
  let _ := t2Space_compactMapSpace X Y
  MinimalUscoSpace.isEmbedding_toCompactMap.t2Space

/-- Basic `τ_uc`-neighborhood `W_MU(F, K, ε)` inside `MU(X, Y)`. -/
def MinimalUscoSpace.ball {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (F : MinimalUscoSpace X Y) (K : Set X) (ε : ℝ) : Set (MinimalUscoSpace X Y) :=
  {G | ∀ x ∈ K, Metric.hausdorffDist (F x) (G x) < ε}

theorem MinimalUscoSpace.ball_def {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (F : MinimalUscoSpace X Y) (K : Set X) (ε : ℝ) :
    F.ball K ε = {G | ∀ x ∈ K, Metric.hausdorffDist (F x) (G x) < ε} := by rfl

@[simp, grind =]
theorem MinimalUscoSpace.mem_ball {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {F G : MinimalUscoSpace X Y} {K : Set X} {ε : ℝ} :
    G ∈ F.ball K ε ↔ ∀ x ∈ K, Metric.hausdorffDist (F x) (G x) < ε := by
  rfl

@[simp]
theorem MinimalUscoSpace.preimage_compactConvergenceBall {X Y : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Y] (F : MinimalUscoSpace X Y) (K : Set X) (ε : ℝ) :
    MinimalUscoSpace.toCompactMap ⁻¹' compactConvergenceBall F.toCompactMap K ε = F.ball K ε := by
  ext G
  simp [F.ball_def]

/-- The uniformity of `MU(X, Y)` has a basis consisting of `{p | ∀ x ∈ K, H_d(p.1 x, p.2 x) < ε}`
for compact `K ⊆ X` and `ε > 0`. -/
theorem MinimalUscoSpace.hasBasis_uniformity {X Y : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Y] :
    (𝓤 (MinimalUscoSpace X Y)).HasBasis (fun Kε : Set X × ℝ ↦ IsCompact Kε.1 ∧ 0 < Kε.2)
      (fun Kε ↦ {p : MinimalUscoSpace X Y × MinimalUscoSpace X Y |
        ∀ x ∈ Kε.1, Metric.hausdorffDist (p.1 x) (p.2 x) < Kε.2}) := by
  rw [← MinimalUscoSpace.isUniformEmbedding_toCompactMap.comap_uniformity]
  refine ((hasBasis_uniformity_compactMapSpace X Y).comap _).congr
    (fun _ ↦ Iff.rfl) fun Kε _ ↦ ?_
  ext ⟨F, G⟩
  rfl

/-- The neighborhood filter `𝓝 F` in `MU(X, Y)` has a basis consisting of `W(F, K, ε)` for
compact `K ⊆ X` and `ε > 0`. -/
theorem MinimalUscoSpace.hasBasis_nhds {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (F : MinimalUscoSpace X Y) :
    (𝓝 F).HasBasis (fun Kε : Set X × ℝ ↦ IsCompact Kε.1 ∧ 0 < Kε.2)
      (fun Kε ↦ F.ball Kε.1 Kε.2) := by
  rw [MinimalUscoSpace.isEmbedding_toCompactMap.nhds_eq_comap]
  exact ((hasBasis_nhds_compactMapSpace F.toCompactMap).comap _).congr
    (fun _ ↦ Iff.rfl) fun Kε _ ↦ MinimalUscoSpace.preimage_compactConvergenceBall F Kε.1 Kε.2

/-! ### Closedness of `MU(X, Y)` in `K(Y)^X` (Holá--Holý Lemma 3.3) -/

private lemma exists_tube_pos_of_isCompact_subset_isOpen {Y : Type*} [PseudoMetricSpace Y]
    {K V : Set Y} (hK : IsCompact K) (hKne : K.Nonempty) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, ∀ y : Y, dist z y < δ → y ∈ V := by
  by_cases hVc : Vᶜ.Nonempty
  · obtain ⟨z₀, hz₀, hz₀min⟩ :=
      hK.exists_isMinOn hKne (Metric.continuous_infDist_pt Vᶜ).continuousOn
    have hpos : 0 < Metric.infDist z₀ Vᶜ :=
      hV.isClosed_compl.notMem_iff_infDist_pos hVc |>.mp fun hz₀c ↦ hz₀c (hKV hz₀)
    refine ⟨Metric.infDist z₀ Vᶜ, hpos, fun z hz y hzy ↦ ?_⟩
    by_contra hyV
    have hle : Metric.infDist z Vᶜ ≤ dist z y := Metric.infDist_le_dist_of_mem hyV
    exact not_lt_of_ge ((hz₀min hz).trans hle) hzy
  · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hVc
    exact ⟨1, zero_lt_one, fun _ _ y _ ↦ hVc ▸ mem_univ y⟩

/-- When `X` is locally compact and `Y` is a metric space, the subset `MU(X, Y)` of minimal USCO
maps is closed in `K(Y)^X` (`CompactMapSpace X Y`). -/
theorem isClosed_minimalUscoSet {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [MetricSpace Y] : IsClosed (minimalUscoSet X Y) := by
  rw [← closure_subset_iff_isClosed]
  intro G hG
  rw [mem_minimalUscoSet]
  let g : X → Set Y := fun x ↦ (compactAt G x : Set Y)
  have hne : ∀ x, (g x).Nonempty := fun x ↦ (compactAt G x).nonempty
  have hcomp : ∀ x, IsCompact (g x) := fun x ↦ (compactAt G x).isCompact
  have husco : IsUsco g := by
    refine isUsco_iff.mpr ⟨upperHemicontinuous_iff_exists_isOpen.mpr fun x V hV hgV ↦ ?_,
      fun x ↦ ⟨hne x, hcomp x⟩⟩
    obtain ⟨δ, hδ, hδV⟩ := exists_tube_pos_of_isCompact_subset_isOpen (hcomp x) (hne x) hV hgV
    let ε : ℝ := δ / 3
    have hε : 0 < ε := by positivity
    obtain ⟨K, hKc, hKx⟩ := exists_compact_mem_nhds x
    have hball : compactConvergenceBall G K ε ∈ 𝓝 G :=
      (hasBasis_nhds_compactMapSpace G).mem_of_mem (i := (K, ε)) ⟨hKc, hε⟩
    obtain ⟨F, hFG, hFmu⟩ := mem_closure_iff_nhds.mp hG _ hball
    rw [mem_compactConvergenceBall] at hFG
    rw [mem_minimalUscoSet] at hFmu
    let W : Set Y := ⋃ z ∈ g x, Metric.ball z (2 * ε)
    have hW_open : IsOpen W := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    have hFW : (fun t ↦ (compactAt F t : Set Y)) x ⊆ W := fun y hyF ↦ by
      have hfin : Metric.hausdorffEDist (compactAt G x : Set Y) (compactAt F x : Set Y) ≠ ⊤ :=
        Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          (hne x) (compactAt F x).nonempty (hcomp x).isBounded (compactAt F x).isCompact.isBounded
      have hxK : x ∈ K := mem_of_mem_nhds hKx
      obtain ⟨z, hzG, hzy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hyF (hFG x hxK) hfin
      refine mem_biUnion hzG ?_
      rw [Metric.mem_ball, dist_comm]
      linarith
    obtain ⟨U₀, hU₀, hxU₀, hFU₀⟩ :=
      upperHemicontinuous_iff_exists_isOpen.mp hFmu.isUsco.upperHemicontinuous x W hW_open hFW
    refine ⟨U₀ ∩ interior K, hU₀.inter isOpen_interior, ⟨hxU₀, mem_interior_iff_mem_nhds.mpr hKx⟩,
      iUnion₂_subset fun x' hx' y hyG ↦ ?_⟩
    have hx'K : x' ∈ K := interior_subset hx'.2
    have hfin : Metric.hausdorffEDist (compactAt G x' : Set Y) (compactAt F x' : Set Y) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hne x') (compactAt F x').nonempty
        (hcomp x').isBounded (compactAt F x').isCompact.isBounded
    obtain ⟨w, hwF, hyw⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hyG (hFG x' hx'K) hfin
    have hwW : w ∈ W := iUnion₂_subset_iff.mp hFU₀ x' hx'.1 hwF
    obtain ⟨z, hzG, hzw⟩ := mem_iUnion₂.mp hwW
    rw [Metric.mem_ball, dist_comm] at hzw
    have hzy : dist z y < δ := calc
      dist z y ≤ dist z w + dist w y := dist_triangle z w y
      _ ≤ dist z w + dist y w := by rw [dist_comm w y]
      _ < 2 * ε + ε := add_lt_add hzw hyw
      _ = δ := by simp only [ε]; ring
    exact hδV z hzG y hzy
  rw [isMinimalUsco_iff_forall_isOpen]
  refine ⟨husco, fun U W hU hW ⟨x₀, hx₀U, y₀, hy₀g, hy₀W⟩ ↦ ?_⟩
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW y₀ hy₀W
  let ε : ℝ := r / 4
  have hε : 0 < ε := by positivity
  obtain ⟨K, hKc, hx₀K, hKU⟩ := exists_compact_subset hU hx₀U
  have hball : compactConvergenceBall G K ε ∈ 𝓝 G :=
    (hasBasis_nhds_compactMapSpace G).mem_of_mem (i := (K, ε)) ⟨hKc, hε⟩
  obtain ⟨F, hFG, hFmu⟩ := mem_closure_iff_nhds.mp hG _ hball
  rw [mem_compactConvergenceBall] at hFG
  rw [mem_minimalUscoSet] at hFmu
  have hfin₀ : Metric.hausdorffEDist (compactAt G x₀ : Set Y) (compactAt F x₀ : Set Y) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hne x₀) (compactAt F x₀).nonempty
      (hcomp x₀).isBounded (compactAt F x₀).isCompact.isBounded
  obtain ⟨y₁, hy₁F, hy₀₁⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt hy₀g (hFG x₀ (interior_subset hx₀K)) hfin₀
  obtain ⟨O, hO, ⟨x', hx'O⟩, hOsub, hFO⟩ :=
    hFmu.exists_isOpen_subset_of_inter_nonempty isOpen_interior
      (Metric.isOpen_ball (x := y₀) (ε := 2 * ε))
      ⟨x₀, hx₀K, y₁, hy₁F, Metric.mem_ball.mpr (by rw [dist_comm]; linarith)⟩
  refine ⟨x', hKU (interior_subset (hOsub hx'O)), fun y hyG ↦ ?_⟩
  have hx'K : x' ∈ K := interior_subset (hOsub hx'O)
  have hfin' : Metric.hausdorffEDist (compactAt G x' : Set Y) (compactAt F x' : Set Y) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hne x') (compactAt F x').nonempty
      (hcomp x').isBounded (compactAt F x').isCompact.isBounded
  obtain ⟨z, hzF, hyz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hyG (hFG x' hx'K) hfin'
  have hzball : dist z y₀ < 2 * ε := Metric.mem_ball.mp (hFO x' hx'O hzF)
  refine hrW ?_
  rw [Metric.mem_ball]
  calc
    dist y y₀ ≤ dist y z + dist z y₀ := dist_triangle y z y₀
    _ < ε + 2 * ε := add_lt_add hyz hzball
    _ < r := by simp only [ε]; linarith

/-- When `X` is locally compact and `Y` is a metric space, `MinimalUscoSpace.toCompactMap` is a
closed topological embedding of `MU(X, Y)` into `K(Y)^X`. -/
theorem MinimalUscoSpace.isClosedEmbedding_toCompactMap {X Y : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [MetricSpace Y] :
    Topology.IsClosedEmbedding
      (MinimalUscoSpace.toCompactMap : MinimalUscoSpace X Y → CompactMapSpace X Y) where
  __ := MinimalUscoSpace.isEmbedding_toCompactMap
  isClosed_range := by
    rw [MinimalUscoSpace.range_toCompactMap]
    exact isClosed_minimalUscoSet

end MinimalUscoSpace

/-! ### Constant minimal USCO maps -/

section ConstMap

/-- The constant minimal USCO multifunction `c_a(x) = {a}` inside `MU(X, Y)`. -/
def constMinimalUsco (X : Type*) {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (a : Y) : MinimalUscoSpace X Y :=
  MinimalUscoSpace.ofMinimalUsco (fun _ : X ↦ ({a} : Set Y)) <| by
    rw [isMinimalUsco_iff]
    refine ⟨isUsco_iff.mpr ⟨upperHemicontinuous_iff_exists_isOpen.mpr fun _ V _ hV ↦
        ⟨Set.univ, isOpen_univ, trivial, iUnion₂_subset fun _ _ ↦ hV⟩,
      fun _ ↦ ⟨singleton_nonempty a, isCompact_singleton⟩⟩, ?_⟩
    intro G hG hle
    ext x y
    exact ⟨fun hy ↦ hle x hy, fun hy ↦ by
      rw [mem_singleton_iff] at hy
      obtain ⟨z, hz⟩ := hG.nonempty x
      have hza : z = a := mem_singleton_iff.mp (hle x hz)
      exact hy.symm ▸ hza ▸ hz⟩

@[simp]
theorem constMinimalUsco_apply (X : Type*) {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (a : Y) (x : X) :
    constMinimalUsco X a x = {a} := by
  rfl

/-- Pointwise Hausdorff distance between constant minimal USCO maps `c_a` and `c_b` equals
`dist a b`. -/
theorem hausdorffDist_constMinimalUsco (X : Type*) {Y : Type*}
    [TopologicalSpace X] [MetricSpace Y] (a b : Y) (x : X) :
    Metric.hausdorffDist (constMinimalUsco X a x) (constMinimalUsco X b x) = dist a b := by
  simp only [constMinimalUsco_apply, Metric.hausdorffDist, Metric.hausdorffEDist_singleton,
    dist_edist]

/-- On a nonempty space `X`, the constant-map embedding `a ↦ c_a` from `Y` into `MU(X, Y)` is a
uniform embedding. -/
theorem isUniformEmbedding_constMinimalUsco (X : Type*) {Y : Type*} [Nonempty X]
    [TopologicalSpace X] [MetricSpace Y] :
    IsUniformEmbedding (constMinimalUsco X : Y → MinimalUscoSpace X Y) := by
  refine ⟨⟨le_antisymm ?_ ?_⟩, fun a b hab ↦ ?_⟩
  · rw [(MinimalUscoSpace.hasBasis_uniformity.comap _).le_basis_iff Metric.uniformity_basis_dist]
    intro ε hε
    let x₀ : X := Classical.arbitrary X
    refine ⟨({x₀}, ε), ⟨isCompact_singleton, hε⟩, fun ⟨a, b⟩ hab ↦ ?_⟩
    have hx := hab x₀ (mem_singleton x₀)
    simpa [hausdorffDist_constMinimalUsco] using hx
  · rw [Metric.uniformity_basis_dist.le_basis_iff (MinimalUscoSpace.hasBasis_uniformity.comap _)]
    intro ⟨K, ε⟩ ⟨_, hε⟩
    exact ⟨ε, hε, fun ⟨a, b⟩ hab x _ ↦ by
      simpa [hausdorffDist_constMinimalUsco] using hab⟩
  · have := congrArg (fun M ↦ M (Classical.arbitrary X)) hab
    simpa [constMinimalUsco_apply] using this

/-- On a nonempty space `X`, the constant-map embedding `a ↦ c_a` from `Y` into `MU(X, Y)` is a
closed topological embedding. -/
theorem isClosedEmbedding_constMinimalUsco (X : Type*) {Y : Type*} [Nonempty X]
    [TopologicalSpace X] [MetricSpace Y] :
    Topology.IsClosedEmbedding (constMinimalUsco X : Y → MinimalUscoSpace X Y) where
  __ := (isUniformEmbedding_constMinimalUsco X).isEmbedding
  isClosed_range := by
    rw [← closure_subset_iff_isClosed]
    intro F hF
    let x₀ : X := Classical.arbitrary X
    have heq_val : ∀ x : X, F x = F x₀ := fun x ↦ by
      have hzero : Metric.hausdorffDist (F x) (F x₀) = 0 := by
        refine le_antisymm ?_ Metric.hausdorffDist_nonneg
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rw [zero_add]
        have hball : F.ball ({x, x₀} : Set X) (ε / 2) ∈ 𝓝 F :=
          (MinimalUscoSpace.hasBasis_nhds F).mem_of_mem (i := ({x, x₀}, ε / 2))
            ⟨isCompact_singleton.insert x, half_pos hε⟩
        obtain ⟨G, hGF, a, rfl⟩ := mem_closure_iff_nhds.mp hF _ hball
        rw [MinimalUscoSpace.mem_ball] at hGF
        have h1 : Metric.hausdorffDist (F x) {a} < ε / 2 := by
          simpa using hGF x (mem_insert x {x₀})
        have h2 : Metric.hausdorffDist {a} (F x₀) < ε / 2 := by
          rw [Metric.hausdorffDist_comm]
          simpa using hGF x₀ (mem_insert_of_mem x (mem_singleton x₀))
        have hfin : Metric.hausdorffEDist (F x) {a} ≠ ⊤ :=
          Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
            (F.nonempty x) (singleton_nonempty a)
            (F.isCompact x).isBounded isCompact_singleton.isBounded
        calc
          Metric.hausdorffDist (F x) (F x₀) ≤
              Metric.hausdorffDist (F x) {a} + Metric.hausdorffDist {a} (F x₀) :=
            Metric.hausdorffDist_triangle hfin
          _ ≤ ε / 2 + ε / 2 := add_le_add h1.le h2.le
          _ = ε := add_halves ε
      have hfin : Metric.hausdorffEDist (F x) (F x₀) ≠ ⊤ :=
        Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          (F.nonempty x) (F.nonempty x₀) (F.isCompact x).isBounded (F.isCompact x₀).isBounded
      have hed0 : Metric.hausdorffEDist (F x) (F x₀) = 0 := by
        rw [Metric.hausdorffDist, ENNReal.toReal_eq_zero_iff] at hzero
        exact hzero.resolve_right hfin
      exact ((F.isCompact x).isClosed.hausdorffEDist_zero_iff (F.isCompact x₀).isClosed).mp hed0
    have hsub : (F x₀).Subsingleton := by
      intro y₁ hy₁ y₂ hy₂
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      have hball : F.ball ({x₀} : Set X) (ε / 2) ∈ 𝓝 F :=
        (MinimalUscoSpace.hasBasis_nhds F).mem_of_mem (i := ({x₀}, ε / 2))
          ⟨isCompact_singleton, half_pos hε⟩
      obtain ⟨G, hGF, a, rfl⟩ := mem_closure_iff_nhds.mp hF _ hball
      rw [MinimalUscoSpace.mem_ball] at hGF
      have hdist : Metric.hausdorffDist (F x₀) {a} < ε / 2 := by
        simpa using hGF x₀ (mem_singleton x₀)
      have hfin : Metric.hausdorffEDist (F x₀) {a} ≠ ⊤ :=
        Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          (F.nonempty x₀) (singleton_nonempty a)
          (F.isCompact x₀).isBounded isCompact_singleton.isBounded
      obtain ⟨z₁, hz₁, hzy₁⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy₁ hdist hfin
      obtain ⟨z₂, hz₂, hzy₂⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy₂ hdist hfin
      rw [mem_singleton_iff] at hz₁ hz₂
      rw [hz₁] at hzy₁
      rw [hz₂] at hzy₂
      calc
        dist y₁ y₂ ≤ dist y₁ a + dist a y₂ := dist_triangle y₁ a y₂
        _ = dist y₁ a + dist y₂ a := by rw [dist_comm a y₂]
        _ ≤ ε / 2 + ε / 2 := add_le_add hzy₁.le hzy₂.le
        _ = ε := add_halves ε
    obtain ⟨a, ha⟩ := F.nonempty x₀
    refine ⟨a, DFunLike.ext _ _ fun x ↦ ?_⟩
    rw [constMinimalUsco_apply, heq_val x]
    exact Subset.antisymm (singleton_subset_iff.mpr ha)
      fun y hy ↦ mem_singleton_iff.mpr (hsub hy ha)

end ConstMap

/-! ### Discrete domain identification `MU(X, Y) ≃ᵤ Y^X` -/

section Discrete

/-- On a discrete space `X`, every minimal USCO map into a Hausdorff space `Y` is single-valued.
-/
theorem MinimalUscoSpace.eq_singleton_of_discreteTopology {X Y : Type*}
    [TopologicalSpace X] [DiscreteTopology X] [TopologicalSpace Y] [T2Space Y]
    (F : MinimalUscoSpace X Y) (x : X) :
    ∃ y : Y, F x = {y} := by
  obtain ⟨y, hy⟩ := F.nonempty x
  refine ⟨y, Subset.antisymm (fun z hz ↦ ?_) (singleton_subset_iff.mpr hy)⟩
  by_contra hzy
  obtain ⟨W₁, W₂, hW₁, hW₂, hzW₁, hyW₂, hdisj⟩ := t2_separation hzy
  obtain ⟨G, -, ⟨x', hx'G⟩, hGx, hFW₁⟩ :=
    F.isMinimalUsco.exists_isOpen_subset_of_inter_nonempty (isOpen_discrete {x}) hW₁
      ⟨x, mem_singleton x, z, hz, hzW₁⟩
  have hxeq : x' = x := mem_singleton_iff.mp (hGx hx'G)
  exact disjoint_left.mp hdisj (hFW₁ x' hx'G (hxeq.symm ▸ hy)) hyW₂

/-- On a discrete space `X`, every single-valued function `f : X → Y` induces a minimal USCO map
`x ↦ {f x}`. -/
def MinimalUscoSpace.ofFunDiscrete {X Y : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [TopologicalSpace Y] (f : X → Y) : MinimalUscoSpace X Y :=
  MinimalUscoSpace.ofMinimalUsco (fun x ↦ ({f x} : Set Y)) <| by
    rw [isMinimalUsco_iff]
    refine ⟨isUsco_iff.mpr ⟨upperHemicontinuous_iff_exists_isOpen.mpr fun x V _ hV ↦
        ⟨{x}, isOpen_discrete {x}, mem_singleton x,
          iUnion₂_subset fun x' hx' ↦ (mem_singleton_iff.mp hx') ▸ hV⟩,
      fun x ↦ ⟨singleton_nonempty (f x), isCompact_singleton⟩⟩, ?_⟩
    intro G hG hle
    ext x y
    exact ⟨fun hy ↦ hle x hy, fun hy ↦ by
      rw [mem_singleton_iff] at hy
      obtain ⟨z, hz⟩ := hG.nonempty x
      have hzf : z = f x := mem_singleton_iff.mp (hle x hz)
      exact hy.symm ▸ hzf ▸ hz⟩

@[simp]
theorem MinimalUscoSpace.ofFunDiscrete_apply {X Y : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [TopologicalSpace Y] (f : X → Y) (x : X) :
    MinimalUscoSpace.ofFunDiscrete f x = {f x} := by
  rfl

private lemma isUniformInducing_eval_compactMap_of_discrete {X Y : Type*} [TopologicalSpace X]
    [DiscreteTopology X] [UniformSpace Y] :
    IsUniformInducing
      (fun F : CompactMapSpace X Y ↦ fun x ↦ compactAt F x) := by
  have hS : ({K : Set X | IsCompact K}) = {K : Set X | K.Finite} := by
    ext K
    exact ⟨IsCompact.finite_of_discrete, Set.Finite.isCompact⟩
  change IsUniformInducing (UniformOnFun.toFun {K : Set X | IsCompact K})
  rw [hS]
  exact (UniformOnFun.isUniformEmbedding_toFun_finite X (NonemptyCompacts Y)).isUniformInducing

/-- When `X` is discrete and `Y` is a Hausdorff uniform space, `MU(X, Y)` is uniformly isomorphic
to the Tychonoff product `X → Y`. -/
noncomputable def discreteUniformEquiv (X Y : Type*) [TopologicalSpace X] [DiscreteTopology X]
    [UniformSpace Y] [T2Space Y] : MinimalUscoSpace X Y ≃ᵤ (X → Y) where
  toFun F x := (F.nonempty x).choose
  invFun f := MinimalUscoSpace.ofFunDiscrete f
  left_inv F := by
    refine DFunLike.ext _ _ fun x ↦ ?_
    obtain ⟨y₀, hy₀⟩ := F.eq_singleton_of_discreteTopology x
    have hch : (F.nonempty x).choose = y₀ :=
      mem_singleton_iff.mp (hy₀ ▸ (F.nonempty x).choose_spec)
    dsimp only
    rw [MinimalUscoSpace.ofFunDiscrete_apply, hch]
    exact hy₀.symm
  right_inv f := by
    ext x
    dsimp only
    exact mem_singleton_iff.mp
      (MinimalUscoSpace.ofFunDiscrete_apply f x ▸
        ((MinimalUscoSpace.ofFunDiscrete f).nonempty x).choose_spec)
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
        (fun (F : MinimalUscoSpace X Y) (x : X) ↦ F.compactAt x) :=
      isUniformInducing_eval_compactMap_of_discrete.comp
        MinimalUscoSpace.isUniformEmbedding_toCompactMap.isUniformInducing
    have heq : (fun (F : MinimalUscoSpace X Y) (x : X) ↦
          ({(F.nonempty x).choose} : NonemptyCompacts Y)) =
        fun F x ↦ F.compactAt x := by
      funext F x
      apply SetLike.coe_injective
      obtain ⟨y₀, hy₀⟩ := F.eq_singleton_of_discreteTopology x
      have hch : (F.nonempty x).choose = y₀ :=
        mem_singleton_iff.mp (hy₀ ▸ (F.nonempty x).choose_spec)
      rw [NonemptyCompacts.coe_singleton, MinimalUscoSpace.coe_compactAt, hch]
      exact hy₀.symm
    rw [hpi.uniformContinuous_iff]
    change UniformContinuous (fun (F : MinimalUscoSpace X Y) (x : X) ↦
      ({(F.nonempty x).choose} : NonemptyCompacts Y))
    rw [heq]
    exact hcomp.uniformContinuous
  uniformContinuous_invFun := by
    have hcomp : IsUniformInducing
        (fun (F : MinimalUscoSpace X Y) (x : X) ↦ F.compactAt x) :=
      isUniformInducing_eval_compactMap_of_discrete.comp
        MinimalUscoSpace.isUniformEmbedding_toCompactMap.isUniformInducing
    have heq : (fun (f : X → Y) (x : X) ↦ (MinimalUscoSpace.ofFunDiscrete f).compactAt x) =
        fun f x ↦ ({f x} : NonemptyCompacts Y) := by
      funext f x
      apply SetLike.coe_injective
      simp
    rw [hcomp.uniformContinuous_iff]
    change UniformContinuous fun f ↦ (MinimalUscoSpace.ofFunDiscrete f).compactAt
    rw [heq]
    exact Pi.uniformContinuous_postcomp
      NonemptyCompacts.isUniformEmbedding_singleton.uniformContinuous

@[simp]
theorem discreteUniformEquiv_apply {X Y : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [UniformSpace Y] [T2Space Y] (F : MinimalUscoSpace X Y) (x : X) :
    ({discreteUniformEquiv X Y F x} : Set Y) = F x := by
  obtain ⟨y₀, hy₀⟩ := F.eq_singleton_of_discreteTopology x
  have hch : (F.nonempty x).choose = y₀ :=
    mem_singleton_iff.mp (hy₀ ▸ (F.nonempty x).choose_spec)
  change ({(F.nonempty x).choose} : Set Y) = F x
  rw [hch]
  exact hy₀.symm

@[simp]
theorem discreteUniformEquiv_symm_apply {X Y : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [UniformSpace Y] [T2Space Y] (f : X → Y) (x : X) :
    (discreteUniformEquiv X Y).symm f x = {f x} := by
  rfl

end Discrete

/-! ### Topological sum homeomorphism -/

section Sum

private lemma isUsco_sum_iff {X₁ X₂ Y : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace Y] {F : X₁ ⊕ X₂ → Set Y} :
    IsUsco F ↔ IsUsco (F ∘ Sum.inl) ∧ IsUsco (F ∘ Sum.inr) := by
  constructor
  · intro hF
    refine ⟨?_, ?_⟩
    · refine isUsco_iff.mpr ⟨upperHemicontinuous_iff_exists_isOpen.mpr fun x₁ V hV hFV ↦ ?_,
        fun x₁ ↦ ⟨hF.nonempty (.inl x₁), hF.isCompact (.inl x₁)⟩⟩
      obtain ⟨U, hU, hxU, hFU⟩ :=
        upperHemicontinuous_iff_exists_isOpen.mp hF.upperHemicontinuous (.inl x₁) V hV hFV
      exact ⟨Sum.inl ⁻¹' U, hU.preimage continuous_inl, hxU,
        iUnion₂_subset fun x' hx' ↦ iUnion₂_subset_iff.mp hFU (.inl x') hx'⟩
    · refine isUsco_iff.mpr ⟨upperHemicontinuous_iff_exists_isOpen.mpr fun x₂ V hV hFV ↦ ?_,
        fun x₂ ↦ ⟨hF.nonempty (.inr x₂), hF.isCompact (.inr x₂)⟩⟩
      obtain ⟨U, hU, hxU, hFU⟩ :=
        upperHemicontinuous_iff_exists_isOpen.mp hF.upperHemicontinuous (.inr x₂) V hV hFV
      exact ⟨Sum.inr ⁻¹' U, hU.preimage continuous_inr, hxU,
        iUnion₂_subset fun x' hx' ↦ iUnion₂_subset_iff.mp hFU (.inr x') hx'⟩
  · rintro ⟨h₁, h₂⟩
    refine isUsco_iff.mpr ⟨upperHemicontinuous_iff_exists_isOpen.mpr fun x V hV hFV ↦ ?_,
      fun x ↦ by
        rcases x with x₁ | x₂
        · exact ⟨h₁.nonempty x₁, h₁.isCompact x₁⟩
        · exact ⟨h₂.nonempty x₂, h₂.isCompact x₂⟩⟩
    rcases x with x₁ | x₂
    · obtain ⟨U, hU, hxU, hFU⟩ :=
        upperHemicontinuous_iff_exists_isOpen.mp h₁.upperHemicontinuous x₁ V hV hFV
      refine ⟨Sum.inl '' U, isOpenMap_inl _ hU, ⟨x₁, hxU, rfl⟩,
        iUnion₂_subset fun z hz ↦ ?_⟩
      rcases hz with ⟨x', hx', rfl⟩
      exact iUnion₂_subset_iff.mp hFU x' hx'
    · obtain ⟨U, hU, hxU, hFU⟩ :=
        upperHemicontinuous_iff_exists_isOpen.mp h₂.upperHemicontinuous x₂ V hV hFV
      refine ⟨Sum.inr '' U, isOpenMap_inr _ hU, ⟨x₂, hxU, rfl⟩,
        iUnion₂_subset fun z hz ↦ ?_⟩
      rcases hz with ⟨x', hx', rfl⟩
      exact iUnion₂_subset_iff.mp hFU x' hx'

private lemma isMinimalUsco_sum_iff {X₁ X₂ Y : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace Y] {F : X₁ ⊕ X₂ → Set Y} :
    IsMinimalUsco F ↔ IsMinimalUsco (F ∘ Sum.inl) ∧ IsMinimalUsco (F ∘ Sum.inr) := by
  constructor
  · intro hF
    rw [isMinimalUsco_iff] at hF
    obtain ⟨hFusco, hFmin⟩ := hF
    obtain ⟨h₁, h₂⟩ := isUsco_sum_iff.mp hFusco
    refine ⟨isMinimalUsco_iff.mpr ⟨h₁, fun G₁ hG₁ hle₁ ↦ ?_⟩,
      isMinimalUsco_iff.mpr ⟨h₂, fun G₂ hG₂ hle₂ ↦ ?_⟩⟩
    · have hG : IsUsco (Sum.elim G₁ (F ∘ Sum.inr)) :=
        isUsco_sum_iff.mpr ⟨hG₁, h₂⟩
      have hGeq : Sum.elim G₁ (F ∘ Sum.inr) = F := hFmin hG fun x ↦ by
        rcases x with x₁ | x₂
        · exact hle₁ x₁
        · exact Subset.rfl
      ext x₁ y
      exact congrArg (fun M ↦ y ∈ M (.inl x₁)) hGeq |> eq_iff_iff.mp
    · have hG : IsUsco (Sum.elim (F ∘ Sum.inl) G₂) :=
        isUsco_sum_iff.mpr ⟨h₁, hG₂⟩
      have hGeq : Sum.elim (F ∘ Sum.inl) G₂ = F := hFmin hG fun x ↦ by
        rcases x with x₁ | x₂
        · exact Subset.rfl
        · exact hle₂ x₂
      ext x₂ y
      exact congrArg (fun M ↦ y ∈ M (.inr x₂)) hGeq |> eq_iff_iff.mp
  · rintro ⟨h₁, h₂⟩
    rw [isMinimalUsco_iff] at h₁ h₂ ⊢
    refine ⟨isUsco_sum_iff.mpr ⟨h₁.1, h₂.1⟩, fun G hG hle ↦ ?_⟩
    obtain ⟨hG₁, hG₂⟩ := isUsco_sum_iff.mp hG
    have h₁eq : G ∘ Sum.inl = F ∘ Sum.inl := h₁.2 hG₁ fun x₁ ↦ hle (.inl x₁)
    have h₂eq : G ∘ Sum.inr = F ∘ Sum.inr := h₂.2 hG₂ fun x₂ ↦ hle (.inr x₂)
    ext x y
    rcases x with x₁ | x₂
    · exact congrArg (fun M ↦ y ∈ M x₁) h₁eq |> eq_iff_iff.mp
    · exact congrArg (fun M ↦ y ∈ M x₂) h₂eq |> eq_iff_iff.mp

/-- Uniform isomorphism `MU(X₁ ⊕ X₂, Y) ≃ᵤ MU(X₁, Y) × MU(X₂, Y)` for any topological sum
`X₁ ⊕ X₂`. -/
def sumUniformEquiv (X₁ X₂ Y : Type*) [TopologicalSpace X₁] [TopologicalSpace X₂]
    [UniformSpace Y] :
    MinimalUscoSpace (X₁ ⊕ X₂) Y ≃ᵤ MinimalUscoSpace X₁ Y × MinimalUscoSpace X₂ Y where
  toFun F :=
    (MinimalUscoSpace.ofMinimalUsco (F ∘ Sum.inl) (isMinimalUsco_sum_iff.mp F.isMinimalUsco).1,
     MinimalUscoSpace.ofMinimalUsco (F ∘ Sum.inr) (isMinimalUsco_sum_iff.mp F.isMinimalUsco).2)
  invFun p :=
    MinimalUscoSpace.ofMinimalUsco (Sum.elim p.1 p.2)
      (isMinimalUsco_sum_iff.mpr ⟨p.1.isMinimalUsco, p.2.isMinimalUsco⟩)
  left_inv F := DFunLike.ext _ _ fun x ↦ by rcases x with x₁ | x₂ <;> simp
  right_inv p := Prod.ext (DFunLike.ext _ _ fun _ ↦ by simp) (DFunLike.ext _ _ fun _ ↦ by simp)
  uniformContinuous_toFun := by
    have hp1 : MapsTo (Sum.inl '' ·) {K : Set X₁ | IsCompact K}
        {K : Set (X₁ ⊕ X₂) | IsCompact K} :=
      fun _ hK ↦ hK.image continuous_inl
    have hp2 : MapsTo (Sum.inr '' ·) {K : Set X₂ | IsCompact K}
        {K : Set (X₁ ⊕ X₂) | IsCompact K} :=
      fun _ hK ↦ hK.image continuous_inr
    have hc1 := (UniformOnFun.precomp_uniformContinuous (β := NonemptyCompacts Y) hp1).comp
      MinimalUscoSpace.isUniformEmbedding_toCompactMap.uniformContinuous
    have hc2 := (UniformOnFun.precomp_uniformContinuous (β := NonemptyCompacts Y) hp2).comp
      MinimalUscoSpace.isUniformEmbedding_toCompactMap.uniformContinuous
    have heq1 :
        (fun F : MinimalUscoSpace (X₁ ⊕ X₂) Y ↦
          (MinimalUscoSpace.ofMinimalUsco (F ∘ Sum.inl)
            (isMinimalUsco_sum_iff.mp F.isMinimalUsco).1).toCompactMap) =
        fun F ↦ UniformOnFun.ofFun {K : Set X₁ | IsCompact K}
          (UniformOnFun.toFun {K : Set (X₁ ⊕ X₂) | IsCompact K} F.toCompactMap ∘ Sum.inl) := by
      funext F
      apply CompactMapSpace.ext
      intro x₁
      change ((MinimalUscoSpace.ofMinimalUsco (F ∘ Sum.inl)
        (isMinimalUsco_sum_iff.mp F.isMinimalUsco).1) x₁ : Set Y) = F (.inl x₁)
      simp
    have heq2 :
        (fun F : MinimalUscoSpace (X₁ ⊕ X₂) Y ↦
          (MinimalUscoSpace.ofMinimalUsco (F ∘ Sum.inr)
            (isMinimalUsco_sum_iff.mp F.isMinimalUsco).2).toCompactMap) =
        fun F ↦ UniformOnFun.ofFun {K : Set X₂ | IsCompact K}
          (UniformOnFun.toFun {K : Set (X₁ ⊕ X₂) | IsCompact K} F.toCompactMap ∘ Sum.inr) := by
      funext F
      apply CompactMapSpace.ext
      intro x₂
      change ((MinimalUscoSpace.ofMinimalUsco (F ∘ Sum.inr)
        (isMinimalUsco_sum_iff.mp F.isMinimalUsco).2) x₂ : Set Y) = F (.inr x₂)
      simp
    refine UniformContinuous.prodMk ?_ ?_
    · rw [MinimalUscoSpace.isUniformEmbedding_toCompactMap.isUniformInducing.uniformContinuous_iff]
      change UniformContinuous (fun F : MinimalUscoSpace (X₁ ⊕ X₂) Y ↦
        (MinimalUscoSpace.ofMinimalUsco (F ∘ Sum.inl)
          (isMinimalUsco_sum_iff.mp F.isMinimalUsco).1).toCompactMap)
      rw [heq1]
      exact hc1
    · rw [MinimalUscoSpace.isUniformEmbedding_toCompactMap.isUniformInducing.uniformContinuous_iff]
      change UniformContinuous (fun F : MinimalUscoSpace (X₁ ⊕ X₂) Y ↦
        (MinimalUscoSpace.ofMinimalUsco (F ∘ Sum.inr)
          (isMinimalUsco_sum_iff.mp F.isMinimalUsco).2).toCompactMap)
      rw [heq2]
      exact hc2
  uniformContinuous_invFun := by
    rw [MinimalUscoSpace.isUniformEmbedding_toCompactMap.isUniformInducing.uniformContinuous_iff]
    let 𝔖 : Set (Set (X₁ ⊕ X₂)) := {K | IsCompact K}
    let 𝔗₁ : Set (Set X₁) := {K | IsCompact K}
    let 𝔗₂ : Set (Set X₂) := {K | IsCompact K}
    let split : CompactMapSpace (X₁ ⊕ X₂) Y →
        CompactMapSpace X₁ Y × CompactMapSpace X₂ Y := fun F ↦
      (UniformOnFun.ofFun 𝔗₁ (UniformOnFun.toFun 𝔖 F ∘ Sum.inl),
       UniformOnFun.ofFun 𝔗₂ (UniformOnFun.toFun 𝔖 F ∘ Sum.inr))
    have hsplit :
        UniformSpace.comap split (inferInstance :
            UniformSpace (CompactMapSpace X₁ Y × CompactMapSpace X₂ Y)) =
          (inferInstance : UniformSpace (CompactMapSpace (X₁ ⊕ X₂) Y)) := by
      have heq := @UniformOnFun.uniformSpace_eq_inf_precomp_of_cover (X₁ ⊕ X₂)
        (NonemptyCompacts Y) inferInstance 𝔖 X₁ X₂ Sum.inl Sum.inr 𝔗₁ 𝔗₂
        (fun _ hK ↦ hK.image continuous_inl)
        (fun _ hK ↦ hK.image continuous_inr)
        (fun _ hK ↦ Topology.IsClosedEmbedding.inl.isCompact_preimage hK)
        (fun _ hK ↦ Topology.IsClosedEmbedding.inr.isCompact_preimage hK)
        (fun S _ ↦ by rw [Set.range_inl_union_range_inr]; exact subset_univ S)
      change UniformSpace.comap split
          (UniformSpace.comap Prod.fst _ ⊓ UniformSpace.comap Prod.snd _) = _
      rw [UniformSpace.comap_inf, ← UniformSpace.comap_comap, ← UniformSpace.comap_comap]
      exact heq.symm
    have hind : IsUniformInducing split := isUniformInducing_iff_uniformSpace.mpr hsplit
    rw [hind.uniformContinuous_iff]
    have hcomp :
        (fun p : MinimalUscoSpace X₁ Y × MinimalUscoSpace X₂ Y ↦
          split (MinimalUscoSpace.ofMinimalUsco (Sum.elim p.1 p.2)
            (isMinimalUsco_sum_iff.mpr ⟨p.1.isMinimalUsco, p.2.isMinimalUsco⟩)).toCompactMap) =
        Prod.map MinimalUscoSpace.toCompactMap MinimalUscoSpace.toCompactMap := by
      funext p
      refine Prod.ext (CompactMapSpace.ext fun x₁ ↦ ?_) (CompactMapSpace.ext fun x₂ ↦ ?_)
      · rfl
      · rfl
    change UniformContinuous (fun p : MinimalUscoSpace X₁ Y × MinimalUscoSpace X₂ Y ↦
      split (MinimalUscoSpace.ofMinimalUsco (Sum.elim p.1 p.2)
        (isMinimalUsco_sum_iff.mpr ⟨p.1.isMinimalUsco, p.2.isMinimalUsco⟩)).toCompactMap)
    rw [hcomp]
    exact MinimalUscoSpace.isUniformEmbedding_toCompactMap.uniformContinuous.prodMap
      MinimalUscoSpace.isUniformEmbedding_toCompactMap.uniformContinuous

@[simp]
theorem sumUniformEquiv_fst_apply {X₁ X₂ Y : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [UniformSpace Y] (F : MinimalUscoSpace (X₁ ⊕ X₂) Y) (x₁ : X₁) :
    (sumUniformEquiv X₁ X₂ Y F).1 x₁ = F (.inl x₁) := by rfl

@[simp]
theorem sumUniformEquiv_snd_apply {X₁ X₂ Y : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [UniformSpace Y] (F : MinimalUscoSpace (X₁ ⊕ X₂) Y) (x₂ : X₂) :
    (sumUniformEquiv X₁ X₂ Y F).2 x₂ = F (.inr x₂) := by rfl

@[simp]
theorem sumUniformEquiv_symm_inl {X₁ X₂ Y : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [UniformSpace Y] (p : MinimalUscoSpace X₁ Y × MinimalUscoSpace X₂ Y) (x₁ : X₁) :
    ((sumUniformEquiv X₁ X₂ Y).symm p) (.inl x₁) = p.1 x₁ := by rfl

@[simp]
theorem sumUniformEquiv_symm_inr {X₁ X₂ Y : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [UniformSpace Y] (p : MinimalUscoSpace X₁ Y × MinimalUscoSpace X₂ Y) (x₂ : X₂) :
    ((sumUniformEquiv X₁ X₂ Y).symm p) (.inr x₂) = p.2 x₂ := by rfl

private lemma isUsco_comp_homeomorph {X₁ X₂ Y : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace Y] (e : X₁ ≃ₜ X₂) {F : X₂ → Set Y} (hF : IsUsco F) :
    IsUsco (F ∘ e) := by
  refine isUsco_iff.mpr ⟨upperHemicontinuous_iff_exists_isOpen.mpr fun x₁ V hV hFV ↦ ?_,
    fun x₁ ↦ ⟨hF.nonempty (e x₁), hF.isCompact (e x₁)⟩⟩
  obtain ⟨U, hU, hxU, hFU⟩ :=
    upperHemicontinuous_iff_exists_isOpen.mp hF.upperHemicontinuous (e x₁) V hV hFV
  exact ⟨e ⁻¹' U, hU.preimage e.continuous, hxU,
    iUnion₂_subset fun z hz ↦ iUnion₂_subset_iff.mp hFU (e z) hz⟩

private lemma isMinimalUsco_comp_homeomorph {X₁ X₂ Y : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace Y] (e : X₁ ≃ₜ X₂) {F : X₂ → Set Y}
    (hF : IsMinimalUsco F) : IsMinimalUsco (F ∘ e) := by
  rw [isMinimalUsco_iff] at hF ⊢
  refine ⟨isUsco_comp_homeomorph e hF.1, fun G hG hle ↦ ?_⟩
  have hGe : IsUsco (G ∘ e.symm) := isUsco_comp_homeomorph e.symm hG
  have hGeq : G ∘ e.symm = F := hF.2 hGe fun x₂ ↦ by
    simpa [Function.comp_apply, e.apply_symm_apply] using hle (e.symm x₂)
  ext x₁ y
  have := congrArg (fun M ↦ y ∈ M (e x₁)) hGeq
  simpa [Function.comp_apply, e.symm_apply_apply] using this

/-- Domain homeomorphism transfer `MU(X₂, Y) ≃ᵤ MU(X₁, Y)`. -/
def congrDomainUniformEquiv {X₁ X₂ : Type*} (Y : Type*) [TopologicalSpace X₁]
    [TopologicalSpace X₂] [UniformSpace Y] (e : X₁ ≃ₜ X₂) :
    MinimalUscoSpace X₂ Y ≃ᵤ MinimalUscoSpace X₁ Y where
  toFun F :=
    MinimalUscoSpace.ofMinimalUsco (F ∘ e) (isMinimalUsco_comp_homeomorph e F.isMinimalUsco)
  invFun G :=
    MinimalUscoSpace.ofMinimalUsco (G ∘ e.symm)
      (isMinimalUsco_comp_homeomorph e.symm G.isMinimalUsco)
  left_inv F := DFunLike.ext _ _ fun _ ↦ by simp
  right_inv G := DFunLike.ext _ _ fun _ ↦ by simp
  uniformContinuous_toFun := by
    rw [MinimalUscoSpace.isUniformEmbedding_toCompactMap.isUniformInducing.uniformContinuous_iff]
    let eC : CompactMapSpace X₂ Y ≃ᵤ CompactMapSpace X₁ Y :=
      (UniformOnFun.congrLeft (𝔗 := {K : Set X₁ | IsCompact K})
        (𝔖 := {K : Set X₂ | IsCompact K}) e.toEquiv
        (fun _ hK ↦ hK.image e.continuous)
        (fun _ hK ↦ e.isClosedEmbedding.isCompact_preimage hK)).symm
    have heq :
        (fun F : MinimalUscoSpace X₂ Y ↦
          (MinimalUscoSpace.ofMinimalUsco (F ∘ e)
            (isMinimalUsco_comp_homeomorph e F.isMinimalUsco)).toCompactMap) =
        eC ∘ MinimalUscoSpace.toCompactMap := by
      funext F
      apply CompactMapSpace.ext
      intro x₁
      dsimp only [eC, UniformOnFun.congrLeft, compactAt_def]
      rfl
    change UniformContinuous (fun F : MinimalUscoSpace X₂ Y ↦
      (MinimalUscoSpace.ofMinimalUsco (F ∘ e)
        (isMinimalUsco_comp_homeomorph e F.isMinimalUsco)).toCompactMap)
    rw [heq]
    exact eC.uniformContinuous.comp
      MinimalUscoSpace.isUniformEmbedding_toCompactMap.uniformContinuous
  uniformContinuous_invFun := by
    rw [MinimalUscoSpace.isUniformEmbedding_toCompactMap.isUniformInducing.uniformContinuous_iff]
    let eC : CompactMapSpace X₁ Y ≃ᵤ CompactMapSpace X₂ Y :=
      (UniformOnFun.congrLeft (𝔗 := {K : Set X₂ | IsCompact K})
        (𝔖 := {K : Set X₁ | IsCompact K}) e.symm.toEquiv
        (fun _ hK ↦ hK.image e.symm.continuous)
        (fun _ hK ↦ e.symm.isClosedEmbedding.isCompact_preimage hK)).symm
    have heq :
        (fun G : MinimalUscoSpace X₁ Y ↦
          (MinimalUscoSpace.ofMinimalUsco (G ∘ e.symm)
            (isMinimalUsco_comp_homeomorph e.symm G.isMinimalUsco)).toCompactMap) =
        eC ∘ MinimalUscoSpace.toCompactMap := by
      funext G
      apply CompactMapSpace.ext
      intro x₂
      dsimp only [eC, UniformOnFun.congrLeft, compactAt_def]
      rfl
    change UniformContinuous (fun G : MinimalUscoSpace X₁ Y ↦
      (MinimalUscoSpace.ofMinimalUsco (G ∘ e.symm)
        (isMinimalUsco_comp_homeomorph e.symm G.isMinimalUsco)).toCompactMap)
    rw [heq]
    exact eC.uniformContinuous.comp
      MinimalUscoSpace.isUniformEmbedding_toCompactMap.uniformContinuous

@[simp]
theorem congrDomainUniformEquiv_apply {X₁ X₂ : Type*} (Y : Type*) [TopologicalSpace X₁]
    [TopologicalSpace X₂] [UniformSpace Y] (e : X₁ ≃ₜ X₂)
    (F : MinimalUscoSpace X₂ Y) (x₁ : X₁) :
    congrDomainUniformEquiv Y e F x₁ = F (e x₁) := by rfl

@[simp]
theorem congrDomainUniformEquiv_symm_apply {X₁ X₂ : Type*} (Y : Type*) [TopologicalSpace X₁]
    [TopologicalSpace X₂] [UniformSpace Y] (e : X₁ ≃ₜ X₂)
    (G : MinimalUscoSpace X₁ Y) (x₂ : X₂) :
    (congrDomainUniformEquiv Y e).symm G x₂ = G (e.symm x₂) := by rfl

/-- Uniform isomorphism `MU(X, Y) ≃ᵤ MU(X₁, Y) × MU(X₂, Y)` induced by a homeomorphism
`X₁ ⊕ X₂ ≃ₜ X`. -/
def sumUniformEquivOfHomeomorph {X X₁ X₂ Y : Type*} [TopologicalSpace X] [TopologicalSpace X₁]
    [TopologicalSpace X₂] [UniformSpace Y] (e : X₁ ⊕ X₂ ≃ₜ X) :
    MinimalUscoSpace X Y ≃ᵤ MinimalUscoSpace X₁ Y × MinimalUscoSpace X₂ Y :=
  (congrDomainUniformEquiv Y e).trans (sumUniformEquiv X₁ X₂ Y)

/-- Homeomorphism `MU(X, Y) ≃ₜ MU(K, Y) × MU(↥Kᶜ, Y)` induced by a clopen decomposition
`X = K ⊔ Kᶜ`. -/
noncomputable def clopenHomeomorph {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    {K : Set X} (hK : IsClopen K) :
    MinimalUscoSpace X Y ≃ₜ MinimalUscoSpace K Y × MinimalUscoSpace (↥Kᶜ) Y := by
  let e : K ⊕ ↥Kᶜ ≃ X :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x ↦ by classical exact if hx : x ∈ K then .inl ⟨x, hx⟩ else .inr ⟨x, hx⟩
      left_inv := fun z ↦ by
        rcases z with ⟨x, hx⟩ | ⟨x, hx⟩
        · simp [hx]
        · have hx' : x ∉ K := hx
          simp [hx']
      right_inv := fun x ↦ by
        by_cases hx : x ∈ K <;> simp [hx] }
  have he_cont : Continuous e := continuous_subtype_val.sumElim continuous_subtype_val
  have he_open : IsOpenMap e := by
    intro U hU
    rw [isOpen_sum_iff] at hU
    have himg : e '' U = Subtype.val '' (Sum.inl ⁻¹' U) ∪ Subtype.val '' (Sum.inr ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        rcases z with ⟨x, hx⟩ | ⟨x, hx⟩
        · exact Or.inl ⟨⟨x, hx⟩, hz, rfl⟩
        · exact Or.inr ⟨⟨x, hx⟩, hz, rfl⟩
      · rintro (⟨⟨x, hx⟩, hz, rfl⟩ | ⟨⟨x, hx⟩, hz, rfl⟩)
        · exact ⟨.inl ⟨x, hx⟩, hz, rfl⟩
        · exact ⟨.inr ⟨x, hx⟩, hz, rfl⟩
    rw [himg]
    exact (hK.isOpen.isOpenMap_subtype_val _ hU.1).union
      (hK.compl.isOpen.isOpenMap_subtype_val _ hU.2)
  let h : K ⊕ ↥Kᶜ ≃ₜ X :=
    { toEquiv := e
      continuous_toFun := he_cont
      continuous_invFun := continuous_def.mpr fun U hU ↦ by
        change IsOpen (e.symm ⁻¹' U)
        rw [← Equiv.image_eq_preimage_symm]
        exact he_open U hU }
  exact (sumUniformEquivOfHomeomorph h).toHomeomorph

end Sum

attribute [nolint defsWithUnderscore] CompactMapSpace compactAt ofCompactMap
  compactConvergenceEntourage compactConvergenceBall minimalUscoSet MinimalUscoSpace.toCompactMap
  instFunLikeMinimalUscoSpace MinimalUscoSpace.compactAt MinimalUscoSpace.ofMinimalUsco
  MinimalUscoSpace.instUniformSpace MinimalUscoSpace.ball constMinimalUsco
  MinimalUscoSpace.ofFunDiscrete discreteUniformEquiv sumUniformEquiv congrDomainUniformEquiv
  sumUniformEquivOfHomeomorph clopenHomeomorph

end Papers.arxiv_2408_07409
