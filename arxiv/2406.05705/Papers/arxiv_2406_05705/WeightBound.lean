module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Maslyuchenko, Vadym Myronyk,
   Roman Ivasiuk, "Compact subspaces of the space of separately continuous functions with the
   cross-uniform topology", arXiv:2406.05705 (v1), https://arxiv.org/abs/2406.05705v1, DOI:
   https://doi.org/10.1016/j.topol.2024.109047. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05705.EberleinReduction
public import Papers.arxiv_2406_05705.SharpCellularity

import PaperLib.Topology.Cardinal.ProductWeightCellularity
import PaperLib.Topology.Compactness.CountableNetwork
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Coordinate Swap, Target Postcomposition, and Weight Bounds on $S(X \times Y, Z)$

This module formalizes symmetry/postcomposition functoriality and the strict topological weight
upper bound from Section 6 of O. Maslyuchenko, V. Myronyk, and R. Ivasiuk, *Compact subspaces of
the space of separately continuous functions with the cross-uniform topology*
(`arXiv:2406.05705v1`). Combining the reduction of compact subspaces of $S(X \times Y, Z)$ to
Eberlein compacta (`EberleinReduction.lean`) with sharp cellularity and cardinal-invariant
equalities on Eberlein compacta (`SharpCellularity.lean`), it proves
$w(K) < \min\{\hat{c}(X), \hat{c}(Y)\}$ for compact subspaces $K \subseteq S(X \times Y, Z)$ over
infinite compact Hausdorff spaces $X, Y$ and metrizable $Z$, under standard Lean axioms.

## Main declarations

* `SeparatelyContinuousMap.swap`, `SeparatelyContinuousMap.swapHomeomorph`,
  `SeparatelyContinuousMap.postcomp`, `SeparatelyContinuousMap.isEmbedding_postcomp`:
  coordinate-swap homeomorphism $S(X \times Y, Z) \simeq_t S(Y \times X, Z)$ and embedding induced
  by a target embedding $Z \hookrightarrow Z'$.
* `SeparatelyContinuousMap.curryContinuousMap`,
  `SeparatelyContinuousMap.continuous_curryContinuousMap_eval`,
  `SeparatelyContinuousMap.continuous_of_continuous_curryContinuousMap`,
  `SeparatelyContinuousMap.exists_not_continuous_curryContinuousMap_unitInterval`: horizontal-slice
  currying $x \mapsto s(x, \cdot) \in C(Y, Z)$, slice-evaluation continuity, joint continuity from
  continuous currying, and a unit-interval counterexample.
* `SeparatelyContinuousMap.topologicalWeight_lt_min_lift_cellularityHat_of_isCompact`,
  `SeparatelyContinuousMap.topologicalWeight_lt_min_cellularityHat_of_isCompact`,
  `SeparatelyContinuousMap.topologicalWeight_lt_min_cellularityHat_of_isEmbedding`: strict weight
  bound $w(K) < \min\{\hat{c}(X), \hat{c}(Y)\}$ for compact subspaces and embeddings.

## Source correspondence

* `main.tex`, Section 6:
  `SeparatelyContinuousMap.topologicalWeight_lt_min_lift_cellularityHat_of_isCompact`,
  `SeparatelyContinuousMap.topologicalWeight_lt_min_cellularityHat_of_isCompact`,
  `SeparatelyContinuousMap.topologicalWeight_lt_min_cellularityHat_of_isEmbedding`.

## Formalization Notes

* `main.tex`, Section 6:
  mapping $s \in S(X \times Y, Z)$ to $x \mapsto s(x, \cdot)$ in $C_p(X, C(Y, Z))$ under the
  supremum metric requires joint continuity of $s$ and fails on $[0, 1]^2$
  (`exists_not_continuous_curryContinuousMap_unitInterval`); evaluating slices on a dense subset
  $A \subseteq \widetilde{X}$ of cardinality $d(\widetilde{X})$ into $C(Y, Z)^A$ proves the bound.
-/

public section

namespace Papers.arxiv_2406_05705

open Cardinal Filter Function Set TopologicalSpace Topology
open scoped unitInterval

namespace SeparatelyContinuousMap

/-! ### 1. Coordinate swap and target postcomposition on $S(X \times Y, Z)$ -/

section SwapAndPostcomp

universe u v w w'

private lemma image_prodSwap_cross_singleton {X : Type u} {Y : Type v} (b : Y) (a : X) :
    Prod.swap '' cross {(b, a)} = cross {(a, b)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, mem_cross_singleton_iff]
  exact ⟨fun ⟨_, _, h, rfl, rfl⟩ ↦ h.symm, fun h ↦ ⟨y, x, h.symm, rfl, rfl⟩⟩

private lemma image_prodSwap_mem_croFamily {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {A : Set (Y × X)} (hA : A ∈ croFamily Y X) :
    Prod.swap '' A ∈ croFamily X Y := by
  obtain ⟨C, hC, G, hGC, hGo, rfl⟩ := mem_croFamily_iff.mp hA
  obtain ⟨⟨b, a⟩, rfl⟩ := mem_crFamily_iff.mp hC
  let e : Y × X ≃ₜ X × Y := Homeomorph.prodComm Y X
  have he_eq : (e : Y × X → X × Y) = Prod.swap := rfl
  obtain ⟨O, hOo, hOG⟩ := isOpen_induced_iff.mp hGo
  have hG_eq : G = cross {(b, a)} ∩ O := by
    ext p
    refine ⟨fun hpG ↦ ⟨hGC hpG, ?_⟩, fun ⟨hpC, hpO⟩ ↦ ?_⟩
    · have hp_pre : (⟨p, hGC hpG⟩ : ↥(cross {(b, a)})) ∈ Subtype.val ⁻¹' G := hpG
      rwa [← hOG] at hp_pre
    · have hp_pre : (⟨p, hpC⟩ : ↥(cross {(b, a)})) ∈ Subtype.val ⁻¹' O := hpO
      rwa [hOG] at hp_pre
  refine mem_croFamily_iff.mpr
    ⟨cross {(a, b)}, cross_singleton_mem_crFamily (a, b), e '' G, ?_, ?_, ?_⟩
  · rw [he_eq, ← image_prodSwap_cross_singleton b a]
    exact Set.image_mono hGC
  · refine isOpen_induced_iff.mpr ⟨e '' O, e.isOpenMap O hOo, ?_⟩
    ext ⟨p, hpC⟩
    have hp_img : p ∈ e '' cross {(b, a)} := by
      rw [he_eq, image_prodSwap_cross_singleton b a]; exact hpC
    rw [hG_eq, Set.image_inter e.injective]
    simp only [Set.mem_preimage, Set.mem_inter_iff]
    exact ⟨fun hpO ↦ ⟨hp_img, hpO⟩, fun h ↦ h.2⟩
  · rw [← he_eq, Set.image_inter e.injective, ← e.image_closure, he_eq,
      image_prodSwap_cross_singleton b a]

/-- Coordinate swap $S(X \times Y, Z) \to S(Y \times X, Z)$ sending $s$ to
$(y, x) \mapsto s(x, y)$. -/
def swap {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (s : SeparatelyContinuousMap X Y Z) : SeparatelyContinuousMap Y X Z :=
  mk (fun p ↦ s p.swap)
    (isSeparatelyContinuous_iff.mpr
      ⟨fun y ↦ s.continuous_snd_fixed y, fun x ↦ s.continuous_fst_fixed x⟩)

/-- Definitional unfolding of `SeparatelyContinuousMap.swap`. -/
theorem swap_def {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (s : SeparatelyContinuousMap X Y Z) :
    s.swap =
      mk (fun p ↦ s p.swap)
        (isSeparatelyContinuous_iff.mpr
          ⟨fun y ↦ s.continuous_snd_fixed y, fun x ↦ s.continuous_fst_fixed x⟩) := by
  rfl

/-- Coercion of `SeparatelyContinuousMap.swap` equals precomposition with `Prod.swap`. -/
@[simp]
theorem coe_swap {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (s : SeparatelyContinuousMap X Y Z) :
    (s.swap : Y × X → Z) = s ∘ Prod.swap := by
  rfl

/-- Pointwise evaluation of `SeparatelyContinuousMap.swap`. -/
@[simp, grind =]
theorem swap_apply {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (s : SeparatelyContinuousMap X Y Z) (p : Y × X) :
    s.swap p = s p.swap := by
  rfl

/-- `SeparatelyContinuousMap.swap` is an involution. -/
@[simp]
theorem swap_swap {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (s : SeparatelyContinuousMap X Y Z) :
    s.swap.swap = s := by
  rfl

/-- Coordinate swap `swap : S(X × Y, Z) → S(Y × X, Z)` is continuous with respect to the
cross-open topology. -/
theorem continuous_swap {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] :
    Continuous (swap : SeparatelyContinuousMap X Y Z → SeparatelyContinuousMap Y X Z) := by
  change @Continuous (SeparatelyContinuousMap X Y Z) (SeparatelyContinuousMap Y X Z)
    crossOpenTopology crossOpenTopology swap
  rw [crossOpenTopology_eq_generateFrom (X := Y) (Y := X) (Z := Z), continuous_generateFrom_iff]
  rintro U hU
  obtain ⟨A, hA, W, hWo, rfl⟩ := mem_crossOpenSubbase_iff.mp hU
  have hpre :
      (swap : SeparatelyContinuousMap X Y Z → SeparatelyContinuousMap Y X Z) ⁻¹'
          crossOpenSet A W = crossOpenSet (Prod.swap '' A) W := by
    ext s
    simp only [Set.mem_preimage, mem_crossOpenSet_iff, Set.MapsTo, Set.mem_image,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, swap_apply]
  rw [hpre]
  exact isOpen_crossOpenSet (image_prodSwap_mem_croFamily hA) hWo

/-- Coordinate-swap homeomorphism $S(X \times Y, Z) \simeq_t S(Y \times X, Z)$ for arbitrary
topological spaces $X$, $Y$, and $Z$. -/
def swapHomeomorph (X : Type u) (Y : Type v) (Z : Type w)
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] :
    SeparatelyContinuousMap X Y Z ≃ₜ SeparatelyContinuousMap Y X Z where
  toFun := swap
  invFun := swap
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_swap
  continuous_invFun := continuous_swap

/-- Application of `swapHomeomorph` equals `swap`. -/
@[simp, grind =]
theorem swapHomeomorph_apply {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (s : SeparatelyContinuousMap X Y Z) :
    swapHomeomorph X Y Z s = s.swap := by
  rfl

/-- Inverse application of `swapHomeomorph` equals `swap`. -/
@[simp, grind =]
theorem swapHomeomorph_symm_apply {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (s : SeparatelyContinuousMap Y X Z) :
    (swapHomeomorph X Y Z).symm s = s.swap := by
  rfl

/-- Target postcomposition $S(X \times Y, Z) \to S(X \times Y, Z')$ induced by a continuous map
$g : C(Z, Z')$. -/
def postcomp (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
    {Z : Type w} {Z' : Type w'} [TopologicalSpace Z] [TopologicalSpace Z']
    (g : C(Z, Z')) (s : SeparatelyContinuousMap X Y Z) :
    SeparatelyContinuousMap X Y Z' :=
  mk (fun p ↦ g (s p))
    (isSeparatelyContinuous_iff.mpr
      ⟨fun x ↦ g.continuous.comp (s.continuous_fst_fixed x),
       fun y ↦ g.continuous.comp (s.continuous_snd_fixed y)⟩)

/-- Definitional unfolding of `SeparatelyContinuousMap.postcomp`. -/
theorem postcomp_def (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
    {Z : Type w} {Z' : Type w'} [TopologicalSpace Z] [TopologicalSpace Z']
    (g : C(Z, Z')) (s : SeparatelyContinuousMap X Y Z) :
    postcomp X Y g s =
      mk (fun p ↦ g (s p))
        (isSeparatelyContinuous_iff.mpr
          ⟨fun x ↦ g.continuous.comp (s.continuous_fst_fixed x),
           fun y ↦ g.continuous.comp (s.continuous_snd_fixed y)⟩) := by
  rfl

/-- Coercion of `SeparatelyContinuousMap.postcomp` equals composition with `g`. -/
@[simp]
theorem coe_postcomp (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
    {Z : Type w} {Z' : Type w'} [TopologicalSpace Z] [TopologicalSpace Z']
    (g : C(Z, Z')) (s : SeparatelyContinuousMap X Y Z) :
    (postcomp X Y g s : X × Y → Z') = g ∘ s := by
  rfl

/-- Pointwise evaluation of `SeparatelyContinuousMap.postcomp`. -/
@[simp, grind =]
theorem postcomp_apply (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
    {Z : Type w} {Z' : Type w'} [TopologicalSpace Z] [TopologicalSpace Z']
    (g : C(Z, Z')) (s : SeparatelyContinuousMap X Y Z) (p : X × Y) :
    postcomp X Y g s p = g (s p) := by
  rfl

/-- Postcomposition `postcomp X Y g : S(X × Y, Z) → S(X × Y, Z')` by a continuous map
`g : C(Z, Z')` is continuous with respect to the cross-open topology. -/
theorem continuous_postcomp (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
    {Z : Type w} {Z' : Type w'} [TopologicalSpace Z] [TopologicalSpace Z'] (g : C(Z, Z')) :
    Continuous (postcomp X Y g) := by
  change @Continuous (SeparatelyContinuousMap X Y Z) (SeparatelyContinuousMap X Y Z')
    crossOpenTopology crossOpenTopology (postcomp X Y g)
  rw [crossOpenTopology_eq_generateFrom (X := X) (Y := Y) (Z := Z'), continuous_generateFrom_iff]
  rintro U hU
  obtain ⟨A, hA, W', hW'o, rfl⟩ := mem_crossOpenSubbase_iff.mp hU
  have hpre : postcomp X Y g ⁻¹' crossOpenSet A W' = crossOpenSet A (g ⁻¹' W') := by
    ext s
    simp only [Set.mem_preimage, mem_crossOpenSet_iff, Set.MapsTo, postcomp_apply]
  rw [hpre]
  exact isOpen_crossOpenSet hA (hW'o.preimage g.continuous)

/-- Postcomposition `postcomp X Y ⟨j, hj.continuous⟩ : S(X × Y, Z) → S(X × Y, Z')` along a
topological embedding `j : Z → Z'` is a topological embedding with respect to the cross-open
topology. -/
theorem isEmbedding_postcomp (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
    {Z : Type w} {Z' : Type w'} [TopologicalSpace Z] [TopologicalSpace Z']
    {j : Z → Z'} (hj : Topology.IsEmbedding j) :
    Topology.IsEmbedding (postcomp X Y ⟨j, hj.continuous⟩) := by
  let g : C(Z, Z') := ⟨j, hj.continuous⟩
  refine ⟨⟨?_⟩, fun s₁ s₂ h ↦ ext fun p ↦ hj.injective (DFunLike.congr_fun h p)⟩
  change crossOpenTopology = crossOpenTopology.induced (postcomp X Y g)
  rw [crossOpenTopology_eq_generateFrom (X := X) (Y := Y) (Z := Z),
    crossOpenTopology_eq_generateFrom (X := X) (Y := Y) (Z := Z'), induced_generateFrom_eq]
  refine congrArg TopologicalSpace.generateFrom (Set.Subset.antisymm ?_ ?_)
  · intro U hU
    obtain ⟨A, hA, W, hWo, rfl⟩ := mem_crossOpenSubbase_iff.mp hU
    obtain ⟨W', hW'o, rfl⟩ := hj.isInducing.isOpen_iff.mp hWo
    refine ⟨crossOpenSet A W', mem_crossOpenSubbase_iff.mpr ⟨A, hA, W', hW'o, rfl⟩, ?_⟩
    ext s
    simp only [Set.mem_preimage, mem_crossOpenSet_iff, Set.MapsTo, postcomp_apply, g,
      ContinuousMap.coe_mk]
  · rintro _ ⟨U', hU', rfl⟩
    obtain ⟨A, hA, W', hW'o, rfl⟩ := mem_crossOpenSubbase_iff.mp hU'
    refine mem_crossOpenSubbase_iff.mpr ⟨A, hA, j ⁻¹' W', hW'o.preimage hj.continuous, ?_⟩
    ext s
    simp only [Set.mem_preimage, mem_crossOpenSet_iff, Set.MapsTo, postcomp_apply, g,
      ContinuousMap.coe_mk]

end SwapAndPostcomp

/-! ### 2. Horizontal-slice currying into $C(Y, Z)$ and weight of compact subspaces -/

section WeightBound

universe k u v w

/-- Horizontal-slice currying sending $s \in S(X \times Y, Z)$ and $x \in X$ to the continuous
slice $y \mapsto s(x, y)$ in $C(Y, Z)$. -/
def curryContinuousMap {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (s : SeparatelyContinuousMap X Y Z) (x : X) : C(Y, Z) :=
  ⟨fun y ↦ s (x, y), s.continuous_fst_fixed x⟩

/-- Definitional unfolding of `SeparatelyContinuousMap.curryContinuousMap`. -/
theorem curryContinuousMap_def {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (s : SeparatelyContinuousMap X Y Z) (x : X) :
    curryContinuousMap s x = ⟨fun y ↦ s (x, y), s.continuous_fst_fixed x⟩ := by
  rfl

/-- Pointwise evaluation of `SeparatelyContinuousMap.curryContinuousMap`. -/
@[simp, grind =]
theorem curryContinuousMap_apply {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (s : SeparatelyContinuousMap X Y Z) (x : X) (y : Y) :
    curryContinuousMap s x y = s (x, y) := by
  rfl

/-- If $Y$ is compact and $Z$ is metrizable, then whenever $x \mapsto s(x, \cdot)$ is continuous
from $X$ into $C(Y, Z)$, the separately continuous map $s : X \times Y \to Z$ is jointly
continuous. -/
theorem continuous_of_continuous_curryContinuousMap
    {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace Z] [MetrizableSpace Z]
    {s : SeparatelyContinuousMap X Y Z} (hc : Continuous (curryContinuousMap s)) :
    Continuous s := by
  let : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hU : curryContinuousMap s ⁻¹' Metric.ball (curryContinuousMap s x₀) (ε / 2) ∈ 𝓝 x₀ :=
    hc.continuousAt (Metric.ball_mem_nhds _ (half_pos hε))
  have hV : (curryContinuousMap s x₀) ⁻¹' Metric.ball (s (x₀, y₀)) (ε / 2) ∈ 𝓝 y₀ :=
    (s.continuous_fst_fixed x₀).continuousAt (Metric.ball_mem_nhds _ (half_pos hε))
  have hUV :
      (curryContinuousMap s ⁻¹' Metric.ball (curryContinuousMap s x₀) (ε / 2)) ×ˢ
        ((curryContinuousMap s x₀) ⁻¹' Metric.ball (s (x₀, y₀)) (ε / 2)) ∈ 𝓝 (x₀, y₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hU hV
  filter_upwards [hUV] with ⟨x, y⟩ ⟨hx, hy⟩
  have h1 : dist (s (x, y)) (s (x₀, y)) < ε / 2 :=
    (ContinuousMap.dist_apply_le_dist y).trans_lt (Metric.mem_ball.mp hx)
  have h2 : dist (s (x₀, y)) (s (x₀, y₀)) < ε / 2 := Metric.mem_ball.mp hy
  calc
    dist (s (x, y)) (s (x₀, y₀))
      ≤ dist (s (x, y)) (s (x₀, y)) + dist (s (x₀, y)) (s (x₀, y₀)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Counterexample on `unitInterval`: there exists a separately continuous map
$s \in S([0, 1] \times [0, 1], \mathbb{R})$ whose horizontal-slice currying
$x \mapsto s(x, \cdot)$ is not continuous into $C([0, 1], \mathbb{R})$ with the supremum metric
(so $x \mapsto s(x, \cdot)$ does not belong to $C_p([0, 1], C([0, 1], \mathbb{R}))$). -/
theorem exists_not_continuous_curryContinuousMap_unitInterval :
    ∃ s : SeparatelyContinuousMap unitInterval unitInterval ℝ,
      ¬ Continuous (curryContinuousMap s) := by
  obtain ⟨s, hs⟩ := exists_separatelyContinuous_not_continuous_unitInterval
  exact ⟨s, fun hc ↦ hs (continuous_of_continuous_curryContinuousMap hc)⟩

/-- When $X$ is feebly compact, $Y$ is compact, and $Z$ is metrizable, evaluating the horizontal
slice $s \mapsto s(a, \cdot) \in C(Y, Z)$ at any fixed $a \in X$ is continuous on
$S(X \times Y, Z)$. -/
theorem continuous_curryContinuousMap_eval
    {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [FeeblyCompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace Z] [MetrizableSpace Z] (a : X) :
    Continuous (fun s : SeparatelyContinuousMap X Y Z ↦ curryContinuousMap s a) := by
  let mZ : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨b₀⟩⟩
  · have : Subsingleton C(Y, Z) := ⟨fun f g ↦ ContinuousMap.ext fun y ↦ isEmptyElim y⟩
    exact continuous_of_const fun _ _ ↦ Subsingleton.elim _ _
  · have htop : (inferInstance : TopologicalSpace (SeparatelyContinuousMap X Y Z)) =
        @crossUniformTopology X Y Z _ _ mZ :=
      (@crossUniformTopology_eq_crossOpenTopology_of_feeblyCompactSpace X Y Z _ _ _ _ mZ).symm
    rw [continuous_iff_continuousAt]
    intro s₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hnhds : 𝓝 s₀ = @nhds _ (@crossUniformTopology X Y Z _ _ mZ) s₀ :=
      congrArg (fun t ↦ @nhds _ t s₀) htop
    rw [hnhds]
    have hball :
        {t : SeparatelyContinuousMap X Y Z |
          ∀ q ∈ cross {(a, b₀)}, dist (s₀ q) (t q) < ε} ∈
          @nhds _ (@crossUniformTopology X Y Z _ _ mZ) s₀ :=
      (@mem_nhds_crossUniformTopology_iff X Y Z _ _ mZ _ _).mpr
        ⟨{(a, b₀, ε)}, Set.finite_singleton _,
         fun p hp ↦ (Set.mem_singleton_iff.mp hp) ▸ hε,
         fun t ht q hq ↦ Set.mem_iInter₂.mp ht (a, b₀, ε) (Set.mem_singleton _) q hq⟩
    filter_upwards [hball] with t ht
    refine (ContinuousMap.dist_lt_iff hε).mpr fun y ↦ ?_
    rw [dist_comm]
    exact ht (a, y) (mem_cross_singleton_iff.mpr (Or.inl rfl))

private lemma topologicalWeight_lt_lift_cellularityHat_left_of_isCompact
    {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Infinite X]
    [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace Z] [MetrizableSpace Z]
    {K : Set (SeparatelyContinuousMap X Y Z)} (hK : IsCompact K) :
    TopologicalSpace.topologicalWeight ↥K <
      Cardinal.lift.{max v w} (TopologicalSpace.cellularityHat X) := by
  obtain ⟨X_til, tX_til, hX_til_eb, q, emb, hq_cont, hq_surj, hemb⟩ :=
    exists_eberleinCompactSpace_surjective_and_isEmbedding_of_isCompact hK
  let : TopologicalSpace X_til := tX_til
  have : EberleinCompactSpace X_til := hX_til_eb
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  have : Nonempty X_til := Nonempty.map q inferInstance
  let K' : Set (SeparatelyContinuousMap X_til Y Z) := Set.range emb
  have hK' : IsCompact K' := isCompact_range hemb.continuous
  have hw_eq : TopologicalSpace.topologicalWeight ↥K = TopologicalSpace.topologicalWeight ↥K' :=
    hemb.toHomeomorph.topologicalWeight_eq
  obtain ⟨A, hAdense, hAcard⟩ := TopologicalSpace.exists_dense_card_eq_topologicalDensity X_til
  obtain ⟨x₀, -, hx₀A⟩ := hAdense.inter_open_nonempty Set.univ isOpen_univ Set.univ_nonempty
  have : Nonempty ↥A := ⟨⟨x₀, hx₀A⟩⟩
  let mZ : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  let Φ : SeparatelyContinuousMap X_til Y Z → (↥A → C(Y, Z)) :=
    fun s a ↦ curryContinuousMap s a.1
  have hΦ_cont : Continuous Φ := continuous_pi fun a ↦ continuous_curryContinuousMap_eval a.1
  have hΦ_inj : Function.Injective Φ := by
    intro s t hst
    ext ⟨x, y⟩
    have hslice : EqOn (fun x' : X_til ↦ s (x', y)) (fun x' : X_til ↦ t (x', y)) A :=
      fun a ha ↦ DFunLike.congr_fun (congrFun hst ⟨a, ha⟩) y
    exact congrFun ((s.continuous_snd_fixed y).ext_on hAdense (t.continuous_snd_fixed y) hslice) x
  let L : Set (↥A → C(Y, Z)) := Φ '' K'
  have : CompactSpace ↥K' := isCompact_iff_compactSpace.mp hK'
  let ΦK : ↥K' → ↥L := fun s ↦ ⟨Φ s.1, Set.mem_image_of_mem Φ s.2⟩
  have hΦK_cont : Continuous ΦK := (hΦ_cont.comp continuous_subtype_val).subtype_mk _
  have hΦK_inj : Function.Injective ΦK := fun _ _ h ↦
    Subtype.ext (hΦ_inj (congrArg Subtype.val h))
  have hΦK_emb : Topology.IsEmbedding ΦK := (hΦK_cont.isClosedEmbedding hΦK_inj).isEmbedding
  let La : ↥A → Set C(Y, Z) := fun a ↦ (fun g : ↥A → C(Y, Z) ↦ g a) '' L
  have hLa_comp : ∀ a : ↥A, IsCompact (La a) := fun a ↦
    (hK'.image hΦ_cont).image (continuous_apply a)
  have hLa_weight :
      ∀ a : ↥A, TopologicalSpace.topologicalWeight ↥(La a) ≤ Cardinal.aleph0.{max v w} :=
    fun a ↦ by
      have : CompactSpace ↥(La a) := isCompact_iff_compactSpace.mp (hLa_comp a)
      have : SecondCountableTopology ↥(La a) := EMetric.secondCountable_of_sigmaCompact ↥(La a)
      exact TopologicalSpace.secondCountableTopology_iff_topologicalWeight_le_aleph0.mp
        inferInstance
  let ψ : ↥L → (∀ a : ↥A, ↥(La a)) := fun g a ↦ ⟨g.1 a, g.1, g.2, rfl⟩
  have hψ_cont : Continuous ψ :=
    continuous_pi fun a ↦ ((continuous_apply a).comp continuous_subtype_val).subtype_mk _
  let incl : (∀ a : ↥A, ↥(La a)) → (↥A → C(Y, Z)) := fun h a ↦ (h a).1
  have hincl_cont : Continuous incl :=
    continuous_pi fun a ↦ continuous_subtype_val.comp (continuous_apply a)
  have hψ_emb : Topology.IsEmbedding ψ :=
    Topology.IsEmbedding.of_comp hψ_cont hincl_cont Topology.IsEmbedding.subtypeVal
  have hw_le :
      TopologicalSpace.topologicalWeight ↥K ≤
        Cardinal.lift.{max v w} (TopologicalSpace.topologicalDensity X_til) * Cardinal.aleph0 := by
    rw [hw_eq]
    calc
      TopologicalSpace.topologicalWeight ↥K'
        ≤ TopologicalSpace.topologicalWeight ↥L :=
          TopologicalSpace.topologicalWeight_le_of_isEmbedding hΦK_emb
      _ ≤ TopologicalSpace.topologicalWeight (∀ a : ↥A, ↥(La a)) :=
          TopologicalSpace.topologicalWeight_le_of_isEmbedding hψ_emb
      _ ≤ Cardinal.lift.{max v w} #↥A * Cardinal.aleph0 :=
          TopologicalSpace.topologicalWeight_pi_le_lift_mul_aleph0 (fun a ↦ ↥(La a)) hLa_weight
      _ = Cardinal.lift.{max v w} (TopologicalSpace.topologicalDensity X_til) * Cardinal.aleph0 :=
          by rw [hAcard]
  by_cases hd : TopologicalSpace.topologicalDensity X_til ≤ Cardinal.aleph0
  · have hw_cnt : TopologicalSpace.topologicalWeight ↥K ≤ Cardinal.aleph0 := by
      have hd_lift :
          Cardinal.lift.{max v w} (TopologicalSpace.topologicalDensity X_til) ≤
            Cardinal.aleph0 := by
        simpa [Cardinal.lift_aleph0] using (Cardinal.lift_le.{max v w}).mpr hd
      calc
        TopologicalSpace.topologicalWeight ↥K
          ≤ Cardinal.lift.{max v w} (TopologicalSpace.topologicalDensity X_til) * Cardinal.aleph0 :=
            hw_le
        _ ≤ Cardinal.aleph0 * Cardinal.aleph0 := mul_le_mul' hd_lift le_rfl
        _ = Cardinal.aleph0 := Cardinal.mul_eq_self le_rfl
    have hchat : Cardinal.aleph0 < Cardinal.lift.{max v w} (TopologicalSpace.cellularityHat X) := by
      simpa [Cardinal.lift_aleph0] using
        (Cardinal.lift_lt.{u, max v w}).mpr
          (TopologicalSpace.aleph0_lt_cellularityHat_of_t2Space X)
    exact hw_cnt.trans_lt hchat
  · push Not at hd
    have hd_lift :
        Cardinal.aleph0 ≤ Cardinal.lift.{max v w} (TopologicalSpace.topologicalDensity X_til) := by
      simpa [Cardinal.lift_aleph0] using (Cardinal.lift_le.{max v w}).mpr hd.le
    have hw_le_d :
        TopologicalSpace.topologicalWeight ↥K ≤
          Cardinal.lift.{max v w} (TopologicalSpace.topologicalDensity X_til) :=
      hw_le.trans_eq (Cardinal.mul_eq_left hd_lift hd_lift Cardinal.aleph0_ne_zero)
    have h_eb := eberleinCompactSpace_cellularity_eq_and_cellularityHat X_til
    have hd_lt_chat :
        TopologicalSpace.topologicalDensity X_til < TopologicalSpace.cellularityHat X := by
      calc
        TopologicalSpace.topologicalDensity X_til
          = TopologicalSpace.cellularity X_til := h_eb.2.1.symm
        _ < Order.succ (TopologicalSpace.cellularity X_til) := Order.lt_succ _
        _ = TopologicalSpace.cellularityHat X_til := h_eb.1.symm
        _ ≤ TopologicalSpace.cellularityHat X :=
          TopologicalSpace.cellularityHat_le_of_continuous_surjective hq_cont hq_surj
    exact hw_le_d.trans_lt ((Cardinal.lift_lt.{u, max v w}).mpr hd_lt_chat)

/-- Universe-polymorphic strict weight bound: if $X : \mathrm{Type}\,u$ and $Y : \mathrm{Type}\,v$
are infinite compact Hausdorff spaces, $Z : \mathrm{Type}\,w$ is a metrizable space, and
$K \subseteq S(X \times Y, Z)$ is compact, then
$w(K) < \min\{\mathrm{lift}(\hat{c}(X)), \mathrm{lift}(\hat{c}(Y))\}$. -/
theorem topologicalWeight_lt_min_lift_cellularityHat_of_isCompact
    {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Infinite X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Infinite Y]
    [TopologicalSpace Z] [MetrizableSpace Z]
    {K : Set (SeparatelyContinuousMap X Y Z)} (hK : IsCompact K) :
    TopologicalSpace.topologicalWeight ↥K <
      min (Cardinal.lift.{max v w} (TopologicalSpace.cellularityHat X))
          (Cardinal.lift.{max u w} (TopologicalSpace.cellularityHat Y)) := by
  refine lt_min (topologicalWeight_lt_lift_cellularityHat_left_of_isCompact hK) ?_
  let e := swapHomeomorph X Y Z
  have he_eq : TopologicalSpace.topologicalWeight ↥K =
      TopologicalSpace.topologicalWeight ↥(e '' K) :=
    (e.image K).topologicalWeight_eq
  rw [he_eq]
  exact topologicalWeight_lt_lift_cellularityHat_left_of_isCompact (hK.image e.continuous)

/-- If $X$ and $Y$ are infinite compact Hausdorff spaces, $Z$ is a metrizable space, and
$K \subseteq S(X \times Y, Z)$ is compact (all in $\mathrm{Type}\,u$), then
$w(K) < \min\{\hat{c}(X), \hat{c}(Y)\}$. -/
theorem topologicalWeight_lt_min_cellularityHat_of_isCompact
    {X Y Z : Type u}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Infinite X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Infinite Y]
    [TopologicalSpace Z] [MetrizableSpace Z]
    {K : Set (SeparatelyContinuousMap X Y Z)} (hK : IsCompact K) :
    TopologicalSpace.topologicalWeight ↥K <
      min (TopologicalSpace.cellularityHat X) (TopologicalSpace.cellularityHat Y) := by
  simpa only [Cardinal.lift_id] using
    topologicalWeight_lt_min_lift_cellularityHat_of_isCompact hK

/-- If $K$ is compact, $X$ and $Y$ are infinite compact Hausdorff spaces, $Z$ is metrizable (all in
$\mathrm{Type}\,u$), and $j : K \to S(X \times Y, Z)$ is a topological embedding, then
$w(K) < \min\{\hat{c}(X), \hat{c}(Y)\}$. -/
theorem topologicalWeight_lt_min_cellularityHat_of_isEmbedding
    {K X Y Z : Type u}
    [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Infinite X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Infinite Y]
    [TopologicalSpace Z] [MetrizableSpace Z]
    {j : K → SeparatelyContinuousMap X Y Z} (hj : Topology.IsEmbedding j) :
    TopologicalSpace.topologicalWeight K <
      min (TopologicalSpace.cellularityHat X) (TopologicalSpace.cellularityHat Y) := by
  rw [hj.toHomeomorph.topologicalWeight_eq]
  exact topologicalWeight_lt_min_cellularityHat_of_isCompact (isCompact_range hj.continuous)

end WeightBound

end SeparatelyContinuousMap

end Papers.arxiv_2406_05705
