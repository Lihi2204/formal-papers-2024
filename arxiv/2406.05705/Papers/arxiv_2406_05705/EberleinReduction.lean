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

public import PaperLib.Topology.Compactness.Eberlein.Basic
public import Papers.arxiv_2406_05705.CrossTopology

import PaperLib.Topology.Compactness.Eberlein.DualJordan
import PaperLib.Topology.Compactness.Eberlein.Grothendieck
import Papers.arxiv_2406_05705.EvaluationMeager

/-!
# Reduction of Compact Subspaces of $S(X \times Y, Z)$ to Eberlein Compacta

This module formalizes Section 4 (and the characterization remark after Problem 4 in Section 8) of
O. Maslyuchenko, V. Myronyk, and R. Ivasiuk, *Compact subspaces of the space of separately
continuous functions with the cross-uniform topology* (`arXiv:2406.05705v1`). It proves that every
compact subspace of $C_p(X, Y)$ for compact $X$ and metrizable $Y$ is Eberlein compact via
Christensen's $1$-Lipschitz unit-cube construction, characterizes Eberlein compacta via embeddings
into $C_p(X, Y)$ for metrizable $Y$ containing a topological copy of $\mathbb{R}$, establishes
continuous quotient factorization and fiberwise factorization on $S(X \times Y, Z)$, and reduces
compact subspaces of $S(X \times Y, Z)$ over compact $X, Y$ and metrizable $Z$ to an Eberlein
compact continuous image $\widetilde{X}$ of $X$.

All results in this module are proved unconditionally under standard Lean axioms.

## Main declarations

* `unitLipschitzSet`, `continuous_christensenEval`, `christensenMap`, `continuous_christensenMap`,
  `christensenMap_injective`, `isEberleinCompact_of_isCompact_pointwiseContinuousMap`,
  `eberleinCompactSpace_of_isEmbedding_pointwiseContinuousMap`: Christensen's compact $1$-Lipschitz
  cube $\Lambda \subseteq [0, 1]^Y$, continuous injection
  $\Phi : C_p(X, Y) \to C_p(X \times \Lambda, \mathbb{R})$, and Eberlein compactness of compact
  subspaces of $C_p(X, Y)$.
* `pointwiseContinuousMapPostcomp`, `isEmbedding_pointwiseContinuousMapPostcomp`,
  `eberleinCompactSpace_iff_exists_compact_pointwiseContinuousMap_isEmbedding`: postcomposition on
  $C_p(X, Y)$ and characterization of Eberlein compacta when $Y$ contains a copy of $\mathbb{R}$.
* `existsUnique_continuous_comp_eq_of_surjective`: unique continuous factorization $\alpha =
  \beta \circ \gamma$ across a continuous surjection $\gamma : X \to Y$ from compact $X$ onto
  Hausdorff $Y$.
* `SeparatelyContinuousMap.compFst`, `SeparatelyContinuousMap.crossEDist_compFst`,
  `SeparatelyContinuousMap.isEmbedding_compFst_of_surjective`,
  `SeparatelyContinuousMap.existsUnique_compFst_eq_of_surjective`,
  `SeparatelyContinuousMap.range_compFst_eq_of_surjective`,
  `SeparatelyContinuousMap.exists_eberleinCompactSpace_surjective_and_isEmbedding_of_isCompact`,
  `SeparatelyContinuousMap.exists_eberleinCompactSpace_surjective_and_isEmbedding`: first-factor
  precomposition, quotient factorization, and reduction to Eberlein compacta.

## Source correspondence

* `main.tex`, Section 4 (`lines 335–434`) and Section 8 (`line 586`):
  - `lines 339–382` (Proposition 4.1): `unitLipschitzSet`,
    `christensenMap`, `continuous_christensenMap`, `christensenMap_injective`,
    `isEberleinCompact_of_isCompact_pointwiseContinuousMap`,
    `eberleinCompactSpace_of_isEmbedding_pointwiseContinuousMap`.
  - `lines 384–399` (Lemma 4.2, `\eqref{equ:GammaAlpha}`):
    `existsUnique_continuous_comp_eq_of_surjective`,
    `SeparatelyContinuousMap.existsUnique_compFst_eq_of_surjective`,
    `SeparatelyContinuousMap.range_compFst_eq_of_surjective`.
  - `lines 401–433` (Lemma 4.3):
    `SeparatelyContinuousMap.compFst`, `SeparatelyContinuousMap.crossEDist_compFst`,
    `SeparatelyContinuousMap.isEmbedding_compFst_of_surjective`,
    `SeparatelyContinuousMap.exists_eberleinCompactSpace_surjective_and_isEmbedding_of_isCompact`,
    `SeparatelyContinuousMap.exists_eberleinCompactSpace_surjective_and_isEmbedding`.
  - `line 586` (remark after Problem 4):
    `eberleinCompactSpace_iff_exists_compact_pointwiseContinuousMap_isEmbedding`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_05705

open Filter Function Set TopologicalSpace Topology
open scoped ENNReal OnePoint unitInterval

/-! ### 1. Christensen's $1$-Lipschitz cube and $C_p(X, Y)$ (Proposition 4.1) -/

section ChristensenCube

universe u v w

/-- Christensen's space $\Lambda \subseteq [0, 1]^Y$ of $1$-Lipschitz functions $Y \to [0, 1]$,
viewed as a subset of the Tychonoff product `Y → unitInterval`. -/
def unitLipschitzSet (Y : Type*) [PseudoMetricSpace Y] : Set (Y → unitInterval) :=
  {f : Y → unitInterval | ∀ y y' : Y, |(f y : ℝ) - (f y' : ℝ)| ≤ dist y y'}

/-- Definitional unfolding of `unitLipschitzSet`. -/
theorem unitLipschitzSet_def (Y : Type*) [PseudoMetricSpace Y] :
    unitLipschitzSet Y =
      {f : Y → unitInterval | ∀ y y' : Y, |(f y : ℝ) - (f y' : ℝ)| ≤ dist y y'} := rfl

/-- Membership characterization for `unitLipschitzSet`. -/
@[simp, grind =]
theorem mem_unitLipschitzSet_iff {Y : Type*} [PseudoMetricSpace Y] {f : Y → unitInterval} :
    f ∈ unitLipschitzSet Y ↔ ∀ y y' : Y, |(f y : ℝ) - (f y' : ℝ)| ≤ dist y y' := Iff.rfl

/-- The zero function belongs to `unitLipschitzSet Y`. -/
theorem zero_mem_unitLipschitzSet (Y : Type*) [PseudoMetricSpace Y] :
    (0 : Y → unitInterval) ∈ unitLipschitzSet Y := fun _ _ ↦ by simp [dist_nonneg]

/-- `unitLipschitzSet Y` is nonempty as a subtype. -/
instance instNonemptyUnitLipschitzSet (Y : Type*) [PseudoMetricSpace Y] :
    Nonempty ↥(unitLipschitzSet Y) := ⟨⟨0, zero_mem_unitLipschitzSet Y⟩⟩

/-- Every $1$-Lipschitz map $f \in \mathrm{unitLipschitzSet}\,Y$ is continuous. -/
theorem continuous_of_mem_unitLipschitzSet {Y : Type*} [PseudoMetricSpace Y]
    {f : Y → unitInterval} (hf : f ∈ unitLipschitzSet Y) : Continuous f := by
  rw [Metric.continuous_iff]
  refine fun y ε hε ↦ ⟨ε, hε, fun y' hy' ↦ ?_⟩
  change |(f y' : ℝ) - (f y : ℝ)| < ε
  exact (hf y' y).trans_lt hy'

/-- `unitLipschitzSet Y` is a closed subset of the product space `Y → unitInterval`. -/
theorem isClosed_unitLipschitzSet (Y : Type*) [PseudoMetricSpace Y] :
    IsClosed (unitLipschitzSet Y) := by
  have hEq : unitLipschitzSet Y =
      ⋂ (y : Y) (y' : Y), {f : Y → unitInterval | |(f y : ℝ) - (f y' : ℝ)| ≤ dist y y'} := by
    ext f; simp only [mem_unitLipschitzSet_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hEq]
  refine isClosed_iInter fun y ↦ isClosed_iInter fun y' ↦ ?_
  exact isClosed_le
    (((continuous_subtype_val.comp (continuous_apply y)).sub
      (continuous_subtype_val.comp (continuous_apply y'))).abs)
    continuous_const

/-- `unitLipschitzSet Y` is a compact subset of the Tychonoff cube `Y → unitInterval`. -/
theorem isCompact_unitLipschitzSet (Y : Type*) [PseudoMetricSpace Y] :
    IsCompact (unitLipschitzSet Y) :=
  (isClosed_unitLipschitzSet Y).isCompact

/-- `↥(unitLipschitzSet Y)` is a compact topological space. -/
instance compactSpace_unitLipschitzSet (Y : Type*) [PseudoMetricSpace Y] :
    CompactSpace ↥(unitLipschitzSet Y) :=
  isCompact_iff_compactSpace.mp (isCompact_unitLipschitzSet Y)

/-- Joint continuity of `(x, l) ↦ (l.1 (u x) : ℝ)` on `X × ↥(unitLipschitzSet Y)` for any
`u : PointwiseContinuousMap X Y`. -/
theorem continuous_christensenEval {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PseudoMetricSpace Y] (u : PointwiseContinuousMap X Y) :
    Continuous (fun p : X × ↥(unitLipschitzSet Y) ↦ (p.2.1 (u p.1) : ℝ)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, α⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hU : u ⁻¹' Metric.ball (u a) (ε / 2) ∈ 𝓝 a :=
    u.continuous.continuousAt (Metric.ball_mem_nhds (u a) (half_pos hε))
  have heval : Continuous (fun l : ↥(unitLipschitzSet Y) ↦ (l.1 (u a) : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply (u a)).comp continuous_subtype_val)
  have hO : (fun l : ↥(unitLipschitzSet Y) ↦ (l.1 (u a) : ℝ)) ⁻¹'
      Metric.ball (α.1 (u a) : ℝ) (ε / 2) ∈ 𝓝 α :=
    heval.continuousAt (Metric.ball_mem_nhds _ (half_pos hε))
  have hUO : (u ⁻¹' Metric.ball (u a) (ε / 2)) ×ˢ
      ((fun l : ↥(unitLipschitzSet Y) ↦ (l.1 (u a) : ℝ)) ⁻¹'
        Metric.ball (α.1 (u a) : ℝ) (ε / 2)) ∈ 𝓝 (a, α) := by
    rw [nhds_prod_eq]; exact Filter.prod_mem_prod hU hO
  filter_upwards [hUO] with p hp
  have hx' : dist (u p.1) (u a) < ε / 2 := hp.1
  have hl' : |(p.2.1 (u a) : ℝ) - (α.1 (u a) : ℝ)| < ε / 2 := hp.2
  have hlip : |(p.2.1 (u p.1) : ℝ) - (p.2.1 (u a) : ℝ)| ≤ dist (u p.1) (u a) :=
    p.2.2 (u p.1) (u a)
  rw [Real.dist_eq]
  calc
    |(p.2.1 (u p.1) : ℝ) - (α.1 (u a) : ℝ)|
      = |((p.2.1 (u p.1) : ℝ) - (p.2.1 (u a) : ℝ)) +
          ((p.2.1 (u a) : ℝ) - (α.1 (u a) : ℝ))| := by ring_nf
    _ ≤ |(p.2.1 (u p.1) : ℝ) - (p.2.1 (u a) : ℝ)| +
          |(p.2.1 (u a) : ℝ) - (α.1 (u a) : ℝ)| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hlip.trans_lt hx') hl'
    _ = ε := add_halves ε

/-- Christensen's evaluation map $\Phi : C_p(X, Y) \to C_p(X \times \Lambda, \mathbb{R})$ sending
$u \in C_p(X, Y)$ to $(x, \lambda) \mapsto \lambda(u(x))$. -/
def christensenMap {X : Type u} {Y : Type v} [TopologicalSpace X] [PseudoMetricSpace Y]
    (u : PointwiseContinuousMap X Y) :
    PointwiseContinuousMap (X × ↥(unitLipschitzSet Y)) ℝ :=
  PointwiseContinuousMap.ofContinuousMap ⟨fun p ↦ (p.2.1 (u p.1) : ℝ), continuous_christensenEval u⟩

/-- Definitional unfolding of `christensenMap`. -/
theorem christensenMap_def {X : Type u} {Y : Type v} [TopologicalSpace X] [PseudoMetricSpace Y]
    (u : PointwiseContinuousMap X Y) :
    christensenMap u =
      PointwiseContinuousMap.ofContinuousMap
        ⟨fun p ↦ (p.2.1 (u p.1) : ℝ), continuous_christensenEval u⟩ := rfl

/-- Pointwise evaluation of `christensenMap`. -/
@[simp, grind =]
theorem christensenMap_apply {X : Type u} {Y : Type v} [TopologicalSpace X] [PseudoMetricSpace Y]
    (u : PointwiseContinuousMap X Y) (p : X × ↥(unitLipschitzSet Y)) :
    christensenMap u p = (p.2.1 (u p.1) : ℝ) := rfl

/-- Christensen's map $\Phi : C_p(X, Y) \to C_p(X \times \Lambda, \mathbb{R})$ is continuous with
respect to the topologies of pointwise convergence. -/
theorem continuous_christensenMap {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PseudoMetricSpace Y] :
    Continuous (christensenMap (X := X) (Y := Y)) :=
  PointwiseContinuousMap.continuous_iff_forall_eval.mpr fun ⟨a, α⟩ ↦
    continuous_subtype_val.comp
      ((continuous_of_mem_unitLipschitzSet α.2).comp
        (PointwiseContinuousMap.continuous_eval_const a))

private lemma abs_min_one_sub_le (r s : ℝ) : |min 1 r - min 1 s| ≤ |r - s| := by
  rcases le_total 1 r with hr | hr <;> rcases le_total 1 s with hs | hs
  · simp [min_eq_left hr, min_eq_left hs]
  · rw [min_eq_left hr, min_eq_right hs, abs_of_nonneg (by linarith)]
    linarith [le_abs_self (r - s)]
  · rw [min_eq_right hr, min_eq_left hs, abs_of_nonpos (by linarith)]
    linarith [neg_le_abs (r - s)]
  · rw [min_eq_right hr, min_eq_right hs]

/-- When $Y$ is a metric space, Christensen's map
$\Phi : C_p(X, Y) \to C_p(X \times \Lambda, \mathbb{R})$ is injective. -/
theorem christensenMap_injective {X : Type u} {Y : Type v}
    [TopologicalSpace X] [MetricSpace Y] :
    Function.Injective (christensenMap (X := X) (Y := Y)) := by
  intro u u' huu'
  ext a
  let α : Y → unitInterval := fun y ↦
    ⟨min 1 (dist y (u a)), le_min zero_le_one dist_nonneg, min_le_left 1 (dist y (u a))⟩
  have hα : α ∈ unitLipschitzSet Y := fun y y' ↦
    (abs_min_one_sub_le (dist y (u a)) (dist y' (u a))).trans (abs_dist_sub_le y y' (u a))
  have heval := DFunLike.congr_fun huu' (a, ⟨α, hα⟩)
  simp only [christensenMap_apply, α, dist_self, min_eq_right zero_le_one] at heval
  have hd : dist (u' a) (u a) ≤ 0 := by
    rcases min_cases 1 (dist (u' a) (u a)) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  exact (dist_le_zero.mp hd).symm

/-- Every compact subspace $K \subseteq C_p(X, Y)$ over a compact space $X$ and a metrizable space
$Y$ is Eberlein compact. -/
theorem isEberleinCompact_of_isCompact_pointwiseContinuousMap {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [MetrizableSpace Y]
    {K : Set (PointwiseContinuousMap X Y)} (hK : IsCompact K) :
    IsEberleinCompact K := by
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  have _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  let φ : ↥K → PointwiseContinuousMap (X × ↥(unitLipschitzSet Y)) ℝ :=
    fun u ↦ christensenMap u.1
  have hφ_cont : Continuous φ := continuous_christensenMap.comp continuous_subtype_val
  have hφ_inj : Function.Injective φ := christensenMap_injective.comp Subtype.coe_injective
  have hφ_emb : Topology.IsEmbedding φ := (hφ_cont.isClosedEmbedding hφ_inj).isEmbedding
  exact isEberleinCompact_iff_eberleinCompactSpace.mpr
    (EberleinCompactSpace.of_isEmbedding_pointwiseContinuousMap hφ_emb)

/-- Any compact space $K$ admitting a topological embedding into $C_p(X, Y)$ for a compact space
$X$ and a metrizable space $Y$ is an `EberleinCompactSpace`. -/
theorem eberleinCompactSpace_of_isEmbedding_pointwiseContinuousMap
    {K : Type w} {X : Type u} {Y : Type v}
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [MetrizableSpace Y]
    {f : K → PointwiseContinuousMap X Y} (hf : Topology.IsEmbedding f) :
    EberleinCompactSpace K := by
  have _ : T2Space K := hf.t2Space
  have hRange : IsEberleinCompact (Set.range f) :=
    isEberleinCompact_of_isCompact_pointwiseContinuousMap (isCompact_range hf.continuous)
  have _ : EberleinCompactSpace ↥(Set.range f) :=
    isEberleinCompact_iff_eberleinCompactSpace.mp hRange
  have hf₀ : Topology.IsEmbedding (Set.rangeFactorization f) :=
    ((hf.continuous.subtype_mk _).isClosedEmbedding
      fun _ _ h ↦ hf.injective (congrArg Subtype.val h)).isEmbedding
  exact hf₀.eberleinCompactSpace

end ChristensenCube

/-! ### 2. Postcomposition and $C_p(X, Y)$ characterization (Section 8 remark) -/

section PostcompAndCharacterization

universe u v w

/-- Topological postcomposition `C_p(X, Y) → C_p(X, Z)` induced by a continuous map
`g : C(Y, Z)`. -/
def pointwiseContinuousMapPostcomp (X : Type u) [TopologicalSpace X] {Y : Type v} {Z : Type w}
    [TopologicalSpace Y] [TopologicalSpace Z] (g : C(Y, Z))
    (f : PointwiseContinuousMap X Y) : PointwiseContinuousMap X Z :=
  PointwiseContinuousMap.ofContinuousMap (g.comp f.toContinuousMap)

/-- Definitional unfolding of `pointwiseContinuousMapPostcomp`. -/
theorem pointwiseContinuousMapPostcomp_def (X : Type u) [TopologicalSpace X]
    {Y : Type v} {Z : Type w} [TopologicalSpace Y] [TopologicalSpace Z] (g : C(Y, Z))
    (f : PointwiseContinuousMap X Y) :
    pointwiseContinuousMapPostcomp X g f =
      PointwiseContinuousMap.ofContinuousMap (g.comp f.toContinuousMap) := rfl

/-- Pointwise evaluation of `pointwiseContinuousMapPostcomp`. -/
@[simp, grind =]
theorem pointwiseContinuousMapPostcomp_apply (X : Type u) [TopologicalSpace X]
    {Y : Type v} {Z : Type w} [TopologicalSpace Y] [TopologicalSpace Z] (g : C(Y, Z))
    (f : PointwiseContinuousMap X Y) (x : X) :
    pointwiseContinuousMapPostcomp X g f x = g (f x) := rfl

/-- Postcomposition `pointwiseContinuousMapPostcomp X g : C_p(X, Y) → C_p(X, Z)` by a continuous
map `g : C(Y, Z)` is continuous. -/
theorem continuous_pointwiseContinuousMapPostcomp (X : Type u) [TopologicalSpace X]
    {Y : Type v} {Z : Type w} [TopologicalSpace Y] [TopologicalSpace Z] (g : C(Y, Z)) :
    Continuous (pointwiseContinuousMapPostcomp X g) :=
  PointwiseContinuousMap.continuous_iff_forall_eval.mpr fun x ↦
    g.continuous.comp (PointwiseContinuousMap.continuous_eval_const x)

/-- Postcomposition `pointwiseContinuousMapPostcomp X ⟨j, hj.continuous⟩ : C_p(X, Y) → C_p(X, Z)`
by a topological embedding `j : Y → Z` is a topological embedding. -/
theorem isEmbedding_pointwiseContinuousMapPostcomp (X : Type u) [TopologicalSpace X]
    {Y : Type v} {Z : Type w} [TopologicalSpace Y] [TopologicalSpace Z]
    {j : Y → Z} (hj : Topology.IsEmbedding j) :
    Topology.IsEmbedding (pointwiseContinuousMapPostcomp X ⟨j, hj.continuous⟩) := by
  let g : C(Y, Z) := ⟨j, hj.continuous⟩
  refine ⟨isInducing_iff_nhds.mpr fun f₀ ↦
    le_antisymm (tendsto_iff_comap.mp (continuous_pointwiseContinuousMapPostcomp X g).continuousAt)
      ?_, fun f₁ f₂ heq ↦ PointwiseContinuousMap.ext fun x ↦
        hj.injective (DFunLike.congr_fun heq x)⟩
  change Tendsto id (comap (pointwiseContinuousMapPostcomp X g)
    (𝓝 (pointwiseContinuousMapPostcomp X g f₀))) (𝓝 f₀)
  rw [PointwiseContinuousMap.tendsto_iff_forall_eval]
  intro x
  refine hj.isInducing.tendsto_nhds_iff.mpr ?_
  exact (PointwiseContinuousMap.continuous_eval_const x).continuousAt.tendsto.comp
    Filter.tendsto_comap

/-- If $Y$ is a metrizable space containing a topological copy of $\mathbb{R}$, then a compact
Hausdorff space $K : \mathrm{Type}\,u$ is an `EberleinCompactSpace` if and only if $K$ embeds
homeomorphically into `PointwiseContinuousMap X Y` for some compact Hausdorff space
$X : \mathrm{Type}\,u$. -/
theorem eberleinCompactSpace_iff_exists_compact_pointwiseContinuousMap_isEmbedding
    {K : Type u} {Y : Type v} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace Y] [MetrizableSpace Y] (hY : ∃ j : ℝ → Y, Topology.IsEmbedding j) :
    EberleinCompactSpace K ↔
      ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
        (f : K → PointwiseContinuousMap X Y), Topology.IsEmbedding f := by
  refine ⟨fun hK ↦ ?_, fun ⟨X, tX, hXcpt, _, f, hf⟩ ↦ ?_⟩
  · obtain ⟨j, hj⟩ := hY
    obtain ⟨X, tX, hXcpt, hXt2, φ, hφ⟩ := ((eberleinCompactSpace_tfae K).out 1 2).mp hK
    let _ : TopologicalSpace X := tX
    exact ⟨X, tX, hXcpt, hXt2, pointwiseContinuousMapPostcomp X ⟨j, hj.continuous⟩ ∘ φ,
      (isEmbedding_pointwiseContinuousMapPostcomp X hj).comp hφ⟩
  · let _ : TopologicalSpace X := tX
    let _ : CompactSpace X := hXcpt
    exact eberleinCompactSpace_of_isEmbedding_pointwiseContinuousMap hf

end PostcompAndCharacterization

/-! ### 3. Continuous factorization and precomposition on $S(X \times Y, Z)$ (Lemmas 4.2–4.3) -/

/-- If $X$ is compact, $Y$ is Hausdorff, $\alpha : X \to Z$ is continuous, and $\gamma : X \to Y$
is a continuous surjection such that $\gamma(x) = \gamma(x') \implies \alpha(x) = \alpha(x')$,
then there exists a unique continuous map $\beta : Y \to Z$ satisfying $\alpha = \beta \circ
\gamma$. -/
theorem existsUnique_continuous_comp_eq_of_surjective
    {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
    {α : X → Z} (hα : Continuous α) {γ : X → Y} (hγ : Continuous γ)
    (hγ_surj : Function.Surjective γ) (hfac : ∀ x x' : X, γ x = γ x' → α x = α x') :
    ∃! β : Y → Z, Continuous β ∧ α = β ∘ γ := by
  let ξ : Y → X := Function.surjInv hγ_surj
  have hξ : ∀ y : Y, γ (ξ y) = y := Function.surjInv_eq hγ_surj
  let β : Y → Z := α ∘ ξ
  have hcomp : α = β ∘ γ := funext fun x ↦ hfac x (ξ (γ x)) (hξ (γ x)).symm
  have hβ_cont : Continuous β := continuous_iff_isClosed.mpr fun C hC ↦ by
    let A : Set X := α ⁻¹' C
    have hA_cpt : IsCompact A := (hC.preimage hα).isCompact
    have hB_cl : IsClosed (γ '' A) := (hA_cpt.image hγ).isClosed
    have hB_eq : γ '' A = β ⁻¹' C := by
      change γ '' (α ⁻¹' C) = β ⁻¹' C
      rw [hcomp, Set.preimage_comp, hγ_surj.image_preimage]
    exact hB_eq ▸ hB_cl
  refine ⟨β, ⟨hβ_cont, hcomp⟩, fun β₁ ⟨_, hβ₁⟩ ↦ funext fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hγ_surj y
  exact (congrFun hβ₁.symm x).trans (congrFun hcomp x)

namespace SeparatelyContinuousMap

section CompFst

universe u u' v w

/-- Precomposition in the first variable $\Psi : S(X' \times Y, Z) \to S(X \times Y, Z)$ along a
continuous map $q : C(X, X')$, sending $s'$ to $(x, y) \mapsto s'(q(x), y)$. -/
def compFst {X : Type u} {X' : Type u'} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Z]
    (q : C(X, X')) (s' : SeparatelyContinuousMap X' Y Z) :
    SeparatelyContinuousMap X Y Z :=
  mk (fun p ↦ s' (q p.1, p.2))
    (isSeparatelyContinuous_iff.mpr
      ⟨fun x ↦ s'.continuous_fst_fixed (q x),
       fun y ↦ (s'.continuous_snd_fixed y).comp q.continuous⟩)

/-- Definitional unfolding of `SeparatelyContinuousMap.compFst`. -/
theorem compFst_def {X : Type u} {X' : Type u'} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Z]
    (q : C(X, X')) (s' : SeparatelyContinuousMap X' Y Z) :
    compFst q s' =
      mk (fun p ↦ s' (q p.1, p.2))
        (isSeparatelyContinuous_iff.mpr
          ⟨fun x ↦ s'.continuous_fst_fixed (q x),
           fun y ↦ (s'.continuous_snd_fixed y).comp q.continuous⟩) := rfl

/-- Pointwise evaluation of `SeparatelyContinuousMap.compFst`. -/
@[simp, grind =]
theorem compFst_apply {X : Type u} {X' : Type u'} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Z]
    (q : C(X, X')) (s' : SeparatelyContinuousMap X' Y Z) (p : X × Y) :
    compFst q s' p = s' (q p.1, p.2) := rfl

/-- When $q : C(X, X')$ is surjective, `compFst q` is injective. -/
theorem compFst_injective {X : Type u} {X' : Type u'} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Z]
    (q : C(X, X')) (hq : Function.Surjective q) :
    Function.Injective (compFst (Y := Y) (Z := Z) q) := by
  intro s' t' h
  ext ⟨x', y⟩
  obtain ⟨x, rfl⟩ := hq x'
  exact DFunLike.congr_fun h (x, y)

private lemma image_prodMap_id_cross_singleton {X : Type u} {X' : Type u'} {Y : Type v}
    (q : X → X') (hq : Function.Surjective q) (a : X) (b : Y) :
    Prod.map q id '' cross {(a, b)} = cross {(q a, b)} := by
  ext ⟨x', y⟩
  simp only [Set.mem_image, Prod.exists, Prod.map_apply, id_eq, Prod.mk.injEq,
    mem_cross_singleton_iff]
  constructor
  · rintro ⟨x, y₀, hcross, rfl, rfl⟩; exact hcross.imp (congrArg q) id
  · rintro (hx' | hy)
    · exact ⟨a, y, Or.inl rfl, hx'.symm, rfl⟩
    · obtain ⟨x, rfl⟩ := hq x'; exact ⟨x, b, Or.inr rfl, rfl, hy.symm⟩

/-- Along a continuous surjection $q : C(X, X')$, `compFst q` preserves every cross extended
pseudometric: $d_{(a, b)}(\Psi(s'), \Psi(t')) = d_{(q(a), b)}(s', t')$. -/
theorem crossEDist_compFst {X : Type u} {X' : Type u'} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [MetricSpace Z]
    (q : C(X, X')) (hq : Function.Surjective q)
    (a : X) (b : Y) (s' t' : SeparatelyContinuousMap X' Y Z) :
    crossEDist (a, b) (compFst q s') (compFst q t') = crossEDist (q a, b) s' t' := by
  rw [crossEDist_def, crossEDist_def, ← image_prodMap_id_cross_singleton q hq a b, Set.image_image]
  rfl

/-- When $X$, $X'$, and $Y$ are feebly compact spaces, $Z$ is metrizable, and $q : C(X, X')$ is
surjective, `compFst q : S(X' × Y, Z) → S(X × Y, Z)` is a topological embedding with respect to
the cross-open topology. -/
theorem isEmbedding_compFst_of_surjective
    {X : Type u} {X' : Type u'} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [FeeblyCompactSpace X]
    [TopologicalSpace X'] [FeeblyCompactSpace X']
    [TopologicalSpace Y] [FeeblyCompactSpace Y]
    [TopologicalSpace Z] [MetrizableSpace Z]
    (q : C(X, X')) (hq : Function.Surjective q) :
    Topology.IsEmbedding (compFst (Y := Y) (Z := Z) q) := by
  classical
  let m : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  have h1 : (inferInstance : TopologicalSpace (SeparatelyContinuousMap X' Y Z)) =
      @crossUniformTopology X' Y Z _ _ m :=
    (@crossUniformTopology_eq_crossOpenTopology_of_feeblyCompactSpace X' Y Z _ _ _ _ m).symm
  have h2 : (inferInstance : TopologicalSpace (SeparatelyContinuousMap X Y Z)) =
      @crossUniformTopology X Y Z _ _ m :=
    (@crossUniformTopology_eq_crossOpenTopology_of_feeblyCompactSpace X Y Z _ _ _ _ m).symm
  refine ⟨isInducing_iff_nhds.mpr fun s' ↦ ?_, compFst_injective q hq⟩
  have hnhds1 : 𝓝 s' = @nhds _ (@crossUniformTopology X' Y Z _ _ m) s' :=
    congrArg (fun t ↦ @nhds _ t s') h1
  have hnhds2 : 𝓝 (compFst q s') = @nhds _ (@crossUniformTopology X Y Z _ _ m) (compFst q s') :=
    congrArg (fun t ↦ @nhds _ t (compFst q s')) h2
  rw [hnhds1, hnhds2]
  refine le_antisymm ?_ ?_
  · intro V hV
    obtain ⟨U, hU, hUV⟩ := Filter.mem_comap.mp hV
    obtain ⟨E, ε, hε, hEU⟩ :=
      (@mem_nhds_crossUniformTopology_iff_crossEDist X Y Z _ _ m _ _).mp hU
    refine (@mem_nhds_crossUniformTopology_iff_crossEDist X' Y Z _ _ m _ _).mpr
      ⟨E.image (Prod.map q id), ε, hε, fun t' ht' ↦ hUV (hEU fun ⟨a, b⟩ hc ↦ ?_)⟩
    rw [@crossEDist_compFst X X' Y Z _ _ _ m q hq a b s' t']
    exact ht' (q a, b) (Finset.mem_image_of_mem (Prod.map q id) hc)
  · intro V hV
    obtain ⟨E', ε, hε, hE'V⟩ :=
      (@mem_nhds_crossUniformTopology_iff_crossEDist X' Y Z _ _ m _ _).mp hV
    let sec : X' → X := Function.surjInv hq
    have hsec : ∀ x', q (sec x') = x' := Function.surjInv_eq hq
    let E : Finset (X × Y) := E'.image (Prod.map sec id)
    refine Filter.mem_comap.mpr
      ⟨{t : SeparatelyContinuousMap X Y Z |
          ∀ c ∈ E, @crossEDist X Y Z _ _ m c (compFst q s') t < ε},
       (@mem_nhds_crossUniformTopology_iff_crossEDist X Y Z _ _ m _ _).mpr ⟨E, ε, hε, Subset.rfl⟩,
       fun t' ht' ↦ hE'V fun ⟨a', b⟩ hc' ↦ ?_⟩
    have hmem : (sec a', b) ∈ E := Finset.mem_image_of_mem (Prod.map sec id) hc'
    have hlt : @crossEDist X Y Z _ _ m (sec a', b) (compFst q s') (compFst q t') < ε :=
      ht' (sec a', b) hmem
    rwa [@crossEDist_compFst X X' Y Z _ _ _ m q hq (sec a') b s' t', hsec a'] at hlt

/-- Fiberwise quotient factorization for separately continuous maps: if $X$ is compact, $X'$ is
Hausdorff, $q : C(X, X')$ is surjective, and $s \in S(X \times Y, Z)$ is constant on the fibers of
$q$ in its first argument, then there exists a unique $s' \in S(X' \times Y, Z)$ such that
`compFst q s' = s`. -/
theorem existsUnique_compFst_eq_of_surjective
    {X : Type u} {X' : Type u'} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace X'] [T2Space X']
    [TopologicalSpace Y] [TopologicalSpace Z]
    (q : C(X, X')) (hq : Function.Surjective q)
    {s : SeparatelyContinuousMap X Y Z}
    (hfac : ∀ (x₁ x₂ : X) (y : Y), q x₁ = q x₂ → s (x₁, y) = s (x₂, y)) :
    ∃! s' : SeparatelyContinuousMap X' Y Z, compFst q s' = s := by
  have hex (y : Y) :
      ∃! β : X' → Z, Continuous β ∧ (fun x : X ↦ s (x, y)) = β ∘ q :=
    existsUnique_continuous_comp_eq_of_surjective (s.continuous_snd_fixed y) q.continuous hq
      fun x₁ x₂ h ↦ hfac x₁ x₂ y h
  let β : Y → X' → Z := fun y ↦ (hex y).choose
  have hβ_cont (y : Y) : Continuous (β y) := (hex y).choose_spec.1.1
  have hβ_eq (x : X) (y : Y) : β y (q x) = s (x, y) :=
    (congrFun (hex y).choose_spec.1.2 x).symm
  have hf'_sep : IsSeparatelyContinuous (fun p : X' × Y ↦ β p.2 p.1) := by
    refine isSeparatelyContinuous_iff.mpr ⟨fun x' ↦ ?_, fun y ↦ hβ_cont y⟩
    obtain ⟨x, rfl⟩ := hq x'
    have hslice : (fun y : Y ↦ β y (q x)) = fun y : Y ↦ s (x, y) := funext fun y ↦ hβ_eq x y
    exact hslice ▸ s.continuous_fst_fixed x
  let s' : SeparatelyContinuousMap X' Y Z := mk (fun p ↦ β p.2 p.1) hf'_sep
  have hs'_eq : compFst q s' = s := ext fun ⟨x, y⟩ ↦ hβ_eq x y
  exact ⟨s', hs'_eq, fun t' ht' ↦ compFst_injective q hq (ht'.trans hs'_eq.symm)⟩

/-- Range characterization of `compFst q` for a continuous surjection $q : C(X, X')$ from a
compact space $X$ onto a Hausdorff space $X'$. -/
theorem range_compFst_eq_of_surjective
    {X : Type u} {X' : Type u'} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace X'] [T2Space X']
    [TopologicalSpace Y] [TopologicalSpace Z]
    (q : C(X, X')) (hq : Function.Surjective q) :
    Set.range (compFst (Y := Y) (Z := Z) q) =
      {s : SeparatelyContinuousMap X Y Z |
        ∀ (x₁ x₂ : X) (y : Y), q x₁ = q x₂ → s (x₁, y) = s (x₂, y)} := by
  ext s
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨s', hs'⟩ x₁ x₂ y hqx ↦ ?_, fun hfac ↦ ?_⟩
  · rw [← hs', compFst_apply, compFst_apply, hqx]
  · obtain ⟨s', hs', -⟩ := existsUnique_compFst_eq_of_surjective q hq hfac
    exact ⟨s', hs'⟩

end CompFst

/-! ### 4. Reduction of compact subspaces of $S(X \times Y, Z)$ to Eberlein compacta (Lemma 4.3) -/

section ReductionToEberlein

universe k u v w

private lemma isEmbedding_of_comp_left {A B C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {g : B → C} (hg : Topology.IsEmbedding g) {f : A → B}
    (hgf : Topology.IsEmbedding (g ∘ f)) : Topology.IsEmbedding f :=
  ⟨isInducing_iff_nhds.mpr fun a ↦ by
      rw [hgf.isInducing.nhds_eq_comap, ← Filter.comap_comap, Function.comp_apply,
        ← hg.isInducing.nhds_eq_comap],
   fun _ _ h ↦ hgf.injective (congrArg g h)⟩

/-- Reduction to Eberlein compacta (subspace form): if $X$ and $Y$ are compact spaces, $Z$ is a
metrizable space, and $K \subseteq S(X \times Y, Z)$ is compact, then there exist an Eberlein
compact space $\widetilde{X} : \mathrm{Type}\,u$, a continuous surjection $q : X \to \widetilde{X}$,
and a topological embedding of $K$ into $S(\widetilde{X} \times Y, Z)$. -/
theorem exists_eberleinCompactSpace_surjective_and_isEmbedding_of_isCompact
    {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace Z] [MetrizableSpace Z]
    {K : Set (SeparatelyContinuousMap X Y Z)} (hK : IsCompact K) :
    ∃ (X_til : Type u) (_ : TopologicalSpace X_til)
      (_ : EberleinCompactSpace X_til)
      (q : X → X_til) (emb : ↥K → SeparatelyContinuousMap X_til Y Z),
      Continuous q ∧ Function.Surjective q ∧ Topology.IsEmbedding emb := by
  have _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  let φ : X → PointwiseContinuousMap (Y × ↥K) Z := fun x ↦
    PointwiseContinuousMap.ofContinuousMap
      ⟨fun p : Y × ↥K ↦ evalRight (x, (p.1, p.2.1)),
        (isSeparatelyContinuous_evalRight.continuous_fst_fixed x).comp
          (continuous_id.prodMap continuous_subtype_val)⟩
  have hφ_cont : Continuous φ :=
    PointwiseContinuousMap.continuous_iff_forall_eval.mpr fun p ↦
      p.2.1.continuous_snd_fixed p.1
  let X_til : Type u := Quotient (Setoid.ker φ)
  let ι : X_til → PointwiseContinuousMap (Y × ↥K) Z := Quotient.lift φ fun _ _ h ↦ h
  have hι_inj : Function.Injective ι := fun a b hab ↦
    Quotient.inductionOn₂ a b (fun _ _ h ↦ Quotient.sound h) hab
  let tX_til : TopologicalSpace X_til := TopologicalSpace.induced ι inferInstance
  let _ : TopologicalSpace X_til := tX_til
  have hι_emb : Topology.IsEmbedding ι := ⟨⟨rfl⟩, hι_inj⟩
  let q : X → X_til := Quotient.mk (Setoid.ker φ)
  have hq_surj : Function.Surjective q := Quotient.mk_surjective
  have hq_cont : Continuous q := continuous_induced_rng.mpr hφ_cont
  have _ : CompactSpace X_til :=
    ⟨by rw [← Set.range_eq_univ.mpr hq_surj]; exact isCompact_range hq_cont⟩
  have hX_til_eb : EberleinCompactSpace X_til :=
    eberleinCompactSpace_of_isEmbedding_pointwiseContinuousMap hι_emb
  let qC : C(X, X_til) := ⟨q, hq_cont⟩
  have hΨ_emb : Topology.IsEmbedding (compFst (Y := Y) (Z := Z) qC) :=
    isEmbedding_compFst_of_surjective qC hq_surj
  have hfac (s : ↥K) (x₁ x₂ : X) (y : Y) (hqx : qC x₁ = qC x₂) :
      s.1 (x₁, y) = s.1 (x₂, y) :=
    DFunLike.congr_fun (congrArg ι hqx) (y, s)
  let emb : ↥K → SeparatelyContinuousMap X_til Y Z := fun s ↦
    (existsUnique_compFst_eq_of_surjective qC hq_surj (hfac s)).choose
  have hemb_spec (s : ↥K) : compFst qC (emb s) = s.1 :=
    (existsUnique_compFst_eq_of_surjective qC hq_surj (hfac s)).choose_spec.1
  have hemb : Topology.IsEmbedding emb := by
    refine isEmbedding_of_comp_left hΨ_emb ?_
    rw [show compFst qC ∘ emb = (Subtype.val : ↥K → SeparatelyContinuousMap X Y Z) from
      funext hemb_spec]
    exact Topology.IsEmbedding.subtypeVal
  exact ⟨X_til, tX_til, hX_til_eb, q, emb, hq_cont, hq_surj, hemb⟩

/-- Reduction to Eberlein compacta (embedded-compactum form): if $K$, $X$, and $Y$ are compact
spaces, $Z$ is a metrizable space, and $j : K \to S(X \times Y, Z)$ is a topological embedding,
then there exist an Eberlein compact space $\widetilde{X} : \mathrm{Type}\,u$, a continuous
surjection $q : X \to \widetilde{X}$, and a topological embedding of $K$ into
$S(\widetilde{X} \times Y, Z)$. -/
theorem exists_eberleinCompactSpace_surjective_and_isEmbedding
    {K : Type k} {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace Z] [MetrizableSpace Z]
    {j : K → SeparatelyContinuousMap X Y Z} (hj : Topology.IsEmbedding j) :
    ∃ (X_til : Type u) (_ : TopologicalSpace X_til)
      (_ : EberleinCompactSpace X_til)
      (q : X → X_til) (emb : K → SeparatelyContinuousMap X_til Y Z),
      Continuous q ∧ Function.Surjective q ∧ Topology.IsEmbedding emb := by
  obtain ⟨X_til, tX_til, hX_til_eb, q, emb₀, hq_cont, hq_surj, hemb₀⟩ :=
    exists_eberleinCompactSpace_surjective_and_isEmbedding_of_isCompact
      (isCompact_range hj.continuous)
  have hj₀ : Topology.IsEmbedding (Set.rangeFactorization j) :=
    isEmbedding_of_comp_left Topology.IsEmbedding.subtypeVal hj
  exact ⟨X_til, tX_til, hX_til_eb, q, emb₀ ∘ Set.rangeFactorization j,
    hq_cont, hq_surj, hemb₀.comp hj₀⟩

end ReductionToEberlein

end SeparatelyContinuousMap

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on `unitInterval`: the compact family
$K = \{x \mapsto t x \mid t \in [0, 1]\} \subseteq C_p([0, 1], \mathbb{R})$ is a nontrivial
Eberlein compactum. -/
theorem exists_nontrivial_isEberleinCompact_unitInterval :
    ∃ K : Set (PointwiseContinuousMap unitInterval ℝ),
      IsCompact K ∧ K.Nontrivial ∧ IsEberleinCompact K := by
  let γ : unitInterval → PointwiseContinuousMap unitInterval ℝ := fun t ↦
    PointwiseContinuousMap.ofContinuousMap
      ⟨fun x ↦ (t : ℝ) * (x : ℝ), continuous_const.mul continuous_subtype_val⟩
  have hγ_cont : Continuous γ :=
    PointwiseContinuousMap.continuous_iff_forall_eval.mpr fun x ↦
      continuous_subtype_val.mul continuous_const
  have hK_cpt : IsCompact (Set.range γ) := isCompact_range hγ_cont
  have hne : γ 0 ≠ γ 1 := fun h ↦ by
    have h1 := DFunLike.congr_fun h 1
    simp [γ] at h1
  exact ⟨Set.range γ, hK_cpt,
    ⟨γ 0, Set.mem_range_self 0, γ 1, Set.mem_range_self 1, hne⟩,
    isEberleinCompact_of_isCompact_pointwiseContinuousMap hK_cpt⟩

/-- Positive non-metrizable witness for the $C_p(X, Y)$ characterization of Eberlein compacta: the
non-metrizable Eberlein compactum `OnePoint (WithTopology ℝ ⊥)` embeds homeomorphically into
`PointwiseContinuousMap X (ℝ × ℝ)` for some compact Hausdorff space `X : Type`. -/
theorem exists_pointwiseContinuousMap_isEmbedding_onePoint_real :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (f : OnePoint (WithTopology ℝ ⊥) → PointwiseContinuousMap X (ℝ × ℝ)),
      Topology.IsEmbedding f := by
  have _ : DiscreteTopology (WithTopology ℝ ⊥) := ⟨rfl⟩
  have hj : Topology.IsEmbedding (fun r : ℝ ↦ (r, (0 : ℝ))) :=
    Function.LeftInverse.isEmbedding (fun _ ↦ rfl) continuous_fst
      (continuous_id.prodMk continuous_const)
  exact (eberleinCompactSpace_iff_exists_compact_pointwiseContinuousMap_isEmbedding
    ⟨fun r ↦ (r, 0), hj⟩).mp inferInstance

/-- Negative witness for the $C_p(X, Y)$ characterization of Eberlein compacta: the compact
Hausdorff space `Ultrafilter ℕ` does not embed into `PointwiseContinuousMap X (ℝ × ℝ)` for any
compact Hausdorff space `X : Type`. -/
theorem not_exists_pointwiseContinuousMap_isEmbedding_ultrafilter_nat :
    ¬ ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (f : Ultrafilter ℕ → PointwiseContinuousMap X (ℝ × ℝ)),
      Topology.IsEmbedding f := by
  intro hex
  have hj : Topology.IsEmbedding (fun r : ℝ ↦ (r, (0 : ℝ))) :=
    Function.LeftInverse.isEmbedding (fun _ ↦ rfl) continuous_fst
      (continuous_id.prodMk continuous_const)
  exact not_eberleinCompactSpace_ultrafilter_nat
    ((eberleinCompactSpace_iff_exists_compact_pointwiseContinuousMap_isEmbedding
      ⟨fun r ↦ (r, 0), hj⟩).mpr hex)

/-- Concrete intended-domain non-vacuity witness on `unitInterval`: there exists a nontrivial
compact subset $K \subseteq S([0, 1] \times [0, 1], \mathbb{R})$ containing a separately continuous
function that is not jointly continuous, together with an Eberlein compact quotient of $[0, 1]$
into whose separately continuous function space $K$ embeds homeomorphically. -/
theorem SeparatelyContinuousMap.exists_eberleinReduction_not_continuous_unitInterval :
    ∃ K : Set (SeparatelyContinuousMap unitInterval unitInterval ℝ),
      IsCompact K ∧ K.Nontrivial ∧ (∃ s ∈ K, ¬ Continuous s) ∧
        ∃ (X_til : Type) (_ : TopologicalSpace X_til)
          (_ : EberleinCompactSpace X_til)
          (q : unitInterval → X_til)
          (emb : ↥K → SeparatelyContinuousMap X_til unitInterval ℝ),
          Continuous q ∧ Function.Surjective q ∧ Topology.IsEmbedding emb := by
  obtain ⟨s₀, hs₀⟩ :=
    SeparatelyContinuousMap.exists_separatelyContinuous_not_continuous_unitInterval
  let K : Set (SeparatelyContinuousMap unitInterval unitInterval ℝ) := {0, s₀}
  have hK_cpt : IsCompact K := isCompact_singleton.insert 0
  have h0_ne : (0 : SeparatelyContinuousMap unitInterval unitInterval ℝ) ≠ s₀ := fun h ↦
    hs₀ (h ▸ continuous_const)
  have hK_nt : K.Nontrivial :=
    ⟨0, Set.mem_insert 0 {s₀}, s₀, Set.mem_insert_of_mem 0 rfl, h0_ne⟩
  exact ⟨K, hK_cpt, hK_nt, ⟨s₀, Set.mem_insert_of_mem 0 rfl, hs₀⟩,
    SeparatelyContinuousMap.exists_eberleinCompactSpace_surjective_and_isEmbedding_of_isCompact
      hK_cpt⟩

end Witnesses

end Papers.arxiv_2406_05705
