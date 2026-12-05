module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armando W. Gutiérrez, Olavi Nevanlinna,
   "Subinvariant metric functionals for nonexpansive mappings", arXiv:2407.04234 (v1),
   https://arxiv.org/abs/2407.04234, DOI: https://doi.org/10.1080/01630563.2025.2528908.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.UniformConvex
public import PaperLib.Analysis.NormedSpace.UniformSmoothness
public import PaperLib.Geometry.Horofunction.Pointwise
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import PaperLib.Analysis.NormedSpace.WeakAlphaFour
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Cones, Busemann Rays, Uniform Smoothness, and Function-Space Zero-Free Properties

This module formalizes Section 4 (Propositions 4.10–4.12, Examples 4.13–4.14, Theorem 4.15, and
Propositions 4.16–4.17) of Gutiérrez and Nevanlinna, *"Subinvariant metric functionals for
nonexpansive mappings"* (`arXiv:2407.04234v1`).

## Main declarations

- `Papers.«arxiv-2407.04234».hasZeroFreeProperty_closedBall_of_hasZeroFreeProperty`: if a real
  normed space `E` has the zero-free property (`Metric.HasZeroFreeProperty E`), then every
  closed ball `Metric.closedBall (0 : E) δ` of radius `δ > 0` also has the zero-free property.
- `Papers.«arxiv-2407.04234».not_hasZeroFreeProperty_cone_of_eqOn_closedBall`: if a cone
  `X : Set E` admits a metric functional in `Metric.subsetMetricFunctionalSpace 0 X` vanishing
  identically on `X ∩ Metric.closedBall 0 δ` for some `δ > 0`, then `X` fails the zero-free
  property (`¬ Metric.HasZeroFreeProperty X`), together with
  `Papers.«arxiv-2407.04234».not_hasZeroFreeProperty_cone_of_intrinsic_eqOn_closedBall`,
  `Papers.«arxiv-2407.04234».zero_mem_metricFunctionalSpace_cone_of_eqOn_closedBall`, and
  `Papers.«arxiv-2407.04234».exists_mem_subsetMetricFunctionalSpace_eqOn_zero_of_cone`.
- `Papers.«arxiv-2407.04234».busemannRay_tendsto`,
  `Papers.«arxiv-2407.04234».busemannRay_isGreatest`,
  `Papers.«arxiv-2407.04234».busemannRay_mem_subsetMetricFunctionalSpace`,
  `Papers.«arxiv-2407.04234».busemannRay_smul_self`: the directional Busemann ray formula,
  subdifferential maximum representation, subset closure membership, and ray calibration.
- `Papers.«arxiv-2407.04234».ex413_c0_int_rayless_dichotomy`: on `X = {n • eₙ | n : ℤ}` in
  `C₀(ℤ, ℝ)`, `X` is unbounded, contains no ray, and every element of
  `Metric.subsetMetricFunctionalSpace 0 X` is either internal or identically `0`.
- `Papers.«arxiv-2407.04234».busemannRay_of_isSmoothNorm`: on a smooth normed space,
  `Metric.subdiffNorm u` is a singleton `{u*}` and `Metric.normedBusemannRay u x = -u* x`.
- `Papers.«arxiv-2407.04234».busemannRay_l1_fin_two`,
  `Papers.«arxiv-2407.04234».CornerSpace`,
  `Papers.«arxiv-2407.04234».cornerSpace_uniformlyConvex_and_busemannRay`: Busemann ray
  calculations on `ℓ¹₂` and on the uniformly convex corner space `CornerSpace α` (`0 < α < 1`).
- `Papers.«arxiv-2407.04234».uniformlySmooth_limit_of_norm_tendsto_atTop` and
  `Papers.«arxiv-2407.04234».uniformlySmooth_exists_seq_tendsto_dual`: in a uniformly smooth real
  Banach space, limits of internal metric functionals along nets with `‖aᵢ‖ → ∞` are continuous
  linear functionals of norm `≤ 1`, and conversely every such functional is a pointwise limit of
  internal metric functionals when `¬ FiniteDimensional ℝ E`.
- `Papers.«arxiv-2407.04234».real_not_exists_seq_tendsto_zero_dual`: sharpness witness on `ℝ`
  showing infinite dimensionality is required in the converse of the uniform smoothness theorem.
- `Papers.«arxiv-2407.04234».boundedFunctions_hasZeroFreeProperty` and
  `Papers.«arxiv-2407.04234».boundedContinuousFunctions_hasZeroFreeProperty`: the Banach spaces
  `lp (fun _ : S ↦ ℝ) ⊤` (for any nonempty set `S`) and `S →ᵇ ℝ` (for any nonempty topological
  space `S`) have the zero-free property.
- `Papers.«arxiv-2407.04234».continuousMap_compact_ray_eq` and
  `Papers.«arxiv-2407.04234».continuousMap_compact_hasZeroFreeProperty`: dichotomy along the
  constant function `1` and the zero-free property for `C(K, ℝ)` on nonempty compact spaces
  `K`, together with `Papers.«arxiv-2407.04234».empty_continuousMap_not_hasZeroFreeProperty`
  on `Empty`.

## Source correspondence

In `main.tex` (Section 4):
- Proposition 4.10: `hasZeroFreeProperty_closedBall_of_hasZeroFreeProperty`.
- Proposition 4.11: `not_hasZeroFreeProperty_cone_of_eqOn_closedBall`,
  `not_hasZeroFreeProperty_cone_of_intrinsic_eqOn_closedBall`,
  `zero_mem_metricFunctionalSpace_cone_of_eqOn_closedBall`,
  `exists_mem_subsetMetricFunctionalSpace_eqOn_zero_of_cone`.
- Proposition 4.12 (`\label{prop:Busemann}`): `busemannRay_tendsto`, `busemannRay_isGreatest`,
  `busemannRay_mem_subsetMetricFunctionalSpace`, `busemannRay_smul_self`.
- Example 4.13: `ex413_c0_int_rayless_dichotomy`.
- Remark on smooth spheres: `busemannRay_of_isSmoothNorm`.
- Example 4.14 (`\label{1normi}`): `busemannRay_l1_fin_two`, `CornerSpace`,
  `cornerSpace_uniformlyConvex_and_busemannRay`.
- Theorem 4.15: `uniformlySmooth_limit_of_norm_tendsto_atTop`,
  `uniformlySmooth_exists_seq_tendsto_dual`, `real_not_exists_seq_tendsto_zero_dual`.
- Proposition 4.16: `boundedFunctions_hasZeroFreeProperty`,
  `boundedContinuousFunctions_hasZeroFreeProperty`.
- Proposition 4.17: `continuousMap_compact_ray_eq`, `continuousMap_compact_hasZeroFreeProperty`,
  `empty_continuousMap_not_hasZeroFreeProperty`.
-/

@[expose] public section

open Bornology Filter Function Metric Set Topology
open scoped BoundedContinuousFunction ZeroAtInfty

namespace Papers.arxiv_2407_04234

/-! ### Restriction lifting and Propositions 4.10–4.11 (Closed balls and cones) -/

section ConesAndBalls

private lemma smul_norm_inv_smul_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℝ} (hm : 0 < m) (v w : E) :
    m * ‖m⁻¹ • v - w‖ = ‖v - m • w‖ := by
  calc m * ‖m⁻¹ • v - w‖ = ‖m‖ * ‖m⁻¹ • v - w‖ := by rw [Real.norm_of_nonneg hm.le]
    _ = ‖m • (m⁻¹ • v - w)‖ := (norm_smul m _).symm
    _ = ‖v - m • w‖ := by rw [smul_sub, smul_smul, mul_inv_cancel₀ hm.ne', one_smul]

private lemma smul_norm_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℝ} (hm : 0 < m) (w : E) :
    m * ‖w‖ = ‖m • w‖ := by
  calc m * ‖w‖ = ‖m‖ * ‖w‖ := by rw [Real.norm_of_nonneg hm.le]
    _ = ‖m • w‖ := (norm_smul m w).symm

/-- If a real normed space `E` has the zero-free property, then for every `δ > 0`, the closed
ball `Metric.closedBall (0 : E) δ` also has the zero-free property. -/
theorem hasZeroFreeProperty_closedBall_of_hasZeroFreeProperty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hzfp : Metric.HasZeroFreeProperty E) {δ : ℝ} (hδ : 0 < δ) :
    Metric.HasZeroFreeProperty (Metric.closedBall (0 : E) δ) := by
  let B : Set E := Metric.closedBall (0 : E) δ
  have h0B : (0 : E) ∈ B := mem_closedBall_self hδ.le
  let o : B := ⟨0, h0B⟩
  have : Nonempty B := ⟨o⟩
  rw [Metric.hasZeroFreeProperty_iff_exists_basepoint]
  refine ⟨o, fun h₀ hh₀ ↦ ?_⟩
  by_contra! hzero
  obtain ⟨h, hhK, hres⟩ := Metric.exists_mem_subsetMetricFunctionalSpace_restrict_eq h0B hh₀
  have hB_zero : ∀ x ∈ B, h x = 0 := fun x hx ↦ (hres ⟨x, hx⟩).trans (hzero ⟨x, hx⟩)
  let scale : ℕ → (E → ℝ) → (E → ℝ) := fun n f v ↦
    ((n + 1 : ℕ) : ℝ) * f (((n + 1 : ℕ) : ℝ)⁻¹ • v)
  have hscale_cont : ∀ n : ℕ, Continuous (scale n) := fun n ↦
    continuous_pi fun v ↦ continuous_const.mul (continuous_apply (((n + 1 : ℕ) : ℝ)⁻¹ • v))
  have hscale_mem : ∀ n : ℕ, scale n h ∈ Metric.MetricFunctionalSpace (0 : E) := by
    intro n
    have himg : scale n '' (Metric.metricFunctional (0 : E) '' B) ⊆
        Set.range (Metric.metricFunctional (0 : E)) := by
      rintro _ ⟨_, ⟨w, _, rfl⟩, rfl⟩
      let m : ℝ := ((n + 1 : ℕ) : ℝ)
      have hm_pos : 0 < m := Nat.cast_pos.mpr (Nat.succ_pos n)
      refine ⟨m • w, funext fun v ↦ ?_⟩
      simp only [scale, Metric.metricFunctional_apply, dist_eq_norm, zero_sub, norm_neg]
      have h1 := smul_norm_inv_smul_sub hm_pos v w
      have h2 := smul_norm_eq hm_pos w
      linarith
    exact (closure_mono himg) (image_closure_subset_closure_image (hscale_cont n)
      ⟨h, Metric.mem_subsetMetricFunctionalSpace_iff.mp hhK, rfl⟩)
  have hlim_zero : Tendsto (fun n : ℕ ↦ scale n h) atTop (𝓝 (0 : E → ℝ)) := by
    rw [tendsto_pi_nhds]
    intro v
    obtain ⟨N, hN⟩ := exists_nat_ge (‖v‖ / δ)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    let m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm_pos : 0 < m := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hvm : m⁻¹ • v ∈ B := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le),
        inv_mul_le_iff₀ hm_pos]
      have hn_le : (N : ℝ) ≤ m := Nat.cast_le.mpr (Nat.le_succ_of_le hn)
      have hNm : ‖v‖ / δ ≤ m := hN.trans hn_le
      rw [div_le_iff₀ hδ] at hNm
      linarith
    dsimp only [scale]
    rw [hB_zero (m⁻¹ • v) hvm, mul_zero]
    rfl
  have h0_mem : (0 : E → ℝ) ∈ Metric.MetricFunctionalSpace (0 : E) :=
    (Metric.isClosed_metricFunctionalSpace (0 : E)).mem_of_tendsto hlim_zero
      (Eventually.of_forall hscale_mem)
  obtain ⟨x, hx⟩ := hzfp (0 : E) (0 : E → ℝ) h0_mem
  exact hx rfl

/-- Intrinsic cone criterion: if `X : Set E` is a cone containing `0` and `h ∈ X^\diamondsuit`
vanishes on `X ∩ Metric.closedBall 0 δ` for some `δ > 0`, then the zero functional on `X` belongs
to `Metric.MetricFunctionalSpace (⟨0, h0⟩ : X)`. -/
theorem zero_mem_metricFunctionalSpace_cone_of_eqOn_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hcone : ∀ x ∈ X, ∀ t : ℝ, 0 < t → t • x ∈ X)
    (h0 : (0 : E) ∈ X) {δ : ℝ} (hδ : 0 < δ)
    (hex : ∃ h ∈ Metric.MetricFunctionalSpace (⟨0, h0⟩ : X),
      ∀ x : X, x.1 ∈ Metric.closedBall (0 : E) δ → h x = 0) :
    (0 : X → ℝ) ∈ Metric.MetricFunctionalSpace (⟨0, h0⟩ : X) := by
  obtain ⟨h, hh_mem, hh_zero⟩ := hex
  let o : X := ⟨0, h0⟩
  let scale : ℕ → (X → ℝ) → (X → ℝ) := fun n f x ↦
    let m : ℝ := ((n + 1 : ℕ) : ℝ)
    m * f ⟨m⁻¹ • x.1, hcone x.1 x.2 m⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))⟩
  have hscale_cont : ∀ n : ℕ, Continuous (scale n) := fun n ↦
    continuous_pi fun x ↦ continuous_const.mul (continuous_apply _)
  have hscale_mem : ∀ n : ℕ, scale n h ∈ Metric.MetricFunctionalSpace o := by
    intro n
    have himg : scale n '' Set.range (Metric.metricFunctional o) ⊆
        Set.range (Metric.metricFunctional o) := by
      rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      let m : ℝ := ((n + 1 : ℕ) : ℝ)
      have hm_pos : 0 < m := Nat.cast_pos.mpr (Nat.succ_pos n)
      refine ⟨⟨m • w.1, hcone w.1 w.2 m hm_pos⟩, funext fun x ↦ ?_⟩
      simp only [scale, Metric.metricFunctional_apply, Subtype.dist_eq, dist_eq_norm, zero_sub,
        norm_neg, o]
      have h1 := smul_norm_inv_smul_sub hm_pos x.1 w.1
      have h2 := smul_norm_eq hm_pos w.1
      linarith
    exact (closure_mono himg) (image_closure_subset_closure_image (hscale_cont n)
      ⟨h, Metric.mem_metricFunctionalSpace_iff.mp hh_mem, rfl⟩)
  have hlim_zero : Tendsto (fun n : ℕ ↦ scale n h) atTop (𝓝 (0 : X → ℝ)) := by
    rw [tendsto_pi_nhds]
    intro x
    obtain ⟨N, hN⟩ := exists_nat_ge (‖x.1‖ / δ)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    let m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm_pos : 0 < m := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hxm : m⁻¹ • x.1 ∈ Metric.closedBall (0 : E) δ := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le),
        inv_mul_le_iff₀ hm_pos]
      have hn_le : (N : ℝ) ≤ m := Nat.cast_le.mpr (Nat.le_succ_of_le hn)
      have hNm : ‖x.1‖ / δ ≤ m := hN.trans hn_le
      rw [div_le_iff₀ hδ] at hNm
      linarith
    have hzero_x := hh_zero ⟨m⁻¹ • x.1, hcone x.1 x.2 m⁻¹ (inv_pos.mpr hm_pos)⟩ hxm
    dsimp only [scale]
    rw [hzero_x, mul_zero]
    rfl
  exact (Metric.isClosed_metricFunctionalSpace o).mem_of_tendsto hlim_zero
    (Eventually.of_forall hscale_mem)

/-- Intrinsic cone criterion (ZFP failure): if `X : Set E` is a cone containing `0` and
`h ∈ Metric.MetricFunctionalSpace ⟨0, h0⟩` vanishes on `X ∩ Metric.closedBall 0 δ` for some
`δ > 0`, then `X` fails the zero-free property (`¬ Metric.HasZeroFreeProperty X`). -/
theorem not_hasZeroFreeProperty_cone_of_intrinsic_eqOn_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hcone : ∀ x ∈ X, ∀ t : ℝ, 0 < t → t • x ∈ X)
    (h0 : (0 : E) ∈ X) {δ : ℝ} (hδ : 0 < δ)
    (hex : ∃ h ∈ Metric.MetricFunctionalSpace (⟨0, h0⟩ : X),
      ∀ x : X, x.1 ∈ Metric.closedBall (0 : E) δ → h x = 0) :
    ¬ Metric.HasZeroFreeProperty X := by
  intro hzfp
  obtain ⟨x, hx⟩ := hzfp ⟨0, h0⟩ (0 : X → ℝ)
    (zero_mem_metricFunctionalSpace_cone_of_eqOn_closedBall hcone h0 hδ hex)
  exact hx rfl

/-- Ambient cone scaling lemma: if `X : Set E` is a cone and
`h ∈ Metric.subsetMetricFunctionalSpace 0 X` vanishes on `X ∩ Metric.closedBall 0 δ`, then
there exists `g ∈ Metric.subsetMetricFunctionalSpace 0 X` vanishing identically on `X`. -/
theorem exists_mem_subsetMetricFunctionalSpace_eqOn_zero_of_cone
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hcone : ∀ x ∈ X, ∀ t : ℝ, 0 < t → t • x ∈ X)
    {δ : ℝ} (hδ : 0 < δ)
    (hex : ∃ h ∈ Metric.subsetMetricFunctionalSpace 0 X,
      ∀ x ∈ X ∩ Metric.closedBall 0 δ, h x = 0) :
    ∃ g ∈ Metric.subsetMetricFunctionalSpace 0 X, ∀ x ∈ X, g x = 0 := by
  obtain ⟨h, hh_mem, hh_zero⟩ := hex
  let scale : ℕ → (E → ℝ) → (E → ℝ) := fun n f v ↦
    ((n + 1 : ℕ) : ℝ) * f (((n + 1 : ℕ) : ℝ)⁻¹ • v)
  have hscale_cont : ∀ n : ℕ, Continuous (scale n) := fun n ↦
    continuous_pi fun v ↦ continuous_const.mul (continuous_apply (((n + 1 : ℕ) : ℝ)⁻¹ • v))
  have hscale_mem : ∀ n : ℕ, scale n h ∈ Metric.subsetMetricFunctionalSpace (0 : E) X := by
    intro n
    have himg : scale n '' (Metric.metricFunctional (0 : E) '' X) ⊆
        Metric.metricFunctional (0 : E) '' X := by
      rintro _ ⟨_, ⟨w, hwX, rfl⟩, rfl⟩
      let m : ℝ := ((n + 1 : ℕ) : ℝ)
      have hm_pos : 0 < m := Nat.cast_pos.mpr (Nat.succ_pos n)
      refine ⟨m • w, hcone w hwX m hm_pos, funext fun v ↦ ?_⟩
      simp only [scale, Metric.metricFunctional_apply, dist_eq_norm, zero_sub, norm_neg]
      have h1 := smul_norm_inv_smul_sub hm_pos v w
      have h2 := smul_norm_eq hm_pos w
      linarith
    exact (closure_mono himg) (image_closure_subset_closure_image (hscale_cont n)
      ⟨h, Metric.mem_subsetMetricFunctionalSpace_iff.mp hh_mem, rfl⟩)
  have hcomp := Metric.isCompact_subsetMetricFunctionalSpace (0 : E) X
  obtain ⟨g, hg_mem, hg_cl⟩ := hcomp.exists_clusterPt
    (Filter.tendsto_principal.mpr (Eventually.of_forall hscale_mem) :
      Filter.map (fun n : ℕ ↦ scale n h) atTop ≤
        Filter.principal (Metric.subsetMetricFunctionalSpace (0 : E) X))
  refine ⟨g, hg_mem, fun x hxX ↦ ?_⟩
  have hcl_x : ClusterPt (g x) (Filter.map (fun n : ℕ ↦ scale n h x) atTop) :=
    hg_cl.map (continuous_apply x).continuousAt tendsto_map
  have hlim_x : Tendsto (fun n : ℕ ↦ scale n h x) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (‖x‖ / δ)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    let m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm_pos : 0 < m := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hxm : m⁻¹ • x ∈ X ∩ Metric.closedBall (0 : E) δ := by
      refine ⟨hcone x hxX m⁻¹ (inv_pos.mpr hm_pos), ?_⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le),
        inv_mul_le_iff₀ hm_pos]
      have hn_le : (N : ℝ) ≤ m := Nat.cast_le.mpr (Nat.le_succ_of_le hn)
      have hNm : ‖x‖ / δ ≤ m := hN.trans hn_le
      rw [div_le_iff₀ hδ] at hNm
      linarith
    dsimp only [scale]
    rw [hh_zero (m⁻¹ • x) hxm, mul_zero]
  exact eq_of_nhds_neBot (hcl_x.mono hlim_x)

/-- If `X : Set E` is a cone (`∀ x ∈ X, ∀ t > 0, t • x ∈ X`) and there exists
`h ∈ Metric.subsetMetricFunctionalSpace 0 X` vanishing identically on `X ∩ Metric.closedBall 0 δ`
for some `δ > 0`, then `X` fails the zero-free property (`¬ Metric.HasZeroFreeProperty X`). -/
theorem not_hasZeroFreeProperty_cone_of_eqOn_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hcone : ∀ x ∈ X, ∀ t : ℝ, 0 < t → t • x ∈ X)
    {δ : ℝ} (hδ : 0 < δ)
    (hex : ∃ h ∈ Metric.subsetMetricFunctionalSpace 0 X,
      ∀ x ∈ X ∩ Metric.closedBall 0 δ, h x = 0) :
    ¬ Metric.HasZeroFreeProperty X := by
  obtain ⟨h, hh_mem, hh_zero⟩ := hex
  have hX_ne : X.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty, Metric.subsetMetricFunctionalSpace_def, Set.image_empty, closure_empty] at hh_mem
    exact hh_mem
  obtain ⟨x₀, hx₀⟩ := hX_ne
  let o : X := ⟨x₀, hx₀⟩
  let φ : ℕ → (E → ℝ) → (X → ℝ) := fun n f x ↦
    let m : ℝ := ((n + 1 : ℕ) : ℝ)
    m * f (m⁻¹ • x.1) - m * f (m⁻¹ • x₀)
  have hφ_cont : ∀ n : ℕ, Continuous (φ n) := fun n ↦
    continuous_pi fun x ↦
      (continuous_const.mul (continuous_apply _)).sub (continuous_const.mul (continuous_apply _))
  have hφ_mem : ∀ n : ℕ, φ n h ∈ Metric.MetricFunctionalSpace o := by
    intro n
    have himg : φ n '' (Metric.metricFunctional (0 : E) '' X) ⊆
        Set.range (Metric.metricFunctional o) := by
      rintro _ ⟨_, ⟨w, hwX, rfl⟩, rfl⟩
      let m : ℝ := ((n + 1 : ℕ) : ℝ)
      have hm_pos : 0 < m := Nat.cast_pos.mpr (Nat.succ_pos n)
      refine ⟨⟨m • w, hcone w hwX m hm_pos⟩, funext fun x ↦ ?_⟩
      simp only [φ, Metric.metricFunctional_apply, Subtype.dist_eq, dist_eq_norm, zero_sub,
        norm_neg, o]
      have hx_norm := smul_norm_inv_smul_sub hm_pos x.1 w
      have hx₀_norm := smul_norm_inv_smul_sub hm_pos x₀ w
      linarith
    exact (closure_mono himg) (image_closure_subset_closure_image (hφ_cont n)
      ⟨h, Metric.mem_subsetMetricFunctionalSpace_iff.mp hh_mem, rfl⟩)
  have hlim_zero : Tendsto (fun n : ℕ ↦ φ n h) atTop (𝓝 (0 : X → ℝ)) := by
    rw [tendsto_pi_nhds]
    intro x
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge (‖x.1‖ / δ)
    obtain ⟨N₂, hN₂⟩ := exists_nat_ge (‖x₀‖ / δ)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩)
    let m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm_pos : 0 < m := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hxm : m⁻¹ • x.1 ∈ X ∩ Metric.closedBall (0 : E) δ := by
      refine ⟨hcone x.1 x.2 m⁻¹ (inv_pos.mpr hm_pos), ?_⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le),
        inv_mul_le_iff₀ hm_pos]
      have hn_le : (N₁ : ℝ) ≤ m :=
        Nat.cast_le.mpr ((le_max_left N₁ N₂).trans (Nat.le_succ_of_le hn))
      have hNm : ‖x.1‖ / δ ≤ m := hN₁.trans hn_le
      rw [div_le_iff₀ hδ] at hNm
      linarith
    have hx₀m : m⁻¹ • x₀ ∈ X ∩ Metric.closedBall (0 : E) δ := by
      refine ⟨hcone x₀ hx₀ m⁻¹ (inv_pos.mpr hm_pos), ?_⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le),
        inv_mul_le_iff₀ hm_pos]
      have hn_le : (N₂ : ℝ) ≤ m :=
        Nat.cast_le.mpr ((le_max_right N₁ N₂).trans (Nat.le_succ_of_le hn))
      have hNm : ‖x₀‖ / δ ≤ m := hN₂.trans hn_le
      rw [div_le_iff₀ hδ] at hNm
      linarith
    dsimp only [φ]
    rw [hh_zero (m⁻¹ • x.1) hxm, hh_zero (m⁻¹ • x₀) hx₀m, mul_zero, sub_zero]
    rfl
  have h0_mem : (0 : X → ℝ) ∈ Metric.MetricFunctionalSpace o :=
    (Metric.isClosed_metricFunctionalSpace o).mem_of_tendsto hlim_zero
      (Eventually.of_forall hφ_mem)
  intro hzfp
  obtain ⟨x, hx⟩ := hzfp o (0 : X → ℝ) h0_mem
  exact hx rfl

end ConesAndBalls

/-! ### Proposition 4.12 & Example 4.13 (Busemann rays and rayless unbounded sets) -/

section BusemannAndRayless

/-- For any unit vector `u` (`‖u‖ = 1`) in a real normed space `E` and any `x : E`,
`‖x - t • u‖ - t → Metric.normedBusemannRay u x` as `t → ∞`. -/
theorem busemannRay_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (x : E) :
    Tendsto (fun t : ℝ ↦ ‖x - t • u‖ - t) atTop (𝓝 (Metric.normedBusemannRay u x)) :=
  Metric.tendsto_norm_sub_smul_sub_normedBusemannRay hu x

/-- For any unit vector `u` (`‖u‖ = 1`) in a real normed space `E` and any `x : E`,
`Metric.normedBusemannRay u x` is the maximum of `-f x` over `f ∈ Metric.subdiffNorm u`. -/
theorem busemannRay_isGreatest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (x : E) :
    IsGreatest ((fun f : StrongDual ℝ E ↦ -f x) '' Metric.subdiffNorm u)
      (Metric.normedBusemannRay u x) := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  obtain ⟨f, hf_mem, hf_eq⟩ := Metric.exists_mem_subdiffNorm_eq_normedBusemannRay hu_ne x
  refine ⟨⟨f, hf_mem, hf_eq⟩, ?_⟩
  rintro _ ⟨g, hg_mem, rfl⟩
  rw [← hf_eq]
  rw [Metric.mem_subdiffNorm_iff, hu] at hg_mem
  have hle : g (u - x) ≤ ‖u - x‖ :=
    (le_abs_self _).trans ((g.le_opNorm _).trans (by rw [hg_mem.2, one_mul]))
  rw [map_sub, hg_mem.1] at hle
  have hlim : Tendsto (fun t : ℝ ↦ ‖t • u - x‖ - t) atTop (𝓝 (-f x)) := by
    rw [hf_eq]
    refine (Metric.tendsto_norm_sub_smul_sub_normedBusemannRay hu x).congr fun t ↦ ?_
    rw [norm_sub_rev]
  have hbound : ∀ t : ℝ, 0 ≤ t → -g x ≤ ‖t • u - x‖ - t := by
    intro t _
    have h1 : g (t • u - x) ≤ ‖t • u - x‖ :=
      (le_abs_self _).trans ((g.le_opNorm _).trans (by rw [hg_mem.2, one_mul]))
    rw [map_sub, map_smul, smul_eq_mul, hg_mem.1, mul_one] at h1
    linarith
  exact ge_of_tendsto hlim ((eventually_ge_atTop (0 : ℝ)).mono hbound)

/-- If `‖u‖ = 1` and `t • u ∈ X` for all `t ≥ 0`, then
`Metric.normedBusemannRay u ∈ Metric.subsetMetricFunctionalSpace 0 X`. -/
theorem busemannRay_mem_subsetMetricFunctionalSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) {X : Set E} (hX : ∀ t : ℝ, 0 ≤ t → t • u ∈ X) :
    Metric.normedBusemannRay u ∈ Metric.subsetMetricFunctionalSpace 0 X :=
  Metric.normedBusemannRay_mem_subsetMetricFunctionalSpace hu hX

/-- Calibration along the generating ray: for any unit vector `u` (`‖u‖ = 1`) in a real normed
space `E` and any `s : ℝ`, `Metric.normedBusemannRay u (s • u) = -s`. -/
theorem busemannRay_smul_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (s : ℝ) :
    Metric.normedBusemannRay u (s • u) = -s :=
  Metric.normedBusemannRay_smul_self hu s

/-- In `C₀(ℤ, ℝ)` (with discrete topology on `ℤ`), the set
`X = {(n : ℝ) • ZeroAtInftyContinuousMap.single n 1 | n : ℤ}` is unbounded, contains no ray,
and every metric functional in `Metric.subsetMetricFunctionalSpace 0 X` is either internal or
identically zero. -/
theorem ex413_c0_int_rayless_dichotomy :
    let X : Set C₀(ℤ, ℝ) :=
      Set.range fun n : ℤ ↦ (n : ℝ) • ZeroAtInftyContinuousMap.single n (1 : ℝ)
    ¬ Bornology.IsBounded X ∧
      (¬ ∃ u : C₀(ℤ, ℝ), ‖u‖ = 1 ∧ ∀ t : ℝ, 0 ≤ t → t • u ∈ X) ∧
      ∀ h ∈ Metric.subsetMetricFunctionalSpace 0 X,
        (∃ w ∈ X, h = Metric.metricFunctional 0 w) ∨ h = 0 := by
  intro X
  let e : ℤ → C₀(ℤ, ℝ) := fun n ↦ (n : ℝ) • ZeroAtInftyContinuousMap.single n (1 : ℝ)
  have he_norm : ∀ n : ℤ, ‖e n‖ = |(n : ℝ)| := fun n ↦ by
    simp [e, norm_smul, Real.norm_eq_abs, ZeroAtInftyContinuousMap.norm_single]
  have he_apply : ∀ n k : ℤ, e n k = if k = n then (n : ℝ) else 0 := fun n k ↦ by
    simp [e, ZeroAtInftyContinuousMap.single_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro hbdd
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hbdd
    obtain ⟨n, hn⟩ := exists_int_gt C
    have hle := hC (e n) ⟨n, rfl⟩
    rw [he_norm] at hle
    exact (hn.trans_le (hle.trans' (le_abs_self _))).false
  · rintro ⟨u, hu_norm, hu_ray⟩
    obtain ⟨n₁, hn₁⟩ := hu_ray 1 zero_le_one
    rw [one_smul] at hn₁
    have hn₁_ne : n₁ ≠ 0 := by
      rintro rfl
      have h0 : u = 0 := by simpa [e] using hn₁.symm
      rw [h0, norm_zero] at hu_norm
      exact zero_ne_one hu_norm
    obtain ⟨n₂, hn₂⟩ := hu_ray 2 (by norm_num)
    have hval := congrArg (fun f : C₀(ℤ, ℝ) ↦ f n₁) hn₂
    have he1 : (e n₁) n₁ = (n₁ : ℝ) := by simp [he_apply]
    have he2 : (e n₂) n₁ = if n₁ = n₂ then (n₂ : ℝ) else 0 := he_apply n₂ n₁
    change (e n₂) n₁ = (2 : ℝ) * u n₁ at hval
    rw [← hn₁, he1, he2] at hval
    split_ifs at hval with heq
    · subst heq
      have hzero : (n₁ : ℝ) = 0 := by linarith
      exact hn₁_ne (Int.cast_eq_zero.mp hzero)
    · have hzero : (n₁ : ℝ) = 0 := by linarith
      exact hn₁_ne (Int.cast_eq_zero.mp hzero)
  · intro h hh_mem
    let l : Filter ℤ := Filter.comap (fun n : ℤ ↦ Metric.metricFunctional 0 (e n)) (𝓝 h)
    have hl_ne : l.NeBot := Filter.comap_neBot fun U hU ↦ by
      obtain ⟨V, hVU, hV, hhV⟩ := _root_.mem_nhds_iff.mp hU
      obtain ⟨_, hwV, ⟨w, ⟨n, rfl⟩, rfl⟩⟩ :=
        _root_.mem_closure_iff.mp (Metric.mem_subsetMetricFunctionalSpace_iff.mp hh_mem) V hV hhV
      exact ⟨n, hVU hwV⟩
    by_cases hdisj : ∃ n₀ : ℤ, ¬ Disjoint l (𝓟 {n₀})
    · obtain ⟨n₀, hn₀⟩ := hdisj
      let l' : Filter ℤ := l ⊓ 𝓟 {n₀}
      have hl'_ne : l'.NeBot := ⟨fun hbot ↦ by
        obtain ⟨U, hU, V, hV, hUV⟩ := Filter.inf_eq_bot_iff.mp hbot
        exact hn₀ (Filter.disjoint_iff.mpr ⟨U, hU, V, hV, Set.disjoint_iff_inter_eq_empty.mpr hUV⟩)⟩
      have hlim₁ : Tendsto (fun n : ℤ ↦ Metric.metricFunctional 0 (e n)) l' (𝓝 h) :=
        tendsto_comap.mono_left inf_le_left
      have hlim₂ : Tendsto (fun n : ℤ ↦ Metric.metricFunctional 0 (e n)) l'
          (𝓝 (Metric.metricFunctional 0 (e n₀))) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [mem_inf_of_right (mem_principal_self {n₀})] with n hn
        rw [mem_singleton_iff.mp hn]
      exact Or.inl ⟨e n₀, ⟨n₀, rfl⟩, tendsto_nhds_unique hlim₁ hlim₂⟩
    · push Not at hdisj
      have hl_cof : l ≤ (cofinite : Filter ℤ) := by
        intro s hs
        rw [Filter.mem_cofinite] at hs
        have hinter : (⋂ n₀ ∈ hs.toFinset, ({n₀}ᶜ : Set ℤ)) ⊆ s := by
          intro n hn
          by_contra hns
          have hn' : n ∈ hs.toFinset := hs.mem_toFinset.mpr hns
          exact (mem_iInter₂.mp hn n hn') rfl
        refine mem_of_superset ((biInter_finset_mem hs.toFinset).mpr fun n₀ _ ↦ ?_) hinter
        exact (Filter.disjoint_principal_right (s := {n₀})).mp (hdisj n₀)
      have hlim_cof : Tendsto (fun n : ℤ ↦ Metric.metricFunctional 0 (e n)) cofinite
          (𝓝 (0 : C₀(ℤ, ℝ) → ℝ)) := by
        rw [tendsto_pi_nhds]
        intro x
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hx_cof : ∀ᶠ n : ℤ in cofinite, ‖x n‖ < ε / 2 :=
          (NormedAddGroup.tendsto_nhds_zero.1 x.tendsto_cofinite) (ε / 2) (half_pos hε)
        obtain ⟨N, hN⟩ := exists_nat_gt (‖x‖ + ε / 2)
        have hlarge : ∀ᶠ n : ℤ in cofinite, (N : ℝ) ≤ |(n : ℝ)| := by
          have hfin : {n : ℤ | ¬ (N : ℝ) ≤ |(n : ℝ)|}.Finite := by
            refine (Set.finite_Ioo (-(N : ℤ)) (N : ℤ)).subset fun n hn ↦ ?_
            rw [Set.mem_ofPred_eq, not_le] at hn
            have habs : |n| < (N : ℤ) := by exact_mod_cast hn
            exact abs_lt.mp habs
          exact hfin
        filter_upwards [hx_cof, hlarge] with n hxn hnN
        have hx_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
        have hxn_lt : |x n| < ε / 2 := by simpa [Real.norm_eq_abs] using hxn
        have hxn_b := abs_lt.mp hxn_lt
        have hn_gt : ‖x‖ + ε / 2 < |(n : ℝ)| := hN.trans_le hnN
        have h_eps : ε / 2 < |(n : ℝ)| := by linarith
        have hdiff_ge : ‖x‖ < |x n - (n : ℝ)| := by
          have htri : |(n : ℝ)| - |x n| ≤ |(n : ℝ) - x n| := abs_sub_abs_le_abs_sub _ _
          rw [abs_sub_comm] at htri
          linarith
        have hnorm_sub : ‖x - e n‖ = |x n - (n : ℝ)| := by
          refine le_antisymm ?_ ?_
          · refine (ZeroAtInftyContinuousMap.norm_le (abs_nonneg _)).2 fun k ↦ ?_
            simp only [FunLike.coe_sub, Pi.sub_apply, he_apply, Real.norm_eq_abs]
            split_ifs with hk
            · subst hk; exact le_rfl
            · rw [sub_zero]
              have hxk : |x k| ≤ ‖x‖ := by
                simpa [Real.norm_eq_abs] using ZeroAtInftyContinuousMap.norm_coe_le_norm x k
              exact hxk.trans hdiff_ge.le
          · simpa [he_apply] using ZeroAtInftyContinuousMap.norm_coe_le_norm (x - e n) n
        change |Metric.metricFunctional 0 (e n) x - 0| < ε
        rw [sub_zero, Metric.metricFunctional_apply, dist_eq_norm, dist_zero_left,
          hnorm_sub, he_norm]
        rcases le_total 0 (n : ℝ) with hn_nn | hn_np
        · rw [abs_of_nonneg hn_nn] at h_eps
          have hlt : x n < (n : ℝ) := hxn_b.2.trans h_eps
          have h1 : |x n - (n : ℝ)| = (n : ℝ) - x n := by
            rw [abs_of_nonpos (sub_nonpos.mpr hlt.le), neg_sub]
          rw [h1, abs_of_nonneg hn_nn]
          have h2 : |(n : ℝ) - x n - (n : ℝ)| = |x n| := by
            rw [show (n : ℝ) - x n - (n : ℝ) = -x n by ring, abs_neg]
          rw [h2]
          linarith
        · rw [abs_of_nonpos hn_np] at h_eps
          have hlt : (n : ℝ) < x n := by linarith [hxn_b.1, h_eps]
          have h1 : |x n - (n : ℝ)| = x n - (n : ℝ) := abs_of_nonneg (sub_nonneg.mpr hlt.le)
          rw [h1, abs_of_nonpos hn_np]
          have h2 : |x n - (n : ℝ) - -(n : ℝ)| = |x n| := by
            rw [show x n - (n : ℝ) - -(n : ℝ) = x n by ring]
          rw [h2]
          linarith
      exact Or.inr (tendsto_nhds_unique tendsto_comap (hlim_cof.mono_left hl_cof))

end BusemannAndRayless

/-! ### Smooth spheres and Example 4.14 (`ℓ¹₂` and uniformly convex corner space) -/

section SmoothAndExamples

/-- In a smooth real normed space `E` (`NormedSpace.IsSmoothNorm E`), for any unit vector `u`
(`‖u‖ = 1`), `Metric.subdiffNorm u` is a singleton `{uStar}` and
`Metric.normedBusemannRay u x = -uStar x` for all `x : E`. -/
theorem busemannRay_of_isSmoothNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.IsSmoothNorm E]
    {u : E} (hu : ‖u‖ = 1) :
    ∃ uStar : StrongDual ℝ E, Metric.subdiffNorm u = {uStar} ∧
      ∀ x : E, Metric.normedBusemannRay u x = -uStar x := by
  let uStar : StrongDual ℝ E := NormedSpace.dualityMap ℝ u
  have hsub : Metric.subdiffNorm u = {uStar} := by
    ext f
    rw [Metric.mem_subdiffNorm_iff, mem_singleton_iff,
      ← NormedSpace.mem_dualitySet_iff_eq_dualityMap, TauCeti.mem_dualitySet_iff, hu]
    norm_num
  refine ⟨uStar, hsub, fun x ↦ ?_⟩
  rw [Metric.normedBusemannRay_def, hsub, Set.image_singleton, csSup_singleton]

/-- On `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` with `u = WithLp.toLp 1 ![1, 0]`,
`Metric.normedBusemannRay u x = -x 0 + |x 1|` for every `x`. -/
theorem busemannRay_l1_fin_two (x : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    let u : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![1, 0]
    Metric.normedBusemannRay u x = -x 0 + |x 1| := by
  intro u
  have hu : ‖u‖ = 1 := by
    rw [PiLp.norm_eq_of_L1]
    simp [u, Fin.sum_univ_two]
  have hlim : Tendsto (fun t : ℝ ↦ ‖x - t • u‖ - t) atTop (𝓝 (-x 0 + |x 1|)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (x 0)] with t ht
    rw [PiLp.norm_eq_of_L1]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, u, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      sub_zero]
    rw [abs_of_nonpos (sub_nonpos.mpr ht)]
    ring
  exact tendsto_nhds_unique (Metric.tendsto_norm_sub_smul_sub_normedBusemannRay hu x) hlim

/-- Two-dimensional real vector space equipped with the uniformly convex corner norm
$\|x\|_\alpha = \max\big(\sqrt{(x_0 + \alpha x_1)^2 + (1 - \alpha^2) x_1^2},\
\sqrt{(x_0 - \alpha x_1)^2 + (1 - \alpha^2) x_1^2}\big)$ for `0 < α < 1`. -/
@[ext]
structure CornerSpace (α : ℝ) where
  /-- Underlying coordinate vector in `Fin 2 → ℝ`. -/
  toFun : Fin 2 → ℝ

namespace CornerSpace

instance (α : ℝ) : Zero (CornerSpace α) := ⟨⟨0⟩⟩
instance (α : ℝ) : Add (CornerSpace α) := ⟨fun x y ↦ ⟨x.toFun + y.toFun⟩⟩
instance (α : ℝ) : Neg (CornerSpace α) := ⟨fun x ↦ ⟨-x.toFun⟩⟩
instance (α : ℝ) : Sub (CornerSpace α) := ⟨fun x y ↦ ⟨x.toFun - y.toFun⟩⟩
instance (α : ℝ) : SMul ℕ (CornerSpace α) := ⟨fun n x ↦ ⟨n • x.toFun⟩⟩
instance (α : ℝ) : SMul ℤ (CornerSpace α) := ⟨fun z x ↦ ⟨z • x.toFun⟩⟩
instance (α : ℝ) : SMul ℝ (CornerSpace α) := ⟨fun c x ↦ ⟨c • x.toFun⟩⟩

@[simp, grind =] theorem zero_toFun (α : ℝ) : (0 : CornerSpace α).toFun = 0 := rfl
@[simp, grind =] theorem add_toFun (α : ℝ) (x y : CornerSpace α) :
    (x + y).toFun = x.toFun + y.toFun := rfl
@[simp, grind =] theorem neg_toFun (α : ℝ) (x : CornerSpace α) :
    (-x).toFun = -x.toFun := rfl
@[simp, grind =] theorem sub_toFun (α : ℝ) (x y : CornerSpace α) :
    (x - y).toFun = x.toFun - y.toFun := rfl
@[simp, grind =] theorem nsmul_toFun (α : ℝ) (n : ℕ) (x : CornerSpace α) :
    (n • x).toFun = n • x.toFun := rfl
@[simp, grind =] theorem zsmul_toFun (α : ℝ) (z : ℤ) (x : CornerSpace α) :
    (z • x).toFun = z • x.toFun := rfl
@[simp, grind =] theorem smul_toFun (α : ℝ) (c : ℝ) (x : CornerSpace α) :
    (c • x).toFun = c • x.toFun := rfl

theorem toFun_injective (α : ℝ) : Function.Injective (CornerSpace.toFun (α := α)) :=
  fun _ _ h ↦ CornerSpace.ext h

instance (α : ℝ) : AddCommGroup (CornerSpace α) :=
  Function.Injective.addCommGroup CornerSpace.toFun (toFun_injective α)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance (α : ℝ) : Module ℝ (CornerSpace α) :=
  Function.Injective.module ℝ ⟨⟨CornerSpace.toFun, rfl⟩, fun _ _ ↦ rfl⟩
    (toFun_injective α) (fun _ _ ↦ rfl)

noncomputable instance (α : ℝ) : Norm (CornerSpace α) where
  norm x := max
    √((x.toFun 0 + α * x.toFun 1) ^ 2 + (1 - α ^ 2) * x.toFun 1 ^ 2)
    √((x.toFun 0 - α * x.toFun 1) ^ 2 + (1 - α ^ 2) * x.toFun 1 ^ 2)

noncomputable instance (α : ℝ) : Dist (CornerSpace α) where
  dist x y := ‖x - y‖

noncomputable instance (α : ℝ) : EDist (CornerSpace α) where
  edist x y := ENNReal.ofReal (dist x y)

private lemma norm_def_eq (α : ℝ) (x : CornerSpace α) :
    ‖x‖ = max
      √((x.toFun 0 + α * x.toFun 1) ^ 2 + (1 - α ^ 2) * x.toFun 1 ^ 2)
      √((x.toFun 0 - α * x.toFun 1) ^ 2 + (1 - α ^ 2) * x.toFun 1 ^ 2) := rfl

private lemma norm_add_le_aux (α : ℝ) (hα : α ^ 2 ≤ 1) (x y : CornerSpace α) :
    ‖x + y‖ ≤ ‖x‖ + ‖y‖ := by
  let p : CornerSpace α → PiLp 2 (fun _ : Fin 2 ↦ ℝ) := fun z ↦
    WithLp.toLp 2 ![z.toFun 0 + α * z.toFun 1, √(1 - α ^ 2) * z.toFun 1]
  let q : CornerSpace α → PiLp 2 (fun _ : Fin 2 ↦ ℝ) := fun z ↦
    WithLp.toLp 2 ![z.toFun 0 - α * z.toFun 1, √(1 - α ^ 2) * z.toFun 1]
  have hp_norm : ∀ z : CornerSpace α,
      ‖p z‖ = √((z.toFun 0 + α * z.toFun 1) ^ 2 + (1 - α ^ 2) * z.toFun 1 ^ 2) := fun z ↦ by
    rw [PiLp.norm_eq_of_L2]
    simp only [Fin.sum_univ_two, p, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hα)]
  have hq_norm : ∀ z : CornerSpace α,
      ‖q z‖ = √((z.toFun 0 - α * z.toFun 1) ^ 2 + (1 - α ^ 2) * z.toFun 1 ^ 2) := fun z ↦ by
    rw [PiLp.norm_eq_of_L2]
    simp only [Fin.sum_univ_two, q, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hα)]
  have hp_add : p (x + y) = p x + p y := by
    ext i; fin_cases i
    · change (x.toFun 0 + y.toFun 0) + α * (x.toFun 1 + y.toFun 1) =
        (x.toFun 0 + α * x.toFun 1) + (y.toFun 0 + α * y.toFun 1); ring
    · change √(1 - α ^ 2) * (x.toFun 1 + y.toFun 1) =
        √(1 - α ^ 2) * x.toFun 1 + √(1 - α ^ 2) * y.toFun 1; ring
  have hq_add : q (x + y) = q x + q y := by
    ext i; fin_cases i
    · change (x.toFun 0 + y.toFun 0) - α * (x.toFun 1 + y.toFun 1) =
        (x.toFun 0 - α * x.toFun 1) + (y.toFun 0 - α * y.toFun 1); ring
    · change √(1 - α ^ 2) * (x.toFun 1 + y.toFun 1) =
        √(1 - α ^ 2) * x.toFun 1 + √(1 - α ^ 2) * y.toFun 1; ring
  have hnorm_eq : ∀ z : CornerSpace α, ‖z‖ = max ‖p z‖ ‖q z‖ := fun z ↦ by
    rw [hp_norm z, hq_norm z, norm_def_eq]
  rw [hnorm_eq (x + y), hnorm_eq x, hnorm_eq y, hp_add, hq_add]
  exact max_le
    ((norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((norm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

private lemma norm_neg_eq (α : ℝ) (z : CornerSpace α) : ‖-z‖ = ‖z‖ := by
  rw [norm_def_eq, norm_def_eq]
  have h1 : ((-z).toFun 0 + α * (-z).toFun 1) ^ 2 + (1 - α ^ 2) * (-z).toFun 1 ^ 2 =
      (z.toFun 0 + α * z.toFun 1) ^ 2 + (1 - α ^ 2) * z.toFun 1 ^ 2 := by
    change (-z.toFun 0 + α * -z.toFun 1) ^ 2 + (1 - α ^ 2) * (-z.toFun 1) ^ 2 =
      (z.toFun 0 + α * z.toFun 1) ^ 2 + (1 - α ^ 2) * z.toFun 1 ^ 2; ring
  have h2 : ((-z).toFun 0 - α * (-z).toFun 1) ^ 2 + (1 - α ^ 2) * (-z).toFun 1 ^ 2 =
      (z.toFun 0 - α * z.toFun 1) ^ 2 + (1 - α ^ 2) * z.toFun 1 ^ 2 := by
    change (-z.toFun 0 - α * -z.toFun 1) ^ 2 + (1 - α ^ 2) * (-z.toFun 1) ^ 2 =
      (z.toFun 0 - α * z.toFun 1) ^ 2 + (1 - α ^ 2) * z.toFun 1 ^ 2; ring
  rw [h1, h2]

noncomputable instance (α : ℝ) [Fact (0 < α)] [Fact (α < 1)] :
    NormedAddCommGroup (CornerSpace α) where
  dist_self x := by
    change ‖x - x‖ = 0
    rw [sub_self, norm_def_eq]
    have h0 : ((0 : CornerSpace α).toFun 0 + α * (0 : CornerSpace α).toFun 1) ^ 2 +
        (1 - α ^ 2) * (0 : CornerSpace α).toFun 1 ^ 2 = 0 := by
      change (0 + α * 0) ^ 2 + (1 - α ^ 2) * 0 ^ 2 = 0; ring
    have h1 : ((0 : CornerSpace α).toFun 0 - α * (0 : CornerSpace α).toFun 1) ^ 2 +
        (1 - α ^ 2) * (0 : CornerSpace α).toFun 1 ^ 2 = 0 := by
      change (0 - α * 0) ^ 2 + (1 - α ^ 2) * 0 ^ 2 = 0; ring
    rw [h0, h1, Real.sqrt_zero, max_self]
  dist_comm x y := by
    change ‖x - y‖ = ‖y - x‖
    rw [← norm_neg_eq α (x - y), neg_sub]
  dist_triangle x y z := by
    have hα0 : 0 < α := Fact.out
    have hα1 : α < 1 := Fact.out
    have hα_sq : α ^ 2 ≤ 1 := by nlinarith
    change ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖
    rw [show x - z = (x - y) + (y - z) by abel]
    exact norm_add_le_aux α hα_sq (x - y) (y - z)
  dist_eq x y := by
    change ‖x - y‖ = ‖-x + y‖
    rw [← norm_neg_eq α (x - y), neg_sub, sub_eq_neg_add]
  edist_dist x y := rfl
  eq_of_dist_eq_zero {x y} h := by
    have hα0 : 0 < α := Fact.out
    have hα1 : α < 1 := Fact.out
    have h1_pos : 0 < 1 - α ^ 2 := by
      have h1m : 0 < 1 - α := sub_pos.mpr hα1
      have h1p : 0 < 1 + α := by linarith
      nlinarith
    change ‖x - y‖ = 0 at h
    rw [norm_def_eq] at h
    have hle : √(((x - y).toFun 0 + α * (x - y).toFun 1) ^ 2 +
        (1 - α ^ 2) * (x - y).toFun 1 ^ 2) = 0 :=
      le_antisymm ((le_max_left _ _).trans_eq h) (Real.sqrt_nonneg _)
    have hnonneg : 0 ≤ ((x - y).toFun 0 + α * (x - y).toFun 1) ^ 2 +
        (1 - α ^ 2) * (x - y).toFun 1 ^ 2 := by positivity
    have hsq0 : ((x - y).toFun 0 + α * (x - y).toFun 1) ^ 2 +
        (1 - α ^ 2) * (x - y).toFun 1 ^ 2 = 0 := by
      have := congrArg (· ^ 2) hle
      rwa [Real.sq_sqrt hnonneg, zero_pow two_ne_zero] at this
    have h1_nonneg : 0 ≤ (1 - α ^ 2) * (x - y).toFun 1 ^ 2 := by positivity
    have h0_nonneg : 0 ≤ ((x - y).toFun 0 + α * (x - y).toFun 1) ^ 2 := sq_nonneg _
    have h1_zero : (1 - α ^ 2) * (x - y).toFun 1 ^ 2 = 0 := by linarith
    have hx1_sq : (x - y).toFun 1 ^ 2 = 0 := (mul_eq_zero.mp h1_zero).resolve_left h1_pos.ne'
    have hx1 : (x - y).toFun 1 = 0 := sq_eq_zero_iff.mp hx1_sq
    have h0_zero : ((x - y).toFun 0 + α * (x - y).toFun 1) ^ 2 = 0 := by linarith
    have hx0 : (x - y).toFun 0 = 0 := by
      have hsum := sq_eq_zero_iff.mp h0_zero
      rw [hx1, mul_zero, add_zero] at hsum
      exact hsum
    ext i; fin_cases i
    · exact sub_eq_zero.mp hx0
    · exact sub_eq_zero.mp hx1

instance (α : ℝ) [Fact (0 < α)] [Fact (α < 1)] : NormedSpace ℝ (CornerSpace α) where
  norm_smul_le c x := by
    have hα0 : 0 < α := Fact.out
    have hα1 : α < 1 := Fact.out
    have h1_nonneg : 0 ≤ 1 - α ^ 2 := by nlinarith
    rw [norm_def_eq, norm_def_eq, Real.norm_eq_abs]
    have hpos :
        ((c • x).toFun 0 + α * (c • x).toFun 1) ^ 2 + (1 - α ^ 2) * (c • x).toFun 1 ^ 2 =
        c ^ 2 * ((x.toFun 0 + α * x.toFun 1) ^ 2 + (1 - α ^ 2) * x.toFun 1 ^ 2) := by
      change (c * x.toFun 0 + α * (c * x.toFun 1)) ^ 2 +
          (1 - α ^ 2) * (c * x.toFun 1) ^ 2 =
        c ^ 2 * ((x.toFun 0 + α * x.toFun 1) ^ 2 + (1 - α ^ 2) * x.toFun 1 ^ 2); ring
    have hneg :
        ((c • x).toFun 0 - α * (c • x).toFun 1) ^ 2 + (1 - α ^ 2) * (c • x).toFun 1 ^ 2 =
        c ^ 2 * ((x.toFun 0 - α * x.toFun 1) ^ 2 + (1 - α ^ 2) * x.toFun 1 ^ 2) := by
      change (c * x.toFun 0 - α * (c * x.toFun 1)) ^ 2 +
          (1 - α ^ 2) * (c * x.toFun 1) ^ 2 =
        c ^ 2 * ((x.toFun 0 - α * x.toFun 1) ^ 2 + (1 - α ^ 2) * x.toFun 1 ^ 2); ring
    rw [hpos, hneg, Real.sqrt_mul (sq_nonneg c), Real.sqrt_mul (sq_nonneg c),
      Real.sqrt_sq_eq_abs, ← mul_max_of_nonneg _ _ (abs_nonneg c)]

instance (α : ℝ) [Fact (0 < α)] [Fact (α < 1)] : UniformConvexSpace (CornerSpace α) := by
  have hα0 : 0 < α := Fact.out
  have hα1 : α < 1 := Fact.out
  have h1m : 0 < 1 - α := sub_pos.mpr hα1
  have h1p : 0 < 1 + α := by linarith
  have h1_nonneg : 0 ≤ 1 - α ^ 2 := by nlinarith
  rw [uniformConvexSpace_iff_exists_midpoint_lt]
  intro ε hε
  have hδ0 : 0 < ((1 - α) / (8 * (1 + α))) * ε ^ 2 :=
    mul_pos (div_pos h1m (mul_pos (by norm_num) h1p)) (sq_pos_of_pos hε.1)
  refine ⟨((1 - α) / (8 * (1 + α))) * ε ^ 2, hδ0, fun x y hx hy hxy ↦ ?_⟩
  set δ : ℝ := ((1 - α) / (8 * (1 + α))) * ε ^ 2
  have hδ_pos : 0 < δ := hδ0
  have hδ_lt_one : δ < 1 := by
    have h1 : (1 - α) / (8 * (1 + α)) < 1 / 8 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : ε ^ 2 ≤ 4 := by nlinarith [hε.1, hε.2]
    nlinarith
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt_one
  have hquad_pos : ∀ z : CornerSpace α,
      (1 - α) * (z.toFun 0 ^ 2 + z.toFun 1 ^ 2) ≤
        (z.toFun 0 + α * z.toFun 1) ^ 2 + (1 - α ^ 2) * z.toFun 1 ^ 2 ∧
      (z.toFun 0 + α * z.toFun 1) ^ 2 + (1 - α ^ 2) * z.toFun 1 ^ 2 ≤
        (1 + α) * (z.toFun 0 ^ 2 + z.toFun 1 ^ 2) := fun z ↦ by
    have hsq : 0 ≤ (z.toFun 0 - z.toFun 1) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (z.toFun 0 + z.toFun 1) ^ 2 := sq_nonneg _
    constructor <;> nlinarith
  have hquad_neg : ∀ z : CornerSpace α,
      (1 - α) * (z.toFun 0 ^ 2 + z.toFun 1 ^ 2) ≤
        (z.toFun 0 - α * z.toFun 1) ^ 2 + (1 - α ^ 2) * z.toFun 1 ^ 2 ∧
      (z.toFun 0 - α * z.toFun 1) ^ 2 + (1 - α ^ 2) * z.toFun 1 ^ 2 ≤
        (1 + α) * (z.toFun 0 ^ 2 + z.toFun 1 ^ 2) := fun z ↦ by
    have hsq : 0 ≤ (z.toFun 0 - z.toFun 1) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (z.toFun 0 + z.toFun 1) ^ 2 := sq_nonneg _
    constructor <;> nlinarith
  have hsep_sq : (1 - α) * ε ^ 2 ≤
      (1 + α) * ((1 - α) * ((x - y).toFun 0 ^ 2 + (x - y).toFun 1 ^ 2)) := by
    have hxy_sq : ε ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ hε.1.le hxy 2
    have hmax_sq : ‖x - y‖ ^ 2 ≤ (1 + α) * ((x - y).toFun 0 ^ 2 + (x - y).toFun 1 ^ 2) := by
      rw [norm_def_eq]
      rcases le_total
        √(((x - y).toFun 0 + α * (x - y).toFun 1) ^ 2 + (1 - α ^ 2) * (x - y).toFun 1 ^ 2)
        √(((x - y).toFun 0 - α * (x - y).toFun 1) ^ 2 + (1 - α ^ 2) * (x - y).toFun 1 ^ 2)
        with hle | hle
      · rw [max_eq_right hle, Real.sq_sqrt (by positivity)]
        exact (hquad_neg (x - y)).2
      · rw [max_eq_left hle, Real.sq_sqrt (by positivity)]
        exact (hquad_pos (x - y)).2
    nlinarith
  have hx_pos_sq : (x.toFun 0 + α * x.toFun 1) ^ 2 + (1 - α ^ 2) * x.toFun 1 ^ 2 ≤ 1 := by
    rw [norm_def_eq] at hx
    have hle : √((x.toFun 0 + α * x.toFun 1) ^ 2 + (1 - α ^ 2) * x.toFun 1 ^ 2) ≤ 1 :=
      (le_max_left _ _).trans hx
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt (by positivity), one_pow] at hpow
  have hx_neg_sq : (x.toFun 0 - α * x.toFun 1) ^ 2 + (1 - α ^ 2) * x.toFun 1 ^ 2 ≤ 1 := by
    rw [norm_def_eq] at hx
    have hle : √((x.toFun 0 - α * x.toFun 1) ^ 2 + (1 - α ^ 2) * x.toFun 1 ^ 2) ≤ 1 :=
      (le_max_right _ _).trans hx
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt (by positivity), one_pow] at hpow
  have hy_pos_sq : (y.toFun 0 + α * y.toFun 1) ^ 2 + (1 - α ^ 2) * y.toFun 1 ^ 2 ≤ 1 := by
    rw [norm_def_eq] at hy
    have hle : √((y.toFun 0 + α * y.toFun 1) ^ 2 + (1 - α ^ 2) * y.toFun 1 ^ 2) ≤ 1 :=
      (le_max_left _ _).trans hy
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt (by positivity), one_pow] at hpow
  have hy_neg_sq : (y.toFun 0 - α * y.toFun 1) ^ 2 + (1 - α ^ 2) * y.toFun 1 ^ 2 ≤ 1 := by
    rw [norm_def_eq] at hy
    have hle : √((y.toFun 0 - α * y.toFun 1) ^ 2 + (1 - α ^ 2) * y.toFun 1 ^ 2) ≤ 1 :=
      (le_max_right _ _).trans hy
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt (by positivity), one_pow] at hpow
  have hsep_sq' : (1 - α) * ε ^ 2 ≤
      (1 + α) * ((1 - α) * ((x.toFun 0 - y.toFun 0) ^ 2 + (x.toFun 1 - y.toFun 1) ^ 2)) :=
    hsep_sq
  let m : CornerSpace α := (2 : ℝ)⁻¹ • (x + y)
  have hδ_poly : 8 * (1 + α) * δ = (1 - α) * ε ^ 2 := by
    dsimp [δ]
    field_simp
  have hm_pos_sq : (m.toFun 0 + α * m.toFun 1) ^ 2 + (1 - α ^ 2) * m.toFun 1 ^ 2 < (1 - δ) ^ 2 := by
    have hid :
        4 * ((2⁻¹ * (x.toFun 0 + y.toFun 0) + α * (2⁻¹ * (x.toFun 1 + y.toFun 1))) ^ 2 +
            (1 - α ^ 2) * (2⁻¹ * (x.toFun 1 + y.toFun 1)) ^ 2) +
          (((x.toFun 0 - y.toFun 0) + α * (x.toFun 1 - y.toFun 1)) ^ 2 +
            (1 - α ^ 2) * (x.toFun 1 - y.toFun 1) ^ 2) =
        2 * ((x.toFun 0 + α * x.toFun 1) ^ 2 + (1 - α ^ 2) * x.toFun 1 ^ 2) +
          2 * ((y.toFun 0 + α * y.toFun 1) ^ 2 + (1 - α ^ 2) * y.toFun 1 ^ 2) := by ring
    have hdiff_le : (1 - α) * ((x.toFun 0 - y.toFun 0) ^ 2 + (x.toFun 1 - y.toFun 1) ^ 2) ≤
        ((x.toFun 0 - y.toFun 0) + α * (x.toFun 1 - y.toFun 1)) ^ 2 +
          (1 - α ^ 2) * (x.toFun 1 - y.toFun 1) ^ 2 := (hquad_pos (x - y)).1
    have hδ_sq : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
    have hmul : (1 + α) * (4 * ((2⁻¹ * (x.toFun 0 + y.toFun 0) +
        α * (2⁻¹ * (x.toFun 1 + y.toFun 1))) ^ 2 +
        (1 - α ^ 2) * (2⁻¹ * (x.toFun 1 + y.toFun 1)) ^ 2)) ≤ (1 + α) * (4 - 8 * δ) := by
      nlinarith only [hid, hdiff_le, hsep_sq', hx_pos_sq, hy_pos_sq, hδ_poly, h1m, h1p]
    have hdiv : 4 * ((m.toFun 0 + α * m.toFun 1) ^ 2 + (1 - α ^ 2) * m.toFun 1 ^ 2) ≤
        4 - 8 * δ := le_of_mul_le_mul_left hmul (by positivity)
    linarith
  have hm_neg_sq : (m.toFun 0 - α * m.toFun 1) ^ 2 + (1 - α ^ 2) * m.toFun 1 ^ 2 < (1 - δ) ^ 2 := by
    have hid :
        4 * ((2⁻¹ * (x.toFun 0 + y.toFun 0) - α * (2⁻¹ * (x.toFun 1 + y.toFun 1))) ^ 2 +
            (1 - α ^ 2) * (2⁻¹ * (x.toFun 1 + y.toFun 1)) ^ 2) +
          (((x.toFun 0 - y.toFun 0) - α * (x.toFun 1 - y.toFun 1)) ^ 2 +
            (1 - α ^ 2) * (x.toFun 1 - y.toFun 1) ^ 2) =
        2 * ((x.toFun 0 - α * x.toFun 1) ^ 2 + (1 - α ^ 2) * x.toFun 1 ^ 2) +
          2 * ((y.toFun 0 - α * y.toFun 1) ^ 2 + (1 - α ^ 2) * y.toFun 1 ^ 2) := by ring
    have hdiff_le : (1 - α) * ((x.toFun 0 - y.toFun 0) ^ 2 + (x.toFun 1 - y.toFun 1) ^ 2) ≤
        ((x.toFun 0 - y.toFun 0) - α * (x.toFun 1 - y.toFun 1)) ^ 2 +
          (1 - α ^ 2) * (x.toFun 1 - y.toFun 1) ^ 2 := (hquad_neg (x - y)).1
    have hδ_sq : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
    have hmul : (1 + α) * (4 * ((2⁻¹ * (x.toFun 0 + y.toFun 0) -
        α * (2⁻¹ * (x.toFun 1 + y.toFun 1))) ^ 2 +
        (1 - α ^ 2) * (2⁻¹ * (x.toFun 1 + y.toFun 1)) ^ 2)) ≤ (1 + α) * (4 - 8 * δ) := by
      nlinarith only [hid, hdiff_le, hsep_sq', hx_neg_sq, hy_neg_sq, hδ_poly, h1m, h1p]
    have hdiv : 4 * ((m.toFun 0 - α * m.toFun 1) ^ 2 + (1 - α ^ 2) * m.toFun 1 ^ 2) ≤
        4 - 8 * δ := le_of_mul_le_mul_left hmul (by positivity)
    linarith
  rw [norm_def_eq]
  refine max_lt ?_ ?_
  · rw [← Real.sqrt_sq h1δ_pos.le]
    exact Real.sqrt_lt_sqrt (by positivity) hm_pos_sq
  · rw [← Real.sqrt_sq h1δ_pos.le]
    exact Real.sqrt_lt_sqrt (by positivity) hm_neg_sq

end CornerSpace

private lemma tendsto_sqrt_sub_sq_add_sub (a b : ℝ) (hb : 0 ≤ b) :
    Tendsto (fun t : ℝ ↦ √((a - t) ^ 2 + b) - t) atTop (𝓝 (-a)) := by
  have hid : ∀ t : ℝ, a < t →
      √((a - t) ^ 2 + b) - t = b / (√((a - t) ^ 2 + b) + (t - a)) - a := by
    intro t ht
    have hta : 0 < t - a := sub_pos.mpr ht
    have hden_pos : 0 < √((a - t) ^ 2 + b) + (t - a) :=
      add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hta
    have hsq : √((a - t) ^ 2 + b) ^ 2 - (t - a) ^ 2 = b := by
      rw [Real.sq_sqrt (by positivity)]
      ring
    have hdiff : √((a - t) ^ 2 + b) - (t - a) = b / (√((a - t) ^ 2 + b) + (t - a)) := by
      rw [eq_div_iff hden_pos.ne']
      linear_combination hsq
    linarith
  have hden_top : Tendsto (fun t : ℝ ↦ √((a - t) ^ 2 + b) + (t - a)) atTop atTop := by
    refine tendsto_atTop_mono (fun t ↦ le_add_of_nonneg_left (Real.sqrt_nonneg _)) ?_
    exact tendsto_id.atTop_add tendsto_const_nhds
  have hdiv0 : Tendsto (fun t : ℝ ↦ b / (√((a - t) ^ 2 + b) + (t - a)) - a) atTop (𝓝 (0 - a)) :=
    (tendsto_const_nhds.div_atTop hden_top).sub tendsto_const_nhds
  rw [zero_sub] at hdiv0
  exact hdiv0.congr' ((eventually_gt_atTop a).mono fun t ht ↦ (hid t ht).symm)

/-- For `0 < α < 1`, `CornerSpace α` is a uniformly convex real normed space and along the
ray generated by `u = ⟨![1, 0]⟩`,
`Metric.normedBusemannRay u x = -x.toFun 0 + α * |x.toFun 1|`. -/
theorem cornerSpace_uniformlyConvex_and_busemannRay
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    have : Fact (0 < α) := ⟨hα0⟩
    have : Fact (α < 1) := ⟨hα1⟩
    UniformConvexSpace (CornerSpace α) ∧
      ∀ x : CornerSpace α,
        Metric.normedBusemannRay (⟨![1, 0]⟩ : CornerSpace α) x =
          -x.toFun 0 + α * |x.toFun 1| := by
  have : Fact (0 < α) := ⟨hα0⟩
  have : Fact (α < 1) := ⟨hα1⟩
  refine ⟨inferInstance, fun x ↦ ?_⟩
  let u : CornerSpace α := ⟨![1, 0]⟩
  have hu : ‖u‖ = 1 := by
    rw [CornerSpace.norm_def_eq]
    simp [u]
  have h1_nonneg : 0 ≤ 1 - α ^ 2 := by nlinarith
  have hb : 0 ≤ (1 - α ^ 2) * x.toFun 1 ^ 2 := by positivity
  have h1 := tendsto_sqrt_sub_sq_add_sub (x.toFun 0 + α * x.toFun 1)
    ((1 - α ^ 2) * x.toFun 1 ^ 2) hb
  have h2 := tendsto_sqrt_sub_sq_add_sub (x.toFun 0 - α * x.toFun 1)
    ((1 - α ^ 2) * x.toFun 1 ^ 2) hb
  have hmax : Tendsto (fun t : ℝ ↦ ‖x - t • u‖ - t) atTop
      (𝓝 (max (-(x.toFun 0 + α * x.toFun 1)) (-(x.toFun 0 - α * x.toFun 1)))) := by
    refine (h1.max h2).congr fun t ↦ ?_
    rw [CornerSpace.norm_def_eq, max_sub_sub_right]
    have hp : (x.toFun 0 + α * x.toFun 1 - t) ^ 2 + (1 - α ^ 2) * x.toFun 1 ^ 2 =
        ((x - t • u).toFun 0 + α * (x - t • u).toFun 1) ^ 2 +
          (1 - α ^ 2) * (x - t • u).toFun 1 ^ 2 := by
      change (x.toFun 0 + α * x.toFun 1 - t) ^ 2 + (1 - α ^ 2) * x.toFun 1 ^ 2 =
        ((x.toFun 0 - t * 1) + α * (x.toFun 1 - t * 0)) ^ 2 +
          (1 - α ^ 2) * (x.toFun 1 - t * 0) ^ 2
      ring
    have hn : (x.toFun 0 - α * x.toFun 1 - t) ^ 2 + (1 - α ^ 2) * x.toFun 1 ^ 2 =
        ((x - t • u).toFun 0 - α * (x - t • u).toFun 1) ^ 2 +
          (1 - α ^ 2) * (x - t • u).toFun 1 ^ 2 := by
      change (x.toFun 0 - α * x.toFun 1 - t) ^ 2 + (1 - α ^ 2) * x.toFun 1 ^ 2 =
        ((x.toFun 0 - t * 1) - α * (x.toFun 1 - t * 0)) ^ 2 +
          (1 - α ^ 2) * (x.toFun 1 - t * 0) ^ 2
      ring
    rw [hp, hn]
  have hlim_eq : max (-(x.toFun 0 + α * x.toFun 1)) (-(x.toFun 0 - α * x.toFun 1)) =
      -x.toFun 0 + α * |x.toFun 1| := by
    rcases le_total 0 (x.toFun 1) with hx1 | hx1
    · rw [abs_of_nonneg hx1, max_eq_right (by nlinarith)]
      ring
    · rw [abs_of_nonpos hx1, max_eq_left (by nlinarith)]
      ring
  rw [hlim_eq] at hmax
  exact tendsto_nhds_unique (Metric.tendsto_norm_sub_smul_sub_normedBusemannRay hu x) hmax

end SmoothAndExamples

/-! ### Theorem 4.15 (Uniformly smooth Banach spaces and finite-dimensional counterexample) -/

section UniformSmoothnessTheorem

private lemma abs_norm_add_sub_one_sub_dualityMap_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.IsUniformlySmooth E]
    {u : E} (hu : ‖u‖ = 1) (y : E) :
    |‖u + y‖ - 1 - (NormedSpace.dualityMap ℝ u) y| ≤
      2 * NormedSpace.modulusOfSmoothness E ‖y‖ := by
  let g : StrongDual ℝ E := NormedSpace.dualityMap ℝ u
  have hg_norm : ‖g‖ = 1 := by
    rw [NormedSpace.norm_dualityMap (𝕜 := ℝ) u, hu]
  have hg_u : g u = 1 := by
    rw [NormedSpace.dualityMap_apply_self (𝕜 := ℝ) u, hu]
    norm_num
  have hlow : 0 ≤ ‖u + y‖ - 1 - g y := by
    have h1 : 1 + g y = g (u + y) := by rw [map_add, hg_u]
    have h2 : g (u + y) ≤ ‖u + y‖ :=
      (le_abs_self _).trans ((g.le_opNorm _).trans (by rw [hg_norm, one_mul]))
    linarith
  rw [abs_of_nonneg hlow]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [g, hu]
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let v : E := ‖y‖⁻¹ • y
    have hv : ‖v‖ = 1 := norm_smul_inv_norm hy
    have hvy : ‖y‖ • v = y := smul_inv_smul₀ hy_pos.ne' y
    have hmod := NormedSpace.le_modulusOfSmoothness E (τ := ‖y‖) hu.le hv.le
    rw [hvy] at hmod
    have hsub : 1 - g y ≤ ‖u - y‖ := by
      have h1 : 1 - g y = g (u - y) := by rw [map_sub, hg_u]
      have h2 : g (u - y) ≤ ‖u - y‖ :=
        (le_abs_self _).trans ((g.le_opNorm _).trans (by rw [hg_norm, one_mul]))
      linarith
    linarith

private lemma abs_metricFunctional_smul_add_dualityMap_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.IsUniformlySmooth E]
    {u : E} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r) (x : E) :
    |Metric.metricFunctional 0 (r • u) x + (NormedSpace.dualityMap ℝ u) x| ≤
      2 * r * NormedSpace.modulusOfSmoothness E (r⁻¹ * ‖x‖) := by
  let y : E := -(r⁻¹ • x)
  have hy_norm : ‖y‖ = r⁻¹ * ‖x‖ := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  have h1 : Metric.metricFunctional 0 (r • u) x = r * (‖u + y‖ - 1) := by
    simp only [Metric.metricFunctional_apply, dist_eq_norm, zero_sub, norm_neg]
    have hru : ‖r • u‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one]
    have hxy : x - r • u = (-r) • (u + y) := by
      dsimp only [y]
      rw [smul_add, smul_neg, neg_smul, neg_smul, neg_neg, smul_smul, mul_inv_cancel₀ hr.ne',
        one_smul, sub_eq_add_neg, add_comm]
    rw [hru, hxy, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hr]
    ring
  have h2 : (NormedSpace.dualityMap ℝ u) x = -r * (NormedSpace.dualityMap ℝ u) y := by
    simp only [y, map_neg, map_smul, smul_eq_mul]
    field_simp [hr.ne']
  have hdiff : Metric.metricFunctional 0 (r • u) x + (NormedSpace.dualityMap ℝ u) x =
      r * (‖u + y‖ - 1 - (NormedSpace.dualityMap ℝ u) y) := by
    linarith
  rw [hdiff, abs_mul, abs_of_pos hr]
  calc r * |‖u + y‖ - 1 - (NormedSpace.dualityMap ℝ u) y|
      ≤ r * (2 * NormedSpace.modulusOfSmoothness E ‖y‖) :=
        mul_le_mul_of_nonneg_left (abs_norm_add_sub_one_sub_dualityMap_le hu y) hr.le
    _ = 2 * r * NormedSpace.modulusOfSmoothness E (r⁻¹ * ‖x‖) := by
        rw [hy_norm]
        ring

private lemma tendsto_mul_modulusOfSmoothness_inv_zero
    {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.IsUniformlySmooth E]
    {l : Filter α} {r : α → ℝ} (hr : Tendsto r l atTop) (x : E) :
    Tendsto (fun i ↦ 2 * r i * NormedSpace.modulusOfSmoothness E ((r i)⁻¹ * ‖x‖)) l (𝓝 0) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [tendsto_const_nhds]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨τ₀, hτ₀, hbound⟩ := (NormedSpace.isUniformlySmooth_iff E).1 inferInstance
      (ε / (4 * ‖x‖)) (by positivity)
    have hr_pos : ∀ᶠ i in l, max 1 (‖x‖ / τ₀ + 1) ≤ r i := hr.eventually_ge_atTop _
    filter_upwards [hr_pos] with i hi
    have hri_pos : 0 < r i := (zero_lt_one.trans_le (le_max_left _ _)).trans_le hi
    have htau_pos : 0 < (r i)⁻¹ * ‖x‖ := mul_pos (inv_pos.mpr hri_pos) hx_pos
    have htau_lt : (r i)⁻¹ * ‖x‖ < τ₀ := by
      have h1 : ‖x‖ / τ₀ < r i := by linarith [le_max_right 1 (‖x‖ / τ₀ + 1)]
      rw [div_lt_iff₀ hτ₀] at h1
      rw [inv_mul_lt_iff₀ hri_pos]
      linarith
    have hmod := hbound ((r i)⁻¹ * ‖x‖) htau_pos htau_lt
    have hnonneg : 0 ≤ 2 * r i * NormedSpace.modulusOfSmoothness E ((r i)⁻¹ * ‖x‖) :=
      mul_nonneg (by positivity) (NormedSpace.modulusOfSmoothness_nonneg E _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    calc 2 * r i * NormedSpace.modulusOfSmoothness E ((r i)⁻¹ * ‖x‖)
        ≤ 2 * r i * ((ε / (4 * ‖x‖)) * ((r i)⁻¹ * ‖x‖)) :=
          mul_le_mul_of_nonneg_left hmod (by positivity)
      _ = ε / 2 := by field_simp [hri_pos.ne', hx_pos.ne']; ring
      _ < ε := half_lt_self hε

/-- In a uniformly smooth real normed space `E`, if a net (represented by a `NeBot` filter `l` and
`a : α → E`) satisfies `‖a i‖ → ∞` and `Metric.metricFunctional 0 (a i) → h` pointwise, then
there exists `uStar : StrongDual ℝ E` with `‖uStar‖ ≤ 1` and `∀ x, h x = uStar x`. -/
theorem uniformlySmooth_limit_of_norm_tendsto_atTop
    {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.IsUniformlySmooth E]
    {l : Filter α} [l.NeBot] {a : α → E} {h : E → ℝ}
    (hnorm : Tendsto (fun i ↦ ‖a i‖) l atTop)
    (hlim : Tendsto (fun i ↦ Metric.metricFunctional 0 (a i)) l (𝓝 h)) :
    ∃ uStar : StrongDual ℝ E, ‖uStar‖ ≤ 1 ∧ ∀ x : E, h x = uStar x := by
  classical
  let u : α → E := fun i ↦ if 0 < ‖a i‖ then ‖a i‖⁻¹ • a i else 0
  let g : α → StrongDual ℝ E := fun i ↦ -NormedSpace.dualityMap ℝ (u i)
  have hg_norm : ∀ i, ‖g i‖ ≤ 1 := fun i ↦ by
    dsimp [g, u]
    rw [norm_neg, NormedSpace.norm_dualityMap (𝕜 := ℝ)]
    split_ifs with hi
    · have hne : a i ≠ 0 := norm_pos_iff.mp hi
      have hnorm1 : ‖‖a i‖⁻¹ • a i‖ = 1 := norm_smul_inv_norm hne
      exact hnorm1.le
    · simp
  let K : Set (WeakDual ℝ E) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1
  have hK_comp : IsCompact K := WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1
  let φ_seq : α → WeakDual ℝ E := fun i ↦ StrongDual.toWeakDual (g i)
  have hmap : Filter.map φ_seq l ≤ Filter.principal K :=
    Filter.tendsto_principal.mpr (Eventually.of_forall fun i ↦ by
      change StrongDual.toWeakDual (g i) ∈ K
      rw [mem_preimage, StrongDual.toStrongDual_toWeakDual, mem_closedBall_zero_iff]
      exact hg_norm i)
  obtain ⟨φ, hφK, hφ_cl⟩ := hK_comp.exists_clusterPt hmap
  let uStar : StrongDual ℝ E := WeakDual.toStrongDual φ
  have huStar_norm : ‖uStar‖ ≤ 1 := by
    simpa [uStar, K] using hφK
  refine ⟨uStar, huStar_norm, fun x ↦ ?_⟩
  have hcl_x : ClusterPt (uStar x) (Filter.map (fun i ↦ g i x) l) :=
    hφ_cl.map (WeakDual.eval_continuous x).continuousAt tendsto_map
  have hdiff0 : Tendsto (fun i ↦ Metric.metricFunctional 0 (a i) x - g i x) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_mul_modulusOfSmoothness_inv_zero hnorm x)
    filter_upwards [hnorm.eventually_gt_atTop 0] with i hi
    have hau : ‖a i‖ • u i = a i := by
      simp only [u, ite_eq_left hi]
      exact smul_inv_smul₀ hi.ne' (a i)
    have hui : ‖u i‖ = 1 := by
      simp only [u, ite_eq_left hi]
      exact norm_smul_inv_norm (norm_pos_iff.mp hi)
    have hrew : Metric.metricFunctional 0 (a i) x - g i x =
        Metric.metricFunctional 0 (‖a i‖ • u i) x + (NormedSpace.dualityMap ℝ (u i)) x := by
      simp only [g, neg_apply, sub_neg_eq_add, hau]
    rw [Real.norm_eq_abs, hrew]
    exact abs_metricFunctional_smul_add_dualityMap_le hui hi x
  have hlim_x : Tendsto (fun i ↦ Metric.metricFunctional 0 (a i) x) l (𝓝 (h x)) :=
    (continuous_apply x).continuousAt.tendsto.comp hlim
  have hg_lim : Tendsto (fun i ↦ g i x) l (𝓝 (h x)) := by
    simpa only [sub_sub_cancel, sub_zero] using hlim_x.sub hdiff0
  exact (eq_of_nhds_neBot (hcl_x.mono hg_lim)).symm

/-- If `E` is an infinite-dimensional uniformly smooth real Banach space and
`uStar : StrongDual ℝ E` satisfies `‖uStar‖ ≤ 1`, then there exists a sequence `a : ℕ → E` such
that `Metric.metricFunctional 0 (a n) x → uStar x` as `n → ∞` for every `x : E`. -/
theorem uniformlySmooth_exists_seq_tendsto_dual
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedSpace.IsUniformlySmooth E] (hinf : ¬ FiniteDimensional ℝ E)
    (uStar : StrongDual ℝ E) (huStar : ‖uStar‖ ≤ 1) :
    ∃ a : ℕ → E, ∀ x : E,
      Tendsto (fun n ↦ Metric.metricFunctional 0 (a n) x) atTop (𝓝 (uStar x)) := by
  have href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) :=
    NormedSpace.surjective_inclusionInDoubleDual_of_isUniformlySmooth
  obtain ⟨f, hf_norm, hf_lim⟩ := StrongDual.exists_seq_norm_one_tendsto_zero hinf href
  have ht_ex : ∀ n : ℕ, ∃ t ∈ Icc (0 : ℝ) 2, ‖uStar + t • f n‖ = 1 := by
    intro n
    let φ : ℝ → ℝ := fun t ↦ ‖uStar + t • f n‖
    have hφ_cont : ContinuousOn φ (Icc 0 2) := (by fun_prop : Continuous φ).continuousOn
    have hφ0 : φ 0 ≤ 1 := by simpa [φ] using huStar
    have hφ2 : 1 ≤ φ 2 := by
      have htri : ‖(2 : ℝ) • f n‖ - ‖-uStar‖ ≤ ‖(2 : ℝ) • f n - (-uStar)‖ :=
        norm_sub_norm_le ((2 : ℝ) • f n) (-uStar)
      rw [sub_neg_eq_add, norm_neg, add_comm, norm_smul, Real.norm_of_nonneg zero_le_two,
        hf_norm n, mul_one] at htri
      change 1 ≤ ‖uStar + (2 : ℝ) • f n‖
      linarith
    exact intermediate_value_Icc zero_le_two hφ_cont ⟨hφ0, hφ2⟩
  choose t ht_mem ht_norm using ht_ex
  have hu_ex : ∀ n : ℕ, ∃ u : E, ‖u‖ = 1 ∧ (-(uStar + t n • f n)) u = 1 := fun n ↦
    StrongDual.exists_norm_eq_one_apply_eq_one href (-(uStar + t n • f n))
      (by rw [norm_neg, ht_norm n])
  choose u hu_norm hu_apply using hu_ex
  let a : ℕ → E := fun n ↦ ((n + 1 : ℕ) : ℝ) • u n
  refine ⟨a, fun x ↦ ?_⟩
  have hdual_eq : ∀ n : ℕ, NormedSpace.dualityMap ℝ (u n) = -(uStar + t n • f n) := fun n ↦ by
    refine (NormedSpace.eq_dualityMap_of_mem_dualitySet ?_).symm
    rw [TauCeti.mem_dualitySet_iff, hu_norm n, norm_neg, ht_norm n]
    refine ⟨?_, rfl⟩
    simpa using hu_apply n
  have hdiff0 : Tendsto (fun n : ℕ ↦
      Metric.metricFunctional 0 (a n) x - (uStar x + t n * f n x)) atTop (𝓝 0) := by
    have hr_top : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    refine squeeze_zero_norm ?_ (tendsto_mul_modulusOfSmoothness_inv_zero hr_top x)
    intro n
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hrew : Metric.metricFunctional 0 (a n) x - (uStar x + t n * f n x) =
        Metric.metricFunctional 0 (((n + 1 : ℕ) : ℝ) • u n) x +
          (NormedSpace.dualityMap ℝ (u n)) x := by
      rw [hdual_eq n]
      simp only [a, neg_apply, add_apply, smul_apply, smul_eq_mul]
      ring
    rw [Real.norm_eq_abs, hrew]
    exact abs_metricFunctional_smul_add_dualityMap_le (hu_norm n) hn_pos x
  have htf0 : Tendsto (fun n : ℕ ↦ t n * f n x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa only [norm_zero, mul_zero] using
        (tendsto_const_nhds (x := (2 : ℝ))).mul (hf_lim x).norm)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ht_mem n).1]
    exact mul_le_mul_of_nonneg_right (ht_mem n).2 (abs_nonneg _)
  have hlin_lim : Tendsto (fun n : ℕ ↦ uStar x + t n * f n x) atTop (𝓝 (uStar x)) := by
    simpa only [add_zero] using tendsto_const_nhds.add htf0
  simpa only [sub_add_cancel, zero_add] using hdiff0.add hlin_lim

/-- Finite-dimensional boundary witness for uniform smoothness: on `ℝ`, `uStar = 0` has norm `≤ 1`,
yet no sequence `a : ℕ → ℝ` satisfies `Metric.metricFunctional 0 (a n) x → uStar x` for all
`x : ℝ`. -/
theorem real_not_exists_seq_tendsto_zero_dual :
    NormedSpace.IsUniformlySmooth ℝ ∧
      ‖(0 : StrongDual ℝ ℝ)‖ ≤ 1 ∧
      ¬ ∃ a : ℕ → ℝ, ∀ x : ℝ,
        Tendsto (fun n ↦ Metric.metricFunctional 0 (a n) x) atTop
          (𝓝 ((0 : StrongDual ℝ ℝ) x)) := by
  refine ⟨inferInstance, by simp, ?_⟩
  rintro ⟨a, ha⟩
  have h1 : ∀ n : ℕ, |Metric.metricFunctional 0 (a n) 1| = 1 ∨
      |Metric.metricFunctional 0 (a n) (-1)| = 1 := fun n ↦ by
    simp only [Metric.metricFunctional_apply, Real.dist_eq, zero_sub, abs_neg]
    rcases le_or_gt 1 (a n) with hge | hlt
    · left
      have hnonpos : 1 - a n ≤ 0 := by linarith
      have hnonneg : 0 ≤ a n := by linarith
      rw [abs_of_nonpos hnonpos, abs_of_nonneg hnonneg]
      have heq : -(1 - a n) - a n = -1 := by ring
      rw [heq, abs_neg, abs_one]
    · rcases le_or_gt (a n) (-1) with hle | hgt
      · right
        have hnonneg : 0 ≤ -1 - a n := by linarith
        have hnonpos : a n ≤ 0 := by linarith
        rw [abs_of_nonneg hnonneg, abs_of_nonpos hnonpos]
        have heq : -1 - a n - -a n = -1 := by ring
        rw [heq, abs_neg, abs_one]
      · rcases le_or_gt 0 (a n) with hnn | hnp
        · right
          have hnonpos : -1 - a n ≤ 0 := by linarith
          rw [abs_of_nonpos hnonpos, abs_of_nonneg hnn]
          have heq : -(-1 - a n) - a n = 1 := by ring
          rw [heq, abs_one]
        · left
          have hnonneg : 0 ≤ 1 - a n := by linarith
          rw [abs_of_nonneg hnonneg, abs_of_nonpos hnp.le]
          have heq : 1 - a n - -a n = 1 := by ring
          rw [heq, abs_one]
  have hp : ∀ᶠ n : ℕ in atTop, |Metric.metricFunctional 0 (a n) 1| < 1 := by
    have hlim := Metric.tendsto_nhds.mp (ha 1) 1 one_pos
    simpa only [zero_apply, Real.dist_eq, sub_zero] using hlim
  have hm : ∀ᶠ n : ℕ in atTop, |Metric.metricFunctional 0 (a n) (-1)| < 1 := by
    have hlim := Metric.tendsto_nhds.mp (ha (-1)) 1 one_pos
    simpa only [zero_apply, Real.dist_eq, sub_zero] using hlim
  obtain ⟨n, hn1, hn2⟩ := (hp.and hm).exists
  rcases h1 n with h_eq | h_eq <;> linarith

end UniformSmoothnessTheorem

/-! ### Propositions 4.16–4.17 (Bounded functions and continuous functions on compact spaces) -/

section FunctionSpacesZFP

private lemma eq_or_eq_of_mem_metricFunctionalSpace
    {E : Type*} [NormedAddCommGroup E]
    {uFirst uSecond : E} {t : ℝ} (huFirst : ‖uFirst‖ ≤ t) (huSecond : ‖uSecond‖ ≤ t)
    (hlower : ∀ a : E, ∀ ε > 0,
      t - ε / 2 < Metric.metricFunctional 0 a uFirst ∨
        t - ε / 2 < Metric.metricFunctional 0 a uSecond)
    {h : E → ℝ} (hh : h ∈ Metric.MetricFunctionalSpace (0 : E)) :
    h uFirst = t ∨ h uSecond = t := by
  by_cases h1 : h uFirst = t
  · exact Or.inl h1
  · by_cases h2 : h uSecond = t
    · exact Or.inr h2
    · exfalso
      let ε : ℝ := min |h uFirst - t| |h uSecond - t|
      have hε : 0 < ε := lt_min (abs_sub_pos.mpr h1) (abs_sub_pos.mpr h2)
      let U : Set (E → ℝ) :=
        {f | |f uFirst - h uFirst| < ε / 2 ∧ |f uSecond - h uSecond| < ε / 2}
      have hU_open : IsOpen U :=
        (isOpen_lt ((continuous_apply uFirst).sub continuous_const).abs continuous_const).inter
          (isOpen_lt ((continuous_apply uSecond).sub continuous_const).abs continuous_const)
      have hhU : h ∈ U := by
        simp [U, hε]
      obtain ⟨_, ⟨haFirst, haSecond⟩, ⟨a, rfl⟩⟩ :=
        _root_.mem_closure_iff.mp (Metric.mem_metricFunctionalSpace_iff.mp hh) U hU_open hhU
      have h_lt_First : Metric.metricFunctional 0 a uFirst < t - ε / 2 := by
        have hle : Metric.metricFunctional 0 a uFirst ≤ ‖uFirst‖ := by
          simpa using (le_abs_self _).trans (Metric.abs_metricFunctional_le (0 : E) a uFirst)
        have habs : ε ≤ |h uFirst - t| := min_le_left _ _
        rcases abs_cases (h uFirst - t) with ⟨_, hge⟩ | ⟨_, hlt⟩
        · linarith [(abs_lt.mp haFirst).1]
        · linarith [(abs_lt.mp haFirst).2]
      have h_lt_Second : Metric.metricFunctional 0 a uSecond < t - ε / 2 := by
        have hle : Metric.metricFunctional 0 a uSecond ≤ ‖uSecond‖ := by
          simpa using (le_abs_self _).trans (Metric.abs_metricFunctional_le (0 : E) a uSecond)
        have habs : ε ≤ |h uSecond - t| := min_le_right _ _
        rcases abs_cases (h uSecond - t) with ⟨_, hge⟩ | ⟨_, hlt⟩
        · linarith [(abs_lt.mp haSecond).1]
        · linarith [(abs_lt.mp haSecond).2]
      rcases hlower a ε hε with hlt | hlt <;> linarith

private lemma lower_of_norm_sub_lt_abs
    {E : Type*} [NormedAddCommGroup E] {uNeg uPos a : E} {t ε r : ℝ}
    (habs : ‖a‖ - ε / 2 < |r|)
    (hNeg : 0 ≤ r → t + r ≤ ‖uNeg - a‖)
    (hPos : r ≤ 0 → t - r ≤ ‖uPos - a‖) :
    t - ε / 2 < Metric.metricFunctional 0 a uNeg ∨
      t - ε / 2 < Metric.metricFunctional 0 a uPos := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr] at habs
    have hbound := hNeg hr
    left
    simp only [Metric.metricFunctional_apply, dist_eq_norm, zero_sub, norm_neg]
    linarith
  · rw [abs_of_nonpos hr] at habs
    have hbound := hPos hr
    right
    simp only [Metric.metricFunctional_apply, dist_eq_norm, zero_sub, norm_neg]
    linarith

/-- For any nonempty set `S : Type*`, the Banach space `lp (fun _ : S ↦ ℝ) ⊤` of bounded
real-valued functions equipped with the supremum norm has the zero-free property. -/
theorem boundedFunctions_hasZeroFreeProperty
    {S : Type*} [Nonempty S] :
    Metric.HasZeroFreeProperty (lp (fun _ : S ↦ ℝ) ⊤) := by
  let E := lp (fun _ : S ↦ ℝ) ⊤
  rw [Metric.hasZeroFreeProperty_iff_exists_basepoint]
  refine ⟨0, fun h hh ↦ ?_⟩
  let uNeg : E := ⟨fun _ ↦ -1, memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; norm_num⟩⟩
  let uPos : E := ⟨fun _ ↦ 1, memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; norm_num⟩⟩
  have huNeg : ‖uNeg‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun _ ↦ by simp [uNeg]
  have huPos : ‖uPos‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun _ ↦ by simp [uPos]
  have hlower : ∀ a : E, ∀ ε > 0,
      1 - ε / 2 < Metric.metricFunctional 0 a uNeg ∨
        1 - ε / 2 < Metric.metricFunctional 0 a uPos := by
    intro a ε hε
    have hsup : ‖a‖ - ε / 2 < ⨆ s : S, ‖a s‖ := by rw [← lp.norm_eq_ciSup]; linarith
    have hbdd : BddAbove (Set.range fun s : S ↦ ‖a s‖) := (lp.memℓp a).bddAbove
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hsup
    refine lower_of_norm_sub_lt_abs (by simpa [Real.norm_eq_abs] using hs) (fun has ↦ ?_)
      (fun has ↦ ?_)
    · have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero (uNeg - a) s
      change |-1 - a s| ≤ ‖uNeg - a‖ at hle
      rw [abs_of_nonpos (by linarith)] at hle; linarith
    · have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero (uPos - a) s
      change |1 - a s| ≤ ‖uPos - a‖ at hle
      rw [abs_of_nonneg (by linarith)] at hle; linarith
  rcases eq_or_eq_of_mem_metricFunctionalSpace huNeg huPos hlower hh with h1 | h2
  · exact ⟨uNeg, by rw [h1]; exact one_ne_zero⟩
  · exact ⟨uPos, by rw [h2]; exact one_ne_zero⟩

/-- For any nonempty topological space `S`, the Banach space `S →ᵇ ℝ` of bounded continuous
real-valued functions equipped with the supremum norm has the zero-free property. -/
theorem boundedContinuousFunctions_hasZeroFreeProperty
    {S : Type*} [TopologicalSpace S] [Nonempty S] :
    Metric.HasZeroFreeProperty (S →ᵇ ℝ) := by
  rw [Metric.hasZeroFreeProperty_iff_exists_basepoint]
  refine ⟨0, fun h hh ↦ ?_⟩
  let uNeg : S →ᵇ ℝ := BoundedContinuousFunction.const S (-1 : ℝ)
  let uPos : S →ᵇ ℝ := BoundedContinuousFunction.const S (1 : ℝ)
  have huNeg : ‖uNeg‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_le zero_le_one).2 fun _ ↦ by simp [uNeg]
  have huPos : ‖uPos‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_le zero_le_one).2 fun _ ↦ by simp [uPos]
  have hlower : ∀ a : S →ᵇ ℝ, ∀ ε > 0,
      1 - ε / 2 < Metric.metricFunctional 0 a uNeg ∨
        1 - ε / 2 < Metric.metricFunctional 0 a uPos := by
    intro a ε hε
    have hsup : ‖a‖ - ε / 2 < ⨆ s : S, ‖a s‖ := by
      rw [← BoundedContinuousFunction.norm_eq_iSup_norm]; linarith
    have hbdd : BddAbove (Set.range fun s : S ↦ ‖a s‖) :=
      ⟨‖a‖, by rintro _ ⟨s, rfl⟩; exact BoundedContinuousFunction.norm_coe_le_norm a s⟩
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hsup
    refine lower_of_norm_sub_lt_abs (by simpa [Real.norm_eq_abs] using hs) (fun has ↦ ?_)
      (fun has ↦ ?_)
    · have hle := BoundedContinuousFunction.norm_coe_le_norm (uNeg - a) s
      simp only [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs,
        BoundedContinuousFunction.const_apply, uNeg] at hle
      rw [abs_of_nonpos (by linarith)] at hle; linarith
    · have hle := BoundedContinuousFunction.norm_coe_le_norm (uPos - a) s
      simp only [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs,
        BoundedContinuousFunction.const_apply, uPos] at hle
      rw [abs_of_nonneg (by linarith)] at hle; linarith
  rcases eq_or_eq_of_mem_metricFunctionalSpace huNeg huPos hlower hh with h1 | h2
  · exact ⟨uNeg, by rw [h1]; exact one_ne_zero⟩
  · exact ⟨uPos, by rw [h2]; exact one_ne_zero⟩

/-- Let `K` be a nonempty compact topological space and let `u = ContinuousMap.const K (1 : ℝ)`.
Then for every `h ∈ Metric.MetricFunctionalSpace (0 : C(K, ℝ))` and every `t ≥ 0`, either
`h (t • u) = t` or `h (-t • u) = t`. -/
theorem continuousMap_compact_ray_eq
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    {h : C(K, ℝ) → ℝ} (hh : h ∈ Metric.MetricFunctionalSpace (0 : C(K, ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    let u : C(K, ℝ) := ContinuousMap.const K (1 : ℝ)
    h (t • u) = t ∨ h (-t • u) = t := by
  intro u
  have hu_norm : ‖u‖ = 1 := by simp [u]
  have huPos : ‖t • u‖ ≤ t := by
    rw [norm_smul, Real.norm_of_nonneg ht, hu_norm, mul_one]
  have huNeg : ‖-t • u‖ ≤ t := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht, hu_norm, mul_one]
  have hlower : ∀ a : C(K, ℝ), ∀ ε > 0,
      t - ε / 2 < Metric.metricFunctional 0 a (t • u) ∨
        t - ε / 2 < Metric.metricFunctional 0 a (-t • u) := by
    intro a ε hε
    have hsup : ‖a‖ - ε / 2 < ⨆ s : K, ‖a s‖ := by
      rw [← ContinuousMap.norm_eq_iSup_norm]; linarith
    have hbdd : BddAbove (Set.range fun s : K ↦ ‖a s‖) :=
      ⟨‖a‖, by rintro _ ⟨s, rfl⟩; exact ContinuousMap.norm_coe_le_norm a s⟩
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hsup
    refine (lower_of_norm_sub_lt_abs (by simpa [Real.norm_eq_abs] using hs) (fun has ↦ ?_)
      (fun has ↦ ?_)).symm
    · have hle := ContinuousMap.norm_coe_le_norm (-t • u - a) s
      simp only [ContinuousMap.coe_sub, ContinuousMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, ContinuousMap.const_apply, mul_one, Real.norm_eq_abs, u] at hle
      rw [abs_of_nonpos (by linarith)] at hle; linarith
    · have hle := ContinuousMap.norm_coe_le_norm (t • u - a) s
      simp only [ContinuousMap.coe_sub, ContinuousMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, ContinuousMap.const_apply, mul_one, Real.norm_eq_abs, u] at hle
      rw [abs_of_nonneg (by linarith)] at hle; linarith
  exact eq_or_eq_of_mem_metricFunctionalSpace huPos huNeg hlower hh

/-- For every nonempty compact topological space `K`, `C(K, ℝ)` has the zero-free property. -/
theorem continuousMap_compact_hasZeroFreeProperty
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K] :
    Metric.HasZeroFreeProperty C(K, ℝ) := by
  rw [Metric.hasZeroFreeProperty_iff_exists_basepoint]
  refine ⟨0, fun h hh ↦ ?_⟩
  let u : C(K, ℝ) := ContinuousMap.const K (1 : ℝ)
  rcases continuousMap_compact_ray_eq hh zero_le_one with h1 | h2
  · exact ⟨(1 : ℝ) • u, by rw [h1]; exact one_ne_zero⟩
  · exact ⟨-(1 : ℝ) • u, by rw [h2]; exact one_ne_zero⟩

/-- Empty-space boundary witness for continuous function spaces: when `K = Empty` (which is
compact and Hausdorff, but empty), `C(Empty, ℝ)` is a subsingleton and fails the zero-free
property. -/
theorem empty_continuousMap_not_hasZeroFreeProperty :
    ¬ Metric.HasZeroFreeProperty C(Empty, ℝ) := by
  intro hzfp
  have h0_mem : (0 : C(Empty, ℝ) → ℝ) ∈ Metric.MetricFunctionalSpace (0 : C(Empty, ℝ)) := by
    have heq : (0 : C(Empty, ℝ) → ℝ) = Metric.metricFunctional 0 (0 : C(Empty, ℝ)) := by
      ext x
      have hx0 : x = 0 := by
        ext s
        exact s.elim
      simp [hx0]
    rw [heq]
    exact Metric.metricFunctional_mem_metricFunctionalSpace 0 0
  obtain ⟨x, hx⟩ := hzfp (0 : C(Empty, ℝ)) (0 : C(Empty, ℝ) → ℝ) h0_mem
  exact hx rfl

end FunctionSpacesZFP

end Papers.arxiv_2407_04234
