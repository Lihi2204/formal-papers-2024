module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Kumar Karn and Arindam Mandal,
   "A generalization of Lipschitz mappings", arXiv:2410.10677 (v1),
   https://arxiv.org/abs/2410.10677v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2410_10677.ExtBoundedDefs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Continuous Extensively Bounded Mappings

This module formalizes the closed subspace $E_c(M, N) = C(M, N) \cap E(M, N)$ of continuous
extensively bounded mappings together with the separation counterexamples from Section 3 of
Anil Kumar Karn and Arindam Mandal, *A generalization of Lipschitz mappings*,
`arXiv:2410.10677v1` (`merge.tex`, lines 314–368).

## Main declarations

* `Papers.arxiv_2410_10677.jumpAtOne`, `Papers.arxiv_2410_10677.jumpAtOneMap`,
  `Papers.arxiv_2410_10677.not_isExtBounded_sq`: separation between $E(\mathbb{R}, \mathbb{R})$
  and $C(\mathbb{R}, \mathbb{R})$.
* `Papers.arxiv_2410_10677.ExtBoundedMap.continuousSet`,
  `Papers.arxiv_2410_10677.ExtBoundedMap.isClosed_continuousSet`,
  `Papers.arxiv_2410_10677.ExtBoundedMap.continuousSubmodule`,
  `Papers.arxiv_2410_10677.ExtBoundedContMap`: closedness and completeness of $E_c(M, N)$ in
  $(E(M, N), d_e)$.
* `Papers.arxiv_2410_10677.ExtBoundedContMap.mulSin`,
  `Papers.arxiv_2410_10677.ExtBoundedContMap.mulSinContMap`,
  `Papers.arxiv_2410_10677.ExtBoundedContMap.invOneAddSq`: incomparability between
  $E_c(\mathbb{R}, \mathbb{R})$ and uniformly continuous functions on $\mathbb{R}$.

## Source correspondence

* Example 3.4 (`merge.tex`, lines 314–327) — `isExtBounded_and_not_continuous_jumpAtOne`,
  `norm_jumpAtOneMap`, `continuous_sq_and_not_isExtBounded`.
* Proposition 3.5 (`merge.tex`, lines 330–362) — `ExtBoundedMap.isClosed_continuousSet`,
  `ExtBoundedMap.continuousSubmodule`, `ExtBoundedMap.isClosed_continuousSubmodule`,
  `ExtBoundedMap.instCompleteSpaceContinuousSubmodule`, `ExtBoundedContMap.instCompleteSpace`.
* Example 3.6 (`merge.tex`, lines 363–368) — `ExtBoundedContMap.norm_toExtBoundedMap_mulSinContMap`,
  `ExtBoundedContMap.tendsto_mulSin_two_pi_nat`, `ExtBoundedContMap.not_uniformContinuous_mulSin`,
  `ExtBoundedContMap.not_isLipschitz_mulSin`, `ExtBoundedContMap.not_forall_uniformContinuous`,
  `ExtBoundedContMap.uniformContinuous_and_not_isExtBounded_invOneAddSq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_10677

open Filter Metric Set
open scoped NNReal Topology

universe u v

section SeparationContinuous

/-- Benchmark function `g : ℝ → ℝ` equal to `2` at `x = 1` and `x` elsewhere, separating
$E(\mathbb{R}, \mathbb{R})$ from $C(\mathbb{R}, \mathbb{R})$. -/
noncomputable def jumpAtOne (x : ℝ) : ℝ := if x = 1 then 2 else x

/-- Explicit unfolding of `jumpAtOne`. -/
lemma jumpAtOne_def (x : ℝ) : jumpAtOne x = if x = 1 then 2 else x := rfl

@[simp] lemma jumpAtOne_one : jumpAtOne 1 = 2 := by simp [jumpAtOne]
lemma jumpAtOne_of_ne {x : ℝ} (hx : x ≠ 1) : jumpAtOne x = x := by simp [jumpAtOne, hx]

/-- `jumpAtOne` is extensively bounded on `(ℝ, 0)` into `(ℝ, 0)`. -/
theorem isExtBounded_jumpAtOne : IsExtBounded (0 : ℝ) (0 : ℝ) jumpAtOne := by
  refine ⟨2, by norm_num, fun x ↦ ?_⟩
  by_cases hx : x = 1
  · subst hx; norm_num [jumpAtOne]
  · simp only [jumpAtOne_of_ne hx, Real.dist_eq, sub_zero]; linarith [abs_nonneg x]

/-- `jumpAtOne` is discontinuous on `ℝ`. -/
theorem not_continuous_jumpAtOne : ¬ Continuous jumpAtOne := by
  intro hc
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hc.continuousAt (1 / 2) (by norm_num)
  let x : ℝ := 1 + min (δ / 2) (1 / 2)
  have hmin_pos : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ0) (by norm_num)
  have hx_ne : x ≠ 1 := by linarith
  have hx_dist : dist x 1 < δ := by
    rw [Real.dist_eq, show x - 1 = min (δ / 2) (1 / 2) by ring, abs_of_pos hmin_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ0)
  have hval := hδ hx_dist
  rw [jumpAtOne_of_ne hx_ne, jumpAtOne_one, Real.dist_eq, abs_lt] at hval
  linarith [min_le_right (δ / 2) (1 / 2)]

/-- `jumpAtOne` belongs to $E(\mathbb{R}, \mathbb{R}) \setminus C(\mathbb{R}, \mathbb{R})$. -/
theorem isExtBounded_and_not_continuous_jumpAtOne :
    IsExtBounded (0 : ℝ) (0 : ℝ) jumpAtOne ∧ ¬ Continuous jumpAtOne :=
  ⟨isExtBounded_jumpAtOne, not_continuous_jumpAtOne⟩

/-- Bundled element of `ExtBoundedMap ℝ 0 ℝ 0` corresponding to `jumpAtOne`. -/
noncomputable def jumpAtOneMap : ExtBoundedMap ℝ (0 : ℝ) ℝ (0 : ℝ) :=
  ⟨jumpAtOne, isExtBounded_jumpAtOne⟩

@[simp] lemma jumpAtOneMap_apply (x : ℝ) : jumpAtOneMap x = jumpAtOne x := rfl

/-- Exact extensively bounded norm evaluation `‖jumpAtOneMap‖ = 2`. -/
@[simp] theorem norm_jumpAtOneMap : ‖jumpAtOneMap‖ = 2 := by
  refine le_antisymm ((ExtBoundedMap.norm_le_iff_mul_norm (by norm_num)).mpr fun x ↦ ?_) ?_
  · by_cases hx : x = 1
    · subst hx; norm_num [jumpAtOneMap, jumpAtOne]
    · simp only [jumpAtOneMap_apply, jumpAtOne_of_ne hx, Real.norm_eq_abs]; linarith [abs_nonneg x]
  · have h1 := jumpAtOneMap.norm_apply_le_mul_norm 1
    norm_num [jumpAtOneMap, jumpAtOne] at h1; exact h1

/-- The squaring map `x ↦ x ^ 2` on `ℝ` is not extensively bounded at `0`. -/
theorem not_isExtBounded_sq : ¬ IsExtBounded (0 : ℝ) (0 : ℝ) (fun x : ℝ ↦ x ^ 2) := by
  rintro ⟨k, hk0, hk⟩
  have h := hk (k + 1)
  have hpos : 0 < k + 1 := by linarith
  have hsq : 0 ≤ (k + 1) ^ 2 := by positivity
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg hsq, abs_of_pos hpos] at h
  nlinarith

/-- The squaring map `x ↦ x ^ 2` belongs to
$C(\mathbb{R}, \mathbb{R}) \setminus E(\mathbb{R}, \mathbb{R})$. -/
theorem continuous_sq_and_not_isExtBounded :
    Continuous (fun x : ℝ ↦ x ^ 2) ∧ ¬ IsExtBounded (0 : ℝ) (0 : ℝ) (fun x : ℝ ↦ x ^ 2) :=
  ⟨continuous_pow 2, not_isExtBounded_sq⟩

end SeparationContinuous

namespace ExtBoundedMap

section ContinuousSubspace

/-- The subset $E_c(M, N) = C(M, N) \cap E(M, N)$ of continuous maps inside
`ExtBoundedMap M o_M N o_N`. -/
def continuousSet (M : Type u) [MetricSpace M] (o_M : M)
    (N : Type v) [MetricSpace N] (o_N : N) : Set (ExtBoundedMap M o_M N o_N) :=
  { f : ExtBoundedMap M o_M N o_N | Continuous (f : M → N) }

/-- Explicit unfolding of `ExtBoundedMap.continuousSet`. -/
lemma continuousSet_def (M : Type u) [MetricSpace M] (o_M : M)
    (N : Type v) [MetricSpace N] (o_N : N) :
    continuousSet M o_M N o_N = { f : ExtBoundedMap M o_M N o_N | Continuous (f : M → N) } := rfl

@[simp, grind =] lemma mem_continuousSet_iff {M : Type u} [MetricSpace M] {o_M : M}
    {N : Type v} [MetricSpace N] {o_N : N} {f : ExtBoundedMap M o_M N o_N} :
    f ∈ continuousSet M o_M N o_N ↔ Continuous (f : M → N) := Iff.rfl

/-- The subset $E_c(M, N)$ of continuous extensively bounded maps is closed in
`(ExtBoundedMap M o_M N o_N, d_e)`. -/
theorem isClosed_continuousSet {M : Type u} [MetricSpace M] {o_M : M}
    {N : Type v} [MetricSpace N] {o_N : N} : IsClosed (continuousSet M o_M N o_N) := by
  rw [← closure_subset_iff_isClosed]
  intro f hf
  rw [mem_continuousSet_iff, continuous_iff_continuousAt]
  intro x₀; rw [Metric.continuousAt_iff]; intro ε hε
  by_cases hx₀ : x₀ = o_M
  · -- Step I: Continuity at `o_M`.
    rw [hx₀]
    obtain ⟨g, hg_cont, hfg⟩ := Metric.mem_closure_iff.mp hf ε hε
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (ε / 2) (half_pos hε)
    refine ⟨min δ (1 / 2), lt_min hδ0 (by norm_num), fun {x} hx ↦ ?_⟩
    have hx_δ : dist x o_M < δ := lt_of_lt_of_le hx (min_le_left _ _)
    have hx_half : dist x o_M < 1 / 2 := lt_of_lt_of_le hx (min_le_right _ _)
    calc dist (f x) (f o_M)
      _ ≤ dist (f x) (g x) + dist (g x) (f o_M) := dist_triangle _ _ _
      _ = dist (f x) (g x) + dist (g x) (g o_M) := by rw [f.map_basepoint, g.map_basepoint]
      _ ≤ dist f g * dist x o_M + dist (g x) (g o_M) := add_le_add (dist_apply_le f g x) le_rfl
      _ ≤ ε * dist x o_M + dist (g x) (g o_M) :=
        add_le_add (mul_le_mul_of_nonneg_right hfg.le dist_nonneg) le_rfl
      _ < ε * (1 / 2) + ε / 2 := add_lt_add (mul_lt_mul_of_pos_left hx_half hε) (hδ hx_δ)
      _ = ε := by ring
  · -- Step II: Continuity at `x₀ ≠ o_M`.
    have hd₀ : 0 < dist x₀ o_M := dist_pos.mpr hx₀
    have hη : 0 < ε / (4 * dist x₀ o_M) := div_pos hε (by positivity)
    obtain ⟨g, hg_cont, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / (4 * dist x₀ o_M)) hη
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (ε / 4) (by positivity)
    refine ⟨min (dist x₀ o_M) δ, lt_min hd₀ hδ0, fun {x} hx ↦ ?_⟩
    have hx_d₀ : dist x x₀ < dist x₀ o_M := lt_of_lt_of_le hx (min_le_left _ _)
    have hx_δ : dist x x₀ < δ := lt_of_lt_of_le hx (min_le_right _ _)
    have hx_bound : dist x o_M ≤ 2 * dist x₀ o_M := by linarith [dist_triangle x x₀ o_M]
    have h1 : dist (f x) (g x) ≤ ε / 2 := by
      calc dist (f x) (g x)
        _ ≤ dist f g * dist x o_M := dist_apply_le f g x
        _ ≤ (ε / (4 * dist x₀ o_M)) * (2 * dist x₀ o_M) :=
          mul_le_mul hfg.le hx_bound dist_nonneg hη.le
        _ = ε / 2 := by field_simp [hd₀.ne']; ring
    have h3 : dist (g x₀) (f x₀) ≤ ε / 4 := by
      rw [dist_comm]
      calc dist (f x₀) (g x₀)
        _ ≤ dist f g * dist x₀ o_M := dist_apply_le f g x₀
        _ ≤ (ε / (4 * dist x₀ o_M)) * dist x₀ o_M := mul_le_mul_of_nonneg_right hfg.le hd₀.le
        _ = ε / 4 := by field_simp [hd₀.ne']
    linarith [dist_triangle4 (f x) (g x) (g x₀) (f x₀), hδ hx_δ]

/-- The closed linear subspace $E_c(M, Y) = C(M, Y) \cap E(M, Y)$ of `ExtBoundedMap M o_M Y 0`. -/
def continuousSubmodule (M : Type u) [MetricSpace M] (o_M : M)
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Submodule ℝ (ExtBoundedMap M o_M Y (0 : Y)) where
  carrier := continuousSet M o_M Y 0
  zero_mem' := continuous_const
  add_mem' hf hg := hf.add hg
  smul_mem' _ {_} hf := continuous_const.smul hf

@[simp, grind =] lemma mem_continuousSubmodule_iff {M : Type u} [MetricSpace M] {o_M : M}
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ExtBoundedMap M o_M Y (0 : Y)} :
    f ∈ continuousSubmodule M o_M Y ↔ Continuous (f : M → Y) := Iff.rfl

@[simp] lemma coe_continuousSubmodule (M : Type u) [MetricSpace M] (o_M : M)
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    (continuousSubmodule M o_M Y : Set (ExtBoundedMap M o_M Y (0 : Y))) =
      continuousSet M o_M Y 0 := rfl

/-- `ExtBoundedMap.continuousSubmodule M o_M Y` is norm-closed in `ExtBoundedMap M o_M Y 0`. -/
theorem isClosed_continuousSubmodule {M : Type u} [MetricSpace M] {o_M : M}
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    IsClosed (continuousSubmodule M o_M Y : Set (ExtBoundedMap M o_M Y (0 : Y))) :=
  isClosed_continuousSet

/-- When `Y` is a Banach space, `ExtBoundedMap.continuousSubmodule M o_M Y` is complete. -/
instance instCompleteSpaceContinuousSubmodule {M : Type u} [MetricSpace M] {o_M : M}
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    CompleteSpace (continuousSubmodule M o_M Y) :=
  isClosed_continuousSubmodule.completeSpace_coe

end ContinuousSubspace

end ExtBoundedMap

/-- Bundled space $E_c(M, N) = C(M, N) \cap E(M, N)$ of continuous extensively bounded mappings
between pointed metric spaces `(M, o_M)` and `(N, o_N)`. -/
structure ExtBoundedContMap (M : Type u) [MetricSpace M] (o_M : M)
    (N : Type v) [MetricSpace N] (o_N : N) where
  /-- Underlying extensively bounded mapping. -/
  toExtBoundedMap : ExtBoundedMap M o_M N o_N
  /-- Continuity of the underlying mapping. -/
  continuous : Continuous (toExtBoundedMap : M → N)

namespace ExtBoundedContMap

section Metric

variable {M : Type u} [MetricSpace M] {o_M : M} {N : Type v} [MetricSpace N] {o_N : N}

/-- Injectivity of the forgetful map `toExtBoundedMap`. -/
theorem toExtBoundedMap_injective :
    Function.Injective
      (toExtBoundedMap : ExtBoundedContMap M o_M N o_N → ExtBoundedMap M o_M N o_N)
  | ⟨_, _⟩, ⟨_, _⟩, h => by subst h; rfl

/-- `FunLike` coercion sending `f : ExtBoundedContMap M o_M N o_N` to `M → N`. -/
instance instFunLike : FunLike (ExtBoundedContMap M o_M N o_N) M N where
  coe f := f.toExtBoundedMap
  coe_injective _ _ h := toExtBoundedMap_injective (ExtBoundedMap.ext (congrFun h))

@[simp] lemma coe_toExtBoundedMap (f : ExtBoundedContMap M o_M N o_N) :
    ((f.toExtBoundedMap : ExtBoundedMap M o_M N o_N) : M → N) = f := rfl
@[simp] lemma toExtBoundedMap_apply (f : ExtBoundedContMap M o_M N o_N) (x : M) :
    f.toExtBoundedMap x = f x := rfl
@[simp, grind =] lemma coe_mk (f : ExtBoundedMap M o_M N o_N) (hc : Continuous (f : M → N)) :
    ((⟨f, hc⟩ : ExtBoundedContMap M o_M N o_N) : M → N) = f := rfl
@[simp, grind =] lemma mk_apply (f : ExtBoundedMap M o_M N o_N) (hc : Continuous (f : M → N))
    (x : M) : (⟨f, hc⟩ : ExtBoundedContMap M o_M N o_N) x = f x := rfl

/-- Two continuous extensively bounded maps are equal if and only if they agree pointwise. -/
@[ext, grind ext]
theorem ext {f g : ExtBoundedContMap M o_M N o_N} (h : ∀ x : M, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Every `f : ExtBoundedContMap M o_M N o_N` maps `o_M` to `o_N`. -/
@[simp] theorem map_basepoint (f : ExtBoundedContMap M o_M N o_N) : f o_M = o_N :=
  f.toExtBoundedMap.map_basepoint

/-- Metric space structure on `ExtBoundedContMap M o_M N o_N` induced from
`ExtBoundedMap M o_M N o_N`. -/
noncomputable instance instMetricSpace : MetricSpace (ExtBoundedContMap M o_M N o_N) :=
  MetricSpace.induced toExtBoundedMap toExtBoundedMap_injective inferInstance

/-- Explicit unfolding of `dist` on `ExtBoundedContMap M o_M N o_N`. -/
lemma dist_def (f g : ExtBoundedContMap M o_M N o_N) :
    dist f g = dist f.toExtBoundedMap g.toExtBoundedMap := rfl

/-- The inclusion `toExtBoundedMap` is an isometry into `ExtBoundedMap M o_M N o_N`. -/
theorem isometry_toExtBoundedMap :
    Isometry (toExtBoundedMap : ExtBoundedContMap M o_M N o_N → ExtBoundedMap M o_M N o_N) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- The range of `toExtBoundedMap` is `ExtBoundedMap.continuousSet M o_M N o_N`. -/
@[simp] theorem range_toExtBoundedMap :
    Set.range (toExtBoundedMap : ExtBoundedContMap M o_M N o_N → ExtBoundedMap M o_M N o_N) =
      ExtBoundedMap.continuousSet M o_M N o_N := by
  ext f; exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.continuous, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩

/-- When `N` is complete, `ExtBoundedContMap M o_M N o_N` is a complete metric space. -/
instance instCompleteSpace [CompleteSpace N] : CompleteSpace (ExtBoundedContMap M o_M N o_N) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_ext : CauchySeq (fun n ↦ (u n).toExtBoundedMap) :=
    isometry_toExtBoundedMap.uniformContinuous.comp_cauchySeq hu
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hu_ext
  have hg_cont : g ∈ ExtBoundedMap.continuousSet M o_M N o_N :=
    ExtBoundedMap.isClosed_continuousSet.mem_of_tendsto hg
      (Eventually.of_forall fun n ↦ (u n).continuous)
  exact ⟨⟨g, hg_cont⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ Metric.tendsto_atTop.mp hg ε hε⟩

end Metric

section SeparationUniformContinuous

/-- Benchmark function `x ↦ x * sin x` on `ℝ`, belonging to
$E_c(\mathbb{R}, \mathbb{R}) \setminus \mathrm{Lip}_0(\mathbb{R}, \mathbb{R})$. -/
noncomputable def mulSin (x : ℝ) : ℝ := x * Real.sin x

/-- Explicit unfolding of `ExtBoundedContMap.mulSin`. -/
lemma mulSin_def (x : ℝ) : mulSin x = x * Real.sin x := rfl

/-- `mulSin` is extensively bounded on `(ℝ, 0)` into `(ℝ, 0)`. -/
theorem isExtBounded_mulSin : IsExtBounded (0 : ℝ) (0 : ℝ) mulSin := by
  refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
  simp only [mulSin, Real.dist_eq, sub_zero, abs_mul, one_mul]
  exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one x)

/-- `mulSin` is continuous on `ℝ`. -/
theorem continuous_mulSin : Continuous mulSin := continuous_id.mul Real.continuous_sin

/-- Bundled witness `mulSinContMap : ExtBoundedContMap ℝ 0 ℝ 0` for `x ↦ x * sin x`. -/
noncomputable def mulSinContMap : ExtBoundedContMap ℝ (0 : ℝ) ℝ (0 : ℝ) :=
  ⟨⟨mulSin, isExtBounded_mulSin⟩, continuous_mulSin⟩

@[simp] lemma coe_mulSinContMap : (mulSinContMap : ℝ → ℝ) = mulSin := rfl
@[simp] lemma mulSinContMap_apply (x : ℝ) : mulSinContMap x = mulSin x := rfl

/-- Exact extensively bounded norm evaluation `‖mulSinContMap.toExtBoundedMap‖ = 1`. -/
@[simp] theorem norm_toExtBoundedMap_mulSinContMap : ‖mulSinContMap.toExtBoundedMap‖ = 1 := by
  refine le_antisymm ((ExtBoundedMap.norm_le_iff_mul_norm zero_le_one).mpr fun x ↦ ?_) ?_
  · simp only [toExtBoundedMap_apply, mulSinContMap_apply, mulSin, Real.norm_eq_abs, abs_mul,
      one_mul]
    exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one x)
  · have hpos : 0 < dist (Real.pi / 2) (0 : ℝ) := by
      rw [Real.dist_eq, sub_zero, abs_of_pos Real.pi_div_two_pos]; exact Real.pi_div_two_pos
    refine ExtBoundedMap.le_norm_of_mul_dist_le mulSinContMap.toExtBoundedMap hpos ?_
    simp [mulSinContMap, mulSin]

/-- Along $x_n = 2n\pi$, the increments `mulSin (2 * n * π + 1 / n) - mulSin (2 * n * π)` converge
to `2 * π` as `n → ∞`. -/
theorem tendsto_mulSin_two_pi_nat :
    Filter.Tendsto
      (fun n : ℕ ↦ mulSin (2 * (n : ℝ) * Real.pi + 1 / (n : ℝ)) - mulSin (2 * (n : ℝ) * Real.pi))
      Filter.atTop (𝓝 (2 * Real.pi)) := by
  let t : ℕ → ℝ := fun n ↦ 1 / (n : ℝ)
  have ht0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have ht_ne : ∀ᶠ n : ℕ in atTop, t n ≠ 0 := eventually_atTop.mpr ⟨1, fun n hn ↦
    one_div_ne_zero (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n).ne'⟩
  have hsin_div : Tendsto (fun n ↦ Real.sin (t n) / t n) atTop (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨ht0, ht_ne⟩)
  have htsin : Tendsto (fun n ↦ t n * Real.sin (t n)) atTop (𝓝 0) := by
    simpa using ht0.mul (Real.continuous_sin.continuousAt.tendsto.comp ht0)
  have hcomb : Tendsto (fun n ↦ 2 * Real.pi * (Real.sin (t n) / t n) + t n * Real.sin (t n))
      atTop (𝓝 (2 * Real.pi)) := by
    simpa using (hsin_div.const_mul (2 * Real.pi)).add htsin
  refine hcomb.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin_base : Real.sin (2 * (n : ℝ) * Real.pi) = 0 := by
    rw [show 2 * (n : ℝ) * Real.pi = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
  have hsin_shift : Real.sin (2 * (n : ℝ) * Real.pi + t n) = Real.sin (t n) := by
    rw [show 2 * (n : ℝ) * Real.pi + t n = t n + (n : ℝ) * (2 * Real.pi) by ring]
    exact Real.sin_add_nat_mul_two_pi (t n) n
  simp only [mulSin, hsin_base, mul_zero, sub_zero, hsin_shift, t]
  field_simp [hn_ne]

/-- `mulSin` is not uniformly continuous on `ℝ`. -/
theorem not_uniformContinuous_mulSin : ¬ UniformContinuous mulSin := by
  intro hu
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuous_iff.mp hu Real.pi Real.pi_pos
  have hsmall : ∀ᶠ n : ℕ in atTop,
      dist (2 * (n : ℝ) * Real.pi + 1 / (n : ℝ)) (2 * (n : ℝ) * Real.pi) < δ := by
    filter_upwards [(tendsto_order.mp tendsto_one_div_atTop_nhds_zero_nat).2 δ hδ0,
      eventually_ge_atTop 1] with n hn _
    have hn_pos : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    simpa [Real.dist_eq, abs_of_nonneg hn_pos] using hn
  have hbig : ∀ᶠ n : ℕ in atTop,
      Real.pi < mulSin (2 * (n : ℝ) * Real.pi + 1 / (n : ℝ)) - mulSin (2 * (n : ℝ) * Real.pi) :=
    (tendsto_order.mp tendsto_mulSin_two_pi_nat).1 Real.pi (by linarith [Real.pi_pos])
  obtain ⟨n, hsmall_n, hbig_n⟩ := (hsmall.and hbig).exists
  have hlt := hδ hsmall_n
  rw [Real.dist_eq] at hlt
  linarith [le_abs_self (mulSin (2 * (n : ℝ) * Real.pi + 1 / (n : ℝ)) -
    mulSin (2 * (n : ℝ) * Real.pi))]

/-- `mulSin` is not globally Lipschitz on `ℝ`. -/
theorem not_isLipschitz_mulSin : ¬ IsLipschitz mulSin :=
  fun h ↦ not_uniformContinuous_mulSin h.uniformContinuous

/-- Not every map in `ExtBoundedContMap ℝ 0 ℝ 0` is uniformly continuous. -/
theorem not_forall_uniformContinuous :
    ¬ (∀ f : ExtBoundedContMap ℝ (0 : ℝ) ℝ (0 : ℝ), UniformContinuous (f : ℝ → ℝ)) :=
  fun h ↦ not_uniformContinuous_mulSin (h mulSinContMap)

/-- Benchmark function `x ↦ 1 / (1 + x ^ 2)` on `ℝ`, which is uniformly continuous but not
extensively bounded at `0`. -/
noncomputable def invOneAddSq (x : ℝ) : ℝ := 1 / (1 + x ^ 2)

/-- Explicit unfolding of `ExtBoundedContMap.invOneAddSq`. -/
lemma invOneAddSq_def (x : ℝ) : invOneAddSq x = 1 / (1 + x ^ 2) := rfl

/-- `invOneAddSq` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_invOneAddSq : LipschitzWith 1 invOneAddSq := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, invOneAddSq]
  have hx : 0 < 1 + x ^ 2 := by positivity
  have hy : 0 < 1 + y ^ 2 := by positivity
  have hxy : 0 < (1 + x ^ 2) * (1 + y ^ 2) := mul_pos hx hy
  have hdiff : 1 / (1 + x ^ 2) - 1 / (1 + y ^ 2) =
      (y - x) * (x + y) / ((1 + x ^ 2) * (1 + y ^ 2)) := by field_simp [hx.ne', hy.ne']; ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos hxy, div_le_iff₀ hxy, abs_sub_comm y x]
  have hsum : |x + y| ≤ (1 + x ^ 2) * (1 + y ^ 2) := by
    nlinarith [abs_add_le x y, sq_abs x, sq_abs y, sq_nonneg (|x| - 1 / 2),
      sq_nonneg (|y| - 1 / 2), sq_nonneg (|x| * |y|)]
  exact mul_le_mul_of_nonneg_left hsum (abs_nonneg (x - y))

/-- `invOneAddSq` is uniformly continuous on `ℝ`. -/
theorem uniformContinuous_invOneAddSq : UniformContinuous invOneAddSq :=
  lipschitzWith_invOneAddSq.uniformContinuous

/-- `invOneAddSq` is not extensively bounded at `0` because `invOneAddSq 0 = 1 ≠ 0`. -/
theorem not_isExtBounded_invOneAddSq : ¬ IsExtBounded (0 : ℝ) (0 : ℝ) invOneAddSq := by
  intro hf; have h0 := hf.map_basepoint; norm_num [invOneAddSq] at h0

/-- `invOneAddSq` is uniformly continuous on `ℝ` yet not extensively bounded at `0`. -/
theorem uniformContinuous_and_not_isExtBounded_invOneAddSq :
    UniformContinuous invOneAddSq ∧ ¬ IsExtBounded (0 : ℝ) (0 : ℝ) invOneAddSq :=
  ⟨uniformContinuous_invOneAddSq, not_isExtBounded_invOneAddSq⟩

end SeparationUniformContinuous

end ExtBoundedContMap

end Papers.arxiv_2410_10677
