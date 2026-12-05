module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Luis Acosta Babb, "Exploring Convexity
   in Normed Spaces", arXiv:2405.13463, https://arxiv.org/abs/2405.13463. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2405_13463.Convexity
public import Papers.arxiv_2405_13463.DualityAndRiesz
public import Papers.arxiv_2405_13463.LpConvexity

import PaperLib.MeasureTheory.Function.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

/-!
# Hahn–Banach Extensions and Uniqueness

This module formalizes Proposition 12 through Example 16 from Section 2 of Ryan L. Acosta Babb,
*Exploring Convexity in Normed Spaces* (`arXiv:2405.13463v1`).

## Main declarations

* `Papers.«arxiv-2405.13463».hahnBanach_extension`: Proposition 12 (Hahn–Banach extension theorem).
* `Papers.«arxiv-2405.13463».spanSingletonNorming_exists_extension`,
  `Papers.«arxiv-2405.13463».exists_norming_functional`: Example 13 (1D span construction and
  existence of norming functionals).
* `Papers.«arxiv-2405.13463».unique_hahnBanach_extension_of_strictConvex_dual`: Theorem 14
  (uniqueness of Hahn–Banach extensions when the dual space is strictly convex).
* `Papers.«arxiv-2405.13463».strictConvexSpace_strongDual_lp`,
  `Papers.«arxiv-2405.13463».unique_hahnBanach_extension_lp`,
  `Papers.«arxiv-2405.13463».strictConvexSpace_strongDual_measureTheoryLp`,
  `Papers.«arxiv-2405.13463».unique_hahnBanach_extension_measureTheoryLp`: Corollary 15
  (uniqueness of Hahn–Banach extensions in `ℓ^p` and `L^p(μ)` for `1 < p < ∞`).
* `Papers.«arxiv-2405.13463».ellOneSecondCoordSubmodule`,
  `Papers.«arxiv-2405.13463».ellOne_nonunique_hahnBanach_extension`: Example 16 (non-uniqueness of
  Hahn–Banach extensions in `ℓ¹`).

## Source correspondence

* Proposition 12 (`\label{prop:HBext}`, L345–354): `hahnBanach_extension`.
* Example 13 (`\label{ex:ext}`, L360–373): `spanSingletonNorming_exists_extension`,
  `exists_norming_functional`.
* Theorem 14 (`exploring_convexity.tex`, L378–392):
  `unique_hahnBanach_extension_of_strictConvex_dual`.
* Corollary 15 (`exploring_convexity.tex`, L394–396): `strictConvexSpace_strongDual_lp`,
  `unique_hahnBanach_extension_lp`, `strictConvexSpace_strongDual_measureTheoryLp`,
  `unique_hahnBanach_extension_measureTheoryLp`.
* Example 16 (`exploring_convexity.tex`, L401–416): `ellOneSecondCoordSubmodule`,
  `ellOne_nonunique_hahnBanach_extension`.
-/

public section

namespace Papers.arxiv_2405_13463

open Filter MeasureTheory Metric Set
open scoped ENNReal lp Topology

section HahnBanach

/-- **Proposition 12 (Hahn–Banach extension theorem).** Any bounded linear functional `f` on a
subspace `U ⊆ X` extends to `g : StrongDual 𝕜 X` with `g|_U = f` and `‖g‖ = ‖f‖`. -/
theorem hahnBanach_extension {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] (U : Subspace 𝕜 X) (f : StrongDual 𝕜 U) :
    ∃ g : StrongDual 𝕜 X, (∀ u : U, g u = f u) ∧ ‖g‖ = ‖f‖ :=
  exists_extension_norm_eq U f

/-- **Example 13 (1D span construction).** For any nonzero `x : X`, defining `f (α • x) := α * ‖x‖`
on the 1-dimensional subspace `Submodule.span 𝕜 {x}` yields a bounded linear functional of norm `1`
satisfying `f x = ‖x‖`, which extends by Hahn–Banach to `g : StrongDual 𝕜 X` with `‖g‖ = 1` and
`g x = ‖x‖`. -/
theorem spanSingletonNorming_exists_extension {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {x : X} (hx : x ≠ 0) :
    ∃ (f : StrongDual 𝕜 (Submodule.span 𝕜 ({x} : Set X))) (g : StrongDual 𝕜 X),
      (∀ α : 𝕜, f ⟨α • x, Submodule.smul_mem _ α
        (Submodule.subset_span (Set.mem_singleton x))⟩ = α * ‖x‖) ∧
      ‖f‖ = 1 ∧ (∀ u : Submodule.span 𝕜 ({x} : Set X), g u = f u) ∧ ‖g‖ = 1 ∧ g x = ‖x‖ := by
  let U : Subspace 𝕜 X := Submodule.span 𝕜 ({x} : Set X)
  have hhomothety := LinearEquiv.toSpanNonzeroSingleton_homothety 𝕜 x hx
  let coord : U →L[𝕜] 𝕜 := (ContinuousLinearEquiv.ofHomothety _ _ (norm_pos_iff.2 hx)
    hhomothety).symm
  let f : StrongDual 𝕜 U := (‖x‖ : 𝕜) • coord
  have hf_apply (α : 𝕜) :
      f ⟨α • x, Submodule.smul_mem _ α (Submodule.subset_span (Set.mem_singleton x))⟩ =
        α * ‖x‖ := by
    have hsmul :
        (⟨α • x, Submodule.smul_mem _ α (Submodule.subset_span (Set.mem_singleton x))⟩ : U) =
          α • ⟨x, Submodule.subset_span (Set.mem_singleton x)⟩ := by
      ext; rfl
    have hcoord1 : coord ⟨x, Submodule.subset_span (Set.mem_singleton x)⟩ = 1 :=
      LinearEquiv.coord_self 𝕜 X x hx
    rw [hsmul, map_smul, smul_apply, hcoord1, smul_eq_mul, smul_eq_mul, mul_one]
  have hf_norm : ‖f‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine f.opNorm_le_bound zero_le_one fun u ↦ ?_
      rw [one_mul]
      obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.1 u.2
      have hmem : α • x ∈ U := hα ▸ u.2
      have hu : u = ⟨α • x, hmem⟩ := Subtype.ext hα.symm
      rw [hu]
      have hval : f ⟨α • x, hmem⟩ = α * ‖x‖ := hf_apply α
      change ‖f ⟨α • x, hmem⟩‖ ≤ ‖(⟨α • x, hmem⟩ : U)‖
      rw [hval, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x)]
      exact (norm_smul α x).symm.le
    · have hunit : ‖((‖x‖⁻¹ : 𝕜) •
          (⟨x, Submodule.subset_span (Set.mem_singleton x)⟩ : U))‖ = 1 := by
        change ‖(‖x‖⁻¹ : 𝕜) • x‖ = 1
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
      have hval : f ⟨(‖x‖⁻¹ : 𝕜) • x, Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_singleton x))⟩ = 1 := by
        rw [hf_apply]
        exact_mod_cast inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)
      have hle := f.le_opNorm
        ((‖x‖⁻¹ : 𝕜) • (⟨x, Submodule.subset_span (Set.mem_singleton x)⟩ : U))
      change ‖f ⟨(‖x‖⁻¹ : 𝕜) • x, _⟩‖ ≤ ‖f‖ * _ at hle
      rw [hunit, hval, norm_one, mul_one] at hle
      exact hle
  obtain ⟨g, hg_ext, hg_norm⟩ := hahnBanach_extension U f
  have hgx : g x = ‖x‖ := by
    have h1 := hg_ext ⟨x, Submodule.subset_span (Set.mem_singleton x)⟩
    have hx1 :
        (⟨x, Submodule.subset_span (Set.mem_singleton x)⟩ : U) =
          ⟨(1 : 𝕜) • x, Submodule.smul_mem _ 1
            (Submodule.subset_span (Set.mem_singleton x))⟩ := by
      ext; simp
    have h2 := hf_apply 1
    rw [hx1] at h1
    simpa using h1.trans h2
  exact ⟨f, g, hf_apply, hf_norm, hg_ext, hg_norm.trans hf_norm, hgx⟩

/-- Variant of Example 13 valid for every `x : X`: there exists `g : StrongDual 𝕜 X` with
`‖g‖ ≤ 1` and `g x = ‖x‖` (with `‖g‖ = 1` whenever `x ≠ 0`). -/
theorem exists_norming_functional {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (x : X) :
    ∃ g : StrongDual 𝕜 X, ‖g‖ ≤ 1 ∧ (x ≠ 0 → ‖g‖ = 1) ∧ g x = ‖x‖ := by
  by_cases hx : x = 0
  · subst hx
    exact ⟨0, by simp, fun h ↦ absurd rfl h, by simp⟩
  · obtain ⟨_, g, _, _, _, hg_norm, hgx⟩ := spanSingletonNorming_exists_extension (𝕜 := 𝕜) hx
    exact ⟨g, hg_norm.le, fun _ ↦ hg_norm, hgx⟩

/-- **Theorem 14 (Uniqueness of Hahn–Banach extensions).** Let `X` be a Banach space whose dual
`StrongDual 𝕜 X` is strictly convex as a real normed space. Then every bounded linear functional
`f` on a subspace `U ⊆ X` admits a unique Hahn–Banach extension in `StrongDual 𝕜 X`. -/
theorem unique_hahnBanach_extension_of_strictConvex_dual {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (U : Subspace 𝕜 X)
    [StrictConvexSpace ℝ (StrongDual 𝕜 X)] (f : StrongDual 𝕜 U) :
    ∃! g : StrongDual 𝕜 X, (∀ u : U, g u = f u) ∧ ‖g‖ = ‖f‖ := by
  obtain ⟨g₀, hg₀_ext, hg₀_norm⟩ := hahnBanach_extension U f
  refine ⟨g₀, ⟨hg₀_ext, hg₀_norm⟩, ?_⟩
  rintro g ⟨hg_ext, hg_norm⟩
  by_cases hf0 : ‖f‖ = 0
  · have hg0 : ‖g‖ = 0 := hg_norm.trans hf0
    have hg₀0 : ‖g₀‖ = 0 := hg₀_norm.trans hf0
    rw [norm_eq_zero.1 hg0, norm_eq_zero.1 hg₀0]
  have hfpos : 0 < ‖f‖ := (norm_nonneg f).lt_of_ne' hf0
  let r : ℝ := ‖f‖⁻¹
  have hrpos : 0 < r := inv_pos.2 hfpos
  let g₁ : StrongDual 𝕜 X := r • g
  let g₂ : StrongDual 𝕜 X := r • g₀
  have hg₁_norm : ‖g₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg hrpos.le, hg_norm, inv_mul_cancel₀ hf0]
  have hg₂_norm : ‖g₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg hrpos.le, hg₀_norm, inv_mul_cancel₀ hf0]
  have hsum_le : ‖g₁ + g₂‖ ≤ 2 := (norm_add_le g₁ g₂).trans (by linarith)
  have hsum_ge : 2 ≤ ‖g₁ + g₂‖ := by
    have hbd : ∀ u ∈ Metric.closedBall (0 : U) 1, ‖(r • f) u‖ ≤ ‖g₁ + g₂‖ / 2 := by
      intro u hu
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      have heq : (g₁ + g₂) (u : X) = (2 : ℝ) • ((r • f) u) := by
        simp only [g₁, g₂, add_apply, smul_apply, hg_ext u, hg₀_ext u]
        exact (two_smul ℝ (r • f u)).symm
      have hnorm : 2 * ‖(r • f) u‖ = ‖(g₁ + g₂) (u : X)‖ := by
        rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hle : ‖(g₁ + g₂) (u : X)‖ ≤ ‖g₁ + g₂‖ := by
        calc
          ‖(g₁ + g₂) (u : X)‖ ≤ ‖g₁ + g₂‖ * ‖(u : X)‖ := (g₁ + g₂).le_opNorm _
          _ ≤ ‖g₁ + g₂‖ * 1 := by
            gcongr
            simpa using hu
          _ = ‖g₁ + g₂‖ := mul_one _
      linarith
    have hnorm_rf : ‖r • f‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg hrpos.le, inv_mul_cancel₀ hf0]
    have hsSup : ‖r • f‖ ≤ ‖g₁ + g₂‖ / 2 :=
      ContinuousLinearMap.opNorm_le_bound (r • f) (by positivity) fun u ↦ by
        rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hupos
        · have : u = 0 := norm_eq_zero.1 hu0.symm
          simp [this]
        · set c : 𝕜 := ((‖u‖⁻¹ : ℝ) : 𝕜)
          have hc_norm : ‖c‖ = ‖u‖⁻¹ := by
            rw [RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hupos.le)]
          have hc : c • u ∈ Metric.closedBall (0 : U) 1 := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hc_norm,
              inv_mul_cancel₀ hupos.ne']
          have h1 := hbd (c • u) hc
          rw [smul_apply, map_smul, norm_smul, smul_eq_mul, norm_mul, hc_norm,
            ← mul_assoc, mul_comm ‖r‖, mul_assoc, inv_mul_eq_div, div_le_iff₀ hupos] at h1
          rw [smul_apply, norm_smul]
          exact h1
    rw [hnorm_rf] at hsSup
    linarith
  have hsum_eq : ‖g₁ + g₂‖ = 2 := le_antisymm hsum_le hsum_ge
  have hmid : ‖(1 / 2 : ℝ) • (g₁ + g₂)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hsum_eq]
    norm_num
  have heq12 : g₁ = g₂ := (strictConvexSpace_iff_midpoint_sphere.1 ‹_›) hg₁_norm hg₂_norm hmid
  exact smul_right_injective (StrongDual 𝕜 X) hrpos.ne' heq12

private theorem strictConvexSpace_of_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    [StrictConvexSpace ℝ E] (e : E ≃ₗᵢ[ℝ] F) : StrictConvexSpace ℝ F := by
  refine (strictConvexSpace_iff_midpoint_sphere.2 fun x y hx hy hmid ↦ ?_)
  have hx' : ‖e.symm x‖ = 1 := by simpa using hx
  have hy' : ‖e.symm y‖ = 1 := by simpa using hy
  have hmid' : ‖(1 / 2 : ℝ) • (e.symm x + e.symm y)‖ = 1 := by
    rw [← map_add, ← map_smul, e.symm.norm_map, hmid]
  have heq := (strictConvexSpace_iff_midpoint_sphere.1 ‹_›) hx' hy' hmid'
  exact e.symm.injective heq

/-- The continuous dual of `ℓ^p(ι, 𝕜)` (`1 < p < ∞`) is strictly convex. -/
theorem strictConvexSpace_strongDual_lp {ι 𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    StrictConvexSpace ℝ (StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) p)) := by
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hq1 : 1 < p.conjExponent :=
    (ENNReal.HolderConjugate.lt_top_iff_one_lt p p.conjExponent).1 (lt_top_iff_ne_top.2 hp_top)
  have hq_top : p.conjExponent ≠ ∞ :=
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt p.conjExponent p).2 hp).ne
  have _ : UniformConvexSpace 𝕜 := uniformConvexSpace_of_innerProductSpace 𝕜 𝕜
  have _ : UniformConvexSpace (lp (fun _ : ι ↦ 𝕜) p.conjExponent) :=
    lp_uniformConvexSpace hq1 hq_top
  have _ : StrictConvexSpace ℝ (lp (fun _ : ι ↦ 𝕜) p.conjExponent) :=
    strictConvexSpace_of_uniformConvexSpace
  let e : lp (fun _ : ι ↦ 𝕜) p.conjExponent ≃ₗᵢ[ℝ] StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) p) :=
    { (lp.dualEquiv 𝕜 ι p.conjExponent p hp_top).toLinearEquiv.restrictScalars ℝ with
      norm_map' := (lp.dualEquiv 𝕜 ι p.conjExponent p hp_top).norm_map }
  exact strictConvexSpace_of_linearIsometryEquiv e

/-- **Corollary 15 (sequence-space `ℓ^p` case).** Hahn–Banach extensions are unique in
`ℓ^p(ι, 𝕜)` for `1 < p < ∞`. -/
theorem unique_hahnBanach_extension_lp {ι 𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (U : Subspace 𝕜 (lp (fun _ : ι ↦ 𝕜) p)) (f : StrongDual 𝕜 U) :
    ∃! g : StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) p), (∀ u : U, g u = f u) ∧ ‖g‖ = ‖f‖ :=
  have _ : StrictConvexSpace ℝ (StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) p)) :=
    strictConvexSpace_strongDual_lp hp hp_top
  unique_hahnBanach_extension_of_strictConvex_dual U f

private theorem strictConvexSpace_strongDual_measureTheoryLp_sigmaFinite
    {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    StrictConvexSpace ℝ (StrongDual 𝕜 (Lp 𝕜 p μ)) := by
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hq1 : 1 < p.conjExponent :=
    (ENNReal.HolderConjugate.lt_top_iff_one_lt p p.conjExponent).1 (lt_top_iff_ne_top.2 hp_top)
  have hq_top : p.conjExponent ≠ ∞ :=
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt p.conjExponent p).2 hp).ne
  have _ : UniformConvexSpace (Lp 𝕜 p.conjExponent μ) :=
    measureTheoryLp_uniformConvexSpace_rclike μ hq1 hq_top
  have _ : StrictConvexSpace ℝ (Lp 𝕜 p.conjExponent μ) :=
    strictConvexSpace_of_uniformConvexSpace
  let e : Lp 𝕜 p.conjExponent μ ≃ₗᵢ[ℝ] StrongDual 𝕜 (Lp 𝕜 p μ) :=
    { (MeasureTheory.Lp.dualEquiv 𝕜 μ p.conjExponent p hp hp_top).toLinearEquiv.restrictScalars ℝ
        with
      norm_map' := (MeasureTheory.Lp.dualEquiv 𝕜 μ p.conjExponent p hp hp_top).norm_map }
  exact strictConvexSpace_of_linearIsometryEquiv e

private lemma exists_measurableSet_sigmaFinite_ae_support
    {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (f : Lp 𝕜 p μ) :
    ∃ S : Set α, MeasurableSet S ∧ SigmaFinite (μ.restrict S) ∧
      ∀ᵐ x ∂μ, x ∉ S → f x = 0 := by
  let g : α → 𝕜 := (Lp.aestronglyMeasurable f).mk f
  have hgm : StronglyMeasurable g := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
  have hae : (f : α → 𝕜) =ᵐ[μ] g := (Lp.aestronglyMeasurable f).ae_eq_mk
  let E : ℕ → Set α := fun k ↦ {x | ENNReal.ofReal (1 / (k + 1 : ℝ)) ≤ ‖g x‖ₑ}
  have hEm (k : ℕ) : MeasurableSet (E k) :=
    hgm.measurable.eNorm measurableSet_Ici
  have hEfin (k : ℕ) : μ (E k) < ∞ := by
    have hmarkov := Lp.meas_ge_le_mul_pow_eNorm f hp0 hp_top
      (ε := ENNReal.ofReal (1 / (k + 1 : ℝ))) (by positivity)
    have heq : μ (E k) = μ {x | ENNReal.ofReal (1 / (k + 1 : ℝ)) ≤ ‖f x‖ₑ} := by
      refine measure_congr ?_
      filter_upwards [hae] with x hx
      dsimp [E]
      rw [hx]
    have hpos : 0 < ENNReal.toReal p := ENNReal.toReal_pos hp0 hp_top
    rw [heq]
    refine lt_of_le_of_lt hmarkov ?_
    refine ENNReal.mul_lt_top ?_ ?_
    · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.inv_ne_top.2 (by positivity))
    · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  let S : Set α := ⋃ k : ℕ, E k
  have hSm : MeasurableSet S := MeasurableSet.iUnion hEm
  have hSig : SigmaFinite (μ.restrict S) := by
    refine Measure.sigmaFinite_of_countable (Set.countable_range fun k ↦ E k ∪ Sᶜ) ?_ ?_
    · rintro _ ⟨k, rfl⟩
      rw [Measure.restrict_apply ((hEm k).union hSm.compl)]
      calc
        μ ((E k ∪ Sᶜ) ∩ S) = μ (E k) := by
          congr 1
          ext x
          simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
          constructor
          · rintro ⟨hx | hnx, hxS⟩
            · exact hx
            · exact absurd hxS hnx
          · intro hx
            exact ⟨Or.inl hx, Set.mem_iUnion.2 ⟨k, hx⟩⟩
        _ < ∞ := hEfin k
    · ext x
      simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_union,
        Set.mem_compl_iff, Set.mem_univ, iff_true]
      by_cases hx : x ∈ S
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
        exact ⟨k, Or.inl hk⟩
      · exact ⟨0, Or.inr hx⟩
  refine ⟨S, hSm, hSig, ?_⟩
  filter_upwards [hae] with x hx hnx
  by_contra hfx0
  have hgx0 : g x ≠ 0 := by simpa [hx] using hfx0
  have hpos : 0 < ‖g x‖ := norm_pos_iff.2 hgx0
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
  have hk_mem : x ∈ E k := by
    change ENNReal.ofReal (1 / (k + 1 : ℝ)) ≤ ‖g x‖ₑ
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hk.le
  exact hnx (Set.mem_iUnion.2 ⟨k, hk_mem⟩)

private lemma sigmaFinite_restrict_union_countable
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S₀ : Set α} (hS₀m : MeasurableSet S₀) (hS₀ : SigmaFinite (μ.restrict S₀))
    {Sₙ : ℕ → Set α} (hSₙm : ∀ n, MeasurableSet (Sₙ n))
    (hSₙ : ∀ n, SigmaFinite (μ.restrict (Sₙ n))) :
    SigmaFinite (μ.restrict (S₀ ∪ ⋃ n : ℕ, Sₙ n)) := by
  let S : Set α := S₀ ∪ ⋃ n : ℕ, Sₙ n
  have hSm : MeasurableSet S := hS₀m.union (MeasurableSet.iUnion hSₙm)
  have _ : SigmaFinite (μ.restrict S₀) := hS₀
  have _ (n : ℕ) : SigmaFinite (μ.restrict (Sₙ n)) := hSₙ n
  let A : ℕ → Set α := spanningSets (μ.restrict S₀)
  let B : ℕ → ℕ → Set α := fun n ↦ spanningSets (μ.restrict (Sₙ n))
  let fam : Option (ℕ × ℕ) → Set α
    | none => Sᶜ
    | some (0, k) => A k ∩ S₀
    | some (n + 1, k) => B n k ∩ Sₙ n
  refine Measure.sigmaFinite_of_countable (Set.countable_range fam) ?_ ?_
  · rintro _ ⟨idx, rfl⟩
    rcases idx with _ | ⟨_ | n, k⟩
    · change (μ.restrict S) Sᶜ < ∞
      rw [Measure.restrict_apply hSm.compl]
      simp
    · change (μ.restrict S) (A k ∩ S₀) < ∞
      calc
        (μ.restrict S) (A k ∩ S₀) ≤ μ (A k ∩ S₀) := Measure.restrict_apply_le _ _
        _ = (μ.restrict S₀) (A k) := by
          rw [Measure.restrict_apply' hS₀m, Set.inter_comm]
        _ < ∞ := measure_spanningSets_lt_top (μ.restrict S₀) k
    · change (μ.restrict S) (B n k ∩ Sₙ n) < ∞
      calc
        (μ.restrict S) (B n k ∩ Sₙ n) ≤ μ (B n k ∩ Sₙ n) := Measure.restrict_apply_le _ _
        _ = (μ.restrict (Sₙ n)) (B n k) := by
          rw [Measure.restrict_apply' (hSₙm n), Set.inter_comm]
        _ < ∞ := measure_spanningSets_lt_top (μ.restrict (Sₙ n)) k
  · ext x
    simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
    by_cases hx : x ∈ S
    · rcases hx with hx₀ | hxₙ
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.1
          ((iUnion_spanningSets (μ.restrict S₀)).symm ▸ Set.mem_univ x)
        exact ⟨some (0, k), ⟨hk, hx₀⟩⟩
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hxₙ
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1
          ((iUnion_spanningSets (μ.restrict (Sₙ n))).symm ▸ Set.mem_univ x)
        exact ⟨some (n + 1, k), ⟨hk, hn⟩⟩
    · exact ⟨none, hx⟩

private noncomputable def lpRestrictUnivEquiv {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α]
    {μ ν : Measure α} (hν : μ.restrict Set.univ = ν) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp 𝕜 p (μ.restrict Set.univ) ≃ₗᵢ[𝕜] Lp 𝕜 p ν := by
  subst hν
  exact LinearIsometryEquiv.refl 𝕜 _

private lemma lpRestrictUnivEquiv_symm_coeFn {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α]
    {μ ν : Measure α} (hν : μ.restrict Set.univ = ν) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : Lp 𝕜 p ν) :
    ((lpRestrictUnivEquiv hν p).symm u : α → 𝕜) =ᵐ[μ] (u : α → 𝕜) := by
  subst hν
  rfl

private lemma exists_extendByZero_univ_eq {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Set α} (hSm : MeasurableSet S)
    (u : Lp 𝕜 p (μ.restrict Set.univ))
    (hu : ∀ᵐ x ∂μ, x ∉ S → u x = 0) :
    ∃ u_S : Lp 𝕜 p (μ.restrict S),
      TauCeti.extendByZeroLpₗᵢ 𝕜 (μ := μ) (p := p) hSm.nullMeasurableSet (Set.subset_univ S)
        u_S = u := by
  have hmem : MemLp (u : α → 𝕜) p (μ.restrict S) :=
    (Lp.memLp u).mono_measure (Measure.restrict_mono (Set.subset_univ S) le_rfl)
  refine ⟨hmem.toLp (u : α → 𝕜), Lp.ext ?_⟩
  have h1 := TauCeti.coeFn_extendByZeroLpₗᵢ 𝕜 (μ := μ) (p := p) hSm.nullMeasurableSet
    (Set.subset_univ S) (hmem.toLp (u : α → 𝕜))
  have h2 := MemLp.coeFn_toLp hmem
  have h3 : S.indicator (hmem.toLp (u : α → 𝕜) : α → 𝕜) =ᵐ[μ]
      S.indicator (u : α → 𝕜) :=
    (ae_eq_restrict_iff_indicator_ae_eq hSm).1 h2
  filter_upwards [h1, ae_restrict_of_ae h3, ae_restrict_of_ae hu] with x hx1 hx3 hxu
  rw [hx1, hx3]
  by_cases hxS : x ∈ S
  · exact Set.indicator_of_mem hxS _
  · rw [Set.indicator_of_notMem hxS, hxu hxS]

/-- The continuous dual of `Lp 𝕜 p μ` (`1 < p < ∞`) is strictly convex for an arbitrary measure
`μ`. -/
theorem strictConvexSpace_strongDual_measureTheoryLp {α 𝕜 : Type*} [RCLike 𝕜]
    [MeasurableSpace α] (μ : Measure α) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    StrictConvexSpace ℝ (StrongDual 𝕜 (Lp 𝕜 p μ)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  refine strictConvexSpace_iff_midpoint_sphere.2 fun g h hg hh hmid ↦ ?_
  have hsum : ‖g + h‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at hmid
    linarith
  have hseq : ∀ n : ℕ, ∃ v : Lp 𝕜 p μ, ‖v‖ = 1 ∧ 2 - 1 / (n + 1 : ℝ) < ‖(g + h) v‖ := by
    intro n
    set r : ℝ := max (2 - 1 / (n + 1 : ℝ)) 0
    have hr : r < ‖g + h‖ := by
      rw [hsum]
      refine max_lt ?_ (by norm_num)
      linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    obtain ⟨u, hu⟩ := (g + h).exists_mul_lt_of_lt_opNorm (le_max_right _ _) hr
    have hu0 : u ≠ 0 := by
      intro h0
      subst h0
      simp at hu
    have hunorm : 0 < ‖u‖ := norm_pos_iff.2 hu0
    refine ⟨(‖u‖⁻¹ : 𝕜) • u, ?_, ?_⟩
    · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg hunorm.le,
        inv_mul_cancel₀ hunorm.ne']
    · rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg hunorm.le,
        inv_mul_eq_div, lt_div_iff₀ hunorm]
      have h1 : 2 - 1 / (n + 1 : ℝ) ≤ r := le_max_left _ _
      nlinarith
  choose v hv_norm hv_eval using hseq
  ext w
  choose S_w hS_wm hS_wsig hS_wae using
    exists_measurableSet_sigmaFinite_ae_support hp0 hp_top w
  choose S_v hS_vm hS_vsig hS_vae using fun n ↦
    exists_measurableSet_sigmaFinite_ae_support hp0 hp_top (v n)
  let S : Set α := S_w ∪ ⋃ n : ℕ, S_v n
  have hSm : MeasurableSet S := hS_wm.union (MeasurableSet.iUnion hS_vm)
  have _ : SigmaFinite (μ.restrict S) :=
    sigmaFinite_restrict_union_countable hS_wm hS_wsig hS_vm hS_vsig
  have _ : StrictConvexSpace ℝ (StrongDual 𝕜 (Lp 𝕜 p (μ.restrict S))) :=
    strictConvexSpace_strongDual_measureTheoryLp_sigmaFinite (μ.restrict S) hp hp_top
  let ι : Lp 𝕜 p (μ.restrict S) →ₗᵢ[𝕜] Lp 𝕜 p (μ.restrict Set.univ) :=
    TauCeti.extendByZeroLpₗᵢ 𝕜 (μ := μ) (p := p) hSm.nullMeasurableSet (Set.subset_univ S)
  let eUniv : Lp 𝕜 p (μ.restrict Set.univ) ≃ₗᵢ[𝕜] Lp 𝕜 p μ :=
    lpRestrictUnivEquiv Measure.restrict_univ p
  have hw_supp : ∀ᵐ x ∂μ, x ∉ S → (eUniv.symm w) x = 0 := by
    filter_upwards [lpRestrictUnivEquiv_symm_coeFn Measure.restrict_univ p w, hS_wae] with
      x hxw hw0 hxS
    rw [hxw]
    exact hw0 fun hxwS ↦ hxS (Or.inl hxwS)
  have hv_supp (n : ℕ) : ∀ᵐ x ∂μ, x ∉ S → (eUniv.symm (v n)) x = 0 := by
    filter_upwards [lpRestrictUnivEquiv_symm_coeFn Measure.restrict_univ p (v n), hS_vae n] with
      x hxv hv0 hxS
    rw [hxv]
    exact hv0 fun hxn ↦ hxS (Or.inr (Set.mem_iUnion.2 ⟨n, hxn⟩))
  obtain ⟨w_S, hw_S⟩ := exists_extendByZero_univ_eq hSm (eUniv.symm w) hw_supp
  choose v_S hv_S using fun n ↦ exists_extendByZero_univ_eq hSm (eUniv.symm (v n)) (hv_supp n)
  let emb : Lp 𝕜 p (μ.restrict S) →L[𝕜] Lp 𝕜 p μ :=
    eUniv.toContinuousLinearEquiv.toContinuousLinearMap.comp ι.toContinuousLinearMap
  have hemb_norm (u : Lp 𝕜 p (μ.restrict S)) : ‖emb u‖ = ‖u‖ := by
    simp [emb, eUniv.norm_map, ι.norm_map]
  have hemb_w : emb w_S = w := by
    change eUniv (ι w_S) = w
    rw [hw_S, LinearIsometryEquiv.apply_symm_apply]
  have hemb_v (n : ℕ) : emb (v_S n) = v n := by
    change eUniv (ι (v_S n)) = v n
    rw [hv_S n, LinearIsometryEquiv.apply_symm_apply]
  let g_S : StrongDual 𝕜 (Lp 𝕜 p (μ.restrict S)) := g.comp emb
  let h_S : StrongDual 𝕜 (Lp 𝕜 p (μ.restrict S)) := h.comp emb
  have hg_S_le : ‖g_S‖ ≤ 1 := by
    refine g_S.opNorm_le_bound zero_le_one fun u ↦ ?_
    rw [one_mul]
    calc
      ‖g (emb u)‖ ≤ ‖g‖ * ‖emb u‖ := g.le_opNorm _
      _ = ‖u‖ := by rw [hg, hemb_norm, one_mul]
  have hh_S_le : ‖h_S‖ ≤ 1 := by
    refine h_S.opNorm_le_bound zero_le_one fun u ↦ ?_
    rw [one_mul]
    calc
      ‖h (emb u)‖ ≤ ‖h‖ * ‖emb u‖ := h.le_opNorm _
      _ = ‖u‖ := by rw [hh, hemb_norm, one_mul]
  have hsum_S_ge : 2 ≤ ‖g_S + h_S‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hvS_norm : ‖v_S n‖ = 1 := by
      rw [← hemb_norm, hemb_v n, hv_norm n]
    have heval := hv_eval n
    have hcomp : (g + h) (v n) = (g_S + h_S) (v_S n) := by
      simp [g_S, h_S, hemb_v n]
    rw [hcomp] at heval
    have hle : ‖(g_S + h_S) (v_S n)‖ ≤ ‖g_S + h_S‖ := by
      calc
        ‖(g_S + h_S) (v_S n)‖ ≤ ‖g_S + h_S‖ * ‖v_S n‖ := (g_S + h_S).le_opNorm _
        _ = ‖g_S + h_S‖ := by rw [hvS_norm, mul_one]
    have h1 : 1 / ((n : ℝ) + 1) < ε := by simpa using hn
    linarith
  have hsum_S_le : ‖g_S + h_S‖ ≤ 2 := (norm_add_le g_S h_S).trans (by linarith)
  have hsum_S : ‖g_S + h_S‖ = 2 := le_antisymm hsum_S_le hsum_S_ge
  have hg_S_norm : ‖g_S‖ = 1 := le_antisymm hg_S_le (by linarith [norm_add_le g_S h_S])
  have hh_S_norm : ‖h_S‖ = 1 := le_antisymm hh_S_le (by linarith [norm_add_le g_S h_S])
  have hmid_S : ‖(1 / 2 : ℝ) • (g_S + h_S)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hsum_S]
    norm_num
  have heq_S : g_S = h_S :=
    (strictConvexSpace_iff_midpoint_sphere.1 ‹_›) hg_S_norm hh_S_norm hmid_S
  have hgw := congrArg (fun φ : StrongDual 𝕜 (Lp 𝕜 p (μ.restrict S)) ↦ φ w_S) heq_S
  simpa [g_S, h_S, hemb_w] using hgw

/-- **Corollary 15 (`L^p(μ)` case).** Hahn–Banach extensions are unique in `Lp 𝕜 p μ` for
`1 < p < ∞` over an arbitrary measure `μ`. -/
theorem unique_hahnBanach_extension_measureTheoryLp {α 𝕜 : Type*} [RCLike 𝕜]
    [MeasurableSpace α] (μ : Measure α) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) (U : Subspace 𝕜 (Lp 𝕜 p μ)) (f : StrongDual 𝕜 U) :
    ∃! g : StrongDual 𝕜 (Lp 𝕜 p μ), (∀ u : U, g u = f u) ∧ ‖g‖ = ‖f‖ :=
  have _ : StrictConvexSpace ℝ (StrongDual 𝕜 (Lp 𝕜 p μ)) :=
    strictConvexSpace_strongDual_measureTheoryLp μ hp hp_top
  unique_hahnBanach_extension_of_strictConvex_dual U f

/-- The 1-dimensional subspace of `ℓ¹(ℕ, 𝕜)` spanned by the second basis vector
`lp.single 1 (1 : ℕ) (1 : 𝕜)` (`(0, 1, 0, ...)` in 0-indexed coordinates). -/
noncomputable def ellOneSecondCoordSubmodule (𝕜 : Type*) [RCLike 𝕜] :
    Subspace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) :=
  Submodule.span 𝕜 ({lp.single 1 (1 : ℕ) (1 : 𝕜)} : Set (lp (fun _ : ℕ ↦ 𝕜) 1))

/-- **Example 16 (Non-uniqueness of Hahn–Banach extensions on `ℓ¹`).** On the subspace `U` of
`ℓ¹(ℕ, 𝕜)` spanned by the second standard basis vector `(0, 1, 0, ...)`, the second-coordinate
functional `f(x) = x₁` has norm `1`, and the distinct `ℓ^∞` sequences `a = (1, 1, 0, ...)` and
`b = (0, 1, 1, 0, ...)` induce two distinct norm-`1` Hahn–Banach extensions `g ≠ h` on
`ℓ¹(ℕ, 𝕜)`. -/
theorem ellOne_nonunique_hahnBanach_extension (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (f : StrongDual 𝕜 (ellOneSecondCoordSubmodule 𝕜))
      (g h : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)),
      ‖f‖ = 1 ∧
      (∀ u : ellOneSecondCoordSubmodule 𝕜, f u = (u : lp (fun _ : ℕ ↦ 𝕜) 1) 1) ∧
      (∀ u : ellOneSecondCoordSubmodule 𝕜, g u = f u) ∧ ‖g‖ = 1 ∧
      (∀ u : ellOneSecondCoordSubmodule 𝕜, h u = f u) ∧ ‖h‖ = 1 ∧
      g ≠ h := by
  let e₂ : lp (fun _ : ℕ ↦ 𝕜) 1 := lp.single 1 (1 : ℕ) (1 : 𝕜)
  let D := lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top
  let f₀ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) :=
    D (lp.single ∞ (1 : ℕ) (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) ∞)
  let f : StrongDual 𝕜 (ellOneSecondCoordSubmodule 𝕜) :=
    f₀.comp (ellOneSecondCoordSubmodule 𝕜).subtypeL
  have hf_apply (u : ellOneSecondCoordSubmodule 𝕜) :
      f u = (u : lp (fun _ : ℕ ↦ 𝕜) 1) 1 := by
    change f₀ (u : lp (fun _ : ℕ ↦ 𝕜) 1) = (u : lp (fun _ : ℕ ↦ 𝕜) 1) 1
    dsimp [f₀, D]
    rw [lp.dualEquiv_apply]
    have hterm : (fun k : ℕ ↦
        (lp.single ∞ (1 : ℕ) (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) ∞) k *
          (u : lp (fun _ : ℕ ↦ 𝕜) 1) k) =
        fun k : ℕ ↦ if k = 1 then (u : lp (fun _ : ℕ ↦ 𝕜) 1) 1 else 0 := by
      ext k
      rw [lp.single_apply, Pi.single_apply]
      split_ifs with hk <;> simp [hk]
    rw [hterm, tsum_ite_eq]
  have hf_norm : ‖f‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine f.opNorm_le_bound zero_le_one fun u ↦ ?_
      rw [one_mul, hf_apply u]
      exact lp.norm_apply_le_norm one_ne_zero (u : lp (fun _ : ℕ ↦ 𝕜) 1) 1
    · have he2_mem : e₂ ∈ ellOneSecondCoordSubmodule 𝕜 :=
        Submodule.subset_span (Set.mem_singleton e₂)
      let u₂ : ellOneSecondCoordSubmodule 𝕜 := ⟨e₂, he2_mem⟩
      have hu2_norm : ‖u₂‖ = 1 := by
        change ‖e₂‖ = 1
        simp [e₂, lp.norm_single]
      have hfu2 : f u₂ = 1 := by
        rw [hf_apply u₂]
        simp [u₂, e₂, lp.single_apply]
      have hle := f.le_opNorm u₂
      rw [hfu2, hu2_norm, norm_one, mul_one] at hle
      exact hle
  let a : lp (fun _ : ℕ ↦ 𝕜) ∞ := ⟨fun k ↦ if k < 2 then 1 else 0, by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    split_ifs <;> simp⟩
  let b : lp (fun _ : ℕ ↦ 𝕜) ∞ := ⟨fun k ↦ if 1 ≤ k ∧ k < 3 then 1 else 0, by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    split_ifs <;> simp⟩
  let g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) := D a
  let h : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) := D b
  have ha_norm : ‖a‖ = 1 := by
    refine le_antisymm (lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_) ?_
    · change ‖if k < 2 then (1 : 𝕜) else 0‖ ≤ 1
      split_ifs <;> simp
    · calc
        (1 : ℝ) = ‖a 0‖ := by simp [a]
        _ ≤ ‖a‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero a 0
  have hb_norm : ‖b‖ = 1 := by
    refine le_antisymm (lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_) ?_
    · change ‖if 1 ≤ k ∧ k < 3 then (1 : 𝕜) else 0‖ ≤ 1
      split_ifs <;> simp
    · calc
        (1 : ℝ) = ‖b 1‖ := by simp [b]
        _ ≤ ‖b‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero b 1
  have hg_ext : ∀ u : ellOneSecondCoordSubmodule 𝕜, g u = f u := by
    intro u
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 u.2
    have hu_eq : (u : lp (fun _ : ℕ ↦ 𝕜) 1) = c • e₂ := hc.symm
    rw [hf_apply u, hu_eq]
    change D a (c • e₂) = (c • e₂) 1
    rw [lp.coeFn_smul, Pi.smul_apply]
    dsimp [D, e₂]
    rw [map_smul, lp.dualEquiv_apply_single, Pi.single_apply]
    simp [a, smul_eq_mul]
  have hh_ext : ∀ u : ellOneSecondCoordSubmodule 𝕜, h u = f u := by
    intro u
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 u.2
    have hu_eq : (u : lp (fun _ : ℕ ↦ 𝕜) 1) = c • e₂ := hc.symm
    rw [hf_apply u, hu_eq]
    change D b (c • e₂) = (c • e₂) 1
    rw [lp.coeFn_smul, Pi.smul_apply]
    dsimp [D, e₂]
    rw [map_smul, lp.dualEquiv_apply_single, Pi.single_apply]
    simp [b, smul_eq_mul]
  have hgh_ne : g ≠ h := by
    intro hgh
    have h0 := congrArg (fun φ : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) ↦
      φ (lp.single 1 (0 : ℕ) (1 : 𝕜))) hgh
    dsimp [g, h, D] at h0
    rw [lp.dualEquiv_apply_single, lp.dualEquiv_apply_single] at h0
    simp [a, b] at h0
  exact ⟨f, g, h, hf_norm, hf_apply, hg_ext, (D.norm_map a).trans ha_norm,
    hh_ext, (D.norm_map b).trans hb_norm, hgh_ne⟩

end HahnBanach

end Papers.arxiv_2405_13463
