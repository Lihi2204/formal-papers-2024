module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Callum J. R. Murphy-Barltrop, Reetam
   Majumder, Jordan Richards, "Deep Learning of Multivariate Extremes via a Geometric
   Representation", arXiv:2406.19936, https://arxiv.org/abs/2406.19936. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.StarBody
public import PaperLib.Probability.ExtremeValue.AngularDependence
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Star


/-!
# Valid Unit-Level Sets, Radial Star Bodies, and Gauge Rescaling

This module formalizes Section 2.3 and Appendices B.2–B.4 of
Callum J. R. Murphy-Barltrop, Reetam Majumder, and Jordan Richards,
*Deep Learning of Multivariate Extremes via a Geometric Representation* (`arXiv:2406.19936v2`).

## Main declarations

- `Papers.«arxiv-2406.19936».prop_g_lowerbound`,
  `Papers.«arxiv-2406.19936».prop_g_lowerbound_of_hasGaugeConvergence`:
  lower bound $g(w) \ge \|w\|_\infty$ on the unit sphere when the unit-level set or limit set lies
  inside $[-1, 1]^d$.
- `Papers.«arxiv-2406.19936».limitSetOfRadial`, `Papers.«arxiv-2406.19936».boundaryOfRadial`,
  `Papers.«arxiv-2406.19936».limitSetOfRadial_eq_starSetOfSphereFun`,
  `Papers.«arxiv-2406.19936».prop_limit_set_properties`,
  `Papers.«arxiv-2406.19936».starBodyOfRadial`,
  `Papers.«arxiv-2406.19936».frontier_limitSetOfRadial_eq_boundaryOfRadial`:
  radial construction of compact star bodies inside $[-1, 1]^d$ from continuous positive radial
  functions $h$ satisfying $1/h(w) \ge \|w\|_\infty$.
- `Papers.«arxiv-2406.19936».bUpper`, `Papers.«arxiv-2406.19936».bLower`,
  `Papers.«arxiv-2406.19936».scaleCoeff`, `Papers.«arxiv-2406.19936».rescaleCoordVec`,
  `Papers.«arxiv-2406.19936».unscaleCoordVec`, `Papers.«arxiv-2406.19936».kappa`,
  `Papers.«arxiv-2406.19936».kappaInv`, `Papers.«arxiv-2406.19936».kappaEquiv`,
  `Papers.«arxiv-2406.19936».bijOn_kappa`, `Papers.«arxiv-2406.19936».lem_kappa_bijective`:
  coordinatewise extremal scaling factors and the spherical homeomorphism $\kappa$.
- `Papers.«arxiv-2406.19936».rescaledPoint`, `Papers.«arxiv-2406.19936».rescaledBoundary`,
  `Papers.«arxiv-2406.19936».tildeG`, `Papers.«arxiv-2406.19936».rescaledRadialFun`,
  `Papers.«arxiv-2406.19936».rescaledLimitSet`, `Papers.«arxiv-2406.19936».rescaledGauge`,
  `Papers.«arxiv-2406.19936».prop_rescaling`,
  `Papers.«arxiv-2406.19936».corol_rescaled_gauge_estimate`,
  `Papers.«arxiv-2406.19936».corol_all_properties`,
  `Papers.«arxiv-2406.19936».rescaledStarBody`,
  `Papers.«arxiv-2406.19936».remark_rescaled_boundary_valid`:
  rescaled boundary bijection, $[-1, 1]^d$ containment with unit hypercube face attainment,
  $\tilde{g}(w) \ge \|w\|_\infty$ with extremal equalities, and full limit-set validity.

## Source correspondence

`main_JASA.tex` (`arXiv:2406.19936v2`):
- Proposition 2.2 (`\label{prop:g_lowerbound}`): `prop_g_lowerbound`,
  `prop_g_lowerbound_of_hasGaugeConvergence`.
- Proposition 2.3 (`\label{prop:limit_set_properties}`, Appendix B.2): `limitSetOfRadial`,
  `boundaryOfRadial`, `limitSetOfRadial_eq_starSetOfSphereFun`, `prop_limit_set_properties`,
  `starBodyOfRadial`, `frontier_limitSetOfRadial_eq_boundaryOfRadial`.
- Scaling factors (`\label{Eq:scaling_factors}`), Lemma 2.1 (`\label{lem:kappa_bijective}`,
  Appendix B.3): `bUpper`, `bLower`, `scaleCoeff`, `rescaleCoordVec`, `unscaleCoordVec`,
  `kappa`, `kappaInv`, `kappaEquiv`, `bijOn_kappa`, `lem_kappa_bijective`.
- Proposition 2.4 (`\label{prop:rescaling}`, Appendix B.3): `rescaledPoint`,
  `rescaledBoundary`, `prop_rescaling`.
- Equation `\label{eqn:tilde_g}`, Corollary 2.1 (`\label{corol:rescaled_gauge_estimate}`,
  Appendix B.4): `tildeG`, `continuousOn_tildeG`, `corol_rescaled_gauge_estimate`.
- Corollary 2.2 (`\label{corol:all_properties}`), Remark 2: `rescaledRadialFun`,
  `rescaledLimitSet`, `rescaledGauge`, `corol_all_properties`, `rescaledStarBody`,
  `remark_rescaled_boundary_valid`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_19936

open Metric Set Filter Topology
open scoped Pointwise
open ProbabilityTheory

/-! ### 1. Gauge Lower Bound from Unit-Hypercube Containment -/

section GaugeLowerBound

/-- If a positively 1-homogeneous gauge function `g` satisfies `unitLevelSet g ⊆ [-1, 1]^d`, then
`linftyNorm w ≤ g w` for every `w` on the unit sphere with `0 < g w`. -/
theorem prop_g_lowerbound {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_hom : ∀ ⦃c : ℝ⦄, 0 < c → ∀ x, g (c • x) = c * g x)
    (hsub : unitLevelSet g ⊆ {x | linftyNorm x ≤ 1}) :
    ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < g w → linftyNorm w ≤ g w := by
  intro w _ hgw
  have hmem : (g w)⁻¹ • w ∈ unitLevelSet g := by
    rw [mem_unitLevelSet_iff, hg_hom (inv_pos.mpr hgw), inv_mul_cancel₀ hgw.ne']
  have hle1 : linftyNorm ((g w)⁻¹ • w) ≤ 1 := hsub hmem
  rw [linftyNorm_le_iff hgw.le]
  intro i
  have hi : |((g w)⁻¹ • w) i| ≤ 1 := (linftyNorm_le_iff zero_le_one).mp hle1 i
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hgw)] at hi
  exact (inv_mul_le_iff₀ hgw).mp hi |>.trans (mul_one (g w)).le

/-- Under locally uniform gauge convergence `HasGaugeConvergence f g`, containment of `limitSet g`
in `[-1, 1]^d` implies `linftyNorm w ≤ g w` for all `w` on the unit sphere. -/
theorem prop_g_lowerbound_of_hasGaugeConvergence {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : HasGaugeConvergence f g)
    (hsub : limitSet g ⊆ {x | linftyNorm x ≤ 1}) :
    ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, linftyNorm w ≤ g w :=
  fun w _ ↦ hg.linftyNorm_le_of_limitSet_subset hsub w

end GaugeLowerBound

/-! ### 2. Star-Shaped, Bounded, Compact Limit Sets from Radial Functions -/

section LimitSetProperties

/-- The radial limit set `{0} ∪ {x ≠ 0 | ‖x‖ ≤ h (‖x‖⁻¹ • x)}` generated by `h`. -/
def limitSetOfRadial {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {0} ∪ {x | x ≠ 0 ∧ ‖x‖ ≤ h (‖x‖⁻¹ • x)}

theorem limitSetOfRadial_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    limitSetOfRadial h = {0} ∪ {x | x ≠ 0 ∧ ‖x‖ ≤ h (‖x‖⁻¹ • x)} := rfl

@[simp]
theorem zero_mem_limitSetOfRadial {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ limitSetOfRadial h := Or.inl rfl

@[simp, grind =]
theorem mem_limitSetOfRadial_of_ne_zero {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    x ∈ limitSetOfRadial h ↔ ‖x‖ ≤ h (‖x‖⁻¹ • x) := by simp [limitSetOfRadial_def, hx]

/-- The radial boundary set `{h w • w | w ∈ sphere 0 1}` generated by `h`. -/
def boundaryOfRadial {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  (fun w ↦ h w • w) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

theorem boundaryOfRadial_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    boundaryOfRadial h = (fun w ↦ h w • w) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := rfl

@[simp, grind =]
theorem mem_boundaryOfRadial_iff {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ boundaryOfRadial h ↔
      ∃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, h w • w = x := Iff.rfl

private lemma unit_smul_mem_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma ne_zero_of_mem_sphere {E : Type*} [NormedAddCommGroup E]
    {w : E} (hw : w ∈ Metric.sphere (0 : E) 1) : w ≠ 0 := fun h0 ↦
  zero_ne_one (by simpa [h0] using mem_sphere_zero_iff_norm.mp hw : (0 : ℝ) = 1)

private lemma inv_norm_smul_radial {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hhw : 0 < h w) : ‖h w • w‖⁻¹ • (h w • w) = w := by
  rw [norm_smul, Real.norm_of_nonneg hhw.le, mem_sphere_zero_iff_norm.mp hw, mul_one,
    smul_smul, inv_mul_cancel₀ hhw.ne', one_smul]

/-- Whenever `h` is strictly positive on the unit sphere, `boundaryOfRadial h ⊆ limitSetOfRadial h`.
-/
theorem boundaryOfRadial_subset_limitSetOfRadial {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w) :
    boundaryOfRadial h ⊆ limitSetOfRadial h := by
  rintro x ⟨w, hw, rfl⟩
  have hhw : 0 < h w := h_pos w hw
  rw [mem_limitSetOfRadial_of_ne_zero (smul_ne_zero hhw.ne' (ne_zero_of_mem_sphere hw)),
    inv_norm_smul_radial hw hhw, norm_smul, Real.norm_of_nonneg hhw.le,
    mem_sphere_zero_iff_norm.mp hw, mul_one]

/-- Whenever `h` is nonnegative on the unit sphere, `limitSetOfRadial h` coincides with
`Convex.starSetOfSphereFun` applied to `h` restricted to the unit sphere. -/
theorem limitSetOfRadial_eq_starSetOfSphereFun {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_nonneg : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 ≤ h w) :
    limitSetOfRadial h =
      Convex.starSetOfSphereFun
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ h u.1) := by
  ext x
  by_cases hx : x = 0
  · subst hx
    exact ⟨fun _ ↦ Convex.zero_mem_starSetOfSphereFun fun u ↦ hh_nonneg u.1 u.2,
      fun _ ↦ zero_mem_limitSetOfRadial h⟩
  · rw [mem_limitSetOfRadial_of_ne_zero hx, Convex.mem_starSetOfSphereFun]
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    refine ⟨fun hle u hu ↦ ?_, fun hs ↦ hs ⟨‖x‖⁻¹ • x, unit_smul_mem_sphere hx⟩
      (smul_inv_smul₀ hnx x).symm⟩
    have hu_eq : u.1 = ‖x‖⁻¹ • x := by
      calc u.1 = ‖x‖⁻¹ • (‖x‖ • u.1) := (inv_smul_smul₀ hnx u.1).symm
        _ = ‖x‖⁻¹ • x := by rw [← hu]
    rwa [hu_eq]

/-- A continuous radial function `h` positive on the unit sphere satisfying
`linftyNorm w ≤ (h w)⁻¹` generates a star body contained in `[-1, 1]^d`. -/
theorem prop_limit_set_properties {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w)
    (h_bound : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, linftyNorm w ≤ (h w)⁻¹) :
    Convex.IsStarBody (limitSetOfRadial h) ∧
      limitSetOfRadial h ⊆ {x | linftyNorm x ≤ 1} := by
  have hstarBody : Convex.IsStarBody (limitSetOfRadial h) := by
    rw [limitSetOfRadial_eq_starSetOfSphereFun fun w hw ↦ (h_pos w hw).le]
    exact Convex.isStarBody_starSetOfSphereFun
      (continuousOn_iff_continuous_domRestrict.mp h_cont) fun u ↦ h_pos u.1 u.2
  refine ⟨hstarBody, fun x hx ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0; simp [linftyNorm_def]
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hw := unit_smul_mem_sphere hx0
    have hhw : 0 < h (‖x‖⁻¹ • x) := h_pos _ hw
    change linftyNorm x ≤ 1
    calc linftyNorm x = linftyNorm (‖x‖ • (‖x‖⁻¹ • x)) := by rw [smul_inv_smul₀ hnx.ne']
      _ = ‖x‖ * linftyNorm (‖x‖⁻¹ • x) := by rw [linftyNorm_smul, abs_of_pos hnx]
      _ ≤ h (‖x‖⁻¹ • x) * (h (‖x‖⁻¹ • x))⁻¹ := mul_le_mul
          ((mem_limitSetOfRadial_of_ne_zero hx0).mp hx) (h_bound _ hw) (linftyNorm_nonneg _) hhw.le
      _ = 1 := mul_inv_cancel₀ hhw.ne'

/-- The radial limit set `limitSetOfRadial h` is star-shaped at `0`. -/
theorem starConvex_limitSetOfRadial {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w)
    (h_bound : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, linftyNorm w ≤ (h w)⁻¹) :
    StarConvex ℝ (0 : EuclideanSpace ℝ (Fin d)) (limitSetOfRadial h) :=
  (prop_limit_set_properties h_cont h_pos h_bound).1.starConvex

/-- The radial limit set `limitSetOfRadial h` is compact. -/
theorem isCompact_limitSetOfRadial {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w)
    (h_bound : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, linftyNorm w ≤ (h w)⁻¹) :
    IsCompact (limitSetOfRadial h) :=
  (prop_limit_set_properties h_cont h_pos h_bound).1.isCompact

/-- Every point of `limitSetOfRadial h` lies coordinatewise in `[-1, 1]`. -/
theorem mem_Icc_of_mem_limitSetOfRadial {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w)
    (h_bound : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, linftyNorm w ≤ (h w)⁻¹)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ limitSetOfRadial h) (i : Fin d) :
    x i ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp ((linftyNorm_le_iff zero_le_one).mp
    ((prop_limit_set_properties h_cont h_pos h_bound).2 hx) i)

/-- Bundles `limitSetOfRadial h` as a `StarBody (EuclideanSpace ℝ (Fin d))`. -/
def starBodyOfRadial {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w)
    (h_bound : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, linftyNorm w ≤ (h w)⁻¹) :
    StarBody (EuclideanSpace ℝ (Fin d)) where
  carrier := limitSetOfRadial h
  isStarBody := (prop_limit_set_properties h_cont h_pos h_bound).1

/-- For any continuous radial function `h` positive on the unit sphere, the topological frontier
of `limitSetOfRadial h` equals `boundaryOfRadial h`. -/
theorem frontier_limitSetOfRadial_eq_boundaryOfRadial {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w) :
    frontier (limitSetOfRadial h) = boundaryOfRadial h := by
  have hsb : Convex.IsStarBody (limitSetOfRadial h) := by
    rw [limitSetOfRadial_eq_starSetOfSphereFun fun w hw ↦ (h_pos w hw).le]
    exact Convex.isStarBody_starSetOfSphereFun
      (continuousOn_iff_continuous_domRestrict.mp h_cont) fun u ↦ h_pos u.1 u.2
  ext x
  rw [frontier_eq_closure_inter_closure, hsb.isCompact.isClosed.closure_eq, mem_inter_iff]
  constructor
  · rintro ⟨hx_mem, hx_cl⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [closure_compl, mem_compl_iff] at hx_cl
      exact hx_cl hsb.zero_mem_interior
    have hle : ‖x‖ ≤ h (‖x‖⁻¹ • x) := (mem_limitSetOfRadial_of_ne_zero hx0).mp hx_mem
    have hge : h (‖x‖⁻¹ • x) ≤ ‖x‖ := by
      by_contra hlt; push Not at hlt
      let U : Set (EuclideanSpace ℝ (Fin d)) := {y | y ≠ 0 ∧ ‖y‖ < h (‖y‖⁻¹ • y)}
      have hU_open : IsOpen U := by
        have hcont_unit : ContinuousOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖⁻¹ • y) ({0}ᶜ) :=
          (continuous_norm.continuousOn.inv₀ fun _ hy ↦ norm_ne_zero_iff.mpr hy).smul
            continuousOn_id
        have h2 : ContinuousOn (fun y : EuclideanSpace ℝ (Fin d) ↦ h (‖y‖⁻¹ • y) - ‖y‖) ({0}ᶜ) :=
          (h_cont.comp hcont_unit fun _ hy ↦ unit_smul_mem_sphere hy).sub
            continuous_norm.continuousOn
        convert h2.isOpen_inter_preimage isOpen_ne (isOpen_Ioi : IsOpen (Ioi (0 : ℝ))) using 1
        ext y; simp [U, sub_pos]
      have hx_intU : x ∈ interior U := by rw [IsOpen.interior_eq hU_open]; exact ⟨hx0, hlt⟩
      have hU_sub : U ⊆ limitSetOfRadial h := fun y hy ↦
        (mem_limitSetOfRadial_of_ne_zero hy.1).mpr hy.2.le
      rw [closure_compl, mem_compl_iff] at hx_cl
      exact hx_cl (interior_mono hU_sub hx_intU)
    refine ⟨‖x‖⁻¹ • x, unit_smul_mem_sphere hx0, ?_⟩
    dsimp only
    rw [← le_antisymm hle hge, smul_inv_smul₀ (norm_pos_iff.mpr hx0).ne']
  · rintro ⟨w, hw, rfl⟩
    refine ⟨boundaryOfRadial_subset_limitSetOfRadial h_pos ⟨w, hw, rfl⟩, ?_⟩
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ (1 + ((n : ℝ) + 1)⁻¹) • (h w • w), fun n ↦ ?_, ?_⟩
    · have hc_gt : 1 < 1 + ((n : ℝ) + 1)⁻¹ := lt_add_of_pos_right 1 (by positivity)
      have hhw : 0 < h w := h_pos w hw
      have hs : 0 < (1 + ((n : ℝ) + 1)⁻¹) * h w := mul_pos (zero_lt_one.trans hc_gt) hhw
      have hpt_ne : (1 + ((n : ℝ) + 1)⁻¹) • (h w • w) ≠ 0 :=
        smul_ne_zero (zero_lt_one.trans hc_gt).ne' (smul_ne_zero hhw.ne' (ne_zero_of_mem_sphere hw))
      rw [mem_compl_iff, mem_limitSetOfRadial_of_ne_zero hpt_ne, not_le]
      have hnorm : ‖(1 + ((n : ℝ) + 1)⁻¹) • (h w • w)‖ = (1 + ((n : ℝ) + 1)⁻¹) * h w := by
        rw [smul_smul, norm_smul, Real.norm_of_nonneg hs.le,
          mem_sphere_zero_iff_norm.mp hw, mul_one]
      have hdir : (((1 + ((n : ℝ) + 1)⁻¹) * h w)⁻¹ •
          ((1 + ((n : ℝ) + 1)⁻¹) • (h w • w))) = w := by
        rw [smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hs.ne', one_smul]
      rw [hnorm, hdir]
      exact lt_mul_of_one_lt_left hhw hc_gt
    · have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (hnat.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).add h0
      rw [add_zero] at h1
      simpa using h1.smul_const (h w • w)

end LimitSetProperties

/-! ### 3. Coordinatewise Scaling Factors and Spherical Homeomorphism $\kappa$ -/

section ScalingAndKappa

/-- Upper coordinatewise scaling bound `b_i^U = sup_{w ∈ S^{d-1}} w_i h(w)`. -/
def bUpper {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) : ℝ :=
  sSup ((fun w ↦ w i * h w) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)

theorem bUpper_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) :
    bUpper h i = sSup ((fun w ↦ w i * h w) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  rfl

/-- Lower coordinatewise scaling bound `b_i^L = inf_{w ∈ S^{d-1}} w_i h(w)`. -/
def bLower {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) : ℝ :=
  sInf ((fun w ↦ w i * h w) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)

theorem bLower_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) :
    bLower h i = sInf ((fun w ↦ w i * h w) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  rfl

/-- Piecewise sign-dependent scaling coefficient `1(0 ≤ t) b_i^U - 1(t < 0) b_i^L`. -/
def scaleCoeff {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) (t : ℝ) : ℝ :=
  if 0 ≤ t then bUpper h i else -bLower h i

theorem scaleCoeff_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) (t : ℝ) :
    scaleCoeff h i t = if 0 ≤ t then bUpper h i else -bLower h i := rfl

@[simp, grind =]
theorem scaleCoeff_of_nonneg {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    {t : ℝ} (ht : 0 ≤ t) : scaleCoeff h i t = bUpper h i :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot

@[simp, grind =]
theorem scaleCoeff_of_neg {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    {t : ℝ} (ht : t < 0) : scaleCoeff h i t = -bLower h i :=
  ite_eq_right_iff.mpr fun hle ↦ absurd ht hle.not_gt

private lemma single_mem_sphere {d : ℕ} (i : Fin d) :
    EuclideanSpace.single i (1 : ℝ) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [mem_sphere_zero_iff_norm, PiLp.norm_single]; simp

private lemma neg_single_mem_sphere {d : ℕ} (i : Fin d) :
    -EuclideanSpace.single i (1 : ℝ) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_neg, PiLp.norm_single]; simp

private lemma isCompact_coordProd {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (i : Fin d) :
    IsCompact ((fun w ↦ w i * h w) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).image_of_continuousOn
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).continuousOn.mul h_cont)

/-- For every coordinate `i`, `bUpper h i > 0`. -/
theorem bUpper_pos {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w) (i : Fin d) :
    0 < bUpper h i := by
  have he : EuclideanSpace.single i (1 : ℝ) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    single_mem_sphere i
  have he_pos : 0 < (EuclideanSpace.single i (1 : ℝ)) i * h (EuclideanSpace.single i 1) := by
    simpa using h_pos _ he
  exact lt_of_lt_of_le he_pos
    (le_csSup (isCompact_coordProd h_cont i).bddAbove ⟨_, he, rfl⟩)

/-- For every coordinate `i`, `bLower h i < 0`. -/
theorem bLower_neg {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w) (i : Fin d) :
    bLower h i < 0 := by
  have he : -EuclideanSpace.single i (1 : ℝ) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    neg_single_mem_sphere i
  have he_neg : (-EuclideanSpace.single i (1 : ℝ)) i * h (-EuclideanSpace.single i 1) < 0 := by
    have h1 : (-EuclideanSpace.single i (1 : ℝ)) i = -1 := by simp
    rw [h1, neg_one_mul, neg_lt_zero]
    exact h_pos _ he
  exact lt_of_le_of_lt (csInf_le (isCompact_coordProd h_cont i).bddBelow ⟨_, he, rfl⟩) he_neg

/-- For every coordinate `i` and scalar `t : ℝ`, `scaleCoeff h i t > 0`. -/
theorem scaleCoeff_pos {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w)
    (i : Fin d) (t : ℝ) : 0 < scaleCoeff h i t := by
  by_cases ht : 0 ≤ t
  · rw [scaleCoeff_of_nonneg h i ht]; exact bUpper_pos h_cont h_pos i
  · rw [scaleCoeff_of_neg h i (lt_of_not_ge ht)]; exact neg_pos.mpr (bLower_neg h_cont h_pos i)

/-- Every `bUpper h i` is attained on the unit sphere. -/
theorem exists_isMaxOn_bUpper {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (i : Fin d) :
    ∃ wU ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, w i * h w ≤ wU i * h wU) ∧
      wU i * h wU = bUpper h i := by
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty := ⟨_, single_mem_sphere i⟩
  obtain ⟨wU, hwU, hmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMaxOn hne
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).continuousOn.mul h_cont)
  exact ⟨wU, hwU, fun w hw ↦ hmax hw, le_antisymm
    (le_csSup (isCompact_coordProd h_cont i).bddAbove ⟨wU, hwU, rfl⟩)
    (csSup_le (hne.image _) fun _ ⟨w, hw, hy⟩ ↦ hy ▸ hmax hw)⟩

/-- Every `bLower h i` is attained on the unit sphere. -/
theorem exists_isMinOn_bLower {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (i : Fin d) :
    ∃ wL ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, wL i * h wL ≤ w i * h w) ∧
      wL i * h wL = bLower h i := by
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty := ⟨_, single_mem_sphere i⟩
  obtain ⟨wL, hwL, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn hne
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).continuousOn.mul h_cont)
  exact ⟨wL, hwL, fun w hw ↦ hmin hw, le_antisymm
    (le_csInf (hne.image _) fun _ ⟨w, hw, hy⟩ ↦ hy ▸ hmin hw)
    (csInf_le (isCompact_coordProd h_cont i).bddBelow ⟨wL, hwL, rfl⟩)⟩

/-- Ambient coordinatewise rescaling map sending `x` to `(x_i / scaleCoeff h i (x_i))_i`. -/
def rescaleCoordVec {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ x i / scaleCoeff h i (x i))

theorem rescaleCoordVec_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rescaleCoordVec h x = WithLp.toLp 2 (fun i ↦ x i / scaleCoeff h i (x i)) := rfl

@[simp, grind =]
theorem rescaleCoordVec_apply {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    rescaleCoordVec h x i = x i / scaleCoeff h i (x i) := rfl

/-- Inverse ambient coordinatewise scaling map sending `y` to `(scaleCoeff h i (y_i) * y_i)_i`. -/
def unscaleCoordVec {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ scaleCoeff h i (y i) * y i)

theorem unscaleCoordVec_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    unscaleCoordVec h y = WithLp.toLp 2 (fun i ↦ scaleCoeff h i (y i) * y i) := rfl

@[simp, grind =]
theorem unscaleCoordVec_apply {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    unscaleCoordVec h y i = scaleCoeff h i (y i) * y i := rfl

@[simp, grind =]
theorem rescaleCoordVec_zero {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    rescaleCoordVec h 0 = 0 := by ext i; simp

@[simp, grind =]
theorem unscaleCoordVec_zero {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    unscaleCoordVec h 0 = 0 := by ext i; simp

private lemma scaleCoeff_smul_pos {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    {c : ℝ} (hc : 0 < c) (t : ℝ) : scaleCoeff h i (c * t) = scaleCoeff h i t := by
  by_cases ht : 0 ≤ t
  · rw [scaleCoeff_of_nonneg h i (mul_nonneg hc.le ht), scaleCoeff_of_nonneg h i ht]
  · rw [scaleCoeff_of_neg h i (mul_neg_of_pos_of_neg hc (lt_of_not_ge ht)),
      scaleCoeff_of_neg h i (lt_of_not_ge ht)]

/-- `rescaleCoordVec h` is positively 1-homogeneous for all nonnegative scalars. -/
theorem rescaleCoordVec_smul_nonneg {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin d)) :
    rescaleCoordVec h (c • x) = c • rescaleCoordVec h x := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · ext i
    simp [scaleCoeff_smul_pos h i hc_pos (x i), mul_div_assoc']

/-- `unscaleCoordVec h` is positively 1-homogeneous for all nonnegative scalars. -/
theorem unscaleCoordVec_smul_nonneg {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (y : EuclideanSpace ℝ (Fin d)) :
    unscaleCoordVec h (c • y) = c • unscaleCoordVec h y := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · ext i
    simp [scaleCoeff_smul_pos h i hc_pos (y i), mul_left_comm]

private lemma continuous_posNegScale {d : ℕ} (i : Fin d) (a b : ℝ) :
    Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ (if 0 ≤ x i then a else b) * x i := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (if 0 ≤ x i then a else b) * x i) =
      fun x ↦ a * max (x i) 0 + b * min (x i) 0 := by
    ext x
    by_cases hx : 0 ≤ x i
    · simp [hx]
    · have hx_lt : x i < 0 := lt_of_not_ge hx
      simp [hx_lt.not_ge, max_eq_right hx_lt.le, min_eq_left hx_lt.le]
  rw [heq]
  have hxi : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ x i :=
    PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i
  exact (continuous_const.mul (hxi.max continuous_const)).add
    (continuous_const.mul (hxi.min continuous_const))

/-- The coordinatewise rescaling map `rescaleCoordVec h` is continuous. -/
@[fun_prop]
theorem continuous_rescaleCoordVec {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    Continuous (rescaleCoordVec h) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ x i / scaleCoeff h i (x i)) =
      fun x ↦ (if 0 ≤ x i then (bUpper h i)⁻¹ else (-bLower h i)⁻¹) * x i := by
    ext x
    by_cases hx : 0 ≤ x i <;> simp [scaleCoeff_def, hx, div_eq_inv_mul]
  rw [heq]
  exact continuous_posNegScale i (bUpper h i)⁻¹ (-bLower h i)⁻¹

/-- The inverse coordinatewise scaling map `unscaleCoordVec h` is continuous. -/
@[fun_prop]
theorem continuous_unscaleCoordVec {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    Continuous (unscaleCoordVec h) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  exact continuous_posNegScale i (bUpper h i) (-bLower h i)

/-- `unscaleCoordVec h` is a left inverse to `rescaleCoordVec h`. -/
theorem unscaleCoordVec_rescaleCoordVec {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w)
    (x : EuclideanSpace ℝ (Fin d)) :
    unscaleCoordVec h (rescaleCoordVec h x) = x := by
  ext i
  have hs : 0 < scaleCoeff h i (x i) := scaleCoeff_pos h_cont h_pos i (x i)
  have hcoeff : scaleCoeff h i (x i / scaleCoeff h i (x i)) = scaleCoeff h i (x i) := by
    by_cases hx : 0 ≤ x i
    · rw [scaleCoeff_of_nonneg h i (div_nonneg hx hs.le), scaleCoeff_of_nonneg h i hx]
    · have hx_lt : x i < 0 := lt_of_not_ge hx
      rw [scaleCoeff_of_neg h i (div_neg_of_neg_of_pos hx_lt hs), scaleCoeff_of_neg h i hx_lt]
  simp [hcoeff, mul_div_cancel₀ _ hs.ne']

/-- `rescaleCoordVec h` is a left inverse to `unscaleCoordVec h`. -/
theorem rescaleCoordVec_unscaleCoordVec {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w)
    (y : EuclideanSpace ℝ (Fin d)) :
    rescaleCoordVec h (unscaleCoordVec h y) = y := by
  ext i
  have hs : 0 < scaleCoeff h i (y i) := scaleCoeff_pos h_cont h_pos i (y i)
  have hcoeff : scaleCoeff h i (scaleCoeff h i (y i) * y i) = scaleCoeff h i (y i) :=
    scaleCoeff_smul_pos h i hs (y i)
  simp [hcoeff, mul_div_cancel_left₀ _ hs.ne']

/-- `rescaleCoordVec h x ≠ 0` iff `x ≠ 0`. -/
theorem rescaleCoordVec_ne_zero_iff {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w)
    {x : EuclideanSpace ℝ (Fin d)} : rescaleCoordVec h x ≠ 0 ↔ x ≠ 0 := by
  refine ⟨fun hne hx ↦ hne (by simp [hx]), fun hx h0 ↦ hx ?_⟩
  simpa [unscaleCoordVec_rescaleCoordVec h_cont h_pos] using congrArg (unscaleCoordVec h) h0

/-- `unscaleCoordVec h y ≠ 0` iff `y ≠ 0`. -/
theorem unscaleCoordVec_ne_zero_iff {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w)
    {y : EuclideanSpace ℝ (Fin d)} : unscaleCoordVec h y ≠ 0 ↔ y ≠ 0 := by
  refine ⟨fun hne hy ↦ hne (by simp [hy]), fun hy h0 ↦ hy ?_⟩
  simpa [rescaleCoordVec_unscaleCoordVec h_cont h_pos] using congrArg (rescaleCoordVec h) h0

/-- The angular rescaling map `κ(w) = rescaleCoordVec h w / ‖rescaleCoordVec h w‖`. -/
def kappa {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (‖rescaleCoordVec h w‖)⁻¹ • rescaleCoordVec h w

theorem kappa_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    kappa h w = (‖rescaleCoordVec h w‖)⁻¹ • rescaleCoordVec h w := rfl

/-- The inverse angular rescaling map `κ⁻¹(u) = unscaleCoordVec h u / ‖unscaleCoordVec h u‖`. -/
def kappaInv {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (‖unscaleCoordVec h u‖)⁻¹ • unscaleCoordVec h u

theorem kappaInv_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    kappaInv h u = (‖unscaleCoordVec h u‖)⁻¹ • unscaleCoordVec h u := rfl

/-- `kappa h` maps the unit sphere into itself. -/
theorem kappa_mem_sphere {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    kappa h w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  unit_smul_mem_sphere ((rescaleCoordVec_ne_zero_iff h_cont h_pos).mpr (ne_zero_of_mem_sphere hw))

/-- `kappaInv h` maps the unit sphere into itself. -/
theorem kappaInv_mem_sphere {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    kappaInv h u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  unit_smul_mem_sphere ((unscaleCoordVec_ne_zero_iff h_cont h_pos).mpr (ne_zero_of_mem_sphere hu))

/-- `kappaInv h` is a left inverse to `kappa h` on the unit sphere. -/
theorem kappaInv_kappa {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    kappaInv h (kappa h w) = w := by
  have hr : 0 < ‖rescaleCoordVec h w‖ :=
    norm_pos_iff.mpr ((rescaleCoordVec_ne_zero_iff h_cont h_pos).mpr (ne_zero_of_mem_sphere hw))
  have hun : unscaleCoordVec h (kappa h w) = (‖rescaleCoordVec h w‖)⁻¹ • w := by
    rw [kappa_def, unscaleCoordVec_smul_nonneg h (inv_nonneg.mpr hr.le),
      unscaleCoordVec_rescaleCoordVec h_cont h_pos]
  have hnorm : ‖unscaleCoordVec h (kappa h w)‖ = (‖rescaleCoordVec h w‖)⁻¹ := by
    rw [hun, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      mem_sphere_zero_iff_norm.mp hw, mul_one]
  rw [kappaInv_def, hnorm, hun, inv_inv, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

/-- `kappaInv h` is a right inverse to `kappa h` on the unit sphere. -/
theorem kappa_kappaInv {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    kappa h (kappaInv h u) = u := by
  have hs : 0 < ‖unscaleCoordVec h u‖ :=
    norm_pos_iff.mpr ((unscaleCoordVec_ne_zero_iff h_cont h_pos).mpr (ne_zero_of_mem_sphere hu))
  have hre : rescaleCoordVec h (kappaInv h u) = (‖unscaleCoordVec h u‖)⁻¹ • u := by
    rw [kappaInv_def, rescaleCoordVec_smul_nonneg h (inv_nonneg.mpr hs.le),
      rescaleCoordVec_unscaleCoordVec h_cont h_pos]
  have hnorm : ‖rescaleCoordVec h (kappaInv h u)‖ = (‖unscaleCoordVec h u‖)⁻¹ := by
    rw [hre, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      mem_sphere_zero_iff_norm.mp hu, mul_one]
  rw [kappa_def, hnorm, hre, inv_inv, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

/-- `kappa h` is continuous on the unit sphere. -/
theorem continuousOn_kappa {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w) :
    ContinuousOn (kappa h) (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ((continuous_norm.comp (continuous_rescaleCoordVec h)).continuousOn.inv₀ fun _ hw ↦
    norm_ne_zero_iff.mpr ((rescaleCoordVec_ne_zero_iff h_cont h_pos).mpr
      (ne_zero_of_mem_sphere hw))).smul (continuous_rescaleCoordVec h).continuousOn

/-- `kappaInv h` is continuous on the unit sphere. -/
theorem continuousOn_kappaInv {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w) :
    ContinuousOn (kappaInv h) (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ((continuous_norm.comp (continuous_unscaleCoordVec h)).continuousOn.inv₀ fun _ hu ↦
    norm_ne_zero_iff.mpr ((unscaleCoordVec_ne_zero_iff h_cont h_pos).mpr
      (ne_zero_of_mem_sphere hu))).smul (continuous_unscaleCoordVec h).continuousOn

/-- Self-homeomorphism of `Metric.sphere 0 1` induced by `kappa h` and `kappaInv h`. -/
def kappaEquiv {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 where
  toFun w := ⟨kappa h w.1, kappa_mem_sphere h_cont h_pos w.2⟩
  invFun u := ⟨kappaInv h u.1, kappaInv_mem_sphere h_cont h_pos u.2⟩
  left_inv w := Subtype.ext (kappaInv_kappa h_cont h_pos w.2)
  right_inv u := Subtype.ext (kappa_kappaInv h_cont h_pos u.2)
  continuous_toFun :=
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_kappa h_cont h_pos)).subtype_mk _
  continuous_invFun :=
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_kappaInv h_cont h_pos)).subtype_mk _

@[simp, grind =]
theorem coe_kappaEquiv_apply {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w)
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (kappaEquiv h_cont h_pos w : EuclideanSpace ℝ (Fin d)) = kappa h w.1 := rfl

@[simp, grind =]
theorem coe_kappaEquiv_symm_apply {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ((kappaEquiv h_cont h_pos).symm u : EuclideanSpace ℝ (Fin d)) = kappaInv h u.1 := rfl

/-- `kappa h` restricts to a bijection of `Metric.sphere 0 1` onto itself. -/
theorem bijOn_kappa {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w) :
    Set.BijOn (kappa h) (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ⟨fun _ hw ↦ kappa_mem_sphere h_cont h_pos hw, fun w₁ hw₁ w₂ hw₂ heq ↦ by
      calc w₁ = kappaInv h (kappa h w₁) := (kappaInv_kappa h_cont h_pos hw₁).symm
        _ = kappaInv h (kappa h w₂) := by rw [heq]
        _ = w₂ := kappaInv_kappa h_cont h_pos hw₂,
    fun u hu ↦ ⟨kappaInv h u, kappaInv_mem_sphere h_cont h_pos hu, kappa_kappaInv h_cont h_pos hu⟩⟩

/-- `kappaEquiv h_cont h_pos` is a bijection on `Metric.sphere 0 1`. -/
theorem lem_kappa_bijective {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w) :
    Function.Bijective (kappaEquiv h_cont h_pos) :=
  (kappaEquiv h_cont h_pos).bijective

end ScalingAndKappa

/-! ### 4. Rescaled Boundary, Gauge Function $\tilde{g}$, and Limit-Set Validity -/

section RescaledGauge

/-- Rescaled boundary point `h w • rescaleCoordVec h w` corresponding to `w` on the sphere. -/
def rescaledPoint {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  h w • rescaleCoordVec h w

theorem rescaledPoint_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : rescaledPoint h w = h w • rescaleCoordVec h w := rfl

/-- The rescaled boundary set `{rescaledPoint h w | w ∈ sphere 0 1}`. -/
def rescaledBoundary {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  rescaledPoint h '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

theorem rescaledBoundary_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    rescaledBoundary h = rescaledPoint h '' Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := rfl

/-- The rescaled gauge function `‖rescaledPoint h (kappaInv h w)‖⁻¹` on the unit sphere. -/
def tildeG {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖rescaledPoint h (kappaInv h w)‖)⁻¹

theorem tildeG_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    tildeG h w = (‖rescaledPoint h (kappaInv h w)‖)⁻¹ := rfl

/-- Radial function `(tildeG h w)⁻¹` associated with the rescaled limit set. -/
def rescaledRadialFun {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ := (tildeG h w)⁻¹

theorem rescaledRadialFun_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : rescaledRadialFun h w = (tildeG h w)⁻¹ := rfl

/-- The rescaled limit set `limitSetOfRadial (rescaledRadialFun h)`. -/
def rescaledLimitSet {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := limitSetOfRadial (rescaledRadialFun h)

theorem rescaledLimitSet_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    rescaledLimitSet h = limitSetOfRadial (rescaledRadialFun h) := rfl

/-- Positively 1-homogeneous extension of `tildeG h` to `EuclideanSpace ℝ (Fin d)`. -/
def rescaledGauge {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := ‖x‖ * tildeG h (‖x‖⁻¹ • x)

theorem rescaledGauge_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : rescaledGauge h x = ‖x‖ * tildeG h (‖x‖⁻¹ • x) := rfl

/-- `rescaledPoint h w` is nonzero and points in direction `kappa h w` for `w ∈ sphere 0 1`. -/
theorem rescaledPoint_eq_norm_smul_kappa {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    0 < ‖rescaledPoint h w‖ ∧ rescaledPoint h w = ‖rescaledPoint h w‖ • kappa h w := by
  have hhw : 0 < h w := h_pos w hw
  have hnorm_re : 0 < ‖rescaleCoordVec h w‖ :=
    norm_pos_iff.mpr ((rescaleCoordVec_ne_zero_iff h_cont h_pos).mpr (ne_zero_of_mem_sphere hw))
  have hnorm_pt : ‖rescaledPoint h w‖ = h w * ‖rescaleCoordVec h w‖ := by
    rw [rescaledPoint_def, norm_smul, Real.norm_of_nonneg hhw.le]
  refine ⟨by rw [hnorm_pt]; exact mul_pos hhw hnorm_re, ?_⟩
  rw [hnorm_pt, kappa_def, smul_smul, mul_assoc, mul_inv_cancel₀ hnorm_re.ne', mul_one,
    rescaledPoint_def]

/-- For every `u ∈ sphere 0 1`, `rescaledPoint h (kappaInv h u) = (tildeG h u)⁻¹ • u`. -/
theorem rescaledPoint_kappaInv_eq_inv_tildeG_smul {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    rescaledPoint h (kappaInv h u) = (tildeG h u)⁻¹ • u := by
  have h_eq := (rescaledPoint_eq_norm_smul_kappa h_cont h_pos
    (kappaInv_mem_sphere h_cont h_pos hu)).2
  rw [kappa_kappaInv h_cont h_pos hu] at h_eq
  simpa [tildeG_def] using h_eq

/-- On the unit sphere, `tildeG h` is strictly positive. -/
theorem tildeG_pos {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    0 < tildeG h w :=
  inv_pos.mpr
    (rescaledPoint_eq_norm_smul_kappa h_cont h_pos (kappaInv_mem_sphere h_cont h_pos hw)).1

/-- On the unit sphere, `tildeG h` is continuous. -/
theorem continuousOn_tildeG {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w) :
    ContinuousOn (tildeG h) (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hkInv := continuousOn_kappaInv h_cont h_pos
  have h_pt : ContinuousOn (fun w ↦ rescaledPoint h (kappaInv h w))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (h_cont.comp hkInv fun _ hw ↦ kappaInv_mem_sphere h_cont h_pos hw).smul
      ((continuous_rescaleCoordVec h).continuousOn.comp hkInv (mapsTo_univ _ _))
  exact (continuous_norm.continuousOn.comp h_pt (mapsTo_univ _ _)).inv₀ fun _ hw ↦
    (rescaledPoint_eq_norm_smul_kappa h_cont h_pos (kappaInv_mem_sphere h_cont h_pos hw)).1.ne'

/-- On the unit sphere, `rescaledRadialFun h` is strictly positive. -/
theorem rescaledRadialFun_pos {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    0 < rescaledRadialFun h w := inv_pos.mpr (tildeG_pos h_cont h_pos hw)

/-- On the unit sphere, `rescaledRadialFun h` is continuous. -/
theorem continuousOn_rescaledRadialFun {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w) :
    ContinuousOn (rescaledRadialFun h) (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  (continuousOn_tildeG h_cont h_pos).inv₀ fun _ hw ↦ (tildeG_pos h_cont h_pos hw).ne'

private lemma abs_rescaledPoint_apply_le_one {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (i : Fin d) : |rescaledPoint h w i| ≤ 1 := by
  have hhw : 0 < h w := h_pos w hw
  have h_apply : rescaledPoint h w i = (w i * h w) / scaleCoeff h i (w i) := by
    simp only [rescaledPoint_def, PiLp.smul_apply, smul_eq_mul, rescaleCoordVec_apply]; ring
  rw [h_apply]
  by_cases hwi : 0 ≤ w i
  · have hb_pos : 0 < bUpper h i := bUpper_pos h_cont h_pos i
    rw [scaleCoeff_of_nonneg h i hwi, abs_div, abs_of_nonneg (mul_nonneg hwi hhw.le),
      abs_of_pos hb_pos]
    exact (div_le_one hb_pos).mpr
      (le_csSup (isCompact_coordProd h_cont i).bddAbove ⟨w, hw, rfl⟩)
  · have hwi_lt : w i < 0 := lt_of_not_ge hwi
    have hb_neg : bLower h i < 0 := bLower_neg h_cont h_pos i
    rw [scaleCoeff_of_neg h i hwi_lt, abs_div, abs_of_neg (mul_neg_of_neg_of_pos hwi_lt hhw),
      abs_of_pos (neg_pos.mpr hb_neg)]
    exact (div_le_one (neg_pos.mpr hb_neg)).mpr
      (neg_le_neg (csInf_le (isCompact_coordProd h_cont i).bddBelow ⟨w, hw, rfl⟩))

/-- Every point of `rescaledBoundary h` lies in `[-1, 1]^d`. -/
theorem rescaledBoundary_subset_unitHypercube {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w) :
    rescaledBoundary h ⊆ {x | linftyNorm x ≤ 1} := by
  rintro _ ⟨w, hw, rfl⟩
  exact (linftyNorm_le_iff zero_le_one).mpr (abs_rescaledPoint_apply_le_one h_cont h_pos hw)

/-- The radial boundary and rescaled boundary are in explicit bijection via
`x ↦ rescaledPoint h (‖x‖⁻¹ • x)`; `rescaledBoundary h ⊆ [-1, 1]^d`; and in every coordinate `i`,
`rescaledBoundary h` attains both `1` and `-1`. -/
theorem prop_rescaling {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w) :
    ((∃ e : boundaryOfRadial h ≃ rescaledBoundary h,
        ∀ x : boundaryOfRadial h, (e x : EuclideanSpace ℝ (Fin d)) =
          rescaledPoint h (‖x.1‖⁻¹ • x.1)) ∧
      Set.BijOn (fun x ↦ rescaledPoint h (‖x‖⁻¹ • x))
        (boundaryOfRadial h) (rescaledBoundary h)) ∧
    rescaledBoundary h ⊆ {x | linftyNorm x ≤ 1} ∧
    (∀ i : Fin d, (∃ x ∈ rescaledBoundary h, x i = 1) ∧
      (∃ x ∈ rescaledBoundary h, x i = -1)) := by
  have hbij : Set.BijOn (fun x ↦ rescaledPoint h (‖x‖⁻¹ • x))
      (boundaryOfRadial h) (rescaledBoundary h) := by
    refine ⟨fun x ⟨w, hw, hx⟩ ↦ ?_, ?_, ?_⟩
    · subst hx; dsimp only; rw [inv_norm_smul_radial hw (h_pos w hw)]; exact ⟨w, hw, rfl⟩
    · rintro x₁ ⟨w₁, hw₁, rfl⟩ x₂ ⟨w₂, hw₂, rfl⟩ heq
      dsimp only at heq
      rw [inv_norm_smul_radial hw₁ (h_pos w₁ hw₁),
        inv_norm_smul_radial hw₂ (h_pos w₂ hw₂)] at heq
      have hkp1 := rescaledPoint_eq_norm_smul_kappa h_cont h_pos hw₁
      have hkp2 := rescaledPoint_eq_norm_smul_kappa h_cont h_pos hw₂
      have hk_eq : kappa h w₁ = kappa h w₂ := by
        have hk1 : ‖rescaledPoint h w₁‖⁻¹ • rescaledPoint h w₁ = kappa h w₁ := by
          conv_lhs => arg 2; rw [hkp1.2]
          rw [smul_smul, inv_mul_cancel₀ hkp1.1.ne', one_smul]
        have hk2 : ‖rescaledPoint h w₂‖⁻¹ • rescaledPoint h w₂ = kappa h w₂ := by
          conv_lhs => arg 2; rw [hkp2.2]
          rw [smul_smul, inv_mul_cancel₀ hkp2.1.ne', one_smul]
        rw [← hk1, ← hk2, heq]
      rw [(bijOn_kappa h_cont h_pos).injOn hw₁ hw₂ hk_eq]
    · rintro y ⟨w, hw, rfl⟩
      refine ⟨h w • w, ⟨w, hw, rfl⟩, ?_⟩
      dsimp only; rw [inv_norm_smul_radial hw (h_pos w hw)]
  refine ⟨⟨⟨hbij.equiv _, fun _ ↦ rfl⟩, hbij⟩,
    rescaledBoundary_subset_unitHypercube h_cont h_pos, fun i ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨wU, hwU, -, hwU_eq⟩ := exists_isMaxOn_bUpper h_cont i
    have hb_pos : 0 < bUpper h i := bUpper_pos h_cont h_pos i
    have hwU_pos : 0 < wU i := pos_of_mul_pos_left (hwU_eq.symm ▸ hb_pos) (h_pos wU hwU).le
    refine ⟨rescaledPoint h wU, ⟨wU, hwU, rfl⟩, ?_⟩
    simp only [rescaledPoint_def, PiLp.smul_apply, smul_eq_mul, rescaleCoordVec_apply,
      scaleCoeff_of_nonneg h i hwU_pos.le]
    calc h wU * (wU i / bUpper h i) = (wU i * h wU) / bUpper h i := by ring
      _ = 1 := by rw [hwU_eq, div_self hb_pos.ne']
  · obtain ⟨wL, hwL, -, hwL_eq⟩ := exists_isMinOn_bLower h_cont i
    have hb_neg : bLower h i < 0 := bLower_neg h_cont h_pos i
    have hwL_neg : wL i < 0 := neg_of_mul_neg_left (hwL_eq.symm ▸ hb_neg) (h_pos wL hwL).le
    refine ⟨rescaledPoint h wL, ⟨wL, hwL, rfl⟩, ?_⟩
    simp only [rescaledPoint_def, PiLp.smul_apply, smul_eq_mul, rescaleCoordVec_apply,
      scaleCoeff_of_neg h i hwL_neg]
    calc h wL * (wL i / -bLower h i) = -(wL i * h wL) / bLower h i := by ring
      _ = -1 := by rw [hwL_eq, neg_div, div_self hb_neg.ne]

/-- Every point of `rescaledBoundary h` lies coordinatewise in `[-1, 1]`. -/
theorem mem_Icc_of_mem_rescaledBoundary {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ rescaledBoundary h) (i : Fin d) :
    x i ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp ((linftyNorm_le_iff zero_le_one).mp
    (rescaledBoundary_subset_unitHypercube h_cont h_pos hx) i)

/-- In every coordinate `i`, the supremum of `x i` over `rescaledBoundary h` equals `1`. -/
theorem sSup_coord_rescaledBoundary {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w) (i : Fin d) :
    sSup {x i | x ∈ rescaledBoundary h} = 1 := by
  obtain ⟨x, hx, hxi⟩ := ((prop_rescaling h_cont h_pos).2.2 i).1
  refine le_antisymm ?_ (le_csSup ⟨1, ?_⟩ ⟨x, hx, hxi⟩)
  · exact csSup_le ⟨1, x, hx, hxi⟩ fun _ ⟨y, hy, hyi⟩ ↦
      hyi ▸ (mem_Icc_of_mem_rescaledBoundary h_cont h_pos hy i).2
  · rintro _ ⟨y, hy, rfl⟩
    exact (mem_Icc_of_mem_rescaledBoundary h_cont h_pos hy i).2

/-- In every coordinate `i`, the infimum of `x i` over `rescaledBoundary h` equals `-1`. -/
theorem sInf_coord_rescaledBoundary {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w) (i : Fin d) :
    sInf {x i | x ∈ rescaledBoundary h} = -1 := by
  obtain ⟨x, hx, hxi⟩ := ((prop_rescaling h_cont h_pos).2.2 i).2
  refine le_antisymm (csInf_le ⟨-1, ?_⟩ ⟨x, hx, hxi⟩) ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact (mem_Icc_of_mem_rescaledBoundary h_cont h_pos hy i).1
  · exact le_csInf ⟨-1, x, hx, hxi⟩ fun _ ⟨y, hy, hyi⟩ ↦
      hyi ▸ (mem_Icc_of_mem_rescaledBoundary h_cont h_pos hy i).1

private lemma tildeG_kappa_eq_linftyNorm_of_abs_eq_one {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {i : Fin d} (habs : |rescaledPoint h w i| = 1) :
    tildeG h (kappa h w) = linftyNorm (kappa h w) := by
  have hlinfty_eq1 : linftyNorm (rescaledPoint h w) = 1 :=
    le_antisymm (rescaledBoundary_subset_unitHypercube h_cont h_pos ⟨w, hw, rfl⟩)
      (habs.symm.trans_le (abs_apply_le_linftyNorm _ i))
  have hk : kappa h w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    kappa_mem_sphere h_cont h_pos hw
  have hpt : rescaledPoint h w = (tildeG h (kappa h w))⁻¹ • kappa h w := by
    have h1 := rescaledPoint_kappaInv_eq_inv_tildeG_smul h_cont h_pos hk
    rwa [kappaInv_kappa h_cont h_pos hw] at h1
  have hgt : 0 < tildeG h (kappa h w) := tildeG_pos h_cont h_pos hk
  exact eq_of_inv_mul_eq_one
    (by rw [← abs_of_pos (inv_pos.mpr hgt), ← linftyNorm_smul, ← hpt, hlinfty_eq1])

/-- `tildeG h` satisfies `linftyNorm w ≤ tildeG h w` everywhere on the unit sphere, and equals
`linftyNorm (kappa h w)` at every coordinatewise maximizer and minimizer of `w ↦ w_i * h(w)`. -/
theorem corol_rescaled_gauge_estimate {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w) :
    (∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, linftyNorm w ≤ tildeG h w) ∧
    (∀ i : Fin d,
      (∀ wU ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, wU i * h wU = bUpper h i →
        tildeG h (kappa h wU) = linftyNorm (kappa h wU)) ∧
      (∀ wL ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, wL i * h wL = bLower h i →
        tildeG h (kappa h wL) = linftyNorm (kappa h wL))) := by
  have hlower : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      linftyNorm w ≤ tildeG h w := fun w hw ↦ by
    have hgt : 0 < tildeG h w := tildeG_pos h_cont h_pos hw
    have hmem : (tildeG h w)⁻¹ • w ∈ rescaledBoundary h := by
      rw [← rescaledPoint_kappaInv_eq_inv_tildeG_smul h_cont h_pos hw]
      exact ⟨kappaInv h w, kappaInv_mem_sphere h_cont h_pos hw, rfl⟩
    have hle1 : linftyNorm ((tildeG h w)⁻¹ • w) ≤ 1 :=
      rescaledBoundary_subset_unitHypercube h_cont h_pos hmem
    rw [linftyNorm_smul, abs_of_pos (inv_pos.mpr hgt)] at hle1
    exact (inv_mul_le_one₀ hgt).mp hle1
  refine ⟨hlower, fun i ↦ ⟨fun wU hwU hwU_eq ↦ ?_, fun wL hwL hwL_eq ↦ ?_⟩⟩
  · have hb_pos : 0 < bUpper h i := bUpper_pos h_cont h_pos i
    have hwU_pos : 0 < wU i := pos_of_mul_pos_left (hwU_eq.symm ▸ hb_pos) (h_pos wU hwU).le
    have hcoord : rescaledPoint h wU i = 1 := by
      simp only [rescaledPoint_def, PiLp.smul_apply, smul_eq_mul, rescaleCoordVec_apply,
        scaleCoeff_of_nonneg h i hwU_pos.le]
      calc h wU * (wU i / bUpper h i) = (wU i * h wU) / bUpper h i := by ring
        _ = 1 := by rw [hwU_eq, div_self hb_pos.ne']
    exact tildeG_kappa_eq_linftyNorm_of_abs_eq_one h_cont h_pos hwU (by rw [hcoord, abs_one])
  · have hb_neg : bLower h i < 0 := bLower_neg h_cont h_pos i
    have hwL_neg : wL i < 0 := neg_of_mul_neg_left (hwL_eq.symm ▸ hb_neg) (h_pos wL hwL).le
    have hcoord : rescaledPoint h wL i = -1 := by
      simp only [rescaledPoint_def, PiLp.smul_apply, smul_eq_mul, rescaleCoordVec_apply,
        scaleCoeff_of_neg h i hwL_neg]
      calc h wL * (wL i / -bLower h i) = -(wL i * h wL) / bLower h i := by ring
        _ = -1 := by rw [hwL_eq, neg_div, div_self hb_neg.ne]
    exact tildeG_kappa_eq_linftyNorm_of_abs_eq_one h_cont h_pos hwL
      (by rw [hcoord, abs_neg, abs_one])

/-- `rescaledBoundary h` equals `boundaryOfRadial (rescaledRadialFun h)`. -/
theorem rescaledBoundary_eq_boundaryOfRadial {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w) :
    rescaledBoundary h = boundaryOfRadial (rescaledRadialFun h) := by
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨kappa h w, kappa_mem_sphere h_cont h_pos hw, ?_⟩
    have h1 := rescaledPoint_kappaInv_eq_inv_tildeG_smul h_cont h_pos
      (kappa_mem_sphere h_cont h_pos hw)
    rw [kappaInv_kappa h_cont h_pos hw] at h1
    dsimp only; rw [rescaledRadialFun_def, ← h1]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨kappaInv h u, kappaInv_mem_sphere h_cont h_pos hu, ?_⟩
    dsimp only
    rw [rescaledRadialFun_def, ← rescaledPoint_kappaInv_eq_inv_tildeG_smul h_cont h_pos hu]

/-- For any continuous positive radial function `h` on the unit sphere (without prior `1/h ≥ ‖·‖_∞`
assumption), `rescaledLimitSet h` is a star body in `[-1, 1]^d` hitting `1` and `-1` in every
coordinate. -/
theorem corol_all_properties {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w) :
    Convex.IsStarBody (rescaledLimitSet h) ∧
    rescaledLimitSet h ⊆ {x | linftyNorm x ≤ 1} ∧
    (∀ i : Fin d, (∃ x ∈ rescaledLimitSet h, x i = 1) ∧
      (∃ x ∈ rescaledLimitSet h, x i = -1)) := by
  have hrad_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      0 < rescaledRadialFun h w := fun _ hw ↦ rescaledRadialFun_pos h_cont h_pos hw
  have hrad_bound : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      linftyNorm w ≤ (rescaledRadialFun h w)⁻¹ := fun w hw ↦ by
    rw [rescaledRadialFun_def, inv_inv]
    exact (corol_rescaled_gauge_estimate h_cont h_pos).1 w hw
  obtain ⟨hsb, hsub⟩ :=
    prop_limit_set_properties (continuousOn_rescaledRadialFun h_cont h_pos) hrad_pos hrad_bound
  have hbd_sub : rescaledBoundary h ⊆ rescaledLimitSet h := by
    rw [rescaledBoundary_eq_boundaryOfRadial h_cont h_pos, rescaledLimitSet_def]
    exact boundaryOfRadial_subset_limitSetOfRadial hrad_pos
  refine ⟨hsb, hsub, fun i ↦ ?_⟩
  obtain ⟨⟨xU, hxU_mem, hxU_eq⟩, ⟨xL, hxL_mem, hxL_eq⟩⟩ := (prop_rescaling h_cont h_pos).2.2 i
  exact ⟨⟨xU, hbd_sub hxU_mem, hxU_eq⟩, ⟨xL, hbd_sub hxL_mem, hxL_eq⟩⟩

/-- Bundles `rescaledLimitSet h` as a `StarBody (EuclideanSpace ℝ (Fin d))`. -/
def rescaledStarBody {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w) :
    StarBody (EuclideanSpace ℝ (Fin d)) where
  carrier := rescaledLimitSet h
  isStarBody := (corol_all_properties h_cont h_pos).1

/-- `rescaledGauge h` is nonnegative everywhere. -/
theorem rescaledGauge_nonneg {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ rescaledGauge h x := by
  by_cases hx : x = 0
  · subst hx; simp [rescaledGauge_def]
  · rw [rescaledGauge_def]
    exact mul_nonneg (norm_nonneg x) (tildeG_pos h_cont h_pos (unit_smul_mem_sphere hx)).le

@[simp, grind =]
theorem rescaledGauge_zero {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    rescaledGauge h 0 = 0 := by simp [rescaledGauge_def]

/-- `rescaledGauge h` agrees with `tildeG h` on the unit sphere. -/
theorem rescaledGauge_eq_tildeG_on_sphere {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    rescaledGauge h w = tildeG h w := by
  rw [rescaledGauge_def, mem_sphere_zero_iff_norm.mp hw, inv_one, one_smul, one_mul]

/-- Positive 1-homogeneity of `rescaledGauge h`. -/
theorem rescaledGauge_smul_pos {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ (Fin d)) :
    rescaledGauge h (c • x) = c * rescaledGauge h x := by
  conv_lhs => rw [rescaledGauge_def]
  rw [norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul, mul_comm c⁻¹ ‖x‖⁻¹,
    mul_assoc ‖x‖⁻¹ c⁻¹ c, inv_mul_cancel₀ hc.ne', mul_one, mul_assoc, ← rescaledGauge_def]

/-- `rescaledGauge h` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_rescaledGauge {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w) :
    Continuous (rescaledGauge h) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    by_cases hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty
    · obtain ⟨w₀, _, hw₀⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMaxOn
        hne (continuousOn_tildeG h_cont h_pos)
      have hM : 0 < tildeG h w₀ :=
        lt_of_lt_of_le (tildeG_pos h_cont h_pos hne.some_mem) (hw₀ hne.some_mem)
      rw [Metric.continuousAt_iff]
      refine fun ε hε ↦ ⟨ε / tildeG h w₀, div_pos hε hM, fun y hy ↦ ?_⟩
      rw [dist_zero_right] at hy
      rw [rescaledGauge_zero, dist_zero_right,
        Real.norm_of_nonneg (rescaledGauge_nonneg h_cont h_pos y)]
      by_cases hy0 : y = 0
      · simpa [hy0] using hε
      · calc rescaledGauge h y = ‖y‖ * tildeG h (‖y‖⁻¹ • y) := rfl
          _ ≤ ‖y‖ * tildeG h w₀ :=
              mul_le_mul_of_nonneg_left (hw₀ (unit_smul_mem_sphere hy0)) (norm_nonneg y)
          _ < (ε / tildeG h w₀) * tildeG h w₀ := mul_lt_mul_of_pos_right hy hM
          _ = ε := div_mul_cancel₀ ε hM.ne'
    · have heq : rescaledGauge h = fun _ ↦ 0 := funext fun y ↦ by
        have hy0 : y = 0 := by by_contra hne0; exact hne ⟨‖y‖⁻¹ • y, unit_smul_mem_sphere hne0⟩
        rw [hy0, rescaledGauge_zero]
      rw [heq]; exact continuousAt_const
  · have hcont_unit : ContinuousOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖⁻¹ • y) ({0}ᶜ) :=
      (continuous_norm.continuousOn.inv₀ fun _ hy ↦ norm_ne_zero_iff.mpr hy).smul continuousOn_id
    exact (continuous_norm.continuousOn.mul ((continuousOn_tildeG h_cont h_pos).comp hcont_unit
      fun _ hy ↦ unit_smul_mem_sphere hy)).continuousAt (isOpen_ne.mem_nhds hx)

/-- `rescaledLimitSet h` equals `limitSet (rescaledGauge h)`. -/
theorem limitSet_rescaledGauge_eq {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w) :
    limitSet (rescaledGauge h) = rescaledLimitSet h := by
  ext x
  by_cases hx : x = 0
  · subst hx; simp [mem_limitSet_iff, rescaledLimitSet_def]
  · rw [mem_limitSet_iff, rescaledLimitSet_def, mem_limitSetOfRadial_of_ne_zero hx,
      rescaledRadialFun_def, rescaledGauge_def,
      ← le_div_iff₀ (tildeG_pos h_cont h_pos (unit_smul_mem_sphere hx)), one_div]

/-- `rescaledBoundary h` equals `unitLevelSet (rescaledGauge h)`. -/
theorem unitLevelSet_rescaledGauge_eq {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w) :
    unitLevelSet (rescaledGauge h) = rescaledBoundary h := by
  ext x
  constructor
  · intro hx
    rw [mem_unitLevelSet_iff] at hx
    have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
    have hnorm_eq : ‖x‖ = (tildeG h (‖x‖⁻¹ • x))⁻¹ := by
      rw [rescaledGauge_def] at hx; exact eq_inv_of_mul_eq_one_left hx
    rw [rescaledBoundary_eq_boundaryOfRadial h_cont h_pos]
    refine ⟨‖x‖⁻¹ • x, unit_smul_mem_sphere hx0, ?_⟩
    dsimp only; rw [rescaledRadialFun_def, ← hnorm_eq, smul_inv_smul₀ (norm_pos_iff.mpr hx0).ne']
  · intro hx
    rw [rescaledBoundary_eq_boundaryOfRadial h_cont h_pos] at hx
    rcases hx with ⟨w, hw, rfl⟩
    rw [mem_unitLevelSet_iff, rescaledGauge_smul_pos h (rescaledRadialFun_pos h_cont h_pos hw) w,
      rescaledGauge_eq_tildeG_on_sphere h hw, rescaledRadialFun_def,
      inv_mul_cancel₀ (tildeG_pos h_cont h_pos hw).ne']

/-- The rescaled boundary `rescaledBoundary h` equals `unitLevelSet (rescaledGauge h)` and
`frontier (rescaledLimitSet h)`, lies in `[-1, 1]^d`, and attains `±1` in every coordinate. -/
theorem remark_rescaled_boundary_valid {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_cont : ContinuousOn h (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (h_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < h w) :
    rescaledBoundary h = unitLevelSet (rescaledGauge h) ∧
    rescaledBoundary h = frontier (rescaledLimitSet h) ∧
    rescaledBoundary h ⊆ {x | linftyNorm x ≤ 1} ∧
    (∀ i : Fin d, (∃ x ∈ rescaledBoundary h, x i = 1) ∧
      (∃ x ∈ rescaledBoundary h, x i = -1)) := by
  refine ⟨(unitLevelSet_rescaledGauge_eq h_cont h_pos).symm, ?_,
    (prop_rescaling h_cont h_pos).2.1, (prop_rescaling h_cont h_pos).2.2⟩
  rw [rescaledLimitSet_def,
    frontier_limitSetOfRadial_eq_boundaryOfRadial (continuousOn_rescaledRadialFun h_cont h_pos)
      (fun _ hw ↦ rescaledRadialFun_pos h_cont h_pos hw),
    rescaledBoundary_eq_boundaryOfRadial h_cont h_pos]

end RescaledGauge

end Papers.arxiv_2406_19936

end
