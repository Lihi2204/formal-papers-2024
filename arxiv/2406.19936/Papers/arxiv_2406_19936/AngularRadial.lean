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

public import PaperLib.Probability.ExtremeValue.AngularDependence
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Distributions.Exponential.Basic
import Mathlib.Probability.Distributions.Exponential


/-!
# Angular-Radial Decomposition and Exponential–Laplace Gauge Equivalence

Formalization of Sections 2.1 and 2.2 (including Proposition 2.1, Remark 1, and Appendix B.1) of
Murphy-Barltrop, Majumder, and Richards (2024), *Deep Learning of Multivariate Extremes via a
Geometric Representation* (`arXiv:2406.19936v2`).

## Main declarations

* `Papers.«arxiv-2406.19936».radialAngularEquiv`,
  `Papers.«arxiv-2406.19936».radialAngularHomeomorph`,
  `Papers.«arxiv-2406.19936».bijective_radialAngular`:
  radial-angular homeomorphism and bijection on $\mathbb{R}^d \setminus \{0\}$.
* `Papers.«arxiv-2406.19936».limitSet_segment_subset`,
  `Papers.«arxiv-2406.19936».unitLevelSet_eq_radial`,
  `Papers.«arxiv-2406.19936».unitLevelSet_eq_sphere_smul_inv`,
  `Papers.«arxiv-2406.19936».mem_unitLevelSet_of_abs_coord_eq_one`:
  geometric properties of limit sets $\mathcal{G}$ and unit-level sets $\partial \mathcal{G}$.
* `Papers.«arxiv-2406.19936».expToLaplaceVec`,
  `Papers.«arxiv-2406.19936».laplaceToExpVec`,
  `Papers.«arxiv-2406.19936».density_exp_laplace_eq`:
  componentwise exponential–Laplace transformation and exact joint density relation on
  $(\log 2, \infty)^d$.
* `Papers.«arxiv-2406.19936».prop_gauge_exp_laplace`,
  `Papers.«arxiv-2406.19936».remark_gauge_exp_laplace_unitLevelSet`,
  `Papers.«arxiv-2406.19936».remark_exp_adf_transfers_to_laplace_gauge`:
  Proposition 2.1 (equality of Laplace and exponential gauges on $\mathcal{S}_+^{d-1}$) and
  Remark 1 (equality of positive-orthant unit-level sets and transfer of Nolde–Wadsworth
  Proposition 3.3).

## Source correspondence

`main_JASA.tex` (`arXiv:2406.19936v2`):
- Section 2.1 (`\label{sec:the:overview}`): `radialAngularEquiv`, `radialAngularHomeomorph`,
  `bijective_radialAngular`, `limitSet_segment_subset`, `unitLevelSet_eq_radial`,
  `unitLevelSet_eq_sphere_smul_inv`, `mem_unitLevelSet_of_abs_coord_eq_one`.
- Section 2.2, Proposition 2.1 (`\label{prop:gauge_exp_laplace}`, Appendix B.1
  `\label{proof:prop:gauge_exp_laplace}`), Remark 1: `expToLaplaceVec`,
  `laplaceToExpVec`, `density_exp_laplace_eq`, `prop_gauge_exp_laplace`,
  `prop_gauge_exp_laplace_of_exp_marginals`, `rayScaleCoeff_eq_of_eqOn_positiveUnitSphere`,
  `remark_gauge_exp_laplace_unitLevelSet`, `remark_laplace_adf_eq_linftyNorm_mul_inv_rayScale`,
  `remark_exp_adf_transfers_to_laplace_gauge`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2406_19936

/-! ### Section 2.1: Angular-Radial Decomposition and Geometric Properties -/

section AngularRadialDecomp

/-- Angular-radial homeomorphism between `ℝ^d \ {0}` and `sphere 0 1 × (0, ∞)`. -/
def radialAngularEquiv (d : ℕ) :
    ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) ≃ₜ
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Set.Ioi (0 : ℝ)) :=
  homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))

/-- First coordinate of `radialAngularEquiv` is `‖x‖⁻¹ • x`. -/
@[simp]
theorem radialAngularEquiv_apply_fst_coe {d : ℕ}
    (x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) :
    ((radialAngularEquiv d x).1 : EuclideanSpace ℝ (Fin d)) =
      ‖(x : EuclideanSpace ℝ (Fin d))‖⁻¹ • (x : EuclideanSpace ℝ (Fin d)) := by
  simp [radialAngularEquiv]

/-- Second coordinate of `radialAngularEquiv` is `‖x‖`. -/
@[simp]
theorem radialAngularEquiv_apply_snd_coe {d : ℕ}
    (x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) :
    ((radialAngularEquiv d x).2 : ℝ) = ‖(x : EuclideanSpace ℝ (Fin d))‖ := by
  simp [radialAngularEquiv]

/-- Explicit action of `radialAngularEquiv` sending `x ≠ 0` to `(‖x‖⁻¹ • x, ‖x‖)`. -/
theorem radialAngularEquiv_apply {d : ℕ}
    (x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) :
    radialAngularEquiv d x =
      (⟨‖(x : EuclideanSpace ℝ (Fin d))‖⁻¹ • (x : EuclideanSpace ℝ (Fin d)),
          mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)])⟩,
       ⟨‖(x : EuclideanSpace ℝ (Fin d))‖,
          Set.mem_Ioi.mpr (norm_pos_iff.mpr x.2)⟩) := by
  ext <;> simp

/-- Underlying vector of `(radialAngularEquiv d).symm (w, r)` is `r • w`. -/
@[simp]
theorem radialAngularEquiv_symm_apply_coe {d : ℕ}
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Set.Ioi (0 : ℝ)) :
    ((radialAngularEquiv d).symm p : EuclideanSpace ℝ (Fin d)) =
      (p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d)) :=
  rfl

/-- Explicit action of `(radialAngularEquiv d).symm` sending `(w, r)` to `r • w`. -/
theorem radialAngularEquiv_symm_apply {d : ℕ}
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (r : Set.Ioi (0 : ℝ)) :
    (radialAngularEquiv d).symm (w, r) =
      ⟨(r : ℝ) • (w : EuclideanSpace ℝ (Fin d)),
        smul_ne_zero (Set.mem_Ioi.mp r.2).ne' fun h0 ↦
          one_ne_zero (by simpa [h0] using mem_sphere_zero_iff_norm.mp w.2 : (1 : ℝ) = 0)⟩ := by
  ext
  simp

/-- Radial-angular homeomorphism `t(x) = (‖x‖, x / ‖x‖)` in the paper's `(R, W)` ordering. -/
def radialAngularHomeomorph (d : ℕ) :
    ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) ≃ₜ
      (Set.Ioi (0 : ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  (radialAngularEquiv d).trans (Homeomorph.prodComm _ _)

/-- Radial component `R = ‖x‖` of a nonzero vector `x ∈ ℝ^d \ {0}`. -/
def toRadius {d : ℕ} (x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) : Set.Ioi (0 : ℝ) :=
  (radialAngularHomeomorph d x).1

/-- Angular component `W = ‖x‖⁻¹ • x` of a nonzero vector `x ∈ ℝ^d \ {0}`. -/
def toAngle {d : ℕ} (x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  (radialAngularHomeomorph d x).2

/-- The radius component equals `‖x‖`. -/
@[simp]
theorem toRadius_coe {d : ℕ} (x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) :
    (toRadius x : ℝ) = ‖(x : EuclideanSpace ℝ (Fin d))‖ := by
  simp [toRadius, radialAngularHomeomorph]

/-- The angle component equals `‖x‖⁻¹ • x`. -/
@[simp]
theorem toAngle_coe {d : ℕ} (x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) :
    (toAngle x : EuclideanSpace ℝ (Fin d)) =
      ‖(x : EuclideanSpace ℝ (Fin d))‖⁻¹ • (x : EuclideanSpace ℝ (Fin d)) := by
  simp [toAngle, radialAngularHomeomorph]

/-- Reconstruction identity `X = R W` from the radial-angular decomposition. -/
theorem radialAngular_reconstruct {d : ℕ}
    (x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) :
    (toRadius x : ℝ) • (toAngle x : EuclideanSpace ℝ (Fin d)) =
      (x : EuclideanSpace ℝ (Fin d)) := by
  simp only [toRadius_coe, toAngle_coe, smul_smul]
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr x.2), one_smul]

/-- Bijectivity of `t(x) = (‖x‖, ‖x‖⁻¹ • x)` from `ℝ^d \ {0}` onto `(0, ∞) × sphere 0 1`. -/
theorem bijective_radialAngular (d : ℕ) :
    Function.Bijective
      (fun x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) ↦
        ((⟨‖(x : EuclideanSpace ℝ (Fin d))‖,
            Set.mem_Ioi.mpr (norm_pos_iff.mpr x.2)⟩ : Set.Ioi (0 : ℝ)),
         (⟨‖(x : EuclideanSpace ℝ (Fin d))‖⁻¹ • (x : EuclideanSpace ℝ (Fin d)),
            mem_sphere_zero_iff_norm.mpr (by
              rw [norm_smul, norm_inv, norm_norm,
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)])⟩ :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))) := by
  have heq :
      (fun x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) ↦
        ((⟨‖(x : EuclideanSpace ℝ (Fin d))‖,
            Set.mem_Ioi.mpr (norm_pos_iff.mpr x.2)⟩ : Set.Ioi (0 : ℝ)),
         (⟨‖(x : EuclideanSpace ℝ (Fin d))‖⁻¹ • (x : EuclideanSpace ℝ (Fin d)),
            mem_sphere_zero_iff_norm.mpr (by
              rw [norm_smul, norm_inv, norm_norm,
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)])⟩ :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))) =
        radialAngularHomeomorph d := by
    ext x <;> simp [radialAngularHomeomorph]
  rw [heq]
  exact (radialAngularHomeomorph d).bijective

end AngularRadialDecomp

section LimitSetGeometry

private lemma map_zero_of_homog {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_hom : ∀ ⦃c : ℝ⦄, 0 < c → ∀ x, g (c • x) = c * g x) : g 0 = 0 := by
  have h := hg_hom two_pos 0
  rw [smul_zero] at h
  linarith

private lemma smul_nonneg_of_homog {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_hom : ∀ ⦃c : ℝ⦄, 0 < c → ∀ x, g (c • x) = c * g x)
    {c : ℝ} (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin d)) :
    g (c • x) = c * g x := by
  rcases hc.eq_or_lt with rfl | hpos
  · simp [map_zero_of_homog hg_hom]
  · exact hg_hom hpos x

/-- For any nonnegative, positively 1-homogeneous function `g`, `0 ∈ limitSet g`, `g 0 < 1`,
and the line segment `[0, x]` lies in `limitSet g` whenever `x ∈ limitSet g`. -/
theorem limitSet_segment_subset_of_homog {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_hom : ∀ ⦃c : ℝ⦄, 0 < c → ∀ x, g (c • x) = c * g x) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ limitSet g ∧
      g 0 < 1 ∧
      ∀ x ∈ limitSet g, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (0 : EuclideanSpace ℝ (Fin d)) + t • x ∈ limitSet g := by
  have hg0 : g 0 = 0 := map_zero_of_homog hg_hom
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_limitSet_iff, hg0]; exact zero_le_one
  · rw [hg0]; exact zero_lt_one
  · intro x hx t ht
    rw [zero_add, mem_limitSet_iff, smul_nonneg_of_homog hg_hom ht.1]
    calc t * g x ≤ 1 * g x := mul_le_mul_of_nonneg_right ht.2 (hg_nonneg x)
      _ = g x := one_mul _
      _ ≤ 1 := hx

/-- Under `HasGaugeConvergence f g`, `0 ∈ limitSet g`, `g 0 < 1`, and for every `x ∈ limitSet g`
and `t ∈ [0, 1]`, `0 + t • x ∈ limitSet g`. -/
theorem limitSet_segment_subset {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasGaugeConvergence f g) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ limitSet g ∧
      g 0 < 1 ∧
      ∀ x ∈ limitSet g, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (0 : EuclideanSpace ℝ (Fin d)) + t • x ∈ limitSet g := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_limitSet_iff, hg.map_zero]; exact zero_le_one
  · rw [hg.map_zero]; exact zero_lt_one
  · intro x hx t ht
    rw [zero_add]
    exact (starConvex_zero_iff.mp hg.starConvex_limitSet) hx ht.1 ht.2

/-- Radial-angular reformulation of the unit-level set whenever `g 0 ≠ 1`:
`∂G = {r • w | r > 0, w ∈ sphere 0 1, g (r • w) = 1}`. -/
theorem unitLevelSet_eq_radial {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg0 : g 0 ≠ 1) :
    unitLevelSet g =
      {r • w | (r : ℝ) (_ : 0 < r) (w : EuclideanSpace ℝ (Fin d))
        (_ : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
        (_ : g (r • w) = 1)} := by
  ext x
  constructor
  · intro hx
    have hx0 : x ≠ 0 := by
      intro h0
      rw [mem_unitLevelSet_iff, h0] at hx
      exact hg0 hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    refine ⟨‖x‖, hnx, ‖x‖⁻¹ • x, ?_, ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hnx.ne']
    · rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
      exact hx
    · rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
  · rintro ⟨r, _, w, _, hrw, rfl⟩
    exact hrw

/-- When `g` is positively 1-homogeneous and strictly positive on `sphere 0 1`,
`unitLevelSet g = { (g w)⁻¹ • w | w ∈ sphere 0 1 }`. -/
theorem unitLevelSet_eq_sphere_smul_inv {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_hom : ∀ ⦃c : ℝ⦄, 0 < c → ∀ x, g (c • x) = c * g x)
    (hg_pos : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, 0 < g w) :
    unitLevelSet g =
      (fun w : EuclideanSpace ℝ (Fin d) ↦ (g w)⁻¹ • w) ''
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  have hg0 : g 0 ≠ 1 := by
    rw [map_zero_of_homog hg_hom]
    exact zero_ne_one
  rw [unitLevelSet_eq_radial hg0]
  ext x
  constructor
  · rintro ⟨r, hr, w, hw, hrw, rfl⟩
    refine ⟨w, hw, ?_⟩
    rw [hg_hom hr w] at hrw
    have hgw : 0 < g w := hg_pos w hw
    have hr_eq : r = (g w)⁻¹ := by
      calc r = (r * g w) * (g w)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hgw.ne', mul_one]
        _ = 1 * (g w)⁻¹ := by rw [hrw]
        _ = (g w)⁻¹ := one_mul _
    rw [hr_eq]
  · rintro ⟨w, hw, rfl⟩
    have hgw : 0 < g w := hg_pos w hw
    refine ⟨(g w)⁻¹, inv_pos.mpr hgw, w, hw, ?_, rfl⟩
    rw [hg_hom (inv_pos.mpr hgw) w, inv_mul_cancel₀ hgw.ne']

/-- Containment `limitSet g ⊆ [-1, 1]^d` implies `‖x‖_∞ ≤ g x` for every nonnegative,
positively 1-homogeneous function `g`. -/
theorem linftyNorm_le_of_limitSet_subset_of_homog {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_hom : ∀ ⦃c : ℝ⦄, 0 < c → ∀ x, g (c • x) = c * g x)
    (hsub : limitSet g ⊆ {x | linftyNorm x ≤ 1}) (x : EuclideanSpace ℝ (Fin d)) :
    linftyNorm x ≤ g x := by
  by_cases hx : x = 0
  · subst hx
    simp [linftyNorm_def, map_zero_of_homog hg_hom]
  · have hinfty : 0 < linftyNorm x := linftyNorm_pos_of_ne_zero hx
    by_contra hlt
    push Not at hlt
    have hc_pos : 0 < (linftyNorm x + g x) / 2 := by
      linarith [hg_nonneg x]
    let t : ℝ := ((linftyNorm x + g x) / 2)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr hc_pos
    have hmem : t • x ∈ limitSet g := by
      rw [mem_limitSet_iff, hg_hom ht_pos]
      dsimp [t]
      rw [inv_mul_le_iff₀ hc_pos, mul_one]
      linarith
    have hle1 := hsub hmem
    change linftyNorm (t • x) ≤ 1 at hle1
    rw [linftyNorm_smul, abs_of_pos ht_pos] at hle1
    dsimp [t] at hle1
    rw [inv_mul_le_iff₀ hc_pos, mul_one] at hle1
    linarith

/-- If `limitSet g ⊆ [-1, 1]^d` for a nonnegative positively 1-homogeneous `g`, any point
`x ∈ limitSet g` attaining `|x i| = 1` in some coordinate lies on the boundary `unitLevelSet g`. -/
theorem mem_unitLevelSet_of_abs_coord_eq_one {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_hom : ∀ ⦃c : ℝ⦄, 0 < c → ∀ x, g (c • x) = c * g x)
    (hsub : limitSet g ⊆ {x | linftyNorm x ≤ 1})
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ limitSet g)
    {i : Fin d} (hi : |x i| = 1) :
    x ∈ unitLevelSet g := by
  have h1 : 1 ≤ linftyNorm x := hi ▸ abs_apply_le_linftyNorm x i
  have h2 : linftyNorm x ≤ g x := linftyNorm_le_of_limitSet_subset_of_homog hg_nonneg hg_hom hsub x
  exact le_antisymm hx (h1.trans h2)

end LimitSetGeometry

/-! ### Section 2.2 & Appendix B.1: Exponential–Laplace Gauge Equivalence -/

section ExpLaplaceVector

/-- The all-ones vector `(1, ..., 1) ∈ ℝ^d`. -/
def onesVec {d : ℕ} : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))

/-- Coordinate evaluation of `onesVec`. -/
@[simp]
theorem onesVec_apply {d : ℕ} (i : Fin d) : onesVec (d := d) i = 1 :=
  rfl

/-- Componentwise probability integral transform `Exp(1)^d → Laplace(0, 1)^d`. -/
def expToLaplaceVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ expToLaplace (x i))

/-- Coordinate evaluation of `expToLaplaceVec`. -/
@[simp]
theorem expToLaplaceVec_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    expToLaplaceVec x i = expToLaplace (x i) :=
  rfl

/-- Componentwise inverse probability integral transform `Laplace(0, 1)^d → Exp(1)^d`. -/
def laplaceToExpVec {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ laplaceToExp (y i))

/-- Coordinate evaluation of `laplaceToExpVec`. -/
@[simp]
theorem laplaceToExpVec_apply {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    laplaceToExpVec y i = laplaceToExp (y i) :=
  rfl

/-- `expToLaplaceVec` is Borel measurable on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem measurable_expToLaplaceVec {d : ℕ} : Measurable (expToLaplaceVec (d := d)) := by
  change Measurable ((MeasurableEquiv.toLp 2 (Fin d → ℝ)) ∘
    (fun x : EuclideanSpace ℝ (Fin d) ↦ fun i : Fin d ↦ expToLaplace (x i)))
  refine (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp ?_
  exact measurable_pi_iff.mpr fun i ↦
    measurable_expToLaplace.comp (PiLp.continuous_apply 2 _ i).measurable

/-- `laplaceToExpVec` is Borel measurable on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem measurable_laplaceToExpVec {d : ℕ} : Measurable (laplaceToExpVec (d := d)) := by
  change Measurable ((MeasurableEquiv.toLp 2 (Fin d → ℝ)) ∘
    (fun y : EuclideanSpace ℝ (Fin d) ↦ fun i : Fin d ↦ laplaceToExp (y i)))
  refine (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp ?_
  exact measurable_pi_iff.mpr fun i ↦
    measurable_laplaceToExp.comp (PiLp.continuous_apply 2 _ i).measurable

/-- On `{x | ∀ i, log 2 < x i}`, `expToLaplaceVec` reduces to the shift `x - (log 2) • onesVec`. -/
theorem expToLaplaceVec_of_log_two_lt {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin d, Real.log 2 < x i) :
    expToLaplaceVec x = x - (Real.log 2) • onesVec := by
  ext i
  simp [expToLaplace_of_gt (hx i)]

/-- Coordinatewise monotonicity equivalence between `expToLaplaceVec` and `laplaceToExpVec`
for vectors with strictly positive coordinates. -/
theorem expToLaplaceVec_le_iff {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin d, 0 < x i) :
    (∀ i : Fin d, expToLaplaceVec x i ≤ y i) ↔ ∀ i : Fin d, x i ≤ laplaceToExpVec y i := by
  refine forall_congr' fun i ↦ ?_
  simp only [expToLaplaceVec_apply, laplaceToExpVec_apply]
  exact expToLaplace_le_iff (hx i)

/-- Every coordinate of `laplaceToExpVec y` is strictly positive. -/
theorem laplaceToExpVec_pos {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    0 < laplaceToExpVec y i :=
  laplaceToExp_pos (y i)

/-- `laplaceToExpVec` is a left inverse to `expToLaplaceVec` on `(0, ∞)^d`. -/
theorem leftInvOn_laplaceToExpVec {d : ℕ} :
    Set.LeftInvOn (laplaceToExpVec (d := d)) expToLaplaceVec {x | ∀ i : Fin d, 0 < x i} := by
  intro x hx
  ext i
  exact leftInvOn_laplaceToExp (hx i)

/-- `laplaceToExpVec` is a right inverse to `expToLaplaceVec` on all of `ℝ^d`. -/
theorem rightInvOn_laplaceToExpVec {d : ℕ} :
    Set.RightInvOn (laplaceToExpVec (d := d)) expToLaplaceVec Set.univ := by
  intro y _
  ext i
  exact rightInvOn_laplaceToExp (Set.mem_univ (y i))

/-- A random vector whose coordinate marginals all have unit exponential law `expMeasure 1`
takes strictly positive values in every coordinate almost surely. -/
theorem ae_pos_of_marginal_expMeasure {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X_E : Ω → EuclideanSpace ℝ (Fin d)}
    (hXE : ∀ i : Fin d, HasLaw (fun ω ↦ X_E ω i) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, ∀ i : Fin d, 0 < X_E ω i := by
  rw [ae_all_iff]
  intro i
  exact TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hXE i)

/-- If `X_E` has unit exponential marginals and `X = expToLaplaceVec ∘ X_E` a.e., then every
coordinate marginal of `X` has the standard Laplace law `laplaceMeasure 0 1`. -/
theorem hasLaw_marginal_laplace_of_exp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X_E X : Ω → EuclideanSpace ℝ (Fin d)}
    (hXE : ∀ i : Fin d, HasLaw (fun ω ↦ X_E ω i) (expMeasure 1) P)
    (hX : ∀ᵐ ω ∂P, X ω = expToLaplaceVec (X_E ω)) (i : Fin d) :
    HasLaw (fun ω ↦ X ω i) (TauCeti.Probability.laplaceMeasure 0 1) P := by
  have hl := hasLaw_expToLaplace (hXE i)
  refine hl.congr ?_
  filter_upwards [hX] with ω hω
  simp [hω]

end ExpLaplaceVector

section DensityAndGaugeEquivalence

/-- Unit-Jacobian density shift relation: if `X_E` takes positive coordinates a.e. and
`X = expToLaplaceVec (X_E)` a.e., with joint densities `fE` and `f` continuous on
`{x | ∀ i, log 2 < x i}` and `{x | ∀ i, 0 < x i}` respectively, then
`fE x = f (x - log 2 • onesVec)` for every `x` with all coordinates `> log 2`. -/
theorem density_exp_laplace_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X_E X : Ω → EuclideanSpace ℝ (Fin d)}
    {fE f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hXE : AEMeasurable X_E P)
    (hae : ∀ᵐ ω ∂P, (∀ i : Fin d, 0 < X_E ω i) ∧ X ω = expToLaplaceVec (X_E ω))
    (hmapE : P.map X_E = volume.withDensity (fun x ↦ ENNReal.ofReal (fE x)))
    (hmap : P.map X = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hfE_nonneg : ∀ x, 0 ≤ fE x) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hfE_cont : ContinuousOn fE {x | ∀ i : Fin d, Real.log 2 < x i})
    (hf_cont : ContinuousOn f {x | ∀ i : Fin d, 0 < x i})
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin d, Real.log 2 < x i) :
    fE x = f (x - (Real.log 2) • onesVec) := by
  let c : EuclideanSpace ℝ (Fin d) := (Real.log 2) • onesVec
  let U : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ i : Fin d, Real.log 2 < y i}
  let V : Set (EuclideanSpace ℝ (Fin d)) := {z | ∀ i : Fin d, 0 < z i}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ i : Fin d, {y | Real.log 2 < y i} by ext; simp [U]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
  have hX_ae : AEMeasurable X P :=
    (measurable_expToLaplaceVec.comp_aemeasurable hXE).congr (hae.mono fun _ h ↦ h.2.symm)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open x hx
  have h_sub_V : ∀ {y : EuclideanSpace ℝ (Fin d)}, y ∈ U → y - c ∈ V := by
    intro y hy i
    have hcoord : (y - c) i = y i - Real.log 2 := by simp [c]
    rw [hcoord]
    linarith [hy i]
  have hball_eq_int : ∀ {δ : ℝ}, 0 < δ → δ < r →
      IntegrableOn fE (Metric.ball x δ) ∧
      IntegrableOn (fun y ↦ f (y - c)) (Metric.ball x δ) ∧
      ∫ y in Metric.ball x δ, fE y = ∫ y in Metric.ball x δ, f (y - c) := by
    intro δ hδ_pos hδ_lt
    let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x δ
    have hB_sub_U : B ⊆ U := (Metric.ball_subset_ball hδ_lt.le).trans hr_sub
    have hcB_sub_U : Metric.closedBall x δ ⊆ U :=
      (Metric.closedBall_subset_ball hδ_lt).trans hr_sub
    let B' : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball (x - c) δ
    have h_shift_image : (fun y ↦ y - c) '' B = B' := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa [B, B', dist_eq_norm] using hy
      · intro hz
        refine ⟨z + c, ?_, add_sub_cancel_right z c⟩
        simpa [B, B', dist_eq_norm, sub_eq_add_neg, add_assoc] using hz
    have h_shift_preimage : (fun y ↦ y - c) ⁻¹' B' = B := by
      ext y
      simp [B, B', dist_eq_norm]
    have hae_mem : X_E ⁻¹' B =ᵐ[P] X ⁻¹' B' := by
      filter_upwards [hae] with ω ⟨hω_pos, hω_eq⟩
      change X_E ω ∈ B ↔ X ω ∈ B'
      refine ⟨fun hXE_mem ↦ ?_, fun hX_mem ↦ ?_⟩
      · have hU_mem : ∀ i, Real.log 2 < X_E ω i := hB_sub_U hXE_mem
        have hX_shift : X ω = X_E ω - c := by
          rw [hω_eq, expToLaplaceVec_of_log_two_lt hU_mem]
        rw [← h_shift_image, hX_shift]
        exact mem_image_of_mem _ hXE_mem
      · have hX_img : X ω ∈ (fun y ↦ y - c) '' B := h_shift_image ▸ hX_mem
        obtain ⟨y, hyB, hy_eq⟩ := hX_img
        have hX_pos : ∀ i, 0 < X ω i := by
          rw [← hy_eq]
          exact h_sub_V (hB_sub_U hyB)
        have hXE_log : ∀ i, Real.log 2 < X_E ω i := fun i ↦ by
          by_contra hle
          push Not at hle
          have hnonpos := (expToLaplace_nonpos_iff (hω_pos i)).mpr hle
          have hXi : X ω i = expToLaplace (X_E ω i) := by rw [hω_eq]; rfl
          linarith [hX_pos i]
        have hX_shift : X ω = X_E ω - c := by
          rw [hω_eq, expToLaplaceVec_of_log_two_lt hXE_log]
        rw [hX_shift] at hy_eq
        exact (sub_left_inj.mp hy_eq) ▸ hyB
    have hmeas_eq : (P.map X_E) B = (P.map X) B' := by
      rw [Measure.map_apply_of_aemeasurable hXE measurableSet_ball,
        Measure.map_apply_of_aemeasurable hX_ae measurableSet_ball]
      exact measure_congr (show X_E ⁻¹' Metric.ball x δ =ᵐ[P] X ⁻¹' Metric.ball (x - c) δ from
        hae_mem)
    rw [hmapE, hmap, withDensity_apply _ measurableSet_ball,
      withDensity_apply _ measurableSet_ball] at hmeas_eq
    have htrans : (∫⁻ z in B', ENNReal.ofReal (f z)) =
        ∫⁻ y in B, ENNReal.ofReal (f (y - c)) := by
      have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ (-c) +ᵥ y)
          volume volume :=
        measurePreserving_vadd (-c) volume
      have heq_pre : (fun y : EuclideanSpace ℝ (Fin d) ↦ (-c) +ᵥ y) ⁻¹' B' = B := by
        ext y
        simp only [mem_preimage, vadd_eq_add, neg_add_eq_sub]
        rw [← h_shift_preimage]
        rfl
      have hset := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft (-c))
        (fun z ↦ ENNReal.ofReal (f z)) B'
      rw [heq_pre] at hset
      refine hset.symm.trans ?_
      congr 1 with y
      simp [vadd_eq_add, neg_add_eq_sub]
    rw [htrans] at hmeas_eq
    have hfE_int : IntegrableOn fE B :=
      ((hfE_cont.mono hcB_sub_U).integrableOn_compact (isCompact_closedBall x δ)).mono_set
        Metric.ball_subset_closedBall
    have hf_shift_cont : ContinuousOn (fun y ↦ f (y - c)) (Metric.closedBall x δ) :=
      hf_cont.comp (continuous_id.sub continuous_const).continuousOn fun y hy ↦
        h_sub_V (hcB_sub_U hy)
    have hf_int : IntegrableOn (fun y ↦ f (y - c)) B :=
      (hf_shift_cont.integrableOn_compact (isCompact_closedBall x δ)).mono_set
        Metric.ball_subset_closedBall
    rw [← ofReal_integral_eq_lintegral_ofReal hfE_int (ae_of_all _ fun _ ↦ hfE_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun _ ↦ hf_nonneg _)] at hmeas_eq
    refine ⟨hfE_int, hf_int, (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg measurableSet_ball fun _ _ ↦ hfE_nonneg _)
      (setIntegral_nonneg measurableSet_ball fun _ _ ↦ hf_nonneg _)).mp hmeas_eq⟩
  by_contra hne
  have hcontE_at : ContinuousAt fE x := hfE_cont.continuousAt (hU_open.mem_nhds hx)
  have hcont_at : ContinuousAt (fun y ↦ f (y - c)) x := by
    have hV_open : IsOpen V := by
      rw [show V = ⋂ i : Fin d, {z | 0 < z i} by ext; simp [V]]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
    exact ContinuousAt.comp (g := f) (f := fun y ↦ y - c)
      (hf_cont.continuousAt (hV_open.mem_nhds (h_sub_V hx)))
      (continuous_sub_right c).continuousAt
  have hdiff_cont : ContinuousAt (fun y ↦ fE y - f (y - c)) x := hcontE_at.sub hcont_at
  let ε : ℝ := |fE x - f (x - c)| / 2
  have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hdiff_cont ε hε
  let δ : ℝ := min δ₀ (r / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos hr_pos)
  have hδ_lt : δ < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
  obtain ⟨hfE_int, hf_int, hint_eq⟩ := hball_eq_int hδ_pos hδ_lt
  let s : ℝ := if fE x < f (x - c) then -1 else 1
  have hs_val : s * (fE x - f (x - c)) = |fE x - f (x - c)| := by
    dsimp only [s]
    split_ifs with hlt
    · rw [abs_of_neg (sub_neg.mpr hlt)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hlt)), one_mul]
  have hs_abs : |s| = 1 := by
    dsimp only [s]
    split_ifs <;> norm_num
  have hpos_on : ∀ y ∈ Metric.ball x δ, ε ≤ s * (fE y - f (y - c)) := by
    intro y hy
    have hdist := hδ₀ (lt_of_lt_of_le hy (min_le_left _ _))
    rw [Real.dist_eq] at hdist
    have hbound : |s * (fE y - f (y - c)) - 2 * ε| < ε := by
      have hdiff_eq : s * (fE y - f (y - c)) - 2 * ε =
          s * ((fE y - f (y - c)) - (fE x - f (x - c))) := by
        calc s * (fE y - f (y - c)) - 2 * ε
            = s * (fE y - f (y - c)) - s * (fE x - f (x - c)) := by
              rw [hs_val]; dsimp only [ε]; ring
          _ = s * ((fE y - f (y - c)) - (fE x - f (x - c))) := by ring
      rw [hdiff_eq, abs_mul, hs_abs, one_mul]
      exact hdist
    linarith [(abs_lt.mp hbound).1]
  have hvol_pos : 0 < (volume (Metric.ball x δ)).toReal :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hδ_pos)).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  have hsub_int : ε * (volume (Metric.ball x δ)).toReal ≤
      ∫ y in Metric.ball x δ, s * (fE y - f (y - c)) := by
    calc ε * (volume (Metric.ball x δ)).toReal
        = ∫ _ in Metric.ball x δ, ε := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
      _ ≤ ∫ y in Metric.ball x δ, s * (fE y - f (y - c)) :=
          setIntegral_mono_on
            (integrableOn_const (C := ε) (hs := Metric.isBounded_ball.measure_lt_top.ne))
            ((hfE_int.sub hf_int).const_mul s) measurableSet_ball hpos_on
  have hzero : ∫ y in Metric.ball x δ, s * (fE y - f (y - c)) = 0 := by
    rw [integral_const_mul, integral_sub hfE_int hf_int, hint_eq, sub_self, mul_zero]
  nlinarith

/-- If `X_E` takes positive coordinates a.e. and `X = expToLaplaceVec (X_E)` a.e., with joint
densities `fE` continuous on `{x | ∀ i, log 2 < x i}` and `f` continuous on `{x | ∀ i, 0 < x i}`
satisfying `HasGaugeConvergence f g` and `HasPosGaugeConvergence fE gE`, then `g w = gE w` for
every strictly positive unit vector `w ∈ positiveUnitSphere d`. -/
theorem prop_gauge_exp_laplace {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X_E X : Ω → EuclideanSpace ℝ (Fin d)}
    {fE f gE g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hXE : AEMeasurable X_E P)
    (hae : ∀ᵐ ω ∂P, (∀ i : Fin d, 0 < X_E ω i) ∧ X ω = expToLaplaceVec (X_E ω))
    (hmapE : P.map X_E = volume.withDensity (fun x ↦ ENNReal.ofReal (fE x)))
    (hmap : P.map X = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hfE_nonneg : ∀ x, 0 ≤ fE x) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hfE_cont : ContinuousOn fE {x | ∀ i : Fin d, Real.log 2 < x i})
    (hf_cont : ContinuousOn f {x | ∀ i : Fin d, 0 < x i})
    (hg : HasGaugeConvergence f g) (hgE : HasPosGaugeConvergence fE gE)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ positiveUnitSphere d) :
    g w = gE w := by
  let c : EuclideanSpace ℝ (Fin d) := (Real.log 2) • onesVec
  let tStar : ℝ → ℝ := fun t ↦ ‖t • w - c‖
  let wStar : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (tStar t)⁻¹ • (t • w - c)
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw.1
  have htStar_top : Tendsto tStar atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun M ↦ ?_
    refine ⟨max M 0 + ‖c‖, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := by linarith [le_max_right M 0, norm_nonneg c]
    have hnorm : ‖t • w‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht0, hw_norm, mul_one]
    have h2 : ‖t • w‖ - ‖c‖ ≤ ‖t • w - c‖ := norm_sub_norm_le (t • w) c
    dsimp only [tStar]
    linarith [le_max_left M 0]
  have hvec_tend : Tendsto (fun t : ℝ ↦ w - t⁻¹ • c) atTop (𝓝 w) := by
    simpa using (tendsto_const_nhds (x := w)).sub ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const c)
  have htStar_div_tend : Tendsto (fun t ↦ tStar t / t) atTop (𝓝 1) := by
    have hnorm_tend : Tendsto (fun t : ℝ ↦ ‖w - t⁻¹ • c‖) atTop (𝓝 ‖w‖) :=
      hvec_tend.norm
    rw [hw_norm] at hnorm_tend
    refine hnorm_tend.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [tStar]
    have hw_eq : t⁻¹ • (t • w) = w := by
      rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    calc ‖w - t⁻¹ • c‖
        = ‖t⁻¹ • (t • w - c)‖ := by rw [smul_sub, hw_eq]
      _ = ‖t • w - c‖ / t := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_eq_div]
  have hwStar_tend : Tendsto wStar atTop (𝓝 w) := by
    have hinv_tend : Tendsto (fun t : ℝ ↦ (tStar t / t)⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) :=
      htStar_div_tend.inv₀ one_ne_zero
    rw [inv_one] at hinv_tend
    have hsmul_tend := hinv_tend.smul hvec_tend
    rw [one_smul] at hsmul_tend
    refine hsmul_tend.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), htStar_top.eventually_gt_atTop 0] with t ht _
    dsimp only [wStar]
    have htw_eq : t • (t⁻¹ • c) = c := by
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    calc (tStar t / t)⁻¹ • (w - t⁻¹ • c)
        = (t / tStar t) • (w - t⁻¹ • c) := by rw [inv_div]
      _ = ((tStar t)⁻¹ * t) • (w - t⁻¹ • c) := by rw [div_eq_mul_inv, mul_comm]
      _ = (tStar t)⁻¹ • (t • (w - t⁻¹ • c)) := by rw [← smul_smul]
      _ = (tStar t)⁻¹ • (t • w - c) := by rw [smul_sub, htw_eq]
  have hcomp_tend :
      Tendsto (fun t ↦ -Real.log (f ((tStar t) • (wStar t))) / tStar t) atTop (𝓝 (g w)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hU := Metric.tendstoUniformlyOn_iff.mp hg.tendstoUniformlyOn_sphere (ε / 2) (half_pos hε)
    have ht_unif := htStar_top.eventually hU
    have hw_cont := (hg.continuous_gauge.tendsto w).comp hwStar_tend
    have hw_close := Metric.tendsto_nhds.mp hw_cont (ε / 2) (half_pos hε)
    filter_upwards [ht_unif, hw_close, htStar_top.eventually_gt_atTop 0] with t htu hwu htS
    have hwStar_sph : wStar t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      dsimp only [wStar]
      rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ htS.ne'
    have h1 := htu (wStar t) hwStar_sph
    dsimp only [Function.comp_apply] at hwu
    rw [dist_comm] at h1
    linarith [lt_of_le_of_lt (dist_triangle _ (g (wStar t)) _) (add_lt_add h1 hwu)]
  have h_laplace_tend : Tendsto (fun t ↦ -Real.log (fE (t • w)) / t) atTop (𝓝 (g w)) := by
    have hprod := hcomp_tend.mul htStar_div_tend
    rw [mul_one] at hprod
    have h_coord : ∀ᶠ t : ℝ in atTop, ∀ i : Fin d, Real.log 2 < (t • w) i := by
      rw [eventually_all]
      intro i
      have hti : Tendsto (fun t : ℝ ↦ t * w i) atTop atTop :=
        tendsto_id.atTop_mul_const (hw.2 i)
      exact hti.eventually_gt_atTop (Real.log 2)
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), htStar_top.eventually_gt_atTop 0,
      h_coord] with t ht htS htc
    have hdens : fE (t • w) = f (t • w - c) :=
      density_exp_laplace_eq hXE hae hmapE hmap hfE_nonneg hf_nonneg hfE_cont hf_cont htc
    have hpt : (tStar t) • (wStar t) = t • w - c := by
      dsimp only [wStar]
      rw [smul_smul, mul_inv_cancel₀ htS.ne', one_smul]
    rw [hdens, ← hpt]
    field_simp [ht.ne', htS.ne']
  have h_exp_tend : Tendsto (fun t ↦ -Real.log (fE (t • w)) / t) atTop (𝓝 (gE w)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hU := Metric.tendstoUniformlyOn_iff.mp hgE.tendstoUniformlyOn_positiveUnitSphere ε hε
    filter_upwards [hU] with t ht
    rw [dist_comm]
    exact ht w hw
  exact tendsto_nhds_unique h_laplace_tend h_exp_tend

/-- Positive-orthant equality `g w = gE w` assuming explicit unit exponential coordinate marginals
for `X_E`, `X = expToLaplaceVec ∘ X_E` a.e., `HasGaugeConvergence f g`, and
`HasPosGaugeConvergence fE gE`. -/
theorem prop_gauge_exp_laplace_of_exp_marginals {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X_E X : Ω → EuclideanSpace ℝ (Fin d)}
    {fE f gE g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hXE : AEMeasurable X_E P)
    (hXE_marg : ∀ i : Fin d, HasLaw (fun ω ↦ X_E ω i) (expMeasure 1) P)
    (hX_eq : ∀ᵐ ω ∂P, X ω = expToLaplaceVec (X_E ω))
    (hmapE : P.map X_E = volume.withDensity (fun x ↦ ENNReal.ofReal (fE x)))
    (hmap : P.map X = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hfE_nonneg : ∀ x, 0 ≤ fE x) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hfE_cont : ContinuousOn fE {x | ∀ i : Fin d, Real.log 2 < x i})
    (hf_cont : ContinuousOn f {x | ∀ i : Fin d, 0 < x i})
    (hg : HasGaugeConvergence f g) (hgE : HasPosGaugeConvergence fE gE)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ positiveUnitSphere d) :
    g w = gE w :=
  prop_gauge_exp_laplace hXE ((ae_pos_of_marginal_expMeasure hXE_marg).and hX_eq)
    hmapE hmap hfE_nonneg hf_nonneg hfE_cont hf_cont hg hgE hw

/-- Pure geometric consequence of `g = gE` on `positiveUnitSphere d`: the unit-level sets
coincide in the strictly positive orthant. -/
theorem unitLevelSet_pos_eq_of_eqOn_positiveUnitSphere {d : ℕ}
    {gE g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg0 : g 0 ≠ 1) (hgE0 : gE 0 ≠ 1)
    (hg_hom : ∀ ⦃c : ℝ⦄, 0 < c → ∀ x, g (c • x) = c * g x)
    (hgE_hom : ∀ ⦃c : ℝ⦄, 0 < c → ∀ x, gE (c • x) = c * gE x)
    (h_eq : ∀ w ∈ positiveUnitSphere d, g w = gE w) :
    {x ∈ unitLevelSet gE | ∀ i : Fin d, 0 < x i} =
      {x ∈ unitLevelSet g | ∀ i : Fin d, 0 < x i} := by
  ext x
  simp only [Set.mem_ofPred_eq, mem_unitLevelSet_iff]
  refine and_congr_left fun hx_pos ↦ ?_
  by_cases hx0 : x = 0
  · subst hx0
    exact ⟨fun h ↦ absurd h hgE0, fun h ↦ absurd h hg0⟩
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let w : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x
    have hw : w ∈ positiveUnitSphere d := by
      refine ⟨?_, fun i ↦ mul_pos (inv_pos.mpr hnx) (hx_pos i)⟩
      rw [Metric.mem_sphere, dist_zero_right]
      dsimp only [w]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']
    have hx_eq : x = ‖x‖ • w := by
      dsimp only [w]
      rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
    rw [hx_eq, hgE_hom hnx w, hg_hom hnx w, h_eq w hw]

/-- Ray-scaling coefficients `rayScaleCoeff` coincide on `positiveUnitSphere d` whenever two
positively 1-homogeneous functions `g` and `gE` with `g 0 ≠ 1` and `gE 0 ≠ 1` agree on
`positiveUnitSphere d`. -/
theorem rayScaleCoeff_eq_of_eqOn_positiveUnitSphere {d : ℕ}
    {gE g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg0 : g 0 ≠ 1) (hgE0 : gE 0 ≠ 1)
    (hg_hom : ∀ ⦃c : ℝ⦄, 0 < c → ∀ x, g (c • x) = c * g x)
    (hgE_hom : ∀ ⦃c : ℝ⦄, 0 < c → ∀ x, gE (c • x) = c * gE x)
    (h_eq : ∀ w ∈ positiveUnitSphere d, g w = gE w)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ positiveUnitSphere d) :
    rayScaleCoeff gE w = rayScaleCoeff g w := by
  have hunit := unitLevelSet_pos_eq_of_eqOn_positiveUnitSphere hg0 hgE0 hg_hom hgE_hom h_eq
  have hw0 : w ≠ 0 := by
    intro h0
    have hnorm : (0 : ℝ) = 1 := by simpa [h0] using mem_sphere_zero_iff_norm.mp hw.1
    exact zero_ne_one hnorm
  have hwi : 0 < linftyNorm w := linftyNorm_pos_of_ne_zero hw0
  simp only [rayScaleCoeff_def]
  congr 1
  ext r
  refine and_congr_right fun hr ↦ ?_
  rcases hr.1.eq_or_lt with rfl | hr_pos
  · have heq : ∀ h : EuclideanSpace ℝ (Fin d) → ℝ, h 0 ≠ 1 →
        (((0 : ℝ) • orthantCone w) ∩ unitLevelSet h) = ∅ := by
      intro h hh0
      ext z
      simp only [Set.mem_inter_iff, Set.mem_smul_set, zero_smul, mem_unitLevelSet_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨_, _, rfl⟩
      exact hh0
    rw [heq gE hgE0, heq g hg0]
  · constructor <;> rintro ⟨z, ⟨y, hy, rfl⟩, hz⟩ <;> refine ⟨r • y, ⟨y, hy, rfl⟩, ?_⟩
    · have hpos_z : ∀ i, 0 < (r • y) i := fun i ↦
        mul_pos hr_pos (lt_of_lt_of_le (div_pos (hw.2 i) hwi) (hy i))
      have hz' : r • y ∈ {x ∈ unitLevelSet gE | ∀ i, 0 < x i} := ⟨hz, hpos_z⟩
      rw [hunit] at hz'
      exact hz'.1
    · have hpos_z : ∀ i, 0 < (r • y) i := fun i ↦
        mul_pos hr_pos (lt_of_lt_of_le (div_pos (hw.2 i) hwi) (hy i))
      have hz' : r • y ∈ {x ∈ unitLevelSet g | ∀ i, 0 < x i} := ⟨hz, hpos_z⟩
      rw [← hunit] at hz'
      exact hz'.1

/-- Under `HasGaugeConvergence f g` and `HasPosGaugeConvergence fE gE` for `X = expToLaplaceVec X_E`
a.e., the radial boundary images over `positiveUnitSphere d` and the positive-orthant unit-level
sets coincide for `gE` and `g`. -/
theorem remark_gauge_exp_laplace_unitLevelSet {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X_E X : Ω → EuclideanSpace ℝ (Fin d)}
    {fE f gE g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hXE : AEMeasurable X_E P)
    (hae : ∀ᵐ ω ∂P, (∀ i : Fin d, 0 < X_E ω i) ∧ X ω = expToLaplaceVec (X_E ω))
    (hmapE : P.map X_E = volume.withDensity (fun x ↦ ENNReal.ofReal (fE x)))
    (hmap : P.map X = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hfE_nonneg : ∀ x, 0 ≤ fE x) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hfE_cont : ContinuousOn fE {x | ∀ i : Fin d, Real.log 2 < x i})
    (hf_cont : ContinuousOn f {x | ∀ i : Fin d, 0 < x i})
    (hg : HasGaugeConvergence f g) (hgE : HasPosGaugeConvergence fE gE) :
    ((fun w : EuclideanSpace ℝ (Fin d) ↦ (gE w)⁻¹ • w) '' positiveUnitSphere d =
      (fun w : EuclideanSpace ℝ (Fin d) ↦ (g w)⁻¹ • w) '' positiveUnitSphere d) ∧
    ({x ∈ unitLevelSet gE | ∀ i : Fin d, 0 < x i} =
      {x ∈ unitLevelSet g | ∀ i : Fin d, 0 < x i}) := by
  have h_eq : ∀ w ∈ positiveUnitSphere d, g w = gE w :=
    fun w hw ↦ prop_gauge_exp_laplace hXE hae hmapE hmap hfE_nonneg hf_nonneg
      hfE_cont hf_cont hg hgE hw
  refine ⟨Set.image_congr fun w hw ↦ by rw [h_eq w hw], ?_⟩
  have hg0 : g 0 ≠ 1 := by rw [hg.map_zero]; exact zero_ne_one
  have hgE0 : gE 0 ≠ 1 := by rw [hgE.map_zero]; exact zero_ne_one
  exact unitLevelSet_pos_eq_of_eqOn_positiveUnitSphere hg0 hgE0
    hg.smul_pos_gauge hgE.smul_pos_gauge h_eq

/-- Ray-scaling boundary representation `lam w = ‖w‖_∞ · (rayScaleCoeff g w)⁻¹` on
`positiveUnitSphere d` for a random vector `X` with density `f`, `HasGaugeConvergence f g`,
`limitSet g ⊆ [-1, 1]^d`, and `HasAngularDependence P X lam L`. -/
theorem remark_laplace_adf_eq_linftyNorm_mul_inv_rayScale {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {lam : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hX : Measurable X) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_meas : Measurable f)
    (hmap : P.map X = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hg : HasGaugeConvergence f g) (hsub : limitSet g ⊆ {x | linftyNorm x ≤ 1})
    (hadf : HasAngularDependence P X lam L)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ positiveUnitSphere d) :
    lam w = linftyNorm w * (rayScaleCoeff g w)⁻¹ :=
  angularDependence_eq_linftyNorm_mul_inv_rayScale hX hf_nonneg hf_meas hmap hg hsub hadf hw

/-- Transfer of the ray-scaling boundary link from positive-orthant exponential margins to Laplace
margins: if `X_E` satisfies `HasPosGaugeConvergence fE gE` with
`{x ∈ limitSet gE | ∀ i, 0 ≤ x i} ⊆ [-1, 1]^d` and `HasAngularDependence P X_E lam L`, and
`X = expToLaplaceVec ∘ X_E` a.e. has density `f` satisfying `HasGaugeConvergence f g`, then
`lam w = ‖w‖_∞ · (rayScaleCoeff g w)⁻¹` holds directly for the Laplace gauge `g`. -/
theorem remark_exp_adf_transfers_to_laplace_gauge {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P]
    {X_E X : Ω → EuclideanSpace ℝ (Fin d)}
    {fE f gE g : EuclideanSpace ℝ (Fin d) → ℝ} {lam : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hXE : Measurable X_E) (hfE_meas : Measurable fE)
    (hae : ∀ᵐ ω ∂P, (∀ i : Fin d, 0 < X_E ω i) ∧ X ω = expToLaplaceVec (X_E ω))
    (hmapE : P.map X_E = volume.withDensity (fun x ↦ ENNReal.ofReal (fE x)))
    (hmap : P.map X = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hfE_nonneg : ∀ x, 0 ≤ fE x) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hfE_cont : ContinuousOn fE {x | ∀ i : Fin d, Real.log 2 < x i})
    (hf_cont : ContinuousOn f {x | ∀ i : Fin d, 0 < x i})
    (hg : HasGaugeConvergence f g) (hgE : HasPosGaugeConvergence fE gE)
    (hsubE : {x ∈ limitSet gE | ∀ i : Fin d, 0 ≤ x i} ⊆ {x | linftyNorm x ≤ 1})
    (hadfE : HasAngularDependence P X_E lam L)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ positiveUnitSphere d) :
    lam w = linftyNorm w * (rayScaleCoeff g w)⁻¹ := by
  have h_nw := angularDependence_eq_linftyNorm_mul_inv_rayScale_of_pos
    hXE hfE_nonneg hfE_meas hmapE hgE hsubE hadfE hw
  have h_eq : ∀ u ∈ positiveUnitSphere d, g u = gE u :=
    fun u hu ↦ prop_gauge_exp_laplace hXE.aemeasurable hae hmapE hmap
      hfE_nonneg hf_nonneg hfE_cont hf_cont hg hgE hu
  have hg0 : g 0 ≠ 1 := by rw [hg.map_zero]; exact zero_ne_one
  have hgE0 : gE 0 ≠ 1 := by rw [hgE.map_zero]; exact zero_ne_one
  rw [h_nw, rayScaleCoeff_eq_of_eqOn_positiveUnitSphere hg0 hgE0
    hg.smul_pos_gauge hgE.smul_pos_gauge h_eq hw]

end DensityAndGaugeEquivalence

end Papers.arxiv_2406_19936
