module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Apel, Philipp Zilk, "Isogeometric
   analysis of the Laplace eigenvalue problem on circular sectors: Regularity properties, graded
   meshes & variational crimes", arXiv:2402.16589, https://arxiv.org/abs/2402.16589, DOI:
   https://doi.org/10.1016/j.camwa.2024.09.018. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.16589/README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import PaperLib.Analysis.Sobolev.RealOrder
public import Papers.arxiv_2402_16589.DiskEquivalence
public import Papers.arxiv_2402_16589.GradedRefinement

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Isogeometric Approximation Spaces and Variational Crimes

Formalization of Sections 3.1.3, 4.2, 4.3 (`V_h ⊄ H¹(Ω)` and Dirichlet stiffness integrals),
4.4.1 (graded NURBS spaces), 5.3, and Appendix A (`C⁰` ray regularity) of Thomas Apel and
Philipp Zilk (`arXiv:2402.16589`).

## Main declarations
* Spaces & pushforward `V_h`: `rationalSpace`, `rationalSpace_le_iff`, `coarseParamBSplineBasis`,
  `coarseParamBSplineSpace`, `coarseParamNURBSBasis`, `coarseParamNURBSSpace`,
  `coarseParamNURBSSpace_eq_rationalSpace`, `coarsePhysNURBSBasis`, `coarsePhysNURBSSpace`,
  `coarsePhysPullbackEquiv`, `coarsePhysBasisFn`, `physPushforwardSpace`,
  `mem_physPushforwardSpace_iff`, `physPushforwardSpace_mono`,
  `coarsePhysNURBSSpace_eq_physPushforwardSpace`, `extZeroDisk`,
  `extZeroDisk_coarsePhysNURBSBasis`, `gradedParamBSplineBasis`, `gradedParamBSplineSpace`,
  `gradedParamNURBSBasis`, `gradedParamNURBSSpace`, `gradedPhysNURBSSpace`,
  `coarseParamBSplineSpace_le_gradedParamBSplineSpace`,
  `coarseParamNURBSSpace_le_gradedParamNURBSSpace`,
  `coarsePhysNURBSSpace_le_gradedPhysNURBSSpace`.
* Variational crimes: `isOpen_coarsePhysMesh`, `contDiffAt_coarsePhysBasisFn`,
  `contDiffOn_coarsePhysBasisFn`, `lintegral_enorm_fderiv_sq_coarsePhysBasisFn_zero_eq_top`,
  `not_memHs_one_coarsePhysBasisFn_zero`, `exists_coarsePhysBasisFn_not_memHs_one`,
  `exists_mem_physPushforwardSpace_not_memHs_one`,
  `exists_mem_gradedPhysNURBSSpace_not_memHs_one`, `sum_inner_coarsePhysBasisFn_eq`,
  `sum_outer_coarsePhysBasisFn_eq`, `memHs_one_sum_inner_coarsePhysBasisFn`,
  `memHs_one_sum_outer_coarsePhysBasisFn`,
  `offDiag_singular_coarsePhysBasisFn_grad_inner_eq_zero`.
* `C⁰` continuity & quarter-ray non-differentiability: `continuousOn_angularBSpline`,
  `continuous_angularBSpline_of_ne_endpoints`, `not_differentiableAt_angularBSpline_quarter`,
  `not_differentiableAt_angularBSpline_half`,
  `not_differentiableAt_angularBSpline_threeQuarters`, `continuousAt_diskParamInv`,
  `continuousOn_coarsePhysBasisFn`, `not_differentiableAt_coarsePhysBasisFn_quarterRay`,
  `not_differentiableAt_coarsePhysBasisFn_halfRay`,
  `not_differentiableAt_coarsePhysBasisFn_threeQuarterRay`.

## Source correspondence
`2024_ApelZilk_CAMWA_preprint.tex` (`arXiv:2402.16589`):
Sections 3.1.3 (lines 742–755), 4.2 (lines 1048–1076), 4.3 (lines 1077–1086), 4.4.1
(lines 1123–1169), 5.3 (line 1471), and Appendix A (line 1968).

## Formalization notes
In eq. (4.4), every diagonal singular stiffness integral diverges, while non-adjacent quadrant
pairs vanish (`offDiag_singular_coarsePhysBasisFn_grad_inner_eq_zero`). On `[0, 1]`, every
angular B-spline `angularBSpline i₂` is `C⁰`-continuous (`continuousOn_angularBSpline`), while
indices `0` and `8` jump at `0` and `1` under the outside-`[0, 1]` zero extension.
-/
public section
open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Gradient InnerProductSpace NNReal
namespace Papers.arxiv_2402_16589
/-! ### 1. Spline/NURBS Space Refinement Equivalence and Physical Pushforward Space `V_h` -/
private noncomputable def weightDivLinearMap {X : Type*} (W : X → ℝ) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun s x := s x / W x
  map_add' s₁ s₂ := by ext x; exact add_div (s₁ x) (s₂ x) (W x)
  map_smul' c s := by ext x; exact mul_div_assoc c (s x) (W x)
/-- Rational function space `{x ↦ s x / W x : s ∈ S}` associated to `S` and `W` (Section 3.1.3). -/
noncomputable def rationalSpace {X : Type*} (W : X → ℝ) (S : Submodule ℝ (X → ℝ)) :
    Submodule ℝ (X → ℝ) := S.map (weightDivLinearMap W)
@[simp, grind =] theorem mem_rationalSpace_iff {X : Type*} (W : X → ℝ) (S : Submodule ℝ (X → ℝ))
    (f : X → ℝ) : f ∈ rationalSpace W S ↔ ∃ s ∈ S, (fun x ↦ s x / W x) = f := by rfl
/-- For nowhere-zero `W`, `rationalSpace W S₀ ≤ rationalSpace W S ↔ S₀ ≤ S` (eqs. (3.1)–(3.2)). -/
theorem rationalSpace_le_iff {X : Type*} {W : X → ℝ} (hW : ∀ x, W x ≠ 0)
    (S₀ S : Submodule ℝ (X → ℝ)) : rationalSpace W S₀ ≤ rationalSpace W S ↔ S₀ ≤ S := by
  refine ⟨fun h s hs ↦ ?_, Submodule.map_mono⟩; obtain ⟨t, ht, hst⟩ := h ⟨s, hs, rfl⟩
  exact (funext fun x ↦ (div_left_inj₀ (hW x)).mp (congrFun hst x).symm : s = t) ▸ ht
/-- Coarse parametric bivariate B-spline basis restricted to `paramUnitSquare`. -/
noncomputable def coarseParamBSplineBasis (i : Fin 2 × Fin 9) (p : paramUnitSquare) : ℝ :=
  diskBSplineBasis i p.1
@[simp, grind =] theorem coarseParamBSplineBasis_apply (i : Fin 2 × Fin 9) (p : paramUnitSquare) :
    coarseParamBSplineBasis i p = diskBSplineBasis i p.1 := by rfl
/-- Coarse parametric B-spline space `S_{p⁰}(Ξ⁰)` on `paramUnitSquare` (Section 4.2). -/
noncomputable def coarseParamBSplineSpace : Submodule ℝ (paramUnitSquare → ℝ) :=
  Isoparametric.refSpace coarseParamBSplineBasis
/-- Coarse parametric rational NURBS basis restricted to `paramUnitSquare`. -/
noncomputable def coarseParamNURBSBasis (i : Fin 2 × Fin 9) (p : paramUnitSquare) : ℝ :=
  diskNURBSBasis i p.1
@[simp, grind =] theorem coarseParamNURBSBasis_apply (i : Fin 2 × Fin 9) (p : paramUnitSquare) :
    coarseParamNURBSBasis i p = diskNURBSBasis i p.1 := by rfl
/-- Coarse parametric NURBS space `N_{p⁰}(Ξ⁰, W)` on `paramUnitSquare` (Section 4.2). -/
noncomputable def coarseParamNURBSSpace : Submodule ℝ (paramUnitSquare → ℝ) :=
  Isoparametric.refSpace coarseParamNURBSBasis

/-- Identification `N_{p⁰}(Ξ⁰, W) = rationalSpace W S_{p⁰}(Ξ⁰)` on `paramUnitSquare`. -/
theorem coarseParamNURBSSpace_eq_rationalSpace : coarseParamNURBSSpace =
    rationalSpace (fun p : paramUnitSquare ↦ diskWeightFn p.1) coarseParamBSplineSpace := by
  apply le_antisymm
  · rw [coarseParamNURBSSpace, Isoparametric.refSpace_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩; rw [SetLike.mem_coe, mem_rationalSpace_iff]
    refine ⟨diskWeights i • coarseParamBSplineBasis i, Submodule.smul_mem _ _
      (Isoparametric.mem_refSpace coarseParamBSplineBasis i), funext fun p ↦ ?_⟩
    simp [coarseParamNURBSBasis_apply, diskNURBSBasis_apply, NURBS.basis_apply, diskWeightFn_apply]
  · rintro _ ⟨s, hs, rfl⟩; rw [coarseParamBSplineSpace, Isoparametric.refSpace_def] at hs
    refine Submodule.span_induction (fun f hf ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by simpa only [map_add] using Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by simpa only [map_smul] using Submodule.smul_mem _ c hu) hs
    obtain ⟨i, rfl⟩ := Set.mem_range.mp hf
    refine (?_ : (weightDivLinearMap _) (coarseParamBSplineBasis i) = _) ▸ Submodule.smul_mem
      coarseParamNURBSSpace (diskWeights i)⁻¹ (Isoparametric.mem_refSpace coarseParamNURBSBasis i)
    ext p; change diskBSplineBasis i p.1 / diskWeightFn p.1 =
      (diskWeights i)⁻¹ * diskNURBSBasis i p.1
    rw [diskNURBSBasis_apply, NURBS.basis_apply, ← diskWeightFn_apply, ← mul_div_assoc,
      inv_mul_cancel_left₀ (diskWeights_pos i).ne']

/-- Physical pushforward NURBS basis on `diskWithCrack` (Section 4.2, eq. (4.3)). -/
noncomputable def coarsePhysNURBSBasis : Fin 2 × Fin 9 → diskWithCrack → ℝ :=
  Isoparametric.pushforward diskParamEquiv coarseParamNURBSBasis
/-- Physical isoparametric NURBS space `V_h` on `diskWithCrack` (Section 4.2). -/
noncomputable def coarsePhysNURBSSpace : Submodule ℝ (diskWithCrack → ℝ) :=
  Isoparametric.space diskParamEquiv coarseParamNURBSBasis
/-- Pullback linear isomorphism `V_h ≃ₗ[ℝ] N_{p⁰}(Ξ⁰, W)` along `diskParamEquiv`. -/
noncomputable def coarsePhysPullbackEquiv : coarsePhysNURBSSpace ≃ₗ[ℝ] coarseParamNURBSSpace :=
  Isoparametric.pullbackEquiv diskParamEquiv coarseParamNURBSBasis
/-- Ambient physical pushforward NURBS basis function on `ℝ²` (`0` outside `diskWithCrack`). -/
noncomputable def coarsePhysBasisFn (i : Fin 2 × Fin 9) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  diskWithCrack.indicator (fun y ↦ diskNURBSBasis i (diskParamInv y)) x
/-- Evaluation of `coarsePhysBasisFn` inside `diskWithCrack`. -/
theorem coarsePhysBasisFn_of_mem (i : Fin 2 × Fin 9) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ diskWithCrack) : coarsePhysBasisFn i x = diskNURBSBasis i (diskParamInv x) :=
  Set.indicator_of_mem hx _
/-- Evaluation of `coarsePhysBasisFn` outside `diskWithCrack`. -/
theorem coarsePhysBasisFn_of_notMem (i : Fin 2 × Fin 9) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ diskWithCrack) : coarsePhysBasisFn i x = 0 := Set.indicator_of_notMem hx _
/-- Agreement of `coarsePhysBasisFn` with `coarsePhysNURBSBasis` on `diskWithCrack`. -/
theorem coarsePhysBasisFn_coe (i : Fin 2 × Fin 9) (x : diskWithCrack) :
    coarsePhysBasisFn i x.1 = coarsePhysNURBSBasis i x := by
  rw [coarsePhysNURBSBasis, Isoparametric.pushforward_apply, coarseParamNURBSBasis_apply,
    diskParamEquiv_symm_apply, coarsePhysBasisFn_of_mem i x.2]

/-! ### 2. Variational Crimes: Infinite Stiffness Integrals and `V_h ⊄ H¹(Ω)` -/

private lemma contDiff_coord (k : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x k) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
private def quadrantCoord (q : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  match q with
  | 0 => (x 0, x 1) | 1 => (x 1, -x 0) | 2 => (-x 0, -x 1) | 3 => (-x 1, x 0)
private lemma ne_zero_of_quadrantCoord_pos {q : Fin 4} {x : EuclideanSpace ℝ (Fin 2)}
    (ha : 0 < (quadrantCoord q x).1) : x ≠ 0 := by
  rintro rfl; fin_cases q <;> simp [quadrantCoord] at ha
private lemma quadrantCoord_sq_sum (q : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    (quadrantCoord q x).1 ^ 2 + (quadrantCoord q x).2 ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  fin_cases q <;> simp [quadrantCoord, Real.norm_eq_abs, sq_abs] <;> ring
private lemma quadrantCoord_polarPoint (q : Fin 4) (r α : ℝ) :
    quadrantCoord q (polarPoint r ((q : ℝ) * Real.pi / 2 + α)) =
      (r * Real.cos α, r * Real.sin α) := by
  have h0 := polar_quadrant_trig 0 α; have h1 := polar_quadrant_trig 1 α
  have h2 := polar_quadrant_trig 2 α; have h3 := polar_quadrant_trig 3 α
  dsimp only at h0 h1 h2 h3
  fin_cases q <;> simp only [quadrantCoord, polarPoint_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat] at h0 h1 h2 h3 ⊢ <;>
    [rw [h0.1, h0.2]; (rw [h1.1, h1.2]; ext <;> ring); (rw [h2.1, h2.2]; ext <;> ring);
     (rw [h3.1, h3.2]; ext <;> ring)]
private lemma quadrantCoord_inj {q : Fin 4} {x y : EuclideanSpace ℝ (Fin 2)}
    (h : quadrantCoord q x = quadrantCoord q y) : x = y := by
  ext k; fin_cases q <;> fin_cases k <;> simp only [quadrantCoord, Prod.mk.injEq] at h <;>
    simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

private lemma mem_coarsePhysMesh_iff_quadrantCoord (q : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ coarsePhysMesh q ↔ 0 < (quadrantCoord q x).1 ∧ 0 < (quadrantCoord q x).2 ∧ ‖x‖ < 1 := by
  have hφ_hi : ((q : ℝ) + 1) * Real.pi / 2 = (q : ℝ) * Real.pi / 2 + Real.pi / 2 := by ring
  rw [mem_coarsePhysMesh_iff]; constructor
  · rintro ⟨r, hr, φ, hφ, rfl⟩
    have hnorm : ‖!₂[r * Real.cos φ, r * Real.sin φ]‖ = r := by
      rw [← polarPoint_def, norm_polarPoint_of_nonneg hr.1.le]
    set α := φ - (q : ℝ) * Real.pi / 2
    have hα : α ∈ Ioo 0 (Real.pi / 2) :=
      ⟨by dsimp [α]; linarith [hφ.1], by dsimp [α]; linarith [hφ.2, hφ_hi]⟩
    have hqc := quadrantCoord_polarPoint q r α
    rw [show (q : ℝ) * Real.pi / 2 + α = φ by dsimp [α]; ring, polarPoint_def] at hqc
    rw [hqc, hnorm]; exact ⟨mul_pos hr.1 (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos],
      hα.2⟩), mul_pos hr.1 (Real.sin_pos_of_mem_Ioo ⟨hα.1, by linarith [hα.2, Real.pi_pos]⟩), hr.2⟩
  · rintro ⟨ha, hb, hr1⟩; set a := (quadrantCoord q x).1; set b := (quadrantCoord q x).2
    have hsq := quadrantCoord_sq_sum q x
    have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr (ne_zero_of_quadrantCoord_pos ha)
    have har : a / ‖x‖ ∈ Ioo 0 1 :=
      ⟨div_pos ha hr0, (div_lt_one hr0).mpr (by nlinarith [sq_pos_of_pos hb, norm_nonneg x])⟩
    set α := Real.arccos (a / ‖x‖)
    have hα : α ∈ Ioo 0 (Real.pi / 2) :=
      ⟨Real.arccos_pos.mpr har.2, Real.arccos_lt_pi_div_two.mpr har.1⟩
    have hcos : ‖x‖ * Real.cos α = a := by
      rw [Real.cos_arccos (by linarith [har.1]) har.2.le, mul_div_cancel₀ _ hr0.ne']
    have hsin : ‖x‖ * Real.sin α = b := by
      rw [Real.sin_arccos, show 1 - (a / ‖x‖) ^ 2 = (b / ‖x‖) ^ 2 by
        field_simp [hr0.ne']; linarith [hsq], Real.sqrt_sq (div_pos hb hr0).le,
        mul_div_cancel₀ _ hr0.ne']
    refine ⟨‖x‖, ⟨hr0, hr1⟩, (q : ℝ) * Real.pi / 2 + α,
      ⟨by linarith [hα.1], by linarith [hα.2, hφ_hi]⟩, ?_⟩
    rw [← polarPoint_def]; exact quadrantCoord_inj (by rw [quadrantCoord_polarPoint, hcos, hsin])

/-- Every coarse physical Bézier quadrant `coarsePhysMesh q` is an open subset of `ℝ²`. -/
theorem isOpen_coarsePhysMesh (q : Fin 4) : IsOpen (coarsePhysMesh q) := by
  have hc0 := (contDiff_coord 0).continuous; have hc1 := (contDiff_coord 1).continuous
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ (quadrantCoord q x).1 := by
    fin_cases q <;> simp only [quadrantCoord] <;> continuity
  have h2 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ (quadrantCoord q x).2 := by
    fin_cases q <;> simp only [quadrantCoord] <;> continuity
  rw [show coarsePhysMesh q = {x | 0 < (quadrantCoord q x).1 ∧ 0 < (quadrantCoord q x).2 ∧ ‖x‖ < 1}
    from Set.ext (mem_coarsePhysMesh_iff_quadrantCoord q)]
  exact (isOpen_lt continuous_const h1).inter
    ((isOpen_lt continuous_const h2).inter (isOpen_lt continuous_norm continuous_const))

private noncomputable def quadrantLocalT (q : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt 2 * (quadrantCoord q x).2 /
    ((quadrantCoord q x).1 + (Real.sqrt 2 - 1) * (quadrantCoord q x).2 + ‖x‖)
private noncomputable def quarterLocalNURBS (q : Fin 4) (i₂ : Fin 9) (t : ℝ) : ℝ :=
  diskWeights (1, i₂) * (if i₂.1 = 2 * q.1 then (1 - t) ^ 2
    else if i₂.1 = 2 * q.1 + 1 then 2 * t * (1 - t) else if i₂.1 = 2 * q.1 + 2 then t ^ 2 else 0) /
    (1 - (2 - Real.sqrt 2) * t * (1 - t))
private lemma contDiff_quarterLocalNURBS (q : Fin 4) (i₂ : Fin 9) :
    ContDiff ℝ (⊤ : ℕ∞) (quarterLocalNURBS q i₂) := by
  unfold quarterLocalNURBS; refine ContDiff.div ?_ (by fun_prop) fun t ↦ (quarterDenom_pos t).ne'
  refine contDiff_const.mul ?_; split_ifs <;> fun_prop
private lemma diskParamInv_on_coarsePhysMesh {q : Fin 4} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ coarsePhysMesh q) : diskParamInv x = (‖x‖, ((q : ℝ) + quadrantLocalT q x) / 4) ∧
      quadrantLocalT q x ∈ Ioo 0 1 := by
  obtain ⟨ha, hb, _⟩ := (mem_coarsePhysMesh_iff_quadrantCoord q x).mp hx
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr (ne_zero_of_quadrantCoord_pos ha)
  have hT_eq : quarterInv ((quadrantCoord q x).1 / ‖x‖) ((quadrantCoord q x).2 / ‖x‖) =
      quadrantLocalT q x := by rw [quarterInv_apply, quadrantLocalT]; field_simp [hr.ne']
  refine ⟨?_, hT_eq ▸ quarterInv_mem_Ioo (div_pos ha hr) (div_pos hb hr) ((div_le_one hr).mpr
    (by nlinarith [quadrantCoord_sq_sum q x, hb.le, sq_nonneg (quadrantCoord q x).1,
      norm_nonneg x]))⟩
  rw [diskParamInv_apply]; ext; · rfl
  dsimp only; rw [← hT_eq]; fin_cases q <;> simp only [quadrantCoord] at ha hb ⊢
  · rw [ite_eq_left_iff.mpr (absurd (div_pos hb hr)),
      ite_eq_left_iff.mpr (absurd (div_pos ha hr))]; simp
  · rw [ite_eq_left_iff.mpr (absurd (div_pos ha hr)),
      ite_eq_right_iff.mpr fun h ↦ by linarith [div_pos hb hr, neg_div ‖x‖ (x 0)]]; simp [neg_div]
  · rw [ite_eq_right_iff.mpr fun h ↦ by linarith [div_pos hb hr, neg_div ‖x‖ (x 1)],
      ite_eq_left_iff.mpr (absurd (by linarith [div_pos ha hr, neg_div ‖x‖ (x 0)] : x 0 / ‖x‖ < 0))]
    simp [neg_div]
  · rw [ite_eq_right_iff.mpr fun h ↦ by linarith [div_pos ha hr, neg_div ‖x‖ (x 1)],
      ite_eq_right_iff.mpr fun h ↦ by linarith [div_pos hb hr]]; simp [neg_div]
private lemma coarsePhysBasisFn_eq_on_coarsePhysMesh (i : Fin 2 × Fin 9) {q : Fin 4}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ coarsePhysMesh q) : coarsePhysBasisFn i x =
      (if i.1 = 0 then 1 - ‖x‖ else ‖x‖) * quarterLocalNURBS q i.2 (quadrantLocalT q x) := by
  obtain ⟨hd, hT⟩ := diskParamInv_on_coarsePhysMesh hx
  obtain ⟨_, _, hr1⟩ := (mem_coarsePhysMesh_iff_quadrantCoord q x).mp hx
  have hrI : ‖x‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg x, hr1.le⟩
  set ζ₂ := ((q : ℝ) + quadrantLocalT q x) / 4
  have hqIcc : ζ₂ ∈ Icc ((q : ℝ) / 4) (((q : ℝ) + 1) / 4) :=
    ⟨by dsimp [ζ₂]; linarith [hT.1], by dsimp [ζ₂]; linarith [hT.2]⟩
  have hw : diskWeights i = diskWeights (1, i.2) := by
    rcases i with ⟨j, i₂⟩; fin_cases j <;> [exact diskWeights_fst_zero i₂; rfl]
  rw [coarsePhysBasisFn_of_mem i (coarsePhysMesh_subset_diskWithCrack q hx), hd,
    diskNURBSBasis_apply, NURBS.basis_apply, ← diskWeightFn_apply, diskWeightFn_eq_unitWeightFn hrI,
    hw, diskBSplineBasis_apply, unitWeightFn_quarter hqIcc, angularBSpline_eq_quarter q i.2 hqIcc,
    show 4 * ζ₂ - (q : ℝ) = quadrantLocalT q x by dsimp [ζ₂]; ring, quarterLocalNURBS]
  rcases i with ⟨⟨_ | _ | n, hn⟩, i₂⟩
  · dsimp only; rw [show (⟨0, hn⟩ : Fin 2) = 0 from rfl]
    simp only [↓reduceIte, radialBSpline_zero_eq hrI]; ring
  · dsimp only; rw [show (⟨1, hn⟩ : Fin 2) = 1 from rfl]
    simp only [one_ne_zero, ↓reduceIte, radialBSpline_one_eq hrI]; ring
  · omega
/-- Every coarse physical NURBS basis function is `C^∞` at each point of `coarsePhysMesh q`. -/
theorem contDiffAt_coarsePhysBasisFn (i : Fin 2 × Fin 9) {q : Fin 4}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ coarsePhysMesh q) :
    ContDiffAt ℝ (⊤ : ℕ∞) (coarsePhysBasisFn i) x := by
  obtain ⟨ha, _, _⟩ := (mem_coarsePhysMesh_iff_quadrantCoord q x).mp hx
  have hc0 := (contDiff_coord 0).contDiffAt (x := x)
  have hc1 := (contDiff_coord 1).contDiffAt (x := x)
  have hcd1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y ↦ (quadrantCoord q y).1) x := by
    fin_cases q <;> simp only [quadrantCoord] <;>
      first | exact hc0 | exact hc1 | exact hc0.neg | exact hc1.neg
  have hcd2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y ↦ (quadrantCoord q y).2) x := by
    fin_cases q <;> simp only [quadrantCoord] <;>
      first | exact hc0 | exact hc1 | exact hc0.neg | exact hc1.neg
  have hnorm := contDiffAt_norm ℝ (n := (⊤ : ℕ∞)) (ne_zero_of_quadrantCoord_pos ha)
  have hden_pos : 0 < (quadrantCoord q x).1 + (Real.sqrt 2 - 1) * (quadrantCoord q x).2 + ‖x‖ := by
    have hs : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    nlinarith [(mem_coarsePhysMesh_iff_quadrantCoord q x).mp hx, norm_nonneg x]
  have hT : ContDiffAt ℝ (⊤ : ℕ∞) (quadrantLocalT q) x :=
    (contDiffAt_const.mul hcd2).div ((hcd1.add (contDiffAt_const.mul hcd2)).add hnorm) hden_pos.ne'
  have hrad : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin 2) ↦
      if i.1 = 0 then 1 - ‖y‖ else ‖y‖) x := by
    split_ifs <;> [exact contDiffAt_const.sub hnorm; exact hnorm]
  exact (hrad.mul ((contDiff_quarterLocalNURBS q i.2).contDiffAt.comp x hT)).congr_of_eventuallyEq
    (by filter_upwards [(isOpen_coarsePhysMesh q).mem_nhds hx] with y hy
          using coarsePhysBasisFn_eq_on_coarsePhysMesh i hy)
/-- Every coarse physical NURBS basis function is `C^∞` on each open quadrant `coarsePhysMesh q`. -/
theorem contDiffOn_coarsePhysBasisFn (i : Fin 2 × Fin 9) (q : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coarsePhysBasisFn i) (coarsePhysMesh q) :=
  fun _ hx ↦ (contDiffAt_coarsePhysBasisFn i hx).contDiffWithinAt
private lemma lintegral_inv_Ioo_half_eq_top :
    ∫⁻ r in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal r⁻¹ = ⊤ := by
  by_contra hne; let A (k : ℕ) : Set ℝ := Ioc ((1 / 2 : ℝ) ^ (k + 3)) ((1 / 2 : ℝ) ^ (k + 2))
  have hsub (k : ℕ) : A k ⊆ Ioo (0 : ℝ) (1 / 2) := fun r hr ↦
    ⟨lt_trans (by positivity : (0 : ℝ) < (1 / 2) ^ (k + 3)) hr.1, hr.2.trans_lt (lt_of_le_of_lt
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ k + 2)) (by norm_num))⟩
  have hdisj : Pairwise (Disjoint on A) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro r hi hj; rcases lt_or_gt_of_ne hij with h | h <;>
      [linarith [hi.1, hj.2, pow_le_pow_of_le_one (a := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) (by omega : i + 3 ≤ j + 2)];
       linarith [hj.1, hi.2, pow_le_pow_of_le_one (a := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) (by omega : j + 3 ≤ i + 2)]]
  have hpiece (k : ℕ) : (1 / 2 : ℝ≥0∞) ≤ ∫⁻ r in A k, ENNReal.ofReal r⁻¹ := by
    have hlo : ∀ r ∈ A k, ENNReal.ofReal ((2 : ℝ) ^ (k + 2)) ≤ ENNReal.ofReal r⁻¹ := fun r hr ↦ by
      have h1 : (1 / 2 : ℝ) ^ (k + 2) = ((2 : ℝ) ^ (k + 2))⁻¹ := by rw [one_div, inv_pow]
      refine ENNReal.ofReal_le_ofReal ?_; rw [← inv_inv ((2 : ℝ) ^ (k + 2))]
      exact inv_anti₀ (lt_trans (by positivity : (0 : ℝ) < (1 / 2) ^ (k + 3)) hr.1) (h1 ▸ hr.2)
    have hmul : (2 : ℝ) ^ (k + 2) * ((1 / 2 : ℝ) ^ (k + 2) - (1 / 2 : ℝ) ^ (k + 3)) = 1 / 2 := by
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, inv_pow, inv_pow]; field_simp; ring
    refine (?_ : (1 / 2 : ℝ≥0∞) = ∫⁻ _ in A k, ENNReal.ofReal ((2 : ℝ) ^ (k + 2))) ▸
      setLIntegral_mono measurable_inv.ennreal_ofReal hlo
    rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity), hmul,
      ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  set I := ∫⁻ r in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal r⁻¹
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * I.toReal + 1)
  have hle := ENNReal.toReal_mono hne ((by simp : (N : ℝ≥0∞) * (1 / 2) =
    ∑ _k ∈ Finset.range N, (1 / 2 : ℝ≥0∞)).trans_le ((Finset.sum_le_sum fun k _ ↦ hpiece k).trans
      ((lintegral_biUnion_finset (fun i _ j _ h ↦ hdisj h)
        (fun _ _ ↦ measurableSet_Ioc) _).symm.le.trans
        (lintegral_mono_set (iUnion₂_subset fun k _ ↦ hsub k)))))
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, show ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 by norm_num]
    at hle; linarith
private lemma polar_wedge_lintegral_inv_sq_eq_top {φ_a φ_b c : ℝ} (hab : φ_a < φ_b)
    (h0 : 0 ≤ φ_a) (h2pi : φ_b ≤ 2 * Real.pi) (hc : 0 < c) {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hW : ∀ r ∈ Ioo (0 : ℝ) (1 / 2), ∀ φ ∈ Ioo φ_a φ_b, polarPoint r φ ∈ U)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hg : Measurable g)
    (hlo : ∀ r ∈ Ioo (0 : ℝ) (1 / 2), ∀ φ ∈ Ioo φ_a φ_b,
      ENNReal.ofReal ((c / r) ^ 2) ≤ g (polarPoint r φ)) : ∫⁻ x in U, g x ∂volume = ⊤ := by
  let negToC : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := toComplexEquiv.trans (LinearIsometryEquiv.neg ℝ)
  let B : Set (ℝ × ℝ) := Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (φ_a - Real.pi) (φ_b - Real.pi)
  have hBmeas : MeasurableSet B := measurableSet_Ioo.prod measurableSet_Ioo
  have hBsub : B ⊆ polarCoord.target := fun ⟨r, θ⟩ ⟨hr, hθ⟩ ↦
    ⟨hr.1, by linarith [hθ.1], by linarith [hθ.2]⟩
  have hmap (p : ℝ × ℝ) : negToC.symm (Complex.polarCoord.symm p) =
      polarPoint p.1 (p.2 + Real.pi) := toComplexEquiv.injective (by
    change toComplexEquiv (toComplexEquiv.symm (-Complex.polarCoord.symm p)) = _
    rw [toComplexEquiv.apply_symm_apply, toComplexEquiv_polarPoint, Complex.polarCoord_symm_apply,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    push_cast; rw [Complex.cos_add, Complex.sin_add, Complex.cos_pi, Complex.sin_pi]; ring)
  have himg_sub : Complex.polarCoord.symm '' B ⊆ negToC.symm ⁻¹' U := by
    rintro _ ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩; rw [Set.mem_preimage, hmap]
    exact hW r hr (θ + Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hmeas_img := (Complex.polarCoord.isOpen_image_symm_of_subset_target
    (isOpen_Ioo.prod isOpen_Ioo) hBsub).measurableSet
  rw [← negToC.symm.measurePreserving.setLIntegral_comp_preimage_emb
    negToC.symm.toHomeomorph.measurableEmbedding g U]
  refine top_unique (le_trans ?_ (lintegral_mono_set himg_sub))
  rw [← lintegral_indicator hmeas_img, ← Complex.lintegral_comp_polarCoord_symm]
  have hind : EqOn (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 • (Complex.polarCoord.symm '' B).indicator
      (fun z ↦ g (negToC.symm z)) (Complex.polarCoord.symm p))
      (B.indicator fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * g (polarPoint p.1 (p.2 + Real.pi)))
      polarCoord.target := fun p hp ↦ by
    have hmem : Complex.polarCoord.symm p ∈ Complex.polarCoord.symm '' B ↔ p ∈ B :=
      ⟨fun ⟨q, hq, hqp⟩ ↦ by rwa [Complex.polarCoord.symm.injOn (hBsub hq) hp hqp] at hq,
        fun hpB ↦ ⟨p, hpB, rfl⟩⟩
    dsimp only; by_cases hpB : p ∈ B
    · rw [smul_eq_mul, indicator_of_mem (hmem.2 hpB), indicator_of_mem hpB, hmap]
    · rw [smul_eq_mul, indicator_of_notMem (mt hmem.1 hpB), indicator_of_notMem hpB, mul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hind,
    setLIntegral_indicator hBmeas, inter_eq_self_of_subset_left hBsub]
  have hmin : ∫⁻ p in B, ENNReal.ofReal (c ^ 2) * ENNReal.ofReal p.1⁻¹ ∂volume ≤
      ∫⁻ p in B, ENNReal.ofReal p.1 * g (polarPoint p.1 (p.2 + Real.pi)) ∂volume := by
    refine setLIntegral_mono (by fun_prop) fun ⟨r, θ⟩ ⟨hr, hθ⟩ ↦ le_trans ?_
      (mul_le_mul_of_nonneg_left (hlo r hr (θ + Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
        (by positivity : (0 : ℝ≥0∞) ≤ ENNReal.ofReal r))
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hr.1.le]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp [hr.1.ne']))
  refine le_trans ?_ hmin; dsimp only [B]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by fun_prop)]
  simp_rw [setLIntegral_const, Real.volume_Ioo,
    show φ_b - Real.pi - (φ_a - Real.pi) = φ_b - φ_a by ring]
  rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
    lintegral_inv_Ioo_half_eq_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne',
    ENNReal.top_mul (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne']
private def activeQuadrant (i₂ : Fin 9) : Fin 4 := ⟨min (i₂.1 / 2) 3, by omega⟩
private lemma quarterLocalNURBS_ne_quarter_half (i₂ : Fin 9) :
    quarterLocalNURBS (activeQuadrant i₂) i₂ (1 / 4) ≠
      quarterLocalNURBS (activeQuadrant i₂) i₂ (1 / 2) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  intro heq; unfold quarterLocalNURBS at heq
  rw [div_eq_div_iff (quarterDenom_pos (1 / 4)).ne' (quarterDenom_pos (1 / 2)).ne'] at heq
  fin_cases i₂ <;> simp only [activeQuadrant, Fin.isValue, Fin.val_zero, Fin.val_one,
      Fin.reduceFinMk, diskWeights_apply] at heq <;> norm_num at heq <;>
    field_simp [hs_pos.ne'] at heq <;> nlinarith [hsq, hs_pos]
private lemma lintegral_fderiv_sq_quadrant_eq_top (i₂ : Fin 9) :
    ∫⁻ x in coarsePhysMesh (activeQuadrant i₂),
      ‖fderiv ℝ (coarsePhysBasisFn (0, i₂)) x‖ₑ ^ (2 : ℝ) ∂volume = ⊤ := by
  let q := activeQuadrant i₂
  let h (φ : ℝ) : ℝ := quarterLocalNURBS q i₂
    (quarterInv (Real.cos (φ - (q : ℝ) * Real.pi / 2)) (Real.sin (φ - (q : ℝ) * Real.pi / 2)))
  let Iφ : Set ℝ := Ioo ((q : ℝ) * Real.pi / 2) (((q : ℝ) + 1) * Real.pi / 2)
  have hφ_hi : ((q : ℝ) + 1) * Real.pi / 2 = (q : ℝ) * Real.pi / 2 + Real.pi / 2 := by ring
  have hpolar_mem {r φ : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hφ : φ ∈ Iφ) :
      polarPoint r φ ∈ coarsePhysMesh q :=
    (mem_coarsePhysMesh_iff q _).mpr ⟨r, hr, φ, hφ, polarPoint_def r φ⟩
  have hpolar_eq {r φ : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hφ : φ ∈ Iφ) :
      coarsePhysBasisFn (0, i₂) (polarPoint r φ) = (1 - r) * h φ := by
    rw [coarsePhysBasisFn_eq_on_coarsePhysMesh (0, i₂) (hpolar_mem hr hφ)]
    simp only [↓reduceIte, norm_polarPoint_of_nonneg hr.1.le]; congr 2
    set α := φ - (q : ℝ) * Real.pi / 2; have hqc := quadrantCoord_polarPoint q r α
    rw [show (q : ℝ) * Real.pi / 2 + α = φ by dsimp [α]; ring] at hqc
    rw [quadrantLocalT, hqc, norm_polarPoint_of_nonneg hr.1.le, quarterInv_apply]
    field_simp [hr.1.ne']
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]; let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hh_cd : ∀ φ ∈ Iφ, ContDiffAt ℝ (⊤ : ℕ∞) h φ := fun φ hφ ↦ by
    have hpt : ContDiffAt ℝ (⊤ : ℕ∞) (fun θ ↦ polarPoint (1 / 2) θ) φ := by
      rw [show (fun θ : ℝ ↦ polarPoint (1 / 2) θ) =
          fun θ ↦ ((1 / 2) * Real.cos θ) • e₀ + ((1 / 2) * Real.sin θ) • e₁ by
        ext θ k; fin_cases k <;> simp [e₀, e₁]]
      exact (((contDiffAt_const.mul Real.contDiff_cos.contDiffAt).smul contDiffAt_const).add
        ((contDiffAt_const.mul Real.contDiff_sin.contDiffAt).smul contDiffAt_const))
    exact ((contDiffAt_const (c := (2 : ℝ))).mul ((contDiffAt_coarsePhysBasisFn (0, i₂)
      (hpolar_mem ⟨by norm_num, by norm_num⟩ hφ)).comp φ hpt)).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds hφ] with θ hθ
      simp only [Function.comp_apply, hpolar_eq (r := 1 / 2) ⟨by norm_num, by norm_num⟩ hθ]; ring)
  let φ_of (t : ℝ) : ℝ := (q : ℝ) * Real.pi / 2 + Real.arccos (quarterCos t)
  have hφ_of (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      φ_of t ∈ Iφ ∧ h (φ_of t) = quarterLocalNURBS q i₂ t := by
    have hqc_pos := quarterCos_pos_of_mem_Ico ⟨ht.1.le, ht.2⟩
    have hqc_lt := quarterCos_lt_one_of_mem_Ioc ⟨ht.1, ht.2.le⟩
    refine ⟨⟨by dsimp [φ_of]; linarith [Real.arccos_pos.mpr hqc_lt],
      by dsimp [φ_of]; linarith [Real.arccos_lt_pi_div_two.mpr hqc_pos, hφ_hi]⟩, ?_⟩
    dsimp only [h, φ_of]; rw [add_sub_cancel_left, Real.cos_arccos (by linarith) hqc_lt.le,
      Real.sin_arccos, show 1 - quarterCos t ^ 2 = quarterSin t ^ 2 by
        linarith [quarterCos_sq_add_quarterSin_sq t],
      Real.sqrt_sq (quarterSin_pos_of_mem_Ioc ⟨ht.1, ht.2.le⟩).le,
      quarterInv_quarterCos_quarterSin ⟨ht.1.le, ht.2.le⟩]
  obtain ⟨hm1, hv1⟩ := hφ_of (1 / 4) ⟨by norm_num, by norm_num⟩
  obtain ⟨hm2, hv2⟩ := hφ_of (1 / 2) ⟨by norm_num, by norm_num⟩
  have hne_val : h (φ_of (1 / 4)) ≠ h (φ_of (1 / 2)) :=
    hv1.symm ▸ hv2.symm ▸ quarterLocalNURBS_ne_quarter_half i₂
  set a := min (φ_of (1 / 4)) (φ_of (1 / 2)); set b := max (φ_of (1 / 4)) (φ_of (1 / 2))
  have hab : a < b := min_lt_max.mpr fun heq ↦ hne_val (congrArg h heq)
  have hIcc_sub : Icc a b ⊆ Iφ := fun x hx ↦
    ⟨(lt_min hm1.1 hm2.1).trans_le hx.1, hx.2.trans_lt (max_lt hm1.2 hm2.2)⟩
  have hhab_ne : h b - h a ≠ 0 := by
    rcases le_total (φ_of (1 / 4)) (φ_of (1 / 2)) with hle | hle <;> refine sub_ne_zero.mpr ?_
    · dsimp [a, b]; rw [min_eq_left hle, max_eq_right hle]; exact hne_val.symm
    · dsimp [a, b]; rw [min_eq_right hle, max_eq_left hle]; exact hne_val
  obtain ⟨φ₀, hφ₀_ab, hdφ₀⟩ := exists_deriv_eq_slope h hab
    (fun x hx ↦ (hh_cd x (hIcc_sub hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ ((hh_cd x (hIcc_sub (Ioo_subset_Icc_self hx))).differentiableAt
      (by simp)).differentiableWithinAt)
  have hφ₀I : φ₀ ∈ Iφ := hIcc_sub (Ioo_subset_Icc_self hφ₀_ab)
  have hd_pos : 0 < |deriv h φ₀| :=
    abs_pos.mpr (hdφ₀ ▸ div_ne_zero hhab_ne (sub_ne_zero.mpr hab.ne'))
  have hh_on : ContDiffOn ℝ (⊤ : ℕ∞) h Iφ := fun x hx ↦ (hh_cd x hx).contDiffWithinAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    ((hh_on.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).continuousAt
      (isOpen_Ioo.mem_nhds hφ₀I)) (|deriv h φ₀| / 2) (half_pos hd_pos)
  set φ_a := max ((q : ℝ) * Real.pi / 2) (φ₀ - δ / 2)
  set φ_b := min (((q : ℝ) + 1) * Real.pi / 2) (φ₀ + δ / 2)
  have hq4 : (q : ℝ) + 1 ≤ 4 := by exact_mod_cast Nat.succ_le_of_lt q.2
  have hφab : φ_a < φ_b := (max_lt hφ₀I.1 (by linarith)).trans (lt_min hφ₀I.2 (by linarith))
  set c₀ := |deriv h φ₀| / 4
  refine polar_wedge_lintegral_inv_sq_eq_top (c := c₀) hφab
    (le_trans (by positivity) (le_max_left _ _))
    ((min_le_left _ _).trans (by nlinarith [Real.pi_pos])) (div_pos hd_pos (by norm_num))
    (fun r hr φ hφ ↦ hpolar_mem ⟨hr.1, hr.2.trans (by norm_num)⟩
      ⟨(le_max_left _ _).trans_lt hφ.1, hφ.2.trans_le (min_le_left _ _)⟩)
    (by have hm := measurable_fderiv ℝ (coarsePhysBasisFn (0, i₂)); fun_prop) fun r hr φ hφ ↦ ?_
  have hφI : φ ∈ Iφ := ⟨(le_max_left _ _).trans_lt hφ.1, hφ.2.trans_le (min_le_left _ _)⟩
  have hdist : dist φ φ₀ < δ := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right _ _).trans_lt hφ.1],
      by linarith [hφ.2.trans_le (min_le_right _ _)]⟩
  have hd_lo : |deriv h φ₀| / 2 ≤ |deriv h φ| := by
    have hb := hball hdist; rw [Real.dist_eq, abs_sub_comm] at hb
    linarith [abs_sub_abs_le_abs_sub (deriv h φ₀) (deriv h φ)]
  have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans (by norm_num)⟩
  let v : EuclideanSpace ℝ (Fin 2) := (r * -Real.sin φ) • e₀ + (r * Real.cos φ) • e₁
  have hv_norm : ‖v‖ = r := by
    rw [show v = !₂[-r * Real.sin φ, r * Real.cos φ] by ext k; fin_cases k <;> simp [v, e₀, e₁],
      EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [show (-r * Real.sin φ) ^ 2 + (r * Real.cos φ) ^ 2 = r ^ 2 by
      nlinarith [Real.sin_sq_add_cos_sq φ], Real.sqrt_sq hr.1.le]
  have hγ : HasDerivAt (fun θ ↦ polarPoint r θ) v φ :=
    ((((Real.hasDerivAt_cos φ).const_mul r).smul_const e₀).add
      (((Real.hasDerivAt_sin φ).const_mul r).smul_const e₁)).congr_of_eventuallyEq
      (Eventually.of_forall fun θ ↦ by ext k; fin_cases k <;> simp [e₀, e₁])
  have heq_d : fderiv ℝ (coarsePhysBasisFn (0, i₂)) (polarPoint r φ) v = (1 - r) * deriv h φ :=
    (((contDiffAt_coarsePhysBasisFn (0, i₂) (hpolar_mem hr1 hφI)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt φ hγ).unique
      (((((hh_cd φ hφI).differentiableAt (by simp)).hasDerivAt).const_mul
        (1 - r)).congr_of_eventuallyEq
        (by filter_upwards [isOpen_Ioo.mem_nhds hφI] with θ hθ using hpolar_eq hr1 hθ))
  have hop := (fderiv ℝ (coarsePhysBasisFn (0, i₂)) (polarPoint r φ)).le_opNorm v
  rw [heq_d, Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith [hr.2] : 0 < 1 - r), hv_norm] at hop
  have hcr : c₀ / r ≤ ‖fderiv ℝ (coarsePhysBasisFn (0, i₂)) (polarPoint r φ)‖ :=
    (div_le_iff₀ hr.1).mpr ((show c₀ ≤ (1 - r) * |deriv h φ| by
      dsimp [c₀]; nlinarith [hr.2, hd_lo, hd_pos]).trans hop)
  rw [← ofReal_norm, ENNReal.ofReal_pow (div_nonneg (by dsimp [c₀]; positivity) hr.1.le),
    ← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hcr) zero_le_two

/-- **Infinite Dirichlet stiffness integral** (Section 4.3, eq. (4.5)): every inner-ring coarse
physical NURBS basis function `coarsePhysBasisFn (0, i₂)` has infinite `L²` gradient energy. -/
theorem lintegral_enorm_fderiv_sq_coarsePhysBasisFn_zero_eq_top (i₂ : Fin 9) :
    ∫⁻ x in (sectorDomain (2 * Real.pi) : Set (EuclideanSpace ℝ (Fin 2))),
      ‖fderiv ℝ (coarsePhysBasisFn (0, i₂)) x‖ₑ ^ (2 : ℝ) ∂volume = ⊤ :=
  top_unique ((lintegral_fderiv_sq_quadrant_eq_top i₂).symm.le.trans (lintegral_mono_set
    (diskWithCrack_eq_sectorDomain_two_pi ▸ coarsePhysMesh_subset_diskWithCrack _)))
/-- **Non-`H¹` membership** (Section 4.3, line 1079): `coarsePhysBasisFn (0, i₂) ∉ H¹(Ω(2π))`. -/
theorem not_memHs_one_coarsePhysBasisFn_zero (i₂ : Fin 9) :
    ¬ MeasureTheory.MemHs (sectorDomain (2 * Real.pi)) 1 (coarsePhysBasisFn (0, i₂)) := by
  intro hmem
  let K : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨coarsePhysMesh (activeQuadrant i₂), isOpen_coarsePhysMesh (activeQuadrant i₂)⟩
  have hK_le : K ≤ sectorDomain (2 * Real.pi) := fun x hx ↦ SetLike.mem_coe.mp
    (diskWithCrack_eq_sectorDomain_two_pi ▸
      coarsePhysMesh_subset_diskWithCrack (activeQuadrant i₂) hx)
  obtain ⟨u, hu⟩ := (MeasureTheory.memHs_natCast_iff K 1 _).mp
    (by simpa using hmem.mono hK_le : MeasureTheory.MemHs K ((1 : ℕ) : ℝ) _)
  have hlp := TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn 1 u
    ((contDiffOn_coarsePhysBasisFn (0, i₂) (activeQuadrant i₂)).of_le (by simp)) hu 1 le_rfl
  have hlt := hlp.eLpNorm_lt_top
  have heq : ∫⁻ x in (K : Set _), ‖iteratedFDeriv ℝ 1 (coarsePhysBasisFn (0, i₂)) x‖ₑ ^ (2 : ℝ)
      ∂volume = ∫⁻ x in coarsePhysMesh (activeQuadrant i₂),
        ‖fderiv ℝ (coarsePhysBasisFn (0, i₂)) x‖ₑ ^ (2 : ℝ) ∂volume :=
    lintegral_congr fun x ↦ by rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_one]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hlp.aestronglyMeasurable, ENNReal.toReal_ofNat, heq,
      lintegral_fderiv_sq_quadrant_eq_top i₂, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
  exact lt_irrefl ⊤ hlt
/-- **Variational crime `V_h ⊄ H¹(Ω)`** (Section 4.3, line 1079). -/
theorem exists_coarsePhysBasisFn_not_memHs_one :
    ∃ f ∈ Set.range coarsePhysBasisFn, ¬ MeasureTheory.MemHs (sectorDomain (2 * Real.pi)) 1 f :=
  ⟨coarsePhysBasisFn (0, 0), ⟨(0, 0), rfl⟩, not_memHs_one_coarsePhysBasisFn_zero 0⟩
/-- Sum of the nine inner-ring basis functions equals `1 - ‖x‖` on `sectorDomain (2 * π)`. -/
theorem sum_inner_coarsePhysBasisFn_eq {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sectorDomain (2 * Real.pi)) :
    ∑ i₂ : Fin 9, coarsePhysBasisFn (0, i₂) x = 1 - ‖x‖ := by
  have hxc : x ∈ diskWithCrack := diskWithCrack_eq_sectorDomain_two_pi.symm ▸ hx
  have hζ := (mem_paramUnitSquare_iff _).mp (diskParamInv_mem_paramUnitSquare hxc)
  have hr : (diskParamInv x).1 = ‖x‖ := by simp [diskParamInv_apply]
  have hIcc1 : (diskParamInv x).1 ∈ Icc (0 : ℝ) 1 := ⟨hζ.1.1.le, hζ.1.2.le⟩
  have hIcc2 : (diskParamInv x).2 ∈ Icc (0 : ℝ) 1 := ⟨hζ.2.1.le, hζ.2.2.le⟩
  have hd : diskWeightFn (diskParamInv x) = unitWeightFn (diskParamInv x).2 := by
    simpa using diskWeightFn_eq_unitWeightFn hIcc1 (diskParamInv x).2
  simp_rw [coarsePhysBasisFn_of_mem _ hxc, diskNURBSBasis_apply, NURBS.basis_apply,
    ← diskWeightFn_apply, hd, diskWeights_fst_zero, diskBSplineBasis_apply,
    radialBSpline_zero_eq hIcc1, hr, ← Finset.sum_div]
  rw [show ∑ i₂ : Fin 9, diskWeights (1, i₂) * ((1 - ‖x‖) * angularBSpline i₂ (diskParamInv x).2) =
        (1 - ‖x‖) * unitWeightFn (diskParamInv x).2 by
      rw [unitWeightFn_apply, NURBS.weightSum_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    mul_div_cancel_right₀ _ (unitWeightFn_pos hIcc2).ne']
/-- Sum of the nine outer-ring basis functions equals `‖x‖` on `sectorDomain (2 * π)`. -/
theorem sum_outer_coarsePhysBasisFn_eq {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sectorDomain (2 * Real.pi)) :
    ∑ i₂ : Fin 9, coarsePhysBasisFn (1, i₂) x = ‖x‖ := by
  have hxc : x ∈ diskWithCrack := diskWithCrack_eq_sectorDomain_two_pi.symm ▸ hx
  have hζ := (mem_paramUnitSquare_iff _).mp (diskParamInv_mem_paramUnitSquare hxc)
  have hsum := sum_diskNURBSBasis_eq_one ⟨⟨hζ.1.1.le, hζ.1.2.le⟩, ⟨hζ.2.1.le, hζ.2.2.le⟩⟩
  rw [Fintype.sum_prod_type, Fin.sum_univ_two] at hsum
  have h0 := sum_inner_coarsePhysBasisFn_eq hx; simp_rw [coarsePhysBasisFn_of_mem _ hxc] at h0 ⊢
  linarith
private lemma memHs_one_norm_sectorDomain :
    MeasureTheory.MemHs (sectorDomain (2 * Real.pi)) 1
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) := by
  let Ω := sectorDomain (2 * Real.pi)
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_sectorDomain_lt_top (2 * Real.pi)⟩
  have hcd : ContDiffOn ℝ (1 : ℕ) (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) (Ω : Set _) :=
    fun x hx ↦ (contDiffAt_norm ℝ
      (ne_zero_of_mem_sectorSlitPlane (mem_sectorDomain_iff.mp hx).1)).contDiffWithinAt
  have hmem : ∀ i ≤ 1, MemLp (iteratedFDeriv ℝ i (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖)) 2
      (volume.restrict (Ω : Set _)) := fun i hi ↦ by
    have hasm := (ContinuousOn.continuousOn_iteratedFDeriv hcd Ω.isOpen
      (Nat.cast_le.mpr hi)).aestronglyMeasurable (μ := volume) Ω.isOpen.measurableSet
    interval_cases i
    · exact MemLp.of_bound hasm 1 ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_norm]
        exact (mem_sectorDomain_iff.mp hx).2.1.le)
    · exact MemLp.of_bound hasm 1 (Eventually.of_forall fun x ↦ by
        rw [norm_iteratedFDeriv_one]
        simpa using norm_fderiv_le_of_lipschitz ℝ lipschitzWith_one_norm (x₀ := x))
  obtain ⟨w, hw⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume) (Omega := Ω)
    (p := 2) 1 hcd hmem
  simpa using (MeasureTheory.memHs_natCast_iff Ω 1 _).mpr ⟨w, hw⟩
/-- Sum `1 - ‖x‖` of the nine inner-ring basis functions belongs to `H¹(sectorDomain (2 * π))`. -/
theorem memHs_one_sum_inner_coarsePhysBasisFn :
    MeasureTheory.MemHs (sectorDomain (2 * Real.pi)) 1
      (fun x ↦ ∑ i₂ : Fin 9, coarsePhysBasisFn (0, i₂) x) := by
  refine ((MeasureTheory.memHs_const_of_measure_lt_top (volume_sectorDomain_lt_top (2 * Real.pi))
    zero_le_one 1).sub memHs_one_norm_sectorDomain).congr_ae ?_
  exact (ae_restrict_mem (sectorDomain (2 * Real.pi)).isOpen.measurableSet).mono
    fun _ hx ↦ (sum_inner_coarsePhysBasisFn_eq hx).symm
/-- Sum `‖x‖` of the nine outer-ring basis functions belongs to `H¹(sectorDomain (2 * π))`. -/
theorem memHs_one_sum_outer_coarsePhysBasisFn :
    MeasureTheory.MemHs (sectorDomain (2 * Real.pi)) 1
      (fun x ↦ ∑ i₂ : Fin 9, coarsePhysBasisFn (1, i₂) x) :=
  memHs_one_norm_sectorDomain.congr_ae
    ((ae_restrict_mem (sectorDomain (2 * Real.pi)).isOpen.measurableSet).mono
      fun _ hx ↦ (sum_outer_coarsePhysBasisFn_eq hx).symm)
private lemma quarterInv_nonneg_of_nonneg (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ quarterInv u v := by
  rw [quarterInv_apply]; exact div_nonneg (mul_nonneg (by positivity) hv)
    (by have hs : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num); nlinarith)
/-- **Off-diagonal stiffness counterexample for eq. (4.4)**: `coarsePhysBasisFn (0, 1)` and
`coarsePhysBasisFn (0, 5)` both fail `H¹(Ω(2π))`, yet have disjoint open-quadrant supports so their
gradients are orthogonal everywhere on `Ω(2π)` and their stiffness integral vanishes (`= 0`). -/
theorem offDiag_singular_coarsePhysBasisFn_grad_inner_eq_zero :
    ¬ MeasureTheory.MemHs (sectorDomain (2 * Real.pi)) 1 (coarsePhysBasisFn (0, 1)) ∧
    ¬ MeasureTheory.MemHs (sectorDomain (2 * Real.pi)) 1 (coarsePhysBasisFn (0, 5)) ∧
    (∀ x ∈ sectorDomain (2 * Real.pi),
      (fderiv ℝ (coarsePhysBasisFn (0, 1)) x = 0 ∨ fderiv ℝ (coarsePhysBasisFn (0, 5)) x = 0) ∧
      ⟪∇ (coarsePhysBasisFn (0, 1)) x, ∇ (coarsePhysBasisFn (0, 5)) x⟫_ℝ = 0) ∧
    ∫ x in (sectorDomain (2 * Real.pi) : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪∇ (coarsePhysBasisFn (0, 1)) x, ∇ (coarsePhysBasisFn (0, 5)) x⟫_ℝ = 0 := by
  have hc0 := (contDiff_coord 0).continuous; have hc1 := (contDiff_coord 1).continuous
  let U₁ : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 0 < 0 ∨ y 1 < 0}
  let U₅ : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 < y 0 ∨ 0 < y 1}
  have hU₁ : IsOpen U₁ := (isOpen_lt hc0 continuous_const).union (isOpen_lt hc1 continuous_const)
  have hU₅ : IsOpen U₅ := (isOpen_lt continuous_const hc0).union (isOpen_lt continuous_const hc1)
  have hb0 {i₂ : Fin 9} {y : EuclideanSpace ℝ (Fin 2)} (hyc : y ∈ diskWithCrack)
      (ha : angularBSpline i₂ (diskParamInv y).2 = 0) : coarsePhysBasisFn (0, i₂) y = 0 := by
    rw [coarsePhysBasisFn_of_mem _ hyc, diskNURBSBasis_apply, NURBS.basis_apply,
      diskBSplineBasis_apply, ha, mul_zero, mul_zero, zero_div]
  have hr_pos {y : EuclideanSpace ℝ (Fin 2)} (hyc : y ∈ diskWithCrack) : 0 < ‖y‖ :=
    norm_pos_iff.mpr fun h0 ↦ ((mem_diskWithCrack_iff y).mp hyc).2 (by simp [h0])
  have hq := quarterInv_nonneg_of_nonneg
  have hvan₁ : ∀ y ∈ U₁, coarsePhysBasisFn (0, 1) y = 0 := fun y hy ↦ by
    by_cases hyc : y ∈ diskWithCrack; swap; · exact coarsePhysBasisFn_of_notMem _ hyc
    have hr := hr_pos hyc
    have hge : 1 / 4 ≤ (diskParamInv y).2 := by
      rw [diskParamInv_apply]; dsimp only; split_ifs with hv hu1 hu2
      · rcases hy with hy0 | hy1 <;> exfalso <;>
          [linarith [div_neg_of_neg_of_pos hy0 hr]; linarith [div_neg_of_neg_of_pos hy1 hr]]
      · linarith [hq (y 1 / ‖y‖) (-(y 0 / ‖y‖)) (by linarith) (by linarith)]
      · linarith [hq (-(y 0 / ‖y‖)) (-(y 1 / ‖y‖)) (by linarith) (by linarith)]
      · linarith [hq (-(y 1 / ‖y‖)) (y 0 / ‖y‖) (by linarith) (by linarith)]
    have ha0 : angularBSpline 1 (diskParamInv y).2 = 0 := by
      rw [angularBSpline_one_eq]; split_ifs with hI <;> [(rw [le_antisymm hI.2 hge]; norm_num); rfl]
    exact hb0 hyc ha0
  have hvan₅ : ∀ y ∈ U₅, coarsePhysBasisFn (0, 5) y = 0 := fun y hy ↦ by
    by_cases hyc : y ∈ diskWithCrack; swap; · exact coarsePhysBasisFn_of_notMem _ hyc
    have hr := hr_pos hyc
    have hsq : (y 0 / ‖y‖) ^ 2 + (y 1 / ‖y‖) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hr.ne'),
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hout : (diskParamInv y).2 < 1 / 2 ∨ 3 / 4 ≤ (diskParamInv y).2 := by
      rw [diskParamInv_apply]; dsimp only; split_ifs with hv hu1 hu2
      · left; linarith [(quarterInv_mem_Ico (x := y 0 / ‖y‖) (y := y 1 / ‖y‖) hu1 hv.le
          (by nlinarith [hsq, sq_nonneg (y 1 / ‖y‖ - 1)])).2]
      · left; linarith [(quarterInv_mem_Ico (x := y 1 / ‖y‖) (y := -(y 0 / ‖y‖)) hv (by linarith)
          (by nlinarith [hsq, sq_nonneg (y 0 / ‖y‖ + 1)])).2]
      · rcases hy with hy0 | hy1 <;> exfalso <;>
          [linarith [div_pos hy0 hr]; linarith [div_pos hy1 hr]]
      · right; linarith [hq (-(y 1 / ‖y‖)) (y 0 / ‖y‖) (by linarith) (by linarith)]
    have ha0 : angularBSpline 5 (diskParamInv y).2 = 0 := by
      rw [angularBSpline_five_eq]; split_ifs with hI; swap; · rfl
      rcases hout with hlt | hge <;> [linarith [hI.1]; (rw [le_antisymm hI.2 hge]; norm_num)]
    exact hb0 hyc ha0
  have hpt : ∀ x ∈ sectorDomain (2 * Real.pi),
      (fderiv ℝ (coarsePhysBasisFn (0, 1)) x = 0 ∨ fderiv ℝ (coarsePhysBasisFn (0, 5)) x = 0) ∧
      ⟪∇ (coarsePhysBasisFn (0, 1)) x, ∇ (coarsePhysBasisFn (0, 5)) x⟫_ℝ = 0 := fun x hx ↦ by
    have hx_ne : x ≠ 0 := ne_zero_of_mem_sectorSlitPlane (mem_sectorDomain_iff.mp hx).1
    have hor : x ∈ U₁ ∨ x ∈ U₅ := by
      by_contra hnot
      change ¬ ((x 0 < 0 ∨ x 1 < 0) ∨ (0 < x 0 ∨ 0 < x 1)) at hnot; push Not at hnot
      apply hx_ne; ext k; fin_cases k <;> simp <;>
        [linarith [hnot.1.1, hnot.2.1]; linarith [hnot.1.2, hnot.2.2]]
    have hfd : fderiv ℝ (coarsePhysBasisFn (0, 1)) x = 0 ∨
        fderiv ℝ (coarsePhysBasisFn (0, 5)) x = 0 :=
      hor.imp
        (fun h1 ↦ ((Filter.eventuallyEq_of_mem (hU₁.mem_nhds h1) hvan₁).fderiv_eq).trans (by simp))
        (fun h5 ↦ ((Filter.eventuallyEq_of_mem (hU₅.mem_nhds h5) hvan₅).fderiv_eq).trans (by simp))
    refine ⟨hfd, ?_⟩; rcases hfd with h1 | h5 <;>
      [rw [TauCeti.gradient_eq_zero_iff.mpr h1, inner_zero_left];
       rw [TauCeti.gradient_eq_zero_iff.mpr h5, inner_zero_right]]
  refine ⟨not_memHs_one_coarsePhysBasisFn_zero 1, not_memHs_one_coarsePhysBasisFn_zero 5, hpt, ?_⟩
  rw [setIntegral_congr_fun (sectorDomain (2 * Real.pi)).isOpen.measurableSet fun x hx ↦
    (hpt x hx).2]; simp

/-! ### 3. General Refined `V_h` Pushforward Spaces and `V_h ⊄ H¹(Ω)` -/

private noncomputable def physPushforwardLinearMap :
    (paramUnitSquare → ℝ) →ₗ[ℝ] (diskWithCrack → ℝ) where
  toFun f := f ∘ diskParamEquiv.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Physical pushforward `{f ∘ F⁻¹ : f ∈ V̂}` of any parametric subspace `V̂` on
`paramUnitSquare` (Section 4.2, line 1068). -/
noncomputable def physPushforwardSpace (Vhat : Submodule ℝ (paramUnitSquare → ℝ)) :
    Submodule ℝ (diskWithCrack → ℝ) :=
  Vhat.map physPushforwardLinearMap

@[simp, grind =] theorem mem_physPushforwardSpace_iff (Vhat : Submodule ℝ (paramUnitSquare → ℝ))
    (g : diskWithCrack → ℝ) :
    g ∈ physPushforwardSpace Vhat ↔ ∃ f ∈ Vhat, f ∘ diskParamEquiv.symm = g := by rfl

/-- Monotonicity of `physPushforwardSpace` with respect to parametric space inclusion. -/
theorem physPushforwardSpace_mono {V₁ V₂ : Submodule ℝ (paramUnitSquare → ℝ)} (h : V₁ ≤ V₂) :
    physPushforwardSpace V₁ ≤ physPushforwardSpace V₂ :=
  Submodule.map_mono h

/-- Exact identification `coarsePhysNURBSSpace = physPushforwardSpace coarseParamNURBSSpace`
(Section 4.2, eq. (4.3)). -/
theorem coarsePhysNURBSSpace_eq_physPushforwardSpace :
    coarsePhysNURBSSpace = physPushforwardSpace coarseParamNURBSSpace := by
  apply le_antisymm
  · rw [coarsePhysNURBSSpace, Isoparametric.space_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_physPushforwardSpace_iff]
    refine ⟨coarseParamNURBSBasis i, Isoparametric.mem_refSpace coarseParamNURBSBasis i, ?_⟩
    rfl
  · rintro g hg
    obtain ⟨f, hf, hfg⟩ := (mem_physPushforwardSpace_iff _ _).mp hg
    rw [← hfg]
    refine (Isoparametric.mem_space_iff_comp_mem_refSpace
      diskParamEquiv coarseParamNURBSBasis).mpr ?_
    rwa [show (f ∘ diskParamEquiv.symm) ∘ diskParamEquiv = f from by ext x; simp]

/-- Zero extension of a function on `diskWithCrack` to the ambient plane `ℝ²`. -/
noncomputable def extZeroDisk (f : diskWithCrack → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  @dite ℝ (x ∈ diskWithCrack) (Classical.propDecidable _) (fun h ↦ f ⟨x, h⟩) (fun _ ↦ 0)

@[simp, grind =] theorem extZeroDisk_of_mem (f : diskWithCrack → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskWithCrack) : extZeroDisk f x = f ⟨x, hx⟩ := by
  dsimp only [extZeroDisk]; split_ifs; rfl

@[simp, grind =] theorem extZeroDisk_of_notMem (f : diskWithCrack → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ diskWithCrack) : extZeroDisk f x = 0 := by
  dsimp only [extZeroDisk]; split_ifs; rfl

/-- `extZeroDisk` agrees identically with `coarsePhysBasisFn i` on `coarsePhysNURBSBasis i`. -/
theorem extZeroDisk_coarsePhysNURBSBasis (i : Fin 2 × Fin 9) :
    extZeroDisk (coarsePhysNURBSBasis i) = coarsePhysBasisFn i := by
  ext x
  by_cases hx : x ∈ diskWithCrack
  · exact (extZeroDisk_of_mem _ hx).trans (coarsePhysBasisFn_coe i ⟨x, hx⟩).symm
  · rw [extZeroDisk_of_notMem _ hx, coarsePhysBasisFn_of_notMem _ hx]

/-- **General refinement variational crime `V_h ⊄ H¹(Ω)`** (Section 4.3, line 1079): for ANY
parametric subspace `V̂` containing `coarseParamNURBSSpace`, the physical pushforward space
`physPushforwardSpace V̂` contains a function whose zero extension fails `H¹(Ω(2π))`. -/
theorem exists_mem_physPushforwardSpace_not_memHs_one
    {Vhat : Submodule ℝ (paramUnitSquare → ℝ)} (hV : coarseParamNURBSSpace ≤ Vhat) :
    ∃ f ∈ physPushforwardSpace Vhat,
      ¬ MeasureTheory.MemHs (sectorDomain (2 * Real.pi)) 1 (extZeroDisk f) := by
  refine ⟨coarsePhysNURBSBasis (0, 0), ?_, ?_⟩
  · exact physPushforwardSpace_mono hV
      (coarsePhysNURBSSpace_eq_physPushforwardSpace ▸
        Isoparametric.pushforward_mem_space diskParamEquiv coarseParamNURBSBasis (0, 0))
  · rw [extZeroDisk_coarsePhysNURBSBasis]
    exact not_memHs_one_coarsePhysBasisFn_zero 0

/-- Graded parametric bivariate B-spline basis restricted to `paramUnitSquare`. -/
noncomputable def gradedParamBSplineBasis (J₁ J₂ : ℕ) (μ : ℝ) (j : Fin (J₁ + 1) × Fin (J₂ + 5))
    (p : paramUnitSquare) : ℝ :=
  gradedDiskBSplineBasis J₁ J₂ μ j p.1

@[simp, grind =] theorem gradedParamBSplineBasis_apply (J₁ J₂ : ℕ) (μ : ℝ)
    (j : Fin (J₁ + 1) × Fin (J₂ + 5)) (p : paramUnitSquare) :
    gradedParamBSplineBasis J₁ J₂ μ j p = gradedDiskBSplineBasis J₁ J₂ μ j p.1 := by rfl

/-- Graded parametric bivariate B-spline space `S_p(Ξ)` on `paramUnitSquare` (Section 4.4.1). -/
noncomputable def gradedParamBSplineSpace (J₁ J₂ : ℕ) (μ : ℝ) :
    Submodule ℝ (paramUnitSquare → ℝ) :=
  Isoparametric.refSpace (gradedParamBSplineBasis J₁ J₂ μ)

/-- Graded parametric bivariate NURBS basis restricted to `paramUnitSquare`. -/
noncomputable def gradedParamNURBSBasis (J₁ J₂ : ℕ) (μ : ℝ) (j : Fin (J₁ + 1) × Fin (J₂ + 5))
    (p : paramUnitSquare) : ℝ :=
  gradedDiskNURBSBasis J₁ J₂ μ j p.1

@[simp, grind =] theorem gradedParamNURBSBasis_apply (J₁ J₂ : ℕ) (μ : ℝ)
    (j : Fin (J₁ + 1) × Fin (J₂ + 5)) (p : paramUnitSquare) :
    gradedParamNURBSBasis J₁ J₂ μ j p = gradedDiskNURBSBasis J₁ J₂ μ j p.1 := by rfl

/-- Graded parametric bivariate NURBS space `N_p(Ξ, W)` on `paramUnitSquare` (Section 4.4.1). -/
noncomputable def gradedParamNURBSSpace (J₁ J₂ : ℕ) (μ : ℝ) :
    Submodule ℝ (paramUnitSquare → ℝ) :=
  Isoparametric.refSpace (gradedParamNURBSBasis J₁ J₂ μ)

/-- Graded physical isoparametric NURBS space `V_h = N_p(Ξ, W) ∘ F⁻¹` on `diskWithCrack`
(Section 4.2 & 4.4.1). -/
noncomputable def gradedPhysNURBSSpace (J₁ J₂ : ℕ) (μ : ℝ) : Submodule ℝ (diskWithCrack → ℝ) :=
  physPushforwardSpace (gradedParamNURBSSpace J₁ J₂ μ)

/-- Nested parametric B-spline spaces `S_{p⁰}(Ξ⁰) ≤ S_p(Ξ)` (`1 ≤ J₁`, `4 ∣ J₂`, `1 ≤ J₂`,
`0 < μ`). -/
theorem coarseParamBSplineSpace_le_gradedParamBSplineSpace {J₁ J₂ : ℕ} (hJ₁ : 1 ≤ J₁)
    (hdiv : 4 ∣ J₂) (hJ₂ : 1 ≤ J₂) {μ : ℝ} (hμ : 0 < μ) :
    coarseParamBSplineSpace ≤ gradedParamBSplineSpace J₁ J₂ μ := by
  rw [coarseParamBSplineSpace, Isoparametric.refSpace_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact (gradedRefinement_preserves_spaces_and_diskParam hJ₁ hdiv hJ₂ hμ).2.2.1 i

/-- Nested parametric NURBS spaces `N_{p⁰}(Ξ⁰, W) ≤ N_p(Ξ, W)` (`1 ≤ J₁`, `4 ∣ J₂`, `1 ≤ J₂`,
`0 < μ`). -/
theorem coarseParamNURBSSpace_le_gradedParamNURBSSpace {J₁ J₂ : ℕ} (hJ₁ : 1 ≤ J₁)
    (hdiv : 4 ∣ J₂) (hJ₂ : 1 ≤ J₂) {μ : ℝ} (hμ : 0 < μ) :
    coarseParamNURBSSpace ≤ gradedParamNURBSSpace J₁ J₂ μ := by
  rw [coarseParamNURBSSpace, Isoparametric.refSpace_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact (gradedRefinement_preserves_spaces_and_diskParam hJ₁ hdiv hJ₂ hμ).2.2.2 i

/-- Nested physical NURBS spaces `V_h⁰ ≤ V_h` (`1 ≤ J₁`, `4 ∣ J₂`, `1 ≤ J₂`, `0 < μ`). -/
theorem coarsePhysNURBSSpace_le_gradedPhysNURBSSpace {J₁ J₂ : ℕ} (hJ₁ : 1 ≤ J₁)
    (hdiv : 4 ∣ J₂) (hJ₂ : 1 ≤ J₂) {μ : ℝ} (hμ : 0 < μ) :
    coarsePhysNURBSSpace ≤ gradedPhysNURBSSpace J₁ J₂ μ := by
  rw [coarsePhysNURBSSpace_eq_physPushforwardSpace, gradedPhysNURBSSpace]
  exact physPushforwardSpace_mono (coarseParamNURBSSpace_le_gradedParamNURBSSpace hJ₁ hdiv hJ₂ hμ)

/-- **Variational crime for every graded/uniform refinement `V_h` (`1 ≤ J₁`, `4 ∣ J₂`, `1 ≤ J₂`,
`0 < μ`)**: `gradedPhysNURBSSpace J₁ J₂ μ` always contains an element failing `H¹(Ω(2π))`. -/
theorem exists_mem_gradedPhysNURBSSpace_not_memHs_one {J₁ J₂ : ℕ} (hJ₁ : 1 ≤ J₁)
    (hdiv : 4 ∣ J₂) (hJ₂ : 1 ≤ J₂) {μ : ℝ} (hμ : 0 < μ) :
    ∃ f ∈ gradedPhysNURBSSpace J₁ J₂ μ,
      ¬ MeasureTheory.MemHs (sectorDomain (2 * Real.pi)) 1 (extZeroDisk f) :=
  exists_mem_physPushforwardSpace_not_memHs_one
    (coarseParamNURBSSpace_le_gradedParamNURBSSpace hJ₁ hdiv hJ₂ hμ)

/-! ### 4. `C⁰`-Continuity and Non-`C¹` Regularity Along Quarter Interfaces -/

private lemma continuousOn_ite_Icc_Icc {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hfg : f b = g b) :
    ContinuousOn (fun t ↦ if t ∈ Icc a b then f t else if t ∈ Icc b c then g t else 0)
      (Icc a c) := by
  let F : ℝ → ℝ := fun t ↦ if t ∈ Icc a b then f t else if t ∈ Icc b c then g t else 0
  have hF1 : ContinuousOn F (Icc a b) := hf.continuousOn.congr fun t ht ↦ by
    dsimp only [F]; simp only [ht, ↓reduceIte]
  have hF2 : ContinuousOn F (Icc b c) := hg.continuousOn.congr fun t ht ↦ by
    dsimp only [F]; split_ifs with ht1
    · rw [le_antisymm ht1.2 ht.1, hfg]
    · rfl
  have hunion : Icc a b ∪ Icc b c = Icc a c := by
    ext t; exact ⟨fun h ↦ h.elim (fun h ↦ ⟨h.1, h.2.trans hbc⟩) (fun h ↦ ⟨hab.trans h.1, h.2⟩),
      fun ht ↦ (le_or_gt t b).elim (fun htb ↦ Or.inl ⟨ht.1, htb⟩) (fun htb ↦ Or.inr ⟨htb.le, ht.2⟩)⟩
  simpa only [hunion] using hF1.union_of_isClosed hF2 isClosed_Icc isClosed_Icc

private lemma continuousOn_ite_Icc_single {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {f : ℝ → ℝ} (hf : Continuous f) (hfb : f b = 0) (hfc : f c = 0) :
    ContinuousOn (fun t ↦ if t ∈ Icc b c then f t else 0) (Icc a d) := by
  let F : ℝ → ℝ := fun t ↦ if t ∈ Icc b c then f t else 0
  have hL : ContinuousOn F (Icc a b) := continuousOn_const.congr fun t ht ↦ by
    dsimp only [F]; split_ifs with h; · rw [le_antisymm ht.2 h.1, hfb]
    · rfl
  have hM : ContinuousOn F (Icc b c) := hf.continuousOn.congr fun t ht ↦ by
    dsimp only [F]; simp only [ht, ↓reduceIte]
  have hR : ContinuousOn F (Icc c d) := continuousOn_const.congr fun t ht ↦ by
    dsimp only [F]; split_ifs with h; · rw [le_antisymm h.2 ht.1, hfc]
    · rfl
  have hunion : Icc a b ∪ Icc b c ∪ Icc c d = Icc a d := by
    ext t; refine ⟨fun h ↦ ?_, fun ht ↦ ?_⟩
    · rcases h with (h | h) | h
      exacts [⟨h.1, h.2.trans (hbc.trans hcd)⟩, ⟨hab.trans h.1, h.2.trans hcd⟩,
        ⟨(hab.trans hbc).trans h.1, h.2⟩]
    · rcases le_or_gt t b with htb | htb
      · exact Or.inl (Or.inl ⟨ht.1, htb⟩)
      · exact (le_or_gt t c).elim (fun htc ↦ Or.inl (Or.inr ⟨htb.le, htc⟩))
          (fun htc ↦ Or.inr ⟨htc.le, ht.2⟩)
  rw [← hunion]
  exact ((hL.union_of_isClosed hM isClosed_Icc isClosed_Icc).union_of_isClosed
    hR (isClosed_Icc.union isClosed_Icc) isClosed_Icc)

private lemma continuousOn_ite_Icc_bridge {a b c d e : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfb : f b = 0) (hfg : f c = g c) (hgd : g d = 0) :
    ContinuousOn (fun t ↦ if t ∈ Icc b c then f t else if t ∈ Icc c d then g t else 0)
      (Icc a e) := by
  let F : ℝ → ℝ := fun t ↦ if t ∈ Icc b c then f t else if t ∈ Icc c d then g t else 0
  have h1 : ContinuousOn F (Icc a b) := continuousOn_const.congr fun t ht ↦ by
    dsimp only [F]; split_ifs with hbc' hcd'
    · rw [le_antisymm ht.2 hbc'.1, hfb]
    · have htc : t = c := le_antisymm (ht.2.trans hbc) hcd'.1
      have hbc_eq : b = c := le_antisymm hbc (htc ▸ ht.2)
      rw [htc, ← hfg, ← hbc_eq, hfb]
    · rfl
  have h2 : ContinuousOn F (Icc b d) := continuousOn_ite_Icc_Icc hbc hcd hf hg hfg
  have h3 : ContinuousOn F (Icc d e) := continuousOn_const.congr fun t ht ↦ by
    dsimp only [F]; split_ifs with hbc' hcd'
    · have htd : t = d := le_antisymm (hbc'.2.trans hcd) ht.1
      have hcd_eq : c = d := le_antisymm hcd (htd ▸ hbc'.2)
      rw [htd, ← hcd_eq, hfg, hcd_eq, hgd]
    · rw [le_antisymm hcd'.2 ht.1, hgd]
    · rfl
  have hunion : Icc a b ∪ Icc b d ∪ Icc d e = Icc a e := by
    ext t; refine ⟨fun h ↦ ?_, fun ht ↦ ?_⟩
    · rcases h with (h | h) | h
      exacts [⟨h.1, h.2.trans (hbc.trans (hcd.trans hde))⟩, ⟨hab.trans h.1, h.2.trans hde⟩,
        ⟨(hab.trans (hbc.trans hcd)).trans h.1, h.2⟩]
    · rcases le_or_gt t b with htb | htb
      · exact Or.inl (Or.inl ⟨ht.1, htb⟩)
      · exact (le_or_gt t d).elim (fun htd ↦ Or.inl (Or.inr ⟨htb.le, htd⟩))
          (fun htd ↦ Or.inr ⟨htd.le, ht.2⟩)
  rw [← hunion]
  exact ((h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc).union_of_isClosed
    h3 (isClosed_Icc.union isClosed_Icc) isClosed_Icc)

/-- Every coarse quadratic angular B-spline `angularBSpline i₂` is continuous on `[0, 1]`
(Section 5.3, line 1471; Appendix A, line 1968). -/
theorem continuousOn_angularBSpline (i₂ : Fin 9) :
    ContinuousOn (angularBSpline i₂) (Icc (0 : ℝ) 1) := by
  fin_cases i₂
  · rw [show angularBSpline ⟨0, by decide⟩ = _ from funext angularBSpline_zero_eq]
    have h := continuousOn_ite_Icc_Icc (a := (0 : ℝ)) (b := 1 / 4) (c := 1)
      (f := fun t : ℝ ↦ (1 - 4 * t) ^ 2) (g := fun _ : ℝ ↦ (0 : ℝ))
      (by norm_num) (by norm_num) (by fun_prop) continuous_const (by norm_num)
    exact h.congr fun t ht ↦ by dsimp only; split_ifs <;> rfl
  · rw [show angularBSpline ⟨1, by decide⟩ = _ from funext angularBSpline_one_eq]
    exact continuousOn_ite_Icc_single (a := (0 : ℝ)) (b := 0) (c := 1 / 4) (d := 1)
      le_rfl (by norm_num) (by norm_num) (by fun_prop) (by norm_num) (by norm_num)
  · rw [show angularBSpline ⟨2, by decide⟩ = _ from funext angularBSpline_two_eq]
    exact continuousOn_ite_Icc_bridge (a := (0 : ℝ)) (b := 0) (c := 1 / 4) (d := 1 / 2)
      (e := 1) le_rfl (by norm_num) (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
      (by norm_num) (by norm_num) (by norm_num)
  · rw [show angularBSpline ⟨3, by decide⟩ = _ from funext angularBSpline_three_eq]
    exact continuousOn_ite_Icc_single (a := (0 : ℝ)) (b := 1 / 4) (c := 1 / 2) (d := 1)
      (by norm_num) (by norm_num) (by norm_num) (by fun_prop) (by norm_num) (by norm_num)
  · rw [show angularBSpline ⟨4, by decide⟩ = _ from funext angularBSpline_four_eq]
    exact continuousOn_ite_Icc_bridge (a := (0 : ℝ)) (b := 1 / 4) (c := 1 / 2) (d := 3 / 4)
      (e := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop) (by norm_num) (by norm_num) (by norm_num)
  · rw [show angularBSpline ⟨5, by decide⟩ = _ from funext angularBSpline_five_eq]
    exact continuousOn_ite_Icc_single (a := (0 : ℝ)) (b := 1 / 2) (c := 3 / 4) (d := 1)
      (by norm_num) (by norm_num) (by norm_num) (by fun_prop) (by norm_num) (by norm_num)
  · rw [show angularBSpline ⟨6, by decide⟩ = _ from funext angularBSpline_six_eq]
    exact continuousOn_ite_Icc_bridge (a := (0 : ℝ)) (b := 1 / 2) (c := 3 / 4) (d := 1)
      (e := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl (by fun_prop) (by fun_prop)
      (by norm_num) (by norm_num) (by norm_num)
  · rw [show angularBSpline ⟨7, by decide⟩ = _ from funext angularBSpline_seven_eq]
    exact continuousOn_ite_Icc_single (a := (0 : ℝ)) (b := 3 / 4) (c := 1) (d := 1)
      (by norm_num) (by norm_num) le_rfl (by fun_prop) (by norm_num) (by norm_num)
  · rw [show angularBSpline ⟨8, by decide⟩ = _ from funext angularBSpline_eight_eq]
    have h := continuousOn_ite_Icc_Icc (a := (0 : ℝ)) (b := 3 / 4) (c := 1)
      (f := fun _ : ℝ ↦ (0 : ℝ)) (g := fun t : ℝ ↦ (4 * t - 3) ^ 2)
      (by norm_num) (by norm_num) continuous_const (by fun_prop) (by norm_num)
    exact h.congr fun t ht ↦ by
      dsimp only
      rcases le_or_gt t (3 / 4 : ℝ) with hle | hgt
      · have h0 : t ∈ Icc (0 : ℝ) (3 / 4) := ⟨ht.1, hle⟩
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd h0 hn]
        split_ifs with h1
        · rw [le_antisymm hle h1.1]; norm_num
        · rfl
      · have h0 : ¬ (t ∈ Icc (0 : ℝ) (3 / 4)) := fun h ↦ not_le.mpr hgt h.2
        have h1 : t ∈ Icc (3 / 4 : ℝ) 1 := ⟨hgt.le, ht.2⟩
        rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h0,
          ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn]

/-- Continuity of `angularBSpline i₂` at every point away from the clamped outer boundary
`{0, 1}` (in particular, `ContinuousAt (angularBSpline i₂) ζ₂` for all `ζ₂ ∈ (0, 1)`). -/
theorem continuous_angularBSpline_of_ne_endpoints (i₂ : Fin 9) {ζ₂ : ℝ} (h0 : ζ₂ ≠ 0)
    (h1 : ζ₂ ≠ 1) : ContinuousAt (angularBSpline i₂) ζ₂ := by
  rcases lt_or_gt_of_ne h0 with hlt0 | hgt0
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (by filter_upwards [isOpen_Iio.mem_nhds hlt0] with t ht
          exact (angularBSpline_eq_zero_of_notMem i₂ (fun h ↦ not_lt.mpr h.1 ht)).symm)
  · rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
    · exact (continuousOn_angularBSpline i₂).continuousAt (Icc_mem_nhds hgt0 hlt1)
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (by filter_upwards [isOpen_Ioi.mem_nhds hgt1] with t ht
            exact (angularBSpline_eq_zero_of_notMem i₂ (fun h ↦ not_lt.mpr h.2 ht)).symm)

private lemma not_differentiableAt_of_left_right_deriv {f : ℝ → ℝ} {x dL dR : ℝ}
    (hL : HasDerivWithinAt f dL (Iic x) x) (hR : HasDerivWithinAt f dR (Ici x) x)
    (hne : dL ≠ dR) : ¬ DifferentiableAt ℝ f x := by
  intro hd
  have h1 := hd.hasDerivAt.hasDerivWithinAt (s := Iic x)
  have h2 := hd.hasDerivAt.hasDerivWithinAt (s := Ici x)
  exact hne (((uniqueDiffWithinAt_Iic x).eq_deriv (Iic x) h1 hL).symm.trans
    ((uniqueDiffWithinAt_Ici x).eq_deriv (Ici x) h2 hR))

private lemma not_differentiableAt_angularBSpline_bridge (i₂ : Fin 9) {a x b : ℝ} (hax : a < x)
    (hxb : x < b) (hf : ∀ t ∈ Icc a x, angularBSpline i₂ t = (4 * t - 4 * x + 1) ^ 2)
    (hg : ∀ t ∈ Icc x b, angularBSpline i₂ t = (1 + 4 * x - 4 * t) ^ 2) :
    ¬ DifferentiableAt ℝ (angularBSpline i₂) x := by
  have hL_poly : HasDerivAt (fun t : ℝ ↦ (4 * t - 4 * x + 1) ^ 2) 8 x := by
    have h := ((((hasDerivAt_id' x).const_mul 4).sub_const (4 * x)).add_const 1).pow 2
    convert h using 1; dsimp; ring
  have hR_poly : HasDerivAt (fun t : ℝ ↦ (1 + 4 * x - 4 * t) ^ 2) (-8) x := by
    have h := ((hasDerivAt_const x (1 + 4 * x)).sub ((hasDerivAt_id' x).const_mul 4)).pow 2
    convert h using 1; dsimp; ring
  have hL : HasDerivWithinAt (angularBSpline i₂) 8 (Iic x) x := by
    refine hL_poly.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (by simp)
    have hmem : Ioc a x ∈ 𝓝[Iic x] x :=
      Filter.inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hax)) self_mem_nhdsWithin
    filter_upwards [hmem] with t ht using hf t ⟨ht.1.le, ht.2⟩
  have hR : HasDerivWithinAt (angularBSpline i₂) (-8) (Ici x) x := by
    refine hR_poly.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (by simp)
    have hmem : Ico x b ∈ 𝓝[Ici x] x :=
      Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hxb))
    filter_upwards [hmem] with t ht using hg t ⟨ht.1, ht.2.le⟩
  exact not_differentiableAt_of_left_right_deriv hL hR (by norm_num)

/-- Non-`C¹` interface at `ζ₂ = 1 / 4` (Appendix A, line 1968): `angularBSpline 2` has left
slope `+8` and right slope `-8`, hence is not differentiable at `1 / 4`. -/
theorem not_differentiableAt_angularBSpline_quarter :
    ¬ DifferentiableAt ℝ (angularBSpline 2) (1 / 4) :=
  not_differentiableAt_angularBSpline_bridge 2 (a := 0) (x := 1 / 4) (b := 1 / 2) (by norm_num)
    (by norm_num)
    (fun t ht ↦ by rw [angularBSpline_two_eq, ite_eq_left_iff.mpr fun h ↦ absurd ht h]; ring)
    (fun t ht ↦ by
      rw [angularBSpline_two_eq, ite_eq_right_iff.mpr fun h ↦ by
        rw [le_antisymm h.2 ht.1]; norm_num, ite_eq_left_iff.mpr fun h ↦ absurd ht h]; ring)

/-- Non-`C¹` interface at `ζ₂ = 1 / 2` (Appendix A, line 1968): `angularBSpline 4` has left
slope `+8` and right slope `-8`, hence is not differentiable at `1 / 2`. -/
theorem not_differentiableAt_angularBSpline_half :
    ¬ DifferentiableAt ℝ (angularBSpline 4) (1 / 2) :=
  not_differentiableAt_angularBSpline_bridge 4 (a := 1 / 4) (x := 1 / 2) (b := 3 / 4)
    (by norm_num) (by norm_num)
    (fun t ht ↦ by rw [angularBSpline_four_eq, ite_eq_left_iff.mpr fun h ↦ absurd ht h]; ring)
    (fun t ht ↦ by
      rw [angularBSpline_four_eq, ite_eq_right_iff.mpr fun h ↦ by
        rw [le_antisymm h.2 ht.1]; norm_num, ite_eq_left_iff.mpr fun h ↦ absurd ht h]; ring)

/-- Non-`C¹` interface at `ζ₂ = 3 / 4` (Appendix A, line 1968): `angularBSpline 6` has left
slope `+8` and right slope `-8`, hence is not differentiable at `3 / 4`. -/
theorem not_differentiableAt_angularBSpline_threeQuarters :
    ¬ DifferentiableAt ℝ (angularBSpline 6) (3 / 4) :=
  not_differentiableAt_angularBSpline_bridge 6 (a := 1 / 2) (x := 3 / 4) (b := 1)
    (by norm_num) (by norm_num)
    (fun t ht ↦ by rw [angularBSpline_six_eq, ite_eq_left_iff.mpr fun h ↦ absurd ht h]; ring)
    (fun t ht ↦ by
      rw [angularBSpline_six_eq, ite_eq_right_iff.mpr fun h ↦ by
        rw [le_antisymm h.2 ht.1]; norm_num, ite_eq_left_iff.mpr fun h ↦ absurd ht h]; ring)

private lemma continuousAt_ite_of_eq {X : Type*} [TopologicalSpace X] {P : X → Prop}
    [DecidablePred P] {f g : X → ℝ} {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hfg : f x = g x) : ContinuousAt (fun y ↦ if P y then f y else g y) x := by
  rw [ContinuousAt, Filter.tendsto_iff_forall_eventually_mem]
  intro s hs
  have hsf : s ∈ 𝓝 (f x) := by
    by_cases hp : P x
    · rwa [ite_eq_left_iff.mpr fun h ↦ absurd hp h] at hs
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, ← hfg] at hs; exact hs
  have hsg : s ∈ 𝓝 (g x) := hfg ▸ hsf
  filter_upwards [hf.tendsto.eventually hsf, hg.tendsto.eventually hsg] with y hyf hyg
  split_ifs <;> assumption

private lemma continuousAt_quarterInv_fun {X : Type*} [TopologicalSpace X] {u v : X → ℝ} {x : X}
    (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (hd : u x + (Real.sqrt 2 - 1) * v x + 1 ≠ 0) :
    ContinuousAt (fun y ↦ quarterInv (u y) (v y)) x := by
  simp_rw [quarterInv_apply]
  exact (continuousAt_const.mul hv).div
    ((hu.add (continuousAt_const.mul hv)).add continuousAt_const) hd

private lemma quarterInv_den_pos_of_ge_half (a b : ℝ) (ha : -1 / 2 ≤ a) (hb : -1 / 2 ≤ b) :
    a + (Real.sqrt 2 - 1) * b + 1 ≠ 0 := by
  have hs1 : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  nlinarith

private lemma quarterInv_zero_one : quarterInv 0 1 = 1 := by
  rw [quarterInv_apply]; norm_num

/-- Continuity of the inverse parameterization `diskParamInv` at every point of
`diskWithCrack` (establishing homeomorphism across all four quarter interfaces). -/
theorem continuousAt_diskParamInv {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ diskWithCrack) :
    ContinuousAt diskParamInv x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ hx.2 (by simp [h0])
  have hc0 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x :=
    (contDiff_coord 0).continuous.continuousAt
  have hc1 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) x :=
    (contDiff_coord 1).continuous.continuousAt
  have hnorm : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) x :=
    continuous_norm.continuousAt
  have hu : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 / ‖y‖) x := hc0.div hnorm hr.ne'
  have hv : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 / ‖y‖) x := hc1.div hnorm hr.ne'
  have huN : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 0 / ‖y‖)) x := hu.neg
  have hvN : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(y 1 / ‖y‖)) x := hv.neg
  let q0 (y : EuclideanSpace ℝ (Fin 2)) : ℝ := quarterInv (y 0 / ‖y‖) (y 1 / ‖y‖) / 4
  let q1 (y : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 + quarterInv (y 1 / ‖y‖) (-(y 0 / ‖y‖))) / 4
  let q2 (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
    (2 + quarterInv (-(y 0 / ‖y‖)) (-(y 1 / ‖y‖))) / 4
  let q3 (y : EuclideanSpace ℝ (Fin 2)) : ℝ := (3 + quarterInv (-(y 1 / ‖y‖)) (y 0 / ‖y‖)) / 4
  let qf (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
    if 0 < y 1 / ‖y‖ then (if 0 < y 0 / ‖y‖ then q0 y else q1 y)
    else (if y 0 / ‖y‖ < 0 then q2 y else q3 y)
  have hsq : (x 0 / ‖x‖) ^ 2 + (x 1 / ‖x‖) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hr.ne'),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hD := quarterInv_den_pos_of_ge_half
  have hqf_cont : ContinuousAt qf x := by
    rcases lt_trichotomy (x 1) 0 with hx1_lt | hx1_eq | hx1_gt
    · have hv_lt : ∀ᶠ y in 𝓝 x, y 1 / ‖y‖ < 0 :=
        hv.eventually (isOpen_Iio.mem_nhds (div_neg_of_neg_of_pos hx1_lt hr))
      have hv_neg : 0 < -(x 1 / ‖x‖) := neg_pos.mpr (div_neg_of_neg_of_pos hx1_lt hr)
      have hc2 (ha : -1 / 2 ≤ -(x 0 / ‖x‖)) : ContinuousAt q2 x :=
        (continuousAt_const.add (continuousAt_quarterInv_fun huN hvN
          (hD _ _ ha (by linarith)))).div_const 4
      have hc3 (hb : -1 / 2 ≤ x 0 / ‖x‖) : ContinuousAt q3 x :=
        (continuousAt_const.add (continuousAt_quarterInv_fun hvN hu
          (hD _ _ (by linarith) hb))).div_const 4
      rcases lt_trichotomy (x 0) 0 with hx0 | hx0 | hx0
      · have hu_lt : ∀ᶠ y in 𝓝 x, y 0 / ‖y‖ < 0 :=
          hu.eventually (isOpen_Iio.mem_nhds (div_neg_of_neg_of_pos hx0 hr))
        refine (hc2 (by linarith [div_neg_of_neg_of_pos hx0 hr])).congr ?_
        filter_upwards [hv_lt, hu_lt] with y hy1 hy0
        dsimp only [qf]; split_ifs <;> first | rfl | (exfalso; linarith)
      · have hv1 : x 1 / ‖x‖ = -1 := by
          have h0 : x 0 / ‖x‖ = 0 := by simp [hx0]
          rw [h0, zero_pow two_ne_zero, zero_add] at hsq; nlinarith [hv_neg]
        refine (continuousAt_ite_of_eq (P := fun y ↦ y 0 / ‖y‖ < 0)
          (hc2 (by simp [hx0]; norm_num)) (hc3 (by simp [hx0]; norm_num)) ?_).congr ?_
        · have h0 : x 0 / ‖x‖ = 0 := by simp [hx0]
          dsimp only [q2, q3]; rw [h0, neg_zero, hv1, neg_neg, quarterInv_zero_one]
          simp [quarterInv_apply]; norm_num
        · filter_upwards [hv_lt] with y hy1
          dsimp only [qf]; split_ifs <;> first | rfl | (exfalso; linarith)
      · have hu_gt : ∀ᶠ y in 𝓝 x, 0 < y 0 / ‖y‖ :=
          hu.eventually (isOpen_Ioi.mem_nhds (div_pos hx0 hr))
        refine (hc3 (by linarith [div_pos hx0 hr])).congr ?_
        filter_upwards [hv_lt, hu_gt] with y hy1 hy0
        dsimp only [qf]; split_ifs <;> first | rfl | (exfalso; linarith)
    · have hx0_lt : x 0 < 0 := by by_contra hge; push Not at hge; exact hx.2 ⟨hge, hx1_eq⟩
      have hu_lt : ∀ᶠ y in 𝓝 x, y 0 / ‖y‖ < 0 :=
        hu.eventually (isOpen_Iio.mem_nhds (div_neg_of_neg_of_pos hx0_lt hr))
      have hu1 : x 0 / ‖x‖ = -1 := by
        have h0 : x 1 / ‖x‖ = 0 := by simp [hx1_eq]
        rw [h0, zero_pow two_ne_zero, add_zero] at hsq; nlinarith [div_neg_of_neg_of_pos hx0_lt hr]
      have hcT : ContinuousAt q1 x :=
        (continuousAt_const.add (continuousAt_quarterInv_fun hv huN
          (hD _ _ (by simp [hx1_eq]; norm_num) (by rw [hu1]; norm_num)))).div_const 4
      have hcB : ContinuousAt q2 x :=
        (continuousAt_const.add (continuousAt_quarterInv_fun huN hvN
          (hD _ _ (by rw [hu1]; norm_num) (by simp [hx1_eq]; norm_num)))).div_const 4
      refine (continuousAt_ite_of_eq (P := fun y ↦ 0 < y 1 / ‖y‖) hcT hcB ?_).congr ?_
      · have h0 : x 1 / ‖x‖ = 0 := by simp [hx1_eq]
        dsimp only [q1, q2]; rw [h0, neg_zero, hu1, neg_neg, quarterInv_zero_one]
        simp [quarterInv_apply]; norm_num
      · filter_upwards [hu_lt] with y hy0
        dsimp only [qf]; split_ifs <;> first | rfl | (exfalso; linarith)
    · have hv_gt : ∀ᶠ y in 𝓝 x, 0 < y 1 / ‖y‖ :=
        hv.eventually (isOpen_Ioi.mem_nhds (div_pos hx1_gt hr))
      have hv_pos : 0 < x 1 / ‖x‖ := div_pos hx1_gt hr
      have hc0' (ha : -1 / 2 ≤ x 0 / ‖x‖) : ContinuousAt q0 x :=
        (continuousAt_quarterInv_fun hu hv (hD _ _ ha (by linarith))).div_const 4
      have hc1' (hb : -1 / 2 ≤ -(x 0 / ‖x‖)) : ContinuousAt q1 x :=
        (continuousAt_const.add (continuousAt_quarterInv_fun hv huN
          (hD _ _ (by linarith) hb))).div_const 4
      rcases lt_trichotomy (x 0) 0 with hx0 | hx0 | hx0
      · have hu_lt : ∀ᶠ y in 𝓝 x, y 0 / ‖y‖ < 0 :=
          hu.eventually (isOpen_Iio.mem_nhds (div_neg_of_neg_of_pos hx0 hr))
        refine (hc1' (by linarith [div_neg_of_neg_of_pos hx0 hr])).congr ?_
        filter_upwards [hv_gt, hu_lt] with y hy1 hy0
        dsimp only [qf]; split_ifs <;> first | rfl | (exfalso; linarith)
      · have hv1 : x 1 / ‖x‖ = 1 := by
          have h0 : x 0 / ‖x‖ = 0 := by simp [hx0]
          rw [h0, zero_pow two_ne_zero, zero_add] at hsq; nlinarith [hv_pos]
        refine (continuousAt_ite_of_eq (P := fun y ↦ 0 < y 0 / ‖y‖)
          (hc0' (by simp [hx0]; norm_num)) (hc1' (by simp [hx0]; norm_num)) ?_).congr ?_
        · have h0 : x 0 / ‖x‖ = 0 := by simp [hx0]
          dsimp only [q0, q1]; rw [h0, neg_zero, hv1, quarterInv_zero_one]
          simp [quarterInv_apply]
        · filter_upwards [hv_gt] with y hy1
          dsimp only [qf]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hy1 h]
      · have hu_gt : ∀ᶠ y in 𝓝 x, 0 < y 0 / ‖y‖ :=
          hu.eventually (isOpen_Ioi.mem_nhds (div_pos hx0 hr))
        refine (hc0' (by linarith [div_pos hx0 hr])).congr ?_
        filter_upwards [hv_gt, hu_gt] with y hy1 hy0
        dsimp only [qf]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hy1 h, ite_eq_left_iff.mpr fun h ↦ absurd hy0 h]
  exact (hnorm.prodMk hqf_cont).congr (Eventually.of_forall fun y ↦ (diskParamInv_apply y).symm)

private lemma continuousAt_fin_sum {X : Type*} [TopologicalSpace X] (n : ℕ) (f : Fin n → X → ℝ)
    (x : X) (hf : ∀ j, ContinuousAt (f j) x) : ContinuousAt (fun y ↦ ∑ j, f j y) x := by
  induction n with
  | zero => simp [continuousAt_const]
  | succ n ih =>
    have hsum : (fun y ↦ f 0 y + ∑ j : Fin n, f j.succ y) = fun y ↦ ∑ j, f j y := by
      ext y; exact (Fin.sum_univ_succ (f := fun j ↦ f j y)).symm
    exact hsum ▸ (hf 0).fun_add (ih (fun j ↦ f j.succ) fun j ↦ hf j.succ)

/-- Global `C⁰`-continuity of every coarse physical NURBS basis function `coarsePhysBasisFn i`
on `diskWithCrack` (Section 5.3, line 1471). -/
theorem continuousOn_coarsePhysBasisFn (i : Fin 2 × Fin 9) :
    ContinuousOn (coarsePhysBasisFn i) diskWithCrack := by
  have hopen : IsOpen diskWithCrack := by
    rw [diskWithCrack_eq_sectorDomain_two_pi]; exact (sectorDomain (2 * Real.pi)).isOpen
  rw [hopen.continuousOn_iff]
  intro x hx
  have hd := diskParamInv_mem_paramUnitSquare hx
  have hcont_inv := continuousAt_diskParamInv hx
  rcases i with ⟨i₁, i₂⟩
  have hrad : ContinuousAt (fun p : ℝ × ℝ ↦ radialBSpline i₁ p.1) (diskParamInv x) := by
    have hnhds : ∀ᶠ p : ℝ × ℝ in 𝓝 (diskParamInv x), p.1 ∈ Icc (0 : ℝ) 1 :=
      continuousAt_fst.eventually (isOpen_Ioo.mem_nhds hd.1) |>.mono fun _ h ↦ ⟨h.1.le, h.2.le⟩
    fin_cases i₁
    · exact (continuousAt_const.sub continuousAt_fst).congr
        (hnhds.mono fun _ hp ↦ (radialBSpline_zero_eq hp).symm)
    · exact continuousAt_fst.congr (hnhds.mono fun _ hp ↦ (radialBSpline_one_eq hp).symm)
  have hw_cont : ContinuousAt (fun p : ℝ × ℝ ↦ unitWeightFn p.2) (diskParamInv x) := by
    have hsum := continuousAt_fin_sum 9 (fun j (p : ℝ × ℝ) ↦ diskWeights (1, j) *
      angularBSpline j p.2) (diskParamInv x) fun j ↦ continuousAt_const.mul
        ((continuous_angularBSpline_of_ne_endpoints j hd.2.1.ne' hd.2.2.ne).comp continuousAt_snd)
    exact hsum.congr (Eventually.of_forall fun p ↦ by
      simp only [unitWeightFn_apply, NURBS.weightSum_def])
  have hw_ne : unitWeightFn (diskParamInv x).2 ≠ 0 :=
    (unitWeightFn_pos ⟨hd.2.1.le, hd.2.2.le⟩).ne'
  have hζ₂ : ContinuousAt (fun p : ℝ × ℝ ↦ angularBSpline i₂ p.2) (diskParamInv x) :=
    (continuous_angularBSpline_of_ne_endpoints i₂ hd.2.1.ne' hd.2.2.ne).comp continuousAt_snd
  have hN_cont : ContinuousAt (fun p : ℝ × ℝ ↦
      (diskWeights (i₁, i₂) * (radialBSpline i₁ p.1 * angularBSpline i₂ p.2)) /
        unitWeightFn p.2) (diskParamInv x) :=
    (continuousAt_const.mul (hrad.mul hζ₂)).div hw_cont hw_ne
  refine (hN_cont.comp hcont_inv).congr ?_
  filter_upwards [hopen.mem_nhds hx] with y hy
  have hy_mem := diskParamInv_mem_paramUnitSquare hy
  rw [Function.comp_apply, coarsePhysBasisFn_of_mem _ hy, diskNURBSBasis_apply, NURBS.basis_apply,
    ← diskWeightFn_apply, diskWeightFn_eq_unitWeightFn ⟨hy_mem.1.1.le, hy_mem.1.2.le⟩ _,
    diskBSplineBasis_apply]

private lemma quarterRay_hasDeriv_neg {i₂ : Fin 9} {q : Fin 4} (hq1 : q.1 + 1 < 4)
    (hi : i₂.1 = 2 * q.1 + 2) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    let φ₀ := ((q : ℝ) + 1) * Real.pi / 2
    let f (t : ℝ) : ℝ := coarsePhysBasisFn (1, i₂) (polarPoint r (φ₀ + t))
    HasDerivWithinAt f r (Iic 0) 0 ∧ HasDerivWithinAt f (-r) (Ici 0) 0 := by
  let q' : Fin 4 := ⟨q.1 + 1, hq1⟩
  let φ₀ := ((q : ℝ) + 1) * Real.pi / 2
  let f (t : ℝ) : ℝ := coarsePhysBasisFn (1, i₂) (polarPoint r (φ₀ + t))
  have hr_Icc : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
  have heven : i₂.1 % 2 = 0 := by omega
  have hw : diskWeights (1, i₂) = 1 := by
    rw [diskWeights_apply, ite_eq_left_iff.mpr fun h ↦ absurd heven h]
  let ψR (s : ℝ) : ℝ := (1 - s) ^ 2 / (1 - (2 - Real.sqrt 2) * s * (1 - s))
  let ψL (s : ℝ) : ℝ := s ^ 2 / (1 - (2 - Real.sqrt 2) * s * (1 - s))
  let sR (t : ℝ) : ℝ := quarterInv (Real.cos t) (Real.sin t)
  let sL (t : ℝ) : ℝ := quarterInv (Real.sin (-t)) (Real.cos (-t))
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hψR : HasDerivAt ψR (-Real.sqrt 2) 0 := by
    have hnum := ((hasDerivAt_const (0 : ℝ) 1).sub (hasDerivAt_id' 0)).pow 2
    have hden := (hasDerivAt_const (0 : ℝ) 1).sub (((hasDerivAt_id' 0).const_mul
      (2 - Real.sqrt 2)).mul ((hasDerivAt_const 0 1).sub (hasDerivAt_id' 0)))
    convert hnum.div hden (by norm_num) using 1; norm_num; ring
  have hψL : HasDerivAt ψL (Real.sqrt 2) 1 := by
    have hnum := (hasDerivAt_id' (1 : ℝ)).pow 2
    have hden := (hasDerivAt_const (1 : ℝ) 1).sub (((hasDerivAt_id' (1 : ℝ)).const_mul
      (2 - Real.sqrt 2)).mul ((hasDerivAt_const (1 : ℝ) 1).sub (hasDerivAt_id' 1)))
    convert hnum.div hden (by norm_num) using 1; norm_num
  have hsR : HasDerivAt sR (Real.sqrt 2 / 2) 0 := by
    have hnum := (Real.hasDerivAt_sin 0).const_mul (Real.sqrt 2)
    have hden := ((Real.hasDerivAt_cos 0).add
      ((Real.hasDerivAt_sin 0).const_mul (Real.sqrt 2 - 1))).add_const 1
    convert hnum.div hden (by norm_num [Real.cos_zero, Real.sin_zero]) using 1
    · funext t; dsimp [sR]; rw [quarterInv_apply]
    · simp; ring
  have hsL : HasDerivAt sL (Real.sqrt 2 / 2) 0 := by
    have hneg := (hasDerivAt_id' (0 : ℝ)).neg
    have hsin : HasDerivAt (fun t ↦ Real.sin (-t)) (-1) 0 := by
      have h := (Real.hasDerivAt_sin (-(0 : ℝ))).comp 0 hneg
      rw [neg_zero, Real.cos_zero, mul_neg, mul_one] at h; exact h
    have hcos : HasDerivAt (fun t ↦ Real.cos (-t)) 0 0 := by
      simp only [Real.cos_neg]
      have h := Real.hasDerivAt_cos 0
      rwa [Real.sin_zero, neg_zero] at h
    have hnum : HasDerivAt (fun t ↦ Real.sqrt 2 * Real.cos (-t)) 0 0 := by
      simpa using hcos.const_mul (Real.sqrt 2)
    have hden : HasDerivAt (fun t ↦ Real.sin (-t) + (Real.sqrt 2 - 1) * Real.cos (-t) + 1)
        (-1) 0 := by
      convert (hsin.fun_add (hcos.const_mul (Real.sqrt 2 - 1))).add_const 1 using 1; ring
    have hdiv := hnum.fun_div hden (by simp)
    convert hdiv using 1
    · funext t; dsimp [sL]; rw [quarterInv_apply]
    · simp only [neg_zero, Real.sin_zero, Real.cos_zero]
      have hval : (0 * (0 + (Real.sqrt 2 - 1) * 1 + 1) - Real.sqrt 2 * 1 * -1) /
          (0 + (Real.sqrt 2 - 1) * 1 + 1) ^ 2 = Real.sqrt 2 / Real.sqrt 2 ^ 2 := by ring
      rw [hval, hsq]
  have hcompR : HasDerivAt (fun t ↦ r * ψR (sR t)) (-r) 0 := by
    have hsR0 : 0 = sR 0 := by simp [sR, quarterInv_apply]
    have hc := (hψR.comp_of_eq 0 hsR hsR0).const_mul r
    have hv : r * (-Real.sqrt 2 * (Real.sqrt 2 / 2)) = -r := by
      rw [show -Real.sqrt 2 * (Real.sqrt 2 / 2) = -(Real.sqrt 2 ^ 2 / 2) by ring, hsq]; ring
    rwa [hv] at hc
  have hcompL : HasDerivAt (fun t ↦ r * ψL (sL t)) r 0 := by
    have hsL0 : 1 = sL 0 := by
      simp only [sL, neg_zero, Real.sin_zero, Real.cos_zero, quarterInv_apply]
      field_simp [hs_ne]; ring
    have hc := (hψL.comp_of_eq 0 hsL hsL0).const_mul r
    have hv : r * (Real.sqrt 2 * (Real.sqrt 2 / 2)) = r := by
      rw [show Real.sqrt 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 ^ 2 / 2 by ring, hsq]; ring
    rwa [hv] at hc
  have h0mem : polarPoint r φ₀ ∈ diskWithCrack := by
    rw [mem_diskWithCrack_iff, norm_polarPoint_of_nonneg hr.1.le]
    refine ⟨hr.2, fun ⟨hx0, hx1⟩ ↦ ?_⟩
    have hq3 : q.1 = 0 ∨ q.1 = 1 ∨ q.1 = 2 := by omega
    rcases hq3 with hq0 | hq0 | hq0
    · have hφ : φ₀ = Real.pi / 2 := by simp [φ₀, hq0]
      rw [hφ, polarPoint_apply_one, Real.sin_pi_div_two, mul_one] at hx1
      exact hr.1.ne' hx1
    · have hφ : φ₀ = Real.pi := by simp [φ₀, hq0]; ring
      rw [hφ, polarPoint_apply_zero, Real.cos_pi, mul_neg, mul_one] at hx0
      linarith [hr.1]
    · have hφ : φ₀ = 3 * Real.pi / 2 := by simp [φ₀, hq0]; ring
      have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
        rw [show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring, Real.sin_add]; simp
      rw [hφ, polarPoint_apply_one, hsin, mul_neg, mul_one] at hx1
      linarith [hr.1]
  have hq3_le : (q.1 : ℝ) + 1 ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp hq1
  have hq_mem : ((q' : ℝ) / 4) ∈ Icc (0 : ℝ) 1 :=
    ⟨by simp only [q']; positivity, by simp only [q']; push_cast; linarith⟩
  have hq_Ioo : ((q' : ℝ) / 4) ∈ Ioo (0 : ℝ) 1 := by
    have hpos : (0 : ℝ) < (q.1 : ℝ) + 1 := by positivity
    exact ⟨by simp only [q']; push_cast; linarith, by simp only [q']; push_cast; linarith⟩
  have hf0 : f 0 = r := by
    have hd_eq : diskParamInv (polarPoint r φ₀) = (r, ((q' : ℝ)) / 4) := by
      have hinv := diskParamInv_diskParam (ζ := (r, (q' : ℝ) / 4)) ⟨hr, hq_Ioo⟩
      have hpar : diskParam (r, (q' : ℝ) / 4) = polarPoint r φ₀ := by
        rw [diskParam_eq_radial_mul_g ⟨hr_Icc, hq_mem⟩]
        have hgp := g_quarter_param q' (t := 0) ⟨le_rfl, zero_le_one⟩
        rw [add_zero, quarterCos_zero, quarterSin_zero] at hgp
        have htrig := polar_quadrant_trig q' 0
        rw [add_zero, Real.cos_zero, Real.sin_zero] at htrig
        have hφ_eq : φ₀ = (q' : ℝ) * Real.pi / 2 := by simp [φ₀, q']
        have hmatch : g1 ((q' : ℝ) / 4) = Real.cos ((q' : ℝ) * Real.pi / 2) ∧
            g2 ((q' : ℝ) / 4) = Real.sin ((q' : ℝ) * Real.pi / 2) := by
          rw [hgp.1, hgp.2, htrig.1, htrig.2]
          generalize q' = m
          fin_cases m <;> simp
        rw [hφ_eq]; ext k; fin_cases k
        · simp only [PiLp.smul_apply, smul_eq_mul, polarPoint_apply, Fin.zero_eta, Fin.isValue,
            Matrix.cons_val_zero]
          rw [hmatch.1]
        · simp only [PiLp.smul_apply, smul_eq_mul, polarPoint_apply, Fin.mk_one, Fin.isValue,
            Matrix.cons_val_one]
          rw [hmatch.2]; rfl
      rwa [hpar] at hinv
    rw [show f 0 = coarsePhysBasisFn (1, i₂) (polarPoint r φ₀) by simp [f],
      coarsePhysBasisFn_of_mem _ h0mem, hd_eq, diskNURBSBasis_apply, NURBS.basis_apply,
      ← diskWeightFn_apply, diskWeightFn_eq_unitWeightFn hr_Icc, hw, one_mul,
      diskBSplineBasis_apply, radialBSpline_one_eq hr_Icc]
    have hqIcc : ((q' : ℝ) / 4) ∈ Icc ((q' : ℝ) / 4) (((q' : ℝ) + 1) / 4) :=
      ⟨le_rfl, by linarith⟩
    rw [unitWeightFn_quarter hqIcc, angularBSpline_eq_quarter q' i₂ hqIcc]
    have hi_eq : i₂.1 = 2 * q'.1 := by simp only [q']; omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hi_eq h,
      show 4 * ((q' : ℝ) / 4) - (q' : ℝ) = 0 by ring]; norm_num
  have hR_ev : f =ᶠ[𝓝[Ioi 0] 0] fun t ↦ r * ψR (sR t) := by
    have hmem : Ioo (0 : ℝ) (Real.pi / 2) ∈ 𝓝[Ioi (0 : ℝ)] 0 :=
      Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by positivity : (0 : ℝ) < Real.pi / 2)))
    filter_upwards [hmem] with t ht
    have hφ_mem : φ₀ + t ∈ Ioo ((q' : ℝ) * Real.pi / 2) (((q' : ℝ) + 1) * Real.pi / 2) := by
      have : φ₀ = (q' : ℝ) * Real.pi / 2 := by simp [φ₀, q']
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hx_mesh : polarPoint r (φ₀ + t) ∈ coarsePhysMesh q' :=
      (mem_coarsePhysMesh_iff q' _).mpr ⟨r, hr, φ₀ + t, hφ_mem, polarPoint_def _ _⟩
    rw [show f t = coarsePhysBasisFn (1, i₂) (polarPoint r (φ₀ + t)) from rfl,
      coarsePhysBasisFn_eq_on_coarsePhysMesh (1, i₂) hx_mesh]
    simp only [one_ne_zero, ↓reduceIte, norm_polarPoint_of_nonneg hr.1.le]
    have hqc : quadrantCoord q' (polarPoint r (φ₀ + t)) = (r * Real.cos t, r * Real.sin t) := by
      have h := quadrantCoord_polarPoint q' r t
      rwa [show (q' : ℝ) * Real.pi / 2 + t = φ₀ + t by simp [φ₀, q']] at h
    have hT : quadrantLocalT q' (polarPoint r (φ₀ + t)) = sR t := by
      rw [quadrantLocalT, hqc, norm_polarPoint_of_nonneg hr.1.le]; dsimp only [sR]
      rw [quarterInv_apply]; field_simp [hr.1.ne']
    rw [hT]; dsimp only [quarterLocalNURBS, ψR]
    have hi_eq : i₂.1 = 2 * q'.1 := by simp only [q']; omega
    rw [hw, one_mul, ite_eq_left_iff.mpr fun h ↦ absurd hi_eq h]
  have hL_ev : f =ᶠ[𝓝[Iio 0] 0] fun t ↦ r * ψL (sL t) := by
    have hmem : Ioo (-(Real.pi / 2)) 0 ∈ 𝓝[Iio (0 : ℝ)] 0 :=
      Filter.inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds
        (by linarith [Real.pi_pos] : -(Real.pi / 2) < 0))) self_mem_nhdsWithin
    filter_upwards [hmem] with t ht
    have hφ_mem : φ₀ + t ∈ Ioo ((q : ℝ) * Real.pi / 2) (((q : ℝ) + 1) * Real.pi / 2) :=
      ⟨by dsimp [φ₀]; linarith [ht.1], by dsimp [φ₀]; linarith [ht.2]⟩
    have hx_mesh : polarPoint r (φ₀ + t) ∈ coarsePhysMesh q :=
      (mem_coarsePhysMesh_iff q _).mpr ⟨r, hr, φ₀ + t, hφ_mem, polarPoint_def _ _⟩
    rw [show f t = coarsePhysBasisFn (1, i₂) (polarPoint r (φ₀ + t)) from rfl,
      coarsePhysBasisFn_eq_on_coarsePhysMesh (1, i₂) hx_mesh]
    simp only [one_ne_zero, ↓reduceIte, norm_polarPoint_of_nonneg hr.1.le]
    have hqc : quadrantCoord q (polarPoint r (φ₀ + t)) =
        (r * Real.sin (-t), r * Real.cos (-t)) := by
      have h := quadrantCoord_polarPoint q r (Real.pi / 2 + t)
      rw [show (q : ℝ) * Real.pi / 2 + (Real.pi / 2 + t) = φ₀ + t by dsimp [φ₀]; ring,
        show Real.pi / 2 + t = Real.pi / 2 - (-t) by ring, Real.cos_pi_div_two_sub,
        Real.sin_pi_div_two_sub] at h
      exact h
    have hT : quadrantLocalT q (polarPoint r (φ₀ + t)) = sL t := by
      rw [quadrantLocalT, hqc, norm_polarPoint_of_nonneg hr.1.le]; dsimp only [sL]
      rw [quarterInv_apply]; field_simp [hr.1.ne']
    rw [hT]; dsimp only [quarterLocalNURBS, ψL]
    have hne1 : i₂.1 ≠ 2 * q.1 := by omega
    have hne2 : i₂.1 ≠ 2 * q.1 + 1 := by omega
    rw [hw, one_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne2,
      ite_eq_left_iff.mpr fun h ↦ absurd hi h]
  have hR_val : f 0 = r * ψR (sR 0) := by
    have hs0 : sR 0 = 0 := by simp [sR, quarterInv_apply]
    rw [hs0, hf0]; simp [ψR]
  have hL_val : f 0 = r * ψL (sL 0) := by
    have hs0 : sL 0 = 1 := by
      simp only [sL, neg_zero, Real.sin_zero, Real.cos_zero, quarterInv_apply]
      field_simp [hs_ne]; ring
    rw [hs0, hf0]; simp [ψL]
  refine ⟨?_, ?_⟩
  · have hL_iio : HasDerivWithinAt f r (Iio 0) 0 :=
      (hcompL.hasDerivWithinAt (s := Iio 0)).congr_of_eventuallyEq hL_ev hL_val
    exact hasDerivWithinAt_Iio_iff_Iic.mp hL_iio
  · have hR_ioi : HasDerivWithinAt f (-r) (Ioi 0) 0 :=
      (hcompR.hasDerivWithinAt (s := Ioi 0)).congr_of_eventuallyEq hR_ev hR_val
    exact hasDerivWithinAt_Ioi_iff_Ici.mp hR_ioi

private lemma not_differentiableAt_coarsePhysBasisFn_interface (i₂ : Fin 9) {q : Fin 4}
    (hq1 : q.1 + 1 < 4) (hi : i₂.1 = 2 * q.1 + 2) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ¬ DifferentiableAt ℝ (coarsePhysBasisFn (1, i₂))
      (polarPoint r (((q : ℝ) + 1) * Real.pi / 2)) := by
  intro hdiff
  let φ₀ := ((q : ℝ) + 1) * Real.pi / 2
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]; let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hγ : DifferentiableAt ℝ (fun t : ℝ ↦ polarPoint r (φ₀ + t)) 0 := by
    rw [show (fun t : ℝ ↦ polarPoint r (φ₀ + t)) =
        fun t ↦ (r * Real.cos (φ₀ + t)) • e₀ + (r * Real.sin (φ₀ + t)) • e₁ by
      ext t k; fin_cases k <;> simp [e₀, e₁]]
    exact ((((((hasDerivAt_id (0 : ℝ)).const_add φ₀).cos.const_mul r).smul_const e₀).add
      (((((hasDerivAt_id (0 : ℝ)).const_add φ₀).sin.const_mul r).smul_const e₁)))).differentiableAt
  have hdiff' : DifferentiableAt ℝ (coarsePhysBasisFn (1, i₂)) (polarPoint r (φ₀ + 0)) := by
    simpa only [add_zero] using hdiff
  have hcomp : DifferentiableAt ℝ (fun t ↦ coarsePhysBasisFn (1, i₂) (polarPoint r (φ₀ + t))) 0 :=
    hdiff'.comp 0 hγ
  obtain ⟨hL, hR⟩ := quarterRay_hasDeriv_neg hq1 hi hr
  exact not_differentiableAt_of_left_right_deriv hL hR (by linarith [hr.1]) hcomp

/-- Non-`C¹` interface along the positive `y`-axis ray `φ = π / 2` (Section 5.3, line 1471):
for every `r ∈ (0, 1)`, `coarsePhysBasisFn (1, 2)` is continuous yet not differentiable at
`polarPoint r (π / 2)`. -/
theorem not_differentiableAt_coarsePhysBasisFn_quarterRay {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ¬ DifferentiableAt ℝ (coarsePhysBasisFn (1, 2)) (polarPoint r (Real.pi / 2)) := by
  simpa using not_differentiableAt_coarsePhysBasisFn_interface 2 (q := 0) (by omega) rfl hr

/-- Non-`C¹` interface along the negative `x`-axis ray `φ = π` (Section 5.3, line 1471):
for every `r ∈ (0, 1)`, `coarsePhysBasisFn (1, 4)` is not differentiable at `polarPoint r π`. -/
theorem not_differentiableAt_coarsePhysBasisFn_halfRay {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ¬ DifferentiableAt ℝ (coarsePhysBasisFn (1, 4)) (polarPoint r Real.pi) := by
  have h := not_differentiableAt_coarsePhysBasisFn_interface 4 (q := 1) (by omega) rfl hr
  rwa [show (((1 : Fin 4) : ℝ) + 1) * Real.pi / 2 = Real.pi by norm_num] at h

/-- Non-`C¹` interface along the negative `y`-axis ray `φ = 3 π / 2` (Section 5.3, line 1471):
for every `r ∈ (0, 1)`, `coarsePhysBasisFn (1, 6)` is not differentiable at
`polarPoint r (3 * π / 2)`. -/
theorem not_differentiableAt_coarsePhysBasisFn_threeQuarterRay {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ¬ DifferentiableAt ℝ (coarsePhysBasisFn (1, 6)) (polarPoint r (3 * Real.pi / 2)) := by
  have h := not_differentiableAt_coarsePhysBasisFn_interface 6 (q := 2) (by omega) rfl hr
  rwa [show (((2 : Fin 4) : ℝ) + 1) * Real.pi / 2 = 3 * Real.pi / 2 by norm_num] at h

end Papers.arxiv_2402_16589
end
