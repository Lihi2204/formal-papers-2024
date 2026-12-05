module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "The copolarity of
   pseudo-cones", arXiv:2407.17320 (arXiv:2407.17320v1), https://arxiv.org/abs/2407.17320.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17320.AffineSpheres
public import Papers.arxiv_2407_17320.GaugeWitnesses
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Calculus.Gradient

/-!
# Planar Non-Vacuity and Section 4 Discrepancy Witnesses

Formalizes the concrete planar non-vacuity and compiled-source discrepancy witnesses for Section
4 of Rolf Schneider, *"The copolarity of pseudo-cones"* (`arXiv:2407.17320v1`) on
`hyperbolaPseudoConeFinTwo` and `nonnegQuadrantFinTwo`:

1. **Line 290 domain typo** ($\Omega_C := C \cap \mathrm{int}\, C$ vs.
   $\mathbb{S}^{n-1} \cap \mathrm{int}\, C$):
   `inter_interior_nonnegQuadrantFinTwo_not_subset_sphere` proves $(2, 2) \in C \cap
   \mathrm{int}\, C \setminus \mathbb{S}^1$, and
   `sphere_inter_nonnegQuadrantFinTwo_ne_interior` separates $\mathbb{S}^1 \cap C$ from
   $\mathbb{S}^1 \cap \mathrm{int}\, C$ at $(1, 0)$.
2. **Joint non-vacuity and line 292 signed-curvature witness ($t = 1$)**:
   `hyperbolaFinTwo_sectionFour_nonvacuity_and_signedGaussCurvature_neg` verifies all Section 4
   hypotheses simultaneously on `hyperbolaPseudoConeFinTwo` with `U = unitCircleParamFinTwo`,
   proves constant equiaffine support value $\varrho_{\mathrm{aff}}(K, X(1)) = -2^{2/3}$, and shows
   `signedGaussCurvature bV X N 1 = -1 / √2 < 0` (witnessing the $(-1)^{n-1}$ sign factor omitted
   at line 292).
3. **Line 319 sign-error witness ($t = 2$)**:
   `hyperbolaFinTwo_fderiv_copolarParam_ne_minus_formula` proves `fderiv ℝ XStar 2 1` differs from
   the minus-sign formula printed at line 319.

## Main declarations

- `unitCircleParamFinTwo`, `inter_interior_nonnegQuadrantFinTwo_not_subset_sphere`,
  `sphere_inter_nonnegQuadrantFinTwo_ne_interior`,
  `hyperbolaFinTwo_sectionFour_nonvacuity_and_signedGaussCurvature_neg`,
  `hyperbolaFinTwo_properAffineSphere_on_Ioi`,
  `hyperbolaFinTwo_fderiv_copolarParam_ne_minus_formula`.

## Source correspondence

Source preprint: `arXiv:2407.17320v1` (`main.tex`).

## Formalization Notes

Provides concrete planar counterexamples for lines 290, 292, and 319; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2407_17320

open Convex Filter Function Metric Set Topology
open scoped Pointwise RealInnerProductSpace

/-! ### Non-vacuity and Section 4 discrepancy witnesses on `hyperbolaPseudoConeFinTwo` -/

section PlanarSectionFourWitnesses

private noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

@[simp] private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl
@[simp] private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl
@[simp] private lemma vec2_ofLp_zero (a b : ℝ) : (vec2 a b).ofLp 0 = a := rfl
@[simp] private lemma vec2_ofLp_one (a b : ℝ) : (vec2 a b).ofLp 1 = b := rfl

private lemma inner_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma hasDerivAt_vec2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun r : ℝ ↦ vec2 (f r) (g r)) (vec2 f' g') t := by
  rw [show (fun r : ℝ ↦ vec2 (f r) (g r)) = fun r : ℝ ↦ f r • vec2 1 0 + g r • vec2 0 1 by
    ext r i; fin_cases i <;> simp [vec2]]
  convert (hf.smul_const (vec2 1 0)).add (hg.smul_const (vec2 0 1)) using 1
  ext i; fin_cases i <;> simp

private lemma fderiv_one_of_hasDerivAt {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hf : HasDerivAt f v t) :
    fderiv ℝ f t 1 = v := by
  rw [HasFDerivAt.fderiv hf, ContinuousLinearMap.toSpanSingleton_apply, one_smul]

/-- Literal intersection `C ∩ interior C` is not a subset of the unit sphere `Metric.sphere 0 1`,
separated by `(2, 2)`. -/
theorem inter_interior_nonnegQuadrantFinTwo_not_subset_sphere :
    ¬ ((nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) ∩
        interior (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro hsub
  let p : EuclideanSpace ℝ (Fin 2) := vec2 2 2
  have hp_mem : p ∈ (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) ∩
      interior (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) :=
    ⟨mem_nonnegQuadrantFinTwo.mpr ⟨by simp [p], by simp [p]⟩,
      mem_interior_nonnegQuadrantFinTwo.mpr ⟨by simp [p], by simp [p]⟩⟩
  have hnorm : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp (hsub hp_mem)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at hnorm
  simp only [p, vec2_ofLp_zero, vec2_ofLp_one, Real.norm_eq_abs] at hnorm
  have hsq : Real.sqrt (|2| ^ 2 + |2| ^ 2) ^ 2 = (1 : ℝ) ^ 2 := congrArg (· ^ 2) hnorm
  rw [Real.sq_sqrt (by positivity)] at hsq
  norm_num at hsq

/-- `Metric.sphere 0 1 ∩ nonnegQuadrantFinTwo ≠ Metric.sphere 0 1 ∩ interior nonnegQuadrantFinTwo`,
separated by `(1, 0)`. -/
theorem sphere_inter_nonnegQuadrantFinTwo_ne_interior :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
        (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) ≠
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
        interior (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro heq
  let e₀ : EuclideanSpace ℝ (Fin 2) := vec2 1 0
  have he₀_mem : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
      (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) :=
    ⟨by rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀],
      mem_nonnegQuadrantFinTwo.mpr ⟨zero_le_one, le_rfl⟩⟩
  rw [heq] at he₀_mem
  have h1 := (mem_interior_nonnegQuadrantFinTwo.mp he₀_mem.2).2
  change (0 : ℝ) < 0 at h1; linarith

/-- Smooth unit-circle parametrization $U(t) = (1 + t^2)^{-1/2}(1, t)$ of the open positive
quadrant arc in $\mathbb{R}^2$. -/
@[expose] noncomputable def unitCircleParamFinTwo (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt (1 + t ^ 2))⁻¹ • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, t]

/-- Definitional unfolding of `unitCircleParamFinTwo`. -/
theorem unitCircleParamFinTwo_def :
    unitCircleParamFinTwo = fun t : ℝ ↦
      (Real.sqrt (1 + t ^ 2))⁻¹ • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, t] := rfl

/-- Pointwise evaluation of `unitCircleParamFinTwo`. -/
@[simp, grind =] theorem unitCircleParamFinTwo_apply (t : ℝ) :
    unitCircleParamFinTwo t =
      (Real.sqrt (1 + t ^ 2))⁻¹ • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, t] := rfl

private lemma unitCircleParamFinTwo_coords (t : ℝ) :
    unitCircleParamFinTwo t 0 = (Real.sqrt (1 + t ^ 2))⁻¹ ∧
      unitCircleParamFinTwo t 1 = t * (Real.sqrt (1 + t ^ 2))⁻¹ :=
  ⟨by simp [unitCircleParamFinTwo_apply], by simp [unitCircleParamFinTwo_apply]; ring⟩

private lemma unitCircleParamFinTwo_norm (t : ℝ) : ‖unitCircleParamFinTwo t‖ = 1 := by
  have hs_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two,
    (unitCircleParamFinTwo_coords t).1, (unitCircleParamFinTwo_coords t).2]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [show (Real.sqrt (1 + t ^ 2))⁻¹ ^ 2 + (t * (Real.sqrt (1 + t ^ 2))⁻¹) ^ 2 = 1 by
    field_simp [hs_pos.ne']; linarith, Real.sqrt_one]

private lemma unitCircleParamFinTwo_mem_interior {t : ℝ} (ht : 0 < t) :
    unitCircleParamFinTwo t ∈
      interior (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hs_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [mem_interior_nonnegQuadrantFinTwo,
    (unitCircleParamFinTwo_coords t).1, (unitCircleParamFinTwo_coords t).2]
  exact ⟨inv_pos.mpr hs_pos, mul_pos ht (inv_pos.mpr hs_pos)⟩

private lemma hasDerivAt_inv_sqrt_one_add_sq (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (Real.sqrt (1 + r ^ 2))⁻¹)
      (-t / Real.sqrt (1 + t ^ 2) ^ 3) t := by
  have hs_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hd1 : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * t) t := by
    convert (hasDerivAt_pow 2 t).const_add (1 : ℝ) using 1; ring
  convert (hd1.sqrt (by positivity : 1 + t ^ 2 ≠ 0)).inv hs_pos.ne' using 1
  field_simp [hs_pos.ne']

private lemma hasDerivAt_unitCircleParamFinTwo (t : ℝ) :
    HasDerivAt unitCircleParamFinTwo
      (vec2 (-t / Real.sqrt (1 + t ^ 2) ^ 3) (1 / Real.sqrt (1 + t ^ 2) ^ 3)) t := by
  have hs_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have h0 := hasDerivAt_inv_sqrt_one_add_sq t
  have h1 : HasDerivAt (fun r : ℝ ↦ r * (Real.sqrt (1 + r ^ 2))⁻¹)
      (1 / Real.sqrt (1 + t ^ 2) ^ 3) t := by
    have hval : 1 * (Real.sqrt (1 + t ^ 2))⁻¹ + t * (-t / Real.sqrt (1 + t ^ 2) ^ 3) =
        1 / Real.sqrt (1 + t ^ 2) ^ 3 := by
      field_simp [hs_pos.ne']; rw [hs_sq]; ring
    convert (hasDerivAt_id t).mul h0 using 1
    · rfl
    · exact hval.symm
  rw [show unitCircleParamFinTwo = fun r : ℝ ↦
      vec2 ((Real.sqrt (1 + r ^ 2))⁻¹) (r * (Real.sqrt (1 + r ^ 2))⁻¹) by
    ext r i; fin_cases i <;> simp [unitCircleParamFinTwo_apply, vec2, mul_comm]]
  exact hasDerivAt_vec2 h0 h1

private lemma unitCircleParamFinTwo_fderiv_injective (t : ℝ) :
    Injective (fderiv ℝ unitCircleParamFinTwo t) := by
  intro a b hab
  have h1 : fderiv ℝ unitCircleParamFinTwo t 1 ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
      (h0 ▸ fderiv_one_of_hasDerivAt (hasDerivAt_unitCircleParamFinTwo t))
    simp only [vec2_one, PiLp.zero_apply] at hc
    exact (by positivity : (0 : ℝ) < 1 / Real.sqrt (1 + t ^ 2) ^ 3).ne' hc.symm
  have hlin : (a - b) • fderiv ℝ unitCircleParamFinTwo t 1 = 0 := by
    rw [← map_smul, smul_eq_mul, mul_one, map_sub, hab, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hlin).resolve_right h1)

private lemma contDiffAt_unitCircleParamFinTwo (t : ℝ) :
    ContDiffAt ℝ 2 unitCircleParamFinTwo t := by
  have hs : ContDiffAt ℝ 2 (fun r : ℝ ↦ Real.sqrt (1 + r ^ 2)) t :=
    ((contDiff_const.add (contDiff_id.pow 2)).of_le le_top).contDiffAt.sqrt
      (by positivity : 1 + t ^ 2 ≠ 0)
  have hvec : ContDiff ℝ 2 (fun r : ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, r]) := by
    rw [show (fun r : ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, r]) =
        fun r : ℝ ↦ vec2 1 0 + r • vec2 0 1 by ext r i; fin_cases i <;> simp [vec2]]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  exact (hs.inv (Real.sqrt_pos.mpr (by positivity)).ne').smul hvec.contDiffAt

private lemma contDiffAt_pseudoRadialFun_hyperbola {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interior (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2)))) :
    ContDiffAt ℝ 2 (pseudoRadialFun hyperbolaPseudoConeFinTwo) x := by
  obtain ⟨hx0, hx1⟩ := mem_interior_nonnegQuadrantFinTwo.mp hx
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  refine (((π₀.contDiff.contDiffAt.mul π₁.contDiff.contDiffAt).sqrt
    (mul_ne_zero hx0.ne' hx1.ne')).inv
    (Real.sqrt_pos.mpr (mul_pos hx0 hx1)).ne').congr_of_eventuallyEq ?_
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy
  exact pseudoRadialFun_hyperbolaPseudoConeFinTwo hy

private lemma radialParam_hyperbola_eq {t : ℝ} (ht : 0 < t) :
    radialParam hyperbolaPseudoConeFinTwo unitCircleParamFinTwo t =
      vec2 ((Real.sqrt t)⁻¹) (Real.sqrt t) := by
  have hs_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hrt_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  rw [radialParam_apply, pseudoRadialFun_hyperbolaPseudoConeFinTwo
      (unitCircleParamFinTwo_mem_interior ht),
    (unitCircleParamFinTwo_coords t).1, (unitCircleParamFinTwo_coords t).2,
    show (Real.sqrt ((Real.sqrt (1 + t ^ 2))⁻¹ * (t * (Real.sqrt (1 + t ^ 2))⁻¹)))⁻¹ =
      Real.sqrt (1 + t ^ 2) / Real.sqrt t by
      rw [show (Real.sqrt (1 + t ^ 2))⁻¹ * (t * (Real.sqrt (1 + t ^ 2))⁻¹) =
          (Real.sqrt t / Real.sqrt (1 + t ^ 2)) ^ 2 by
        field_simp [hs_pos.ne', hrt_pos.ne']; linarith, Real.sqrt_sq (by positivity), inv_div]]
  ext i; fin_cases i
  · change (Real.sqrt (1 + t ^ 2) / Real.sqrt t) * unitCircleParamFinTwo t 0 = vec2 _ _ 0
    rw [(unitCircleParamFinTwo_coords t).1, vec2_zero]; field_simp [hs_pos.ne', hrt_pos.ne']
  · change (Real.sqrt (1 + t ^ 2) / Real.sqrt t) * unitCircleParamFinTwo t 1 = vec2 _ _ 1
    rw [(unitCircleParamFinTwo_coords t).2, vec2_one]
    field_simp [hs_pos.ne', hrt_pos.ne']; linarith

private lemma hasDerivAt_radialParam_hyperbola {t : ℝ} (ht : 0 < t) :
    HasDerivAt (radialParam hyperbolaPseudoConeFinTwo unitCircleParamFinTwo)
      (vec2 (-1 / (2 * t * Real.sqrt t)) (1 / (2 * Real.sqrt t))) t := by
  have hrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hrt_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
    simpa [one_div] using (hasDerivAt_id t).sqrt ht.ne'
  have hinv : HasDerivAt (fun r : ℝ ↦ (Real.sqrt r)⁻¹) (-1 / (2 * t * Real.sqrt t)) t := by
    convert hsqrt.inv hrt_pos.ne' using 1; field_simp [hrt_pos.ne']; linarith
  refine (hasDerivAt_vec2 hinv hsqrt).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with r hr; exact radialParam_hyperbola_eq hr

private lemma radialOuterNormal_and_copolarParam_hyperbola {t : ℝ} (ht : 0 < t) :
    radialOuterNormal hyperbolaPseudoConeFinTwo unitCircleParamFinTwo t =
        vec2 (-t / Real.sqrt (1 + t ^ 2)) (-1 / Real.sqrt (1 + t ^ 2)) ∧
      copolarParam hyperbolaPseudoConeFinTwo unitCircleParamFinTwo t =
        vec2 (-Real.sqrt t / 2) (-(Real.sqrt t)⁻¹ / 2) := by
  have hs_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hrt_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  set x := radialParam hyperbolaPseudoConeFinTwo unitCircleParamFinTwo t
  have hx_eq : x = vec2 ((Real.sqrt t)⁻¹) (Real.sqrt t) := radialParam_hyperbola_eq ht
  have hx_int : x ∈ interior (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [mem_interior_nonnegQuadrantFinTwo, hx_eq]; exact ⟨inv_pos.mpr hrt_pos, hrt_pos⟩
  have hgrad_x : gradient (pseudoGauge hyperbolaPseudoConeFinTwo) x =
      vec2 (Real.sqrt t / 2) ((Real.sqrt t)⁻¹ / 2) := by
    let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have hprod_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ π₀ y * π₁ y)
        (π₁ x • π₀ + π₀ x • π₁) x := by
      convert π₀.hasFDerivAt.mul π₁.hasFDerivAt using 1
      ext w; rw [hx_eq]; simp [smul_eq_mul]; ring
    have hx_prod : π₀ x * π₁ x = 1 := by
      change x 0 * x 1 = 1; rw [hx_eq, vec2_zero, vec2_one, inv_mul_cancel₀ hrt_pos.ne']
    have hev : pseudoGauge hyperbolaPseudoConeFinTwo =ᶠ[𝓝 x]
        fun y ↦ Real.sqrt (π₀ y * π₁ y) := by
      filter_upwards [isOpen_interior.mem_nhds hx_int] with y hy
      rw [pseudoGauge_eq_neg_pseudoSupportFun_copolar salient_nonnegQuadrantFinTwo
        isCPseudoCone_hyperbolaPseudoConeFinTwo hy,
        pseudoSupportFun_copolar_hyperbolaPseudoConeFinTwo (interior_subset hy), neg_neg]; rfl
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective; ext w
    rw [toDual_gradient, InnerProductSpace.toDual_apply_apply, hev.fderiv_eq,
      (hprod_fd.sqrt (by rw [hx_prod]; exact one_ne_zero)).fderiv, inner_fin_two]
    simp only [one_div, smul_apply, smul_eq_mul, hx_prod, Real.sqrt_one]
    have h0 : (π₁ x • π₀ + π₀ x • π₁) w = Real.sqrt t * w 0 + (Real.sqrt t)⁻¹ * w 1 := by
      change x 1 * w 0 + x 0 * w 1 = _; rw [hx_eq, vec2_zero, vec2_one]
    rw [h0, vec2_zero, vec2_one]; ring
  have hgn : ‖gradient (pseudoGauge hyperbolaPseudoConeFinTwo) x‖ =
      Real.sqrt (1 + t ^ 2) / (2 * Real.sqrt t) := by
    rw [hgrad_x, EuclideanSpace.norm_eq, Fin.sum_univ_two, vec2_zero, vec2_one]
    simp only [Real.norm_eq_abs, sq_abs]
    have hrt_4 : Real.sqrt t ^ 4 = t ^ 2 := by linear_combination (Real.sqrt t ^ 2 + t) * hrt_sq
    rw [show (Real.sqrt t / 2) ^ 2 + ((Real.sqrt t)⁻¹ / 2) ^ 2 =
        (Real.sqrt (1 + t ^ 2) / (2 * Real.sqrt t)) ^ 2 by
      field_simp [hrt_pos.ne', hs_pos.ne']; linarith, Real.sqrt_sq (by positivity)]
  have hN : radialOuterNormal hyperbolaPseudoConeFinTwo unitCircleParamFinTwo t =
      vec2 (-t / Real.sqrt (1 + t ^ 2)) (-1 / Real.sqrt (1 + t ^ 2)) := by
    rw [radialOuterNormal_apply]
    change -(‖gradient (pseudoGauge hyperbolaPseudoConeFinTwo) x‖⁻¹ •
      gradient (pseudoGauge hyperbolaPseudoConeFinTwo) x) = _
    rw [hgn, hgrad_x]
    ext i; fin_cases i <;> simp [vec2] <;> field_simp [hs_pos.ne', hrt_pos.ne']; linarith
  obtain ⟨_, _, _, _, _, _, hXStar_eq_ev, _, _, _, _⟩ :=
    localRadialSetup_properties salient_nonnegQuadrantFinTwo
      interior_nonnegQuadrantFinTwo_nonempty isCPseudoCone_hyperbolaPseudoConeFinTwo
      (contDiffAt_unitCircleParamFinTwo t) (unitCircleParamFinTwo_fderiv_injective t)
      (Filter.Eventually.of_forall unitCircleParamFinTwo_norm)
      (unitCircleParamFinTwo_mem_interior ht)
      (contDiffAt_pseudoRadialFun_hyperbola (unitCircleParamFinTwo_mem_interior ht))
  have hXS : copolarParam hyperbolaPseudoConeFinTwo unitCircleParamFinTwo t =
      vec2 (-Real.sqrt t / 2) (-(Real.sqrt t)⁻¹ / 2) := by
    rw [hXStar_eq_ev.self_of_nhds, show radialParam hyperbolaPseudoConeFinTwo
      unitCircleParamFinTwo t = x from rfl, hgrad_x]
    ext i; fin_cases i <;> simp [neg_div]
  exact ⟨hN, hXS⟩

private lemma hasDerivAt_radialOuterNormal_hyperbola {t : ℝ} (ht : 0 < t) :
    HasDerivAt (radialOuterNormal hyperbolaPseudoConeFinTwo unitCircleParamFinTwo)
      (vec2 (-1 / Real.sqrt (1 + t ^ 2) ^ 3) (t / Real.sqrt (1 + t ^ 2) ^ 3)) t := by
  have hs_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have h0 := hasDerivAt_inv_sqrt_one_add_sq t
  have h1 : HasDerivAt (fun r : ℝ ↦ -r * (Real.sqrt (1 + r ^ 2))⁻¹)
      (-1 / Real.sqrt (1 + t ^ 2) ^ 3) t := by
    convert (hasDerivAt_neg t).mul h0 using 1; field_simp [hs_pos.ne']; linarith [hs_sq]
  refine (hasDerivAt_vec2 h1 (by convert h0.neg using 1; ring)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with r hr
  rw [(radialOuterNormal_and_copolarParam_hyperbola hr).1]
  ext i; fin_cases i <;> simp [vec2, div_eq_mul_inv]

private lemma hasDerivAt_copolarParam_hyperbola {t : ℝ} (ht : 0 < t) :
    HasDerivAt (copolarParam hyperbolaPseudoConeFinTwo unitCircleParamFinTwo)
      (vec2 (-1 / (4 * Real.sqrt t)) (1 / (4 * t * Real.sqrt t))) t := by
  have hrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hrt_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
    simpa [one_div] using (hasDerivAt_id t).sqrt ht.ne'
  have hinv : HasDerivAt (fun r : ℝ ↦ (Real.sqrt r)⁻¹) (-1 / (2 * t * Real.sqrt t)) t := by
    convert hsqrt.inv hrt_pos.ne' using 1; field_simp [hrt_pos.ne']; linarith
  refine (hasDerivAt_vec2
    (by convert hsqrt.neg.div_const 2 using 1; ring)
    (by convert hinv.neg.div_const 2 using 1; ring)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with r hr
  rw [(radialOuterNormal_and_copolarParam_hyperbola hr).2]; rfl

/-- **Non-vacuity and signed-curvature witness (`t = 1`)**: at `p = 1` on
`hyperbolaPseudoConeFinTwo` with `U = unitCircleParamFinTwo`, all Section 4 hypotheses hold
jointly, `equiaffineSupportFun X N 1 = -(2 : ℝ) ^ ((2 : ℝ) / 3)`, and
`signedGaussCurvature bV X N 1 < 0` (differing in sign from `gaussCurvature X N 1`). -/
theorem hyperbolaFinTwo_sectionFour_nonvacuity_and_signedGaussCurvature_neg :
    let K := hyperbolaPseudoConeFinTwo
    let U := unitCircleParamFinTwo
    let X := radialParam K U
    let N := radialOuterNormal K U
    let bV : Module.Basis (Fin 1) ℝ ℝ := Module.Basis.singleton (Fin 1) ℝ
    ContDiffAt ℝ 2 U 1 ∧ Injective (fderiv ℝ U 1) ∧ (∀ᶠ q in 𝓝 (1 : ℝ), ‖U q‖ = 1) ∧
      U 1 ∈ interior (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ContDiffAt ℝ 2 (pseudoRadialFun K) (U 1) ∧
      LinearMap.det (TauCeti.shapeOperator X 1 (N 1)) ≠ 0 ∧
      signedGaussCurvature bV X N 1 < 0 ∧
      signedGaussCurvature bV X N 1 ≠ gaussCurvature X N 1 ∧
      equiaffineSupportFun X N 1 = -(2 : ℝ) ^ ((2 : ℝ) / 3) := by
  intro K U X N bV
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hX1 : X 1 = vec2 1 1 := by
    dsimp only [X]; rw [radialParam_hyperbola_eq zero_lt_one]; simp [vec2]
  have hN1 : N 1 = vec2 (-1 / Real.sqrt 2) (-1 / Real.sqrt 2) := by
    dsimp only [N]; rw [(radialOuterNormal_and_copolarParam_hyperbola zero_lt_one).1]; norm_num
  have hDX1 : fderiv ℝ X 1 1 = vec2 (-1 / 2) (1 / 2) := by
    dsimp only [X]; rw [fderiv_one_of_hasDerivAt (hasDerivAt_radialParam_hyperbola zero_lt_one)]
    norm_num
  have hDN1 : fderiv ℝ N 1 1 = vec2 (-1 / (2 * Real.sqrt 2)) (1 / (2 * Real.sqrt 2)) := by
    dsimp only [N]
    rw [fderiv_one_of_hasDerivAt (hasDerivAt_radialOuterNormal_hyperbola zero_lt_one),
      show Real.sqrt (1 + (1 : ℝ) ^ 2) ^ 3 = 2 * Real.sqrt 2 by
        norm_num; linear_combination Real.sqrt 2 * hs2_sq]
  have hb0 : bV 0 = (1 : ℝ) := by simp [bV]
  have hg_det : (firstFundFormMatrix bV X 1).det = 1 / 2 := by
    rw [Matrix.det_fin_one, firstFundFormMatrix_apply, inner_fin_two, hb0, hDX1]; norm_num
  have hb_det : (secondFundFormMatrix bV X N 1).det = -1 / (2 * Real.sqrt 2) := by
    rw [Matrix.det_fin_one, secondFundFormMatrix_apply, inner_fin_two, hb0, hDN1, hDX1]
    simp only [vec2_zero, vec2_one]; ring
  have hsigned : signedGaussCurvature bV X N 1 = -1 / Real.sqrt 2 := by
    rw [signedGaussCurvature_def, hb_det, hg_det]; field_simp [hs2_pos.ne']
  obtain ⟨hXC2, hX_inj, _, _, hNC1, hN_orth_ev, _, _, _, _, _⟩ :=
    localRadialSetup_properties salient_nonnegQuadrantFinTwo
      interior_nonnegQuadrantFinTwo_nonempty isCPseudoCone_hyperbolaPseudoConeFinTwo
      (contDiffAt_unitCircleParamFinTwo 1) (unitCircleParamFinTwo_fderiv_injective 1)
      (Filter.Eventually.of_forall unitCircleParamFinTwo_norm)
      (unitCircleParamFinTwo_mem_interior zero_lt_one)
      (contDiffAt_pseudoRadialFun_hyperbola (unitCircleParamFinTwo_mem_interior zero_lt_one))
  have hdet_S : LinearMap.det (TauCeti.shapeOperator X 1 (N 1)) = -1 / Real.sqrt 2 := by
    rw [det_shapeOperator_eq_signedGaussCurvature bV hX_inj hXC2
      (hNC1.differentiableAt one_ne_zero) hN_orth_ev, hsigned]
  have hκ_val : gaussCurvature X N 1 = 1 / Real.sqrt 2 := by
    rw [gaussCurvature_def, hdet_S, abs_div, abs_neg, abs_one, abs_of_pos hs2_pos]
  have hXN1 : ⟪X 1, N 1⟫ = -Real.sqrt 2 := by
    rw [hX1, hN1, inner_fin_two]; simp only [vec2_zero, vec2_one]
    field_simp [hs2_pos.ne']; linarith
  have hequi : equiaffineSupportFun X N 1 = -(2 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [equiaffineSupportFun_def, hXN1, hκ_val,
      show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 by simp [finrank_euclideanSpace],
      show 1 / Real.sqrt 2 = (2 : ℝ) ^ (-(1 / 2 : ℝ)) by
        rw [Real.sqrt_eq_rpow 2, one_div, ← Real.rpow_neg zero_le_two],
      ← Real.rpow_mul zero_le_two, neg_div, div_eq_mul_inv (Real.sqrt 2),
      ← Real.rpow_neg zero_le_two, Real.sqrt_eq_rpow 2, neg_mul, ← Real.rpow_add two_pos]
    congr 1; norm_num
  refine ⟨contDiffAt_unitCircleParamFinTwo 1, unitCircleParamFinTwo_fderiv_injective 1,
    Filter.Eventually.of_forall unitCircleParamFinTwo_norm,
    unitCircleParamFinTwo_mem_interior zero_lt_one,
    contDiffAt_pseudoRadialFun_hyperbola (unitCircleParamFinTwo_mem_interior zero_lt_one),
    by rw [hdet_S]; exact div_ne_zero (by norm_num) hs2_pos.ne',
    by rw [hsigned]; exact div_neg_of_neg_of_pos (by norm_num) hs2_pos,
    by rw [hsigned, hκ_val, neg_div]; linarith [div_pos one_pos hs2_pos], hequi⟩

/-- **Copolar derivative sign-error witness (`t = 2`)**: `fderiv ℝ XStar 2 1` differs from the
minus-sign formula on `hyperbolaPseudoConeFinTwo`. -/
theorem hyperbolaFinTwo_fderiv_copolarParam_ne_minus_formula :
    let K := hyperbolaPseudoConeFinTwo
    let U := unitCircleParamFinTwo
    let X := radialParam K U
    let N := radialOuterNormal K U
    let XStar := copolarParam K U
    fderiv ℝ XStar 2 1 ≠ (-⟪X 2, N 2⟫)⁻¹ •
      (fderiv ℝ N 2 1 - (⟪X 2, fderiv ℝ N 2 1⟫ / (-⟪X 2, N 2⟫)) • N 2) := by
  intro K U X N XStar heq
  have hr2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hr2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hX2 : X 2 = vec2 ((Real.sqrt 2)⁻¹) (Real.sqrt 2) := radialParam_hyperbola_eq two_pos
  have hN2 : N 2 = vec2 (-2 / Real.sqrt 5) (-1 / Real.sqrt 5) := by
    dsimp only [N]; rw [(radialOuterNormal_and_copolarParam_hyperbola two_pos).1]; norm_num
  have hDN2 : fderiv ℝ N 2 1 = vec2 (-1 / Real.sqrt 5 ^ 3) (2 / Real.sqrt 5 ^ 3) := by
    dsimp only [N]
    rw [fderiv_one_of_hasDerivAt (hasDerivAt_radialOuterNormal_hyperbola two_pos)]; norm_num
  have hDXS2 : fderiv ℝ XStar 2 1 = vec2 (-1 / (4 * Real.sqrt 2)) (1 / (8 * Real.sqrt 2)) := by
    dsimp only [XStar]
    rw [fderiv_one_of_hasDerivAt (hasDerivAt_copolarParam_hyperbola two_pos)]
    ext i; fin_cases i <;> simp; ring
  have hXN2 : -⟪X 2, N 2⟫ = 4 / (Real.sqrt 2 * Real.sqrt 5) := by
    rw [hX2, hN2, inner_fin_two]; simp only [vec2_zero, vec2_one]
    field_simp [hr2_pos.ne', hs5_pos.ne']; linarith
  have hXDN2 : ⟪X 2, fderiv ℝ N 2 1⟫ = 3 / (Real.sqrt 2 * Real.sqrt 5 ^ 3) := by
    rw [hX2, hDN2, inner_fin_two]; simp only [vec2_zero, vec2_one]
    field_simp [hr2_pos.ne', hs5_pos.ne']; linarith
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
  rw [hDXS2, hXN2, hXDN2, hDN2, hN2] at h0
  simp only [PiLp.smul_apply, PiLp.sub_apply, vec2_zero, smul_eq_mul] at h0
  rw [show Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 by linear_combination Real.sqrt 5 * hs5_sq] at h0
  rw [show (4 / (Real.sqrt 2 * Real.sqrt 5))⁻¹ *
      (-1 / (5 * Real.sqrt 5) -
        3 / (Real.sqrt 2 * (5 * Real.sqrt 5)) / (4 / (Real.sqrt 2 * Real.sqrt 5)) *
          (-2 / Real.sqrt 5)) = 1 / (20 * Real.sqrt 2) by
    field_simp [hr2_pos.ne', hs5_pos.ne']; linarith] at h0
  have hneg_lt : -1 / (4 * Real.sqrt 2) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hpos_gt : 0 < 1 / (20 * Real.sqrt 2) := by positivity
  linarith

/-- **Open-domain proper Blaschke affine-sphere witness on `Set.Ioi (0 : ℝ)`**: on
`hyperbolaPseudoConeFinTwo` with `U = unitCircleParamFinTwo`, for every `t ∈ Set.Ioi (0 : ℝ)` the
equiaffine support function equals `-(2 : ℝ) ^ ((2 : ℝ) / 3)`, and both `X = radialParam K U` and
`XStar = copolarParam K U` are origin-centered proper Blaschke affine hyperspheres on
`Set.Ioi (0 : ℝ)` (jointly inhabiting `copolar_isProperAffineSphereOn_and_blaschke_of_primal`). -/
theorem hyperbolaFinTwo_properAffineSphere_on_Ioi :
    let K := hyperbolaPseudoConeFinTwo
    let U := unitCircleParamFinTwo
    let X := radialParam K U
    let N := radialOuterNormal K U
    let XStar := copolarParam K U
    let W := Set.Ioi (0 : ℝ)
    let lam : ℝ := (2 : ℝ) ^ (-(2 : ℝ) / 3)
    let ξ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (-lam) • X t
    let ξStar : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (-|lam|⁻¹) • XStar t
    let bV : Module.Basis (Fin 1) ℝ ℝ := Module.Basis.singleton (Fin 1) ℝ
    let bE : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.basisFun (Fin 2) ℝ
    IsOpen W ∧ W.Nonempty ∧
      (∀ t ∈ W, equiaffineSupportFun X N t = -(2 : ℝ) ^ ((2 : ℝ) / 3)) ∧
      TauCeti.IsProperAffineSphereOn X ξ W 0 lam ∧
      (∀ t ∈ W,
        ‖bE.toBasis.det (Fin.cons (ξ t) (fun i ↦ fderiv ℝ X t (bV i)))‖ ^ 2 =
          |TauCeti.bilinFormDet bV (TauCeti.affineFundamentalForm X ξ t)|) ∧
      (∀ t ∈ W, TauCeti.IsEquiaffineAt XStar ξStar t) ∧
      TauCeti.IsProperAffineSphereOn XStar ξStar W 0 |lam|⁻¹ ∧
      (∀ t ∈ W,
        ‖bE.toBasis.det (Fin.cons (ξStar t) (fun i ↦ fderiv ℝ XStar t (bV i)))‖ ^ 2 =
          |TauCeti.bilinFormDet bV (TauCeti.affineFundamentalForm XStar ξStar t)|) := by
  intro K U X N XStar W lam ξ ξStar bV bE
  set c : ℝ := -(2 : ℝ) ^ ((2 : ℝ) / 3)
  have hc_ne : c ≠ 0 := neg_ne_zero.mpr (Real.rpow_pos_of_pos two_pos _).ne'
  have hc_inv : c⁻¹ = -lam := by
    dsimp [c, lam]; rw [inv_neg, ← Real.rpow_neg zero_le_two, neg_div]
  have hb0 : bV 0 = (1 : ℝ) := by simp [bV]
  have hXStarC2 : ∀ t ∈ W, ContDiffAt ℝ 2 XStar t := fun t ht ↦ by
    have hrt : ContDiffAt ℝ 2 Real.sqrt t := contDiff_id.contDiffAt.sqrt (mem_Ioi.mp ht).ne'
    have hrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hfn : ContDiffAt ℝ 2 (fun r : ℝ ↦
        (-Real.sqrt r / 2) • vec2 1 0 + (-(Real.sqrt r)⁻¹ / 2) • vec2 0 1) t :=
      ((hrt.neg.div_const 2).smul contDiffAt_const).add
        (((hrt.inv hrt_pos.ne').neg.div_const 2).smul contDiffAt_const)
    refine hfn.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with r hr
    dsimp only [XStar, K, U]
    rw [(radialOuterNormal_and_copolarParam_hyperbola hr).2]
    ext i; fin_cases i <;> simp [vec2]
  have hpoint : ∀ t ∈ W,
      Injective (fderiv ℝ X t) ∧ ContDiffAt ℝ 2 X t ∧
        (∀ᶠ y in 𝓝 t, ‖N y‖ = 1) ∧ DifferentiableAt ℝ N t ∧
        (∀ᶠ y in 𝓝 t, ∀ v : ℝ, ⟪N y, fderiv ℝ X y v⟫ = 0) ∧
        ⟪X t, N t⟫ ≠ 0 ∧ LinearMap.det (TauCeti.shapeOperator X t (N t)) ≠ 0 ∧
        equiaffineSupportFun X N t = c := fun t ht ↦ by
    have hs_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hrt_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt (mem_Ioi.mp ht).le
    have hDX : fderiv ℝ X t 1 = vec2 (-1 / (2 * t * Real.sqrt t)) (1 / (2 * Real.sqrt t)) :=
      fderiv_one_of_hasDerivAt (hasDerivAt_radialParam_hyperbola ht)
    have hDN : fderiv ℝ N t 1 =
        vec2 (-1 / Real.sqrt (1 + t ^ 2) ^ 3) (t / Real.sqrt (1 + t ^ 2) ^ 3) :=
      fderiv_one_of_hasDerivAt (hasDerivAt_radialOuterNormal_hyperbola ht)
    have hg_det : (firstFundFormMatrix bV X t).det = (1 + t ^ 2) / (4 * t ^ 3) := by
      rw [Matrix.det_fin_one, firstFundFormMatrix_apply, inner_fin_two, hb0, hDX]
      simp only [vec2_zero, vec2_one]
      field_simp [(mem_Ioi.mp ht).ne', hrt_pos.ne']
      rw [hrt_sq]; ring
    have hb_det : (secondFundFormMatrix bV X N t).det =
        -(1 + t ^ 2) / (2 * t * Real.sqrt t * Real.sqrt (1 + t ^ 2) ^ 3) := by
      rw [Matrix.det_fin_one, secondFundFormMatrix_apply, inner_fin_two, hb0, hDN, hDX]
      simp only [vec2_zero, vec2_one]
      field_simp [(mem_Ioi.mp ht).ne', hrt_pos.ne', hs_pos.ne']
    have hsigned : signedGaussCurvature bV X N t =
        -2 * (Real.sqrt t / Real.sqrt (1 + t ^ 2)) ^ 3 := by
      rw [signedGaussCurvature_def, hb_det, hg_det]
      have ht_ne : (t : ℝ) ≠ 0 := (mem_Ioi.mp ht).ne'
      field_simp [ht_ne, hrt_pos.ne', hs_pos.ne']
      rw [show Real.sqrt t ^ 4 = t ^ 2 by linear_combination (Real.sqrt t ^ 2 + t) * hrt_sq]; ring
    obtain ⟨hXC2, hX_inj, _, hN_nor_ev, hNC1, hN_orth_ev, _, _, _, _, _⟩ :=
      localRadialSetup_properties salient_nonnegQuadrantFinTwo
        interior_nonnegQuadrantFinTwo_nonempty isCPseudoCone_hyperbolaPseudoConeFinTwo
        (contDiffAt_unitCircleParamFinTwo t) (unitCircleParamFinTwo_fderiv_injective t)
        (Filter.Eventually.of_forall unitCircleParamFinTwo_norm)
        (unitCircleParamFinTwo_mem_interior ht)
        (contDiffAt_pseudoRadialFun_hyperbola (unitCircleParamFinTwo_mem_interior ht))
    have hdet_S : LinearMap.det (TauCeti.shapeOperator X t (N t)) =
        -2 * (Real.sqrt t / Real.sqrt (1 + t ^ 2)) ^ 3 := by
      rw [det_shapeOperator_eq_signedGaussCurvature bV hX_inj hXC2
        (hNC1.differentiableAt one_ne_zero) hN_orth_ev, hsigned]
    have hrat_pos : 0 < Real.sqrt t / Real.sqrt (1 + t ^ 2) := div_pos hrt_pos hs_pos
    have hκ_val : gaussCurvature X N t = 2 * (Real.sqrt t / Real.sqrt (1 + t ^ 2)) ^ 3 := by
      rw [gaussCurvature_def, hdet_S, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg,
        abs_pow, abs_of_pos hrat_pos]
    have hXN : ⟪X t, N t⟫ = -2 * (Real.sqrt t / Real.sqrt (1 + t ^ 2)) := by
      dsimp only [X, N, K, U]
      rw [radialParam_hyperbola_eq ht, (radialOuterNormal_and_copolarParam_hyperbola ht).1,
        inner_fin_two, vec2_zero, vec2_one, vec2_zero, vec2_one]
      field_simp [hrt_pos.ne', hs_pos.ne']
      rw [hrt_sq]; ring
    have hrpow : gaussCurvature X N t ^ ((1 : ℝ) / ((Module.finrank ℝ
        (EuclideanSpace ℝ (Fin 2)) : ℝ) + 1)) =
        (2 : ℝ) ^ ((1 : ℝ) / 3) * (Real.sqrt t / Real.sqrt (1 + t ^ 2)) := by
      rw [hκ_val, show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 by
          simp [finrank_euclideanSpace],
        show (1 : ℝ) / (((2 : ℕ) : ℝ) + 1) = (1 : ℝ) / 3 by norm_num,
        Real.mul_rpow zero_le_two (pow_nonneg hrat_pos.le 3),
        ← Real.rpow_natCast (Real.sqrt t / Real.sqrt (1 + t ^ 2)) 3,
        ← Real.rpow_mul hrat_pos.le, show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one]
    have hequi : equiaffineSupportFun X N t = c := by
      rw [equiaffineSupportFun_def, hXN, hrpow, mul_div_mul_right _ _ hrat_pos.ne', neg_div,
        div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
        show (2 : ℝ) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) = (2 : ℝ) ^ ((1 : ℝ) + -(1 / 3 : ℝ)) by
          rw [Real.rpow_add two_pos, Real.rpow_one]]
      dsimp [c]; congr 2; norm_num
    exact ⟨hX_inj, hXC2, hN_nor_ev.mono fun _ h ↦ h.1.norm_eq_one,
      hNC1.differentiableAt one_ne_zero, hN_orth_ev,
      by rw [hXN]; exact mul_ne_zero (by norm_num) hrat_pos.ne',
      by rw [hdet_S]; exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hrat_pos.ne'), hequi⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.finrank ℝ ℝ + 1 := by
    simp [finrank_euclideanSpace]
  have hξ_eq : (fun t ↦ c⁻¹ • X t) = ξ := by ext t; simp [ξ, hc_inv]
  have hsp_primal := isEquiaffineAt_and_isProperAffineSphereOn_of_equiaffineSupportFun_const
    (X := X) (N := N) (W := W) (c := c) hdim hc_ne fun t ht ↦ by
    obtain ⟨h1, h2, h3, _, h5, h6, _, _⟩ := hpoint t ht
    exact ⟨h1, h2.differentiableAt (by norm_num), h3.self_of_nhds, h5.self_of_nhds, h6⟩
  rw [hξ_eq, hc_inv, neg_neg] at hsp_primal
  have hvol_primal : ∀ t ∈ W,
      ‖bE.toBasis.det (Fin.cons (ξ t) (fun i ↦ fderiv ℝ X t (bV i)))‖ ^ 2 =
        |TauCeti.bilinFormDet bV (TauCeti.affineFundamentalForm X ξ t)| := fun t ht ↦ by
    obtain ⟨h1, h2, h3, h4, h5, _, h7, h8⟩ := hpoint t ht
    have hbm := blaschke_volume_matching_of_equiaffineSupportFun_const bV bE
      hc_ne h1 h2 h3 h4 h5 h7 h8
    dsimp only at hbm
    simpa only [hξ_eq, show c⁻¹ • X t = ξ t from congrFun hξ_eq t] using hbm
  have hdual := copolar_isProperAffineSphereOn_and_blaschke_of_primal bV bE
    salient_nonnegQuadrantFinTwo interior_nonnegQuadrantFinTwo_nonempty
    isCPseudoCone_hyperbolaPseudoConeFinTwo
    (fun t ht ↦ ⟨contDiffAt_unitCircleParamFinTwo t, unitCircleParamFinTwo_fderiv_injective t,
      Filter.Eventually.of_forall unitCircleParamFinTwo_norm,
      unitCircleParamFinTwo_mem_interior ht,
      contDiffAt_pseudoRadialFun_hyperbola (unitCircleParamFinTwo_mem_interior ht),
      hXStarC2 t ht⟩)
    hsp_primal.2 hvol_primal
  exact ⟨isOpen_Ioi, ⟨1, zero_lt_one⟩, fun t ht ↦ (hpoint t ht).2.2.2.2.2.2.2,
    hsp_primal.2, hvol_primal, hdual.1, hdual.2.1, hdual.2.2⟩

end PlanarSectionFourWitnesses

end Papers.arxiv_2407_17320
