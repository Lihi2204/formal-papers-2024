module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Jikumaru, "A derivation of first
   variation formulas from the strain-displacement relations in thin shell theory",
   arXiv:2401.07486 (v1), https://arxiv.org/abs/2401.07486. Original paper copyright (c) 2024
   Yoshiki Jikumaru, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensor is implied. See README.md.
-/

public import Papers.arxiv_2401_07486.StrainDisplacement

/-!
# First Variation of Principal Curvatures in Curvature-Line Coordinates

Pointwise first variation formulas for the unit normal vector, fundamental forms, coordinate
normal curvatures, diagonal Weingarten entries, genuine eigenvalue principal curvatures at
non-umbilic points, and Gaussian curvature under deformations `R + t • V`.

## Main declarations

- `Papers.arxiv_2401_07486.hasDerivAt_unitNormal_variation`,
  `Papers.arxiv_2401_07486.hasDerivAt_firstFundForm_variation_0`,
  `Papers.arxiv_2401_07486.hasDerivAt_firstFundForm_variation_1`,
  `Papers.arxiv_2401_07486.hasDerivAt_secondFundFormMat_variation_0`,
  `Papers.arxiv_2401_07486.hasDerivAt_secondFundFormMat_variation_1`,
  `Papers.arxiv_2401_07486.hasDerivAt_vecPartialDeriv_unitNormal_variation_0`,
  `Papers.arxiv_2401_07486.hasDerivAt_vecPartialDeriv_unitNormal_variation_1`,
  `Papers.arxiv_2401_07486.hasDerivAt_neg_weingartenMatrix_0`,
  `Papers.arxiv_2401_07486.hasDerivAt_neg_weingartenMatrix_1`,
  `Papers.arxiv_2401_07486.hasDerivAt_coordNormalCurvature_0`,
  `Papers.arxiv_2401_07486.hasDerivAt_coordNormalCurvature_1`,
  `Papers.arxiv_2401_07486.hasDerivAt_gaussCurvature_variation`.
- `Papers.arxiv_2401_07486.maxPrincipalCurvature`,
  `Papers.arxiv_2401_07486.minPrincipalCurvature`,
  `Papers.arxiv_2401_07486.meanCurvature_sq_sub_gaussCurvature_nonneg`,
  `Papers.arxiv_2401_07486.det_neg_weingartenMatrix_sub_smul_eq_zero_iff`,
  `Papers.arxiv_2401_07486.principalCurvatureBranch1`,
  `Papers.arxiv_2401_07486.principalCurvatureBranch2`,
  `Papers.arxiv_2401_07486.principalCurvatureBranch1_self`,
  `Papers.arxiv_2401_07486.principalCurvatureBranch2_self`,
  `Papers.arxiv_2401_07486.hasDerivAt_principalCurvatureBranch1`,
  `Papers.arxiv_2401_07486.hasDerivAt_principalCurvatureBranch2`,
  `Papers.arxiv_2401_07486.hasDerivAt_shapeEigenvalue_of_ne`,
  `Papers.arxiv_2401_07486.hasDerivAt_shapeEigenvalue2_of_ne`.

## Source correspondence

Corresponds to Section 6, Lemma 6.1 (Eqs. (44) and (50)) of `variation.tex` (`arXiv:2401.07486v1`).

## Formalization notes

In Section 6 of `variation.tex`, the derivation of Lemma 6.1 (Eqs. (44) and (50)) differentiates
the coordinate normal curvatures `-N'_α · e'_1 / A'_1` and `-N'_β · e'_2 / A'_2` along the
undeformed coordinate directions. Those directional ratios — as well as the diagonal shape-operator
entries `-weingartenMatrix (R + t • V) p i i` — satisfy the stated first-variation formulas
unconditionally at every curvature-line point. For the genuine shape-operator eigenvalues, however,
the stated formulas require a non-umbilic hypothesis
`principalCurvature1 R p ≠ principalCurvature2 R p`.
-/

@[expose] public section

open Filter Matrix PaperLib Set WithLp
open scoped ContDiff Matrix Matrix.Norms.Operator RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2401_07486

open ParametricSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Deformed unit normal, fundamental forms, and unconditional curvature variations -/

section DeformedVariations

private lemma hasDerivAt_cross3 {u v : ℝ → ℝ³} {u' v' : ℝ³} {s : ℝ}
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun t ↦ toLp 2 (ofLp (u t) ⨯₃ ofLp (v t)))
      (toLp 2 (ofLp u' ⨯₃ ofLp (v s) + ofLp (u s) ⨯₃ ofLp v')) s := by
  let P : Fin 3 → ℝ³ →L[ℝ] ℝ := fun k ↦ EuclideanSpace.proj k
  let e : Fin 3 → ℝ³ := fun k ↦ EuclideanSpace.single k 1
  have hc := fun k ↦ (P k).hasFDerivAt.comp_hasDerivAt s hu
  have hd := fun k ↦ (P k).hasFDerivAt.comp_hasDerivAt s hv
  have hfn : (fun t ↦ toLp 2 (ofLp (u t) ⨯₃ ofLp (v t))) = fun t ↦
      (u t 1 * v t 2 - u t 2 * v t 1) • e 0 + (u t 2 * v t 0 - u t 0 * v t 2) • e 1 +
      (u t 0 * v t 1 - u t 1 * v t 0) • e 2 := by
    funext t; ext k; fin_cases k <;> simp [cross_apply, e]
  rw [hfn]
  have h0 := (((hc 1).mul (hd 2)).sub ((hc 2).mul (hd 1))).smul_const (e 0)
  have h1 := (((hc 2).mul (hd 0)).sub ((hc 0).mul (hd 2))).smul_const (e 1)
  have h2 := (((hc 0).mul (hd 1)).sub ((hc 1).mul (hd 0))).smul_const (e 2)
  refine ((h0.add h1).add h2).congr_deriv ?_
  ext k; fin_cases k <;> simp [cross_apply, e, P] <;> ring

private lemma paramTangent_linear_variation {R V : ℝ² → ℝ³} {q : ℝ²}
    (hR : DifferentiableAt ℝ R q) (hV : DifferentiableAt ℝ V q) (t : ℝ) (j : Fin 2) :
    paramTangent (fun y ↦ R y + t • V y) q j = paramTangent R q j + t • paramTangent V q j := by
  simp only [paramTangent_def]
  change (fderiv ℝ (R + t • V) q) (EuclideanSpace.single j 1) = _
  rw [fderiv_add hR (hV.const_smul t), fderiv_const_smul hV t]; rfl

private lemma paramTangent_variation_eq_0 {R V : ℝ² → ℝ³} {U : Set ℝ²} {q : ℝ²}
    (hU : IsOpen U) (hq : q ∈ U) (hR : ContDiffAt ℝ 2 R q) (hcurv : IsCurvatureLineOn R U)
    (hV : DifferentiableAt ℝ V q) :
    paramTangent V q 0 = scaleFactor1 R q •
      (infNormalStrain1 R V q • unitTangent1 R q + infShearStrain1 R V q • unitTangent2 R q -
        infRotStrain1 R V q • unitNormal R q) := by
  have h := hcurv q hq; have h1 := deform_variation_paramTangent_0 hU hq hR hcurv hV 1
  rw [paramTangent_linear_variation (hR.differentiableAt (by norm_num)) hV 1 0, one_smul,
    paramTangent_zero_eq_scaleFactor1_smul h.1, smul_add, smul_smul,
    inv_mul_cancel₀ h.scaleFactor1_pos.ne', one_smul, one_mul, one_mul, one_mul] at h1
  have hsub : (scaleFactor1 R q)⁻¹ • paramTangent V q 0 =
      infNormalStrain1 R V q • unitTangent1 R q + infShearStrain1 R V q • unitTangent2 R q -
        infRotStrain1 R V q • unitNormal R q := by
    calc (scaleFactor1 R q)⁻¹ • paramTangent V q 0
        = (unitTangent1 R q + (scaleFactor1 R q)⁻¹ • paramTangent V q 0) - unitTangent1 R q := by
            abel
      _ = _ := by rw [h1]; module
  rw [← hsub, smul_smul, mul_inv_cancel₀ h.scaleFactor1_pos.ne', one_smul]

private lemma paramTangent_variation_eq_1 {R V : ℝ² → ℝ³} {U : Set ℝ²} {q : ℝ²}
    (hU : IsOpen U) (hq : q ∈ U) (hR : ContDiffAt ℝ 2 R q) (hcurv : IsCurvatureLineOn R U)
    (hV : DifferentiableAt ℝ V q) :
    paramTangent V q 1 = scaleFactor2 R q •
      (infShearStrain2 R V q • unitTangent1 R q + infNormalStrain2 R V q • unitTangent2 R q -
        infRotStrain2 R V q • unitNormal R q) := by
  have h := hcurv q hq; have h1 := deform_variation_paramTangent_1 hU hq hR hcurv hV 1
  rw [paramTangent_linear_variation (hR.differentiableAt (by norm_num)) hV 1 1, one_smul,
    paramTangent_one_eq_scaleFactor2_smul h.1, smul_add, smul_smul,
    inv_mul_cancel₀ h.scaleFactor2_pos.ne', one_smul, one_mul, one_mul, one_mul] at h1
  have hsub : (scaleFactor2 R q)⁻¹ • paramTangent V q 1 =
      infShearStrain2 R V q • unitTangent1 R q + infNormalStrain2 R V q • unitTangent2 R q -
        infRotStrain2 R V q • unitNormal R q := by
    calc (scaleFactor2 R q)⁻¹ • paramTangent V q 1
        = (unitTangent2 R q + (scaleFactor2 R q)⁻¹ • paramTangent V q 1) - unitTangent2 R q := by
            abel
      _ = _ := by rw [h1]; module
  rw [← hsub, smul_smul, mul_inv_cancel₀ h.scaleFactor2_pos.ne', one_smul]

private lemma hasDerivAt_deform_paramTangent {R V : ℝ² → ℝ³} {p : ℝ²}
    (hR : DifferentiableAt ℝ R p) (hV : DifferentiableAt ℝ V p) (j : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ paramTangent (fun q ↦ R q + t • V q) p j) (paramTangent V p j) 0 := by
  have hfn : (fun t : ℝ ↦ paramTangent (fun q ↦ R q + t • V q) p j) =
      fun t : ℝ ↦ paramTangent R p j + t • paramTangent V p j :=
    funext fun t ↦ paramTangent_linear_variation hR hV t j
  rw [hfn]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (paramTangent V p j)).const_add
    (paramTangent R p j)

private lemma hasDerivAt_normalCross_variation_aux {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffAt ℝ 2 R p) (hcurv : IsCurvatureLineOn R U)
    (hV : DifferentiableAt ℝ V p) :
    HasDerivAt (fun t : ℝ ↦ normalCross (fun q ↦ R q + t • V q) p)
      ((scaleFactor1 R p * scaleFactor2 R p) •
        (infRotStrain1 R V p • unitTangent1 R p + infRotStrain2 R V p • unitTangent2 R p +
          (infNormalStrain1 R V p + infNormalStrain2 R V p) • unitNormal R p)) 0 := by
  have h := hcurv p hp; have hRd := hR.differentiableAt (by norm_num)
  have hcr := hasDerivAt_cross3 (hasDerivAt_deform_paramTangent hRd hV 0)
    (hasDerivAt_deform_paramTangent hRd hV 1)
  change HasDerivAt (fun t : ℝ ↦ normalCross (fun q ↦ R q + t • V q) p) _ 0 at hcr
  refine hcr.congr_deriv ?_
  have ht0 : paramTangent (fun q ↦ R q + (0 : ℝ) • V q) p 0 =
      scaleFactor1 R p • unitTangent1 R p := by
    simpa [zero_smul] using paramTangent_zero_eq_scaleFactor1_smul h.1
  have ht1 : paramTangent (fun q ↦ R q + (0 : ℝ) • V q) p 1 =
      scaleFactor2 R p • unitTangent2 R p := by
    simpa [zero_smul] using paramTangent_one_eq_scaleFactor2_smul h.1
  rw [ht0, ht1, paramTangent_variation_eq_0 hU hp hR hcurv hV,
    paramTangent_variation_eq_1 hU hp hR hcurv hV]
  have hlin : toLp 2 (ofLp (scaleFactor1 R p •
        (infNormalStrain1 R V p • unitTangent1 R p + infShearStrain1 R V p • unitTangent2 R p -
          infRotStrain1 R V p • unitNormal R p)) ⨯₃
        ofLp (scaleFactor2 R p • unitTangent2 R p) +
      ofLp (scaleFactor1 R p • unitTangent1 R p) ⨯₃
        ofLp (scaleFactor2 R p •
          (infShearStrain2 R V p • unitTangent1 R p + infNormalStrain2 R V p • unitTangent2 R p -
            infRotStrain2 R V p • unitNormal R p))) =
      (scaleFactor1 R p * scaleFactor2 R p) •
        (infRotStrain1 R V p • toLp 2 (ofLp (unitTangent2 R p) ⨯₃ ofLp (unitNormal R p)) +
          infRotStrain2 R V p • toLp 2 (ofLp (unitNormal R p) ⨯₃ ofLp (unitTangent1 R p)) +
          (infNormalStrain1 R V p + infNormalStrain2 R V p) •
            toLp 2 (ofLp (unitTangent1 R p) ⨯₃ ofLp (unitTangent2 R p))) := by
    ext k; fin_cases k <;> simp [cross_apply] <;> ring
  rw [hlin, cross_unitTangent2_unitNormal h, cross_unitNormal_unitTangent1 h,
    cross_unitTangent1_unitTangent2 h]

/-- First variation of the unit normal vector on an open curvature-line domain:
`d/dt|_{t=0} N_{R + t V}(p) = ϑ̄(p) e₁(p) + ψ̄(p) e₂(p)`. -/
theorem hasDerivAt_unitNormal_variation {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt (fun t : ℝ ↦ unitNormal (fun q ↦ R q + t • V q) p)
      (infRotStrain1 R V p • unitTangent1 R p + infRotStrain2 R V p • unitTangent2 R p) 0 := by
  have h := hcurv p hp
  have hRp2 : ContDiffAt ℝ 2 R p := ((hR p hp).contDiffAt (hU.mem_nhds hp)).of_le (by norm_num)
  have hVp := ((hV p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
  let w : ℝ → ℝ³ := fun t ↦ normalCross (fun q ↦ R q + t • V q) p
  let c : ℝ := scaleFactor1 R p * scaleFactor2 R p
  have hc_pos : 0 < c := mul_pos h.scaleFactor1_pos h.scaleFactor2_pos
  have hw := hasDerivAt_normalCross_variation_aux hU hp hRp2 hcurv hVp
  have hw0 : w 0 = c • unitNormal R p := by
    simpa [w, c, zero_smul] using normalCross_eq_scaleFactors_smul_unitNormal h
  have hnorm0 : ‖w 0‖ = c := by
    rw [hw0, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, norm_unitNormal_of_ne_zero h.1,
      mul_one]
  have hsq : HasDerivAt (fun t ↦ inner ℝ (w t) (w t))
      (2 * c ^ 2 * (infNormalStrain1 R V p + infNormalStrain2 R V p)) 0 := by
    refine (hw.inner ℝ hw).congr_deriv ?_
    change inner ℝ (w 0) _ + inner ℝ _ (w 0) = _; rw [hw0]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
      inner_unitNormal_unitTangent1, inner_unitNormal_unitTangent2, inner_unitTangent1_unitNormal,
      inner_unitTangent2_unitNormal, inner_self_unitNormal_of_ne_zero h.1]; ring
  have hsqrt := (Real.hasDerivAt_sqrt (by
      rw [real_inner_self_eq_norm_sq, hnorm0]; exact (pow_pos hc_pos 2).ne')).comp 0 hsq
  have hnorm_fn : ((fun x ↦ √x) ∘ fun t ↦ inner ℝ (w t) (w t)) = fun t ↦ ‖w t‖ := by
    funext t; dsimp; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm_fn] at hsqrt
  have hnorm : HasDerivAt (fun t ↦ ‖w t‖)
      (c * (infNormalStrain1 R V p + infNormalStrain2 R V p)) 0 := by
    refine hsqrt.congr_deriv ?_
    rw [real_inner_self_eq_norm_sq, hnorm0, Real.sqrt_sq hc_pos.le]; field_simp [hc_pos.ne']
  have hprod := (hnorm.inv (by rw [hnorm0]; exact hc_pos.ne')).smul hw
  change HasDerivAt (fun t ↦ unitNormal (fun q ↦ R q + t • V q) p) _ 0 at hprod
  refine hprod.congr_deriv ?_
  change (‖w 0‖)⁻¹ • _ + _ = _
  rw [hnorm0, show normalCross (fun q ↦ R q + (0 : ℝ) • V q) p = w 0 from rfl, hw0]
  simp only [smul_add, smul_smul]
  have h1 : -(c * (infNormalStrain1 R V p + infNormalStrain2 R V p)) / c ^ 2 * c =
      -(infNormalStrain1 R V p + infNormalStrain2 R V p) := by field_simp [hc_pos.ne']
  have h2 : c⁻¹ * (c * infRotStrain1 R V p) = infRotStrain1 R V p := by field_simp [hc_pos.ne']
  have h3 : c⁻¹ * (c * infRotStrain2 R V p) = infRotStrain2 R V p := by field_simp [hc_pos.ne']
  have h4 : c⁻¹ * (c * (infNormalStrain1 R V p + infNormalStrain2 R V p)) =
      infNormalStrain1 R V p + infNormalStrain2 R V p := by field_simp [hc_pos.ne']
  rw [h1, h2, h3, h4]; module

/-- First variation of the `(0, 0)`-entry of the first fundamental form on a curvature-line
domain: `d/dt|_{t=0} I_{00}(R + t V)(p) = 2 A₁(p)² ε̄₁(p)`. -/
theorem hasDerivAt_firstFundForm_variation_0 {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt (fun t : ℝ ↦ firstFundForm (fun q ↦ R q + t • V q) p 0 0)
      (2 * scaleFactor1 R p ^ 2 * infNormalStrain1 R V p) 0 := by
  have h := hcurv p hp
  have hRp2 : ContDiffAt ℝ 2 R p := ((hR p hp).contDiffAt (hU.mem_nhds hp)).of_le (by norm_num)
  have hVp := ((hV p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
  have hd0 := hasDerivAt_deform_paramTangent (hRp2.differentiableAt (by norm_num)) hVp 0
  change HasDerivAt (fun t : ℝ ↦ inner ℝ (paramTangent (fun q ↦ R q + t • V q) p 0)
    (paramTangent (fun q ↦ R q + t • V q) p 0)) _ 0
  refine (hd0.inner ℝ hd0).congr_deriv ?_
  have ht0 : paramTangent (fun q ↦ R q + (0 : ℝ) • V q) p 0 =
      scaleFactor1 R p • unitTangent1 R p := by
    simpa [zero_smul] using paramTangent_zero_eq_scaleFactor1_smul h.1
  rw [ht0, paramTangent_variation_eq_0 hU hp hRp2 hcurv hVp]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, inner_self_unitTangent1 h.1, inner_unitTangent1_unitTangent2 h,
    inner_unitTangent2_unitTangent1 h, inner_unitTangent1_unitNormal, inner_unitNormal_unitTangent1]
  ring

/-- First variation of the `(1, 1)`-entry of the first fundamental form on a curvature-line
domain: `d/dt|_{t=0} I_{11}(R + t V)(p) = 2 A₂(p)² ε̄₂(p)`. -/
theorem hasDerivAt_firstFundForm_variation_1 {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt (fun t : ℝ ↦ firstFundForm (fun q ↦ R q + t • V q) p 1 1)
      (2 * scaleFactor2 R p ^ 2 * infNormalStrain2 R V p) 0 := by
  have h := hcurv p hp
  have hRp2 : ContDiffAt ℝ 2 R p := ((hR p hp).contDiffAt (hU.mem_nhds hp)).of_le (by norm_num)
  have hVp := ((hV p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
  have hd1 := hasDerivAt_deform_paramTangent (hRp2.differentiableAt (by norm_num)) hVp 1
  change HasDerivAt (fun t : ℝ ↦ inner ℝ (paramTangent (fun q ↦ R q + t • V q) p 1)
    (paramTangent (fun q ↦ R q + t • V q) p 1)) _ 0
  refine (hd1.inner ℝ hd1).congr_deriv ?_
  have ht1 : paramTangent (fun q ↦ R q + (0 : ℝ) • V q) p 1 =
      scaleFactor2 R p • unitTangent2 R p := by
    simpa [zero_smul] using paramTangent_one_eq_scaleFactor2_smul h.1
  rw [ht1, paramTangent_variation_eq_1 hU hp hRp2 hcurv hVp]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, inner_self_unitTangent2 h.1, inner_unitTangent1_unitTangent2 h,
    inner_unitTangent2_unitTangent1 h, inner_unitTangent2_unitNormal, inner_unitNormal_unitTangent2]
  ring

private lemma hasDerivAt_firstFundForm_variation_01 {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt (fun t : ℝ ↦ firstFundForm (fun q ↦ R q + t • V q) p 0 1)
      (scaleFactor1 R p * scaleFactor2 R p *
        (infShearStrain1 R V p + infShearStrain2 R V p)) 0 := by
  have h := hcurv p hp
  have hRp2 : ContDiffAt ℝ 2 R p := ((hR p hp).contDiffAt (hU.mem_nhds hp)).of_le (by norm_num)
  have hVp := ((hV p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
  have hd0 := hasDerivAt_deform_paramTangent (hRp2.differentiableAt (by norm_num)) hVp 0
  have hd1 := hasDerivAt_deform_paramTangent (hRp2.differentiableAt (by norm_num)) hVp 1
  change HasDerivAt (fun t : ℝ ↦ inner ℝ (paramTangent (fun q ↦ R q + t • V q) p 0)
    (paramTangent (fun q ↦ R q + t • V q) p 1)) _ 0
  refine (hd0.inner ℝ hd1).congr_deriv ?_
  have ht0 : paramTangent (fun q ↦ R q + (0 : ℝ) • V q) p 0 =
      scaleFactor1 R p • unitTangent1 R p := by
    simpa [zero_smul] using paramTangent_zero_eq_scaleFactor1_smul h.1
  have ht1 : paramTangent (fun q ↦ R q + (0 : ℝ) • V q) p 1 =
      scaleFactor2 R p • unitTangent2 R p := by
    simpa [zero_smul] using paramTangent_one_eq_scaleFactor2_smul h.1
  rw [ht0, ht1, paramTangent_variation_eq_0 hU hp hRp2 hcurv hVp,
    paramTangent_variation_eq_1 hU hp hRp2 hcurv hVp]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, inner_self_unitTangent1 h.1, inner_self_unitTangent2 h.1,
    inner_unitTangent1_unitTangent2 h, inner_unitTangent1_unitNormal, inner_unitNormal_unitTangent2]
  ring

private lemma paramSecondDeriv_linear_variation {R V : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (hV : ContDiffAt ℝ 2 V p) (t : ℝ) (i j : Fin 2) :
    paramSecondDeriv (fun q ↦ R q + t • V q) p i j =
      paramSecondDeriv R p i j + t • paramSecondDeriv V p i j := by
  have hev : (fun q ↦ paramTangent (fun y ↦ R y + t • V y) q j) =ᶠ[𝓝 p]
      fun q ↦ paramTangent R q j + t • paramTangent V q j :=
    (((hR.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt (by norm_num)).and
      ((hV.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt (by norm_num))).mono
      fun _ ⟨hRq, hVq⟩ ↦ paramTangent_linear_variation hRq hVq t j
  have hdR := (contDiffAt_paramTangent (m := 1) hR j).differentiableAt (by norm_num)
  have hdV := (contDiffAt_paramTangent (m := 1) hV j).differentiableAt (by norm_num)
  rw [paramSecondDeriv_def, hev.fderiv_eq]
  change (fderiv ℝ ((fun q ↦ paramTangent R q j) + t • fun q ↦ paramTangent V q j) p)
    (EuclideanSpace.single i 1) = _
  rw [fderiv_add hdR (hdV.const_smul t), fderiv_const_smul hdV t]; rfl

private lemma hasDerivAt_secondFundFormMat_raw {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ secondFundFormMat (fun q ↦ R q + t • V q) p i j)
      (inner ℝ (paramSecondDeriv V p i j) (unitNormal R p) +
        inner ℝ (paramSecondDeriv R p i j)
          (infRotStrain1 R V p • unitTangent1 R p + infRotStrain2 R V p • unitTangent2 R p)) 0 := by
  have hRp2 : ContDiffAt ℝ 2 R p := ((hR p hp).contDiffAt (hU.mem_nhds hp)).of_le (by norm_num)
  have hVp2 := (hV p hp).contDiffAt (hU.mem_nhds hp)
  have hd2 : HasDerivAt (fun t : ℝ ↦ paramSecondDeriv (fun q ↦ R q + t • V q) p i j)
      (paramSecondDeriv V p i j) 0 := by
    have hfn : (fun t : ℝ ↦ paramSecondDeriv (fun q ↦ R q + t • V q) p i j) =
        fun t : ℝ ↦ paramSecondDeriv R p i j + t • paramSecondDeriv V p i j :=
      funext fun t ↦ paramSecondDeriv_linear_variation hRp2 hVp2 t i j
    rw [hfn]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (paramSecondDeriv V p i j)).const_add
      (paramSecondDeriv R p i j)
  change HasDerivAt (fun t : ℝ ↦ inner ℝ (paramSecondDeriv (fun q ↦ R q + t • V q) p i j)
    (unitNormal (fun q ↦ R q + t • V q) p)) _ 0
  refine (hd2.inner ℝ (hasDerivAt_unitNormal_variation hU hp hR hcurv hV)).congr_deriv ?_
  have h0 : paramSecondDeriv (fun q ↦ R q + (0 : ℝ) • V q) p i j = paramSecondDeriv R p i j := by
    simp [zero_smul]
  have hN0 : unitNormal (fun q ↦ R q + (0 : ℝ) • V q) p = unitNormal R p := by simp [zero_smul]
  rw [h0, hN0, add_comm]

/-- Regularity of `hCirc` and `kCirc` at a regular `C³` point. -/
theorem contDiffAt_hCirc_kCirc {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 3 R p) (hnc : normalCross R p ≠ 0) :
    ContDiffAt ℝ 1 (hCirc R) p ∧ ContDiffAt ℝ 1 (kCirc R) p :=
  ⟨(((contDiffAt_unitNormal (m := 2) hR hnc).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).inner ℝ ((contDiffAt_unitTangent1 (m := 2) hR hnc).of_le (by norm_num)),
    (((contDiffAt_unitNormal (m := 2) hR hnc).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).inner ℝ ((contDiffAt_unitTangent2 (m := 2) hR hnc).of_le (by norm_num))⟩

/-- Differentiability of `principalCurvature1` and `principalCurvature2` at a regular `C³`
point. -/
theorem differentiableAt_principalCurvatures {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 3 R p) (hnc : normalCross R p ≠ 0) :
    DifferentiableAt ℝ (principalCurvature1 R) p ∧
      DifferentiableAt ℝ (principalCurvature2 R) p := by
  have hR2 : ContDiffAt ℝ 2 R p := hR.of_le (by norm_num)
  have ⟨hhCirc, hkCirc⟩ := contDiffAt_hCirc_kCirc hR hnc
  exact ⟨(funext (principalCurvature1_def R)).symm ▸
      ((hhCirc.differentiableAt (by norm_num)).neg.mul
        ((differentiableAt_scaleFactor1 hR2 hnc).inv
          (scaleFactor1_pos hnc).ne')).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm),
    (funext (principalCurvature2_def R)).symm ▸
      ((hkCirc.differentiableAt (by norm_num)).neg.mul
        ((differentiableAt_scaleFactor2 hR2 hnc).inv
          (scaleFactor2_pos hnc).ne')).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)⟩

/-- Differentiability of `infRotStrain1` and `infRotStrain2` on a `C³` curvature-line domain
under a `C²` variation `V`. -/
theorem differentiableAt_infRotStrain {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    DifferentiableAt ℝ (infRotStrain1 R V) p ∧ DifferentiableAt ℝ (infRotStrain2 R V) p := by
  have hnc := (hcurv p hp).1; have hRp := (hR p hp).contDiffAt (hU.mem_nhds hp)
  have hRp2 : ContDiffAt ℝ 2 R p := hRp.of_le (by norm_num)
  have hVp := (hV p hp).contDiffAt (hU.mem_nhds hp)
  have hvn := hVp.inner ℝ (contDiffAt_unitNormal (m := 2) hRp hnc)
  have ⟨hhC, hkC⟩ := contDiffAt_hCirc_kCirc hRp hnc
  refine ⟨?_, ?_⟩
  · rw [funext (infRotStrain1_def R V)]
    exact ((differentiableAt_scaleFactor1 hRp2 hnc).inv (scaleFactor1_pos hnc).ne').mul
      ((Curvilinear.differentiableAt_partialDeriv hvn 0).neg.add
        ((hhC.differentiableAt (by norm_num)).mul
          ((hVp.differentiableAt (by norm_num)).inner ℝ (differentiableAt_unitTangent1 hRp2 hnc))))
  · rw [funext (infRotStrain2_def R V)]
    exact ((differentiableAt_scaleFactor2 hRp2 hnc).inv (scaleFactor2_pos hnc).ne').mul
      ((Curvilinear.differentiableAt_partialDeriv hvn 1).neg.add
        ((hkC.differentiableAt (by norm_num)).mul
          ((hVp.differentiableAt (by norm_num)).inner ℝ (differentiableAt_unitTangent2 hRp2 hnc))))

private lemma inner_paramSecondDeriv_V_unitNormal_0 {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) (i : Fin 2) :
    inner ℝ (paramSecondDeriv V p i 0) (unitNormal R p) =
      -(Curvilinear.partialDeriv i (scaleFactor1 R) p * infRotStrain1 R V p +
          scaleFactor1 R p * Curvilinear.partialDeriv i (infRotStrain1 R V) p) -
        inner ℝ (paramTangent V p 0) (vecPartialDeriv i (unitNormal R) p) := by
  have h := hcurv p hp
  have hRp2 : ContDiffAt ℝ 2 R p := ((hR p hp).contDiffAt (hU.mem_nhds hp)).of_le (by norm_num)
  have hVp2 := (hV p hp).contDiffAt (hU.mem_nhds hp)
  have hev : (fun q ↦ inner ℝ (paramTangent V q 0) (unitNormal R q)) =ᶠ[𝓝 p]
      fun q ↦ -(scaleFactor1 R q * infRotStrain1 R V q) :=
    Eventually.mono (hU.mem_nhds hp) fun q hq ↦ by
      dsimp only
      rw [paramTangent_variation_eq_0 hU hq (((hR q hq).contDiffAt (hU.mem_nhds hq)).of_le
        (by norm_num)) hcurv
        (((hV q hq).contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_num))]
      simp only [real_inner_smul_left, inner_sub_left, inner_add_left,
        inner_unitTangent1_unitNormal, inner_unitTangent2_unitNormal,
        inner_self_unitNormal_of_ne_zero (hcurv q hq).1]; ring
  have hd_prod := Curvilinear.partialDeriv_congr_eventuallyEq hev i
  rw [partialDeriv_inner ((contDiffAt_paramTangent (m := 1) hVp2 0).differentiableAt (by norm_num))
      (differentiableAt_unitNormal hRp2 h.1) i, vecPartialDeriv_paramTangent,
    Curvilinear.partialDeriv_neg, Curvilinear.partialDeriv_mul
      (differentiableAt_scaleFactor1 hRp2 h.1)
      (differentiableAt_infRotStrain hU hp hR hcurv hV).1 i] at hd_prod
  linarith

private lemma inner_paramSecondDeriv_V_unitNormal_1 {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) (i : Fin 2) :
    inner ℝ (paramSecondDeriv V p i 1) (unitNormal R p) =
      -(Curvilinear.partialDeriv i (scaleFactor2 R) p * infRotStrain2 R V p +
          scaleFactor2 R p * Curvilinear.partialDeriv i (infRotStrain2 R V) p) -
        inner ℝ (paramTangent V p 1) (vecPartialDeriv i (unitNormal R) p) := by
  have h := hcurv p hp
  have hRp2 : ContDiffAt ℝ 2 R p := ((hR p hp).contDiffAt (hU.mem_nhds hp)).of_le (by norm_num)
  have hVp2 := (hV p hp).contDiffAt (hU.mem_nhds hp)
  have hev : (fun q ↦ inner ℝ (paramTangent V q 1) (unitNormal R q)) =ᶠ[𝓝 p]
      fun q ↦ -(scaleFactor2 R q * infRotStrain2 R V q) :=
    Eventually.mono (hU.mem_nhds hp) fun q hq ↦ by
      dsimp only
      rw [paramTangent_variation_eq_1 hU hq (((hR q hq).contDiffAt (hU.mem_nhds hq)).of_le
        (by norm_num)) hcurv
        (((hV q hq).contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_num))]
      simp only [real_inner_smul_left, inner_sub_left, inner_add_left,
        inner_unitTangent1_unitNormal, inner_unitTangent2_unitNormal,
        inner_self_unitNormal_of_ne_zero (hcurv q hq).1]; ring
  have hd_prod := Curvilinear.partialDeriv_congr_eventuallyEq hev i
  rw [partialDeriv_inner ((contDiffAt_paramTangent (m := 1) hVp2 1).differentiableAt (by norm_num))
      (differentiableAt_unitNormal hRp2 h.1) i, vecPartialDeriv_paramTangent,
    Curvilinear.partialDeriv_neg, Curvilinear.partialDeriv_mul
      (differentiableAt_scaleFactor2 hRp2 h.1)
      (differentiableAt_infRotStrain hU hp hR hcurv hV).2 i] at hd_prod
  linarith

/-- First variation of the `(0, 0)`-entry of the second fundamental form on a curvature-line
domain: `d/dt|_{t=0} II_{00}(R + t V)(p) = A₁ (-(∂₀ ϑ̄ + p ψ̄) + ε̄₁ κ₁ A₁)`. -/
theorem hasDerivAt_secondFundFormMat_variation_0 {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt (fun t : ℝ ↦ secondFundFormMat (fun q ↦ R q + t • V q) p 0 0)
      (scaleFactor1 R p *
        (-(Curvilinear.partialDeriv 0 (infRotStrain1 R V) p + pCoeff R p * infRotStrain2 R V p) +
          infNormalStrain1 R V p * principalCurvature1 R p * scaleFactor1 R p)) 0 := by
  have h := hcurv p hp
  have hRp2 : ContDiffAt ℝ 2 R p := ((hR p hp).contDiffAt (hU.mem_nhds hp)).of_le (by norm_num)
  have hVp := ((hV p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
  refine (hasDerivAt_secondFundFormMat_raw hU hp hR hcurv hV 0 0).congr_deriv ?_
  have hevR0 : (fun q ↦ paramTangent R q 0) =ᶠ[𝓝 p] fun q ↦ scaleFactor1 R q • unitTangent1 R q :=
    (eventually_normalCross_ne_zero hRp2 h.1).mono fun _ ↦ paramTangent_zero_eq_scaleFactor1_smul
  have hR00 : paramSecondDeriv R p 0 0 =
      Curvilinear.partialDeriv 0 (scaleFactor1 R) p • unitTangent1 R p +
        scaleFactor1 R p • (-pCoeff R p • unitTangent2 R p - hCirc R p • unitNormal R p) := by
    rw [← vecPartialDeriv_paramTangent, vecPartialDeriv_congr_eventuallyEq hevR0 0,
      vecPartialDeriv_smul (differentiableAt_scaleFactor1 hRp2 h.1)
        (differentiableAt_unitTangent1 hRp2 h.1) 0, gauss_unitTangent1_0 hU hp hRp2 hcurv]
  rw [inner_paramSecondDeriv_V_unitNormal_0 hU hp hR hcurv hV 0,
    vecPartialDeriv_unitNormal_0 hRp2 h, paramTangent_variation_eq_0 hU hp hRp2 hcurv hVp, hR00,
    hCirc_eq_neg_principalCurvature1_mul h.1]
  simp only [inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, inner_self_unitTangent1 h.1, inner_self_unitTangent2 h.1,
    inner_unitTangent1_unitTangent2 h, inner_unitTangent2_unitTangent1 h,
    inner_unitNormal_unitTangent1, inner_unitNormal_unitTangent2]; ring

/-- First variation of the `(1, 1)`-entry of the second fundamental form on a curvature-line
domain: `d/dt|_{t=0} II_{11}(R + t V)(p) = A₂ (-(∂₁ ψ̄ + q ϑ̄) + ε̄₂ κ₂ A₂)`. -/
theorem hasDerivAt_secondFundFormMat_variation_1 {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt (fun t : ℝ ↦ secondFundFormMat (fun q ↦ R q + t • V q) p 1 1)
      (scaleFactor2 R p *
        (-(Curvilinear.partialDeriv 1 (infRotStrain2 R V) p + qCoeff R p * infRotStrain1 R V p) +
          infNormalStrain2 R V p * principalCurvature2 R p * scaleFactor2 R p)) 0 := by
  have h := hcurv p hp
  have hRp2 : ContDiffAt ℝ 2 R p := ((hR p hp).contDiffAt (hU.mem_nhds hp)).of_le (by norm_num)
  have hVp := ((hV p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
  refine (hasDerivAt_secondFundFormMat_raw hU hp hR hcurv hV 1 1).congr_deriv ?_
  have hevR1 : (fun q ↦ paramTangent R q 1) =ᶠ[𝓝 p] fun q ↦ scaleFactor2 R q • unitTangent2 R q :=
    (eventually_normalCross_ne_zero hRp2 h.1).mono fun _ ↦ paramTangent_one_eq_scaleFactor2_smul
  have hR11 : paramSecondDeriv R p 1 1 =
      Curvilinear.partialDeriv 1 (scaleFactor2 R) p • unitTangent2 R p +
        scaleFactor2 R p • (-qCoeff R p • unitTangent1 R p - kCirc R p • unitNormal R p) := by
    rw [← vecPartialDeriv_paramTangent, vecPartialDeriv_congr_eventuallyEq hevR1 1,
      vecPartialDeriv_smul (differentiableAt_scaleFactor2 hRp2 h.1)
        (differentiableAt_unitTangent2 hRp2 h.1) 1, gauss_unitTangent2_1 hU hp hRp2 hcurv]
  rw [inner_paramSecondDeriv_V_unitNormal_1 hU hp hR hcurv hV 1,
    vecPartialDeriv_unitNormal_1 hRp2 h, paramTangent_variation_eq_1 hU hp hRp2 hcurv hVp, hR11,
    kCirc_eq_neg_principalCurvature2_mul h.1]
  simp only [inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, inner_self_unitTangent1 h.1, inner_self_unitTangent2 h.1,
    inner_unitTangent1_unitTangent2 h, inner_unitTangent2_unitTangent1 h,
    inner_unitNormal_unitTangent1, inner_unitNormal_unitTangent2]; ring

private lemma hasDerivAt_secondFundFormMat_variation_01 {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt (fun t : ℝ ↦ secondFundFormMat (fun q ↦ R q + t • V q) p 0 1)
      (scaleFactor2 R p *
        (-(Curvilinear.partialDeriv 0 (infRotStrain2 R V) p - pCoeff R p * infRotStrain1 R V p) -
          infShearStrain2 R V p * hCirc R p)) 0 := by
  have h := hcurv p hp
  have hRp2 : ContDiffAt ℝ 2 R p := ((hR p hp).contDiffAt (hU.mem_nhds hp)).of_le (by norm_num)
  have hVp := ((hV p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
  refine (hasDerivAt_secondFundFormMat_raw hU hp hR hcurv hV 0 1).congr_deriv ?_
  have hevR1 : (fun q ↦ paramTangent R q 1) =ᶠ[𝓝 p] fun q ↦ scaleFactor2 R q • unitTangent2 R q :=
    (eventually_normalCross_ne_zero hRp2 h.1).mono fun _ ↦ paramTangent_one_eq_scaleFactor2_smul
  have hR01 : paramSecondDeriv R p 0 1 =
      Curvilinear.partialDeriv 0 (scaleFactor2 R) p • unitTangent2 R p +
        scaleFactor2 R p • (pCoeff R p • unitTangent1 R p) := by
    rw [← vecPartialDeriv_paramTangent, vecPartialDeriv_congr_eventuallyEq hevR1 0,
      vecPartialDeriv_smul (differentiableAt_scaleFactor2 hRp2 h.1)
        (differentiableAt_unitTangent2 hRp2 h.1) 0, vecPartialDeriv_unitTangent2_0 hRp2 h]
  rw [inner_paramSecondDeriv_V_unitNormal_1 hU hp hR hcurv hV 0,
    vecPartialDeriv_unitNormal_0 hRp2 h, paramTangent_variation_eq_1 hU hp hRp2 hcurv hVp, hR01]
  simp only [inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, inner_self_unitTangent1 h.1, inner_self_unitTangent2 h.1,
    inner_unitTangent1_unitTangent2 h, inner_unitTangent2_unitTangent1 h,
    inner_unitNormal_unitTangent1]; ring

private lemma hasDerivAt_secondFundFormMat_variation_10 {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt (fun t : ℝ ↦ secondFundFormMat (fun q ↦ R q + t • V q) p 1 0)
      (scaleFactor1 R p *
        (-(Curvilinear.partialDeriv 1 (infRotStrain1 R V) p - qCoeff R p * infRotStrain2 R V p) -
          infShearStrain1 R V p * kCirc R p)) 0 := by
  have h := hcurv p hp
  have hRp2 : ContDiffAt ℝ 2 R p := ((hR p hp).contDiffAt (hU.mem_nhds hp)).of_le (by norm_num)
  have hVp := ((hV p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
  refine (hasDerivAt_secondFundFormMat_raw hU hp hR hcurv hV 1 0).congr_deriv ?_
  have hevR0 : (fun q ↦ paramTangent R q 0) =ᶠ[𝓝 p] fun q ↦ scaleFactor1 R q • unitTangent1 R q :=
    (eventually_normalCross_ne_zero hRp2 h.1).mono fun _ ↦ paramTangent_zero_eq_scaleFactor1_smul
  have hR10 : paramSecondDeriv R p 1 0 =
      Curvilinear.partialDeriv 1 (scaleFactor1 R) p • unitTangent1 R p +
        scaleFactor1 R p • (qCoeff R p • unitTangent2 R p) := by
    rw [← vecPartialDeriv_paramTangent, vecPartialDeriv_congr_eventuallyEq hevR0 1,
      vecPartialDeriv_smul (differentiableAt_scaleFactor1 hRp2 h.1)
        (differentiableAt_unitTangent1 hRp2 h.1) 1, vecPartialDeriv_unitTangent1_1 hRp2 h]
  rw [inner_paramSecondDeriv_V_unitNormal_0 hU hp hR hcurv hV 1,
    vecPartialDeriv_unitNormal_1 hRp2 h, paramTangent_variation_eq_0 hU hp hRp2 hcurv hVp, hR10]
  simp only [inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, inner_self_unitTangent1 h.1, inner_self_unitTangent2 h.1,
    inner_unitTangent1_unitTangent2 h, inner_unitTangent2_unitTangent1 h,
    inner_unitNormal_unitTangent2]; ring

private lemma symm_secondFundFormMat_variation_01_10 {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    scaleFactor2 R p *
        (-(Curvilinear.partialDeriv 0 (infRotStrain2 R V) p - pCoeff R p * infRotStrain1 R V p) -
          infShearStrain2 R V p * hCirc R p) =
      scaleFactor1 R p *
        (-(Curvilinear.partialDeriv 1 (infRotStrain1 R V) p - qCoeff R p * infRotStrain2 R V p) -
          infShearStrain1 R V p * kCirc R p) :=
  (hasDerivAt_secondFundFormMat_variation_01 hU hp hR hcurv hV).unique
    (by
      have hRp2 : ContDiffAt ℝ 2 R p := ((hR p hp).contDiffAt (hU.mem_nhds hp)).of_le (by norm_num)
      have hVp2 := (hV p hp).contDiffAt (hU.mem_nhds hp)
      have hfn : (fun t : ℝ ↦ secondFundFormMat (fun q ↦ R q + t • V q) p 0 1) =
          fun t : ℝ ↦ secondFundFormMat (fun q ↦ R q + t • V q) p 1 0 :=
        funext fun t ↦ ((secondFundFormMat_isSymm (hRp2.add (hVp2.const_smul t))).apply 0 1).symm
      rw [hfn]; exact hasDerivAt_secondFundFormMat_variation_10 hU hp hR hcurv hV)

private lemma hasDerivAt_neg_weingartenMatrix_full {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    let d00 := -(Curvilinear.partialDeriv 0 (infRotStrain1 R V) p +
          pCoeff R p * infRotStrain2 R V p) / scaleFactor1 R p -
        infNormalStrain1 R V p * principalCurvature1 R p
    let d11 := -(Curvilinear.partialDeriv 1 (infRotStrain2 R V) p +
          qCoeff R p * infRotStrain1 R V p) / scaleFactor2 R p -
        infNormalStrain2 R V p * principalCurvature2 R p
    let d01 := (scaleFactor1 R p ^ 2)⁻¹ *
        (scaleFactor2 R p * (-(Curvilinear.partialDeriv 0 (infRotStrain2 R V) p -
              pCoeff R p * infRotStrain1 R V p) - infShearStrain2 R V p * hCirc R p) -
          scaleFactor1 R p * scaleFactor2 R p *
            (infShearStrain1 R V p + infShearStrain2 R V p) * principalCurvature2 R p)
    let d10 := (scaleFactor2 R p ^ 2)⁻¹ *
        (scaleFactor1 R p * (-(Curvilinear.partialDeriv 1 (infRotStrain1 R V) p -
              qCoeff R p * infRotStrain2 R V p) - infShearStrain1 R V p * kCirc R p) -
          scaleFactor1 R p * scaleFactor2 R p *
            (infShearStrain1 R V p + infShearStrain2 R V p) * principalCurvature1 R p)
    HasDerivAt (fun t : ℝ ↦ -weingartenMatrix (fun q ↦ R q + t • V q) p)
      (Matrix.of ![![d00, d01], ![d10, d11]]) 0 := by
  intro d00 d11 d01 d10
  have h := hcurv p hp
  have hRp2 : ContDiffAt ℝ 2 R p := ((hR p hp).contDiffAt (hU.mem_nhds hp)).of_le (by norm_num)
  have hA1 := h.scaleFactor1_pos.ne'; have hA2 := h.scaleFactor2_pos.ne'
  let I' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of
    ![![2 * scaleFactor1 R p ^ 2 * infNormalStrain1 R V p,
        scaleFactor1 R p * scaleFactor2 R p * (infShearStrain1 R V p + infShearStrain2 R V p)],
      ![scaleFactor1 R p * scaleFactor2 R p * (infShearStrain1 R V p + infShearStrain2 R V p),
        2 * scaleFactor2 R p ^ 2 * infNormalStrain2 R V p]]
  have hI : HasDerivAt (fun t : ℝ ↦ firstFundForm (fun q ↦ R q + t • V q) p) I' 0 := by
    rw [hasDerivAt_matrix_iff_entrywise]; intro i j; fin_cases i <;> fin_cases j
    · exact hasDerivAt_firstFundForm_variation_0 hU hp hR hcurv hV
    · exact hasDerivAt_firstFundForm_variation_01 hU hp hR hcurv hV
    · have hfn : (fun t : ℝ ↦ firstFundForm (fun q ↦ R q + t • V q) p 1 0) =
          fun t : ℝ ↦ firstFundForm (fun q ↦ R q + t • V q) p 0 1 :=
        funext fun _ ↦ (firstFundForm_isSymm _ p).apply 0 1
      change HasDerivAt (fun t : ℝ ↦ firstFundForm (fun q ↦ R q + t • V q) p 1 0) _ 0
      rw [hfn]; exact hasDerivAt_firstFundForm_variation_01 hU hp hR hcurv hV
    · exact hasDerivAt_firstFundForm_variation_1 hU hp hR hcurv hV
  let II' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of
    ![![scaleFactor1 R p * (-(Curvilinear.partialDeriv 0 (infRotStrain1 R V) p +
            pCoeff R p * infRotStrain2 R V p) +
          infNormalStrain1 R V p * principalCurvature1 R p * scaleFactor1 R p),
        scaleFactor2 R p * (-(Curvilinear.partialDeriv 0 (infRotStrain2 R V) p -
            pCoeff R p * infRotStrain1 R V p) - infShearStrain2 R V p * hCirc R p)],
      ![scaleFactor1 R p * (-(Curvilinear.partialDeriv 1 (infRotStrain1 R V) p -
            qCoeff R p * infRotStrain2 R V p) - infShearStrain1 R V p * kCirc R p),
        scaleFactor2 R p * (-(Curvilinear.partialDeriv 1 (infRotStrain2 R V) p +
            qCoeff R p * infRotStrain1 R V p) +
          infNormalStrain2 R V p * principalCurvature2 R p * scaleFactor2 R p)]]
  have hII : HasDerivAt (fun t : ℝ ↦ secondFundFormMat (fun q ↦ R q + t • V q) p) II' 0 := by
    rw [hasDerivAt_matrix_iff_entrywise]; intro i j; fin_cases i <;> fin_cases j
    · exact hasDerivAt_secondFundFormMat_variation_0 hU hp hR hcurv hV
    · exact hasDerivAt_secondFundFormMat_variation_01 hU hp hR hcurv hV
    · exact hasDerivAt_secondFundFormMat_variation_10 hU hp hR hcurv hV
    · exact hasDerivAt_secondFundFormMat_variation_1 hU hp hR hcurv hV
  have hI0 : firstFundForm (fun q ↦ R q + (0 : ℝ) • V q) p = firstFundForm R p := by
    simp [zero_smul]
  have hII0 : secondFundFormMat (fun q ↦ R q + (0 : ℝ) • V q) p = secondFundFormMat R p := by
    simp [zero_smul]
  have hmul := (hasDerivAt_matrix_inv hI
    (by rw [hI0]; exact (isUnit_firstFundForm_det_iff R p).mpr h.1)).mul hII
  have hfn : ((fun t : ℝ ↦ (firstFundForm (fun q ↦ R q + t • V q) p)⁻¹) *
        fun t : ℝ ↦ secondFundFormMat (fun q ↦ R q + t • V q) p) =
      fun t : ℝ ↦ -weingartenMatrix (fun q ↦ R q + t • V q) p := by
    funext t; change (firstFundForm (fun q ↦ R q + t • V q) p)⁻¹ *
      secondFundFormMat (fun q ↦ R q + t • V q) p = _
    rw [weingartenMatrix_def, Matrix.neg_mul, neg_neg]
  rw [hfn] at hmul
  refine hmul.congr_deriv ?_
  have hIinv : (firstFundForm R p)⁻¹ =
      Matrix.diagonal ![(scaleFactor1 R p ^ 2)⁻¹, (scaleFactor2 R p ^ 2)⁻¹] := by
    refine Matrix.inv_eq_left_inv ?_; rw [firstFundForm_eq_diagonal h]
    ext i j; fin_cases i <;> fin_cases j <;> simp [scaleFactor1_def, scaleFactor2_def] <;>
      field_simp [show ‖paramTangent R p 0‖ ≠ 0 from hA1, show ‖paramTangent R p 1‖ ≠ 0 from hA2]
  have hS0 : (firstFundForm R p)⁻¹ * secondFundFormMat R p =
      Matrix.diagonal ![principalCurvature1 R p, principalCurvature2 R p] := by
    have hw := congrArg Neg.neg (weingartenMatrix_eq_diagonal hRp2 h)
    rw [weingartenMatrix_def, Matrix.neg_mul, neg_neg] at hw
    rw [hw]; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hI0, hII0, Matrix.mul_assoc, hS0, hIinv]
  ext i j; fin_cases i <;> fin_cases j
  · simp [I', II', d00, Matrix.mul_apply, Matrix.diagonal_apply, scaleFactor1_def]
    field_simp [show ‖paramTangent R p 0‖ ≠ 0 from hA1]; ring
  · simp [I', II', d01, Matrix.mul_apply, Matrix.diagonal_apply]; ring
  · simp [I', II', d10, Matrix.mul_apply, Matrix.diagonal_apply]; ring
  · simp [I', II', d11, Matrix.mul_apply, Matrix.diagonal_apply, scaleFactor2_def]
    field_simp [show ‖paramTangent R p 1‖ ≠ 0 from hA2]; ring

private lemma vecPartialDeriv_unitNormal_eq_sum_weingarten {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (i : Fin 2) :
    vecPartialDeriv i (unitNormal σ) p =
      weingartenMatrix σ p 0 i • paramTangent σ p 0 +
        weingartenMatrix σ p 1 i • paramTangent σ p 1 := by
  let w := weingartenMatrix σ p 0 i • paramTangent σ p 0 +
    weingartenMatrix σ p 1 i • paramTangent σ p 1
  let d := vecPartialDeriv i (unitNormal σ) p - w
  have hd_N : inner ℝ (unitNormal σ p) d = 0 := by
    have hev : (fun q ↦ inner ℝ (unitNormal σ q) (unitNormal σ q)) =ᶠ[𝓝 p] fun _ ↦ (1 : ℝ) :=
      (eventually_normalCross_ne_zero hσ hnc).mono fun _ hq ↦ inner_self_unitNormal_of_ne_zero hq
    have h0 : Curvilinear.partialDeriv i (fun q ↦ inner ℝ (unitNormal σ q) (unitNormal σ q)) p =
        0 := by
      rw [Curvilinear.partialDeriv_congr_eventuallyEq hev i, Curvilinear.partialDeriv_const]
    rw [partialDeriv_inner (differentiableAt_unitNormal hσ hnc)
        (differentiableAt_unitNormal hσ hnc) i] at h0
    have hc := real_inner_comm (vecPartialDeriv i (unitNormal σ) p) (unitNormal σ p)
    have hN_d : inner ℝ (unitNormal σ p) (vecPartialDeriv i (unitNormal σ) p) = 0 := by linarith
    simp only [d, w, inner_sub_right, inner_add_right, real_inner_smul_right,
      inner_unitNormal_paramTangent, mul_zero, add_zero, hN_d, sub_self]
  have hd_tang : ∀ m : Fin 2, inner ℝ (paramTangent σ p m) d = 0 := by
    intro m
    have h0 : Curvilinear.partialDeriv i (fun q ↦ inner ℝ (paramTangent σ q m) (unitNormal σ q))
        p = 0 := by
      have hev : (fun q ↦ inner ℝ (paramTangent σ q m) (unitNormal σ q)) = fun _ ↦ (0 : ℝ) :=
        funext fun q ↦ inner_paramTangent_unitNormal σ q m
      rw [hev, Curvilinear.partialDeriv_const]
    rw [partialDeriv_inner ((contDiffAt_paramTangent (m := 1) hσ m).differentiableAt (by norm_num))
        (differentiableAt_unitNormal hσ hnc) i, vecPartialDeriv_paramTangent,
      ← secondFundFormMat_apply] at h0
    have hII_symm := (secondFundFormMat_isSymm hσ).apply m i
    have hIw : firstFundForm σ p * weingartenMatrix σ p = -secondFundFormMat σ p := by
      rw [weingartenMatrix_def, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.mul_nonsing_inv_cancel_left _ _ ((isUnit_firstFundForm_det_iff σ p).mpr hnc)]
    have hIw_entry := congrFun (congrFun hIw m) i
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, firstFundForm_apply,
      firstFundForm_apply] at hIw_entry
    simp only [d, w, inner_sub_right, inner_add_right, real_inner_smul_right]; linarith
  have hd_orth : d ∈ (fderiv ℝ σ p).rangeᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
    rw [ContinuousLinearMap.coe_coe, fderiv_apply_fin_two, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hd_tang 0, hd_tang 1]; simp
  have hd_eq := eq_smul_unitNormal_of_mem_orthogonal hnc hd_orth
  rw [hd_N, zero_smul] at hd_eq; exact sub_eq_zero.mp hd_eq

/-- Mixed variation and `α`-partial derivative of the deformed unit normal on a curvature-line
domain:
`d/dt|_{t=0} ∂₀ N_{R + t V}(p) = (∂₀ ϑ̄ + p ψ̄) e₁ + (∂₀ ψ̄ - p ϑ̄) e₂ - (ϑ̄ H_∘) N`. -/
theorem hasDerivAt_vecPartialDeriv_unitNormal_variation_0 {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt (fun t : ℝ ↦ vecPartialDeriv 0 (unitNormal (fun q ↦ R q + t • V q)) p)
      ((Curvilinear.partialDeriv 0 (infRotStrain1 R V) p + pCoeff R p * infRotStrain2 R V p) •
          unitTangent1 R p +
        (Curvilinear.partialDeriv 0 (infRotStrain2 R V) p - pCoeff R p * infRotStrain1 R V p) •
          unitTangent2 R p -
        (infRotStrain1 R V p * hCirc R p) • unitNormal R p) 0 := by
  have h := hcurv p hp
  have hRp2 : ContDiffAt ℝ 2 R p := ((hR p hp).contDiffAt (hU.mem_nhds hp)).of_le (by norm_num)
  have hVp2 := (hV p hp).contDiffAt (hU.mem_nhds hp)
  have hVp := hVp2.differentiableAt (by norm_num)
  have hnc0 : normalCross (fun q ↦ R q + (0 : ℝ) • V q) p ≠ 0 := by
    have : (fun q ↦ R q + (0 : ℝ) • V q) = R := funext fun q ↦ by simp
    rw [this]; exact h.1
  have hev_eq : (fun t : ℝ ↦ vecPartialDeriv 0 (unitNormal (fun q ↦ R q + t • V q)) p) =ᶠ[𝓝 0]
      fun t : ℝ ↦ -((-weingartenMatrix (fun q ↦ R q + t • V q) p 0 0) •
          paramTangent (fun q ↦ R q + t • V q) p 0 +
        (-weingartenMatrix (fun q ↦ R q + t • V q) p 1 0) •
          paramTangent (fun q ↦ R q + t • V q) p 1) :=
    ((hasDerivAt_normalCross_variation_aux hU hp hRp2 hcurv hVp).continuousAt.eventually_ne
      hnc0).mono fun t ht ↦ by
        change vecPartialDeriv 0 (unitNormal (fun q ↦ R q + t • V q)) p = _
        rw [vecPartialDeriv_unitNormal_eq_sum_weingarten (hRp2.add (hVp2.const_smul t)) ht 0]
        simp only [neg_smul, neg_add_rev, neg_neg, add_comm]
  have hW := hasDerivAt_matrix_iff_entrywise.mp
    (hasDerivAt_neg_weingartenMatrix_full hU hp hR hcurv hV)
  have hd0 := hasDerivAt_deform_paramTangent (hRp2.differentiableAt (by norm_num)) hVp 0
  have hd1 := hasDerivAt_deform_paramTangent (hRp2.differentiableAt (by norm_num)) hVp 1
  refine (((((hW 0 0).smul hd0).add ((hW 1 0).smul hd1)).neg).congr_of_eventuallyEq
    hev_eq).congr_deriv ?_
  have hA1 := h.scaleFactor1_pos.ne'; have hA2 := h.scaleFactor2_pos.ne'
  rw [paramTangent_variation_eq_0 hU hp hRp2 hcurv hVp,
    paramTangent_variation_eq_1 hU hp hRp2 hcurv hVp]
  have heq0 : (fun q ↦ R q + (0 : ℝ) • V q) = R := by funext q; simp
  rw [heq0, weingartenMatrix_eq_diagonal hRp2 h, paramTangent_zero_eq_scaleFactor1_smul h.1,
    paramTangent_one_eq_scaleFactor2_smul h.1]
  simp only [Matrix.neg_apply, Matrix.diagonal_apply_eq, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, neg_neg]
  have hdiag10 : Matrix.diagonal ![-principalCurvature1 R p, -principalCurvature2 R p] 1 0 = 0 := by
    simp
  rw [hdiag10, ← symm_secondFundFormMat_variation_01_10 hU hp hR hcurv hV,
    hCirc_eq_neg_principalCurvature1_mul h.1]
  have hc_e1 : -((-(Curvilinear.partialDeriv 0 (infRotStrain1 R V) p +
        pCoeff R p * infRotStrain2 R V p) / scaleFactor1 R p -
      infNormalStrain1 R V p * principalCurvature1 R p) * scaleFactor1 R p +
      principalCurvature1 R p * (scaleFactor1 R p * infNormalStrain1 R V p)) =
      Curvilinear.partialDeriv 0 (infRotStrain1 R V) p + pCoeff R p * infRotStrain2 R V p := by
    field_simp [hA1]; ring
  have hc_e2 : -((scaleFactor2 R p ^ 2)⁻¹ *
      (scaleFactor2 R p *
        (-(Curvilinear.partialDeriv 0 (infRotStrain2 R V) p - pCoeff R p * infRotStrain1 R V p) -
          infShearStrain2 R V p * (-principalCurvature1 R p * scaleFactor1 R p)) -
        scaleFactor1 R p * scaleFactor2 R p *
          (infShearStrain1 R V p + infShearStrain2 R V p) * principalCurvature1 R p) *
      scaleFactor2 R p +
      principalCurvature1 R p * (scaleFactor1 R p * infShearStrain1 R V p)) =
      Curvilinear.partialDeriv 0 (infRotStrain2 R V) p - pCoeff R p * infRotStrain1 R V p := by
    field_simp [hA2]; ring
  have hc_N : -(principalCurvature1 R p * (scaleFactor1 R p * (-infRotStrain1 R V p))) =
      -(infRotStrain1 R V p * (-principalCurvature1 R p * scaleFactor1 R p)) := by ring
  ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    neg_zero, zero_mul]
  linear_combination (unitTangent1 R p k) * hc_e1 + (unitTangent2 R p k) * hc_e2 +
    (unitNormal R p k) * hc_N

/-- Mixed variation and `β`-partial derivative of the deformed unit normal on a curvature-line
domain:
`d/dt|_{t=0} ∂₁ N_{R + t V}(p) = (∂₁ ϑ̄ - q ψ̄) e₁ + (∂₁ ψ̄ + q ϑ̄) e₂ - (ψ̄ K_∘) N`. -/
theorem hasDerivAt_vecPartialDeriv_unitNormal_variation_1 {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt (fun t : ℝ ↦ vecPartialDeriv 1 (unitNormal (fun q ↦ R q + t • V q)) p)
      ((Curvilinear.partialDeriv 1 (infRotStrain1 R V) p - qCoeff R p * infRotStrain2 R V p) •
          unitTangent1 R p +
        (Curvilinear.partialDeriv 1 (infRotStrain2 R V) p + qCoeff R p * infRotStrain1 R V p) •
          unitTangent2 R p -
        (infRotStrain2 R V p * kCirc R p) • unitNormal R p) 0 := by
  have h := hcurv p hp
  have hRp2 : ContDiffAt ℝ 2 R p := ((hR p hp).contDiffAt (hU.mem_nhds hp)).of_le (by norm_num)
  have hVp2 := (hV p hp).contDiffAt (hU.mem_nhds hp)
  have hVp := hVp2.differentiableAt (by norm_num)
  have hnc0 : normalCross (fun q ↦ R q + (0 : ℝ) • V q) p ≠ 0 := by
    have : (fun q ↦ R q + (0 : ℝ) • V q) = R := funext fun q ↦ by simp
    rw [this]; exact h.1
  have hev_eq : (fun t : ℝ ↦ vecPartialDeriv 1 (unitNormal (fun q ↦ R q + t • V q)) p) =ᶠ[𝓝 0]
      fun t : ℝ ↦ -((-weingartenMatrix (fun q ↦ R q + t • V q) p 0 1) •
          paramTangent (fun q ↦ R q + t • V q) p 0 +
        (-weingartenMatrix (fun q ↦ R q + t • V q) p 1 1) •
          paramTangent (fun q ↦ R q + t • V q) p 1) :=
    ((hasDerivAt_normalCross_variation_aux hU hp hRp2 hcurv hVp).continuousAt.eventually_ne
      hnc0).mono fun t ht ↦ by
        change vecPartialDeriv 1 (unitNormal (fun q ↦ R q + t • V q)) p = _
        rw [vecPartialDeriv_unitNormal_eq_sum_weingarten (hRp2.add (hVp2.const_smul t)) ht 1]
        simp only [neg_smul, neg_add_rev, neg_neg, add_comm]
  have hW := hasDerivAt_matrix_iff_entrywise.mp
    (hasDerivAt_neg_weingartenMatrix_full hU hp hR hcurv hV)
  have hd0 := hasDerivAt_deform_paramTangent (hRp2.differentiableAt (by norm_num)) hVp 0
  have hd1 := hasDerivAt_deform_paramTangent (hRp2.differentiableAt (by norm_num)) hVp 1
  refine (((((hW 0 1).smul hd0).add ((hW 1 1).smul hd1)).neg).congr_of_eventuallyEq
    hev_eq).congr_deriv ?_
  have hA1 := h.scaleFactor1_pos.ne'; have hA2 := h.scaleFactor2_pos.ne'
  rw [paramTangent_variation_eq_0 hU hp hRp2 hcurv hVp,
    paramTangent_variation_eq_1 hU hp hRp2 hcurv hVp]
  have heq0 : (fun q ↦ R q + (0 : ℝ) • V q) = R := by funext q; simp
  rw [heq0, weingartenMatrix_eq_diagonal hRp2 h, paramTangent_zero_eq_scaleFactor1_smul h.1,
    paramTangent_one_eq_scaleFactor2_smul h.1]
  simp only [Matrix.neg_apply, Matrix.diagonal_apply_eq, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, neg_neg]
  have hdiag01 : Matrix.diagonal ![-principalCurvature1 R p, -principalCurvature2 R p] 0 1 = 0 := by
    simp
  rw [hdiag01, symm_secondFundFormMat_variation_01_10 hU hp hR hcurv hV,
    kCirc_eq_neg_principalCurvature2_mul h.1]
  have hc_e1 : -((scaleFactor1 R p ^ 2)⁻¹ *
      (scaleFactor1 R p *
        (-(Curvilinear.partialDeriv 1 (infRotStrain1 R V) p - qCoeff R p * infRotStrain2 R V p) -
          infShearStrain1 R V p * (-principalCurvature2 R p * scaleFactor2 R p)) -
        scaleFactor1 R p * scaleFactor2 R p *
          (infShearStrain1 R V p + infShearStrain2 R V p) * principalCurvature2 R p) *
      scaleFactor1 R p +
      principalCurvature2 R p * (scaleFactor2 R p * infShearStrain2 R V p)) =
      Curvilinear.partialDeriv 1 (infRotStrain1 R V) p - qCoeff R p * infRotStrain2 R V p := by
    field_simp [hA1]; ring
  have hc_e2 : -((-(Curvilinear.partialDeriv 1 (infRotStrain2 R V) p +
        qCoeff R p * infRotStrain1 R V p) / scaleFactor2 R p -
      infNormalStrain2 R V p * principalCurvature2 R p) * scaleFactor2 R p +
      principalCurvature2 R p * (scaleFactor2 R p * infNormalStrain2 R V p)) =
      Curvilinear.partialDeriv 1 (infRotStrain2 R V) p + qCoeff R p * infRotStrain1 R V p := by
    field_simp [hA2]; ring
  have hc_N : -(principalCurvature2 R p * (scaleFactor2 R p * (-infRotStrain2 R V p))) =
      -(infRotStrain2 R V p * (-principalCurvature2 R p * scaleFactor2 R p)) := by ring
  ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    neg_zero, zero_mul, zero_add]
  linear_combination (unitTangent1 R p k) * hc_e1 + (unitTangent2 R p k) * hc_e2 +
    (unitNormal R p k) * hc_N

/-- Unconditional first variation of the `(0, 0)` shape-operator entry `-W_{00}(R + t V)(p)` on a
curvature-line domain (valid at both non-umbilic and umbilic points). -/
theorem hasDerivAt_neg_weingartenMatrix_0 {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt (fun t : ℝ ↦ -weingartenMatrix (fun q ↦ R q + t • V q) p 0 0)
      (-(Curvilinear.partialDeriv 0 (infRotStrain1 R V) p + pCoeff R p * infRotStrain2 R V p) /
          scaleFactor1 R p -
        infNormalStrain1 R V p * principalCurvature1 R p) 0 :=
  (hasDerivAt_matrix_iff_entrywise.mp
    (hasDerivAt_neg_weingartenMatrix_full hU hp hR hcurv hV)) 0 0

/-- Unconditional first variation of the `(1, 1)` shape-operator entry `-W_{11}(R + t V)(p)` on a
curvature-line domain (valid at both non-umbilic and umbilic points). -/
theorem hasDerivAt_neg_weingartenMatrix_1 {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt (fun t : ℝ ↦ -weingartenMatrix (fun q ↦ R q + t • V q) p 1 1)
      (-(Curvilinear.partialDeriv 1 (infRotStrain2 R V) p + qCoeff R p * infRotStrain1 R V p) /
          scaleFactor2 R p -
        infNormalStrain2 R V p * principalCurvature2 R p) 0 :=
  (hasDerivAt_matrix_iff_entrywise.mp
    (hasDerivAt_neg_weingartenMatrix_full hU hp hR hcurv hV)) 1 1

/-- Unconditional first variation of the first coordinate normal curvature
`II_{00}(R + t V)(p) / I_{00}(R + t V)(p)` on a curvature-line domain. -/
theorem hasDerivAt_coordNormalCurvature_0 {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt
      (fun t : ℝ ↦ secondFundFormMat (fun q ↦ R q + t • V q) p 0 0 /
        firstFundForm (fun q ↦ R q + t • V q) p 0 0)
      (-(Curvilinear.partialDeriv 0 (infRotStrain1 R V) p + pCoeff R p * infRotStrain2 R V p) /
          scaleFactor1 R p -
        infNormalStrain1 R V p * principalCurvature1 R p) 0 := by
  have h := hcurv p hp; have hA1 := h.scaleFactor1_pos.ne'
  have hRp2 : ContDiffAt ℝ 2 R p := ((hR p hp).contDiffAt (hU.mem_nhds hp)).of_le (by norm_num)
  have hI0 : firstFundForm (fun q ↦ R q + (0 : ℝ) • V q) p 0 0 = scaleFactor1 R p ^ 2 := by
    simp [zero_smul]
  have hII0 : secondFundFormMat (fun q ↦ R q + (0 : ℝ) • V q) p 0 0 =
      principalCurvature1 R p * scaleFactor1 R p ^ 2 := by
    simpa [zero_smul] using secondFundFormMat_zero_zero hRp2 h.1
  refine ((hasDerivAt_secondFundFormMat_variation_0 hU hp hR hcurv hV).div
    (hasDerivAt_firstFundForm_variation_0 hU hp hR hcurv hV)
    (by rw [hI0]; exact pow_ne_zero 2 hA1)).congr_deriv ?_
  rw [hI0, hII0]; field_simp [hA1]; ring

/-- Unconditional first variation of the second coordinate normal curvature
`II_{11}(R + t V)(p) / I_{11}(R + t V)(p)` on a curvature-line domain. -/
theorem hasDerivAt_coordNormalCurvature_1 {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt
      (fun t : ℝ ↦ secondFundFormMat (fun q ↦ R q + t • V q) p 1 1 /
        firstFundForm (fun q ↦ R q + t • V q) p 1 1)
      (-(Curvilinear.partialDeriv 1 (infRotStrain2 R V) p + qCoeff R p * infRotStrain1 R V p) /
          scaleFactor2 R p -
        infNormalStrain2 R V p * principalCurvature2 R p) 0 := by
  have h := hcurv p hp; have hA2 := h.scaleFactor2_pos.ne'
  have hRp2 : ContDiffAt ℝ 2 R p := ((hR p hp).contDiffAt (hU.mem_nhds hp)).of_le (by norm_num)
  have hI1 : firstFundForm (fun q ↦ R q + (0 : ℝ) • V q) p 1 1 = scaleFactor2 R p ^ 2 := by
    simp [zero_smul]
  have hII1 : secondFundFormMat (fun q ↦ R q + (0 : ℝ) • V q) p 1 1 =
      principalCurvature2 R p * scaleFactor2 R p ^ 2 := by
    simpa [zero_smul] using secondFundFormMat_one_one hRp2 h.1
  refine ((hasDerivAt_secondFundFormMat_variation_1 hU hp hR hcurv hV).div
    (hasDerivAt_firstFundForm_variation_1 hU hp hR hcurv hV)
    (by rw [hI1]; exact pow_ne_zero 2 hA2)).congr_deriv ?_
  rw [hI1, hII1]; field_simp [hA2]; ring

/-- Unconditional first variation of the Gaussian curvature on a curvature-line domain:
`d/dt|_{t=0} K(R + t V)(p) = δκ₁(p) κ₂(p) + κ₁(p) δκ₂(p)`. -/
theorem hasDerivAt_gaussCurvature_variation {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt (fun t : ℝ ↦ gaussCurvature (fun q ↦ R q + t • V q) p)
      ((-(Curvilinear.partialDeriv 0 (infRotStrain1 R V) p + pCoeff R p * infRotStrain2 R V p) /
            scaleFactor1 R p -
          infNormalStrain1 R V p * principalCurvature1 R p) * principalCurvature2 R p +
        principalCurvature1 R p *
          (-(Curvilinear.partialDeriv 1 (infRotStrain2 R V) p + qCoeff R p * infRotStrain1 R V p) /
              scaleFactor2 R p -
            infNormalStrain2 R V p * principalCurvature2 R p)) 0 := by
  have h := hcurv p hp
  have hRp2 : ContDiffAt ℝ 2 R p := ((hR p hp).contDiffAt (hU.mem_nhds hp)).of_le (by norm_num)
  have hW := hasDerivAt_matrix_iff_entrywise.mp
    (hasDerivAt_neg_weingartenMatrix_full hU hp hR hcurv hV)
  have hfn : (fun t : ℝ ↦ gaussCurvature (fun q ↦ R q + t • V q) p) =
      fun t : ℝ ↦ (-weingartenMatrix (fun q ↦ R q + t • V q) p) 0 0 *
          (-weingartenMatrix (fun q ↦ R q + t • V q) p) 1 1 -
        (-weingartenMatrix (fun q ↦ R q + t • V q) p) 0 1 *
          (-weingartenMatrix (fun q ↦ R q + t • V q) p) 1 0 := by
    funext t; rw [gaussCurvature_def, Matrix.det_fin_two]; simp
  rw [hfn]
  refine (((hW 0 0).mul (hW 1 1)).sub ((hW 0 1).mul (hW 1 0))).congr_deriv ?_
  have hW0 : weingartenMatrix (fun q ↦ R q + (0 : ℝ) • V q) p =
      Matrix.diagonal ![-principalCurvature1 R p, -principalCurvature2 R p] := by
    simpa [zero_smul] using weingartenMatrix_eq_diagonal hRp2 h
  simp only [Matrix.neg_apply, hW0, Matrix.diagonal_apply, ↓reduceIte, Fin.isValue,
    zero_ne_one, one_ne_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    neg_neg, neg_zero]; ring

end DeformedVariations

/-! ### Principal curvature eigenvalues and non-umbilic first variations -/

section PrincipalCurvatureEigenvalues

/-- Maximum shape-operator eigenvalue `H + √(max 0 (H² - K))` of a parametrized surface `σ` at `p`.
When `normalCross σ p = 0`, it vanishes by convention. -/
def maxPrincipalCurvature (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  meanCurvature σ p + √(max 0 (meanCurvature σ p ^ 2 - gaussCurvature σ p))

/-- Defining formula for `Papers.arxiv_2401_07486.maxPrincipalCurvature`. -/
theorem maxPrincipalCurvature_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    maxPrincipalCurvature σ p =
      meanCurvature σ p + √(max 0 (meanCurvature σ p ^ 2 - gaussCurvature σ p)) := rfl

/-- Minimum shape-operator eigenvalue `H - √(max 0 (H² - K))` of a parametrized surface `σ` at `p`.
When `normalCross σ p = 0`, it vanishes by convention. -/
def minPrincipalCurvature (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  meanCurvature σ p - √(max 0 (meanCurvature σ p ^ 2 - gaussCurvature σ p))

/-- Defining formula for `Papers.arxiv_2401_07486.minPrincipalCurvature`. -/
theorem minPrincipalCurvature_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    minPrincipalCurvature σ p =
      meanCurvature σ p - √(max 0 (meanCurvature σ p ^ 2 - gaussCurvature σ p)) := rfl

@[simp]
theorem maxPrincipalCurvature_of_normalCross_eq_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (h : normalCross σ p = 0) : maxPrincipalCurvature σ p = 0 := by
  simp [maxPrincipalCurvature_def, meanCurvature_of_normalCross_eq_zero h,
    gaussCurvature_of_normalCross_eq_zero h]

@[simp]
theorem minPrincipalCurvature_of_normalCross_eq_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (h : normalCross σ p = 0) : minPrincipalCurvature σ p = 0 := by
  simp [minPrincipalCurvature_def, meanCurvature_of_normalCross_eq_zero h,
    gaussCurvature_of_normalCross_eq_zero h]

/-- Euler's curvature discriminant inequality `0 ≤ H(p)² - K(p)` at any `C²` point of `σ`. -/
theorem meanCurvature_sq_sub_gaussCurvature_nonneg {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) :
    0 ≤ meanCurvature σ p ^ 2 - gaussCurvature σ p := by
  by_cases hnc : normalCross σ p = 0
  · rw [meanCurvature_of_normalCross_eq_zero hnc, gaussCurvature_of_normalCross_eq_zero hnc]
    norm_num
  · let E := firstFundForm σ p 0 0; let F := firstFundForm σ p 0 1
    let G := firstFundForm σ p 1 1
    let e := secondFundFormMat σ p 0 0; let f := secondFundFormMat σ p 0 1
    let g := secondFundFormMat σ p 1 1
    have hI_symm : firstFundForm σ p 1 0 = F := (firstFundForm_isSymm σ p).apply 0 1
    have hII_symm : secondFundFormMat σ p 1 0 = f := (secondFundFormMat_isSymm hσ).apply 0 1
    have hdet_eq : (firstFundForm σ p).det = E * G - F ^ 2 := by
      rw [Matrix.det_fin_two, hI_symm]; ring
    have hII_det : (secondFundFormMat σ p).det = e * g - f ^ 2 := by
      rw [Matrix.det_fin_two, hII_symm]; ring
    have hdet_pos : 0 < E * G - F ^ 2 := by
      rw [← hdet_eq]; exact (firstFundForm_det_pos_iff σ p).mpr hnc
    have hE_pos : 0 < E := by
      change 0 < firstFundForm σ p 0 0
      rw [← scaleFactor1_sq_eq_firstFundForm]; exact pow_pos (scaleFactor1_pos hnc) 2
    have hH : meanCurvature σ p = (e * G - 2 * f * F + g * E) / (2 * (E * G - F ^ 2)) :=
      meanCurvature_eq_div_symm hσ hnc
    have hK : gaussCurvature σ p = (e * g - f ^ 2) / (E * G - F ^ 2) := by
      rw [gaussCurvature_eq_det_div hnc, hII_det, hdet_eq]
    let N : ℝ := (e * G - 2 * f * F + g * E) ^ 2 - 4 * (E * G - F ^ 2) * (e * g - f ^ 2)
    have hId : E ^ 2 * N =
        (E * (e * G - g * E) + 2 * F * (E * f - e * F)) ^ 2 +
          4 * (E * G - F ^ 2) * (E * f - e * F) ^ 2 := by
      dsimp only [N]; ring
    have hN : 0 ≤ N := nonneg_of_mul_nonneg_right (by rw [hId]; positivity) (pow_pos hE_pos 2)
    have hquot : meanCurvature σ p ^ 2 - gaussCurvature σ p = N / (4 * (E * G - F ^ 2) ^ 2) := by
      rw [hH, hK]; dsimp only [N]; field_simp [hdet_pos.ne']; ring
    rw [hquot]; exact div_nonneg hN (by positivity)

/-- Characteristic polynomial formula `det (-W - μ I) = μ² - 2 H μ + K` for the shape
operator `-weingartenMatrix σ p`. -/
theorem det_neg_weingartenMatrix_sub_smul_eq (σ : ℝ² → ℝ³) (p : ℝ²) (μ : ℝ) :
    (-weingartenMatrix σ p - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      μ ^ 2 - 2 * meanCurvature σ p * μ + gaussCurvature σ p := by
  rw [Matrix.det_fin_two, meanCurvature_def, gaussCurvature_def, Matrix.trace_fin_two,
    Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero]; ring

/-- Characteristic-polynomial eigenvalue characterization of `maxPrincipalCurvature` and
`minPrincipalCurvature` at any `C²` point of `σ`. -/
theorem det_neg_weingartenMatrix_sub_smul_eq_zero_iff {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (μ : ℝ) :
    (-weingartenMatrix σ p - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ↔
      μ = maxPrincipalCurvature σ p ∨ μ = minPrincipalCurvature σ p := by
  have hΔ := meanCurvature_sq_sub_gaussCurvature_nonneg hσ
  have hmax : max 0 (meanCurvature σ p ^ 2 - gaussCurvature σ p) =
      meanCurvature σ p ^ 2 - gaussCurvature σ p := max_eq_right hΔ
  have hsq : √(meanCurvature σ p ^ 2 - gaussCurvature σ p) ^ 2 =
      meanCurvature σ p ^ 2 - gaussCurvature σ p := Real.sq_sqrt hΔ
  have hfac : μ ^ 2 - 2 * meanCurvature σ p * μ + gaussCurvature σ p =
      (μ - maxPrincipalCurvature σ p) * (μ - minPrincipalCurvature σ p) := by
    rw [maxPrincipalCurvature_def, minPrincipalCurvature_def, hmax]; linear_combination hsq
  rw [det_neg_weingartenMatrix_sub_smul_eq, hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- First branch-matched principal curvature of `σ` relative to the reference ordering of
`(principalCurvature1 R p, principalCurvature2 R p)`. -/
def principalCurvatureBranch1 (R σ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  if principalCurvature1 R p ≥ principalCurvature2 R p then maxPrincipalCurvature σ p
  else minPrincipalCurvature σ p

/-- Defining formula for `Papers.arxiv_2401_07486.principalCurvatureBranch1`. -/
theorem principalCurvatureBranch1_def (R σ : ℝ² → ℝ³) (p : ℝ²) :
    principalCurvatureBranch1 R σ p =
      if principalCurvature1 R p ≥ principalCurvature2 R p then maxPrincipalCurvature σ p
      else minPrincipalCurvature σ p := rfl

/-- Second branch-matched principal curvature of `σ` relative to the reference ordering of
`(principalCurvature1 R p, principalCurvature2 R p)`. -/
def principalCurvatureBranch2 (R σ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  if principalCurvature1 R p ≥ principalCurvature2 R p then minPrincipalCurvature σ p
  else maxPrincipalCurvature σ p

/-- Defining formula for `Papers.arxiv_2401_07486.principalCurvatureBranch2`. -/
theorem principalCurvatureBranch2_def (R σ : ℝ² → ℝ³) (p : ℝ²) :
    principalCurvatureBranch2 R σ p =
      if principalCurvature1 R p ≥ principalCurvature2 R p then minPrincipalCurvature σ p
      else maxPrincipalCurvature σ p := rfl

private lemma sqrt_discriminant_curvatureLine {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (h : IsCurvatureLineAt R p) :
    √(max 0 (meanCurvature R p ^ 2 - gaussCurvature R p)) =
      |principalCurvature1 R p - principalCurvature2 R p| / 2 := by
  rw [meanCurvature_eq_half_sum_principalCurvatures hR h,
    gaussCurvature_eq_mul_principalCurvatures hR h]
  have hmul : (1 / 2 * (principalCurvature1 R p + principalCurvature2 R p)) ^ 2 -
      principalCurvature1 R p * principalCurvature2 R p =
      ((principalCurvature1 R p - principalCurvature2 R p) / 2) ^ 2 := by ring
  rw [hmul, max_eq_right (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- At a `C²` curvature-line point, `principalCurvatureBranch1 R R p` recovers
`principalCurvature1 R p`. -/
theorem principalCurvatureBranch1_self {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (h : IsCurvatureLineAt R p) :
    principalCurvatureBranch1 R R p = principalCurvature1 R p := by
  rw [principalCurvatureBranch1_def, maxPrincipalCurvature_def, minPrincipalCurvature_def,
    sqrt_discriminant_curvatureLine hR h, meanCurvature_eq_half_sum_principalCurvatures hR h]
  split_ifs with hge
  · rw [abs_of_nonneg (sub_nonneg.mpr hge)]; ring
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hge))]; ring

/-- At a `C²` curvature-line point, `principalCurvatureBranch2 R R p` recovers
`principalCurvature2 R p`. -/
theorem principalCurvatureBranch2_self {R : ℝ² → ℝ³} {p : ℝ²}
    (hR : ContDiffAt ℝ 2 R p) (h : IsCurvatureLineAt R p) :
    principalCurvatureBranch2 R R p = principalCurvature2 R p := by
  rw [principalCurvatureBranch2_def, maxPrincipalCurvature_def, minPrincipalCurvature_def,
    sqrt_discriminant_curvatureLine hR h, meanCurvature_eq_half_sum_principalCurvatures hR h]
  split_ifs with hge
  · rw [abs_of_nonneg (sub_nonneg.mpr hge)]; ring
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hge))]; ring

/-- First variation of `t ↦ H(R + t • V)(p)` written in terms of the diagonal curvature variation
formulas. -/
theorem hasDerivAt_meanCurvature_half_sum {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt (fun t : ℝ ↦ meanCurvature (fun q ↦ R q + t • V q) p)
      ((1 / 2 : ℝ) *
        ((-(Curvilinear.partialDeriv 0 (infRotStrain1 R V) p + pCoeff R p * infRotStrain2 R V p) /
              scaleFactor1 R p -
            infNormalStrain1 R V p * principalCurvature1 R p) +
          (-(Curvilinear.partialDeriv 1 (infRotStrain2 R V) p + qCoeff R p * infRotStrain1 R V p) /
              scaleFactor2 R p -
            infNormalStrain2 R V p * principalCurvature2 R p))) 0 := by
  have hfn : (fun t : ℝ ↦ meanCurvature (fun q ↦ R q + t • V q) p) =
      fun t : ℝ ↦ (1 / 2 : ℝ) *
        (-weingartenMatrix (fun q ↦ R q + t • V q) p 0 0 +
          -weingartenMatrix (fun q ↦ R q + t • V q) p 1 1) := by
    funext t; rw [meanCurvature_def, Matrix.trace_fin_two]; ring
  rw [hfn]
  exact ((hasDerivAt_neg_weingartenMatrix_0 hU hp hR hcurv hV).add
    (hasDerivAt_neg_weingartenMatrix_1 hU hp hR hcurv hV)).const_mul (1 / 2 : ℝ)

private lemma hasDerivAt_sqrt_discriminant_of_ne {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) (hne : principalCurvature1 R p ≠ principalCurvature2 R p) :
    let δκ₁ := -(Curvilinear.partialDeriv 0 (infRotStrain1 R V) p +
          pCoeff R p * infRotStrain2 R V p) / scaleFactor1 R p -
        infNormalStrain1 R V p * principalCurvature1 R p
    let δκ₂ := -(Curvilinear.partialDeriv 1 (infRotStrain2 R V) p +
          qCoeff R p * infRotStrain1 R V p) / scaleFactor2 R p -
        infNormalStrain2 R V p * principalCurvature2 R p
    HasDerivAt
      (fun t : ℝ ↦ √(max 0 (meanCurvature (fun q ↦ R q + t • V q) p ^ 2 -
        gaussCurvature (fun q ↦ R q + t • V q) p)))
      ((if principalCurvature1 R p ≥ principalCurvature2 R p then 1 else -1) *
        ((δκ₁ - δκ₂) / 2)) 0 := by
  intro δκ₁ δκ₂
  have h := hcurv p hp
  have hRp2 : ContDiffAt ℝ 2 R p := ((hR p hp).contDiffAt (hU.mem_nhds hp)).of_le (by norm_num)
  have hVp2 := (hV p hp).contDiffAt (hU.mem_nhds hp)
  have hmax_eq : ∀ t : ℝ,
      max 0 (meanCurvature (fun q ↦ R q + t • V q) p ^ 2 -
          gaussCurvature (fun q ↦ R q + t • V q) p) =
        meanCurvature (fun q ↦ R q + t • V q) p ^ 2 -
          gaussCurvature (fun q ↦ R q + t • V q) p := fun t ↦
    max_eq_right (meanCurvature_sq_sub_gaussCurvature_nonneg (hRp2.add (hVp2.const_smul t)))
  simp_rw [hmax_eq]
  have hH := hasDerivAt_meanCurvature_half_sum hU hp hR hcurv hV
  have hK := hasDerivAt_gaussCurvature_variation hU hp hR hcurv hV
  have hH0 : meanCurvature (fun q ↦ R q + (0 : ℝ) • V q) p =
      (1 / 2 : ℝ) * (principalCurvature1 R p + principalCurvature2 R p) := by
    simpa [zero_smul] using meanCurvature_eq_half_sum_principalCurvatures hRp2 h
  have hK0 : gaussCurvature (fun q ↦ R q + (0 : ℝ) • V q) p =
      principalCurvature1 R p * principalCurvature2 R p := by
    simpa [zero_smul] using gaussCurvature_eq_mul_principalCurvatures hRp2 h
  have hΔ0 : meanCurvature (fun q ↦ R q + (0 : ℝ) • V q) p ^ 2 -
      gaussCurvature (fun q ↦ R q + (0 : ℝ) • V q) p =
      ((principalCurvature1 R p - principalCurvature2 R p) / 2) ^ 2 := by rw [hH0, hK0]; ring
  have hsub_ne := sub_ne_zero.mpr hne
  have hΔ_ne : ((fun t : ℝ ↦ meanCurvature (fun q ↦ R q + t • V q) p) ^ 2 -
      fun t : ℝ ↦ gaussCurvature (fun q ↦ R q + t • V q) p) 0 ≠ 0 := by
    change meanCurvature (fun q ↦ R q + (0 : ℝ) • V q) p ^ 2 -
      gaussCurvature (fun q ↦ R q + (0 : ℝ) • V q) p ≠ 0
    rw [hΔ0]; exact pow_ne_zero 2 (div_ne_zero hsub_ne (by norm_num))
  have hsqrt := (Real.hasDerivAt_sqrt hΔ_ne).comp 0 ((hH.pow 2).sub hK)
  refine hsqrt.congr_deriv ?_
  change 1 / (2 * √(meanCurvature (fun q ↦ R q + (0 : ℝ) • V q) p ^ 2 -
    gaussCurvature (fun q ↦ R q + (0 : ℝ) • V q) p)) * _ = _
  rw [hΔ0, hH0, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  dsimp only [δκ₁, δκ₂]
  split_ifs with hge
  · have hpos := lt_of_le_of_ne (sub_nonneg.mpr hge) hsub_ne.symm
    rw [abs_of_pos hpos]; field_simp [hpos.ne']; ring
  · have hneg := sub_neg.mpr (lt_of_not_ge hge)
    rw [abs_of_neg hneg]; field_simp [hneg.ne]; ring

/-- First variation of the first branch-matched principal curvature eigenvalue at a non-umbilic
point (`principalCurvature1 R p ≠ principalCurvature2 R p`). -/
theorem hasDerivAt_principalCurvatureBranch1 {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) (hne : principalCurvature1 R p ≠ principalCurvature2 R p) :
    HasDerivAt (fun t : ℝ ↦ principalCurvatureBranch1 R (fun q ↦ R q + t • V q) p)
      (-(Curvilinear.partialDeriv 0 (infRotStrain1 R V) p + pCoeff R p * infRotStrain2 R V p) /
          scaleFactor1 R p -
        infNormalStrain1 R V p * principalCurvature1 R p) 0 := by
  have hH := hasDerivAt_meanCurvature_half_sum hU hp hR hcurv hV
  have hS := hasDerivAt_sqrt_discriminant_of_ne hU hp hR hcurv hV hne
  by_cases hge : principalCurvature1 R p ≥ principalCurvature2 R p
  · have hfn : (fun t : ℝ ↦ principalCurvatureBranch1 R (fun q ↦ R q + t • V q) p) =
        fun t : ℝ ↦ maxPrincipalCurvature (fun q ↦ R q + t • V q) p :=
      funext fun t ↦ by simp [principalCurvatureBranch1_def, hge]
    rw [hfn]; exact (hH.add hS).congr_deriv (by simp [hge]; ring)
  · have hfn : (fun t : ℝ ↦ principalCurvatureBranch1 R (fun q ↦ R q + t • V q) p) =
        fun t : ℝ ↦ minPrincipalCurvature (fun q ↦ R q + t • V q) p :=
      funext fun t ↦ by simp [principalCurvatureBranch1_def, hge]
    rw [hfn]; exact (hH.sub hS).congr_deriv (by simp [hge]; ring)

/-- First variation of the second branch-matched principal curvature eigenvalue at a non-umbilic
point (`principalCurvature1 R p ≠ principalCurvature2 R p`). -/
theorem hasDerivAt_principalCurvatureBranch2 {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) (hne : principalCurvature1 R p ≠ principalCurvature2 R p) :
    HasDerivAt (fun t : ℝ ↦ principalCurvatureBranch2 R (fun q ↦ R q + t • V q) p)
      (-(Curvilinear.partialDeriv 1 (infRotStrain2 R V) p + qCoeff R p * infRotStrain1 R V p) /
          scaleFactor2 R p -
        infNormalStrain2 R V p * principalCurvature2 R p) 0 := by
  have hH := hasDerivAt_meanCurvature_half_sum hU hp hR hcurv hV
  have hS := hasDerivAt_sqrt_discriminant_of_ne hU hp hR hcurv hV hne
  by_cases hge : principalCurvature1 R p ≥ principalCurvature2 R p
  · have hfn : (fun t : ℝ ↦ principalCurvatureBranch2 R (fun q ↦ R q + t • V q) p) =
        fun t : ℝ ↦ minPrincipalCurvature (fun q ↦ R q + t • V q) p :=
      funext fun t ↦ by simp [principalCurvatureBranch2_def, hge]
    rw [hfn]; exact (hH.sub hS).congr_deriv (by simp [hge]; ring)
  · have hfn : (fun t : ℝ ↦ principalCurvatureBranch2 R (fun q ↦ R q + t • V q) p) =
        fun t : ℝ ↦ maxPrincipalCurvature (fun q ↦ R q + t • V q) p :=
      funext fun t ↦ by simp [principalCurvatureBranch2_def, hge]
    rw [hfn]; exact (hH.add hS).congr_deriv (by simp [hge]; ring)

private lemma shapeEigenvalue_deriv_eq {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²} {μ : ℝ → ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) (hμ_diff : DifferentiableAt ℝ μ 0)
    (hdet : ∀ᶠ t in 𝓝 (0 : ℝ),
      (-weingartenMatrix (fun q ↦ R q + t • V q) p - μ t • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
        0) :
    let δκ₁ := -(Curvilinear.partialDeriv 0 (infRotStrain1 R V) p +
          pCoeff R p * infRotStrain2 R V p) / scaleFactor1 R p -
        infNormalStrain1 R V p * principalCurvature1 R p
    let δκ₂ := -(Curvilinear.partialDeriv 1 (infRotStrain2 R V) p +
          qCoeff R p * infRotStrain1 R V p) / scaleFactor2 R p -
        infNormalStrain2 R V p * principalCurvature2 R p
    (2 * μ 0 - (principalCurvature1 R p + principalCurvature2 R p)) * deriv μ 0 -
      (δκ₁ + δκ₂) * μ 0 + (δκ₁ * principalCurvature2 R p + principalCurvature1 R p * δκ₂) = 0 := by
  have h := hcurv p hp
  have hRp2 : ContDiffAt ℝ 2 R p := ((hR p hp).contDiffAt (hU.mem_nhds hp)).of_le (by norm_num)
  have hH := hasDerivAt_meanCurvature_half_sum hU hp hR hcurv hV
  have hK := hasDerivAt_gaussCurvature_variation hU hp hR hcurv hV
  have hpoly := ((hμ_diff.hasDerivAt.pow 2).sub ((hH.const_mul 2).mul hμ_diff.hasDerivAt)).add hK
  have hev : (fun t : ℝ ↦ μ t ^ 2 - 2 * meanCurvature (fun q ↦ R q + t • V q) p * μ t +
      gaussCurvature (fun q ↦ R q + t • V q) p) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) :=
    hdet.mono fun t ht ↦ by
      dsimp only; rwa [← det_neg_weingartenMatrix_sub_smul_eq (fun q ↦ R q + t • V q) p (μ t)]
  have hzero := hpoly.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
  have hH0 : meanCurvature (fun q ↦ R q + (0 : ℝ) • V q) p =
      (1 / 2 : ℝ) * (principalCurvature1 R p + principalCurvature2 R p) := by
    simpa [zero_smul] using meanCurvature_eq_half_sum_principalCurvatures hRp2 h
  rw [hH0] at hzero
  have hpow : μ 0 ^ (2 - 1) = μ 0 := by simp
  rw [hpow] at hzero; linear_combination hzero

/-- At a non-umbilic point (`principalCurvature1 R p ≠ principalCurvature2 R p`), any curve
`μ : ℝ → ℝ` differentiable at `0` with `μ 0 = principalCurvature1 R p` tracking a shape-operator
eigenvalue near `0` has derivative equal to the first principal curvature variation formula. -/
theorem hasDerivAt_shapeEigenvalue_of_ne {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²} {μ : ℝ → ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) (hne : principalCurvature1 R p ≠ principalCurvature2 R p)
    (hμ_diff : DifferentiableAt ℝ μ 0) (hμ0 : μ 0 = principalCurvature1 R p)
    (hdet : ∀ᶠ t in 𝓝 (0 : ℝ),
      (-weingartenMatrix (fun q ↦ R q + t • V q) p - μ t • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
        0) :
    HasDerivAt μ
      (-(Curvilinear.partialDeriv 0 (infRotStrain1 R V) p + pCoeff R p * infRotStrain2 R V p) /
          scaleFactor1 R p -
        infNormalStrain1 R V p * principalCurvature1 R p) 0 := by
  have heq := shapeEigenvalue_deriv_eq hU hp hR hcurv hV hμ_diff hdet
  rw [hμ0] at heq
  have hfac : (principalCurvature1 R p - principalCurvature2 R p) *
      (deriv μ 0 -
        (-(Curvilinear.partialDeriv 0 (infRotStrain1 R V) p + pCoeff R p * infRotStrain2 R V p) /
            scaleFactor1 R p -
          infNormalStrain1 R V p * principalCurvature1 R p)) = 0 := by linear_combination heq
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne))) ▸
    hμ_diff.hasDerivAt

/-- At a non-umbilic point (`principalCurvature1 R p ≠ principalCurvature2 R p`), any curve
`μ : ℝ → ℝ` differentiable at `0` with `μ 0 = principalCurvature2 R p` tracking a shape-operator
eigenvalue near `0` has derivative equal to the second principal curvature variation formula. -/
theorem hasDerivAt_shapeEigenvalue2_of_ne {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²} {μ : ℝ → ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) (hne : principalCurvature1 R p ≠ principalCurvature2 R p)
    (hμ_diff : DifferentiableAt ℝ μ 0) (hμ0 : μ 0 = principalCurvature2 R p)
    (hdet : ∀ᶠ t in 𝓝 (0 : ℝ),
      (-weingartenMatrix (fun q ↦ R q + t • V q) p - μ t • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
        0) :
    HasDerivAt μ
      (-(Curvilinear.partialDeriv 1 (infRotStrain2 R V) p + qCoeff R p * infRotStrain1 R V p) /
          scaleFactor2 R p -
        infNormalStrain2 R V p * principalCurvature2 R p) 0 := by
  have heq := shapeEigenvalue_deriv_eq hU hp hR hcurv hV hμ_diff hdet
  rw [hμ0] at heq
  have hfac : (principalCurvature2 R p - principalCurvature1 R p) *
      (deriv μ 0 -
        (-(Curvilinear.partialDeriv 1 (infRotStrain2 R V) p + qCoeff R p * infRotStrain1 R V p) /
            scaleFactor2 R p -
          infNormalStrain2 R V p * principalCurvature2 R p)) = 0 := by linear_combination heq
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne.symm))) ▸
    hμ_diff.hasDerivAt

end PrincipalCurvatureEigenvalues

end Papers.arxiv_2401_07486

end
