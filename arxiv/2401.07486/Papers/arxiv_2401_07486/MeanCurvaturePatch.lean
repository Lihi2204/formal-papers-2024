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

public import Papers.arxiv_2401_07486.PrincipalCurvatureVariation
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Flat-Plane Umbilic Counterexample and Mean Curvature First Variation

An explicit umbilic counterexample (`flatPlaneParam` with `umbilicTwistVariation`) showing that
the eigenvalue form of Lemma 6.1 (Eqs. (44) and (50)) requires the non-umbilic hypothesis
`principalCurvature1 R p ≠ principalCurvature2 R p`, together with the Mainardi–Codazzi
identity Eq. (54) and the unconditional first variation of scalar mean curvature (Lemma 6.3).

## Main declarations

- `Papers.arxiv_2401_07486.umbilicTwistVariation`,
  `Papers.arxiv_2401_07486.contDiff_flatPlaneParam`,
  `Papers.arxiv_2401_07486.contDiff_umbilicTwistVariation`,
  `Papers.arxiv_2401_07486.isCurvatureLineOn_flatPlaneParam`,
  `Papers.arxiv_2401_07486.umbilicTwistVariation_rhs1_zero`,
  `Papers.arxiv_2401_07486.umbilicTwistVariation_rhs2_zero`,
  `Papers.arxiv_2401_07486.maxPrincipalCurvature_flatPlaneParam_umbilicTwistVariation`,
  `Papers.arxiv_2401_07486.minPrincipalCurvature_flatPlaneParam_umbilicTwistVariation`,
  `Papers.arxiv_2401_07486.not_differentiableAt_maxPrincipalCurvature_umbilicTwistVariation`,
  `Papers.arxiv_2401_07486.not_differentiableAt_minPrincipalCurvature_umbilicTwistVariation`,
  `Papers.arxiv_2401_07486.not_exists_hasDerivAt_zero_shapeEigenvalue_umbilicTwistVariation`.
- `Papers.arxiv_2401_07486.curvatureLineGrad_normalComp_eq`,
  `Papers.arxiv_2401_07486.curvatureLineDiv_cross_principalCurvature_sub`,
  `Papers.arxiv_2401_07486.hasDerivAt_meanCurvature_variation`.

## Source correspondence

Corresponds to Section 6 (Lemma 6.1 umbilic sharpness, Lemma 6.3, and Eq. (54)) of
`variation.tex` (`arXiv:2401.07486v1`).

## Formalization notes

At an umbilic point (`κ₁ = κ₂`), off-diagonal perturbations of the shape operator split the
eigenvalues at order `|t|`, as witnessed on `flatPlaneParam` by `umbilicTwistVariation` where both
stated right-hand-side expressions vanish at `0` while `maxPrincipalCurvature` and
`minPrincipalCurvature` equal `|t|` and `-|t|`. Because `meanCurvature` is half the negative trace
of `weingartenMatrix`, the mean curvature variation (Lemma 6.3) holds unconditionally without any
non-umbilic assumption.
-/

@[expose] public section

open Filter Matrix PaperLib Set WithLp
open scoped ContDiff Matrix Matrix.Norms.Operator RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2401_07486

open ParametricSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Umbilic sharpness counterexample on the flat plane -/

section UmbilicSharpness

/-- Off-diagonal twist variation `V(u₀, u₁) = (0, 0, u₀ u₁)` on `ℝ²`. -/
def umbilicTwistVariation (q : ℝ²) : ℝ³ := toLp 2 ![0, 0, q 0 * q 1]

/-- Defining formula for `Papers.arxiv_2401_07486.umbilicTwistVariation`. -/
theorem umbilicTwistVariation_def (q : ℝ²) :
    umbilicTwistVariation q = toLp 2 ![0, 0, q 0 * q 1] := rfl

/-- `flatPlaneParam` is `C^∞` on `ℝ²`. -/
theorem contDiff_flatPlaneParam : ContDiff ℝ ∞ flatPlaneParam := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hfun : flatPlaneParam = fun q : ℝ² ↦
      P0 q • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        P1 q • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    funext q; ext k; fin_cases k <;> simp [flatPlaneParam_def, P0, P1]
  rw [hfun]; exact (P0.contDiff.smul contDiff_const).add (P1.contDiff.smul contDiff_const)

/-- `umbilicTwistVariation` is `C^∞` on `ℝ²`. -/
theorem contDiff_umbilicTwistVariation : ContDiff ℝ ∞ umbilicTwistVariation := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hfun : umbilicTwistVariation = fun q : ℝ² ↦
      (P0 q * P1 q) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    funext q; ext k; fin_cases k <;> simp [umbilicTwistVariation_def, P0, P1]
  rw [hfun]; exact (P0.contDiff.mul P1.contDiff).smul contDiff_const

private lemma fderiv_twist_deform (t : ℝ) (q : ℝ²) :
    fderiv ℝ (fun y ↦ flatPlaneParam y + t • umbilicTwistVariation y) q =
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (EuclideanSpace.single (0 : Fin 3) 1) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (EuclideanSpace.single (1 : Fin 3) 1) +
        ((t * q 1) • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 +
            (t * q 0) • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (EuclideanSpace.single (2 : Fin 3) 1) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1; let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hfn : (fun y ↦ flatPlaneParam y + t • umbilicTwistVariation y) =
      fun y ↦ P0 y • e0 + P1 y • e1 + (t * (P0 y * P1 y)) • e2 := by
    funext y; ext k; fin_cases k <;> simp [flatPlaneParam_def, umbilicTwistVariation_def,
      P0, P1, e0, e1, e2]
  have h01 : HasFDerivAt (fun y ↦ t * (P0 y * P1 y)) ((t * q 1) • P0 + (t * q 0) • P1) q := by
    convert ((P0.hasFDerivAt (x := q)).mul (P1.hasFDerivAt (x := q))).const_mul t using 1
    ext v; simp [P0, P1]; ring
  rw [hfn, ((((P0.hasFDerivAt (x := q)).smul_const e0).fun_add
    ((P1.hasFDerivAt (x := q)).smul_const e1)).fun_add (h01.smul_const e2)).fderiv]

private lemma paramTangent_twist_deform (t : ℝ) (q : ℝ²) (i : Fin 2) :
    paramTangent (fun y ↦ flatPlaneParam y + t • umbilicTwistVariation y) q i =
      if i = 0 then EuclideanSpace.single 0 1 + (t * q 1) • EuclideanSpace.single 2 1
      else EuclideanSpace.single 1 1 + (t * q 0) • EuclideanSpace.single 2 1 := by
  rw [paramTangent_def, fderiv_twist_deform]; fin_cases i <;> ext k <;> fin_cases k <;> simp

private lemma paramSecondDeriv_twist_deform_zero (t : ℝ) (i j : Fin 2) :
    paramSecondDeriv (fun y ↦ flatPlaneParam y + t • umbilicTwistVariation y) 0 i j =
      if i = j then 0 else t • EuclideanSpace.single (2 : Fin 3) 1 := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1; let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  rw [paramSecondDeriv_def]; fin_cases j
  · have hfn : (fun y ↦ paramTangent (fun z ↦ flatPlaneParam z + t • umbilicTwistVariation z) y 0) =
        fun y ↦ e0 + (t * P1 y) • e2 :=
      funext fun y ↦ by simp [paramTangent_twist_deform, P1, e0, e2]
    have hd : HasFDerivAt (fun y ↦ e0 + (t * P1 y) • e2) ((t • P1).smulRight e2) 0 := by
      simpa using (((P1.hasFDerivAt (x := 0)).const_mul t).smul_const e2).const_add e0
    change (fderiv ℝ (fun y ↦ paramTangent (fun z ↦ flatPlaneParam z + t • umbilicTwistVariation z)
      y 0) 0) (EuclideanSpace.single i 1) = _
    rw [hfn, hd.fderiv]; fin_cases i <;> ext k <;> fin_cases k <;> simp [P1, e2]
  · have hfn : (fun y ↦ paramTangent (fun z ↦ flatPlaneParam z + t • umbilicTwistVariation z) y 1) =
        fun y ↦ e1 + (t * P0 y) • e2 :=
      funext fun y ↦ by simp [paramTangent_twist_deform, P0, e1, e2]
    have hd : HasFDerivAt (fun y ↦ e1 + (t * P0 y) • e2) ((t • P0).smulRight e2) 0 := by
      simpa using (((P0.hasFDerivAt (x := 0)).const_mul t).smul_const e2).const_add e1
    change (fderiv ℝ (fun y ↦ paramTangent (fun z ↦ flatPlaneParam z + t • umbilicTwistVariation z)
      y 1) 0) (EuclideanSpace.single i 1) = _
    rw [hfn, hd.fderiv]; fin_cases i <;> ext k <;> fin_cases k <;> simp [P0, e2]

private lemma normalCross_flatPlaneParam (q : ℝ²) :
    normalCross flatPlaneParam q = EuclideanSpace.single (2 : Fin 3) 1 := by
  have h0 : paramTangent flatPlaneParam q 0 = EuclideanSpace.single 0 1 := by
    simpa using paramTangent_twist_deform 0 q 0
  have h1 : paramTangent flatPlaneParam q 1 = EuclideanSpace.single 1 1 := by
    simpa using paramTangent_twist_deform 0 q 1
  rw [normalCross_def, h0, h1]; ext k; fin_cases k <;> simp [cross_apply]

private lemma unitNormal_flatPlaneParam (q : ℝ²) :
    unitNormal flatPlaneParam q = EuclideanSpace.single (2 : Fin 3) 1 := by
  rw [unitNormal_def, normalCross_flatPlaneParam]; simp

/-- `flatPlaneParam` has curvature-line coordinates on all of `ℝ²`. -/
theorem isCurvatureLineOn_flatPlaneParam : IsCurvatureLineOn flatPlaneParam Set.univ := by
  intro q _
  have h0 : paramTangent flatPlaneParam q 0 = EuclideanSpace.single 0 1 := by
    simpa using paramTangent_twist_deform 0 q 0
  have h1 : paramTangent flatPlaneParam q 1 = EuclideanSpace.single 1 1 := by
    simpa using paramTangent_twist_deform 0 q 1
  have h01 : paramSecondDeriv flatPlaneParam q 0 1 = 0 := by
    have hconst : (fun y ↦ paramTangent flatPlaneParam y 1) =
        fun _ ↦ EuclideanSpace.single (1 : Fin 3) 1 :=
      funext fun y ↦ by simpa using paramTangent_twist_deform 0 y 1
    rw [paramSecondDeriv_def, hconst, fderiv_const_apply]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [normalCross_flatPlaneParam]; intro hzero
    have h2 := congrFun (congrArg (fun v : ℝ³ ↦ ofLp v) hzero) 2; simp at h2
  · rw [firstFundForm_apply, h0, h1, EuclideanSpace.inner_single_left]; simp
  · rw [secondFundFormMat_apply, h01, inner_zero_left]

private lemma flatPlaneParam_invariants :
    (normalComp flatPlaneParam umbilicTwistVariation = fun q : ℝ² ↦ q 0 * q 1) ∧
      (tangentialComp1 flatPlaneParam umbilicTwistVariation = fun _ ↦ 0) ∧
      (tangentialComp2 flatPlaneParam umbilicTwistVariation = fun _ ↦ 0) ∧
      (scaleFactor1 flatPlaneParam = fun _ ↦ 1) ∧
      (scaleFactor2 flatPlaneParam = fun _ ↦ 1) ∧
      (principalCurvature1 flatPlaneParam 0 = 0 ∧ principalCurvature2 flatPlaneParam 0 = 0) := by
  have ht0 : ∀ q, paramTangent flatPlaneParam q 0 = EuclideanSpace.single 0 1 := fun q ↦ by
    simpa using paramTangent_twist_deform 0 q 0
  have ht1 : ∀ q, paramTangent flatPlaneParam q 1 = EuclideanSpace.single 1 1 := fun q ↦ by
    simpa using paramTangent_twist_deform 0 q 1
  have hA1 : scaleFactor1 flatPlaneParam = fun _ ↦ 1 := funext fun q ↦ by
    rw [scaleFactor1_def, ht0]; simp
  have hA2 : scaleFactor2 flatPlaneParam = fun _ ↦ 1 := funext fun q ↦ by
    rw [scaleFactor2_def, ht1]; simp
  have hN : unitNormal flatPlaneParam = fun _ ↦ EuclideanSpace.single (2 : Fin 3) 1 :=
    funext unitNormal_flatPlaneParam
  have hdN0 : vecPartialDeriv 0 (unitNormal flatPlaneParam) 0 = 0 := by
    rw [vecPartialDeriv_def, hN, fderiv_const_apply]; rfl
  have hdN1 : vecPartialDeriv 1 (unitNormal flatPlaneParam) 0 = 0 := by
    rw [vecPartialDeriv_def, hN, fderiv_const_apply]; rfl
  refine ⟨funext fun q ↦ ?_, funext fun q ↦ ?_, funext fun q ↦ ?_, hA1, hA2, ?_, ?_⟩
  · rw [normalComp_def, umbilicTwistVariation_def, unitNormal_flatPlaneParam,
      EuclideanSpace.inner_single_right]; simp
  · rw [tangentialComp1_def, unitTangent1_def, hA1]; simp [ht0, umbilicTwistVariation_def,
      EuclideanSpace.inner_single_right]
  · rw [tangentialComp2_def, unitTangent2_def, hA2]; simp [ht1, umbilicTwistVariation_def,
      EuclideanSpace.inner_single_right]
  · rw [principalCurvature1_def, hCirc_def, hdN0, inner_zero_left, neg_zero, zero_div]
  · rw [principalCurvature2_def, kCirc_def, hdN1, inner_zero_left, neg_zero, zero_div]

private lemma partialDeriv_mul_coords (q : ℝ²) :
    Curvilinear.partialDeriv 0 (fun y : ℝ² ↦ y 0 * y 1) q = q 1 ∧
      Curvilinear.partialDeriv 1 (fun y : ℝ² ↦ y 0 * y 1) q = q 0 := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hd : HasFDerivAt (fun y : ℝ² ↦ P0 y * P1 y) (P0 q • P1 + P1 q • P0) q :=
    (P0.hasFDerivAt (x := q)).mul (P1.hasFDerivAt (x := q))
  have hfn : (fun y : ℝ² ↦ y 0 * y 1) = fun y : ℝ² ↦ P0 y * P1 y := rfl
  rw [Curvilinear.partialDeriv_eq_fderiv, Curvilinear.partialDeriv_eq_fderiv, hfn, hd.fderiv]
  simp [P0, P1]

/-- At `p = 0`, the first-variation right-hand side for `κ₁` of `(flatPlaneParam,
umbilicTwistVariation)` vanishes. -/
theorem umbilicTwistVariation_rhs1_zero :
    -(Curvilinear.partialDeriv 0 (infRotStrain1 flatPlaneParam umbilicTwistVariation) 0 +
        pCoeff flatPlaneParam 0 * infRotStrain2 flatPlaneParam umbilicTwistVariation 0) /
        scaleFactor1 flatPlaneParam 0 -
      infNormalStrain1 flatPlaneParam umbilicTwistVariation 0 *
        principalCurvature1 flatPlaneParam 0 = 0 := by
  have ⟨hvn, hv1, _, hA1, _, hk1, _⟩ := flatPlaneParam_invariants
  have hϑ : infRotStrain1 flatPlaneParam umbilicTwistVariation = fun q : ℝ² ↦ -q 1 := funext fun q ↦
    by rw [infRotStrain1_def, hA1, hvn, hv1, (partialDeriv_mul_coords q).1]; simp
  have hd0 : Curvilinear.partialDeriv 0 (infRotStrain1 flatPlaneParam umbilicTwistVariation) 0 =
      0 := by
    let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
    have hd : HasFDerivAt (fun y : ℝ² ↦ -y 1) (-P1) 0 := (P1.hasFDerivAt (x := 0)).neg
    rw [hϑ, Curvilinear.partialDeriv_eq_fderiv, hd.fderiv]; simp [P1]
  have hp0 : pCoeff flatPlaneParam 0 = 0 := by
    rw [pCoeff_def, hA1, Curvilinear.partialDeriv_const, mul_zero]
  rw [hd0, hp0, hk1]; simp

/-- At `p = 0`, the first-variation right-hand side for `κ₂` of `(flatPlaneParam,
umbilicTwistVariation)` vanishes. -/
theorem umbilicTwistVariation_rhs2_zero :
    -(Curvilinear.partialDeriv 1 (infRotStrain2 flatPlaneParam umbilicTwistVariation) 0 +
        qCoeff flatPlaneParam 0 * infRotStrain1 flatPlaneParam umbilicTwistVariation 0) /
        scaleFactor2 flatPlaneParam 0 -
      infNormalStrain2 flatPlaneParam umbilicTwistVariation 0 *
        principalCurvature2 flatPlaneParam 0 = 0 := by
  have ⟨hvn, _, hv2, _, hA2, _, hk2⟩ := flatPlaneParam_invariants
  have hψ : infRotStrain2 flatPlaneParam umbilicTwistVariation = fun q : ℝ² ↦ -q 0 := funext fun q ↦
    by rw [infRotStrain2_def, hA2, hvn, hv2, (partialDeriv_mul_coords q).2]; simp
  have hd1 : Curvilinear.partialDeriv 1 (infRotStrain2 flatPlaneParam umbilicTwistVariation) 0 =
      0 := by
    let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
    have hd : HasFDerivAt (fun y : ℝ² ↦ -y 0) (-P0) 0 := (P0.hasFDerivAt (x := 0)).neg
    rw [hψ, Curvilinear.partialDeriv_eq_fderiv, hd.fderiv]; simp [P0]
  have hq0 : qCoeff flatPlaneParam 0 = 0 := by
    rw [qCoeff_def, hA2, Curvilinear.partialDeriv_const, mul_zero]
  rw [hd1, hq0, hk2]; simp

private lemma mean_gauss_twist_deform_zero (t : ℝ) :
    let σ := fun q : ℝ² ↦ flatPlaneParam q + t • umbilicTwistVariation q
    meanCurvature σ 0 = 0 ∧ gaussCurvature σ 0 = -(t ^ 2) := by
  intro σ
  have h0 : paramTangent σ 0 0 = EuclideanSpace.single 0 1 := by
    simpa [σ] using paramTangent_twist_deform t 0 0
  have h1 : paramTangent σ 0 1 = EuclideanSpace.single 1 1 := by
    simpa [σ] using paramTangent_twist_deform t 0 1
  have hI : firstFundForm σ 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [firstFundForm_apply, h0, h1, EuclideanSpace.inner_single_left, EuclideanSpace.single]
  have hN : unitNormal σ 0 = EuclideanSpace.single 2 1 := by
    have hnc : normalCross σ 0 = EuclideanSpace.single 2 1 := by
      rw [normalCross_def, h0, h1]; ext k; fin_cases k <;> simp [cross_apply]
    rw [unitNormal_def, hnc]; simp
  have hII : secondFundFormMat σ 0 = Matrix.of ![![0, t], ![t, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [secondFundFormMat_apply, σ, paramSecondDeriv_twist_deform_zero, hN,
        EuclideanSpace.inner_single_right]
  have hW : weingartenMatrix σ 0 = -Matrix.of ![![0, t], ![t, 0]] := by
    rw [weingartenMatrix_def, hI, inv_one, hII, Matrix.neg_mul, Matrix.one_mul]
  constructor
  · rw [meanCurvature_def, hW, Matrix.trace_neg, Matrix.trace_fin_two]; simp
  · rw [gaussCurvature_def, hW, Matrix.det_neg, Fintype.card_fin, neg_one_pow_two, one_mul,
      Matrix.det_fin_two]; simp; ring

/-- For every `t : ℝ`, `maxPrincipalCurvature (flatPlaneParam + t • umbilicTwistVariation) 0 =
|t|`. -/
theorem maxPrincipalCurvature_flatPlaneParam_umbilicTwistVariation (t : ℝ) :
    maxPrincipalCurvature (fun q ↦ flatPlaneParam q + t • umbilicTwistVariation q) 0 = |t| := by
  have hmg := mean_gauss_twist_deform_zero t
  rw [maxPrincipalCurvature_def, hmg.1, hmg.2]
  simp [max_eq_right (sq_nonneg t), Real.sqrt_sq_eq_abs]

/-- For every `t : ℝ`, `minPrincipalCurvature (flatPlaneParam + t • umbilicTwistVariation) 0 =
-|t|`. -/
theorem minPrincipalCurvature_flatPlaneParam_umbilicTwistVariation (t : ℝ) :
    minPrincipalCurvature (fun q ↦ flatPlaneParam q + t • umbilicTwistVariation q) 0 = -|t| := by
  have hmg := mean_gauss_twist_deform_zero t
  rw [minPrincipalCurvature_def, hmg.1, hmg.2]
  simp [max_eq_right (sq_nonneg t), Real.sqrt_sq_eq_abs]

/-- `maxPrincipalCurvature` fails to be differentiable at `t = 0` under `umbilicTwistVariation`
at the umbilic point `0` of `flatPlaneParam`. -/
theorem not_differentiableAt_maxPrincipalCurvature_umbilicTwistVariation :
    ¬ DifferentiableAt ℝ
      (fun t : ℝ ↦ maxPrincipalCurvature
        (fun q ↦ flatPlaneParam q + t • umbilicTwistVariation q) 0) 0 := by
  have hfn : (fun t : ℝ ↦ maxPrincipalCurvature
        (fun q ↦ flatPlaneParam q + t • umbilicTwistVariation q) 0) = abs :=
    funext maxPrincipalCurvature_flatPlaneParam_umbilicTwistVariation
  rw [hfn]; exact not_differentiableAt_abs_zero

/-- `minPrincipalCurvature` fails to be differentiable at `t = 0` under `umbilicTwistVariation`
at the umbilic point `0` of `flatPlaneParam`. -/
theorem not_differentiableAt_minPrincipalCurvature_umbilicTwistVariation :
    ¬ DifferentiableAt ℝ
      (fun t : ℝ ↦ minPrincipalCurvature
        (fun q ↦ flatPlaneParam q + t • umbilicTwistVariation q) 0) 0 := by
  have hfn : (fun t : ℝ ↦ minPrincipalCurvature
        (fun q ↦ flatPlaneParam q + t • umbilicTwistVariation q) 0) = fun t ↦ -|t| :=
    funext minPrincipalCurvature_flatPlaneParam_umbilicTwistVariation
  rw [hfn]; exact fun hneg ↦ not_differentiableAt_abs_zero (by simpa using hneg.neg)

/-- Even without ordering branches, no curve `μ : ℝ → ℝ` tracking an eigenvalue of
`-weingartenMatrix (flatPlaneParam + t • umbilicTwistVariation) 0` near `0` can satisfy
`HasDerivAt μ 0 0`. -/
theorem not_exists_hasDerivAt_zero_shapeEigenvalue_umbilicTwistVariation :
    ¬ ∃ μ : ℝ → ℝ,
      (∀ᶠ t in 𝓝 (0 : ℝ),
        (-weingartenMatrix (fun q ↦ flatPlaneParam q + t • umbilicTwistVariation q) 0 -
          μ t • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0) ∧
      HasDerivAt μ 0 0 := by
  rintro ⟨μ, hdet, hμ⟩
  have hdet' : ∀ᶠ t in 𝓝 (0 : ℝ), μ t ^ 2 - t ^ 2 = 0 := by
    refine hdet.mono fun t ht ↦ ?_
    have hmg := mean_gauss_twist_deform_zero t
    rw [det_neg_weingartenMatrix_sub_smul_eq, hmg.1, hmg.2] at ht; linarith
  have hμ0 : μ 0 = 0 := by
    have ht0 : μ 0 ^ 2 - (0 : ℝ) ^ 2 = 0 := hdet'.self_of_nhds; nlinarith
  have hquad : ∀ᶠ t in 𝓝 (0 : ℝ), (μ t) ^ 2 = t ^ 2 := hdet'.mono fun _ ht ↦ sub_eq_zero.mp ht
  have hlim : Tendsto (fun t : ℝ ↦ μ t / t) (𝓝[≠] 0) (𝓝 0) :=
    hμ.tendsto_slope_zero.congr' (Eventually.mono self_mem_nhdsWithin fun t _ ↦ by
      simp [hμ0, div_eq_inv_mul])
  have hslope_sq : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (μ t / t) ^ 2 = 1 := by
    filter_upwards [nhdsWithin_le_nhds hquad, self_mem_nhdsWithin] with t ht hne
    rw [div_pow, ht, div_self (pow_ne_zero 2 hne)]
  exact zero_ne_one (tendsto_nhds_unique (by simpa using hlim.pow 2)
    (tendsto_const_nhds.congr' (hslope_sq.mono fun _ h ↦ h.symm)))

end UmbilicSharpness

/-! ### First variation of the mean curvature -/

section MeanCurvatureVariation

/-- Gradient identity for the normal variation component on an open curvature-line domain:
`∇ vₙ = (-ϑ̄ - κ₁ v₁) e₁ + (-ψ̄ - κ₂ v₂) e₂`. -/
theorem curvatureLineGrad_normalComp_eq {R V : ℝ² → ℝ³} {U : Set ℝ²} {q : ℝ²}
    (hcurv : IsCurvatureLineOn R U) (hq : q ∈ U) :
    curvatureLineGrad R (normalComp R V) q =
      (-infRotStrain1 R V q - principalCurvature1 R q * tangentialComp1 R V q) •
          unitTangent1 R q +
        (-infRotStrain2 R V q - principalCurvature2 R q * tangentialComp2 R V q) •
          unitTangent2 R q := by
  have h := hcurv q hq; have hA1 := h.scaleFactor1_pos.ne'; have hA2 := h.scaleFactor2_pos.ne'
  rw [curvatureLineGrad_def, infRotStrain1_def, infRotStrain2_def,
    hCirc_eq_neg_principalCurvature1_mul h.1, kCirc_eq_neg_principalCurvature2_mul h.1]
  congr 2 <;> [field_simp [hA1]; field_simp [hA2]] <;> ring

/-- Mainardi–Codazzi cancellation identity:
`div (κ₂ v₁ e₁ + κ₁ v₂ e₂) - ε̄₁ κ₂ - ε̄₂ κ₁ = 2 K vₙ`. -/
theorem curvatureLineDiv_cross_principalCurvature_sub {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 1 V U) :
    curvatureLineDiv R (fun q ↦
        (principalCurvature2 R q * tangentialComp1 R V q) • unitTangent1 R q +
          (principalCurvature1 R q * tangentialComp2 R V q) • unitTangent2 R q) p -
      infNormalStrain1 R V p * principalCurvature2 R p -
      infNormalStrain2 R V p * principalCurvature1 R p =
      2 * gaussCurvature R p * normalComp R V p := by
  have h := hcurv p hp; have hRp := (hR p hp).contDiffAt (hU.mem_nhds hp)
  have hRp2 : ContDiffAt ℝ 2 R p := hRp.of_le (by norm_num)
  have hVp := ((hV p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
  have hA1 := h.scaleFactor1_pos.ne'; have hA2 := h.scaleFactor2_pos.ne'
  have ⟨hdk1, hdk2⟩ := differentiableAt_principalCurvatures hRp h.1
  have hdv1 := hVp.inner ℝ (differentiableAt_unitTangent1 hRp2 h.1)
  have hdv2 := hVp.inner ℝ (differentiableAt_unitTangent2 hRp2 h.1)
  have hdiv := curvatureLineDiv_tangential hU hp hRp2 hcurv (hdk2.mul hdv1) (hdk1.mul hdv2)
  have hm1 : Curvilinear.partialDeriv 0 (principalCurvature2 R * tangentialComp1 R V) p =
      Curvilinear.partialDeriv 0 (principalCurvature2 R) p * tangentialComp1 R V p +
        principalCurvature2 R p * Curvilinear.partialDeriv 0 (tangentialComp1 R V) p :=
    Curvilinear.partialDeriv_mul hdk2 hdv1 0
  have hm2 : Curvilinear.partialDeriv 1 (principalCurvature1 R * tangentialComp2 R V) p =
      Curvilinear.partialDeriv 1 (principalCurvature1 R) p * tangentialComp2 R V p +
        principalCurvature1 R p * Curvilinear.partialDeriv 1 (tangentialComp2 R V) p :=
    Curvilinear.partialDeriv_mul hdk1 hdv2 1
  change curvatureLineDiv R (fun q ↦
      (principalCurvature2 R q * tangentialComp1 R V q) • unitTangent1 R q +
        (principalCurvature1 R q * tangentialComp2 R V q) • unitTangent2 R q) p =
      (scaleFactor1 R p)⁻¹ *
          (Curvilinear.partialDeriv 0 (principalCurvature2 R * tangentialComp1 R V) p +
            pCoeff R p * (principalCurvature1 R p * tangentialComp2 R V p)) +
        (scaleFactor2 R p)⁻¹ *
          (Curvilinear.partialDeriv 1 (principalCurvature1 R * tangentialComp2 R V) p +
            qCoeff R p * (principalCurvature2 R p * tangentialComp1 R V p)) at hdiv
  rw [hdiv, hm1, hm2]
  have ⟨hhCirc, hkCirc⟩ := contDiffAt_hCirc_kCirc hRp h.1
  have hd_k2 : Curvilinear.partialDeriv 0 (principalCurvature2 R) p =
      -(Curvilinear.partialDeriv 0 (kCirc R) p * scaleFactor2 R p -
          kCirc R p * Curvilinear.partialDeriv 0 (scaleFactor2 R) p) / scaleFactor2 R p ^ 2 := by
    have hq := Curvilinear.partialDeriv_div (hkCirc.differentiableAt (by norm_num)).neg
      (differentiableAt_scaleFactor2 hRp2 h.1) hA2 0
    have hn : Curvilinear.partialDeriv 0 (fun q ↦ -kCirc R q) p =
        -Curvilinear.partialDeriv 0 (kCirc R) p := Curvilinear.partialDeriv_neg 0 (kCirc R) p
    change Curvilinear.partialDeriv 0 (fun q ↦ -kCirc R q / scaleFactor2 R q) p =
      (Curvilinear.partialDeriv 0 (fun q ↦ -kCirc R q) p * scaleFactor2 R p -
        -kCirc R p * Curvilinear.partialDeriv 0 (scaleFactor2 R) p) / scaleFactor2 R p ^ 2 at hq
    rw [funext (principalCurvature2_def R), hq, hn]; ring
  have hd_k1 : Curvilinear.partialDeriv 1 (principalCurvature1 R) p =
      -(Curvilinear.partialDeriv 1 (hCirc R) p * scaleFactor1 R p -
          hCirc R p * Curvilinear.partialDeriv 1 (scaleFactor1 R) p) / scaleFactor1 R p ^ 2 := by
    have hq := Curvilinear.partialDeriv_div (hhCirc.differentiableAt (by norm_num)).neg
      (differentiableAt_scaleFactor1 hRp2 h.1) hA1 1
    have hn : Curvilinear.partialDeriv 1 (fun q ↦ -hCirc R q) p =
        -Curvilinear.partialDeriv 1 (hCirc R) p := Curvilinear.partialDeriv_neg 1 (hCirc R) p
    change Curvilinear.partialDeriv 1 (fun q ↦ -hCirc R q / scaleFactor1 R q) p =
      (Curvilinear.partialDeriv 1 (fun q ↦ -hCirc R q) p * scaleFactor1 R p -
        -hCirc R p * Curvilinear.partialDeriv 1 (scaleFactor1 R) p) / scaleFactor1 R p ^ 2 at hq
    rw [funext (principalCurvature1_def R), hq, hn]; ring
  rw [hd_k2, hd_k1, codazzi_kCirc hU hp hR hcurv, codazzi_hCirc hU hp hR hcurv,
    partialDeriv_scaleFactor2_0 h.1, partialDeriv_scaleFactor1_1 h.1,
    infNormalStrain1_def, infNormalStrain2_def,
    gaussCurvature_eq_mul_principalCurvatures hRp2 h,
    hCirc_eq_neg_principalCurvature1_mul h.1, kCirc_eq_neg_principalCurvature2_mul h.1]
  field_simp [hA1, hA2]; ring

/-- **Unconditional first variation of scalar mean curvature** on an open curvature-line domain:
`d/dt|_{t=0} H(R + t V)(p) = (1 / 2) div(∇ vₙ) + ⟨∇ H, η⟩ + (2 H² - K) vₙ`. -/
theorem hasDerivAt_meanCurvature_variation {R V : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hR : ContDiffOn ℝ 3 R U) (hcurv : IsCurvatureLineOn R U)
    (hV : ContDiffOn ℝ 2 V U) :
    HasDerivAt (fun t : ℝ ↦ meanCurvature (fun q ↦ R q + t • V q) p)
      ((1 / 2 : ℝ) * curvatureLineDiv R (curvatureLineGrad R (normalComp R V)) p +
        inner ℝ (curvatureLineGrad R (meanCurvature R) p) (tangentialPart R V p) +
        (2 * meanCurvature R p ^ 2 - gaussCurvature R p) * normalComp R V p) 0 := by
  have h := hcurv p hp; have hRp := (hR p hp).contDiffAt (hU.mem_nhds hp)
  have hRp2 : ContDiffAt ℝ 2 R p := hRp.of_le (by norm_num)
  have hVp1 := ((hV p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
  have hA1 := h.scaleFactor1_pos.ne'; have hA2 := h.scaleFactor2_pos.ne'
  refine (hasDerivAt_meanCurvature_half_sum hU hp hR hcurv hV).congr_deriv ?_
  have ⟨hdk1, hdk2⟩ := differentiableAt_principalCurvatures hRp h.1
  have hdv1 := hVp1.inner ℝ (differentiableAt_unitTangent1 hRp2 h.1)
  have hdv2 := hVp1.inner ℝ (differentiableAt_unitTangent2 hRp2 h.1)
  have ⟨hd_rot1, hd_rot2⟩ := differentiableAt_infRotStrain hU hp hR hcurv hV
  have hev_grad : curvatureLineGrad R (normalComp R V) =ᶠ[𝓝 p]
      fun q ↦ (-infRotStrain1 R V q - principalCurvature1 R q * tangentialComp1 R V q) •
          unitTangent1 R q +
        (-infRotStrain2 R V q - principalCurvature2 R q * tangentialComp2 R V q) •
          unitTangent2 R q :=
    Eventually.mono (hU.mem_nhds hp) fun q hq ↦ curvatureLineGrad_normalComp_eq hcurv hq
  have hdiv_grad : curvatureLineDiv R (curvatureLineGrad R (normalComp R V)) p =
      (scaleFactor1 R p)⁻¹ *
          (Curvilinear.partialDeriv 0
              (fun q ↦ -infRotStrain1 R V q - principalCurvature1 R q * tangentialComp1 R V q) p +
            pCoeff R p * (-infRotStrain2 R V p - principalCurvature2 R p * tangentialComp2 R V p)) +
        (scaleFactor2 R p)⁻¹ *
          (Curvilinear.partialDeriv 1
              (fun q ↦ -infRotStrain2 R V q - principalCurvature2 R q * tangentialComp2 R V q) p +
            qCoeff R p *
              (-infRotStrain1 R V p - principalCurvature1 R p * tangentialComp1 R V p)) := by
    have hcongr : curvatureLineDiv R (curvatureLineGrad R (normalComp R V)) p =
        curvatureLineDiv R (fun q ↦
          (-infRotStrain1 R V q - principalCurvature1 R q * tangentialComp1 R V q) •
            unitTangent1 R q +
          (-infRotStrain2 R V q - principalCurvature2 R q * tangentialComp2 R V q) •
            unitTangent2 R q) p := by
      simp only [curvatureLineDiv_def]
      have h0 : (fun q ↦ inner ℝ (curvatureLineGrad R (normalComp R V) q) (unitTangent1 R q) *
            scaleFactor2 R q) =ᶠ[𝓝 p]
          fun q ↦ inner ℝ
            ((-infRotStrain1 R V q - principalCurvature1 R q * tangentialComp1 R V q) •
                unitTangent1 R q +
              (-infRotStrain2 R V q - principalCurvature2 R q * tangentialComp2 R V q) •
                unitTangent2 R q) (unitTangent1 R q) * scaleFactor2 R q :=
        hev_grad.mono fun q hq ↦ by dsimp only; rw [hq]
      have h1 : (fun q ↦ inner ℝ (curvatureLineGrad R (normalComp R V) q) (unitTangent2 R q) *
            scaleFactor1 R q) =ᶠ[𝓝 p]
          fun q ↦ inner ℝ
            ((-infRotStrain1 R V q - principalCurvature1 R q * tangentialComp1 R V q) •
                unitTangent1 R q +
              (-infRotStrain2 R V q - principalCurvature2 R q * tangentialComp2 R V q) •
                unitTangent2 R q) (unitTangent2 R q) * scaleFactor1 R q :=
        hev_grad.mono fun q hq ↦ by dsimp only; rw [hq]
      have hc0 := Curvilinear.partialDeriv_congr_eventuallyEq h0 0
      have hc1 := Curvilinear.partialDeriv_congr_eventuallyEq h1 1
      change Curvilinear.partialDeriv 0
          (fun q ↦ inner ℝ (curvatureLineGrad R (normalComp R V) q) (unitTangent1 R q) *
            scaleFactor2 R q) p = _ at hc0
      change Curvilinear.partialDeriv 1
          (fun q ↦ inner ℝ (curvatureLineGrad R (normalComp R V) q) (unitTangent2 R q) *
            scaleFactor1 R q) p = _ at hc1
      rw [hc0, hc1]
    exact hcongr.trans (curvatureLineDiv_tangential hU hp hRp2 hcurv
      (hd_rot1.neg.sub (hdk1.mul hdv1)) (hd_rot2.neg.sub (hdk2.mul hdv2)))
  have hd_sub1 : Curvilinear.partialDeriv 0
      (fun q ↦ -infRotStrain1 R V q - principalCurvature1 R q * tangentialComp1 R V q) p =
      -Curvilinear.partialDeriv 0 (infRotStrain1 R V) p -
        (Curvilinear.partialDeriv 0 (principalCurvature1 R) p * tangentialComp1 R V p +
          principalCurvature1 R p * Curvilinear.partialDeriv 0 (tangentialComp1 R V) p) := by
    have h1 := Curvilinear.partialDeriv_sub hd_rot1.neg (hdk1.mul hdv1) 0
    have hneg : Curvilinear.partialDeriv 0 (fun q ↦ -infRotStrain1 R V q) p =
        -Curvilinear.partialDeriv 0 (infRotStrain1 R V) p :=
      Curvilinear.partialDeriv_neg 0 (infRotStrain1 R V) p
    have hmul := Curvilinear.partialDeriv_mul hdk1 hdv1 0
    change Curvilinear.partialDeriv 0
        (fun q ↦ principalCurvature1 R q * tangentialComp1 R V q) p = _ at hmul
    change Curvilinear.partialDeriv 0
      (fun q ↦ -infRotStrain1 R V q - principalCurvature1 R q * tangentialComp1 R V q) p =
      Curvilinear.partialDeriv 0 (fun q ↦ -infRotStrain1 R V q) p -
        Curvilinear.partialDeriv 0
          (fun q ↦ principalCurvature1 R q * tangentialComp1 R V q) p at h1
    rw [h1, hneg, hmul]; rfl
  have hd_sub2 : Curvilinear.partialDeriv 1
      (fun q ↦ -infRotStrain2 R V q - principalCurvature2 R q * tangentialComp2 R V q) p =
      -Curvilinear.partialDeriv 1 (infRotStrain2 R V) p -
        (Curvilinear.partialDeriv 1 (principalCurvature2 R) p * tangentialComp2 R V p +
          principalCurvature2 R p * Curvilinear.partialDeriv 1 (tangentialComp2 R V) p) := by
    have h2 := Curvilinear.partialDeriv_sub hd_rot2.neg (hdk2.mul hdv2) 1
    have hneg : Curvilinear.partialDeriv 1 (fun q ↦ -infRotStrain2 R V q) p =
        -Curvilinear.partialDeriv 1 (infRotStrain2 R V) p :=
      Curvilinear.partialDeriv_neg 1 (infRotStrain2 R V) p
    have hmul := Curvilinear.partialDeriv_mul hdk2 hdv2 1
    change Curvilinear.partialDeriv 1
        (fun q ↦ principalCurvature2 R q * tangentialComp2 R V q) p = _ at hmul
    change Curvilinear.partialDeriv 1
      (fun q ↦ -infRotStrain2 R V q - principalCurvature2 R q * tangentialComp2 R V q) p =
      Curvilinear.partialDeriv 1 (fun q ↦ -infRotStrain2 R V q) p -
        Curvilinear.partialDeriv 1
          (fun q ↦ principalCurvature2 R q * tangentialComp2 R V q) p at h2
    rw [h2, hneg, hmul]; rfl
  rw [hd_sub1, hd_sub2] at hdiv_grad
  have hev_H : meanCurvature R =ᶠ[𝓝 p]
      fun q ↦ (1 / 2 : ℝ) * (principalCurvature1 R q + principalCurvature2 R q) :=
    (Eventually.mono (hU.mem_nhds hp) fun q hq ↦
        (((hR q hq).contDiffAt (hU.mem_nhds hq)).of_le (by norm_num))).and
      (eventually_isCurvatureLineAt hU hp hcurv) |>.mono fun _ ⟨hRq, hcq⟩ ↦
        meanCurvature_eq_half_sum_principalCurvatures hRq hcq
  have hdH0 : Curvilinear.partialDeriv 0 (meanCurvature R) p =
      (1 / 2 : ℝ) *
        (Curvilinear.partialDeriv 0 (principalCurvature1 R) p +
          Curvilinear.partialDeriv 0 (principalCurvature2 R) p) := by
    rw [Curvilinear.partialDeriv_congr_eventuallyEq hev_H 0,
      Curvilinear.partialDeriv_const_mul, Curvilinear.partialDeriv_add hdk1 hdk2 0]
  have hdH1 : Curvilinear.partialDeriv 1 (meanCurvature R) p =
      (1 / 2 : ℝ) *
        (Curvilinear.partialDeriv 1 (principalCurvature1 R) p +
          Curvilinear.partialDeriv 1 (principalCurvature2 R) p) := by
    rw [Curvilinear.partialDeriv_congr_eventuallyEq hev_H 1,
      Curvilinear.partialDeriv_const_mul, Curvilinear.partialDeriv_add hdk1 hdk2 1]
  have hgrad_inner : inner ℝ (curvatureLineGrad R (meanCurvature R) p) (tangentialPart R V p) =
      (Curvilinear.partialDeriv 0 (meanCurvature R) p / scaleFactor1 R p) *
          tangentialComp1 R V p +
        (Curvilinear.partialDeriv 1 (meanCurvature R) p / scaleFactor2 R p) *
          tangentialComp2 R V p := by
    rw [curvatureLineGrad_def, tangentialPart_def]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_self_unitTangent1 h.1, inner_self_unitTangent2 h.1,
      inner_unitTangent1_unitTangent2 h, inner_unitTangent2_unitTangent1 h]; ring
  have hkey := curvatureLineDiv_cross_principalCurvature_sub hU hp hR hcurv
    (hV.of_le (by norm_num))
  have hdiv_cross := curvatureLineDiv_tangential hU hp hRp2 hcurv (hdk2.mul hdv1) (hdk1.mul hdv2)
  have hmc1 := Curvilinear.partialDeriv_mul hdk2 hdv1 0
  have hmc2 := Curvilinear.partialDeriv_mul hdk1 hdv2 1
  change Curvilinear.partialDeriv 0
      (fun q ↦ principalCurvature2 R q * tangentialComp1 R V q) p =
      Curvilinear.partialDeriv 0 (principalCurvature2 R) p * tangentialComp1 R V p +
        principalCurvature2 R p * Curvilinear.partialDeriv 0 (tangentialComp1 R V) p at hmc1
  change Curvilinear.partialDeriv 1
      (fun q ↦ principalCurvature1 R q * tangentialComp2 R V q) p =
      Curvilinear.partialDeriv 1 (principalCurvature1 R) p * tangentialComp2 R V p +
        principalCurvature1 R p * Curvilinear.partialDeriv 1 (tangentialComp2 R V) p at hmc2
  change curvatureLineDiv R (fun q ↦
      (principalCurvature2 R q * tangentialComp1 R V q) • unitTangent1 R q +
        (principalCurvature1 R q * tangentialComp2 R V q) • unitTangent2 R q) p =
      (scaleFactor1 R p)⁻¹ *
          (Curvilinear.partialDeriv 0 (fun q ↦ principalCurvature2 R q * tangentialComp1 R V q) p +
            pCoeff R p * (principalCurvature1 R p * tangentialComp2 R V p)) +
        (scaleFactor2 R p)⁻¹ *
          (Curvilinear.partialDeriv 1 (fun q ↦ principalCurvature1 R q * tangentialComp2 R V q) p +
            qCoeff R p * (principalCurvature2 R p * tangentialComp1 R V p)) at hdiv_cross
  rw [hdiv_cross, hmc1, hmc2] at hkey
  rw [hdiv_grad, hgrad_inner, hdH0, hdH1,
    meanCurvature_eq_half_sum_principalCurvatures hRp2 h,
    gaussCurvature_eq_mul_principalCurvatures hRp2 h]
  rw [infNormalStrain1_def, infNormalStrain2_def,
    hCirc_eq_neg_principalCurvature1_mul h.1, kCirc_eq_neg_principalCurvature2_mul h.1] at hkey ⊢
  rw [gaussCurvature_eq_mul_principalCurvatures hRp2 h] at hkey
  field_simp [hA1, hA2] at hkey ⊢
  linear_combination -hkey

end MeanCurvatureVariation

end Papers.arxiv_2401_07486

end
