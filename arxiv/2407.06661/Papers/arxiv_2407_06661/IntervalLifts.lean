module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Eric Bonnetier, Alessandro
   Duca, "Networks of sign-changing metamaterials: existence and spectral properties",
   arXiv:2407.06661 (v1), https://arxiv.org/abs/2407.06661. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06661.EdgeSobolev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Classical-to-Sobolev Interval Lifts and Concrete Edge Profiles

This module lifts classical `C¹` and `C²` functions on `ℝ` into the single-edge Sobolev spaces
`EdgeH1 L` (`W^{1,2}(0, L)`) and `EdgeH2 L` (`W^{2,2}(0, L)`) (`0 < L`), computes their endpoint
value and derivative traces and weak second derivatives, and packages the trigonometric,
hyperbolic, and affine edge profiles (`sin`, `cos`, `sinh`, `cosh`, affine) used in Sections 3--7
of Ammari--Bonnetier--Duca (`arXiv:2407.06661v1`).

## Main declarations

* General classical lifts:
  `Papers.arxiv_2407_06661.w1pOfHasDeriv`, `Papers.arxiv_2407_06661.w22OfHasDeriv2`,
  `Papers.arxiv_2407_06661.edgeH2ToH1_w22OfHasDeriv2`,
  `Papers.arxiv_2407_06661.edgeH2DerivH1_w22OfHasDeriv2`, and
  `Papers.arxiv_2407_06661.edgeSecondDerivL2_w22OfHasDeriv2_eq_smul`.
* Concrete Sobolev edge profiles:
  `Papers.arxiv_2407_06661.w1pSin`, `Papers.arxiv_2407_06661.w22Sin`,
  `Papers.arxiv_2407_06661.w1pCosSub`, `Papers.arxiv_2407_06661.w22CosSub`,
  `Papers.arxiv_2407_06661.w1pSinh`, `Papers.arxiv_2407_06661.w22Sinh`,
  `Papers.arxiv_2407_06661.w1pCoshSub`, `Papers.arxiv_2407_06661.w22CoshSub`,
  `Papers.arxiv_2407_06661.w1pAffine`, and `Papers.arxiv_2407_06661.w22Affine`.

## Source correspondence

* Sections 3--4 (`\ref{star_neumann}`, `\ref{section_general_graphs}`): affine edge profiles in
  `H¹(0, L)` and `H²(0, L)`.
* Sections 5--7 (`\ref{spec_star}`, `\ref{spec_star_neumann}`, `\ref{spec_tad}`): trigonometric and
  hyperbolic eigenfunction profiles on `(0, L)`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace
open scoped RealInnerProductSpace

/-! ### Classical `C¹` and `C²` lifts into `EdgeH1 L` and `EdgeH2 L` -/

/-- Continuous functions on `ℝ` belong to `L²(0, L)` (`0 < L`). -/
theorem memLp_Ioo_of_continuous {E : Type*} [NormedAddCommGroup E] {L : ℝ} (hL : 0 < L)
    {f : ℝ → E} (hf : Continuous f) : MemLp f 2 (volume.restrict (Ioo 0 L)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 L)) := isFiniteMeasure_restrict.2 (by simp)
  let F : C(Icc 0 L, E) := ⟨fun t ↦ f t.val, hf.comp continuous_subtype_val⟩
  refine MemLp.of_bound hf.aestronglyMeasurable ‖F‖ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hF := F.norm_coe_le_norm (projIcc 0 L hL.le x)
  rwa [projIcc_of_mem hL.le (Ioo_subset_Icc_self hx)] at hF

private lemma hasWeakFDerivOn_w1p_aux {L : ℝ} (hL : 0 < L) {f f' : ℝ → ℝ}
    (hf : Continuous f) (hf' : Continuous f') (hd : ∀ x, HasDerivAt f (f' x) x) :
    TauCeti.HasWeakFDerivOn volume (edgeOpen L)
      ((memLp_Ioo_of_continuous hL hf).toLp f)
      (fun x ↦ innerSL ℝ (((memLp_Ioo_of_continuous hL hf').toLp f') x)) := by
  have hfderiv : fderiv ℝ f = fun x ↦ innerSL ℝ (f' x) := by
    funext x; ext
    rw [(hd x).hasFDerivAt.fderiv, innerSL_apply_apply, real_inner_comm]; simp [mul_comm]
  have hcont : Continuous (fderiv ℝ f) := by
    rw [hfderiv]; exact (innerSL ℝ (E := ℝ)).continuous.comp hf'
  have hw := TauCeti.hasWeakFDerivOn_of_differentiableOn
    (μ := volume) (Ω := edgeOpen L)
    (hcont.continuousOn.locallyIntegrableOn isOpen_Ioo.measurableSet)
    (fun x _ ↦ (hd x).differentiableAt)
  refine (hw.congr_ae (memLp_Ioo_of_continuous hL hf).coeFn_toLp.symm).congr_ae_deriv ?_
  filter_upwards [(memLp_Ioo_of_continuous hL hf').coeFn_toLp] with x hx
  rw [hfderiv, hx]

/-- Lift a continuous function `f : ℝ → ℝ` with continuous classical derivative `f'` into
`EdgeH1 L` (`0 < L`). -/
def w1pOfHasDeriv {L : ℝ} (hL : 0 < L) (f f' : ℝ → ℝ)
    (hf : Continuous f) (hf' : Continuous f') (hd : ∀ x, HasDerivAt f (f' x) x) : EdgeH1 L :=
  TauCeti.W1p.mk ((memLp_Ioo_of_continuous hL hf).toLp f)
    ((memLp_Ioo_of_continuous hL hf').toLp f') (hasWeakFDerivOn_w1p_aux hL hf hf' hd)

/-- Almost-everywhere value of `w1pOfHasDeriv` on `(0, L)`. -/
theorem edgeValueL2_w1pOfHasDeriv_ae {L : ℝ} (hL : 0 < L) (f f' : ℝ → ℝ)
    (hf : Continuous f) (hf' : Continuous f') (hd : ∀ x, HasDerivAt f (f' x) x) :
    edgeValueL2 L (w1pOfHasDeriv hL f f' hf hf' hd) =ᵐ[volume.restrict (Ioo 0 L)] f := by
  rw [edgeValueL2_eq_value, w1pOfHasDeriv, TauCeti.W1p.value_mk]
  exact (memLp_Ioo_of_continuous hL hf).coeFn_toLp

/-- Almost-everywhere weak derivative of `w1pOfHasDeriv` on `(0, L)`. -/
theorem edgeDerivL2_w1pOfHasDeriv_ae {L : ℝ} (hL : 0 < L) (f f' : ℝ → ℝ)
    (hf : Continuous f) (hf' : Continuous f') (hd : ∀ x, HasDerivAt f (f' x) x) :
    edgeDerivL2 L (w1pOfHasDeriv hL f f' hf hf' hd) =ᵐ[volume.restrict (Ioo 0 L)] f' := by
  rw [edgeDerivL2_eq_gradient, w1pOfHasDeriv, TauCeti.W1p.gradient_mk]
  exact (memLp_Ioo_of_continuous hL hf').coeFn_toLp

/-- Continuous representative on `[0, L]` of `w1pOfHasDeriv`. -/
@[simp]
theorem edgeRepC0_w1pOfHasDeriv {L : ℝ} (hL : 0 < L) (f f' : ℝ → ℝ)
    (hf : Continuous f) (hf' : Continuous f') (hd : ∀ x, HasDerivAt f (f' x) x) (t : Icc 0 L) :
    edgeRepC0 hL (w1pOfHasDeriv hL f f' hf hf' hd) t = f t.val := by
  have heq : edgeRepC0 hL (w1pOfHasDeriv hL f f' hf hf' hd) =
      ⟨fun s ↦ f s.val, hf.comp continuous_subtype_val⟩ := by
    apply (edgeRepC0_eq_iff hL _ _).2
    filter_upwards [edgeValueL2_w1pOfHasDeriv_ae hL f f' hf hf' hd,
      ae_restrict_mem measurableSet_Ioo] with x hx hmem
    simpa only [ContinuousMap.coe_mk, projIcc_of_mem hL.le (Ioo_subset_Icc_self hmem)] using hx
  exact congrArg (fun g : C(Icc 0 L, ℝ) ↦ g t) heq

@[simp]
theorem edgeTrace0_w1pOfHasDeriv {L : ℝ} (hL : 0 < L) (f f' : ℝ → ℝ)
    (hf : Continuous f) (hf' : Continuous f') (hd : ∀ x, HasDerivAt f (f' x) x) :
    edgeTrace0 hL (w1pOfHasDeriv hL f f' hf hf' hd) = f 0 := by
  rw [edgeTrace0_eq_edgeRepC0, edgeRepC0_w1pOfHasDeriv]

@[simp]
theorem edgeTraceL_w1pOfHasDeriv {L : ℝ} (hL : 0 < L) (f f' : ℝ → ℝ)
    (hf : Continuous f) (hf' : Continuous f') (hd : ∀ x, HasDerivAt f (f' x) x) :
    edgeTraceL hL (w1pOfHasDeriv hL f f' hf hf' hd) = f L := by
  rw [edgeTraceL_eq_edgeRepC0, edgeRepC0_w1pOfHasDeriv]

private lemma hasWeakFDerivOn_w22_aux {L : ℝ} (hL : 0 < L) {f f' f'' : ℝ → ℝ}
    (hf : Continuous f) (hf' : Continuous f') (hf'' : Continuous f'')
    (hd1 : ∀ x, HasDerivAt f (f' x) x) (hd2 : ∀ x, HasDerivAt f' (f'' x) x) :
    TauCeti.HasWeakFDerivOn volume (edgeOpen L)
      (TauCeti.Wkp.iteratedGradient 0 (w1pOfHasDeriv hL f f' hf hf' hd1))
      ((memLp_Ioo_of_continuous hL (hf''.smul continuous_const)).toLp
        (fun x ↦ f'' x • ContinuousLinearMap.id ℝ ℝ)) := by
  have hfderiv : fderiv ℝ f' = fun x ↦ f'' x • ContinuousLinearMap.id ℝ ℝ := by
    funext x; ext; rw [(hd2 x).hasFDerivAt.fderiv]; simp [mul_comm]
  have hcont : Continuous (fderiv ℝ f') := by rw [hfderiv]; exact hf''.smul continuous_const
  have hw := TauCeti.hasWeakFDerivOn_of_differentiableOn
    (μ := volume) (Ω := edgeOpen L)
    (hcont.continuousOn.locallyIntegrableOn isOpen_Ioo.measurableSet)
    (fun x _ ↦ (hd2 x).differentiableAt)
  have hgrad : (TauCeti.Wkp.iteratedGradient 0 (w1pOfHasDeriv hL f f' hf hf' hd1) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo 0 L)] f' := by
    rw [TauCeti.Wkp.iteratedGradient_zero (w1pOfHasDeriv hL f f' hf hf' hd1),
      ← edgeDerivL2_eq_gradient]
    exact edgeDerivL2_w1pOfHasDeriv_ae hL f f' hf hf' hd1
  refine (hw.congr_ae hgrad.symm).congr_ae_deriv ?_
  have hmemD : MemLp (fun x ↦ f'' x • ContinuousLinearMap.id ℝ ℝ) 2
      (volume.restrict (Ioo 0 L)) := memLp_Ioo_of_continuous hL (hf''.smul continuous_const)
  filter_upwards [hmemD.coeFn_toLp] with x hx
  change fderiv ℝ f' x = (hmemD.toLp fun x ↦ f'' x • ContinuousLinearMap.id ℝ ℝ) x
  rw [hfderiv, hx]

/-- Lift a twice-differentiable function `f : ℝ → ℝ` with continuous derivatives `f'`, `f''` into
`EdgeH2 L` (`0 < L`). -/
def w22OfHasDeriv2 {L : ℝ} (hL : 0 < L) (f f' f'' : ℝ → ℝ)
    (hf : Continuous f) (hf' : Continuous f') (hf'' : Continuous f'')
    (hd1 : ∀ x, HasDerivAt f (f' x) x) (hd2 : ∀ x, HasDerivAt f' (f'' x) x) : EdgeH2 L :=
  TauCeti.Wkp.mk 0 (w1pOfHasDeriv hL f f' hf hf' hd1)
    ((memLp_Ioo_of_continuous hL (hf''.smul continuous_const)).toLp
      (fun x ↦ f'' x • ContinuousLinearMap.id ℝ ℝ))
    (hasWeakFDerivOn_w22_aux hL hf hf' hf'' hd1 hd2)

/-- `edgeH2ToH1` on `w22OfHasDeriv2` recovers `w1pOfHasDeriv`. -/
theorem edgeH2ToH1_w22OfHasDeriv2 {L : ℝ} (hL : 0 < L) (f f' f'' : ℝ → ℝ)
    (hf : Continuous f) (hf' : Continuous f') (hf'' : Continuous f'')
    (hd1 : ∀ x, HasDerivAt f (f' x) x) (hd2 : ∀ x, HasDerivAt f' (f'' x) x) :
    edgeH2ToH1 L (w22OfHasDeriv2 hL f f' f'' hf hf' hf'' hd1 hd2) =
      w1pOfHasDeriv hL f f' hf hf' hd1 := by
  rw [edgeH2ToH1_def, TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrder_one]
  exact TauCeti.Wkp.lowerOrder_mk 0 (w1pOfHasDeriv hL f f' hf hf' hd1) _ _

/-- `edgeH2DerivH1` on `w22OfHasDeriv2` recovers the `EdgeH1` lift of `f'`. -/
theorem edgeH2DerivH1_w22OfHasDeriv2 {L : ℝ} (hL : 0 < L) (f f' f'' : ℝ → ℝ)
    (hf : Continuous f) (hf' : Continuous f') (hf'' : Continuous f'')
    (hd1 : ∀ x, HasDerivAt f (f' x) x) (hd2 : ∀ x, HasDerivAt f' (f'' x) x) :
    edgeH2DerivH1 L (w22OfHasDeriv2 hL f f' f'' hf hf' hf'' hd1 hd2) =
      w1pOfHasDeriv hL f' f'' hf' hf'' hd2 := by
  refine ext_edgeValueL2 (Lp.ext ?_)
  rw [edgeValueL2_edgeH2DerivH1, edgeH2ToH1_w22OfHasDeriv2]
  exact (edgeDerivL2_w1pOfHasDeriv_ae hL f f' hf hf' hd1).trans
    (edgeValueL2_w1pOfHasDeriv_ae hL f' f'' hf' hf'' hd2).symm

/-- Left-endpoint derivative trace of `w22OfHasDeriv2`. -/
theorem edgeH2DerivTrace0_w22OfHasDeriv2 {L : ℝ} (hL : 0 < L) (f f' f'' : ℝ → ℝ)
    (hf : Continuous f) (hf' : Continuous f') (hf'' : Continuous f'')
    (hd1 : ∀ x, HasDerivAt f (f' x) x) (hd2 : ∀ x, HasDerivAt f' (f'' x) x) :
    edgeH2DerivTrace0 hL (w22OfHasDeriv2 hL f f' f'' hf hf' hf'' hd1 hd2) = f' 0 := by
  rw [edgeH2DerivTrace0_apply, edgeH2DerivH1_w22OfHasDeriv2, edgeTrace0_w1pOfHasDeriv]

/-- Right-endpoint derivative trace of `w22OfHasDeriv2`. -/
theorem edgeH2DerivTraceL_w22OfHasDeriv2 {L : ℝ} (hL : 0 < L) (f f' f'' : ℝ → ℝ)
    (hf : Continuous f) (hf' : Continuous f') (hf'' : Continuous f'')
    (hd1 : ∀ x, HasDerivAt f (f' x) x) (hd2 : ∀ x, HasDerivAt f' (f'' x) x) :
    edgeH2DerivTraceL hL (w22OfHasDeriv2 hL f f' f'' hf hf' hf'' hd1 hd2) = f' L := by
  rw [edgeH2DerivTraceL_apply, edgeH2DerivH1_w22OfHasDeriv2, edgeTraceL_w1pOfHasDeriv]

/-- Almost-everywhere weak second derivative of `w22OfHasDeriv2` on `(0, L)`. -/
theorem edgeSecondDerivL2_w22OfHasDeriv2_ae {L : ℝ} (hL : 0 < L) (f f' f'' : ℝ → ℝ)
    (hf : Continuous f) (hf' : Continuous f') (hf'' : Continuous f'')
    (hd1 : ∀ x, HasDerivAt f (f' x) x) (hd2 : ∀ x, HasDerivAt f' (f'' x) x) :
    edgeSecondDerivL2 L (w22OfHasDeriv2 hL f f' f'' hf hf' hf'' hd1 hd2) =ᵐ[
      volume.restrict (Ioo 0 L)] f'' := by
  rw [← edgeDerivL2_edgeH2DerivH1, edgeH2DerivH1_w22OfHasDeriv2]
  exact edgeDerivL2_w1pOfHasDeriv_ae hL f' f'' hf' hf'' hd2

/-- If `f'' x = c * f x` for all `x`, then `edgeSecondDerivL2 L` of `w22OfHasDeriv2` equals
`c • edgeValueL2 L (w1pOfHasDeriv ...)`. -/
theorem edgeSecondDerivL2_w22OfHasDeriv2_eq_smul {L : ℝ} (hL : 0 < L) (f f' f'' : ℝ → ℝ)
    (hf : Continuous f) (hf' : Continuous f') (hf'' : Continuous f'')
    (hd1 : ∀ x, HasDerivAt f (f' x) x) (hd2 : ∀ x, HasDerivAt f' (f'' x) x)
    (c : ℝ) (hc : ∀ x, f'' x = c * f x) :
    edgeSecondDerivL2 L (w22OfHasDeriv2 hL f f' f'' hf hf' hf'' hd1 hd2) =
      c • edgeValueL2 L (w1pOfHasDeriv hL f f' hf hf' hd1) := by
  apply Lp.ext
  filter_upwards [edgeSecondDerivL2_w22OfHasDeriv2_ae hL f f' f'' hf hf' hf'' hd1 hd2,
    Lp.coeFn_smul c (edgeValueL2 L (w1pOfHasDeriv hL f f' hf hf' hd1)),
    edgeValueL2_w1pOfHasDeriv_ae hL f f' hf hf' hd1] with x h1 h2 h3
  rw [h1, hc x, h2, Pi.smul_apply, h3, smul_eq_mul]

/-! ### Concrete `EdgeH1` and `EdgeH2` profiles -/

/-- The sine profile `x ↦ sin(ω x)` lifted into `EdgeH1 L`. -/
def w1pSin {L : ℝ} (hL : 0 < L) (ω : ℝ) : EdgeH1 L :=
  w1pOfHasDeriv hL (fun x ↦ Real.sin (ω * x)) (fun x ↦ ω * Real.cos (ω * x))
    (by fun_prop) (by fun_prop) fun x ↦
      ((Real.hasDerivAt_sin (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)).congr_deriv (by ring)

/-- The sine profile `x ↦ sin(ω x)` lifted into `EdgeH2 L`. -/
def w22Sin {L : ℝ} (hL : 0 < L) (ω : ℝ) : EdgeH2 L :=
  w22OfHasDeriv2 hL (fun x ↦ Real.sin (ω * x)) (fun x ↦ ω * Real.cos (ω * x))
    (fun x ↦ -(ω ^ 2 * Real.sin (ω * x))) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun x ↦ ((Real.hasDerivAt_sin (ω * x)).comp x
      ((hasDerivAt_id x).const_mul ω)).congr_deriv (by ring))
    (fun x ↦ (((Real.hasDerivAt_cos (ω * x)).comp x
      ((hasDerivAt_id x).const_mul ω)).const_mul ω).congr_deriv (by ring))

/-- `edgeH2ToH1` on `w22Sin` recovers `w1pSin`. -/
theorem edgeH2ToH1_w22Sin {L : ℝ} (hL : 0 < L) (ω : ℝ) :
    edgeH2ToH1 L (w22Sin hL ω) = w1pSin hL ω :=
  edgeH2ToH1_w22OfHasDeriv2 _ _ _ _ _ _ _ _ _

@[simp]
theorem edgeRepC0_w1pSin {L : ℝ} (hL : 0 < L) (ω : ℝ) (t : Icc 0 L) :
    edgeRepC0 hL (w1pSin hL ω) t = Real.sin (ω * t.val) :=
  edgeRepC0_w1pOfHasDeriv _ _ _ _ _ _ t

@[simp]
theorem edgeTrace0_w1pSin {L : ℝ} (hL : 0 < L) (ω : ℝ) :
    edgeTrace0 hL (w1pSin hL ω) = 0 := by simp [w1pSin]

@[simp]
theorem edgeTraceL_w1pSin {L : ℝ} (hL : 0 < L) (ω : ℝ) :
    edgeTraceL hL (w1pSin hL ω) = Real.sin (ω * L) := by simp [w1pSin]

/-- Left-endpoint derivative trace of `w22Sin`. -/
theorem edgeH2DerivTrace0_w22Sin {L : ℝ} (hL : 0 < L) (ω : ℝ) :
    edgeH2DerivTrace0 hL (w22Sin hL ω) = ω := by
  rw [w22Sin, edgeH2DerivTrace0_w22OfHasDeriv2]; simp

/-- Right-endpoint derivative trace of `w22Sin`. -/
theorem edgeH2DerivTraceL_w22Sin {L : ℝ} (hL : 0 < L) (ω : ℝ) :
    edgeH2DerivTraceL hL (w22Sin hL ω) = ω * Real.cos (ω * L) := by
  rw [w22Sin, edgeH2DerivTraceL_w22OfHasDeriv2]

/-- Weak second derivative of `w22Sin`. -/
theorem edgeSecondDerivL2_w22Sin {L : ℝ} (hL : 0 < L) (ω : ℝ) :
    edgeSecondDerivL2 L (w22Sin hL ω) = -(ω ^ 2) • edgeValueL2 L (w1pSin hL ω) := by
  rw [w22Sin, w1pSin]
  simpa [neg_smul] using
    edgeSecondDerivL2_w22OfHasDeriv2_eq_smul hL _ _ _ _ _ _ _ _ (-(ω ^ 2)) fun _ ↦ by ring

theorem edgeValueL2_w1pSin_ae {L : ℝ} (hL : 0 < L) (ω : ℝ) :
    edgeValueL2 L (w1pSin hL ω) =ᵐ[volume.restrict (Ioo 0 L)] fun x ↦ Real.sin (ω * x) :=
  edgeValueL2_w1pOfHasDeriv_ae _ _ _ _ _ _

theorem edgeDerivL2_w1pSin_ae {L : ℝ} (hL : 0 < L) (ω : ℝ) :
    edgeDerivL2 L (w1pSin hL ω) =ᵐ[volume.restrict (Ioo 0 L)] fun x ↦ ω * Real.cos (ω * x) :=
  edgeDerivL2_w1pOfHasDeriv_ae _ _ _ _ _ _

/-- The shifted cosine profile `x ↦ cos(ω (x - c))` lifted into `EdgeH1 L`. -/
def w1pCosSub {L : ℝ} (hL : 0 < L) (ω c : ℝ) : EdgeH1 L :=
  w1pOfHasDeriv hL (fun x ↦ Real.cos (ω * (x - c))) (fun x ↦ -(ω * Real.sin (ω * (x - c))))
    (by fun_prop) (by fun_prop) fun x ↦
      ((((hasDerivAt_id' x).sub_const c).const_mul ω).cos).congr_deriv (by ring)

/-- The shifted cosine profile `x ↦ cos(ω (x - c))` lifted into `EdgeH2 L`. -/
def w22CosSub {L : ℝ} (hL : 0 < L) (ω c : ℝ) : EdgeH2 L :=
  w22OfHasDeriv2 hL (fun x ↦ Real.cos (ω * (x - c))) (fun x ↦ -(ω * Real.sin (ω * (x - c))))
    (fun x ↦ -(ω ^ 2 * Real.cos (ω * (x - c)))) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun x ↦ ((((hasDerivAt_id' x).sub_const c).const_mul ω).cos).congr_deriv (by ring))
    (fun x ↦ ((((((hasDerivAt_id' x).sub_const c).const_mul ω).sin).const_mul ω).neg).congr_deriv
      (by ring))

/-- `edgeH2ToH1` on `w22CosSub` recovers `w1pCosSub`. -/
theorem edgeH2ToH1_w22CosSub {L : ℝ} (hL : 0 < L) (ω c : ℝ) :
    edgeH2ToH1 L (w22CosSub hL ω c) = w1pCosSub hL ω c :=
  edgeH2ToH1_w22OfHasDeriv2 _ _ _ _ _ _ _ _ _

@[simp]
theorem edgeRepC0_w1pCosSub {L : ℝ} (hL : 0 < L) (ω c : ℝ) (t : Icc 0 L) :
    edgeRepC0 hL (w1pCosSub hL ω c) t = Real.cos (ω * (t.val - c)) :=
  edgeRepC0_w1pOfHasDeriv _ _ _ _ _ _ t

@[simp]
theorem edgeTrace0_w1pCosSub {L : ℝ} (hL : 0 < L) (ω c : ℝ) :
    edgeTrace0 hL (w1pCosSub hL ω c) = Real.cos (ω * c) := by
  rw [w1pCosSub, edgeTrace0_w1pOfHasDeriv]; simp [mul_neg]

@[simp]
theorem edgeTraceL_w1pCosSub {L : ℝ} (hL : 0 < L) (ω c : ℝ) :
    edgeTraceL hL (w1pCosSub hL ω c) = Real.cos (ω * (L - c)) := by
  rw [w1pCosSub, edgeTraceL_w1pOfHasDeriv]

/-- Left-endpoint derivative trace of `w22CosSub`. -/
theorem edgeH2DerivTrace0_w22CosSub {L : ℝ} (hL : 0 < L) (ω c : ℝ) :
    edgeH2DerivTrace0 hL (w22CosSub hL ω c) = ω * Real.sin (ω * c) := by
  rw [w22CosSub, edgeH2DerivTrace0_w22OfHasDeriv2]; simp [mul_neg]

/-- Right-endpoint derivative trace of `w22CosSub`. -/
theorem edgeH2DerivTraceL_w22CosSub {L : ℝ} (hL : 0 < L) (ω c : ℝ) :
    edgeH2DerivTraceL hL (w22CosSub hL ω c) = -(ω * Real.sin (ω * (L - c))) := by
  rw [w22CosSub, edgeH2DerivTraceL_w22OfHasDeriv2]

/-- Weak second derivative of `w22CosSub`. -/
theorem edgeSecondDerivL2_w22CosSub {L : ℝ} (hL : 0 < L) (ω c : ℝ) :
    edgeSecondDerivL2 L (w22CosSub hL ω c) = -(ω ^ 2) • edgeValueL2 L (w1pCosSub hL ω c) := by
  rw [w22CosSub, w1pCosSub]
  simpa [neg_smul] using
    edgeSecondDerivL2_w22OfHasDeriv2_eq_smul hL _ _ _ _ _ _ _ _ (-(ω ^ 2)) fun _ ↦ by ring

theorem edgeValueL2_w1pCosSub_ae {L : ℝ} (hL : 0 < L) (ω c : ℝ) :
    edgeValueL2 L (w1pCosSub hL ω c) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ Real.cos (ω * (x - c)) :=
  edgeValueL2_w1pOfHasDeriv_ae _ _ _ _ _ _

theorem edgeDerivL2_w1pCosSub_ae {L : ℝ} (hL : 0 < L) (ω c : ℝ) :
    edgeDerivL2 L (w1pCosSub hL ω c) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ -(ω * Real.sin (ω * (x - c))) :=
  edgeDerivL2_w1pOfHasDeriv_ae _ _ _ _ _ _

/-- The hyperbolic sine profile `x ↦ sinh(κ x)` lifted into `EdgeH1 L`. -/
def w1pSinh {L : ℝ} (hL : 0 < L) (κ : ℝ) : EdgeH1 L :=
  w1pOfHasDeriv hL (fun x ↦ Real.sinh (κ * x)) (fun x ↦ κ * Real.cosh (κ * x))
    (by fun_prop) (by fun_prop) fun x ↦
      ((Real.hasDerivAt_sinh (κ * x)).comp x ((hasDerivAt_id x).const_mul κ)).congr_deriv (by ring)

/-- The hyperbolic sine profile `x ↦ sinh(κ x)` lifted into `EdgeH2 L`. -/
def w22Sinh {L : ℝ} (hL : 0 < L) (κ : ℝ) : EdgeH2 L :=
  w22OfHasDeriv2 hL (fun x ↦ Real.sinh (κ * x)) (fun x ↦ κ * Real.cosh (κ * x))
    (fun x ↦ κ ^ 2 * Real.sinh (κ * x)) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun x ↦ ((Real.hasDerivAt_sinh (κ * x)).comp x
      ((hasDerivAt_id x).const_mul κ)).congr_deriv (by ring))
    (fun x ↦ (((Real.hasDerivAt_cosh (κ * x)).comp x
      ((hasDerivAt_id x).const_mul κ)).const_mul κ).congr_deriv (by ring))

/-- `edgeH2ToH1` on `w22Sinh` recovers `w1pSinh`. -/
theorem edgeH2ToH1_w22Sinh {L : ℝ} (hL : 0 < L) (κ : ℝ) :
    edgeH2ToH1 L (w22Sinh hL κ) = w1pSinh hL κ :=
  edgeH2ToH1_w22OfHasDeriv2 _ _ _ _ _ _ _ _ _

@[simp]
theorem edgeRepC0_w1pSinh {L : ℝ} (hL : 0 < L) (κ : ℝ) (t : Icc 0 L) :
    edgeRepC0 hL (w1pSinh hL κ) t = Real.sinh (κ * t.val) :=
  edgeRepC0_w1pOfHasDeriv _ _ _ _ _ _ t

@[simp]
theorem edgeTrace0_w1pSinh {L : ℝ} (hL : 0 < L) (κ : ℝ) :
    edgeTrace0 hL (w1pSinh hL κ) = 0 := by rw [w1pSinh, edgeTrace0_w1pOfHasDeriv]; simp

@[simp]
theorem edgeTraceL_w1pSinh {L : ℝ} (hL : 0 < L) (κ : ℝ) :
    edgeTraceL hL (w1pSinh hL κ) = Real.sinh (κ * L) := by rw [w1pSinh, edgeTraceL_w1pOfHasDeriv]

/-- Left-endpoint derivative trace of `w22Sinh`. -/
theorem edgeH2DerivTrace0_w22Sinh {L : ℝ} (hL : 0 < L) (κ : ℝ) :
    edgeH2DerivTrace0 hL (w22Sinh hL κ) = κ := by
  rw [w22Sinh, edgeH2DerivTrace0_w22OfHasDeriv2]; simp

/-- Right-endpoint derivative trace of `w22Sinh`. -/
theorem edgeH2DerivTraceL_w22Sinh {L : ℝ} (hL : 0 < L) (κ : ℝ) :
    edgeH2DerivTraceL hL (w22Sinh hL κ) = κ * Real.cosh (κ * L) := by
  rw [w22Sinh, edgeH2DerivTraceL_w22OfHasDeriv2]

/-- Weak second derivative of `w22Sinh`. -/
theorem edgeSecondDerivL2_w22Sinh {L : ℝ} (hL : 0 < L) (κ : ℝ) :
    edgeSecondDerivL2 L (w22Sinh hL κ) = (κ ^ 2) • edgeValueL2 L (w1pSinh hL κ) :=
  edgeSecondDerivL2_w22OfHasDeriv2_eq_smul hL _ _ _ _ _ _ _ _ (κ ^ 2) fun _ ↦ rfl

theorem edgeValueL2_w1pSinh_ae {L : ℝ} (hL : 0 < L) (κ : ℝ) :
    edgeValueL2 L (w1pSinh hL κ) =ᵐ[volume.restrict (Ioo 0 L)] fun x ↦ Real.sinh (κ * x) :=
  edgeValueL2_w1pOfHasDeriv_ae _ _ _ _ _ _

theorem edgeDerivL2_w1pSinh_ae {L : ℝ} (hL : 0 < L) (κ : ℝ) :
    edgeDerivL2 L (w1pSinh hL κ) =ᵐ[volume.restrict (Ioo 0 L)] fun x ↦ κ * Real.cosh (κ * x) :=
  edgeDerivL2_w1pOfHasDeriv_ae _ _ _ _ _ _

/-- The shifted hyperbolic cosine profile `x ↦ cosh(κ (x - c))` lifted into `EdgeH1 L`. -/
def w1pCoshSub {L : ℝ} (hL : 0 < L) (κ c : ℝ) : EdgeH1 L :=
  w1pOfHasDeriv hL (fun x ↦ Real.cosh (κ * (x - c))) (fun x ↦ κ * Real.sinh (κ * (x - c)))
    (by fun_prop) (by fun_prop) fun x ↦
      ((((hasDerivAt_id' x).sub_const c).const_mul κ).cosh).congr_deriv (by ring)

/-- The shifted hyperbolic cosine profile `x ↦ cosh(κ (x - c))` lifted into `EdgeH2 L`. -/
def w22CoshSub {L : ℝ} (hL : 0 < L) (κ c : ℝ) : EdgeH2 L :=
  w22OfHasDeriv2 hL (fun x ↦ Real.cosh (κ * (x - c))) (fun x ↦ κ * Real.sinh (κ * (x - c)))
    (fun x ↦ κ ^ 2 * Real.cosh (κ * (x - c))) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun x ↦ ((((hasDerivAt_id' x).sub_const c).const_mul κ).cosh).congr_deriv (by ring))
    (fun x ↦ (((((hasDerivAt_id' x).sub_const c).const_mul κ).sinh).const_mul κ).congr_deriv
      (by ring))

/-- `edgeH2ToH1` on `w22CoshSub` recovers `w1pCoshSub`. -/
theorem edgeH2ToH1_w22CoshSub {L : ℝ} (hL : 0 < L) (κ c : ℝ) :
    edgeH2ToH1 L (w22CoshSub hL κ c) = w1pCoshSub hL κ c :=
  edgeH2ToH1_w22OfHasDeriv2 _ _ _ _ _ _ _ _ _

@[simp]
theorem edgeRepC0_w1pCoshSub {L : ℝ} (hL : 0 < L) (κ c : ℝ) (t : Icc 0 L) :
    edgeRepC0 hL (w1pCoshSub hL κ c) t = Real.cosh (κ * (t.val - c)) :=
  edgeRepC0_w1pOfHasDeriv _ _ _ _ _ _ t

@[simp]
theorem edgeTrace0_w1pCoshSub {L : ℝ} (hL : 0 < L) (κ c : ℝ) :
    edgeTrace0 hL (w1pCoshSub hL κ c) = Real.cosh (κ * c) := by
  rw [w1pCoshSub, edgeTrace0_w1pOfHasDeriv]; simp [mul_neg]

@[simp]
theorem edgeTraceL_w1pCoshSub {L : ℝ} (hL : 0 < L) (κ c : ℝ) :
    edgeTraceL hL (w1pCoshSub hL κ c) = Real.cosh (κ * (L - c)) := by
  rw [w1pCoshSub, edgeTraceL_w1pOfHasDeriv]

/-- Left-endpoint derivative trace of `w22CoshSub`. -/
theorem edgeH2DerivTrace0_w22CoshSub {L : ℝ} (hL : 0 < L) (κ c : ℝ) :
    edgeH2DerivTrace0 hL (w22CoshSub hL κ c) = -(κ * Real.sinh (κ * c)) := by
  rw [w22CoshSub, edgeH2DerivTrace0_w22OfHasDeriv2]; simp [mul_neg]

/-- Right-endpoint derivative trace of `w22CoshSub`. -/
theorem edgeH2DerivTraceL_w22CoshSub {L : ℝ} (hL : 0 < L) (κ c : ℝ) :
    edgeH2DerivTraceL hL (w22CoshSub hL κ c) = κ * Real.sinh (κ * (L - c)) := by
  rw [w22CoshSub, edgeH2DerivTraceL_w22OfHasDeriv2]

/-- Weak second derivative of `w22CoshSub`. -/
theorem edgeSecondDerivL2_w22CoshSub {L : ℝ} (hL : 0 < L) (κ c : ℝ) :
    edgeSecondDerivL2 L (w22CoshSub hL κ c) = (κ ^ 2) • edgeValueL2 L (w1pCoshSub hL κ c) :=
  edgeSecondDerivL2_w22OfHasDeriv2_eq_smul hL _ _ _ _ _ _ _ _ (κ ^ 2) fun _ ↦ rfl

theorem edgeValueL2_w1pCoshSub_ae {L : ℝ} (hL : 0 < L) (κ c : ℝ) :
    edgeValueL2 L (w1pCoshSub hL κ c) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ Real.cosh (κ * (x - c)) :=
  edgeValueL2_w1pOfHasDeriv_ae _ _ _ _ _ _

theorem edgeDerivL2_w1pCoshSub_ae {L : ℝ} (hL : 0 < L) (κ c : ℝ) :
    edgeDerivL2 L (w1pCoshSub hL κ c) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ κ * Real.sinh (κ * (x - c)) :=
  edgeDerivL2_w1pOfHasDeriv_ae _ _ _ _ _ _

/-- The affine profile `x ↦ a x + b` lifted into `EdgeH1 L`. -/
def w1pAffine {L : ℝ} (hL : 0 < L) (a b : ℝ) : EdgeH1 L :=
  w1pOfHasDeriv hL (fun x ↦ a * x + b) (fun _ ↦ a) (by fun_prop) continuous_const fun x ↦
    (((hasDerivAt_id x).const_mul a).add_const b).congr_deriv (by ring)

/-- The affine profile `x ↦ a x + b` lifted into `EdgeH2 L`. -/
def w22Affine {L : ℝ} (hL : 0 < L) (a b : ℝ) : EdgeH2 L :=
  w22OfHasDeriv2 hL (fun x ↦ a * x + b) (fun _ ↦ a) (fun _ ↦ 0)
    (by fun_prop) continuous_const continuous_const
    (fun x ↦ (((hasDerivAt_id x).const_mul a).add_const b).congr_deriv (by ring))
    (fun x ↦ hasDerivAt_const x a)

/-- `edgeH2ToH1` on `w22Affine` recovers `w1pAffine`. -/
theorem edgeH2ToH1_w22Affine {L : ℝ} (hL : 0 < L) (a b : ℝ) :
    edgeH2ToH1 L (w22Affine hL a b) = w1pAffine hL a b :=
  edgeH2ToH1_w22OfHasDeriv2 _ _ _ _ _ _ _ _ _

@[simp]
theorem edgeRepC0_w1pAffine {L : ℝ} (hL : 0 < L) (a b : ℝ) (t : Icc 0 L) :
    edgeRepC0 hL (w1pAffine hL a b) t = a * t.val + b :=
  edgeRepC0_w1pOfHasDeriv _ _ _ _ _ _ t

@[simp]
theorem edgeTrace0_w1pAffine {L : ℝ} (hL : 0 < L) (a b : ℝ) :
    edgeTrace0 hL (w1pAffine hL a b) = b := by rw [w1pAffine, edgeTrace0_w1pOfHasDeriv]; simp

@[simp]
theorem edgeTraceL_w1pAffine {L : ℝ} (hL : 0 < L) (a b : ℝ) :
    edgeTraceL hL (w1pAffine hL a b) = a * L + b := by rw [w1pAffine, edgeTraceL_w1pOfHasDeriv]

/-- Left-endpoint derivative trace of `w22Affine`. -/
theorem edgeH2DerivTrace0_w22Affine {L : ℝ} (hL : 0 < L) (a b : ℝ) :
    edgeH2DerivTrace0 hL (w22Affine hL a b) = a := by
  rw [w22Affine, edgeH2DerivTrace0_w22OfHasDeriv2]

/-- Right-endpoint derivative trace of `w22Affine`. -/
theorem edgeH2DerivTraceL_w22Affine {L : ℝ} (hL : 0 < L) (a b : ℝ) :
    edgeH2DerivTraceL hL (w22Affine hL a b) = a := by
  rw [w22Affine, edgeH2DerivTraceL_w22OfHasDeriv2]

/-- Weak second derivative of `w22Affine`. -/
theorem edgeSecondDerivL2_w22Affine {L : ℝ} (hL : 0 < L) (a b : ℝ) :
    edgeSecondDerivL2 L (w22Affine hL a b) = 0 := by
  rw [w22Affine]
  simpa using edgeSecondDerivL2_w22OfHasDeriv2_eq_smul hL (fun x ↦ a * x + b) (fun _ ↦ a)
    (fun _ ↦ 0) (by fun_prop) continuous_const continuous_const
    (fun x ↦ (((hasDerivAt_id x).const_mul a).add_const b).congr_deriv (by ring))
    (fun x ↦ hasDerivAt_const x a) 0 (fun _ ↦ by simp)

theorem edgeValueL2_w1pAffine_ae {L : ℝ} (hL : 0 < L) (a b : ℝ) :
    edgeValueL2 L (w1pAffine hL a b) =ᵐ[volume.restrict (Ioo 0 L)] fun x ↦ a * x + b :=
  edgeValueL2_w1pOfHasDeriv_ae _ _ _ _ _ _

theorem edgeDerivL2_w1pAffine_ae {L : ℝ} (hL : 0 < L) (a b : ℝ) :
    edgeDerivL2 L (w1pAffine hL a b) =ᵐ[volume.restrict (Ioo 0 L)] fun _ ↦ a :=
  edgeDerivL2_w1pOfHasDeriv_ae _ _ _ _ _ _

end Papers.arxiv_2407_06661
