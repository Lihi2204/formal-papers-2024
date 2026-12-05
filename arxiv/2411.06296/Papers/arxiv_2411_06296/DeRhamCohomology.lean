module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alice Petrov, "The Essence of de Rham
   Cohomology", arXiv:2411.06296, https://arxiv.org/abs/2411.06296. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Connected.LocallyConnected
public import TauCeti.Geometry.Manifold.DeRham.Algebra
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
public import TauCeti.Geometry.Manifold.DeRham.DegreeZero
public import TauCeti.Geometry.Manifold.DeRham.Map
public import TauCeti.Geometry.Manifold.DeRham.Wedge
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.SmoothSingular.Chains
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham
public import TauCeti.Geometry.Manifold.SmoothSingular.Stokes

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.Alternating.Topology
import TauCeti.Geometry.Manifold.ContMDiff.OnSubset
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# De Rham Cohomology

This module formalizes Section 2 (`\label{section:derham}`, *De Rham Cohomology*) of Alice Petrov,
*The Essence of de Rham Cohomology* (`arXiv:2411.06296`), using canonical manifold, differential
form, de Rham cohomology, and smooth singular chain carriers from `Mathlib` and `TauCeti`.

## Main declarations

### Preamble: the punctured plane, Stokes' theorem, and exact one-forms
* `Papers.arxiv_2411_06296.puncturedPlane`: the punctured plane `ℝ² \ {0}` as an open
  submanifold of `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2411_06296.puncturedPlaneAngularForm` and
  `Papers.arxiv_2411_06296.puncturedPlaneAngularClosedForm`: the smooth closed `1`-form
  `(-y / (x² + y²)) dx + (x / (x² + y²)) dy` on `ℝ² \ {0}`.
* `Papers.arxiv_2411_06296.mpullback_circleToPuncturedPlane_angularForm`: pullback of the
  punctured-plane angular form along `S¹ ↪ ℝ² \ {0}` coincides with `circleAngularForm`.
* `Papers.arxiv_2411_06296.pathIntegral_puncturedPlaneAngularForm_unitCircle`,
  `Papers.arxiv_2411_06296.unitCircleCycle`,
  `Papers.arxiv_2411_06296.integrationCochain_puncturedPlaneAngularForm_unitCircleCycle`:
  the integral of the angular form around the unit circle (both as a path integral and over a
  smooth singular `1`-cycle) equals `2π ≠ 0`.
* `Papers.arxiv_2411_06296.puncturedPlaneAngularForm_notMem_exactForms`,
  `Papers.arxiv_2411_06296.deRhamCohomology_mk_puncturedPlaneAngularClosedForm_ne_zero`,
  `Papers.arxiv_2411_06296.not_boundary_of_closedForm_integral_ne_zero`,
  `Papers.arxiv_2411_06296.unitCircleCycle_not_boundary`:
  the angular form is closed but not exact, its cohomology class is nonzero, and no smooth
  `2`-chain bounds a `1`-chain on which a closed `1`-form has nonzero integral (in particular, the
  unit circle cycle does not bound a smooth `2`-chain in `ℝ² \ {0}`).
* `Papers.arxiv_2411_06296.exactOneForm_integral_cycle_eq_zero`,
  `Papers.arxiv_2411_06296.chainIntegral_mextDeriv_split_eq_zero`,
  `Papers.arxiv_2411_06296.integrationCochain_mextDeriv_split_eq_zero`:
  exact `1`-forms integrate to `0` over smooth `1`-cycles, including the explicit splitting
  `C = C₁ + C₂` between two points `p` and `q`.

### De Rham cohomology definitions and basic structures
* `Papers.arxiv_2411_06296.mextDeriv_comp_mextDeriv_eq_zero`,
  `Papers.arxiv_2411_06296.exactForms_subset_closedForms`,
  `Papers.arxiv_2411_06296.deRhamCohomology_mk_eq_iff`,
  `Papers.arxiv_2411_06296.deRhamCohomology_mk_of_exact`,
  `Papers.arxiv_2411_06296.compactlySupportedDeRhamCohomology_mk_eq_iff`,
  `Papers.arxiv_2411_06296.deRhamAlgebra_of_mul_of`,
  `Papers.arxiv_2411_06296.deRhamAlgebra_graded_comm`,
  `Papers.arxiv_2411_06296.deRhamAlgebra_eq_sum_range`,
  `Papers.arxiv_2411_06296.diffeomorphismInvariance`,
  `Papers.arxiv_2411_06296.deRhamAlgebraEquivOfDiffeomorph`.

### Connected components, top-degree vanishing, and the real line
* `Papers.arxiv_2411_06296.locallyConstantEquivConnectedComponents`,
  `Papers.arxiv_2411_06296.deRhamCohomologyZeroEquivConnectedComponents`,
  `Papers.arxiv_2411_06296.deRhamCohomologyZeroEquivFin`,
  `Papers.arxiv_2411_06296.prop_2_1_counting_connected_components`,
  `Papers.arxiv_2411_06296.finrank_deRhamCohomology_zero_eq_card_connectedComponents`.
* `Papers.arxiv_2411_06296.cor_2_1_1_connected_degree_zero`.
* `Papers.arxiv_2411_06296.subsingleton_smoothForm_of_dim_lt`,
  `Papers.arxiv_2411_06296.prop_2_2_vanishing_above_dim`.
* `Papers.arxiv_2411_06296.realLineAntiderivative`,
  `Papers.arxiv_2411_06296.example_real_line_H0`,
  `Papers.arxiv_2411_06296.example_real_line_H1`,
  `Papers.arxiv_2411_06296.example_real_line_cohomology`,
  `Papers.arxiv_2411_06296.example_real_line_finrank`.

## Source correspondence

- `sections/1-de_rham_cohomology.tex`:
  - Subsection *Preamble* (lines 7–78): punctured plane angular `1`-form, Stokes' theorem on local
    boundaries vs. global cycles, non-exactness of the angular `1`-form, exact `1`-forms over
    closed `1`-chains and two-segment splitting `C = C₁ + C₂`.
  - Subsection *De Rham Cohomology* (lines 79–177): skew-commutativity of the wedge product,
    antiderivation property and `d² = 0`, pullback naturality, `Z^k(M)`, `B^k(M)`, `H^k(M)`,
    compactly supported `H^k_c(M)`, graded cohomology ring `H^*(M)`, diffeomorphism invariance.
  - Subsection *Some Basic Properties* (lines 178–222): Proposition 2.1 (counting connected
    components), Corollary 2.1.1 (connected `H⁰`), Proposition 2.2 (vanishing above dimension),
    and the real-line example `H^k(ℝ¹)` via explicit antiderivatives.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_06296

open CategoryTheory MeasureTheory Opposite Simplicial TopologicalSpace Topology TauCeti
open scoped ContDiff DirectSum Manifold

/-! ### Preamble: Punctured Plane, Stokes' Theorem, and Exact One-Forms -/

section PuncturedPlane

attribute [local instance] finrank_real_complex_fact'

/-- The punctured plane `ℝ² \ {0}` as an open subset of `EuclideanSpace ℝ (Fin 2)`. -/
def puncturedPlane : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{(0 : EuclideanSpace ℝ (Fin 2))}ᶜ, isOpen_compl_singleton⟩

/-- Membership in the punctured plane is non-vanishing in `ℝ²`. -/
@[simp]
theorem mem_puncturedPlane_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ puncturedPlane ↔ z ≠ 0 := by
  rw [puncturedPlane]
  rfl

/-- On the punctured plane, the squared Euclidean norm `x² + y²` is strictly positive. -/
theorem puncturedPlane_sq_add_sq_pos (p : ↥puncturedPlane) :
    0 < (p.1 0) ^ 2 + (p.1 1) ^ 2 := by
  have hne : p.1 ≠ 0 := (mem_puncturedPlane_iff).mp p.2
  have hpos : 0 < ‖p.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hnorm : ‖p.1‖ ^ 2 = (p.1 0) ^ 2 + (p.1 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  rwa [← hnorm]

/-- On the punctured plane, `x² + y² ≠ 0`. -/
theorem puncturedPlane_sq_add_sq_ne_zero (p : ↥puncturedPlane) :
    (p.1 0) ^ 2 + (p.1 1) ^ 2 ≠ 0 :=
  (puncturedPlane_sq_add_sq_pos p).ne'

/-- Coordinate projection `EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ`. -/
private def proj2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

/-- Ambient flat formula on `ℝ²` for the angular `1`-form
`(-y / (x² + y²)) dx + (x / (x² + y²)) dy`. -/
private def ambientAngularForm :
    RoughForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 1 :=
  fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 2)) ℝ (0 : Fin 1)
    ((-(z 1) / ((z 0) ^ 2 + (z 1) ^ 2)) • proj2 0 +
      ((z 0) / ((z 0) ^ 2 + (z 1) ^ 2)) • proj2 1)

private theorem ambientAngularForm_apply (z : EuclideanSpace ℝ (Fin 2))
    (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    ambientAngularForm z v =
      -(z 1) / ((z 0) ^ 2 + (z 1) ^ 2) * v 0 0 +
        (z 0) / ((z 0) ^ 2 + (z 1) ^ 2) * v 0 1 := by
  (rfl)

private theorem contDiffAt_ambientAngularForm {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    ContDiffAt ℝ (E := EuclideanSpace ℝ (Fin 2))
      (F := EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) ∞ ambientAngularForm z := by
  have hden : (z 0) ^ 2 + (z 1) ^ 2 ≠ 0 :=
    puncturedPlane_sq_add_sq_ne_zero ⟨z, (mem_puncturedPlane_iff).mpr hz⟩
  have h0 : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) z :=
    (proj2 0).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) z :=
    (proj2 1).contDiff.contDiffAt
  have hr2 : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0) ^ 2 + (w 1) ^ 2) z :=
    (h0.pow 2).add (h1.pow 2)
  have hP : ContDiffAt ℝ ∞
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ -(w 1) / ((w 0) ^ 2 + (w 1) ^ 2)) z :=
    h1.neg.div hr2 hden
  have hQ : ContDiffAt ℝ ∞
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0) / ((w 0) ^ 2 + (w 1) ^ 2)) z :=
    h0.div hr2 hden
  refine (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin 2)) (F := ℝ) (0 : Fin 1)).contDiff.contDiffAt.comp z ?_
  exact (hP.smul contDiffAt_const).add (hQ.smul contDiffAt_const)

private theorem contMDiffAt_ambientAngularForm {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) y
        (ambientAngularForm y)) z := by
  refine contMDiffAt_form_of_contDiffWithinAt_inChartAt_self ?_
  rw [RoughForm.inChartAt_modelSpace]
  exact (contDiffAt_ambientAngularForm hz).contDiffWithinAt

private theorem extDeriv_ambientAngularForm_eq_zero {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    extDeriv (E := EuclideanSpace ℝ (Fin 2)) (F := ℝ) ambientAngularForm z = 0 := by
  have hden : (z 0) ^ 2 + (z 1) ^ 2 ≠ 0 :=
    puncturedPlane_sq_add_sq_ne_zero ⟨z, (mem_puncturedPlane_iff).mpr hz⟩
  set x := z 0
  set y := z 1
  set r2 := x ^ 2 + y ^ 2
  have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) (proj2 0) z :=
    (proj2 0).hasFDerivAt
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) (proj2 1) z :=
    (proj2 1).hasFDerivAt
  have hr2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0) ^ 2 + (w 1) ^ 2)
      (((2 : ℝ) * x) • proj2 0 + ((2 : ℝ) * y) • proj2 1) z := by
    have h0sq := h0.pow 2
    have h1sq := h1.pow 2
    simpa [x, y, pow_one, mul_comm, mul_assoc] using h0sq.fun_add h1sq
  have hinv : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ((w 0) ^ 2 + (w 1) ^ 2)⁻¹)
      ((-(r2 ^ 2)⁻¹) • (((2 : ℝ) * x) • proj2 0 + ((2 : ℝ) * y) • proj2 1)) z := by
    have h := (hasFDerivAt_inv hden).comp z hr2
    refine h.congr_fderiv ?_
    ext u
    simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, r2, x, y]
    ring
  set dP := (-y) • ((-(r2 ^ 2)⁻¹) • (((2 : ℝ) * x) • proj2 0 + ((2 : ℝ) * y) • proj2 1)) +
      r2⁻¹ • (-proj2 1)
  set dQ := x • ((-(r2 ^ 2)⁻¹) • (((2 : ℝ) * x) • proj2 0 + ((2 : ℝ) * y) • proj2 1)) +
      r2⁻¹ • proj2 0
  have hP : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦
      -(w 1) / ((w 0) ^ 2 + (w 1) ^ 2)) dP z := by
    simpa only [div_eq_mul_inv, x, y, r2] using h1.fun_neg.fun_mul hinv
  have hQ : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦
      (w 0) / ((w 0) ^ 2 + (w 1) ^ 2)) dQ z := by
    simpa only [div_eq_mul_inv, x, y, r2] using h0.fun_mul hinv
  have hlin : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 2) ↦
        (-(w 1) / ((w 0) ^ 2 + (w 1) ^ 2)) • proj2 0 +
          ((w 0) / ((w 0) ^ 2 + (w 1) ^ 2)) • proj2 1)
      (dP.smulRight (proj2 0) + dQ.smulRight (proj2 1)) z :=
    (hP.smul_const (proj2 0)).fun_add (hQ.smul_const (proj2 1))
  have hF : HasFDerivAt
      (ambientAngularForm : EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ))
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin 2)) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap.comp
        (dP.smulRight (proj2 0) + dQ.smulRight (proj2 1))) z :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin 2)) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap.hasFDerivAt.comp
      z hlin
  let angForm : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
    ambientAngularForm
  have hangForm : HasFDerivAt angForm
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin 2)) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap.comp
        (dP.smulRight (proj2 0) + dQ.smulRight (proj2 1))) z := hF
  have hzero : extDeriv angForm z = 0 := by
    ext v
    have hv : v = ![v 0, v 1] := by
      ext i
      fin_cases i <;> rfl
    rw [hv, extDeriv_apply_pair, hangForm.fderiv]
    simp only [Fin.isValue, proj2, smul_add, neg_smul, smul_neg, neg_neg,
      ContinuousLinearMap.comp_add, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, neg_apply,
      map_smul, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, ContinuousAlternatingMap.ofSubsingletonLIE_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.coe_smul, Pi.smul_apply,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, Nat.reduceAdd, Nat.succ_eq_add_one,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply, dP, dQ]
    field_simp [hden]
    ring
  exact hzero

/-- The rough angular `1`-form `(-y / (x² + y²)) dx + (x / (x² + y²)) dy` on `ℝ² \ {0}`. -/
def puncturedPlaneAngularRoughForm :
    RoughForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥puncturedPlane ℝ 1 :=
  mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (Subtype.val : ↥puncturedPlane → EuclideanSpace ℝ (Fin 2)) ambientAngularForm

/-- Pointwise evaluation of the rough angular `1`-form on `ℝ² \ {0}`. -/
@[simp]
theorem puncturedPlaneAngularRoughForm_apply (p : ↥puncturedPlane)
    (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    puncturedPlaneAngularRoughForm p v =
      -(p.1 1) / ((p.1 0) ^ 2 + (p.1 1) ^ 2) * (v 0 0) +
        (p.1 0) / ((p.1 0) ^ 2 + (p.1 1) ^ 2) * (v 0 1) := by
  let v' : Fin 1 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p := v
  change mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (Subtype.val : ↥puncturedPlane → EuclideanSpace ℝ (Fin 2)) ambientAngularForm p v' = _
  rw [mpullback_apply]
  have hmf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Subtype.val : ↥puncturedPlane → EuclideanSpace ℝ (Fin 2)) p (v' 0) = v 0 := by
    rw [Manifold.mfderiv_subtype_val]
    exact Manifold.tangentSpaceOpenEquiv_apply p (v' 0)
  have hv : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Subtype.val : ↥puncturedPlane → EuclideanSpace ℝ (Fin 2)) p (v' i)) = v := by
    funext i
    fin_cases i
    exact hmf
  change ambientAngularForm p.1 (fun i ↦ mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Subtype.val : ↥puncturedPlane → EuclideanSpace ℝ (Fin 2)) p (v' i)) = _
  rw [hv, ambientAngularForm_apply]

/-- The angular `1`-form on the punctured plane is smooth. -/
theorem isSmoothForm_puncturedPlaneAngularRoughForm :
    IsSmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ puncturedPlaneAngularRoughForm := by
  rw [isSmoothForm_def]
  intro p
  have hsub : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (Subtype.val : ↥puncturedPlane → EuclideanSpace ℝ (Fin 2)) p :=
    ((ContMDiff.subtypeVal_comp_iff puncturedPlane id).mpr contMDiff_id).contMDiffAt
  exact (contMDiffAt_ambientAngularForm ((mem_puncturedPlane_iff).mp p.2)).mpullback_form
    hsub (by simp)

/-- The smooth angular `1`-form `(-y / (x² + y²)) dx + (x / (x² + y²)) dy` on `ℝ² \ {0}`. -/
def puncturedPlaneAngularForm :
    SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥puncturedPlane ℝ 1 :=
  ⟨puncturedPlaneAngularRoughForm,
    isSmoothForm_puncturedPlaneAngularRoughForm.mem_smoothBundleForms⟩

/-- Pointwise evaluation of the smooth angular `1`-form on `ℝ² \ {0}`. -/
@[simp]
theorem puncturedPlaneAngularForm_apply (p : ↥puncturedPlane)
    (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    puncturedPlaneAngularForm.1 p v =
      -(p.1 1) / ((p.1 0) ^ 2 + (p.1 1) ^ 2) * (v 0 0) +
        (p.1 0) / ((p.1 0) ^ 2 + (p.1 1) ^ 2) * (v 0 1) := by
  rw [puncturedPlaneAngularForm]
  exact puncturedPlaneAngularRoughForm_apply p v

/-- The angular `1`-form on the punctured plane is closed. -/
theorem puncturedPlaneAngularForm_mem_closedForms :
    puncturedPlaneAngularForm ∈
      closedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥puncturedPlane 1 := by
  rw [mem_closedForms]
  funext p
  have hsub : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2
      (Subtype.val : ↥puncturedPlane → EuclideanSpace ℝ (Fin 2)) p :=
    ((ContMDiff.subtypeVal_comp_iff puncturedPlane id).mpr
      contMDiff_id).contMDiffAt.of_le (by simp)
  have hamb : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) y
        (ambientAngularForm y)) p.1 :=
    (contMDiffAt_ambientAngularForm ((mem_puncturedPlane_iff).mp p.2)).of_le (by simp)
  have hnat := mpullback_mextDeriv_at hsub hamb
  have hzero : mextDeriv ambientAngularForm p.1 = 0 := by
    rw [mextDeriv_eq_extDeriv]
    exact extDeriv_ambientAngularForm_eq_zero ((mem_puncturedPlane_iff).mp p.2)
  change mextDeriv puncturedPlaneAngularRoughForm p = 0
  rw [puncturedPlaneAngularRoughForm, ← hnat]
  exact mpullback_apply_eq_zero hzero

/-- The closed angular `1`-form on `ℝ² \ {0}` as an element of `Z¹(ℝ² \ {0})`. -/
def puncturedPlaneAngularClosedForm :
    closedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥puncturedPlane 1 :=
  ⟨puncturedPlaneAngularForm, puncturedPlaneAngularForm_mem_closedForms⟩

/-- The canonical continuous linear map identifying `ℂ` with `EuclideanSpace ℝ (Fin 2)`. -/
private def complexToEuclidean2 : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦
      Fin.cases Complex.reCLM (fun _ ↦ Complex.imCLM) i)

private theorem complexToEuclidean2_apply_zero (z : ℂ) :
    complexToEuclidean2 z 0 = z.re := by
  rw [complexToEuclidean2]
  rfl

private theorem complexToEuclidean2_apply_one (z : ℂ) :
    complexToEuclidean2 z 1 = z.im := by
  rw [complexToEuclidean2]
  rfl

/-- The smooth inclusion of the unit circle `S¹` into the punctured plane `ℝ² \ {0}`. -/
def circleToPuncturedPlane (z : Circle) : ↥puncturedPlane :=
  ⟨complexToEuclidean2 (z : ℂ), (mem_puncturedPlane_iff).mpr fun h ↦ by
    have hre : (z : ℂ).re = 0 := by
      simpa [complexToEuclidean2_apply_zero] using congrFun (congrArg WithLp.ofLp h) 0
    have him : (z : ℂ).im = 0 := by
      simpa [complexToEuclidean2_apply_one] using congrFun (congrArg WithLp.ofLp h) 1
    exact Circle.coe_ne_zero z (Complex.ext hre him)⟩

/-- First coordinate of `circleToPuncturedPlane z`. -/
@[simp]
theorem circleToPuncturedPlane_coe_zero (z : Circle) :
    (circleToPuncturedPlane z).1 0 = (z : ℂ).re := by
  rw [circleToPuncturedPlane]
  exact complexToEuclidean2_apply_zero (z : ℂ)

/-- Second coordinate of `circleToPuncturedPlane z`. -/
@[simp]
theorem circleToPuncturedPlane_coe_one (z : Circle) :
    (circleToPuncturedPlane z).1 1 = (z : ℂ).im := by
  rw [circleToPuncturedPlane]
  exact complexToEuclidean2_apply_one (z : ℂ)

/-- The inclusion `S¹ ↪ ℝ² \ {0}` is smooth. -/
theorem contMDiff_circleToPuncturedPlane :
    ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ circleToPuncturedPlane := by
  rw [← ContMDiff.subtypeVal_comp_iff puncturedPlane]
  have hcomp : (Subtype.val ∘ circleToPuncturedPlane : Circle → EuclideanSpace ℝ (Fin 2)) =
      fun z : Circle ↦ complexToEuclidean2 (z : ℂ) := by
    funext z
    rw [Function.comp_apply, circleToPuncturedPlane]
  rw [hcomp]
  exact complexToEuclidean2.contDiff.contMDiff.comp (contMDiff_coe_sphere (m := ∞))

/-- The pullback of the punctured-plane angular `1`-form along `S¹ ↪ ℝ² \ {0}` equals
`circleAngularForm`. -/
theorem mpullback_circleToPuncturedPlane_angularForm :
    mpullback (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      circleToPuncturedPlane puncturedPlaneAngularForm.1 = circleAngularForm := by
  funext z
  ext v
  have hnormSq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h := Circle.normSq_coe z
    simpa [Complex.normSq_apply, sq] using h
  have hsub_smooth : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (Subtype.val : ↥puncturedPlane → EuclideanSpace ℝ (Fin 2)) :=
    (ContMDiff.subtypeVal_comp_iff puncturedPlane id).mpr contMDiff_id
  have hmf : (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) circleToPuncturedPlane z (v 0) :
      EuclideanSpace ℝ (Fin 2)) =
      complexToEuclidean2 (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle ↦ (w : ℂ)) z (v 0)) := by
    have hval : (Subtype.val : ↥puncturedPlane → EuclideanSpace ℝ (Fin 2)) ∘
        circleToPuncturedPlane = complexToEuclidean2 ∘ (fun w : Circle ↦ (w : ℂ)) := by
      funext w
      rw [Function.comp_apply, Function.comp_apply, circleToPuncturedPlane]
    have hcomp := mfderiv_comp z
      (hsub_smooth.mdifferentiableAt (by simp))
      (contMDiff_circleToPuncturedPlane.mdifferentiableAt (by simp))
    have hcomp2 :
        mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (⇑complexToEuclidean2 ∘ (fun w : Circle ↦ (w : ℂ))) z =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) complexToEuclidean2 (z : ℂ) ∘SL
            mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle ↦ (w : ℂ)) z :=
      mfderiv_comp z
        ((complexToEuclidean2.contDiff : ContDiff ℝ ∞ _).contMDiff.mdifferentiableAt (by simp))
        ((contMDiff_coe_sphere (m := ∞) :
          ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle ↦ (w : ℂ))).mdifferentiableAt (by simp))
    have heq : mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        ((Subtype.val : ↥puncturedPlane → EuclideanSpace ℝ (Fin 2)) ∘ circleToPuncturedPlane) z =
        mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (complexToEuclidean2 ∘ (fun w : Circle ↦ (w : ℂ))) z := by
      rw [hval]
    rw [hcomp, hcomp2] at heq
    have hclm : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) complexToEuclidean2 (z : ℂ) =
        complexToEuclidean2 :=
      complexToEuclidean2.hasMFDerivAt.mfderiv
    have happ := DFunLike.congr_fun heq (v 0)
    simp only [ContinuousLinearMap.comp_apply, Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe, Manifold.tangentSpaceOpenEquiv_apply, hclm] at happ
    exact happ
  rw [mpullback_apply, circleAngularForm_def, mpullback_apply]
  let u : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) circleToPuncturedPlane z (v i)
  let w : Fin 1 → ℂ := fun i ↦
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle ↦ (w : ℂ)) z (v i)
  change puncturedPlaneAngularForm.1 (circleToPuncturedPlane z) u = planeAngularForm (z : ℂ) w
  rw [puncturedPlaneAngularForm_apply, planeAngularForm_apply]
  have hu0 : u 0 = complexToEuclidean2 (w 0) := hmf
  rw [circleToPuncturedPlane_coe_zero, circleToPuncturedPlane_coe_one, hnormSq, div_one, div_one,
    hu0, complexToEuclidean2_apply_zero, complexToEuclidean2_apply_one]
  ring

/-- The unit circle parametrized smoothly in `ℝ² \ {0}` by `t ↦ (cos t, sin t)`. -/
def unitCircleCurve (t : ℝ) : ↥puncturedPlane :=
  circleToPuncturedPlane (Circle.exp t)

/-- The unit circle parametrization is smooth. -/
theorem contMDiff_unitCircleCurve :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ unitCircleCurve :=
  contMDiff_circleToPuncturedPlane.comp (contMDiff_circleExp (m := ∞))

/-- The unit circle curve is `2π`-periodic (`unitCircleCurve 0 = unitCircleCurve (2π)`). -/
theorem unitCircleCurve_zero_eq_two_pi :
    unitCircleCurve 0 = unitCircleCurve (2 * Real.pi) := by
  simp [unitCircleCurve, Circle.exp_zero, Circle.exp_two_pi]

/-- The line integral of the angular `1`-form once counterclockwise around the unit circle equals
`2π`. -/
theorem pathIntegral_puncturedPlaneAngularForm_unitCircle :
    pathIntegral puncturedPlaneAngularForm.1 unitCircleCurve 0 (2 * Real.pi) = 2 * Real.pi := by
  have hpb := pathIntegral_mpullback puncturedPlaneAngularForm.1
    (f := circleToPuncturedPlane) (γ := Circle.exp) (a := 0) (b := 2 * Real.pi)
    (fun _ _ ↦ contMDiff_circleToPuncturedPlane.mdifferentiableAt (by simp))
    (fun _ _ ↦ (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero)
  rw [mpullback_circleToPuncturedPlane_angularForm,
    pathIntegral_circleAngularForm_circleExp, sub_zero] at hpb
  exact hpb.symm

/-- Ambient smooth map `EuclideanSpace ℝ (Fin 1) → ↥puncturedPlane` sending `x ↦ (cos(2π x₀),
sin(2π x₀))`. -/
private def unitCircleSimplexMap (x : EuclideanSpace ℝ (Fin 1)) : ↥puncturedPlane :=
  unitCircleCurve (2 * Real.pi * x 0)

private theorem contMDiff_unitCircleSimplexMap :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      unitCircleSimplexMap := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  exact contMDiff_unitCircleCurve.comp (contDiff_const.mul p0.contDiff).contMDiff

/-- The smooth singular `1`-simplex `t ↦ (cos(2π t), sin(2π t))` tracing the unit circle in
`ℝ² \ {0}`. -/
def unitCircleSimplex :
    SmoothSimplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥puncturedPlane 1 :=
  SmoothSimplex.mk
    ⟨(fullSimplex 1).domRestrict unitCircleSimplexMap,
      contMDiff_unitCircleSimplexMap.continuous.comp continuous_subtype_val⟩
    contMDiff_unitCircleSimplexMap.contMDiffOnSubset

/-- The smooth singular `1`-chain representing the unit circle in `ℝ² \ {0}`. -/
def unitCircleCycle :
    ((smoothSingularSubcomplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥puncturedPlane : SSet).chainComplex
      (ModuleCat.of ℝ ℝ)).X 1 :=
  ((smoothSingularSubcomplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥puncturedPlane : SSet).ιChainComplex
    (R := ModuleCat.of ℝ ℝ) unitCircleSimplex).hom (1 : ℝ)

/-- The unit circle `1`-simplex is a closed `1`-chain (`∂ unitCircleCycle = 0`). -/
theorem unitCircleCycle_is_cycle :
    (((smoothSingularSubcomplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥puncturedPlane : SSet).chainComplex
      (ModuleCat.of ℝ ℝ)).d 1 0).hom unitCircleCycle = 0 := by
  have hface :
      (smoothSingularSubcomplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥puncturedPlane : SSet).δ 0
        unitCircleSimplex =
      (smoothSingularSubcomplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥puncturedPlane : SSet).δ 1
        unitCircleSimplex := by
    refine SmoothSimplex.ext fun x ↦ ?_
    rw [SmoothSimplex.toContinuousMap_δ_apply, SmoothSimplex.toContinuousMap_δ_apply]
    have h0 : (simplexFace 0 0 x).1 0 = 1 := by
      have := simplexMapAmbient_succAbove_coe (p := 0) (0 : Fin 2) x
      rw [← this, simplexMapAmbient_apply]
      simp [Finset.filter_singleton]
    have h1 : (simplexFace 0 1 x).1 0 = 0 := by
      have := simplexMapAmbient_succAbove_coe (p := 0) (1 : Fin 2) x
      rw [← this, simplexMapAmbient_apply]
      simp
    rw [unitCircleSimplex, SmoothSimplex.toContinuousMap_mk]
    change unitCircleSimplexMap (simplexFace 0 0 x).1 =
      unitCircleSimplexMap (simplexFace 0 1 x).1
    rw [unitCircleSimplexMap, unitCircleSimplexMap, h0, h1, mul_one, mul_zero,
      unitCircleCurve_zero_eq_two_pi]
  dsimp only [unitCircleCycle]
  have hd : ((smoothSingularSubcomplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥puncturedPlane :
        SSet).ιChainComplex (R := ModuleCat.of ℝ ℝ) unitCircleSimplex) ≫
      ((smoothSingularSubcomplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥puncturedPlane :
        SSet).chainComplex (ModuleCat.of ℝ ℝ)).d 1 0 =
      ∑ i : Fin 2, (-1) ^ i.val •
        ((smoothSingularSubcomplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥puncturedPlane :
          SSet).ιChainComplex (R := ModuleCat.of ℝ ℝ)
          ((smoothSingularSubcomplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥puncturedPlane : SSet).δ i
            unitCircleSimplex)) :=
    SSet.ιChainComplex_d
      (X := (smoothSingularSubcomplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥puncturedPlane : SSet))
      (R := ModuleCat.of ℝ ℝ) (n := 0) unitCircleSimplex
  have happ := congrArg (fun f ↦ f.hom (1 : ℝ)) hd
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Fin.sum_univ_two, Fin.val_zero, pow_zero,
    Fin.val_one, pow_one, neg_smul, one_zsmul, hface, add_neg_cancel] at happ
  exact happ

/-- Integrating the angular `1`-form over the unit circle smooth `1`-simplex gives `2π`. -/
theorem integral_unitCircleSimplex_puncturedPlaneAngularForm :
    unitCircleSimplex.integral puncturedPlaneAngularForm.1 = 2 * Real.pi := by
  have hg : ∀ x : fullSimplex 1,
      unitCircleSimplexMap x = unitCircleSimplex.toContinuousMap x := fun _ ↦ by
    rw [unitCircleSimplex, SmoothSimplex.toContinuousMap_mk]
    rfl
  have hgd : ∀ x ∈ fullSimplex 1,
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) unitCircleSimplexMap x := fun x _ ↦
    contMDiff_unitCircleSimplexMap.mdifferentiableAt (by simp)
  rw [SmoothSimplex.integral_eq_setIntegral_mpullback unitCircleSimplex
    puncturedPlaneAngularForm.1 hg hgd]
  have hconst : ∀ x : EuclideanSpace ℝ (Fin 1),
      mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) unitCircleSimplexMap
        puncturedPlaneAngularForm.1 x (fun i ↦ EuclideanSpace.single i 1) = 2 * Real.pi := by
    intro x
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let e0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) x := EuclideanSpace.single 0 1
    have hcomp : unitCircleSimplexMap = circleToPuncturedPlane ∘ (fun y : EuclideanSpace ℝ (Fin 1) ↦
        Circle.exp (2 * Real.pi * y 0)) := rfl
    have hmf1 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡 1)
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ Circle.exp (2 * Real.pi * y 0)) x e0 =
        (2 * Real.pi) • Manifold.curveVelocity (𝓡 1) Circle.exp (2 * Real.pi * x 0) := by
      have hderiv := (Manifold.hasMFDerivAt_curveVelocity
        ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero)).comp x
        (((2 * Real.pi) • p0).hasMFDerivAt (x := x))
      have hfun : (Circle.exp ∘ ⇑((2 * Real.pi) • p0)) =
          fun y : EuclideanSpace ℝ (Fin 1) ↦ Circle.exp (2 * Real.pi * y 0) := by
        funext y
        simp [p0, smul_eq_mul, EuclideanSpace.coe_proj]
      rw [hfun] at hderiv
      have happ := DFunLike.congr_fun hderiv.mfderiv e0
      change _ = (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (Manifold.curveVelocity (𝓡 1) Circle.exp (((2 * Real.pi) • p0) x))
        (((2 * Real.pi) • p0) e0)) at happ
      rw [happ, ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
      have he0 : ((2 * Real.pi) • p0) e0 = 2 * Real.pi := by
        simp [p0, e0, smul_eq_mul]
      have hx0 : ((2 * Real.pi) • p0) x = 2 * Real.pi * x 0 := by
        simp [p0, smul_eq_mul]
      rw [he0, hx0]
    have hpb := mpullback_comp_at (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) (I' := 𝓡 1)
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (f := fun y : EuclideanSpace ℝ (Fin 1) ↦ Circle.exp (2 * Real.pi * y 0))
      (g := circleToPuncturedPlane) (x := x)
      (((contMDiff_circleExp (m := 1)).comp
        (contDiff_const.mul p0.contDiff).contMDiff).mdifferentiableAt one_ne_zero)
      (contMDiff_circleToPuncturedPlane.mdifferentiableAt (by simp))
      puncturedPlaneAngularForm.1
    have hfn : (fun i : Fin 1 ↦
        (EuclideanSpace.single i 1 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) x)) =
        fun _ ↦ e0 := by
      funext i
      fin_cases i
      rfl
    have heval := DFunLike.congr_fun hpb (fun _ ↦ e0)
    rw [← hcomp] at heval
    rw [hfn, heval, mpullback_circleToPuncturedPlane_angularForm, mpullback_apply]
    simp only [hmf1]
    have hsmul : circleAngularForm (Circle.exp (2 * Real.pi * x 0))
        (fun _ ↦ (2 * Real.pi) • Manifold.curveVelocity (𝓡 1) Circle.exp (2 * Real.pi * x 0)) =
        (2 * Real.pi) * circleAngularForm (Circle.exp (2 * Real.pi * x 0))
          (fun _ ↦ Manifold.curveVelocity (𝓡 1) Circle.exp (2 * Real.pi * x 0)) := by
      have h := (circleAngularForm (Circle.exp (2 * Real.pi * x 0))).map_smul_univ
        (fun _ ↦ 2 * Real.pi)
        (fun _ ↦ Manifold.curveVelocity (𝓡 1) Circle.exp (2 * Real.pi * x 0))
      simpa [smul_eq_mul] using h
    rw [hsmul, circleAngularForm_apply_curveVelocity_circleExp, mul_one]
  have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) unitCircleSimplexMap
        puncturedPlaneAngularForm.1 x fun i ↦ EuclideanSpace.single i 1) =
      fun _ ↦ 2 * Real.pi :=
    funext hconst
  rw [hfun, setIntegral_const, smul_eq_mul]
  have hvol : (volume (fullSimplex 1)).toReal = 1 := by
    have hpre : fullSimplex 1 =
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Set.Icc (0 : ℝ) 1 := by
      ext x
      simp [mem_fullSimplex_iff, Fin.forall_fin_one]
    rw [hpre, (TauCeti.volume_preserving_euclideanSpace_proj (ι := Fin 1) 0).measure_preimage
      measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
    simp
  rw [Measure.real_def, hvol, one_mul]

/-- The smooth singular integration cochain of the angular `1`-form evaluates to `2π` on
`unitCircleCycle`. -/
theorem integrationCochain_puncturedPlaneAngularForm_unitCircleCycle :
    (integrationCochain puncturedPlaneAngularForm.1).hom unitCircleCycle = 2 * Real.pi := by
  rw [unitCircleCycle, integrationCochain_ιChainComplex, one_smul,
    integral_unitCircleSimplex_puncturedPlaneAngularForm]

/-- The integral of the angular `1`-form over `unitCircleCycle` is nonzero. -/
theorem integrationCochain_puncturedPlaneAngularForm_unitCircleCycle_ne_zero :
    (integrationCochain puncturedPlaneAngularForm.1).hom unitCircleCycle ≠ 0 := by
  rw [integrationCochain_puncturedPlaneAngularForm_unitCircleCycle]
  exact mul_ne_zero two_ne_zero Real.pi_ne_zero

/-- The closed angular `1`-form on the punctured plane is not exact. -/
theorem puncturedPlaneAngularForm_notMem_exactForms :
    puncturedPlaneAngularForm ∉
      exactForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥puncturedPlane 1 := by
  intro hex
  have h0 := pathIntegral_eq_zero_of_mem_exactForms hex
    (contMDiff_unitCircleCurve.of_le (by simp)) unitCircleCurve_zero_eq_two_pi
  rw [pathIntegral_puncturedPlaneAngularForm_unitCircle] at h0
  linarith [Real.pi_pos]

/-- The cohomology class of the angular `1`-form in `H¹(ℝ² \ {0})` is nonzero. -/
theorem deRhamCohomology_mk_puncturedPlaneAngularClosedForm_ne_zero :
    deRhamCohomology.mk 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1
      puncturedPlaneAngularClosedForm ≠ 0 := by
  rw [Ne, deRhamCohomology.mk_eq_zero_iff]
  exact puncturedPlaneAngularForm_notMem_exactForms

end PuncturedPlane

section StokesAndExactChains

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- If a smooth `1`-chain `C` is the boundary of a smooth `2`-chain `D`, then `C` is a cycle
(`∂C = 0`) and every closed `1`-form integrates to `0` over `C`. -/
theorem closedForm_integral_boundary_eq_zero
    (η : closedForms I M 1)
    {D : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X 2}
    {C : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X 1}
    (hDC : (((smoothSingularSubcomplex I M : SSet).chainComplex
      (ModuleCat.of ℝ ℝ)).d 2 1).hom D = C) :
    ((((smoothSingularSubcomplex I M : SSet).chainComplex
        (ModuleCat.of ℝ ℝ)).d 1 0).hom C = 0) ∧
      (integrationCochain η.1.1).hom C = 0 := by
  constructor
  · rw [← hDC]
    have hd2 := ((smoothSingularSubcomplex I M : SSet).chainComplex
      (ModuleCat.of ℝ ℝ)).d_comp_d 2 1 0
    have hcomp := congrArg (fun f ↦ f.hom D) hd2
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
      at hcomp
    exact hcomp
  · rw [← hDC]
    have hstokes := d_comp_integrationCochain_eq_zero (I := I) (M := M) (p := 1)
      (η.1.isSmoothForm.of_le (by simp)) ((mem_closedForms I η.1).mp η.2)
    simpa [ModuleCat.hom_comp, LinearMap.comp_apply] using congrArg (fun f ↦ f.hom D) hstokes

/-- If a closed `1`-form `η` has nonzero integral over a smooth `1`-chain `C`, then `C` cannot be
the boundary of any smooth `2`-chain `D`. -/
theorem not_boundary_of_closedForm_integral_ne_zero
    (η : closedForms I M 1)
    (C : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X 1)
    (hC : (integrationCochain η.1.1).hom C ≠ 0) :
    ∀ D : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X 2,
      (((smoothSingularSubcomplex I M : SSet).chainComplex
        (ModuleCat.of ℝ ℝ)).d 2 1).hom D ≠ C := by
  intro D hDC
  exact hC (closedForm_integral_boundary_eq_zero η hDC).2

/-- In the punctured plane `ℝ² \ {0}`, the unit circle `1`-cycle does not bound any smooth
`2`-chain. -/
theorem unitCircleCycle_not_boundary :
    ∀ D : ((smoothSingularSubcomplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥puncturedPlane :
        SSet).chainComplex (ModuleCat.of ℝ ℝ)).X 2,
      (((smoothSingularSubcomplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ↥puncturedPlane :
        SSet).chainComplex (ModuleCat.of ℝ ℝ)).d 2 1).hom D ≠ unitCircleCycle :=
  not_boundary_of_closedForm_integral_ne_zero puncturedPlaneAngularClosedForm unitCircleCycle
    integrationCochain_puncturedPlaneAngularForm_unitCircleCycle_ne_zero

/-- Every exact `1`-form integrates to `0` over every smooth singular `1`-cycle. -/
theorem exactOneForm_integral_cycle_eq_zero
    {η : SmoothForm I M ℝ 1} (hη : η ∈ exactForms I M 1)
    {C : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X 1}
    (hC : (((smoothSingularSubcomplex I M : SSet).chainComplex
      (ModuleCat.of ℝ ℝ)).d 1 0).hom C = 0) :
    (integrationCochain η.1).hom C = 0 := by
  obtain ⟨f, hf, hEq⟩ := exists_contMDiff_mextDeriv_eq_of_mem_exactForms I hη
  rw [← hEq]
  exact integrationCochain_mextDeriv_apply_eq_zero
    ((isSmoothForm_ofFunction_iff.mpr hf).of_le (by simp)) hC

omit [IsManifold I 2 M] in
/-- Explicit two-segment splitting of a closed `1`-chain into `C = C₁ + C₂` where `C₁` is a smooth
`1`-simplex from `p` to `q` and `C₂` is a smooth `1`-simplex from `q` back to `p`: for any `C¹`
function `f`, `∫_{C₁} df = f(q) - f(p)`, `∫_{C₂} df = f(p) - f(q)`, and `∫_{C₁ + C₂} df = 0`. -/
theorem chainIntegral_mextDeriv_split_eq_zero
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    {p q : M} (σ₁ σ₂ : SmoothSimplex I M 1)
    (h₁0 : σ₁.toContinuousMap ⟨0, zero_mem_fullSimplex 1⟩ = p)
    (h₁1 : σ₁.toContinuousMap ⟨EuclideanSpace.single 0 1, by simp⟩ = q)
    (h₂0 : σ₂.toContinuousMap ⟨0, zero_mem_fullSimplex 1⟩ = q)
    (h₂1 : σ₂.toContinuousMap ⟨EuclideanSpace.single 0 1, by simp⟩ = p) :
    chainIntegral (Finsupp.single σ₁ 1) (mextDeriv (RoughForm.ofFunction I f)) = f q - f p ∧
      chainIntegral (Finsupp.single σ₂ 1) (mextDeriv (RoughForm.ofFunction I f)) = f p - f q ∧
      chainIntegral (Finsupp.single σ₁ 1 + Finsupp.single σ₂ 1)
        (mextDeriv (RoughForm.ofFunction I f)) = 0 := by
  have hI₁ : chainIntegral (Finsupp.single σ₁ 1) (mextDeriv (RoughForm.ofFunction I f)) =
      f q - f p := by
    rw [chainIntegral_single, one_smul, SmoothSimplex.integral_mextDeriv_ofFunction σ₁ hf,
      h₁0, h₁1]
  have hI₂ : chainIntegral (Finsupp.single σ₂ 1) (mextDeriv (RoughForm.ofFunction I f)) =
      f p - f q := by
    rw [chainIntegral_single, one_smul, SmoothSimplex.integral_mextDeriv_ofFunction σ₂ hf,
      h₂0, h₂1]
  refine ⟨hI₁, hI₂, ?_⟩
  rw [chainIntegral_add, hI₁, hI₂]
  ring

/-- General chain-level two-segment splitting: if smooth `1`-chains `C₁` and `C₂` satisfy
`∂C₁ = [q] - [p]` and `∂C₂ = [p] - [q]` for `0`-simplices at `p` and `q`, then `C₁ + C₂` is a
cycle, `∫_{C₁} df = f(q) - f(p)`, `∫_{C₂} df = f(p) - f(q)`, and `∫_{C₁ + C₂} df = 0`. -/
theorem integrationCochain_mextDeriv_split_eq_zero
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (σp σq : SmoothSimplex I M 0)
    (C₁ C₂ : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X 1)
    (h₁ : (((smoothSingularSubcomplex I M : SSet).chainComplex
        (ModuleCat.of ℝ ℝ)).d 1 0).hom C₁ =
      ((smoothSingularSubcomplex I M : SSet).ιChainComplex (R := ModuleCat.of ℝ ℝ) σq).hom 1 -
      ((smoothSingularSubcomplex I M : SSet).ιChainComplex (R := ModuleCat.of ℝ ℝ) σp).hom 1)
    (h₂ : (((smoothSingularSubcomplex I M : SSet).chainComplex
        (ModuleCat.of ℝ ℝ)).d 1 0).hom C₂ =
      ((smoothSingularSubcomplex I M : SSet).ιChainComplex (R := ModuleCat.of ℝ ℝ) σp).hom 1 -
      ((smoothSingularSubcomplex I M : SSet).ιChainComplex (R := ModuleCat.of ℝ ℝ) σq).hom 1) :
    let p := σp.toContinuousMap ⟨0, zero_mem_fullSimplex 0⟩
    let q := σq.toContinuousMap ⟨0, zero_mem_fullSimplex 0⟩
    ((((smoothSingularSubcomplex I M : SSet).chainComplex
        (ModuleCat.of ℝ ℝ)).d 1 0).hom (C₁ + C₂) = 0) ∧
      (integrationCochain (mextDeriv (RoughForm.ofFunction I f))).hom C₁ = f q - f p ∧
      (integrationCochain (mextDeriv (RoughForm.ofFunction I f))).hom C₂ = f p - f q ∧
      (integrationCochain (mextDeriv (RoughForm.ofFunction I f))).hom (C₁ + C₂) = 0 := by
  intro p q
  have hcyc : (((smoothSingularSubcomplex I M : SSet).chainComplex
      (ModuleCat.of ℝ ℝ)).d 1 0).hom (C₁ + C₂) = 0 := by
    rw [map_add, h₁, h₂]
    abel
  have hstokes := d_comp_integrationCochain (I := I) (M := M) (p := 0)
    (isSmoothForm_ofFunction_iff.mpr hf)
  have hI₁ : (integrationCochain (mextDeriv (RoughForm.ofFunction I f))).hom C₁ = f q - f p := by
    rw [← hstokes, ModuleCat.hom_comp, LinearMap.comp_apply, h₁, map_sub,
      integrationCochain_ιChainComplex, integrationCochain_ιChainComplex, one_smul, one_smul,
      SmoothSimplex.integral_ofFunction, SmoothSimplex.integral_ofFunction]
  have hI₂ : (integrationCochain (mextDeriv (RoughForm.ofFunction I f))).hom C₂ = f p - f q := by
    rw [← hstokes, ModuleCat.hom_comp, LinearMap.comp_apply, h₂, map_sub,
      integrationCochain_ιChainComplex, integrationCochain_ιChainComplex, one_smul, one_smul,
      SmoothSimplex.integral_ofFunction, SmoothSimplex.integral_ofFunction]
  refine ⟨hcyc, hI₁, hI₂, ?_⟩
  rw [map_add, hI₁, hI₂]
  ring

end StokesAndExactChains

/-! ### De Rham Cohomology Definitions, Ring Structure, and Diffeomorphism Invariance -/

section DeRhamDefinitions

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- The exterior derivative satisfies `d ∘ d = 0` on smooth differential forms. -/
theorem mextDeriv_comp_mextDeriv_eq_zero (k : ℕ) (η : SmoothForm I M ℝ k) :
    mextDerivₗ I (F := ℝ) (k + 1) (mextDerivₗ I (F := ℝ) k η) = 0 := by
  have h := LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I (M := M) (F := ℝ) k) η
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h

/-- Every exact smooth `k`-form is closed (`B^k(M) ⊆ Z^k(M)`). -/
theorem exactForms_subset_closedForms (k : ℕ) :
    exactForms I M k ≤ closedForms I M k :=
  exactForms_le_closedForms I k

/-- The exterior derivative is a graded antiderivation with respect to the wedge product. -/
theorem mextDeriv_wedge_apply {k l : ℕ} (τ : SmoothForm I M ℝ k) (η : SmoothForm I M ℝ l)
    (x : M) (v : Fin (k + l + 1) → TangentSpace I x) :
    mextDeriv (RoughForm.wedge τ.1 η.1) x v =
      RoughForm.wedge (mextDeriv τ.1) η.1 x (v ∘ Fin.cast (by omega)) +
        (-1 : ℝ) ^ k • RoughForm.wedge τ.1 (mextDeriv η.1) x v :=
  SmoothForm.mextDeriv_wedge_apply τ η x v

/-- Smooth pullback commutes with exterior differentiation. -/
theorem mpullback_comm_mextDeriv {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J 2 N] (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (η : SmoothForm J N ℝ k) :
    mextDerivₗ I (F := ℝ) k (SmoothForm.mpullback f hf η) =
      SmoothForm.mpullback f hf (mextDerivₗ J (F := ℝ) k η) :=
  SmoothForm.mextDerivₗ_mpullback f hf k η

/-- Graded skew-commutativity of the wedge product on `1`-forms: `α ∧ β = -(β ∧ α)` and
`α ∧ α = 0`. -/
theorem wedge_one_one_anticomm (α β : SmoothForm I M ℝ 1) :
    SmoothForm.wedge α β = -SmoothForm.wedge β α ∧ SmoothForm.wedge α α = 0 := by
  have h1 : SmoothForm.wedge α β = -SmoothForm.wedge β α := by
    refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
    rw [SmoothForm.eval₂_wedge_one_one, SmoothBundleForm.eval₂_neg,
      SmoothForm.eval₂_wedge_one_one]
    ring
  refine ⟨h1, ?_⟩
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  rw [SmoothForm.eval₂_wedge_one_one, mul_comm ((α.1 x) ![w]), sub_self,
    SmoothBundleForm.eval₂_apply]
  rfl

/-- Two closed `k`-forms represent the same de Rham cohomology class if and only if their
difference is exact (`[η'] = [η] ↔ η' - η ∈ B^k(M)`). -/
theorem deRhamCohomology_mk_eq_iff (k : ℕ) (η η' : closedForms I M k) :
    deRhamCohomology.mk I k η' = deRhamCohomology.mk I k η ↔
      η'.1 - η.1 ∈ exactForms I M k := by
  rw [← sub_eq_zero, ← map_sub, deRhamCohomology.mk_eq_zero_iff]
  rfl

/-- Every exact `k`-form maps to zero in de Rham cohomology `H^k(M)`. -/
theorem deRhamCohomology_mk_of_exact (k : ℕ) {η : SmoothForm I M ℝ k}
    (hη : η ∈ exactForms I M k) :
    deRhamCohomology.mk I k ⟨η, exactForms_le_closedForms I k hη⟩ = 0 :=
  (deRhamCohomology.mk_eq_zero_iff I k ⟨η, exactForms_le_closedForms I k hη⟩).mpr hη

/-- In compactly supported de Rham cohomology, two closed compactly supported forms represent the
same class in `H^k_c(M)` if and only if their difference lies in `B^k_c(M)`. -/
theorem compactlySupportedDeRhamCohomology_mk_eq_iff (k : ℕ)
    (η η' : compactlySupportedClosedForms I M k) :
    compactlySupportedDeRhamCohomology.mk I k η' =
        compactlySupportedDeRhamCohomology.mk I k η ↔
      η'.1 - η.1 ∈ exactCompactlySupportedForms I M k :=
  compactlySupportedDeRhamCohomology.mk_eq_mk_iff I k η' η

/-- Multiplication of homogeneous classes in the graded cohomology ring `H^*(M)` is induced by the
wedge product in cohomology. -/
theorem deRhamAlgebra_of_mul_of {k l : ℕ}
    (a : deRhamCohomology I M k) (b : deRhamCohomology I M l) :
    DirectSum.of (deRhamCohomology I M) k a * DirectSum.of (deRhamCohomology I M) l b =
      DirectSum.of (deRhamCohomology I M) (k + l) (deRhamCohomology.wedge I M k l a b) := by
  rw [DirectSum.of_mul_of, deRhamAlgebra.gMul_mul]

/-- The graded cohomology ring `H^*(M)` is graded-commutative with respect to degree. -/
theorem deRhamAlgebra_graded_comm {k l : ℕ}
    (a : deRhamCohomology I M k) (b : deRhamCohomology I M l) :
    DirectSum.of (deRhamCohomology I M) k a * DirectSum.of (deRhamCohomology I M) l b =
      (-1 : ℝ) ^ (k * l) •
        (DirectSum.of (deRhamCohomology I M) l b * DirectSum.of (deRhamCohomology I M) k a) :=
  deRhamAlgebra.of_mul_of_comm a b

/-- On an `n`-dimensional smooth manifold, every element of the cohomology ring `H^*(M)` is a
finite sum of homogeneous components of degrees `0, ..., n`. -/
theorem deRhamAlgebra_eq_sum_range [FiniteDimensional ℝ E] {n : ℕ}
    (hn : Module.finrank ℝ E = n) (α : deRhamAlgebra I M) :
    α = ∑ i ∈ Finset.range (n + 1), DirectSum.of (deRhamCohomology I M) i (α i) := by
  refine DirectSum.ext fun k ↦ ?_
  rw [DirectSum.sum_apply]
  by_cases hk : k ≤ n
  · have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      exact DirectSum.of_eq_of_ne i k (α i) hik.symm
    · intro hk'
      exact absurd hmem hk'
  · have hlt : Module.finrank ℝ E < k := by omega
    have := subsingleton_deRhamCohomology_of_finrank_lt I M hlt
    exact Subsingleton.elim _ _

variable {I}

/-- Diffeomorphism invariance of de Rham cohomology: a diffeomorphism `Φ : M ≃ₘ⟮I, J⟯ N` induces a
linear isomorphism `H^k(N) ≃ₗ[ℝ] H^k(M)` in every degree `k`. -/
def diffeomorphismInvariance {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J 2 N] (Φ : M ≃ₘ⟮I, J⟯ N) (k : ℕ) :
    deRhamCohomology J N k ≃ₗ[ℝ] deRhamCohomology I M k :=
  deRhamCohomology.equivOfDiffeomorph Φ k

/-- Pullback along a smooth map preserves the cohomology wedge product. -/
theorem deRhamCohomology_map_wedge {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J 2 N] (f : M → N) (hf : ContMDiff I J ∞ f)
    {k l : ℕ} (a : deRhamCohomology J N k) (b : deRhamCohomology J N l) :
    deRhamCohomology.map f hf (k + l) (deRhamCohomology.wedge J N k l a b) =
      deRhamCohomology.wedge I M k l
        (deRhamCohomology.map f hf k a) (deRhamCohomology.map f hf l b) := by
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective J k a
  obtain ⟨ψ, rfl⟩ := deRhamCohomology.mk_surjective J l b
  rw [deRhamCohomology.wedge_mk, deRhamCohomology.map_mk, deRhamCohomology.map_mk,
    deRhamCohomology.map_mk, deRhamCohomology.wedge_mk]
  congr 1
  refine Subtype.ext ?_
  rw [closedForms.coe_mpullback]
  change SmoothForm.mpullback f hf (SmoothForm.wedge φ.1 ψ.1) =
    SmoothForm.wedge (closedForms.mpullback f hf k φ).1 (closedForms.mpullback f hf l ψ).1
  rw [closedForms.coe_mpullback, closedForms.coe_mpullback]
  exact SmoothForm.mpullback_wedge f hf φ.1 ψ.1

/-- Pullback along a smooth map preserves the constant class `const r` in degree-zero cohomology. -/
theorem deRhamCohomology_map_const {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J 2 N] (f : M → N) (hf : ContMDiff I J ∞ f) (r : ℝ) :
    deRhamCohomology.map f hf 0 (deRhamCohomology.const J N r) =
      deRhamCohomology.const I M r := by
  apply (deRhamCohomologyZeroEquiv I M).injective
  ext x
  rw [deRhamCohomology.const_eq_mk, deRhamCohomology.map_mk, deRhamCohomologyZeroEquiv_mk,
    deRhamCohomology.deRhamCohomologyZeroEquiv_const, LocallyConstant.coe_const,
    Function.const_apply]
  simp [closedForms.coe_mpullback, RoughForm.ofFunction_apply]

/-- A diffeomorphism `Φ : M ≃ₘ⟮I, J⟯ N` induces an `ℝ`-algebra isomorphism between the graded
de Rham cohomology rings `H^*(N) ≃ₐ[ℝ] H^*(M)`. -/
def deRhamAlgebraEquivOfDiffeomorph {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J 2 N] (Φ : M ≃ₘ⟮I, J⟯ N) :
    deRhamAlgebra J N ≃ₐ[ℝ] deRhamAlgebra I M :=
  AlgEquiv.ofLinearEquiv
    (DirectSum.congrLinearEquiv fun k ↦ deRhamCohomology.equivOfDiffeomorph Φ k)
    (by
      change DirectSum.congrLinearEquiv (fun k ↦ deRhamCohomology.equivOfDiffeomorph Φ k)
        (DirectSum.of (deRhamCohomology J N) 0 (deRhamCohomology.const J N 1)) =
        DirectSum.of (deRhamCohomology I M) 0 (deRhamCohomology.const I M 1)
      rw [DirectSum.coe_congrLinearEquiv]
      change DirectSum.lmap (fun k ↦ (deRhamCohomology.equivOfDiffeomorph Φ k).toLinearMap)
        (DirectSum.lof ℝ ℕ (deRhamCohomology J N) 0 (deRhamCohomology.const J N 1)) = _
      rw [DirectSum.lmap_lof]
      simp [deRhamCohomology.equivOfDiffeomorph_apply, deRhamCohomology_map_const,
        DirectSum.lof_eq_of])
    (fun x y ↦ by
      induction x using DirectSum.induction_on with
      | zero => simp
      | of i a =>
        induction y using DirectSum.induction_on with
        | zero => simp
        | of j b =>
          rw [deRhamAlgebra_of_mul_of, DirectSum.coe_congrLinearEquiv]
          change DirectSum.lmap (fun k ↦ (deRhamCohomology.equivOfDiffeomorph Φ k).toLinearMap)
              (DirectSum.lof ℝ ℕ (deRhamCohomology J N) (i + j)
                (deRhamCohomology.wedge J N i j a b)) =
            DirectSum.lmap (fun k ↦ (deRhamCohomology.equivOfDiffeomorph Φ k).toLinearMap)
              (DirectSum.lof ℝ ℕ (deRhamCohomology J N) i a) *
            DirectSum.lmap (fun k ↦ (deRhamCohomology.equivOfDiffeomorph Φ k).toLinearMap)
              (DirectSum.lof ℝ ℕ (deRhamCohomology J N) j b)
          simp only [DirectSum.lmap_lof, LinearEquiv.coe_toLinearMap,
            deRhamCohomology.equivOfDiffeomorph_apply]
          change DirectSum.of (deRhamCohomology I M) (i + j) _ =
            DirectSum.of (deRhamCohomology I M) i _ * DirectSum.of (deRhamCohomology I M) j _
          rw [deRhamAlgebra_of_mul_of, deRhamCohomology_map_wedge]
        | add y₁ y₂ hy₁ hy₂ => simp [mul_add, map_add, hy₁, hy₂]
      | add x₁ x₂ hx₁ hx₂ => simp [add_mul, map_add, hx₁, hx₂])

end DeRhamDefinitions

/-! ### Connected Components, Vanishing Above Dimension, and the Real Line -/

section BasicProperties

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- On a locally connected space, locally constant real-valued functions are linearly isomorphic to
arbitrary real-valued functions on the set of connected components. -/
def locallyConstantEquivConnectedComponents (X : Type*) [TopologicalSpace X]
    [LocallyConnectedSpace X] :
    LocallyConstant X ℝ ≃ₗ[ℝ] (ConnectedComponents X → ℝ) where
  toFun f := Quotient.lift f fun x y hxy ↦
    f.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (mem_connectedComponent (x := x)) (by
        have this : (x : ConnectedComponents X) = y := Quotient.sound hxy
        rw [ConnectedComponents.coe_eq_coe] at this
        rw [this]
        exact mem_connectedComponent)
  invFun g := ⟨fun x ↦ g (ConnectedComponents.mk x),
    IsLocallyConstant.of_constant_on_connected_components fun x y hy ↦ by
      congr 1
      exact ConnectedComponents.coe_eq_coe'.mpr hy⟩
  map_add' _ _ := by
    funext c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl
  map_smul' _ _ := by
    funext c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl
  left_inv f := LocallyConstant.ext fun _ ↦ rfl
  right_inv g := by
    funext c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl

/-- Applying `locallyConstantEquivConnectedComponents` to a component `ConnectedComponents.mk x`
evaluates the locally constant function at `x`. -/
@[simp]
theorem locallyConstantEquivConnectedComponents_apply {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] (f : LocallyConstant X ℝ) (x : X) :
    locallyConstantEquivConnectedComponents X f (ConnectedComponents.mk x) = f x := by
  rw [locallyConstantEquivConnectedComponents]
  rfl

/-- The inverse of `locallyConstantEquivConnectedComponents` pulls a function on connected
components back along `ConnectedComponents.mk`. -/
@[simp]
theorem locallyConstantEquivConnectedComponents_symm_apply {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] (g : ConnectedComponents X → ℝ) (x : X) :
    (locallyConstantEquivConnectedComponents X).symm g x = g (ConnectedComponents.mk x) := by
  rw [locallyConstantEquivConnectedComponents]
  rfl

/-- A smooth `0`-form `φ` on `M` is closed (`dφ = 0`) if and only if its differential vanishes at
every point, which holds if and only if `φ` is locally constant. -/
theorem mem_closedForms_zero_iff_mfderiv_eq_zero (φ : SmoothForm I M ℝ 0) :
    (φ ∈ closedForms I M 0 ↔ ∀ x : M, mfderiv I 𝓘(ℝ, ℝ) (fun y ↦ φ.1 y 0) x = 0) ∧
      (φ ∈ closedForms I M 0 ↔ IsLocallyConstant fun x ↦ φ.1 x 0) := by
  constructor
  · rw [mem_closedForms]
    have hEq := RoughForm.eq_ofFunction (I := I) φ.1
    conv_lhs => rw [hEq, funext_iff]
    exact forall_congr' fun x ↦ by
      simpa only [Pi.zero_apply] using
        (mextDeriv_ofFunction_apply_eq_zero_iff (I := I) (f := fun y ↦ φ.1 y 0) (x := x))
  · exact mem_closedForms_zero_iff I φ

variable (M) in
/-- For any locally connected smooth manifold `M`, degree-zero de Rham cohomology `H⁰(M)` is
linearly isomorphic to the space of real-valued functions on `ConnectedComponents M`. -/
def deRhamCohomologyZeroEquivConnectedComponents [LocallyConnectedSpace M] :
    deRhamCohomology I M 0 ≃ₗ[ℝ] (ConnectedComponents M → ℝ) :=
  deRhamCohomologyZeroEquiv I M ≪≫ₗ locallyConstantEquivConnectedComponents M

/-- On a closed `0`-form, `deRhamCohomologyZeroEquivConnectedComponents` evaluates the constant
value on each connected component. -/
@[simp]
theorem deRhamCohomologyZeroEquivConnectedComponents_mk [LocallyConnectedSpace M]
    (φ : closedForms I M 0) (x : M) :
    deRhamCohomologyZeroEquivConnectedComponents I M (deRhamCohomology.mk I 0 φ)
      (ConnectedComponents.mk x) = φ.1.1 x 0 := by
  rw [deRhamCohomologyZeroEquivConnectedComponents, LinearEquiv.trans_apply,
    locallyConstantEquivConnectedComponents_apply, deRhamCohomologyZeroEquiv_mk]

variable (M) in
/-- Given an explicit enumeration `e : ConnectedComponents M ≃ Fin r` of the connected components
of a locally connected smooth manifold `M`, `H⁰(M)` is linearly isomorphic to `Fin r → ℝ`. -/
def deRhamCohomologyZeroEquivFin [LocallyConnectedSpace M] {r : ℕ}
    (e : ConnectedComponents M ≃ Fin r) :
    deRhamCohomology I M 0 ≃ₗ[ℝ] (Fin r → ℝ) :=
  deRhamCohomologyZeroEquivConnectedComponents I M ≪≫ₗ
    LinearEquiv.funCongrLeft ℝ ℝ e.symm

/-- If a locally connected smooth manifold `M` has finitely many connected components, say `r` of
them, then `H⁰(M) ≃ₗ[ℝ] (Fin r → ℝ)`. -/
theorem prop_2_1_counting_connected_components [LocallyConnectedSpace M]
    [Finite (ConnectedComponents M)] {r : ℕ} (hr : Nat.card (ConnectedComponents M) = r) :
    Nonempty (deRhamCohomology I M 0 ≃ₗ[ℝ] (Fin r → ℝ)) :=
  ⟨deRhamCohomologyZeroEquivFin I M (Finite.equivFinOfCardEq hr)⟩

variable (M) in
/-- The dimension of `H⁰(M)` equals the number of connected components of a locally connected
smooth manifold `M` (with both sides equal to `0` if there are infinitely many components). -/
theorem finrank_deRhamCohomology_zero_eq_card_connectedComponents [LocallyConnectedSpace M] :
    Module.finrank ℝ (deRhamCohomology I M 0) = Nat.card (ConnectedComponents M) := by
  rw [(deRhamCohomologyZeroEquivConnectedComponents I M).finrank_eq]
  rcases finite_or_infinite (ConnectedComponents M) with hfin | hinf
  · have : Fintype (ConnectedComponents M) := Fintype.ofFinite _
    rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
  · rw [Nat.card_eq_zero_of_infinite, Module.finrank, rank_fun_infinite]
    exact Cardinal.toNat_apply_of_aleph0_le (Cardinal.infinite_iff.mp inferInstance)

variable (M) in
/-- For a connected smooth manifold `M`, degree-zero de Rham cohomology is linearly isomorphic to
`ℝ`, sending the class of the constant function `r` to `r`. -/
def cor_2_1_1_connected_degree_zero [ConnectedSpace M] :
    deRhamCohomology I M 0 ≃ₗ[ℝ] ℝ :=
  (LinearEquiv.ofBijective (deRhamCohomology.const I M)
    (show Function.Bijective (deRhamCohomology.const I M) from
      ⟨deRhamCohomology.const_injective,
        fun c ↦ (deRhamCohomology.exists_eq_const c).imp fun _ h ↦ h.symm⟩)).symm

/-- The isomorphism `H⁰(M) ≃ₗ[ℝ] ℝ` on a connected manifold sends `const r` to `r`. -/
@[simp]
theorem cor_2_1_1_connected_degree_zero_const [ConnectedSpace M] (r : ℝ) :
    cor_2_1_1_connected_degree_zero I M (deRhamCohomology.const I M r) = r := by
  rw [cor_2_1_1_connected_degree_zero, LinearEquiv.symm_apply_eq]
  exact (LinearEquiv.ofBijective_apply (deRhamCohomology.const I M) _).symm

/-- The inverse of `cor_2_1_1_connected_degree_zero` sends `r` to `deRhamCohomology.const I M r`. -/
@[simp]
theorem cor_2_1_1_connected_degree_zero_symm_apply [ConnectedSpace M] (r : ℝ) :
    (cor_2_1_1_connected_degree_zero I M).symm r = deRhamCohomology.const I M r := by
  rw [cor_2_1_1_connected_degree_zero, LinearEquiv.symm_symm]
  exact LinearEquiv.ofBijective_apply (deRhamCohomology.const I M) _

/-- On a connected manifold, the isomorphism `H⁰(M) ≃ₗ[ℝ] ℝ` evaluates a closed `0`-form at any
point `x : M`. -/
theorem cor_2_1_1_connected_degree_zero_mk [ConnectedSpace M] (φ : closedForms I M 0) (x : M) :
    cor_2_1_1_connected_degree_zero I M (deRhamCohomology.mk I 0 φ) = φ.1.1 x 0 := by
  have hlc : IsLocallyConstant fun y ↦ φ.1.1 y 0 := (mem_closedForms_zero_iff I φ.1).mp φ.2
  have hmk : deRhamCohomology.mk I 0 φ = deRhamCohomology.const I M (φ.1.1 x 0) := by
    apply (deRhamCohomologyZeroEquiv I M).injective
    ext y
    rw [deRhamCohomologyZeroEquiv_mk, deRhamCohomology.deRhamCohomologyZeroEquiv_const,
      LocallyConstant.coe_const, Function.const_apply]
    exact hlc.apply_eq_of_preconnectedSpace y x
  rw [hmk, cor_2_1_1_connected_degree_zero_const]

/-- On an `n`-dimensional smooth manifold, every alternating `k`-form on every tangent space
vanishes whenever `k > n`, so the only smooth `k`-form on `M` is the zero form. -/
theorem subsingleton_smoothForm_of_dim_lt [FiniteDimensional ℝ E] {n k : ℕ}
    (hn : Module.finrank ℝ E = n) (hk : n < k) :
    Subsingleton (SmoothForm I M ℝ k) := by
  refine _root_.subsingleton_of_forall_eq 0 fun η ↦ ?_
  exact SmoothForm.eq_zero_of_finrank_lt (hn ▸ hk) η

/-- If `M` is a smooth manifold of dimension `n`, then `H^k(M) = 0` for all `k > n`. -/
theorem prop_2_2_vanishing_above_dim [FiniteDimensional ℝ E] {n k : ℕ}
    (hn : Module.finrank ℝ E = n) (hk : n < k) :
    Subsingleton (deRhamCohomology I M k) := by
  have hforms : Subsingleton (SmoothForm I M ℝ k) := subsingleton_smoothForm_of_dim_lt I hn hk
  refine _root_.subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨η, rfl⟩ := deRhamCohomology.mk_surjective I k c
  have hη : η = 0 := Subtype.ext (Subsingleton.elim η.1 0)
  rw [hη, map_zero]

/-- On an `n`-dimensional smooth manifold, `finrank ℝ H^k(M) = 0` for all `k > n`. -/
theorem finrank_deRhamCohomology_eq_zero_of_dim_lt [FiniteDimensional ℝ E] {n k : ℕ}
    (hn : Module.finrank ℝ E = n) (hk : n < k) :
    Module.finrank ℝ (deRhamCohomology I M k) = 0 := by
  have := prop_2_2_vanishing_above_dim (M := M) I hn hk
  exact Module.finrank_zero_of_subsingleton

end BasicProperties

/-! ### Example: De Rham Cohomology of the Real Line `ℝ¹` -/

section RealLineExample

/-- Degree-zero de Rham cohomology of the real line is `H⁰(ℝ) ≃ₗ[ℝ] ℝ`. -/
def example_real_line_H0 : deRhamCohomology 𝓘(ℝ, ℝ) ℝ 0 ≃ₗ[ℝ] ℝ :=
  cor_2_1_1_connected_degree_zero 𝓘(ℝ, ℝ) ℝ

/-- Every smooth `1`-form on the real line is closed, because there are no nonzero `2`-forms on
`ℝ`. -/
theorem realLine_oneForm_mem_closedForms (η : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1) :
    η ∈ closedForms 𝓘(ℝ, ℝ) ℝ 1 := by
  have h2 : Subsingleton (SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 2) :=
    subsingleton_smoothForm_of_dim_lt 𝓘(ℝ, ℝ) (Module.finrank_self ℝ) (by decide)
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero]
  exact Subsingleton.elim _ 0

/-- The explicit antiderivative `g(x) = ∫₀ˣ f(t) dt` of a smooth `1`-form `η = f(x) dx` on `ℝ`. -/
def realLineAntiderivative (η : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, η.1 t (fun _ ↦ 1)

/-- The coefficient function `t ↦ η(t)(1)` of a smooth `1`-form on `ℝ` is smooth. -/
private theorem contDiff_realLine_coeff (η : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ η.1 t (fun _ ↦ 1)) := by
  have hη : ContDiff ℝ ∞ (η.1 : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ) :=
    (isSmoothForm_modelSpace_iff (E := ℝ) (F := ℝ)).mp η.isSmoothForm
  let ev : (ℝ [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousAlternatingMap.apply ℝ ℝ ℝ (fun _ : Fin 1 ↦ (1 : ℝ))
  exact ev.contDiff.comp hη

/-- The explicit antiderivative `g(x) = ∫₀ˣ η(t)(1) dt` has derivative `g'(x) = η(x)(1)` at every
`x ∈ ℝ`. -/
theorem hasDerivAt_realLineAntiderivative (η : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1) (x : ℝ) :
    HasDerivAt (realLineAntiderivative η) (η.1 x (fun _ ↦ 1)) x :=
  ((contDiff_realLine_coeff η).continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

/-- The explicit antiderivative of a smooth `1`-form on `ℝ` is smooth. -/
theorem contDiff_realLineAntiderivative (η : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1) :
    ContDiff ℝ ∞ (realLineAntiderivative η) := by
  rw [contDiff_infty_iff_fderiv]
  refine ⟨fun x ↦ (hasDerivAt_realLineAntiderivative η x).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ (realLineAntiderivative η) =
      fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (η.1 x (fun _ ↦ 1)) := by
    funext x
    exact (hasDerivAt_realLineAntiderivative η x).hasFDerivAt.fderiv
  rw [hfderiv]
  exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.comp
    (contDiff_realLine_coeff η)

/-- The exterior derivative of `realLineAntiderivative η` equals `η` (`dg = η`). -/
theorem mextDeriv_realLineAntiderivative (η : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1) :
    mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ℝ) (realLineAntiderivative η)) = η.1 := by
  funext x
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0] := by
    ext i
    fin_cases i
    rfl
  rw [hv, mextDeriv_ofFunction_apply, ← mvfderiv_apply_eq_mfderiv_apply,
    mvfderiv_eq_fderiv_apply, (hasDerivAt_realLineAntiderivative η x).hasFDerivAt.fderiv]
  let e₁ : Fin 1 → TangentSpace 𝓘(ℝ, ℝ) x := fun _ ↦ (1 : ℝ)
  let r : ℝ := v 0
  let c : ℝ := η.1 x e₁
  have h1 : ![v 0] = Function.update e₁ 0 (r • (1 : TangentSpace 𝓘(ℝ, ℝ) x)) := by
    funext i
    rw [Fin.eq_zero i, Function.update_self]
    exact (show r = r * (1 : ℝ) from (mul_one r).symm)
  have h2 : e₁ = Function.update e₁ 0 (1 : TangentSpace 𝓘(ℝ, ℝ) x) := by
    funext i
    rw [Fin.eq_zero i, Function.update_self]
    rfl
  have hsmul : η.1 x ![v 0] = r • c := by
    rw [h1, (η.1 x).map_update_smul, ← h2]
  change r • c = η.1 x ![v 0]
  exact hsmul.symm

/-- Every smooth `1`-form on the real line is exact. -/
theorem realLine_oneForm_mem_exactForms (η : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1) :
    η ∈ exactForms 𝓘(ℝ, ℝ) ℝ 1 := by
  rw [exactForms_succ, LinearMap.mem_range]
  let g : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨realLineAntiderivative η, (contDiff_realLineAntiderivative η).contMDiff⟩
  refine ⟨SmoothForm.ofFunction g, Subtype.ext ?_⟩
  rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction]
  exact mextDeriv_realLineAntiderivative η

/-- The first de Rham cohomology of the real line vanishes (`H¹(ℝ) = 0`). -/
theorem example_real_line_H1 : Subsingleton (deRhamCohomology 𝓘(ℝ, ℝ) ℝ 1) := by
  refine _root_.subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨η, rfl⟩ := deRhamCohomology.mk_surjective 𝓘(ℝ, ℝ) 1 c
  exact (deRhamCohomology.mk_eq_zero_iff 𝓘(ℝ, ℝ) 1 η).mpr
    (realLine_oneForm_mem_exactForms η.1)

/-- Full de Rham cohomology of the real line: `H⁰(ℝ) ≃ₗ[ℝ] ℝ` and `H^k(ℝ) = 0` for all `k ≥ 1`. -/
theorem example_real_line_cohomology (k : ℕ) :
    (k = 0 → Nonempty (deRhamCohomology 𝓘(ℝ, ℝ) ℝ k ≃ₗ[ℝ] ℝ)) ∧
      (1 ≤ k → Subsingleton (deRhamCohomology 𝓘(ℝ, ℝ) ℝ k)) := by
  constructor
  · rintro rfl
    exact ⟨example_real_line_H0⟩
  · intro hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact example_real_line_H1
    · exact prop_2_2_vanishing_above_dim 𝓘(ℝ, ℝ) (Module.finrank_self ℝ) hlt

/-- Dimension formula for the de Rham cohomology of the real line: `dim H^k(ℝ) = 1` for `k = 0`
and `0` for `k ≥ 1`. -/
theorem example_real_line_finrank (k : ℕ) :
    Module.finrank ℝ (deRhamCohomology 𝓘(ℝ, ℝ) ℝ k) = if k = 0 then 1 else 0 := by
  cases k with
  | zero =>
    simp only [↓reduceIte]
    rw [example_real_line_H0.finrank_eq, Module.finrank_self]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have := (example_real_line_cohomology (k + 1)).2 (Nat.succ_le_succ (Nat.zero_le k))
    exact Module.finrank_zero_of_subsingleton

end RealLineExample

end Papers.arxiv_2411_06296
