module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serdar Çite, Oğul Esen, "Locally Conformal
   Higher Order Lagrangian Dynamics", arXiv:2411.17300 (v1), https://arxiv.org/abs/2411.17300v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_17300/README.md.
-/

public import Papers.arxiv_2411_17300.LCSGeometry
public import Papers.arxiv_2411_17300.LowOrderLagrangian
public import Papers.arxiv_2411_17300.HigherOrderEulerLagrange
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Locally Conformal Chiral Oscillator

This module formalizes Section 9 (`\label{sec:examp}`, A Locally Conformal Chiral Oscillator) of
Serdar Çite and Oğul Esen, *Locally Conformal Higher Order Lagrangian Dynamics*
(`arXiv:2411.17300v1`), under standard Lean axioms.

## Main declarations

* `puncturedPlane`, `leeOneForm`, `leeOneForm_apply`, `isClosed_leeOneForm`,
  `isLCS_cotangentPuncturedPlane`: the punctured Euclidean plane `Q = ℝ² \ {0}`, its closed Lee
  one-form `ϑ(x, y) = 2 (x dy - y dx) / (x² + y²)`, and the resulting LCS structure on `T*Q`.
* `unitCircleCurve`, `integral_leeOneForm_unitCircle`, `not_exact_leeOneForm`: failure of global
  exactness of `ϑ` on `Q`, proved via its nonzero period `4π` around the unit circle.
* `rightHalfPlane`, `polarConformalFactor`, `polarConformalFactorSmooth`,
  `leeOneForm_eq_exact_rightHalfPlane`: local polar potential `σ_α(x, y) = 2 arctan(y / x)` on the
  right half-plane `{q | 0 < q 0}` satisfying `ϑ = dσ_α`.
* `leviCivita2`, `leviCivita2_swap`, `chiralLagrangian`, `chiralLagrangian_posPartial`,
  `chiralLagrangian_velPartial`, `chiralLagrangian_accelPartial`,
  `eulerLagrange2_chiralLagrangian`: the $2 \times 2$ Levi-Civita symbol, the chiral oscillator
  Lagrangian `L(q, q̇, q̈)`, its coordinate partial derivatives, and its classical third-order
  Euler–Lagrange operator `λ ∑_j ε_{ij} q^j_{(3)} - m q̈^i`.
* `conformalLagrangian2_chiralLagrangian_apply`, `conformalForcing2_chiralLagrangian`,
  `locallyConformalEulerLagrange2_chiralOscillator_iff`: the local conformal chiral Lagrangian
  `L_α = e^{-σ} L` and the locally conformal second-order Euler–Lagrange equations.
* `chiralOscillator_polarWitness`: explicit intended-domain witness on the right half-plane with
  `σ(q) = 2 arctan(q¹ / q⁰)`, `λ = 1`, `m = 1`, and `q(t) = (1, t)`, verifying nonvanishing
  Lee components and exact conformal forcing `𝒜²_0[L](0) = -2 ≠ 0`.

## Source correspondence

* Section 9 (`\label{sec:examp}`, `main.tex`, `arXiv:2411.17300v1`):
  - Punctured plane and closed non-exact Lee one-form: `puncturedPlane`,
    `leeOneForm`, `isClosed_leeOneForm`, `not_exact_leeOneForm`, `polarConformalFactor`,
    `leeOneForm_eq_exact_rightHalfPlane`.
  - Chiral oscillator Lagrangian (`\label{chiral-osc}`, eq. (70)): `leviCivita2`,
    `chiralLagrangian`.
  - Classical chiral Euler–Lagrange equations (eq. (71)): `eulerLagrange2_chiralLagrangian`.
  - Local conformal chiral Lagrangian (eq. (72)): `conformalLagrangian2_chiralLagrangian_apply`.
  - Locally conformal chiral Euler–Lagrange equations (eqs. (73)–(74)):
    `chiralLagrangian_posPartial`, `chiralLagrangian_velPartial`,
    `chiralLagrangian_accelPartial`, `locallyConformalEulerLagrange2_chiralOscillator_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_17300

open Bundle Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Interval Manifold Topology

/-! ### Punctured Plane and Closed Non-Exact Lee One-Form -/

section PuncturedPlaneLee

/-- Open subset `ℝ² \ {0}` inside `Fin 2 → ℝ`. -/
def puncturedPlaneOpen : Opens (Fin 2 → ℝ) :=
  ⟨{q : Fin 2 → ℝ | q ≠ 0}, isOpen_ne⟩

/-- The two-dimensional punctured Euclidean plane `Q = ℝ² \ {0}`, inheriting the open subtype
smooth manifold structure over `𝓘(ℝ, Fin 2 → ℝ)`. -/
abbrev puncturedPlane : Type := puncturedPlaneOpen

/-- On `Q = ℝ² \ {0}`, the squared Euclidean radius `x² + y²` is strictly positive. -/
theorem puncturedPlane_sum_sq_pos (q : puncturedPlane) : 0 < q.1 0 ^ 2 + q.1 1 ^ 2 := by
  by_contra hle
  push Not at hle
  have h0 : q.1 0 = 0 := by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)]
  have h1 : q.1 1 = 0 := by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)]
  apply q.2
  ext i
  fin_cases i <;> assumption

/-- On `Q = ℝ² \ {0}`, the squared Euclidean radius `x² + y²` is nonzero. -/
theorem puncturedPlane_sum_sq_ne_zero (q : puncturedPlane) : q.1 0 ^ 2 + q.1 1 ^ 2 ≠ 0 :=
  (puncturedPlane_sum_sq_pos q).ne'

/-- Smooth function `q ↦ (q⁰² + q¹²)⁻¹` on the punctured plane `Q = ℝ² \ {0}`. -/
noncomputable def puncturedPlaneInvRadiusSq : C^∞⟮𝓘(ℝ, Fin 2 → ℝ), puncturedPlane; ℝ⟯ :=
  ⟨fun q ↦ (q.1 0 ^ 2 + q.1 1 ^ 2)⁻¹, by
    have hnum : ContDiff ℝ ∞ (fun z : Fin 2 → ℝ ↦ z 0 ^ 2 + z 1 ^ 2) :=
      ((contDiff_pi.mp contDiff_id 0).pow 2).add ((contDiff_pi.mp contDiff_id 1).pow 2)
    have hcomp : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) ∞
        (fun q : puncturedPlane ↦ q.1 0 ^ 2 + q.1 1 ^ 2) :=
      hnum.contMDiff.comp (contMDiff_subtype_val (U := puncturedPlaneOpen))
    intro q
    exact (hcomp.contMDiffAt).inv₀ (puncturedPlane_sum_sq_ne_zero q)⟩

/-- Bilinear numerator `q ↦ (v ↦ 2 (q⁰ v¹ - q¹ v⁰))` of the planar Lee one-form. -/
noncomputable def leeNumeratorCLM : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ 2 * (q 0 * v 1 - q 1 * v 0)
            map_add' := fun v w ↦ by simp only [Pi.add_apply]; ring
            map_smul' := fun c v ↦ by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
              ring }
      map_add' := fun q₁ q₂ ↦ by
        ext v
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Pi.add_apply, add_apply]
        ring
      map_smul' := fun c q ↦ by
        ext v
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Pi.smul_apply, smul_eq_mul, FunLike.coe_smul, RingHom.id_apply]
        ring }

/-- Continuous linear identification of `((Fin 2 → ℝ) →L[ℝ] ℝ)` with alternating `1`-forms. -/
noncomputable def ofSubsingletonOneFormCLM :
    ((Fin 2 → ℝ) →L[ℝ] ℝ) →L[ℝ] ((Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun L ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 2 → ℝ) ℝ (0 : Fin 1) L
      map_add' := fun L₁ L₂ ↦ by ext v; rfl
      map_smul' := fun c L ↦ by ext v; rfl }
    1
    (fun L ↦ by
      rw [one_mul]
      refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg L) fun v ↦ ?_
      simp only [Fin.prod_univ_one]
      exact L.le_opNorm (v 0))

/-- Smooth global one-form `2 (x dy - y dx)` on `Fin 2 → ℝ`. -/
noncomputable def leeNumeratorForm : TauCeti.SmoothForm 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ) ℝ 1 :=
  ⟨fun q ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 2 → ℝ) ℝ (0 : Fin 1)
      (leeNumeratorCLM q), by
    have hcd : ContDiff ℝ ∞ (fun q : Fin 2 → ℝ ↦
        ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 2 → ℝ) ℝ (0 : Fin 1)
          (leeNumeratorCLM q)) :=
      (ofSubsingletonOneFormCLM.comp leeNumeratorCLM).contDiff
    exact (TauCeti.isSmoothForm_modelSpace_iff.mpr hcd).mem_smoothBundleForms⟩

/-- The Lee one-form `\vartheta(x, y) = 2 \frac{x\,dy - y\,dx}{x^2 + y^2}` on the punctured
plane `Q = ℝ² \ {0}`. -/
noncomputable def leeOneForm : TauCeti.SmoothForm 𝓘(ℝ, Fin 2 → ℝ) puncturedPlane ℝ 1 :=
  TauCeti.SmoothForm.funSMulₗ puncturedPlaneInvRadiusSq
    (TauCeti.SmoothForm.mpullback (Subtype.val : puncturedPlane → Fin 2 → ℝ)
      (contMDiff_subtype_val (U := puncturedPlaneOpen)) leeNumeratorForm)

/-- Pointwise evaluation of `leeOneForm` at `q = (x, y) ≠ 0` on a tangent vector `v = (v₀, v₁)`:
`\vartheta_q(v) = 2 (x v₁ - y v₀) / (x² + y²)`. -/
@[simp]
theorem leeOneForm_apply (q : puncturedPlane) (v : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) q) :
    leeOneForm.1 q ![v] = 2 * (q.1 0 * v 1 - q.1 1 * v 0) / (q.1 0 ^ 2 + q.1 1 ^ 2) := by
  rw [leeOneForm, TauCeti.SmoothForm.coe_funSMulₗ]
  dsimp only
  rw [ContinuousAlternatingMap.smul_apply, TauCeti.SmoothForm.coe_mpullback,
    TauCeti.mpullback_apply]
  have hval : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      (Subtype.val : puncturedPlane → Fin 2 → ℝ) q v = v := by
    rw [TauCeti.Manifold.mfderiv_subtype_val (U := puncturedPlaneOpen) q]
    exact TauCeti.Manifold.tangentSpaceOpenEquiv_apply (U := puncturedPlaneOpen) q v
  have harg : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      (Subtype.val : puncturedPlane → Fin 2 → ℝ) q (![v] i)) = ![v] := by
    funext i
    fin_cases i
    exact hval
  rw [harg]
  change (q.1 0 ^ 2 + q.1 1 ^ 2)⁻¹ • (2 * (q.1 0 * v 1 - q.1 1 * v 0)) = _
  rw [smul_eq_mul, div_eq_inv_mul]

/-- Coordinate evaluation of `leeOneForm` on `v : Fin 2 → ℝ`. -/
theorem leeOneForm_apply_coord (q : puncturedPlane) (v : Fin 2 → ℝ) :
    leeOneForm.1 q ![ (v : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) q) ] =
      2 * (q.1 0 * v 1 - q.1 1 * v 0) / (q.1 0 ^ 2 + q.1 1 ^ 2) :=
  leeOneForm_apply q v

/-- Flat coordinate expression of `leeOneForm` on `Fin 2 → ℝ`. -/
private noncomputable def flatLeeOneForm (z : Fin 2 → ℝ) :
    (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  (z 0 ^ 2 + z 1 ^ 2)⁻¹ •
    ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 2 → ℝ) ℝ (0 : Fin 1) (leeNumeratorCLM z)

private lemma flatLeeOneForm_apply (z v : Fin 2 → ℝ) :
    flatLeeOneForm z ![v] = 2 * (z 0 * v 1 - z 1 * v 0) / (z 0 ^ 2 + z 1 ^ 2) := by
  simp only [flatLeeOneForm, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero, smul_eq_mul,
    div_eq_inv_mul]
  rfl

private lemma flatLeeOneForm_differentiableAt {z : Fin 2 → ℝ} (hz : z ≠ 0) :
    DifferentiableAt ℝ flatLeeOneForm z := by
  have hpos : 0 < z 0 ^ 2 + z 1 ^ 2 := puncturedPlane_sum_sq_pos ⟨z, hz⟩
  have hrad : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 0 ^ 2 + y 1 ^ 2) z := by
    fun_prop
  have hinv : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ (y 0 ^ 2 + y 1 ^ 2)⁻¹) z :=
    hrad.inv hpos.ne'
  have hlin : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 2 → ℝ) ℝ (0 : Fin 1) (leeNumeratorCLM y)) z :=
    (ofSubsingletonOneFormCLM.comp leeNumeratorCLM).differentiableAt
  exact hinv.smul hlin

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y)
      ((g x ^ 2)⁻¹ • (g x • f' - f x • g')) x := by
  have hinv_id : HasDerivAt (fun u : ℝ ↦ u⁻¹) (-(g x ^ 2)⁻¹) (g x) := by
    have h1 := (hasDerivAt_id' (g x)).inv hg0
    rwa [neg_div, one_div] at h1
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) ((-(g x ^ 2)⁻¹) • g') x :=
    hinv_id.comp_hasFDerivAt x hg
  have hmul := hf.mul hinv
  refine hmul.congr_fderiv ?_
  ext v
  simp only [smul_apply, add_apply, sub_apply, smul_eq_mul]
  field_simp [hg0]
  ring

private lemma flatLeeOneForm_eval_hasFDerivAt {z : Fin 2 → ℝ} (hz : z ≠ 0) (u : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ flatLeeOneForm y (fun _ ↦ u))
      (((z 0 ^ 2 + z 1 ^ 2) ^ 2)⁻¹ •
        ((z 0 ^ 2 + z 1 ^ 2) •
          ((2 * u 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
            (2 * u 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) -
        (2 * (z 0 * u 1 - z 1 * u 0)) •
          ((2 * z 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
            (2 * z 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1))) z := by
  have hpos : 0 < z 0 ^ 2 + z 1 ^ 2 := puncturedPlane_sum_sq_pos ⟨z, hz⟩
  have h0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have hnum : HasFDerivAt (fun y : Fin 2 → ℝ ↦ 2 * (y 0 * u 1 - y 1 * u 0))
      ((2 * u 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
        (2 * u 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) z := by
    have ha := ((h0.mul_const (u 1)).sub (h1.mul_const (u 0))).const_mul (2 : ℝ)
    refine ha.congr_fderiv ?_
    ext v
    simp only [smul_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hden : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2 + y 1 ^ 2)
      ((2 * z 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        (2 * z 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) z := by
    have hd0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2)
        ((2 * z 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) z := by
      simpa [pow_two, two_mul] using (h0.pow 2)
    have hd1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1 ^ 2)
        ((2 * z 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) z := by
      simpa [pow_two, two_mul] using (h1.pow 2)
    exact hd0.add hd1
  have hquot := hasFDerivAt_div_real hnum hden hpos.ne'
  refine hquot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  have hu : (fun _ : Fin 1 ↦ u) = ![u] := by
    funext i
    fin_cases i
    rfl
  rw [hu]
  exact flatLeeOneForm_apply y u

private lemma extDeriv_flatLeeOneForm_eq_zero {z : Fin 2 → ℝ} (hz : z ≠ 0) :
    extDeriv flatLeeOneForm z = 0 := by
  ext v
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv, TauCeti.extDeriv_apply_pair_of_differentiableAt (flatLeeOneForm_differentiableAt hz),
    (flatLeeOneForm_eval_hasFDerivAt hz (v 1)).fderiv,
    (flatLeeOneForm_eval_hasFDerivAt hz (v 0)).fderiv]
  have hpos : z 0 ^ 2 + z 1 ^ 2 ≠ 0 := puncturedPlane_sum_sq_ne_zero ⟨z, hz⟩
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  change _ = (0 : ℝ)
  field_simp [hpos]
  ring

/-- The Lee one-form `\vartheta` on `Q = ℝ² \ {0}` is closed (`d\vartheta = 0`). -/
theorem isClosed_leeOneForm : leeOneForm.IsClosed := by
  rw [TauCeti.SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]
  intro q₀
  have hsmooth : TauCeti.IsSmoothForm 𝓘(ℝ, Fin 2 → ℝ) 1 leeOneForm.1 :=
    leeOneForm.isSmoothForm.of_le (by norm_num)
  have htarget :
      (extChartAt 𝓘(ℝ, Fin 2 → ℝ) q₀).target = (puncturedPlaneOpen : Set (Fin 2 → ℝ)) := by
    simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr]
  have hz_mem : extChartAt 𝓘(ℝ, Fin 2 → ℝ) q₀ q₀ ∈
      interior (extChartAt 𝓘(ℝ, Fin 2 → ℝ) q₀).target := by
    rw [htarget, puncturedPlaneOpen.isOpen.interior_eq]
    exact q₀.2
  have hself : TauCeti.RoughForm.inChartAt (TauCeti.mextDeriv leeOneForm.1) q₀
      (extChartAt 𝓘(ℝ, Fin 2 → ℝ) q₀ q₀) = TauCeti.mextDeriv leeOneForm.1 q₀ :=
    TauCeti.RoughForm.inChartAt_extChartAt_self (TauCeti.mextDeriv leeOneForm.1) q₀
  rw [← hself, hsmooth.inChartAt_mextDeriv_eq_extDeriv q₀ hz_mem]
  have hev : TauCeti.RoughForm.inChartAt leeOneForm.1 q₀ =ᶠ[𝓝 (extChartAt 𝓘(ℝ, Fin 2 → ℝ) q₀ q₀)]
      flatLeeOneForm := by
    filter_upwards [isOpen_interior.mem_nhds hz_mem] with z hz
    have hz' : z ∈ (puncturedPlaneOpen : Set (Fin 2 → ℝ)) := by
      rwa [htarget, puncturedPlaneOpen.isOpen.interior_eq] at hz
    ext u
    have hu : u = ![u 0] := (FinVec.etaExpand_eq u).symm
    rw [hu, TauCeti.RoughForm.inChartAt_apply]
    have hsymm : (extChartAt 𝓘(ℝ, Fin 2 → ℝ) q₀).symm z = ⟨z, hz'⟩ := by
      apply Subtype.ext
      have hz_tgt : z ∈ (extChartAt 𝓘(ℝ, Fin 2 → ℝ) q₀).target := htarget ▸ hz'
      have h1 := (extChartAt 𝓘(ℝ, Fin 2 → ℝ) q₀).right_inv hz_tgt
      simpa [extChartAt, Opens.chartAt_eq] using h1
    have hmf (v : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) z) :
        mfderivWithin 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ)
          (extChartAt 𝓘(ℝ, Fin 2 → ℝ) q₀).symm (range 𝓘(ℝ, Fin 2 → ℝ)) z v = v := by
      simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
      rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply
        (I := 𝓘(ℝ, Fin 2 → ℝ)) (J := 𝓘(ℝ, Fin 2 → ℝ)) (U := puncturedPlaneOpen) v]
      have heq : ((Subtype.val : puncturedPlane → Fin 2 → ℝ) ∘
          (extChartAt 𝓘(ℝ, Fin 2 → ℝ) q₀).symm) =ᶠ[𝓝 z] id := by
        filter_upwards [puncturedPlaneOpen.isOpen.mem_nhds hz'] with w hw
        have hw_tgt : w ∈ (extChartAt 𝓘(ℝ, Fin 2 → ℝ) q₀).target := htarget ▸ hw
        have h1 := (extChartAt 𝓘(ℝ, Fin 2 → ℝ) q₀).right_inv hw_tgt
        simpa [extChartAt, Opens.chartAt_eq] using h1
      rw [heq.mfderiv_eq, mfderiv_id]
      rfl
    have harg : (fun i : Fin 1 ↦ mfderivWithin 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ)
        (extChartAt 𝓘(ℝ, Fin 2 → ℝ) q₀).symm (range 𝓘(ℝ, Fin 2 → ℝ)) z (![u 0] i)) =
        ![u 0] := by
      funext i
      fin_cases i
      exact hmf (u 0)
    rw [harg, hsymm]
    exact (leeOneForm_apply_coord ⟨z, hz'⟩ (u 0)).trans (flatLeeOneForm_apply z (u 0)).symm
  have hq₀ : extChartAt 𝓘(ℝ, Fin 2 → ℝ) q₀ q₀ = (q₀ : Fin 2 → ℝ) := by
    simp [extChartAt, Opens.chartAt_eq]
  rw [hev.extDeriv_eq, hq₀, extDeriv_flatLeeOneForm_eq_zero q₀.2]
  rfl

/-- The cotangent bundle `T*(ℝ² \ {0})` equipped with `Ω_φ = -d_φ Θ_Q` and `φ = π_Q^* ϑ` is a
locally conformally symplectic manifold. -/
theorem isLCS_cotangentPuncturedPlane :
    IsLCS (cotangentLCSForm 𝓘(ℝ, Fin 2 → ℝ) puncturedPlane leeOneForm)
      (cotangentLeeForm 𝓘(ℝ, Fin 2 → ℝ) puncturedPlane leeOneForm) :=
  isLCS_cotangentLCSForm 𝓘(ℝ, Fin 2 → ℝ) puncturedPlane isClosed_leeOneForm

/-! ### Non-Exactness of the Lee One-Form via Unit-Circle Period -/

/-- The unit circle parametrization `γ(t) = (cos t, sin t)` in `Q = ℝ² \ {0}`. -/
noncomputable def unitCircleCurve (t : ℝ) : puncturedPlane :=
  ⟨![Real.cos t, Real.sin t], by
    intro h0
    have hc : Real.cos t = 0 := congrFun h0 0
    have hs : Real.sin t = 0 := congrFun h0 1
    have h1 := Real.cos_sq_add_sin_sq t
    rw [hc, hs] at h1
    norm_num at h1⟩

@[simp]
theorem unitCircleCurve_val_zero (t : ℝ) : (unitCircleCurve t).1 0 = Real.cos t :=
  rfl

@[simp]
theorem unitCircleCurve_val_one (t : ℝ) : (unitCircleCurve t).1 1 = Real.sin t :=
  rfl

theorem unitCircleCurve_two_pi : unitCircleCurve (2 * Real.pi) = unitCircleCurve 0 := by
  ext i
  fin_cases i <;> simp

/-- Along the unit circle `γ(t) = (cos t, sin t)`, `ϑ_{γ(t)}(γ'(t)) = 2` identically. -/
theorem leeOneForm_unitCircleCurve (t : ℝ) :
    leeOneForm.1 (unitCircleCurve t) ![ ![-Real.sin t, Real.cos t] ] = 2 := by
  rw [leeOneForm_apply_coord]
  simp only [unitCircleCurve_val_zero, unitCircleCurve_val_one, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have h1 : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  calc
    2 * (Real.cos t * Real.cos t - Real.sin t * -Real.sin t) /
        (Real.cos t ^ 2 + Real.sin t ^ 2)
      = 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) / (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
    _ = 2 := by rw [h1]; norm_num

/-- The period of `\vartheta` around the unit circle `[0, 2π]` equals `4π ≠ 0`. -/
theorem integral_leeOneForm_unitCircle :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      leeOneForm.1 (unitCircleCurve t) ![ ![-Real.sin t, Real.cos t] ] = 4 * Real.pi := by
  simp only [leeOneForm_unitCircleCurve]
  rw [intervalIntegral.integral_const (c := (2 : ℝ)), smul_eq_mul]
  ring

private lemma hasMFDerivAt_unitCircleCurve (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) unitCircleCurve t
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (![-Real.sin t, Real.cos t] : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) (unitCircleCurve t))) := by
  have hd_val : HasDerivAt (fun s : ℝ ↦ (unitCircleCurve s).1) ![-Real.sin t, Real.cos t] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using Real.hasDerivAt_cos t
    · simpa using Real.hasDerivAt_sin t
  have hmf : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      ((Subtype.val : puncturedPlane → Fin 2 → ℝ) ∘ unitCircleCurve) t
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ![-Real.sin t, Real.cos t]) :=
    hd_val.hasFDerivAt.hasMFDerivAt
  have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) unitCircleCurve t := by
    rw [← TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff (U := puncturedPlaneOpen)]
    exact hmf.mdifferentiableAt
  have hderiv_eq : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) unitCircleCurve t =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (![-Real.sin t, Real.cos t] : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) (unitCircleCurve t)) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hcomp :=
      TauCeti.Manifold.mfderiv_subtype_val_comp_apply
        (I := 𝓘(ℝ, Fin 2 → ℝ)) (J := 𝓘(ℝ, ℝ)) (U := puncturedPlaneOpen)
        (f := unitCircleCurve) (x := t) v
    rw [← hcomp, hmf.mfderiv]
    rfl
  exact hderiv_eq ▸ hdiff.hasMFDerivAt

/-- **Global non-exactness of `\vartheta`**: there is no smooth function
`f : C^∞⟮𝓘(ℝ, Fin 2 → ℝ), puncturedPlane; ℝ⟯` satisfying `df = \vartheta` on `Q = ℝ² \ {0}`. -/
theorem not_exact_leeOneForm :
    ¬ ∃ f : C^∞⟮𝓘(ℝ, Fin 2 → ℝ), puncturedPlane; ℝ⟯,
      TauCeti.mextDerivₗ 𝓘(ℝ, Fin 2 → ℝ) 0 (TauCeti.SmoothForm.ofFunction f) = leeOneForm := by
  rintro ⟨f, hf⟩
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s : ℝ ↦ f (unitCircleCurve s)) 2 t := by
    intro t _
    let df0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) f (unitCircleCurve t)
    have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ unitCircleCurve) t
        (df0.comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ![-Real.sin t, Real.cos t])) :=
      (f.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
        (hasMFDerivAt_unitCircleCurve t)
    have hd : HasDerivAt (fun s : ℝ ↦ f (unitCircleCurve s))
        (df0 ![-Real.sin t, Real.cos t]) t := by
      have hf1 :=
        (hasFDerivWithinAt_univ.mp (by simpa [writtenInExtChartAt] using hcomp.2)).hasDerivAt
      refine hf1.congr_deriv ?_
      rw [ContinuousLinearMap.comp_apply]
      refine (congrArg (tangentSpaceCastModel 𝓘(ℝ, ℝ) (f (unitCircleCurve t))) ?_).trans rfl
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, ContinuousLinearMap.coe_coe]
      exact congrArg df0 (one_smul ℝ _)
    have hval : df0 ![-Real.sin t, Real.cos t] = (2 : ℝ) := by
      let v₀ : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) (unitCircleCurve t) := ![-Real.sin t, Real.cos t]
      have h1 : (TauCeti.mextDerivₗ 𝓘(ℝ, Fin 2 → ℝ) 0 (TauCeti.SmoothForm.ofFunction f)).1
          (unitCircleCurve t) ![v₀] = leeOneForm.1 (unitCircleCurve t) ![v₀] := by
        rw [hf]
      rw [TauCeti.mextDerivₗ_zero_apply, TauCeti.SmoothForm.ofFunction_apply_zero] at h1
      exact h1.trans (leeOneForm_unitCircleCurve t)
    rwa [hval] at hd
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  rw [unitCircleCurve_two_pi, sub_self, intervalIntegral.integral_const, smul_eq_mul] at hint
  linarith [Real.pi_pos]

/-- Equivalent form of `not_exact_leeOneForm` stated directly in terms of `exactLeeForm`. -/
theorem not_exists_exactLeeForm_eq_leeOneForm :
    ¬ ∃ f : C^∞⟮𝓘(ℝ, Fin 2 → ℝ), puncturedPlane; ℝ⟯, exactLeeForm f = leeOneForm :=
  not_exact_leeOneForm

/-! ### Local Polar Conformal Factor on the Right Half-Plane -/

/-- Open right half-plane `{q : Fin 2 → ℝ | 0 < q 0}` inside `Fin 2 → ℝ`. -/
def rightHalfPlaneOpen : Opens (Fin 2 → ℝ) :=
  ⟨{q : Fin 2 → ℝ | 0 < q 0}, isOpen_lt continuous_const (continuous_apply 0)⟩

/-- Submanifold `{q : Fin 2 → ℝ // 0 < q 0}` of the punctured plane where polar angle
`φ = arctan(y / x)` is globally well-defined and smooth. -/
abbrev rightHalfPlane : Type := rightHalfPlaneOpen

/-- Canonical open inclusion `{q | 0 < q 0} → ℝ² \ {0}`. -/
def rightHalfPlaneToPunctured (q : rightHalfPlane) : puncturedPlane :=
  ⟨q.1, fun h0 ↦ by
    have hq : (0 : ℝ) < q.1 0 := q.2
    rw [h0] at hq
    exact lt_irrefl 0 hq⟩

theorem contMDiff_rightHalfPlaneToPunctured :
    ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ rightHalfPlaneToPunctured := by
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff puncturedPlaneOpen]
  exact contMDiff_subtype_val (U := rightHalfPlaneOpen)

/-- Local polar conformal exponent `\sigma_\alpha(x, y) = 2 \arctan(y / x)`. -/
noncomputable def polarConformalFactor (q : Fin 2 → ℝ) : ℝ :=
  2 * Real.arctan (q 1 / q 0)

theorem polarConformalFactor_def (q : Fin 2 → ℝ) :
    polarConformalFactor q = 2 * Real.arctan (q 1 / q 0) :=
  rfl

/-- `polarConformalFactor` is `C^∞` at every point with `q 0 ≠ 0`. -/
theorem contDiffAt_polarConformalFactor {q : Fin 2 → ℝ} (hq0 : q 0 ≠ 0) :
    ContDiffAt ℝ ∞ polarConformalFactor q := by
  have h0 : ContDiffAt ℝ ∞ (fun y : Fin 2 → ℝ ↦ y 0) q :=
    (contDiff_pi.mp contDiff_id 0).contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun y : Fin 2 → ℝ ↦ y 1) q :=
    (contDiff_pi.mp contDiff_id 1).contDiffAt
  exact ContDiffAt.mul contDiffAt_const
    (Real.contDiff_arctan.contDiffAt.comp q (h1.div h0 hq0))

/-- Smoothness of `\sigma_\alpha(x, y) = 2 \arctan(y / x)` on `{q | 0 < q 0}`. -/
noncomputable def polarConformalFactorSmooth :
    C^∞⟮𝓘(ℝ, Fin 2 → ℝ), rightHalfPlane; ℝ⟯ :=
  ⟨fun q ↦ polarConformalFactor q.1, fun q ↦
    (contDiffAt_polarConformalFactor q.2.ne').contMDiffAt.comp q
      (contMDiff_subtype_val (U := rightHalfPlaneOpen)).contMDiffAt⟩

/-- Directional derivative of `polarConformalFactor` at any point `q` with `q 0 ≠ 0`. -/
theorem fderiv_polarConformalFactor_apply {q : Fin 2 → ℝ} (hq0 : q 0 ≠ 0) (v : Fin 2 → ℝ) :
    fderiv ℝ polarConformalFactor q v =
      2 * (q 0 * v 1 - q 1 * v 0) / (q 0 ^ 2 + q 1 ^ 2) := by
  have h0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have hdiv : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1 / y 0)
      ((q 0 ^ 2)⁻¹ •
        (q 0 • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) -
          q 1 • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0))) q :=
    hasFDerivAt_div_real h1 h0 hq0
  have harc : HasFDerivAt (fun y : Fin 2 → ℝ ↦ Real.arctan (y 1 / y 0))
      ((1 / (1 + (q 1 / q 0) ^ 2)) •
        ((q 0 ^ 2)⁻¹ •
          (q 0 • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) -
            q 1 • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)))) q := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_arctan (q 1 / q 0)).comp_hasFDerivAt q hdiv
  have htot := harc.const_mul (2 : ℝ)
  change fderiv ℝ (fun y : Fin 2 → ℝ ↦ 2 * Real.arctan (y 1 / y 0)) q v = _
  rw [htot.fderiv]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hsum : q 0 ^ 2 + q 1 ^ 2 ≠ 0 :=
    puncturedPlane_sum_sq_ne_zero ⟨q, fun h ↦ hq0 (congrFun h 0)⟩
  field_simp [hq0, hsum]

/-- **Local exactness on the right half-plane**: on `{q | 0 < q 0}`,
`\vartheta_q(v) = d(\sigma_\alpha)_q(v)` with `\sigma_\alpha(q) = 2 \arctan(q^1 / q^0)`. -/
theorem leeOneForm_eq_exact_rightHalfPlane (q : rightHalfPlane)
    (v : TangentSpace 𝓘(ℝ, Fin 2 → ℝ) q) :
    leeOneForm.1 (rightHalfPlaneToPunctured q) ![v] =
      (exactLeeForm polarConformalFactorSmooth).1 q ![v] := by
  let w : Fin 2 → ℝ := v
  have hL : leeOneForm.1 (rightHalfPlaneToPunctured q) ![v] =
      2 * (q.1 0 * w 1 - q.1 1 * w 0) / (q.1 0 ^ 2 + q.1 1 ^ 2) :=
    leeOneForm_apply_coord (rightHalfPlaneToPunctured q) w
  rw [hL, exactLeeForm_apply]
  have hmf : mvfderiv 𝓘(ℝ, Fin 2 → ℝ) polarConformalFactorSmooth q v =
      fderiv ℝ polarConformalFactor q.1 w := by
    have hcomp : mvfderiv 𝓘(ℝ, Fin 2 → ℝ)
        (polarConformalFactor ∘ (Subtype.val : rightHalfPlane → Fin 2 → ℝ)) q v =
        fderiv ℝ polarConformalFactor q.1 w := by
      rw [mvfderiv_comp_apply q
        ((contDiffAt_polarConformalFactor q.2.ne').contMDiffAt.mdifferentiableAt
          (WithTop.coe_ne_zero.mpr ENat.top_ne_zero))
        ((contMDiff_subtype_val (U := rightHalfPlaneOpen)).mdifferentiableAt one_ne_zero),
        TauCeti.Manifold.mfderiv_subtype_val (U := rightHalfPlaneOpen) q,
        ContinuousLinearEquiv.coe_coe,
        TauCeti.Manifold.tangentSpaceOpenEquiv_apply (U := rightHalfPlaneOpen) q v,
        mvfderiv_eq_fderiv]
      rfl
    exact hcomp
  rw [hmf, fderiv_polarConformalFactor_apply q.2.ne' w]

end PuncturedPlaneLee

/-! ### Chiral Oscillator Lagrangian and Classical Euler–Lagrange Equations -/

section ChiralOscillatorClassical

/-- The $2 \times 2$ skew-symmetric Levi-Civita symbol `\epsilon_{ij}` with `\epsilon_{01} = 1`
and `\epsilon_{10} = -1`. -/
def leviCivita2 (i j : Fin 2) : ℝ :=
  if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

theorem leviCivita2_def (i j : Fin 2) :
    leviCivita2 i j = if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 :=
  rfl

@[simp]
theorem leviCivita2_zero_zero : leviCivita2 0 0 = 0 := rfl

@[simp]
theorem leviCivita2_zero_one : leviCivita2 0 1 = 1 := rfl

@[simp]
theorem leviCivita2_one_zero : leviCivita2 1 0 = -1 := rfl

@[simp]
theorem leviCivita2_one_one : leviCivita2 1 1 = 0 := rfl

@[simp]
theorem leviCivita2_self (i : Fin 2) : leviCivita2 i i = 0 := by
  fin_cases i <;> rfl

/-- Skew-symmetry of the $2 \times 2$ Levi-Civita symbol: `\epsilon_{ij} = -\epsilon_{ji}`. -/
theorem leviCivita2_swap (i j : Fin 2) : leviCivita2 i j = -leviCivita2 j i := by
  fin_cases i <;> fin_cases j <;> simp [leviCivita2]

/-- The chiral oscillator second-order Lagrangian (`\label{chiral-osc}`, eq. (70)):
`L(q, q̇, q̈) = -(λ / 2) ∑_{i, j} ε_{ij} q̇^i q̈^j + (m / 2) ∑_i (q̇^i)²`. -/
noncomputable def chiralLagrangian (lam m : ℝ)
    (x : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  -(lam / 2) * ∑ i : Fin 2, ∑ j : Fin 2, leviCivita2 i j * x.2.1 i * x.2.2 j +
    (m / 2) * ∑ i : Fin 2, x.2.1 i ^ 2

theorem chiralLagrangian_def (lam m : ℝ)
    (x : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    chiralLagrangian lam m x =
      -(lam / 2) * ∑ i : Fin 2, ∑ j : Fin 2, leviCivita2 i j * x.2.1 i * x.2.2 j +
        (m / 2) * ∑ i : Fin 2, x.2.1 i ^ 2 :=
  rfl

/-- Explicit coordinate expansion of `chiralLagrangian`:
`L(q, v, a) = -(λ / 2)(v₀ a₁ - v₁ a₀) + (m / 2)(v₀² + v₁²)`. -/
theorem chiralLagrangian_eq (lam m : ℝ) (q v a : Fin 2 → ℝ) :
    chiralLagrangian lam m (q, v, a) =
      -(lam / 2) * (v 0 * a 1 - v 1 * a 0) + (m / 2) * (v 0 ^ 2 + v 1 ^ 2) := by
  simp only [chiralLagrangian_def, Fin.sum_univ_two, leviCivita2_zero_zero, leviCivita2_zero_one,
    leviCivita2_one_zero, leviCivita2_one_one]
  ring

/-- The chiral oscillator Lagrangian is `C^∞` on the jet bundle `ℝ² × ℝ² × ℝ²`. -/
theorem contDiff_chiralLagrangian (lam m : ℝ) :
    ContDiff ℝ ∞ (chiralLagrangian lam m) := by
  have heq : chiralLagrangian lam m = fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      -(lam / 2) * (x.2.1 0 * x.2.2 1 - x.2.1 1 * x.2.2 0) +
        (m / 2) * (x.2.1 0 ^ 2 + x.2.1 1 ^ 2) := by
    funext ⟨q, v, a⟩
    exact chiralLagrangian_eq lam m q v a
  rw [heq]
  have hv0 : ContDiff ℝ ∞ (fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ x.2.1 0) :=
    (contDiff_pi.mp (contDiff_fst.comp contDiff_snd)) 0
  have hv1 : ContDiff ℝ ∞ (fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ x.2.1 1) :=
    (contDiff_pi.mp (contDiff_fst.comp contDiff_snd)) 1
  have ha0 : ContDiff ℝ ∞ (fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ x.2.2 0) :=
    (contDiff_pi.mp (contDiff_snd.comp contDiff_snd)) 0
  have ha1 : ContDiff ℝ ∞ (fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ x.2.2 1) :=
    (contDiff_pi.mp (contDiff_snd.comp contDiff_snd)) 1
  exact (contDiff_const.mul ((hv0.mul ha1).sub (hv1.mul ha0))).add
    (contDiff_const.mul ((hv0.pow 2).add (hv1.pow 2)))

/-- Position partial derivative of `chiralLagrangian`: `∂L / ∂q^i = 0`. -/
theorem chiralLagrangian_posPartial (lam m : ℝ) (q v a : Fin 2 → ℝ) (i : Fin 2) :
    fderiv ℝ (fun y ↦ chiralLagrangian lam m (y, v, a)) q (Pi.single i 1) = 0 := by
  change fderiv ℝ (Function.const (Fin 2 → ℝ) (chiralLagrangian lam m (q, v, a))) q
    (Pi.single i 1) = 0
  rw [fderiv_const]
  simp

/-- Velocity partial derivative of `chiralLagrangian` (eq. (74)):
`∂L / ∂q̇^i = -(λ / 2) ∑_j ε_{ij} q̈^j + m q̇^i`. -/
theorem chiralLagrangian_velPartial (lam m : ℝ) (q v a : Fin 2 → ℝ) (i : Fin 2) :
    fderiv ℝ (fun u ↦ chiralLagrangian lam m (q, u, a)) v (Pi.single i 1) =
      -(lam / 2) * ∑ j : Fin 2, leviCivita2 i j * a j + m * v i := by
  have heq : (fun u : Fin 2 → ℝ ↦ chiralLagrangian lam m (q, u, a)) =
      fun u : Fin 2 → ℝ ↦
        -(lam / 2) * (u 0 * a 1 - u 1 * a 0) + (m / 2) * (u 0 ^ 2 + u 1 ^ 2) := by
    funext u
    exact chiralLagrangian_eq lam m q u a
  rw [heq]
  have h0 : HasFDerivAt (fun u : Fin 2 → ℝ ↦ u 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) v :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun u : Fin 2 → ℝ ↦ u 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) v :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have hd : HasFDerivAt
      (fun u : Fin 2 → ℝ ↦ -(lam / 2) * (u 0 * a 1 - u 1 * a 0) + (m / 2) * (u 0 ^ 2 + u 1 ^ 2))
      ((-(lam / 2)) •
        (a 1 • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) -
          a 0 • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) +
        (m / 2) •
          ((2 * v 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
            (2 * v 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) v := by
    have ht1 := ((h0.mul_const (a 1)).sub (h1.mul_const (a 0))).const_mul (-(lam / 2))
    have ht2 := (((h0.pow 2).add (h1.pow 2)).const_mul (m / 2))
    convert ht1.add ht2 using 2
    ext w
    simp only [smul_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  rw [hd.fderiv]
  fin_cases i <;>
    simp [Fin.sum_univ_two, ContinuousLinearMap.proj_apply] <;>
    ring

/-- Acceleration partial derivative of `chiralLagrangian` (eq. (74)):
`∂L / ∂q̈^i = (λ / 2) ∑_j ε_{ij} q̇^j`. -/
theorem chiralLagrangian_accelPartial (lam m : ℝ) (q v a : Fin 2 → ℝ) (i : Fin 2) :
    fderiv ℝ (fun w ↦ chiralLagrangian lam m (q, v, w)) a (Pi.single i 1) =
      (lam / 2) * ∑ j : Fin 2, leviCivita2 i j * v j := by
  have heq : (fun w : Fin 2 → ℝ ↦ chiralLagrangian lam m (q, v, w)) =
      fun w : Fin 2 → ℝ ↦
        -(lam / 2) * (v 0 * w 1 - v 1 * w 0) + (m / 2) * (v 0 ^ 2 + v 1 ^ 2) := by
    funext w
    exact chiralLagrangian_eq lam m q v w
  rw [heq]
  have h0 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) a :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) a :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have hd : HasFDerivAt
      (fun w : Fin 2 → ℝ ↦ -(lam / 2) * (v 0 * w 1 - v 1 * w 0) + (m / 2) * (v 0 ^ 2 + v 1 ^ 2))
      ((-(lam / 2)) •
        (v 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 -
          v 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)) a := by
    simpa using (((h1.const_mul (v 0)).sub (h0.const_mul (v 1))).const_mul (-(lam / 2))).add_const
      ((m / 2) * (v 0 ^ 2 + v 1 ^ 2))
  rw [hd.fderiv]
  fin_cases i <;>
    simp [Fin.sum_univ_two, ContinuousLinearMap.proj_apply]

private lemma contDiff_iteratedDeriv_poly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k l : ℕ} {f : ℝ → E} (hf : ContDiff ℝ (l + k) f) :
    ContDiff ℝ l (iteratedDeriv k f) := by
  induction k generalizing l with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hk : ContDiff ℝ ((l + 1) + k) f := by
      have heq : (↑l + 1 + ↑k : WithTop ℕ∞) = ↑l + ↑(k + 1) := by
        push_cast
        ring
      rw [heq]
      exact hf
    have h1 := ih hk
    simpa [fderiv_apply_one_eq_deriv] using
      (h1.fderiv_right (m := l) le_rfl).clm_apply (contDiff_const (c := (1 : ℝ)))

private lemma iteratedDeriv_pi_coord {k : ℕ} {q : ℝ → Fin 2 → ℝ}
    (hq : ContDiff ℝ k q) (t : ℝ) (i : Fin 2) :
    iteratedDeriv k q t i = iteratedDeriv k (fun τ ↦ q τ i) t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hq_step : ContDiff ℝ (1 + k) q := by
      have heq : (1 + ↑k : WithTop ℕ∞) = ↑(k + 1) := by
        push_cast
        ring
      rw [heq]
      exact hq
    have hdk : DifferentiableAt ℝ (iteratedDeriv k q) t :=
      ((contDiff_iteratedDeriv_poly hq_step).differentiable one_ne_zero) t
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hpi := (hasDerivAt_pi.mp hdk.hasDerivAt i).deriv
    rw [← hpi]
    congr 1
    funext τ
    exact ih (hq.of_le (by exact_mod_cast Nat.le_succ k)) τ

/-- **Classical chiral oscillator Euler–Lagrange expression (eq. (71))**:
`eulerLagrange2 (chiralLagrangian λ m) q t i = λ ∑_j ε_{ij} q^j_{(3)}(t) - m q̈^i(t)`. -/
theorem eulerLagrange2_chiralLagrangian (lam m : ℝ) {q : ℝ → Fin 2 → ℝ}
    (hq : ContDiff ℝ 3 q) (t : ℝ) (i : Fin 2) :
    eulerLagrange2 (chiralLagrangian lam m) q t i =
      lam * ∑ j : Fin 2, leviCivita2 i j * iteratedDeriv 3 (fun τ ↦ q τ j) t -
        m * iteratedDeriv 2 (fun τ ↦ q τ i) t := by
  have hq2 : ContDiff ℝ 2 q := hq.of_le (by norm_num)
  have hq1 : ContDiff ℝ 1 q := hq.of_le (by norm_num)
  have hq_coord (j : Fin 2) : ContDiff ℝ 3 (fun τ ↦ q τ j) :=
    (contDiff_pi.mp hq) j
  have hvel :
      (fun s ↦ fderiv ℝ (fun u ↦ chiralLagrangian lam m (q s, u, iteratedDeriv 2 q s))
        (deriv q s) (Pi.single i 1)) =
      fun s ↦ -(lam / 2) * ∑ j : Fin 2, leviCivita2 i j * iteratedDeriv 2 (fun τ ↦ q τ j) s +
        m * deriv (fun τ ↦ q τ i) s := by
    funext s
    rw [chiralLagrangian_velPartial]
    have hd1 : deriv q s i = deriv (fun τ ↦ q τ i) s := by
      simpa [iteratedDeriv_one] using iteratedDeriv_pi_coord hq1 s i
    rw [hd1]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_pi_coord hq2 s j]
  have haccel :
      (fun s ↦ fderiv ℝ (fun w ↦ chiralLagrangian lam m (q s, deriv q s, w))
        (iteratedDeriv 2 q s) (Pi.single i 1)) =
      fun s ↦ (lam / 2) * ∑ j : Fin 2, leviCivita2 i j * deriv (fun τ ↦ q τ j) s := by
    funext s
    rw [chiralLagrangian_accelPartial]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hd1 : deriv q s j = deriv (fun τ ↦ q τ j) s := by
      simpa [iteratedDeriv_one] using iteratedDeriv_pi_coord hq1 s j
    rw [hd1]
  have hderiv_vel :
      deriv (fun s ↦ -(lam / 2) *
        ∑ j : Fin 2, leviCivita2 i j * iteratedDeriv 2 (fun τ ↦ q τ j) s +
        m * deriv (fun τ ↦ q τ i) s) t =
      -(lam / 2) * ∑ j : Fin 2, leviCivita2 i j * iteratedDeriv 3 (fun τ ↦ q τ j) t +
        m * iteratedDeriv 2 (fun τ ↦ q τ i) t := by
    have hd_coord2 (j : Fin 2) :
        DifferentiableAt ℝ (iteratedDeriv 2 (fun τ ↦ q τ j)) t := by
      have hcd : ContDiff ℝ ((1 : ℕ) + (2 : ℕ)) (fun τ ↦ q τ j) :=
        (by norm_num : ((1 : ℕ) + (2 : ℕ) : WithTop ℕ∞) = 3) ▸ hq_coord j
      exact ((contDiff_iteratedDeriv_poly hcd).differentiable one_ne_zero) t
    have hd_coord1 : DifferentiableAt ℝ (deriv (fun τ ↦ q τ i)) t := by
      rw [← iteratedDeriv_one]
      have hcd : ContDiff ℝ ((1 : ℕ) + (1 : ℕ)) (fun τ ↦ q τ i) :=
        (hq_coord i).of_le (by norm_num)
      exact ((contDiff_iteratedDeriv_poly hcd).differentiable one_ne_zero) t
    have hsum : HasDerivAt
        (fun s ↦ ∑ j : Fin 2, leviCivita2 i j * iteratedDeriv 2 (fun τ ↦ q τ j) s)
        (∑ j : Fin 2, leviCivita2 i j * iteratedDeriv 3 (fun τ ↦ q τ j) t) t := by
      have hterm (j : Fin 2) : HasDerivAt
          (fun s ↦ leviCivita2 i j * iteratedDeriv 2 (fun τ ↦ q τ j) s)
          (leviCivita2 i j * iteratedDeriv 3 (fun τ ↦ q τ j) t) t := by
        have h := (hd_coord2 j).hasDerivAt.const_mul (leviCivita2 i j)
        rwa [← iteratedDeriv_succ] at h
      have hs0 := hterm 0
      have hs1 := hterm 1
      have hadd : HasDerivAt
          (fun s ↦ leviCivita2 i 0 * iteratedDeriv 2 (fun τ ↦ q τ 0) s +
            leviCivita2 i 1 * iteratedDeriv 2 (fun τ ↦ q τ 1) s)
          (leviCivita2 i 0 * iteratedDeriv 3 (fun τ ↦ q τ 0) t +
            leviCivita2 i 1 * iteratedDeriv 3 (fun τ ↦ q τ 1) t) t :=
        hs0.add hs1
      simpa only [Fin.sum_univ_two] using hadd
    have htot := (hsum.const_mul (-(lam / 2))).add (hd_coord1.hasDerivAt.const_mul m)
    have h1 : deriv (fun s ↦ -(lam / 2) *
        ∑ j : Fin 2, leviCivita2 i j * iteratedDeriv 2 (fun τ ↦ q τ j) s +
        m * deriv (fun τ ↦ q τ i) s) t =
        -(lam / 2) * ∑ j : Fin 2, leviCivita2 i j * iteratedDeriv 3 (fun τ ↦ q τ j) t +
          m * deriv (deriv (fun τ ↦ q τ i)) t := htot.deriv
    have h2 : iteratedDeriv 2 (fun τ ↦ q τ i) t = deriv (deriv (fun τ ↦ q τ i)) t := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [h1, ← h2]
  have hderiv_accel :
      iteratedDeriv 2 (fun s ↦ (lam / 2) *
        ∑ j : Fin 2, leviCivita2 i j * deriv (fun τ ↦ q τ j) s) t =
      (lam / 2) * ∑ j : Fin 2, leviCivita2 i j * iteratedDeriv 3 (fun τ ↦ q τ j) t := by
    have hfun : (fun s ↦ (lam / 2) *
        ∑ j : Fin 2, leviCivita2 i j * deriv (fun τ ↦ q τ j) s) =
        fun s ↦ (lam / 2) *
          (leviCivita2 i 0 * deriv (fun τ ↦ q τ 0) s +
            leviCivita2 i 1 * deriv (fun τ ↦ q τ 1) s) := by
      funext s
      simp [Fin.sum_univ_two]
    rw [hfun]
    have hcd0 : ContDiff ℝ 2 (deriv (fun τ ↦ q τ 0)) := by
      rw [← iteratedDeriv_one]
      have hcd : ContDiff ℝ ((2 : ℕ) + (1 : ℕ)) (fun τ ↦ q τ 0) :=
        (by norm_num : ((2 : ℕ) + (1 : ℕ) : WithTop ℕ∞) = 3) ▸ hq_coord 0
      exact contDiff_iteratedDeriv_poly hcd
    have hcd1 : ContDiff ℝ 2 (deriv (fun τ ↦ q τ 1)) := by
      rw [← iteratedDeriv_one]
      have hcd : ContDiff ℝ ((2 : ℕ) + (1 : ℕ)) (fun τ ↦ q τ 1) :=
        (by norm_num : ((2 : ℕ) + (1 : ℕ) : WithTop ℕ∞) = 3) ▸ hq_coord 1
      exact contDiff_iteratedDeriv_poly hcd
    rw [iteratedDeriv_const_mul (lam / 2)
        (((contDiff_const.mul hcd0).add (contDiff_const.mul hcd1)).contDiffAt)]
    change (lam / 2) * iteratedDeriv 2
        ((fun s ↦ leviCivita2 i 0 * deriv (fun τ ↦ q τ 0) s) +
          (fun s ↦ leviCivita2 i 1 * deriv (fun τ ↦ q τ 1) s)) t =
      (lam / 2) * ∑ j : Fin 2, leviCivita2 i j * iteratedDeriv 3 (fun τ ↦ q τ j) t
    rw [iteratedDeriv_add ((contDiff_const.mul hcd0).contDiffAt)
        ((contDiff_const.mul hcd1).contDiffAt),
      iteratedDeriv_const_mul (leviCivita2 i 0) hcd0.contDiffAt,
      iteratedDeriv_const_mul (leviCivita2 i 1) hcd1.contDiffAt,
      ← iteratedDeriv_succ', ← iteratedDeriv_succ', Fin.sum_univ_two]
  change fderiv ℝ (fun y ↦ chiralLagrangian lam m (y, deriv q t, iteratedDeriv 2 q t))
        (q t) (Pi.single i 1) -
      deriv (fun s ↦ fderiv ℝ (fun u ↦ chiralLagrangian lam m (q s, u, iteratedDeriv 2 q s))
        (deriv q s) (Pi.single i 1)) t +
      iteratedDeriv 2 (fun s ↦ fderiv ℝ (fun w ↦ chiralLagrangian lam m (q s, deriv q s, w))
        (iteratedDeriv 2 q s) (Pi.single i 1)) t = _
  rw [chiralLagrangian_posPartial, hvel, haccel, hderiv_vel, hderiv_accel]
  ring

end ChiralOscillatorClassical

/-! ### Locally Conformal Chiral Oscillator Equations and Intended-Domain Witness -/

section ChiralOscillatorLocallyConformal

/-- The local conformal chiral oscillator Lagrangian `L_α = e^{-σ} L` (eq. (72)). -/
theorem conformalLagrangian2_chiralLagrangian_apply (σ : (Fin 2 → ℝ) → ℝ) (lam m : ℝ)
    (x : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    conformalLagrangian2 σ (chiralLagrangian lam m) x =
      -(lam / 2) * Real.exp (-σ x.1) *
          ∑ i : Fin 2, ∑ j : Fin 2, leviCivita2 i j * x.2.1 i * x.2.2 j +
        (m / 2) * Real.exp (-σ x.1) * ∑ i : Fin 2, x.2.1 i ^ 2 := by
  rw [conformalLagrangian2_apply, chiralLagrangian_def]
  ring

/-- Explicit coordinate formula for the second-order conformal forcing term
`conformalForcing2 σ (chiralLagrangian lam m) q t i`. -/
theorem conformalForcing2_chiralLagrangian (σ : (Fin 2 → ℝ) → ℝ) (lam m : ℝ)
    {q : ℝ → Fin 2 → ℝ} (hq : ContDiff ℝ 3 q) (t : ℝ) (i : Fin 2) :
    conformalForcing2 σ (chiralLagrangian lam m) q t i =
      let φ : Fin 2 → ℝ := fun k ↦ fderiv ℝ σ (q t) (Pi.single k 1)
      let φ₂ : Fin 2 → Fin 2 → ℝ := fun k l ↦
        fderiv ℝ (fun y ↦ fderiv ℝ σ y (Pi.single l 1)) (q t) (Pi.single k 1)
      φ i *
          (-(lam / 2) * ∑ k : Fin 2, ∑ j : Fin 2,
              leviCivita2 k j * deriv q t k * iteratedDeriv 2 q t j +
            (m / 2) * ∑ k : Fin 2, deriv q t k ^ 2) -
        (∑ l : Fin 2, φ l * deriv q t l) *
          (-(lam / 2) * ∑ j : Fin 2, leviCivita2 i j * iteratedDeriv 2 q t j +
            m * deriv q t i) +
        ((∑ l : Fin 2, φ l * iteratedDeriv 2 q t l) +
          (∑ l : Fin 2, ∑ k : Fin 2, φ₂ l k * deriv q t l * deriv q t k) -
          (∑ l : Fin 2, ∑ k : Fin 2, φ l * φ k * deriv q t l * deriv q t k)) *
          ((lam / 2) * ∑ j : Fin 2, leviCivita2 i j * deriv q t j) +
        lam * ∑ l : Fin 2, ∑ j : Fin 2,
          φ l * deriv q t l * leviCivita2 i j * iteratedDeriv 2 q t j := by
  have hq2 : ContDiff ℝ 2 q := hq.of_le (by norm_num)
  have hq1 : ContDiff ℝ 1 q := hq.of_le (by norm_num)
  have hq_coord (j : Fin 2) : ContDiff ℝ 3 (fun τ ↦ q τ j) :=
    (contDiff_pi.mp hq) j
  have haccel_fun :
      (fun s ↦ fderiv ℝ (fun w ↦ chiralLagrangian lam m (q s, deriv q s, w))
        (iteratedDeriv 2 q s) (Pi.single i 1)) =
      fun s ↦ (lam / 2) * ∑ j : Fin 2, leviCivita2 i j * deriv (fun τ ↦ q τ j) s := by
    funext s
    rw [chiralLagrangian_accelPartial]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hd1 : deriv q s j = deriv (fun τ ↦ q τ j) s := by
      simpa [iteratedDeriv_one] using iteratedDeriv_pi_coord hq1 s j
    rw [hd1]
  have hd_accel :
      deriv (fun s ↦ fderiv ℝ (fun w ↦ chiralLagrangian lam m (q s, deriv q s, w))
        (iteratedDeriv 2 q s) (Pi.single i 1)) t =
      (lam / 2) * ∑ j : Fin 2, leviCivita2 i j * iteratedDeriv 2 q t j := by
    rw [haccel_fun]
    have hd_coord1 (j : Fin 2) : DifferentiableAt ℝ (deriv (fun τ ↦ q τ j)) t := by
      rw [← iteratedDeriv_one]
      have hcd : ContDiff ℝ ((1 : ℕ) + (1 : ℕ)) (fun τ ↦ q τ j) :=
        (hq_coord j).of_le (by norm_num)
      exact ((contDiff_iteratedDeriv_poly hcd).differentiable one_ne_zero) t
    have hsum : HasDerivAt
        (fun s ↦ ∑ j : Fin 2, leviCivita2 i j * deriv (fun τ ↦ q τ j) s)
        (∑ j : Fin 2, leviCivita2 i j * iteratedDeriv 2 q t j) t := by
      have hterm (j : Fin 2) : HasDerivAt
          (fun s ↦ leviCivita2 i j * deriv (fun τ ↦ q τ j) s)
          (leviCivita2 i j * iteratedDeriv 2 q t j) t := by
        have h2 : iteratedDeriv 2 (fun τ ↦ q τ j) t = deriv (deriv (fun τ ↦ q τ j)) t := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
        have h : HasDerivAt (fun s ↦ leviCivita2 i j * deriv (fun τ ↦ q τ j) s)
            (leviCivita2 i j * deriv (deriv (fun τ ↦ q τ j)) t) t :=
          (hd_coord1 j).hasDerivAt.const_mul (leviCivita2 i j)
        simpa only [← h2, ← iteratedDeriv_pi_coord hq2 t j] using h
      have hs0 := hterm 0
      have hs1 := hterm 1
      have hadd : HasDerivAt
          (fun s ↦ leviCivita2 i 0 * deriv (fun τ ↦ q τ 0) s +
            leviCivita2 i 1 * deriv (fun τ ↦ q τ 1) s)
          (leviCivita2 i 0 * iteratedDeriv 2 q t 0 +
            leviCivita2 i 1 * iteratedDeriv 2 q t 1) t :=
        hs0.add hs1
      simpa only [Fin.sum_univ_two] using hadd
    exact (hsum.const_mul (lam / 2)).deriv
  change fderiv ℝ σ (q t) (Pi.single i 1) *
        chiralLagrangian lam m (q t, deriv q t, iteratedDeriv 2 q t) -
      (∑ k : Fin 2, fderiv ℝ σ (q t) (Pi.single k 1) * deriv q t k) *
        fderiv ℝ (fun u ↦ chiralLagrangian lam m (q t, u, iteratedDeriv 2 q t))
          (deriv q t) (Pi.single i 1) +
      ((∑ k : Fin 2, fderiv ℝ σ (q t) (Pi.single k 1) * iteratedDeriv 2 q t k) +
        (∑ k : Fin 2, ∑ l : Fin 2,
          fderiv ℝ (fun y ↦ fderiv ℝ σ y (Pi.single l 1)) (q t) (Pi.single k 1) *
            deriv q t k * deriv q t l) -
        (∑ k : Fin 2, ∑ l : Fin 2,
          fderiv ℝ σ (q t) (Pi.single k 1) * fderiv ℝ σ (q t) (Pi.single l 1) *
            deriv q t k * deriv q t l)) *
        fderiv ℝ (fun w ↦ chiralLagrangian lam m (q t, deriv q t, w))
          (iteratedDeriv 2 q t) (Pi.single i 1) +
      2 * (∑ k : Fin 2, fderiv ℝ σ (q t) (Pi.single k 1) * deriv q t k) *
        deriv (fun s ↦ fderiv ℝ (fun w ↦ chiralLagrangian lam m (q s, deriv q s, w))
          (iteratedDeriv 2 q s) (Pi.single i 1)) t = _
  rw [chiralLagrangian_def, chiralLagrangian_velPartial,
    chiralLagrangian_accelPartial, hd_accel]
  dsimp only
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j l ↦ 2 * (fderiv ℝ σ (q t) (Pi.single l 1) * deriv q t l) *
      (lam / 2 * (leviCivita2 i j * iteratedDeriv 2 q t j)))]
  refine congrArg₂ (· + ·) ?_ ?_
  · congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- **Locally conformal chiral oscillator Euler–Lagrange equations (eq. (73))**:
a `C^4` curve `q : ℝ → Fin 2 → ℝ` satisfies the Euler–Lagrange equations for the local conformal
chiral Lagrangian `L_α = e^{-σ} L` if and only if
`λ ∑_j ε_{ij} q^j_{(3)} - m q̈^i = 𝒜²_i[L]`. -/
theorem locallyConformalEulerLagrange2_chiralOscillator_iff
    {σ : (Fin 2 → ℝ) → ℝ} (hσ : ContDiff ℝ 2 σ) (lam m : ℝ)
    {q : ℝ → Fin 2 → ℝ} (hq : ContDiff ℝ 4 q) (t : ℝ) (i : Fin 2) :
    eulerLagrange2 (conformalLagrangian2 σ (chiralLagrangian lam m)) q t i = 0 ↔
      lam * ∑ j : Fin 2, leviCivita2 i j * iteratedDeriv 3 (fun τ ↦ q τ j) t -
          m * iteratedDeriv 2 (fun τ ↦ q τ i) t =
        let φ : Fin 2 → ℝ := fun k ↦ fderiv ℝ σ (q t) (Pi.single k 1)
        let φ₂ : Fin 2 → Fin 2 → ℝ := fun k l ↦
          fderiv ℝ (fun y ↦ fderiv ℝ σ y (Pi.single l 1)) (q t) (Pi.single k 1)
        φ i *
            (-(lam / 2) * ∑ k : Fin 2, ∑ j : Fin 2,
                leviCivita2 k j * deriv q t k * iteratedDeriv 2 q t j +
              (m / 2) * ∑ k : Fin 2, deriv q t k ^ 2) -
          (∑ l : Fin 2, φ l * deriv q t l) *
            (-(lam / 2) * ∑ j : Fin 2, leviCivita2 i j * iteratedDeriv 2 q t j +
              m * deriv q t i) +
          ((∑ l : Fin 2, φ l * iteratedDeriv 2 q t l) +
            (∑ l : Fin 2, ∑ k : Fin 2, φ₂ l k * deriv q t l * deriv q t k) -
            (∑ l : Fin 2, ∑ k : Fin 2, φ l * φ k * deriv q t l * deriv q t k)) *
            ((lam / 2) * ∑ j : Fin 2, leviCivita2 i j * deriv q t j) +
          lam * ∑ l : Fin 2, ∑ j : Fin 2,
            φ l * deriv q t l * leviCivita2 i j * iteratedDeriv 2 q t j := by
  have hL : ContDiff ℝ 3 (chiralLagrangian lam m) :=
    (contDiff_chiralLagrangian lam m).of_le (by norm_num : (3 : WithTop ℕ∞) ≤ ∞)
  have hq3 : ContDiff ℝ 3 q := hq.of_le (by norm_num)
  rw [locallyConformalEulerLagrange2_iff hL hσ hq t i,
    eulerLagrange2_chiralLagrangian lam m hq3 t i,
    conformalForcing2_chiralLagrangian σ lam m hq3 t i]

/-- **Intended-domain witness**: on the right half-plane (`q 0 > 0`) with
local polar conformal factor `σ(q) = 2 arctan(q¹ / q⁰)`, parameters `λ = 1`, `m = 1`, and
straight-line trajectory `q(t) = (1, t)` evaluated at `t = 0`:
1. `q(0) = (1, 0)` lies in the right half-plane `0 < q(0) 0`;
2. the Lee components satisfy `φ_0(q(0)) = 0` and `φ_1(q(0)) = 2 ≠ 0`;
3. the conformal forcing term `𝒜²_0[L](0) = -2 ≠ 0` is genuinely nonvanishing. -/
theorem chiralOscillator_polarWitness :
    let q : ℝ → Fin 2 → ℝ := fun t ↦ ![1, t]
    0 < q 0 0 ∧
      fderiv ℝ polarConformalFactor (q 0) (Pi.single 0 1) = 0 ∧
      fderiv ℝ polarConformalFactor (q 0) (Pi.single 1 1) = 2 ∧
      fderiv ℝ polarConformalFactor (q 0) (Pi.single 1 1) ≠ 0 ∧
      conformalForcing2 polarConformalFactor (chiralLagrangian 1 1) q 0 0 = -2 ∧
      conformalForcing2 polarConformalFactor (chiralLagrangian 1 1) q 0 0 ≠ 0 := by
  intro q
  have hq0 : q 0 = ![1, 0] := rfl
  have hpos : (0 : ℝ) < q 0 0 := by
    rw [hq0]
    norm_num
  have hphi0 : fderiv ℝ polarConformalFactor (q 0) (Pi.single 0 1) = 0 := by
    rw [hq0, fderiv_polarConformalFactor_apply (by simp)]
    simp
  have hphi1 : fderiv ℝ polarConformalFactor (q 0) (Pi.single 1 1) = 2 := by
    rw [hq0, fderiv_polarConformalFactor_apply (by simp)]
    simp
  have hphi11 : fderiv ℝ (fun y ↦ fderiv ℝ polarConformalFactor y (Pi.single 1 1)) (q 0)
      (Pi.single 1 1) = 0 := by
    have hev : (fun y : Fin 2 → ℝ ↦ fderiv ℝ polarConformalFactor y (Pi.single 1 1)) =ᶠ[𝓝 (q 0)]
        fun y : Fin 2 → ℝ ↦ 2 * y 0 / (y 0 ^ 2 + y 1 ^ 2) := by
      filter_upwards [(isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hpos] with y hy
      rw [fderiv_polarConformalFactor_apply hy.ne']
      simp
    rw [hev.fderiv_eq, hq0]
    have h0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) ![1, 0] :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
    have h1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) ![1, 0] :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
    have hden : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2 + y 1 ^ 2)
        ((2 * (1 : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          (2 * (0 : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
        ![1, 0] := by
      have hd0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2)
          ((2 * (1 : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)
          ![1, 0] := by
        simpa [pow_two, two_mul] using (h0.pow 2)
      have hd1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1 ^ 2)
          ((2 * (0 : ℝ)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
          ![1, 0] := by
        simpa [pow_two, two_mul] using (h1.pow 2)
      exact hd0.add hd1
    have hquot := hasFDerivAt_div_real (h0.const_mul (2 : ℝ)) hden (by norm_num)
    rw [hquot.fderiv]
    simp [smul_apply, sub_apply, ContinuousLinearMap.proj_apply]
  have hq_cd : ContDiff ℝ 3 q := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_id
  have hdq_all (t : ℝ) : deriv q t = ![0, 1] := by
    have hd : HasDerivAt q ![0, 1] t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa [q] using hasDerivAt_const t (1 : ℝ)
      · simpa [q] using hasDerivAt_id' t
    exact hd.deriv
  have hdq : deriv q 0 = ![0, 1] := hdq_all 0
  have hddq : iteratedDeriv 2 q 0 = 0 := by
    change iteratedDeriv (1 + 1) q 0 = 0
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hdq_all, deriv_const]
  have hforce : conformalForcing2 polarConformalFactor (chiralLagrangian 1 1) q 0 0 = -2 := by
    rw [conformalForcing2_chiralLagrangian polarConformalFactor 1 1 hq_cd 0 0]
    dsimp only
    simp only [Fin.sum_univ_two, hphi0, hphi1, hphi11, hdq, hddq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply, leviCivita2_zero_zero, leviCivita2_zero_one,
      leviCivita2_one_zero, leviCivita2_one_one]
    ring
  refine ⟨hpos, hphi0, hphi1, ?_, hforce, ?_⟩
  · rw [hphi1]
    norm_num
  · rw [hforce]
    norm_num

end ChiralOscillatorLocallyConformal

end Papers.arxiv_2411_17300
