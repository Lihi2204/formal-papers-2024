module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Bernal, Jim Lawrence, Gunay Dogan,
   Charles Hagwood, "On Computing Elastic Shape Distances between Curves in d-dimensional
   Space", arXiv:2409.19380, https://arxiv.org/abs/2409.19380, DOI:
   https://doi.org/10.6028/NIST.TN.2164. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.DerivComp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic

/-!
# Square-Root Velocity Functions, Unit-Interval Diffeomorphisms, and Curve Reversal

Foundational continuous shape-analysis infrastructure for curves in `d`-dimensional Euclidean
space `EuclideanSpace ℝ (Fin d)` under standard Lean axioms:

1. **Square-root velocity homeomorphism and curve SRVF**: the scaling bijection
   `v ↦ ‖v‖^{-1/2} • v` on `EuclideanSpace ℝ (Fin d)` (`srvfVec`, inverse `srvfVecInv`,
   homeomorphism `srvfHomeomorph`), the curve square-root velocity function `srvf`, and its
   one-dimensional square-root slope function specialization (`srvf_fin_one_apply`).
2. **Unit-length absolutely continuous curves and curve reconstruction**: arc length `curveLength`,
   `IsUnitLengthACCurve`, `IsClosedACCurve`, square-integrability of `srvf β` with
   `∫_0^1 ‖srvf β t‖^2 dt = curveLength β`, and `reconstructCurve` recovering unit-length
   absolutely continuous curves with prescribed SRVF almost everywhere as well as exact recovery
   of any absolutely continuous curve on `[0, 1]`.
3. **Unit-interval `C^1` diffeomorphisms, equivariances, and continuous mismatch energies**:
   strictly increasing `C^1` diffeomorphisms `IsUnitDiffeo` of `[0, 1]` with inverse
   `invUnitDiffeo`, reparametrization and orthogonal rotation equivariances of `srvf`, continuous
   registration energies (`diffeoEnergy`, `rotEnergy`, `contCrossCov`, `mismatchEnergy₁`,
   `mismatchEnergy₂`), the cross-covariance trace expansion of `rotEnergy`, and exact
   reparametrization duality `mismatchEnergy₁ q₁ q₂ t₀ R γ = mismatchEnergy₂ q₁ q₂ t₀ R
   (invUnitDiffeo γ)` together with equality of global infima and minimizer correspondence.
4. **Curve direction reversal and unoriented elastic shape distance**: orientation reversal
   `reverseCurve` (`t ↦ β(1 - t)`), invariance of absolute continuity, arc length, and
   `IsUnitLengthACCurve`, odd reflection of the SRVF (`srvf_reverseCurve`, `ae_srvf_reverseCurve`),
   and the unoriented mismatch infimum `unorientedMismatchInf₂` taking the smaller of the forward
   and reversed registration infima with direction-reversal symmetry
   `unorientedMismatchInf₂_reverseCurve_left`.

## Main declarations

* `srvfVec`, `srvfVec_def`, `srvfVecInv`, `srvfVecInv_def`, `srvfHomeomorph`, `srvf`, `srvf_def`,
  `srvf_apply`, `srvf_fin_one_apply`
* `curveLength`, `curveLength_def`, `IsUnitLengthACCurve`, `isUnitLengthACCurve_def`,
  `isUnitLengthACCurve_iff`, `IsClosedACCurve`, `isClosedACCurve_def`, `isClosedACCurve_iff`,
  `periodic_closed_and_srvf`, `memLp_srvf`, `reconstructCurve`, `reconstructCurve_def`,
  `reconstructCurve_apply`, `isUnitLengthACCurve_reconstructCurve`, `ae_srvf_reconstructCurve`,
  `reconstructCurve_srvf`
* `IsUnitDiffeo`, `isUnitDiffeo_def`, `isUnitDiffeo_iff`, `invUnitDiffeo`, `invUnitDiffeo_def`,
  `IsUnitDiffeo.invUnitDiffeo`, `ae_srvf_comp_unitDiffeo`, `srvf_comp_orthogonal`
* `diffeoEnergy`, `diffeoEnergy_def`, `contCrossCov`, `contCrossCov_def`, `contCrossCov_apply`,
  `rotEnergy`, `rotEnergy_def`, `rotEnergy_eq_trace`, `rotEnergy_eq_two_sub_two_trace`,
  `mismatchEnergy₁`, `mismatchEnergy₁_def`, `mismatchEnergy₂`, `mismatchEnergy₂_def`,
  `mismatchEnergy₂_nonneg`, `mismatchEnergy₁_eq_mismatchEnergy₂_inv`,
  `sInf_mismatchEnergy₁_eq_sInf_mismatchEnergy₂`,
  `isMinOn_mismatchEnergy₁_iff_isMinOn_mismatchEnergy₂_inv`, `reparamRotatedSRVF_closed_endpoints`
* `reverseCurve`, `reverseCurve_def`, `reverseCurve_apply`, `reverseCurve_reverseCurve`,
  `reverseCurve_zero`, `reverseCurve_one`, `deriv_reverseCurve`,
  `absolutelyContinuousOnInterval_reverseCurve`, `curveLength_reverseCurve`,
  `IsUnitLengthACCurve.reverseCurve`, `srvf_reverseCurve`, `ae_srvf_reverseCurve`,
  `unorientedMismatchInf₂`, `unorientedMismatchInf₂_def`, `unorientedMismatchInf₂_le_forward`,
  `unorientedMismatchInf₂_le_reversed`, `unorientedMismatchInf₂_le_mismatchEnergy₂_forward`,
  `unorientedMismatchInf₂_le_mismatchEnergy₂_reversed`, `unorientedMismatchInf₂_nonneg`,
  `unorientedMismatchInf₂_reverseCurve_left`

## Source correspondence

* `paperesdistd.tex` (arXiv:2409.19380v1):
  - Section 1, lines 78–94, and Section 6, lines 1691–1694: curve direction reversal `t ↦ β(1 - t)`
    and taking the smaller of the forward and direction-reversed elastic mismatch infima.
  - Section 2, lines 189–217: unit-length AC curves, SRVF and 1D SRSF, curve reconstruction,
    reparametrization equivariance, and continuous registration energy `E(γ)`.
  - Section 3, lines 566–605: SRVF orthogonal rotation equivariance, rotation energy `E(R)`, and
    cross-covariance trace identity.
  - Section 4, lines 937–1026: continuous mismatch energies, reparametrization duality via
    `γ⁻¹`, equality of global infima,
    minimizer correspondence, and closed-curve endpoint periodicity.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Matrix Topology

namespace Papers.arxiv_2409_19380

/-! ### 1. Orthogonal Linear Maps & Square-Root Velocity Bijection -/

private lemma norm_toEuclideanLin_of_orthogonal {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin R v‖ = ‖v‖ := by
  have hRtR : Rᵀ * R = 1 := hR.1
  have hsq : ‖Matrix.toEuclideanLin R v‖ ^ 2 = ‖v‖ ^ 2 := by
    have hnorm : ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ ^ 2 = dotProduct w.ofLp w.ofLp := fun w ↦ by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    rw [hnorm, hnorm]
    change dotProduct (R *ᵥ v.ofLp) (R *ᵥ v.ofLp) = dotProduct v.ofLp v.ofLp
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hRtR, Matrix.vecMul_one]
  nlinarith [norm_nonneg (Matrix.toEuclideanLin R v), norm_nonneg v]

private noncomputable def orthogonalEuclideanCLE {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearEquiv.toContinuousLinearEquiv
    { Matrix.toEuclideanLin R with
      invFun := Matrix.toEuclideanLin Rᵀ
      left_inv := fun v ↦ by
        have hRtR : Rᵀ * R = 1 := hR.1
        ext k; change (Rᵀ *ᵥ (R *ᵥ v.ofLp)) k = v.ofLp k
        rw [Matrix.mulVec_mulVec, hRtR, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        have hRRt : R * Rᵀ = 1 := hR.2
        ext k; change (R *ᵥ (Rᵀ *ᵥ v.ofLp)) k = v.ofLp k
        rw [Matrix.mulVec_mulVec, hRRt, Matrix.one_mulVec] }

private lemma deriv_comp_cle {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃L[ℝ] F) (f : ℝ → E) (t : ℝ) :
    deriv (fun s ↦ L (f s)) t = L (deriv f t) := by
  by_cases hf : DifferentiableAt ℝ f t
  · exact (L.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv
  · have hLf : ¬ DifferentiableAt ℝ (fun s ↦ L (f s)) t := fun h ↦
      hf (by simpa [Function.comp_def] using L.symm.differentiableAt.comp t h)
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hLf, map_zero]

/-- Square-root velocity scaling map `v ↦ ‖v‖^{-1/2} • v` on `EuclideanSpace ℝ (Fin d)`, mapping
`0` to `0`. -/
@[expose] noncomputable def srvfVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (Real.sqrt ‖v‖)⁻¹ • v

/-- Definitional unfolding of `srvfVec`. -/
theorem srvfVec_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    srvfVec v = (Real.sqrt ‖v‖)⁻¹ • v := rfl

/-- `srvfVec` sends the zero vector to `0`. -/
@[simp, grind =]
theorem srvfVec_zero {d : ℕ} : srvfVec (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [srvfVec]

/-- Explicit piecewise representation of `srvfVec` matching `0` at `v = 0` and
`(1 / √‖v‖) • v` for `v ≠ 0`. -/
theorem srvfVec_eq_ite {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    srvfVec v = if v = 0 then 0 else (1 / Real.sqrt ‖v‖) • v := by
  split_ifs with hv <;> simp [srvfVec, hv, one_div]

/-- Euclidean norm of `srvfVec v`: `‖srvfVec v‖ = √‖v‖`. -/
@[simp, grind =]
theorem norm_srvfVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖srvfVec v‖ = Real.sqrt ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hspos : 0 < Real.sqrt ‖v‖ := Real.sqrt_pos.mpr hpos
    rw [srvfVec, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hspos)]
    calc (Real.sqrt ‖v‖)⁻¹ * ‖v‖ = (Real.sqrt ‖v‖)⁻¹ * (Real.sqrt ‖v‖ ^ 2) := by
          rw [Real.sq_sqrt hpos.le]
      _ = Real.sqrt ‖v‖ := by field_simp [hspos.ne']

/-- Squared Euclidean norm of `srvfVec v`: `‖srvfVec v‖ ^ 2 = ‖v‖`. -/
@[grind =]
theorem norm_srvfVec_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖srvfVec v‖ ^ 2 = ‖v‖ := by rw [norm_srvfVec, Real.sq_sqrt (norm_nonneg v)]

/-- Nonnegative scalar homogeneity of `srvfVec`: `srvfVec (c • v) = √c • srvfVec v` for `0 ≤ c`. -/
theorem srvfVec_smul_nonneg {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (v : EuclideanSpace ℝ (Fin d)) :
    srvfVec (c • v) = Real.sqrt c • srvfVec v := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp
  · have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hcpos).ne'
    rw [srvfVec, srvfVec, norm_smul, Real.norm_eq_abs, abs_of_pos hcpos, Real.sqrt_mul hc,
      mul_inv, smul_smul, smul_smul]
    congr 1
    calc (Real.sqrt c)⁻¹ * (Real.sqrt ‖v‖)⁻¹ * c
        = ((Real.sqrt c)⁻¹ * (Real.sqrt c ^ 2)) * (Real.sqrt ‖v‖)⁻¹ := by
          rw [Real.sq_sqrt hc]; ring
      _ = Real.sqrt c * (Real.sqrt ‖v‖)⁻¹ := by field_simp [hsc]

/-- Oddness of `srvfVec`: `srvfVec (-v) = -srvfVec v`. -/
@[simp, grind =]
theorem srvfVec_neg {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    srvfVec (-v) = -srvfVec v := by simp [srvfVec, smul_neg]

/-- Orthogonal equivariance of `srvfVec`: for any orthogonal matrix `R`, `srvfVec` commutes with
`Matrix.toEuclideanLin R`. -/
theorem srvfVec_orthogonal {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    srvfVec (Matrix.toEuclideanLin R v) = Matrix.toEuclideanLin R (srvfVec v) := by
  simp [srvfVec, norm_toEuclideanLin_of_orthogonal hR v]

/-- Inverse square-root velocity scaling map `q ↦ ‖q‖ • q` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def srvfVecInv {d : ℕ} (q : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := ‖q‖ • q

/-- Definitional unfolding of `srvfVecInv`. -/
theorem srvfVecInv_def {d : ℕ} (q : EuclideanSpace ℝ (Fin d)) :
    srvfVecInv q = ‖q‖ • q := rfl

/-- `srvfVecInv` sends `0` to `0`. -/
@[simp, grind =]
theorem srvfVecInv_zero {d : ℕ} : srvfVecInv (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [srvfVecInv]

/-- Norm of `srvfVecInv q`: `‖srvfVecInv q‖ = ‖q‖ ^ 2`. -/
@[simp, grind =]
theorem norm_srvfVecInv {d : ℕ} (q : EuclideanSpace ℝ (Fin d)) :
    ‖srvfVecInv q‖ = ‖q‖ ^ 2 := by
  rw [srvfVecInv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q), sq]

/-- `srvfVecInv` is a left inverse to `srvfVec`. -/
@[simp, grind =]
theorem srvfVecInv_srvfVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    srvfVecInv (srvfVec v) = v := by
  by_cases hv : v = 0
  · simp [hv]
  · have hsne : Real.sqrt ‖v‖ ≠ 0 := (Real.sqrt_pos.mpr (norm_pos_iff.mpr hv)).ne'
    rw [srvfVecInv, norm_srvfVec, srvfVec, smul_smul, mul_inv_cancel₀ hsne, one_smul]

/-- `srvfVecInv` is a right inverse to `srvfVec`. -/
@[simp, grind =]
theorem srvfVec_srvfVecInv {d : ℕ} (q : EuclideanSpace ℝ (Fin d)) :
    srvfVec (srvfVecInv q) = q := by
  by_cases hq : q = 0
  · simp [hq]
  · have hqne : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    rw [srvfVec, norm_srvfVecInv, Real.sqrt_sq (norm_nonneg q), srvfVecInv, smul_smul,
      inv_mul_cancel₀ hqne, one_smul]

/-- Continuity of `srvfVec` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_srvfVec {d : ℕ} : Continuous (srvfVec (d := d)) := by
  rw [continuous_iff_continuousAt]; intro v
  by_cases hv : v = 0
  · subst hv; rw [Metric.continuousAt_iff]
    intro ε hε; refine ⟨ε ^ 2, sq_pos_of_pos hε, fun x hx ↦ ?_⟩
    rw [dist_zero_right] at hx; rw [srvfVec_zero, dist_zero_right, norm_srvfVec]
    calc Real.sqrt ‖x‖ < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (norm_nonneg x) hx
      _ = ε := Real.sqrt_sq hε.le
  · have hsne : Real.sqrt ‖v‖ ≠ 0 := (Real.sqrt_pos.mpr (norm_pos_iff.mpr hv)).ne'
    exact (((Real.continuous_sqrt.comp continuous_norm).continuousAt.inv₀ hsne).smul
      continuousAt_id)

/-- Continuity of `srvfVecInv` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_srvfVecInv {d : ℕ} : Continuous (srvfVecInv (d := d)) :=
  continuous_norm.smul continuous_id

/-- Homeomorphism of `EuclideanSpace ℝ (Fin d)` induced by `srvfVec` and `srvfVecInv`. -/
@[expose] noncomputable def srvfHomeomorph (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) where
  toFun := srvfVec
  invFun := srvfVecInv
  left_inv := srvfVecInv_srvfVec
  right_inv := srvfVec_srvfVecInv
  continuous_toFun := continuous_srvfVec
  continuous_invFun := continuous_srvfVecInv

/-- Forward evaluation of `srvfHomeomorph`. -/
@[simp, grind =]
theorem srvfHomeomorph_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    srvfHomeomorph d v = srvfVec v := rfl

/-- Inverse evaluation of `srvfHomeomorph`. -/
@[simp, grind =]
theorem srvfHomeomorph_symm_apply {d : ℕ} (q : EuclideanSpace ℝ (Fin d)) :
    (srvfHomeomorph d).symm q = srvfVecInv q := rfl

/-- Square-root velocity function (SRVF) `q(t) = ‖β̇(t)‖^{-1/2} • β̇(t)` of a curve
`β : ℝ → EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def srvf {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) := srvfVec (deriv β t)

/-- Definitional unfolding of `srvf` as a function of `t`. -/
theorem srvf_def {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) :
    srvf β = fun t ↦ srvfVec (deriv β t) := rfl

/-- Pointwise evaluation of `srvf β` at `t`. -/
theorem srvf_apply {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    srvf β t = srvfVec (deriv β t) := rfl

private noncomputable def euclideanFinOneCLE : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ v 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun r ↦ WithLp.toLp 2 fun _ ↦ r
      left_inv := fun v ↦ by ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl }

/-- One-dimensional square-root slope function (SRSF) specialization: for any curve
`β : ℝ → EuclideanSpace ℝ (Fin 1)` and parameter `t : ℝ`, `(srvf β t) 0` equals
`Real.sign (deriv (fun s ↦ β s 0) t) * √|deriv (fun s ↦ β s 0) t|`. -/
theorem srvf_fin_one_apply (β : ℝ → EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    (srvf β t) 0 =
      Real.sign (deriv (fun s ↦ β s 0) t) * Real.sqrt |deriv (fun s ↦ β s 0) t| := by
  have hd : deriv (fun s ↦ β s 0) t = (deriv β t) 0 := deriv_comp_cle euclideanFinOneCLE β t
  rw [hd, srvf_apply, srvfVec_def]
  have hnorm : ‖deriv β t‖ = |(deriv β t) 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
  change (Real.sqrt ‖deriv β t‖)⁻¹ * (deriv β t) 0 =
    Real.sign ((deriv β t) 0) * Real.sqrt |(deriv β t) 0|
  rw [hnorm]; generalize (deriv β t) 0 = x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < Real.sqrt (-x) := Real.sqrt_pos.mpr (neg_pos.mpr hx)
    rw [Real.sign_of_neg hx, abs_of_neg hx]
    calc (Real.sqrt (-x))⁻¹ * x
        = -((Real.sqrt (-x))⁻¹ * (Real.sqrt (-x) ^ 2)) := by
          rw [Real.sq_sqrt (neg_nonneg.mpr hx.le)]; ring
      _ = -1 * Real.sqrt (-x) := by field_simp [hpos.ne']
  · simp
  · have hpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    rw [Real.sign_of_pos hx, abs_of_pos hx]
    calc (Real.sqrt x)⁻¹ * x = (Real.sqrt x)⁻¹ * (Real.sqrt x ^ 2) := by rw [Real.sq_sqrt hx.le]
      _ = 1 * Real.sqrt x := by field_simp [hpos.ne']

/-! ### 2. Unit-Length Absolutely Continuous Curves, $L^2$ Integrability, & Reconstruction -/

/-- Arc length `∫_0^1 ‖β̇(t)‖ dt` of a curve `β : ℝ → EuclideanSpace ℝ (Fin d)` on `[0, 1]`. -/
@[expose] noncomputable def curveLength {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in (0 : ℝ)..1, ‖deriv β t‖

/-- Definitional unfolding of `curveLength`. -/
theorem curveLength_def {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) :
    curveLength β = ∫ t in (0 : ℝ)..1, ‖deriv β t‖ := rfl

/-- Predicate stating that `β : ℝ → EuclideanSpace ℝ (Fin d)` is absolutely continuous on `[0, 1]`
and has unit arc length `curveLength β = 1`. -/
@[expose] def IsUnitLengthACCurve {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  AbsolutelyContinuousOnInterval β 0 1 ∧ curveLength β = 1

/-- Definitional unfolding of `IsUnitLengthACCurve`. -/
theorem isUnitLengthACCurve_def {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsUnitLengthACCurve β = (AbsolutelyContinuousOnInterval β 0 1 ∧ curveLength β = 1) := rfl

/-- Equivalence characterization of `IsUnitLengthACCurve`. -/
theorem isUnitLengthACCurve_iff {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsUnitLengthACCurve β ↔ AbsolutelyContinuousOnInterval β 0 1 ∧ curveLength β = 1 := Iff.rfl

/-- Closedness condition at the endpoints `[0, 1]` requiring matching positions and derivatives:
`β 0 = β 1` and `deriv β 0 = deriv β 1`. -/
@[expose] def IsClosedACCurve {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  β 0 = β 1 ∧ deriv β 0 = deriv β 1

/-- Definitional unfolding of `IsClosedACCurve`. -/
theorem isClosedACCurve_def {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsClosedACCurve β = (β 0 = β 1 ∧ deriv β 0 = deriv β 1) := rfl

/-- Equivalence characterization of `IsClosedACCurve`. -/
theorem isClosedACCurve_iff {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsClosedACCurve β ↔ β 0 = β 1 ∧ deriv β 0 = deriv β 1 := Iff.rfl

/-- Any `1`-periodic curve `β` satisfies the closed-curve boundary condition `IsClosedACCurve β`
and has a `1`-periodic square-root velocity function `srvf β`. -/
theorem periodic_closed_and_srvf {d : ℕ} {β : ℝ → EuclideanSpace ℝ (Fin d)}
    (hβ : Function.Periodic β 1) :
    IsClosedACCurve β ∧ Function.Periodic (srvf β) 1 := by
  have hderiv : Function.Periodic (deriv β) 1 := fun t ↦ by
    have hfun : (fun s ↦ β (s + 1)) = β := funext fun s ↦ hβ s
    calc deriv β (t + 1) = deriv (fun s ↦ β (s + 1)) t := (deriv_comp_add_const β 1 t).symm
      _ = deriv β t := by rw [hfun]
  exact ⟨⟨by simpa using (hβ 0).symm, by simpa using (hderiv 0).symm⟩,
    fun t ↦ by simp only [srvf_apply, hderiv t]⟩

/-- `1`-periodicity of `β` implies `IsClosedACCurve β`. -/
theorem IsClosedACCurve.of_periodic {d : ℕ} {β : ℝ → EuclideanSpace ℝ (Fin d)}
    (hβ : Function.Periodic β 1) : IsClosedACCurve β := (periodic_closed_and_srvf hβ).1

/-- `1`-periodicity of `β` implies `1`-periodicity of `srvf β`. -/
theorem periodic_srvf_of_periodic {d : ℕ} {β : ℝ → EuclideanSpace ℝ (Fin d)}
    (hβ : Function.Periodic β 1) : Function.Periodic (srvf β) 1 := (periodic_closed_and_srvf hβ).2

/-- If `β` is absolutely continuous on `[0, 1]`, then `srvf β` belongs to `L^2([0, 1])`. -/
theorem memLp_srvf {d : ℕ} {β : ℝ → EuclideanSpace ℝ (Fin d)}
    (hβ : AbsolutelyContinuousOnInterval β 0 1) :
    MemLp (srvf β) 2 (volume.restrict (Icc 0 1)) := by
  have hint : Integrable (deriv β) (volume.restrict (Icc 0 1)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      hβ.intervalIntegrable_deriv_of_finiteDimensional
  have haesm : AEStronglyMeasurable (srvf β) (volume.restrict (Icc 0 1)) :=
    continuous_srvfVec.comp_aestronglyMeasurable hint.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm haesm]; simpa [srvf_apply] using hint.norm

/-- If `β` is absolutely continuous on `[0, 1]`, then `t ↦ ‖srvf β t‖ ^ 2` is interval integrable
on `0..1`. -/
theorem intervalIntegrable_norm_srvf_sq {d : ℕ} {β : ℝ → EuclideanSpace ℝ (Fin d)}
    (hβ : AbsolutelyContinuousOnInterval β 0 1) :
    IntervalIntegrable (fun t ↦ ‖srvf β t‖ ^ 2) volume 0 1 := by
  simpa [srvf_apply] using hβ.intervalIntegrable_deriv_of_finiteDimensional.norm

/-- For any curve `β`, the squared `L^2` integral of `srvf β` on `[0, 1]` equals `curveLength β`. -/
theorem integral_norm_srvf_sq {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) :
    (∫ t in (0 : ℝ)..1, ‖srvf β t‖ ^ 2) = curveLength β := by
  simp [srvf_apply, curveLength_def]

/-- For a unit-length absolutely continuous curve `β`, `∫_0^1 ‖srvf β t‖^2 dt = 1`. -/
theorem IsUnitLengthACCurve.integral_norm_srvf_sq {d : ℕ} {β : ℝ → EuclideanSpace ℝ (Fin d)}
    (hβ : IsUnitLengthACCurve β) :
    (∫ t in (0 : ℝ)..1, ‖srvf β t‖ ^ 2) = 1 := by
  rw [Papers.arxiv_2409_19380.integral_norm_srvf_sq β, hβ.2]

/-- Curve reconstruction operator `β(t) = C + ∫_0^t ‖q(s)‖ • q(s) ds` from a starting point `C`
and square-root velocity profile `q`. -/
@[expose] noncomputable def reconstructCurve {d : ℕ} (C : EuclideanSpace ℝ (Fin d))
    (q : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  C + ∫ s in (0 : ℝ)..t, ‖q s‖ • q s

/-- Definitional unfolding of `reconstructCurve`. -/
theorem reconstructCurve_def {d : ℕ} (C : EuclideanSpace ℝ (Fin d))
    (q : ℝ → EuclideanSpace ℝ (Fin d)) :
    reconstructCurve C q = fun t ↦ C + ∫ s in (0 : ℝ)..t, ‖q s‖ • q s := rfl

/-- Pointwise evaluation of `reconstructCurve`. -/
theorem reconstructCurve_apply {d : ℕ} (C : EuclideanSpace ℝ (Fin d))
    (q : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    reconstructCurve C q t = C + ∫ s in (0 : ℝ)..t, ‖q s‖ • q s := rfl

/-- At `t = 0`, `reconstructCurve C q 0` equals the starting point `C`. -/
@[simp, grind =]
theorem reconstructCurve_zero {d : ℕ} (C : EuclideanSpace ℝ (Fin d))
    (q : ℝ → EuclideanSpace ℝ (Fin d)) :
    reconstructCurve C q 0 = C := by simp [reconstructCurve]

private lemma intervalIntegrable_srvfVecInv_of_memLp {d : ℕ}
    {q : ℝ → EuclideanSpace ℝ (Fin d)} (hq : MemLp q 2 (volume.restrict (Icc 0 1))) :
    IntervalIntegrable (fun s ↦ ‖q s‖ • q s) volume 0 1 := by
  have haesm : AEStronglyMeasurable (fun s ↦ ‖q s‖ • q s) (volume.restrict (Icc 0 1)) :=
    continuous_srvfVecInv.comp_aestronglyMeasurable hq.aestronglyMeasurable
  have hsq : Integrable (fun s ↦ ‖q s‖ ^ 2) (volume.restrict (Icc 0 1)) :=
    (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq
  have hint : Integrable (fun s ↦ ‖q s‖ • q s) (volume.restrict (Icc 0 1)) := by
    rw [← integrable_norm_iff haesm]; simpa [norm_smul, sq] using hsq
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hint

private lemma ae_deriv_reconstructCurve_of_memLp {d : ℕ} (C : EuclideanSpace ℝ (Fin d))
    {q : ℝ → EuclideanSpace ℝ (Fin d)} (hq : MemLp q 2 (volume.restrict (Icc 0 1))) :
    ∀ᵐ t ∂volume.restrict (Icc 0 1), deriv (reconstructCurve C q) t = ‖q t‖ • q t := by
  have hint := intervalIntegrable_srvfVecInv_of_memLp hq
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hint.ae_hasDerivAt_integral] with t ht htmem
  have huIcc : t ∈ uIcc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using htmem
  exact ((ht huIcc 0 left_mem_uIcc).const_add C).deriv

/-- For any `q ∈ L^2([0, 1])`, `reconstructCurve C q` is absolutely continuous on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_reconstructCurve {d : ℕ} (C : EuclideanSpace ℝ (Fin d))
    {q : ℝ → EuclideanSpace ℝ (Fin d)} (hq : MemLp q 2 (volume.restrict (Icc 0 1))) :
    AbsolutelyContinuousOnInterval (reconstructCurve C q) 0 1 := by
  have hint := intervalIntegrable_srvfVecInv_of_memLp hq
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ C) 0 1 :=
    (LipschitzWith.const C).lipschitzOnWith.absolutelyContinuousOnInterval
  exact hc.add (hint.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)

/-- For any `q ∈ L^2([0, 1])`, the SRVF of `reconstructCurve C q` agrees with `q` almost everywhere
on `[0, 1]`. -/
theorem ae_srvf_reconstructCurve {d : ℕ} (C : EuclideanSpace ℝ (Fin d))
    {q : ℝ → EuclideanSpace ℝ (Fin d)} (hq : MemLp q 2 (volume.restrict (Icc 0 1))) :
    ∀ᵐ t ∂volume.restrict (Icc 0 1), srvf (reconstructCurve C q) t = q t := by
  filter_upwards [ae_deriv_reconstructCurve_of_memLp C hq] with t ht
  rw [srvf_apply, ht, ← srvfVecInv_def, srvfVec_srvfVecInv]

/-- If `q ∈ L^2([0, 1])` has unit squared `L^2` integral `∫_0^1 ‖q(t)‖^2 dt = 1`, then
`reconstructCurve C q` is a unit-length absolutely continuous curve. -/
theorem isUnitLengthACCurve_reconstructCurve {d : ℕ} (C : EuclideanSpace ℝ (Fin d))
    {q : ℝ → EuclideanSpace ℝ (Fin d)} (hq : MemLp q 2 (volume.restrict (Icc 0 1)))
    (hunit : (∫ t in (0 : ℝ)..1, ‖q t‖ ^ 2) = 1) :
    IsUnitLengthACCurve (reconstructCurve C q) := by
  refine ⟨absolutelyContinuousOnInterval_reconstructCurve C hq, ?_⟩
  rw [curveLength_def]; refine Eq.trans ?_ hunit
  apply intervalIntegral.integral_congr_ae
  have hae := (ae_restrict_iff' measurableSet_Icc).mp (ae_deriv_reconstructCurve_of_memLp C hq)
  filter_upwards [hae] with t ht htmem
  have hIcc : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using uIoc_subset_uIcc htmem
  rw [ht hIcc, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (q t)), sq]

/-- Exact curve recovery: every curve `β` absolutely continuous on `[0, 1]` is recovered identically
on `[0, 1]` from its starting point `β 0` and its square-root velocity function `srvf β`. -/
theorem reconstructCurve_srvf {d : ℕ} {β : ℝ → EuclideanSpace ℝ (Fin d)}
    (hβ : AbsolutelyContinuousOnInterval β 0 1) {t : ℝ} (ht : t ∈ Icc 0 1) :
    reconstructCurve (β 0) (srvf β) t = β t := by
  have hId : (fun s ↦ ‖srvf β s‖ • srvf β s) = deriv β :=
    funext fun s ↦ by simpa [srvf_apply, srvfVecInv_def] using srvfVecInv_srvfVec (deriv β s)
  have hsub : uIcc 0 t ⊆ uIcc 0 1 := by
    rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl ht.2
  rw [reconstructCurve_apply, hId, (hβ.mono hsub).integral_deriv_eq_sub_of_finiteDimensional]
  abel

/-! ### 3. Unit-Interval $C^1$ Diffeomorphisms, Equivariances, & Continuous Mismatch Energies -/

/-- Orientation-preserving `C^1` diffeomorphism of `[0, 1]` onto itself: `γ` is `C^1` on `[0, 1]`,
fixes `0` and `1`, and has strictly positive within-interval derivative everywhere on `[0, 1]`. -/
@[expose] def IsUnitDiffeo (γ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 γ (Icc 0 1) ∧ γ 0 = 0 ∧ γ 1 = 1 ∧
    ∀ t ∈ Icc 0 1, 0 < derivWithin γ (Icc 0 1) t

/-- Definitional unfolding of `IsUnitDiffeo`. -/
theorem isUnitDiffeo_def (γ : ℝ → ℝ) :
    IsUnitDiffeo γ =
      (ContDiffOn ℝ 1 γ (Icc 0 1) ∧ γ 0 = 0 ∧ γ 1 = 1 ∧
        ∀ t ∈ Icc 0 1, 0 < derivWithin γ (Icc 0 1) t) := rfl

/-- Equivalence characterization of `IsUnitDiffeo`. -/
theorem isUnitDiffeo_iff (γ : ℝ → ℝ) :
    IsUnitDiffeo γ ↔
      ContDiffOn ℝ 1 γ (Icc 0 1) ∧ γ 0 = 0 ∧ γ 1 = 1 ∧
        ∀ t ∈ Icc 0 1, 0 < derivWithin γ (Icc 0 1) t := Iff.rfl

/-- `ContDiffOn ℝ 1` regularity of a unit-interval diffeomorphism on `[0, 1]`. -/
theorem IsUnitDiffeo.contDiffOn {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) :
    ContDiffOn ℝ 1 γ (Icc 0 1) := hγ.1

/-- Left endpoint condition `γ 0 = 0`. -/
theorem IsUnitDiffeo.map_zero {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) : γ 0 = 0 := hγ.2.1

/-- Right endpoint condition `γ 1 = 1`. -/
theorem IsUnitDiffeo.map_one {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) : γ 1 = 1 := hγ.2.2.1

/-- Strict positivity of `derivWithin γ (Icc 0 1)` on `[0, 1]`. -/
theorem IsUnitDiffeo.derivWithin_pos {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) {t : ℝ}
    (ht : t ∈ Icc 0 1) : 0 < derivWithin γ (Icc 0 1) t := hγ.2.2.2 t ht

/-- Continuity of a unit-interval diffeomorphism on `[0, 1]`. -/
theorem IsUnitDiffeo.continuousOn {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) :
    ContinuousOn γ (Icc 0 1) := hγ.contDiffOn.continuousOn

/-- Interior agreement `deriv γ t = derivWithin γ (Icc 0 1) t` on `(0, 1)`. -/
theorem IsUnitDiffeo.deriv_eq_derivWithin_Ioo {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ)
    {t : ℝ} (ht : t ∈ Ioo 0 1) : deriv γ t = derivWithin γ (Icc 0 1) t :=
  ((hγ.contDiffOn.differentiableOn one_ne_zero t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)).deriv

/-- Strict positivity of `deriv γ` on `(0, 1)`. -/
theorem IsUnitDiffeo.deriv_pos_Ioo {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ)
    {t : ℝ} (ht : t ∈ Ioo 0 1) : 0 < deriv γ t := by
  rw [hγ.deriv_eq_derivWithin_Ioo ht]; exact hγ.derivWithin_pos ⟨ht.1.le, ht.2.le⟩

/-- Strict monotonicity of `γ` on `[0, 1]`. -/
theorem IsUnitDiffeo.strictMonoOn {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) :
    StrictMonoOn γ (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) hγ.continuousOn
  intro t ht; rw [interior_Icc] at ht; exact hγ.deriv_pos_Ioo ht

/-- Every unit-interval diffeomorphism maps `[0, 1]` into `[0, 1]`. -/
theorem IsUnitDiffeo.mapsTo_Icc {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) :
    MapsTo γ (Icc 0 1) (Icc 0 1) := fun _ ht ↦
  ⟨hγ.map_zero ▸ hγ.strictMonoOn.monotoneOn ⟨le_rfl, zero_le_one⟩ ht ht.1,
    hγ.map_one ▸ hγ.strictMonoOn.monotoneOn ht ⟨zero_le_one, le_rfl⟩ ht.2⟩

/-- Every unit-interval diffeomorphism restricts to a bijection of `[0, 1]` onto `[0, 1]`. -/
theorem IsUnitDiffeo.bijOn_Icc {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) :
    BijOn γ (Icc 0 1) (Icc 0 1) := by
  refine ⟨hγ.mapsTo_Icc, hγ.strictMonoOn.injOn, ?_⟩
  have hivt := intermediate_value_Icc zero_le_one hγ.continuousOn
  rwa [hγ.map_zero, hγ.map_one] at hivt

/-- Every unit-interval diffeomorphism is absolutely continuous on `[0, 1]`. -/
theorem IsUnitDiffeo.absolutelyContinuousOnInterval {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) :
    AbsolutelyContinuousOnInterval γ 0 1 := by
  have hc : ContDiffOn ℝ 1 γ (uIcc 0 1) := by
    simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hγ.contDiffOn
  exact hc.absolutelyContinuousOnInterval

/-- The identity map on `ℝ` is a unit-interval diffeomorphism. -/
theorem isUnitDiffeo_id : IsUnitDiffeo id := by
  refine ⟨contDiffOn_id, rfl, rfl, fun t ht ↦ ?_⟩
  rw [(hasDerivWithinAt_id t (Icc 0 1)).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  exact zero_lt_one

/-- Composition of two unit-interval diffeomorphisms is a unit-interval diffeomorphism. -/
theorem IsUnitDiffeo.comp {γ₁ γ₂ : ℝ → ℝ} (hγ₁ : IsUnitDiffeo γ₁) (hγ₂ : IsUnitDiffeo γ₂) :
    IsUnitDiffeo (γ₁ ∘ γ₂) := by
  refine ⟨hγ₁.contDiffOn.comp hγ₂.contDiffOn hγ₂.mapsTo_Icc,
    by simp [hγ₂.map_zero, hγ₁.map_zero], by simp [hγ₂.map_one, hγ₁.map_one], fun t ht ↦ ?_⟩
  have hd₂ := (hγ₂.contDiffOn.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hd₁ := (hγ₁.contDiffOn.differentiableOn one_ne_zero (γ₂ t)
    (hγ₂.mapsTo_Icc ht)).hasDerivWithinAt
  rw [(hd₁.comp t hd₂ hγ₂.mapsTo_Icc).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  exact mul_pos (hγ₁.derivWithin_pos (hγ₂.mapsTo_Icc ht)) (hγ₂.derivWithin_pos ht)

/-- Inverse of a unit-interval diffeomorphism `γ` on `[0, 1]`, defined via
`Function.invFunOn γ (Set.Icc 0 1)`. -/
@[expose] noncomputable def invUnitDiffeo (γ : ℝ → ℝ) : ℝ → ℝ :=
  Function.invFunOn γ (Icc 0 1)

/-- Definitional unfolding of `invUnitDiffeo`. -/
theorem invUnitDiffeo_def (γ : ℝ → ℝ) :
    invUnitDiffeo γ = Function.invFunOn γ (Icc 0 1) := rfl

/-- Left-inverse identity `invUnitDiffeo γ (γ t) = t` for `t ∈ [0, 1]`. -/
theorem IsUnitDiffeo.left_inv_invUnitDiffeo {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ)
    {t : ℝ} (ht : t ∈ Icc 0 1) : invUnitDiffeo γ (γ t) = t := hγ.bijOn_Icc.invOn_invFunOn.1 ht

/-- Right-inverse identity `γ (invUnitDiffeo γ u) = u` for `u ∈ [0, 1]`. -/
theorem IsUnitDiffeo.right_inv_invUnitDiffeo {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ)
    {u : ℝ} (hu : u ∈ Icc 0 1) : γ (invUnitDiffeo γ u) = u := hγ.bijOn_Icc.invOn_invFunOn.2 hu

/-- `invUnitDiffeo γ` maps `[0, 1]` bijectively onto `[0, 1]`. -/
theorem IsUnitDiffeo.bijOn_invUnitDiffeo {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) :
    BijOn (invUnitDiffeo γ) (Icc 0 1) (Icc 0 1) :=
  hγ.bijOn_Icc.symm hγ.bijOn_Icc.invOn_invFunOn.symm

private lemma continuousOn_invUnitDiffeo {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) :
    ContinuousOn (invUnitDiffeo γ) (Icc 0 1) := by
  rw [continuousOn_iff_isClosed]; intro s hs
  refine ⟨γ '' (s ∩ Icc 0 1), (isCompact_Icc.inter_left hs).image_of_continuousOn
    (hγ.continuousOn.mono inter_subset_right) |>.isClosed, ?_⟩
  ext u; constructor
  · rintro ⟨hu_s, hu_Icc⟩
    exact ⟨⟨invUnitDiffeo γ u, ⟨hu_s, hγ.bijOn_invUnitDiffeo.mapsTo hu_Icc⟩,
      hγ.right_inv_invUnitDiffeo hu_Icc⟩, hu_Icc⟩
  · rintro ⟨⟨t, ⟨ht_s, ht_Icc⟩, rfl⟩, hu_Icc⟩
    refine ⟨?_, hu_Icc⟩; change invUnitDiffeo γ (γ t) ∈ s
    rwa [hγ.left_inv_invUnitDiffeo ht_Icc]

/-- Interior inverse-derivative formula `deriv (invUnitDiffeo γ) (γ t) = (deriv γ t)⁻¹` for
`t ∈ (0, 1)`. -/
theorem IsUnitDiffeo.deriv_invUnitDiffeo_apply {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    deriv (invUnitDiffeo γ) (γ t) = (deriv γ t)⁻¹ := by
  have hγt : γ t ∈ Ioo 0 1 :=
    ⟨hγ.map_zero ▸ hγ.strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1,
      hγ.map_one ▸ hγ.strictMonoOn ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2⟩
  have hcont : ContinuousAt (invUnitDiffeo γ) (γ t) :=
    (continuousOn_invUnitDiffeo hγ).continuousAt (Icc_mem_nhds hγt.1 hγt.2)
  have hdγ : HasDerivAt γ (deriv γ t) t :=
    ((hγ.contDiffOn.differentiableOn one_ne_zero t ⟨ht.1.le, ht.2.le⟩).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
  have hdγ' : HasDerivAt γ (deriv γ t) (invUnitDiffeo γ (γ t)) := by
    rwa [hγ.left_inv_invUnitDiffeo ⟨ht.1.le, ht.2.le⟩]
  have hloc : ∀ᶠ y in 𝓝 (γ t), γ (invUnitDiffeo γ y) = y := by
    filter_upwards [Icc_mem_nhds hγt.1 hγt.2] with y hy
    exact hγ.right_inv_invUnitDiffeo hy
  exact (HasDerivAt.of_local_left_inverse hcont hdγ' (hγ.deriv_pos_Ioo ht).ne' hloc).deriv

/-- The inverse `invUnitDiffeo γ` of any unit-interval diffeomorphism `γ` is itself a
unit-interval diffeomorphism. -/
theorem IsUnitDiffeo.invUnitDiffeo {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) :
    IsUnitDiffeo (Papers.arxiv_2409_19380.invUnitDiffeo γ) := by
  let ψ := Papers.arxiv_2409_19380.invUnitDiffeo γ
  let g : ℝ → ℝ := fun u ↦ (derivWithin γ (Icc 0 1) (ψ u))⁻¹
  let J : ℕ → ℝ → ℝ := fun k ↦ if k = 0 then ψ else g
  have hdw_cont : ContinuousOn (derivWithin γ (Icc 0 1)) (Icc 0 1) :=
    hγ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (hdw_cont.comp (continuousOn_invUnitDiffeo hγ) hγ.bijOn_invUnitDiffeo.mapsTo).inv₀
      fun u hu ↦ (hγ.derivWithin_pos (hγ.bijOn_invUnitDiffeo.mapsTo hu)).ne'
  have hcJ : ∀ j ≤ 1, ContinuousOn (J j) (Icc 0 1) := fun j _ ↦ by
    by_cases hj : j = 0
    · simpa [J, hj] using continuousOn_invUnitDiffeo hγ
    · simpa [J, hj] using hg_cont
  have hdJ : ∀ j < 1, ∀ u ∈ Ioo 0 1, HasDerivAt (J j) (J (j + 1) u) u := by
    intro j hj u hu; obtain rfl : j = 0 := by omega
    simp only [J, ite_true, Nat.zero_add, one_ne_zero, ite_false]
    have ht_Icc : ψ u ∈ Icc 0 1 := hγ.bijOn_invUnitDiffeo.mapsTo ⟨hu.1.le, hu.2.le⟩
    have ht_Ioo : ψ u ∈ Ioo 0 1 := by
      refine ⟨lt_of_le_of_ne ht_Icc.1 ?_, lt_of_le_of_ne ht_Icc.2 ?_⟩
      · intro h0; have h := congrArg γ h0.symm
        rw [hγ.right_inv_invUnitDiffeo ⟨hu.1.le, hu.2.le⟩, hγ.map_zero] at h; exact hu.1.ne' h
      · intro h1; have h := congrArg γ h1
        rw [hγ.right_inv_invUnitDiffeo ⟨hu.1.le, hu.2.le⟩, hγ.map_one] at h; exact hu.2.ne h
    have hcont : ContinuousAt ψ u :=
      (continuousOn_invUnitDiffeo hγ).continuousAt (Icc_mem_nhds hu.1 hu.2)
    have hdγ : HasDerivAt γ (derivWithin γ (Icc 0 1) (ψ u)) (ψ u) := by
      rw [← hγ.deriv_eq_derivWithin_Ioo ht_Ioo]
      exact ((hγ.contDiffOn.differentiableOn one_ne_zero (ψ u) ht_Icc).differentiableAt
        (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)).hasDerivAt
    have hloc : ∀ᶠ y in 𝓝 u, γ (ψ y) = y := by
      filter_upwards [Icc_mem_nhds hu.1 hu.2] with y hy; exact hγ.right_inv_invUnitDiffeo hy
    exact HasDerivAt.of_local_left_inverse hcont hdγ (hγ.derivWithin_pos ht_Icc).ne' hloc
  have hC1 : ContDiffOn ℝ 1 ψ (Icc 0 1) := by
    exact_mod_cast TauCeti.contDiffOn_Icc_of_continuous_jet (n := 1) (eqOn_refl ψ _) hcJ hdJ
  have heq_dw := TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet zero_lt_one (n := 1)
    (eqOn_refl ψ _) hcJ hdJ (j := 1) le_rfl
  refine ⟨hC1, by simpa [ψ, hγ.map_zero] using hγ.left_inv_invUnitDiffeo ⟨le_rfl, zero_le_one⟩,
    by simpa [ψ, hγ.map_one] using hγ.left_inv_invUnitDiffeo ⟨zero_le_one, le_rfl⟩, fun u hu ↦ ?_⟩
  have hdw_eq : derivWithin ψ (Icc 0 1) u = g u := by
    simpa [iteratedDerivWithin_one, J] using heq_dw hu
  rw [hdw_eq]; exact inv_pos.mpr (hγ.derivWithin_pos (hγ.bijOn_invUnitDiffeo.mapsTo hu))

/-- Involution on `[0, 1]`: `invUnitDiffeo (invUnitDiffeo γ) t = γ t` for `t ∈ [0, 1]`. -/
theorem IsUnitDiffeo.invUnitDiffeo_invUnitDiffeo_apply {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    Papers.arxiv_2409_19380.invUnitDiffeo (Papers.arxiv_2409_19380.invUnitDiffeo γ) t =
      γ t := by
  have h := hγ.invUnitDiffeo.left_inv_invUnitDiffeo (hγ.mapsTo_Icc ht)
  rwa [hγ.left_inv_invUnitDiffeo ht] at h

/-- Reparametrizing a curve by `γ` with `IsUnitDiffeo γ` preserves the starting point at `0`. -/
theorem comp_unitDiffeo_zero {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) {γ : ℝ → ℝ}
    (hγ : IsUnitDiffeo γ) : (β ∘ γ) 0 = β 0 := by simp [hγ.map_zero]

/-- Reparametrizing an absolutely continuous curve on `[0, 1]` by `IsUnitDiffeo γ` preserves
absolute continuity on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_comp_unitDiffeo {d : ℕ}
    {β : ℝ → EuclideanSpace ℝ (Fin d)} (hβ : AbsolutelyContinuousOnInterval β 0 1)
    {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) :
    AbsolutelyContinuousOnInterval (β ∘ γ) 0 1 := by
  apply hβ.comp_monotoneOn hγ.absolutelyContinuousOnInterval
  · simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hγ.strictMonoOn.monotoneOn
  · simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hγ.mapsTo_Icc

/-- Reparametrization invariance of arc length: `curveLength (β ∘ γ) = curveLength β` for any
curve `β` absolutely continuous on `[0, 1]` and `IsUnitDiffeo γ`. -/
theorem curveLength_comp_unitDiffeo {d : ℕ} {β : ℝ → EuclideanSpace ℝ (Fin d)}
    (hβ : AbsolutelyContinuousOnInterval β 0 1) {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) :
    curveLength (β ∘ γ) = curveLength β := by
  have hchain := hβ.ae_deriv_comp_of_monotoneOn hγ.absolutelyContinuousOnInterval zero_le_one
    hγ.strictMonoOn.monotoneOn (by simpa [uIcc_of_le zero_le_one] using hγ.mapsTo_Icc)
  let fn : ℝ → ℝ := fun u ↦ ‖deriv β u‖
  have hcongr : ∫ t in (0 : ℝ)..1, ‖deriv (β ∘ γ) t‖ =
      ∫ t in (0 : ℝ)..1, deriv γ t • fn (γ t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hchain, volume.ae_ne (0 : ℝ), volume.ae_ne (1 : ℝ)] with t ht ht0 ht1 htmem
    have hIcc : t ∈ Icc (0 : ℝ) 1 := by
      simpa [uIcc_of_le zero_le_one] using uIoc_subset_uIcc htmem
    have hIoo : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hIcc.1 ht0.symm, lt_of_le_of_ne hIcc.2 ht1⟩
    have huIcc : t ∈ uIcc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hIcc
    change ‖deriv (β ∘ γ) t‖ = deriv γ t • ‖deriv β (γ t)‖
    rw [ht huIcc, norm_smul, Real.norm_eq_abs, abs_of_pos (hγ.deriv_pos_Ioo hIoo), smul_eq_mul]
  have hcov := hγ.absolutelyContinuousOnInterval.integral_deriv_smul_comp_of_monotoneOn
    zero_le_one hγ.strictMonoOn.monotoneOn (f := fn)
    (by simpa [fn, hγ.map_zero, hγ.map_one] using
      hβ.intervalIntegrable_deriv_of_finiteDimensional.norm)
  rw [curveLength_def, hcongr, hcov, hγ.map_zero, hγ.map_one, ← curveLength_def]

/-- Reparametrizing a unit-length absolutely continuous curve by `IsUnitDiffeo γ` preserves
`IsUnitLengthACCurve`. -/
theorem IsUnitLengthACCurve.comp_unitDiffeo {d : ℕ} {β : ℝ → EuclideanSpace ℝ (Fin d)}
    (hβ : IsUnitLengthACCurve β) {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) :
    IsUnitLengthACCurve (β ∘ γ) :=
  ⟨absolutelyContinuousOnInterval_comp_unitDiffeo hβ.1 hγ,
    (curveLength_comp_unitDiffeo hβ.1 hγ).trans hβ.2⟩

/-- Reparametrization equivariance of the SRVF almost everywhere on `[0, 1]`: for `β` absolutely
continuous on `[0, 1]` and `IsUnitDiffeo γ`, `srvf (β ∘ γ) t = √(deriv γ t) • srvf β (γ t)` for
almost every `t ∈ [0, 1]`. -/
theorem ae_srvf_comp_unitDiffeo {d : ℕ} {β : ℝ → EuclideanSpace ℝ (Fin d)}
    (hβ : AbsolutelyContinuousOnInterval β 0 1) {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 1),
      srvf (β ∘ γ) t = Real.sqrt (deriv γ t) • srvf β (γ t) := by
  have hchain := hβ.ae_deriv_comp_of_monotoneOn hγ.absolutelyContinuousOnInterval zero_le_one
    hγ.strictMonoOn.monotoneOn (by simpa [uIcc_of_le zero_le_one] using hγ.mapsTo_Icc)
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hchain, volume.ae_ne (0 : ℝ), volume.ae_ne (1 : ℝ)] with t ht ht0 ht1 hIcc
  have hIoo : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hIcc.1 ht0.symm, lt_of_le_of_ne hIcc.2 ht1⟩
  have huIcc : t ∈ uIcc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hIcc
  rw [srvf_apply, ht huIcc, srvfVec_smul_nonneg (hγ.deriv_pos_Ioo hIoo).le, srvf_apply]

/-- Pointwise orthogonal rotation equivariance of the SRVF: for every orthogonal matrix `R`,
`srvf (fun s ↦ Matrix.toEuclideanLin R (β s)) t = Matrix.toEuclideanLin R (srvf β t)`. -/
theorem srvf_comp_orthogonal {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (β : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    srvf (fun s ↦ Matrix.toEuclideanLin R (β s)) t = Matrix.toEuclideanLin R (srvf β t) := by
  have hd : deriv (fun s ↦ Matrix.toEuclideanLin R (β s)) t =
      Matrix.toEuclideanLin R (deriv β t) :=
    deriv_comp_cle (orthogonalEuclideanCLE hR) β t
  rw [srvf_apply, hd, srvfVec_orthogonal hR, srvf_apply]

/-- Continuous diffeomorphism registration energy
`∫_0^1 ‖q₁(t) - √(γ̇(t)) • q₂(γ(t))‖^2 dt`. -/
@[expose] noncomputable def diffeoEnergy {d : ℕ}
    (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)) (γ : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ‖q₁ t - Real.sqrt (deriv γ t) • q₂ (γ t)‖ ^ 2

/-- Definitional unfolding of `diffeoEnergy`. -/
theorem diffeoEnergy_def {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)) (γ : ℝ → ℝ) :
    diffeoEnergy q₁ q₂ γ = ∫ t in (0 : ℝ)..1, ‖q₁ t - Real.sqrt (deriv γ t) • q₂ (γ t)‖ ^ 2 := rfl

/-- Continuous cross-covariance matrix `A` with entries `A_{k j} = ∫_0^1 q_{1k}(t) q_{2j}(t) dt`. -/
@[expose] noncomputable def contCrossCov {d : ℕ}
    (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun k j ↦ ∫ t in (0 : ℝ)..1, q₁ t k * q₂ t j

/-- Definitional unfolding of `contCrossCov`. -/
theorem contCrossCov_def {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)) :
    contCrossCov q₁ q₂ = Matrix.of fun k j ↦ ∫ t in (0 : ℝ)..1, q₁ t k * q₂ t j := rfl

/-- Entrywise evaluation of `contCrossCov`. -/
@[simp, grind =]
theorem contCrossCov_apply {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)) (k j : Fin d) :
    contCrossCov q₁ q₂ k j = ∫ t in (0 : ℝ)..1, q₁ t k * q₂ t j := rfl

/-- Continuous rigid-rotation alignment energy `∫_0^1 ‖q₁(t) - R q₂(t)‖^2 dt`. -/
@[expose] noncomputable def rotEnergy {d : ℕ}
    (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)) (R : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ‖q₁ t - Matrix.toEuclideanLin R (q₂ t)‖ ^ 2

/-- Definitional unfolding of `rotEnergy`. -/
theorem rotEnergy_def {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d))
    (R : Matrix (Fin d) (Fin d) ℝ) :
    rotEnergy q₁ q₂ R = ∫ t in (0 : ℝ)..1, ‖q₁ t - Matrix.toEuclideanLin R (q₂ t)‖ ^ 2 := rfl

private lemma memLp_coord {d : ℕ} {q : ℝ → EuclideanSpace ℝ (Fin d)}
    (hq : MemLp q 2 (volume.restrict (Icc 0 1))) (k : Fin d) :
    MemLp (fun t ↦ q t k) 2 (volume.restrict (Icc 0 1)) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hq

/-- Cross-covariance trace identity for `rotEnergy`: for `q₁, q₂ ∈ L^2([0, 1])` and orthogonal `R`,
`rotEnergy q₁ q₂ R` equals
`(∫_0^1 ‖q₁(t)‖^2 dt) + (∫_0^1 ‖q₂(t)‖^2 dt) - 2 * (R * (contCrossCov q₁ q₂)ᵀ).trace`. -/
theorem rotEnergy_eq_trace {d : ℕ} {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hq₁ : MemLp q₁ 2 (volume.restrict (Icc 0 1)))
    (hq₂ : MemLp q₂ 2 (volume.restrict (Icc 0 1)))
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    rotEnergy q₁ q₂ R =
      (∫ t in (0 : ℝ)..1, ‖q₁ t‖ ^ 2) + (∫ t in (0 : ℝ)..1, ‖q₂ t‖ ^ 2) -
        2 * (R * (contCrossCov q₁ q₂)ᵀ).trace := by
  have hint₁ : IntervalIntegrable (fun t ↦ ‖q₁ t‖ ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((memLp_two_iff_integrable_sq_norm hq₁.aestronglyMeasurable).mp hq₁)
  have hint₂ : IntervalIntegrable (fun t ↦ ‖q₂ t‖ ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((memLp_two_iff_integrable_sq_norm hq₂.aestronglyMeasurable).mp hq₂)
  have hint_prod : ∀ k j : Fin d, IntervalIntegrable (fun t ↦ q₁ t k * q₂ t j) volume 0 1 :=
    fun k j ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((memLp_coord hq₁ k).integrable_mul (memLp_coord hq₂ j))
  have hinner_eq : ∀ t : ℝ,
      @inner ℝ _ _ (q₁ t) (Matrix.toEuclideanLin R (q₂ t)) =
        ∑ k : Fin d, ∑ j : Fin d, R k j * (q₁ t k * q₂ t j) := fun t ↦ by
    have happ : ∀ k : Fin d, (Matrix.toEuclideanLin R (q₂ t)).ofLp k =
        ∑ j : Fin d, R k j * (q₂ t).ofLp j := fun _ ↦ rfl
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [happ k, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_row : ∀ k : Fin d,
      IntervalIntegrable (fun t ↦ ∑ j : Fin d, R k j * (q₁ t k * q₂ t j)) volume 0 1 := fun k ↦ by
    have hs := IntervalIntegrable.sum (Finset.univ : Finset (Fin d))
      fun j _ ↦ (hint_prod k j).const_mul (R k j)
    exact hs.congr (fun t _ ↦ Finset.sum_apply t Finset.univ
      (fun j x ↦ R k j * ((q₁ x).ofLp k * (q₂ x).ofLp j)))
  have hint_inner : IntervalIntegrable
      (fun t ↦ @inner ℝ _ _ (q₁ t) (Matrix.toEuclideanLin R (q₂ t))) volume 0 1 := by
    have hs := IntervalIntegrable.sum (Finset.univ : Finset (Fin d)) fun k _ ↦ hint_row k
    exact hs.congr (fun t _ ↦ by
      rw [hinner_eq t]
      exact Finset.sum_apply t _ _)
  have hpoint : ∀ t : ℝ, ‖q₁ t - Matrix.toEuclideanLin R (q₂ t)‖ ^ 2 =
      ‖q₁ t‖ ^ 2 + ‖q₂ t‖ ^ 2 - 2 * @inner ℝ _ _ (q₁ t) (Matrix.toEuclideanLin R (q₂ t)) :=
    fun t ↦ by rw [norm_sub_sq_real, norm_toEuclideanLin_of_orthogonal hR (q₂ t)]; ring
  have htrace : (∫ t in (0 : ℝ)..1, @inner ℝ _ _ (q₁ t) (Matrix.toEuclideanLin R (q₂ t))) =
      (R * (contCrossCov q₁ q₂)ᵀ).trace := by
    simp_rw [hinner_eq]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦ hint_row k]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      contCrossCov_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hint_prod k j).const_mul (R k j)]
    exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
  rw [rotEnergy_def]; simp_rw [hpoint]
  rw [intervalIntegral.integral_sub (hint₁.add hint₂) (hint_inner.const_mul 2),
    intervalIntegral.integral_add hint₁ hint₂, intervalIntegral.integral_const_mul, htrace]

/-- Unit-norm specialization of `rotEnergy_eq_trace`: when both `q₁` and `q₂` have unit squared
`L^2` integrals on `[0, 1]`, `rotEnergy q₁ q₂ R = 2 - 2 * (R * (contCrossCov q₁ q₂)ᵀ).trace`. -/
theorem rotEnergy_eq_two_sub_two_trace {d : ℕ} {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hq₁ : MemLp q₁ 2 (volume.restrict (Icc 0 1)))
    (hq₂ : MemLp q₂ 2 (volume.restrict (Icc 0 1)))
    (hu₁ : (∫ t in (0 : ℝ)..1, ‖q₁ t‖ ^ 2) = 1)
    (hu₂ : (∫ t in (0 : ℝ)..1, ‖q₂ t‖ ^ 2) = 1)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    rotEnergy q₁ q₂ R = 2 - 2 * (R * (contCrossCov q₁ q₂)ᵀ).trace := by
  rw [rotEnergy_eq_trace hq₁ hq₂ hR, hu₁, hu₂]; norm_num

/-- First continuous elastic mismatch energy
`∫_0^1 ‖√(γ̇(t)) • R q₁(t₀ + γ(t)) - q₂(t)‖^2 dt`, reparametrizing and rotating the first curve. -/
@[expose] noncomputable def mismatchEnergy₁ {d : ℕ}
    (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d))
    (t₀ : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (γ : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    ‖Real.sqrt (deriv γ t) • Matrix.toEuclideanLin R (q₁ (t₀ + γ t)) - q₂ t‖ ^ 2

/-- Definitional unfolding of `mismatchEnergy₁`. -/
theorem mismatchEnergy₁_def {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d))
    (t₀ : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (γ : ℝ → ℝ) :
    mismatchEnergy₁ q₁ q₂ t₀ R γ =
      ∫ t in (0 : ℝ)..1,
        ‖Real.sqrt (deriv γ t) • Matrix.toEuclideanLin R (q₁ (t₀ + γ t)) - q₂ t‖ ^ 2 := rfl

/-- Second continuous elastic mismatch energy
`∫_0^1 ‖R q₁(t₀ + t) - √(γ̇(t)) • q₂(γ(t))‖^2 dt`, rotating the first curve and reparametrizing the
second curve. -/
@[expose] noncomputable def mismatchEnergy₂ {d : ℕ}
    (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d))
    (t₀ : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (γ : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    ‖Matrix.toEuclideanLin R (q₁ (t₀ + t)) - Real.sqrt (deriv γ t) • q₂ (γ t)‖ ^ 2

/-- Definitional unfolding of `mismatchEnergy₂`. -/
theorem mismatchEnergy₂_def {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d))
    (t₀ : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (γ : ℝ → ℝ) :
    mismatchEnergy₂ q₁ q₂ t₀ R γ =
      ∫ t in (0 : ℝ)..1,
        ‖Matrix.toEuclideanLin R (q₁ (t₀ + t)) - Real.sqrt (deriv γ t) • q₂ (γ t)‖ ^ 2 := rfl

private lemma memLp_reparam_unitDiffeo {d : ℕ} {q : ℝ → EuclideanSpace ℝ (Fin d)}
    (hq : MemLp q 2 (volume.restrict (Icc 0 1))) {ψ : ℝ → ℝ} (hψ : IsUnitDiffeo ψ) :
    MemLp (fun u ↦ Real.sqrt (deriv ψ u) • q (ψ u)) 2 (volume.restrict (Icc 0 1)) := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  let ν := μ.withDensity (fun u ↦ ENNReal.ofReal (deriv ψ u))
  have hmap : Measure.map ψ ν = μ := by
    simpa [μ, ν, hψ.map_zero, hψ.map_one] using
      hψ.absolutelyContinuousOnInterval.map_withDensity_deriv_of_monotoneOn zero_le_one
        hψ.strictMonoOn.monotoneOn
  have hψ_aem : AEMeasurable ψ ν :=
    (hψ.continuousOn.aemeasurable measurableSet_Icc).mono_ac (withDensity_absolutelyContinuous _ _)
  have hq_map : AEStronglyMeasurable q (Measure.map ψ ν) := by
    rw [hmap]; exact hq.aestronglyMeasurable
  have hqψ_ν : AEStronglyMeasurable (q ∘ ψ) ν := hq_map.comp_aemeasurable hψ_aem
  have hac : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ by
    rw [withDensity_apply _ hs,
      lintegral_eq_zero_iff (measurable_deriv ψ).ennreal_ofReal] at hνs
    have hpos_ae : ∀ᵐ u ∂μ, 0 < deriv ψ u := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne (1 : ℝ)] with u hu0 hu1 hu
      exact hψ.deriv_pos_Ioo ⟨lt_of_le_of_ne hu.1 hu0.symm, lt_of_le_of_ne hu.2 hu1⟩
    have hfalse : ∀ᵐ u ∂μ.restrict s, False := by
      filter_upwards [hνs, ae_restrict_of_ae hpos_ae] with u hu0 hupos
      exact (ENNReal.ofReal_pos.mpr hupos).ne' hu0
    rw [ae_iff] at hfalse; simpa [Measure.restrict_apply hs] using hfalse
  have haesm : AEStronglyMeasurable (fun u ↦ Real.sqrt (deriv ψ u) • q (ψ u)) μ :=
    (measurable_deriv ψ).sqrt.aestronglyMeasurable.smul (hqψ_ν.mono_ac hac)
  rw [memLp_two_iff_integrable_sq_norm haesm]
  have hsq_q : IntervalIntegrable (fun s ↦ ‖q s‖ ^ 2) volume (ψ 0) (ψ 1) := by
    rw [hψ.map_zero, hψ.map_one]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq)
  have hint_cov :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      (hψ.absolutelyContinuousOnInterval.intervalIntegrable_deriv_smul_comp_of_monotoneOn
        zero_le_one hψ.strictMonoOn.monotoneOn hsq_q)
  refine hint_cov.congr ?_
  change ∀ᵐ u ∂volume.restrict (Icc 0 1),
    deriv ψ u • ‖q (ψ u)‖ ^ 2 = ‖Real.sqrt (deriv ψ u) • q (ψ u)‖ ^ 2
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne (1 : ℝ)] with u hu0 hu1 hu
  have hpos : 0 < deriv ψ u :=
    hψ.deriv_pos_Ioo ⟨lt_of_le_of_ne hu.1 hu0.symm, lt_of_le_of_ne hu.2 hu1⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hpos.le, smul_eq_mul]

/-- Exact reparametrization duality between the two continuous elastic mismatch energies:
`mismatchEnergy₁ q₁ q₂ t₀ R γ = mismatchEnergy₂ q₁ q₂ t₀ R (invUnitDiffeo γ)`. -/
theorem mismatchEnergy₁_eq_mismatchEnergy₂_inv {d : ℕ}
    {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)} {t₀ : ℝ}
    (hq₁ : MemLp (fun s ↦ q₁ (t₀ + s)) 2 (volume.restrict (Icc 0 1)))
    (hq₂ : MemLp q₂ 2 (volume.restrict (Icc 0 1)))
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) :
    mismatchEnergy₁ q₁ q₂ t₀ R γ = mismatchEnergy₂ q₁ q₂ t₀ R (invUnitDiffeo γ) := by
  let ψ := invUnitDiffeo γ
  have hψ : IsUnitDiffeo ψ := hγ.invUnitDiffeo
  have hg₁ : MemLp (fun u ↦ Matrix.toEuclideanLin R (q₁ (t₀ + u))) 2
      (volume.restrict (Icc 0 1)) :=
    (orthogonalEuclideanCLE hR).toContinuousLinearMap.comp_memLp' hq₁
  have hg₂ : MemLp (fun u ↦ Real.sqrt (deriv ψ u) • q₂ (ψ u)) 2
      (volume.restrict (Icc 0 1)) :=
    memLp_reparam_unitDiffeo hq₂ hψ
  have hdiff := hg₁.sub hg₂
  let G : ℝ → ℝ :=
    fun u ↦ ‖Matrix.toEuclideanLin R (q₁ (t₀ + u)) - Real.sqrt (deriv ψ u) • q₂ (ψ u)‖ ^ 2
  have hint : IntervalIntegrable G volume (γ 0) (γ 1) := by
    rw [hγ.map_zero, hγ.map_one]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).mp hdiff)
  have hcov := hγ.absolutelyContinuousOnInterval.integral_deriv_smul_comp_of_monotoneOn
    zero_le_one hγ.strictMonoOn.monotoneOn hint
  rw [hγ.map_zero, hγ.map_one] at hcov
  rw [mismatchEnergy₂_def, ← hcov, mismatchEnergy₁_def]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne (1 : ℝ)] with t ht0 ht1 htmem
  have hIcc : t ∈ Icc (0 : ℝ) 1 := by
    simpa [uIcc_of_le zero_le_one] using uIoc_subset_uIcc htmem
  have hIoo : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hIcc.1 ht0.symm, lt_of_le_of_ne hIcc.2 ht1⟩
  have hpos : 0 < deriv γ t := hγ.deriv_pos_Ioo hIoo
  have hspos : 0 < Real.sqrt (deriv γ t) := Real.sqrt_pos.mpr hpos
  change ‖Real.sqrt (deriv γ t) • Matrix.toEuclideanLin R (q₁ (t₀ + γ t)) - q₂ t‖ ^ 2 =
    deriv γ t * ‖Matrix.toEuclideanLin R (q₁ (t₀ + γ t)) -
      Real.sqrt (deriv (invUnitDiffeo γ) (γ t)) • q₂ (invUnitDiffeo γ (γ t))‖ ^ 2
  rw [hγ.left_inv_invUnitDiffeo hIcc, hγ.deriv_invUnitDiffeo_apply hIoo, Real.sqrt_inv]
  have hvec : Real.sqrt (deriv γ t) • Matrix.toEuclideanLin R (q₁ (t₀ + γ t)) - q₂ t =
      Real.sqrt (deriv γ t) •
        (Matrix.toEuclideanLin R (q₁ (t₀ + γ t)) - (Real.sqrt (deriv γ t))⁻¹ • q₂ t) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hspos.ne', one_smul]
  rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hspos, mul_pow, Real.sq_sqrt hpos.le]

/-- `mismatchEnergy₂` depends on `γ` only through its restriction to `[0, 1]`. -/
theorem mismatchEnergy₂_congr_eqOn {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d))
    (t₀ : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) {γ₁ γ₂ : ℝ → ℝ}
    (h : EqOn γ₁ γ₂ (Icc 0 1)) :
    mismatchEnergy₂ q₁ q₂ t₀ R γ₁ = mismatchEnergy₂ q₁ q₂ t₀ R γ₂ := by
  rw [mismatchEnergy₂_def, mismatchEnergy₂_def]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne (1 : ℝ)] with t ht0 ht1 htmem
  have hIcc : t ∈ Icc (0 : ℝ) 1 := by
    simpa [uIcc_of_le zero_le_one] using uIoc_subset_uIcc htmem
  have hIoo : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hIcc.1 ht0.symm, lt_of_le_of_ne hIcc.2 ht1⟩
  have hderiv : deriv γ₁ t = deriv γ₂ t :=
    Filter.EventuallyEq.deriv_eq (eventuallyEq_of_mem (Icc_mem_nhds hIoo.1 hIoo.2) h)
  rw [hderiv, h hIcc]

/-- Equality of global infima of `mismatchEnergy₁` and `mismatchEnergy₂` over
`K × SO(d) × {γ | IsUnitDiffeo γ}`. -/
theorem sInf_mismatchEnergy₁_eq_sInf_mismatchEnergy₂ {d : ℕ}
    {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)} {K : Set ℝ}
    (hq₁ : ∀ t₀ ∈ K, MemLp (fun s ↦ q₁ (t₀ + s)) 2 (volume.restrict (Icc 0 1)))
    (hq₂ : MemLp q₂ 2 (volume.restrict (Icc 0 1))) :
    let S : Set (ℝ × Matrix (Fin d) (Fin d) ℝ × (ℝ → ℝ)) :=
      K ×ˢ (Matrix.specialOrthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) ×ˢ
        {γ | IsUnitDiffeo γ}
    sInf ((fun p ↦ mismatchEnergy₁ q₁ q₂ p.1 p.2.1 p.2.2) '' S) =
      sInf ((fun p ↦ mismatchEnergy₂ q₁ q₂ p.1 p.2.1 p.2.2) '' S) := by
  intro S; congr 1; ext val; constructor
  · rintro ⟨⟨t₀, R, γ⟩, ⟨ht₀, hR, hγ⟩, rfl⟩
    exact ⟨⟨t₀, R, invUnitDiffeo γ⟩, ⟨ht₀, hR, hγ.invUnitDiffeo⟩,
      (mismatchEnergy₁_eq_mismatchEnergy₂_inv (hq₁ t₀ ht₀) hq₂ hR.1 hγ).symm⟩
  · rintro ⟨⟨t₀, R, γ⟩, ⟨ht₀, hR, hγ⟩, rfl⟩
    refine ⟨⟨t₀, R, invUnitDiffeo γ⟩, ⟨ht₀, hR, hγ.invUnitDiffeo⟩, ?_⟩
    dsimp only
    rw [mismatchEnergy₁_eq_mismatchEnergy₂_inv (hq₁ t₀ ht₀) hq₂ hR.1 hγ.invUnitDiffeo]
    exact mismatchEnergy₂_congr_eqOn q₁ q₂ t₀ R
      (fun t ht ↦ hγ.invUnitDiffeo_invUnitDiffeo_apply ht)

/-- Global minimizer correspondence between `mismatchEnergy₁` and `mismatchEnergy₂` over
`K × SO(d) × {γ | IsUnitDiffeo γ}` via `γ ↦ invUnitDiffeo γ`. -/
theorem isMinOn_mismatchEnergy₁_iff_isMinOn_mismatchEnergy₂_inv {d : ℕ}
    {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)} {K : Set ℝ}
    (hq₁ : ∀ t₀ ∈ K, MemLp (fun s ↦ q₁ (t₀ + s)) 2 (volume.restrict (Icc 0 1)))
    (hq₂ : MemLp q₂ 2 (volume.restrict (Icc 0 1)))
    {t₀ : ℝ} (ht₀ : t₀ ∈ K) {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ)
    {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) :
    let S : Set (ℝ × Matrix (Fin d) (Fin d) ℝ × (ℝ → ℝ)) :=
      K ×ˢ (Matrix.specialOrthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) ×ˢ
        {γ' | IsUnitDiffeo γ'}
    IsMinOn (fun p ↦ mismatchEnergy₁ q₁ q₂ p.1 p.2.1 p.2.2) S (t₀, R, γ) ↔
      IsMinOn (fun p ↦ mismatchEnergy₂ q₁ q₂ p.1 p.2.1 p.2.2) S (t₀, R, invUnitDiffeo γ) := by
  intro S
  simp only [IsMinOn, IsMinFilter, eventually_principal]
  rw [mismatchEnergy₁_eq_mismatchEnergy₂_inv (hq₁ t₀ ht₀) hq₂ hR.1 hγ]
  constructor
  · intro h ⟨t₁, R₁, γ₁⟩ ⟨ht₁, hR₁, hγ₁⟩
    have h1 := h (t₁, R₁, invUnitDiffeo γ₁) ⟨ht₁, hR₁, hγ₁.invUnitDiffeo⟩
    dsimp only at h1 ⊢
    have heq : mismatchEnergy₁ q₁ q₂ t₁ R₁ (invUnitDiffeo γ₁) =
        mismatchEnergy₂ q₁ q₂ t₁ R₁ γ₁ :=
      (mismatchEnergy₁_eq_mismatchEnergy₂_inv (hq₁ t₁ ht₁) hq₂ hR₁.1
        hγ₁.invUnitDiffeo).trans (mismatchEnergy₂_congr_eqOn q₁ q₂ t₁ R₁
          (fun t ht ↦ hγ₁.invUnitDiffeo_invUnitDiffeo_apply ht))
    rwa [heq] at h1
  · intro h ⟨t₁, R₁, γ₁⟩ ⟨ht₁, hR₁, hγ₁⟩
    have h1 := h (t₁, R₁, invUnitDiffeo γ₁) ⟨ht₁, hR₁, hγ₁.invUnitDiffeo⟩
    dsimp only at h1 ⊢
    rwa [← mismatchEnergy₁_eq_mismatchEnergy₂_inv (hq₁ t₁ ht₁) hq₂ hR₁.1 hγ₁] at h1

/-- Closed-curve endpoint periodicity of the reparametrized and rotated SRVF: if `q₁` is
`1`-periodic and `γ(0) = 0`, `γ(1) = 1`, with matching endpoint derivatives
`derivWithin γ (Icc 0 1) 0 = derivWithin γ (Icc 0 1) 1`, then
`t ↦ √(derivWithin γ (Icc 0 1) t) • R q₁(t₀ + γ(t))` takes equal values at `0` and `1`. -/
theorem reparamRotatedSRVF_closed_endpoints {d : ℕ} {q₁ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hq₁ : Function.Periodic q₁ 1) (t₀ : ℝ) (R : Matrix (Fin d) (Fin d) ℝ)
    {γ : ℝ → ℝ} (hγ0 : γ 0 = 0) (hγ1 : γ 1 = 1)
    (hdγ : derivWithin γ (Icc 0 1) 0 = derivWithin γ (Icc 0 1) 1) :
    let g := fun t ↦ Real.sqrt (derivWithin γ (Icc 0 1) t) •
      Matrix.toEuclideanLin R (q₁ (t₀ + γ t))
    g 0 = g 1 := by
  intro g; dsimp only [g]; rw [hγ0, hγ1, add_zero, hq₁ t₀, hdγ]

/-! ### 4. Curve Direction Reversal and Unoriented Elastic Shape Distance -/

/-- Direction-reversed curve `t ↦ β(1 - t)` reversing the orientation of `β` on `[0, 1]`. -/
@[expose] def reverseCurve {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) := β (1 - t)

/-- Definitional unfolding of `reverseCurve` as a function of `t`. -/
theorem reverseCurve_def {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) :
    reverseCurve β = fun t ↦ β (1 - t) := rfl

/-- Pointwise evaluation of `reverseCurve β` at `t`. -/
@[simp, grind =]
theorem reverseCurve_apply {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    reverseCurve β t = β (1 - t) := rfl

/-- Reversing the direction of a curve twice recovers the curve identically. -/
@[simp, grind =]
theorem reverseCurve_reverseCurve {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) :
    reverseCurve (reverseCurve β) = β := by
  funext t; simp

/-- At `t = 0`, `reverseCurve β 0` equals the terminal point `β 1`. -/
theorem reverseCurve_zero {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) :
    reverseCurve β 0 = β 1 := by simp

/-- At `t = 1`, `reverseCurve β 1` equals the initial point `β 0`. -/
theorem reverseCurve_one {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) :
    reverseCurve β 1 = β 0 := by simp

/-- Pointwise derivative of `reverseCurve β`: `deriv (reverseCurve β) t = -deriv β (1 - t)`. -/
theorem deriv_reverseCurve {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    deriv (reverseCurve β) t = -deriv β (1 - t) :=
  deriv_comp_const_sub β 1 t

/-- Reversing a curve that is absolutely continuous on `[0, 1]` preserves absolute continuity on
`[0, 1]`. -/
theorem absolutelyContinuousOnInterval_reverseCurve {d : ℕ}
    {β : ℝ → EuclideanSpace ℝ (Fin d)} (hβ : AbsolutelyContinuousOnInterval β 0 1) :
    AbsolutelyContinuousOnInterval (reverseCurve β) 0 1 := by
  have hmap : MapsTo (fun t : ℝ ↦ (-1 : ℝ) * t + 1) (uIcc 0 1) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    rintro t ⟨ht0, ht1⟩
    exact ⟨by linarith, by linarith⟩
  have hcomp := hβ.comp_affine (-1) 1 hmap
  have heq : (β ∘ fun t : ℝ ↦ (-1 : ℝ) * t + 1) = reverseCurve β := by
    funext t; simp only [Function.comp_apply, reverseCurve_apply]; congr 1; ring
  rwa [heq] at hcomp

/-- Arc length on `[0, 1]` is invariant under curve direction reversal. -/
@[simp, grind =]
theorem curveLength_reverseCurve {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) :
    curveLength (reverseCurve β) = curveLength β := by
  simp only [curveLength_def, deriv_reverseCurve, norm_neg]
  simpa using intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun t ↦ ‖deriv β t‖) (1 : ℝ)

/-- Reversing a unit-length absolutely continuous curve preserves `IsUnitLengthACCurve`. -/
theorem IsUnitLengthACCurve.reverseCurve {d : ℕ} {β : ℝ → EuclideanSpace ℝ (Fin d)}
    (hβ : IsUnitLengthACCurve β) :
    IsUnitLengthACCurve (Papers.arxiv_2409_19380.reverseCurve β) :=
  ⟨absolutelyContinuousOnInterval_reverseCurve hβ.1, (curveLength_reverseCurve β).trans hβ.2⟩

/-- Pointwise SRVF under curve direction reversal:
`srvf (reverseCurve β) t = -srvf β (1 - t)`. -/
@[simp, grind =]
theorem srvf_reverseCurve {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    srvf (reverseCurve β) t = -srvf β (1 - t) := by
  rw [srvf_apply, deriv_reverseCurve, srvfVec_neg, srvf_apply]

/-- Almost-everywhere SRVF transformation under curve direction reversal on `[0, 1]`:
`srvf (reverseCurve β) t = -srvf β (1 - t)` for almost every `t ∈ [0, 1]`. -/
theorem ae_srvf_reverseCurve {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 1), srvf (reverseCurve β) t = -srvf β (1 - t) :=
  Filter.Eventually.of_forall (srvf_reverseCurve β)

/-- Nonnegativity of the second continuous elastic mismatch energy `mismatchEnergy₂`. -/
theorem mismatchEnergy₂_nonneg {d : ℕ} (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d))
    (t₀ : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (γ : ℝ → ℝ) :
    0 ≤ mismatchEnergy₂ q₁ q₂ t₀ R γ := by
  rw [mismatchEnergy₂_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _

/-- Unoriented global elastic mismatch infimum over starting-point shifts `t₀ ∈ K`, rotations
`R ∈ SO(d)`, unit-interval diffeomorphisms `γ`, and the two curve orientations `β₁` and
`reverseCurve β₁`. -/
@[expose] noncomputable def unorientedMismatchInf₂ {d : ℕ}
    (β₁ β₂ : ℝ → EuclideanSpace ℝ (Fin d)) (K : Set ℝ) : ℝ :=
  let S : Set (ℝ × Matrix (Fin d) (Fin d) ℝ × (ℝ → ℝ)) :=
    K ×ˢ (Matrix.specialOrthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) ×ˢ
      {γ | IsUnitDiffeo γ}
  min (sInf ((fun p ↦ mismatchEnergy₂ (srvf β₁) (srvf β₂) p.1 p.2.1 p.2.2) '' S))
    (sInf ((fun p ↦ mismatchEnergy₂ (srvf (reverseCurve β₁)) (srvf β₂) p.1 p.2.1 p.2.2) '' S))

/-- Definitional unfolding of `unorientedMismatchInf₂`. -/
theorem unorientedMismatchInf₂_def {d : ℕ}
    (β₁ β₂ : ℝ → EuclideanSpace ℝ (Fin d)) (K : Set ℝ) :
    unorientedMismatchInf₂ β₁ β₂ K =
      let S : Set (ℝ × Matrix (Fin d) (Fin d) ℝ × (ℝ → ℝ)) :=
        K ×ˢ (Matrix.specialOrthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) ×ˢ
          {γ | IsUnitDiffeo γ}
      min (sInf ((fun p ↦ mismatchEnergy₂ (srvf β₁) (srvf β₂) p.1 p.2.1 p.2.2) '' S))
        (sInf ((fun p ↦ mismatchEnergy₂ (srvf (reverseCurve β₁)) (srvf β₂)
          p.1 p.2.1 p.2.2) '' S)) := rfl

/-- `unorientedMismatchInf₂` is bounded above by the forward-orientation mismatch infimum. -/
theorem unorientedMismatchInf₂_le_forward {d : ℕ}
    (β₁ β₂ : ℝ → EuclideanSpace ℝ (Fin d)) (K : Set ℝ) :
    let S : Set (ℝ × Matrix (Fin d) (Fin d) ℝ × (ℝ → ℝ)) :=
      K ×ˢ (Matrix.specialOrthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) ×ˢ
        {γ | IsUnitDiffeo γ}
    unorientedMismatchInf₂ β₁ β₂ K ≤
      sInf ((fun p ↦ mismatchEnergy₂ (srvf β₁) (srvf β₂) p.1 p.2.1 p.2.2) '' S) :=
  min_le_left _ _

/-- `unorientedMismatchInf₂` is bounded above by the reversed-orientation mismatch infimum. -/
theorem unorientedMismatchInf₂_le_reversed {d : ℕ}
    (β₁ β₂ : ℝ → EuclideanSpace ℝ (Fin d)) (K : Set ℝ) :
    let S : Set (ℝ × Matrix (Fin d) (Fin d) ℝ × (ℝ → ℝ)) :=
      K ×ˢ (Matrix.specialOrthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) ×ˢ
        {γ | IsUnitDiffeo γ}
    unorientedMismatchInf₂ β₁ β₂ K ≤
      sInf ((fun p ↦ mismatchEnergy₂ (srvf (reverseCurve β₁)) (srvf β₂)
        p.1 p.2.1 p.2.2) '' S) :=
  min_le_right _ _

/-- Pointwise upper bound on `unorientedMismatchInf₂` by any admissible forward registration
triple `(t₀, R, γ)`. -/
theorem unorientedMismatchInf₂_le_mismatchEnergy₂_forward {d : ℕ}
    (β₁ β₂ : ℝ → EuclideanSpace ℝ (Fin d)) {K : Set ℝ}
    {t₀ : ℝ} (ht₀ : t₀ ∈ K)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ)
    {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) :
    unorientedMismatchInf₂ β₁ β₂ K ≤ mismatchEnergy₂ (srvf β₁) (srvf β₂) t₀ R γ := by
  refine (unorientedMismatchInf₂_le_forward β₁ β₂ K).trans (csInf_le ?_ ?_)
  · refine ⟨0, ?_⟩
    rintro _ ⟨⟨t₁, R₁, γ₁⟩, -, rfl⟩
    exact mismatchEnergy₂_nonneg (srvf β₁) (srvf β₂) t₁ R₁ γ₁
  · exact ⟨(t₀, R, γ), ⟨ht₀, hR, hγ⟩, rfl⟩

/-- Pointwise upper bound on `unorientedMismatchInf₂` by any admissible reversed-curve
registration triple `(t₀, R, γ)`. -/
theorem unorientedMismatchInf₂_le_mismatchEnergy₂_reversed {d : ℕ}
    (β₁ β₂ : ℝ → EuclideanSpace ℝ (Fin d)) {K : Set ℝ}
    {t₀ : ℝ} (ht₀ : t₀ ∈ K)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ)
    {γ : ℝ → ℝ} (hγ : IsUnitDiffeo γ) :
    unorientedMismatchInf₂ β₁ β₂ K ≤
      mismatchEnergy₂ (srvf (reverseCurve β₁)) (srvf β₂) t₀ R γ := by
  refine (unorientedMismatchInf₂_le_reversed β₁ β₂ K).trans (csInf_le ?_ ?_)
  · refine ⟨0, ?_⟩
    rintro _ ⟨⟨t₁, R₁, γ₁⟩, -, rfl⟩
    exact mismatchEnergy₂_nonneg (srvf (reverseCurve β₁)) (srvf β₂) t₁ R₁ γ₁
  · exact ⟨(t₀, R, γ), ⟨ht₀, hR, hγ⟩, rfl⟩

/-- Nonnegativity of `unorientedMismatchInf₂ β₁ β₂ K` whenever the starting-point set `K` is
nonempty. -/
theorem unorientedMismatchInf₂_nonneg {d : ℕ}
    (β₁ β₂ : ℝ → EuclideanSpace ℝ (Fin d)) {K : Set ℝ} (hK : K.Nonempty) :
    0 ≤ unorientedMismatchInf₂ β₁ β₂ K := by
  obtain ⟨t₀, ht₀⟩ := hK
  have hS : (K ×ˢ (Matrix.specialOrthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) ×ˢ
      {γ | IsUnitDiffeo γ}).Nonempty :=
    ⟨(t₀, 1, id), ht₀, Submonoid.one_mem _, isUnitDiffeo_id⟩
  have hforw : 0 ≤ sInf ((fun p ↦ mismatchEnergy₂ (srvf β₁) (srvf β₂) p.1 p.2.1 p.2.2) ''
      (K ×ˢ (Matrix.specialOrthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) ×ˢ
        {γ | IsUnitDiffeo γ})) := by
    refine le_csInf (hS.image _) ?_
    rintro _ ⟨⟨t₁, R₁, γ₁⟩, -, rfl⟩
    exact mismatchEnergy₂_nonneg (srvf β₁) (srvf β₂) t₁ R₁ γ₁
  have hrev : 0 ≤ sInf ((fun p ↦ mismatchEnergy₂ (srvf (reverseCurve β₁)) (srvf β₂)
      p.1 p.2.1 p.2.2) ''
      (K ×ˢ (Matrix.specialOrthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) ×ˢ
        {γ | IsUnitDiffeo γ})) := by
    refine le_csInf (hS.image _) ?_
    rintro _ ⟨⟨t₁, R₁, γ₁⟩, -, rfl⟩
    exact mismatchEnergy₂_nonneg (srvf (reverseCurve β₁)) (srvf β₂) t₁ R₁ γ₁
  exact le_min hforw hrev

/-- Invariance of `unorientedMismatchInf₂` under reversing the direction of the first curve. -/
@[simp, grind =]
theorem unorientedMismatchInf₂_reverseCurve_left {d : ℕ}
    (β₁ β₂ : ℝ → EuclideanSpace ℝ (Fin d)) (K : Set ℝ) :
    unorientedMismatchInf₂ (reverseCurve β₁) β₂ K = unorientedMismatchInf₂ β₁ β₂ K := by
  rw [unorientedMismatchInf₂_def, unorientedMismatchInf₂_def, reverseCurve_reverseCurve]
  exact min_comm _ _

end Papers.arxiv_2409_19380
