module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungyeop Han, Byeong-Un Jo, Koki Ho,
   "Terminal Soft Landing Guidance Law Using Analytic Gravity Turn Trajectory", arXiv:2409.01465
   (v1), https://arxiv.org/abs/2409.01465, DOI: https://doi.org/10.2514/1.G007903. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01465.Defs
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.OrderClosed
import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# Three-Dimensional Guidance Frame, Implicit Velocity Map, and Tracking Control Law

Formalization of Sections 4.1–4.2 and the Appendix of `main.tex`
(`arXiv:2409.01465v1`), all proved under standard Lean axioms.

## Main declarations

- Guidance frame `G` and transport theorem: `guidanceBasis_cross`, `guidanceBasis_orthonormal`,
  `guidanceDCM_mem_specialOrthogonalGroup`, `frameLToG_frameGToL`, `frameGToL_frameLToG`,
  `norm_frameLToG`, `frameLToG_landerGravity`, `frameLToG_pos`, `hasDerivAt_xGo`,
  `hasDerivAt_zGo`, `hasDerivAt_frameGToL`, `error_hasDerivAt_of_eom`.
- Velocity Jacobian nonsingularity & implicit function theorem: `gtFxResCart`, `gtFzResCart`,
  `gtResCart_eq_gtRes`, `gtJacVelDet_eq`, `gtJacVelDet_pos`, `gtJacVel_mul_gtJacVelInv_xz`,
  `gtJacVelInv_mul_gtJacVel_xz`, `exists_local_implicit_vel_of_gtJacVelDet_pos`,
  `hasDerivAt_desiredVelG_of_gtRes`.
- Appendix equivalence: `cross_guidanceAngVelG_desiredVelG`, `gtJacVel_mulVec_gtAccel`,
  `trackingAccelG_eq_decomp`.

## Source correspondence

`main.tex` (`arXiv:2409.01465v1`):
- `\eqref{eom_general}` (Sec. 4.1): 3D point-mass equations of motion.
- `\eqref{G_basis}`–`\eqref{eq_law1}` (Sec. 4.2 & Appendix): guidance frame `G`, Jacobian
  nonsingularity remark (`\eqref{400}`), implicit function theorem, and tracking law equivalence.

## Formalization Notes

None (closed-loop convergence and feedforward boundedness errata are formalized in
`ClosedLoopConvergence.lean` and documented in `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2409_01465

open Matrix Filter Topology

private lemma xGo_sq_eq {rL : EuclideanSpace ℝ (Fin 3)} : xGo rL ^ 2 = rL 0 ^ 2 + rL 1 ^ 2 := by
  rw [xGo_apply]; exact Real.sq_sqrt (by positivity)

private lemma speed_sq_eq (vx vz : ℝ) :
    Real.sqrt (vx ^ 2 + vz ^ 2) ^ 2 = vx ^ 2 + vz ^ 2 := Real.sq_sqrt (by positivity)

private lemma speed_pos_of_ne {vx vz : ℝ} (hv : (vx, vz) ≠ (0, 0)) :
    0 < Real.sqrt (vx ^ 2 + vz ^ 2) := by
  rw [Real.sqrt_pos]
  by_contra hle; push Not at hle
  have h0 : vx ^ 2 + vz ^ 2 = 0 := le_antisymm hle (by positivity)
  have h1 : vx ^ 2 = 0 := by nlinarith [sq_nonneg vx, sq_nonneg vz]
  have h2 : vz ^ 2 = 0 := by nlinarith [sq_nonneg vx, sq_nonneg vz]
  exact hv (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))

private lemma polar_sq_eq (v γ : ℝ) : (v * Real.cos γ) ^ 2 + (v * Real.sin γ) ^ 2 = v ^ 2 := by
  calc (v * Real.cos γ) ^ 2 + (v * Real.sin γ) ^ 2
      = v ^ 2 * (Real.cos γ ^ 2 + Real.sin γ ^ 2) := by ring
    _ = v ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma polar_sqrt_eq {v : ℝ} (hv : 0 ≤ v) (γ : ℝ) :
    Real.sqrt ((v * Real.cos γ) ^ 2 + (v * Real.sin γ) ^ 2) = v := by
  rw [polar_sq_eq, Real.sqrt_sq hv]

private lemma polar_ne_zero {v : ℝ} (hv : 0 < v) (γ : ℝ) :
    (v * Real.cos γ, v * Real.sin γ) ≠ (0, 0) := by
  intro h
  have h0 : (v * Real.cos γ) ^ 2 + (v * Real.sin γ) ^ 2 = 0 := by rw [Prod.mk.injEq] at h; simp [h]
  linarith [polar_sq_eq v γ, sq_pos_of_pos hv]

private lemma rpow_sub_one_eq {x k : ℝ} (hx : 0 < x) : x ^ (k - 1) = x ^ k / x := by
  rw [sub_eq_add_neg k 1, Real.rpow_add hx, Real.rpow_neg_one, div_eq_mul_inv]

private lemma sq_le_sq_of_nonneg {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by nlinarith

private lemma norm_coord_le {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) : |v i| ≤ ‖v‖ := by
  rw [← Real.sqrt_sq_eq_abs, EuclideanSpace.norm_eq]
  exact Real.sqrt_le_sqrt <| by
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)

private lemma hasDerivAt_euclid_coord (f : ℝ → EuclideanSpace ℝ (Fin 3))
    (f' : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (hf : HasDerivAt f f' t) (i : Fin 3) :
    HasDerivAt (fun τ ↦ f τ i) (f' i) t :=
  (EuclideanSpace.proj i (𝕜 := ℝ)).hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_euclideanSpace {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (h : ∀ i : Fin 3, HasDerivAt (fun τ ↦ f τ i) (f' i) t) : HasDerivAt f f' t :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t (hasDerivAt_pi.mpr h)

private lemma continuousOn_tgo_rpow {t₀ t_f t p : ℝ} (ht : t < t_f) :
    ContinuousOn (fun τ ↦ (t_f - τ) ^ p) (Set.Icc t₀ t) := fun _ hτ ↦
  ((continuous_const.sub continuous_id).continuousAt.rpow_const
    (Or.inl (sub_pos.mpr (lt_of_le_of_lt hτ.2 ht)).ne')).continuousWithinAt

private lemma tendsto_tgo_zero (t_f : ℝ) : Tendsto (fun t ↦ t_f - t) (𝓝[<] t_f) (𝓝 0) := by
  have h : Tendsto (fun t ↦ t_f - t) (𝓝 t_f) (𝓝 (t_f - t_f)) :=
    tendsto_const_nhds.sub tendsto_id
  rw [sub_self] at h
  exact tendsto_nhdsWithin_of_tendsto_nhds h

/-! ### 1. Guidance Frame `G`, Direction Cosine Matrix, and Transport Theorem -/

section GuidanceFrame

/-- Right-handed cross product identities for `{x̂_G^L, ŷ_G^L, ẑ_G^L}` when `x_go > 0`. -/
theorem guidanceBasis_cross {rL : EuclideanSpace ℝ (Fin 3)} (hx : 0 < xGo rL) :
    crossProduct guidanceBasisZ.ofLp (guidanceBasisX rL).ofLp = (guidanceBasisY rL).ofLp ∧
    crossProduct (guidanceBasisX rL).ofLp (guidanceBasisY rL).ofLp = guidanceBasisZ.ofLp ∧
    crossProduct (guidanceBasisY rL).ofLp guidanceBasisZ.ofLp = (guidanceBasisX rL).ofLp := by
  have hx0 : xGo rL ≠ 0 := hx.ne'
  have hsq : xGo rL ^ 2 = rL 0 ^ 2 + rL 1 ^ 2 := xGo_sq_eq
  rw [xGo_apply] at hx0 hsq
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [crossProduct]; ring
  · ext i; fin_cases i <;> simp [crossProduct]; field_simp; linear_combination -hsq
  · ext i; fin_cases i <;> simp [crossProduct]; ring

private lemma guidanceBasis_dot_xx {rL : EuclideanSpace ℝ (Fin 3)} (hx : 0 < xGo rL) :
    -rL 0 / Real.sqrt (rL 0 ^ 2 + rL 1 ^ 2) * (-rL 0 / Real.sqrt (rL 0 ^ 2 + rL 1 ^ 2)) +
      -rL 1 / Real.sqrt (rL 0 ^ 2 + rL 1 ^ 2) * (-rL 1 / Real.sqrt (rL 0 ^ 2 + rL 1 ^ 2)) = 1 := by
  have hx0 : xGo rL ≠ 0 := hx.ne'
  have hsq : xGo rL ^ 2 = rL 0 ^ 2 + rL 1 ^ 2 := xGo_sq_eq
  rw [xGo_apply] at hx0 hsq; field_simp; exact hsq.symm

private lemma guidanceBasis_dot_yy {rL : EuclideanSpace ℝ (Fin 3)} (hx : 0 < xGo rL) :
    rL 1 / Real.sqrt (rL 0 ^ 2 + rL 1 ^ 2) * (rL 1 / Real.sqrt (rL 0 ^ 2 + rL 1 ^ 2)) +
      -rL 0 / Real.sqrt (rL 0 ^ 2 + rL 1 ^ 2) * (-rL 0 / Real.sqrt (rL 0 ^ 2 + rL 1 ^ 2)) = 1 := by
  have hx0 : xGo rL ≠ 0 := hx.ne'
  have hsq : xGo rL ^ 2 = rL 0 ^ 2 + rL 1 ^ 2 := xGo_sq_eq
  rw [xGo_apply] at hx0 hsq; field_simp; rw [add_comm]; exact hsq.symm

private lemma guidanceBasis_dot_xy (rL : EuclideanSpace ℝ (Fin 3)) :
    -rL 0 / Real.sqrt (rL 0 ^ 2 + rL 1 ^ 2) * (rL 1 / Real.sqrt (rL 0 ^ 2 + rL 1 ^ 2)) +
      -rL 1 / Real.sqrt (rL 0 ^ 2 + rL 1 ^ 2) * (-rL 0 / Real.sqrt (rL 0 ^ 2 + rL 1 ^ 2)) = 0 := by
  ring

private lemma guidanceBasis_dot_yx (rL : EuclideanSpace ℝ (Fin 3)) :
    rL 1 / Real.sqrt (rL 0 ^ 2 + rL 1 ^ 2) * (-rL 0 / Real.sqrt (rL 0 ^ 2 + rL 1 ^ 2)) +
      -rL 0 / Real.sqrt (rL 0 ^ 2 + rL 1 ^ 2) * (-rL 1 / Real.sqrt (rL 0 ^ 2 + rL 1 ^ 2)) = 0 := by
  ring

private lemma guidanceBasis_dot_eq_ite {rL : EuclideanSpace ℝ (Fin 3)} (hx : 0 < xGo rL)
    (i j : Fin 3) :
    (![guidanceBasisX rL, guidanceBasisY rL, guidanceBasisZ] i).ofLp ⬝ᵥ
      (![guidanceBasisX rL, guidanceBasisY rL, guidanceBasisZ] j).ofLp =
      if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j
  · simpa [dotProduct, Fin.sum_univ_three] using guidanceBasis_dot_xx hx
  · simpa [dotProduct, Fin.sum_univ_three] using guidanceBasis_dot_xy rL
  · simp [dotProduct, Fin.sum_univ_three]
  · simpa [dotProduct, Fin.sum_univ_three] using guidanceBasis_dot_yx rL
  · simpa [dotProduct, Fin.sum_univ_three] using guidanceBasis_dot_yy hx
  · simp [dotProduct, Fin.sum_univ_three]
  · simp [dotProduct, Fin.sum_univ_three]
  · simp [dotProduct, Fin.sum_univ_three]
  · simp [dotProduct, Fin.sum_univ_three]

/-- The guidance-frame basis vectors `{x̂_G^L, ŷ_G^L, ẑ_G^L}` form an orthonormal triad when
`x_go > 0`. -/
theorem guidanceBasis_orthonormal {rL : EuclideanSpace ℝ (Fin 3)} (hx : 0 < xGo rL) :
    Orthonormal ℝ ![guidanceBasisX rL, guidanceBasisY rL, guidanceBasisZ] := by
  rw [orthonormal_iff_ite]; intro i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simpa [eq_comm] using guidanceBasis_dot_eq_ite hx j i

/-- The direction cosine matrix `T_{G/L}` lies in `SO(3)` whenever `x_go > 0`. -/
theorem guidanceDCM_mem_specialOrthogonalGroup {rL : EuclideanSpace ℝ (Fin 3)}
    (hx : 0 < xGo rL) : guidanceDCM rL ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hx0 : xGo rL ≠ 0 := hx.ne'
  have hsq : xGo rL ^ 2 = rL 0 ^ 2 + rL 1 ^ 2 := xGo_sq_eq
  rw [xGo_apply] at hx0 hsq
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, by rw [Matrix.det_fin_three]; simp; field_simp; linear_combination -hsq⟩
  ext i j; fin_cases i <;> fin_cases j
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using guidanceBasis_dot_xx hx
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using guidanceBasis_dot_xy rL
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using guidanceBasis_dot_yx rL
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using guidanceBasis_dot_yy hx
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Round-trip transformation `T_{G/L} (T_{G/L}ᵀ w) = w` when `x_go > 0`. -/
theorem frameLToG_frameGToL {rL : EuclideanSpace ℝ (Fin 3)} (hx : 0 < xGo rL)
    (wG : EuclideanSpace ℝ (Fin 3)) : frameLToG rL (frameGToL rL wG) = wG := by
  have hmul := (guidanceDCM_mem_specialOrthogonalGroup hx).1
  rw [SetLike.mem_coe, Matrix.mem_orthogonalGroup_iff] at hmul
  ext i; rw [frameLToG_def, frameGToL_def, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

/-- Round-trip transformation `T_{G/L}ᵀ (T_{G/L} w) = w` when `x_go > 0`. -/
theorem frameGToL_frameLToG {rL : EuclideanSpace ℝ (Fin 3)} (hx : 0 < xGo rL)
    (wL : EuclideanSpace ℝ (Fin 3)) : frameGToL rL (frameLToG rL wL) = wL := by
  have hmul := (guidanceDCM_mem_specialOrthogonalGroup hx).1
  rw [SetLike.mem_coe, Matrix.mem_orthogonalGroup_iff'] at hmul
  ext i; rw [frameGToL_def, frameLToG_def, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

/-- The frame transformation `T_{G/L}` preserves Euclidean norms when `x_go > 0`. -/
theorem norm_frameLToG {rL : EuclideanSpace ℝ (Fin 3)} (hx : 0 < xGo rL)
    (wL : EuclideanSpace ℝ (Fin 3)) : ‖frameLToG rL wL‖ = ‖wL‖ := by
  have hmul := (guidanceDCM_mem_specialOrthogonalGroup hx).1
  rw [SetLike.mem_coe, Matrix.mem_orthogonalGroup_iff'] at hmul
  have hsq : ‖frameLToG rL wL‖ ^ 2 = ‖wL‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hdot : (frameLToG rL wL).ofLp ⬝ᵥ (frameLToG rL wL).ofLp = wL.ofLp ⬝ᵥ wL.ofLp := by
      rw [frameLToG_def, WithLp.ofLp_toLp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    simpa [dotProduct, Fin.sum_univ_three, sq] using hdot
  nlinarith [norm_nonneg (frameLToG rL wL), norm_nonneg wL]

/-- Gravitational acceleration is invariant under `T_{G/L}`: `g^G = [0, 0, -g]^T`. -/
@[simp]
theorem frameLToG_landerGravity (rL : EuclideanSpace ℝ (Fin 3)) (g : ℝ) :
    frameLToG rL (landerGravity g) = landerGravity g := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Position vector expressed in guidance frame `G`: `r^G = [-x_go, 0, -z_go]^T`. -/
theorem frameLToG_pos {rL : EuclideanSpace ℝ (Fin 3)} (hx : 0 < xGo rL) :
    frameLToG rL rL = WithLp.toLp 2 ![-xGo rL, 0, -zGo rL] := by
  have hx0 : xGo rL ≠ 0 := hx.ne'
  have hsq : xGo rL ^ 2 = rL 0 ^ 2 + rL 1 ^ 2 := xGo_sq_eq
  rw [xGo_apply] at hx0 hsq
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · field_simp; linear_combination hsq
  · ring

/-- Time derivative of downrange-to-go: `ẋ_go = -v_{x_G}`. -/
theorem hasDerivAt_xGo {rL vL : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hr : HasDerivAt rL (vL t) t) (hx : 0 < xGo (rL t)) :
    HasDerivAt (fun τ ↦ xGo (rL τ)) (-(frameLToG (rL t) (vL t) 0)) t := by
  have h0 := hasDerivAt_euclid_coord rL (vL t) t hr 0
  have h1 := hasDerivAt_euclid_coord rL (vL t) t hr 1
  have hsum : HasDerivAt (fun τ ↦ rL τ 0 ^ 2 + rL τ 1 ^ 2)
      (2 * rL t 0 * vL t 0 + 2 * rL t 1 * vL t 1) t := by
    convert (h0.pow 2).add (h1.pow 2) using 1; ring
  have hpos : rL t 0 ^ 2 + rL t 1 ^ 2 ≠ 0 :=
    fun h0 ↦ by have hsq := xGo_sq_eq (rL := rL t); rw [h0, sq_eq_zero_iff] at hsq; exact hx.ne' hsq
  convert hsum.sqrt hpos using 1
  · ext τ; simp [xGo_apply]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, guidanceDCM_apply, guidanceBasisX_apply]
    field_simp; ring

/-- Time derivative of negative altitude: `ż_go = -v_{z_G}`. -/
theorem hasDerivAt_zGo {rL vL : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hr : HasDerivAt rL (vL t) t) :
    HasDerivAt (fun τ ↦ zGo (rL τ)) (-(frameLToG (rL t) (vL t) 2)) t := by
  convert (hasDerivAt_euclid_coord rL (vL t) t hr 2).neg using 1
  · ext τ; simp [zGo_apply]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Rotating-frame transport derivative theorem `{}^{L}\dot{w} = {}^{G}\dot{w} +
\omega_{G/L} \times w` with `\omega_{G/L}^G = [0, 0, -v_{y_G} / x_{\mathrm{go}}]^T`. -/
theorem hasDerivAt_frameGToL {rL vL wG : ℝ → EuclideanSpace ℝ (Fin 3)}
    {wG' : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hr : HasDerivAt rL (vL t) t) (hw : HasDerivAt wG wG' t) (hx : 0 < xGo (rL t)) :
    HasDerivAt (fun τ ↦ frameGToL (rL τ) (wG τ))
      (frameGToL (rL t) (wG' + WithLp.toLp 2
        (crossProduct (guidanceAngVelG (xGo (rL t)) (frameLToG (rL t) (vL t) 1)).ofLp
          (wG t).ofLp))) t := by
  have hx0 : xGo (rL t) ≠ 0 := hx.ne'
  have hsq : xGo (rL t) ^ 2 = rL t 0 ^ 2 + rL t 1 ^ 2 := xGo_sq_eq
  rw [xGo_apply] at hx0 hsq
  have hr0 := hasDerivAt_euclid_coord rL (vL t) t hr 0
  have hr1 := hasDerivAt_euclid_coord rL (vL t) t hr 1
  have hxGo := hasDerivAt_xGo hr hx
  have hw0 := hasDerivAt_euclid_coord wG wG' t hw 0
  have hw1 := hasDerivAt_euclid_coord wG wG' t hw 1
  have hw2 := hasDerivAt_euclid_coord wG wG' t hw 2
  have hdx0 : HasDerivAt (fun τ ↦ -(rL τ 0) / xGo (rL τ))
      ((rL t 1 / xGo (rL t)) * (-(frameLToG (rL t) (vL t) 1) / xGo (rL t))) t := by
    convert (hr0.neg.div hxGo hx.ne') using 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; field_simp
    simp only [hsq]; ring
  have hdx1 : HasDerivAt (fun τ ↦ -(rL τ 1) / xGo (rL τ))
      ((-(rL t 0) / xGo (rL t)) * (-(frameLToG (rL t) (vL t) 1) / xGo (rL t))) t := by
    convert (hr1.neg.div hxGo hx.ne') using 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; field_simp
    simp only [hsq]; ring
  have hdy0 : HasDerivAt (fun τ ↦ rL τ 1 / xGo (rL τ))
      ((-(rL t 0) / xGo (rL t)) * (frameLToG (rL t) (vL t) 1 / xGo (rL t))) t := by
    convert hdx1.neg using 1
    · ext τ; simp; ring
    · ring
  have hdy1 : HasDerivAt (fun τ ↦ -(rL τ 0) / xGo (rL τ))
      ((-(rL t 1) / xGo (rL t)) * (frameLToG (rL t) (vL t) 1 / xGo (rL t))) t := by
    convert hdx0 using 1; ring
  apply hasDerivAt_euclideanSpace; intro i; fin_cases i <;> dsimp
  · rw [show (fun τ ↦ frameGToL (rL τ) (wG τ) 0) =
      fun τ ↦ (-(rL τ 0) / xGo (rL τ)) * wG τ 0 + (rL τ 1 / xGo (rL τ)) * wG τ 1 by
      ext τ; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
    convert (hdx0.mul hw0).add (hdy0.mul hw1) using 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, crossProduct]; ring
  · rw [show (fun τ ↦ frameGToL (rL τ) (wG τ) 1) =
      fun τ ↦ (-(rL τ 1) / xGo (rL τ)) * wG τ 0 + (-(rL τ 0) / xGo (rL τ)) * wG τ 1 by
      ext τ; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
    convert (hdx1.mul hw0).add (hdy1.mul hw1) using 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, crossProduct]; ring
  · rw [show (fun τ ↦ frameGToL (rL τ) (wG τ) 2) = fun τ ↦ wG τ 2 by
      ext τ; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
    convert hw2 using 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, crossProduct]

/-- Frame-`L` velocity tracking error derivative under the 3D point-mass equation of motion. -/
theorem error_hasDerivAt_of_eom {rL vL u d vdG : ℝ → EuclideanSpace ℝ (Fin 3)}
    {vdG' : EuclideanSpace ℝ (Fin 3)} {g t : ℝ} (hr : HasDerivAt rL (vL t) t)
    (hv : HasDerivAt vL (u t + landerGravity g + d t) t) (hvd : HasDerivAt vdG vdG' t)
    (hx : 0 < xGo (rL t)) :
    HasDerivAt (fun τ ↦ frameGToL (rL τ) (vdG τ) - vL τ)
      (frameGToL (rL t) (vdG' + WithLp.toLp 2
        (crossProduct (guidanceAngVelG (xGo (rL t)) (frameLToG (rL t) (vL t) 1)).ofLp
          (vdG t).ofLp)) - (u t + landerGravity g + d t)) t :=
  (hasDerivAt_frameGToL hr hvd hx).sub hv

end GuidanceFrame

/-! ### 2. Velocity Jacobian Nonsingularity and Implicit Function Theorem -/

section VelocityJacobian

/-- Cartesian form of the downrange gravity-turn residual
`(2 β sqrt(v_x² + v_z²) - v_z) v_x - (4 β² - 1) g x_go`. -/
noncomputable def gtFxResCart (β g xGo vx vz : ℝ) : ℝ :=
  (2 * β * Real.sqrt (vx ^ 2 + vz ^ 2) - vz) * vx - (4 * β ^ 2 - 1) * g * xGo

/-- Definitional rewrite for `gtFxResCart`. -/
theorem gtFxResCart_def (β g xGo vx vz : ℝ) :
    gtFxResCart β g xGo vx vz =
      (2 * β * Real.sqrt (vx ^ 2 + vz ^ 2) - vz) * vx - (4 * β ^ 2 - 1) * g * xGo := by rfl

/-- Evaluation rewrite for `gtFxResCart`. -/
@[simp]
theorem gtFxResCart_apply (β g xGo vx vz : ℝ) :
    gtFxResCart β g xGo vx vz =
      (2 * β * Real.sqrt (vx ^ 2 + vz ^ 2) - vz) * vx - (4 * β ^ 2 - 1) * g * xGo := by rfl

/-- Cartesian form of the altitude gravity-turn residual
`2 β sqrt(v_x² + v_z²) v_z - v_z² - (v_x² + v_z²) - (4 β² - 4) g z_go`. -/
noncomputable def gtFzResCart (β g zGo vx vz : ℝ) : ℝ :=
  2 * β * Real.sqrt (vx ^ 2 + vz ^ 2) * vz - vz ^ 2 - (vx ^ 2 + vz ^ 2) -
    (4 * β ^ 2 - 4) * g * zGo

/-- Definitional rewrite for `gtFzResCart`. -/
theorem gtFzResCart_def (β g zGo vx vz : ℝ) :
    gtFzResCart β g zGo vx vz =
      2 * β * Real.sqrt (vx ^ 2 + vz ^ 2) * vz - vz ^ 2 - (vx ^ 2 + vz ^ 2) -
        (4 * β ^ 2 - 4) * g * zGo := by rfl

/-- Evaluation rewrite for `gtFzResCart`. -/
@[simp]
theorem gtFzResCart_apply (β g zGo vx vz : ℝ) :
    gtFzResCart β g zGo vx vz =
      2 * β * Real.sqrt (vx ^ 2 + vz ^ 2) * vz - vz ^ 2 - (vx ^ 2 + vz ^ 2) -
        (4 * β ^ 2 - 4) * g * zGo := by rfl

/-- Equivalence between `gtFxResCart`/`gtFzResCart` and `gtFxRes`/`gtFzRes` in polar velocity
coordinates `(v_x*, v_z*) = (v* cos γ*, v* sin γ*)` with `0 ≤ v*`. -/
theorem gtResCart_eq_gtRes {β g xGo zGo v γ : ℝ} (hv : 0 ≤ v) :
    gtFxResCart β g xGo (v * Real.cos γ) (v * Real.sin γ) = gtFxRes β g v γ xGo ∧
    gtFzResCart β g zGo (v * Real.cos γ) (v * Real.sin γ) = gtFzRes β g v γ zGo := by
  have h1 := polar_sq_eq v γ; have hsq := polar_sqrt_eq hv γ
  constructor
  · simp only [gtFxResCart_apply, gtFxRes_apply]; rw [hsq]; ring
  · simp only [gtFzResCart_apply, gtFzRes_apply]; rw [hsq, h1]; ring

/-- Exact sum-of-squares formula for the `2 × 2` velocity-Jacobian minor determinant
`6 (β v* - v_z*)² + 2 v*² (β² - 1)`. -/
theorem gtJacVelDet_eq (β : ℝ) {vx vz : ℝ} (hv : (vx, vz) ≠ (0, 0)) :
    gtJacVelDet β vx vz =
      6 * (β * Real.sqrt (vx ^ 2 + vz ^ 2) - vz) ^ 2 + 2 * (vx ^ 2 + vz ^ 2) * (β ^ 2 - 1) := by
  have hv0 : Real.sqrt (vx ^ 2 + vz ^ 2) ≠ 0 := (speed_pos_of_ne hv).ne'
  have hv2 : Real.sqrt (vx ^ 2 + vz ^ 2) ^ 2 = vx ^ 2 + vz ^ 2 := speed_sq_eq vx vz
  have hv3 : Real.sqrt (vx ^ 2 + vz ^ 2) ^ 3 =
      (vx ^ 2 + vz ^ 2) * Real.sqrt (vx ^ 2 + vz ^ 2) := by rw [pow_succ, hv2]
  have hv4 : Real.sqrt (vx ^ 2 + vz ^ 2) ^ 4 = (vx ^ 2 + vz ^ 2) ^ 2 := by
    calc Real.sqrt (vx ^ 2 + vz ^ 2) ^ 4 = (Real.sqrt (vx ^ 2 + vz ^ 2) ^ 2) ^ 2 := by ring
      _ = (vx ^ 2 + vz ^ 2) ^ 2 := by rw [hv2]
  simp [gtJacVelDet_apply, gtJacVel_apply]; field_simp; ring_nf; simp only [hv2, hv3, hv4]; ring

/-- Strict positivity of the velocity-Jacobian minor determinant when `β > 1` and
`(v_x*, v_z*) ≠ (0, 0)`. -/
theorem gtJacVelDet_pos {β vx vz : ℝ} (hβ : 1 < β) (hv : (vx, vz) ≠ (0, 0)) :
    0 < gtJacVelDet β vx vz := by
  rw [gtJacVelDet_eq β hv]
  have hvpos : 0 < vx ^ 2 + vz ^ 2 := Real.sqrt_pos.mp (speed_pos_of_ne hv)
  have h1 : 0 ≤ 6 * (β * Real.sqrt (vx ^ 2 + vz ^ 2) - vz) ^ 2 := by positivity
  have hβ2 : 0 < β ^ 2 - 1 := by nlinarith
  nlinarith

/-- Right pseudoinverse identity `F_{v_d} F_{v_d}^\dagger = \mathrm{diag}(1, 0, 1)`. -/
theorem gtJacVel_mul_gtJacVelInv_xz {β vx vz : ℝ} (hβ : 1 < β) (hv : (vx, vz) ≠ (0, 0)) :
    gtJacVel β vx vz * gtJacVelInv β vx vz = Matrix.diagonal ![1, 0, 1] := by
  have hdet : gtJacVelDet β vx vz ≠ 0 := (gtJacVelDet_pos hβ hv).ne'
  have hj01 : gtJacVel β vx vz 0 1 = 0 := by simp [gtJacVel_apply]
  have hj21 : gtJacVel β vx vz 2 1 = 0 := by simp [gtJacVel_apply]
  have hj1 : ∀ k, gtJacVel β vx vz 1 k = 0 := fun k ↦ by fin_cases k <;> simp [gtJacVel_apply]
  simp only [gtJacVelDet_apply] at hdet
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, hj01, hj21, hj1, -gtJacVel_apply]
  all_goals field_simp [hdet]; ring

/-- Left pseudoinverse identity `F_{v_d}^\dagger F_{v_d} = \mathrm{diag}(1, 0, 1)`. -/
theorem gtJacVelInv_mul_gtJacVel_xz {β vx vz : ℝ} (hβ : 1 < β) (hv : (vx, vz) ≠ (0, 0)) :
    gtJacVelInv β vx vz * gtJacVel β vx vz = Matrix.diagonal ![1, 0, 1] := by
  have hdet : gtJacVelDet β vx vz ≠ 0 := (gtJacVelDet_pos hβ hv).ne'
  have hj01 : gtJacVel β vx vz 0 1 = 0 := by simp [gtJacVel_apply]
  have hj21 : gtJacVel β vx vz 2 1 = 0 := by simp [gtJacVel_apply]
  have hj1 : ∀ k, gtJacVel β vx vz 1 k = 0 := fun k ↦ by fin_cases k <;> simp [gtJacVel_apply]
  simp only [gtJacVelDet_apply] at hdet
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, hj01, hj21, hj1, -gtJacVel_apply]
  all_goals field_simp [hdet]; ring

private lemma hasStrictFDerivAt_gtRes {β g xGo₀ zGo₀ vx₀ vz₀ : ℝ} (hv : (vx₀, vz₀) ≠ (0, 0)) :
    let posMap : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
      ((-(4 * β ^ 2 - 1) * g) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((-(4 * β ^ 2 - 4) * g) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    let j := gtJacVel β vx₀ vz₀
    let velMap : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
      (j 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + j 0 2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (j 2 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + j 2 2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
    HasStrictFDerivAt (fun u : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (gtFxResCart β g u.1.1 u.2.1 u.2.2, gtFzResCart β g u.1.2 u.2.1 u.2.2))
      (posMap.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) +
        velMap.comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)))
      ((xGo₀, zGo₀), (vx₀, vz₀)) := by
  intro posMap j velMap
  let u₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((xGo₀, zGo₀), (vx₀, vz₀))
  let dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  let dz := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  let dvx := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  let dvz := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  have hv0 : Real.sqrt (vx₀ ^ 2 + vz₀ ^ 2) ≠ 0 := (speed_pos_of_ne hv).ne'
  have hv2ne : vx₀ ^ 2 + vz₀ ^ 2 ≠ 0 := (Real.sqrt_ne_zero (by positivity)).mp hv0
  have hv2 : Real.sqrt (vx₀ ^ 2 + vz₀ ^ 2) ^ 2 = vx₀ ^ 2 + vz₀ ^ 2 := speed_sq_eq vx₀ vz₀
  have hfvx : HasStrictFDerivAt (fun u : (ℝ × ℝ) × (ℝ × ℝ) ↦ u.2.1) dvx u₀ :=
    hasStrictFDerivAt_snd.fst
  have hfvz : HasStrictFDerivAt (fun u : (ℝ × ℝ) × (ℝ × ℝ) ↦ u.2.2) dvz u₀ :=
    hasStrictFDerivAt_snd.snd
  have hfsq : HasStrictFDerivAt (fun u : (ℝ × ℝ) × (ℝ × ℝ) ↦ u.2.1 ^ 2 + u.2.2 ^ 2)
      ((2 * vx₀) • dvx + (2 * vz₀) • dvz) u₀ := by
    convert (hfvx.pow 2).add (hfvz.pow 2) using 1; simp [u₀, pow_one, mul_smul]
  have hfr := hfsq.sqrt hv2ne
  have hFx : HasStrictFDerivAt (fun u : (ℝ × ℝ) × (ℝ × ℝ) ↦ gtFxResCart β g u.1.1 u.2.1 u.2.2)
      ((-(4 * β ^ 2 - 1) * g) • dx + (j 0 0 • dvx + j 0 2 • dvz)) u₀ := by
    refine (((hfr.const_mul (2 * β)).sub hfvz).mul hfvx).sub
      (hasStrictFDerivAt_fst.fst.const_mul ((4 * β ^ 2 - 1) * g)) |>.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨⟨x, z⟩, ⟨vx, vz⟩⟩ ↦ ?_
    simp [u₀, j, dx, dvx, dvz, gtJacVel_apply]; field_simp; ring_nf
  have hFz : HasStrictFDerivAt (fun u : (ℝ × ℝ) × (ℝ × ℝ) ↦ gtFzResCart β g u.1.2 u.2.1 u.2.2)
      ((-(4 * β ^ 2 - 4) * g) • dz + (j 2 0 • dvx + j 2 2 • dvz)) u₀ := by
    refine ((((hfr.const_mul (2 * β)).mul hfvz).sub (hfvz.pow 2)).sub hfsq).sub
      (hasStrictFDerivAt_fst.snd.const_mul ((4 * β ^ 2 - 4) * g)) |>.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨⟨x, z⟩, ⟨vx, vz⟩⟩ ↦ ?_
    simp [u₀, j, dz, dvx, dvz, gtJacVel_apply]; field_simp; simp only [hv2]; ring
  convert hFx.prodMk hFz using 1
  refine ContinuousLinearMap.ext fun ⟨⟨x, z⟩, ⟨vx, vz⟩⟩ ↦ Prod.ext ?_ ?_ <;>
    simp [posMap, velMap, dx, dz, dvx, dvz]

/-- Local implicit-function theorem for `(v_x*, v_z*) = (p_x, p_z)(x_go, z_go)` whenever
`β > 1` and `(v_x*, v_z*) ≠ (0, 0)`. -/
theorem exists_local_implicit_vel_of_gtJacVelDet_pos
    {β g xGo₀ zGo₀ vx₀ vz₀ : ℝ} (hβ : 1 < β) (hv : (vx₀, vz₀) ≠ (0, 0))
    (hfx₀ : gtFxResCart β g xGo₀ vx₀ vz₀ = 0) (hfz₀ : gtFzResCart β g zGo₀ vx₀ vz₀ = 0) :
    ∃ px pz : ℝ → ℝ → ℝ, px xGo₀ zGo₀ = vx₀ ∧ pz xGo₀ zGo₀ = vz₀ ∧
      (∀ᶠ q : ℝ × ℝ in 𝓝 (xGo₀, zGo₀),
        gtFxResCart β g q.1 (px q.1 q.2) (pz q.1 q.2) = 0 ∧
        gtFzResCart β g q.2 (px q.1 q.2) (pz q.1 q.2) = 0) ∧
      (∀ᶠ u : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 ((xGo₀, zGo₀), (vx₀, vz₀)),
        (gtFxResCart β g u.1.1 u.2.1 u.2.2 = 0 ∧ gtFzResCart β g u.1.2 u.2.1 u.2.2 = 0) ↔
          px u.1.1 u.1.2 = u.2.1 ∧ pz u.1.1 u.1.2 = u.2.2) ∧
      let jInv := gtJacVelInv β vx₀ vz₀; let jPos := gtJacPos β g
      let lin : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
        (-(jInv 0 0 * jPos 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         -(jInv 0 2 * jPos 2 2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (-(jInv 2 0 * jPos 0 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         -(jInv 2 2 * jPos 2 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      HasStrictFDerivAt (fun q : ℝ × ℝ ↦ (px q.1 q.2, pz q.1 q.2)) lin (xGo₀, zGo₀) := by
  let posMap : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    ((-(4 * β ^ 2 - 1) * g) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((-(4 * β ^ 2 - 4) * g) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let j := gtJacVel β vx₀ vz₀
  let velMap : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    (j 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + j 0 2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (j 2 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + j 2 2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let f' : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ × ℝ :=
    posMap.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) +
      velMap.comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  have dfu := hasStrictFDerivAt_gtRes (β := β) (g := g) (xGo₀ := xGo₀) (zGo₀ := zGo₀) hv
  let jInv := gtJacVelInv β vx₀ vz₀
  let velInv : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    (jInv 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + jInv 0 2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (jInv 2 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + jInv 2 2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hmul₁ := gtJacVel_mul_gtJacVelInv_xz hβ hv
  have hmul₂ := gtJacVelInv_mul_gtJacVel_xz hβ hv
  have hclm_comp : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ,
      A 0 1 = 0 → A 2 1 = 0 → (A * B) 0 0 = 1 → (A * B) 0 2 = 0 →
      (A * B) 2 0 = 0 → (A * B) 2 2 = 1 →
      ((A 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + A 0 2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (A 2 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + A 2 2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) ∘L
      ((B 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + B 0 2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (B 2 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + B 2 2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    intro A B h01 h21 h00 h02 h20 h22
    simp only [Matrix.mul_apply, Fin.sum_univ_three, h01, h21, zero_mul,
      add_zero] at h00 h02 h20 h22
    refine ContinuousLinearMap.ext fun ⟨r₁, r₂⟩ ↦ Prod.ext ?_ ?_ <;>
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
        smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.id_apply, smul_eq_mul]
    · linear_combination r₁ * h00 + r₂ * h02
    · linear_combination r₁ * h20 + r₂ * h22
  have hcomp₁ : velMap ∘L velInv = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    hclm_comp j jInv (by simp [j, gtJacVel_apply]) (by simp [j, gtJacVel_apply])
      (congrFun (congrFun hmul₁ 0) 0) (congrFun (congrFun hmul₁ 0) 2)
      (congrFun (congrFun hmul₁ 2) 0) (congrFun (congrFun hmul₁ 2) 2)
  have hcomp₂ : velInv ∘L velMap = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    hclm_comp jInv j (by simp [jInv, gtJacVelInv_apply]) (by simp [jInv, gtJacVelInv_apply])
      (congrFun (congrFun hmul₂ 0) 0) (congrFun (congrFun hmul₂ 0) 2)
      (congrFun (congrFun hmul₂ 2) 0) (congrFun (congrFun hmul₂ 2) 2)
  have hfr : f' ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ) = velMap :=
    ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext (by simp [f']) (by simp [f'])
  have hfl : f' ∘L ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ) = posMap :=
    ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext (by simp [f']) (by simp [f'])
  have if₂ : (f' ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)).IsInvertible := by
    rw [hfr]; exact ContinuousLinearMap.IsInvertible.of_inverse hcomp₁ hcomp₂
  let p := dfu.implicitFunctionOfProdDomain if₂
  have hself : p (xGo₀, zGo₀) = (vx₀, vz₀) :=
    ((dfu.eventually_apply_eq_iff_implicitFunctionOfProdDomain if₂).self_of_nhds).mp rfl
  refine ⟨fun x z ↦ (p (x, z)).1, fun x z ↦ (p (x, z)).2,
    congrArg Prod.fst hself, congrArg Prod.snd hself, ?_, ?_, ?_⟩
  · filter_upwards [dfu.eventually_apply_implicitFunctionOfProdDomain if₂] with q hq
    rw [hfx₀, hfz₀] at hq; exact Prod.ext_iff.mp hq
  · filter_upwards [dfu.eventually_apply_eq_iff_implicitFunctionOfProdDomain if₂] with u hu
    rw [hfx₀, hfz₀] at hu; simpa only [Prod.ext_iff] using hu
  · have hderiv := dfu.hasStrictFDerivAt_implicitFunctionOfProdDomain if₂
    rw [show (f' ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)).inverse = velInv by
      rw [hfr]; exact ContinuousLinearMap.inverse_eq hcomp₁ hcomp₂, hfl] at hderiv
    convert hderiv using 2
    refine ContinuousLinearMap.ext fun ⟨dx, dz⟩ ↦ Prod.ext ?_ ?_ <;>
      simp [velInv, posMap, jInv, gtJacPos_apply] <;> ring

/-- Chain rule for `{}^G\dot{v}_d^G` along a reference gravity-turn trajectory:
`v̇_d^G = F_{v_d}^\dagger F_{r_{\mathrm{go}}} v^G - F_{v_d}^\dagger F_\beta \dot{\beta}`. -/
theorem hasDerivAt_desiredVelG_of_gtRes {β : ℝ → ℝ} {rL vL : ℝ → EuclideanSpace ℝ (Fin 3)}
    {vx vz : ℝ → ℝ} {β' vx' vz' g t : ℝ} (hβ : HasDerivAt β β' t)
    (hr : HasDerivAt rL (vL t) t) (hvx : HasDerivAt vx vx' t) (hvz : HasDerivAt vz vz' t)
    (hβgt : 1 < β t) (hx : 0 < xGo (rL t)) (hv : (vx t, vz t) ≠ (0, 0))
    (hres : ∀ᶠ τ in 𝓝 t, gtFxResCart (β τ) g (xGo (rL τ)) (vx τ) (vz τ) = 0 ∧
      gtFzResCart (β τ) g (zGo (rL τ)) (vx τ) (vz τ) = 0) :
    WithLp.toLp 2 ![vx', 0, vz'] =
      WithLp.toLp 2 (gtJacVelInv (β t) (vx t) (vz t) *ᵥ
        (gtJacPos (β t) g *ᵥ (frameLToG (rL t) (vL t)).ofLp)) -
      β' • WithLp.toLp 2 (gtJacVelInv (β t) (vx t) (vz t) *ᵥ
        (gtJacBeta (β t) g (xGo (rL t)) (zGo (rL t)) (vx t) (vz t)).ofLp) := by
  have hv0 : Real.sqrt (vx t ^ 2 + vz t ^ 2) ≠ 0 := (speed_pos_of_ne hv).ne'
  have hv2ne : vx t ^ 2 + vz t ^ 2 ≠ 0 := (Real.sqrt_ne_zero (by positivity)).mp hv0
  have hv2 : Real.sqrt (vx t ^ 2 + vz t ^ 2) ^ 2 = vx t ^ 2 + vz t ^ 2 := speed_sq_eq (vx t) (vz t)
  have hv_d : HasDerivAt (fun τ ↦ Real.sqrt (vx τ ^ 2 + vz τ ^ 2))
      ((vx t * vx' + vz t * vz') / Real.sqrt (vx t ^ 2 + vz t ^ 2)) t := by
    convert ((hvx.pow 2).add (hvz.pow 2)).sqrt hv2ne using 1
    simp only [Pi.add_apply, Pi.pow_apply]; field_simp [hv0]; ring
  have hfx_d := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (hres.mono fun _ h ↦ h.1)
  have hfz_d := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (hres.mono fun _ h ↦ h.2)
  have heq0 := hfx_d.unique ((((hβ.const_mul 2).mul hv_d).sub hvz).mul hvx |>.sub
    (((((hβ.pow 2).const_mul 4).sub_const 1).mul_const g).mul (hasDerivAt_xGo hr hx)))
  have heq2 := hfz_d.unique ((((((hβ.const_mul 2).mul hv_d).mul hvz).sub (hvz.pow 2)).sub
    ((hvx.pow 2).add (hvz.pow 2))).sub
    (((((hβ.pow 2).const_mul 4).sub_const 4).mul_const g).mul (hasDerivAt_zGo hr)))
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Nat.add_one_sub_one,
    pow_one, Nat.cast_ofNat, xGo_apply, zGo_apply] at heq0 heq2
  field_simp [hv0] at heq0 heq2
  ring_nf at heq0 heq2
  simp only [hv2] at heq0 heq2
  have hjac : gtJacVel (β t) (vx t) (vz t) *ᵥ ![vx', 0, vz'] =
      gtJacPos (β t) g *ᵥ (frameLToG (rL t) (vL t)).ofLp -
        β' • (gtJacBeta (β t) g (xGo (rL t)) (zGo (rL t)) (vx t) (vz t)).ofLp := by
    ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gtJacVel_apply, gtJacPos_apply,
        -frameLToG_apply]
      field_simp [hv0]; ring_nf; simp only [hv2]; linear_combination -heq0
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gtJacVel_apply, gtJacPos_apply,
        -frameLToG_apply]
      field_simp [hv0]; ring_nf; simp only [hv2]; linear_combination -heq2
  have hmul := congrArg (gtJacVelInv (β t) (vx t) (vz t) *ᵥ ·) hjac
  rw [Matrix.mulVec_mulVec, gtJacVelInv_mul_gtJacVel_xz hβgt hv, Matrix.mulVec_sub,
    Matrix.mulVec_smul] at hmul
  ext i; fin_cases i
  · simpa [Matrix.mulVec_diagonal] using congrFun hmul 0
  · simpa [Matrix.mulVec_diagonal, gtJacVelInv_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] using congrFun hmul 1
  · simpa [Matrix.mulVec_diagonal] using congrFun hmul 2

end VelocityJacobian

/-! ### 3. Appendix Equivalence for the Velocity Tracking Control Law -/

section AppendixEquivalence

/-- Coriolis term equivalence `ω_{G/L}^G × v_d^G = Ω e^G`. -/
theorem cross_guidanceAngVelG_desiredVelG (xGo vx vz : ℝ) (vG : EuclideanSpace ℝ (Fin 3)) :
    crossProduct (guidanceAngVelG xGo (vG 1)).ofLp
      (WithLp.toLp 2 ![vx, 0, vz] : EuclideanSpace ℝ (Fin 3)).ofLp =
      feedforwardOmega vx xGo *ᵥ
        ((WithLp.toLp 2 ![vx, 0, vz] : EuclideanSpace ℝ (Fin 3)) - vG).ofLp := by
  ext i; fin_cases i
  · simp [crossProduct, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [crossProduct, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · simp [crossProduct, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Gravity-turn identity `F_{v_d} (-β g v_d^G / v_d + g^G) = F_{r_{\mathrm{go}}} v_d^G`
whenever `(v_x*, v_z*) ≠ (0, 0)`. -/
theorem gtJacVel_mulVec_gtAccel (β g : ℝ) {vx vz : ℝ} (hv : (vx, vz) ≠ (0, 0)) :
    let vdG : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![vx, 0, vz]
    gtJacVel β vx vz *ᵥ
      ((-(β * g / Real.sqrt (vx ^ 2 + vz ^ 2))) • vdG + landerGravity g).ofLp =
      gtJacPos β g *ᵥ vdG.ofLp := by
  have hv0 : Real.sqrt (vx ^ 2 + vz ^ 2) ≠ 0 := (speed_pos_of_ne hv).ne'
  have hv2 : Real.sqrt (vx ^ 2 + vz ^ 2) ^ 2 = vx ^ 2 + vz ^ 2 := speed_sq_eq vx vz
  have hv3 : Real.sqrt (vx ^ 2 + vz ^ 2) ^ 3 =
      (vx ^ 2 + vz ^ 2) * Real.sqrt (vx ^ 2 + vz ^ 2) := by rw [pow_succ, hv2]
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gtJacVel_apply, gtJacPos_apply]
    field_simp; ring_nf; simp only [hv2]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, gtJacVel_apply, gtJacPos_apply]
    field_simp; ring_nf; simp only [hv2, hv3]; ring

/-- Decomposed form equivalence `trackingAccelG = trackingAccelGDecomp` when `β > 1` and
`(v_x*, v_z*) ≠ (0, 0)`. -/
theorem trackingAccelG_eq_decomp {β : ℝ} (βDot g k tHat xGo zGo : ℝ) {vx vz : ℝ}
    (hβ : 1 < β) (hv : (vx, vz) ≠ (0, 0)) (vG : EuclideanSpace ℝ (Fin 3)) :
    trackingAccelG β βDot g k tHat xGo zGo vx vz vG =
      trackingAccelGDecomp β βDot g k tHat xGo zGo vx vz vG := by
  let vdG : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![vx, 0, vz]
  let aGt : EuclideanSpace ℝ (Fin 3) :=
    (-(β * g / Real.sqrt (vx ^ 2 + vz ^ 2))) • vdG + landerGravity g
  have h1 := congrArg (gtJacVelInv β vx vz *ᵥ ·) (gtJacVel_mulVec_gtAccel β g hv)
  rw [Matrix.mulVec_mulVec, gtJacVelInv_mul_gtJacVel_xz hβ hv] at h1
  have hdiag : Matrix.diagonal ![1, 0, 1] *ᵥ aGt.ofLp = aGt.ofLp := by
    dsimp [aGt, vdG]; rw [landerGravity_def]; ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
  rw [hdiag] at h1
  have hsplit : gtJacPos β g *ᵥ vdG.ofLp =
      gtJacPos β g *ᵥ vG.ofLp + gtJacPos β g *ᵥ (vdG - vG).ofLp := by
    rw [← Matrix.mulVec_add]; congr 1; ext i; simp
  rw [hsplit, Matrix.mulVec_add] at h1
  have hcor := cross_guidanceAngVelG_desiredVelG xGo vx vz vG
  ext i
  have hi1 := congrFun h1 i; have hicor := congrFun hcor i
  simp only [trackingAccelG_apply, trackingAccelGDecomp_apply, PiLp.add_apply, PiLp.sub_apply,
    PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [aGt, vdG, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hi1
  linarith

end AppendixEquivalence


end Papers.arxiv_2409_01465
