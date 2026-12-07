module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slavomír Hanzely, Farshed Abdukhakimov,
   Martin Takáč, "Newton Method Revisited: Global Convergence Rates up to $\mathcal
   {O}\left(k^{-3} \right)$ for Stepsize Schedules and Linesearch Procedures", arXiv:2405.18926
   (v2), https://arxiv.org/abs/2405.18926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.QuadraticModel

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local Hessian Norms, Newton Direction, and Auxiliary Inequalities

Foundational operator norms, local Hessian geometry, Newton step identities, sublevel-set
diameter bounds, and real power inequalities for stepsized and higher-order regularized Newton
methods on `EuclideanSpace ℝ (Fin d)` (`UN.tex`).

## Main declarations

- **Symmetric positive-definite operators and induced norms**:
  - `Papers.arxiv_2405_18926.IsPosDefCLM`, `Papers.arxiv_2405_18926.isPosDefCLM_def`,
    `Papers.arxiv_2405_18926.isPosDefCLM_iff`,
    `Papers.arxiv_2405_18926.IsPosDefCLM.isSymmetric`,
    `Papers.arxiv_2405_18926.IsPosDefCLM.inner_pos`,
    `Papers.arxiv_2405_18926.IsPosDefCLM.inner_nonneg`,
    `Papers.arxiv_2405_18926.IsPosDefCLM.inner_eq_zero_iff`,
    `Papers.arxiv_2405_18926.IsPosDefCLM.injective`,
    `Papers.arxiv_2405_18926.IsPosDefCLM.bijective`,
    `Papers.arxiv_2405_18926.isPosDefCLM_id`.
  - `Papers.arxiv_2405_18926.invCLM`, `Papers.arxiv_2405_18926.invCLM_def`,
    `Papers.arxiv_2405_18926.IsPosDefCLM.apply_invCLM`,
    `Papers.arxiv_2405_18926.IsPosDefCLM.invCLM_apply`,
    `Papers.arxiv_2405_18926.IsPosDefCLM.isPosDefCLM_invCLM`,
    `Papers.arxiv_2405_18926.IsPosDefCLM.invCLM_invCLM`,
    `Papers.arxiv_2405_18926.invCLM_id`.
  - `Papers.arxiv_2405_18926.opNormCLM`, `Papers.arxiv_2405_18926.dualOpNormCLM`,
    `Papers.arxiv_2405_18926.opNormCLM_def`,
    `Papers.arxiv_2405_18926.dualOpNormCLM_def`,
    `Papers.arxiv_2405_18926.IsPosDefCLM.opNormCLM_sq`,
    `Papers.arxiv_2405_18926.IsPosDefCLM.dualOpNormCLM_sq`,
    `Papers.arxiv_2405_18926.IsPosDefCLM.abs_inner_le_dualOpNormCLM_mul_opNormCLM`,
    `Papers.arxiv_2405_18926.IsPosDefCLM.inner_le_dualOpNormCLM_mul_opNormCLM`,
    `Papers.arxiv_2405_18926.IsPosDefCLM.abs_inner_invCLM_le`,
    `Papers.arxiv_2405_18926.IsPosDefCLM.opNormCLM_add_le`,
    `Papers.arxiv_2405_18926.IsPosDefCLM.opNormCLM_sub_le`,
    `Papers.arxiv_2405_18926.IsPosDefCLM.dualOpNormCLM_add_le`,
    `Papers.arxiv_2405_18926.IsPosDefCLM.dualOpNormCLM_sub_le`,
    `Papers.arxiv_2405_18926.IsPosDefCLM.dualOpNormCLM_sub_sq`,
    `Papers.arxiv_2405_18926.IsPosDefCLM.dualOpNormCLM_le_iff_forall_inner_le`.
- **Regular convex objectives, local Hessian norms, and Newton direction**:
  - `Papers.arxiv_2405_18926.HasPosDefHessian`,
    `Papers.arxiv_2405_18926.hasPosDefHessian_def`,
    `Papers.arxiv_2405_18926.hasPosDefHessian_iff`,
    `Papers.arxiv_2405_18926.HasPosDefHessian.strictConvexOn`,
    `Papers.arxiv_2405_18926.hasPosDefHessian_iff_injective_gradHessian`.
  - `Papers.arxiv_2405_18926.localNorm`, `Papers.arxiv_2405_18926.localDualNorm`,
    `Papers.arxiv_2405_18926.newtonDir`, `Papers.arxiv_2405_18926.secondOrderTaylor`,
    `Papers.arxiv_2405_18926.HasPosDefHessian.localNorm_pos_iff`,
    `Papers.arxiv_2405_18926.HasPosDefHessian.localDualNorm_pos_iff`,
    `Papers.arxiv_2405_18926.HasPosDefHessian.inner_le_localDualNorm_mul_localNorm`,
    `Papers.arxiv_2405_18926.HasPosDefHessian.abs_inner_invCLM_le`,
    `Papers.arxiv_2405_18926.HasPosDefHessian.secondOrderTaylor_eq_quadraticModel`,
    `Papers.arxiv_2405_18926.localNorm_dampedNewton_sub`,
    `Papers.arxiv_2405_18926.HasPosDefHessian.sub_le_inner_gradient`,
    `Papers.arxiv_2405_18926.HasPosDefHessian.dampedNewton_decrease_ge_inner`.
- **Initial sublevel set, local-norm diameter, and Hessian-change assumption**:
  - `Papers.arxiv_2405_18926.initialLevelSet`,
    `Papers.arxiv_2405_18926.localLevelDiamSet`,
    `Papers.arxiv_2405_18926.levelSetDiam`,
    `Papers.arxiv_2405_18926.HasBoundedLevelSet`,
    `Papers.arxiv_2405_18926.HasBoundedLevelSet.nonneg`,
    `Papers.arxiv_2405_18926.HasBoundedLevelSet.localNorm_sub_le`,
    `Papers.arxiv_2405_18926.hasBoundedLevelSet_levelSetDiam`,
    `Papers.arxiv_2405_18926.HasPosDefHessian.sub_min_le_diam_mul_localDualNorm`.
  - `Papers.arxiv_2405_18926.HasBoundedHessianChange`,
    `Papers.arxiv_2405_18926.HasBoundedHessianChange.sqrt_mul_localDualNorm_le`,
    `Papers.arxiv_2405_18926.HasBoundedHessianChange.le_div_localDualNorm_sq`.
- **Polynomial weighted AM-GM and stepsize reparametrization lemmas**:
  - `Papers.arxiv_2405_18926.sum_rpow_le_const_add_rpow`.
  - `Papers.arxiv_2405_18926.theta_ge_mul_stepsize_rpow`,
    `Papers.arxiv_2405_18926.localDualNorm_theta_ge_mul_stepsize_rpow`.
- **Sanity witness**:
  - `Papers.arxiv_2405_18926.hasPosDefHessian_half_norm_sq`.

## Source correspondence

- `UN.tex`:
  - Section 1.2 (`\label{eq:objective}`, lines 88–105): `IsPosDefCLM`, `invCLM`, `opNormCLM`,
    `dualOpNormCLM`, `HasPosDefHessian`, `hasPosDefHessian_iff_injective_gradHessian`,
    `localNorm`, `localDualNorm`, `newtonDir`.
  - Section 1.3 (`\label{eq:newton_stepsize}`, lines 107–147):
    `secondOrderTaylor`, `localNorm_dampedNewton_sub`.
  - Section 1.4 (`\label{le:polynomial_ag}`, lines 209–219 and 1447–1454):
    `sum_rpow_le_const_add_rpow`.
  - Section 3.2 (`\label{eq:preholder}`, lines 394–400):
    `HasPosDefHessian.sub_le_inner_gradient`,
    `HasPosDefHessian.dampedNewton_decrease_ge_inner`.
  - Section 3.3 (`\label{le:alunk_alpha}`, lines 434–438 and 1697–1717):
    `theta_ge_mul_stepsize_rpow`, `localDualNorm_theta_ge_mul_stepsize_rpow`.
  - Section 4 (`\label{def:cbound}`, lines 478–491): `initialLevelSet`, `localLevelDiamSet`,
    `levelSetDiam`, `HasBoundedLevelSet`, `HasPosDefHessian.sub_min_le_diam_mul_localDualNorm`,
    `HasBoundedHessianChange`.

## Formalization notes

None.
-/

public section

open Optimization Set
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2405_18926

/-! ### Symmetric positive-definite operators and induced norms -/

section PosDefCLMDefs

variable {d : ℕ} (H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))

/-- A continuous linear operator `H` on `EuclideanSpace ℝ (Fin d)` is symmetric positive
definite if it is symmetric with respect to the Euclidean inner product and `0 < ⟪H v, v⟫_ℝ`
for every nonzero vector `v`. -/
def IsPosDefCLM : Prop :=
  H.IsSymmetric ∧ ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 < ⟪H v, v⟫_ℝ

lemma isPosDefCLM_def :
    IsPosDefCLM H = (H.IsSymmetric ∧ ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 < ⟪H v, v⟫_ℝ) := by
  unfold IsPosDefCLM; rfl

/-- Totalized continuous linear inverse of `H` on `EuclideanSpace ℝ (Fin d)`: returns the
inverse continuous linear map when `H` is bijective, and `0` otherwise. -/
noncomputable def invCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : Function.Bijective H then
    (ContinuousLinearEquiv.ofBijective H
      (LinearMap.ker_eq_bot.mpr h.1)
      (LinearMap.range_eq_top.mpr h.2)).symm.toContinuousLinearMap
  else 0

lemma invCLM_def :
    invCLM H = by
      classical
      exact if h : Function.Bijective H then
        (ContinuousLinearEquiv.ofBijective H
          (LinearMap.ker_eq_bot.mpr h.1)
          (LinearMap.range_eq_top.mpr h.2)).symm.toContinuousLinearMap
      else 0 := by
  unfold invCLM; rfl

/-- Operator-weighted Euclidean norm `‖v‖_H = √⟪H v, v⟫_ℝ` induced by `H`. -/
noncomputable def opNormCLM (v : EuclideanSpace ℝ (Fin d)) : ℝ := Real.sqrt ⟪H v, v⟫_ℝ

/-- Dual operator-weighted Euclidean norm `‖g‖_H^* = √⟪g, H⁻¹ g⟫_ℝ` induced by `H`. -/
noncomputable def dualOpNormCLM (g : EuclideanSpace ℝ (Fin d)) : ℝ := Real.sqrt ⟪g, invCLM H g⟫_ℝ

lemma opNormCLM_def (v : EuclideanSpace ℝ (Fin d)) : opNormCLM H v = Real.sqrt ⟪H v, v⟫_ℝ := by
  unfold opNormCLM; rfl

lemma dualOpNormCLM_def (g : EuclideanSpace ℝ (Fin d)) :
    dualOpNormCLM H g = Real.sqrt ⟪g, invCLM H g⟫_ℝ := by
  unfold dualOpNormCLM; rfl

private lemma dualOpNormCLM_eq_opNormCLM_invCLM (g : EuclideanSpace ℝ (Fin d)) :
    dualOpNormCLM H g = opNormCLM (invCLM H) g := by
  rw [dualOpNormCLM_def, opNormCLM_def, real_inner_comm]

@[simp, grind =] lemma opNormCLM_zero : opNormCLM H 0 = 0 := by simp [opNormCLM]
@[simp, grind =] lemma dualOpNormCLM_zero : dualOpNormCLM H 0 = 0 := by simp [dualOpNormCLM]

@[simp] lemma opNormCLM_neg (v : EuclideanSpace ℝ (Fin d)) :
    opNormCLM H (-v) = opNormCLM H v := by simp [opNormCLM]

@[simp] lemma dualOpNormCLM_neg (g : EuclideanSpace ℝ (Fin d)) :
    dualOpNormCLM H (-g) = dualOpNormCLM H g := by simp [dualOpNormCLM]

/-- `opNormCLM H v` is unconditionally nonnegative. -/
theorem opNormCLM_nonneg (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ opNormCLM H v := Real.sqrt_nonneg _

/-- `dualOpNormCLM H g` is unconditionally nonnegative. -/
theorem dualOpNormCLM_nonneg (g : EuclideanSpace ℝ (Fin d)) : 0 ≤ dualOpNormCLM H g :=
  Real.sqrt_nonneg _

/-- Absolute homogeneity `opNormCLM H (c • v) = |c| * opNormCLM H v`. -/
theorem opNormCLM_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    opNormCLM H (c • v) = |c| * opNormCLM H v := by
  rw [opNormCLM_def, opNormCLM_def, map_smul, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  rw [show c * (c * ⟪H v, v⟫_ℝ) = c ^ 2 * ⟪H v, v⟫_ℝ by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Absolute homogeneity `dualOpNormCLM H (c • g) = |c| * dualOpNormCLM H g`. -/
theorem dualOpNormCLM_smul (c : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    dualOpNormCLM H (c • g) = |c| * dualOpNormCLM H g := by
  rw [dualOpNormCLM_eq_opNormCLM_invCLM, dualOpNormCLM_eq_opNormCLM_invCLM, opNormCLM_smul]

end PosDefCLMDefs

section PosDefCLMLemmas

variable {d : ℕ} {H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}

@[grind =]
lemma isPosDefCLM_iff :
    IsPosDefCLM H ↔ H.IsSymmetric ∧ ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 < ⟪H v, v⟫_ℝ := by
  rw [isPosDefCLM_def]

/-- Symmetry projection from `IsPosDefCLM`. -/
theorem IsPosDefCLM.isSymmetric (hH : IsPosDefCLM H) : H.IsSymmetric := hH.1

/-- Strict positivity `0 < ⟪H v, v⟫_ℝ` for nonzero `v` under `IsPosDefCLM H`. -/
theorem IsPosDefCLM.inner_pos (hH : IsPosDefCLM H) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    0 < ⟪H v, v⟫_ℝ :=
  hH.2 v hv

/-- Nonnegativity `0 ≤ ⟪H v, v⟫_ℝ` for every vector `v` under `IsPosDefCLM H`. -/
theorem IsPosDefCLM.inner_nonneg (hH : IsPosDefCLM H) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪H v, v⟫_ℝ := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (hH.inner_pos hv).le

/-- Under `IsPosDefCLM H`, the quadratic form `⟪H v, v⟫_ℝ` vanishes if and only if `v = 0`. -/
theorem IsPosDefCLM.inner_eq_zero_iff (hH : IsPosDefCLM H) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪H v, v⟫_ℝ = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hv
  exact (hH.inner_pos hv).ne' h

/-- Every symmetric positive-definite operator on `EuclideanSpace ℝ (Fin d)` is injective. -/
theorem IsPosDefCLM.injective (hH : IsPosDefCLM H) : Function.Injective H := by
  intro u v huv
  have hsub : H (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hzero : ⟪H (u - v), u - v⟫_ℝ = 0 := by rw [hsub, inner_zero_left]
  exact sub_eq_zero.mp ((hH.inner_eq_zero_iff (u - v)).mp hzero)

/-- Every symmetric positive-definite operator on `EuclideanSpace ℝ (Fin d)` is bijective. -/
theorem IsPosDefCLM.bijective (hH : IsPosDefCLM H) : Function.Bijective H :=
  ⟨hH.injective, LinearMap.injective_iff_surjective.mp hH.injective⟩

/-- The identity continuous linear map on `EuclideanSpace ℝ (Fin d)` is symmetric positive
definite. -/
theorem isPosDefCLM_id :
    IsPosDefCLM (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨LinearMap.IsSymmetric.id, fun v hv ↦ ?_⟩
  simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hv)

/-- Right-inverse identity `H (invCLM H g) = g` for a symmetric positive-definite operator `H`. -/
theorem IsPosDefCLM.apply_invCLM (hH : IsPosDefCLM H) (g : EuclideanSpace ℝ (Fin d)) :
    H (invCLM H g) = g := by
  classical
  rw [invCLM_def, dite_eq_left_of_eq_true (eq_true hH.bijective)]
  exact ContinuousLinearEquiv.ofBijective_apply_symm_apply H
    (LinearMap.ker_eq_bot.mpr hH.bijective.1)
    (LinearMap.range_eq_top.mpr hH.bijective.2) g

/-- Left-inverse identity `invCLM H (H v) = v` for a symmetric positive-definite operator `H`. -/
theorem IsPosDefCLM.invCLM_apply (hH : IsPosDefCLM H) (v : EuclideanSpace ℝ (Fin d)) :
    invCLM H (H v) = v := by
  classical
  rw [invCLM_def, dite_eq_left_of_eq_true (eq_true hH.bijective)]
  exact ContinuousLinearEquiv.ofBijective_symm_apply_apply H
    (LinearMap.ker_eq_bot.mpr hH.bijective.1)
    (LinearMap.range_eq_top.mpr hH.bijective.2) v

/-- The inverse `invCLM H` of a symmetric positive-definite operator `H` is itself symmetric
positive definite. -/
theorem IsPosDefCLM.isPosDefCLM_invCLM (hH : IsPosDefCLM H) : IsPosDefCLM (invCLM H) := by
  refine ⟨fun u w ↦ ?_, fun g hg ↦ ?_⟩
  · change ⟪invCLM H u, w⟫_ℝ = ⟪u, invCLM H w⟫_ℝ
    conv_lhs => rw [← hH.apply_invCLM w]
    conv_rhs => rw [← hH.apply_invCLM u]
    exact (hH.isSymmetric.apply_clm (invCLM H u) (invCLM H w)).symm
  · have hv : invCLM H g ≠ 0 := by
      intro h0
      apply hg
      rw [← hH.apply_invCLM g, h0, map_zero]
    have hg_eq : g = H (invCLM H g) := (hH.apply_invCLM g).symm
    calc 0 < ⟪H (invCLM H g), invCLM H g⟫_ℝ := hH.inner_pos hv
      _ = ⟪invCLM H g, H (invCLM H g)⟫_ℝ := real_inner_comm _ _
      _ = ⟪invCLM H g, g⟫_ℝ := by rw [← hg_eq]

/-- Involution `invCLM (invCLM H) = H` for a symmetric positive-definite operator `H`. -/
theorem IsPosDefCLM.invCLM_invCLM (hH : IsPosDefCLM H) : invCLM (invCLM H) = H :=
  ContinuousLinearMap.ext fun v ↦ by
    have h1 := hH.isPosDefCLM_invCLM.invCLM_apply (H v)
    rwa [hH.invCLM_apply v] at h1

@[simp]
theorem invCLM_id :
    invCLM (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :=
  ContinuousLinearMap.ext fun v ↦ by
    simpa using isPosDefCLM_id.apply_invCLM v

/-- Under `IsPosDefCLM H`, `opNormCLM H v ^ 2 = ⟪H v, v⟫_ℝ`. -/
theorem IsPosDefCLM.opNormCLM_sq (hH : IsPosDefCLM H) (v : EuclideanSpace ℝ (Fin d)) :
    opNormCLM H v ^ 2 = ⟪H v, v⟫_ℝ :=
  Real.sq_sqrt (hH.inner_nonneg v)

/-- Under `IsPosDefCLM H`, `dualOpNormCLM H g ^ 2 = ⟪g, invCLM H g⟫_ℝ`. -/
theorem IsPosDefCLM.dualOpNormCLM_sq (hH : IsPosDefCLM H) (g : EuclideanSpace ℝ (Fin d)) :
    dualOpNormCLM H g ^ 2 = ⟪g, invCLM H g⟫_ℝ := by
  rw [dualOpNormCLM_eq_opNormCLM_invCLM, hH.isPosDefCLM_invCLM.opNormCLM_sq, real_inner_comm]

/-- Under `IsPosDefCLM H`, `opNormCLM H v = 0` if and only if `v = 0`. -/
theorem IsPosDefCLM.opNormCLM_eq_zero_iff (hH : IsPosDefCLM H) {v : EuclideanSpace ℝ (Fin d)} :
    opNormCLM H v = 0 ↔ v = 0 := by
  rw [opNormCLM_def, Real.sqrt_eq_zero (hH.inner_nonneg v), hH.inner_eq_zero_iff]

/-- Under `IsPosDefCLM H`, `dualOpNormCLM H g = 0` if and only if `g = 0`. -/
theorem IsPosDefCLM.dualOpNormCLM_eq_zero_iff (hH : IsPosDefCLM H)
    {g : EuclideanSpace ℝ (Fin d)} :
    dualOpNormCLM H g = 0 ↔ g = 0 := by
  rw [dualOpNormCLM_eq_opNormCLM_invCLM, hH.isPosDefCLM_invCLM.opNormCLM_eq_zero_iff]

/-- Under `IsPosDefCLM H`, `0 < opNormCLM H v` if and only if `v ≠ 0`. -/
theorem IsPosDefCLM.opNormCLM_pos_iff (hH : IsPosDefCLM H) {v : EuclideanSpace ℝ (Fin d)} :
    0 < opNormCLM H v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, hH.opNormCLM_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun hv ↦ ⟨opNormCLM_nonneg H v, hv⟩⟩

/-- Under `IsPosDefCLM H`, `0 < dualOpNormCLM H g` if and only if `g ≠ 0`. -/
theorem IsPosDefCLM.dualOpNormCLM_pos_iff (hH : IsPosDefCLM H) {g : EuclideanSpace ℝ (Fin d)} :
    0 < dualOpNormCLM H g ↔ g ≠ 0 := by
  rw [dualOpNormCLM_eq_opNormCLM_invCLM, hH.isPosDefCLM_invCLM.opNormCLM_pos_iff]

@[simp]
theorem opNormCLM_id (v : EuclideanSpace ℝ (Fin d)) :
    opNormCLM (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) v = ‖v‖ := by
  rw [opNormCLM_def, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg v)]

@[simp]
theorem dualOpNormCLM_id (g : EuclideanSpace ℝ (Fin d)) :
    dualOpNormCLM (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) g = ‖g‖ := by
  rw [dualOpNormCLM_def, invCLM_id, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg g)]

/-- Applying `opNormCLM H` to `invCLM H g` yields `dualOpNormCLM H g`. -/
theorem IsPosDefCLM.opNormCLM_invCLM (hH : IsPosDefCLM H) (g : EuclideanSpace ℝ (Fin d)) :
    opNormCLM H (invCLM H g) = dualOpNormCLM H g := by
  rw [opNormCLM_def, dualOpNormCLM_def, hH.apply_invCLM, real_inner_comm]

/-- Applying `dualOpNormCLM H` to `H v` yields `opNormCLM H v`. -/
theorem IsPosDefCLM.dualOpNormCLM_apply (hH : IsPosDefCLM H) (v : EuclideanSpace ℝ (Fin d)) :
    dualOpNormCLM H (H v) = opNormCLM H v := by
  rw [dualOpNormCLM_def, opNormCLM_def, hH.invCLM_apply]

/-- One-sided primal-dual Cauchy–Schwarz inequality `⟪g, v⟫_ℝ ≤ ‖g‖_H^* * ‖v‖_H`. -/
theorem IsPosDefCLM.inner_le_dualOpNormCLM_mul_opNormCLM (hH : IsPosDefCLM H)
    (g v : EuclideanSpace ℝ (Fin d)) :
    ⟪g, v⟫_ℝ ≤ dualOpNormCLM H g * opNormCLM H v := by
  by_cases hg : g = 0
  · simp [hg]
  by_cases hv : v = 0
  · simp [hv]
  let s : ℝ := dualOpNormCLM H g
  let t : ℝ := opNormCLM H v
  have hs_pos : 0 < s := hH.dualOpNormCLM_pos_iff.mpr hg
  have ht_pos : 0 < t := hH.opNormCLM_pos_iff.mpr hv
  let w : EuclideanSpace ℝ (Fin d) := s • H v - t • g
  have hw_nonneg : 0 ≤ ⟪invCLM H w, w⟫_ℝ := hH.isPosDefCLM_invCLM.inner_nonneg w
  have hinv_w : invCLM H w = s • v - t • invCLM H g := by
    simp only [w, map_sub, map_smul, hH.invCLM_apply]
  have hsym : ⟪v, H v⟫_ℝ = t ^ 2 := by rw [real_inner_comm, ← hH.opNormCLM_sq]
  have hgv : ⟪invCLM H g, H v⟫_ℝ = ⟪g, v⟫_ℝ := by
    rw [← hH.isSymmetric.apply_clm (invCLM H g) v, hH.apply_invCLM]
  have hvg : ⟪v, g⟫_ℝ = ⟪g, v⟫_ℝ := real_inner_comm g v
  have hgg : ⟪invCLM H g, g⟫_ℝ = s ^ 2 := by rw [real_inner_comm, ← hH.dualOpNormCLM_sq]
  rw [hinv_w] at hw_nonneg
  simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    conj_trivial, hsym, hgv, hvg, hgg] at hw_nonneg
  nlinarith [mul_pos hs_pos ht_pos]

/-- Primal-dual Cauchy–Schwarz inequality `|⟪g, v⟫_ℝ| ≤ ‖g‖_H^* * ‖v‖_H`. -/
theorem IsPosDefCLM.abs_inner_le_dualOpNormCLM_mul_opNormCLM (hH : IsPosDefCLM H)
    (g v : EuclideanSpace ℝ (Fin d)) :
    |⟪g, v⟫_ℝ| ≤ dualOpNormCLM H g * opNormCLM H v := by
  refine abs_le.mpr ⟨?_, hH.inner_le_dualOpNormCLM_mul_opNormCLM g v⟩
  have hneg := hH.inner_le_dualOpNormCLM_mul_opNormCLM (-g) v
  rw [inner_neg_left, dualOpNormCLM_neg] at hneg
  linarith

/-- Dual inner-product Cauchy–Schwarz inequality `|⟪a, invCLM H b⟫_ℝ| ≤ ‖a‖_H^* * ‖b‖_H^*`. -/
theorem IsPosDefCLM.abs_inner_invCLM_le (hH : IsPosDefCLM H) (a b : EuclideanSpace ℝ (Fin d)) :
    |⟪a, invCLM H b⟫_ℝ| ≤ dualOpNormCLM H a * dualOpNormCLM H b := by
  have h := hH.abs_inner_le_dualOpNormCLM_mul_opNormCLM a (invCLM H b)
  rwa [hH.opNormCLM_invCLM] at h

/-- Triangle inequality for `opNormCLM H`. -/
theorem IsPosDefCLM.opNormCLM_add_le (hH : IsPosDefCLM H) (u w : EuclideanSpace ℝ (Fin d)) :
    opNormCLM H (u + w) ≤ opNormCLM H u + opNormCLM H w := by
  have hcs : ⟪H u, w⟫_ℝ ≤ opNormCLM H u * opNormCLM H w := by
    have h := hH.inner_le_dualOpNormCLM_mul_opNormCLM (H u) w
    rwa [hH.dualOpNormCLM_apply] at h
  have hsq : opNormCLM H (u + w) ^ 2 ≤ (opNormCLM H u + opNormCLM H w) ^ 2 := by
    rw [hH.opNormCLM_sq]
    simp only [map_add, inner_add_left, inner_add_right]
    have hwu : ⟪H w, u⟫_ℝ = ⟪H u, w⟫_ℝ := by
      rw [hH.isSymmetric.apply_clm w u, real_inner_comm]
    rw [hwu, ← hH.opNormCLM_sq u, ← hH.opNormCLM_sq w]
    linarith
  have hnonneg : 0 ≤ opNormCLM H u + opNormCLM H w :=
    add_nonneg (opNormCLM_nonneg H u) (opNormCLM_nonneg H w)
  nlinarith [opNormCLM_nonneg H (u + w)]

/-- Triangle inequality for differences under `opNormCLM H`. -/
theorem IsPosDefCLM.opNormCLM_sub_le (hH : IsPosDefCLM H) (u w : EuclideanSpace ℝ (Fin d)) :
    opNormCLM H (u - w) ≤ opNormCLM H u + opNormCLM H w := by
  simpa [sub_eq_add_neg] using hH.opNormCLM_add_le u (-w)

/-- Triangle inequality for `dualOpNormCLM H`. -/
theorem IsPosDefCLM.dualOpNormCLM_add_le (hH : IsPosDefCLM H) (a b : EuclideanSpace ℝ (Fin d)) :
    dualOpNormCLM H (a + b) ≤ dualOpNormCLM H a + dualOpNormCLM H b := by
  simp only [dualOpNormCLM_eq_opNormCLM_invCLM]
  exact hH.isPosDefCLM_invCLM.opNormCLM_add_le a b

/-- Triangle inequality for differences under `dualOpNormCLM H`. -/
theorem IsPosDefCLM.dualOpNormCLM_sub_le (hH : IsPosDefCLM H) (a b : EuclideanSpace ℝ (Fin d)) :
    dualOpNormCLM H (a - b) ≤ dualOpNormCLM H a + dualOpNormCLM H b := by
  simpa [sub_eq_add_neg] using hH.dualOpNormCLM_add_le a (-b)

/-- Polarization expansion of `dualOpNormCLM H (a - b) ^ 2`. -/
theorem IsPosDefCLM.dualOpNormCLM_sub_sq (hH : IsPosDefCLM H) (a b : EuclideanSpace ℝ (Fin d)) :
    dualOpNormCLM H (a - b) ^ 2 =
      dualOpNormCLM H a ^ 2 + dualOpNormCLM H b ^ 2 - 2 * ⟪a, invCLM H b⟫_ℝ := by
  rw [hH.dualOpNormCLM_sq, hH.dualOpNormCLM_sq, hH.dualOpNormCLM_sq,
    map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
  have hba : ⟪b, invCLM H a⟫_ℝ = ⟪a, invCLM H b⟫_ℝ := by
    rw [← hH.isPosDefCLM_invCLM.isSymmetric.apply_clm b a, real_inner_comm]
  rw [hba]
  ring

/-- Variational characterization of `dualOpNormCLM H g ≤ B` over the unit `opNormCLM H` ball. -/
theorem IsPosDefCLM.dualOpNormCLM_le_iff_forall_inner_le (hH : IsPosDefCLM H)
    {g : EuclideanSpace ℝ (Fin d)} {B : ℝ} (hB : 0 ≤ B) :
    dualOpNormCLM H g ≤ B ↔ ∀ v, opNormCLM H v ≤ 1 → |⟪g, v⟫_ℝ| ≤ B := by
  refine ⟨fun hg v hv ↦ ?_, fun h ↦ ?_⟩
  · calc |⟪g, v⟫_ℝ|
        ≤ dualOpNormCLM H g * opNormCLM H v := hH.abs_inner_le_dualOpNormCLM_mul_opNormCLM g v
      _ ≤ dualOpNormCLM H g * 1 := mul_le_mul_of_nonneg_left hv (dualOpNormCLM_nonneg H g)
      _ = dualOpNormCLM H g := mul_one _
      _ ≤ B := hg
  · by_cases hg : g = 0
    · simpa [hg] using hB
    · let r : ℝ := dualOpNormCLM H g
      have hr : 0 < r := hH.dualOpNormCLM_pos_iff.mpr hg
      let v : EuclideanSpace ℝ (Fin d) := r⁻¹ • invCLM H g
      have hv : opNormCLM H v ≤ 1 := by
        rw [opNormCLM_smul, hH.opNormCLM_invCLM, abs_of_pos (inv_pos.mpr hr)]
        exact (inv_mul_cancel₀ hr.ne').le
      have hgv : ⟪g, v⟫_ℝ = r := by
        rw [inner_smul_right, ← hH.dualOpNormCLM_sq]
        change r⁻¹ * r ^ 2 = r
        field_simp [hr.ne']
      have habs := h v hv
      rwa [hgv, abs_of_pos hr] at habs

end PosDefCLMLemmas

/-! ### Regular convex objectives, local Hessian norms, and Newton direction -/

section LocalHessianDefs

variable {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Standing regularity predicate for twice continuously differentiable convex functions on
`EuclideanSpace ℝ (Fin d)` whose gradient Hessian is symmetric positive definite everywhere. -/
def HasPosDefHessian : Prop :=
  ContDiff ℝ 2 f ∧ ConvexOn ℝ Set.univ f ∧ ∀ x, IsPosDefCLM (gradHessian f x)

lemma hasPosDefHessian_def :
    HasPosDefHessian f =
      (ContDiff ℝ 2 f ∧ ConvexOn ℝ Set.univ f ∧ ∀ x, IsPosDefCLM (gradHessian f x)) := by
  unfold HasPosDefHessian; rfl

/-- Local primal Hessian norm `‖h‖_x = √⟪gradHessian f x h, h⟫_ℝ` at `x`. -/
noncomputable def localNorm (x h : EuclideanSpace ℝ (Fin d)) : ℝ := opNormCLM (gradHessian f x) h

/-- Local dual Hessian norm `‖g‖_x^* = √⟪g, (gradHessian f x)⁻¹ g⟫_ℝ` at `x`. -/
noncomputable def localDualNorm (x g : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dualOpNormCLM (gradHessian f x) g

/-- Newton direction `(gradHessian f x)⁻¹ (gradient f x)` at `x`. -/
noncomputable def newtonDir (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  invCLM (gradHessian f x) (gradient f x)

/-- Second-order Taylor polynomial `Φ_x(y) = f x + ⟪gradient f x, y - x⟫_ℝ + (1/2) * ‖y - x‖_x^2`
centered at `x`. -/
noncomputable def secondOrderTaylor (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f x + ⟪gradient f x, y - x⟫_ℝ + (1 / 2 : ℝ) * localNorm f x (y - x) ^ 2

lemma localNorm_def (x h : EuclideanSpace ℝ (Fin d)) :
    localNorm f x h = opNormCLM (gradHessian f x) h := by
  unfold localNorm; rfl

lemma localDualNorm_def (x g : EuclideanSpace ℝ (Fin d)) :
    localDualNorm f x g = dualOpNormCLM (gradHessian f x) g := by
  unfold localDualNorm; rfl

lemma newtonDir_def (x : EuclideanSpace ℝ (Fin d)) :
    newtonDir f x = invCLM (gradHessian f x) (gradient f x) := by
  unfold newtonDir; rfl

lemma secondOrderTaylor_def (x y : EuclideanSpace ℝ (Fin d)) :
    secondOrderTaylor f x y =
      f x + ⟪gradient f x, y - x⟫_ℝ + (1 / 2 : ℝ) * localNorm f x (y - x) ^ 2 := by
  unfold secondOrderTaylor; rfl

@[simp, grind =] lemma localNorm_zero (x : EuclideanSpace ℝ (Fin d)) : localNorm f x 0 = 0 :=
  opNormCLM_zero (gradHessian f x)

@[simp, grind =] lemma localDualNorm_zero (x : EuclideanSpace ℝ (Fin d)) :
    localDualNorm f x 0 = 0 := dualOpNormCLM_zero (gradHessian f x)

@[simp] lemma localNorm_neg (x h : EuclideanSpace ℝ (Fin d)) :
    localNorm f x (-h) = localNorm f x h := opNormCLM_neg (gradHessian f x) h

@[simp] lemma localDualNorm_neg (x g : EuclideanSpace ℝ (Fin d)) :
    localDualNorm f x (-g) = localDualNorm f x g := dualOpNormCLM_neg (gradHessian f x) g

/-- `localNorm f x h` is unconditionally nonnegative. -/
theorem localNorm_nonneg (x h : EuclideanSpace ℝ (Fin d)) : 0 ≤ localNorm f x h :=
  opNormCLM_nonneg (gradHessian f x) h

/-- `localDualNorm f x g` is unconditionally nonnegative. -/
theorem localDualNorm_nonneg (x g : EuclideanSpace ℝ (Fin d)) : 0 ≤ localDualNorm f x g :=
  dualOpNormCLM_nonneg (gradHessian f x) g

/-- Absolute homogeneity `localNorm f x (c • h) = |c| * localNorm f x h`. -/
theorem localNorm_smul (x : EuclideanSpace ℝ (Fin d)) (c : ℝ) (h : EuclideanSpace ℝ (Fin d)) :
    localNorm f x (c • h) = |c| * localNorm f x h := opNormCLM_smul (gradHessian f x) c h

/-- Absolute homogeneity `localDualNorm f x (c • g) = |c| * localDualNorm f x g`. -/
theorem localDualNorm_smul (x : EuclideanSpace ℝ (Fin d)) (c : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    localDualNorm f x (c • g) = |c| * localDualNorm f x g :=
  dualOpNormCLM_smul (gradHessian f x) c g

@[simp, grind =] lemma secondOrderTaylor_self (x : EuclideanSpace ℝ (Fin d)) :
    secondOrderTaylor f x x = f x := by simp [secondOrderTaylor]

end LocalHessianDefs

section LocalHessianLemmas

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma differentiable_gradient_of_contDiff_two (hc : ContDiff ℝ 2 f) :
    Differentiable ℝ (gradient f) := fun x ↦
  differentiableAt_gradient_iff_differentiableAt_fderiv.mpr
    ((hc.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)

private lemma hasDerivAt_line_apply (hf : Differentiable ℝ f)
    (x w : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ f (x + τ • w)) ⟪gradient f (x + t • w), w⟫_ℝ t := by
  have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • w) w t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const w).const_add x
  have hfd := (hf (x + t • w)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hfd

private lemma hasDerivAt_inner_gradient_line (hc : ContDiff ℝ 2 f)
    (x w : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ⟪gradient f (x + τ • w), w⟫_ℝ)
      ⟪gradHessian f (x + t • w) w, w⟫_ℝ t := by
  have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • w) w t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const w).const_add x
  have hg : HasDerivAt (fun τ : ℝ ↦ gradient f (x + τ • w))
      (gradHessian f (x + t • w) w) t := by
    simpa only [Function.comp_def] using
      (hasFDerivAt_gradHessian
        (differentiable_gradient_of_contDiff_two hc (x + t • w))).comp_hasDerivAt t hline
  simpa using hg.inner ℝ (hasDerivAt_const t w)

private lemma convexOn_line_of_convexOn_univ (hconv : ConvexOn ℝ Set.univ f)
    (x w : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (fun τ : ℝ ↦ f (x + τ • w)) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  have hpt : x + (a • t₁ + b • t₂) • w = a • (x + t₁ • w) + b • (x + t₂ • w) := by
    have hab_x : x = a • x + b • x := by rw [← add_smul, hab, one_smul]
    conv_lhs => rw [hab_x]
    simp only [smul_eq_mul, add_smul, mul_smul, smul_add]
    abel
  simpa only [hpt] using hconv.2 (mem_univ _) (mem_univ _) ha hb hab

private lemma strictConvexOn_of_contDiff_isPosDefCLM (hc : ContDiff ℝ 2 f)
    (hH : ∀ x, IsPosDefCLM (gradHessian f x)) :
    StrictConvexOn ℝ Set.univ f := by
  have hdf : Differentiable ℝ f := hc.differentiable (by norm_num)
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin d) := y - x
  have hw : w ≠ 0 := sub_ne_zero.mpr hxy.symm
  let φ : ℝ → ℝ := fun τ ↦ f (x + τ • w)
  have hφ_cont : Continuous φ :=
    hc.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hφ_d1 : deriv φ = fun τ ↦ ⟪gradient f (x + τ • w), w⟫_ℝ :=
    funext fun τ ↦ (hasDerivAt_line_apply hdf x w τ).deriv
  have hφ_d2 : ∀ τ : ℝ, 0 < (deriv^[2] φ) τ := by
    intro τ
    rw [Function.iterate_succ_apply', Function.iterate_one, hφ_d1,
      (hasDerivAt_inner_gradient_line hc x w τ).deriv]
    exact (hH (x + τ • w)).inner_pos hw
  have hstrict : StrictConvexOn ℝ Set.univ φ :=
    strictConvexOn_univ_of_deriv2_pos hφ_cont hφ_d2
  have hineq := hstrict.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_ne_one ha hb hab
  have hpt : x + (a • (0 : ℝ) + b • (1 : ℝ)) • w = a • x + b • y := by
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, w, smul_sub]
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq, sub_smul, one_smul]
    abel
  have h0 : φ 0 = f x := by simp [φ]
  have h1 : φ 1 = f y := by simp [φ, w]
  simpa only [φ, hpt, h0, h1] using hineq

@[grind =]
lemma hasPosDefHessian_iff :
    HasPosDefHessian f ↔
      ContDiff ℝ 2 f ∧ ConvexOn ℝ Set.univ f ∧ ∀ x, IsPosDefCLM (gradHessian f x) := by
  rw [hasPosDefHessian_def]

/-- `C^2` smoothness projection from `HasPosDefHessian`. -/
theorem HasPosDefHessian.contDiff (hf : HasPosDefHessian f) : ContDiff ℝ 2 f := hf.1

/-- Differentiability projection from `HasPosDefHessian`. -/
theorem HasPosDefHessian.differentiable (hf : HasPosDefHessian f) : Differentiable ℝ f :=
  hf.contDiff.differentiable (by norm_num)

/-- Global convexity projection from `HasPosDefHessian`. -/
theorem HasPosDefHessian.convexOn (hf : HasPosDefHessian f) : ConvexOn ℝ Set.univ f := hf.2.1

/-- Pointwise symmetric positive-definiteness of `gradHessian f x` from `HasPosDefHessian`. -/
theorem HasPosDefHessian.isPosDefCLM (hf : HasPosDefHessian f) (x : EuclideanSpace ℝ (Fin d)) :
    IsPosDefCLM (gradHessian f x) :=
  hf.2.2 x

/-- Every function satisfying `HasPosDefHessian` is strictly convex on `Set.univ`. -/
theorem HasPosDefHessian.strictConvexOn (hf : HasPosDefHessian f) :
    StrictConvexOn ℝ Set.univ f :=
  strictConvexOn_of_contDiff_isPosDefCLM hf.contDiff hf.isPosDefCLM

/-- Equivalence between `HasPosDefHessian f` and being `C^2`, convex on `Set.univ`, with
everywhere injective (nondegenerate) gradient Hessians. -/
theorem hasPosDefHessian_iff_injective_gradHessian :
    HasPosDefHessian f ↔
      ContDiff ℝ 2 f ∧ ConvexOn ℝ Set.univ f ∧ ∀ x, Function.Injective (gradHessian f x) := by
  refine ⟨fun hf ↦ ⟨hf.contDiff, hf.convexOn, fun x ↦ (hf.isPosDefCLM x).injective⟩, ?_⟩
  rintro ⟨hc, hconv, hinj⟩
  have hdf : Differentiable ℝ f := hc.differentiable (by norm_num)
  refine ⟨hc, hconv, fun x ↦ ?_⟩
  have hsym : (gradHessian f x).IsSymmetric :=
    isSymmetric_gradHessian hc.contDiffAt le_rfl
  have hpsd : ∀ w : EuclideanSpace ℝ (Fin d), 0 ≤ ⟪gradHessian f x w, w⟫_ℝ := by
    intro w
    let φ : ℝ → ℝ := fun τ ↦ f (x + τ • w)
    have hφ_conv : ConvexOn ℝ Set.univ φ := convexOn_line_of_convexOn_univ hconv x w
    have hφ_d1 : deriv φ = fun τ ↦ ⟪gradient f (x + τ • w), w⟫_ℝ :=
      funext fun τ ↦ (hasDerivAt_line_apply hdf x w τ).deriv
    have hmono : Monotone (deriv φ) := fun t₁ t₂ ht ↦
      (hφ_conv.monotoneOn_deriv (fun τ _ ↦ (hasDerivAt_line_apply hdf x w τ).differentiableAt))
        (mem_univ t₁) (mem_univ t₂) ht
    have hd2 : deriv (deriv φ) 0 = ⟪gradHessian f x w, w⟫_ℝ := by
      rw [hφ_d1]
      simpa using (hasDerivAt_inner_gradient_line hc x w 0).deriv
    rw [← hd2]
    exact hmono.deriv_nonneg
  refine ⟨hsym, fun v hv ↦ ?_⟩
  by_contra hnot_pos
  let H := gradHessian f x
  have hv0 : ⟪H v, v⟫_ℝ = 0 := le_antisymm (not_lt.mp hnot_pos) (hpsd v)
  have hHv : H v ≠ 0 := fun h0 ↦ hv (hinj x (by rw [h0, map_zero]))
  let s : ℝ := ⟪H v, H v⟫_ℝ
  have hs : 0 < s := by
    dsimp only [s]
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hHv)
  let c : ℝ := ⟪H (H v), H v⟫_ℝ
  have hc_nonneg : 0 ≤ c := hpsd (H v)
  let t : ℝ := s / (c + 1)
  have ht : 0 < t := div_pos hs (by linarith)
  have htc : t * (c + 1) = s := div_mul_cancel₀ s (by linarith)
  have hw : 0 ≤ ⟪H (v - t • H v), v - t • H v⟫_ℝ := hpsd (v - t • H v)
  have hsym_Hv : ⟪H (H v), v⟫_ℝ = s := hsym.apply_clm (H v) v
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, conj_trivial] at hw
  rw [hv0, hsym_Hv] at hw
  change 0 ≤ 0 - t * s - t * (s - t * c) at hw
  nlinarith

/-- Under `HasPosDefHessian f`, `localNorm f x h ^ 2 = ⟪gradHessian f x h, h⟫_ℝ`. -/
theorem HasPosDefHessian.localNorm_sq (hf : HasPosDefHessian f) (x h : EuclideanSpace ℝ (Fin d)) :
    localNorm f x h ^ 2 = ⟪gradHessian f x h, h⟫_ℝ :=
  (hf.isPosDefCLM x).opNormCLM_sq h

/-- Under `HasPosDefHessian f`, `localDualNorm f x g ^ 2 = ⟪g, invCLM (gradHessian f x) g⟫_ℝ`. -/
theorem HasPosDefHessian.localDualNorm_sq (hf : HasPosDefHessian f)
    (x g : EuclideanSpace ℝ (Fin d)) :
    localDualNorm f x g ^ 2 = ⟪g, invCLM (gradHessian f x) g⟫_ℝ :=
  (hf.isPosDefCLM x).dualOpNormCLM_sq g

/-- Under `HasPosDefHessian f`, `localNorm f x h = 0` if and only if `h = 0`. -/
theorem HasPosDefHessian.localNorm_eq_zero_iff (hf : HasPosDefHessian f)
    (x : EuclideanSpace ℝ (Fin d)) {h : EuclideanSpace ℝ (Fin d)} :
    localNorm f x h = 0 ↔ h = 0 :=
  (hf.isPosDefCLM x).opNormCLM_eq_zero_iff

/-- Under `HasPosDefHessian f`, `localDualNorm f x g = 0` if and only if `g = 0`. -/
theorem HasPosDefHessian.localDualNorm_eq_zero_iff (hf : HasPosDefHessian f)
    (x : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d)} :
    localDualNorm f x g = 0 ↔ g = 0 :=
  (hf.isPosDefCLM x).dualOpNormCLM_eq_zero_iff

/-- Under `HasPosDefHessian f`, `0 < localNorm f x h` if and only if `h ≠ 0`. -/
theorem HasPosDefHessian.localNorm_pos_iff (hf : HasPosDefHessian f)
    (x : EuclideanSpace ℝ (Fin d)) {h : EuclideanSpace ℝ (Fin d)} :
    0 < localNorm f x h ↔ h ≠ 0 :=
  (hf.isPosDefCLM x).opNormCLM_pos_iff

/-- Under `HasPosDefHessian f`, `0 < localDualNorm f x g` if and only if `g ≠ 0`. -/
theorem HasPosDefHessian.localDualNorm_pos_iff (hf : HasPosDefHessian f)
    (x : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d)} :
    0 < localDualNorm f x g ↔ g ≠ 0 :=
  (hf.isPosDefCLM x).dualOpNormCLM_pos_iff

/-- One-sided primal-dual Cauchy–Schwarz inequality
`⟪g, h⟫_ℝ ≤ localDualNorm f x g * localNorm f x h`. -/
theorem HasPosDefHessian.inner_le_localDualNorm_mul_localNorm (hf : HasPosDefHessian f)
    (x g h : EuclideanSpace ℝ (Fin d)) :
    ⟪g, h⟫_ℝ ≤ localDualNorm f x g * localNorm f x h :=
  (hf.isPosDefCLM x).inner_le_dualOpNormCLM_mul_opNormCLM g h

/-- Primal-dual Cauchy–Schwarz inequality `|⟪g, h⟫_ℝ| ≤ localDualNorm f x g * localNorm f x h`. -/
theorem HasPosDefHessian.abs_inner_le_localDualNorm_mul_localNorm (hf : HasPosDefHessian f)
    (x g h : EuclideanSpace ℝ (Fin d)) :
    |⟪g, h⟫_ℝ| ≤ localDualNorm f x g * localNorm f x h :=
  (hf.isPosDefCLM x).abs_inner_le_dualOpNormCLM_mul_opNormCLM g h

/-- Dual inner-product Cauchy–Schwarz inequality
`|⟪a, invCLM (gradHessian f x) b⟫_ℝ| ≤ localDualNorm f x a * localDualNorm f x b`. -/
theorem HasPosDefHessian.abs_inner_invCLM_le (hf : HasPosDefHessian f)
    (x a b : EuclideanSpace ℝ (Fin d)) :
    |⟪a, invCLM (gradHessian f x) b⟫_ℝ| ≤ localDualNorm f x a * localDualNorm f x b :=
  (hf.isPosDefCLM x).abs_inner_invCLM_le a b

/-- Triangle inequality for `localNorm f x`. -/
theorem HasPosDefHessian.localNorm_add_le (hf : HasPosDefHessian f)
    (x h₁ h₂ : EuclideanSpace ℝ (Fin d)) :
    localNorm f x (h₁ + h₂) ≤ localNorm f x h₁ + localNorm f x h₂ :=
  (hf.isPosDefCLM x).opNormCLM_add_le h₁ h₂

/-- Triangle inequality for differences under `localNorm f x`. -/
theorem HasPosDefHessian.localNorm_sub_le (hf : HasPosDefHessian f)
    (x h₁ h₂ : EuclideanSpace ℝ (Fin d)) :
    localNorm f x (h₁ - h₂) ≤ localNorm f x h₁ + localNorm f x h₂ :=
  (hf.isPosDefCLM x).opNormCLM_sub_le h₁ h₂

/-- Triangle inequality for `localDualNorm f x`. -/
theorem HasPosDefHessian.localDualNorm_add_le (hf : HasPosDefHessian f)
    (x g₁ g₂ : EuclideanSpace ℝ (Fin d)) :
    localDualNorm f x (g₁ + g₂) ≤ localDualNorm f x g₁ + localDualNorm f x g₂ :=
  (hf.isPosDefCLM x).dualOpNormCLM_add_le g₁ g₂

/-- Triangle inequality for differences under `localDualNorm f x`. -/
theorem HasPosDefHessian.localDualNorm_sub_le (hf : HasPosDefHessian f)
    (x g₁ g₂ : EuclideanSpace ℝ (Fin d)) :
    localDualNorm f x (g₁ - g₂) ≤ localDualNorm f x g₁ + localDualNorm f x g₂ :=
  (hf.isPosDefCLM x).dualOpNormCLM_sub_le g₁ g₂

/-- Polarization expansion of `localDualNorm f x (a - b) ^ 2`. -/
theorem HasPosDefHessian.localDualNorm_sub_sq (hf : HasPosDefHessian f)
    (x a b : EuclideanSpace ℝ (Fin d)) :
    localDualNorm f x (a - b) ^ 2 =
      localDualNorm f x a ^ 2 + localDualNorm f x b ^ 2 -
        2 * ⟪a, invCLM (gradHessian f x) b⟫_ℝ :=
  (hf.isPosDefCLM x).dualOpNormCLM_sub_sq a b

/-- Variational characterization of `localDualNorm f x g ≤ B` over the unit `localNorm f x`
ball. -/
theorem HasPosDefHessian.localDualNorm_le_iff_forall_inner_le (hf : HasPosDefHessian f)
    (x : EuclideanSpace ℝ (Fin d)) {g : EuclideanSpace ℝ (Fin d)} {B : ℝ} (hB : 0 ≤ B) :
    localDualNorm f x g ≤ B ↔ ∀ v, localNorm f x v ≤ 1 → |⟪g, v⟫_ℝ| ≤ B :=
  (hf.isPosDefCLM x).dualOpNormCLM_le_iff_forall_inner_le hB

/-- Under `HasPosDefHessian f`, `secondOrderTaylor f x y` coincides with
`quadraticModel (f x) (gradient f x) (gradHessian f x) x y`. -/
theorem HasPosDefHessian.secondOrderTaylor_eq_quadraticModel (hf : HasPosDefHessian f)
    (x y : EuclideanSpace ℝ (Fin d)) :
    secondOrderTaylor f x y = quadraticModel (f x) (gradient f x) (gradHessian f x) x y := by
  rw [secondOrderTaylor_def, quadraticModel_def, hf.localNorm_sq,
    real_inner_comm (gradHessian f x (y - x)) (y - x)]

/-- Applying `gradHessian f x` to `newtonDir f x` recovers `gradient f x`. -/
theorem HasPosDefHessian.gradHessian_newtonDir (hf : HasPosDefHessian f)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradHessian f x (newtonDir f x) = gradient f x :=
  (hf.isPosDefCLM x).apply_invCLM (gradient f x)

/-- Inner product `⟪gradient f x, newtonDir f x⟫_ℝ` equals the squared local dual norm of the
gradient. -/
theorem HasPosDefHessian.inner_gradient_newtonDir (hf : HasPosDefHessian f)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪gradient f x, newtonDir f x⟫_ℝ = localDualNorm f x (gradient f x) ^ 2 :=
  (hf.localDualNorm_sq x (gradient f x)).symm

/-- Local primal norm of `newtonDir f x` equals `localDualNorm f x (gradient f x)`. -/
theorem HasPosDefHessian.localNorm_newtonDir (hf : HasPosDefHessian f)
    (x : EuclideanSpace ℝ (Fin d)) :
    localNorm f x (newtonDir f x) = localDualNorm f x (gradient f x) :=
  (hf.isPosDefCLM x).opNormCLM_invCLM (gradient f x)

/-- Exact local-norm transition identity for a damped Newton step `x - α • newtonDir f x` with
`0 ≤ α`: the step displacement in the local norm at `x` equals `α * ‖gradient f x‖_x^*`. -/
theorem localNorm_dampedNewton_sub (hf : HasPosDefHessian f) (x : EuclideanSpace ℝ (Fin d))
    {α : ℝ} (hα : 0 ≤ α) :
    localNorm f x ((x - α • newtonDir f x) - x) = α * localDualNorm f x (gradient f x) := by
  rw [sub_sub_cancel_left, localNorm_neg, localNorm_smul, abs_of_nonneg hα,
    hf.localNorm_newtonDir x]

/-- First-order convexity inequality `f x - f y ≤ ⟪gradient f x, x - y⟫_ℝ` for a function
satisfying `HasPosDefHessian f`. -/
theorem HasPosDefHessian.sub_le_inner_gradient (hf : HasPosDefHessian f)
    (x y : EuclideanSpace ℝ (Fin d)) :
    f x - f y ≤ ⟪gradient f x, x - y⟫_ℝ := by
  let w : EuclideanSpace ℝ (Fin d) := y - x
  let φ : ℝ → ℝ := fun τ ↦ f (x + τ • w)
  have hφ_conv : ConvexOn ℝ Set.univ φ := convexOn_line_of_convexOn_univ hf.convexOn x w
  have hd0 : HasDerivAt φ ⟪gradient f x, w⟫_ℝ 0 := by
    simpa using hasDerivAt_line_apply hf.differentiable x w 0
  have hslope := hφ_conv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hd0
  rw [slope_def_field, sub_zero, div_one] at hslope
  have h0 : φ 0 = f x := by simp [φ]
  have h1 : φ 1 = f y := by simp [φ, w]
  rw [h0, h1] at hslope
  have hneg : ⟪gradient f x, x - y⟫_ℝ = -⟪gradient f x, w⟫_ℝ := by
    rw [show x - y = -w by simp [w], inner_neg_right]
  linarith

/-- Lower bound on objective decrease along a damped Newton step `x - α • newtonDir f x` via
first-order convexity at the new iterate. -/
theorem HasPosDefHessian.dampedNewton_decrease_ge_inner (hf : HasPosDefHessian f)
    (x : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    α * ⟪gradient f (x - α • newtonDir f x), newtonDir f x⟫_ℝ ≤
      f x - f (x - α • newtonDir f x) := by
  have h := hf.sub_le_inner_gradient (x - α • newtonDir f x) x
  rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right] at h
  linarith

end LocalHessianLemmas

/-! ### Initial sublevel set, local-norm diameter, and Hessian-change assumption -/

section LevelSetAndHessianChange

variable {d : ℕ}

/-- Initial sublevel set `{x | f x ≤ f x₀}` determined by `x₀`. -/
def initialLevelSet (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) := {x | f x ≤ f x₀}

lemma initialLevelSet_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    initialLevelSet f x₀ = {x | f x ≤ f x₀} := by
  unfold initialLevelSet; rfl

@[simp, grind =] lemma mem_initialLevelSet_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin d)} : x ∈ initialLevelSet f x₀ ↔ f x ≤ f x₀ := by
  rw [initialLevelSet_def]; rfl

/-- The initial point `x₀` belongs to `initialLevelSet f x₀`. -/
theorem self_mem_initialLevelSet (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : x₀ ∈ initialLevelSet f x₀ :=
  mem_initialLevelSet_iff.mpr le_rfl

/-- Any global minimizer `x_star` of `f` on `Set.univ` belongs to `initialLevelSet f x₀`. -/
theorem isMinOn_mem_initialLevelSet {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x_star : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn f Set.univ x_star) :
    x_star ∈ initialLevelSet f x₀ :=
  mem_initialLevelSet_iff.mpr (hmin (mem_univ x₀))

/-- Set of pairwise local-norm distances `{localNorm f x (x - y) | x, y ∈ initialLevelSet f x₀}`. -/
def localLevelDiamSet (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Set ℝ :=
  {r : ℝ | ∃ x ∈ initialLevelSet f x₀, ∃ y ∈ initialLevelSet f x₀, r = localNorm f x (x - y)}

lemma localLevelDiamSet_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    localLevelDiamSet f x₀ =
      {r : ℝ | ∃ x ∈ initialLevelSet f x₀, ∃ y ∈ initialLevelSet f x₀,
        r = localNorm f x (x - y)} := by
  unfold localLevelDiamSet; rfl

/-- Local-norm diameter `sSup (localLevelDiamSet f x₀)` of the initial sublevel set. Defaults to
`0` if `localLevelDiamSet f x₀` is unbounded above; pair with `HasBoundedLevelSet` or `BddAbove`
when bounding pairwise distances above. -/
noncomputable def levelSetDiam (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : ℝ := sSup (localLevelDiamSet f x₀)

lemma levelSetDiam_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    levelSetDiam f x₀ = sSup (localLevelDiamSet f x₀) := by
  unfold levelSetDiam; rfl

/-- Predicate stating that `0 ≤ D` uniformly bounds `localNorm f x (x - y)` for all
`x, y ∈ initialLevelSet f x₀`. -/
def HasBoundedLevelSet (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ x ∈ initialLevelSet f x₀, ∀ y ∈ initialLevelSet f x₀, localNorm f x (x - y) ≤ D

lemma hasBoundedLevelSet_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (D : ℝ) : HasBoundedLevelSet f x₀ D =
      (0 ≤ D ∧ ∀ x ∈ initialLevelSet f x₀, ∀ y ∈ initialLevelSet f x₀,
        localNorm f x (x - y) ≤ D) := by
  unfold HasBoundedLevelSet; rfl

@[grind =] lemma hasBoundedLevelSet_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {D : ℝ} :
    HasBoundedLevelSet f x₀ D ↔
      0 ≤ D ∧ ∀ x ∈ initialLevelSet f x₀, ∀ y ∈ initialLevelSet f x₀,
        localNorm f x (x - y) ≤ D := by
  rw [hasBoundedLevelSet_def]

/-- Nonnegativity `0 ≤ D` from `HasBoundedLevelSet f x₀ D`. -/
theorem HasBoundedLevelSet.nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {D : ℝ} (hD : HasBoundedLevelSet f x₀ D) : 0 ≤ D := hD.1

/-- Pairwise local-norm bound `localNorm f x (x - y) ≤ D` from `HasBoundedLevelSet f x₀ D`. -/
theorem HasBoundedLevelSet.localNorm_sub_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x y : EuclideanSpace ℝ (Fin d)} {D : ℝ} (hD : HasBoundedLevelSet f x₀ D)
    (hx : x ∈ initialLevelSet f x₀) (hy : y ∈ initialLevelSet f x₀) :
    localNorm f x (x - y) ≤ D := hD.2 x hx y hy

/-- `levelSetDiam f x₀` is unconditionally nonnegative. -/
theorem levelSetDiam_nonneg (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ levelSetDiam f x₀ := by
  rw [levelSetDiam_def]
  apply Real.sSup_nonneg
  rintro _ ⟨x, -, y, -, rfl⟩
  exact localNorm_nonneg f x (x - y)

/-- `HasBoundedLevelSet f x₀ D` implies `BddAbove (localLevelDiamSet f x₀)`. -/
theorem HasBoundedLevelSet.bddAbove_localLevelDiamSet {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {D : ℝ} (hD : HasBoundedLevelSet f x₀ D) :
    BddAbove (localLevelDiamSet f x₀) := by
  refine ⟨D, ?_⟩; rintro _ ⟨x, hx, y, hy, rfl⟩; exact hD.2 x hx y hy

/-- Any valid diameter bound `D` under `HasBoundedLevelSet f x₀ D` dominates
`levelSetDiam f x₀`. -/
theorem HasBoundedLevelSet.levelSetDiam_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {D : ℝ} (hD : HasBoundedLevelSet f x₀ D) :
    levelSetDiam f x₀ ≤ D := by
  have hne : (localLevelDiamSet f x₀).Nonempty :=
    ⟨0, x₀, self_mem_initialLevelSet f x₀, x₀, self_mem_initialLevelSet f x₀, by simp⟩
  refine csSup_le hne ?_; rintro _ ⟨x, hx, y, hy, rfl⟩; exact hD.2 x hx y hy

/-- When `localLevelDiamSet f x₀` is bounded above, `levelSetDiam f x₀` satisfies
`HasBoundedLevelSet f x₀ (levelSetDiam f x₀)`. -/
theorem hasBoundedLevelSet_levelSetDiam {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hbdd : BddAbove (localLevelDiamSet f x₀)) :
    HasBoundedLevelSet f x₀ (levelSetDiam f x₀) :=
  ⟨levelSetDiam_nonneg f x₀, fun x hx y hy ↦ le_csSup hbdd ⟨x, hx, y, hy, rfl⟩⟩

/-- Functional suboptimality bound `f x - f x_star ≤ D * localDualNorm f x (gradient f x)` for
any `x ∈ initialLevelSet f x₀`, global minimizer `x_star`, and sublevel-set local-norm diameter
bound `D`. -/
theorem HasPosDefHessian.sub_min_le_diam_mul_localDualNorm {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x₀ x_star x : EuclideanSpace ℝ (Fin d)} {D : ℝ}
    (hmin : IsMinOn f Set.univ x_star) (hD : HasBoundedLevelSet f x₀ D)
    (hx : x ∈ initialLevelSet f x₀) :
    f x - f x_star ≤ D * localDualNorm f x (gradient f x) := by
  have hx_star : x_star ∈ initialLevelSet f x₀ := isMinOn_mem_initialLevelSet hmin
  have hdiam : localNorm f x (x - x_star) ≤ D := hD.2 x hx x_star hx_star
  calc f x - f x_star
      ≤ ⟪gradient f x, x - x_star⟫_ℝ := hf.sub_le_inner_gradient x x_star
    _ ≤ |⟪gradient f x, x - x_star⟫_ℝ| := le_abs_self _
    _ ≤ localDualNorm f x (gradient f x) * localNorm f x (x - x_star) :=
        hf.abs_inner_le_localDualNorm_mul_localNorm x (gradient f x) (x - x_star)
    _ ≤ localDualNorm f x (gradient f x) * D :=
        mul_le_mul_of_nonneg_left hdiam (localDualNorm_nonneg f x (gradient f x))
    _ = D * localDualNorm f x (gradient f x) := mul_comm _ _

/-- Consecutive-iterate Hessian-change bound with parameter `0 < γ`: for all `k`,
`γ * ‖gradient f (x (k + 1))‖_{x (k + 1)}^{*2} ≤ ‖gradient f (x (k + 1))‖_{x k}^{*2}`. -/
def HasBoundedHessianChange (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ k : ℕ,
    γ * localDualNorm f (x (k + 1)) (gradient f (x (k + 1))) ^ 2 ≤
      localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2

lemma hasBoundedHessianChange_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (γ : ℝ) :
    HasBoundedHessianChange f x γ = (0 < γ ∧ ∀ k : ℕ,
      γ * localDualNorm f (x (k + 1)) (gradient f (x (k + 1))) ^ 2 ≤
        localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2) := by
  unfold HasBoundedHessianChange; rfl

@[grind =] lemma hasBoundedHessianChange_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {γ : ℝ} :
    HasBoundedHessianChange f x γ ↔ 0 < γ ∧ ∀ k : ℕ,
      γ * localDualNorm f (x (k + 1)) (gradient f (x (k + 1))) ^ 2 ≤
        localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 := by
  rw [hasBoundedHessianChange_def]

/-- Positivity `0 < γ` from `HasBoundedHessianChange f x γ`. -/
theorem HasBoundedHessianChange.pos {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {γ : ℝ} (hγ : HasBoundedHessianChange f x γ) :
    0 < γ := hγ.1

/-- Squared local-dual-norm comparison at step `k` from `HasBoundedHessianChange f x γ`. -/
theorem HasBoundedHessianChange.localDualNorm_sq_ge {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {γ : ℝ} (hγ : HasBoundedHessianChange f x γ) (k : ℕ) :
    γ * localDualNorm f (x (k + 1)) (gradient f (x (k + 1))) ^ 2 ≤
      localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 := hγ.2 k

/-- Square-root form `√γ * ‖gradient f (x (k + 1))‖_{x (k + 1)}^* ≤
‖gradient f (x (k + 1))‖_{x k}^*` of `HasBoundedHessianChange`. -/
theorem HasBoundedHessianChange.sqrt_mul_localDualNorm_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {γ : ℝ} (hγ : HasBoundedHessianChange f x γ) (k : ℕ) :
    Real.sqrt γ * localDualNorm f (x (k + 1)) (gradient f (x (k + 1))) ≤
      localDualNorm f (x k) (gradient f (x (k + 1))) := by
  have h := Real.sqrt_le_sqrt (hγ.localDualNorm_sq_ge k)
  rwa [Real.sqrt_mul hγ.pos.le,
    Real.sqrt_sq (localDualNorm_nonneg f (x (k + 1)) (gradient f (x (k + 1)))),
    Real.sqrt_sq (localDualNorm_nonneg f (x k) (gradient f (x (k + 1))))] at h

/-- Guarded quotient form of `HasBoundedHessianChange` when
`localDualNorm f (x (k + 1)) (gradient f (x (k + 1))) ≠ 0`. -/
theorem HasBoundedHessianChange.le_div_localDualNorm_sq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {γ : ℝ} (hγ : HasBoundedHessianChange f x γ) {k : ℕ}
    (hne : localDualNorm f (x (k + 1)) (gradient f (x (k + 1))) ≠ 0) :
    γ ≤ localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 /
      localDualNorm f (x (k + 1)) (gradient f (x (k + 1))) ^ 2 :=
  (le_div_iff₀ (sq_pos_of_ne_zero hne)).mpr (hγ.localDualNorm_sq_ge k)

end LevelSetAndHessianChange

/-! ### Polynomial weighted AM-GM and stepsize reparametrization lemmas -/

section AuxiliaryInequalities

/-- Weighted arithmetic-geometric mean bound for a sum of nonnegative real powers
`∑ k ∈ range (d_P + 1), a k * x ^ (b k)` with `0 ≤ b k ≤ p`, `0 < p`, and `0 ≤ x`. -/
theorem sum_rpow_le_const_add_rpow {d_P : ℕ} {a b : ℕ → ℝ} {p x : ℝ}
    (hp : 0 < p) (hx : 0 ≤ x)
    (ha : ∀ k ∈ Finset.range (d_P + 1), 0 ≤ a k)
    (hb : ∀ k ∈ Finset.range (d_P + 1), 0 ≤ b k ∧ b k ≤ p) :
    ∑ k ∈ Finset.range (d_P + 1), a k * x ^ (b k) ≤
      ((1 / p) * ∑ k ∈ Finset.range (d_P + 1), a k * (p - b k)) +
        ((1 / p) * ∑ k ∈ Finset.range (d_P + 1), a k * b k) * x ^ p := by
  have hterm : ∀ k ∈ Finset.range (d_P + 1),
      a k * x ^ (b k) ≤
        (1 / p) * (a k * (p - b k)) + ((1 / p) * (a k * b k)) * x ^ p := by
    intro k hk
    obtain ⟨hbk0, hbkp⟩ := hb k hk
    have hw1 : 0 ≤ (p - b k) / p := div_nonneg (sub_nonneg.mpr hbkp) hp.le
    have hw2 : 0 ≤ b k / p := div_nonneg hbk0 hp.le
    have hw_sum : (p - b k) / p + b k / p = 1 := by field_simp [hp.ne']; ring
    have hag := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 zero_le_one
      (Real.rpow_nonneg hx p) hw_sum
    have hlhs : (1 : ℝ) ^ ((p - b k) / p) * (x ^ p) ^ (b k / p) = x ^ (b k) := by
      rw [Real.one_rpow, one_mul, ← Real.rpow_mul hx, mul_div_cancel₀ (b k) hp.ne']
    rw [hlhs, mul_one] at hag
    have hmul := mul_le_mul_of_nonneg_left hag (ha k hk)
    calc a k * x ^ (b k)
        ≤ a k * ((p - b k) / p + b k / p * x ^ p) := hmul
      _ = (1 / p) * (a k * (p - b k)) + ((1 / p) * (a k * b k)) * x ^ p := by ring
  calc ∑ k ∈ Finset.range (d_P + 1), a k * x ^ (b k)
      ≤ ∑ k ∈ Finset.range (d_P + 1),
          ((1 / p) * (a k * (p - b k)) + ((1 / p) * (a k * b k)) * x ^ p) :=
        Finset.sum_le_sum hterm
    _ = ((1 / p) * ∑ k ∈ Finset.range (d_P + 1), a k * (p - b k)) +
          ((1 / p) * ∑ k ∈ Finset.range (d_P + 1), a k * b k) * x ^ p := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Stepsize-elimination inequality: for `0 < c₃`, `0 < δ`, and `0 ≤ g`, choosing
`c₃ ^ (1 / (1 + δ)) * g ^ (δ / (1 + δ)) ≤ θ` ensures `c₃ * ((1 / (1 + θ)) * g) ^ δ ≤ θ`. -/
theorem theta_ge_mul_stepsize_rpow {c₃ δ θ g : ℝ}
    (hc₃ : 0 < c₃) (hδ : 0 < δ) (hg : 0 ≤ g)
    (hθ : c₃ ^ (1 / (1 + δ)) * g ^ (δ / (1 + δ)) ≤ θ) :
    c₃ * ((1 / (1 + θ)) * g) ^ δ ≤ θ := by
  have h1δ : 0 < 1 + δ := by linarith
  have hθ_nonneg : 0 ≤ θ :=
    (mul_nonneg (Real.rpow_nonneg hc₃.le _) (Real.rpow_nonneg hg _)).trans hθ
  rcases eq_or_lt_of_le hg with rfl | hg_pos
  · rwa [mul_zero, Real.zero_rpow hδ.ne', mul_zero]
  · have hθ_pos : 0 < θ :=
      (mul_pos (Real.rpow_pos_of_pos hc₃ _) (Real.rpow_pos_of_pos hg_pos _)).trans_le hθ
    have hstep_le : (1 / (1 + θ)) * g ≤ g / θ := by
      calc (1 / (1 + θ)) * g
          ≤ (1 / θ) * g :=
            mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hθ_pos (by linarith)) hg
        _ = g / θ := by ring
    have hstep_nonneg : 0 ≤ (1 / (1 + θ)) * g :=
      mul_nonneg (div_nonneg zero_le_one (by linarith)) hg
    have hrpow_le : ((1 / (1 + θ)) * g) ^ δ ≤ g ^ δ / θ ^ δ := by
      calc ((1 / (1 + θ)) * g) ^ δ
          ≤ (g / θ) ^ δ := Real.rpow_le_rpow hstep_nonneg hstep_le hδ.le
        _ = g ^ δ / θ ^ δ := Real.div_rpow hg hθ_pos.le δ
    have hpow_θ : c₃ * g ^ δ ≤ θ * θ ^ δ := by
      have hbase_nonneg : 0 ≤ c₃ ^ (1 / (1 + δ)) * g ^ (δ / (1 + δ)) :=
        mul_nonneg (Real.rpow_nonneg hc₃.le _) (Real.rpow_nonneg hg _)
      have hpow := Real.rpow_le_rpow hbase_nonneg hθ h1δ.le
      rw [Real.mul_rpow (Real.rpow_nonneg hc₃.le _) (Real.rpow_nonneg hg _),
        ← Real.rpow_mul hc₃.le, ← Real.rpow_mul hg,
        one_div_mul_cancel h1δ.ne', div_mul_cancel₀ δ h1δ.ne', Real.rpow_one] at hpow
      have hθ_split : θ ^ (1 + δ) = θ * θ ^ δ := by
        rw [Real.rpow_add hθ_pos 1 δ, Real.rpow_one]
      rwa [hθ_split] at hpow
    have hθδ_pos : 0 < θ ^ δ := Real.rpow_pos_of_pos hθ_pos δ
    calc c₃ * ((1 / (1 + θ)) * g) ^ δ
        ≤ c₃ * (g ^ δ / θ ^ δ) := mul_le_mul_of_nonneg_left hrpow_le hc₃.le
      _ = (c₃ * g ^ δ) / θ ^ δ := (mul_div_assoc c₃ (g ^ δ) (θ ^ δ)).symm
      _ ≤ θ := (div_le_iff₀ hθδ_pos).mpr hpow_θ

/-- Specialization of `theta_ge_mul_stepsize_rpow` to `g = localDualNorm f x (gradient f x)`. -/
theorem localDualNorm_theta_ge_mul_stepsize_rpow {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {c₃ δ θ : ℝ} (hc₃ : 0 < c₃) (hδ : 0 < δ)
    (hθ : c₃ ^ (1 / (1 + δ)) * localDualNorm f x (gradient f x) ^ (δ / (1 + δ)) ≤ θ) :
    c₃ * ((1 / (1 + θ)) * localDualNorm f x (gradient f x)) ^ δ ≤ θ :=
  theta_ge_mul_stepsize_rpow hc₃ hδ (localDualNorm_nonneg f x (gradient f x)) hθ

end AuxiliaryInequalities

/-! ### Sanity witness -/

section SanityWitness

/-- The canonical quadratic objective `x ↦ (1 / 2) * ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin d)`
satisfies `HasPosDefHessian`. -/
theorem hasPosDefHessian_half_norm_sq {d : ℕ} :
    HasPosDefHessian (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  have hc : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  have hH : ∀ x : EuclideanSpace ℝ (Fin d),
      IsPosDefCLM (gradHessian (fun w : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) x) := by
    intro x
    rw [(gradHessian_half_norm_sq x).2]
    exact isPosDefCLM_id
  exact ⟨hc, (strictConvexOn_of_contDiff_isPosDefCLM hc hH).convexOn, hH⟩

end SanityWitness

end Papers.arxiv_2405_18926
