module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Yury Polyanskiy, Philippe
   Rigollet, "Clustering in Causal Attention Masking", arXiv:2411.04990 (v1),
   https://arxiv.org/abs/2411.04990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2411_04990.Defs
public import Papers.arxiv_2411_04990.InteractionPotential
public import Papers.arxiv_2411_04990.StrongRenyi

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Fixed-Center Causal Attention Dynamics: Analytic Foundations

Analytic foundations, interaction-potential estimates, circular wrapping, and isolated 1D
critical points for causal attention dynamics with frozen tokens (`Theorem \ref{thm:fixed_centers}`
and `Remark \ref{rem:interaction}`) from Karagodin, Polyanskiy, and Rigollet (`arXiv:2411.04990v1`).

## Main declarations

- `Papers.«arxiv-2411.04990».fixedCentersZ`, `fixedCentersField`, `fixedCentersE`: normalizing
  denominator, vector field, and scaled sequential energy functional for frozen centers.
- `Papers.«arxiv-2411.04990».tauStar_lt_rpow_neg_half_of_four_div_pi_sq`,
  `strictAntiOn_interactionG_Icc_tauStar`, `strictMonoOn_interactionG_two_inv_sqrt_pi`,
  `interactionH_sub_mul_interactionG_ge_tauStar`, `interactionH_cluster_lower_bound`: analytic
  estimates on `interactionH` and `interactionG` on $(0, \infty)$ and $(4/\pi^2, \infty)$.
- `Papers.«arxiv-2411.04990».wrapAngle`, `sphericalDist_polarSphere2D_eq_abs_wrapAngle`,
  `polarSphere2D_eq_iff_wrapAngle_zero`: canonical circular representative and spherical geodesic
  distance identity.
- `Papers.«arxiv-2411.04990».fixedCentersE_isolated_critPts`: isolatedness of 1D critical points.

## Source correspondence & errata

Corresponds to `main_arxiv.tex` (`arXiv:2411.04990v1`), lines
721–746, 781–794, and 1681–1752. Note that `fixedCentersE` includes the $-\beta^{-1}$ scaling
omitted in line 1686 (`neg_inv_Z_mul_deriv_fixedCentersE_eq_field`).
-/

public section

namespace Papers.arxiv_2411_04990

open Filter MeasureTheory Metric Real Set Topology
open scoped BigOperators ContDiff NNReal

/-! ### Section 1: Fixed-Centers System Definitions and Derivatives -/

section FixedCentersDefs

/-- Normalizing denominator $Z_k(\phi) = \sum_{j \le k} e^{\beta(\cos(\phi_k - \phi_j) - 1)} +
\sum_{j=1}^m a_j e^{\beta(\cos(\phi_k - \theta_j) - 1)}$ for the fixed-centers system. -/
noncomputable def fixedCentersZ {m n : ℕ} (β : ℝ) (θ a : Fin m → ℝ) (φ : Fin n → ℝ)
    (k : Fin n) : ℝ :=
  ∑ j ∈ Finset.Iic k, Real.exp (β * (Real.cos (φ k - φ j) - 1)) +
    ∑ j : Fin m, a j * Real.exp (β * (Real.cos (φ k - θ j) - 1))

theorem fixedCentersZ_def {m n : ℕ} (β : ℝ) (θ a : Fin m → ℝ) (φ : Fin n → ℝ) (k : Fin n) :
    fixedCentersZ β θ a φ k =
      ∑ j ∈ Finset.Iic k, Real.exp (β * (Real.cos (φ k - φ j) - 1)) +
        ∑ j : Fin m, a j * Real.exp (β * (Real.cos (φ k - θ j) - 1)) := by rw [fixedCentersZ]

@[simp, grind =]
theorem fixedCentersZ_apply {m n : ℕ} (β : ℝ) (θ a : Fin m → ℝ) (φ : Fin n → ℝ) (k : Fin n) :
    fixedCentersZ β θ a φ k =
      ∑ j ∈ Finset.Iic k, Real.exp (β * (Real.cos (φ k - φ j) - 1)) +
        ∑ j : Fin m, a j * Real.exp (β * (Real.cos (φ k - θ j) - 1)) := by rw [fixedCentersZ]

/-- Fixed-centers causal attention vector field on $\mathbb{R}^n$:
$\dot{\phi}_k = Z_k^{-1} (\sum_{j \le k} h(\phi_j - \phi_k) +
\sum_{j=1}^m a_j h(\theta_j - \phi_k))$. -/
noncomputable def fixedCentersField {m n : ℕ} (β : ℝ) (θ a : Fin m → ℝ) (φ : Fin n → ℝ)
    (k : Fin n) : ℝ :=
  (fixedCentersZ β θ a φ k)⁻¹ *
    (∑ j ∈ Finset.Iic k, interactionH β (φ j - φ k) +
      ∑ j : Fin m, a j * interactionH β (θ j - φ k))

theorem fixedCentersField_def {m n : ℕ} (β : ℝ) (θ a : Fin m → ℝ) (φ : Fin n → ℝ) (k : Fin n) :
    fixedCentersField β θ a φ k =
      (fixedCentersZ β θ a φ k)⁻¹ *
        (∑ j ∈ Finset.Iic k, interactionH β (φ j - φ k) +
          ∑ j : Fin m, a j * interactionH β (θ j - φ k)) := by rw [fixedCentersField]

@[simp, grind =]
theorem fixedCentersField_apply {m n : ℕ} (β : ℝ) (θ a : Fin m → ℝ) (φ : Fin n → ℝ)
    (k : Fin n) :
    fixedCentersField β θ a φ k =
      (fixedCentersZ β θ a φ k)⁻¹ *
        (∑ j ∈ Finset.Iic k, interactionH β (φ j - φ k) +
          ∑ j : Fin m, a j * interactionH β (θ j - φ k)) := by rw [fixedCentersField]

/-- Scaled sequential energy functional $E_k(\phi)$ for the fixed-centers system. -/
noncomputable def fixedCentersE {m n : ℕ} (β : ℝ) (θ a : Fin m → ℝ) (k : Fin n)
    (φ : Fin n → ℝ) : ℝ :=
  -β⁻¹ *
    (∑ j ∈ Finset.Iio k, Real.exp (β * (Real.cos (φ k - φ j) - 1)) +
      ∑ j : Fin m, a j * Real.exp (β * (Real.cos (φ k - θ j) - 1)))

theorem fixedCentersE_def {m n : ℕ} (β : ℝ) (θ a : Fin m → ℝ) (k : Fin n) (φ : Fin n → ℝ) :
    fixedCentersE β θ a k φ =
      -β⁻¹ *
        (∑ j ∈ Finset.Iio k, Real.exp (β * (Real.cos (φ k - φ j) - 1)) +
          ∑ j : Fin m, a j * Real.exp (β * (Real.cos (φ k - θ j) - 1))) := by rw [fixedCentersE]

@[simp, grind =]
theorem fixedCentersE_apply {m n : ℕ} (β : ℝ) (θ a : Fin m → ℝ) (k : Fin n) (φ : Fin n → ℝ) :
    fixedCentersE β θ a k φ =
      -β⁻¹ *
        (∑ j ∈ Finset.Iio k, Real.exp (β * (Real.cos (φ k - φ j) - 1)) +
          ∑ j : Fin m, a j * Real.exp (β * (Real.cos (φ k - θ j) - 1))) := by rw [fixedCentersE]

/-- When all weights `a j` are nonnegative, `1 ≤ fixedCentersZ β θ a φ k`. -/
theorem one_le_fixedCentersZ {m n : ℕ} (β : ℝ) (θ : Fin m → ℝ) {a : Fin m → ℝ}
    (ha : ∀ j : Fin m, 0 ≤ a j) (φ : Fin n → ℝ) (k : Fin n) :
    1 ≤ fixedCentersZ β θ a φ k := by
  rw [fixedCentersZ_apply]
  have h1 : (1 : ℝ) ≤ ∑ j ∈ Finset.Iic k, Real.exp (β * (Real.cos (φ k - φ j) - 1)) :=
    (by simp : (1 : ℝ) = Real.exp (β * (Real.cos (φ k - φ k) - 1))).trans_le
      (Finset.single_le_sum (f := fun j ↦ Real.exp (β * (Real.cos (φ k - φ j) - 1)))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_Iic.mpr le_rfl))
  have h2 : 0 ≤ ∑ j : Fin m, a j * Real.exp (β * (Real.cos (φ k - θ j) - 1)) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j) (Real.exp_pos _).le
  linarith

/-- When all weights `a j` are nonnegative, `0 < fixedCentersZ β θ a φ k`. -/
theorem fixedCentersZ_pos {m n : ℕ} (β : ℝ) (θ : Fin m → ℝ) {a : Fin m → ℝ}
    (ha : ∀ j : Fin m, 0 ≤ a j) (φ : Fin n → ℝ) (k : Fin n) :
    0 < fixedCentersZ β θ a φ k :=
  zero_lt_one.trans_le (one_le_fixedCentersZ β θ ha φ k)

/-- For `0 ≤ β` and nonnegative weights `a j`, `fixedCentersZ β θ a φ k ≤ n + ∑ j, a j`. -/
theorem fixedCentersZ_le_total {m n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (θ : Fin m → ℝ) {a : Fin m → ℝ}
    (ha : ∀ j : Fin m, 0 ≤ a j) (φ : Fin n → ℝ) (k : Fin n) :
    fixedCentersZ β θ a φ k ≤ (n : ℝ) + ∑ j : Fin m, a j := by
  rw [fixedCentersZ_apply]
  have hexp : ∀ u : ℝ, Real.exp (β * (Real.cos u - 1)) ≤ 1 := fun u ↦
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ (by linarith [Real.cos_le_one u]))
  refine add_le_add ((Finset.sum_le_sum fun _ _ ↦ hexp _).trans ?_)
    (Finset.sum_le_sum fun j _ ↦ (mul_le_mul_of_nonneg_left (hexp _) (ha j)).trans_eq (mul_one _))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_le_univ (Finset.Iic k)).trans_eq (Fintype.card_fin n)

/-- Dropping the diagonal `j = k` term from `fixedCentersField`. -/
theorem fixedCentersField_eq_sum_Iio {m n : ℕ} (β : ℝ) (θ a : Fin m → ℝ) (φ : Fin n → ℝ)
    (k : Fin n) :
    fixedCentersField β θ a φ k = (fixedCentersZ β θ a φ k)⁻¹ *
      (∑ j ∈ Finset.Iio k, interactionH β (φ j - φ k) +
        ∑ j : Fin m, a j * interactionH β (θ j - φ k)) := by
  rw [fixedCentersField_apply]; congr 2
  rw [show Finset.Iic k = insert k (Finset.Iio k) by ext j; simp [le_iff_eq_or_lt],
    Finset.sum_insert (by simp), sub_self, interactionH_zero, zero_add]

private lemma cos_update_sub_update {n : ℕ} (k i j : Fin n) (φ : Fin n → ℝ) :
    Real.cos (Function.update φ i (φ i + 2 * Real.pi) k -
        Function.update φ i (φ i + 2 * Real.pi) j) = Real.cos (φ k - φ j) := by
  by_cases hki : k = i <;> by_cases hji : j = i
  · subst hki; simp [hji]
  · subst hki; simp only [Function.update_self, Function.update_of_ne hji]
    rw [show φ k + 2 * Real.pi - φ j = (φ k - φ j) + 2 * Real.pi by ring, Real.cos_add_two_pi]
  · subst hji; simp only [Function.update_of_ne hki, Function.update_self]
    rw [show φ k - (φ j + 2 * Real.pi) = (φ k - φ j) - 2 * Real.pi by ring, Real.cos_sub_two_pi]
  · simp [hki, hji]

private lemma cos_update_sub_const {n : ℕ} (k i : Fin n) (φ : Fin n → ℝ) (c : ℝ) :
    Real.cos (Function.update φ i (φ i + 2 * Real.pi) k - c) = Real.cos (φ k - c) := by
  by_cases hki : k = i
  · subst hki; simp only [Function.update_self]
    rw [show φ k + 2 * Real.pi - c = (φ k - c) + 2 * Real.pi by ring, Real.cos_add_two_pi]
  · simp [hki]

/-- Coordinatewise $2\pi$-periodicity of `fixedCentersE`. -/
theorem fixedCentersE_per {m n : ℕ} (β : ℝ) (θ a : Fin m → ℝ) (k i : Fin n) (φ : Fin n → ℝ) :
    fixedCentersE β θ a k (Function.update φ i (φ i + 2 * Real.pi)) =
      fixedCentersE β θ a k φ := by
  simp only [fixedCentersE_apply]
  refine congrArg (-β⁻¹ * ·) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j _ ↦ by rw [cos_update_sub_update])
    (Finset.sum_congr rfl fun j _ ↦ by rw [cos_update_sub_const]))

/-- Coordinatewise $2\pi$-periodicity of `fixedCentersZ`. -/
theorem fixedCentersZ_per {m n : ℕ} (β : ℝ) (θ a : Fin m → ℝ) (k i : Fin n) (φ : Fin n → ℝ) :
    fixedCentersZ β θ a (Function.update φ i (φ i + 2 * Real.pi)) k =
      fixedCentersZ β θ a φ k := by
  simp only [fixedCentersZ_apply]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by rw [cos_update_sub_update])
    (Finset.sum_congr rfl fun j _ ↦ by rw [cos_update_sub_const])

/-- Coordinatewise $2\pi$-periodicity of `fixedCentersField`. -/
theorem fixedCentersField_per {m n : ℕ} (β : ℝ) (θ a : Fin m → ℝ) (i : Fin n) (φ : Fin n → ℝ)
    (k : Fin n) :
    fixedCentersField β θ a (Function.update φ i (φ i + 2 * Real.pi)) k =
      fixedCentersField β θ a φ k := by
  simp only [fixedCentersField_apply, fixedCentersZ_per]; congr 2
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i <;> by_cases hki : k = i
    · subst hji; simp [hki]
    · subst hji; simp only [Function.update_self, Function.update_of_ne hki]
      rw [show φ j + 2 * Real.pi - φ k = (φ j - φ k) + 2 * Real.pi by ring, interactionH_periodic]
    · subst hki; simp only [Function.update_of_ne hji, Function.update_self]
      rw [show φ j - (φ k + 2 * Real.pi) = (φ j - φ k) + (-1 : ℤ) • (2 * Real.pi) by simp; ring,
        (interactionH_periodic β).zsmul (-1)]
    · simp [hji, hki]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hki : k = i
    · subst hki; simp only [Function.update_self]
      rw [show θ j - (φ k + 2 * Real.pi) = (θ j - φ k) + (-1 : ℤ) • (2 * Real.pi) by simp; ring,
        (interactionH_periodic β).zsmul (-1)]
    · simp [hki]

/-- Causality of `fixedCentersE`: `fixedCentersE β θ a k φ` depends only on `φ j` for `j ≤ k`. -/
theorem fixedCentersE_causal {m n : ℕ} (β : ℝ) (θ a : Fin m → ℝ) (k : Fin n) (φ ψ : Fin n → ℝ)
    (h : ∀ j : Fin n, j ≤ k → φ j = ψ j) : fixedCentersE β θ a k φ = fixedCentersE β θ a k ψ := by
  simp only [fixedCentersE_apply]
  refine congrArg (-β⁻¹ * ·) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j hj ↦ by rw [h k le_rfl, h j (Finset.mem_Iio.mp hj).le])
    (Finset.sum_congr rfl fun j _ ↦ by rw [h k le_rfl]))

/-- Causality of `fixedCentersZ`: `fixedCentersZ β θ a φ k` depends only on `φ j` for `j ≤ k`. -/
theorem fixedCentersZ_causal {m n : ℕ} (β : ℝ) (θ a : Fin m → ℝ) (k : Fin n) (φ ψ : Fin n → ℝ)
    (h : ∀ j : Fin n, j ≤ k → φ j = ψ j) : fixedCentersZ β θ a φ k = fixedCentersZ β θ a ψ k := by
  simp only [fixedCentersZ_apply]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j hj ↦ by rw [h k le_rfl, h j (Finset.mem_Iic.mp hj)])
    (Finset.sum_congr rfl fun j _ ↦ by rw [h k le_rfl])

/-- Causality of `fixedCentersField`: `fixedCentersField β θ a φ k` depends only on `j ≤ k`. -/
theorem fixedCentersField_causal {m n : ℕ} (β : ℝ) (θ a : Fin m → ℝ) (k : Fin n)
    (φ ψ : Fin n → ℝ) (h : ∀ j : Fin n, j ≤ k → φ j = ψ j) :
    fixedCentersField β θ a φ k = fixedCentersField β θ a ψ k := by
  simp only [fixedCentersField_apply, fixedCentersZ_causal β θ a k φ ψ h]; congr 2
  · refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [h j (Finset.mem_Iic.mp hj), h k le_rfl]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [h k le_rfl]

/-- Smoothness (`ContDiff ℝ ∞`) of `fixedCentersE β θ a k`. -/
theorem fixedCentersE_contDiff {m n : ℕ} (β : ℝ) (θ a : Fin m → ℝ) (k : Fin n) :
    ContDiff ℝ ∞ (fixedCentersE β θ a k) := by
  have hc : ∀ j : Fin n, ContDiff ℝ ∞ fun φ : Fin n → ℝ ↦ φ j := fun j ↦
    contDiff_pi.mp contDiff_id j
  rw [show fixedCentersE β θ a k = _ from funext (fixedCentersE_apply β θ a k)]
  exact contDiff_const.mul ((ContDiff.sum fun j _ ↦ (((hc k).sub (hc j)).cos.sub
    contDiff_const).const_smul β |>.exp).add (ContDiff.sum fun j _ ↦ contDiff_const.mul
    ((((hc k).sub contDiff_const).cos.sub contDiff_const).const_smul β |>.exp)))

/-- Smoothness (`ContDiff ℝ ∞`) of `fun φ ↦ fixedCentersZ β θ a φ k`. -/
theorem fixedCentersZ_contDiff {m n : ℕ} (β : ℝ) (θ a : Fin m → ℝ) (k : Fin n) :
    ContDiff ℝ ∞ (fun φ : Fin n → ℝ ↦ fixedCentersZ β θ a φ k) := by
  have hc : ∀ j : Fin n, ContDiff ℝ ∞ fun φ : Fin n → ℝ ↦ φ j := fun j ↦
    contDiff_pi.mp contDiff_id j
  rw [show (fun φ : Fin n → ℝ ↦ fixedCentersZ β θ a φ k) = _ from
    funext fun φ ↦ fixedCentersZ_apply β θ a φ k]
  exact (ContDiff.sum fun j _ ↦ (((hc k).sub (hc j)).cos.sub
    contDiff_const).const_smul β |>.exp).add (ContDiff.sum fun j _ ↦ contDiff_const.mul
    ((((hc k).sub contDiff_const).cos.sub contDiff_const).const_smul β |>.exp))

/-- Coordinate derivative of `s ↦ fixedCentersE β θ a k (Function.update φ k s)` at `x : ℝ`. -/
theorem hasDerivAt_fixedCentersE_update {m n : ℕ} {β : ℝ} (hβ : β ≠ 0) (θ a : Fin m → ℝ)
    (φ : Fin n → ℝ) (k : Fin n) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fixedCentersE β θ a k (Function.update φ k s))
      (-(∑ j ∈ Finset.Iio k, interactionH β (φ j - x) +
          ∑ j : Fin m, a j * interactionH β (θ j - x))) x := by
  have hfun : (fun s : ℝ ↦ fixedCentersE β θ a k (Function.update φ k s)) =
      fun s : ℝ ↦ -β⁻¹ *
        (∑ j ∈ Finset.Iio k, Real.exp (β * (Real.cos (s - φ j) - 1)) +
          ∑ j : Fin m, a j * Real.exp (β * (Real.cos (s - θ j) - 1))) := by
    ext s; rw [fixedCentersE_apply, Function.update_self]
    refine congrArg (-β⁻¹ * ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ ?_) rfl)
    rw [Function.update_of_ne (Finset.mem_Iio.mp hj).ne]
  rw [hfun]
  have hterm : ∀ α : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (β * (Real.cos (s - α) - 1)))
      (β * interactionH β (α - x)) x := fun α ↦ by
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (s - α) - 1) (-Real.sin (x - α)) x := by
      simpa using ((Real.hasDerivAt_cos (x - α)).comp x ((hasDerivAt_id x).sub_const α)).sub_const 1
    refine ((Real.hasDerivAt_exp _).comp x (hcos.const_mul β)).congr_deriv ?_
    rw [interactionH_apply,
      show Real.cos (x - α) = Real.cos (α - x) by rw [← Real.cos_neg]; ring_nf,
      show -Real.sin (x - α) = Real.sin (α - x) by rw [← Real.sin_neg]; ring_nf]; ring
  have hsum1 := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.Iio k) ↦ hterm (φ j)
  have hsum2 := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ (hterm (θ j)).const_mul (a j)
  refine ((hsum1.add hsum2).const_mul (-β⁻¹)).congr_deriv ?_
  rw [← Finset.mul_sum, show (∑ j : Fin m, a j * (β * interactionH β (θ j - x))) =
      β * ∑ j : Fin m, a j * interactionH β (θ j - x) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  field_simp [hβ]

/-- Gradient-like identity for `fixedCentersField` (`β > 0`). -/
theorem neg_inv_Z_mul_deriv_fixedCentersE_eq_field {m n : ℕ} {β : ℝ} (hβ : 0 < β)
    (θ a : Fin m → ℝ) (φ : Fin n → ℝ) (k : Fin n) :
    -(fixedCentersZ β θ a φ k)⁻¹ *
        deriv (fun s : ℝ ↦ fixedCentersE β θ a k (Function.update φ k s)) (φ k) =
      fixedCentersField β θ a φ k := by
  rw [(hasDerivAt_fixedCentersE_update hβ.ne' θ a φ k (φ k)).deriv, fixedCentersField_eq_sum_Iio]
  ring

/-- Diagonal Jacobian derivative formula at a critical point `fixedCentersField β θ a φ k = 0`. -/
theorem deriv_fixedCentersField_diag_of_zero {m n : ℕ} (β : ℝ) (θ a : Fin m → ℝ) (φ : Fin n → ℝ)
    (k : Fin n) (hz : fixedCentersZ β θ a φ k ≠ 0) (hcrit : fixedCentersField β θ a φ k = 0) :
    HasDerivAt (fun s : ℝ ↦ fixedCentersField β θ a (Function.update φ k s) k)
      (-(fixedCentersZ β θ a φ k)⁻¹ *
        (∑ j ∈ Finset.Iio k, interactionG β (φ k - φ j) +
          ∑ j : Fin m, a j * interactionG β (φ k - θ j))) (φ k) := by
  let Zs : ℝ → ℝ := fun s ↦ fixedCentersZ β θ a (Function.update φ k s) k
  let Ns : ℝ → ℝ := fun s ↦
    ∑ j ∈ Finset.Iio k, interactionH β (φ j - s) + ∑ j : Fin m, a j * interactionH β (θ j - s)
  have hfun : (fun s : ℝ ↦ fixedCentersField β θ a (Function.update φ k s) k) =
      fun s : ℝ ↦ (Zs s)⁻¹ * Ns s := by
    ext s; simp only [Zs, Ns, fixedCentersField_eq_sum_Iio, Function.update_self]
    refine congrArg ((fixedCentersZ β θ a (Function.update φ k s) k)⁻¹ * ·)
      (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ ?_) rfl)
    rw [Function.update_of_ne (Finset.mem_Iio.mp hj).ne]
  have hZs_diff : DifferentiableAt ℝ Zs (φ k) := by
    have hsplit : Zs = fun s : ℝ ↦ (1 : ℝ) +
        (∑ j ∈ Finset.Iio k, Real.exp (β * (Real.cos (s - φ j) - 1)) +
          ∑ j : Fin m, a j * Real.exp (β * (Real.cos (s - θ j) - 1))) := by
      ext s; simp only [Zs, fixedCentersZ_apply]
      rw [show Finset.Iic k = insert k (Finset.Iio k) by ext j; simp [le_iff_eq_or_lt],
        Finset.sum_insert (by simp), Function.update_self, sub_self, Real.cos_zero,
        sub_self, mul_zero, Real.exp_zero, add_assoc]
      refine congrArg (1 + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ ?_) rfl)
      rw [Function.update_of_ne (Finset.mem_Iio.mp hj).ne]
    rw [hsplit]; fun_prop
  have hZ_inv : HasDerivAt (fun s : ℝ ↦ (Zs s)⁻¹) (-deriv Zs (φ k) / Zs (φ k) ^ 2) (φ k) :=
    hZs_diff.hasDerivAt.inv (by simpa [Zs] using hz)
  have hN_term : ∀ α : ℝ, HasDerivAt (fun s : ℝ ↦ interactionH β (α - s))
      (-interactionG β (φ k - α)) (φ k) := fun α ↦ by
    refine ((hasDerivAt_interactionH β (α - φ k)).comp (φ k)
      ((hasDerivAt_const (φ k) α).sub (hasDerivAt_id (φ k)))).congr_deriv ?_
    rw [← interactionG_eq, ← interactionG_neg, show -(α - φ k) = φ k - α by ring]; ring
  have hNs : HasDerivAt Ns (-(∑ j ∈ Finset.Iio k, interactionG β (φ k - φ j) +
      ∑ j : Fin m, a j * interactionG β (φ k - θ j))) (φ k) := by
    have hs1 : HasDerivAt (fun s ↦ ∑ j ∈ Finset.Iio k, interactionH β (φ j - s))
        (∑ j ∈ Finset.Iio k, -interactionG β (φ k - φ j)) (φ k) :=
      HasDerivAt.fun_sum fun j _ ↦ hN_term (φ j)
    have hs2 : HasDerivAt (fun s ↦ ∑ j : Fin m, a j * interactionH β (θ j - s))
        (∑ j : Fin m, a j * (-interactionG β (φ k - θ j))) (φ k) :=
      HasDerivAt.fun_sum fun j _ ↦ (hN_term (θ j)).const_mul (a j)
    refine (hs1.add hs2).congr_deriv ?_
    simp only [Finset.sum_neg_distrib, mul_neg]; ring
  have hN0 : Ns (φ k) = 0 := by
    have h0 := hcrit; rw [fixedCentersField_eq_sum_Iio] at h0
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hz)
  have hZ_eq : Zs (φ k) = fixedCentersZ β θ a φ k := by simp [Zs]
  rw [hfun]; refine (hZ_inv.mul hNs).congr_deriv ?_; rw [hZ_eq, hN0]; ring

end FixedCentersDefs

/-! ### Section 2: Interaction Potential Extensions and Repaired L1718 Lower Bound -/

section InteractionPotentialExtensions

private lemma cos_lt_taylor4_pos {x : ℝ} (hx : 0 < x) :
    Real.cos x < 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hmono : StrictMonoOn f (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ by
      rw [interior_Ici] at ht
      rw [show deriv f t = Real.sin t - (t - t ^ 3 / 6) by simp (disch := fun_prop) [f]; ring]
      exact sub_pos.mpr (Real.sin_gt_sub_cube ht)
  have h0 : f 0 < f x := hmono (by simp) hx.le hx
  linarith [show f 0 = 0 by simp [f], show f x = 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x from rfl]

private lemma quad_cos_tauStar_eq {β : ℝ} (hβ : 0 < β) :
    β * Real.cos (tauStar β) ^ 2 + Real.cos (tauStar β) - β = 0 := by
  have hsq : Real.sqrt (β ^ 2 * 4 + 1) ^ 2 = β ^ 2 * 4 + 1 := Real.sq_sqrt (by positivity)
  rw [cos_tauStar]; field_simp [hβ.ne']; nlinarith [hsq]

/-- Generalization of `tauStar_lt_inv_sqrt` to all `β > 4 / π ^ 2`. -/
theorem tauStar_lt_inv_sqrt_of_four_div_pi_sq {β : ℝ} (hβ : 4 / Real.pi ^ 2 < β) :
    tauStar β < (Real.sqrt β)⁻¹ := by
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ
  set z : ℝ := (Real.sqrt β)⁻¹
  have hz_pos : 0 < z := inv_pos.mpr (Real.sqrt_pos.mpr hβ_pos)
  have hz_sq : z ^ 2 = β⁻¹ := by rw [inv_pow, Real.sq_sqrt hβ_pos.le]
  have hz_lt_pi2 : z < Real.pi / 2 := by
    have hsq : z ^ 2 < (Real.pi / 2) ^ 2 := by
      rw [hz_sq, inv_lt_comm₀ hβ_pos (by positivity)]
      rwa [show ((Real.pi / 2) ^ 2)⁻¹ = 4 / Real.pi ^ 2 by field_simp; ring]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hz_pi : z ∈ Set.Icc 0 Real.pi := ⟨hz_pos.le, by linarith [Real.pi_pos]⟩
  have htau := tauStar_mem_Ioo_zero_pi β
  have htau_pi : tauStar β ∈ Set.Icc 0 Real.pi := ⟨htau.1.le, htau.2.le⟩
  have hz_four : z ^ 4 = (β ^ 2)⁻¹ := by rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, hz_sq, ← inv_pow]
  have hcos_z : Real.cos z < 1 - z ^ 2 / 2 + z ^ 4 / 24 := cos_lt_taylor4_pos hz_pos
  have hcos_lt : Real.cos z < Real.cos (tauStar β) := by
    rw [cos_tauStar]
    have hpoly : 2 * β * (1 - z ^ 2 / 2 + z ^ 4 / 24) = 2 * β - 1 + (12 * β)⁻¹ := by
      rw [hz_sq, hz_four]; field_simp [hβ_pos.ne']; ring
    have hβ_lb : (2 / 5 : ℝ) < β := by
      have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
      exact ((lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr (by linarith)).trans hβ
    have hsq_lt : (2 * β + (12 * β)⁻¹) ^ 2 < 4 * β ^ 2 + 1 := by
      have hsimp : (2 * β + (12 * β)⁻¹) ^ 2 = 4 * β ^ 2 + 1 / 3 + (144 * β ^ 2)⁻¹ := by
        field_simp [hβ_pos.ne']; ring
      rw [hsimp]
      have hinv : (144 * β ^ 2)⁻¹ < (23 : ℝ)⁻¹ :=
        inv_strictAnti₀ (by norm_num) (by nlinarith)
      linarith
    have hmul : 2 * β * Real.cos z < -1 + Real.sqrt (4 * β ^ 2 + 1) := by
      have h1 := mul_lt_mul_of_pos_left hcos_z (show 0 < 2 * β by linarith)
      linarith [Real.lt_sqrt_of_sq_lt hsq_lt]
    rwa [lt_div_iff₀ (by linarith), mul_comm (Real.cos z) (2 * β)]
  by_contra hle; push Not at hle
  linarith [Real.strictAntiOn_cos.antitoneOn hz_pi htau_pi hle]

/-- Generalization of `tauStar_lt_rpow_neg_half` to all `β > 4 / π ^ 2`. -/
theorem tauStar_lt_rpow_neg_half_of_four_div_pi_sq {β : ℝ} (hβ : 4 / Real.pi ^ 2 < β) :
    tauStar β < β ^ (-1 / 2 : ℝ) := by
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hβ_pos.le, ← Real.sqrt_eq_rpow]
  exact tauStar_lt_inv_sqrt_of_four_div_pi_sq hβ

/-- Explicit derivative of `interactionG β`. -/
theorem hasDerivAt_interactionG (β x : ℝ) :
    HasDerivAt (interactionG β)
      (-Real.exp (β * (Real.cos x - 1)) * Real.sin x *
        (β ^ 2 * Real.cos x ^ 2 + 3 * β * Real.cos x + 1 - β ^ 2)) x := by
  rw [show interactionG β = _ from funext (interactionG_eq_cos β)]
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (β * (Real.cos t - 1)))
      (Real.exp (β * (Real.cos x - 1)) * (β * (-Real.sin x))) x :=
    (Real.hasDerivAt_exp _).comp x (((Real.hasDerivAt_cos x).sub_const 1).const_mul β)
  have hpoly : HasDerivAt (fun t : ℝ ↦ β * Real.cos t ^ 2 + Real.cos t - β)
      (β * (2 * Real.cos x * (-Real.sin x)) + (-Real.sin x)) x :=
    (((((Real.hasDerivAt_cos x).fun_pow 2).const_mul β).fun_add
      (Real.hasDerivAt_cos x)).sub_const β).congr_deriv (by ring)
  exact (hexp.mul hpoly).congr_deriv (by ring)

/-- Closed-form derivative `deriv (interactionG β) x`. -/
theorem deriv_interactionG_eq (β x : ℝ) :
    deriv (interactionG β) x =
      -Real.exp (β * (Real.cos x - 1)) * Real.sin x *
        (β ^ 2 * Real.cos x ^ 2 + 3 * β * Real.cos x + 1 - β ^ 2) :=
  (hasDerivAt_interactionG β x).deriv

/-- For `0 < β`, `deriv (interactionG β) x < 0` on `(0, tauStar β)`. -/
theorem deriv_interactionG_neg_of_Ioo_tauStar {β x : ℝ} (hβ : 0 < β)
    (hx : x ∈ Set.Ioo 0 (tauStar β)) :
    deriv (interactionG β) x < 0 := by
  rw [deriv_interactionG_eq]
  have htau := tauStar_mem_Ioo hβ
  have hcos_lt : Real.cos (tauStar β) < Real.cos x :=
    Real.strictAntiOn_cos ⟨hx.1.le, by linarith [hx.2, htau.2, Real.pi_pos]⟩
      ⟨htau.1.le, by linarith [htau.2, Real.pi_pos]⟩ hx.2
  have hcos_tau_pos : 0 < Real.cos (tauStar β) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [htau.1, Real.pi_pos], htau.2⟩
  have hpoly_tau : β ^ 2 * Real.cos (tauStar β) ^ 2 + 3 * β * Real.cos (tauStar β) + 1 - β ^ 2 =
      2 * β * Real.cos (tauStar β) + 1 := by
    linear_combination β * quad_cos_tauStar_eq hβ
  have hcos_sq : Real.cos (tauStar β) ^ 2 < Real.cos x ^ 2 := by nlinarith
  have hpoly : 0 < β ^ 2 * Real.cos x ^ 2 + 3 * β * Real.cos x + 1 - β ^ 2 := by
    nlinarith [sq_nonneg β, mul_pos hβ hcos_tau_pos]
  have hsin : 0 < Real.sin x :=
    Real.sin_pos_of_mem_Ioo ⟨hx.1, by linarith [hx.2, htau.2, Real.pi_pos]⟩
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos _)) hsin) hpoly

/-- For `0 < β`, `interactionG β` is strictly decreasing on `[0, tauStar β]`. -/
theorem strictAntiOn_interactionG_Icc_tauStar {β : ℝ} (hβ : 0 < β) :
    StrictAntiOn (interactionG β) (Set.Icc 0 (tauStar β)) :=
  strictAntiOn_of_deriv_neg (convex_Icc 0 (tauStar β))
    (by rw [show interactionG β = _ from funext (interactionG_eq β)]; fun_prop)
    fun _ hx ↦ deriv_interactionG_neg_of_Ioo_tauStar hβ
      ((interior_Icc (a := (0 : ℝ)) (b := tauStar β)) ▸ hx)

private lemma poly_interactionG_two_inv_sqrt_neg {β : ℝ} (hβ : 4 / Real.pi ^ 2 < β) :
    let x₀ : ℝ := 2 * β ^ (-1 / 2 : ℝ)
    β ^ 2 * Real.cos x₀ ^ 2 + 3 * β * Real.cos x₀ + 1 - β ^ 2 < 0 := by
  dsimp only
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ
  set x₀ : ℝ := 2 * β ^ (-1 / 2 : ℝ)
  have hx₀_eq : x₀ = 2 * (Real.sqrt β)⁻¹ := by
    rw [show x₀ = 2 * β ^ (-1 / 2 : ℝ) from rfl, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg hβ_pos.le, ← Real.sqrt_eq_rpow]
  have hx₀_pos : 0 < x₀ := by rw [hx₀_eq]; positivity
  have hx₀_sq : x₀ ^ 2 = 4 * β⁻¹ := by
    rw [hx₀_eq, mul_pow, inv_pow, Real.sq_sqrt hβ_pos.le]; ring
  have hβ_eq : β = 4 / x₀ ^ 2 := by rw [hx₀_sq]; field_simp [hβ_pos.ne']
  have hx₀_lt_pi : x₀ < Real.pi := by
    have hsq : x₀ ^ 2 < Real.pi ^ 2 := by
      rw [hx₀_sq, show (4 * β⁻¹ : ℝ) = 4 / β by ring, div_lt_iff₀ hβ_pos, mul_comm]
      exact (div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)).mp hβ
    exact lt_of_pow_lt_pow_left₀ 2 Real.pi_pos.le hsq
  have hid : β ^ 2 * Real.cos x₀ ^ 2 + 3 * β * Real.cos x₀ + 1 - β ^ 2 =
      -β ^ 2 * Real.sin x₀ ^ 2 + 3 * β * Real.cos x₀ + 1 := by
    linear_combination β ^ 2 * Real.sin_sq_add_cos_sq x₀
  rw [hid, hβ_eq, show -(4 / x₀ ^ 2) ^ 2 * Real.sin x₀ ^ 2 + 3 * (4 / x₀ ^ 2) * Real.cos x₀ + 1 =
      (-16 * Real.sin x₀ ^ 2 + 12 * x₀ ^ 2 * Real.cos x₀ + x₀ ^ 4) / x₀ ^ 4 by
    field_simp [hx₀_pos.ne']; ring]
  refine div_neg_of_neg_of_pos ?_ (pow_pos hx₀_pos 4)
  rcases le_or_gt x₀ 2 with hx_le2 | hx_gt2
  · have hsin_sq : (x₀ - x₀ ^ 3 / 6) ^ 2 < Real.sin x₀ ^ 2 :=
      pow_lt_pow_left₀ (Real.sin_gt_sub_cube hx₀_pos) (by nlinarith [sq_nonneg x₀]) (by norm_num)
    have hcos_lt : Real.cos x₀ < 1 - x₀ ^ 2 / 2 + x₀ ^ 4 / 24 := cos_lt_taylor4_pos hx₀_pos
    have h1 : -16 * Real.sin x₀ ^ 2 + 12 * x₀ ^ 2 * Real.cos x₀ + x₀ ^ 4 <
        x₀ ^ 2 * (-4 + x₀ ^ 2 / 3 + x₀ ^ 4 / 18) := by
      have := show -16 * (x₀ - x₀ ^ 3 / 6) ^ 2 + 12 * x₀ ^ 2 * (1 - x₀ ^ 2 / 2 + x₀ ^ 4 / 24) +
          x₀ ^ 4 = x₀ ^ 2 * (-4 + x₀ ^ 2 / 3 + x₀ ^ 4 / 18) by ring
      nlinarith [sq_pos_of_pos hx₀_pos]
    have hx2_le4 : x₀ ^ 2 ≤ 4 := by nlinarith
    have hx4_le16 : x₀ ^ 4 ≤ 16 := by nlinarith
    have h2 : x₀ ^ 2 * (-4 + x₀ ^ 2 / 3 + x₀ ^ 4 / 18) < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_pos hx₀_pos) (by linarith)
    linarith
  · set t : ℝ := Real.pi - x₀
    have ht_pos : 0 < t := by linarith
    have hcos_lt : Real.cos x₀ < -(1 - t ^ 2 / 2) := by
      have h1 : 1 - t ^ 2 / 2 < Real.cos t := Real.one_sub_sq_div_two_lt_cos ht_pos.ne'
      linarith [show Real.cos x₀ = -Real.cos t by rw [show x₀ = Real.pi - t by simp [t],
        Real.cos_pi_sub]]
    have hq_2 : 7 * (2 : ℝ) ^ 2 - 12 * Real.pi * 2 + 6 * Real.pi ^ 2 - 12 < 0 := by
      nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have hq_pi : 7 * Real.pi ^ 2 - 12 * Real.pi * Real.pi + 6 * Real.pi ^ 2 - 12 < 0 := by
      nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have hconv : 7 * x₀ ^ 2 - 12 * Real.pi * x₀ + 6 * Real.pi ^ 2 - 12 < 0 := by
      have hcomb : (Real.pi - x₀) * (7 * (2 : ℝ) ^ 2 - 12 * Real.pi * 2 + 6 * Real.pi ^ 2 - 12) +
          (x₀ - 2) * (7 * Real.pi ^ 2 - 12 * Real.pi * Real.pi + 6 * Real.pi ^ 2 - 12) =
          (Real.pi - 2) * (7 * x₀ ^ 2 - 12 * Real.pi * x₀ + 6 * Real.pi ^ 2 - 12 +
            7 * (x₀ - 2) * (Real.pi - x₀)) := by ring
      have hneg_lhs : (Real.pi - x₀) * (7 * (2 : ℝ) ^ 2 - 12 * Real.pi * 2 +
            6 * Real.pi ^ 2 - 12) +
          (x₀ - 2) * (7 * Real.pi ^ 2 - 12 * Real.pi * Real.pi + 6 * Real.pi ^ 2 - 12) < 0 :=
        add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ht_pos.le hq_2.le)
          (mul_neg_of_pos_of_neg (by linarith) hq_pi)
      have hfac := neg_of_mul_neg_right (hcomb ▸ hneg_lhs) (by linarith [Real.pi_gt_three])
      nlinarith [show 0 ≤ 7 * (x₀ - 2) * (Real.pi - x₀) by nlinarith]
    have hid2 : 12 * x₀ ^ 2 * (-1 + t ^ 2 / 2) + x₀ ^ 4 =
        x₀ ^ 2 * (7 * x₀ ^ 2 - 12 * Real.pi * x₀ + 6 * Real.pi ^ 2 - 12) := by
      dsimp only [t]; ring
    nlinarith [sq_pos_of_pos hx₀_pos, sq_nonneg (Real.sin x₀)]

/-- For `4 / π ^ 2 < β`, `0 < deriv (interactionG β) x` on `(2 * β ^ (-1 / 2 : ℝ), π)`. -/
theorem deriv_interactionG_pos_of_Ioo_two_inv_sqrt_pi {β x : ℝ} (hβ : 4 / Real.pi ^ 2 < β)
    (hx : x ∈ Set.Ioo (2 * β ^ (-1 / 2 : ℝ)) Real.pi) :
    0 < deriv (interactionG β) x := by
  rw [deriv_interactionG_eq]
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ
  set x₀ : ℝ := 2 * β ^ (-1 / 2 : ℝ)
  have hx₀_pos : 0 < x₀ := mul_pos two_pos (Real.rpow_pos_of_pos hβ_pos _)
  have hcos_lt : Real.cos x < Real.cos x₀ :=
    Real.strictAntiOn_cos ⟨hx₀_pos.le, (hx.1.trans hx.2).le⟩
      ⟨(hx₀_pos.trans hx.1).le, hx.2.le⟩ hx.1
  have hcos_ge : -1 ≤ Real.cos x := Real.neg_one_le_cos x
  set P : ℝ → ℝ := fun u ↦ β ^ 2 * u ^ 2 + 3 * β * u + 1 - β ^ 2
  have hPm1 : P (-1) < 0 := by
    have hpi2 : Real.pi ^ 2 < 12 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have hβ_gt : (1 / 3 : ℝ) < β :=
      ((lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr (by linarith)).trans hβ
    dsimp only [P]
    linarith [show β ^ 2 * (-1 : ℝ) ^ 2 + 3 * β * (-1) + 1 - β ^ 2 = 1 - 3 * β by ring]
  have hPx₀ : P (Real.cos x₀) < 0 := poly_interactionG_two_inv_sqrt_neg hβ
  have hPx : P (Real.cos x) < 0 := by
    have hcomb : (Real.cos x₀ - Real.cos x) * P (-1) + (Real.cos x - (-1)) * P (Real.cos x₀) =
        (Real.cos x₀ - (-1)) * (P (Real.cos x) +
          β ^ 2 * (Real.cos x - (-1)) * (Real.cos x₀ - Real.cos x)) := by
      dsimp only [P]; ring
    have hneg_lhs :
        (Real.cos x₀ - Real.cos x) * P (-1) + (Real.cos x - (-1)) * P (Real.cos x₀) < 0 :=
      add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hcos_lt) hPm1)
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) hPx₀.le)
    have hfac := neg_of_mul_neg_right (hcomb ▸ hneg_lhs) (by linarith)
    nlinarith [show 0 ≤ β ^ 2 * (Real.cos x - (-1)) * (Real.cos x₀ - Real.cos x) by
      have : 0 ≤ Real.cos x₀ - Real.cos x := sub_nonneg.mpr hcos_lt.le
      have : 0 ≤ Real.cos x - (-1) := by linarith
      positivity]
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos _))
    (Real.sin_pos_of_mem_Ioo ⟨hx₀_pos.trans hx.1, hx.2⟩)) hPx

/-- For `4 / π ^ 2 < β`, `interactionG β` is strictly increasing on `[2 * β ^ (-1 / 2 : ℝ), π]`. -/
theorem strictMonoOn_interactionG_two_inv_sqrt_pi {β : ℝ} (hβ : 4 / Real.pi ^ 2 < β) :
    StrictMonoOn (interactionG β) (Set.Icc (2 * β ^ (-1 / 2 : ℝ)) Real.pi) :=
  strictMonoOn_of_deriv_pos (convex_Icc (2 * β ^ (-1 / 2 : ℝ)) Real.pi)
    (by rw [show interactionG β = _ from funext (interactionG_eq β)]; fun_prop)
    fun _ hx ↦ deriv_interactionG_pos_of_Ioo_two_inv_sqrt_pi hβ
      ((interior_Icc (a := 2 * β ^ (-1 / 2 : ℝ)) (b := Real.pi)) ▸ hx)

private lemma exp_one_sq_lt_eight : Real.exp 1 ^ 2 < 8 := by
  have h1 := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  nlinarith

private lemma exp_sub_mul_add_cube_ge_one {w : ℝ} (hw : w ∈ Set.Icc 0 1) :
    1 ≤ Real.exp (-2 * w) * (1 + w) ^ 3 := by
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-2 * t) * (1 + t) ^ 3
  have hderiv : ∀ t : ℝ,
      HasDerivAt ψ (Real.exp (-2 * t) * (1 + t) ^ 2 * (1 - 2 * t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t :=
      ((Real.hasDerivAt_exp _).comp t ((hasDerivAt_id' t).const_mul (-2))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 3) (3 * (1 + t) ^ 2 * 1) t :=
      (((hasDerivAt_id' t).const_add 1).fun_pow 3).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  rcases le_or_gt w (1 / 2) with hw_le | hw_gt
  · have hmono : MonotoneOn ψ (Set.Icc 0 (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) (by fun_prop)
        (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hderiv x).deriv]
          have : 0 ≤ 1 + x := by linarith [hx.1]
          have : 0 ≤ 1 - 2 * x := by linarith [hx.2]
          positivity
    simpa [ψ] using hmono ⟨le_rfl, by norm_num⟩ ⟨hw.1, hw_le⟩ hw.1
  · have hanti : AntitoneOn ψ (Set.Icc (1 / 2) 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) 1) (by fun_prop)
        (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hderiv x).deriv]
          have : 0 ≤ 1 + x := by linarith [hx.1]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hx.1])
    have h_at1 : 1 < ψ 1 := by
      dsimp only [ψ]
      rw [show (-2 * (1 : ℝ)) = -(2 : ℝ) by ring, Real.exp_neg,
        show (1 + (1 : ℝ)) ^ 3 = 8 by norm_num,
        show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num,
        ← div_eq_inv_mul, one_lt_div (sq_pos_of_pos (Real.exp_pos 1))]
      exact exp_one_sq_lt_eight
    exact h_at1.le.trans (hanti ⟨hw_gt.le, hw.2⟩ ⟨by norm_num, le_rfl⟩ hw.2)

private lemma exp_sub_poly_ge_one_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (Real.sqrt 2 / 2) 1) :
    1 ≤ Real.exp (-u * (1 + 2 * u) / (1 + u)) * (4 * u ^ 3 - 2 * u ^ 2 + 2 * u + 1) := by
  let E : ℝ → ℝ := fun v ↦ v * (1 + 2 * v) / (1 + v)
  let P : ℝ → ℝ := fun v ↦ 4 * v ^ 3 - 2 * v ^ 2 + 2 * v + 1
  let f : ℝ → ℝ := fun v ↦ Real.exp (-E v) * P v
  have hf_deriv : ∀ v ∈ Set.Ioo (7 / 10 : ℝ) 1,
      HasDerivAt f (Real.exp (-E v) * ((-8 * v ^ 5 + 20 * v ^ 3 - 2 * v ^ 2 - 6 * v + 1) /
        (1 + v) ^ 2)) v := fun v hv ↦ by
    have hv1 : 1 + v ≠ 0 := by linarith [hv.1]
    have hE : HasDerivAt E (((1 + 4 * v) * (1 + v) - v * (1 + 2 * v)) / (1 + v) ^ 2) v :=
      (((hasDerivAt_id' v).fun_mul (((hasDerivAt_id' v).const_mul 2).const_add 1)).fun_div
        ((hasDerivAt_id' v).const_add 1) hv1).congr_deriv (by ring)
    have hp : HasDerivAt P (12 * v ^ 2 - 4 * v + 2) v :=
      ((((((hasDerivAt_id' v).fun_pow 3).const_mul 4).fun_sub
        (((hasDerivAt_id' v).fun_pow 2).const_mul 2)).fun_add
        ((hasDerivAt_id' v).const_mul 2)).add_const 1).congr_deriv (by ring)
    have hexp_neg : HasDerivAt (fun s : ℝ ↦ Real.exp (-E s))
        (Real.exp (-E v) * -(((1 + 4 * v) * (1 + v) - v * (1 + 2 * v)) / (1 + v) ^ 2)) v :=
      (Real.hasDerivAt_exp _).comp v hE.fun_neg
    refine (hexp_neg.mul hp).congr_deriv ?_
    dsimp only [P]; field_simp [hv1]; ring
  have hf_cont : ContinuousOn f (Set.Icc (7 / 10 : ℝ) 1) := by
    have hE_cont : ContinuousOn E (Set.Icc (7 / 10 : ℝ) 1) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv ↦ by linarith [hv.1]
    exact (Real.continuous_exp.continuousOn.comp hE_cont.neg fun _ _ ↦ Set.mem_univ _).mul
      (by fun_prop)
  have hf_mono : MonotoneOn f (Set.Icc (7 / 10 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (7 / 10) 1) hf_cont
      (fun v hv ↦
        (hf_deriv v (by rwa [interior_Icc] at hv)).differentiableAt.differentiableWithinAt)
      fun v hv ↦ ?_
    rw [interior_Icc] at hv; rw [(hf_deriv v hv).deriv]
    set t : ℝ := 1 - v
    have ht0 : 0 ≤ t := by linarith [hv.2]
    have ht3 : t ≤ 3 / 10 := by linarith [hv.1]
    have ht_sq : t ^ 2 ≤ 9 / 100 := by nlinarith
    have hnum_pos : 0 ≤ -8 * v ^ 5 + 20 * v ^ 3 - 2 * v ^ 2 - 6 * v + 1 := by
      rw [show -8 * v ^ 5 + 20 * v ^ 3 - 2 * v ^ 2 - 6 * v + 1 =
          (5 - 10 * t - 22 * t ^ 2) + 20 * t ^ 3 * (3 - 2 * t) + 8 * t ^ 5 by dsimp [t]; ring]
      have h1 : 0 ≤ 5 - 10 * t - 22 * t ^ 2 := by linarith
      have h2 : 0 ≤ 3 - 2 * t := by linarith
      positivity
    exact mul_nonneg (Real.exp_pos _).le (div_nonneg hnum_pos (sq_nonneg _))
  have hs2_ge : (7 / 10 : ℝ) ≤ Real.sqrt 2 / 2 := by
    linarith [(Real.le_sqrt' (by norm_num)).mpr (by norm_num : (7 / 5 : ℝ) ^ 2 ≤ 2)]
  have hs2_le : Real.sqrt 2 / 2 ≤ 1 := by
    linarith [(Real.sqrt_le_left (by norm_num)).mpr (by norm_num : (2 : ℝ) ≤ 2 ^ 2)]
  have h_at_s2 : 1 < f (Real.sqrt 2 / 2) := by
    set s := Real.sqrt 2 / 2
    have hs_sq : s ^ 2 = 1 / 2 := by
      dsimp only [s]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hE_eq : E s = 1 := by
      dsimp only [E]; rw [div_eq_iff (by linarith [hs2_ge])]; linear_combination 2 * hs_sq
    have hP_eq : P s = 4 * s := by dsimp only [P]; linear_combination (4 * s - 2) * hs_sq
    dsimp only [f]
    rw [hE_eq, hP_eq, Real.exp_neg, ← div_eq_inv_mul, one_lt_div (Real.exp_pos 1)]
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith [hs2_ge])
      (by rw [show (4 * s) ^ 2 = 8 by linear_combination 16 * hs_sq]; exact exp_one_sq_lt_eight)
  have hfu := h_at_s2.le.trans (hf_mono ⟨hs2_ge, hs2_le⟩ ⟨hs2_ge.trans hu.1, hu.2⟩ hu.1)
  dsimp only [f, E, P] at hfu
  rwa [show -u * (1 + 2 * u) / (1 + u) = -(u * (1 + 2 * u) / (1 + u)) by ring]

/-- Lower bound `interactionH β b - (b - tauStar β) * interactionG β b ≥ interactionH β (tauStar β)`
on `[tauStar β, min (π / 2) (2 * tauStar β)]` for every `β > 0`. -/
theorem interactionH_sub_mul_interactionG_ge_tauStar {β b : ℝ} (hβ : 0 < β)
    (hb : b ∈ Set.Icc (tauStar β) (min (Real.pi / 2) (2 * tauStar β))) :
    interactionH β (tauStar β) ≤
      interactionH β b - (b - tauStar β) * interactionG β b := by
  let K : ℝ → ℝ := fun t ↦ interactionH β t - (t - tauStar β) * interactionG β t
  have hK_deriv : ∀ t : ℝ, HasDerivAt K (-(t - tauStar β) * deriv (interactionG β) t) t := fun t ↦
    ((hasDerivAt_interactionH β t).fun_sub
      (((hasDerivAt_id' t).sub_const (tauStar β)).mul (hasDerivAt_interactionG β t))).congr_deriv
      (by rw [deriv_interactionG_eq, interactionG_eq]; ring)
  have hK_cont : Continuous K := by
    have hg : Continuous (interactionG β) := by
      rw [show interactionG β = _ from funext (interactionG_eq β)]; fun_prop
    have hh : Continuous (interactionH β) := by
      rw [show interactionH β = _ from funext (interactionH_apply β)]; fun_prop
    exact hh.sub ((continuous_id.sub continuous_const).mul hg)
  have htau := tauStar_mem_Ioo hβ
  have hquad_tau := quad_cos_tauStar_eq hβ
  rcases le_or_gt β 1 with hβ_le1 | hβ_gt1
  · have hmono : MonotoneOn K (Set.Icc (tauStar β) (Real.pi / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc (tauStar β) (Real.pi / 2)) hK_cont.continuousOn
        (fun t _ ↦ (hK_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
          rw [interior_Icc] at ht; rw [(hK_deriv t).deriv, deriv_interactionG_eq]
          have hcos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [htau.1, ht.1, Real.pi_pos], ht.2.le⟩
          have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc
            ⟨by linarith [htau.1, ht.1], by linarith [ht.2, Real.pi_pos]⟩
          have hP : 0 ≤ β ^ 2 * Real.cos t ^ 2 + 3 * β * Real.cos t + 1 - β ^ 2 := by
            have : β ^ 2 ≤ 1 := by nlinarith
            have : 0 ≤ β ^ 2 * Real.cos t ^ 2 := by positivity
            have : 0 ≤ 3 * β * Real.cos t := by positivity
            linarith
          have hdg : -Real.exp (β * (Real.cos t - 1)) * Real.sin t *
              (β ^ 2 * Real.cos t ^ 2 + 3 * β * Real.cos t + 1 - β ^ 2) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) hsin) hP
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith [ht.1]) hdg
    simpa [K] using hmono ⟨le_rfl, htau.2.le⟩ ⟨hb.1, hb.2.trans (min_le_left _ _)⟩ hb.1
  · set u_inf : ℝ := (-3 + Real.sqrt (4 * β ^ 2 + 5)) / (2 * β)
    have hu_inf_pos : 0 < u_inf :=
      div_pos (by linarith [Real.lt_sqrt_of_sq_lt (by nlinarith : (3 : ℝ) ^ 2 < 4 * β ^ 2 + 5)])
        (by linarith)
    have hu_inf_lt_u_tau : u_inf < Real.cos (tauStar β) := by
      rw [cos_tauStar, div_lt_div_iff_of_pos_right (by linarith)]
      have hsq : Real.sqrt (4 * β ^ 2 + 1) ^ 2 = 4 * β ^ 2 + 1 := Real.sq_sqrt (by positivity)
      have hs1 : 0 < Real.sqrt (4 * β ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
      have h4 : 4 * β ^ 2 + 5 < (2 + Real.sqrt (4 * β ^ 2 + 1)) ^ 2 := by nlinarith
      linarith [(Real.sqrt_lt' (by positivity)).mpr h4]
    have hu_inf_lt_one : u_inf < 1 := hu_inf_lt_u_tau.trans_le (Real.cos_le_one _)
    set x_inf : ℝ := Real.arccos u_inf
    have hcos_x_inf : Real.cos x_inf = u_inf := Real.cos_arccos (by linarith) hu_inf_lt_one.le
    have hx_inf_mem : x_inf ∈ Set.Ioo (tauStar β) (Real.pi / 2) := by
      refine ⟨?_, Real.arccos_lt_pi_div_two.mpr hu_inf_pos⟩
      rw [← Real.arccos_cos htau.1.le (by linarith [htau.2, Real.pi_pos])]
      exact Real.strictAntiOn_arccos ⟨by linarith, hu_inf_lt_one.le⟩
        ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ hu_inf_lt_u_tau
    have hroot : β ^ 2 * u_inf ^ 2 + 3 * β * u_inf + 1 - β ^ 2 = 0 := by
      have hsq := Real.sq_sqrt (by positivity : 0 ≤ β ^ 2 * 4 + 5)
      dsimp only [u_inf]; field_simp [hβ.ne']; nlinarith [hsq]
    rcases le_or_gt b x_inf with hb_le | hb_gt
    · have hmono : MonotoneOn K (Set.Icc (tauStar β) x_inf) :=
        monotoneOn_of_deriv_nonneg (convex_Icc (tauStar β) x_inf) hK_cont.continuousOn
          (fun t _ ↦ (hK_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
            rw [interior_Icc] at ht; rw [(hK_deriv t).deriv, deriv_interactionG_eq]
            have hcos_gt : u_inf < Real.cos t := by
              rw [← hcos_x_inf]
              exact Real.strictAntiOn_cos
                ⟨htau.1.le.trans ht.1.le, by linarith [ht.2, hx_inf_mem.2, Real.pi_pos]⟩
                ⟨htau.1.le.trans hx_inf_mem.1.le, by linarith [hx_inf_mem.2, Real.pi_pos]⟩ ht.2
            have hP : 0 ≤ β ^ 2 * Real.cos t ^ 2 + 3 * β * Real.cos t + 1 - β ^ 2 := by
              have hcsq : u_inf ^ 2 ≤ Real.cos t ^ 2 := by nlinarith [hu_inf_pos]
              nlinarith [sq_nonneg β, mul_nonneg (sq_nonneg β) (sub_nonneg.mpr hcsq), hroot]
            have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc
              ⟨by linarith [htau.1, ht.1], by linarith [ht.2, hx_inf_mem.2, Real.pi_pos]⟩
            exact mul_nonneg_of_nonpos_of_nonpos (by linarith [ht.1])
              (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
                (neg_nonpos.mpr (Real.exp_pos _).le) hsin) hP)
      simpa [K] using hmono ⟨le_rfl, hx_inf_mem.1.le⟩ ⟨hb.1, hb_le⟩ hb.1
    · set b_max := min (Real.pi / 2) (2 * tauStar β)
      have hanti : AntitoneOn K (Set.Icc x_inf b_max) :=
        antitoneOn_of_deriv_nonpos (convex_Icc x_inf b_max) hK_cont.continuousOn
          (fun t _ ↦ (hK_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
            rw [interior_Icc] at ht; rw [(hK_deriv t).deriv, deriv_interactionG_eq]
            have ht_pi2 : t < Real.pi / 2 := ht.2.trans_le (min_le_left _ _)
            have hcos_lt : Real.cos t < u_inf := by
              rw [← hcos_x_inf]
              exact Real.strictAntiOn_cos ⟨htau.1.le.trans hx_inf_mem.1.le,
                  by linarith [hx_inf_mem.2, Real.pi_pos]⟩
                ⟨htau.1.le.trans (hx_inf_mem.1.trans ht.1).le,
                  by linarith [ht_pi2, Real.pi_pos]⟩ ht.1
            have hcos_nn : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
              ⟨by linarith [htau.1, hx_inf_mem.1, ht.1, Real.pi_pos], ht_pi2.le⟩
            have hP : β ^ 2 * Real.cos t ^ 2 + 3 * β * Real.cos t + 1 - β ^ 2 ≤ 0 := by
              have hcsq : Real.cos t ^ 2 ≤ u_inf ^ 2 := by nlinarith [hu_inf_pos]
              nlinarith [sq_nonneg β, mul_nonneg (sq_nonneg β) (sub_nonneg.mpr hcsq), hroot]
            have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc
              ⟨by linarith [htau.1, hx_inf_mem.1, ht.1], by linarith [ht_pi2, Real.pi_pos]⟩
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hx_inf_mem.1, ht.1])
              (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
                (neg_nonpos.mpr (Real.exp_pos _).le) hsin) hP)
      have hb_le_max := hanti ⟨hb_gt.le, hb.2⟩ ⟨(hb_gt.trans_le hb.2).le, le_rfl⟩ hb.2
      refine le_trans ?_ hb_le_max
      set u := Real.cos (tauStar β); set s := Real.sin (tauStar β)
      have hquad_u : β * u ^ 2 + u - β = 0 := hquad_tau
      have hu_pos : 0 < u :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [htau.1, Real.pi_pos], htau.2⟩
      have hs_pos : 0 < s := Real.sin_pos_of_mem_Ioo ⟨htau.1, by linarith [htau.2, Real.pi_pos]⟩
      have hus_sq : u ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (tauStar β)
      have hβs_eq : β * s ^ 2 = u := by linear_combination -hquad_u + β * hus_sq
      have hβ_eq : β = u / s ^ 2 := by rw [← hβs_eq]; field_simp [hs_pos.ne']
      have h1u_pos : 0 < 1 + u := by linarith
      have hβ1u : β * (u - 1) = -u / (1 + u) := by
        rw [eq_div_iff h1u_pos.ne']; linear_combination hquad_u
      rcases le_or_gt (Real.pi / 2) (2 * tauStar β) with hpi_le | h2tau_lt
      · rw [show b_max = Real.pi / 2 from min_eq_left hpi_le]
        have hu_sq_le : u ^ 2 ≤ 1 / 2 := by
          have hcos_le := Real.strictAntiOn_cos.antitoneOn
            ⟨by positivity, by linarith [Real.pi_pos]⟩
            ⟨htau.1.le, by linarith [htau.2, Real.pi_pos]⟩
            (by linarith : Real.pi / 4 ≤ tauStar β)
          rw [Real.cos_pi_div_four] at hcos_le
          have hsq := pow_le_pow_left₀ hu_pos.le hcos_le 2
          rwa [div_pow, Real.sq_sqrt (by norm_num), show (2 : ℝ) ^ 2 = 4 by norm_num,
            show (2 / 4 : ℝ) = 1 / 2 by norm_num] at hsq
        set w := u ^ 2 / s ^ 2
        have hw_mem : w ∈ Set.Icc 0 1 :=
          ⟨by positivity, div_le_one_of_le₀ (by linarith) (sq_nonneg s)⟩
        have hw_eq : 1 + w = (s ^ 2)⁻¹ := by dsimp [w]; field_simp [hs_pos.ne']; linarith [hus_sq]
        have hsin_diff : u < Real.pi / 2 - tauStar β := by
          dsimp only [u]; rw [← Real.sin_pi_div_two_sub (tauStar β)]
          exact Real.sin_lt (by linarith [htau.2] : 0 < Real.pi / 2 - tauStar β)
        have hK_pi2 : K (Real.pi / 2) = Real.exp (-β) * (1 + (Real.pi / 2 - tauStar β) * β) := by
          simp [K, interactionH_apply, interactionG_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]
          ring
        have hh_tau : interactionH β (tauStar β) = Real.exp (-β) * Real.exp (β * u) * s := by
          rw [interactionH_apply]; dsimp only [u, s]
          rw [show β * (Real.cos (tauStar β) - 1) = -β + β * Real.cos (tauStar β) by ring,
            Real.exp_add]
        rw [hK_pi2, hh_tau, show β * u = w by rw [hβ_eq]; dsimp [w]; ring, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have h2 : (Real.exp w * s) ^ 2 ≤ (1 + (Real.pi / 2 - tauStar β) * β) ^ 2 := by
          have hs_le1 : 1 + w ≤ 1 + (Real.pi / 2 - tauStar β) * β := by
            have := mul_le_mul_of_nonneg_right hsin_diff.le hβ.le
            linarith [show u * β = w by rw [hβ_eq]; dsimp [w]; ring]
          have hexp2 : Real.exp (2 * w) ≤ (1 + w) ^ 3 := by
            have h := mul_le_mul_of_nonneg_left (exp_sub_mul_add_cube_ge_one hw_mem)
              (Real.exp_pos (2 * w)).le
            rwa [mul_one, ← mul_assoc, ← Real.exp_add, show 2 * w + -2 * w = 0 by ring,
              Real.exp_zero, one_mul] at h
          have h3 : (1 + w) ^ 3 * s ^ 2 = (1 + w) ^ 2 := by
            rw [pow_succ, mul_assoc, hw_eq, inv_mul_cancel₀ (sq_pos_of_pos hs_pos).ne', mul_one]
          calc
            (Real.exp w * s) ^ 2 = Real.exp (2 * w) * s ^ 2 := by
              rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
            _ ≤ (1 + w) ^ 3 * s ^ 2 := mul_le_mul_of_nonneg_right hexp2 (sq_nonneg s)
            _ = (1 + w) ^ 2 := h3
            _ ≤ (1 + (Real.pi / 2 - tauStar β) * β) ^ 2 :=
              pow_le_pow_left₀ (by linarith [hw_mem.1]) hs_le1 2
        exact le_of_pow_le_pow_left₀ (by norm_num)
          (by have := mul_nonneg (by linarith [htau.2] : 0 ≤ Real.pi / 2 - tauStar β) hβ.le
              linarith) h2
      · rw [show b_max = 2 * tauStar β from min_eq_right h2tau_lt.le]
        have hu_ge : Real.sqrt 2 / 2 < u := by
          have h := Real.strictAntiOn_cos ⟨htau.1.le, by linarith [htau.2, Real.pi_pos]⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith : tauStar β < Real.pi / 4)
          rwa [Real.cos_pi_div_four] at h
        have hβ_cos2 : β * (Real.cos (2 * tauStar β) - 1) = -2 * u := by
          rw [Real.cos_two_mul]; linear_combination 2 * hquad_u
        have hg2 : interactionG β (2 * tauStar β) =
            Real.exp (-2 * u) * -(4 * u ^ 3 - 2 * u ^ 2 + 1) := by
          rw [interactionG_eq_cos, hβ_cos2, Real.cos_two_mul]; congr 1
          linear_combination 4 * u ^ 2 * hquad_u
        have hK2 : K (2 * tauStar β) =
            Real.exp (-2 * u) * (2 * s * u + tauStar β * (4 * u ^ 3 - 2 * u ^ 2 + 1)) := by
          dsimp only [K]; rw [interactionH_apply, hβ_cos2, Real.sin_two_mul, hg2]
          dsimp only [u, s]; ring
        have hh_tau : interactionH β (tauStar β) = Real.exp (-u / (1 + u)) * s := by
          rw [interactionH_apply]; dsimp only [u, s]; rw [hβ1u]
        rw [hK2, hh_tau]
        have hpoly_ge : s * (4 * u ^ 3 - 2 * u ^ 2 + 2 * u + 1) ≤
            2 * s * u + tauStar β * (4 * u ^ 3 - 2 * u ^ 2 + 1) := by
          have hsq_half : (1 / 2 : ℝ) < u ^ 2 := by
            have h1 : (Real.sqrt 2 / 2) ^ 2 < u ^ 2 :=
              pow_lt_pow_left₀ hu_ge (by positivity) (by norm_num)
            have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
              rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
            linarith
          have hpos_poly : 0 < 4 * u ^ 3 - 2 * u ^ 2 + 1 := by
            have hu_gt_half : (1 / 2 : ℝ) < u := by nlinarith
            have hfac : 4 * u ^ 3 - 2 * u ^ 2 + 1 = 2 * u ^ 2 * (2 * u - 1) + 1 := by ring
            have : 0 < 2 * u - 1 := by linarith
            rw [hfac]; positivity
          calc
            s * (4 * u ^ 3 - 2 * u ^ 2 + 2 * u + 1)
                = 2 * s * u + s * (4 * u ^ 3 - 2 * u ^ 2 + 1) := by ring
            _ ≤ 2 * s * u + tauStar β * (4 * u ^ 3 - 2 * u ^ 2 + 1) := by
              gcongr; exact (Real.sin_lt htau.1).le
        have hexp_ge := exp_sub_poly_ge_one_of_mem_Icc ⟨hu_ge.le, Real.cos_le_one _⟩
        have hmain : Real.exp (-u / (1 + u)) ≤
            Real.exp (-2 * u) * (4 * u ^ 3 - 2 * u ^ 2 + 2 * u + 1) := by
          have hexp_split : Real.exp (-u / (1 + u)) =
              Real.exp (-2 * u) * Real.exp (u * (1 + 2 * u) / (1 + u)) := by
            rw [← Real.exp_add]; congr 1; field_simp [h1u_pos.ne']; ring
          have h := mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos (-u / (1 + u))).le
          rw [mul_one, hexp_split] at h
          have hid_e : Real.exp (-2 * u) * Real.exp (u * (1 + 2 * u) / (1 + u)) *
              (Real.exp (-u * (1 + 2 * u) / (1 + u)) * (4 * u ^ 3 - 2 * u ^ 2 + 2 * u + 1)) =
              Real.exp (-2 * u) * (4 * u ^ 3 - 2 * u ^ 2 + 2 * u + 1) := by
            rw [mul_assoc, ← mul_assoc (Real.exp (u * (1 + 2 * u) / (1 + u))), ← Real.exp_add,
              show u * (1 + 2 * u) / (1 + u) + -u * (1 + 2 * u) / (1 + u) = 0 by ring,
              Real.exp_zero, one_mul]
          rw [hexp_split]; exact h.trans_eq hid_e
        calc
          Real.exp (-u / (1 + u)) * s ≤
              Real.exp (-2 * u) * (4 * u ^ 3 - 2 * u ^ 2 + 2 * u + 1) * s :=
            mul_le_mul_of_nonneg_right hmain hs_pos.le
          _ = Real.exp (-2 * u) * (s * (4 * u ^ 3 - 2 * u ^ 2 + 2 * u + 1)) := by ring
          _ ≤ Real.exp (-2 * u) * (2 * s * u + tauStar β * (4 * u ^ 3 - 2 * u ^ 2 + 1)) :=
            mul_le_mul_of_nonneg_left hpoly_ge (Real.exp_pos _).le

/-- Repaired Line 1718 lower bound: for `0 < β`, `0 < x_eps < tauStar β`, `a₁ ≥ 1`,
`b ∈ [x_eps, min (π / 2) (tauStar β + x_eps))`, and offsets `|δ_j| < x_eps` (`j ∈ S`) with
`0 ≤ a₁ * g(b) + ∑_{j ∈ S} g(b - δ_j)`, we have `h(x_eps) ≤ a₁ * h(b) + ∑_{j ∈ S} h(b - δ_j)`. -/
theorem interactionH_cluster_lower_bound {ι : Type*} {β x_eps b a₁ : ℝ} (hβ : 0 < β)
    (hx_pos : 0 < x_eps) (hx_lt : x_eps < tauStar β)
    (hb_ge : x_eps ≤ b) (hb_lt_pi2 : b < Real.pi / 2) (hb_lt_sum : b < tauStar β + x_eps)
    (ha₁ : 1 ≤ a₁) (S : Finset ι) (δ : ι → ℝ) (hδ : ∀ j ∈ S, |δ j| < x_eps)
    (hg_nonneg : 0 ≤ a₁ * interactionG β b + ∑ j ∈ S, interactionG β (b - δ j)) :
    interactionH β x_eps ≤ a₁ * interactionH β b + ∑ j ∈ S, interactionH β (b - δ j) := by
  classical
  have htau := tauStar_mem_Ioo hβ
  have hbdj_mem : ∀ j ∈ S, b - δ j ∈ Set.Ioo 0 Real.pi := fun j hj ↦
    ⟨by linarith [(abs_lt.mp (hδ j hj)).2], by linarith [(abs_lt.mp (hδ j hj)).1, htau.2]⟩
  have hh_dj_nn : ∀ j ∈ S, 0 ≤ interactionH β (b - δ j) := fun j hj ↦
    (interactionH_pos_of_mem_Ioo β (b - δ j) (hbdj_mem j hj)).le
  have hh_b_pos : 0 < interactionH β b :=
    interactionH_pos_of_mem_Ioo β b ⟨hx_pos.trans_le hb_ge, by linarith [Real.pi_pos]⟩
  rcases le_or_gt b (tauStar β) with hb_le | hb_gt
  · have h1 := (strictMonoOn_interactionH_Icc_tauStar β).monotoneOn
      ⟨hx_pos.le, hx_lt.le⟩ ⟨hx_pos.le.trans hb_ge, hb_le⟩ hb_ge
    linarith [le_mul_of_one_le_left hh_b_pos.le ha₁, Finset.sum_nonneg hh_dj_nn]
  · set S_pos : Finset ι := S.filter (fun j ↦ b - δ j < tauStar β)
    have hS_split_g : ∑ j ∈ S, interactionG β (b - δ j) ≤
        ∑ j ∈ S_pos, interactionG β (b - δ j) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun j ↦ b - δ j < tauStar β)]
      have hrest : ∑ j ∈ S.filter (fun j ↦ ¬ b - δ j < tauStar β), interactionG β (b - δ j) ≤ 0 :=
        Finset.sum_nonpos fun j hj ↦ by
          rw [Finset.mem_filter] at hj
          rcases eq_or_lt_of_le (not_lt.mp hj.2) with heq | hlt
          · rw [← heq, interactionG_eq_cos, quad_cos_tauStar_eq hβ, mul_zero]
          · exact (interactionG_neg_of_Ioo_tauStar_pi ⟨hlt, (hbdj_mem j hj.1).2⟩).le
      linarith
    have hS_split_h := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun j ↦ b - δ j < tauStar β) S) fun j hj _ ↦ hh_dj_nn j hj
    set a := b - x_eps
    have ha_pos : 0 < a := by dsimp [a]; linarith [hb_gt, htau.1]
    have ha_lt_tau : a < tauStar β := by dsimp [a]; linarith
    have hga_pos : 0 < interactionG β a := interactionG_pos_of_Ioo_tauStar ⟨ha_pos, ha_lt_tau⟩
    have hha_pos : 0 < interactionH β a :=
      interactionH_pos_of_mem_Ioo β a ⟨ha_pos, ha_lt_tau.trans (by linarith [htau.2, Real.pi_pos])⟩
    have hgb_neg : interactionG β b < 0 :=
      interactionG_neg_of_Ioo_tauStar_pi ⟨hb_gt, by linarith [Real.pi_pos]⟩
    have h_card_ge : -interactionG β b ≤ (S_pos.card : ℝ) * interactionG β a := by
      have hsum_le : ∑ j ∈ S_pos, interactionG β (b - δ j) ≤
          (S_pos.card : ℝ) * interactionG β a := by
        calc
          ∑ j ∈ S_pos, interactionG β (b - δ j)
              ≤ ∑ _j ∈ S_pos, interactionG β a := Finset.sum_le_sum fun j hj ↦ by
                  rw [Finset.mem_filter] at hj
                  exact (strictAntiOn_interactionG_Icc_tauStar hβ).antitoneOn
                    ⟨ha_pos.le, ha_lt_tau.le⟩
                    ⟨ha_pos.le.trans (by linarith [(abs_lt.mp (hδ j hj.1)).2]), hj.2.le⟩
                    (by linarith [(abs_lt.mp (hδ j hj.1)).2])
          _ = (S_pos.card : ℝ) * interactionG β a := by
              simp only [Finset.sum_const, nsmul_eq_mul]
      nlinarith
    have h_concav : a * interactionG β a ≤ interactionH β a := by
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope (interactionH β) ha_pos
        (by rw [show interactionH β = _ from funext (interactionH_apply β)]; fun_prop)
        (fun _ _ ↦ (hasDerivAt_interactionH β _).differentiableAt.differentiableWithinAt)
      rw [interactionH_zero, sub_zero, sub_zero, eq_div_iff ha_pos.ne'] at hξ_eq
      have hg_gt := (strictAntiOn_interactionG_Icc_tauStar hβ).antitoneOn
        ⟨hξ.1.le, (hξ.2.trans ha_lt_tau).le⟩ ⟨ha_pos.le, ha_lt_tau.le⟩ hξ.2.le
      nlinarith [show deriv (interactionH β) ξ = interactionG β ξ from rfl]
    have hsum_h : (S_pos.card : ℝ) * interactionH β a ≤ ∑ j ∈ S_pos, interactionH β (b - δ j) := by
      calc
        (S_pos.card : ℝ) * interactionH β a
            = ∑ _j ∈ S_pos, interactionH β a := by simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ S_pos, interactionH β (b - δ j) := Finset.sum_le_sum fun j hj ↦ by
            rw [Finset.mem_filter] at hj
            exact (strictMonoOn_interactionH_Icc_tauStar β).monotoneOn ⟨ha_pos.le, ha_lt_tau.le⟩
              ⟨ha_pos.le.trans (by linarith [(abs_lt.mp (hδ j hj.1)).2]), hj.2.le⟩
              (by linarith [(abs_lt.mp (hδ j hj.1)).2])
    have h_prod : -a * interactionG β b ≤ (S_pos.card : ℝ) * interactionH β a := by
      refine le_of_mul_le_mul_right ?_ hga_pos
      calc
        (-a * interactionG β b) * interactionG β a =
            -interactionG β b * (a * interactionG β a) := by
          ring
        _ ≤ -interactionG β b * interactionH β a :=
          mul_le_mul_of_nonneg_left h_concav (by linarith)
        _ ≤ ((S_pos.card : ℝ) * interactionG β a) * interactionH β a :=
          mul_le_mul_of_nonneg_right h_card_ge hha_pos.le
        _ = ((S_pos.card : ℝ) * interactionH β a) * interactionG β a := by ring
    have hK_ge := interactionH_sub_mul_interactionG_ge_tauStar hβ
      ⟨hb_gt.le, le_min hb_lt_pi2.le (by linarith)⟩
    have hh_x := (strictMonoOn_interactionH_Icc_tauStar β).monotoneOn
      ⟨hx_pos.le, hx_lt.le⟩ ⟨htau.1.le, le_rfl⟩ hx_lt.le
    have ha1h := le_mul_of_one_le_left hh_b_pos.le ha₁
    have : -(b - tauStar β) * interactionG β b ≤ -a * interactionG β b := by
      dsimp [a]; nlinarith
    linarith

end InteractionPotentialExtensions

/-! ### Section 3: Circular Wrapping and Isolated Critical Points -/

section CircularGeometryAndIsolation

/-- Canonical representative in `[-\pi, \pi)` of a real angle modulo $2\pi$. -/
noncomputable def wrapAngle (u : ℝ) : ℝ :=
  u - 2 * Real.pi * (⌊(u + Real.pi) / (2 * Real.pi)⌋ : ℝ)

theorem wrapAngle_def (u : ℝ) :
    wrapAngle u = u - 2 * Real.pi * (⌊(u + Real.pi) / (2 * Real.pi)⌋ : ℝ) := by rw [wrapAngle]

theorem wrapAngle_mem_Ico (u : ℝ) : wrapAngle u ∈ Set.Ico (-Real.pi) Real.pi := by
  rw [wrapAngle_def]
  have h1 := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((u + Real.pi) / (2 * Real.pi)))
  have h2 := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one ((u + Real.pi) / (2 * Real.pi)))
  exact ⟨by linarith, by linarith⟩

theorem cos_wrapAngle (u : ℝ) : Real.cos (wrapAngle u) = Real.cos u := by
  rw [wrapAngle_def]; simpa [sub_eq_add_neg, mul_comm (2 * Real.pi)] using
    (Real.cos_periodic.int_mul (-⌊(u + Real.pi) / (2 * Real.pi)⌋)) u

theorem sin_wrapAngle (u : ℝ) : Real.sin (wrapAngle u) = Real.sin u := by
  rw [wrapAngle_def]; simpa [sub_eq_add_neg, mul_comm (2 * Real.pi)] using
    (Real.sin_periodic.int_mul (-⌊(u + Real.pi) / (2 * Real.pi)⌋)) u

theorem interactionH_wrapAngle (β u : ℝ) : interactionH β (wrapAngle u) = interactionH β u := by
  rw [wrapAngle_def]; simpa [sub_eq_add_neg, mul_comm (2 * Real.pi)] using
    ((interactionH_periodic β).int_mul (-⌊(u + Real.pi) / (2 * Real.pi)⌋)) u

theorem interactionG_wrapAngle (β u : ℝ) : interactionG β (wrapAngle u) = interactionG β u := by
  rw [wrapAngle_def]; simpa [sub_eq_add_neg, mul_comm (2 * Real.pi)] using
    ((interactionG_periodic β).int_mul (-⌊(u + Real.pi) / (2 * Real.pi)⌋)) u

theorem sphericalDist_polarSphere2D_eq_abs_wrapAngle (α γ : ℝ) :
    Metric.sphericalDist 1 (polarSphere2D α) (polarSphere2D γ) = |wrapAngle (α - γ)| := by
  rw [sphericalDist_polarSphere2D_eq_arccos_cos]
  have hw := wrapAngle_mem_Ico (α - γ)
  rw [← cos_wrapAngle (α - γ), ← Real.cos_abs,
    Real.arccos_cos (abs_nonneg _) (abs_le.mpr ⟨by linarith [hw.1], hw.2.le⟩)]

theorem polarSphere2D_eq_iff_wrapAngle_zero (α γ : ℝ) :
    polarSphere2D α = polarSphere2D γ ↔ wrapAngle (α - γ) = 0 := by
  constructor
  · intro h
    rw [← abs_eq_zero, ← sphericalDist_polarSphere2D_eq_abs_wrapAngle, h,
      sphericalDist_polarSphere2D_eq_arccos_cos, sub_self, Real.cos_zero, Real.arccos_one]
  · intro hw
    have hd : Metric.sphericalDist 1 (polarSphere2D α) (polarSphere2D γ) = 0 := by
      rw [sphericalDist_polarSphere2D_eq_abs_wrapAngle, hw, abs_zero]
    have hn : ‖(polarSphere2D α : EuclideanSpace ℝ (Fin 2)) -
        (polarSphere2D γ : EuclideanSpace ℝ (Fin 2))‖ = 0 :=
      le_antisymm ((norm_sub_le_sphericalDist_one _ _).trans_eq hd) (norm_nonneg _)
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hn))

/-- **Isolated 1D critical points (`Lemma \ref{lemma:convergence}` hypothesis 1)**: for `β > 0`,
nonnegative weights `a j`, and at least one `0 < a j₀`, critical points of
`s ↦ fixedCentersE β θ a k (Function.update φ k s)` are isolated. -/
theorem fixedCentersE_isolated_critPts {m n : ℕ} {β : ℝ} (hβ : 0 < β) (θ : Fin m → ℝ)
    {a : Fin m → ℝ} (ha_nonneg : ∀ j : Fin m, 0 ≤ a j) (ha_pos : ∃ j₀ : Fin m, 0 < a j₀)
    (k : Fin n) (φ : Fin n → ℝ) (ψ : ℝ) :
    deriv (fun s : ℝ ↦ fixedCentersE β θ a k (Function.update φ k s)) ψ = 0 →
    ∃ δ > 0, ∀ ψ' : ℝ, |ψ' - ψ| < δ →
      deriv (fun s : ℝ ↦ fixedCentersE β θ a k (Function.update φ k s)) ψ' = 0 → ψ' = ψ := by
  intro _
  by_contra hnot; push Not at hnot
  choose seq hseq_dist hseq_zero hseq_ne using
    (fun N : ℕ ↦ hnot ((N : ℝ) + 1)⁻¹ (by positivity))
  let G : ℂ → ℂ := fun z ↦
    ∑ j ∈ Finset.Iio k, Complex.exp ((β : ℂ) * (Complex.cos (z - (φ j : ℂ)) - 1)) +
      ∑ j : Fin m, (a j : ℂ) * Complex.exp ((β : ℂ) * (Complex.cos (z - (θ j : ℂ)) - 1))
  let F : ℂ → ℂ := fun z ↦
    ∑ j ∈ Finset.Iio k,
        Complex.exp ((β : ℂ) * (Complex.cos ((φ j : ℂ) - z) - 1)) * Complex.sin ((φ j : ℂ) - z) +
      ∑ j : Fin m, (a j : ℂ) *
        (Complex.exp ((β : ℂ) * (Complex.cos ((θ j : ℂ) - z) - 1)) * Complex.sin ((θ j : ℂ) - z))
  have hF_real : ∀ s : ℝ, F (s : ℂ) =
      (-(deriv (fun r : ℝ ↦ fixedCentersE β θ a k (Function.update φ k r)) s) : ℂ) := fun s ↦ by
    rw [(hasDerivAt_fixedCentersE_update hβ.ne' θ a φ k s).deriv]
    simp only [F, interactionH_apply, Complex.ofReal_neg, neg_neg, Complex.ofReal_add,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_sub,
      Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_one]
  have hF_diff : Differentiable ℂ F :=
    (Differentiable.fun_sum fun j _ ↦
      ((Complex.differentiable_exp.comp (((Complex.differentiable_cos.comp
        ((differentiable_const _).sub differentiable_id)).sub_const 1).const_mul _)).mul
        (Complex.differentiable_sin.comp ((differentiable_const _).sub differentiable_id)))).add
      (Differentiable.fun_sum fun j _ ↦
        ((Complex.differentiable_exp.comp (((Complex.differentiable_cos.comp
          ((differentiable_const _).sub differentiable_id)).sub_const 1).const_mul _)).mul
          (Complex.differentiable_sin.comp
            ((differentiable_const _).sub differentiable_id))).const_mul _)
  have hfreq : ∃ᶠ z in 𝓝[≠] (ψ : ℂ), F z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨V, hV_open, hψV, hVU⟩ := mem_nhdsWithin.mp hU
    obtain ⟨r, hr_pos, hrV⟩ := Metric.isOpen_iff.mp hV_open (ψ : ℂ) hψV
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr_pos
    refine ⟨(seq N : ℂ), hVU ⟨hrV ?_, Complex.ofReal_injective.ne (hseq_ne N)⟩, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      exact (hseq_dist N).trans (by simpa [one_div] using hN)
    · rw [hF_real, hseq_zero N]; simp
  have hF_zero : ∀ z : ℂ, F z = 0 := fun z ↦
    (hF_diff.differentiableOn.analyticOnNhd
      isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ (ψ : ℂ)) hfreq (Set.mem_univ z)
  have hG_deriv : ∀ z : ℂ, HasDerivAt G ((β : ℂ) * F z) z := fun z ↦ by
    have hterm : ∀ α : ℝ, HasDerivAt
        (fun w : ℂ ↦ Complex.exp ((β : ℂ) * (Complex.cos (w - (α : ℂ)) - 1)))
        ((β : ℂ) * (Complex.exp ((β : ℂ) * (Complex.cos ((α : ℂ) - z) - 1)) *
          Complex.sin ((α : ℂ) - z))) z := fun α ↦ by
      have h1 : HasDerivAt (fun w : ℂ ↦ Complex.cos (w - (α : ℂ)) - 1)
          (-Complex.sin (z - (α : ℂ))) z := by
        simpa using ((Complex.hasDerivAt_cos (z - (α : ℂ))).comp z
          ((hasDerivAt_id z).sub_const _)).sub_const 1
      refine ((Complex.hasDerivAt_exp _).comp z (h1.const_mul (β : ℂ))).congr_deriv ?_
      rw [show z - (α : ℂ) = -((α : ℂ) - z) by ring, Complex.cos_neg, Complex.sin_neg]; ring
    refine ((HasDerivAt.fun_sum fun j (_ : j ∈ Finset.Iio k) ↦ hterm (φ j)).add
      (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
        (hterm (θ j)).const_mul (a j : ℂ))).congr_deriv ?_
    dsimp [F]; rw [_root_.mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hG_const : ∀ z : ℂ, G z = G 0 := fun z ↦
    is_const_of_deriv_eq_zero (fun w ↦ (hG_deriv w).differentiableAt)
      (fun w ↦ by rw [(hG_deriv w).deriv, hF_zero w, mul_zero]) z 0
  obtain ⟨j₀, hj₀_pos⟩ := ha_pos
  let E : ℝ → ℝ := fun y ↦ Real.exp (β * (Real.cosh y - 1))
  have hE_pos : ∀ y : ℝ, 0 < E y := fun y ↦ Real.exp_pos _
  have hcosh_top : Filter.Tendsto Real.cosh Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨max 0 (Real.log (2 * (|M| + 1))), fun y hy ↦ ?_⟩
    have h2 : 2 * (|M| + 1) ≤ Real.exp y := by
      simpa [Real.exp_log (by positivity : 0 < 2 * (|M| + 1))] using
        Real.exp_le_exp.mpr ((le_max_right _ _).trans hy)
    have hcosh_ge : Real.exp y / 2 ≤ Real.cosh y := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-y)]
    linarith [le_abs_self M]
  have hterm_lim : ∀ α : ℝ, Filter.Tendsto
      (fun y : ℝ ↦ (Complex.exp ((β : ℂ) *
        (Complex.cos ((θ j₀ : ℂ) + (y : ℂ) * Complex.I - (α : ℂ)) - 1))).re / E y)
      Filter.atTop (𝓝 (if Real.cos (θ j₀ - α) = 1 then 1 else 0)) := fun α ↦ by
    have hcos_id : ∀ y : ℝ,
        Complex.cos ((θ j₀ : ℂ) + (y : ℂ) * Complex.I - (α : ℂ)) =
          ((Real.cos (θ j₀ - α) * Real.cosh y : ℝ) : ℂ) -
            ((Real.sin (θ j₀ - α) * Real.sinh y : ℝ) : ℂ) * Complex.I := fun y ↦ by
      rw [show (θ j₀ : ℂ) + (y : ℂ) * Complex.I - (α : ℂ) =
          ((θ j₀ - α : ℝ) : ℂ) + (y : ℂ) * Complex.I by push_cast; ring,
        Complex.cos_add_mul_I]; push_cast; ring
    by_cases hcos1 : Real.cos (θ j₀ - α) = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcos1 h]
      have hsin0 : Real.sin (θ j₀ - α) = 0 := by
        have := Real.sin_sq_add_cos_sq (θ j₀ - α); rw [hcos1] at this
        nlinarith [sq_nonneg (Real.sin (θ j₀ - α))]
      have hval : ∀ y : ℝ, (Complex.exp ((β : ℂ) *
          (Complex.cos ((θ j₀ : ℂ) + (y : ℂ) * Complex.I - (α : ℂ)) - 1))).re / E y =
          1 := fun y ↦ by
        rw [hcos_id y, hcos1, hsin0, one_mul, zero_mul, Complex.ofReal_zero, zero_mul, sub_zero,
          ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
          Complex.ofReal_re]
        exact div_self (hE_pos y).ne'
      simp_rw [hval]; exact tendsto_const_nhds
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcos1]
      have hcos_lt : Real.cos (θ j₀ - α) < 1 := lt_of_le_of_ne (Real.cos_le_one _) hcos1
      have hneg_slope : β * (Real.cos (θ j₀ - α) - 1) < 0 :=
        mul_neg_of_pos_of_neg hβ (sub_neg.mpr hcos_lt)
      refine squeeze_zero_norm (fun y ↦ ?_)
        (Real.tendsto_exp_atBot.comp (hcosh_top.const_mul_atTop_of_neg hneg_slope))
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hE_pos y)]
      have hre_le : |(Complex.exp ((β : ℂ) *
          (Complex.cos ((θ j₀ : ℂ) + (y : ℂ) * Complex.I - (α : ℂ)) - 1))).re| ≤
          Real.exp (β * (Real.cos (θ j₀ - α) * Real.cosh y - 1)) := by
        refine (Complex.abs_re_le_norm _).trans_eq ?_
        rw [Complex.norm_exp, hcos_id y]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
          Complex.one_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
          Complex.sub_im, Complex.one_im]
        ring_nf
      refine (div_le_div_of_nonneg_right hre_le (hE_pos y).le).trans_eq ?_
      dsimp [E]; rw [← Real.exp_sub]; congr 1; ring
  let ind : ℝ → ℝ := fun α ↦ if Real.cos (θ j₀ - α) = 1 then 1 else 0
  have hind_nn : ∀ α : ℝ, 0 ≤ ind α := fun α ↦ by dsimp [ind]; split_ifs <;> norm_num
  let C : ℝ := (∑ j ∈ Finset.Iio k, ind (φ j)) + ∑ j : Fin m, a j * ind (θ j)
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ ∑ j ∈ Finset.Iio k, ind (φ j) := Finset.sum_nonneg fun j _ ↦ hind_nn (φ j)
    have h2 : a j₀ ≤ ∑ j : Fin m, a j * ind (θ j) := by
      have hj₀ : a j₀ = a j₀ * ind (θ j₀) := by simp [ind, sub_self, Real.cos_zero]
      rw [hj₀]
      exact Finset.single_le_sum (f := fun j ↦ a j * ind (θ j))
        (fun j _ ↦ mul_nonneg (ha_nonneg j) (hind_nn (θ j))) (Finset.mem_univ j₀)
    linarith
  have hlim_C : Filter.Tendsto
      (fun y : ℝ ↦ (G ((θ j₀ : ℂ) + (y : ℂ) * Complex.I)).re / E y) Filter.atTop (𝓝 C) := by
    have hrewrite : (fun y : ℝ ↦ (G ((θ j₀ : ℂ) + (y : ℂ) * Complex.I)).re / E y) =
        fun y : ℝ ↦
          (∑ j ∈ Finset.Iio k,
            (Complex.exp ((β : ℂ) *
              (Complex.cos ((θ j₀ : ℂ) + (y : ℂ) * Complex.I - (φ j : ℂ)) - 1))).re / E y) +
          ∑ j : Fin m, a j *
            ((Complex.exp ((β : ℂ) *
              (Complex.cos ((θ j₀ : ℂ) + (y : ℂ) * Complex.I - (θ j : ℂ)) - 1))).re / E y) := by
      ext y
      simp only [G, Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_div, Finset.sum_div, mul_div_assoc]
    rw [hrewrite]
    have hsum_tend : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ) (l : ι → ℝ),
        (∀ j ∈ s, Filter.Tendsto (f j) Filter.atTop (𝓝 (l j))) →
        Filter.Tendsto (fun y ↦ ∑ j ∈ s, f j y) Filter.atTop (𝓝 (∑ j ∈ s, l j)) := by
      intro ι _ s f l hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    dsimp only [C, ind]
    let f₁ : Fin n → ℝ → ℝ := fun j y ↦ (Complex.exp ((β : ℂ) *
      (Complex.cos ((θ j₀ : ℂ) + (y : ℂ) * Complex.I - (φ j : ℂ)) - 1))).re / E y
    let f₂ : Fin m → ℝ → ℝ := fun j y ↦ a j * ((Complex.exp ((β : ℂ) *
      (Complex.cos ((θ j₀ : ℂ) + (y : ℂ) * Complex.I - (θ j : ℂ)) - 1))).re / E y)
    let l₁ : Fin n → ℝ := fun j ↦ if Real.cos (θ j₀ - φ j) = 1 then 1 else 0
    let l₂ : Fin m → ℝ := fun j ↦ a j * (if Real.cos (θ j₀ - θ j) = 1 then 1 else 0)
    have hsum₁ : Filter.Tendsto (fun y ↦ ∑ j ∈ Finset.Iio k, f₁ j y)
        Filter.atTop (𝓝 (∑ j ∈ Finset.Iio k, l₁ j)) :=
      hsum_tend (Finset.Iio k) f₁ l₁ fun j _ ↦ hterm_lim (φ j)
    have hsum₂ : Filter.Tendsto (fun y ↦ ∑ j : Fin m, f₂ j y)
        Filter.atTop (𝓝 (∑ j : Fin m, l₂ j)) :=
      hsum_tend Finset.univ f₂ l₂ fun j _ ↦ (hterm_lim (θ j)).const_mul (a j)
    exact hsum₁.add hsum₂
  have hlim_0 : Filter.Tendsto
      (fun y : ℝ ↦ (G ((θ j₀ : ℂ) + (y : ℂ) * Complex.I)).re / E y) Filter.atTop (𝓝 0) := by
    simp_rw [fun y : ℝ ↦ show (G ((θ j₀ : ℂ) + (y : ℂ) * Complex.I)).re / E y = (G 0).re / E y by
      rw [hG_const ((θ j₀ : ℂ) + (y : ℂ) * Complex.I)]]
    exact tendsto_const_nhds.div_atTop
      (Real.tendsto_exp_atTop.comp ((hcosh_top.atTop_add tendsto_const_nhds).const_mul_atTop hβ))
  exact hC_pos.ne' (tendsto_nhds_unique hlim_C hlim_0)

end CircularGeometryAndIsolation

end Papers.arxiv_2411_04990
