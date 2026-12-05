module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Hashemitaheri, T. T. Le, T. Khan,
   H. Cherukuri, "Sensitivity Analysis and Monte Carlo Based Uncertainty Quantification of the
   In-process Modal Parameters in Milling", arXiv:2407.10202 (v1),
   https://arxiv.org/abs/2407.10202v1. Dedicated to the public domain (2024) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv

/-!
# Multivariate Minimum-Norm Newton–Raphson Parameter Identification

This module formalizes the inverse parameter-identification optimization framework of
M. Hashemitaheri, T. T. Le, T. Khan, and H. Cherukuri, *Sensitivity Analysis and Monte Carlo Based
Uncertainty Quantification of the In-process Modal Parameters in Milling* (`arXiv:2407.10202v1`),
on the Euclidean $L^2$ parameter space `EuclideanSpace ℝ (Fin m)` where
`‖S‖ ^ 2 = ∑ i, (S i) ^ 2` matches $\|S\|^2$ in the multivariate update rule.

For an objective $L : \mathbb{R}^m \to \mathbb{R}$, forward finite-difference sensitivities
$S_i = (L(p + \varepsilon e_i) - L(p)) / \varepsilon$ drive the damped minimum-norm update
$$p_i \leftarrow p_i - \frac{L(p)\,S_i}{\|S\|^2}\,\alpha, \qquad \alpha \in (0, 1],$$
which at $\alpha = 1$ is the unique Euclidean minimum-norm (Moore–Penrose) step solving the
linearized equation $L(p) + \langle S, q - p \rangle = 0$ and coincides with Polyak's step size
for nonnegative objectives with zero optimal value $L(p^*) = 0$.

## Main declarations

- **Coordinate perturbations and finite-difference sensitivity**:
  `coordShift`, `fdPartial`, `fdSensitivity`, `norm_fdSensitivity_sq`, `fdSensitivity_affine`,
  `fdSensitivity_half_norm_sub_sq`, `tendsto_fdPartial_of_hasFDerivAt`,
  `tendsto_fdSensitivity_of_hasGradientAt`.
- **Damped minimum-norm multivariate Newton–Raphson step**:
  `newtonStep`, `fdNewtonStep`, `fdNewtonIter`, `newtonStep_apply`, `newtonStep_dim_one_apply`,
  `newtonStep_eq_self_iff`, `linearized_residual_newtonStep`, `pythagorean_newtonStep_one`,
  `norm_newtonStep_one_sub_le`, `eq_newtonStep_one_of_norm_le`.
- **Fejér / Polyak contraction, complexity, and non-monotone convergence**:
  `norm_newtonStep_sub_root_sq_le`, `norm_newtonStep_sub_root_le`,
  `norm_newtonStep_sub_root_sq_le_of_convex`, `sum_sq_div_norm_sq_le_of_newton_seq`,
  `exists_min_iterate_le_inv_sqrt`, `norm_newtonStep_sub_sq_le_geometric`,
  `norm_newton_seq_sub_sq_le_geometric`, `exists_nonmonotone_newton_trajectory`.
- **Convergence-enhancing adjustments**:
  `relJump`, `relJump_pos_of_gt_neg_one`, `acceptedJump`, `apply_acceptedJump_le`,
  `apply_acceptedJump_lt_iff`, `strict_escape_local_min_of_acceptedJump`, `stagnationJumpStep`,
  `meetsThreshold`, `bestPilotIndex`, `bestPilotGuess`, `bestPilotGuess_mem_range`,
  `le_of_bestPilotGuess`.

## Source correspondence

- **Section 2, Equation (5)**: `newtonStep`, `fdNewtonStep`,
  `fdNewtonIter`, `newtonStep_apply`, `newtonStep_dim_one_apply`, `newtonStep_eq_self_iff`,
  `linearized_residual_newtonStep`, `pythagorean_newtonStep_one`, `norm_newtonStep_one_sub_le`,
  `eq_newtonStep_one_of_norm_le`, `norm_newtonStep_sub_root_sq_le`,
  `exists_min_iterate_le_inv_sqrt`, `norm_newtonStep_sub_sq_le_geometric`.
- **Section 2, Equation (6)**: `coordShift`, `fdPartial`,
  `fdSensitivity`, `norm_fdSensitivity_sq`, `fdSensitivity_affine`,
  `fdSensitivity_half_norm_sub_sq`, `tendsto_fdPartial_of_hasFDerivAt`,
  `tendsto_fdSensitivity_of_hasGradientAt`.
- **Section 2, lines 239–243 (stopping threshold, stagnation jumps, greedy jump acceptance, and
  diverse initial guesses)**: `relJump`, `acceptedJump`, `stagnationJumpStep`, `meetsThreshold`,
  `bestPilotGuess`, `le_of_bestPilotGuess`.
- **Section 3.1, line 273 (non-monotone objective trajectories that still converge)**:
  `nonmonotoneValleyLoss`, `exists_nonmonotone_newton_trajectory`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2407_10202

/-! ### Coordinate perturbations and finite-difference sensitivity -/

section FiniteDifference

/-- Coordinate perturbation `p + δ • eᵢ` in Euclidean parameter space `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def coordShift {m : ℕ} (i : Fin m) (δ : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  p + δ • EuclideanSpace.single i 1

theorem coordShift_def {m : ℕ} (i : Fin m) (δ : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    coordShift i δ p = p + δ • EuclideanSpace.single i 1 := rfl

theorem coordShift_apply {m : ℕ} (i j : Fin m) (δ : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    (coordShift i δ p) j = p j + if j = i then δ else 0 := by simp [coordShift, PiLp.single_apply]

@[simp, grind =]
theorem coordShift_apply_self {m : ℕ} (i : Fin m) (δ : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    (coordShift i δ p) i = p i + δ := by simp [coordShift_apply]

theorem coordShift_apply_of_ne {m : ℕ} {i j : Fin m} (h : j ≠ i) (δ : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) : (coordShift i δ p) j = p j := by simp [coordShift_apply, h]

@[simp, grind =]
theorem coordShift_zero {m : ℕ} (i : Fin m) (p : EuclideanSpace ℝ (Fin m)) :
    coordShift i 0 p = p := by simp [coordShift]

theorem coordShift_coordShift_same {m : ℕ} (i : Fin m) (δ₁ δ₂ : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    coordShift i δ₂ (coordShift i δ₁ p) = coordShift i (δ₁ + δ₂) p := by
  rw [coordShift, coordShift, coordShift, add_smul, add_assoc]

theorem coordShift_comm {m : ℕ} (i j : Fin m) (δ₁ δ₂ : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    coordShift i δ₁ (coordShift j δ₂ p) = coordShift j δ₂ (coordShift i δ₁ p) := by
  simp only [coordShift]; abel

@[simp, grind =]
theorem coordShift_sub_self {m : ℕ} (i : Fin m) (δ : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    coordShift i δ p - p = δ • EuclideanSpace.single i 1 := add_sub_cancel_left p _

/-- The Euclidean distance moved by `coordShift i δ p` equals `|δ|`. -/
theorem norm_coordShift_sub_eq_abs {m : ℕ} (i : Fin m) (δ : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    ‖coordShift i δ p - p‖ = |δ| := by
  rw [coordShift_sub_self, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]

/-- Forward finite-difference partial sensitivity `(L (coordShift i ε p) - L p) / ε` with respect
to coordinate `i : Fin m` at step size `ε`. -/
noncomputable def fdPartial {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ) (ε : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (i : Fin m) : ℝ := (L (coordShift i ε p) - L p) / ε

theorem fdPartial_def {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ) (ε : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    fdPartial L ε p i = (L (coordShift i ε p) - L p) / ε := rfl

@[simp]
theorem fdPartial_const {m : ℕ} (c ε : ℝ) (p : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    fdPartial (fun _ ↦ c) ε p i = 0 := by simp [fdPartial]

theorem fdPartial_add {m : ℕ} (L₁ L₂ : EuclideanSpace ℝ (Fin m) → ℝ) (ε : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    fdPartial (fun q ↦ L₁ q + L₂ q) ε p i = fdPartial L₁ ε p i + fdPartial L₂ ε p i := by
  simp only [fdPartial]; ring

theorem fdPartial_const_mul {m : ℕ} (c : ℝ) (L : EuclideanSpace ℝ (Fin m) → ℝ) (ε : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    fdPartial (fun q ↦ c * L q) ε p i = c * fdPartial L ε p i := by
  simp only [fdPartial]; ring

/-- Forward finite-difference sensitivity vector in `EuclideanSpace ℝ (Fin m)` whose `i`-th
coordinate is `fdPartial L ε p i`. -/
noncomputable def fdSensitivity {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ) (ε : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ fdPartial L ε p i)

theorem fdSensitivity_def {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ) (ε : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) :
    fdSensitivity L ε p = WithLp.toLp 2 (fun i ↦ fdPartial L ε p i) := rfl

@[simp, grind =]
theorem fdSensitivity_apply {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ) (ε : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (fdSensitivity L ε p) i = fdPartial L ε p i := rfl

@[simp]
theorem fdSensitivity_const {m : ℕ} (c ε : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    fdSensitivity (fun _ ↦ c) ε p = 0 := by ext i; simp

@[simp, grind =]
theorem fdSensitivity_eq_zero_iff {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ) (ε : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) :
    fdSensitivity L ε p = 0 ↔ ∀ i : Fin m, fdPartial L ε p i = 0 := by simp [PiLp.ext_iff]

/-- The squared Euclidean norm of `fdSensitivity L ε p` equals the sum of squared coordinate
finite-difference sensitivities. -/
theorem norm_fdSensitivity_sq {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ) (ε : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) :
    ‖fdSensitivity L ε p‖ ^ 2 = ∑ i : Fin m, fdPartial L ε p i ^ 2 :=
  EuclideanSpace.real_norm_sq_eq (fdSensitivity L ε p)

/-- For any nonzero step `ε ≠ 0`, the forward finite-difference partial sensitivity of an affine
function `q ↦ c + ⟪g, q⟫` recovers `g i` exactly. -/
theorem fdPartial_affine {m : ℕ} (c : ℝ) (g p : EuclideanSpace ℝ (Fin m)) {ε : ℝ}
    (hε : ε ≠ 0) (i : Fin m) : fdPartial (fun q ↦ c + ⟪g, q⟫) ε p i = g i := by
  rw [fdPartial, coordShift, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]
  simp only [conj_trivial, one_mul]; field_simp; ring

/-- For any nonzero step `ε ≠ 0`, `fdSensitivity` recovers the exact Euclidean gradient `g` of an
affine function `q ↦ c + ⟪g, q⟫`. -/
theorem fdSensitivity_affine {m : ℕ} (c : ℝ) (g p : EuclideanSpace ℝ (Fin m)) {ε : ℝ} (hε : ε ≠ 0) :
    fdSensitivity (fun q ↦ c + ⟪g, q⟫) ε p = g := by ext i; exact fdPartial_affine c g p hε i

/-- Exact forward finite-difference partial sensitivity of `q ↦ (1 / 2) * ‖q - pStar‖ ^ 2` for
`ε ≠ 0`, exhibiting the exact `ε / 2` discretization bias. -/
theorem fdPartial_half_norm_sub_sq {m : ℕ} (pStar p : EuclideanSpace ℝ (Fin m)) {ε : ℝ}
    (hε : ε ≠ 0) (i : Fin m) :
    fdPartial (fun q ↦ (1 / 2 : ℝ) * ‖q - pStar‖ ^ 2) ε p i = (p i - pStar i) + ε / 2 := by
  have hshift : coordShift i ε p - pStar = (p - pStar) + ε • EuclideanSpace.single i 1 := by
    rw [coordShift]; abel
  have hnorm : ‖(p - pStar) + ε • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 =
      ‖p - pStar‖ ^ 2 + 2 * ε * (p i - pStar i) + ε ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, EuclideanSpace.inner_single_right, norm_smul,
      Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one, sq_abs]
    simp only [conj_trivial, one_mul, PiLp.sub_apply]; ring
  rw [fdPartial, hshift, hnorm]; field_simp; ring

/-- Exact vector formula for `fdSensitivity` on `q ↦ (1 / 2) * ‖q - pStar‖ ^ 2` when `ε ≠ 0`. -/
theorem fdSensitivity_half_norm_sub_sq {m : ℕ} (pStar p : EuclideanSpace ℝ (Fin m)) {ε : ℝ}
    (hε : ε ≠ 0) :
    fdSensitivity (fun q ↦ (1 / 2 : ℝ) * ‖q - pStar‖ ^ 2) ε p =
      (p - pStar) + (ε / 2) • WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by
  ext i; rw [fdSensitivity_apply, fdPartial_half_norm_sub_sq pStar p hε i]; simp

/-- If `L` has Fréchet derivative `f'` at `p`, then `fdPartial L ε p i` converges to
`f' (EuclideanSpace.single i 1)` as `ε → 0` through nonzero values. -/
theorem tendsto_fdPartial_of_hasFDerivAt {m : ℕ} {L : EuclideanSpace ℝ (Fin m) → ℝ}
    {f' : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ} {p : EuclideanSpace ℝ (Fin m)}
    (hL : HasFDerivAt L f' p) (i : Fin m) :
    Tendsto (fun ε ↦ fdPartial L ε p i) (𝓝[≠] 0) (𝓝 (f' (EuclideanSpace.single i 1))) := by
  have hcurve : HasDerivAt (fun ε : ℝ ↦ coordShift i ε p) (EuclideanSpace.single i 1) 0 := by
    let e : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i 1
    have h0 : HasDerivAt (fun ε : ℝ ↦ p + ε • e) ((1 : ℝ) • e) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add p
    simpa only [coordShift, e, one_smul] using h0
  have hcomp := ((coordShift_zero i p).symm ▸ hL).comp_hasDerivAt 0 hcurve
  simpa [fdPartial, coordShift_zero, div_eq_inv_mul] using
    hasDerivAt_iff_tendsto_slope_zero.mp hcomp

/-- If `L` has Euclidean gradient `g` at `p`, then `fdSensitivity L ε p` converges to `g` in
`EuclideanSpace ℝ (Fin m)` as `ε → 0` (`𝓝[≠] 0`). -/
theorem tendsto_fdSensitivity_of_hasGradientAt {m : ℕ} {L : EuclideanSpace ℝ (Fin m) → ℝ}
    {g p : EuclideanSpace ℝ (Fin m)} (hL : HasGradientAt L g p) :
    Tendsto (fun ε ↦ fdSensitivity L ε p) (𝓝[≠] 0) (𝓝 g) := by
  have hcoord : ∀ i : Fin m, Tendsto (fun ε ↦ fdPartial L ε p i) (𝓝[≠] 0) (𝓝 (g i)) := fun i ↦ by
    simpa [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right] using
      tendsto_fdPartial_of_hasFDerivAt hL.hasFDerivAt i
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr hcoord)

end FiniteDifference

/-! ### Damped minimum-norm multivariate Newton–Raphson step -/

section NewtonStep

/-- Damped minimum-norm multivariate Newton–Raphson parameter update
`p - (α * L p / ‖S‖ ^ 2) • S` in `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def newtonStep {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (S : EuclideanSpace ℝ (Fin m)) (α : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) := p - (α * L p / ‖S‖ ^ 2) • S

theorem newtonStep_def {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (S : EuclideanSpace ℝ (Fin m)) (α : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    newtonStep L S α p = p - (α * L p / ‖S‖ ^ 2) • S := rfl

/-- Coordinate formula for `newtonStep` matching $p_i - \frac{L(p) S_i}{\|S\|^2} \alpha$. -/
@[simp, grind =]
theorem newtonStep_apply {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (S : EuclideanSpace ℝ (Fin m)) (α : ℝ) (p : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (newtonStep L S α p) i = p i - (L p * S i / ‖S‖ ^ 2) * α := by
  simp only [newtonStep, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

@[simp, grind =]
theorem newtonStep_pace_zero {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (S : EuclideanSpace ℝ (Fin m)) (p : EuclideanSpace ℝ (Fin m)) :
    newtonStep L S 0 p = p := by simp [newtonStep]

theorem newtonStep_of_apply_eq_zero {m : ℕ} {L : EuclideanSpace ℝ (Fin m) → ℝ}
    (S : EuclideanSpace ℝ (Fin m)) (α : ℝ) {p : EuclideanSpace ℝ (Fin m)} (hL : L p = 0) :
    newtonStep L S α p = p := by simp [newtonStep, hL]

theorem newtonStep_sub_self {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (S : EuclideanSpace ℝ (Fin m)) (α : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    newtonStep L S α p - p = -((α * L p / ‖S‖ ^ 2) • S) := sub_sub_cancel_left p _

/-- For nonzero sensitivity `S ≠ 0`, the Euclidean step length of `newtonStep L S α p` is
`|α * L p| / ‖S‖`. -/
theorem norm_newtonStep_sub_self {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    {S : EuclideanSpace ℝ (Fin m)} (hS : S ≠ 0) (α : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    ‖newtonStep L S α p - p‖ = |α * L p| / ‖S‖ := by
  have hnorm : ‖S‖ ≠ 0 := norm_ne_zero_iff.mpr hS
  rw [newtonStep_sub_self, norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_sq]
  field_simp

/-- Forward finite-difference damped Newton–Raphson step using `fdSensitivity L ε p`. -/
noncomputable def fdNewtonStep {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ) (ε α : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  newtonStep L (fdSensitivity L ε p) α p

theorem fdNewtonStep_def {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ) (ε α : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) :
    fdNewtonStep L ε α p = newtonStep L (fdSensitivity L ε p) α p := rfl

@[simp, grind =]
theorem fdNewtonStep_apply {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ) (ε α : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (fdNewtonStep L ε α p) i =
      p i - (L p * fdPartial L ε p i / ‖fdSensitivity L ε p‖ ^ 2) * α := by simp [fdNewtonStep]

theorem fdNewtonStep_of_apply_eq_zero {m : ℕ} {L : EuclideanSpace ℝ (Fin m) → ℝ}
    (ε α : ℝ) {p : EuclideanSpace ℝ (Fin m)} (hL : L p = 0) :
    fdNewtonStep L ε α p = p := newtonStep_of_apply_eq_zero _ α hL

/-- Iterated trajectory `(fdNewtonStep L ε α)^[k] p₀` of the finite-difference multivariate
Newton–Raphson method starting at initial guess `p₀`. -/
noncomputable def fdNewtonIter {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ) (ε α : ℝ)
    (k : ℕ) (p₀ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (fdNewtonStep L ε α)^[k] p₀

theorem fdNewtonIter_def {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ) (ε α : ℝ)
    (k : ℕ) (p₀ : EuclideanSpace ℝ (Fin m)) :
    fdNewtonIter L ε α k p₀ = (fdNewtonStep L ε α)^[k] p₀ := rfl

@[simp, grind =]
theorem fdNewtonIter_zero {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ) (ε α : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin m)) : fdNewtonIter L ε α 0 p₀ = p₀ := rfl

theorem fdNewtonIter_succ {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ) (ε α : ℝ)
    (k : ℕ) (p₀ : EuclideanSpace ℝ (Fin m)) :
    fdNewtonIter L ε α (k + 1) p₀ = fdNewtonStep L ε α (fdNewtonIter L ε α k p₀) :=
  Function.iterate_succ_apply' (fdNewtonStep L ε α) k p₀

/-- Any exact zero `L p₀ = 0` is stationary under all finite-difference Newton–Raphson iterates. -/
theorem fdNewtonIter_eq_self_of_apply_eq_zero {m : ℕ} {L : EuclideanSpace ℝ (Fin m) → ℝ}
    (ε α : ℝ) {p₀ : EuclideanSpace ℝ (Fin m)} (hL : L p₀ = 0) (k : ℕ) :
    fdNewtonIter L ε α k p₀ = p₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fdNewtonIter_succ, ih, fdNewtonStep_of_apply_eq_zero ε α hL]

/-- In dimension `m = 1` with `S 0 ≠ 0`, `newtonStep` reduces to the classical damped scalar
Newton–Raphson formula `p 0 - α * L p / S 0`. -/
theorem newtonStep_dim_one_apply (L : EuclideanSpace ℝ (Fin 1) → ℝ)
    (S : EuclideanSpace ℝ (Fin 1)) (α : ℝ) (p : EuclideanSpace ℝ (Fin 1)) (hS : S 0 ≠ 0) :
    (newtonStep L S α p) 0 = p 0 - α * L p / S 0 := by
  have hnorm : ‖S‖ ^ 2 = S 0 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  rw [newtonStep_apply, hnorm]
  field_simp

/-- When `S ≠ 0` and `α ≠ 0`, a parameter vector `p` is a fixed point of `newtonStep L S α` if and
only if `p` is a root of `L`. -/
theorem newtonStep_eq_self_iff {m : ℕ} {L : EuclideanSpace ℝ (Fin m) → ℝ}
    {S : EuclideanSpace ℝ (Fin m)} {α : ℝ} {p : EuclideanSpace ℝ (Fin m)}
    (hS : S ≠ 0) (hα : α ≠ 0) :
    newtonStep L S α p = p ↔ L p = 0 := by
  have hnorm : ‖S‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hS)
  refine ⟨fun h ↦ ?_, newtonStep_of_apply_eq_zero S α⟩
  rcases smul_eq_zero.mp (sub_eq_self.mp h) with hscal | hS0
  · exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hscal).resolve_right hnorm)).resolve_left hα
  · exact False.elim (hS hS0)

/-- Linearized residual identity: for `S ≠ 0`, the first-order Taylor model `L p + ⟪S, q - p⟫`
evaluated at `q = newtonStep L S α p` equals `(1 - α) * L p`. -/
theorem linearized_residual_newtonStep {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    {S : EuclideanSpace ℝ (Fin m)} (hS : S ≠ 0) (α : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    L p + ⟪S, newtonStep L S α p - p⟫ = (1 - α) * L p := by
  have hnorm : ‖S‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hS)
  rw [newtonStep_sub_self, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- At unit pace `α = 1` and `S ≠ 0`, `newtonStep L S 1 p` solves `L p + ⟪S, q - p⟫ = 0`. -/
theorem linearized_residual_newtonStep_one {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    {S : EuclideanSpace ℝ (Fin m)} (hS : S ≠ 0) (p : EuclideanSpace ℝ (Fin m)) :
    L p + ⟪S, newtonStep L S 1 p - p⟫ = 0 := by
  simpa using linearized_residual_newtonStep L hS 1 p

/-- On any nonconstant affine function `q ↦ c + ⟪g, q⟫` (`g ≠ 0`) with nonzero step `ε ≠ 0`, a
single unit-pace `fdNewtonStep` reaches an exact root from any starting point `p`. -/
theorem apply_fdNewtonStep_affine_one {m : ℕ} (c : ℝ) {g : EuclideanSpace ℝ (Fin m)}
    (hg : g ≠ 0) {ε : ℝ} (hε : ε ≠ 0) (p : EuclideanSpace ℝ (Fin m)) :
    (fun q ↦ c + ⟪g, q⟫) (fdNewtonStep (fun q ↦ c + ⟪g, q⟫) ε 1 p) = 0 := by
  rw [fdNewtonStep, fdSensitivity_affine c g p hε]
  dsimp only
  rw [show c + ⟪g, newtonStep (fun q ↦ c + ⟪g, q⟫) g 1 p⟫ =
    (c + ⟪g, p⟫) + ⟪g, newtonStep (fun q ↦ c + ⟪g, q⟫) g 1 p - p⟫ by rw [inner_sub_right]; ring,
    linearized_residual_newtonStep_one (fun q ↦ c + ⟪g, q⟫) hg p]

/-- Orthogonal Pythagorean decomposition of the linearized solution hyperplane: for `S ≠ 0` and any
`q` solving `L p + ⟪S, q - p⟫ = 0`, `newtonStep L S 1 p - p` is orthogonal to
`q - newtonStep L S 1 p`. -/
theorem pythagorean_newtonStep_one {m : ℕ} {L : EuclideanSpace ℝ (Fin m) → ℝ}
    {S p q : EuclideanSpace ℝ (Fin m)} (hS : S ≠ 0) (hq : L p + ⟪S, q - p⟫ = 0) :
    ‖newtonStep L S 1 p - p‖ ^ 2 + ‖q - newtonStep L S 1 p‖ ^ 2 = ‖q - p‖ ^ 2 := by
  set p₁ := newtonStep L S 1 p
  have hp₁ : L p + ⟪S, p₁ - p⟫ = 0 := linearized_residual_newtonStep_one L hS p
  have horthS : ⟪S, q - p₁⟫ = 0 := by
    rw [show q - p₁ = (q - p) - (p₁ - p) by abel, inner_sub_right]
    linarith
  have horth : ⟪p₁ - p, q - p₁⟫ = 0 := by
    rw [newtonStep_sub_self, inner_neg_left, inner_smul_left, horthS, mul_zero, neg_zero]
  rw [show q - p = (p₁ - p) + (q - p₁) by abel, norm_add_sq_real, horth]
  ring

/-- Moore–Penrose minimum-norm property: among all `q` solving `L p + ⟪S, q - p⟫ = 0` (`S ≠ 0`),
`newtonStep L S 1 p` achieves the minimal Euclidean step norm `‖q - p‖`. -/
theorem norm_newtonStep_one_sub_le {m : ℕ} {L : EuclideanSpace ℝ (Fin m) → ℝ}
    {S p q : EuclideanSpace ℝ (Fin m)} (hS : S ≠ 0) (hq : L p + ⟪S, q - p⟫ = 0) :
    ‖newtonStep L S 1 p - p‖ ≤ ‖q - p‖ := by
  have hpyth := pythagorean_newtonStep_one hS hq
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith [sq_nonneg ‖q - newtonStep L S 1 p‖])

/-- Uniqueness of the minimum-norm linearized step: if `q` solves `L p + ⟪S, q - p⟫ = 0` (`S ≠ 0`)
with `‖q - p‖ ≤ ‖newtonStep L S 1 p - p‖`, then `q = newtonStep L S 1 p`. -/
theorem eq_newtonStep_one_of_norm_le {m : ℕ} {L : EuclideanSpace ℝ (Fin m) → ℝ}
    {S p q : EuclideanSpace ℝ (Fin m)} (hS : S ≠ 0) (hq : L p + ⟪S, q - p⟫ = 0)
    (hnorm : ‖q - p‖ ≤ ‖newtonStep L S 1 p - p‖) :
    q = newtonStep L S 1 p := by
  have hpyth := pythagorean_newtonStep_one hS hq
  have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm
  have hzero : ‖q - newtonStep L S 1 p‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- For any solution `q` of `L p + ⟪S, q - p⟫ = 0` (`S ≠ 0`), `‖q - p‖ = ‖newtonStep L S 1 p - p‖`
holds if and only if `q = newtonStep L S 1 p`. -/
theorem norm_sub_eq_norm_newtonStep_one_sub_iff {m : ℕ} {L : EuclideanSpace ℝ (Fin m) → ℝ}
    {S p q : EuclideanSpace ℝ (Fin m)} (hS : S ≠ 0) (hq : L p + ⟪S, q - p⟫ = 0) :
    ‖q - p‖ = ‖newtonStep L S 1 p - p‖ ↔ q = newtonStep L S 1 p :=
  ⟨fun h ↦ eq_newtonStep_one_of_norm_le hS hq h.le, fun h ↦ h ▸ rfl⟩

end NewtonStep

/-! ### Fejér / Polyak contraction, complexity bounds, and non-monotone convergence -/

section ContractionAndNonMonotonicity

/-- Quantitative Polyak squared-distance bound: under `0 ≤ L p`, `0 ≤ α`, `S ≠ 0`, and
`L p ≤ ⟪S, p - pStar⟫`, `newtonStep L S α p` contracts squared distance to `pStar` by at least
`α * (2 - α) * L p ^ 2 / ‖S‖ ^ 2`. -/
theorem norm_newtonStep_sub_sq_le {m : ℕ} {L : EuclideanSpace ℝ (Fin m) → ℝ}
    {S p pStar : EuclideanSpace ℝ (Fin m)} {α : ℝ}
    (hLp : 0 ≤ L p) (hα : 0 ≤ α) (hS : S ≠ 0) (hSub : L p ≤ ⟪S, p - pStar⟫) :
    ‖newtonStep L S α p - pStar‖ ^ 2 ≤
      ‖p - pStar‖ ^ 2 - α * (2 - α) * L p ^ 2 / ‖S‖ ^ 2 := by
  have hSpos : 0 < ‖S‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hS)
  have hS_ne : ‖S‖ ^ 2 ≠ 0 := hSpos.ne'
  have hexp : ‖(p - pStar) - (α * L p / ‖S‖ ^ 2) • S‖ ^ 2 =
      ‖p - pStar‖ ^ 2 - 2 * (α * L p / ‖S‖ ^ 2) * ⟪S, p - pStar⟫ +
        α ^ 2 * L p ^ 2 / ‖S‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    field_simp
  have hinner : 2 * (α * L p / ‖S‖ ^ 2) * L p ≤ 2 * (α * L p / ‖S‖ ^ 2) * ⟪S, p - pStar⟫ :=
    mul_le_mul_of_nonneg_left hSub (by positivity)
  have halg : 2 * (α * L p / ‖S‖ ^ 2) * L p - α ^ 2 * L p ^ 2 / ‖S‖ ^ 2 =
      α * (2 - α) * L p ^ 2 / ‖S‖ ^ 2 := by field_simp
  rw [show newtonStep L S α p - pStar = (p - pStar) - (α * L p / ‖S‖ ^ 2) • S by
    rw [newtonStep, sub_right_comm], hexp]
  linarith

/-- Fejér / Polyak squared-distance contraction toward any zero `pStar` (`L pStar = 0`) under the
first-order subgradient inequality `L p + ⟪S, pStar - p⟫ ≤ L pStar`, `0 ≤ L p`, `0 ≤ α`, and
`S ≠ 0`. -/
theorem norm_newtonStep_sub_root_sq_le {m : ℕ} {L : EuclideanSpace ℝ (Fin m) → ℝ}
    {S p pStar : EuclideanSpace ℝ (Fin m)} {α : ℝ}
    (hRoot : L pStar = 0) (hLp : 0 ≤ L p) (hα : 0 ≤ α) (hS : S ≠ 0)
    (hSub : L p + ⟪S, pStar - p⟫ ≤ L pStar) :
    ‖newtonStep L S α p - pStar‖ ^ 2 ≤
      ‖p - pStar‖ ^ 2 - α * (2 - α) * L p ^ 2 / ‖S‖ ^ 2 := by
  have hneg : ⟪S, pStar - p⟫ = -⟪S, p - pStar⟫ := by rw [← inner_neg_right, neg_sub]
  exact norm_newtonStep_sub_sq_le hLp hα hS (by linarith)

/-- Fejér monotonicity toward a zero `pStar` (`L pStar = 0`) for any pace `0 < α` with `α < 2`
(including every pace `α ∈ Set.Ioc 0 1`). -/
theorem norm_newtonStep_sub_root_le {m : ℕ} {L : EuclideanSpace ℝ (Fin m) → ℝ}
    {S p pStar : EuclideanSpace ℝ (Fin m)} {α : ℝ}
    (hRoot : L pStar = 0) (hLp : 0 ≤ L p) (hα₀ : 0 < α) (hα₂ : α < 2) (hS : S ≠ 0)
    (hSub : L p + ⟪S, pStar - p⟫ ≤ L pStar) :
    ‖newtonStep L S α p - pStar‖ ≤ ‖p - pStar‖ := by
  have hq := norm_newtonStep_sub_root_sq_le hRoot hLp hα₀.le hS hSub
  have hdec : 0 ≤ α * (2 - α) * L p ^ 2 / ‖S‖ ^ 2 := by
    have : 0 < 2 - α := sub_pos.mpr hα₂
    positivity
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- Strict Fejér contraction toward `pStar` whenever `0 < L p`, `0 < α`, `α < 2`, `S ≠ 0`, and
`L p ≤ ⟪S, p - pStar⟫`. -/
theorem norm_newtonStep_sub_root_lt {m : ℕ} {L : EuclideanSpace ℝ (Fin m) → ℝ}
    {S p pStar : EuclideanSpace ℝ (Fin m)} {α : ℝ}
    (hLp : 0 < L p) (hα₀ : 0 < α) (hα₂ : α < 2) (hS : S ≠ 0) (hSub : L p ≤ ⟪S, p - pStar⟫) :
    ‖newtonStep L S α p - pStar‖ < ‖p - pStar‖ := by
  have hq := norm_newtonStep_sub_sq_le hLp.le hα₀.le hS hSub
  have hSpos : 0 < ‖S‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hS)
  have h2 : 0 < 2 - α := sub_pos.mpr hα₂
  have hdec : 0 < α * (2 - α) * L p ^ 2 / ‖S‖ ^ 2 := by positivity
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- First-order global subgradient inequality for convex functions on `EuclideanSpace ℝ (Fin m)`
with Riesz gradient `S` at `p`: `L p + ⟪S, q - p⟫ ≤ L q` for every `q`. -/
theorem le_sub_of_convexOn_hasGradientAt {m : ℕ} {L : EuclideanSpace ℝ (Fin m) → ℝ}
    {S p : EuclideanSpace ℝ (Fin m)} (hConv : ConvexOn ℝ Set.univ L)
    (hGrad : HasGradientAt L S p) (q : EuclideanSpace ℝ (Fin m)) :
    L p + ⟪S, q - p⟫ ≤ L q := by
  let line : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin m) := AffineMap.lineMap p q
  have hConv1D : ConvexOn ℝ Set.univ (L ∘ line) := by simpa using hConv.comp_affineMap line
  have hlineDeriv : HasDerivAt (fun t : ℝ ↦ line t) (q - p) 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ t • (q - p) + p) ((1 : ℝ) • (q - p)) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).smul_const (q - p)).add_const p
    simpa only [line, AffineMap.lineMap_apply_module', one_smul] using h0
  have hfd : HasFDerivAt L (InnerProductSpace.toDual ℝ _ S) (line 0) := by
    simpa [line] using hGrad.hasFDerivAt
  have hcompDeriv : HasDerivAt (L ∘ line) ⟪S, q - p⟫ 0 := by
    simpa [InnerProductSpace.toDual_apply_apply] using hfd.comp_hasDerivAt (0 : ℝ) hlineDeriv
  have hslope := hConv1D.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    zero_lt_one hcompDeriv
  have hslope_eq : slope (L ∘ line) 0 1 = L q - L p := by simp [slope_def_field, line]
  linarith

/-- Convex Fejér / Polyak contraction corollary: if `L` is convex and nonnegative on
`EuclideanSpace ℝ (Fin m)` with zero `L pStar = 0` and gradient `S ≠ 0` at `p`, then for any
`0 ≤ α`, `newtonStep L S α p` obeys the quantitative Polyak squared-distance decrease. -/
theorem norm_newtonStep_sub_root_sq_le_of_convex {m : ℕ} {L : EuclideanSpace ℝ (Fin m) → ℝ}
    {S p pStar : EuclideanSpace ℝ (Fin m)} {α : ℝ}
    (hConv : ConvexOn ℝ Set.univ L) (hGrad : HasGradientAt L S p) (hRoot : L pStar = 0)
    (hNonneg : ∀ q, 0 ≤ L q) (hα : 0 ≤ α) (hS : S ≠ 0) :
    ‖newtonStep L S α p - pStar‖ ^ 2 ≤
      ‖p - pStar‖ ^ 2 - α * (2 - α) * L p ^ 2 / ‖S‖ ^ 2 :=
  norm_newtonStep_sub_root_sq_le hRoot (hNonneg p) hα hS
    (le_sub_of_convexOn_hasGradientAt hConv hGrad pStar)

/-- Finite-horizon telescopic sum bound for any Newton–Raphson sequence `p (k + 1) =
newtonStep L (S k) α (p k)` satisfying `0 < α < 2`, `0 ≤ L (p k)`, `S k ≠ 0`, and
`L (p k) ≤ ⟪S k, p k - pStar⟫` for all `k < T`. -/
theorem sum_sq_div_norm_sq_le_of_newton_seq {m : ℕ} {L : EuclideanSpace ℝ (Fin m) → ℝ}
    {p S : ℕ → EuclideanSpace ℝ (Fin m)} {pStar : EuclideanSpace ℝ (Fin m)} {α : ℝ} (T : ℕ)
    (hα₀ : 0 < α) (hα₂ : α < 2)
    (hStep : ∀ k < T, p (k + 1) = newtonStep L (S k) α (p k))
    (hLp : ∀ k < T, 0 ≤ L (p k)) (hS : ∀ k < T, S k ≠ 0)
    (hSub : ∀ k < T, L (p k) ≤ ⟪S k, p k - pStar⟫) :
    ∑ k ∈ Finset.range T, L (p k) ^ 2 / ‖S k‖ ^ 2 ≤
      ‖p 0 - pStar‖ ^ 2 / (α * (2 - α)) := by
  have htele : α * (2 - α) * ∑ k ∈ Finset.range T, L (p k) ^ 2 / ‖S k‖ ^ 2 ≤
      ‖p 0 - pStar‖ ^ 2 - ‖p T - pStar‖ ^ 2 := by
    induction T with
    | zero => simp
    | succ t ih =>
      have iht := ih (fun k hk ↦ hStep k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hLp k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hS k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hSub k (Nat.lt_succ_of_lt hk))
      have hlast : ‖p (t + 1) - pStar‖ ^ 2 ≤
          ‖p t - pStar‖ ^ 2 - α * (2 - α) * L (p t) ^ 2 / ‖S t‖ ^ 2 := by
        rw [hStep t (Nat.lt_succ_self t)]
        exact norm_newtonStep_sub_sq_le (hLp t (Nat.lt_succ_self t)) hα₀.le
          (hS t (Nat.lt_succ_self t)) (hSub t (Nat.lt_succ_self t))
      rw [Finset.sum_range_succ, mul_add]
      linarith [show α * (2 - α) * (L (p t) ^ 2 / ‖S t‖ ^ 2) =
        α * (2 - α) * L (p t) ^ 2 / ‖S t‖ ^ 2 by ring]
  rw [le_div_iff₀ (mul_pos hα₀ (sub_pos.mpr hα₂)), mul_comm]
  linarith [sq_nonneg ‖p T - pStar‖]

/-- Under uniform sensitivity bound `∀ k < T, ‖S k‖ ≤ G` with `0 < T`, at least one iterate `k < T`
achieves the $O(T^{-1/2})$ objective error bound
`L (p k) ≤ G * ‖p 0 - pStar‖ / Real.sqrt (α * (2 - α) * T)`. -/
theorem exists_min_iterate_le_inv_sqrt {m : ℕ} {L : EuclideanSpace ℝ (Fin m) → ℝ}
    {p S : ℕ → EuclideanSpace ℝ (Fin m)} {pStar : EuclideanSpace ℝ (Fin m)} {α G : ℝ} {T : ℕ}
    (hT : 0 < T) (hα₀ : 0 < α) (hα₂ : α < 2) (hG : 0 < G)
    (hStep : ∀ k < T, p (k + 1) = newtonStep L (S k) α (p k))
    (hLp : ∀ k < T, 0 ≤ L (p k)) (hS : ∀ k < T, S k ≠ 0)
    (hSbound : ∀ k < T, ‖S k‖ ≤ G) (hSub : ∀ k < T, L (p k) ≤ ⟪S k, p k - pStar⟫) :
    ∃ k < T, L (p k) ≤ G * ‖p 0 - pStar‖ / Real.sqrt (α * (2 - α) * T) := by
  have hαpos : 0 < α * (2 - α) := mul_pos hα₀ (sub_pos.mpr hα₂)
  have hTreal : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsum := sum_sq_div_norm_sq_le_of_newton_seq T hα₀ hα₂ hStep hLp hS hSub
  have hsumG : ∑ k ∈ Finset.range T, L (p k) ^ 2 ≤ G ^ 2 * ‖p 0 - pStar‖ ^ 2 / (α * (2 - α)) := by
    have hdivG : (∑ k ∈ Finset.range T, L (p k) ^ 2) / G ^ 2 ≤
        ‖p 0 - pStar‖ ^ 2 / (α * (2 - α)) := by
      rw [Finset.sum_div]
      refine (Finset.sum_le_sum fun k hk ↦ ?_).trans hsum
      have hkT : k < T := Finset.mem_range.mp hk
      exact div_le_div_of_nonneg_left (sq_nonneg _)
        (sq_pos_of_pos (norm_pos_iff.mpr (hS k hkT)))
        ((sq_le_sq₀ (norm_nonneg _) hG.le).mpr (hSbound k hkT))
    rw [div_le_iff₀ (sq_pos_of_pos hG)] at hdivG
    linarith [show ‖p 0 - pStar‖ ^ 2 / (α * (2 - α)) * G ^ 2 =
      G ^ 2 * ‖p 0 - pStar‖ ^ 2 / (α * (2 - α)) by ring]
  obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := Finset.exists_min_image (Finset.range T) (fun k ↦ L (p k))
    (Finset.nonempty_range_iff.mpr hT.ne')
  have hk₀_lt : k₀ < T := Finset.mem_range.mp hk₀_mem
  refine ⟨k₀, hk₀_lt, ?_⟩
  set B := G * ‖p 0 - pStar‖ / Real.sqrt (α * (2 - α) * T)
  have hmin_sq : (T : ℝ) * L (p k₀) ^ 2 ≤ ∑ k ∈ Finset.range T, L (p k) ^ 2 := by
    simpa using Finset.sum_le_sum fun k hk ↦
      (sq_le_sq₀ (hLp k₀ hk₀_lt) (hLp k (Finset.mem_range.mp hk))).mpr (hk₀_min k hk)
  have hB_sq : (T : ℝ) * B ^ 2 = G ^ 2 * ‖p 0 - pStar‖ ^ 2 / (α * (2 - α)) := by
    dsimp [B]
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos hαpos hTreal).le]
    field_simp
  exact (sq_le_sq₀ (hLp k₀ hk₀_lt) (by positivity)).mp
    (le_of_mul_le_mul_left (by linarith) hTreal)

/-- Geometric linear contraction per step under a sharp error bound `μ * ‖p - pStar‖ ≤ L p`
(`0 ≤ μ`) and bounded sensitivity `‖S‖ ≤ G` (`0 < G`, `S ≠ 0`, `0 < α < 2`). -/
theorem norm_newtonStep_sub_sq_le_geometric {m : ℕ} {L : EuclideanSpace ℝ (Fin m) → ℝ}
    {S p pStar : EuclideanSpace ℝ (Fin m)} {α μ G : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hμ : 0 ≤ μ) (hG : 0 < G) (hS : S ≠ 0)
    (hSbound : ‖S‖ ≤ G) (hSharp : μ * ‖p - pStar‖ ≤ L p) (hSub : L p ≤ ⟪S, p - pStar⟫) :
    ‖newtonStep L S α p - pStar‖ ^ 2 ≤
      (1 - α * (2 - α) * μ ^ 2 / G ^ 2) * ‖p - pStar‖ ^ 2 := by
  have hLp : 0 ≤ L p := le_trans (by positivity) hSharp
  have hq := norm_newtonStep_sub_sq_le hLp hα₀.le hS hSub
  have hSharp_sq : μ ^ 2 * ‖p - pStar‖ ^ 2 ≤ L p ^ 2 := by
    simpa [mul_pow] using (sq_le_sq₀ (by positivity) hLp).mpr hSharp
  have hratio : μ ^ 2 * ‖p - pStar‖ ^ 2 / G ^ 2 ≤ L p ^ 2 / ‖S‖ ^ 2 :=
    (div_le_div_of_nonneg_right hSharp_sq (sq_nonneg G)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hS))
        ((sq_le_sq₀ (norm_nonneg _) hG.le).mpr hSbound))
  have hm := mul_le_mul_of_nonneg_left hratio (mul_nonneg hα₀.le (sub_pos.mpr hα₂).le)
  linarith [show (α * (2 - α) * μ ^ 2 / G ^ 2) * ‖p - pStar‖ ^ 2 =
    α * (2 - α) * (μ ^ 2 * ‖p - pStar‖ ^ 2 / G ^ 2) by ring,
    show α * (2 - α) * (L p ^ 2 / ‖S‖ ^ 2) = α * (2 - α) * L p ^ 2 / ‖S‖ ^ 2 by ring]

/-- Iterated geometric linear contraction over `k` Newton–Raphson steps under the sharp error bound
`μ * ‖p t - pStar‖ ≤ L (p t)` and `‖S t‖ ≤ G` (including stationary steps where `p t = pStar`). -/
theorem norm_newton_seq_sub_sq_le_geometric {m : ℕ} {L : EuclideanSpace ℝ (Fin m) → ℝ}
    {p S : ℕ → EuclideanSpace ℝ (Fin m)} {pStar : EuclideanSpace ℝ (Fin m)} {α μ G : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hμ : 0 < μ) (hG : 0 < G) (hRoot : L pStar = 0)
    (hStep : ∀ t, p (t + 1) = newtonStep L (S t) α (p t))
    (hS : ∀ t, p t ≠ pStar → S t ≠ 0) (hSbound : ∀ t, ‖S t‖ ≤ G)
    (hSharp : ∀ t, μ * ‖p t - pStar‖ ≤ L (p t)) (hSub : ∀ t, L (p t) ≤ ⟪S t, p t - pStar⟫)
    (k : ℕ) :
    ‖p k - pStar‖ ^ 2 ≤ (1 - α * (2 - α) * μ ^ 2 / G ^ 2) ^ k * ‖p 0 - pStar‖ ^ 2 := by
  by_cases hp0 : p 0 = pStar
  · have hpk : ∀ t, p t = pStar := fun t ↦ Nat.rec hp0
      (fun n ih ↦ by rw [hStep n, ih, newtonStep_of_apply_eq_zero _ α hRoot]) t
    simp [hpk k, hp0]
  · have hrate_nonneg : 0 ≤ 1 - α * (2 - α) * μ ^ 2 / G ^ 2 := by
      have hstep0 := norm_newtonStep_sub_sq_le_geometric hα₀ hα₂ hμ.le hG (hS 0 hp0)
        (hSbound 0) (hSharp 0) (hSub 0)
      exact nonneg_of_mul_nonneg_left (le_trans (sq_nonneg _) hstep0)
        (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hp0)))
    induction k with
    | zero => simp
    | succ t ih =>
      by_cases hpt : p t = pStar
      · rw [hStep t, hpt, newtonStep_of_apply_eq_zero _ α hRoot, sub_self, norm_zero, sq, zero_mul]
        exact mul_nonneg (pow_nonneg hrate_nonneg _) (sq_nonneg _)
      · have hone := norm_newtonStep_sub_sq_le_geometric hα₀ hα₂ hμ.le hG (hS t hpt)
          (hSbound t) (hSharp t) (hSub t)
        rw [← hStep t] at hone
        exact hone.trans (by
          simpa [pow_succ', mul_assoc] using mul_le_mul_of_nonneg_left ih hrate_nonneg)

/-- Asymmetric piecewise-linear 1D valley profile with unique zero at `0`, shallow positive slope
`1 / 4` on `[1, ∞)`, unit slope on `[0, 1]`, and steep negative slope `-2` on `(-∞, 0)`. -/
noncomputable def nonmonotoneValleyProfile (x : ℝ) : ℝ :=
  if 1 ≤ x then 1 + (x - 1) / 4 else if 0 ≤ x then x else -2 * x

theorem nonmonotoneValleyProfile_def (x : ℝ) :
    nonmonotoneValleyProfile x =
      if 1 ≤ x then 1 + (x - 1) / 4 else if 0 ≤ x then x else -2 * x := rfl

private theorem continuous_nonmonotoneValleyProfile : Continuous nonmonotoneValleyProfile := by
  have h_inner : Continuous (fun x : ℝ ↦ if 0 ≤ x then x else -2 * x) :=
    Continuous.if_le continuous_id (continuous_const.mul continuous_id)
      continuous_const continuous_id (by rintro x rfl; norm_num)
  exact Continuous.if_le
    (continuous_const.add ((continuous_id.sub continuous_const).div_const (4 : ℝ))) h_inner
    continuous_const continuous_id (by rintro x rfl; norm_num)

private theorem nonmonotoneValleyProfile_nonneg (x : ℝ) : 0 ≤ nonmonotoneValleyProfile x := by
  unfold nonmonotoneValleyProfile
  split_ifs <;> linarith

private theorem nonmonotoneValleyProfile_eq_zero_iff (x : ℝ) :
    nonmonotoneValleyProfile x = 0 ↔ x = 0 := by
  unfold nonmonotoneValleyProfile
  split_ifs
  · constructor <;> intro h <;> linarith
  · exact Iff.rfl
  · constructor <;> intro h <;> linarith

/-- Two-dimensional continuous nonnegative valley objective on `EuclideanSpace ℝ (Fin 2)` with
unique root `0`, exhibiting non-monotone overshoot followed by exact root recovery under unit-pace
finite-difference Newton–Raphson iteration. -/
noncomputable def nonmonotoneValleyLoss (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  nonmonotoneValleyProfile (q 0) + nonmonotoneValleyProfile (q 1)

theorem nonmonotoneValleyLoss_def (q : EuclideanSpace ℝ (Fin 2)) :
    nonmonotoneValleyLoss q =
      nonmonotoneValleyProfile (q 0) + nonmonotoneValleyProfile (q 1) := rfl

private theorem fdPartial_diag_valley (ε x : ℝ) (i : Fin 2) :
    fdPartial nonmonotoneValleyLoss ε (WithLp.toLp 2 (fun _ ↦ x)) i =
      (nonmonotoneValleyProfile (x + ε) - nonmonotoneValleyProfile x) / ε := by
  fin_cases i
  · rw [Fin.zero_eta, fdPartial, nonmonotoneValleyLoss, nonmonotoneValleyLoss,
      coordShift_apply_self, coordShift_apply_of_ne one_ne_zero]
    dsimp only; ring
  · rw [Fin.mk_one, fdPartial, nonmonotoneValleyLoss, nonmonotoneValleyLoss,
      coordShift_apply_self, coordShift_apply_of_ne zero_ne_one]
    dsimp only; ring

/-- Explicit witness on `EuclideanSpace ℝ (Fin 2)` at unit pace `α = 1` showing that the
finite-difference multivariate Newton–Raphson iteration is not necessarily monotone in the objective
function (`L p₀ < L p₁` due to overshoot across a valley kink), yet converges to the exact global
root at subsequent iterations (`L p₂ = 0 < L p₀` and `L (p k) → 0` as `k → ∞`). -/
theorem exists_nonmonotone_newton_trajectory :
    ∃ (L : EuclideanSpace ℝ (Fin 2) → ℝ) (ε : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)),
      Continuous L ∧
      (∀ q, 0 ≤ L q) ∧
      (∀ q, L q = 0 ↔ q = 0) ∧
      0 < ε ∧
      (∀ k, fdSensitivity L ε (fdNewtonIter L ε 1 k p₀) ≠ 0) ∧
      L p₀ < L (fdNewtonIter L ε 1 1 p₀) ∧
      L (fdNewtonIter L ε 1 2 p₀) < L p₀ ∧
      Tendsto (fun k ↦ fdNewtonIter L ε 1 k p₀) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ L (fdNewtonIter L ε 1 k p₀)) atTop (𝓝 0) := by
  let L := nonmonotoneValleyLoss
  let ε : ℝ := 1 / 2
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (-3 : ℝ))
  have hCont : Continuous L :=
    (continuous_nonmonotoneValleyProfile.comp (PiLp.continuous_apply 2 _ 0)).add
      (continuous_nonmonotoneValleyProfile.comp (PiLp.continuous_apply 2 _ 1))
  have hNonneg : ∀ q, 0 ≤ L q := fun q ↦
    add_nonneg (nonmonotoneValleyProfile_nonneg (q 0)) (nonmonotoneValleyProfile_nonneg (q 1))
  have hZero : ∀ q, L q = 0 ↔ q = 0 := fun q ↦ ⟨fun hq ↦ by
    change nonmonotoneValleyProfile (q 0) + nonmonotoneValleyProfile (q 1) = 0 at hq
    have hq0 := (nonmonotoneValleyProfile_eq_zero_iff (q 0)).mp
      (by linarith [nonmonotoneValleyProfile_nonneg (q 0), nonmonotoneValleyProfile_nonneg (q 1)])
    have hq1 := (nonmonotoneValleyProfile_eq_zero_iff (q 1)).mp
      (by linarith [nonmonotoneValleyProfile_nonneg (q 0), nonmonotoneValleyProfile_nonneg (q 1)])
    ext i; fin_cases i <;> assumption,
    by rintro rfl; simp [L, nonmonotoneValleyLoss, nonmonotoneValleyProfile]⟩
  have hLp₀ : L p₀ = 5 / 2 := by
    simp only [L, p₀, nonmonotoneValleyLoss, nonmonotoneValleyProfile]; norm_num
  have hfd_p₀ : ∀ i : Fin 2, fdPartial L ε p₀ i = 1 / 4 := fun i ↦ by
    rw [fdPartial_diag_valley]; simp only [ε, nonmonotoneValleyProfile]; norm_num
  have hS_p₀_sq : ‖fdSensitivity L ε p₀‖ ^ 2 = 1 / 8 := by
    rw [norm_fdSensitivity_sq, Fin.sum_univ_two, hfd_p₀ 0, hfd_p₀ 1]; norm_num
  have hiter1 : fdNewtonIter L ε 1 1 p₀ = p₁ := by
    ext i
    rw [fdNewtonIter_succ, fdNewtonIter_zero, fdNewtonStep_apply, hLp₀, hfd_p₀ i, hS_p₀_sq]
    simp only [p₀, p₁]; norm_num
  have hLp₁ : L p₁ = 12 := by
    simp only [L, p₁, nonmonotoneValleyLoss, nonmonotoneValleyProfile]; norm_num
  have hfd_p₁ : ∀ i : Fin 2, fdPartial L ε p₁ i = -2 := fun i ↦ by
    rw [fdPartial_diag_valley]; simp only [ε, nonmonotoneValleyProfile]; norm_num
  have hS_p₁_sq : ‖fdSensitivity L ε p₁‖ ^ 2 = 8 := by
    rw [norm_fdSensitivity_sq, Fin.sum_univ_two, hfd_p₁ 0, hfd_p₁ 1]; norm_num
  have hiter2 : fdNewtonIter L ε 1 2 p₀ = 0 := by
    ext i
    rw [fdNewtonIter_succ, hiter1, fdNewtonStep_apply, hLp₁, hfd_p₁ i, hS_p₁_sq]
    simp only [p₁, PiLp.zero_apply]; norm_num
  have hL0 : L 0 = 0 := (hZero 0).mpr rfl
  have hiter_ge2 : ∀ k ≥ 2, fdNewtonIter L ε 1 k p₀ = 0 := fun k hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm 2 d, show fdNewtonIter L ε 1 (d + 2) p₀ =
      fdNewtonIter L ε 1 d (fdNewtonIter L ε 1 2 p₀) from
      Function.iterate_add_apply (fdNewtonStep L ε 1) d 2 p₀, hiter2]
    exact fdNewtonIter_eq_self_of_apply_eq_zero ε 1 hL0 d
  have hfd_zero : fdPartial L ε 0 0 = 1 := by
    simp only [fdPartial, L, ε, nonmonotoneValleyLoss, coordShift_apply, PiLp.zero_apply,
      nonmonotoneValleyProfile]; norm_num
  have hSens_ne : ∀ k, fdSensitivity L ε (fdNewtonIter L ε 1 k p₀) ≠ 0 := fun k ↦ by
    rcases lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · rw [fdNewtonIter_zero, Ne, fdSensitivity_eq_zero_iff]; intro h; linarith [h 0, hfd_p₀ 0]
      · rw [hiter1, Ne, fdSensitivity_eq_zero_iff]; intro h; linarith [h 0, hfd_p₁ 0]
    · rw [hiter_ge2 k hk2, Ne, fdSensitivity_eq_zero_iff]; intro h; linarith [h 0, hfd_zero]
  have htendsto_p : Tendsto (fun k ↦ fdNewtonIter L ε 1 k p₀) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun k hk ↦ (hiter_ge2 k hk).symm⟩)
  refine ⟨L, ε, p₀, hCont, hNonneg, hZero, by norm_num [ε], hSens_ne, ?_, ?_,
    htendsto_p, hL0 ▸ (hCont.continuousAt.tendsto.comp htendsto_p)⟩
  · rw [hiter1, hLp₀, hLp₁]; norm_num
  · rw [hiter2, hL0, hLp₀]; norm_num

end ContractionAndNonMonotonicity

/-! ### Convergence-enhancing adjustments: relative jumps, greedy acceptance, and multi-start -/

section ConvergenceAdjustments

/-- Relative coordinate jump `(1 + δ j) * p j` in `EuclideanSpace ℝ (Fin m)` used to perturb
stagnated parameter estimates (such as a $5\%$ jump `δ j = 1 / 20`). -/
noncomputable def relJump {m : ℕ} (δ : Fin m → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j ↦ (1 + δ j) * p j)

theorem relJump_def {m : ℕ} (δ : Fin m → ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    relJump δ p = WithLp.toLp 2 (fun j ↦ (1 + δ j) * p j) := rfl

@[simp, grind =]
theorem relJump_apply {m : ℕ} (δ : Fin m → ℝ) (p : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (relJump δ p) j = (1 + δ j) * p j := rfl

@[simp, grind =]
theorem relJump_zero_delta {m : ℕ} (p : EuclideanSpace ℝ (Fin m)) :
    relJump 0 p = p := by ext j; simp

@[simp, grind =]
theorem relJump_zero {m : ℕ} (δ : Fin m → ℝ) :
    relJump δ (0 : EuclideanSpace ℝ (Fin m)) = 0 := by ext j; simp

/-- Any relative jump satisfying `-1 < δ j` on all coordinates preserves strict positivity of
physical modal parameters (`0 < p j` for all `j`). -/
theorem relJump_pos_of_gt_neg_one {m : ℕ} {δ : Fin m → ℝ} {p : EuclideanSpace ℝ (Fin m)}
    (hδ : ∀ j : Fin m, -1 < δ j) (hp : ∀ j : Fin m, 0 < p j) (j : Fin m) :
    0 < (relJump δ p) j := by
  rw [relJump_apply]
  exact mul_pos (by linarith [hδ j]) (hp j)

/-- A uniform relative jump bound `∀ j, |δ j| ≤ r` (`0 ≤ r`) bounds the Euclidean jump displacement
by `‖relJump δ p - p‖ ≤ r * ‖p‖`. -/
theorem norm_relJump_sub_le {m : ℕ} {δ : Fin m → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hδ : ∀ j : Fin m, |δ j| ≤ r) (p : EuclideanSpace ℝ (Fin m)) :
    ‖relJump δ p - p‖ ≤ r * ‖p‖ := by
  have hsq : ‖relJump δ p - p‖ ^ 2 ≤ (r * ‖p‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj : (relJump δ p - p) j = δ j * p j := by simp only [PiLp.sub_apply, relJump_apply]; ring
    rw [hj, mul_pow, ← sq_abs (δ j)]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg _) hr).mpr (hδ j)) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp hsq

/-- Greedy jump acceptance operator: accepts `candidate` when `L candidate < L p` and retains `p`
otherwise, ensuring random or relative jumps never degrade the objective value. -/
noncomputable def acceptedJump {P : Type*} (L : P → ℝ) (p candidate : P) : P :=
  if L candidate < L p then candidate else p

theorem acceptedJump_def {P : Type*} (L : P → ℝ) (p candidate : P) :
    acceptedJump L p candidate = if L candidate < L p then candidate else p := rfl

theorem acceptedJump_of_lt {P : Type*} {L : P → ℝ} {p candidate : P} (h : L candidate < L p) :
    acceptedJump L p candidate = candidate := by simp [acceptedJump, h]

theorem acceptedJump_of_le {P : Type*} {L : P → ℝ} {p candidate : P} (h : L p ≤ L candidate) :
    acceptedJump L p candidate = p := by simp [acceptedJump, not_lt.mpr h]

/-- Evaluating `L` after `acceptedJump` produces `min (L p) (L candidate)`. -/
theorem apply_acceptedJump_eq_min {P : Type*} (L : P → ℝ) (p candidate : P) :
    L (acceptedJump L p candidate) = min (L p) (L candidate) := by
  unfold acceptedJump; split_ifs with h
  · exact (min_eq_right h.le).symm
  · exact (min_eq_left (not_lt.mp h)).symm

/-- Unconditional descent of greedy jump acceptance: `L (acceptedJump L p candidate) ≤ L p`. -/
theorem apply_acceptedJump_le {P : Type*} (L : P → ℝ) (p candidate : P) :
    L (acceptedJump L p candidate) ≤ L p :=
  (apply_acceptedJump_eq_min L p candidate).trans_le (min_le_left _ _)

theorem apply_acceptedJump_le_candidate {P : Type*} (L : P → ℝ) (p candidate : P) :
    L (acceptedJump L p candidate) ≤ L candidate :=
  (apply_acceptedJump_eq_min L p candidate).trans_le (min_le_right _ _)

/-- `acceptedJump` strictly improves the objective over `p` if and only if `L candidate < L p`. -/
@[simp]
theorem apply_acceptedJump_lt_iff {P : Type*} (L : P → ℝ) (p candidate : P) :
    L (acceptedJump L p candidate) < L p ↔ L candidate < L p := by
  unfold acceptedJump; split_ifs with h
  · exact iff_of_true h h
  · exact iff_of_false (lt_irrefl _) h

/-- Strict escape from a non-global local minimum: if `p` is a local minimum (`IsLocalMin L p`) and
`candidate ∈ {q | L q < L p}`, then `acceptedJump L p candidate` strictly reduces `L` below `L p`
and strictly exits a local-optimality neighborhood `U ∈ 𝓝 p`. -/
theorem strict_escape_local_min_of_acceptedJump {P : Type*} [TopologicalSpace P] {L : P → ℝ}
    {p candidate : P} (hLocal : IsLocalMin L p) (hcand : candidate ∈ {q | L q < L p}) :
    L (acceptedJump L p candidate) < L p ∧
      ∃ U ∈ 𝓝 p, (∀ q ∈ U, L p ≤ L q) ∧ acceptedJump L p candidate ∉ U := by
  have hlt := (apply_acceptedJump_lt_iff L p candidate).mpr hcand
  obtain ⟨U, hU, hUmin⟩ := eventually_iff_exists_mem.mp hLocal
  exact ⟨hlt, U, hU, hUmin, fun hmem ↦ (not_le_of_gt hlt) (hUmin _ hmem)⟩

/-- Stagnation-triggered perturbation step: if the objective improvement `L prev - L curr` falls
below threshold `τ`, tries `jumpCand` via `acceptedJump`; otherwise retains `curr`. -/
noncomputable def stagnationJumpStep {P : Type*} (L : P → ℝ) (τ : ℝ) (prev curr jumpCand : P) : P :=
  if L prev - L curr < τ then acceptedJump L curr jumpCand else curr

theorem stagnationJumpStep_def {P : Type*} (L : P → ℝ) (τ : ℝ) (prev curr jumpCand : P) :
    stagnationJumpStep L τ prev curr jumpCand =
      if L prev - L curr < τ then acceptedJump L curr jumpCand else curr := rfl

theorem stagnationJumpStep_of_lt {P : Type*} {L : P → ℝ} {τ : ℝ} {prev curr jumpCand : P}
    (h : L prev - L curr < τ) :
    stagnationJumpStep L τ prev curr jumpCand = acceptedJump L curr jumpCand := by
  simp [stagnationJumpStep, h]

theorem stagnationJumpStep_of_le {P : Type*} {L : P → ℝ} {τ : ℝ} {prev curr jumpCand : P}
    (h : τ ≤ L prev - L curr) : stagnationJumpStep L τ prev curr jumpCand = curr := by
  simp [stagnationJumpStep, not_lt.mpr h]

/-- `stagnationJumpStep` never degrades the current iterate's objective value `L curr`. -/
theorem apply_stagnationJumpStep_le {P : Type*} (L : P → ℝ) (τ : ℝ) (prev curr jumpCand : P) :
    L (stagnationJumpStep L τ prev curr jumpCand) ≤ L curr := by
  unfold stagnationJumpStep; split_ifs
  · exact apply_acceptedJump_le L curr jumpCand
  · exact le_rfl

/-- Stopping criterion predicate `L p ≤ τStop` for terminating the iterative identification loop. -/
def meetsThreshold {P : Type*} (L : P → ℝ) (τStop : ℝ) (p : P) : Prop := L p ≤ τStop

theorem meetsThreshold_def {P : Type*} (L : P → ℝ) (τStop : ℝ) (p : P) :
    meetsThreshold L τStop p ↔ L p ≤ τStop := Iff.rfl

@[simp, grind =]
theorem meetsThreshold_iff {P : Type*} (L : P → ℝ) (τStop : ℝ) (p : P) :
    meetsThreshold L τStop p ↔ L p ≤ τStop := Iff.rfl

theorem meetsThreshold_mono {P : Type*} {L : P → ℝ} {τ₁ τ₂ : ℝ} {p : P}
    (h : meetsThreshold L τ₁ p) (hτ : τ₁ ≤ τ₂) : meetsThreshold L τ₂ p := le_trans h hτ

/-- Once `curr` satisfies `meetsThreshold L τStop`, `stagnationJumpStep` preserves that stopping
guarantee regardless of `prev`, `τ`, or `jumpCand`. -/
theorem meetsThreshold_stagnationJumpStep {P : Type*} {L : P → ℝ} {τ τStop : ℝ}
    {prev curr jumpCand : P} (h : meetsThreshold L τStop curr) :
    meetsThreshold L τStop (stagnationJumpStep L τ prev curr jumpCand) :=
  (apply_stagnationJumpStep_le L τ prev curr jumpCand).trans h

/-- Finite-budget bound on consecutive non-stagnant steps: if `0 ≤ L (p N)` and `N` consecutive
transitions avoid triggering the stagnation test (`τ ≤ L (p k) - L (p (k + 1))`), then
`N * τ ≤ L (p 0)`. -/
theorem nonstagnant_steps_mul_le {P : Type*} {L : P → ℝ} {p : ℕ → P} {τ : ℝ} (N : ℕ)
    (hNonneg : 0 ≤ L (p N)) (hProg : ∀ k < N, τ ≤ L (p k) - L (p (k + 1))) :
    (N : ℝ) * τ ≤ L (p 0) := by
  have htele : ∀ M : ℕ, (∀ k < M, τ ≤ L (p k) - L (p (k + 1))) →
      (M : ℝ) * τ ≤ L (p 0) - L (p M) := fun M hM ↦ by
    induction M with
    | zero => simp
    | succ n ih =>
      have ihn := ih (fun k hk ↦ hM k (Nat.lt_succ_of_lt hk))
      have hlast := hM n (Nat.lt_succ_self n)
      push_cast
      linarith
  linarith [htele N hProg]

/-- Pilot-run optimal index minimizing `L ((step^[pilotIters]) (guesses k))` across a nonempty
ensemble `guesses : Fin (K + 1) → P` of diverse initial guesses. -/
noncomputable def bestPilotIndex {P : Type*} {K : ℕ} (L : P → ℝ) (step : P → P)
    (pilotIters : ℕ) (guesses : Fin (K + 1) → P) : Fin (K + 1) :=
  (Finset.exists_min_image Finset.univ
    (fun k : Fin (K + 1) ↦ L ((step^[pilotIters]) (guesses k))) Finset.univ_nonempty).choose

/-- Multi-start initial-guess selector choosing a member of `guesses : Fin (K + 1) → P` whose
`pilotIters`-step iterate minimizes `L` over `Finset.univ`. -/
noncomputable def bestPilotGuess {P : Type*} {K : ℕ} (L : P → ℝ) (step : P → P)
    (pilotIters : ℕ) (guesses : Fin (K + 1) → P) : P :=
  guesses (bestPilotIndex L step pilotIters guesses)

theorem bestPilotGuess_def {P : Type*} {K : ℕ} (L : P → ℝ) (step : P → P)
    (pilotIters : ℕ) (guesses : Fin (K + 1) → P) :
    bestPilotGuess L step pilotIters guesses =
      guesses (bestPilotIndex L step pilotIters guesses) := rfl

/-- The selected initial guess `bestPilotGuess` belongs to `Set.range guesses`. -/
theorem bestPilotGuess_mem_range {P : Type*} {K : ℕ} (L : P → ℝ) (step : P → P)
    (pilotIters : ℕ) (guesses : Fin (K + 1) → P) :
    bestPilotGuess L step pilotIters guesses ∈ Set.range guesses :=
  ⟨bestPilotIndex L step pilotIters guesses, rfl⟩

/-- After `pilotIters` iterations of `step`, `bestPilotGuess` achieves an objective value less than
or equal to that of every candidate initial guess `guesses k`. -/
theorem le_of_bestPilotGuess {P : Type*} {K : ℕ} (L : P → ℝ) (step : P → P)
    (pilotIters : ℕ) (guesses : Fin (K + 1) → P) (k : Fin (K + 1)) :
    L ((step^[pilotIters]) (bestPilotGuess L step pilotIters guesses)) ≤
      L ((step^[pilotIters]) (guesses k)) :=
  (Finset.exists_min_image Finset.univ
    (fun i : Fin (K + 1) ↦ L ((step^[pilotIters]) (guesses i)))
    Finset.univ_nonempty).choose_spec.2 k (Finset.mem_univ k)

/-- The `pilotIters`-step iterate from `bestPilotGuess` meets stopping threshold `τStop` if and only
if at least one guess in the ensemble meets `τStop` after `pilotIters` steps. -/
theorem meetsThreshold_bestPilotGuess_iff {P : Type*} {K : ℕ} (L : P → ℝ) (step : P → P)
    (pilotIters : ℕ) (guesses : Fin (K + 1) → P) (τStop : ℝ) :
    meetsThreshold L τStop ((step^[pilotIters]) (bestPilotGuess L step pilotIters guesses)) ↔
      ∃ k : Fin (K + 1), meetsThreshold L τStop ((step^[pilotIters]) (guesses k)) := by
  simp only [meetsThreshold_iff]
  exact ⟨fun h ↦ ⟨bestPilotIndex L step pilotIters guesses, h⟩,
    fun ⟨k, hk⟩ ↦ (le_of_bestPilotGuess L step pilotIters guesses k).trans hk⟩

end ConvergenceAdjustments

end Papers.arxiv_2407_10202
