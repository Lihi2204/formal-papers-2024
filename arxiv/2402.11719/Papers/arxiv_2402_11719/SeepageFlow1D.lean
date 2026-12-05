module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bodhinanda Chandra, Ryota Hashimoto, Ken
   Kamrin, Kenichi Soga, "Mixed material point method formulation, stabilization, and validation
   for a unified analysis of free-surface and seepage flow", arXiv:2402.11719 (v1),
   https://arxiv.org/abs/2402.11719, DOI: https://doi.org/10.1016/j.jcp.2024.113457. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# One-Dimensional Seepage Kinematics, Volume Conservation, and Exact Darcy–Forchheimer Trajectories

This module formalizes the macroscopic particle diagnostics, volume-conserving equilibrium heights
and centroids for fluid infiltration through porous columns, and exact analytical velocity
trajectories of one-dimensional gravity-driven Darcy and Darcy–Forchheimer seepage flows from
Chandra, Hashimoto, Kamrin, and Soga (`arXiv:2402.11719v1`) under standard Lean axioms:

1. **Macroscopic particle diagnostics**: translation and scaling equivariance and coordinatewise
   minimum/maximum bounds for `particleCenterOfMass`, constant-velocity reproduction for
   `particleAvgVel`, and nonnegativity and zero-error characterization for
   `steadyVelocityRmsError`.
2. **Volume-conserving pore column saturation and resting centroids (Cases 1 and 2)**:
   incompressible pore-volume conservation via `saturatedPoreHeight` and `saturatedPoreCentroid`,
   full-domain height `2 * L` and centroid `L` at `θ = 1 / 2`, pass-through height `L` and centroid
   `L / 2` at `θ = 1`, and exact reproduction by uniform midpoint material-point quadrature.
3. **One-dimensional Darcy–Forchheimer seepage ODE and exact trajectories (Case 3, Appendix C.1)**:
   strong monotonicity of the nonlinear drag operator, global initial-value uniqueness on `[0, T]`
   for `IsSeepageODESolutionOn`, the exact Darcian profile `darcySeepageVel`, the exact Riccati
   profile `forchheimerSeepageVel` with equilibrium `forchheimerTerminalVel`, strict non-Darcian
   drag slowdown for all `t > 0` and at steady state, and pointwise (`B_tilde = 0`) and continuous
   (`B_tilde → 0`) Darcian recovery.

## Main declarations

- `particleTotalMass`, `particleCenterOfMass`, `particleCenterOfMass_translate`,
  `particleCenterOfMass_coord_mem_Icc`, `particleCenterOfMass_coord_bounds_sInf_sSup`,
  `particleAvgVel`, `particleAvgVel_const`, `steadyVelocityRmsError`,
  `steadyVelocityRmsError_nonneg`, `steadyVelocityRmsError_eq_zero_iff`.
- `saturatedPoreHeight`, `saturatedPoreCentroid`, `mul_saturatedPoreHeight`,
  `saturatedPoreHeight_half`, `saturatedPoreCentroid_half`, `saturatedPoreCentroid_one`,
  `particleCenterOfMass_midpoint_eq_saturatedPoreCentroid`.
- `seepageAccelRHS`, `IsSeepageODESolutionOn`, `drag_force_monotonicity`, `monotone_drag_force`,
  `seepage_ode_unique`.
- `darcySeepageVel`, `hasDerivAt_darcySeepageVel`, `strictMonoOn_darcySeepageVel`,
  `darcySeepageVel_mem_Ioo`, `tendsto_darcySeepageVel_atTop`.
- `forchheimerDiscriminant`, `forchheimerTerminalVel`, `forchheimerSeepageVel`,
  `forchheimerSeepageVel_denom_pos`, `hasDerivAt_forchheimerSeepageVel`,
  `eq_forchheimerSeepageVel_of_isSeepageODESolutionOn`, `strictMonoOn_forchheimerSeepageVel`,
  `tendsto_forchheimerSeepageVel_atTop`, `seepageAccelRHS_forchheimerTerminalVel`,
  `forchheimerTerminalVel_eq_quadratic_root`, `forchheimerTerminalVel_lt_darcy`,
  `forchheimerSeepageVel_zero_forchheimer`, `tendsto_forchheimerSeepageVel_zero`,
  `forchheimerSeepageVel_lt_darcySeepageVel`.

## Source correspondence

- `article.tex` (`arXiv:2402.11719v1`):
  - Section 3.1 (`\label{subsec:1d_suite}`), Case 1 (`\label{subsubsec:1d_case1}`,
    Eq. `\label{eq:center_of_mass}`, Fig. `\label{fig:3.1.1_com}`), and Case 2
    (`\label{subsubsec:1d_case2}`, Fig. `\label{fig:3.1.2_com}`):
    `particleTotalMass`, `particleCenterOfMass`, `saturatedPoreHeight`, and
    `saturatedPoreCentroid`.
  - Section 3.1.3 (`\label{subsubsec:1d_case3}`, L884, L909, Fig. `\label{fig:3.1.3_results}`,
    Fig. `\label{fig:3.1.3_convergence}`):
    `particleAvgVel` and `steadyVelocityRmsError`.
  - Appendix C.1 (`\label{app:1d_case3_derivation}`, Eq. `\label{eq:case3_acc_1d}`):
    `seepageAccelRHS`, `IsSeepageODESolutionOn`, `seepage_ode_unique`, `darcySeepageVel`,
    `forchheimerDiscriminant`, `forchheimerTerminalVel`, and `forchheimerSeepageVel`.

-/

public section

noncomputable section

namespace Papers.arxiv_2402_11719

/-! ### Macroscopic Particle Mass, Center of Mass, Averaged Velocity, and RMS Error -/

/-- Total mass `M_tot = ∑ p, m p` of `n` material points in a discretized fluid domain. -/
def particleTotalMass {n : ℕ} (m : Fin n → ℝ) : ℝ := ∑ p : Fin n, m p

theorem particleTotalMass_def {n : ℕ} (m : Fin n → ℝ) :
    particleTotalMass m = ∑ p : Fin n, m p := by rfl

@[simp, grind =]
theorem particleTotalMass_zero (n : ℕ) :
    particleTotalMass (0 : Fin n → ℝ) = 0 := by simp [particleTotalMass]

@[simp, grind =]
theorem particleTotalMass_fin_zero (m : Fin 0 → ℝ) :
    particleTotalMass m = 0 := by simp [particleTotalMass]

@[simp]
theorem particleTotalMass_const {n : ℕ} (c : ℝ) :
    particleTotalMass (fun _ : Fin n ↦ c) = n * c := by simp [particleTotalMass]

@[simp, grind =]
theorem particleTotalMass_add {n : ℕ} (m₁ m₂ : Fin n → ℝ) :
    particleTotalMass (m₁ + m₂) = particleTotalMass m₁ + particleTotalMass m₂ := by
  simp [particleTotalMass, Finset.sum_add_distrib]

@[simp, grind =]
theorem particleTotalMass_smul {n : ℕ} (c : ℝ) (m : Fin n → ℝ) :
    particleTotalMass (c • m) = c * particleTotalMass m := by
  simp [particleTotalMass, Finset.mul_sum]

/-- If all material points have nonnegative mass, the total mass is nonnegative. -/
theorem particleTotalMass_nonneg {n : ℕ} {m : Fin n → ℝ} (hm : ∀ p, 0 ≤ m p) :
    0 ≤ particleTotalMass m := Finset.sum_nonneg fun p _ ↦ hm p

/-- Mass-weighted center of mass `x_cm = M_tot⁻¹ • ∑ p, m p • x p` of `n` material points in
`d`-dimensional Euclidean space. -/
def particleCenterOfMass {n d : ℕ} (m : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (particleTotalMass m)⁻¹ • ∑ p : Fin n, m p • x p

theorem particleCenterOfMass_def {n d : ℕ} (m : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    particleCenterOfMass m x = (particleTotalMass m)⁻¹ • ∑ p : Fin n, m p • x p := by rfl

@[simp, grind =]
theorem particleCenterOfMass_apply {n d : ℕ} (m : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    particleCenterOfMass m x i = (particleTotalMass m)⁻¹ * ∑ p : Fin n, m p * x p i := by
  simp [particleCenterOfMass]

@[simp, grind =]
theorem particleCenterOfMass_zero_pos {n d : ℕ} (m : Fin n → ℝ) :
    particleCenterOfMass m (0 : Fin n → EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [particleCenterOfMass]

/-- When total mass is nonzero, a cloud of material points at a common position `c` has center of
mass `c`. -/
theorem particleCenterOfMass_const {n d : ℕ} {m : Fin n → ℝ}
    (hm : particleTotalMass m ≠ 0) (c : EuclideanSpace ℝ (Fin d)) :
    particleCenterOfMass m (fun _ : Fin n ↦ c) = c := by
  rw [particleCenterOfMass_def, ← Finset.sum_smul, ← particleTotalMass_def,
    smul_smul, inv_mul_cancel₀ hm, one_smul]

/-- Translation equivariance of the particle center of mass: shifting every particle position by
`c` shifts `particleCenterOfMass` by `c` whenever total mass is nonzero. -/
theorem particleCenterOfMass_translate {n d : ℕ} {m : Fin n → ℝ}
    (hm : particleTotalMass m ≠ 0) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) :
    particleCenterOfMass m (fun p ↦ x p + c) = particleCenterOfMass m x + c := by
  have hsplit : (∑ p : Fin n, m p • (x p + c)) =
      (∑ p : Fin n, m p • x p) + (∑ p : Fin n, m p • c) := by
    simp [smul_add, Finset.sum_add_distrib]
  rw [particleCenterOfMass_def, hsplit, smul_add, ← particleCenterOfMass_def,
    ← particleCenterOfMass_def, particleCenterOfMass_const hm c]

/-- Homogeneous scaling equivariance of the particle center of mass with respect to positions. -/
@[simp, grind =]
theorem particleCenterOfMass_smul_pos {n d : ℕ} (m : Fin n → ℝ) (α : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    particleCenterOfMass m (α • x) = α • particleCenterOfMass m x := by
  ext i
  simp only [particleCenterOfMass_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
  have hsum : (∑ p : Fin n, m p * (α * x p i)) = α * ∑ p : Fin n, m p * x p i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsum]; ring

/-- Coordinatewise lower bound on the particle center of mass under nonnegative masses and strictly
positive total mass. -/
theorem particleCenterOfMass_coord_ge_of_forall_ge {n d : ℕ} {m : Fin n → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {i : Fin d} {a : ℝ}
    (hm : ∀ p, 0 ≤ m p) (hm_pos : 0 < particleTotalMass m) (hlo : ∀ p, a ≤ x p i) :
    a ≤ particleCenterOfMass m x i := by
  rw [particleCenterOfMass_apply, inv_mul_eq_div, le_div_iff₀ hm_pos,
    particleTotalMass_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ ↦ by
    rw [mul_comm a (m p)]
    exact mul_le_mul_of_nonneg_left (hlo p) (hm p)

/-- Coordinatewise upper bound on the particle center of mass under nonnegative masses and strictly
positive total mass. -/
theorem particleCenterOfMass_coord_le_of_forall_le {n d : ℕ} {m : Fin n → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {i : Fin d} {b : ℝ}
    (hm : ∀ p, 0 ≤ m p) (hm_pos : 0 < particleTotalMass m) (hhi : ∀ p, x p i ≤ b) :
    particleCenterOfMass m x i ≤ b := by
  rw [particleCenterOfMass_apply, inv_mul_eq_div, div_le_iff₀ hm_pos,
    particleTotalMass_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ ↦ by
    rw [mul_comm b (m p)]
    exact mul_le_mul_of_nonneg_left (hhi p) (hm p)

/-- If every particle coordinate `x p i` lies in `[a, b]`, then the `i`-th coordinate of the center
of mass also lies in `[a, b]`. -/
theorem particleCenterOfMass_coord_mem_Icc {n d : ℕ} {m : Fin n → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {i : Fin d} {a b : ℝ}
    (hm : ∀ p, 0 ≤ m p) (hm_pos : 0 < particleTotalMass m)
    (hx : ∀ p, x p i ∈ Set.Icc a b) :
    particleCenterOfMass m x i ∈ Set.Icc a b :=
  ⟨particleCenterOfMass_coord_ge_of_forall_ge hm hm_pos fun p ↦ (hx p).1,
   particleCenterOfMass_coord_le_of_forall_le hm hm_pos fun p ↦ (hx p).2⟩

/-- Coordinatewise bounding of `particleCenterOfMass` between the finite particle minimum
`Finset.inf'` and maximum `Finset.sup'`. -/
theorem particleCenterOfMass_coord_bounds_inf'_sup' {n d : ℕ} {m : Fin n → ℝ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (hm : ∀ p, 0 ≤ m p) (hm_pos : 0 < particleTotalMass m)
    (hne : (Finset.univ : Finset (Fin n)).Nonempty) :
    Finset.univ.inf' hne (fun p ↦ x p i) ≤ particleCenterOfMass m x i ∧
      particleCenterOfMass m x i ≤ Finset.univ.sup' hne (fun p ↦ x p i) :=
  ⟨particleCenterOfMass_coord_ge_of_forall_ge hm hm_pos fun p ↦
      Finset.inf'_le (fun q ↦ x q i) (Finset.mem_univ p),
   particleCenterOfMass_coord_le_of_forall_le hm hm_pos fun p ↦
      Finset.le_sup' (fun q ↦ x q i) (Finset.mem_univ p)⟩

/-- Coordinatewise bounding of `particleCenterOfMass` between the minimum `sInf` and maximum `sSup`
of the particle coordinates when all masses are nonnegative and total mass is strictly positive. -/
theorem particleCenterOfMass_coord_bounds_sInf_sSup {n d : ℕ} {m : Fin n → ℝ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (hm : ∀ p, 0 ≤ m p) (hm_pos : 0 < particleTotalMass m) :
    sInf (Set.range fun p ↦ x p i) ≤ particleCenterOfMass m x i ∧
      particleCenterOfMass m x i ≤ sSup (Set.range fun p ↦ x p i) := by
  have hfin : (Set.range fun p ↦ x p i).Finite := Set.finite_range _
  exact ⟨particleCenterOfMass_coord_ge_of_forall_ge hm hm_pos fun p ↦
      csInf_le hfin.bddBelow ⟨p, rfl⟩,
    particleCenterOfMass_coord_le_of_forall_le hm hm_pos fun p ↦
      le_csSup hfin.bddAbove ⟨p, rfl⟩⟩

/-- Mass-averaged vertical velocity `v̄_y = M_tot⁻¹ * ∑ p, m p * v_y p` of `n` material points. -/
def particleAvgVel {n : ℕ} (m v_y : Fin n → ℝ) : ℝ :=
  (particleTotalMass m)⁻¹ * ∑ p : Fin n, m p * v_y p

theorem particleAvgVel_def {n : ℕ} (m v_y : Fin n → ℝ) :
    particleAvgVel m v_y = (particleTotalMass m)⁻¹ * ∑ p : Fin n, m p * v_y p := by rfl

@[simp, grind =]
theorem particleAvgVel_zero_right {n : ℕ} (m : Fin n → ℝ) : particleAvgVel m 0 = 0 := by
  simp [particleAvgVel]

/-- Each coordinate of `particleCenterOfMass` applied to a vector field equals `particleAvgVel` of
that coordinate component. -/
theorem particleCenterOfMass_apply_eq_particleAvgVel {n d : ℕ} (m : Fin n → ℝ)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    particleCenterOfMass m v i = particleAvgVel m (fun p ↦ v p i) := by simp [particleAvgVel]

/-- Constant-velocity reproduction: if every particle has vertical velocity `c` and total mass is
nonzero, then `particleAvgVel` equals `c`. -/
theorem particleAvgVel_const {n : ℕ} {m : Fin n → ℝ}
    (hm : particleTotalMass m ≠ 0) (c : ℝ) :
    particleAvgVel m (fun _ : Fin n ↦ c) = c := by
  rw [particleAvgVel_def, ← Finset.sum_mul, ← particleTotalMass_def, inv_mul_cancel_left₀ hm]

@[simp, grind =]
theorem particleAvgVel_add {n : ℕ} (m v₁ v₂ : Fin n → ℝ) :
    particleAvgVel m (v₁ + v₂) = particleAvgVel m v₁ + particleAvgVel m v₂ := by
  simp only [particleAvgVel_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem particleAvgVel_smul {n : ℕ} (m : Fin n → ℝ) (c : ℝ) (v_y : Fin n → ℝ) :
    particleAvgVel m (c • v_y) = c * particleAvgVel m v_y := by
  simp only [particleAvgVel_def, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ p : Fin n, m p * (c * v_y p)) = c * ∑ p : Fin n, m p * v_y p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsum]; ring

/-- Normalized steady-state root-mean-squared velocity error
`e_v^RMS = √(n⁻¹ * ∑ p, ((v_p p - v_a) / v_a)^2)` across `n` material points relative to an
analytical steady-state velocity `v_a`. -/
def steadyVelocityRmsError {n : ℕ} (v_p : Fin n → ℝ) (v_a : ℝ) : ℝ :=
  Real.sqrt ((n : ℝ)⁻¹ * ∑ p : Fin n, ((v_p p - v_a) / v_a) ^ 2)

theorem steadyVelocityRmsError_def {n : ℕ} (v_p : Fin n → ℝ) (v_a : ℝ) :
    steadyVelocityRmsError v_p v_a =
      Real.sqrt ((n : ℝ)⁻¹ * ∑ p : Fin n, ((v_p p - v_a) / v_a) ^ 2) := by rfl

/-- The steady-state RMS velocity error is always nonnegative. -/
theorem steadyVelocityRmsError_nonneg {n : ℕ} (v_p : Fin n → ℝ) (v_a : ℝ) :
    0 ≤ steadyVelocityRmsError v_p v_a := Real.sqrt_nonneg _

@[simp]
theorem steadyVelocityRmsError_self {n : ℕ} (v_a : ℝ) :
    steadyVelocityRmsError (fun _ : Fin n ↦ v_a) v_a = 0 := by simp [steadyVelocityRmsError]

/-- For a nonempty set of `n > 0` material points and a nonzero analytical reference velocity
`v_a ≠ 0`, the steady-state RMS error vanishes if and only if every particle matches `v_a`. -/
theorem steadyVelocityRmsError_eq_zero_iff {n : ℕ} {v_p : Fin n → ℝ} {v_a : ℝ}
    (hn : 0 < n) (hva : v_a ≠ 0) :
    steadyVelocityRmsError v_p v_a = 0 ↔ ∀ p : Fin n, v_p p = v_a := by
  constructor
  · intro herr
    have hrad : 0 ≤ (n : ℝ)⁻¹ * ∑ p : Fin n, ((v_p p - v_a) / v_a) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun p _ ↦ sq_nonneg _)
    have hn_ne : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
    have hsum : ∑ p : Fin n, ((v_p p - v_a) / v_a) ^ 2 = 0 :=
      (mul_eq_zero.mp ((Real.sqrt_eq_zero hrad).mp herr)).resolve_left hn_ne
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ sq_nonneg _).mp hsum
    intro p
    have hdiv : (v_p p - v_a) / v_a = 0 := sq_eq_zero_iff.mp (hall p (Finset.mem_univ p))
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right hva)
  · intro hall
    rw [funext hall, steadyVelocityRmsError_self]

/-- When all `n > 0` particles share a uniform velocity `c`, the steady-state RMS error equals the
exact pointwise relative error `|c - v_a| / |v_a|`. -/
theorem steadyVelocityRmsError_const {n : ℕ} (hn : 0 < n) (c v_a : ℝ) :
    steadyVelocityRmsError (fun _ : Fin n ↦ c) v_a = |c - v_a| / |v_a| := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [steadyVelocityRmsError_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, inv_mul_cancel_left₀ hn_ne, Real.sqrt_sq_eq_abs, abs_div]

/-! ### Volume-Conserving Pore Saturation and Resting Centroids (Cases 1 and 2) -/

/-- Saturated porous column height `H = L / θ` occupied by an incompressible free-fluid block of
initial height `L` entering a porous column of uniform porosity `θ`. -/
def saturatedPoreHeight (L θ : ℝ) : ℝ := L / θ

theorem saturatedPoreHeight_def (L θ : ℝ) : saturatedPoreHeight L θ = L / θ := by rfl

/-- Centroid height `y_cm = L / (2 * θ)` of a uniformly saturated porous column resting on `y = 0`
for a fluid block of free-fluid height `L` in a medium of porosity `θ`. -/
def saturatedPoreCentroid (L θ : ℝ) : ℝ := L / (2 * θ)

theorem saturatedPoreCentroid_def (L θ : ℝ) : saturatedPoreCentroid L θ = L / (2 * θ) := by rfl

/-- The resting centroid height equals half the saturated porous column height. -/
theorem saturatedPoreCentroid_eq_half_height (L θ : ℝ) :
    saturatedPoreCentroid L θ = saturatedPoreHeight L θ / 2 := by
  rw [saturatedPoreCentroid_def, saturatedPoreHeight_def, div_div, mul_comm]

/-- Fluid volume conservation: a column of porosity `θ ≠ 0` saturated to height
`saturatedPoreHeight L θ` stores pore-fluid volume per unit width equal to `L`. -/
@[simp, grind =]
theorem mul_saturatedPoreHeight (L : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    θ * saturatedPoreHeight L θ = L := mul_div_cancel₀ L hθ

/-- Positivity of the saturated pore height for `L > 0` and `θ > 0`. -/
theorem saturatedPoreHeight_pos {L θ : ℝ} (hL : 0 < L) (hθ : 0 < θ) :
    0 < saturatedPoreHeight L θ := div_pos hL hθ

/-- Positivity of the saturated pore centroid for `L > 0` and `θ > 0`. -/
theorem saturatedPoreCentroid_pos {L θ : ℝ} (hL : 0 < L) (hθ : 0 < θ) :
    0 < saturatedPoreCentroid L θ := div_pos hL (by positivity)

/-- Entering a porous medium with `0 < θ ≤ 1` expands the occupied fluid column height from `L` to
at least `L`. -/
theorem le_saturatedPoreHeight {L θ : ℝ} (hL : 0 < L) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1) :
    L ≤ saturatedPoreHeight L θ := by rw [saturatedPoreHeight_def, le_div_iff₀ hθ_pos]; nlinarith

/-- Half-porosity full-occupation identity: a free-fluid patch of height `L` entering a porous
column of porosity `θ = 1 / 2` saturates a porous height of `2 * L`. -/
theorem saturatedPoreHeight_half (L : ℝ) :
    saturatedPoreHeight L (1 / 2) = 2 * L := by rw [saturatedPoreHeight_def]; ring

/-- Half-porosity resting center-of-mass identity: a free-fluid patch of height `L` saturating a
porous column of porosity `θ = 1 / 2` on `[0, 2 * L]` has resting centroid height `L`. -/
theorem saturatedPoreCentroid_half (L : ℝ) :
    saturatedPoreCentroid L (1 / 2) = L := by rw [saturatedPoreCentroid_def]; ring

/-- Clear-chamber occupation identity: after passing completely through an upper porous layer into
a free non-porous chamber (`θ = 1`), the fluid occupies height `L`. -/
@[simp, grind =]
theorem saturatedPoreHeight_one (L : ℝ) :
    saturatedPoreHeight L 1 = L := by simp [saturatedPoreHeight]

/-- Clear-chamber resting center-of-mass identity: after complete pass-through into a free
non-porous lower chamber (`θ = 1`) resting on `y = 0`, the resting centroid height equals
`L / 2`. -/
@[simp, grind =]
theorem saturatedPoreCentroid_one (L : ℝ) :
    saturatedPoreCentroid L 1 = L / 2 := by rw [saturatedPoreCentroid_def]; ring

private lemma sum_fin_midpoint (n : ℕ) :
    (∑ p : Fin n, ((p : ℝ) + 1 / 2)) = (n : ℝ) ^ 2 / 2 := by
  have hrev : (∑ p : Fin n, ((p.rev : ℝ) + 1 / 2)) = ∑ p : Fin n, ((p : ℝ) + 1 / 2) :=
    Equiv.sum_comp Fin.revPerm fun p : Fin n ↦ (p : ℝ) + 1 / 2
  have hpair : ∀ p : Fin n, ((p : ℝ) + 1 / 2) + ((p.rev : ℝ) + 1 / 2) = (n : ℝ) := fun p ↦ by
    have hnat : (p : ℕ) + (p.rev : ℕ) + 1 = n := by simp [Fin.rev]; omega
    have hreal : ((p : ℝ) + (p.rev : ℝ)) + 1 = (n : ℝ) := by exact_mod_cast hnat
    linarith
  have hdouble : 2 * (∑ p : Fin n, ((p : ℝ) + 1 / 2)) = (n : ℝ) ^ 2 := by
    calc 2 * (∑ p : Fin n, ((p : ℝ) + 1 / 2))
        = (∑ p : Fin n, ((p : ℝ) + 1 / 2)) + (∑ p : Fin n, ((p.rev : ℝ) + 1 / 2)) := by
            linarith [hrev]
      _ = ∑ p : Fin n, (((p : ℝ) + 1 / 2) + ((p.rev : ℝ) + 1 / 2)) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ _p : Fin n, (n : ℝ) := Finset.sum_congr rfl fun p _ ↦ hpair p
      _ = (n : ℝ) ^ 2 := by simp [sq]
  linarith

/-- Uniform midpoint particle quadrature reproduces the exact continuum resting centroid: if `n > 0`
equal-mass material points (`m₀ ≠ 0`) have vertical coordinates at the cell midpoints
`((p : ℝ) + 1 / 2) * (saturatedPoreHeight L θ / n)`, their `particleCenterOfMass` vertical
coordinate equals `saturatedPoreCentroid L θ`. -/
theorem particleCenterOfMass_midpoint_eq_saturatedPoreCentroid {n d : ℕ} {m₀ L θ : ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hn : 0 < n) (hm₀ : m₀ ≠ 0)
    (hx : ∀ p : Fin n, x p i = ((p : ℝ) + 1 / 2) * (saturatedPoreHeight L θ / n)) :
    particleCenterOfMass (fun _ : Fin n ↦ m₀) x i = saturatedPoreCentroid L θ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum : (∑ p : Fin n, m₀ * x p i) =
      m₀ * (saturatedPoreHeight L θ / n) * ∑ p : Fin n, ((p : ℝ) + 1 / 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hx p]; ring
  rw [particleCenterOfMass_apply, particleTotalMass_const, hsum, sum_fin_midpoint,
    saturatedPoreCentroid_eq_half_height]
  field_simp

/-! ### 1D Gravity-Driven Seepage ODE, Dissipative Monotonicity, and Global Uniqueness -/

/-- Right-hand side `a_y = g - A_tilde * v - B_tilde * |v| * v` of the one-dimensional
gravity-driven Darcy–Forchheimer seepage momentum equation. -/
def seepageAccelRHS (g A_tilde B_tilde v : ℝ) : ℝ := g - A_tilde * v - B_tilde * |v| * v

theorem seepageAccelRHS_def (g A_tilde B_tilde v : ℝ) :
    seepageAccelRHS g A_tilde B_tilde v = g - A_tilde * v - B_tilde * |v| * v := by rfl

@[simp, grind =]
theorem seepageAccelRHS_zero_vel (g A_tilde B_tilde : ℝ) :
    seepageAccelRHS g A_tilde B_tilde 0 = g := by simp [seepageAccelRHS]

@[simp, grind =]
theorem seepageAccelRHS_zero_forchheimer (g A_tilde v : ℝ) :
    seepageAccelRHS g A_tilde 0 v = g - A_tilde * v := by simp [seepageAccelRHS]

/-- For nonnegative velocities `v ≥ 0`, the Darcy–Forchheimer acceleration simplifies to the
quadratic Riccati polynomial `g - A_tilde * v - B_tilde * v ^ 2`. -/
theorem seepageAccelRHS_of_nonneg {v : ℝ} (hv : 0 ≤ v) (g A_tilde B_tilde : ℝ) :
    seepageAccelRHS g A_tilde B_tilde v = g - A_tilde * v - B_tilde * v ^ 2 := by
  rw [seepageAccelRHS_def, abs_of_nonneg hv]; ring

/-- Solution predicate on `[0, T]` for the one-dimensional gravity-driven Darcy–Forchheimer seepage
ODE `v'(t) = g - A_tilde * v(t) - B_tilde * |v(t)| * v(t)`. -/
def IsSeepageODESolutionOn (g A_tilde B_tilde : ℝ) (v : ℝ → ℝ) (T : ℝ) : Prop :=
  ContinuousOn v (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt v (seepageAccelRHS g A_tilde B_tilde (v t)) (Set.Icc 0 T) t

theorem isSeepageODESolutionOn_def (g A_tilde B_tilde : ℝ) (v : ℝ → ℝ) (T : ℝ) :
    IsSeepageODESolutionOn g A_tilde B_tilde v T =
      (ContinuousOn v (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt v (seepageAccelRHS g A_tilde B_tilde (v t)) (Set.Icc 0 T) t) := by rfl

@[simp, grind =]
theorem isSeepageODESolutionOn_iff {g A_tilde B_tilde : ℝ} {v : ℝ → ℝ} {T : ℝ} :
    IsSeepageODESolutionOn g A_tilde B_tilde v T ↔
      ContinuousOn v (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt v (seepageAccelRHS g A_tilde B_tilde (v t)) (Set.Icc 0 T) t := by rfl

/-- Restriction of a seepage ODE solution from `[0, T₂]` to `[0, T₁]` for `T₁ ≤ T₂`. -/
theorem IsSeepageODESolutionOn.mono {g A_tilde B_tilde : ℝ} {v : ℝ → ℝ} {T₁ T₂ : ℝ}
    (hT : T₁ ≤ T₂) (hsol : IsSeepageODESolutionOn g A_tilde B_tilde v T₂) :
    IsSeepageODESolutionOn g A_tilde B_tilde v T₁ := by
  have hsub : Set.Icc 0 T₁ ⊆ Set.Icc 0 T₂ := Set.Icc_subset_Icc_right hT
  exact ⟨hsol.1.mono hsub, fun t ht ↦ (hsol.2 t (hsub ht)).mono hsub⟩

/-- Any function with two-sided derivative `seepageAccelRHS g A_tilde B_tilde (v t)` at every point
of `[0, T]` solves `IsSeepageODESolutionOn` on `[0, T]`. -/
theorem isSeepageODESolutionOn_of_hasDerivAt {g A_tilde B_tilde : ℝ} {v : ℝ → ℝ} {T : ℝ}
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivAt v (seepageAccelRHS g A_tilde B_tilde (v t)) t) :
    IsSeepageODESolutionOn g A_tilde B_tilde v T :=
  ⟨fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt,
   fun t ht ↦ (hderiv t ht).hasDerivWithinAt⟩

/-- The signed quadratic drag map `v ↦ |v| * v` is strictly monotone on all of `ℝ`. -/
theorem strictMono_abs_mul_self : StrictMono fun v : ℝ ↦ |v| * v := by
  intro u w huw
  dsimp only
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (le_trans hu huw.le)]; nlinarith
  · rcases le_or_gt w 0 with hw | hw
    · rw [abs_of_neg hu, abs_of_nonpos hw]; nlinarith
    · rw [abs_of_neg hu, abs_of_pos hw]; nlinarith

/-- Strong monotonicity inequality for the Darcy–Forchheimer drag operator
`v ↦ A_tilde * v + B_tilde * |v| * v` when `0 ≤ B_tilde`. -/
theorem drag_force_monotonicity {B_tilde : ℝ} (hB : 0 ≤ B_tilde) (A_tilde v₁ v₂ : ℝ) :
    A_tilde * (v₁ - v₂) ^ 2 ≤
      (v₁ - v₂) *
        ((A_tilde * v₁ + B_tilde * |v₁| * v₁) - (A_tilde * v₂ + B_tilde * |v₂| * v₂)) := by
  have hmono : 0 ≤ (v₁ - v₂) * (|v₁| * v₁ - |v₂| * v₂) := by
    rcases le_total v₂ v₁ with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (strictMono_abs_mul_self.monotone hle))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr (strictMono_abs_mul_self.monotone hle))
  have hB_term : 0 ≤ B_tilde * ((v₁ - v₂) * (|v₁| * v₁ - |v₂| * v₂)) := mul_nonneg hB hmono
  linarith [show (v₁ - v₂) *
      ((A_tilde * v₁ + B_tilde * |v₁| * v₁) - (A_tilde * v₂ + B_tilde * |v₂| * v₂)) =
    A_tilde * (v₁ - v₂) ^ 2 + B_tilde * ((v₁ - v₂) * (|v₁| * v₁ - |v₂| * v₂)) by ring]

/-- Monotonicity of the Darcy–Forchheimer drag force `v ↦ A_tilde * v + B_tilde * |v| * v` on `ℝ`
when `0 ≤ A_tilde` and `0 ≤ B_tilde`. -/
theorem monotone_drag_force {A_tilde B_tilde : ℝ} (hA : 0 ≤ A_tilde) (hB : 0 ≤ B_tilde) :
    Monotone fun v : ℝ ↦ A_tilde * v + B_tilde * |v| * v := by
  intro v₂ v₁ hle
  dsimp only
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have hprod := le_trans (mul_nonneg hA (sq_nonneg (v₁ - v₂)))
      (drag_force_monotonicity hB A_tilde v₁ v₂)
    have hsub := nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hlt)
    linarith

/-- Global initial-value uniqueness for the one-dimensional Darcy–Forchheimer seepage ODE on
`[0, T]` when `0 ≤ T`, `0 ≤ A_tilde`, and `0 ≤ B_tilde`. -/
theorem seepage_ode_unique {g A_tilde B_tilde T : ℝ} {v₁ v₂ : ℝ → ℝ}
    (hT : 0 ≤ T) (hA : 0 ≤ A_tilde) (hB : 0 ≤ B_tilde)
    (hv₁ : IsSeepageODESolutionOn g A_tilde B_tilde v₁ T)
    (hv₂ : IsSeepageODESolutionOn g A_tilde B_tilde v₂ T)
    (h0 : v₁ 0 = v₂ 0) :
    ∀ t ∈ Set.Icc 0 T, v₁ t = v₂ t := by
  let E : ℝ → ℝ := fun s ↦ (v₁ s - v₂ s) * (v₁ s - v₂ s)
  let E' : ℝ → ℝ := fun s ↦ 2 * ((v₁ s - v₂ s) *
    (seepageAccelRHS g A_tilde B_tilde (v₁ s) - seepageAccelRHS g A_tilde B_tilde (v₂ s)))
  have hE_cont : ContinuousOn E (Set.Icc 0 T) := (hv₁.1.sub hv₂.1).mul (hv₁.1.sub hv₂.1)
  have hE_deriv : ∀ s ∈ interior (Set.Icc 0 T),
      HasDerivWithinAt E (E' s) (interior (Set.Icc 0 T)) s := fun s hs ↦ by
    have hs_mem : s ∈ Set.Icc 0 T := interior_subset hs
    have hdiff_d : HasDerivWithinAt (fun τ ↦ v₁ τ - v₂ τ)
        (seepageAccelRHS g A_tilde B_tilde (v₁ s) - seepageAccelRHS g A_tilde B_tilde (v₂ s))
        (interior (Set.Icc 0 T)) s :=
      ((hv₁.2 s hs_mem).sub (hv₂.2 s hs_mem)).mono interior_subset
    convert hdiff_d.mul hdiff_d using 1
    simp only [E']; ring
  have hE'_nonpos : ∀ s ∈ interior (Set.Icc 0 T), E' s ≤ 0 := fun s _hs ↦ by
    have hdrag := drag_force_monotonicity hB A_tilde (v₁ s) (v₂ s)
    have hquad : 0 ≤ A_tilde * (v₁ s - v₂ s) ^ 2 := mul_nonneg hA (sq_nonneg _)
    have hrel : (v₁ s - v₂ s) *
        (seepageAccelRHS g A_tilde B_tilde (v₁ s) - seepageAccelRHS g A_tilde B_tilde (v₂ s)) =
      -((v₁ s - v₂ s) * ((A_tilde * v₁ s + B_tilde * |v₁ s| * v₁ s) -
        (A_tilde * v₂ s + B_tilde * |v₂ s| * v₂ s))) := by
      simp only [seepageAccelRHS_def]; ring
    simp only [E']; linarith
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hE_cont hE_deriv hE'_nonpos
  intro t ht
  have hEt_le : E t ≤ E 0 := hanti ⟨le_rfl, hT⟩ ht ht.1
  have hE0 : E 0 = 0 := by simp [E, h0]
  have hsq_nonpos : (v₁ t - v₂ t) ^ 2 ≤ 0 := by
    simpa only [E, sq, hE0] using hEt_le
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_nonpos (sq_nonneg _)))

/-! ### Exact Darcian (`B_tilde = 0`) Seepage Velocity Profile -/

/-- Exact analytical velocity trajectory `v(t) = (g / A_tilde) * (1 - exp(-A_tilde * t))` for
one-dimensional gravity-driven Darcian seepage starting from rest (`B_tilde = 0`). -/
def darcySeepageVel (g A_tilde t : ℝ) : ℝ := (g / A_tilde) * (1 - Real.exp (-A_tilde * t))

theorem darcySeepageVel_def (g A_tilde t : ℝ) :
    darcySeepageVel g A_tilde t = (g / A_tilde) * (1 - Real.exp (-A_tilde * t)) := by rfl

@[simp, grind =]
theorem darcySeepageVel_zero (g A_tilde : ℝ) :
    darcySeepageVel g A_tilde 0 = 0 := by simp [darcySeepageVel]

@[simp, grind =]
theorem darcySeepageVel_zero_grav (A_tilde t : ℝ) :
    darcySeepageVel 0 A_tilde t = 0 := by simp [darcySeepageVel]

/-- For `A_tilde ≠ 0`, `darcySeepageVel g A_tilde` satisfies the exact Darcian ODE
`v'(t) = seepageAccelRHS g A_tilde 0 (v(t))` at every `t : ℝ`. -/
theorem hasDerivAt_darcySeepageVel {A_tilde : ℝ} (hA : A_tilde ≠ 0) (g t : ℝ) :
    HasDerivAt (darcySeepageVel g A_tilde)
      (seepageAccelRHS g A_tilde 0 (darcySeepageVel g A_tilde t)) t := by
  have hlin : HasDerivAt (fun s ↦ -A_tilde * s) (-A_tilde) t := by
    simpa using (hasDerivAt_id t).const_mul (-A_tilde)
  have hmul : HasDerivAt (darcySeepageVel g A_tilde)
      ((g / A_tilde) * (0 - Real.exp (-A_tilde * t) * (-A_tilde))) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub hlin.exp).const_mul (g / A_tilde)
  convert hmul using 1; rw [seepageAccelRHS_zero_forchheimer, darcySeepageVel_def]; field_simp; ring

/-- For `A_tilde ≠ 0`, `darcySeepageVel g A_tilde` solves `IsSeepageODESolutionOn` on `[0, T]` for
every `T : ℝ`. -/
theorem isSeepageODESolutionOn_darcySeepageVel {A_tilde : ℝ} (hA : A_tilde ≠ 0) (g T : ℝ) :
    IsSeepageODESolutionOn g A_tilde 0 (darcySeepageVel g A_tilde) T :=
  isSeepageODESolutionOn_of_hasDerivAt fun t _ht ↦ hasDerivAt_darcySeepageVel hA g t

/-- Any solution of the Darcian seepage ODE on `[0, T]` (`0 ≤ T`, `0 < A_tilde`) starting from rest
`v 0 = 0` coincides with `darcySeepageVel g A_tilde` throughout `[0, T]`. -/
theorem eq_darcySeepageVel_of_isSeepageODESolutionOn {g A_tilde T : ℝ} {v : ℝ → ℝ}
    (hT : 0 ≤ T) (hA : 0 < A_tilde) (hv : IsSeepageODESolutionOn g A_tilde 0 v T) (h0 : v 0 = 0) :
    ∀ t ∈ Set.Icc 0 T, v t = darcySeepageVel g A_tilde t :=
  seepage_ode_unique hT hA.le le_rfl hv (isSeepageODESolutionOn_darcySeepageVel hA.ne' g T)
    (h0.trans (darcySeepageVel_zero g A_tilde).symm)

/-- Strict monotonicity of the Darcian seepage velocity on `ℝ` for `0 < g` and `0 < A_tilde`. -/
theorem strictMono_darcySeepageVel {g A_tilde : ℝ} (hg : 0 < g) (hA : 0 < A_tilde) :
    StrictMono (darcySeepageVel g A_tilde) := by
  refine strictMono_of_hasDerivAt_pos (fun t ↦ hasDerivAt_darcySeepageVel hA.ne' g t) fun t ↦ ?_
  have hA_ne : A_tilde ≠ 0 := hA.ne'
  have hrhs : seepageAccelRHS g A_tilde 0 (darcySeepageVel g A_tilde t) =
      g * Real.exp (-A_tilde * t) := by
    rw [seepageAccelRHS_zero_forchheimer, darcySeepageVel_def]; field_simp; ring
  rw [hrhs]; positivity

/-- Strict monotonicity of `darcySeepageVel g A_tilde` on `[0, ∞)` for `0 < g` and `0 < A_tilde`. -/
theorem strictMonoOn_darcySeepageVel {g A_tilde : ℝ} (hg : 0 < g) (hA : 0 < A_tilde) :
    StrictMonoOn (darcySeepageVel g A_tilde) (Set.Ici 0) :=
  (strictMono_darcySeepageVel hg hA).strictMonoOn (Set.Ici 0)

/-- For `0 < g`, `0 < A_tilde`, and `0 < t`, the Darcian seepage velocity is strictly positive. -/
theorem darcySeepageVel_pos {g A_tilde t : ℝ} (hg : 0 < g) (hA : 0 < A_tilde) (ht : 0 < t) :
    0 < darcySeepageVel g A_tilde t := by
  simpa only [darcySeepageVel_zero] using strictMono_darcySeepageVel hg hA ht

/-- For `0 < g` and `0 < A_tilde`, the Darcian seepage velocity at every time `t : ℝ` remains
strictly below its steady-state Darcy limit `g / A_tilde`. -/
theorem darcySeepageVel_lt_terminal {g A_tilde : ℝ} (hg : 0 < g) (hA : 0 < A_tilde) (t : ℝ) :
    darcySeepageVel g A_tilde t < g / A_tilde := by
  rw [darcySeepageVel_def]; linarith [show 0 < g / A_tilde * Real.exp (-A_tilde * t) by positivity]

/-- For `0 < g`, `0 < A_tilde`, and `0 < t`, `darcySeepageVel g A_tilde t` lies strictly inside
the open interval `(0, g / A_tilde)`. -/
theorem darcySeepageVel_mem_Ioo {g A_tilde t : ℝ} (hg : 0 < g) (hA : 0 < A_tilde) (ht : 0 < t) :
    darcySeepageVel g A_tilde t ∈ Set.Ioo 0 (g / A_tilde) :=
  ⟨darcySeepageVel_pos hg hA ht, darcySeepageVel_lt_terminal hg hA t⟩

/-- As `t → ∞`, the Darcian seepage velocity converges to the Darcy terminal velocity
`g / A_tilde` whenever `0 < A_tilde`. -/
theorem tendsto_darcySeepageVel_atTop {A_tilde : ℝ} (hA : 0 < A_tilde) (g : ℝ) :
    Filter.Tendsto (darcySeepageVel g A_tilde) Filter.atTop (nhds (g / A_tilde)) := by
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-A_tilde * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hA))
  have hsub : Filter.Tendsto (fun t : ℝ ↦ 1 - Real.exp (-A_tilde * t)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
  have hmul : Filter.Tendsto (fun t : ℝ ↦ (g / A_tilde) * (1 - Real.exp (-A_tilde * t)))
      Filter.atTop (nhds (g / A_tilde)) := by simpa using hsub.const_mul (g / A_tilde)
  exact hmul

/-! ### Exact Non-Darcian Darcy–Forchheimer Riccati Trajectory and Darcian Recovery -/

/-- Discriminant `Δ = √(A_tilde^2 + 4 * B_tilde * g)` governing the quadratic Darcy–Forchheimer
drag equilibrium and Riccati characteristic relaxation rate. -/
def forchheimerDiscriminant (g A_tilde B_tilde : ℝ) : ℝ := Real.sqrt (A_tilde ^ 2 + 4 * B_tilde * g)

theorem forchheimerDiscriminant_def (g A_tilde B_tilde : ℝ) :
    forchheimerDiscriminant g A_tilde B_tilde = Real.sqrt (A_tilde ^ 2 + 4 * B_tilde * g) := by rfl

@[simp, grind =]
theorem forchheimerDiscriminant_zero_forchheimer (g A_tilde : ℝ) :
    forchheimerDiscriminant g A_tilde 0 = |A_tilde| := by
  simp [forchheimerDiscriminant, Real.sqrt_sq_eq_abs]

theorem forchheimerDiscriminant_sq {g A_tilde B_tilde : ℝ}
    (hdisc : 0 ≤ A_tilde ^ 2 + 4 * B_tilde * g) :
    forchheimerDiscriminant g A_tilde B_tilde ^ 2 = A_tilde ^ 2 + 4 * B_tilde * g :=
  Real.sq_sqrt hdisc

/-- When `0 ≤ g`, `0 ≤ A_tilde`, and `0 ≤ B_tilde`, the Forchheimer discriminant is bounded below
by `A_tilde`. -/
theorem le_forchheimerDiscriminant {g A_tilde B_tilde : ℝ}
    (hg : 0 ≤ g) (hA : 0 ≤ A_tilde) (hB : 0 ≤ B_tilde) :
    A_tilde ≤ forchheimerDiscriminant g A_tilde B_tilde := by
  rw [forchheimerDiscriminant_def]; conv_lhs => rw [← Real.sqrt_sq hA]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Strict inequality `A_tilde < forchheimerDiscriminant g A_tilde B_tilde` when `0 < g`,
`0 ≤ A_tilde`, and `0 < B_tilde`. -/
theorem lt_forchheimerDiscriminant {g A_tilde B_tilde : ℝ}
    (hg : 0 < g) (hA : 0 ≤ A_tilde) (hB : 0 < B_tilde) :
    A_tilde < forchheimerDiscriminant g A_tilde B_tilde := by
  rw [forchheimerDiscriminant_def]; conv_lhs => rw [← Real.sqrt_sq hA]
  exact Real.sqrt_lt_sqrt (sq_nonneg A_tilde) (by nlinarith)

/-- Positivity of `forchheimerDiscriminant g A_tilde B_tilde` for `0 ≤ g`, `0 < A_tilde`, and
`0 ≤ B_tilde`. -/
theorem forchheimerDiscriminant_pos {g A_tilde B_tilde : ℝ}
    (hg : 0 ≤ g) (hA : 0 < A_tilde) (hB : 0 ≤ B_tilde) :
    0 < forchheimerDiscriminant g A_tilde B_tilde :=
  lt_of_lt_of_le hA (le_forchheimerDiscriminant hg hA.le hB)

private lemma continuous_forchheimerDiscriminant_right (g A_tilde : ℝ) :
    Continuous (fun B_tilde : ℝ ↦ forchheimerDiscriminant g A_tilde B_tilde) := by
  unfold forchheimerDiscriminant
  exact Real.continuous_sqrt.comp
    (continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const))

/-- Rationalized steady-state terminal velocity `v_∞ = 2 * g / (Δ + A_tilde)` of the
one-dimensional gravity-driven Darcy–Forchheimer seepage equation, smooth down to `B_tilde = 0`. -/
def forchheimerTerminalVel (g A_tilde B_tilde : ℝ) : ℝ :=
  2 * g / (forchheimerDiscriminant g A_tilde B_tilde + A_tilde)

theorem forchheimerTerminalVel_def (g A_tilde B_tilde : ℝ) :
    forchheimerTerminalVel g A_tilde B_tilde =
      2 * g / (forchheimerDiscriminant g A_tilde B_tilde + A_tilde) := by rfl

@[simp, grind =]
theorem forchheimerTerminalVel_zero_grav (A_tilde B_tilde : ℝ) :
    forchheimerTerminalVel 0 A_tilde B_tilde = 0 := by simp [forchheimerTerminalVel]

/-- Nonnegativity of `forchheimerTerminalVel` for `0 ≤ g`, `0 < A_tilde`, and `0 ≤ B_tilde`. -/
theorem forchheimerTerminalVel_nonneg {g A_tilde B_tilde : ℝ}
    (hg : 0 ≤ g) (hA : 0 < A_tilde) (hB : 0 ≤ B_tilde) :
    0 ≤ forchheimerTerminalVel g A_tilde B_tilde := by
  have hΔ := forchheimerDiscriminant_pos hg hA hB; rw [forchheimerTerminalVel_def]; positivity

/-- Strict positivity of `forchheimerTerminalVel` for `0 < g`, `0 < A_tilde`, and `0 ≤ B_tilde`. -/
theorem forchheimerTerminalVel_pos {g A_tilde B_tilde : ℝ}
    (hg : 0 < g) (hA : 0 < A_tilde) (hB : 0 ≤ B_tilde) :
    0 < forchheimerTerminalVel g A_tilde B_tilde := by
  have hΔ := forchheimerDiscriminant_pos hg.le hA hB; rw [forchheimerTerminalVel_def]; positivity

/-- The terminal velocity `forchheimerTerminalVel g A_tilde B_tilde` is an exact equilibrium root
of `seepageAccelRHS g A_tilde B_tilde` for `0 ≤ g`, `0 < A_tilde`, and `0 ≤ B_tilde`. -/
theorem seepageAccelRHS_forchheimerTerminalVel {g A_tilde B_tilde : ℝ}
    (hg : 0 ≤ g) (hA : 0 < A_tilde) (hB : 0 ≤ B_tilde) :
    seepageAccelRHS g A_tilde B_tilde (forchheimerTerminalVel g A_tilde B_tilde) = 0 := by
  rw [seepageAccelRHS_of_nonneg (forchheimerTerminalVel_nonneg hg hA hB),
    forchheimerTerminalVel_def]
  have hΔ_pos := forchheimerDiscriminant_pos hg hA hB
  have hden_ne : forchheimerDiscriminant g A_tilde B_tilde + A_tilde ≠ 0 := by linarith
  have hsq := forchheimerDiscriminant_sq (g := g) (A_tilde := A_tilde) (B_tilde := B_tilde)
    (by positivity)
  field_simp; nlinarith [hsq]

/-- For `0 ≤ g`, `0 < A_tilde`, and `0 < B_tilde`, the rationalized terminal velocity coincides
with the standard quadratic formula `(-A_tilde + Δ) / (2 * B_tilde)`. -/
theorem forchheimerTerminalVel_eq_quadratic_root {g A_tilde B_tilde : ℝ}
    (hg : 0 ≤ g) (hA : 0 < A_tilde) (hB : 0 < B_tilde) :
    forchheimerTerminalVel g A_tilde B_tilde =
      (-A_tilde + forchheimerDiscriminant g A_tilde B_tilde) / (2 * B_tilde) := by
  have hΔ_pos := forchheimerDiscriminant_pos hg hA hB.le
  have hden_ne : forchheimerDiscriminant g A_tilde B_tilde + A_tilde ≠ 0 := by linarith
  have hB_ne : 2 * B_tilde ≠ 0 := by positivity
  have hsq := forchheimerDiscriminant_sq (g := g) (A_tilde := A_tilde) (B_tilde := B_tilde)
    (by positivity)
  rw [forchheimerTerminalVel_def]; field_simp; nlinarith [hsq]

/-- Non-Darcian inertial drag strictly reduces the steady-state terminal seepage velocity below the
Darcian limit `g / A_tilde` whenever `0 < g`, `0 < A_tilde`, and `0 < B_tilde`. -/
theorem forchheimerTerminalVel_lt_darcy {g A_tilde B_tilde : ℝ}
    (hg : 0 < g) (hA : 0 < A_tilde) (hB : 0 < B_tilde) :
    forchheimerTerminalVel g A_tilde B_tilde < g / A_tilde := by
  have hΔ_lt := lt_forchheimerDiscriminant hg hA.le hB
  have hA_ne : A_tilde ≠ 0 := hA.ne'
  rw [forchheimerTerminalVel_def]
  calc 2 * g / (forchheimerDiscriminant g A_tilde B_tilde + A_tilde)
      < 2 * g / (2 * A_tilde) :=
        div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
    _ = g / A_tilde := by field_simp

/-- At `B_tilde = 0`, `forchheimerTerminalVel` recovers the Darcy terminal velocity
`g / A_tilde`. -/
theorem forchheimerTerminalVel_zero_forchheimer {A_tilde : ℝ} (hA : 0 < A_tilde) (g : ℝ) :
    forchheimerTerminalVel g A_tilde 0 = g / A_tilde := by
  have hA_ne : A_tilde ≠ 0 := hA.ne'
  rw [forchheimerTerminalVel_def, forchheimerDiscriminant_zero_forchheimer, abs_of_pos hA]
  field_simp; ring

/-- Exact analytical velocity trajectory of the one-dimensional gravity-driven Darcy–Forchheimer
Riccati initial-value problem starting from rest (`v(0) = 0`), written in rationalized exponential
form nonsingular down to `B_tilde = 0`. -/
def forchheimerSeepageVel (g A_tilde B_tilde t : ℝ) : ℝ :=
  2 * g * (1 - Real.exp (-forchheimerDiscriminant g A_tilde B_tilde * t)) /
    ((forchheimerDiscriminant g A_tilde B_tilde + A_tilde) +
      (forchheimerDiscriminant g A_tilde B_tilde - A_tilde) *
        Real.exp (-forchheimerDiscriminant g A_tilde B_tilde * t))

theorem forchheimerSeepageVel_def (g A_tilde B_tilde t : ℝ) :
    forchheimerSeepageVel g A_tilde B_tilde t =
      2 * g * (1 - Real.exp (-forchheimerDiscriminant g A_tilde B_tilde * t)) /
        ((forchheimerDiscriminant g A_tilde B_tilde + A_tilde) +
          (forchheimerDiscriminant g A_tilde B_tilde - A_tilde) *
            Real.exp (-forchheimerDiscriminant g A_tilde B_tilde * t)) := by rfl

/-- Strict positivity of the denominator of `forchheimerSeepageVel` for `0 ≤ g`, `0 < A_tilde`,
`0 ≤ B_tilde`, and every `t : ℝ` (including all `t ≥ 0`). -/
theorem forchheimerSeepageVel_denom_pos {g A_tilde B_tilde : ℝ}
    (hg : 0 ≤ g) (hA : 0 < A_tilde) (hB : 0 ≤ B_tilde) (t : ℝ) :
    0 < (forchheimerDiscriminant g A_tilde B_tilde + A_tilde) +
      (forchheimerDiscriminant g A_tilde B_tilde - A_tilde) *
        Real.exp (-forchheimerDiscriminant g A_tilde B_tilde * t) := by
  have hsub : 0 ≤ forchheimerDiscriminant g A_tilde B_tilde - A_tilde :=
    sub_nonneg.mpr (le_forchheimerDiscriminant hg hA.le hB)
  have hterm := mul_nonneg hsub (Real.exp_nonneg (-forchheimerDiscriminant g A_tilde B_tilde * t))
  linarith

@[simp, grind =]
theorem forchheimerSeepageVel_zero (g A_tilde B_tilde : ℝ) :
    forchheimerSeepageVel g A_tilde B_tilde 0 = 0 := by simp [forchheimerSeepageVel]

/-- Nonnegativity of `forchheimerSeepageVel g A_tilde B_tilde t` for `0 ≤ g`, `0 < A_tilde`,
`0 ≤ B_tilde`, and `0 ≤ t`. -/
theorem forchheimerSeepageVel_nonneg {g A_tilde B_tilde t : ℝ}
    (hg : 0 ≤ g) (hA : 0 < A_tilde) (hB : 0 ≤ B_tilde) (ht : 0 ≤ t) :
    0 ≤ forchheimerSeepageVel g A_tilde B_tilde t := by
  have hΔ_pos := forchheimerDiscriminant_pos hg hA hB
  have hexp_le : Real.exp (-forchheimerDiscriminant g A_tilde B_tilde * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hexp_le))
    (forchheimerSeepageVel_denom_pos hg hA hB t).le

private lemma forchheimer_riccati_algebra {g A_tilde B_tilde Δ E : ℝ}
    (hden : (Δ + A_tilde) + (Δ - A_tilde) * E ≠ 0)
    (hsq : Δ ^ 2 = A_tilde ^ 2 + 4 * B_tilde * g) :
    g - A_tilde * (2 * g * (1 - E) / ((Δ + A_tilde) + (Δ - A_tilde) * E)) -
        B_tilde * (2 * g * (1 - E) / ((Δ + A_tilde) + (Δ - A_tilde) * E)) ^ 2 =
      4 * g * Δ ^ 2 * E / ((Δ + A_tilde) + (Δ - A_tilde) * E) ^ 2 := by
  have hden' : Δ + A_tilde + E * (Δ - A_tilde) ≠ 0 := fun h0 ↦ hden (by linarith)
  field_simp
  calc g * ((Δ + A_tilde + E * (Δ - A_tilde)) *
          (Δ + A_tilde + E * (Δ - A_tilde) - A_tilde * 2 * (1 - E)) -
          g * 2 ^ 2 * (1 - E) ^ 2 * B_tilde)
      = g * E * Δ ^ 2 * 4 + g * (1 - E) ^ 2 * (Δ ^ 2 - (A_tilde ^ 2 + 4 * B_tilde * g)) := by ring
    _ = g * E * Δ ^ 2 * 4 := by rw [hsq]; ring

private lemma hasDerivAt_forchheimerSeepageVel_riccati {g A_tilde B_tilde : ℝ}
    (hg : 0 ≤ g) (hA : 0 < A_tilde) (hB : 0 ≤ B_tilde) (t : ℝ) :
    HasDerivAt (forchheimerSeepageVel g A_tilde B_tilde)
      (g - A_tilde * forchheimerSeepageVel g A_tilde B_tilde t -
        B_tilde * forchheimerSeepageVel g A_tilde B_tilde t ^ 2) t := by
  let Δ := forchheimerDiscriminant g A_tilde B_tilde
  let E : ℝ → ℝ := fun s ↦ Real.exp (-Δ * s)
  have hlin : HasDerivAt (fun s ↦ -Δ * s) (-Δ) t := by simpa using (hasDerivAt_id t).const_mul (-Δ)
  have hnum_d := ((hasDerivAt_const t (1 : ℝ)).sub hlin.exp).const_mul (2 * g)
  have hden_d := (hasDerivAt_const t (Δ + A_tilde)).add (hlin.exp.const_mul (Δ - A_tilde))
  have hden_ne := (forchheimerSeepageVel_denom_pos hg hA hB t).ne'
  have hquot_d : HasDerivAt (forchheimerSeepageVel g A_tilde B_tilde)
      ((2 * g * (0 - E t * (-Δ)) * ((Δ + A_tilde) + (Δ - A_tilde) * E t) -
          2 * g * (1 - E t) * (0 + (Δ - A_tilde) * (E t * (-Δ)))) /
        ((Δ + A_tilde) + (Δ - A_tilde) * E t) ^ 2) t := hnum_d.div hden_d hden_ne
  have hsq : Δ ^ 2 = A_tilde ^ 2 + 4 * B_tilde * g := forchheimerDiscriminant_sq (by positivity)
  convert hquot_d using 1
  have hv_eq : forchheimerSeepageVel g A_tilde B_tilde t =
      2 * g * (1 - E t) / ((Δ + A_tilde) + (Δ - A_tilde) * E t) := rfl
  rw [hv_eq, forchheimer_riccati_algebra hden_ne hsq]; ring

/-- Exact Darcy–Forchheimer ODE theorem: for `0 ≤ g`, `0 < A_tilde`, `0 ≤ B_tilde`, and every
`t ≥ 0`, `forchheimerSeepageVel g A_tilde B_tilde` has exact derivative
`seepageAccelRHS g A_tilde B_tilde (forchheimerSeepageVel g A_tilde B_tilde t)`. -/
theorem hasDerivAt_forchheimerSeepageVel {g A_tilde B_tilde t : ℝ}
    (hg : 0 ≤ g) (hA : 0 < A_tilde) (hB : 0 ≤ B_tilde) (ht : 0 ≤ t) :
    HasDerivAt (forchheimerSeepageVel g A_tilde B_tilde)
      (seepageAccelRHS g A_tilde B_tilde (forchheimerSeepageVel g A_tilde B_tilde t)) t := by
  rw [seepageAccelRHS_of_nonneg (forchheimerSeepageVel_nonneg hg hA hB ht)]
  exact hasDerivAt_forchheimerSeepageVel_riccati hg hA hB t

/-- For `0 ≤ g`, `0 < A_tilde`, `0 ≤ B_tilde`, and every `T : ℝ`, `forchheimerSeepageVel` solves
`IsSeepageODESolutionOn` on `[0, T]`. -/
theorem isSeepageODESolutionOn_forchheimerSeepageVel {g A_tilde B_tilde : ℝ}
    (hg : 0 ≤ g) (hA : 0 < A_tilde) (hB : 0 ≤ B_tilde) (T : ℝ) :
    IsSeepageODESolutionOn g A_tilde B_tilde (forchheimerSeepageVel g A_tilde B_tilde) T :=
  isSeepageODESolutionOn_of_hasDerivAt fun _t ht ↦ hasDerivAt_forchheimerSeepageVel hg hA hB ht.1

/-- Uniqueness characterization: for `0 ≤ T`, `0 ≤ g`, `0 < A_tilde`, and `0 ≤ B_tilde`,
`forchheimerSeepageVel g A_tilde B_tilde` is the unique solution of `IsSeepageODESolutionOn` on
`[0, T]` starting from rest `v 0 = 0`. -/
theorem eq_forchheimerSeepageVel_of_isSeepageODESolutionOn {g A_tilde B_tilde T : ℝ} {v : ℝ → ℝ}
    (hT : 0 ≤ T) (hg : 0 ≤ g) (hA : 0 < A_tilde) (hB : 0 ≤ B_tilde)
    (hv : IsSeepageODESolutionOn g A_tilde B_tilde v T) (h0 : v 0 = 0) :
    ∀ t ∈ Set.Icc 0 T, v t = forchheimerSeepageVel g A_tilde B_tilde t :=
  seepage_ode_unique hT hA.le hB hv (isSeepageODESolutionOn_forchheimerSeepageVel hg hA hB T)
    (h0.trans (forchheimerSeepageVel_zero g A_tilde B_tilde).symm)

/-- Strict monotonicity of `forchheimerSeepageVel g A_tilde B_tilde` on `ℝ` for `0 < g`,
`0 < A_tilde`, and `0 ≤ B_tilde`. -/
theorem strictMono_forchheimerSeepageVel {g A_tilde B_tilde : ℝ}
    (hg : 0 < g) (hA : 0 < A_tilde) (hB : 0 ≤ B_tilde) :
    StrictMono (forchheimerSeepageVel g A_tilde B_tilde) := by
  refine strictMono_of_hasDerivAt_pos
    (fun t ↦ hasDerivAt_forchheimerSeepageVel_riccati hg.le hA hB t) fun t ↦ ?_
  let Δ := forchheimerDiscriminant g A_tilde B_tilde
  let E := Real.exp (-Δ * t)
  have hΔ_pos : 0 < Δ := forchheimerDiscriminant_pos hg.le hA hB
  have hE_pos : 0 < E := Real.exp_pos _
  have hden_pos : 0 < (Δ + A_tilde) + (Δ - A_tilde) * E :=
    forchheimerSeepageVel_denom_pos hg.le hA hB t
  have hsq : Δ ^ 2 = A_tilde ^ 2 + 4 * B_tilde * g := forchheimerDiscriminant_sq (by positivity)
  have hv_eq : forchheimerSeepageVel g A_tilde B_tilde t =
      2 * g * (1 - E) / ((Δ + A_tilde) + (Δ - A_tilde) * E) := rfl
  rw [hv_eq, forchheimer_riccati_algebra hden_pos.ne' hsq]; positivity

/-- Strict monotonicity of `forchheimerSeepageVel g A_tilde B_tilde` on `[0, ∞)` for `0 < g`,
`0 < A_tilde`, and `0 ≤ B_tilde`. -/
theorem strictMonoOn_forchheimerSeepageVel {g A_tilde B_tilde : ℝ}
    (hg : 0 < g) (hA : 0 < A_tilde) (hB : 0 ≤ B_tilde) :
    StrictMonoOn (forchheimerSeepageVel g A_tilde B_tilde) (Set.Ici 0) :=
  (strictMono_forchheimerSeepageVel hg hA hB).strictMonoOn (Set.Ici 0)

/-- Strict positivity of `forchheimerSeepageVel g A_tilde B_tilde t` for `0 < g`, `0 < A_tilde`,
`0 ≤ B_tilde`, and `0 < t`. -/
theorem forchheimerSeepageVel_pos {g A_tilde B_tilde t : ℝ}
    (hg : 0 < g) (hA : 0 < A_tilde) (hB : 0 ≤ B_tilde) (ht : 0 < t) :
    0 < forchheimerSeepageVel g A_tilde B_tilde t := by
  simpa only [forchheimerSeepageVel_zero] using strictMono_forchheimerSeepageVel hg hA hB ht

/-- At every time `t : ℝ`, `forchheimerSeepageVel g A_tilde B_tilde t` lies strictly below its
terminal limit `forchheimerTerminalVel g A_tilde B_tilde` when `0 < g`, `0 < A_tilde`, and
`0 ≤ B_tilde`. -/
theorem forchheimerSeepageVel_lt_terminal {g A_tilde B_tilde : ℝ}
    (hg : 0 < g) (hA : 0 < A_tilde) (hB : 0 ≤ B_tilde) (t : ℝ) :
    forchheimerSeepageVel g A_tilde B_tilde t < forchheimerTerminalVel g A_tilde B_tilde := by
  let Δ := forchheimerDiscriminant g A_tilde B_tilde
  let E := Real.exp (-Δ * t)
  have hΔ_pos : 0 < Δ := forchheimerDiscriminant_pos hg.le hA hB
  have hE_pos : 0 < E := Real.exp_pos _
  have hden1 : 0 < (Δ + A_tilde) + (Δ - A_tilde) * E :=
    forchheimerSeepageVel_denom_pos hg.le hA hB t
  change 2 * g * (1 - E) / ((Δ + A_tilde) + (Δ - A_tilde) * E) < 2 * g / (Δ + A_tilde)
  rw [div_lt_div_iff₀ hden1 (by linarith)]
  have hpos : 0 < 4 * g * Δ * E := by positivity
  linarith [show 2 * g * ((Δ + A_tilde) + (Δ - A_tilde) * E) -
    2 * g * (1 - E) * (Δ + A_tilde) = 4 * g * Δ * E by ring]

/-- Convergence of `forchheimerSeepageVel g A_tilde B_tilde t` as `t → ∞` to
`forchheimerTerminalVel g A_tilde B_tilde` for `0 ≤ g`, `0 < A_tilde`, and `0 ≤ B_tilde`. -/
theorem tendsto_forchheimerSeepageVel_atTop {g A_tilde B_tilde : ℝ}
    (hg : 0 ≤ g) (hA : 0 < A_tilde) (hB : 0 ≤ B_tilde) :
    Filter.Tendsto (forchheimerSeepageVel g A_tilde B_tilde)
      Filter.atTop (nhds (forchheimerTerminalVel g A_tilde B_tilde)) := by
  let Δ := forchheimerDiscriminant g A_tilde B_tilde
  have hΔ_pos : 0 < Δ := forchheimerDiscriminant_pos hg hA hB
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-Δ * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hΔ_pos))
  have hsub : Filter.Tendsto (fun t : ℝ ↦ 1 - Real.exp (-Δ * t)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
  have hnum : Filter.Tendsto (fun t : ℝ ↦ 2 * g * (1 - Real.exp (-Δ * t)))
      Filter.atTop (nhds (2 * g)) := by simpa using hsub.const_mul (2 * g)
  have hmul : Filter.Tendsto (fun t : ℝ ↦ (Δ - A_tilde) * Real.exp (-Δ * t))
      Filter.atTop (nhds 0) := by simpa using hexp.const_mul (Δ - A_tilde)
  have hden : Filter.Tendsto (fun t : ℝ ↦ (Δ + A_tilde) + (Δ - A_tilde) * Real.exp (-Δ * t))
      Filter.atTop (nhds (Δ + A_tilde)) := by
    simpa using (tendsto_const_nhds (x := Δ + A_tilde)).add hmul
  exact hnum.div hden (by linarith)

/-- Pointwise Darcian recovery: setting `B_tilde = 0` in `forchheimerSeepageVel` reproduces
`darcySeepageVel` identically for `0 < A_tilde`. -/
theorem forchheimerSeepageVel_zero_forchheimer {A_tilde : ℝ} (hA : 0 < A_tilde) (g t : ℝ) :
    forchheimerSeepageVel g A_tilde 0 t = darcySeepageVel g A_tilde t := by
  have hA_ne : A_tilde ≠ 0 := hA.ne'
  rw [forchheimerSeepageVel_def, darcySeepageVel_def, forchheimerDiscriminant_zero_forchheimer,
    abs_of_pos hA]; field_simp; ring

/-- Continuous Darcian limit: as `B_tilde → 0`, `forchheimerSeepageVel g A_tilde B_tilde t`
converges to `darcySeepageVel g A_tilde t` for every `g t : ℝ` and `0 < A_tilde`. -/
theorem tendsto_forchheimerSeepageVel_zero {A_tilde : ℝ} (hA : 0 < A_tilde) (g t : ℝ) :
    Filter.Tendsto (fun B_tilde ↦ forchheimerSeepageVel g A_tilde B_tilde t)
      (nhds 0) (nhds (darcySeepageVel g A_tilde t)) := by
  have hΔ := continuous_forchheimerDiscriminant_right g A_tilde
  have hexp : Continuous (fun b : ℝ ↦ Real.exp (-forchheimerDiscriminant g A_tilde b * t)) :=
    Real.continuous_exp.comp (hΔ.neg.mul continuous_const)
  have hnum : Continuous (fun b : ℝ ↦
      2 * g * (1 - Real.exp (-forchheimerDiscriminant g A_tilde b * t))) :=
    continuous_const.mul (continuous_const.sub hexp)
  have hden : Continuous (fun b : ℝ ↦ (forchheimerDiscriminant g A_tilde b + A_tilde) +
      (forchheimerDiscriminant g A_tilde b - A_tilde) *
        Real.exp (-forchheimerDiscriminant g A_tilde b * t)) :=
    (hΔ.add continuous_const).add ((hΔ.sub continuous_const).mul hexp)
  have hden0 : (forchheimerDiscriminant g A_tilde 0 + A_tilde) +
      (forchheimerDiscriminant g A_tilde 0 - A_tilde) *
        Real.exp (-forchheimerDiscriminant g A_tilde 0 * t) ≠ 0 := by
    rw [forchheimerDiscriminant_zero_forchheimer, abs_of_pos hA]; linarith
  rw [← forchheimerSeepageVel_zero_forchheimer hA g t]
  exact (hnum.continuousAt.div hden.continuousAt hden0).tendsto

/-- Transient non-Darcian drag slowdown: for `0 < g`, `0 < A_tilde`, `0 < B_tilde`, and every
positive time `t > 0`, the Darcy–Forchheimer seepage velocity is strictly smaller than the purely
Darcian seepage velocity. -/
theorem forchheimerSeepageVel_lt_darcySeepageVel {g A_tilde B_tilde t : ℝ}
    (hg : 0 < g) (hA : 0 < A_tilde) (hB : 0 < B_tilde) (ht : 0 < t) :
    forchheimerSeepageVel g A_tilde B_tilde t < darcySeepageVel g A_tilde t := by
  let w : ℝ → ℝ := fun s ↦ Real.exp (A_tilde * s) *
    (darcySeepageVel g A_tilde s - forchheimerSeepageVel g A_tilde B_tilde s)
  let w' : ℝ → ℝ := fun s ↦
    B_tilde * Real.exp (A_tilde * s) * forchheimerSeepageVel g A_tilde B_tilde s ^ 2
  have hw_deriv : ∀ s, HasDerivAt w (w' s) s := fun s ↦ by
    have hlin : HasDerivAt (fun τ ↦ A_tilde * τ) A_tilde s := by
      simpa using (hasDerivAt_id s).const_mul A_tilde
    convert hlin.exp.mul ((hasDerivAt_darcySeepageVel hA.ne' g s).sub
      (hasDerivAt_forchheimerSeepageVel_riccati hg.le hA hB.le s)) using 1
    simp only [w', seepageAccelRHS_zero_forchheimer, Pi.sub_apply]; ring
  have hw'_pos : ∀ s ∈ interior (Set.Ici (0 : ℝ)), 0 < w' s := fun s hs ↦ by
    rw [interior_Ici] at hs; have hv := forchheimerSeepageVel_pos hg hA hB.le hs
    simp only [w']; positivity
  have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (fun s _ ↦ (hw_deriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hw_deriv s).hasDerivWithinAt) hw'_pos
  have hw0 : w 0 = 0 := by simp [w]
  have hw_pos : 0 < w t := by rw [← hw0]; exact hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht.le ht
  linarith [pos_of_mul_pos_right hw_pos (Real.exp_pos (A_tilde * t)).le]

end Papers.arxiv_2402_11719

end
