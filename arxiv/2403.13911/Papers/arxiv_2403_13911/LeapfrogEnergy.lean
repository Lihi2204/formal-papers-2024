module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Changxiao Nigel Shen, Antoine Cerfon,
Sriramkrishnan Muralikrishnan, "A particle-in-Fourier method with semi-discrete energy
conservation for non-periodic boundary conditions", arXiv:2403.13911 (v3),
https://arxiv.org/abs/2403.13911. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2403_13911.VlasovPoisson

/-!
# Second-Order Energy Convergence Analysis of the Leapfrog PIF Integrator

This module formalizes Section 3.5.1 (`\label{sec:error_analysis}`) of Shen, Cerfon,
and Muralikrishnan (`arXiv:2403.13911v3`), proving that the standard leapfrog time integrator
coupled with the particle-in-Fourier (PIF) electrostatic solver—for either periodic or
Vico–Greengard–Ferrando free-space spectral Green's multipliers—conserves total energy to second
order in the time step `Δt`: `U_K^{t+1} + U_E^{t+1} = U_K^t + U_E^t + O(Δt²)`.

## Main declarations

* `leapfrogHalfVelStep`, `leapfrogMidpointVel`, `leapfrogHalfVelFromFull`, `leapfrogPosStep`,
  `leapfrogFullVelStep`, `pifLeapfrogStep`: staggered and synchronous (midpoint-rule) leapfrog
  time-stepping maps for PIF particle trajectories, together with their algebraic equivalence
  `leapfrogHalfVelFromFull_eq_leapfrogHalfVelStep` and `leapfrogPosStep_midpoint_eq`.
* `pifPotentialEnergy_leapfrog_secondOrder`, `pifPotentialEnergy_leapfrog_isBigO`: second-order
  potential energy expansion `U_E^{t+1} = U_E^t - Δt ∑_s ⟨V_s^t, m a_s^t⟩ + O(Δt²)`.
* `pifKineticEnergy_leapfrog_secondOrder`, `pifKineticEnergy_leapfrog_isBigO`: second-order kinetic
  energy expansion `U_K^{t+1} = U_K^t + Δt ∑_s ⟨V_s^t, m a_s^t⟩ + O(Δt²)`.
* `pifTotalEnergy_leapfrog_secondOrder`, `pifTotalEnergy_leapfrog_isBigO`,
  `pifTotalEnergy_leapfrog_unitMassCharge_isBigO`, `pifTotalEnergy_leapfrog_vico2D_isBigO`,
  `pifTotalEnergy_leapfrog_vico3D_isBigO`: cancellation of the `O(Δt)` work terms and explicit
  non-asymptotic / asymptotic second-order total energy conservation
  `U_K^{t+1} + U_E^{t+1} = U_K^t + U_E^t + O(Δt²)`.

## Source correspondence

* `arXiv:2403.13911v3`, §3.5.1 (`\label{sec:error_analysis}`, Eqs. (76)–(98)):
  - Eqs. (78)–(83) (half-step velocity kick, midpoint velocity rule, and position drift):
    `leapfrogHalfVelStep`, `leapfrogMidpointVel`, `leapfrogHalfVelFromFull`, `leapfrogPosStep`,
    `leapfrogHalfVelFromFull_eq_leapfrogHalfVelStep`, `leapfrogPosStep_midpoint_eq`.
  - Eqs. (84)–(88) (`\label{exp1}`, `\label{eq:pe_final}`):
    `pifPotentialEnergy_leapfrog_secondOrder`, `pifPotentialEnergy_leapfrog_isBigO`.
  - Eqs. (89)–(97) (`\label{eq:ke_final}`): `leapfrogFullVelStep`, `pifLeapfrogStep`,
    `pifKineticEnergy_leapfrog_secondOrder`, `pifKineticEnergy_leapfrog_isBigO`.
  - Eq. (98) (`U_K^{n+1} + U_E^{n+1} = U_K^n + U_E^n + \mathcal{O}(\Delta t^2)`):
    `pifTotalEnergy_leapfrog_secondOrder`, `pifTotalEnergy_leapfrog_isBigO`,
    `pifTotalEnergy_leapfrog_unitMassCharge_isBigO`, `pifTotalEnergy_leapfrog_vico2D_isBigO`,
    `pifTotalEnergy_leapfrog_vico3D_isBigO`.
-/

public section

noncomputable section

open Asymptotics Filter InnerProductSpace MeasureTheory Metric Set
open scoped InnerProductSpace Real Topology

namespace Papers.arxiv_2403_13911

/-! ### 1. Leapfrog Time-Stepping Operators and Midpoint-Rule Equivalence -/

/-- Staggered leapfrog half-step velocity update `V_s^{t+1/2} = V_s^{t-1/2} + Δt • a_s^t`. -/
def leapfrogHalfVelStep {d Np : ℕ} (dt : ℝ)
    (Vhalf a : Fin Np → EuclideanSpace ℝ (Fin d)) : Fin Np → EuclideanSpace ℝ (Fin d) :=
  fun s ↦ Vhalf s + dt • a s

theorem leapfrogHalfVelStep_def {d Np : ℕ} (dt : ℝ)
    (Vhalf a : Fin Np → EuclideanSpace ℝ (Fin d)) :
    leapfrogHalfVelStep dt Vhalf a = fun s ↦ Vhalf s + dt • a s := by rfl

/-- Midpoint velocity reconstruction `V_s^t = (1 / 2) • (V_s^{t-1/2} + V_s^{t+1/2})`. -/
def leapfrogMidpointVel {d Np : ℕ}
    (Vminus Vplus : Fin Np → EuclideanSpace ℝ (Fin d)) : Fin Np → EuclideanSpace ℝ (Fin d) :=
  fun s ↦ ((1 / 2 : ℝ)) • (Vminus s + Vplus s)

theorem leapfrogMidpointVel_def {d Np : ℕ}
    (Vminus Vplus : Fin Np → EuclideanSpace ℝ (Fin d)) :
    leapfrogMidpointVel Vminus Vplus = fun s ↦ ((1 / 2 : ℝ)) • (Vminus s + Vplus s) := by rfl

/-- Half-step velocity from the integer-step velocity `V_s^{t+1/2} = V_s^t + (Δt/2) a_s^t`. -/
def leapfrogHalfVelFromFull {d Np : ℕ} (dt : ℝ)
    (V a : Fin Np → EuclideanSpace ℝ (Fin d)) : Fin Np → EuclideanSpace ℝ (Fin d) :=
  fun s ↦ V s + (dt / 2) • a s

theorem leapfrogHalfVelFromFull_def {d Np : ℕ} (dt : ℝ)
    (V a : Fin Np → EuclideanSpace ℝ (Fin d)) :
    leapfrogHalfVelFromFull dt V a = fun s ↦ V s + (dt / 2) • a s := by rfl

/-- Leapfrog position update `X_s^{t+1} = X_s^t + Δt • V_s^{t+1/2}`. -/
def leapfrogPosStep {d Np : ℕ} (dt : ℝ)
    (X Vhalf : Fin Np → EuclideanSpace ℝ (Fin d)) : Fin Np → EuclideanSpace ℝ (Fin d) :=
  fun s ↦ X s + dt • Vhalf s

theorem leapfrogPosStep_def {d Np : ℕ} (dt : ℝ)
    (X Vhalf : Fin Np → EuclideanSpace ℝ (Fin d)) :
    leapfrogPosStep dt X Vhalf = fun s ↦ X s + dt • Vhalf s := by rfl

/-- Full-step velocity update `V_s^{t+1} = (1 / 2) • (V_s^{t+1/2} + V_s^{t+3/2})` at `t + 1`. -/
def leapfrogFullVelStep {d Np : ℕ} (dt : ℝ)
    (Vhalf aNext : Fin Np → EuclideanSpace ℝ (Fin d)) : Fin Np → EuclideanSpace ℝ (Fin d) :=
  leapfrogMidpointVel Vhalf (leapfrogHalfVelStep dt Vhalf aNext)

theorem leapfrogFullVelStep_def {d Np : ℕ} (dt : ℝ)
    (Vhalf aNext : Fin Np → EuclideanSpace ℝ (Fin d)) :
    leapfrogFullVelStep dt Vhalf aNext =
      leapfrogMidpointVel Vhalf (leapfrogHalfVelStep dt Vhalf aNext) := by rfl

/-- One full synchronous leapfrog step `(X^t, V^t) ↦ (X^{t+1}, V^{t+1})` driven by the PIF
electrostatic acceleration `pifElecAccel q m K G SHat`. -/
def pifLeapfrogStep {d Np : ℕ} (q m dt : ℝ) (K : Finset (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (SHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (X V : Fin Np → EuclideanSpace ℝ (Fin d)) :
    (Fin Np → EuclideanSpace ℝ (Fin d)) × (Fin Np → EuclideanSpace ℝ (Fin d)) :=
  let a₀ := pifElecAccel q m K G SHat X
  let Vhalf := leapfrogHalfVelFromFull dt V a₀
  let X₁ := leapfrogPosStep dt X Vhalf
  let a₁ := pifElecAccel q m K G SHat X₁
  (X₁, leapfrogFullVelStep dt Vhalf a₁)

theorem pifLeapfrogStep_def {d Np : ℕ} (q m dt : ℝ) (K : Finset (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (SHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (X V : Fin Np → EuclideanSpace ℝ (Fin d)) :
    pifLeapfrogStep q m dt K G SHat X V =
      let a₀ := pifElecAccel q m K G SHat X
      let Vhalf := leapfrogHalfVelFromFull dt V a₀
      let X₁ := leapfrogPosStep dt X Vhalf
      let a₁ := pifElecAccel q m K G SHat X₁
      (X₁, leapfrogFullVelStep dt Vhalf a₁) := by rfl

/-- Midpoint-rule identity relating staggered `V^{t+1/2} = V^{t-1/2} + Δt a^t` to
`V^t + (Δt / 2) a^t`. -/
theorem leapfrogHalfVelFromFull_eq_leapfrogHalfVelStep {d Np : ℕ} (dt : ℝ)
    (Vminus a : Fin Np → EuclideanSpace ℝ (Fin d)) :
    leapfrogHalfVelFromFull dt (leapfrogMidpointVel Vminus (leapfrogHalfVelStep dt Vminus a)) a =
      leapfrogHalfVelStep dt Vminus a := by
  ext s i
  simp only [leapfrogHalfVelFromFull_def, leapfrogMidpointVel_def, leapfrogHalfVelStep_def,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Second-order position expansion `X_s^{t+1} = X_s^t + Δt V_s^t + (Δt² / 2) a_s^t` from the
midpoint velocity rule. -/
theorem leapfrogPosStep_midpoint_eq {d Np : ℕ} (dt : ℝ)
    (X V a : Fin Np → EuclideanSpace ℝ (Fin d)) (s : Fin Np) :
    leapfrogPosStep dt X (leapfrogHalfVelFromFull dt V a) s =
      X s + dt • V s + (dt ^ 2 / 2) • a s := by
  ext i
  simp only [leapfrogPosStep_def, leapfrogHalfVelFromFull_def, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- Velocity update expressed in terms of `V^t`, `a^t`, and `a^{t+1}`:
`V_s^{t+1} = V_s^t + Δt a_s^t + (Δt / 2) (a_s^{t+1} - a_s^t)`. -/
theorem leapfrogFullVelStep_eq_add_diff {d Np : ℕ} (dt : ℝ)
    (V a₀ a₁ : Fin Np → EuclideanSpace ℝ (Fin d)) (s : Fin Np) :
    leapfrogFullVelStep dt (leapfrogHalfVelFromFull dt V a₀) a₁ s =
      V s + dt • a₀ s + (dt / 2) • (a₁ s - a₀ s) := by
  ext i
  simp only [leapfrogFullVelStep_def, leapfrogMidpointVel_def, leapfrogHalfVelStep_def,
    leapfrogHalfVelFromFull_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ### 2. Elementary Trigonometric Remainder Estimates -/

private lemma one_sub_cos_nonneg (δ : ℝ) : 0 ≤ 1 - Real.cos δ :=
  sub_nonneg.mpr (Real.cos_le_one δ)

private lemma one_sub_cos_le_half_sq (δ : ℝ) : 1 - Real.cos δ ≤ δ ^ 2 / 2 := by
  have hcos : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (δ / 2)
    have h2 := Real.sin_sq_add_cos_sq (δ / 2)
    rw [show 2 * (δ / 2) = δ by ring] at h1
    linarith
  have hsin : Real.sin (δ / 2) ^ 2 ≤ (δ / 2) ^ 2 := by
    have habs : |Real.sin (δ / 2)| ≤ |δ / 2| := Real.abs_sin_le_abs
    nlinarith [abs_nonneg (Real.sin (δ / 2)), abs_nonneg (δ / 2), sq_abs (Real.sin (δ / 2)),
      sq_abs (δ / 2)]
  linarith

private lemma abs_sub_sin_le_half_cube (δ : ℝ) : |δ - Real.sin δ| ≤ |δ| ^ 3 / 2 := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ x - Real.sin x ∧ x - Real.sin x ≤ x ^ 3 / 2 := by
    intro x hx
    refine ⟨sub_nonneg.mpr (Real.sin_le hx), ?_⟩
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · simp
    · have hgt := Real.sin_gt_sub_cube hxpos
      have hcube : 0 < x ^ 3 := pow_pos hxpos 3
      linarith
  rcases le_total 0 δ with hδ | hδ
  · obtain ⟨ha, hb⟩ := hnonneg δ hδ
    rw [abs_of_nonneg ha, abs_of_nonneg hδ]
    exact hb
  · obtain ⟨ha, hb⟩ := hnonneg (-δ) (neg_nonneg.mpr hδ)
    have heq : |δ - Real.sin δ| = |-δ - Real.sin (-δ)| := by
      rw [Real.sin_neg, show -δ - -Real.sin δ = -(δ - Real.sin δ) by ring, abs_neg]
    rw [heq, abs_of_nonneg ha, abs_of_nonpos hδ]
    exact hb

private lemma abs_cos_add_sub_linear_le (θ δ : ℝ) :
    |Real.cos (θ + δ) - (Real.cos θ - δ * Real.sin θ)| ≤ (1 + |δ|) * δ ^ 2 / 2 := by
  have hid : Real.cos (θ + δ) - (Real.cos θ - δ * Real.sin θ) =
      Real.sin θ * (δ - Real.sin δ) - Real.cos θ * (1 - Real.cos δ) := by
    rw [Real.cos_add]; ring
  rw [hid]
  calc
    |Real.sin θ * (δ - Real.sin δ) - Real.cos θ * (1 - Real.cos δ)|
      ≤ |Real.sin θ * (δ - Real.sin δ)| + |Real.cos θ * (1 - Real.cos δ)| := abs_sub _ _
    _ = |Real.sin θ| * |δ - Real.sin δ| + |Real.cos θ| * |1 - Real.cos δ| := by
      rw [abs_mul, abs_mul]
    _ ≤ 1 * (|δ| ^ 3 / 2) + 1 * (δ ^ 2 / 2) := by
      gcongr
      · exact Real.abs_sin_le_one θ
      · exact abs_sub_sin_le_half_cube δ
      · exact Real.abs_cos_le_one θ
      · rw [abs_of_nonneg (one_sub_cos_nonneg δ)]
        exact one_sub_cos_le_half_sq δ
    _ = (1 + |δ|) * δ ^ 2 / 2 := by
      have hcube : |δ| ^ 3 = |δ| * δ ^ 2 := by
        calc
          |δ| ^ 3 = |δ| * |δ| ^ 2 := by ring
          _ = |δ| * δ ^ 2 := by rw [sq_abs]
      linarith

private lemma abs_sin_add_sub_le (θ δ : ℝ) : |Real.sin (θ + δ) - Real.sin θ| ≤ |δ| := by
  have hid : Real.sin (θ + δ) - Real.sin θ =
      2 * Real.sin (δ / 2) * Real.cos (θ + δ / 2) := by
    have h1 := Real.sin_add (θ + δ / 2) (δ / 2)
    have h2 := Real.sin_sub (θ + δ / 2) (δ / 2)
    rw [show θ + δ / 2 + δ / 2 = θ + δ by ring] at h1
    rw [show θ + δ / 2 - δ / 2 = θ by ring] at h2
    linarith
  rw [hid, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    2 * |Real.sin (δ / 2)| * |Real.cos (θ + δ / 2)|
      ≤ 2 * |δ / 2| * |Real.cos (θ + δ / 2)| := by
        have h1 : |Real.sin (δ / 2)| ≤ |δ / 2| := Real.abs_sin_le_abs
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (abs_nonneg _)
    _ ≤ 2 * |δ / 2| * 1 := by
        gcongr
        exact Real.abs_cos_le_one (θ + δ / 2)
    _ = |δ| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring

/-! ### 3. Second-Order Potential, Kinetic, and Total Energy Bounds -/

private lemma norm_sq_particleStructureFactor_eq_sum_cos {d Np : ℕ}
    (Y : Fin Np → EuclideanSpace ℝ (Fin d)) (k : EuclideanSpace ℝ (Fin d)) :
    ‖particleStructureFactor Y k‖ ^ 2 =
      ∑ s : Fin Np, ∑ j : Fin Np, Real.cos ⟪k, Y s - Y j⟫_ℝ := by
  have hnorm : (‖particleStructureFactor Y k‖ ^ 2 : ℝ) =
      (starRingEnd ℂ (particleStructureFactor Y k) * particleStructureFactor Y k).re := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hnorm, particleStructureFactor_def, map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, Complex.re_sum, ← Complex.exp_conj]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : starRingEnd ℂ (-Complex.I * (⟪Y s, k⟫_ℝ : ℂ)) + (-Complex.I * (⟪Y j, k⟫_ℝ : ℂ)) =
      (⟪k, Y s - Y j⟫_ℝ : ℂ) * Complex.I := by
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    rw [inner_sub_right, real_inner_comm (Y s) k, real_inner_comm (Y j) k]; push_cast; ring
  rw [← Complex.exp_add, hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero]

private lemma pifPotentialEnergy_eq_sum_cos {d Np : ℕ} (q : ℝ)
    (K : Finset (EuclideanSpace ℝ (Fin d))) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (SHat : EuclideanSpace ℝ (Fin d) → ℂ) (Y : Fin Np → EuclideanSpace ℝ (Fin d)) :
    pifPotentialEnergy q K G SHat Y =
      (q ^ 2 / 2) * ∑ k ∈ K, G k * ‖SHat k‖ ^ 2 *
        ∑ s : Fin Np, ∑ j : Fin Np, Real.cos ⟪k, Y s - Y j⟫_ℝ := by
  rw [pifPotentialEnergy_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [norm_sq_particleStructureFactor_eq_sum_cos]

private lemma firstOrder_potential_work_eq {d Np : ℕ} {q m : ℝ} (hm : m ≠ 0)
    (K : Finset (EuclideanSpace ℝ (Fin d))) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (SHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (X V : Fin Np → EuclideanSpace ℝ (Fin d)) (dt : ℝ) :
    (q ^ 2 / 2) * ∑ k ∈ K, G k * ‖SHat k‖ ^ 2 *
        ∑ s : Fin Np, ∑ j : Fin Np, (-dt * ⟪k, V s - V j⟫_ℝ * Real.sin ⟪k, X s - X j⟫_ℝ) =
      -dt * ∑ s : Fin Np, ⟪V s, m • pifElecAccel q m K G SHat X s⟫_ℝ := by
  have hdouble : ∀ k : EuclideanSpace ℝ (Fin d),
      (∑ s : Fin Np, ∑ j : Fin Np, (-dt * ⟪k, V s - V j⟫_ℝ * Real.sin ⟪k, X s - X j⟫_ℝ)) =
        -2 * dt * ∑ s : Fin Np, (∑ j : Fin Np, Real.sin ⟪k, X s - X j⟫_ℝ) * ⟪V s, k⟫_ℝ := fun k ↦ by
    have hsplit : (∑ s : Fin Np, ∑ j : Fin Np,
          (-dt * ⟪k, V s - V j⟫_ℝ * Real.sin ⟪k, X s - X j⟫_ℝ)) =
        -(dt * ∑ s : Fin Np, ∑ j : Fin Np, Real.sin ⟪k, X s - X j⟫_ℝ * ⟪k, V s⟫_ℝ) +
          dt * ∑ s : Fin Np, ∑ j : Fin Np, Real.sin ⟪k, X s - X j⟫_ℝ * ⟪k, V j⟫_ℝ := by
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sub_right k (V s) (V j)]; ring
    have hswap : (∑ s : Fin Np, ∑ j : Fin Np, Real.sin ⟪k, X s - X j⟫_ℝ * ⟪k, V j⟫_ℝ) =
        -(∑ s : Fin Np, ∑ j : Fin Np, Real.sin ⟪k, X s - X j⟫_ℝ * ⟪k, V s⟫_ℝ) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show X j - X s = -(X s - X j) by abel, inner_neg_right, Real.sin_neg]; ring
    rw [hsplit, hswap]
    have hfact : (∑ s : Fin Np, ∑ j : Fin Np, Real.sin ⟪k, X s - X j⟫_ℝ * ⟪k, V s⟫_ℝ) =
        ∑ s : Fin Np, (∑ j : Fin Np, Real.sin ⟪k, X s - X j⟫_ℝ) * ⟪V s, k⟫_ℝ :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm k (V s)]
    rw [hfact]; ring
  simp_rw [hdouble]
  have hforce : ∀ s : Fin Np, m • pifElecAccel q m K G SHat X s =
      (q ^ 2) • ∑ k ∈ K,
        (G k * ‖SHat k‖ ^ 2 * ∑ j : Fin Np, Real.sin ⟪k, X s - X j⟫_ℝ) • k := fun s ↦ by
    rw [pifElecAccel_def, smul_smul, mul_div_cancel₀ _ hm]
  simp only [hforce, inner_smul_right, inner_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [← Finset.mul_sum]; ring

/-- Explicit second-order potential energy expansion along one leapfrog step
`X' = (pifLeapfrogStep q m dt K G SHat X V).1`:
`|U_E(X') - (U_E(X) - Δt ∑_s ⟨V_s, m a_s⟩)| ≤ C_E * Δt²` for `|Δt| ≤ 1`. -/
theorem pifPotentialEnergy_leapfrog_secondOrder {d Np : ℕ} {q m : ℝ} (hm : m ≠ 0)
    (K : Finset (EuclideanSpace ℝ (Fin d))) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (SHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (X V : Fin Np → EuclideanSpace ℝ (Fin d)) :
    ∃ C_E : ℝ, 0 ≤ C_E ∧ ∀ dt : ℝ, |dt| ≤ 1 →
      |pifPotentialEnergy q K G SHat (pifLeapfrogStep q m dt K G SHat X V).1 -
        (pifPotentialEnergy q K G SHat X -
          dt * ∑ s : Fin Np, ⟪V s, m • pifElecAccel q m K G SHat X s⟫_ℝ)| ≤ C_E * dt ^ 2 := by
  let a₀ := pifElecAccel q m K G SHat X
  let M_V : ℝ := ∑ s : Fin Np, ‖V s‖
  let M_a : ℝ := ∑ s : Fin Np, ‖a₀ s‖
  let B_pair : ℝ := 2 * M_V + M_a
  let C_E : ℝ := (q ^ 2 / 2) * ∑ k ∈ K, |G k| * ‖SHat k‖ ^ 2 *
    ((Np : ℝ) ^ 2 * ((1 + ‖k‖ * B_pair) * (‖k‖ * B_pair) ^ 2 / 2 + ‖k‖ * M_a / 2))
  refine ⟨C_E, ?_, fun dt hdt ↦ ?_⟩
  · refine mul_nonneg (div_nonneg (sq_nonneg q) (by norm_num)) (Finset.sum_nonneg fun k _ ↦ ?_)
    refine mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) ?_
    positivity
  · have hdt_sq : dt ^ 2 ≤ |dt| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg dt]
    have hX₁ : ∀ s : Fin Np,
        (pifLeapfrogStep q m dt K G SHat X V).1 s = X s + dt • V s + (dt ^ 2 / 2) • a₀ s :=
      fun s ↦ leapfrogPosStep_midpoint_eq dt X V a₀ s
    have hwork := @firstOrder_potential_work_eq d Np q m hm K G SHat X V dt
    rw [pifPotentialEnergy_eq_sum_cos, pifPotentialEnergy_eq_sum_cos]
    have hcombine :
        (q ^ 2 / 2) * ∑ k ∈ K, G k * ‖SHat k‖ ^ 2 *
            ∑ s : Fin Np, ∑ j : Fin Np,
              Real.cos ⟪k, (pifLeapfrogStep q m dt K G SHat X V).1 s -
                (pifLeapfrogStep q m dt K G SHat X V).1 j⟫_ℝ -
          ((q ^ 2 / 2) * ∑ k ∈ K, G k * ‖SHat k‖ ^ 2 *
            ∑ s : Fin Np, ∑ j : Fin Np, Real.cos ⟪k, X s - X j⟫_ℝ -
          dt * ∑ s : Fin Np, ⟪V s, m • a₀ s⟫_ℝ) =
        (q ^ 2 / 2) * ∑ k ∈ K, G k * ‖SHat k‖ ^ 2 *
          ∑ s : Fin Np, ∑ j : Fin Np,
            (Real.cos ⟪k, (pifLeapfrogStep q m dt K G SHat X V).1 s -
                (pifLeapfrogStep q m dt K G SHat X V).1 j⟫_ℝ -
              (Real.cos ⟪k, X s - X j⟫_ℝ - dt * ⟪k, V s - V j⟫_ℝ * Real.sin ⟪k, X s - X j⟫_ℝ)) := by
      have hwork' :
          -dt * ∑ s : Fin Np, ⟪V s, m • a₀ s⟫_ℝ =
            (q ^ 2 / 2) * ∑ k ∈ K, G k * ‖SHat k‖ ^ 2 *
              ∑ s : Fin Np, ∑ j : Fin Np, (-dt * ⟪k, V s - V j⟫_ℝ * Real.sin ⟪k, X s - X j⟫_ℝ) :=
        hwork.symm
      calc
        (q ^ 2 / 2) * ∑ k ∈ K, G k * ‖SHat k‖ ^ 2 *
              ∑ s : Fin Np, ∑ j : Fin Np,
                Real.cos ⟪k, (pifLeapfrogStep q m dt K G SHat X V).1 s -
                  (pifLeapfrogStep q m dt K G SHat X V).1 j⟫_ℝ -
            ((q ^ 2 / 2) * ∑ k ∈ K, G k * ‖SHat k‖ ^ 2 *
              ∑ s : Fin Np, ∑ j : Fin Np, Real.cos ⟪k, X s - X j⟫_ℝ -
            dt * ∑ s : Fin Np, ⟪V s, m • a₀ s⟫_ℝ)
          = (q ^ 2 / 2) * ∑ k ∈ K, G k * ‖SHat k‖ ^ 2 *
                ∑ s : Fin Np, ∑ j : Fin Np,
                  Real.cos ⟪k, (pifLeapfrogStep q m dt K G SHat X V).1 s -
                    (pifLeapfrogStep q m dt K G SHat X V).1 j⟫_ℝ -
              ((q ^ 2 / 2) * ∑ k ∈ K, G k * ‖SHat k‖ ^ 2 *
                ∑ s : Fin Np, ∑ j : Fin Np, Real.cos ⟪k, X s - X j⟫_ℝ +
              (-dt * ∑ s : Fin Np, ⟪V s, m • a₀ s⟫_ℝ)) := by ring
        _ = (q ^ 2 / 2) * ∑ k ∈ K, G k * ‖SHat k‖ ^ 2 *
                ∑ s : Fin Np, ∑ j : Fin Np,
                  Real.cos ⟪k, (pifLeapfrogStep q m dt K G SHat X V).1 s -
                    (pifLeapfrogStep q m dt K G SHat X V).1 j⟫_ℝ -
              ((q ^ 2 / 2) * ∑ k ∈ K, G k * ‖SHat k‖ ^ 2 *
                ∑ s : Fin Np, ∑ j : Fin Np, Real.cos ⟪k, X s - X j⟫_ℝ +
              (q ^ 2 / 2) * ∑ k ∈ K, G k * ‖SHat k‖ ^ 2 *
                ∑ s : Fin Np, ∑ j : Fin Np,
                  (-dt * ⟪k, V s - V j⟫_ℝ * Real.sin ⟪k, X s - X j⟫_ℝ)) := by rw [hwork']
        _ = (q ^ 2 / 2) * ∑ k ∈ K, G k * ‖SHat k‖ ^ 2 *
              ∑ s : Fin Np, ∑ j : Fin Np,
                (Real.cos ⟪k, (pifLeapfrogStep q m dt K G SHat X V).1 s -
                    (pifLeapfrogStep q m dt K G SHat X V).1 j⟫_ℝ -
                  (Real.cos ⟪k, X s - X j⟫_ℝ -
                    dt * ⟪k, V s - V j⟫_ℝ * Real.sin ⟪k, X s - X j⟫_ℝ)) := by
            simp only [← mul_add, ← Finset.sum_add_distrib, ← mul_sub, ← Finset.sum_sub_distrib]
            refine congrArg ((q ^ 2 / 2) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
            refine congrArg (G k * ‖SHat k‖ ^ 2 * ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp [C_E]
    rw [hcombine, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg q) (by norm_num)),
      mul_assoc (q ^ 2 / 2), Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sq_nonneg q) (by norm_num))
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖SHat k‖),
      show |G k| * ‖SHat k‖ ^ 2 * (↑Np ^ 2 * ((1 + ‖k‖ * B_pair) * (‖k‖ * B_pair) ^ 2 / 2 +
        ‖k‖ * M_a / 2)) * dt ^ 2 = (|G k| * ‖SHat k‖ ^ 2) *
          (↑Np ^ 2 * ((1 + ‖k‖ * B_pair) * (‖k‖ * B_pair) ^ 2 / 2 + ‖k‖ * M_a / 2) * dt ^ 2)
        by ring]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg (G k)) (sq_nonneg ‖SHat k‖))
    have hpair_bound : ∀ s j : Fin Np,
        |Real.cos ⟪k, (pifLeapfrogStep q m dt K G SHat X V).1 s -
              (pifLeapfrogStep q m dt K G SHat X V).1 j⟫_ℝ -
            (Real.cos ⟪k, X s - X j⟫_ℝ - dt * ⟪k, V s - V j⟫_ℝ * Real.sin ⟪k, X s - X j⟫_ℝ)| ≤
          ((1 + ‖k‖ * B_pair) * (‖k‖ * B_pair) ^ 2 / 2 + ‖k‖ * M_a / 2) * dt ^ 2 := by
      intro s j
      let θ : ℝ := ⟪k, X s - X j⟫_ℝ
      let δ : ℝ := dt * ⟪k, V s - V j⟫_ℝ + (dt ^ 2 / 2) * ⟪k, a₀ s - a₀ j⟫_ℝ
      have harg : ⟪k, (pifLeapfrogStep q m dt K G SHat X V).1 s -
            (pifLeapfrogStep q m dt K G SHat X V).1 j⟫_ℝ = θ + δ := by
        rw [hX₁ s, hX₁ j]
        have hvec : (X s + dt • V s + (dt ^ 2 / 2) • a₀ s) -
              (X j + dt • V j + (dt ^ 2 / 2) • a₀ j) =
            (X s - X j) + dt • (V s - V j) + (dt ^ 2 / 2) • (a₀ s - a₀ j) := by
          module
        rw [hvec, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]; ring
      have hV_norm : ‖V s - V j‖ ≤ 2 * M_V := by
        calc
          ‖V s - V j‖ ≤ ‖V s‖ + ‖V j‖ := norm_sub_le _ _
          _ ≤ M_V + M_V := add_le_add
              (Finset.single_le_sum (fun u _ ↦ norm_nonneg (V u)) (Finset.mem_univ s))
              (Finset.single_le_sum (fun u _ ↦ norm_nonneg (V u)) (Finset.mem_univ j))
          _ = 2 * M_V := by ring
      have ha_norm : ‖a₀ s - a₀ j‖ ≤ M_a := by
        rcases eq_or_ne s j with rfl | hsj
        · simp only [sub_self, norm_zero]; exact Finset.sum_nonneg fun u _ ↦ norm_nonneg _
        · calc
            ‖a₀ s - a₀ j‖ ≤ ‖a₀ s‖ + ‖a₀ j‖ := norm_sub_le _ _
            _ ≤ M_a := by
              have hsub : ({s, j} : Finset (Fin Np)) ⊆ Finset.univ := Finset.subset_univ _
              have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun u _ _ ↦ norm_nonneg (a₀ u))
              rwa [Finset.sum_pair hsj] at hsum
      have hδ_le : |δ| ≤ ‖k‖ * B_pair * |dt| := by
        have hMa : 0 ≤ M_a := Finset.sum_nonneg fun u _ ↦ norm_nonneg _
        calc
          |δ| ≤ |dt * ⟪k, V s - V j⟫_ℝ| + |(dt ^ 2 / 2) * ⟪k, a₀ s - a₀ j⟫_ℝ| := abs_add_le _ _
          _ = |dt| * |⟪k, V s - V j⟫_ℝ| + (dt ^ 2 / 2) * |⟪k, a₀ s - a₀ j⟫_ℝ| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg dt) (by norm_num))]
          _ ≤ |dt| * (‖k‖ * ‖V s - V j‖) + (dt ^ 2 / 2) * (‖k‖ * ‖a₀ s - a₀ j‖) := by
            gcongr
            · exact abs_real_inner_le_norm k (V s - V j)
            · exact abs_real_inner_le_norm k (a₀ s - a₀ j)
          _ ≤ |dt| * (‖k‖ * (2 * M_V)) + (|dt| / 2) * (‖k‖ * M_a) := by
            gcongr
          _ ≤ |dt| * (‖k‖ * (2 * M_V)) + |dt| * (‖k‖ * M_a) := by
            have hhalf : (|dt| / 2) * (‖k‖ * M_a) ≤ |dt| * (‖k‖ * M_a) :=
              mul_le_mul_of_nonneg_right (by linarith [abs_nonneg dt])
                (mul_nonneg (norm_nonneg k) hMa)
            linarith
          _ = ‖k‖ * B_pair * |dt| := by dsimp [B_pair]; ring
      have hδ_le_B : |δ| ≤ ‖k‖ * B_pair := by
        have hB : 0 ≤ B_pair := by
          have hMV : 0 ≤ M_V := Finset.sum_nonneg fun u _ ↦ norm_nonneg _
          have hMa : 0 ≤ M_a := Finset.sum_nonneg fun u _ ↦ norm_nonneg _
          dsimp [B_pair]; linarith
        exact hδ_le.trans (mul_le_of_le_one_right (mul_nonneg (norm_nonneg k) hB) hdt)
      have hδ_sq_le : δ ^ 2 ≤ (‖k‖ * B_pair) ^ 2 * dt ^ 2 := by
        calc
          δ ^ 2 = |δ| ^ 2 := (sq_abs δ).symm
          _ ≤ (‖k‖ * B_pair * |dt|) ^ 2 := pow_le_pow_left₀ (abs_nonneg δ) hδ_le 2
          _ = (‖k‖ * B_pair) ^ 2 * dt ^ 2 := by rw [mul_pow, sq_abs]
      have hquad : |(dt ^ 2 / 2) * ⟪k, a₀ s - a₀ j⟫_ℝ * Real.sin θ| ≤ ‖k‖ * M_a / 2 * dt ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg dt) (by norm_num))]
        calc
          (dt ^ 2 / 2) * |⟪k, a₀ s - a₀ j⟫_ℝ| * |Real.sin θ|
            ≤ (dt ^ 2 / 2) * (‖k‖ * ‖a₀ s - a₀ j‖) * 1 := by
              gcongr
              · exact abs_real_inner_le_norm k (a₀ s - a₀ j)
              · exact Real.abs_sin_le_one θ
          _ ≤ (dt ^ 2 / 2) * (‖k‖ * M_a) * 1 := by gcongr
          _ = ‖k‖ * M_a / 2 * dt ^ 2 := by ring
      rw [harg]
      have hsplit2 : Real.cos (θ + δ) - (Real.cos θ - dt * ⟪k, V s - V j⟫_ℝ * Real.sin θ) =
          (Real.cos (θ + δ) - (Real.cos θ - δ * Real.sin θ)) -
            (dt ^ 2 / 2) * ⟪k, a₀ s - a₀ j⟫_ℝ * Real.sin θ := by
        dsimp [δ]; ring
      rw [hsplit2]
      calc
        |(Real.cos (θ + δ) - (Real.cos θ - δ * Real.sin θ)) -
            (dt ^ 2 / 2) * ⟪k, a₀ s - a₀ j⟫_ℝ * Real.sin θ|
          ≤ |Real.cos (θ + δ) - (Real.cos θ - δ * Real.sin θ)| +
              |(dt ^ 2 / 2) * ⟪k, a₀ s - a₀ j⟫_ℝ * Real.sin θ| := abs_sub _ _
        _ ≤ (1 + |δ|) * δ ^ 2 / 2 + ‖k‖ * M_a / 2 * dt ^ 2 :=
            add_le_add (abs_cos_add_sub_linear_le θ δ) hquad
        _ ≤ (1 + ‖k‖ * B_pair) * ((‖k‖ * B_pair) ^ 2 * dt ^ 2) / 2 + ‖k‖ * M_a / 2 * dt ^ 2 := by
            gcongr
        _ = ((1 + ‖k‖ * B_pair) * (‖k‖ * B_pair) ^ 2 / 2 + ‖k‖ * M_a / 2) * dt ^ 2 := by ring
    calc
      |∑ s : Fin Np, ∑ j : Fin Np,
          (Real.cos ⟪k, (pifLeapfrogStep q m dt K G SHat X V).1 s -
              (pifLeapfrogStep q m dt K G SHat X V).1 j⟫_ℝ -
            (Real.cos ⟪k, X s - X j⟫_ℝ - dt * ⟪k, V s - V j⟫_ℝ * Real.sin ⟪k, X s - X j⟫_ℝ))|
        ≤ ∑ s : Fin Np, ∑ j : Fin Np,
            |Real.cos ⟪k, (pifLeapfrogStep q m dt K G SHat X V).1 s -
                (pifLeapfrogStep q m dt K G SHat X V).1 j⟫_ℝ -
              (Real.cos ⟪k, X s - X j⟫_ℝ - dt * ⟪k, V s - V j⟫_ℝ * Real.sin ⟪k, X s - X j⟫_ℝ)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun s _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _s : Fin Np, ∑ _j : Fin Np,
            (((1 + ‖k‖ * B_pair) * (‖k‖ * B_pair) ^ 2 / 2 + ‖k‖ * M_a / 2) * dt ^ 2) :=
          Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun j _ ↦ hpair_bound s j
      _ = (Np : ℝ) ^ 2 * ((1 + ‖k‖ * B_pair) * (‖k‖ * B_pair) ^ 2 / 2 +
            ‖k‖ * M_a / 2) * dt ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- Asymptotic `O(Δt²)` potential energy expansion as `Δt → 0` (Eq. (88) `\label{eq:pe_final}`). -/
theorem pifPotentialEnergy_leapfrog_isBigO {d Np : ℕ} {q m : ℝ} (hm : m ≠ 0)
    (K : Finset (EuclideanSpace ℝ (Fin d))) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (SHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (X V : Fin Np → EuclideanSpace ℝ (Fin d)) :
    (fun dt : ℝ ↦ pifPotentialEnergy q K G SHat (pifLeapfrogStep q m dt K G SHat X V).1 -
      (pifPotentialEnergy q K G SHat X -
        dt * ∑ s : Fin Np, ⟪V s, m • pifElecAccel q m K G SHat X s⟫_ℝ)) =O[𝓝 0]
      (fun dt : ℝ ↦ dt ^ 2) := by
  obtain ⟨C_E, hC_nonneg, hC⟩ := pifPotentialEnergy_leapfrog_secondOrder hm K G SHat X V
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_E, Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) fun dt hdt ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hdt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg dt)]
  exact hC dt hdt.le

/-- First-order Lipschitz change of the PIF electrostatic acceleration across one leapfrog step:
`‖a_s^{t+1} - a_s^t‖ ≤ C_a * |Δt|` for `|Δt| ≤ 1`. -/
theorem norm_pifElecAccel_leapfrog_sub_le {d Np : ℕ} (q m : ℝ)
    (K : Finset (EuclideanSpace ℝ (Fin d))) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (SHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (X V : Fin Np → EuclideanSpace ℝ (Fin d)) :
    ∃ C_a : ℝ, 0 ≤ C_a ∧ ∀ (dt : ℝ) (s : Fin Np), |dt| ≤ 1 →
      ‖pifElecAccel q m K G SHat (pifLeapfrogStep q m dt K G SHat X V).1 s -
        pifElecAccel q m K G SHat X s‖ ≤ C_a * |dt| := by
  let a₀ := pifElecAccel q m K G SHat X
  let M_V : ℝ := ∑ s : Fin Np, ‖V s‖
  let M_a : ℝ := ∑ s : Fin Np, ‖a₀ s‖
  let B_pair : ℝ := 2 * M_V + M_a
  let C_a : ℝ := |q ^ 2 / m| * ∑ k ∈ K, |G k| * ‖SHat k‖ ^ 2 * ((Np : ℝ) * (‖k‖ * B_pair)) * ‖k‖
  refine ⟨C_a, ?_, fun dt s hdt ↦ ?_⟩
  · refine mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun k _ ↦ ?_)
    positivity
  · have hdt_sq : dt ^ 2 ≤ |dt| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg dt]
    have hX₁ : ∀ u : Fin Np,
        (pifLeapfrogStep q m dt K G SHat X V).1 u = X u + dt • V u + (dt ^ 2 / 2) • a₀ u :=
      fun u ↦ leapfrogPosStep_midpoint_eq dt X V a₀ u
    have hdiff : pifElecAccel q m K G SHat (pifLeapfrogStep q m dt K G SHat X V).1 s - a₀ s =
        (q ^ 2 / m) • ∑ k ∈ K, (G k * ‖SHat k‖ ^ 2 *
          ∑ j : Fin Np, (Real.sin ⟪k, (pifLeapfrogStep q m dt K G SHat X V).1 s -
              (pifLeapfrogStep q m dt K G SHat X V).1 j⟫_ℝ -
            Real.sin ⟪k, X s - X j⟫_ℝ)) • k := by
      dsimp [a₀]
      simp only [pifElecAccel_def, ← smul_sub, ← Finset.sum_sub_distrib, ← sub_smul, ← mul_sub]
    dsimp [C_a]
    rw [hdiff, norm_smul, Real.norm_eq_abs, mul_assoc |q ^ 2 / m|, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖SHat k‖),
      show |G k| * ‖SHat k‖ ^ 2 * (↑Np * (‖k‖ * B_pair)) * ‖k‖ * |dt| =
        (|G k| * ‖SHat k‖ ^ 2) * ((↑Np * (‖k‖ * B_pair) * |dt|) * ‖k‖) by ring,
      show |G k| * ‖SHat k‖ ^ 2 * |∑ j, (Real.sin ⟪k,
        (pifLeapfrogStep q m dt K G SHat X V).1 s - (pifLeapfrogStep q m dt K G SHat X V).1 j⟫_ℝ -
          Real.sin ⟪k, X s - X j⟫_ℝ)| * ‖k‖ = (|G k| * ‖SHat k‖ ^ 2) *
        (|∑ j, (Real.sin ⟪k, (pifLeapfrogStep q m dt K G SHat X V).1 s -
          (pifLeapfrogStep q m dt K G SHat X V).1 j⟫_ℝ - Real.sin ⟪k, X s - X j⟫_ℝ)| * ‖k‖)
        by ring]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg (G k)) (sq_nonneg ‖SHat k‖))
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg k)
    have hsin_bound : ∀ j : Fin Np,
        |Real.sin ⟪k, (pifLeapfrogStep q m dt K G SHat X V).1 s -
              (pifLeapfrogStep q m dt K G SHat X V).1 j⟫_ℝ -
            Real.sin ⟪k, X s - X j⟫_ℝ| ≤ ‖k‖ * B_pair * |dt| := by
      intro j
      let θ : ℝ := ⟪k, X s - X j⟫_ℝ
      let δ : ℝ := dt * ⟪k, V s - V j⟫_ℝ + (dt ^ 2 / 2) * ⟪k, a₀ s - a₀ j⟫_ℝ
      have harg : ⟪k, (pifLeapfrogStep q m dt K G SHat X V).1 s -
            (pifLeapfrogStep q m dt K G SHat X V).1 j⟫_ℝ = θ + δ := by
        rw [hX₁ s, hX₁ j]
        have hvec : (X s + dt • V s + (dt ^ 2 / 2) • a₀ s) -
              (X j + dt • V j + (dt ^ 2 / 2) • a₀ j) =
            (X s - X j) + dt • (V s - V j) + (dt ^ 2 / 2) • (a₀ s - a₀ j) := by
          module
        rw [hvec, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]; ring
      have hV_norm : ‖V s - V j‖ ≤ 2 * M_V := by
        calc
          ‖V s - V j‖ ≤ ‖V s‖ + ‖V j‖ := norm_sub_le _ _
          _ ≤ M_V + M_V := add_le_add
              (Finset.single_le_sum (fun u _ ↦ norm_nonneg (V u)) (Finset.mem_univ s))
              (Finset.single_le_sum (fun u _ ↦ norm_nonneg (V u)) (Finset.mem_univ j))
          _ = 2 * M_V := by ring
      have ha_norm : ‖a₀ s - a₀ j‖ ≤ M_a := by
        rcases eq_or_ne s j with rfl | hsj
        · simp only [sub_self, norm_zero]; exact Finset.sum_nonneg fun u _ ↦ norm_nonneg _
        · calc
            ‖a₀ s - a₀ j‖ ≤ ‖a₀ s‖ + ‖a₀ j‖ := norm_sub_le _ _
            _ ≤ M_a := by
              have hsub : ({s, j} : Finset (Fin Np)) ⊆ Finset.univ := Finset.subset_univ _
              have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun u _ _ ↦ norm_nonneg (a₀ u))
              rwa [Finset.sum_pair hsj] at hsum
      rw [harg]
      refine (abs_sin_add_sub_le θ δ).trans ?_
      have hMa : 0 ≤ M_a := Finset.sum_nonneg fun u _ ↦ norm_nonneg _
      calc
        |δ| ≤ |dt * ⟪k, V s - V j⟫_ℝ| + |(dt ^ 2 / 2) * ⟪k, a₀ s - a₀ j⟫_ℝ| := abs_add_le _ _
        _ = |dt| * |⟪k, V s - V j⟫_ℝ| + (dt ^ 2 / 2) * |⟪k, a₀ s - a₀ j⟫_ℝ| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg dt) (by norm_num))]
        _ ≤ |dt| * (‖k‖ * ‖V s - V j‖) + (dt ^ 2 / 2) * (‖k‖ * ‖a₀ s - a₀ j‖) := by
          gcongr
          · exact abs_real_inner_le_norm k (V s - V j)
          · exact abs_real_inner_le_norm k (a₀ s - a₀ j)
        _ ≤ |dt| * (‖k‖ * (2 * M_V)) + (|dt| / 2) * (‖k‖ * M_a) := by gcongr
        _ ≤ |dt| * (‖k‖ * (2 * M_V)) + |dt| * (‖k‖ * M_a) := by
          have hhalf : (|dt| / 2) * (‖k‖ * M_a) ≤ |dt| * (‖k‖ * M_a) :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg dt])
              (mul_nonneg (norm_nonneg k) hMa)
          linarith
        _ = ‖k‖ * B_pair * |dt| := by dsimp [B_pair]; ring
    calc
      |∑ j : Fin Np, (Real.sin ⟪k, (pifLeapfrogStep q m dt K G SHat X V).1 s -
              (pifLeapfrogStep q m dt K G SHat X V).1 j⟫_ℝ -
            Real.sin ⟪k, X s - X j⟫_ℝ)|
        ≤ ∑ j : Fin Np, |Real.sin ⟪k, (pifLeapfrogStep q m dt K G SHat X V).1 s -
              (pifLeapfrogStep q m dt K G SHat X V).1 j⟫_ℝ -
            Real.sin ⟪k, X s - X j⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin Np, (‖k‖ * B_pair * |dt|) := Finset.sum_le_sum fun j _ ↦ hsin_bound j
      _ = (Np : ℝ) * (‖k‖ * B_pair) * |dt| := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- Explicit second-order kinetic energy expansion along one leapfrog step
`V' = (pifLeapfrogStep q m dt K G SHat X V).2`:
`|U_K(V') - (U_K(V) + Δt ∑_s ⟨V_s, m a_s⟩)| ≤ C_K * Δt²` for `|Δt| ≤ 1`. -/
theorem pifKineticEnergy_leapfrog_secondOrder {d Np : ℕ} (q m : ℝ)
    (K : Finset (EuclideanSpace ℝ (Fin d))) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (SHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (X V : Fin Np → EuclideanSpace ℝ (Fin d)) :
    ∃ C_K : ℝ, 0 ≤ C_K ∧ ∀ dt : ℝ, |dt| ≤ 1 →
      |pifKineticEnergy m (pifLeapfrogStep q m dt K G SHat X V).2 -
        (pifKineticEnergy m V +
          dt * ∑ s : Fin Np, ⟪V s, m • pifElecAccel q m K G SHat X s⟫_ℝ)| ≤ C_K * dt ^ 2 := by
  obtain ⟨C_a, hCa_nonneg, hCa⟩ := norm_pifElecAccel_leapfrog_sub_le q m K G SHat X V
  let a₀ := pifElecAccel q m K G SHat X
  let C_K : ℝ := (|m| / 2) * ∑ s : Fin Np,
    (‖a₀ s‖ ^ 2 + (‖V s‖ + ‖a₀ s‖) * C_a + (C_a / 2) ^ 2)
  refine ⟨C_K, ?_, fun dt hdt ↦ ?_⟩
  · refine mul_nonneg (div_nonneg (abs_nonneg m) (by norm_num)) (Finset.sum_nonneg fun s _ ↦ ?_)
    positivity
  · have hdt_sq : dt ^ 2 ≤ |dt| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg dt]
    have hV₁ : ∀ s : Fin Np,
        (pifLeapfrogStep q m dt K G SHat X V).2 s =
          V s + dt • a₀ s + (dt / 2) •
            (pifElecAccel q m K G SHat (pifLeapfrogStep q m dt K G SHat X V).1 s - a₀ s) :=
      fun s ↦ leapfrogFullVelStep_eq_add_diff dt V a₀ _ s
    rw [pifKineticEnergy_def, pifKineticEnergy_def]
    have hcombine :
        (m / 2) * ∑ s : Fin Np, ‖(pifLeapfrogStep q m dt K G SHat X V).2 s‖ ^ 2 -
          ((m / 2) * ∑ s : Fin Np, ‖V s‖ ^ 2 +
            dt * ∑ s : Fin Np, ⟪V s, m • a₀ s⟫_ℝ) =
        (m / 2) * ∑ s : Fin Np,
          (‖(pifLeapfrogStep q m dt K G SHat X V).2 s‖ ^ 2 -
            (‖V s‖ ^ 2 + 2 * dt * ⟪V s, a₀ s⟫_ℝ)) := by
      simp only [inner_smul_right, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    dsimp [C_K]
    rw [hcombine, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_assoc (|m| / 2), Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_))
      (div_nonneg (abs_nonneg m) (by norm_num))
    let r : EuclideanSpace ℝ (Fin d) :=
      (dt / 2) • (pifElecAccel q m K G SHat (pifLeapfrogStep q m dt K G SHat X V).1 s - a₀ s)
    have hr_norm : ‖r‖ ≤ (C_a / 2) * dt ^ 2 := by
      dsimp [r]
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc
        (|dt| / 2) * ‖pifElecAccel q m K G SHat (pifLeapfrogStep q m dt K G SHat X V).1 s - a₀ s‖
          ≤ (|dt| / 2) * (C_a * |dt|) := by gcongr; exact hCa dt s hdt
        _ = (C_a / 2) * |dt| ^ 2 := by ring
        _ = (C_a / 2) * dt ^ 2 := by rw [sq_abs]
    have hnorm_expand :
        ‖(pifLeapfrogStep q m dt K G SHat X V).2 s‖ ^ 2 - (‖V s‖ ^ 2 + 2 * dt * ⟪V s, a₀ s⟫_ℝ) =
          dt ^ 2 * ‖a₀ s‖ ^ 2 + 2 * ⟪V s + dt • a₀ s, r⟫_ℝ + ‖r‖ ^ 2 := by
      have hsq1 : ‖(V s + dt • a₀ s) + r‖ ^ 2 =
          ‖V s + dt • a₀ s‖ ^ 2 + 2 * ⟪V s + dt • a₀ s, r⟫_ℝ + ‖r‖ ^ 2 :=
        norm_add_sq_real (V s + dt • a₀ s) r
      have hsq2 : ‖V s + dt • a₀ s‖ ^ 2 =
          ‖V s‖ ^ 2 + 2 * ⟪V s, dt • a₀ s⟫_ℝ + ‖dt • a₀ s‖ ^ 2 :=
        norm_add_sq_real (V s) (dt • a₀ s)
      rw [hV₁ s, show V s + dt • a₀ s + (dt / 2) •
            (pifElecAccel q m K G SHat (pifLeapfrogStep q m dt K G SHat X V).1 s - a₀ s) =
          (V s + dt • a₀ s) + r by rfl, hsq1, hsq2, inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      ring
    rw [hnorm_expand]
    have hlin_norm : ‖V s + dt • a₀ s‖ ≤ ‖V s‖ + ‖a₀ s‖ := by
      calc
        ‖V s + dt • a₀ s‖ ≤ ‖V s‖ + ‖dt • a₀ s‖ := norm_add_le _ _
        _ = ‖V s‖ + |dt| * ‖a₀ s‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖V s‖ + 1 * ‖a₀ s‖ := by gcongr
        _ = ‖V s‖ + ‖a₀ s‖ := by ring
    calc
      |dt ^ 2 * ‖a₀ s‖ ^ 2 + 2 * ⟪V s + dt • a₀ s, r⟫_ℝ + ‖r‖ ^ 2|
        ≤ |dt ^ 2 * ‖a₀ s‖ ^ 2 + 2 * ⟪V s + dt • a₀ s, r⟫_ℝ| + |‖r‖ ^ 2| := abs_add_le _ _
      _ ≤ (|dt ^ 2 * ‖a₀ s‖ ^ 2| + |2 * ⟪V s + dt • a₀ s, r⟫_ℝ|) + |‖r‖ ^ 2| := by
          gcongr; exact abs_add_le _ _
      _ = dt ^ 2 * ‖a₀ s‖ ^ 2 + 2 * |⟪V s + dt • a₀ s, r⟫_ℝ| + ‖r‖ ^ 2 := by
          rw [abs_of_nonneg (mul_nonneg (sq_nonneg dt) (sq_nonneg ‖a₀ s‖)),
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg ‖r‖)]
      _ ≤ dt ^ 2 * ‖a₀ s‖ ^ 2 + 2 * (‖V s + dt • a₀ s‖ * ‖r‖) + ‖r‖ ^ 2 := by
          gcongr
          exact abs_real_inner_le_norm _ _
      _ ≤ dt ^ 2 * ‖a₀ s‖ ^ 2 + 2 * ((‖V s‖ + ‖a₀ s‖) * ((C_a / 2) * dt ^ 2)) +
            ((C_a / 2) * dt ^ 2) ^ 2 := by
          gcongr
      _ ≤ (‖a₀ s‖ ^ 2 + (‖V s‖ + ‖a₀ s‖) * C_a + (C_a / 2) ^ 2) * dt ^ 2 := by
          have h4 : dt ^ 4 ≤ dt ^ 2 := by nlinarith [sq_nonneg dt]
          have hCa2 : 0 ≤ (C_a / 2) ^ 2 := sq_nonneg _
          calc
            dt ^ 2 * ‖a₀ s‖ ^ 2 + 2 * ((‖V s‖ + ‖a₀ s‖) * ((C_a / 2) * dt ^ 2)) +
                ((C_a / 2) * dt ^ 2) ^ 2
              = (‖a₀ s‖ ^ 2 + (‖V s‖ + ‖a₀ s‖) * C_a) * dt ^ 2 + (C_a / 2) ^ 2 * dt ^ 4 := by ring
            _ ≤ (‖a₀ s‖ ^ 2 + (‖V s‖ + ‖a₀ s‖) * C_a) * dt ^ 2 + (C_a / 2) ^ 2 * dt ^ 2 := by
                gcongr
            _ = (‖a₀ s‖ ^ 2 + (‖V s‖ + ‖a₀ s‖) * C_a + (C_a / 2) ^ 2) * dt ^ 2 := by ring

/-- Asymptotic `O(Δt²)` kinetic energy expansion as `Δt → 0` (Eq. (97) `\label{eq:ke_final}`). -/
theorem pifKineticEnergy_leapfrog_isBigO {d Np : ℕ} (q m : ℝ)
    (K : Finset (EuclideanSpace ℝ (Fin d))) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (SHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (X V : Fin Np → EuclideanSpace ℝ (Fin d)) :
    (fun dt : ℝ ↦ pifKineticEnergy m (pifLeapfrogStep q m dt K G SHat X V).2 -
      (pifKineticEnergy m V +
        dt * ∑ s : Fin Np, ⟪V s, m • pifElecAccel q m K G SHat X s⟫_ℝ)) =O[𝓝 0]
      (fun dt : ℝ ↦ dt ^ 2) := by
  obtain ⟨C_K, hC_nonneg, hC⟩ := pifKineticEnergy_leapfrog_secondOrder q m K G SHat X V
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_K, Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) fun dt hdt ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hdt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg dt)]
  exact hC dt hdt.le

/-- **Second-order single-step energy conservation of the leapfrog PIF scheme** (Eq. (98)):
adding the potential and kinetic expansions cancels the `O(Δt)` work terms identically,
yielding `|(U_K^{t+1} + U_E^{t+1}) - (U_K^t + U_E^t)| ≤ C * Δt²` for `|Δt| ≤ 1`. -/
theorem pifTotalEnergy_leapfrog_secondOrder {d Np : ℕ} {q m : ℝ} (hm : m ≠ 0)
    (K : Finset (EuclideanSpace ℝ (Fin d))) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (SHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (X V : Fin Np → EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ dt : ℝ, |dt| ≤ 1 →
      |(pifKineticEnergy m (pifLeapfrogStep q m dt K G SHat X V).2 +
          pifPotentialEnergy q K G SHat (pifLeapfrogStep q m dt K G SHat X V).1) -
        (pifKineticEnergy m V + pifPotentialEnergy q K G SHat X)| ≤ C * dt ^ 2 := by
  obtain ⟨C_E, hCE_nonneg, hCE⟩ := pifPotentialEnergy_leapfrog_secondOrder hm K G SHat X V
  obtain ⟨C_K, hCK_nonneg, hCK⟩ := pifKineticEnergy_leapfrog_secondOrder q m K G SHat X V
  refine ⟨C_K + C_E, add_nonneg hCK_nonneg hCE_nonneg, fun dt hdt ↦ ?_⟩
  have hcancel :
      (pifKineticEnergy m (pifLeapfrogStep q m dt K G SHat X V).2 +
          pifPotentialEnergy q K G SHat (pifLeapfrogStep q m dt K G SHat X V).1) -
        (pifKineticEnergy m V + pifPotentialEnergy q K G SHat X) =
      (pifKineticEnergy m (pifLeapfrogStep q m dt K G SHat X V).2 -
          (pifKineticEnergy m V +
            dt * ∑ s : Fin Np, ⟪V s, m • pifElecAccel q m K G SHat X s⟫_ℝ)) +
        (pifPotentialEnergy q K G SHat (pifLeapfrogStep q m dt K G SHat X V).1 -
          (pifPotentialEnergy q K G SHat X -
            dt * ∑ s : Fin Np, ⟪V s, m • pifElecAccel q m K G SHat X s⟫_ℝ)) := by ring
  rw [hcancel]
  calc
    |(pifKineticEnergy m (pifLeapfrogStep q m dt K G SHat X V).2 -
          (pifKineticEnergy m V +
            dt * ∑ s : Fin Np, ⟪V s, m • pifElecAccel q m K G SHat X s⟫_ℝ)) +
        (pifPotentialEnergy q K G SHat (pifLeapfrogStep q m dt K G SHat X V).1 -
          (pifPotentialEnergy q K G SHat X -
            dt * ∑ s : Fin Np, ⟪V s, m • pifElecAccel q m K G SHat X s⟫_ℝ))|
      ≤ |pifKineticEnergy m (pifLeapfrogStep q m dt K G SHat X V).2 -
            (pifKineticEnergy m V +
              dt * ∑ s : Fin Np, ⟪V s, m • pifElecAccel q m K G SHat X s⟫_ℝ)| +
          |pifPotentialEnergy q K G SHat (pifLeapfrogStep q m dt K G SHat X V).1 -
            (pifPotentialEnergy q K G SHat X -
              dt * ∑ s : Fin Np, ⟪V s, m • pifElecAccel q m K G SHat X s⟫_ℝ)| := abs_add_le _ _
    _ ≤ C_K * dt ^ 2 + C_E * dt ^ 2 := add_le_add (hCK dt hdt) (hCE dt hdt)
    _ = (C_K + C_E) * dt ^ 2 := by ring

/-- **Asymptotic second-order energy conservation** `U_K^{n+1} + U_E^{n+1} = U_K^n + U_E^n + O(Δt²)`
as `Δt → 0` (Eq. (98)). -/
theorem pifTotalEnergy_leapfrog_isBigO {d Np : ℕ} {q m : ℝ} (hm : m ≠ 0)
    (K : Finset (EuclideanSpace ℝ (Fin d))) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (SHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (X V : Fin Np → EuclideanSpace ℝ (Fin d)) :
    (fun dt : ℝ ↦
      (pifKineticEnergy m (pifLeapfrogStep q m dt K G SHat X V).2 +
        pifPotentialEnergy q K G SHat (pifLeapfrogStep q m dt K G SHat X V).1) -
      (pifKineticEnergy m V + pifPotentialEnergy q K G SHat X)) =O[𝓝 0]
      (fun dt : ℝ ↦ dt ^ 2) := by
  obtain ⟨C, _, hC⟩ := pifTotalEnergy_leapfrog_secondOrder hm K G SHat X V
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) fun dt hdt ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hdt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg dt)]
  exact hC dt hdt.le

/-- Normalized `q = 1, m = 1` specialization of `pifTotalEnergy_leapfrog_isBigO` matching the
unit-mass, unit-charge convention in §3.5.1. -/
theorem pifTotalEnergy_leapfrog_unitMassCharge_isBigO {d Np : ℕ}
    (K : Finset (EuclideanSpace ℝ (Fin d))) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (SHat : EuclideanSpace ℝ (Fin d) → ℂ)
    (X V : Fin Np → EuclideanSpace ℝ (Fin d)) :
    (fun dt : ℝ ↦
      (pifKineticEnergy 1 (pifLeapfrogStep 1 1 dt K G SHat X V).2 +
        pifPotentialEnergy 1 K G SHat (pifLeapfrogStep 1 1 dt K G SHat X V).1) -
      (pifKineticEnergy 1 V + pifPotentialEnergy 1 K G SHat X)) =O[𝓝 0]
      (fun dt : ℝ ↦ dt ^ 2) :=
  pifTotalEnergy_leapfrog_isBigO one_ne_zero K G SHat X V

/-- Free-space 2D Vico–Greengard–Ferrando specialization (`G = vicoFourier2D L`) of second-order
leapfrog energy conservation (§3.5.1). -/
theorem pifTotalEnergy_leapfrog_vico2D_isBigO {Np : ℕ} {q m : ℝ} (hm : m ≠ 0) (L : ℝ)
    (K : Finset (EuclideanSpace ℝ (Fin 2))) (SHat : EuclideanSpace ℝ (Fin 2) → ℂ)
    (X V : Fin Np → EuclideanSpace ℝ (Fin 2)) :
    (fun dt : ℝ ↦
      (pifKineticEnergy m (pifLeapfrogStep q m dt K (vicoFourier2D L) SHat X V).2 +
        pifPotentialEnergy q K (vicoFourier2D L) SHat
          (pifLeapfrogStep q m dt K (vicoFourier2D L) SHat X V).1) -
      (pifKineticEnergy m V + pifPotentialEnergy q K (vicoFourier2D L) SHat X)) =O[𝓝 0]
      (fun dt : ℝ ↦ dt ^ 2) :=
  pifTotalEnergy_leapfrog_isBigO hm K (vicoFourier2D L) SHat X V

/-- Free-space 3D Vico–Greengard–Ferrando specialization (`G = vicoFourier3D L`) of second-order
leapfrog energy conservation (§3.5.1). -/
theorem pifTotalEnergy_leapfrog_vico3D_isBigO {Np : ℕ} {q m : ℝ} (hm : m ≠ 0) (L : ℝ)
    (K : Finset (EuclideanSpace ℝ (Fin 3))) (SHat : EuclideanSpace ℝ (Fin 3) → ℂ)
    (X V : Fin Np → EuclideanSpace ℝ (Fin 3)) :
    (fun dt : ℝ ↦
      (pifKineticEnergy m (pifLeapfrogStep q m dt K (vicoFourier3D L) SHat X V).2 +
        pifPotentialEnergy q K (vicoFourier3D L) SHat
          (pifLeapfrogStep q m dt K (vicoFourier3D L) SHat X V).1) -
      (pifKineticEnergy m V + pifPotentialEnergy q K (vicoFourier3D L) SHat X)) =O[𝓝 0]
      (fun dt : ℝ ↦ dt ^ 2) :=
  pifTotalEnergy_leapfrog_isBigO hm K (vicoFourier3D L) SHat X V

end Papers.arxiv_2403_13911

end
end

