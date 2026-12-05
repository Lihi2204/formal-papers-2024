module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shakir Showkat Sofi, Mosaib Ul Munieeb,
   Fazil Bashir, Munieeb Ul Hassan, Shahkar Ahmad Nahvi, "Some contributions to Lagrangian
   modelling of Power Converters", arXiv:2406.09826 (v1), https://arxiv.org/abs/2406.09826, DOI:
   https://doi.org/10.1016/j.fraope.2024.100125. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09826.HighFidelityDiode

/-!
# High-Fidelity DC-DC Boost Converter EL Modelling and State-Space Representation

Formalizes Section 4.3.2, Section 5.2, and the Appendix of `arXiv:2406.09826v1` (*Some
contributions to Lagrangian modelling of Power Converters* by M. U. Munieeb, S. S. Sofi,
F. Bashir, M. U. Hassan, and S. A. Nahvi) under standard Lean axioms:

1. **Section 4.3.2 (High-fidelity model of DC-DC boost converter, Figures 8–9, Eqs. 40–43,
   lines 442–493)**: Magnetic co-energy $\mathcal{T}$, electric field energy $\mathcal{V}$,
   Lagrangian $\mathcal{L}$, and Rayleigh dissipation function $\mathcal{D}$ in the five
   generalized coordinates $(q_1, q_2, q_3, q_4, q_5)$, together with the derivation of all five
   Euler-Lagrange differential equations on lines 474, 479, 483, 487, and 491.
2. **Appendix (6-dimensional state-space representation, lines 493 and 526–545)**: Equivalence
   between the five Euler-Lagrange equations and the 6-dimensional linear state-space system
   $\dot{\mathbf{x}} = \mathbf{A}(u_d, u_m)\mathbf{x} + \mathbf{B}(u_d)\mathbf{u}$,
   $\mathbf{y} = \mathbf{C}\mathbf{x} + \mathbf{D}\mathbf{u}$ stated directly via `vecDeriv`,
   including the complementary switching reduction $u_m = 1 - u_d$.
3. **Section 5.2 (Physical parameter non-vacuity verification, lines 507–510)**: Verification that
   all non-degeneracy hypotheses hold simultaneously on the Section 5.2 boost converter physical
   parameter set and admit smooth ($C^\infty$) trajectories satisfying both the Euler-Lagrange
   equations and the 6D complementary state-space ODE across both switching modes.

## Main declarations

* `Papers.«arxiv-2406.09826».hfBoost_el_iff`: Derivation of the five Euler-Lagrange differential
  equations for the high-fidelity DC-DC boost converter from Eqs. (40)–(43).
* `Papers.«arxiv-2406.09826».hfBoost_stateSpace_iff`: Equivalence of the boost converter
  Euler-Lagrange equations with the 6D state-space model in the Appendix using `vecDeriv`.
* `Papers.«arxiv-2406.09826».hfBoost_complementary_stateSpace_iff`: Specialization of the 6D
  state-space model under complementary MOSFET/diode switching $u_m = 1 - u_d$.
* `Papers.«arxiv-2406.09826».hfBoost_sec52_hypotheses_nonvacuous`: Joint smooth-solution
  non-vacuity on the Section 5.2 physical parameter set across both switching modes.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_09826

open Matrix

/-! ## Coordinate Quantifier Helpers for $\mathrm{Fin}\, 5$ and $\mathrm{Fin}\, 6$ -/

/-- Universal quantification over $\mathrm{Fin}\, 5$ unfolded into its five coordinates
$0, 1, 2, 3, 4$. -/
theorem forall_fin_five {P : Fin 5 → Prop} :
    (∀ i : Fin 5, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 := by
  rw [Fin.forall_fin_succ, forall_fin_four]
  rfl

/-- Universal quantification over $\mathrm{Fin}\, 6$ unfolded into its six coordinates
$0, 1, 2, 3, 4, 5$. -/
theorem forall_fin_six {P : Fin 6 → Prop} :
    (∀ i : Fin 6, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 := by
  rw [Fin.forall_fin_succ, forall_fin_five]
  rfl

/-! ## Section 4.3.2: High-Fidelity Model of DC-DC Boost Converter (Figs. 8–9, Eqs. 40–43) -/

/-- Magnetic co-energy
$\mathcal{T}(q, \dot{q}) = \frac{1}{2} L \dot{q}_1^2 + \frac{1}{2} L_s \dot{q}_2^2
  + \frac{1}{2} L_c \dot{q}_3^2$
for the high-fidelity DC-DC boost converter of Figure 9 (Section 4.3.2, Eq. 40, `\label{l7}`,
line 452), with generalized coordinates $(q_0, q_1, q_2, q_3, q_4) = (q_1, q_2, q_3, q_4, q_5)$. -/
def hfBoostKinetic (L L_s L_c : ℝ) (_q dq : Fin 5 → ℝ) : ℝ :=
  (1 / 2) * L * (dq 0) ^ 2 + (1 / 2) * L_s * (dq 1) ^ 2 +
    (1 / 2) * L_c * (dq 2) ^ 2

/-- Electric field energy
$\mathcal{V}(q, u_d) = \frac{1}{2C} q_3^2 + \frac{1}{2 C_s} q_4^2 + \frac{1}{2 C_d} q_5^2
  - V_i q_1 + V_D(u_d)(q_1 - q_2 - q_5)$
for the high-fidelity DC-DC boost converter of Figure 9 (Section 4.3.2, Eq. 41, `\label{l8}`,
lines 455–457). -/
def hfBoostPotential (C C_s C_d V_i V_D : ℝ) (q : Fin 5 → ℝ) : ℝ :=
  (1 / (2 * C)) * (q 2) ^ 2 + (1 / (2 * C_s)) * (q 3) ^ 2 +
    (1 / (2 * C_d)) * (q 4) ^ 2 - V_i * q 0 +
    V_D * (q 0 - q 1 - q 4)

/-- Lagrangian
$\mathcal{L}(q, \dot{q}, u_d) = \frac{1}{2} L \dot{q}_1^2 + \frac{1}{2} L_s \dot{q}_2^2
  + \frac{1}{2} L_c \dot{q}_3^2 - \frac{1}{2C} q_3^2 - \frac{1}{2 C_s} q_4^2
  - \frac{1}{2 C_d} q_5^2 + V_i q_1 - V_D(u_d)(q_1 - q_2 - q_5)$
for the high-fidelity DC-DC boost converter of Figure 9 (Section 4.3.2, Eq. 42, `\label{l9}`,
lines 460–461). -/
def hfBoostLagrangian (L L_s L_c C C_s C_d V_i V_D : ℝ)
    (q dq : Fin 5 → ℝ) : ℝ :=
  (1 / 2) * L * (dq 0) ^ 2 + (1 / 2) * L_s * (dq 1) ^ 2 +
    (1 / 2) * L_c * (dq 2) ^ 2 - (1 / (2 * C)) * (q 2) ^ 2 -
    (1 / (2 * C_s)) * (q 3) ^ 2 - (1 / (2 * C_d)) * (q 4) ^ 2 +
    V_i * q 0 - V_D * (q 0 - q 1 - q 4)

/-- Rayleigh dissipation function
$\mathcal{D}(\dot{q}, u_d) = \frac{1}{2} R_L \dot{q}_1^2
  + \frac{1}{2} R_s(u_m)(\dot{q}_2 - \dot{q}_4)^2 + \frac{1}{2} R_c \dot{q}_3^2
  + \frac{1}{2} R_d(u_d)(\dot{q}_1 - \dot{q}_2 - \dot{q}_5)^2
  + \frac{1}{2} R_o (\dot{q}_1 - \dot{q}_2 - \dot{q}_3)^2$
for the high-fidelity DC-DC boost converter of Figure 9 (Section 4.3.2, Eq. 43, `\label{mm}`,
lines 463–464). -/
def hfBoostDissipation (R_L R_s R_c R_d R_o : ℝ) (dq : Fin 5 → ℝ) : ℝ :=
  (1 / 2) * R_L * (dq 0) ^ 2 + (1 / 2) * R_s * (dq 1 - dq 3) ^ 2 +
    (1 / 2) * R_c * (dq 2) ^ 2 +
    (1 / 2) * R_d * (dq 0 - dq 1 - dq 4) ^ 2 +
    (1 / 2) * R_o * (dq 0 - dq 1 - dq 2) ^ 2

theorem hfBoostLagrangian_eq_lagrangianFromEnergy
    (L L_s L_c C C_s C_d V_i V_D : ℝ) (q dq : Fin 5 → ℝ) :
    hfBoostLagrangian L L_s L_c C C_s C_d V_i V_D q dq =
      lagrangianFromEnergy (hfBoostKinetic L L_s L_c)
        (hfBoostPotential C C_s C_d V_i V_D) q dq := by
  simp [hfBoostLagrangian, hfBoostKinetic, hfBoostPotential]
  ring

@[simp]
theorem partialVel_hfBoostLagrangian_zero (L L_s L_c C C_s C_d V_i V_D : ℝ)
    (q dq : Fin 5 → ℝ) :
    partialVel (hfBoostLagrangian L L_s L_c C C_s C_d V_i V_D) 0 q dq = L * dq 0 := by
  rw [partialVel_of_quadratic _ 0 q dq ((1 / 2) * L) 0
    ((1 / 2) * L_s * (dq 1) ^ 2 + (1 / 2) * L_c * (dq 2) ^ 2 -
      (1 / (2 * C)) * (q 2) ^ 2 - (1 / (2 * C_s)) * (q 3) ^ 2 -
      (1 / (2 * C_d)) * (q 4) ^ 2 + V_i * q 0 - V_D * (q 0 - q 1 - q 4))]
  · ring
  · intro s; simp [hfBoostLagrangian, show (1 : Fin 5) ≠ 0 by decide,
      show (2 : Fin 5) ≠ 0 by decide]; ring

@[simp]
theorem partialVel_hfBoostLagrangian_one (L L_s L_c C C_s C_d V_i V_D : ℝ)
    (q dq : Fin 5 → ℝ) :
    partialVel (hfBoostLagrangian L L_s L_c C C_s C_d V_i V_D) 1 q dq = L_s * dq 1 := by
  rw [partialVel_of_quadratic _ 1 q dq ((1 / 2) * L_s) 0
    ((1 / 2) * L * (dq 0) ^ 2 + (1 / 2) * L_c * (dq 2) ^ 2 -
      (1 / (2 * C)) * (q 2) ^ 2 - (1 / (2 * C_s)) * (q 3) ^ 2 -
      (1 / (2 * C_d)) * (q 4) ^ 2 + V_i * q 0 - V_D * (q 0 - q 1 - q 4))]
  · ring
  · intro s; simp [hfBoostLagrangian, show (0 : Fin 5) ≠ 1 by decide,
      show (2 : Fin 5) ≠ 1 by decide]; ring

@[simp]
theorem partialVel_hfBoostLagrangian_two (L L_s L_c C C_s C_d V_i V_D : ℝ)
    (q dq : Fin 5 → ℝ) :
    partialVel (hfBoostLagrangian L L_s L_c C C_s C_d V_i V_D) 2 q dq = L_c * dq 2 := by
  rw [partialVel_of_quadratic _ 2 q dq ((1 / 2) * L_c) 0
    ((1 / 2) * L * (dq 0) ^ 2 + (1 / 2) * L_s * (dq 1) ^ 2 -
      (1 / (2 * C)) * (q 2) ^ 2 - (1 / (2 * C_s)) * (q 3) ^ 2 -
      (1 / (2 * C_d)) * (q 4) ^ 2 + V_i * q 0 - V_D * (q 0 - q 1 - q 4))]
  · ring
  · intro s; simp [hfBoostLagrangian, show (0 : Fin 5) ≠ 2 by decide,
      show (1 : Fin 5) ≠ 2 by decide]; ring

@[simp]
theorem partialVel_hfBoostLagrangian_three (L L_s L_c C C_s C_d V_i V_D : ℝ)
    (q dq : Fin 5 → ℝ) :
    partialVel (hfBoostLagrangian L L_s L_c C C_s C_d V_i V_D) 3 q dq = 0 := by
  rw [partialVel_of_quadratic _ 3 q dq 0 0 (hfBoostLagrangian L L_s L_c C C_s C_d V_i V_D q dq)]
  · ring
  · intro s; simp [hfBoostLagrangian, show (0 : Fin 5) ≠ 3 by decide,
      show (1 : Fin 5) ≠ 3 by decide, show (2 : Fin 5) ≠ 3 by decide]

@[simp]
theorem partialVel_hfBoostLagrangian_four (L L_s L_c C C_s C_d V_i V_D : ℝ)
    (q dq : Fin 5 → ℝ) :
    partialVel (hfBoostLagrangian L L_s L_c C C_s C_d V_i V_D) 4 q dq = 0 := by
  rw [partialVel_of_quadratic _ 4 q dq 0 0 (hfBoostLagrangian L L_s L_c C C_s C_d V_i V_D q dq)]
  · ring
  · intro s; simp [hfBoostLagrangian, show (0 : Fin 5) ≠ 4 by decide,
      show (1 : Fin 5) ≠ 4 by decide, show (2 : Fin 5) ≠ 4 by decide]

@[simp]
theorem partialPos_hfBoostLagrangian_zero (L L_s L_c C C_s C_d V_i V_D : ℝ)
    (q dq : Fin 5 → ℝ) :
    partialPos (hfBoostLagrangian L L_s L_c C C_s C_d V_i V_D) 0 q dq = V_i - V_D := by
  rw [partialPos_of_quadratic _ 0 q dq 0 (V_i - V_D)
    ((1 / 2) * L * (dq 0) ^ 2 + (1 / 2) * L_s * (dq 1) ^ 2 +
      (1 / 2) * L_c * (dq 2) ^ 2 - (1 / (2 * C)) * (q 2) ^ 2 -
      (1 / (2 * C_s)) * (q 3) ^ 2 - (1 / (2 * C_d)) * (q 4) ^ 2 + V_D * (q 1 + q 4))]
  · ring
  · intro s; simp [hfBoostLagrangian, show (1 : Fin 5) ≠ 0 by decide,
      show (2 : Fin 5) ≠ 0 by decide, show (3 : Fin 5) ≠ 0 by decide,
      show (4 : Fin 5) ≠ 0 by decide]; ring

@[simp]
theorem partialPos_hfBoostLagrangian_one (L L_s L_c C C_s C_d V_i V_D : ℝ)
    (q dq : Fin 5 → ℝ) :
    partialPos (hfBoostLagrangian L L_s L_c C C_s C_d V_i V_D) 1 q dq = V_D := by
  rw [partialPos_of_quadratic _ 1 q dq 0 V_D
    ((1 / 2) * L * (dq 0) ^ 2 + (1 / 2) * L_s * (dq 1) ^ 2 +
      (1 / 2) * L_c * (dq 2) ^ 2 - (1 / (2 * C)) * (q 2) ^ 2 -
      (1 / (2 * C_s)) * (q 3) ^ 2 - (1 / (2 * C_d)) * (q 4) ^ 2 +
      V_i * q 0 - V_D * (q 0 - q 4))]
  · ring
  · intro s; simp [hfBoostLagrangian, show (0 : Fin 5) ≠ 1 by decide,
      show (2 : Fin 5) ≠ 1 by decide, show (3 : Fin 5) ≠ 1 by decide,
      show (4 : Fin 5) ≠ 1 by decide]; ring

@[simp]
theorem partialPos_hfBoostLagrangian_two (L L_s L_c C C_s C_d V_i V_D : ℝ)
    (q dq : Fin 5 → ℝ) :
    partialPos (hfBoostLagrangian L L_s L_c C C_s C_d V_i V_D) 2 q dq = -q 2 / C := by
  rw [partialPos_of_quadratic _ 2 q dq (-1 / (2 * C)) 0
    ((1 / 2) * L * (dq 0) ^ 2 + (1 / 2) * L_s * (dq 1) ^ 2 +
      (1 / 2) * L_c * (dq 2) ^ 2 - (1 / (2 * C_s)) * (q 3) ^ 2 -
      (1 / (2 * C_d)) * (q 4) ^ 2 + V_i * q 0 - V_D * (q 0 - q 1 - q 4))]
  · ring
  · intro s; simp [hfBoostLagrangian, show (0 : Fin 5) ≠ 2 by decide,
      show (1 : Fin 5) ≠ 2 by decide, show (3 : Fin 5) ≠ 2 by decide,
      show (4 : Fin 5) ≠ 2 by decide]; ring

@[simp]
theorem partialPos_hfBoostLagrangian_three (L L_s L_c C C_s C_d V_i V_D : ℝ)
    (q dq : Fin 5 → ℝ) :
    partialPos (hfBoostLagrangian L L_s L_c C C_s C_d V_i V_D) 3 q dq = -q 3 / C_s := by
  rw [partialPos_of_quadratic _ 3 q dq (-1 / (2 * C_s)) 0
    ((1 / 2) * L * (dq 0) ^ 2 + (1 / 2) * L_s * (dq 1) ^ 2 +
      (1 / 2) * L_c * (dq 2) ^ 2 - (1 / (2 * C)) * (q 2) ^ 2 -
      (1 / (2 * C_d)) * (q 4) ^ 2 + V_i * q 0 - V_D * (q 0 - q 1 - q 4))]
  · ring
  · intro s; simp [hfBoostLagrangian, show (0 : Fin 5) ≠ 3 by decide,
      show (1 : Fin 5) ≠ 3 by decide, show (2 : Fin 5) ≠ 3 by decide,
      show (4 : Fin 5) ≠ 3 by decide]; ring

@[simp]
theorem partialPos_hfBoostLagrangian_four (L L_s L_c C C_s C_d V_i V_D : ℝ)
    (q dq : Fin 5 → ℝ) :
    partialPos (hfBoostLagrangian L L_s L_c C C_s C_d V_i V_D) 4 q dq = -q 4 / C_d + V_D := by
  rw [partialPos_of_quadratic _ 4 q dq (-1 / (2 * C_d)) V_D
    ((1 / 2) * L * (dq 0) ^ 2 + (1 / 2) * L_s * (dq 1) ^ 2 +
      (1 / 2) * L_c * (dq 2) ^ 2 - (1 / (2 * C)) * (q 2) ^ 2 -
      (1 / (2 * C_s)) * (q 3) ^ 2 + V_i * q 0 - V_D * (q 0 - q 1))]
  · ring
  · intro s; simp [hfBoostLagrangian, show (0 : Fin 5) ≠ 4 by decide,
      show (1 : Fin 5) ≠ 4 by decide, show (2 : Fin 5) ≠ 4 by decide,
      show (3 : Fin 5) ≠ 4 by decide]; ring

@[simp]
theorem coordPartial_hfBoostDissipation_zero (R_L R_s R_c R_d R_o : ℝ) (dq : Fin 5 → ℝ) :
    coordPartial (hfBoostDissipation R_L R_s R_c R_d R_o) 0 dq =
      R_L * dq 0 + R_d * (dq 0 - dq 1 - dq 4) + R_o * (dq 0 - dq 1 - dq 2) := by
  rw [coordPartial_of_quadratic _ 0 dq ((1 / 2) * (R_L + R_d + R_o))
    (-R_d * (dq 1 + dq 4) - R_o * (dq 1 + dq 2))
    ((1 / 2) * R_s * (dq 1 - dq 3) ^ 2 + (1 / 2) * R_c * (dq 2) ^ 2 +
      (1 / 2) * R_d * (dq 1 + dq 4) ^ 2 + (1 / 2) * R_o * (dq 1 + dq 2) ^ 2)]
  · ring
  · intro s; simp [hfBoostDissipation, show (1 : Fin 5) ≠ 0 by decide,
      show (2 : Fin 5) ≠ 0 by decide, show (3 : Fin 5) ≠ 0 by decide,
      show (4 : Fin 5) ≠ 0 by decide]; ring

@[simp]
theorem coordPartial_hfBoostDissipation_one (R_L R_s R_c R_d R_o : ℝ) (dq : Fin 5 → ℝ) :
    coordPartial (hfBoostDissipation R_L R_s R_c R_d R_o) 1 dq =
      R_s * (dq 1 - dq 3) - R_d * (dq 0 - dq 1 - dq 4) - R_o * (dq 0 - dq 1 - dq 2) := by
  rw [coordPartial_of_quadratic _ 1 dq ((1 / 2) * (R_s + R_d + R_o))
    (-R_s * dq 3 - R_d * (dq 0 - dq 4) - R_o * (dq 0 - dq 2))
    ((1 / 2) * R_L * (dq 0) ^ 2 + (1 / 2) * R_s * (dq 3) ^ 2 + (1 / 2) * R_c * (dq 2) ^ 2 +
      (1 / 2) * R_d * (dq 0 - dq 4) ^ 2 + (1 / 2) * R_o * (dq 0 - dq 2) ^ 2)]
  · ring
  · intro s; simp [hfBoostDissipation, show (0 : Fin 5) ≠ 1 by decide,
      show (2 : Fin 5) ≠ 1 by decide, show (3 : Fin 5) ≠ 1 by decide,
      show (4 : Fin 5) ≠ 1 by decide]; ring

@[simp]
theorem coordPartial_hfBoostDissipation_two (R_L R_s R_c R_d R_o : ℝ) (dq : Fin 5 → ℝ) :
    coordPartial (hfBoostDissipation R_L R_s R_c R_d R_o) 2 dq =
      R_c * dq 2 - R_o * (dq 0 - dq 1 - dq 2) := by
  rw [coordPartial_of_quadratic _ 2 dq ((1 / 2) * (R_c + R_o)) (-R_o * (dq 0 - dq 1))
    ((1 / 2) * R_L * (dq 0) ^ 2 + (1 / 2) * R_s * (dq 1 - dq 3) ^ 2 +
      (1 / 2) * R_d * (dq 0 - dq 1 - dq 4) ^ 2 + (1 / 2) * R_o * (dq 0 - dq 1) ^ 2)]
  · ring
  · intro s; simp [hfBoostDissipation, show (0 : Fin 5) ≠ 2 by decide,
      show (1 : Fin 5) ≠ 2 by decide, show (3 : Fin 5) ≠ 2 by decide,
      show (4 : Fin 5) ≠ 2 by decide]; ring

@[simp]
theorem coordPartial_hfBoostDissipation_three (R_L R_s R_c R_d R_o : ℝ) (dq : Fin 5 → ℝ) :
    coordPartial (hfBoostDissipation R_L R_s R_c R_d R_o) 3 dq = -R_s * (dq 1 - dq 3) := by
  rw [coordPartial_of_quadratic _ 3 dq ((1 / 2) * R_s) (-R_s * dq 1)
    ((1 / 2) * R_L * (dq 0) ^ 2 + (1 / 2) * R_s * (dq 1) ^ 2 + (1 / 2) * R_c * (dq 2) ^ 2 +
      (1 / 2) * R_d * (dq 0 - dq 1 - dq 4) ^ 2 + (1 / 2) * R_o * (dq 0 - dq 1 - dq 2) ^ 2)]
  · ring
  · intro s; simp [hfBoostDissipation, show (0 : Fin 5) ≠ 3 by decide,
      show (1 : Fin 5) ≠ 3 by decide, show (2 : Fin 5) ≠ 3 by decide,
      show (4 : Fin 5) ≠ 3 by decide]; ring

@[simp]
theorem coordPartial_hfBoostDissipation_four (R_L R_s R_c R_d R_o : ℝ) (dq : Fin 5 → ℝ) :
    coordPartial (hfBoostDissipation R_L R_s R_c R_d R_o) 4 dq =
      -R_d * (dq 0 - dq 1 - dq 4) := by
  rw [coordPartial_of_quadratic _ 4 dq ((1 / 2) * R_d) (-R_d * (dq 0 - dq 1))
    ((1 / 2) * R_L * (dq 0) ^ 2 + (1 / 2) * R_s * (dq 1 - dq 3) ^ 2 +
      (1 / 2) * R_c * (dq 2) ^ 2 + (1 / 2) * R_d * (dq 0 - dq 1) ^ 2 +
      (1 / 2) * R_o * (dq 0 - dq 1 - dq 2) ^ 2)]
  · ring
  · intro s; simp [hfBoostDissipation, show (0 : Fin 5) ≠ 4 by decide,
      show (1 : Fin 5) ≠ 4 by decide, show (2 : Fin 5) ≠ 4 by decide,
      show (3 : Fin 5) ≠ 4 by decide]; ring

/-- Substituting Eqs. (40)–(43) for the high-fidelity DC-DC boost converter into the
Euler-Lagrange equation (Eq. 2 with $A = 0, \mathcal{F} = 0$) and solving for
$\ddot{q}_1, \ddot{q}_2, \ddot{q}_3, \dot{q}_4, \dot{q}_5$ yields the five circuit differential
equations (Section 4.3.2, lines 472–492):
$$\ddot{q}_1 = \frac{-R_L - R_o}{L}\dot{q}_1 + \frac{R_o}{L}\dot{q}_2
    + \frac{R_o}{L}\dot{q}_3 - \frac{q_5}{L C_d} + \frac{V_i}{L},$$
$$\ddot{q}_2 = \frac{R_o}{L_s}\dot{q}_1 - \frac{R_o}{L_s}\dot{q}_2
    - \frac{R_o}{L_s}\dot{q}_3 - \frac{q_4}{L_s C_s} + \frac{q_5}{L_s C_d},$$
$$\ddot{q}_3 = \frac{R_o}{L_c}\dot{q}_1 - \frac{R_o}{L_c}\dot{q}_2
    - \frac{q_3}{C L_c} + \frac{-R_c - R_o}{L_c}\dot{q}_3,$$
$$\dot{q}_4 = \dot{q}_2 - \frac{q_4}{R_s(u_m) C_s}, \qquad
  \dot{q}_5 = \dot{q}_1 - \dot{q}_2 - \frac{q_5}{R_d(u_d) C_d}
    + \frac{V_D(u_d)}{R_d(u_d)}.$$ -/
theorem hfBoost_el_iff (L L_s L_c C C_s C_d R_L R_s R_c R_d R_o V_i V_D : ℝ)
    (hL : L ≠ 0) (hLs : L_s ≠ 0) (hLc : L_c ≠ 0) (hRs : R_s ≠ 0) (hRd : R_d ≠ 0)
    (q : Fin 5 → ℝ → ℝ) (t : ℝ) :
    EulerLagrangeEquation (hfBoostLagrangian L L_s L_c C C_s C_d V_i V_D)
      (hfBoostDissipation R_L R_s R_c R_d R_o) (fun _ => 0) q t ↔
      accAt q t 0 =
        (-R_L - R_o) / L * velAt q t 0 + R_o / L * velAt q t 1 +
          R_o / L * velAt q t 2 - posAt q t 4 / (L * C_d) + V_i / L ∧
      accAt q t 1 =
        R_o / L_s * velAt q t 0 - R_o / L_s * velAt q t 1 -
          R_o / L_s * velAt q t 2 - posAt q t 3 / (L_s * C_s) +
          posAt q t 4 / (L_s * C_d) ∧
      accAt q t 2 =
        R_o / L_c * velAt q t 0 - R_o / L_c * velAt q t 1 -
          posAt q t 2 / (C * L_c) + (-R_c - R_o) / L_c * velAt q t 2 ∧
      velAt q t 3 = velAt q t 1 - posAt q t 3 / (R_s * C_s) ∧
      velAt q t 4 =
        velAt q t 0 - velAt q t 1 - posAt q t 4 / (R_d * C_d) + V_D / R_d := by
  rw [eulerLagrangeEquation_iff, forall_fin_five]
  have h0 : eulerLagrangeLHS (hfBoostLagrangian L L_s L_c C C_s C_d V_i V_D) q 0 t =
      L * accAt q t 0 - (V_i - V_D) := by simp [eulerLagrangeLHS_def]
  have h1 : eulerLagrangeLHS (hfBoostLagrangian L L_s L_c C C_s C_d V_i V_D) q 1 t =
      L_s * accAt q t 1 - V_D := by simp [eulerLagrangeLHS_def]
  have h2 : eulerLagrangeLHS (hfBoostLagrangian L L_s L_c C C_s C_d V_i V_D) q 2 t =
      L_c * accAt q t 2 + posAt q t 2 / C := by simp [eulerLagrangeLHS_def]; ring
  have h3 : eulerLagrangeLHS (hfBoostLagrangian L L_s L_c C C_s C_d V_i V_D) q 3 t =
      posAt q t 3 / C_s := by simp [eulerLagrangeLHS_def]; ring
  have h4 : eulerLagrangeLHS (hfBoostLagrangian L L_s L_c C C_s C_d V_i V_D) q 4 t =
      posAt q t 4 / C_d - V_D := by simp [eulerLagrangeLHS_def]; ring
  have hr0 : eulerLagrangeRHS (hfBoostDissipation R_L R_s R_c R_d R_o) (fun _ => 0) q 0 t =
      -(R_L * velAt q t 0 + R_d * (velAt q t 0 - velAt q t 1 - velAt q t 4) +
        R_o * (velAt q t 0 - velAt q t 1 - velAt q t 2)) := by simp [eulerLagrangeRHS_def]
  have hr1 : eulerLagrangeRHS (hfBoostDissipation R_L R_s R_c R_d R_o) (fun _ => 0) q 1 t =
      -(R_s * (velAt q t 1 - velAt q t 3) - R_d * (velAt q t 0 - velAt q t 1 - velAt q t 4) -
        R_o * (velAt q t 0 - velAt q t 1 - velAt q t 2)) := by simp [eulerLagrangeRHS_def]
  have hr2 : eulerLagrangeRHS (hfBoostDissipation R_L R_s R_c R_d R_o) (fun _ => 0) q 2 t =
      -(R_c * velAt q t 2 - R_o * (velAt q t 0 - velAt q t 1 - velAt q t 2)) := by
    simp [eulerLagrangeRHS_def]
  have hr3 : eulerLagrangeRHS (hfBoostDissipation R_L R_s R_c R_d R_o) (fun _ => 0) q 3 t =
      R_s * (velAt q t 1 - velAt q t 3) := by simp [eulerLagrangeRHS_def]
  have hr4 : eulerLagrangeRHS (hfBoostDissipation R_L R_s R_c R_d R_o) (fun _ => 0) q 4 t =
      R_d * (velAt q t 0 - velAt q t 1 - velAt q t 4) := by simp [eulerLagrangeRHS_def]
  rw [h0, h1, h2, h3, h4, hr0, hr1, hr2, hr3, hr4]
  constructor
  · rintro ⟨e0, e1, e2, e3, e4⟩
    have e0' : L * accAt q t 0 = (-R_L - R_o) * velAt q t 0 + R_o * velAt q t 1 +
        R_o * velAt q t 2 - posAt q t 4 / C_d + V_i := by linarith
    have e1' : L_s * accAt q t 1 = R_o * velAt q t 0 - R_o * velAt q t 1 - R_o * velAt q t 2 -
        posAt q t 3 / C_s + posAt q t 4 / C_d := by linarith
    have e2' : L_c * accAt q t 2 = R_o * velAt q t 0 - R_o * velAt q t 1 - posAt q t 2 / C +
        (-R_c - R_o) * velAt q t 2 := by linarith
    have e3' : R_s * velAt q t 3 = R_s * velAt q t 1 - posAt q t 3 / C_s := by linarith
    have e4' : R_d * velAt q t 4 =
        R_d * velAt q t 0 - R_d * velAt q t 1 - posAt q t 4 / C_d + V_D := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · calc accAt q t 0 = (L * accAt q t 0) / L := by field_simp [hL]
        _ = _ := by rw [e0']; field_simp [hL]
    · calc accAt q t 1 = (L_s * accAt q t 1) / L_s := by field_simp [hLs]
        _ = _ := by rw [e1']; field_simp [hLs]
    · calc accAt q t 2 = (L_c * accAt q t 2) / L_c := by field_simp [hLc]
        _ = _ := by rw [e2']; field_simp [hLc]
    · calc velAt q t 3 = (R_s * velAt q t 3) / R_s := by field_simp [hRs]
        _ = _ := by rw [e3']; field_simp [hRs]
    · calc velAt q t 4 = (R_d * velAt q t 4) / R_d := by field_simp [hRd]
        _ = _ := by rw [e4']; field_simp [hRd]
  · rintro ⟨e0, e1, e2, e3, e4⟩
    have e3' : posAt q t 3 / C_s = R_s * (velAt q t 1 - velAt q t 3) := by
      have h : R_s * velAt q t 3 = R_s * velAt q t 1 - posAt q t 3 / C_s := by
        rw [e3]; field_simp [hRs]
      linarith
    have e4' : posAt q t 4 / C_d - V_D = R_d * (velAt q t 0 - velAt q t 1 - velAt q t 4) := by
      have h : R_d * velAt q t 4 =
          R_d * velAt q t 0 - R_d * velAt q t 1 - posAt q t 4 / C_d + V_D := by
        rw [e4]; field_simp [hRd]
      linarith
    have e0' : L * accAt q t 0 - (V_i - V_D) =
        -(R_L * velAt q t 0 + R_d * (velAt q t 0 - velAt q t 1 - velAt q t 4) +
          R_o * (velAt q t 0 - velAt q t 1 - velAt q t 2)) := by
      have h : L * accAt q t 0 = (-R_L - R_o) * velAt q t 0 + R_o * velAt q t 1 +
          R_o * velAt q t 2 - posAt q t 4 / C_d + V_i := by
        rw [e0]; field_simp [hL]
      linarith
    have e1' : L_s * accAt q t 1 - V_D =
        -(R_s * (velAt q t 1 - velAt q t 3) - R_d * (velAt q t 0 - velAt q t 1 - velAt q t 4) -
          R_o * (velAt q t 0 - velAt q t 1 - velAt q t 2)) := by
      have h : L_s * accAt q t 1 = R_o * velAt q t 0 - R_o * velAt q t 1 - R_o * velAt q t 2 -
          posAt q t 3 / C_s + posAt q t 4 / C_d := by
        rw [e1]; field_simp [hLs]
      linarith
    have e2' : L_c * accAt q t 2 + posAt q t 2 / C =
        -(R_c * velAt q t 2 - R_o * (velAt q t 0 - velAt q t 1 - velAt q t 2)) := by
      have h : L_c * accAt q t 2 = R_o * velAt q t 0 - R_o * velAt q t 1 - posAt q t 2 / C +
          (-R_c - R_o) * velAt q t 2 := by
        rw [e2]; field_simp [hLc]
      linarith
    exact ⟨e0', e1', e2', e3', e4'⟩

/-! ## Appendix: 6-Dimensional State-Space Representation of the H-F Boost Converter -/

/-- 6-dimensional state vector
$\mathbf{x}(t) = (i, v_c, i_{Ls}, v_{cs}, i_{Lc}, v_d)^T
  = (\dot{q}_1, \frac{q_3}{C}, \dot{q}_2, \frac{q_4}{C_s}, \dot{q}_3, \frac{q_5}{C_d})^T$
for the high-fidelity DC-DC boost converter (Section 4.3.2, line 493). -/
def hfBoostStateVec (C C_s C_d : ℝ) (q : Fin 5 → ℝ → ℝ) (t : ℝ) : Fin 6 → ℝ :=
  ![velAt q t 0, posAt q t 2 / C, velAt q t 1,
    posAt q t 3 / C_s, velAt q t 2, posAt q t 4 / C_d]

/-- Componentwise time derivative of the 6D boost converter state vector equals
$(\ddot{q}_1, \frac{\dot{q}_3}{C}, \ddot{q}_2, \frac{\dot{q}_4}{C_s},
  \ddot{q}_3, \frac{\dot{q}_5}{C_d})^T$. -/
@[simp]
theorem vecDeriv_hfBoostStateVec (C C_s C_d : ℝ) (q : Fin 5 → ℝ → ℝ) (t : ℝ) :
    vecDeriv (hfBoostStateVec C C_s C_d q) t =
      ![accAt q t 0, velAt q t 2 / C, accAt q t 1,
        velAt q t 3 / C_s, accAt q t 2, velAt q t 4 / C_d] := by
  ext i
  fin_cases i
  · simp [hfBoostStateVec]
  · simp [hfBoostStateVec, deriv_div_const]
  · simp [hfBoostStateVec]
  · simp [hfBoostStateVec, deriv_div_const]
  · simp [hfBoostStateVec]
  · simp [hfBoostStateVec, deriv_div_const]

/-- State matrix $\mathbf{A}(u_d, u_m) \in \mathbb{R}^{6 \times 6}$ of the high-fidelity DC-DC
boost converter (Appendix, lines 529–535). -/
def hfBoostMatrixA (L L_s L_c C C_s C_d R_L R_s R_c R_d R_o : ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  ![![(-R_L - R_o) / L, 0, R_o / L, 0, R_o / L, -1 / L],
    ![0, 0, 0, 0, 1 / C, 0],
    ![R_o / L_s, 0, -R_o / L_s, -1 / L_s, -R_o / L_s, 1 / L_s],
    ![0, 0, 1 / C_s, -1 / (R_s * C_s), 0, 0],
    ![R_o / L_c, -1 / L_c, -R_o / L_c, 0, (-R_c - R_o) / L_c, 0],
    ![1 / C_d, 0, -1 / C_d, 0, 0, -1 / (R_d * C_d)]]

/-- Input matrix $\mathbf{B}(u_d) \in \mathbb{R}^{6 \times 2}$ of the high-fidelity DC-DC boost
converter (Appendix, lines 538–542). -/
def hfBoostMatrixB (L C_d R_d u_d : ℝ) : Matrix (Fin 6) (Fin 2) ℝ :=
  ![![1 / L, 0],
    ![0, 0],
    ![0, 0],
    ![0, 0],
    ![0, 0],
    ![0, u_d / (R_d * C_d)]]

/-- Output matrix $\mathbf{C} = I_{6 \times 6}$ of the high-fidelity DC-DC boost converter
(Appendix, line 543). -/
def hfBoostMatrixC : Matrix (Fin 6) (Fin 6) ℝ := 1

/-- Feedthrough matrix $\mathbf{D} = 0_{6 \times 2}$ of the high-fidelity DC-DC boost converter
(Appendix, line 543). -/
def hfBoostMatrixD : Matrix (Fin 6) (Fin 2) ℝ := 0

/-- Selecting $\mathbf{x} = (\dot{q}_1, \frac{q_3}{C}, \dot{q}_2, \frac{q_4}{C_s}, \dot{q}_3,
\frac{q_5}{C_d})^T$, $V_D(u_d) = u_d V_{d,\mathrm{on}}$, and
$\mathbf{u} = (V_i, V_{d,\mathrm{on}})^T$, the Euler-Lagrange equations of the high-fidelity DC-DC
boost converter (Eqs. 40–43) are equivalent to the 6D linear state-space system
$\dot{\mathbf{x}} = \mathbf{A}(u_d, u_m)\mathbf{x} + \mathbf{B}(u_d)\mathbf{u}$ in the Appendix
(Section 4.3.2, line 493 and Appendix, lines 527–544). -/
theorem hfBoost_stateSpace_iff
    (L L_s L_c C C_s C_d R_L R_s R_c R_d R_o V_i V_d_on u_d : ℝ)
    (hL : L ≠ 0) (hLs : L_s ≠ 0) (hLc : L_c ≠ 0)
    (hCs : C_s ≠ 0) (hCd : C_d ≠ 0) (hRs : R_s ≠ 0) (hRd : R_d ≠ 0)
    (q : Fin 5 → ℝ → ℝ) (t : ℝ) :
    EulerLagrangeEquation
      (hfBoostLagrangian L L_s L_c C C_s C_d V_i (diodeVoltageDrop V_d_on u_d))
      (hfBoostDissipation R_L R_s R_c R_d R_o) (fun _ => 0) q t ↔
      vecDeriv (hfBoostStateVec C C_s C_d q) t =
        mulVec (hfBoostMatrixA L L_s L_c C C_s C_d R_L R_s R_c R_d R_o)
          (hfBoostStateVec C C_s C_d q t) +
        mulVec (hfBoostMatrixB L C_d R_d u_d)
          (hfConverterInputVec V_i V_d_on) := by
  rw [hfBoost_el_iff L L_s L_c C C_s C_d R_L R_s R_c R_d R_o V_i
    (diodeVoltageDrop V_d_on u_d) hL hLs hLc hRs hRd,
    vecDeriv_hfBoostStateVec, funext_iff, forall_fin_six]
  have rhs0 : (mulVec (hfBoostMatrixA L L_s L_c C C_s C_d R_L R_s R_c R_d R_o)
      (hfBoostStateVec C C_s C_d q t) +
      mulVec (hfBoostMatrixB L C_d R_d u_d) (hfConverterInputVec V_i V_d_on)) 0 =
      (-R_L - R_o) / L * velAt q t 0 + R_o / L * velAt q t 1 +
        R_o / L * velAt q t 2 - posAt q t 4 / (L * C_d) + V_i / L := by
    simp [hfBoostMatrixA, hfBoostStateVec, hfBoostMatrixB, hfConverterInputVec_def,
      mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_two]; ring
  have rhs1 : (mulVec (hfBoostMatrixA L L_s L_c C C_s C_d R_L R_s R_c R_d R_o)
      (hfBoostStateVec C C_s C_d q t) +
      mulVec (hfBoostMatrixB L C_d R_d u_d) (hfConverterInputVec V_i V_d_on)) 1 =
      velAt q t 2 / C := by
    simp [hfBoostMatrixA, hfBoostStateVec, hfBoostMatrixB, hfConverterInputVec_def,
      mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_two]; ring
  have rhs2 : (mulVec (hfBoostMatrixA L L_s L_c C C_s C_d R_L R_s R_c R_d R_o)
      (hfBoostStateVec C C_s C_d q t) +
      mulVec (hfBoostMatrixB L C_d R_d u_d) (hfConverterInputVec V_i V_d_on)) 2 =
      R_o / L_s * velAt q t 0 - R_o / L_s * velAt q t 1 -
        R_o / L_s * velAt q t 2 - posAt q t 3 / (L_s * C_s) +
        posAt q t 4 / (L_s * C_d) := by
    simp [hfBoostMatrixA, hfBoostStateVec, hfBoostMatrixB, hfConverterInputVec_def,
      mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_two]; ring
  have rhs3 : (mulVec (hfBoostMatrixA L L_s L_c C C_s C_d R_L R_s R_c R_d R_o)
      (hfBoostStateVec C C_s C_d q t) +
      mulVec (hfBoostMatrixB L C_d R_d u_d) (hfConverterInputVec V_i V_d_on)) 3 =
      (velAt q t 1 - posAt q t 3 / (R_s * C_s)) / C_s := by
    simp [hfBoostMatrixA, hfBoostStateVec, hfBoostMatrixB, hfConverterInputVec_def,
      mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_two]
    field_simp [hCs, hRs]; ring
  have rhs4 : (mulVec (hfBoostMatrixA L L_s L_c C C_s C_d R_L R_s R_c R_d R_o)
      (hfBoostStateVec C C_s C_d q t) +
      mulVec (hfBoostMatrixB L C_d R_d u_d) (hfConverterInputVec V_i V_d_on)) 4 =
      R_o / L_c * velAt q t 0 - R_o / L_c * velAt q t 1 -
        posAt q t 2 / (C * L_c) + (-R_c - R_o) / L_c * velAt q t 2 := by
    simp [hfBoostMatrixA, hfBoostStateVec, hfBoostMatrixB, hfConverterInputVec_def,
      mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_two]; ring
  have rhs5 : (mulVec (hfBoostMatrixA L L_s L_c C C_s C_d R_L R_s R_c R_d R_o)
      (hfBoostStateVec C C_s C_d q t) +
      mulVec (hfBoostMatrixB L C_d R_d u_d) (hfConverterInputVec V_i V_d_on)) 5 =
      (velAt q t 0 - velAt q t 1 - posAt q t 4 / (R_d * C_d) +
        diodeVoltageDrop V_d_on u_d / R_d) / C_d := by
    simp [hfBoostMatrixA, hfBoostStateVec, hfBoostMatrixB, hfConverterInputVec_def,
      diodeVoltageDrop_def, mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_two]
    field_simp [hCd, hRd]; ring
  rw [rhs0, rhs1, rhs2, rhs3, rhs4, rhs5]
  have lhs0 : (![accAt q t 0, velAt q t 2 / C, accAt q t 1,
      velAt q t 3 / C_s, accAt q t 2, velAt q t 4 / C_d] : Fin 6 → ℝ) 0 = accAt q t 0 := rfl
  have lhs1 : (![accAt q t 0, velAt q t 2 / C, accAt q t 1,
      velAt q t 3 / C_s, accAt q t 2, velAt q t 4 / C_d] : Fin 6 → ℝ) 1 = velAt q t 2 / C := rfl
  have lhs2 : (![accAt q t 0, velAt q t 2 / C, accAt q t 1,
      velAt q t 3 / C_s, accAt q t 2, velAt q t 4 / C_d] : Fin 6 → ℝ) 2 = accAt q t 1 := rfl
  have lhs3 : (![accAt q t 0, velAt q t 2 / C, accAt q t 1,
      velAt q t 3 / C_s, accAt q t 2, velAt q t 4 / C_d] : Fin 6 → ℝ) 3 = velAt q t 3 / C_s := rfl
  have lhs4 : (![accAt q t 0, velAt q t 2 / C, accAt q t 1,
      velAt q t 3 / C_s, accAt q t 2, velAt q t 4 / C_d] : Fin 6 → ℝ) 4 = accAt q t 2 := rfl
  have lhs5 : (![accAt q t 0, velAt q t 2 / C, accAt q t 1,
      velAt q t 3 / C_s, accAt q t 2, velAt q t 4 / C_d] : Fin 6 → ℝ) 5 = velAt q t 4 / C_d := rfl
  rw [lhs0, lhs1, lhs2, lhs3, lhs4, lhs5]
  constructor
  · rintro ⟨h0, h2, h4, h3, h5⟩
    refine ⟨h0, rfl, h2, ?_, h4, ?_⟩
    · rw [h3]
    · rw [h5]
  · rintro ⟨h0, _, h2, h3, h4, h5⟩
    exact ⟨h0, h2, h4, (div_left_inj₀ hCs).mp h3, (div_left_inj₀ hCd).mp h5⟩

@[simp]
theorem hfBoost_output_eq_state (C C_s C_d V_i V_d_on : ℝ)
    (q : Fin 5 → ℝ → ℝ) (t : ℝ) :
    mulVec hfBoostMatrixC (hfBoostStateVec C C_s C_d q t) +
      mulVec hfBoostMatrixD (hfConverterInputVec V_i V_d_on) =
      hfBoostStateVec C C_s C_d q t := by
  simp [hfBoostMatrixC, hfBoostMatrixD]

/-- Complementary MOSFET switching state $u_m = 1 - u_d$ as a function of the diode switching
state $u_d$ (Section 4.3.2, line 493). -/
def complementarySwitch (u_d : ℝ) : ℝ := 1 - u_d

theorem complementarySwitch_binary {u_d : ℝ} (hu : u_d = 0 ∨ u_d = 1) :
    complementarySwitch u_d = 0 ∨ complementarySwitch u_d = 1 := by
  rcases hu with rfl | rfl <;> simp [complementarySwitch]

/-- State matrix $\mathbf{A}(u_d)$ of the high-fidelity DC-DC boost converter expressed as a
function of $u_d$ alone under complementary MOSFET/diode switching $u_m = 1 - u_d$ (Section 4.3.2,
line 493). -/
def hfBoostMatrixAComplementary
    (L L_s L_c C C_s C_d R_L R_s_on R_s_off R_c R_d_on R_d_off R_o u_d : ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  hfBoostMatrixA L L_s L_c C C_s C_d R_L
    (switchResistance R_s_on R_s_off (complementarySwitch u_d)) R_c
    (switchResistance R_d_on R_d_off u_d) R_o

/-- Under complementary switching $u_m = 1 - u_d$, the 6D state-space representation of the
high-fidelity DC-DC boost converter is parameterized by $u_d$ alone (Section 4.3.2, line 493). -/
theorem hfBoost_complementary_stateSpace_iff
    (L L_s L_c C C_s C_d R_L R_s_on R_s_off R_c R_d_on R_d_off R_o V_i V_d_on u_d : ℝ)
    (hL : L ≠ 0) (hLs : L_s ≠ 0) (hLc : L_c ≠ 0)
    (hCs : C_s ≠ 0) (hCd : C_d ≠ 0)
    (hRs : switchResistance R_s_on R_s_off (complementarySwitch u_d) ≠ 0)
    (hRd : switchResistance R_d_on R_d_off u_d ≠ 0)
    (q : Fin 5 → ℝ → ℝ) (t : ℝ) :
    EulerLagrangeEquation
      (hfBoostLagrangian L L_s L_c C C_s C_d V_i (diodeVoltageDrop V_d_on u_d))
      (hfBoostDissipation R_L
        (switchResistance R_s_on R_s_off (complementarySwitch u_d)) R_c
        (switchResistance R_d_on R_d_off u_d) R_o)
      (fun _ => 0) q t ↔
      vecDeriv (hfBoostStateVec C C_s C_d q) t =
        mulVec
          (hfBoostMatrixAComplementary L L_s L_c C C_s C_d R_L
            R_s_on R_s_off R_c R_d_on R_d_off R_o u_d)
          (hfBoostStateVec C C_s C_d q t) +
        mulVec (hfBoostMatrixB L C_d (switchResistance R_d_on R_d_off u_d) u_d)
          (hfConverterInputVec V_i V_d_on) :=
  hfBoost_stateSpace_iff L L_s L_c C C_s C_d R_L
    (switchResistance R_s_on R_s_off (complementarySwitch u_d)) R_c
    (switchResistance R_d_on R_d_off u_d) R_o V_i V_d_on u_d
    hL hLs hLc hCs hCd hRs hRd q t

/-! ## Section 5.2: Joint Intended-Domain Non-Vacuity on Boost Converter Parameters -/

/-- The physical parameter values of the high-fidelity DC-DC boost converter given in Section 5.2
(line 508: $L = 1.6\,\mathrm{mH}$, $L_s = 20\,\mathrm{nH}$, $L_c = 100\,\mathrm{pH}$,
$C = 42\,\mu\mathrm{F}$, $C_s = 200\,\mathrm{pF}$, $C_d = 15\,\mathrm{mF}$, $R_L = 0.1\,\Omega$,
$R_{s,\mathrm{on}} = 0.2\,\Omega$, $R_{s,\mathrm{off}} = 2\,\mathrm{M}\Omega$,
$R_c = 0.4\,\Omega$, $R_{d,\mathrm{on}} = 50\,\mathrm{m}\Omega$,
$R_{d,\mathrm{off}} = 40\,\mathrm{M}\Omega$, $V_i = 10\,\mathrm{V}$, with $R_o = 10\,\Omega$ and
$V_{d,\mathrm{on}} = 0.7\,\mathrm{V}$) simultaneously satisfy all non-degeneracy hypotheses and
admit smooth ($C^\infty$) trajectories satisfying both the Euler-Lagrange equations and the 6D
complementary state-space ODE in both switching modes $u_d \in \{0, 1\}$. -/
theorem hfBoost_sec52_hypotheses_nonvacuous :
    ∃ (L L_s L_c C C_s C_d R_L R_s_on R_s_off R_c R_d_on R_d_off R_o V_i V_d_on : ℝ),
      L = 1.6e-3 ∧ L_s = 20e-9 ∧ L_c = 100e-12 ∧
      C = 42e-6 ∧ C_s = 200e-12 ∧ C_d = 15e-3 ∧
      R_L = 0.1 ∧ R_s_on = 0.2 ∧ R_s_off = 2e6 ∧
      R_c = 0.4 ∧ R_d_on = 50e-3 ∧ R_d_off = 40e6 ∧
      R_o = 10 ∧ V_i = 10 ∧ V_d_on = 0.7 ∧
      0 < L ∧ 0 < L_s ∧ 0 < L_c ∧ 0 < C ∧ 0 < C_s ∧ 0 < C_d ∧ 0 < R_o ∧
      ∀ u_d : ℝ, (u_d = 0 ∨ u_d = 1) →
        0 < switchResistance R_s_on R_s_off (complementarySwitch u_d) ∧
        0 < switchResistance R_d_on R_d_off u_d ∧
        ∃ q : Fin 5 → ℝ → ℝ,
          (∀ i, ContDiff ℝ (⊤ : ℕ∞) (q i)) ∧
          EulerLagrangeEquation
            (hfBoostLagrangian L L_s L_c C C_s C_d V_i (diodeVoltageDrop V_d_on u_d))
            (hfBoostDissipation R_L
              (switchResistance R_s_on R_s_off (complementarySwitch u_d)) R_c
              (switchResistance R_d_on R_d_off u_d) R_o)
            (fun _ => 0) q 0 ∧
          vecDeriv (hfBoostStateVec C C_s C_d q) 0 =
            mulVec
              (hfBoostMatrixAComplementary L L_s L_c C C_s C_d R_L
                R_s_on R_s_off R_c R_d_on R_d_off R_o u_d)
              (hfBoostStateVec C C_s C_d q 0) +
            mulVec (hfBoostMatrixB L C_d (switchResistance R_d_on R_d_off u_d) u_d)
              (hfConverterInputVec V_i V_d_on) := by
  refine ⟨1.6e-3, 20e-9, 100e-12, 42e-6, 200e-12, 15e-3, 0.1, 0.2, 2e6, 0.4, 50e-3, 40e6,
    10, 10, 0.7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro u_d hu
  have hRs_pos : 0 < switchResistance 0.2 2e6 (complementarySwitch u_d) :=
    switchResistance_pos (by norm_num) (by norm_num) (complementarySwitch_binary hu)
  have hRd_pos : 0 < switchResistance 50e-3 40e6 u_d :=
    switchResistance_pos (by norm_num) (by norm_num) hu
  have hRs_ne : switchResistance 0.2 2e6 (complementarySwitch u_d) ≠ 0 := ne_of_gt hRs_pos
  have hRd_ne : switchResistance 50e-3 40e6 u_d ≠ 0 := ne_of_gt hRd_pos
  refine ⟨hRs_pos, hRd_pos,
    quadTraj ![0, 0, 0, 0, 0]
      ![0, 0, 0, 0, diodeVoltageDrop 0.7 u_d / switchResistance 50e-3 40e6 u_d]
      ![10 / 1.6e-3, 0, 0, 0, 0],
    fun i => contDiff_quadTraj _ _ _ i, ?_, ?_⟩
  · rw [hfBoost_el_iff 1.6e-3 20e-9 100e-12 42e-6 200e-12 15e-3 0.1
      (switchResistance 0.2 2e6 (complementarySwitch u_d)) 0.4
      (switchResistance 50e-3 40e6 u_d) 10 10 (diodeVoltageDrop 0.7 u_d)
      (by norm_num) (by norm_num) (by norm_num) hRs_ne hRd_ne]
    simp
  · rw [← hfBoost_complementary_stateSpace_iff 1.6e-3 20e-9 100e-12 42e-6 200e-12 15e-3 0.1
      0.2 2e6 0.4 50e-3 40e6 10 10 0.7 u_d
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hRs_ne hRd_ne,
      hfBoost_el_iff 1.6e-3 20e-9 100e-12 42e-6 200e-12 15e-3 0.1
        (switchResistance 0.2 2e6 (complementarySwitch u_d)) 0.4
        (switchResistance 50e-3 40e6 u_d) 10 10 (diodeVoltageDrop 0.7 u_d)
        (by norm_num) (by norm_num) (by norm_num) hRs_ne hRd_ne]
    simp

end Papers.arxiv_2406_09826

end
