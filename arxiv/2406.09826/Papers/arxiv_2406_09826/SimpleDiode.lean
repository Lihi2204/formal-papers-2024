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

public import Papers.arxiv_2406_09826.EulerLagrange

/-!
# Simple Diode Circuit: Switch-Independent vs. Switch-Dependent EL Modelling

Formalizes the simple diode circuit analysis of Section 2 of `arXiv:2406.09826v1` (*Some
contributions to Lagrangian modelling of Power Converters* by M. U. Munieeb, S. S. Sofi,
F. Bashir, M. U. Hassan, and S. A. Nahvi) under standard Lean axioms:

1. **Conventional switch-independent EL formulation (Figure 2, Eqs. 4–10, lines 157–190)**:
   Magnetic co-energy, electric field energy, forcing vector, Lagrangian, and Rayleigh dissipation
   (Eqs. 4–7), derivation of the Euler-Lagrange ODEs (Eqs. 8–9), and equivalence with the $2 \times
   2$ switched state-space representation (Eq. 10) stated using the componentwise state time
   derivative `vecDeriv (diodeStateVec C q) t`.
2. **Mode-by-mode analysis ($u = 1$, Eqs. 11–13; $u = 0$, Eqs. 14–16, lines 192–209)**:
   Verification that Eq. (10) agrees with the mode-$1$ Euler-Lagrange equations at $u = 1$, whereas
   for arbitrary positive circuit parameters there exist smooth ($C^\infty$) solutions of the
   mode-$0$ Euler-Lagrange equations that violate Eq. (10) at $u = 0$.
3. **Unified switch-dependent EL formulation and descriptor model (Eqs. 17–23, lines 210–244)**:
   Switch-dependent energies, Lagrangian, and dissipation (Eqs. 17–20), derivation of Eqs. (21)–(22)
   and the descriptor state-space representation (Eq. 23) for $u \in \{0, 1\}$, agreement of
   Eq. (23) with both mode-$1$ and mode-$0$ dynamics, proof that Eq. (23) at $u = 0$ does not
   imply $\dot{q}_L = 0$ (line 241), and joint intended-domain non-vacuity for both modes.

## Main declarations

* `Papers.«arxiv-2406.09826».diode_conventional_el_iff`: Eqs. (8)–(9) from Eqs. (4)–(7).
* `Papers.«arxiv-2406.09826».diode_conventional_stateSpace_iff`: Eq. (10) from Eqs. (8)–(9).
* `Papers.«arxiv-2406.09826».diode_conventional_modeOne_iff_modeOne_el`: Agreement of Eq. (10)
  with mode-$1$ EL equations at $u = 1$.
* `Papers.«arxiv-2406.09826».diode_conventional_modeZero_disagrees_modeZero_el`: Smooth
  counterexample showing Eq. (10) disagrees with mode-$0$ EL equations at $u = 0$.
* `Papers.«arxiv-2406.09826».diode_switched_el_iff`: Eqs. (21)–(22) from Eqs. (17)–(20).
* `Papers.«arxiv-2406.09826».diode_descriptor_stateSpace_iff`: Descriptor model Eq. (23) from
  Eqs. (17)–(20) for $u \in \{0, 1\}$.
* `Papers.«arxiv-2406.09826».diode_descriptor_modeZero_unconstrained_dqL`: Eq. (23) at $u = 0$
  admits smooth solutions with $\dot{q}_L(0) \ne 0$ (line 241).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_09826

open Matrix

/-! ## Section 2.2: Simple Diode Circuit — Switch-Independent EL Formulation (Eqs. 4–10) -/

/-- Magnetic co-energy $\mathcal{T}(q, \dot{q}) = \frac{1}{2} L_s \dot{q}_L^2$ for the simple
diode circuit of Figure 2 under the conventional switch-independent formulation (Section 2,
Eq. 4, line 159), with coordinates $(q_0, q_1) = (q_L, q_C)$. -/
def diodeKineticConventional (L_s : ℝ) (_q dq : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * L_s * (dq 0) ^ 2

/-- Electric field energy $\mathcal{V}(q) = \frac{q_C^2}{2C}$ for the simple diode circuit of
Figure 2 (Section 2, Eq. 4, line 159). -/
def diodePotential (C : ℝ) (q : Fin 2 → ℝ) : ℝ :=
  (q 1) ^ 2 / (2 * C)

/-- Generalized forcing vector $\mathcal{F}(q, u) = [u V_i, 0]^T$ for the simple diode circuit of
Figure 2 (Section 2, Eq. 5, `\label{arr}`). -/
def diodeForcing (V_i u : ℝ) (_q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![u * V_i, 0]

/-- Conventional switch-independent Lagrangian
$\mathcal{L}(q, \dot{q}) = \frac{1}{2} L_s \dot{q}_L^2 - \frac{q_C^2}{2C}$ for the simple diode
circuit of Figure 2 (Section 2, Eq. 6, `\label{eel}`). -/
def diodeLagrangianConventional (L_s C : ℝ) (q dq : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * L_s * (dq 0) ^ 2 - (q 1) ^ 2 / (2 * C)

/-- Rayleigh dissipation function
$\mathcal{D}(\dot{q}, u) = \frac{1}{2}(\dot{q}_L^2 R_s + (u \dot{q}_L - \dot{q}_C)^2 R)$ for the
simple diode circuit of Figure 2 under the conventional formulation (Section 2, Eq. 7,
`\label{diss}`). -/
def diodeDissipationConventional (R_s R u : ℝ) (dq : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * ((dq 0) ^ 2 * R_s + (u * dq 0 - dq 1) ^ 2 * R)

@[simp]
theorem diodeLagrangianConventional_eq_lagrangianFromEnergy (L_s C : ℝ)
    (q dq : Fin 2 → ℝ) :
    diodeLagrangianConventional L_s C q dq =
      lagrangianFromEnergy (diodeKineticConventional L_s) (diodePotential C) q dq :=
  rfl

@[simp]
theorem partialVel_diodeLagrangianConventional_zero (L_s C : ℝ) (q dq : Fin 2 → ℝ) :
    partialVel (diodeLagrangianConventional L_s C) 0 q dq = L_s * dq 0 := by
  rw [partialVel_of_quadratic _ 0 q dq ((1 / 2) * L_s) 0 (-(q 1) ^ 2 / (2 * C))]
  · ring
  · intro s; simp [diodeLagrangianConventional]; ring

@[simp]
theorem partialVel_diodeLagrangianConventional_one (L_s C : ℝ) (q dq : Fin 2 → ℝ) :
    partialVel (diodeLagrangianConventional L_s C) 1 q dq = 0 := by
  rw [partialVel_of_quadratic _ 1 q dq 0 0
    ((1 / 2) * L_s * (dq 0) ^ 2 - (q 1) ^ 2 / (2 * C))]
  · ring
  · intro s; simp [diodeLagrangianConventional, show (0 : Fin 2) ≠ 1 by decide]

@[simp]
theorem partialPos_diodeLagrangianConventional_zero (L_s C : ℝ) (q dq : Fin 2 → ℝ) :
    partialPos (diodeLagrangianConventional L_s C) 0 q dq = 0 := by
  rw [partialPos_of_quadratic _ 0 q dq 0 0
    ((1 / 2) * L_s * (dq 0) ^ 2 - (q 1) ^ 2 / (2 * C))]
  · ring
  · intro s; simp [diodeLagrangianConventional, show (1 : Fin 2) ≠ 0 by decide]

@[simp]
theorem partialPos_diodeLagrangianConventional_one (L_s C : ℝ) (q dq : Fin 2 → ℝ) :
    partialPos (diodeLagrangianConventional L_s C) 1 q dq = -q 1 / C := by
  rw [partialPos_of_quadratic _ 1 q dq (-1 / (2 * C)) 0 ((1 / 2) * L_s * (dq 0) ^ 2)]
  · ring
  · intro s; simp [diodeLagrangianConventional]; ring

@[simp]
theorem coordPartial_diodeDissipationConventional_zero (R_s R u : ℝ) (dq : Fin 2 → ℝ) :
    coordPartial (diodeDissipationConventional R_s R u) 0 dq =
      (R_s + u ^ 2 * R) * dq 0 - u * R * dq 1 := by
  rw [coordPartial_of_quadratic _ 0 dq ((1 / 2) * (R_s + u ^ 2 * R))
    (-u * R * dq 1) ((1 / 2) * (dq 1) ^ 2 * R)]
  · ring
  · intro s; simp [diodeDissipationConventional, show (1 : Fin 2) ≠ 0 by decide]; ring

@[simp]
theorem coordPartial_diodeDissipationConventional_one (R_s R u : ℝ) (dq : Fin 2 → ℝ) :
    coordPartial (diodeDissipationConventional R_s R u) 1 dq =
      -(u * dq 0 - dq 1) * R := by
  rw [coordPartial_of_quadratic _ 1 dq ((1 / 2) * R) (-u * R * dq 0)
    ((1 / 2) * ((dq 0) ^ 2 * R_s + (u * dq 0) ^ 2 * R))]
  · ring
  · intro s; simp [diodeDissipationConventional, show (0 : Fin 2) ≠ 1 by decide]; ring

/-- Substituting the conventional Lagrangian (Eq. 6) and Rayleigh dissipation function (Eq. 7)
into the Euler-Lagrange equations yields Eqs. (8)–(9) (`\label{x1}`, `\label{xz}`, lines 173–177):
$$L_s \ddot{q}_L = -(R_s + u^2 R)\dot{q}_L + u R \dot{q}_C + u V_i,
  \qquad \frac{q_C}{C} = (u \dot{q}_L - \dot{q}_C) R.$$ -/
theorem diode_conventional_el_iff (L_s C R_s R V_i u : ℝ)
    (q : Fin 2 → ℝ → ℝ) (t : ℝ) :
    EulerLagrangeEquation (diodeLagrangianConventional L_s C)
      (diodeDissipationConventional R_s R u) (diodeForcing V_i u) q t ↔
      L_s * accAt q t 0 =
        -(R_s + u ^ 2 * R) * velAt q t 0 + u * R * velAt q t 1 + u * V_i ∧
      posAt q t 1 / C = (u * velAt q t 0 - velAt q t 1) * R := by
  rw [eulerLagrangeEquation_iff, Fin.forall_fin_two]
  have h0 : eulerLagrangeLHS (diodeLagrangianConventional L_s C) q 0 t =
      L_s * accAt q t 0 := by simp [eulerLagrangeLHS_def]
  have h1 : eulerLagrangeLHS (diodeLagrangianConventional L_s C) q 1 t =
      posAt q t 1 / C := by simp [eulerLagrangeLHS_def]; ring
  have hr0 : eulerLagrangeRHS (diodeDissipationConventional R_s R u)
      (diodeForcing V_i u) q 0 t =
      -(R_s + u ^ 2 * R) * velAt q t 0 + u * R * velAt q t 1 + u * V_i := by
    simp [eulerLagrangeRHS_def, diodeForcing]; ring
  have hr1 : eulerLagrangeRHS (diodeDissipationConventional R_s R u)
      (diodeForcing V_i u) q 1 t = (u * velAt q t 0 - velAt q t 1) * R := by
    simp [eulerLagrangeRHS_def, diodeForcing]; ring
  rw [h0, h1, hr0, hr1]

/-- State vector $\mathbf{x}(t) = [\dot{q}_L(t), \frac{q_C(t)}{C}]^T$ for the simple diode circuit
of Figure 2 (Section 2, Eqs. 10 and 23). -/
def diodeStateVec (C : ℝ) (q : Fin 2 → ℝ → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ![velAt q t 0, posAt q t 1 / C]

/-- Componentwise time derivative of the diode state vector equals
$[\ddot{q}_L(t), \frac{\dot{q}_C(t)}{C}]^T$. -/
@[simp]
theorem vecDeriv_diodeStateVec (C : ℝ) (q : Fin 2 → ℝ → ℝ) (t : ℝ) :
    vecDeriv (diodeStateVec C q) t = ![accAt q t 0, velAt q t 1 / C] := by
  ext i
  fin_cases i
  · simp [diodeStateVec]
  · simp [diodeStateVec, deriv_div_const]

/-- State matrix $\begin{bmatrix} -\frac{R_s}{L_s} & -\frac{u}{L_s} \\ \frac{u}{C} & -\frac{1}{RC}
\end{bmatrix}$ of the conventional switched state-space representation (Section 2, Eq. 10,
`\label{xx}`). -/
def diodeConventionalMatrixA (R_s L_s R C u : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ![![-R_s / L_s, -u / L_s], ![u / C, -1 / (R * C)]]

/-- Input vector $\begin{bmatrix} \frac{u}{L_s} \\ 0 \end{bmatrix}$ of the switched state-space
representations (Section 2, Eqs. 10 and 23). -/
def diodeInputVecB (L_s u : ℝ) : Fin 2 → ℝ :=
  ![u / L_s, 0]

/-- Substituting $\dot{q}_C$ from Eq. (9) into Eq. (8) and rearranging yields the switched
state-space model Eq. (10) (`\label{xx}`, lines 178–189):
$$\frac{d}{dt}\begin{bmatrix} \dot{q}_L \\ \frac{q_C}{C} \end{bmatrix}
  = \begin{bmatrix} -\frac{R_s}{L_s} & -\frac{u}{L_s} \\ \frac{u}{C} & -\frac{1}{RC} \end{bmatrix}
    \begin{bmatrix} \dot{q}_L \\ \frac{q_C}{C} \end{bmatrix}
    + \begin{bmatrix} \frac{u}{L_s} \\ 0 \end{bmatrix} V_i.$$ -/
theorem diode_conventional_stateSpace_iff (L_s C R_s R V_i u : ℝ)
    (hL : L_s ≠ 0) (hC : C ≠ 0) (hR : R ≠ 0) (q : Fin 2 → ℝ → ℝ) (t : ℝ) :
    (L_s * accAt q t 0 =
        -(R_s + u ^ 2 * R) * velAt q t 0 + u * R * velAt q t 1 + u * V_i ∧
      posAt q t 1 / C = (u * velAt q t 0 - velAt q t 1) * R) ↔
      vecDeriv (diodeStateVec C q) t =
        mulVec (diodeConventionalMatrixA R_s L_s R C u) (diodeStateVec C q t) +
          V_i • diodeInputVecB L_s u := by
  rw [vecDeriv_diodeStateVec, funext_iff, Fin.forall_fin_two]
  simp only [diodeStateVec, diodeConventionalMatrixA, diodeInputVecB,
    mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨h1, h2⟩
    have hqC : velAt q t 1 * R = u * velAt q t 0 * R - posAt q t 1 / C := by linarith
    constructor
    · calc accAt q t 0
          = (L_s * accAt q t 0) / L_s := by field_simp [hL]
        _ = (-(R_s + u ^ 2 * R) * velAt q t 0 + u * (velAt q t 1 * R) + u * V_i) / L_s := by
            rw [h1]; ring
        _ = (-(R_s + u ^ 2 * R) * velAt q t 0 +
              u * (u * velAt q t 0 * R - posAt q t 1 / C) + u * V_i) / L_s := by
            rw [hqC]
        _ = -R_s / L_s * velAt q t 0 + -u / L_s * (posAt q t 1 / C) + V_i * (u / L_s) := by
            field_simp [hL]; ring
    · field_simp [hC, hR] at h2 ⊢
      linarith
  · rintro ⟨h1, h2⟩
    have h2' : posAt q t 1 / C = (u * velAt q t 0 - velAt q t 1) * R := by
      field_simp [hC, hR] at h2 ⊢
      linarith
    refine ⟨?_, h2'⟩
    rw [h1, h2']
    field_simp [hL]
    ring

/-! ## Section 2.3: Mode-by-Mode Analysis ($u = 1$ vs. $u = 0$, Eqs. 11–16) -/

/-- Magnetic co-energy $\mathcal{T}_{u=1}(q, \dot{q}) = \frac{1}{2} L_s \dot{q}_L^2$ for the
conducting diode mode $u = 1$ (Section 2, Eq. 11, line 196). -/
def diodeKineticModeOne (L_s : ℝ) (_q dq : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * L_s * (dq 0) ^ 2

/-- Forcing vector $\mathcal{F}_{u=1}(q) = [V_i, 0]^T$ for the conducting diode mode $u = 1$
(Section 2, Eq. 11, line 196). -/
def diodeForcingModeOne (V_i : ℝ) (_q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![V_i, 0]

/-- Lagrangian $\mathcal{L}_{u=1}(q, \dot{q}) = \frac{1}{2} L_s \dot{q}_L^2 - \frac{q_C^2}{2C}$
for the conducting diode mode $u = 1$ (Section 2, Eq. 12, line 199). -/
def diodeLagrangianModeOne (L_s C : ℝ) (q dq : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * L_s * (dq 0) ^ 2 - (q 1) ^ 2 / (2 * C)

/-- Rayleigh dissipation function
$\mathcal{D}_{u=1}(\dot{q}) = \frac{1}{2}(\dot{q}_L^2 R_s + (\dot{q}_L - \dot{q}_C)^2 R)$ for the
conducting diode mode $u = 1$ (Section 2, Eq. 13, line 200). -/
def diodeDissipationModeOne (R_s R : ℝ) (dq : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * ((dq 0) ^ 2 * R_s + (dq 0 - dq 1) ^ 2 * R)

/-- At $u = 1$, the conventional formulation (Eqs. 4–7) coincides identically with the mode-$1$
expressions (Eqs. 11–13). -/
theorem diodeConventional_at_one (L_s C R_s R V_i : ℝ) :
    diodeLagrangianConventional L_s C = diodeLagrangianModeOne L_s C ∧
    diodeDissipationConventional R_s R 1 = diodeDissipationModeOne R_s R ∧
    diodeForcing V_i 1 = diodeForcingModeOne V_i := by
  refine ⟨rfl, ?_, ?_⟩
  · ext dq; simp [diodeDissipationConventional, diodeDissipationModeOne]
  · ext q i; fin_cases i <;> simp [diodeForcing, diodeForcingModeOne]

/-- At $u = 1$, the conventional state-space model (Eq. 10) is equivalent to the conducting-mode
Euler-Lagrange equations (Eqs. 11–13) (Section 2, line 190). -/
theorem diode_conventional_modeOne_iff_modeOne_el (L_s C R_s R V_i : ℝ)
    (hL : L_s ≠ 0) (hC : C ≠ 0) (hR : R ≠ 0) (q : Fin 2 → ℝ → ℝ) (t : ℝ) :
    EulerLagrangeEquation (diodeLagrangianModeOne L_s C)
      (diodeDissipationModeOne R_s R) (diodeForcingModeOne V_i) q t ↔
      vecDeriv (diodeStateVec C q) t =
        mulVec (diodeConventionalMatrixA R_s L_s R C 1) (diodeStateVec C q t) +
          V_i • diodeInputVecB L_s 1 := by
  obtain ⟨hLag, hDis, hFor⟩ := diodeConventional_at_one L_s C R_s R V_i
  rw [← hLag, ← hDis, ← hFor, diode_conventional_el_iff,
    diode_conventional_stateSpace_iff L_s C R_s R V_i 1 hL hC hR]

/-- Magnetic co-energy $\mathcal{T}_{u=0}(q, \dot{q}) = 0$ for the non-conducting diode mode
$u = 0$ (Section 2, Eq. 14, `\label{a1}`, line 204). -/
def diodeKineticModeZero (_q _dq : Fin 2 → ℝ) : ℝ := 0

/-- Forcing vector $\mathcal{F}_{u=0}(q) = [0, 0]^T$ for the non-conducting diode mode $u = 0$
(Section 2, Eq. 14, `\label{a1}`, line 204). -/
def diodeForcingModeZero (_q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![0, 0]

/-- Lagrangian $\mathcal{L}_{u=0}(q, \dot{q}) = -\frac{q_C^2}{2C}$ for the non-conducting diode
mode $u = 0$ (Section 2, Eq. 15, `\label{a2}`, line 207). -/
def diodeLagrangianModeZero (C : ℝ) (q _dq : Fin 2 → ℝ) : ℝ :=
  -(q 1) ^ 2 / (2 * C)

/-- Rayleigh dissipation function $\mathcal{D}_{u=0}(\dot{q}) = \frac{1}{2} \dot{q}_C^2 R$ for
the non-conducting diode mode $u = 0$ (Section 2, Eq. 16, `\label{a3}`, line 208). -/
def diodeDissipationModeZero (R : ℝ) (dq : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * (dq 1) ^ 2 * R

@[simp]
theorem partialVel_diodeLagrangianModeZero (C : ℝ) (i : Fin 2) (q dq : Fin 2 → ℝ) :
    partialVel (diodeLagrangianModeZero C) i q dq = 0 :=
  coordPartial_const (-(q 1) ^ 2 / (2 * C)) i dq

@[simp]
theorem partialPos_diodeLagrangianModeZero_zero (C : ℝ) (q dq : Fin 2 → ℝ) :
    partialPos (diodeLagrangianModeZero C) 0 q dq = 0 := by
  rw [partialPos_of_quadratic _ 0 q dq 0 0 (-(q 1) ^ 2 / (2 * C))]
  · ring
  · intro s; simp [diodeLagrangianModeZero, show (1 : Fin 2) ≠ 0 by decide]

@[simp]
theorem partialPos_diodeLagrangianModeZero_one (C : ℝ) (q dq : Fin 2 → ℝ) :
    partialPos (diodeLagrangianModeZero C) 1 q dq = -q 1 / C := by
  rw [partialPos_of_quadratic _ 1 q dq (-1 / (2 * C)) 0 0]
  · ring
  · intro s; simp [diodeLagrangianModeZero]; ring

@[simp]
theorem coordPartial_diodeDissipationModeZero_zero (R : ℝ) (dq : Fin 2 → ℝ) :
    coordPartial (diodeDissipationModeZero R) 0 dq = 0 := by
  rw [coordPartial_of_quadratic _ 0 dq 0 0 ((1 / 2) * (dq 1) ^ 2 * R)]
  · ring
  · intro s; simp [diodeDissipationModeZero, show (1 : Fin 2) ≠ 0 by decide]

@[simp]
theorem coordPartial_diodeDissipationModeZero_one (R : ℝ) (dq : Fin 2 → ℝ) :
    coordPartial (diodeDissipationModeZero R) 1 dq = dq 1 * R := by
  rw [coordPartial_of_quadratic _ 1 dq ((1 / 2) * R) 0 0]
  · ring
  · intro s; simp [diodeDissipationModeZero]; ring

/-- The Euler-Lagrange equations for the open-diode mode $u = 0$ (Eqs. 14–16) reduce to the
capacitor discharge equation $\frac{q_C}{C} = -\dot{q}_C R$ with an identically zero first
equation (Section 2, lines 203–209 and 241). -/
theorem diode_modeZero_el_iff (C R : ℝ) (q : Fin 2 → ℝ → ℝ) (t : ℝ) :
    EulerLagrangeEquation (diodeLagrangianModeZero C)
      (diodeDissipationModeZero R) diodeForcingModeZero q t ↔
      posAt q t 1 / C = -velAt q t 1 * R := by
  rw [eulerLagrangeEquation_iff, Fin.forall_fin_two]
  simp only [eulerLagrangeLHS_def, eulerLagrangeRHS_def, diodeForcingModeZero,
    partialVel_diodeLagrangianModeZero, deriv_const, partialPos_diodeLagrangianModeZero_zero,
    partialPos_diodeLagrangianModeZero_one, coordPartial_diodeDissipationModeZero_zero,
    coordPartial_diodeDissipationModeZero_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    posAt_apply, velAt_apply]
  constructor
  · rintro ⟨_, h⟩; ring_nf at h ⊢; linarith
  · intro h; refine ⟨by ring, ?_⟩; ring_nf at h ⊢; linarith

/-- At $u = 0$, the conventional switch-independent model (Eq. 10) imposes the spurious inductor
equation $\ddot{q}_L = -\frac{R_s}{L_s} \dot{q}_L$ (Section 2, line 190). -/
theorem diode_conventional_modeZero_first_eq (R_s L_s R C V_i : ℝ)
    (q : Fin 2 → ℝ → ℝ) (t : ℝ) :
    (mulVec (diodeConventionalMatrixA R_s L_s R C 0) (diodeStateVec C q t) +
      V_i • diodeInputVecB L_s 0) 0 = -R_s / L_s * velAt q t 0 := by
  simp [diodeConventionalMatrixA, diodeStateVec, diodeInputVecB, mulVec, dotProduct]

/-- For any positive circuit parameters $L_s, C, R_s, R > 0$, there exists a smooth ($C^\infty$)
trajectory satisfying the open-diode mode-$0$ Euler-Lagrange equations (Eqs. 14–16) at $t = 0$
that violates the conventional switch-independent state-space model (Eq. 10) at $u = 0$
(Section 2, line 190). -/
theorem diode_conventional_modeZero_disagrees_modeZero_el (L_s C R_s R V_i : ℝ)
    (hL : 0 < L_s) (hRs : 0 < R_s) :
    ∃ q : Fin 2 → ℝ → ℝ,
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (q i)) ∧
      EulerLagrangeEquation (diodeLagrangianModeZero C)
        (diodeDissipationModeZero R) diodeForcingModeZero q 0 ∧
      vecDeriv (diodeStateVec C q) 0 ≠
        mulVec (diodeConventionalMatrixA R_s L_s R C 0) (diodeStateVec C q 0) +
          V_i • diodeInputVecB L_s 0 := by
  refine ⟨quadTraj ![0, 0] ![1, 0] ![0, 0], fun i => contDiff_quadTraj _ _ _ i, ?_, ?_⟩
  · rw [diode_modeZero_el_iff]
    simp
  · intro heq
    have h0 := congrFun heq 0
    rw [vecDeriv_diodeStateVec, diode_conventional_modeZero_first_eq] at h0
    simp only [Matrix.cons_val_zero, accAt_quadTraj_zero, velAt_quadTraj_zero, mul_one] at h0
    have hneg : -R_s / L_s < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hRs) hL
    linarith

/-! ## Section 2.4: Unified Switch-Dependent EL Formulation and Descriptor Model (Eqs. 17–23) -/

/-- Switch-dependent magnetic co-energy
$\mathcal{T}(q, \dot{q}, u) = \frac{1}{2} L_s (u \dot{q}_L)^2$ for the simple diode circuit
(Section 2, Eq. 17, line 212). -/
def diodeKineticSwitched (L_s u : ℝ) (_q dq : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * L_s * (u * dq 0) ^ 2

/-- Switch-dependent Lagrangian
$\mathcal{L}(q, \dot{q}, u) = \frac{1}{2} L_s (u \dot{q}_L)^2 - \frac{q_C^2}{2C}$ for the simple
diode circuit (Section 2, Eq. 19, `\label{ab}`, line 216). -/
def diodeLagrangianSwitched (L_s C u : ℝ) (q dq : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * L_s * (u * dq 0) ^ 2 - (q 1) ^ 2 / (2 * C)

/-- Switch-dependent Rayleigh dissipation function
$\mathcal{D}(\dot{q}, u) = \frac{1}{2}((u \dot{q}_L)^2 R_s + (u \dot{q}_L - \dot{q}_C)^2 R)$ for
the simple diode circuit (Section 2, Eq. 20, `\label{ac}`, line 217). -/
def diodeDissipationSwitched (R_s R u : ℝ) (dq : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * ((u * dq 0) ^ 2 * R_s + (u * dq 0 - dq 1) ^ 2 * R)

theorem diodeDissipationSwitched_def (R_s R u : ℝ) (dq : Fin 2 → ℝ) :
    diodeDissipationSwitched R_s R u dq =
      (1 / 2) * ((u * dq 0) ^ 2 * R_s + (u * dq 0 - dq 1) ^ 2 * R) := rfl

theorem diodeLagrangianSwitched_eq_lagrangianFromEnergy (L_s C u : ℝ)
    (q dq : Fin 2 → ℝ) :
    diodeLagrangianSwitched L_s C u q dq =
      lagrangianFromEnergy (diodeKineticSwitched L_s u) (diodePotential C) q dq :=
  rfl

/-- At $u = 1$, the unified switch-dependent Lagrangian and dissipation (Eqs. 17–20) coincide
with the mode-$1$ expressions (Eqs. 11–13). -/
theorem diodeSwitched_at_one (L_s C R_s R V_i : ℝ) (q dq : Fin 2 → ℝ) :
    diodeKineticSwitched L_s 1 q dq = diodeKineticModeOne L_s q dq ∧
    diodeLagrangianSwitched L_s C 1 q dq = diodeLagrangianModeOne L_s C q dq ∧
    diodeDissipationSwitched R_s R 1 dq = diodeDissipationModeOne R_s R dq ∧
    diodeForcing V_i 1 q = diodeForcingModeOne V_i q := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [diodeKineticSwitched, diodeKineticModeOne, diodeLagrangianSwitched,
      diodeLagrangianModeOne, diodeDissipationSwitched, diodeDissipationModeOne,
      diodeForcing, diodeForcingModeOne]

/-- At $u = 0$, the unified switch-dependent Lagrangian and dissipation (Eqs. 17–20) coincide
with the mode-$0$ expressions (Eqs. 14–16). -/
theorem diodeSwitched_at_zero (L_s C R_s R V_i : ℝ) (q dq : Fin 2 → ℝ) :
    diodeKineticSwitched L_s 0 q dq = diodeKineticModeZero q dq ∧
    diodeLagrangianSwitched L_s C 0 q dq = diodeLagrangianModeZero C q dq ∧
    diodeDissipationSwitched R_s R 0 dq = diodeDissipationModeZero R dq ∧
    diodeForcing V_i 0 q = diodeForcingModeZero q := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [diodeKineticSwitched, diodeKineticModeZero]
  · simp [diodeLagrangianSwitched, diodeLagrangianModeZero]; ring
  · simp [diodeDissipationSwitched, diodeDissipationModeZero]; ring
  · simp [diodeForcing, diodeForcingModeZero]

@[simp]
theorem partialVel_diodeLagrangianSwitched_zero (L_s C u : ℝ) (q dq : Fin 2 → ℝ) :
    partialVel (diodeLagrangianSwitched L_s C u) 0 q dq = u ^ 2 * L_s * dq 0 := by
  rw [partialVel_of_quadratic _ 0 q dq ((1 / 2) * L_s * u ^ 2) 0 (-(q 1) ^ 2 / (2 * C))]
  · ring
  · intro s; simp [diodeLagrangianSwitched]; ring

@[simp]
theorem partialVel_diodeLagrangianSwitched_one (L_s C u : ℝ) (q dq : Fin 2 → ℝ) :
    partialVel (diodeLagrangianSwitched L_s C u) 1 q dq = 0 := by
  rw [partialVel_of_quadratic _ 1 q dq 0 0
    ((1 / 2) * L_s * (u * dq 0) ^ 2 - (q 1) ^ 2 / (2 * C))]
  · ring
  · intro s; simp [diodeLagrangianSwitched, show (0 : Fin 2) ≠ 1 by decide]

@[simp]
theorem partialPos_diodeLagrangianSwitched_zero (L_s C u : ℝ) (q dq : Fin 2 → ℝ) :
    partialPos (diodeLagrangianSwitched L_s C u) 0 q dq = 0 := by
  rw [partialPos_of_quadratic _ 0 q dq 0 0
    ((1 / 2) * L_s * (u * dq 0) ^ 2 - (q 1) ^ 2 / (2 * C))]
  · ring
  · intro s; simp [diodeLagrangianSwitched, show (1 : Fin 2) ≠ 0 by decide]

@[simp]
theorem partialPos_diodeLagrangianSwitched_one (L_s C u : ℝ) (q dq : Fin 2 → ℝ) :
    partialPos (diodeLagrangianSwitched L_s C u) 1 q dq = -q 1 / C := by
  rw [partialPos_of_quadratic _ 1 q dq (-1 / (2 * C)) 0 ((1 / 2) * L_s * (u * dq 0) ^ 2)]
  · ring
  · intro s; simp [diodeLagrangianSwitched]; ring

@[simp]
theorem coordPartial_diodeDissipationSwitched_zero (R_s R u : ℝ) (dq : Fin 2 → ℝ) :
    coordPartial (diodeDissipationSwitched R_s R u) 0 dq =
      u ^ 2 * dq 0 * R_s + (u ^ 2 * dq 0 - u * dq 1) * R := by
  rw [coordPartial_of_quadratic _ 0 dq ((1 / 2) * u ^ 2 * (R_s + R))
    (-u * R * dq 1) ((1 / 2) * (dq 1) ^ 2 * R)]
  · ring
  · intro s; simp [diodeDissipationSwitched, show (1 : Fin 2) ≠ 0 by decide]; ring

@[simp]
theorem coordPartial_diodeDissipationSwitched_one (R_s R u : ℝ) (dq : Fin 2 → ℝ) :
    coordPartial (diodeDissipationSwitched R_s R u) 1 dq =
      -(u * dq 0 - dq 1) * R := by
  rw [coordPartial_of_quadratic _ 1 dq ((1 / 2) * R) (-u * R * dq 0)
    ((1 / 2) * ((u * dq 0) ^ 2 * R_s + (u * dq 0) ^ 2 * R))]
  · ring
  · intro s; simp [diodeDissipationSwitched, show (0 : Fin 2) ≠ 1 by decide]; ring

/-- Substituting the switch-dependent expressions (Eqs. 17–20) into the Euler-Lagrange equations
yields Eqs. (21)–(22) (`\label{x2}`, `\label{x3}`, lines 219–223):
$$u^2 L_s \ddot{q}_L = -u^2 \dot{q}_L R_s + (-u^2 \dot{q}_L + u \dot{q}_C) R + u V_i,
  \qquad \frac{q_C}{C} = (u \dot{q}_L - \dot{q}_C) R.$$ -/
theorem diode_switched_el_iff (L_s C R_s R V_i u : ℝ)
    (q : Fin 2 → ℝ → ℝ) (t : ℝ) :
    EulerLagrangeEquation (diodeLagrangianSwitched L_s C u)
      (diodeDissipationSwitched R_s R u) (diodeForcing V_i u) q t ↔
      u ^ 2 * L_s * accAt q t 0 =
        -u ^ 2 * velAt q t 0 * R_s +
          (-u ^ 2 * velAt q t 0 + u * velAt q t 1) * R + u * V_i ∧
      posAt q t 1 / C = (u * velAt q t 0 - velAt q t 1) * R := by
  rw [eulerLagrangeEquation_iff, Fin.forall_fin_two]
  have h0 : eulerLagrangeLHS (diodeLagrangianSwitched L_s C u) q 0 t =
      u ^ 2 * L_s * accAt q t 0 := by simp [eulerLagrangeLHS_def]
  have h1 : eulerLagrangeLHS (diodeLagrangianSwitched L_s C u) q 1 t =
      posAt q t 1 / C := by simp [eulerLagrangeLHS_def]; ring
  have hr0 : eulerLagrangeRHS (diodeDissipationSwitched R_s R u)
      (diodeForcing V_i u) q 0 t =
      -u ^ 2 * velAt q t 0 * R_s +
        (-u ^ 2 * velAt q t 0 + u * velAt q t 1) * R + u * V_i := by
    simp [eulerLagrangeRHS_def, diodeForcing]; ring
  have hr1 : eulerLagrangeRHS (diodeDissipationSwitched R_s R u)
      (diodeForcing V_i u) q 1 t = (u * velAt q t 0 - velAt q t 1) * R := by
    simp [eulerLagrangeRHS_def, diodeForcing]; ring
  rw [h0, h1, hr0, hr1]

/-- Descriptor matrix $\begin{bmatrix} u & 0 \\ 0 & 1 \end{bmatrix}$ of the switch-dependent
descriptor state-space model (Section 2, Eq. 23, `\label{x4}`). -/
def diodeDescriptorMatrixE (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![u, 0], ![0, 1]]

/-- State matrix $\begin{bmatrix} -\frac{u R_s}{L_s} & -\frac{u}{L_s} \\ \frac{u}{C} &
-\frac{1}{RC} \end{bmatrix}$ of the switch-dependent descriptor state-space model (Section 2,
Eq. 23, `\label{x4}`). -/
def diodeDescriptorMatrixA (R_s L_s R C u : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ![![-(u * R_s) / L_s, -u / L_s], ![u / C, -1 / (R * C)]]

/-- For a binary switching function $u \in \{0, 1\}$, we have $u^2 = u$ (Section 2, line 239). -/
theorem sq_eq_self_of_binary {u : ℝ} (hu : u = 0 ∨ u = 1) : u ^ 2 = u := by
  rcases hu with rfl | rfl <;> norm_num

/-- Substituting $\dot{q}_C$ from Eq. (22) into Eq. (21) and using $u^2 = u$ for $u \in \{0, 1\}$
yields the switched state-space model in descriptor form Eq. (23) (`\label{x4}`, lines 224–240):
$$\begin{bmatrix} u & 0 \\ 0 & 1 \end{bmatrix}
  \frac{d}{dt}\begin{bmatrix} \dot{q}_L \\ \frac{q_C}{C} \end{bmatrix}
  = \begin{bmatrix} -\frac{u R_s}{L_s} & -\frac{u}{L_s} \\ \frac{u}{C} & -\frac{1}{RC} \end{bmatrix}
    \begin{bmatrix} \dot{q}_L \\ \frac{q_C}{C} \end{bmatrix}
    + \begin{bmatrix} \frac{u}{L_s} \\ 0 \end{bmatrix} V_i.$$ -/
theorem diode_descriptor_stateSpace_iff (L_s C R_s R V_i u : ℝ)
    (hu : u = 0 ∨ u = 1) (hL : L_s ≠ 0) (hC : C ≠ 0) (hR : R ≠ 0)
    (q : Fin 2 → ℝ → ℝ) (t : ℝ) :
    EulerLagrangeEquation (diodeLagrangianSwitched L_s C u)
      (diodeDissipationSwitched R_s R u) (diodeForcing V_i u) q t ↔
      mulVec (diodeDescriptorMatrixE u) (vecDeriv (diodeStateVec C q) t) =
        mulVec (diodeDescriptorMatrixA R_s L_s R C u) (diodeStateVec C q t) +
          V_i • diodeInputVecB L_s u := by
  have hu2 : u ^ 2 = u := sq_eq_self_of_binary hu
  rw [diode_switched_el_iff, hu2, vecDeriv_diodeStateVec, funext_iff, Fin.forall_fin_two]
  simp only [diodeDescriptorMatrixE, diodeDescriptorMatrixA, diodeStateVec,
    diodeInputVecB, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    zero_mul, add_zero, zero_add, one_mul]
  constructor
  · rintro ⟨h1, h2⟩
    have hqC : velAt q t 1 * R = u * velAt q t 0 * R - posAt q t 1 / C := by linarith
    constructor
    · calc u * accAt q t 0
          = (u * L_s * accAt q t 0) / L_s := by field_simp [hL]
        _ = (-u * velAt q t 0 * R_s + (-u * velAt q t 0 * R + u * (velAt q t 1 * R)) +
              u * V_i) / L_s := by rw [h1]; ring
        _ = (-u * velAt q t 0 * R_s +
              (-u * velAt q t 0 * R + u * (u * velAt q t 0 * R - posAt q t 1 / C)) +
              u * V_i) / L_s := by rw [hqC]
        _ = -(u * R_s) / L_s * velAt q t 0 + -u / L_s * (posAt q t 1 / C) +
              V_i * (u / L_s) := by
            rcases hu with rfl | rfl <;> { field_simp [hL]; ring }
    · field_simp [hC, hR] at h2 ⊢
      linarith
  · rintro ⟨h1, h2⟩
    have h2' : posAt q t 1 / C = (u * velAt q t 0 - velAt q t 1) * R := by
      field_simp [hC, hR] at h2 ⊢
      linarith
    refine ⟨?_, h2'⟩
    calc u * L_s * accAt q t 0
        = L_s * (u * accAt q t 0) := by ring
      _ = L_s * (-(u * R_s) / L_s * velAt q t 0 + -u / L_s * (posAt q t 1 / C) +
            V_i * (u / L_s)) := by rw [h1]
      _ = L_s * (-(u * R_s) / L_s * velAt q t 0 +
            -u / L_s * ((u * velAt q t 0 - velAt q t 1) * R) +
            V_i * (u / L_s)) := by rw [h2']
      _ = -u * velAt q t 0 * R_s + (-u ^ 2 * velAt q t 0 + u * velAt q t 1) * R +
            u * V_i := by field_simp [hL]; ring
      _ = -u * velAt q t 0 * R_s + (-u * velAt q t 0 + u * velAt q t 1) * R +
            u * V_i := by rw [hu2]

/-- At $u = 1$, the descriptor model (Eq. 23) coincides with the mode-$1$ Euler-Lagrange
equations (Eqs. 11–13) (Section 2, lines 210–240). -/
theorem diode_descriptor_modeOne_iff (L_s C R_s R V_i : ℝ)
    (hL : L_s ≠ 0) (hC : C ≠ 0) (hR : R ≠ 0) (q : Fin 2 → ℝ → ℝ) (t : ℝ) :
    EulerLagrangeEquation (diodeLagrangianModeOne L_s C)
      (diodeDissipationModeOne R_s R) (diodeForcingModeOne V_i) q t ↔
      mulVec (diodeDescriptorMatrixE 1) (vecDeriv (diodeStateVec C q) t) =
        mulVec (diodeDescriptorMatrixA R_s L_s R C 1) (diodeStateVec C q t) +
          V_i • diodeInputVecB L_s 1 := by
  have hLag : diodeLagrangianSwitched L_s C 1 = diodeLagrangianModeOne L_s C := by
    ext x dx; exact (diodeSwitched_at_one L_s C R_s R V_i x dx).2.1
  have hDis : diodeDissipationSwitched R_s R 1 = diodeDissipationModeOne R_s R := by
    ext dx; exact (diodeSwitched_at_one L_s C R_s R V_i 0 dx).2.2.1
  have hFor : diodeForcing V_i 1 = diodeForcingModeOne V_i := by
    ext x i; exact congrFun (diodeSwitched_at_one L_s C R_s R V_i x 0).2.2.2 i
  rw [← hLag, ← hDis, ← hFor]
  exact diode_descriptor_stateSpace_iff L_s C R_s R V_i 1 (Or.inr rfl) hL hC hR q t

/-- At $u = 0$, the descriptor model (Eq. 23) coincides with the open-diode mode-$0$
Euler-Lagrange equations (Eqs. 14–16) (Section 2, lines 210–241). -/
theorem diode_descriptor_modeZero_iff (L_s C R_s R V_i : ℝ)
    (hL : L_s ≠ 0) (hC : C ≠ 0) (hR : R ≠ 0) (q : Fin 2 → ℝ → ℝ) (t : ℝ) :
    EulerLagrangeEquation (diodeLagrangianModeZero C)
      (diodeDissipationModeZero R) diodeForcingModeZero q t ↔
      mulVec (diodeDescriptorMatrixE 0) (vecDeriv (diodeStateVec C q) t) =
        mulVec (diodeDescriptorMatrixA R_s L_s R C 0) (diodeStateVec C q t) +
          V_i • diodeInputVecB L_s 0 := by
  have hLag : diodeLagrangianSwitched L_s C 0 = diodeLagrangianModeZero C := by
    ext x dx; exact (diodeSwitched_at_zero L_s C R_s R V_i x dx).2.1
  have hDis : diodeDissipationSwitched R_s R 0 = diodeDissipationModeZero R := by
    ext dx; exact (diodeSwitched_at_zero L_s C R_s R V_i 0 dx).2.2.1
  have hFor : diodeForcing V_i 0 = diodeForcingModeZero := by
    ext x i; exact congrFun (diodeSwitched_at_zero L_s C R_s R V_i x 0).2.2.2 i
  rw [← hLag, ← hDis, ← hFor]
  exact diode_descriptor_stateSpace_iff L_s C R_s R V_i 0 (Or.inl rfl) hL hC hR q t

/-- At $u = 0$, neither the mode-$0$ Euler-Lagrange equations (Eqs. 14–16) nor the descriptor model
(Eq. 23) forces $\dot{q}_L = 0$: for any nonzero circuit parameters there exists a smooth
($C^\infty$) trajectory satisfying both with $\dot{q}_L(0) \ne 0$ (Section 2, line 241). -/
theorem diode_descriptor_modeZero_unconstrained_dqL (L_s C R_s R V_i : ℝ)
    (hL : L_s ≠ 0) (hC : C ≠ 0) (hR : R ≠ 0) :
    ∃ q : Fin 2 → ℝ → ℝ,
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (q i)) ∧
      velAt q 0 0 ≠ 0 ∧
      EulerLagrangeEquation (diodeLagrangianModeZero C)
        (diodeDissipationModeZero R) diodeForcingModeZero q 0 ∧
      mulVec (diodeDescriptorMatrixE 0) (vecDeriv (diodeStateVec C q) 0) =
        mulVec (diodeDescriptorMatrixA R_s L_s R C 0) (diodeStateVec C q 0) +
          V_i • diodeInputVecB L_s 0 := by
  refine ⟨quadTraj ![0, 0] ![1, 0] ![0, 0], fun i => contDiff_quadTraj _ _ _ i, ?_, ?_, ?_⟩
  · simp
  · rw [diode_modeZero_el_iff]; simp
  · rw [← diode_descriptor_modeZero_iff L_s C R_s R V_i hL hC hR, diode_modeZero_el_iff]
    simp

/-- Joint intended-domain non-vacuity of the simple diode circuit descriptor state-space model
(Eq. 23): on positive physical parameters ($L_s = 10\,\mu\mathrm{H}$, $C = 1\,\mathrm{mF}$,
$R_s = 0.01\,\Omega$, $R = 10\,\Omega$, $V_i = 12\,\mathrm{V}$), both switching modes
$u \in \{0, 1\}$ admit smooth ($C^\infty$) trajectories satisfying the switch-dependent
Euler-Lagrange equations and descriptor model simultaneously. -/
theorem diode_descriptor_nonvacuous :
    ∃ (L_s C R_s R V_i : ℝ),
      0 < L_s ∧ 0 < C ∧ 0 < R_s ∧ 0 < R ∧
      ∀ u : ℝ, (u = 0 ∨ u = 1) →
        ∃ q : Fin 2 → ℝ → ℝ,
          (∀ i, ContDiff ℝ (⊤ : ℕ∞) (q i)) ∧
          EulerLagrangeEquation (diodeLagrangianSwitched L_s C u)
            (diodeDissipationSwitched R_s R u) (diodeForcing V_i u) q 0 ∧
          mulVec (diodeDescriptorMatrixE u) (vecDeriv (diodeStateVec C q) 0) =
            mulVec (diodeDescriptorMatrixA R_s L_s R C u) (diodeStateVec C q 0) +
              V_i • diodeInputVecB L_s u := by
  refine ⟨1e-5, 1e-3, 0.01, 10, 12, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro u hu
  refine ⟨quadTraj ![0, 0] ![0, 0] ![u * (12 / 1e-5), 0],
    fun i => contDiff_quadTraj _ _ _ i, ?_, ?_⟩
  · rw [diode_switched_el_iff]
    rcases hu with rfl | rfl
    · simp
    · simp; norm_num
  · rw [← diode_descriptor_stateSpace_iff 1e-5 1e-3 0.01 10 12 u hu
      (by norm_num) (by norm_num) (by norm_num), diode_switched_el_iff]
    rcases hu with rfl | rfl
    · simp
    · simp; norm_num

end Papers.arxiv_2406_09826

end
