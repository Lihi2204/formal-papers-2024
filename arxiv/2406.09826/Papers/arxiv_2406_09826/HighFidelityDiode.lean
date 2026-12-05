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

public import Papers.arxiv_2406_09826.Constraints

/-!
# Switched State-Space Models and High-Fidelity Diode Rectifier EL Modelling

Formalizes Sections 4.1, 4.2, 4.3.1, and 5.1 of `arXiv:2406.09826v1` (*Some contributions to
Lagrangian modelling of Power Converters* by M. U. Munieeb, S. S. Sofi, F. Bashir, M. U. Hassan,
and S. A. Nahvi) under standard Lean axioms:

1. **Section 4.1 (Switched state-space models of power converters, Eqs. 30–35, lines 330–357)**:
   Equivalence between mode-selector dynamical equations $\dot{x}(t) = f_{\sigma(t)}(x(t), u(t))$
   and switching-function representations $\dot{x}(t) = \sum_{i=1}^m q_i(t) f_i(x(t), u(t))$ with
   $q_i(t) \in \{0, 1\}$ and $\sum_{i=1}^m q_i(t) = 1$, the LTI specialization (Eqs. 34–35), and
   state-dependent switching $q_i(t, x(t))$ with proof that state-dependent switching breaks
   linearity in the state $x$ (lines 354–356).
2. **Section 4.2 (High-fidelity component characteristics, Figures 5–6, lines 360–381)**:
   Switch-dependent diode voltage drop $V_D(u)$ and switch-dependent diode and MOSFET resistances
   $R_d(u)$ and $R_s(u_m)$.
3. **Section 4.3.1 (High-fidelity model of diode rectifier, Figure 7, Eqs. 36–39, lines 388–440)**:
   Derivation of the three Euler-Lagrange differential equations for $(q_s, q_{Lc}, q_{cd})$ and
   equivalence with the 4-dimensional state-space representation
   $\dot{\mathbf{x}} = \mathbf{A}(u)\mathbf{x} + \mathbf{B}(u)\mathbf{u}$,
   $\mathbf{y} = \mathbf{C}\mathbf{x} + \mathbf{D}\mathbf{u}$ stated directly via `vecDeriv`.
4. **Section 5.1 & Source Discrepancies (lines 421, 432, 499)**:
   Joint smooth ($C^\infty$) trajectory non-vacuity on the Section 5.1 physical parameters across
   both switching modes $u \in \{0, 1\}$, and smooth Euler-Lagrange solution counterexamples to
   the two printed typographical discrepancies in lines 421 and 432 (see
   `README.md#formalization-notes`).

## Main declarations

* `Papers.«arxiv-2406.09826».switched_nonlinear_stateSpace_iff`: Equivalence of Eqs. (30) and (33).
* `Papers.«arxiv-2406.09826».switched_lti_stateSpace_iff`: Equivalence of Eqs. (34) and (35).
* `Papers.«arxiv-2406.09826».switched_stateDep_lti_not_additive`: State-dependent switching breaks
  linearity of switched LTI dynamics (line 354).
* `Papers.«arxiv-2406.09826».hfDiode_el_iff`: Euler-Lagrange ODEs for the high-fidelity diode
  rectifier derived from Eqs. (36)–(39).
* `Papers.«arxiv-2406.09826».hfDiode_stateSpace_iff`: 4D state-space derivation for the
  high-fidelity diode rectifier using `vecDeriv`.
* `Papers.«arxiv-2406.09826».hfDiode_sec51_nonvacuous`: Joint smooth-solution non-vacuity on the
  Section 5.1 physical parameters in both switching modes.
* `Papers.«arxiv-2406.09826».hfDiode_errata_qLc_printed_discrepancy`: Smooth EL-solution
  counterexample to the printed display on line 421.
* `Papers.«arxiv-2406.09826».hfDiode_errata_matrixA_entry02_discrepancy`: Smooth EL-solution
  counterexample to the printed $(1,3)$ entry $R_c / L_s$ of $\mathbf{A}(u)$ on line 432.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_09826

open Matrix BigOperators

/-! ## Section 4.1: Switched State-Space Models of Power Converters (Eqs. 30–35) -/

/-- Switching indicator function $q_i(t) \in \{0, 1\}$ associated with a mode-selector function
$\sigma : \mathbb{R} \to \mathrm{Fin}\, m$ (Section 4.1, Eqs. 31–32, lines 335–339). -/
def modeSwitchingFunc {m : ℕ} (σ : ℝ → Fin m) (i : Fin m) (t : ℝ) : ℝ :=
  if σ t = i then 1 else 0

/-- Each switching indicator function takes values in $\{0, 1\}$ (Section 4.1, Eq. 31, line 337). -/
theorem modeSwitchingFunc_binary {m : ℕ} (σ : ℝ → Fin m) (i : Fin m) (t : ℝ) :
    modeSwitchingFunc σ i t = 0 ∨ modeSwitchingFunc σ i t = 1 := by
  unfold modeSwitchingFunc
  split_ifs <;> simp

/-- At every time instant $t$, the switching functions sum to $1$:
$\sum_{i=1}^m q_i(t) = 1$ (Section 4.1, Eq. 32, line 338). -/
@[simp]
theorem sum_modeSwitchingFunc {m : ℕ} (σ : ℝ → Fin m) (t : ℝ) :
    (∑ i : Fin m, modeSwitchingFunc σ i t) = 1 := by
  simp [modeSwitchingFunc]

/-- Weighted sum of mode vector fields $\sum_{i=1}^m q_i(t) f_i(x(t), u(t))$ equals the active
mode vector field $f_{\sigma(t)}(x(t), u(t))$ (Section 4.1, Eqs. 30 and 33, lines 333–343). -/
@[simp]
theorem sum_modeSwitchingFunc_smul {m n p : ℕ} (σ : ℝ → Fin m)
    (f : Fin m → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (u : Fin p → ℝ) (t : ℝ) :
    (∑ i : Fin m, modeSwitchingFunc σ i t • f i x u) = f (σ t) x u := by
  simp [modeSwitchingFunc]

/-- Equivalence between the mode-selector nonlinear switched state-space equation
$\dot{x}(t) = f_{\sigma(t)}(x(t), u(t))$ (Eq. 30, `\label{nl}`) and the switching-function
form $\dot{x}(t) = \sum_{i=1}^m q_i(t) f_i(x(t), u(t))$ (Eq. 33, lines 333–343). -/
theorem switched_nonlinear_stateSpace_iff {m n p : ℕ} (σ : ℝ → Fin m)
    (f : Fin m → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ → ℝ) (u : ℝ → Fin p → ℝ) (t : ℝ) :
    vecDeriv (posAt x) t = f (σ t) (posAt x t) (u t) ↔
      vecDeriv (posAt x) t =
        ∑ i : Fin m, modeSwitchingFunc σ i t • f i (posAt x t) (u t) := by
  simp

/-- Equivalence between the mode-selector switched LTI state-space model
$\dot{x}(t) = A_{\sigma(t)} x(t) + B_{\sigma(t)} u(t)$ (Eq. 34) and the switching-function LTI
form $\dot{x}(t) = \sum_{i=1}^m q_i(t)(A_i x(t) + B_i u(t))$ (Eq. 35, lines 346–353). -/
theorem switched_lti_stateSpace_iff {m n p : ℕ} (σ : ℝ → Fin m)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin p) ℝ)
    (x : Fin n → ℝ → ℝ) (u : ℝ → Fin p → ℝ) (t : ℝ) :
    vecDeriv (posAt x) t = mulVec (A (σ t)) (posAt x t) + mulVec (B (σ t)) (u t) ↔
      vecDeriv (posAt x) t =
        ∑ i : Fin m,
          modeSwitchingFunc σ i t •
            (mulVec (A i) (posAt x t) + mulVec (B i) (u t)) :=
  switched_nonlinear_stateSpace_iff σ (fun i xv uv => mulVec (A i) xv + mulVec (B i) uv) x u t

/-- State-dependent switching indicator $q_i(t, x) \in \{0, 1\}$ associated with a state-dependent
mode selector $\sigma : \mathbb{R} \to (\mathrm{Fin}\, n \to \mathbb{R}) \to \mathrm{Fin}\, m$
(Section 4.1, lines 354–356). -/
def stateModeSwitchingFunc {m n : ℕ} (σ : ℝ → (Fin n → ℝ) → Fin m)
    (i : Fin m) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  if σ t x = i then 1 else 0

@[simp]
theorem sum_stateModeSwitchingFunc {m n : ℕ} (σ : ℝ → (Fin n → ℝ) → Fin m)
    (t : ℝ) (x : Fin n → ℝ) :
    (∑ i : Fin m, stateModeSwitchingFunc σ i t x) = 1 := by
  simp [stateModeSwitchingFunc]

/-- Equivalence between the state-dependent mode-selector ODE and its switching-function sum
(Section 4.1, lines 354–356). -/
theorem switched_stateDep_stateSpace_iff {m n p : ℕ} (σ : ℝ → (Fin n → ℝ) → Fin m)
    (f : Fin m → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ → ℝ) (u : ℝ → Fin p → ℝ) (t : ℝ) :
    vecDeriv (posAt x) t = f (σ t (posAt x t)) (posAt x t) (u t) ↔
      vecDeriv (posAt x) t =
        ∑ i : Fin m, stateModeSwitchingFunc σ i t (posAt x t) • f i (posAt x t) (u t) := by
  simp [stateModeSwitchingFunc]

/-- When switching is state-dependent, even a two-mode switched LTI model need not be additive
(hence ceases to be linear in the state $x$) (Section 4.1, line 354). -/
theorem switched_stateDep_lti_not_additive :
    ∃ (σ : ℝ → (Fin 1 → ℝ) → Fin 2) (A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (x y : Fin 1 → ℝ),
      let g : (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
        fun v => ∑ i : Fin 2, stateModeSwitchingFunc σ i 0 v • mulVec (A i) v
      g (x + y) ≠ g x + g y := by
  classical
  let σ : ℝ → (Fin 1 → ℝ) → Fin 2 := fun _ v => if 1 ≤ v 0 then 1 else 0
  let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![0, 1]
  refine ⟨σ, A, ![1 / 2], ![1 / 2], ?_⟩
  dsimp only
  intro h
  have h0 := congrFun h 0
  simp only [stateModeSwitchingFunc, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    σ, A, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_mulVec, Matrix.one_mulVec,
    Pi.zero_apply] at h0
  norm_num at h0

/-! ## Section 4.2: High-Fidelity Equivalent Device Characteristics (Figs. 5–6, Lines 360–381) -/

/-- Piecewise-linear diode forward voltage drop $V_D(u) = u V_{d,\mathrm{on}}$ as a function of
the diode switch state $u \in \{0, 1\}$ (Section 4.2, line 363 and Section 4.3.1, line 427). -/
def diodeVoltageDrop (V_d_on u : ℝ) : ℝ :=
  u * V_d_on

theorem diodeVoltageDrop_def (V_d_on u : ℝ) :
    diodeVoltageDrop V_d_on u = u * V_d_on := rfl

@[simp]
theorem diodeVoltageDrop_zero (V_d_on : ℝ) :
    diodeVoltageDrop V_d_on 0 = 0 := by
  simp [diodeVoltageDrop]

@[simp]
theorem diodeVoltageDrop_one (V_d_on : ℝ) :
    diodeVoltageDrop V_d_on 1 = V_d_on := by
  simp [diodeVoltageDrop]

/-- Switch-mode-dependent resistance $R(u) = u R_{\mathrm{on}} + (1 - u) R_{\mathrm{off}}$
modelling the diode resistance $R_d(u)$ and MOSFET drain-to-source resistance $R_s(u_m)$
(Section 4.2, lines 363–374). -/
def switchResistance (R_on R_off u : ℝ) : ℝ :=
  u * R_on + (1 - u) * R_off

theorem switchResistance_def (R_on R_off u : ℝ) :
    switchResistance R_on R_off u = u * R_on + (1 - u) * R_off := rfl

@[simp]
theorem switchResistance_zero (R_on R_off : ℝ) :
    switchResistance R_on R_off 0 = R_off := by
  simp [switchResistance]

@[simp]
theorem switchResistance_one (R_on R_off : ℝ) :
    switchResistance R_on R_off 1 = R_on := by
  simp [switchResistance]

/-- For positive on-state and off-state resistances and a binary switch state $u \in \{0, 1\}$,
the switch-dependent resistance $R(u)$ is strictly positive. -/
theorem switchResistance_pos {R_on R_off u : ℝ}
    (h_on : 0 < R_on) (h_off : 0 < R_off) (hu : u = 0 ∨ u = 1) :
    0 < switchResistance R_on R_off u := by
  rcases hu with rfl | rfl <;> simp [h_on, h_off]

/-! ## Section 4.3.1: High-Fidelity Model of Diode Rectifier (Fig. 7, Eqs. 36–39) -/

/-- Universal quantification over $\mathrm{Fin}\, 4$ unfolded into its four coordinates
$0, 1, 2, 3$. -/
theorem forall_fin_four {P : Fin 4 → Prop} :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  rw [Fin.forall_fin_succ, forall_fin_three]
  rfl

/-- Magnetic co-energy
$\mathcal{T}(q, \dot{q}) = \frac{1}{2} L_s \dot{q}_s^2 + \frac{1}{2} L_c \dot{q}_{Lc}^2$ for the
high-fidelity diode rectifier of Figure 7 (Section 4.3.1, Eq. 36, `\label{ed}`, line 397), with
generalized coordinates $(q_0, q_1, q_2) = (q_s, q_{Lc}, q_{cd})$. -/
def hfDiodeKinetic (L_s L_c : ℝ) (_q dq : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * L_s * (dq 0) ^ 2 + (1 / 2) * L_c * (dq 1) ^ 2

/-- Electric field energy
$\mathcal{V}(q, u) = \frac{1}{2 C_d} q_{cd}^2 + \frac{1}{2 C} q_{Lc}^2 - V_i q_s
  + V_D(u)(q_s - q_{cd})$
for the high-fidelity diode rectifier of Figure 7 (Section 4.3.1, Eq. 37, `\label{ee}`,
lines 398–400). -/
def hfDiodePotential (C_d C V_i V_D : ℝ) (q : Fin 3 → ℝ) : ℝ :=
  (1 / (2 * C_d)) * (q 2) ^ 2 + (1 / (2 * C)) * (q 1) ^ 2 -
    V_i * q 0 + V_D * (q 0 - q 2)

/-- Lagrangian
$\mathcal{L}(q, \dot{q}, u) = \frac{1}{2} L_s \dot{q}_s^2 + \frac{1}{2} L_c \dot{q}_{Lc}^2
  - \frac{1}{2 C_d} q_{cd}^2 - \frac{1}{2 C} q_{Lc}^2 + V_i q_s - V_D(u)(q_s - q_{cd})$
for the high-fidelity diode rectifier of Figure 7 (Section 4.3.1, Eq. 38, `\label{ef}`,
lines 403–406). -/
def hfDiodeLagrangian (L_s L_c C_d C V_i V_D : ℝ) (q dq : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * L_s * (dq 0) ^ 2 + (1 / 2) * L_c * (dq 1) ^ 2 -
    (1 / (2 * C_d)) * (q 2) ^ 2 - (1 / (2 * C)) * (q 1) ^ 2 +
    V_i * q 0 - V_D * (q 0 - q 2)

/-- Rayleigh dissipation function
$\mathcal{D}(\dot{q}, u) = \frac{1}{2} R_s \dot{q}_s^2 + \frac{1}{2} R_c \dot{q}_{Lc}^2
  + \frac{1}{2} R_d(u)(\dot{q}_s - \dot{q}_{cd})^2
  + \frac{1}{2} R_L (\dot{q}_s - \dot{q}_{Lc})^2$
for the high-fidelity diode rectifier of Figure 7 (Section 4.3.1, Eq. 39, `\label{eg}`,
lines 408–411). -/
def hfDiodeDissipation (R_s R_c R_d R_L : ℝ) (dq : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * R_s * (dq 0) ^ 2 + (1 / 2) * R_c * (dq 1) ^ 2 +
    (1 / 2) * R_d * (dq 0 - dq 2) ^ 2 + (1 / 2) * R_L * (dq 0 - dq 1) ^ 2

theorem hfDiodeLagrangian_eq_lagrangianFromEnergy (L_s L_c C_d C V_i V_D : ℝ)
    (q dq : Fin 3 → ℝ) :
    hfDiodeLagrangian L_s L_c C_d C V_i V_D q dq =
      lagrangianFromEnergy (hfDiodeKinetic L_s L_c)
        (hfDiodePotential C_d C V_i V_D) q dq := by
  simp [hfDiodeLagrangian, hfDiodeKinetic, hfDiodePotential]
  ring

@[simp]
theorem partialVel_hfDiodeLagrangian_zero (L_s L_c C_d C V_i V_D : ℝ)
    (q dq : Fin 3 → ℝ) :
    partialVel (hfDiodeLagrangian L_s L_c C_d C V_i V_D) 0 q dq = L_s * dq 0 := by
  rw [partialVel_of_quadratic _ 0 q dq ((1 / 2) * L_s) 0
    ((1 / 2) * L_c * (dq 1) ^ 2 - (1 / (2 * C_d)) * (q 2) ^ 2 -
      (1 / (2 * C)) * (q 1) ^ 2 + V_i * q 0 - V_D * (q 0 - q 2))]
  · ring
  · intro s; simp [hfDiodeLagrangian, show (1 : Fin 3) ≠ 0 by decide]; ring

@[simp]
theorem partialVel_hfDiodeLagrangian_one (L_s L_c C_d C V_i V_D : ℝ)
    (q dq : Fin 3 → ℝ) :
    partialVel (hfDiodeLagrangian L_s L_c C_d C V_i V_D) 1 q dq = L_c * dq 1 := by
  rw [partialVel_of_quadratic _ 1 q dq ((1 / 2) * L_c) 0
    ((1 / 2) * L_s * (dq 0) ^ 2 - (1 / (2 * C_d)) * (q 2) ^ 2 -
      (1 / (2 * C)) * (q 1) ^ 2 + V_i * q 0 - V_D * (q 0 - q 2))]
  · ring
  · intro s; simp [hfDiodeLagrangian, show (0 : Fin 3) ≠ 1 by decide]; ring

@[simp]
theorem partialVel_hfDiodeLagrangian_two (L_s L_c C_d C V_i V_D : ℝ)
    (q dq : Fin 3 → ℝ) :
    partialVel (hfDiodeLagrangian L_s L_c C_d C V_i V_D) 2 q dq = 0 := by
  rw [partialVel_of_quadratic _ 2 q dq 0 0 (hfDiodeLagrangian L_s L_c C_d C V_i V_D q dq)]
  · ring
  · intro s
    simp [hfDiodeLagrangian, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]

@[simp]
theorem partialPos_hfDiodeLagrangian_zero (L_s L_c C_d C V_i V_D : ℝ)
    (q dq : Fin 3 → ℝ) :
    partialPos (hfDiodeLagrangian L_s L_c C_d C V_i V_D) 0 q dq = V_i - V_D := by
  rw [partialPos_of_quadratic _ 0 q dq 0 (V_i - V_D)
    ((1 / 2) * L_s * (dq 0) ^ 2 + (1 / 2) * L_c * (dq 1) ^ 2 -
      (1 / (2 * C_d)) * (q 2) ^ 2 - (1 / (2 * C)) * (q 1) ^ 2 + V_D * q 2)]
  · ring
  · intro s
    simp [hfDiodeLagrangian, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]; ring

@[simp]
theorem partialPos_hfDiodeLagrangian_one (L_s L_c C_d C V_i V_D : ℝ)
    (q dq : Fin 3 → ℝ) :
    partialPos (hfDiodeLagrangian L_s L_c C_d C V_i V_D) 1 q dq = -q 1 / C := by
  rw [partialPos_of_quadratic _ 1 q dq (-1 / (2 * C)) 0
    ((1 / 2) * L_s * (dq 0) ^ 2 + (1 / 2) * L_c * (dq 1) ^ 2 -
      (1 / (2 * C_d)) * (q 2) ^ 2 + V_i * q 0 - V_D * (q 0 - q 2))]
  · ring
  · intro s
    simp [hfDiodeLagrangian, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide]; ring

@[simp]
theorem partialPos_hfDiodeLagrangian_two (L_s L_c C_d C V_i V_D : ℝ)
    (q dq : Fin 3 → ℝ) :
    partialPos (hfDiodeLagrangian L_s L_c C_d C V_i V_D) 2 q dq = -q 2 / C_d + V_D := by
  rw [partialPos_of_quadratic _ 2 q dq (-1 / (2 * C_d)) V_D
    ((1 / 2) * L_s * (dq 0) ^ 2 + (1 / 2) * L_c * (dq 1) ^ 2 -
      (1 / (2 * C)) * (q 1) ^ 2 + V_i * q 0 - V_D * q 0)]
  · ring
  · intro s
    simp [hfDiodeLagrangian, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]; ring

@[simp]
theorem coordPartial_hfDiodeDissipation_zero (R_s R_c R_d R_L : ℝ) (dq : Fin 3 → ℝ) :
    coordPartial (hfDiodeDissipation R_s R_c R_d R_L) 0 dq =
      R_s * dq 0 + R_d * (dq 0 - dq 2) + R_L * (dq 0 - dq 1) := by
  rw [coordPartial_of_quadratic _ 0 dq ((1 / 2) * (R_s + R_d + R_L))
    (-R_d * dq 2 - R_L * dq 1)
    ((1 / 2) * R_c * (dq 1) ^ 2 + (1 / 2) * R_d * (dq 2) ^ 2 + (1 / 2) * R_L * (dq 1) ^ 2)]
  · ring
  · intro s
    simp [hfDiodeDissipation, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]; ring

@[simp]
theorem coordPartial_hfDiodeDissipation_one (R_s R_c R_d R_L : ℝ) (dq : Fin 3 → ℝ) :
    coordPartial (hfDiodeDissipation R_s R_c R_d R_L) 1 dq =
      R_c * dq 1 - R_L * (dq 0 - dq 1) := by
  rw [coordPartial_of_quadratic _ 1 dq ((1 / 2) * (R_c + R_L)) (-R_L * dq 0)
    ((1 / 2) * R_s * (dq 0) ^ 2 + (1 / 2) * R_d * (dq 0 - dq 2) ^ 2 +
      (1 / 2) * R_L * (dq 0) ^ 2)]
  · ring
  · intro s
    simp [hfDiodeDissipation, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide]; ring

@[simp]
theorem coordPartial_hfDiodeDissipation_two (R_s R_c R_d R_L : ℝ) (dq : Fin 3 → ℝ) :
    coordPartial (hfDiodeDissipation R_s R_c R_d R_L) 2 dq = -R_d * (dq 0 - dq 2) := by
  rw [coordPartial_of_quadratic _ 2 dq ((1 / 2) * R_d) (-R_d * dq 0)
    ((1 / 2) * R_s * (dq 0) ^ 2 + (1 / 2) * R_c * (dq 1) ^ 2 +
      (1 / 2) * R_d * (dq 0) ^ 2 + (1 / 2) * R_L * (dq 0 - dq 1) ^ 2)]
  · ring
  · intro s
    simp [hfDiodeDissipation, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]; ring

/-- Substituting Eqs. (36)–(39) for the high-fidelity diode rectifier into the Euler-Lagrange
equation (Eq. 2 with $A = 0, \mathcal{F} = 0$) and solving for $\ddot{q}_s, \ddot{q}_{Lc},
\dot{q}_{cd}$ yields the three circuit differential equations (Section 4.3.1, lines 414–426; see
`README.md#formalization-notes` regarding the sign and denominator discrepancy in the printed
display on line 421,
both corrected in row 3 of $\mathbf{A}(u)$ on line 433):
$$\ddot{q}_s = \frac{-R_s - R_L}{L_s}\dot{q}_s - \frac{q_{cd}}{L_s C_d}
    + \frac{R_L}{L_s}\dot{q}_{Lc} + \frac{V_i}{L_s},$$
$$\ddot{q}_{Lc} = \frac{R_L}{L_c}\dot{q}_s + \frac{-R_L - R_c}{L_c}\dot{q}_{Lc}
    - \frac{q_{Lc}}{C L_c},$$
$$\dot{q}_{cd} = \dot{q}_s - \frac{q_{cd}}{R_d(u) C_d} + \frac{V_D(u)}{R_d(u)}.$$ -/
theorem hfDiode_el_iff (L_s L_c C_d C R_s R_c R_d R_L V_i V_D : ℝ)
    (hLs : L_s ≠ 0) (hLc : L_c ≠ 0) (hRd : R_d ≠ 0)
    (q : Fin 3 → ℝ → ℝ) (t : ℝ) :
    EulerLagrangeEquation (hfDiodeLagrangian L_s L_c C_d C V_i V_D)
      (hfDiodeDissipation R_s R_c R_d R_L) (fun _ => 0) q t ↔
      accAt q t 0 =
        (-R_s - R_L) / L_s * velAt q t 0 - posAt q t 2 / (L_s * C_d) +
          R_L / L_s * velAt q t 1 + V_i / L_s ∧
      accAt q t 1 =
        R_L / L_c * velAt q t 0 + (-R_L - R_c) / L_c * velAt q t 1 -
          posAt q t 1 / (C * L_c) ∧
      velAt q t 2 =
        velAt q t 0 - posAt q t 2 / (R_d * C_d) + V_D / R_d := by
  rw [eulerLagrangeEquation_iff, forall_fin_three]
  have h0 : eulerLagrangeLHS (hfDiodeLagrangian L_s L_c C_d C V_i V_D) q 0 t =
      L_s * accAt q t 0 - (V_i - V_D) := by simp [eulerLagrangeLHS_def]
  have h1 : eulerLagrangeLHS (hfDiodeLagrangian L_s L_c C_d C V_i V_D) q 1 t =
      L_c * accAt q t 1 + posAt q t 1 / C := by simp [eulerLagrangeLHS_def]; ring
  have h2 : eulerLagrangeLHS (hfDiodeLagrangian L_s L_c C_d C V_i V_D) q 2 t =
      posAt q t 2 / C_d - V_D := by simp [eulerLagrangeLHS_def]; ring
  have hr0 : eulerLagrangeRHS (hfDiodeDissipation R_s R_c R_d R_L) (fun _ => 0) q 0 t =
      -(R_s * velAt q t 0 + R_d * (velAt q t 0 - velAt q t 2) +
        R_L * (velAt q t 0 - velAt q t 1)) := by simp [eulerLagrangeRHS_def]
  have hr1 : eulerLagrangeRHS (hfDiodeDissipation R_s R_c R_d R_L) (fun _ => 0) q 1 t =
      -(R_c * velAt q t 1 - R_L * (velAt q t 0 - velAt q t 1)) := by simp [eulerLagrangeRHS_def]
  have hr2 : eulerLagrangeRHS (hfDiodeDissipation R_s R_c R_d R_L) (fun _ => 0) q 2 t =
      R_d * (velAt q t 0 - velAt q t 2) := by simp [eulerLagrangeRHS_def]
  rw [h0, h1, h2, hr0, hr1, hr2]
  constructor
  · rintro ⟨e0, e1, e2⟩
    have e0' : L_s * accAt q t 0 =
        (-R_s - R_L) * velAt q t 0 - posAt q t 2 / C_d + R_L * velAt q t 1 + V_i := by linarith
    have e1' : L_c * accAt q t 1 =
        R_L * velAt q t 0 + (-R_L - R_c) * velAt q t 1 - posAt q t 1 / C := by linarith
    have e2' : R_d * velAt q t 2 =
        R_d * velAt q t 0 - posAt q t 2 / C_d + V_D := by linarith
    refine ⟨?_, ?_, ?_⟩
    · calc accAt q t 0 = (L_s * accAt q t 0) / L_s := by field_simp [hLs]
        _ = _ := by rw [e0']; field_simp [hLs]
    · calc accAt q t 1 = (L_c * accAt q t 1) / L_c := by field_simp [hLc]
        _ = _ := by rw [e1']; field_simp [hLc]
    · calc velAt q t 2 = (R_d * velAt q t 2) / R_d := by field_simp [hRd]
        _ = _ := by rw [e2']; field_simp [hRd]
  · rintro ⟨e0, e1, e2⟩
    have e2' : posAt q t 2 / C_d - V_D = R_d * (velAt q t 0 - velAt q t 2) := by
      have h : R_d * velAt q t 2 = R_d * velAt q t 0 - posAt q t 2 / C_d + V_D := by
        rw [e2]; field_simp [hRd]
      linarith
    have e0' : L_s * accAt q t 0 - (V_i - V_D) =
        -(R_s * velAt q t 0 + R_d * (velAt q t 0 - velAt q t 2) +
          R_L * (velAt q t 0 - velAt q t 1)) := by
      have h : L_s * accAt q t 0 =
          (-R_s - R_L) * velAt q t 0 - posAt q t 2 / C_d + R_L * velAt q t 1 + V_i := by
        rw [e0]; field_simp [hLs]
      linarith
    have e1' : L_c * accAt q t 1 + posAt q t 1 / C =
        -(R_c * velAt q t 1 - R_L * (velAt q t 0 - velAt q t 1)) := by
      have h : L_c * accAt q t 1 =
          R_L * velAt q t 0 + (-R_L - R_c) * velAt q t 1 - posAt q t 1 / C := by
        rw [e1]; field_simp [hLc]
      linarith
    exact ⟨e0', e1', e2'⟩

/-- 4-dimensional state vector
$\mathbf{x}(t) = (i, v_d, i_{Lc}, v_c)^T
  = (\dot{q}_s, \frac{q_{cd}}{C_d}, \dot{q}_{Lc}, \frac{q_{Lc}}{C})^T$
for the high-fidelity diode rectifier (Section 4.3.1, line 427). -/
def hfDiodeStateVec (C_d C : ℝ) (q : Fin 3 → ℝ → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  ![velAt q t 0, posAt q t 2 / C_d, velAt q t 1, posAt q t 1 / C]

/-- Componentwise time derivative of the 4D diode rectifier state vector equals
$(\ddot{q}_s, \frac{\dot{q}_{cd}}{C_d}, \ddot{q}_{Lc}, \frac{\dot{q}_{Lc}}{C})^T$. -/
@[simp]
theorem vecDeriv_hfDiodeStateVec (C_d C : ℝ) (q : Fin 3 → ℝ → ℝ) (t : ℝ) :
    vecDeriv (hfDiodeStateVec C_d C q) t =
      ![accAt q t 0, velAt q t 2 / C_d, accAt q t 1, velAt q t 1 / C] := by
  ext i
  fin_cases i
  · simp [hfDiodeStateVec]
  · simp [hfDiodeStateVec, deriv_div_const]
  · simp [hfDiodeStateVec]
  · simp [hfDiodeStateVec, deriv_div_const]

/-- 2-dimensional input vector $\mathbf{u} = (V_i, V_{d,\mathrm{on}})^T$ for the high-fidelity
converter models (Sections 4.3.1 and 4.3.2, lines 427 and 493). -/
def hfConverterInputVec (V_i V_d_on : ℝ) : Fin 2 → ℝ :=
  ![V_i, V_d_on]

theorem hfConverterInputVec_def (V_i V_d_on : ℝ) :
    hfConverterInputVec V_i V_d_on = ![V_i, V_d_on] := rfl

/-- State matrix $\mathbf{A}(u) \in \mathbb{R}^{4 \times 4}$ of the high-fidelity diode rectifier
derived from the Euler-Lagrange equations on lines 417, 421, 425 (Section 4.3.1, lines 431–434;
see `README.md#formalization-notes` regarding the $(1,3)$ entry $\frac{R_L}{L_s}$ vs. printed
$\frac{R_c}{L_s}$). -/
def hfDiodeMatrixA (L_s L_c C_d C R_s R_c R_d R_L : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  ![![(-R_s - R_L) / L_s, -1 / L_s, R_L / L_s, 0],
    ![1 / C_d, -1 / (R_d * C_d), 0, 0],
    ![R_L / L_c, 0, (-R_L - R_c) / L_c, -1 / L_c],
    ![0, 0, 1 / C, 0]]

/-- Printed state matrix $\mathbf{A}_{\mathrm{printed}}(u) \in \mathbb{R}^{4 \times 4}$ as
typeset on lines 431–434 of Section 4.3.1, with $\frac{R_c}{L_s}$ in the $(1, 3)$ entry (see
`README.md#formalization-notes`). -/
def hfDiodeMatrixAPrinted (L_s L_c C_d C R_s R_c R_d R_L : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  ![![(-R_s - R_L) / L_s, -1 / L_s, R_c / L_s, 0],
    ![1 / C_d, -1 / (R_d * C_d), 0, 0],
    ![R_L / L_c, 0, (-R_L - R_c) / L_c, -1 / L_c],
    ![0, 0, 1 / C, 0]]

/-- Input matrix $\mathbf{B}(u) \in \mathbb{R}^{4 \times 2}$ of the high-fidelity diode rectifier
(Section 4.3.1, lines 437–439). -/
def hfDiodeMatrixB (L_s C_d R_d u : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  ![![1 / L_s, 0],
    ![0, u / (R_d * C_d)],
    ![0, 0],
    ![0, 0]]

/-- Output matrix $\mathbf{C} = I_{4 \times 4}$ of the high-fidelity diode rectifier
(Section 4.3.1, line 439). -/
def hfDiodeMatrixC : Matrix (Fin 4) (Fin 4) ℝ := 1

/-- Feedthrough matrix $\mathbf{D} = 0_{4 \times 2}$ of the high-fidelity diode rectifier
(Section 4.3.1, line 439). -/
def hfDiodeMatrixD : Matrix (Fin 4) (Fin 2) ℝ := 0

/-- Selecting $\mathbf{x} = (\dot{q}_s, \frac{q_{cd}}{C_d}, \dot{q}_{Lc}, \frac{q_{Lc}}{C})^T$,
$V_D(u) = u V_{d,\mathrm{on}}$, and $\mathbf{u} = (V_i, V_{d,\mathrm{on}})^T$, the Euler-Lagrange
equations of the high-fidelity diode rectifier (Eqs. 36–39) are equivalent to the 4D state-space
system $\dot{\mathbf{x}} = \mathbf{A}(u)\mathbf{x} + \mathbf{B}(u)\mathbf{u}$ (Section 4.3.1,
lines 427–440). -/
theorem hfDiode_stateSpace_iff (L_s L_c C_d C R_s R_c R_d R_L V_i V_d_on u : ℝ)
    (hLs : L_s ≠ 0) (hLc : L_c ≠ 0) (hCd : C_d ≠ 0) (hRd : R_d ≠ 0)
    (q : Fin 3 → ℝ → ℝ) (t : ℝ) :
    EulerLagrangeEquation
      (hfDiodeLagrangian L_s L_c C_d C V_i (diodeVoltageDrop V_d_on u))
      (hfDiodeDissipation R_s R_c R_d R_L) (fun _ => 0) q t ↔
      vecDeriv (hfDiodeStateVec C_d C q) t =
        mulVec (hfDiodeMatrixA L_s L_c C_d C R_s R_c R_d R_L)
          (hfDiodeStateVec C_d C q t) +
        mulVec (hfDiodeMatrixB L_s C_d R_d u)
          (hfConverterInputVec V_i V_d_on) := by
  rw [hfDiode_el_iff L_s L_c C_d C R_s R_c R_d R_L V_i
    (diodeVoltageDrop V_d_on u) hLs hLc hRd, vecDeriv_hfDiodeStateVec, funext_iff, forall_fin_four]
  have rhs0 : (mulVec (hfDiodeMatrixA L_s L_c C_d C R_s R_c R_d R_L)
      (hfDiodeStateVec C_d C q t) +
      mulVec (hfDiodeMatrixB L_s C_d R_d u) (hfConverterInputVec V_i V_d_on)) 0 =
      (-R_s - R_L) / L_s * velAt q t 0 - posAt q t 2 / (L_s * C_d) +
        R_L / L_s * velAt q t 1 + V_i / L_s := by
    simp [hfDiodeMatrixA, hfDiodeStateVec, hfDiodeMatrixB, hfConverterInputVec,
      mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]; ring
  have rhs1 : (mulVec (hfDiodeMatrixA L_s L_c C_d C R_s R_c R_d R_L)
      (hfDiodeStateVec C_d C q t) +
      mulVec (hfDiodeMatrixB L_s C_d R_d u) (hfConverterInputVec V_i V_d_on)) 1 =
      (velAt q t 0 - posAt q t 2 / (R_d * C_d) +
        diodeVoltageDrop V_d_on u / R_d) / C_d := by
    simp [hfDiodeMatrixA, hfDiodeStateVec, hfDiodeMatrixB, hfConverterInputVec,
      diodeVoltageDrop, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
    field_simp [hCd, hRd]; ring
  have rhs2 : (mulVec (hfDiodeMatrixA L_s L_c C_d C R_s R_c R_d R_L)
      (hfDiodeStateVec C_d C q t) +
      mulVec (hfDiodeMatrixB L_s C_d R_d u) (hfConverterInputVec V_i V_d_on)) 2 =
      R_L / L_c * velAt q t 0 + (-R_L - R_c) / L_c * velAt q t 1 -
        posAt q t 1 / (C * L_c) := by
    simp [hfDiodeMatrixA, hfDiodeStateVec, hfDiodeMatrixB, hfConverterInputVec,
      mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]; ring
  have rhs3 : (mulVec (hfDiodeMatrixA L_s L_c C_d C R_s R_c R_d R_L)
      (hfDiodeStateVec C_d C q t) +
      mulVec (hfDiodeMatrixB L_s C_d R_d u) (hfConverterInputVec V_i V_d_on)) 3 =
      velAt q t 1 / C := by
    simp [hfDiodeMatrixA, hfDiodeStateVec, hfDiodeMatrixB, hfConverterInputVec,
      mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]; ring
  rw [rhs0, rhs1, rhs2, rhs3]
  have lhs0 : (![accAt q t 0, velAt q t 2 / C_d, accAt q t 1, velAt q t 1 / C] : Fin 4 → ℝ) 0 =
      accAt q t 0 := rfl
  have lhs1 : (![accAt q t 0, velAt q t 2 / C_d, accAt q t 1, velAt q t 1 / C] : Fin 4 → ℝ) 1 =
      velAt q t 2 / C_d := rfl
  have lhs2 : (![accAt q t 0, velAt q t 2 / C_d, accAt q t 1, velAt q t 1 / C] : Fin 4 → ℝ) 2 =
      accAt q t 1 := rfl
  have lhs3 : (![accAt q t 0, velAt q t 2 / C_d, accAt q t 1, velAt q t 1 / C] : Fin 4 → ℝ) 3 =
      velAt q t 1 / C := rfl
  rw [lhs0, lhs1, lhs2, lhs3]
  constructor
  · rintro ⟨h0, h1, h2⟩; refine ⟨h0, ?_, h1, rfl⟩; rw [h2]
  · rintro ⟨h0, h1, h2, _⟩; exact ⟨h0, h2, (div_left_inj₀ hCd).mp h1⟩

@[simp]
theorem hfDiode_output_eq_state (C_d C V_i V_d_on : ℝ)
    (q : Fin 3 → ℝ → ℝ) (t : ℝ) :
    mulVec hfDiodeMatrixC (hfDiodeStateVec C_d C q t) +
      mulVec hfDiodeMatrixD (hfConverterInputVec V_i V_d_on) =
      hfDiodeStateVec C_d C q t := by
  simp [hfDiodeMatrixC, hfDiodeMatrixD]

/-! ## Section 5.1 Non-Vacuity and Smooth-Solution Errata Counterexamples (Lines 421, 432, 499) -/

/-- Joint intended-domain non-vacuity on the Section 5.1 physical parameters of the high-fidelity
diode rectifier ($L_s = 10\,\mu\mathrm{H}$, $L_c = 10\,\mathrm{nH}$, $C_d = 10\,\mathrm{nF}$,
$C = 1\,\mathrm{mF}$, $R_s = 0.01\,\Omega$, $R_c = 1\,\Omega$, $R_{d,\mathrm{on}} = 0.05\,\Omega$,
$R_{d,\mathrm{off}} = 10\,\mathrm{k}\Omega$, $R_L = 10\,\Omega$, $V_i = 12\,\mathrm{V}$,
$V_{d,\mathrm{on}} = 0.7\,\mathrm{V}$): both switching modes $u \in \{0, 1\}$ satisfy all
non-degeneracy hypotheses and admit smooth ($C^\infty$) solutions of the Euler-Lagrange equations
and 4D state-space system simultaneously. -/
theorem hfDiode_sec51_nonvacuous :
    ∃ (L_s L_c C_d C R_s R_c R_d_on R_d_off R_L V_i V_d_on : ℝ),
      L_s = 1e-5 ∧ L_c = 1e-8 ∧ C_d = 1e-8 ∧ C = 1e-3 ∧
      R_s = 0.01 ∧ R_c = 1 ∧ R_d_on = 0.05 ∧ R_d_off = 1e4 ∧ R_L = 10 ∧
      V_i = 12 ∧ V_d_on = 0.7 ∧
      0 < L_s ∧ 0 < L_c ∧ 0 < C_d ∧ 0 < C ∧
      ∀ u : ℝ, (u = 0 ∨ u = 1) →
        0 < switchResistance R_d_on R_d_off u ∧
        ∃ q : Fin 3 → ℝ → ℝ,
          (∀ i, ContDiff ℝ (⊤ : ℕ∞) (q i)) ∧
          EulerLagrangeEquation
            (hfDiodeLagrangian L_s L_c C_d C V_i (diodeVoltageDrop V_d_on u))
            (hfDiodeDissipation R_s R_c (switchResistance R_d_on R_d_off u) R_L)
            (fun _ => 0) q 0 ∧
          vecDeriv (hfDiodeStateVec C_d C q) 0 =
            mulVec (hfDiodeMatrixA L_s L_c C_d C R_s R_c
              (switchResistance R_d_on R_d_off u) R_L)
              (hfDiodeStateVec C_d C q 0) +
            mulVec (hfDiodeMatrixB L_s C_d (switchResistance R_d_on R_d_off u) u)
              (hfConverterInputVec V_i V_d_on) := by
  refine ⟨1e-5, 1e-8, 1e-8, 1e-3, 0.01, 1, 0.05, 1e4, 10, 12, 0.7,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro u hu
  have hRd_pos : 0 < switchResistance 0.05 1e4 u :=
    switchResistance_pos (by norm_num) (by norm_num) hu
  have hRd_ne : switchResistance 0.05 1e4 u ≠ 0 := ne_of_gt hRd_pos
  refine ⟨hRd_pos,
    quadTraj ![0, 0, 0] ![0, 0, diodeVoltageDrop 0.7 u / switchResistance 0.05 1e4 u]
      ![12 / 1e-5, 0, 0],
    fun i => contDiff_quadTraj _ _ _ i, ?_, ?_⟩
  · rw [hfDiode_el_iff 1e-5 1e-8 1e-8 1e-3 0.01 1 (switchResistance 0.05 1e4 u) 10 12
      (diodeVoltageDrop 0.7 u) (by norm_num) (by norm_num) hRd_ne]
    simp
  · rw [← hfDiode_stateSpace_iff 1e-5 1e-8 1e-8 1e-3 0.01 1 (switchResistance 0.05 1e4 u) 10
      12 0.7 u (by norm_num) (by norm_num) (by norm_num) hRd_ne,
      hfDiode_el_iff 1e-5 1e-8 1e-8 1e-3 0.01 1 (switchResistance 0.05 1e4 u) 10 12
        (diodeVoltageDrop 0.7 u) (by norm_num) (by norm_num) hRd_ne]
    simp

/-- On the Section 5.1 physical parameters of the high-fidelity diode rectifier (mode $u = 1$),
there exists a smooth ($C^\infty$) trajectory $q$ satisfying the Section 4.3.1 Euler-Lagrange
equations (Eqs. 36–39) at $t = 0$ that violates the printed $\ddot{q}_{Lc}$ equation on line 421
($\ddot{q}_{Lc} = \frac{R_L}{L_c}\dot{q}_s - \frac{-R_L - R_c}{L_c}\dot{q}_{Lc}
- \frac{q_{Lc}}{C L_s}$) (see `README.md#formalization-notes`). -/
theorem hfDiode_errata_qLc_printed_discrepancy :
    ∃ (L_s L_c C_d C R_s R_c R_d R_L V_i V_D : ℝ) (q : Fin 3 → ℝ → ℝ),
      0 < L_s ∧ 0 < L_c ∧ 0 < C_d ∧ 0 < C ∧ 0 < R_s ∧ 0 < R_c ∧ 0 < R_d ∧ 0 < R_L ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (q i)) ∧
      EulerLagrangeEquation (hfDiodeLagrangian L_s L_c C_d C V_i V_D)
        (hfDiodeDissipation R_s R_c R_d R_L) (fun _ => 0) q 0 ∧
      accAt q 0 1 ≠
        R_L / L_c * velAt q 0 0 - (-R_L - R_c) / L_c * velAt q 0 1 -
          posAt q 0 1 / (C * L_s) := by
  let q := quadTraj ![0, 1, 0] ![0, 1, 0.7 / 0.05]
    ![22 / 1e-5, (-11) / 1e-8 - 1 / (1e-3 * 1e-8), 0]
  refine ⟨1e-5, 1e-8, 1e-8, 1e-3, 0.01, 1, 0.05, 10, 12, 0.7, q,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    fun i => contDiff_quadTraj _ _ _ i, ?_, ?_⟩
  · rw [hfDiode_el_iff 1e-5 1e-8 1e-8 1e-3 0.01 1 0.05 10 12 0.7
      (by norm_num) (by norm_num) (by norm_num)]
    simp [q]
    norm_num
  · simp [q]
    norm_num

/-- On the Section 5.1 physical parameters of the high-fidelity diode rectifier (mode $u = 1$),
there exists a smooth ($C^\infty$) trajectory $q$ satisfying the Section 4.3.1 Euler-Lagrange
equations (Eqs. 36–39) at $t = 0$ that violates the printed state-space system with
$\mathbf{A}_{\mathrm{printed}}(u)$ (entry $(1, 3) = \frac{R_c}{L_s}$, line 432) (see
`README.md#formalization-notes`). -/
theorem hfDiode_errata_matrixA_entry02_discrepancy :
    ∃ (L_s L_c C_d C R_s R_c R_d R_L V_i V_d_on : ℝ) (q : Fin 3 → ℝ → ℝ),
      0 < L_s ∧ 0 < L_c ∧ 0 < C_d ∧ 0 < C ∧ 0 < R_s ∧ 0 < R_c ∧ 0 < R_d ∧ 0 < R_L ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (q i)) ∧
      EulerLagrangeEquation
        (hfDiodeLagrangian L_s L_c C_d C V_i (diodeVoltageDrop V_d_on 1))
        (hfDiodeDissipation R_s R_c R_d R_L) (fun _ => 0) q 0 ∧
      vecDeriv (hfDiodeStateVec C_d C q) 0 ≠
        mulVec (hfDiodeMatrixAPrinted L_s L_c C_d C R_s R_c R_d R_L)
          (hfDiodeStateVec C_d C q 0) +
        mulVec (hfDiodeMatrixB L_s C_d R_d 1)
          (hfConverterInputVec V_i V_d_on) := by
  let q := quadTraj ![0, 1, 0] ![0, 1, 0.7 / 0.05]
    ![22 / 1e-5, (-11) / 1e-8 - 1 / (1e-3 * 1e-8), 0]
  refine ⟨1e-5, 1e-8, 1e-8, 1e-3, 0.01, 1, 0.05, 10, 12, 0.7, q,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    fun i => contDiff_quadTraj _ _ _ i, ?_, ?_⟩
  · rw [diodeVoltageDrop_one, hfDiode_el_iff 1e-5 1e-8 1e-8 1e-3 0.01 1 0.05 10 12 0.7
      (by norm_num) (by norm_num) (by norm_num)]
    simp [q]
    norm_num
  · intro heq
    have h0 := congrFun heq 0
    rw [vecDeriv_hfDiodeStateVec] at h0
    simp only [hfDiodeMatrixAPrinted, hfDiodeStateVec, hfDiodeMatrixB, hfConverterInputVec,
      mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, Pi.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, q,
      posAt_quadTraj_zero, velAt_quadTraj_zero, accAt_quadTraj_zero] at h0
    norm_num at h0

end Papers.arxiv_2406_09826

end
