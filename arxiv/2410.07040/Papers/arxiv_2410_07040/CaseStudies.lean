module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cédric Join, Emmanuel Delaleau, Michel
   Fliess, "The Euler-Lagrange equation and optimal control: Preliminary results",
   arXiv:2410.07040, https://arxiv.org/abs/2410.07040. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07040.ModuleSetting
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Case Studies: Simplified DC Motor and Nonlinear Flat System

Formalization of Sections 5 and 6 of Join, Delaleau, and Fliess,
*The Euler-Lagrange equation and optimal control: Preliminary results* (`arXiv:2410.07040`):

1. **Simplified DC motor (Section 5.2, Eqs. 14–16)**:
   - Physical-to-state parameter definitions `dcMotorA`, `dcMotorB`, `dcMotorC`, `dcMotorD`,
     `dcMotorE`, state-space matrices `dcMotorStateMatrix` and `dcMotorInputMatrix`, and nominal
     parameter positivity (`dcMotor_nominal_params_pos`).
   - Kalman controllability of the nominal DC motor (`dcMotor_isControllable`).
   - Differential flatness parameterization `dcMotorFlatControl` of Eq. (15) and
     two-way state-trajectory equivalence `dcMotor_flat_control_iff`.
   - Second-order Euler-Lagrange operator `eulerLagrangeOrder2` and exact derivation of the
     fourth-order linear Euler-Lagrange ODE (`dcMotor_eulerLagrange_iff`,
     `dcMotor_eulerLagrange_ode`) associated with the quadratic criterion Eq. (16).
   - Disturbance load torque `dcMotorLoadTorque`, variational homeostat under parameter
     uncertainty `d_sys` and load torque `τ_l` (`dcMotor_perturbed_homeostat`), and closed-loop
     intelligent proportional (iP) error dynamics with $K_P = 5$ and $\alpha = 105$
     (`dcMotor_ip_closed_loop`, `dcMotor_ip_nominal_closed_loop`).
2. **Nonlinear flat system (Section 6.2, Eq. 17)**:
   - Flatness parameterization `nonlinearFlatControl` of Eq. (17), equivalence
     `nonlinearFlatSystem_iff`, and nominal parameter check `nonlinear_nominal_params_ne_zero`.
   - First-order Euler-Lagrange operator `eulerLagrangeOrder1` comparing the energy-oriented
     Lagrangian `nonlinearEnergyLagrangian` (`nonlinearEnergy_eulerLagrange_iff`) with the
     linear-like Lagrangian `nonlinearLinearLagrangian` (`nonlinearLinear_eulerLagrange_iff`),
     together with the closed-form two-point boundary-value trajectory `nonlinearLinearBvpTraj`
     (`nonlinearLinearBvpTraj_exp_form`, `nonlinearLinear_bvp_solution`).
   - Variational homeostat under parameter uncertainty (`nonlinear_perturbed_homeostat`) and
     closed-loop iP tracking dynamics with gain $K_P = -10$ (`nonlinear_ip_closed_loop`).

## Main declarations

- `Papers.arxiv_2410_07040.dcMotorA`, `Papers.arxiv_2410_07040.dcMotorB`,
  `Papers.arxiv_2410_07040.dcMotorC`, `Papers.arxiv_2410_07040.dcMotorD`,
  `Papers.arxiv_2410_07040.dcMotorE`, `Papers.arxiv_2410_07040.dcMotorStateMatrix`,
  `Papers.arxiv_2410_07040.dcMotorInputMatrix`,
  `Papers.arxiv_2410_07040.dcMotor_nominal_params_pos`,
  `Papers.arxiv_2410_07040.dcMotor_isControllable`
- `Papers.arxiv_2410_07040.dcMotorFlatControl`,
  `Papers.arxiv_2410_07040.dcMotor_flat_control_iff`
- `Papers.arxiv_2410_07040.eulerLagrangeOrder2`, `Papers.arxiv_2410_07040.dcMotorLagrangian`,
  `Papers.arxiv_2410_07040.dcMotor_eulerLagrange_iff`,
  `Papers.arxiv_2410_07040.dcMotor_eulerLagrange_ode`
- `Papers.arxiv_2410_07040.dcMotorLoadTorque`,
  `Papers.arxiv_2410_07040.dcMotor_perturbed_homeostat`,
  `Papers.arxiv_2410_07040.dcMotor_ip_closed_loop`,
  `Papers.arxiv_2410_07040.dcMotor_ip_nominal_closed_loop`
- `Papers.arxiv_2410_07040.nonlinearFlatControl`,
  `Papers.arxiv_2410_07040.nonlinearFlatSystem_iff`,
  `Papers.arxiv_2410_07040.nonlinear_nominal_params_ne_zero`
- `Papers.arxiv_2410_07040.eulerLagrangeOrder1`,
  `Papers.arxiv_2410_07040.nonlinearEnergyLagrangian`,
  `Papers.arxiv_2410_07040.nonlinearLinearLagrangian`,
  `Papers.arxiv_2410_07040.nonlinearEnergy_eulerLagrange_iff`,
  `Papers.arxiv_2410_07040.nonlinearLinear_eulerLagrange_iff`,
  `Papers.arxiv_2410_07040.nonlinearLinearBvpTraj`,
  `Papers.arxiv_2410_07040.nonlinearLinear_bvp_solution`
- `Papers.arxiv_2410_07040.nonlinear_perturbed_homeostat`,
  `Papers.arxiv_2410_07040.nonlinear_ip_closed_loop`

## Source correspondence

Compiled `Conf_0.tex`, Sections 5 and 6:
- Section 5.2, Eq. (14): `dcMotorA`, `dcMotorB`, `dcMotorC`, `dcMotorD`,
  `dcMotorE`, `dcMotorStateMatrix`, `dcMotorInputMatrix`, `dcMotor_nominal_params_pos`,
  `dcMotor_isControllable`
- Eq. (15): `dcMotorFlatControl`, `dcMotor_flat_control_iff`
- Eq. (16): `dcMotorLagrangian`, `dcMotor_eulerLagrange_iff`,
  `dcMotor_eulerLagrange_ode`
- Section 5.2 iP control (lines 456–464): `dcMotorLoadTorque`, `dcMotor_perturbed_homeostat`,
  `dcMotor_ip_closed_loop`, `dcMotor_ip_nominal_closed_loop`
- Eq. (17): `nonlinearFlatControl`, `nonlinearFlatSystem_iff`,
  `nonlinear_nominal_params_ne_zero`
- Section 6.2 Comparison between two Lagrangians (lines 636–645): `nonlinearEnergyLagrangian`,
  `nonlinearLinearLagrangian`, `nonlinearEnergy_eulerLagrange_iff`,
  `nonlinearLinear_eulerLagrange_iff`, `nonlinearLinearBvpTraj`,
  `nonlinearLinearBvpTraj_exp_form`, `nonlinearLinear_bvp_solution`
- Section 6.2 Homeostat (lines 683–688): `nonlinear_perturbed_homeostat`,
  `nonlinear_ip_closed_loop`
-/

@[expose] public section

namespace Papers.arxiv_2410_07040

open scoped Matrix

private lemma hasDerivAt_add_comp {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun s ↦ f s + g s) (f' + g') x :=
  hf.add hg

private lemma hasDerivAt_sq_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ (f s) ^ 2) (2 * f x * f') x := by
  convert hf.pow 2 using 1
  norm_num

private lemma hasDerivAt_const_sub_sq {c x : ℝ} :
    HasDerivAt (fun s ↦ (c - s) ^ 2) (-2 * (c - x)) x := by
  have hid : HasDerivAt (fun s : ℝ ↦ s) 1 x := hasDerivAt_id x
  convert hasDerivAt_sq_comp (hid.const_sub c) using 1
  ring

private lemma hasDerivAt_id_sq {x : ℝ} :
    HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x) x := by
  have hid : HasDerivAt (fun s : ℝ ↦ s) 1 x := hasDerivAt_id x
  convert hasDerivAt_sq_comp hid using 1
  ring

private lemma hasDerivAt_id_cube {x : ℝ} :
    HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * x ^ 2) x := by
  have hid : HasDerivAt (fun s : ℝ ↦ s) 1 x := hasDerivAt_id x
  convert hid.pow 3 using 1
  norm_num

private lemma iteratedDeriv_comp_iteratedDeriv (k j : ℕ) (w : ℝ → ℝ) :
    iteratedDeriv k (iteratedDeriv j w) = iteratedDeriv (k + j) w := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ, ih, ← iteratedDeriv_succ, Nat.succ_add]

private lemma contDiff_iteratedDeriv_of_le {n k : ℕ} {y : ℝ → ℝ} (hy : ContDiff ℝ n y)
    (hk : k < n) : Differentiable ℝ (iteratedDeriv k y) := by
  have hcd : ContDiff ℝ (n - k : ℕ) (iteratedDeriv k y) := by
    rw [contDiff_nat_iff_iteratedDeriv]
    refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · have hm' : m + k ≤ n := by omega
      rw [iteratedDeriv_comp_iteratedDeriv]
      exact hy.continuous_iteratedDeriv (m + k) (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hm'))
    · have hm' : m + k < n := by omega
      rw [iteratedDeriv_comp_iteratedDeriv]
      exact hy.differentiable_iteratedDeriv (m + k) (WithTop.coe_lt_coe.mpr (Nat.cast_lt.mpr hm'))
  exact hcd.differentiable (by norm_cast; omega)

private lemma hasDerivAt_iteratedDeriv_of_lt {n k : ℕ} {y : ℝ → ℝ} (hy : ContDiff ℝ n y)
    (hk : k < n) (t : ℝ) : HasDerivAt (iteratedDeriv k y) (iteratedDeriv (k + 1) y t) t := by
  rw [iteratedDeriv_succ]
  exact (contDiff_iteratedDeriv_of_le hy hk t).hasDerivAt

private lemma hasDerivAt_deriv_of_lt {n : ℕ} {y : ℝ → ℝ} (hy : ContDiff ℝ n y) (hn : 1 < n)
    (t : ℝ) : HasDerivAt (deriv y) (iteratedDeriv 2 y t) t := by
  simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_of_lt hy hn t

/-! ### 1. Simplified DC motor modeling, controllability, and flatness (Section 5.2) -/

section DCMotorModel

/-- Section 5.2 (line 424): State-space parameter $a = K_t / J_m$ relating motor current $x_2 = i$
to angular acceleration $\dot{x}_1 = \dot{\omega}$. -/
noncomputable def dcMotorA (J_m K_t : ℝ) : ℝ := K_t / J_m

/-- Section 5.2 (line 425): State-space parameter $b = K_b / L_m$ representing normalized back-EMF
coupling. -/
noncomputable def dcMotorB (L_m K_b : ℝ) : ℝ := K_b / L_m

/-- Section 5.2 (line 426): State-space parameter $c = R_m / L_m$ representing inverse electrical
time constant. -/
noncomputable def dcMotorC (L_m R_m : ℝ) : ℝ := R_m / L_m

/-- Section 5.2 (line 427): State-space parameter $d = 1 / L_m$ representing inverse coil
inductance. -/
noncomputable def dcMotorD (L_m : ℝ) : ℝ := 1 / L_m

/-- Section 5.2 (line 428): State-space parameter $e = 1 / J_m$ representing inverse rotor
inertia. -/
noncomputable def dcMotorE (J_m : ℝ) : ℝ := 1 / J_m

/-- Equation (14): State transition matrix
$A = \begin{pmatrix} 0 & a \\ -b & -c \end{pmatrix}$ of the simplified DC motor. -/
def dcMotorStateMatrix (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => a | 1, 0 => -b | 1, 1 => -c

/-- Equation (14): Input matrix
$B = \begin{pmatrix} 0 \\ d u_{\mathrm{dc}} \end{pmatrix}$ of the simplified DC motor with duty
cycle input $u$. -/
def dcMotorInputMatrix (d u_dc : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ match i with | 0 => 0 | 1 => d * u_dc

/-- Section 5.2 (lines 408–428): Strict positivity (and hence non-vanishing) of the nominal
physical parameters ($J_m = 2.7$, $K_t = 2.62$, $L_m = 0.153$, $R_m = 0.465$, $K_b = 2.62$,
$u_{\mathrm{dc}} = 500$), their exact derived ratios, and the paper's rounded state-space
constants ($a = 0.970$, $b = 171$, $c = 30.3$, $d = 65.1$, $e = 0.370$). -/
theorem dcMotor_nominal_params_pos :
    (0 < (2.7 : ℝ) ∧ 0 < (2.62 : ℝ) ∧ 0 < (0.153 : ℝ) ∧ 0 < (0.465 : ℝ) ∧
      0 < (500 : ℝ)) ∧
    (0 < dcMotorA 2.7 2.62 ∧ 0 < dcMotorB 0.153 2.62 ∧ 0 < dcMotorC 0.153 0.465 ∧
      0 < dcMotorD 0.153 ∧ 0 < dcMotorE 2.7) ∧
    (0 < (0.970 : ℝ) ∧ 0 < (171 : ℝ) ∧ 0 < (30.3 : ℝ) ∧ 0 < (65.1 : ℝ) ∧
      0 < (0.370 : ℝ)) := by
  unfold dcMotorA dcMotorB dcMotorC dcMotorD dcMotorE; norm_num

/-- Section 5.2 (line 438): The nominal DC motor pair
`(dcMotorStateMatrix a b c, dcMotorInputMatrix d u_dc)` satisfies Kalman's controllability
criterion `Matrix.IsControllable` whenever $a \neq 0$, $d \neq 0$, and $u_{\mathrm{dc}} \neq 0$. -/
theorem dcMotor_isControllable {a b c d u_dc : ℝ} (ha : a ≠ 0) (hd : d ≠ 0) (hu_dc : u_dc ≠ 0) :
    Matrix.IsControllable (dcMotorStateMatrix a b c) (dcMotorInputMatrix d u_dc) := by
  rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Fintype.card_fin, eq_top_iff]
  intro v _
  let e₀ : Fin 1 → ℝ := fun _ ↦ 1
  let c₀ : Fin 2 → ℝ := (dcMotorInputMatrix d u_dc) *ᵥ e₀
  let c₁ : Fin 2 → ℝ := (dcMotorStateMatrix a b c) *ᵥ c₀
  have hβ : d * u_dc ≠ 0 := mul_ne_zero hd hu_dc
  have hc₀0 : c₀ 0 = 0 := by simp [c₀, e₀, dcMotorInputMatrix, Matrix.mulVec, dotProduct]
  have hc₀1 : c₀ 1 = d * u_dc := by simp [c₀, e₀, dcMotorInputMatrix, Matrix.mulVec, dotProduct]
  have hc₁0 : c₁ 0 = a * (d * u_dc) := by
    simp [c₁, dcMotorStateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc₀1]
  have hc₁1 : c₁ 1 = -c * (d * u_dc) := by
    simp [c₁, dcMotorStateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc₀0, hc₀1]
  have hv_eq : v = (v 0 * (a * (d * u_dc))⁻¹) • c₁ +
      ((v 1 + c * v 0 * a⁻¹) * (d * u_dc)⁻¹) • c₀ := by
    ext i; fin_cases i
    · simp [hc₀0, hc₁0]; field_simp [ha, hβ]
    · simp [hc₀1, hc₁1]; field_simp [ha, hβ]; ring
  rw [hv_eq]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · apply Submodule.mem_iSup_of_mem 1
    apply Submodule.mem_iSup_of_mem (Finset.mem_range.mpr (by decide))
    exact ⟨e₀, by simp [c₁, c₀, pow_one, Matrix.mulVec_mulVec]⟩
  · apply Submodule.mem_iSup_of_mem 0
    apply Submodule.mem_iSup_of_mem (Finset.mem_range.mpr (by decide))
    exact ⟨e₀, by simp [c₀]⟩

/-- Equation (15): Flatness parameterization expressing the duty-cycle input $u$ in
terms of the flat output $y = x_1$ and its first two derivatives $\dot{y}, \ddot{y}$:
$u = \frac{1}{d u_{\mathrm{dc}}}\left(\frac{\ddot{y} + c \dot{y}}{a} + b y\right)$. -/
noncomputable def dcMotorFlatControl (a b c d u_dc y dy ddy : ℝ) : ℝ :=
  (1 / (d * u_dc)) * ((ddy + c * dy) / a + b * y)

/-- Equation (15): A state trajectory $(x_1, x_2)$ (with differentiable $x_2$)
and control $u$ solve the nominal DC motor ODE ($\tau_l \equiv 0$, $y = x_1$) if and only if
$\dot{x}_1$ is differentiable, $x_2 = \dot{x}_1 / a$, and $u$ is given by `dcMotorFlatControl`
applied to $(x_1, \dot{x}_1, \ddot{x}_1)$. -/
theorem dcMotor_flat_control_iff {a b c d u_dc : ℝ} (ha : a ≠ 0) (hd : d ≠ 0)
    (hu_dc : u_dc ≠ 0) {x₁ x₂ u : ℝ → ℝ} (hx₂ : Differentiable ℝ x₂) :
    (∀ t, deriv x₁ t = a * x₂ t ∧
      deriv x₂ t = -b * x₁ t - c * x₂ t + d * u_dc * u t) ↔
    (Differentiable ℝ (deriv x₁) ∧
      ∀ t, x₂ t = deriv x₁ t / a ∧
        u t = dcMotorFlatControl a b c d u_dc (x₁ t) (deriv x₁ t)
          (iteratedDeriv 2 x₁ t)) := by
  have hβ : d * u_dc ≠ 0 := mul_ne_zero hd hu_dc
  constructor
  · intro hode
    have hderiv_eq : deriv x₁ = fun t ↦ a * x₂ t := funext fun t ↦ (hode t).1
    refine ⟨by rw [hderiv_eq]; exact hx₂.const_mul a, fun t ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hode t
    have hx₂_eq : x₂ t = deriv x₁ t / a := by rw [h1, mul_div_cancel_left₀ _ ha]
    have hddy : iteratedDeriv 2 x₁ t = a * deriv x₂ t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq, deriv_const_mul _ (hx₂ t)]
    refine ⟨hx₂_eq, ?_⟩; unfold dcMotorFlatControl; rw [hddy, h2, hx₂_eq]; field_simp [ha, hβ]; ring
  · rintro ⟨hd1, hflat⟩ t
    obtain ⟨hx₂_eq, hu_eq⟩ := hflat t
    have hx₂_fun : x₂ = fun s ↦ deriv x₁ s / a := funext fun s ↦ (hflat s).1
    have hdx₂ : deriv x₂ t = iteratedDeriv 2 x₁ t / a := by
      rw [hx₂_fun, deriv_div_const, iteratedDeriv_succ, iteratedDeriv_one]
    refine ⟨by rw [hx₂_eq, mul_div_cancel₀ _ ha], ?_⟩
    rw [hdx₂, hu_eq, hx₂_eq]; unfold dcMotorFlatControl; field_simp [ha, hβ]; ring

end DCMotorModel

/-! ### 2. Quadratic criterion and fourth-order Euler-Lagrange ODE (Section 5.2, Eq. 16) -/

section DCMotorEulerLagrange

/-- Second-order Euler-Lagrange differential expression
$\frac{\partial L}{\partial y}(y(t), \dot{y}(t), \ddot{y}(t)) -
\frac{d}{dt}\frac{\partial L}{\partial \dot{y}}(y(t), \dot{y}(t), \ddot{y}(t)) +
\frac{d^2}{dt^2}\frac{\partial L}{\partial \ddot{y}}(y(t), \dot{y}(t), \ddot{y}(t))$
for a Lagrangian $L(y, \dot{y}, \ddot{y})$. -/
noncomputable def eulerLagrangeOrder2 (L : ℝ → ℝ → ℝ → ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦ L s (deriv y t) (iteratedDeriv 2 y t)) (y t) -
    deriv (fun s ↦ deriv (fun v ↦ L (y s) v (iteratedDeriv 2 y s)) (deriv y s)) t +
    iteratedDeriv 2
      (fun s ↦ deriv (fun w ↦ L (y s) (deriv y s) w) (iteratedDeriv 2 y s)) t

/-- Equation (16): Instantaneous quadratic Lagrangian
$\mathcal{L}_1(y, \dot{y}, \ddot{y}) = u(y, \dot{y}, \ddot{y})^2 + (y_f - y)^2 + \dot{y}^2 + y^2$
for the DC motor horizon optimization problem. -/
noncomputable def dcMotorLagrangian (a b c d u_dc y_f y dy ddy : ℝ) : ℝ :=
  (dcMotorFlatControl a b c d u_dc y dy ddy) ^ 2 + (y_f - y) ^ 2 + dy ^ 2 + y ^ 2

private lemma hasDerivAt_dcMotorLagrangian_y (a b c d u_dc y_f y dy ddy : ℝ) :
    HasDerivAt (fun s ↦ dcMotorLagrangian a b c d u_dc y_f s dy ddy)
      (2 * (b / (d * u_dc)) * dcMotorFlatControl a b c d u_dc y dy ddy -
        2 * (y_f - y) + 2 * y) y := by
  unfold dcMotorLagrangian dcMotorFlatControl
  have hu : HasDerivAt (fun s ↦ (1 / (d * u_dc)) * ((ddy + c * dy) / a + b * s))
      ((1 / (d * u_dc)) * (b * 1)) y :=
    (((hasDerivAt_id y).const_mul b).const_add ((ddy + c * dy) / a)).const_mul (1 / (d * u_dc))
  convert hasDerivAt_add_comp (hasDerivAt_add_comp (hasDerivAt_add_comp (hasDerivAt_sq_comp hu)
    (hasDerivAt_const_sub_sq (c := y_f) (x := y))) (hasDerivAt_const y (dy ^ 2)))
    (hasDerivAt_id_sq (x := y)) using 1
  ring

private lemma hasDerivAt_dcMotorLagrangian_dy (a b c d u_dc y_f y dy ddy : ℝ) :
    HasDerivAt (fun v ↦ dcMotorLagrangian a b c d u_dc y_f y v ddy)
      (2 * (c / (a * d * u_dc)) * dcMotorFlatControl a b c d u_dc y dy ddy + 2 * dy) dy := by
  unfold dcMotorLagrangian dcMotorFlatControl
  have hu : HasDerivAt (fun v ↦ (1 / (d * u_dc)) * ((ddy + c * v) / a + b * y))
      ((1 / (d * u_dc)) * (c * 1 / a)) dy :=
    ((((((hasDerivAt_id dy).const_mul c).const_add ddy).div_const a).add_const (b * y)).const_mul
      (1 / (d * u_dc)))
  convert hasDerivAt_add_comp (hasDerivAt_add_comp (hasDerivAt_add_comp (hasDerivAt_sq_comp hu)
    (hasDerivAt_const dy ((y_f - y) ^ 2))) (hasDerivAt_id_sq (x := dy)))
    (hasDerivAt_const dy (y ^ 2)) using 1
  ring

private lemma hasDerivAt_dcMotorLagrangian_ddy (a b c d u_dc y_f y dy ddy : ℝ) :
    HasDerivAt (fun w ↦ dcMotorLagrangian a b c d u_dc y_f y dy w)
      (2 * (1 / (a * d * u_dc)) * dcMotorFlatControl a b c d u_dc y dy ddy) ddy := by
  unfold dcMotorLagrangian dcMotorFlatControl
  have hu : HasDerivAt (fun w ↦ (1 / (d * u_dc)) * ((w + c * dy) / a + b * y))
      ((1 / (d * u_dc)) * (1 / a)) ddy :=
    (((((hasDerivAt_id ddy).add_const (c * dy)).div_const a).add_const (b * y)).const_mul
      (1 / (d * u_dc)))
  convert hasDerivAt_add_comp (hasDerivAt_add_comp (hasDerivAt_add_comp (hasDerivAt_sq_comp hu)
    (hasDerivAt_const ddy ((y_f - y) ^ 2))) (hasDerivAt_const ddy (dy ^ 2)))
    (hasDerivAt_const ddy (y ^ 2)) using 1
  ring

/-- Equation (16): Exact equivalence between the Euler-Lagrange
stationarity condition for `dcMotorLagrangian` and the fourth-order constant-coefficient linear
ODE in the flat output $y$. -/
theorem dcMotor_eulerLagrange_iff {a b c d u_dc y_f : ℝ} (ha : a ≠ 0) (hd : d ≠ 0)
    (hu_dc : u_dc ≠ 0) {y : ℝ → ℝ} (hy : ContDiff ℝ 4 y) (t : ℝ) :
    eulerLagrangeOrder2 (dcMotorLagrangian a b c d u_dc y_f) y t = 0 ↔
      (1 / (a * d * u_dc) ^ 2) * iteratedDeriv 4 y t +
        (2 * b / (a * (d * u_dc) ^ 2) - c ^ 2 / (a * d * u_dc) ^ 2 - 1) *
          iteratedDeriv 2 y t +
        ((b / (d * u_dc)) ^ 2 + 2) * y t = y_f := by
  have hβ : d * u_dc ≠ 0 := mul_ne_zero hd hu_dc
  have hd0 : Differentiable ℝ y := by
    simpa using contDiff_iteratedDeriv_of_le hy (by decide : 0 < 4)
  have hd1 : Differentiable ℝ (deriv y) := by
    simpa using contDiff_iteratedDeriv_of_le hy (by decide : 1 < 4)
  have hd2 : Differentiable ℝ (iteratedDeriv 2 y) :=
    contDiff_iteratedDeriv_of_le hy (by decide : 2 < 4)
  let u : ℝ → ℝ := fun s ↦ dcMotorFlatControl a b c d u_dc (y s) (deriv y s) (iteratedDeriv 2 y s)
  have hu_diff : Differentiable ℝ u := by
    unfold u dcMotorFlatControl
    exact (((hd2.add (hd1.const_mul c)).div_const a).add (hd0.const_mul b)).const_mul
      (1 / (d * u_dc))
  have hdu_val : ∀ s, deriv u s =
      dcMotorFlatControl a b c d u_dc (deriv y s) (iteratedDeriv 2 y s) (iteratedDeriv 3 y s) := by
    intro s
    unfold u dcMotorFlatControl
    have h1 := (hasDerivAt_iteratedDeriv_of_lt hy (by decide : 2 < 4) s).add
      ((hasDerivAt_deriv_of_lt hy (by decide : 1 < 4) s).const_mul c)
    exact (((h1.div_const a).add ((hd0 s).hasDerivAt.const_mul b)).const_mul
      (1 / (d * u_dc))).deriv
  have hddu_val : ∀ s, iteratedDeriv 2 u s =
      dcMotorFlatControl a b c d u_dc (iteratedDeriv 2 y s) (iteratedDeriv 3 y s)
        (iteratedDeriv 4 y s) := by
    intro s
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hdu_val]
    unfold dcMotorFlatControl
    have h1 := (hasDerivAt_iteratedDeriv_of_lt hy (by decide : 3 < 4) s).add
      ((hasDerivAt_iteratedDeriv_of_lt hy (by decide : 2 < 4) s).const_mul c)
    exact (((h1.div_const a).add
      ((hasDerivAt_deriv_of_lt hy (by decide : 1 < 4) s).const_mul b)).const_mul
      (1 / (d * u_dc))).deriv
  have hel : eulerLagrangeOrder2 (dcMotorLagrangian a b c d u_dc y_f) y t =
      2 * ((1 / (a * d * u_dc) ^ 2) * iteratedDeriv 4 y t +
        (2 * b / (a * (d * u_dc) ^ 2) - c ^ 2 / (a * d * u_dc) ^ 2 - 1) *
          iteratedDeriv 2 y t +
        ((b / (d * u_dc)) ^ 2 + 2) * y t - y_f) := by
    unfold eulerLagrangeOrder2
    have py : deriv (fun s ↦ dcMotorLagrangian a b c d u_dc y_f s (deriv y t)
        (iteratedDeriv 2 y t)) (y t) =
        2 * (b / (d * u_dc)) * u t - 2 * (y_f - y t) + 2 * y t :=
      (hasDerivAt_dcMotorLagrangian_y a b c d u_dc y_f (y t) (deriv y t)
        (iteratedDeriv 2 y t)).deriv
    have pdy_fn : (fun s ↦ deriv (fun v ↦ dcMotorLagrangian a b c d u_dc y_f (y s) v
        (iteratedDeriv 2 y s)) (deriv y s)) =
        fun s ↦ 2 * (c / (a * d * u_dc)) * u s + 2 * deriv y s :=
      funext fun s ↦ (hasDerivAt_dcMotorLagrangian_dy a b c d u_dc y_f (y s) (deriv y s)
        (iteratedDeriv 2 y s)).deriv
    have pddy_fn : (fun s ↦ deriv (fun w ↦ dcMotorLagrangian a b c d u_dc y_f (y s)
        (deriv y s) w) (iteratedDeriv 2 y s)) =
        fun s ↦ 2 * (1 / (a * d * u_dc)) * u s :=
      funext fun s ↦ (hasDerivAt_dcMotorLagrangian_ddy a b c d u_dc y_f (y s) (deriv y s)
        (iteratedDeriv 2 y s)).deriv
    have dpdy : deriv (fun s ↦ 2 * (c / (a * d * u_dc)) * u s + 2 * deriv y s) t =
        2 * (c / (a * d * u_dc)) * deriv u t + 2 * iteratedDeriv 2 y t :=
      (((hu_diff t).hasDerivAt.const_mul _).add
        ((hasDerivAt_deriv_of_lt hy (by decide : 1 < 4) t).const_mul 2)).deriv
    have dpddy : iteratedDeriv 2 (fun s ↦ 2 * (1 / (a * d * u_dc)) * u s) t =
        2 * (1 / (a * d * u_dc)) * iteratedDeriv 2 u t := by
      rw [iteratedDeriv_const_mul_field]
    rw [py, pdy_fn, pddy_fn, dpdy, dpddy, hdu_val t, hddu_val t]
    dsimp only [u, dcMotorFlatControl]
    field_simp [ha, hβ]
    ring
  rw [hel]
  constructor <;> intro h <;> linarith

/-- Equation (16): Fourth-order linear Euler-Lagrange differential
equation satisfied by any $C^4$ extremal trajectory $y$ of `dcMotorLagrangian`. -/
theorem dcMotor_eulerLagrange_ode {a b c d u_dc y_f : ℝ} (ha : a ≠ 0) (hd : d ≠ 0)
    (hu_dc : u_dc ≠ 0) {y : ℝ → ℝ} (hy : ContDiff ℝ 4 y) (t : ℝ)
    (hel : eulerLagrangeOrder2 (dcMotorLagrangian a b c d u_dc y_f) y t = 0) :
    (1 / (a * d * u_dc) ^ 2) * iteratedDeriv 4 y t +
      (2 * b / (a * (d * u_dc) ^ 2) - c ^ 2 / (a * d * u_dc) ^ 2 - 1) *
        iteratedDeriv 2 y t +
      ((b / (d * u_dc)) ^ 2 + 2) * y t = y_f :=
  (dcMotor_eulerLagrange_iff ha hd hu_dc hy t).mp hel

end DCMotorEulerLagrange

/-! ### 3. Perturbed DC motor homeostat and iP closed-loop control (Section 5.2) -/

section DCMotorClosedLoop

/-- Section 5.2 (line 462): Disturbance load torque $\tau_l(t) = 0$ for $t \le 2$ and
$\tau_l(t) = 300 \sin(\pi t)$ for $2 < t \le 3$ (and $0$ thereafter). -/
noncomputable def dcMotorLoadTorque (t : ℝ) : ℝ :=
  if t ≤ 2 then 0 else if t ≤ 3 then 300 * Real.sin (Real.pi * t) else 0

lemma dcMotorLoadTorque_of_le_two {t : ℝ} (ht : t ≤ 2) : dcMotorLoadTorque t = 0 := by
  simp [dcMotorLoadTorque, ht]

lemma dcMotorLoadTorque_of_two_lt_le_three {t : ℝ} (ht1 : 2 < t) (ht2 : t ≤ 3) :
    dcMotorLoadTorque t = 300 * Real.sin (Real.pi * t) := by
  simp [dcMotorLoadTorque, not_le.mpr ht1, ht2]

/-- Lumped homeostat perturbation $F_{\mathrm{dc}}$ in the order-$1$ variational dynamics
$\frac{d}{dt}\Delta y = F_{\mathrm{dc}} + \frac{a d u_{\mathrm{dc}}}{c}\Delta u$ of the DC motor
subject to load torque $\tau_l$ and input-gain uncertainty $d_{\mathrm{sys}} \neq d$. -/
noncomputable def dcMotorHomeostatPerturbation
    (a b c d d_sys e u_dc u_star τ_l Δy dΔx₂ Δu : ℝ) : ℝ :=
  -(a * b / c) * Δy - (a / c) * dΔx₂ + (a * (d_sys - d) * u_dc / c) * (u_star + Δu) - e * τ_l

/-- Section 5.2 (lines 430–436, 456–464): Order-$1$ variational homeostat for the perturbed DC
motor with uncertain parameter $d_{\mathrm{sys}}$ and load torque $\tau_l$: the tracking error
$\Delta y = x_1 - x_1^\star$ satisfies
$\frac{d}{dt}\Delta y(t) = F_{\mathrm{dc}}(t) + \frac{a d u_{\mathrm{dc}}}{c}\Delta u(t)$. -/
theorem dcMotor_perturbed_homeostat {a b c d d_sys e u_dc : ℝ} (hc : c ≠ 0)
    {x₁ x₂ u x₁_star x₂_star u_star τ_l : ℝ → ℝ}
    (hx₁ : Differentiable ℝ x₁) (hx₁_star : Differentiable ℝ x₁_star) (t : ℝ)
    (hnom1 : deriv x₁_star t = a * x₂_star t)
    (hnom2 : deriv x₂_star t = -b * x₁_star t - c * x₂_star t + d * u_dc * u_star t)
    (hpert1 : deriv x₁ t = a * x₂ t - e * τ_l t)
    (hpert2 : deriv x₂ t = -b * x₁ t - c * x₂ t + d_sys * u_dc * u t) :
    let Δy : ℝ → ℝ := fun s ↦ x₁ s - x₁_star s
    let Δu : ℝ → ℝ := fun s ↦ u s - u_star s
    deriv Δy t =
      dcMotorHomeostatPerturbation a b c d d_sys e u_dc (u_star t) (τ_l t) (Δy t)
        (deriv x₂ t - deriv x₂_star t) (Δu t) +
      (a * d * u_dc / c) * Δu t := by
  intro Δy Δu
  have hderiv : deriv Δy t = deriv x₁ t - deriv x₁_star t :=
    ((hx₁ t).hasDerivAt.sub (hx₁_star t).hasDerivAt).deriv
  rw [hderiv, hpert1, hnom1, hpert2, hnom2]
  dsimp only [Δy, Δu, dcMotorHomeostatPerturbation]
  field_simp [hc]
  ring

/-- Section 5.2 (lines 456–460) and Eq. (11): Closing the order-$1$ homeostat
$\frac{d}{dt}\Delta y(t) = F(t) + \alpha \Delta u(t)$ ($\alpha \neq 0$) with the intelligent
proportional (iP) control law $\Delta u(t) = -\frac{F_{\mathrm{est}}(t) + K_P \Delta y(t)}{\alpha}$
yields the closed-loop error dynamics $\frac{d}{dt}\Delta y(t) + K_P \Delta y(t) = F(t) -
F_{\mathrm{est}}(t)$. -/
theorem dcMotor_ip_closed_loop {α K_P : ℝ} (hα : α ≠ 0) {Δy Δu F F_est : ℝ → ℝ} (t : ℝ)
    (hhomeo : deriv Δy t = F t + α * Δu t)
    (hip : Δu t = -(F_est t + K_P * Δy t) / α) :
    deriv Δy t + K_P * Δy t = F t - F_est t := by
  rw [hhomeo, hip]
  field_simp [hα]
  ring

/-- Section 5.2 (lines 457–459): Specialization of `dcMotor_ip_closed_loop` to the paper's DC
motor iP controller gains $K_P = 5$ and $\alpha = 105$, yielding $\frac{d}{dt}\Delta y(t) +
5 \Delta y(t) = F(t) - F_{\mathrm{est}}(t)$. -/
theorem dcMotor_ip_nominal_closed_loop {Δy Δu F F_est : ℝ → ℝ} (t : ℝ)
    (hhomeo : deriv Δy t = F t + 105 * Δu t)
    (hip : Δu t = -(F_est t + 5 * Δy t) / 105) :
    deriv Δy t + 5 * Δy t = F t - F_est t :=
  dcMotor_ip_closed_loop (by norm_num : (105 : ℝ) ≠ 0) t hhomeo hip

end DCMotorClosedLoop

/-! ### 4. Nonlinear flat system, Euler-Lagrange comparison, and homeostat (Section 6.2) -/

section NonlinearSystem

/-- Equation (17): Flatness parameterization
$u = \frac{\mathfrak{T} \dot{y} + y^3}{\mathfrak{K}}$ of the first-order nonlinear system
$\mathfrak{T} \dot{y} + y^3 = \mathfrak{K} u$. -/
noncomputable def nonlinearFlatControl (T_c K_c y dy : ℝ) : ℝ :=
  (T_c * dy + y ^ 3) / K_c

/-- Equation (17): For $\mathfrak{K} \neq 0$, a state-control pair $(y, u)$
satisfies $\mathfrak{T} \dot{y} + y^3 = \mathfrak{K} u$ if and only if
$u = \mathrm{nonlinearFlatControl}\;\mathfrak{T}\;\mathfrak{K}\;y\;\dot{y}$. -/
theorem nonlinearFlatSystem_iff {T_c K_c y u dy : ℝ} (hK : K_c ≠ 0) :
    T_c * dy + y ^ 3 = K_c * u ↔ u = nonlinearFlatControl T_c K_c y dy := by
  unfold nonlinearFlatControl
  constructor
  · intro h; rw [h, mul_div_cancel_left₀ _ hK]
  · intro h; rw [h, mul_div_cancel₀ _ hK]

/-- Section 6.2 (line 631): Non-vanishing of the nominal nonlinear system parameters
$\mathfrak{T} = 2$ and $\mathfrak{K} = 0.1$. -/
theorem nonlinear_nominal_params_ne_zero : (2 : ℝ) ≠ 0 ∧ (0.1 : ℝ) ≠ 0 := by
  norm_num

/-- First-order Euler-Lagrange differential expression
$\frac{\partial L}{\partial y}(y(t), \dot{y}(t)) -
\frac{d}{dt}\frac{\partial L}{\partial \dot{y}}(y(t), \dot{y}(t))$
for a Lagrangian $L(y, \dot{y})$. -/
noncomputable def eulerLagrangeOrder1 (L : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦ L s (deriv y t)) (y t) -
    deriv (fun s ↦ deriv (fun v ↦ L (y s) v) (deriv y s)) t

/-- Section 6.2 (line 637): Energy-oriented Lagrangian
$\mathcal{L}_{\mathrm{energ}}(y, \dot{y}) = (y_f - y)^2 + u(y, \dot{y})^2 =
(y_f - y)^2 + \left(\frac{\mathfrak{T} \dot{y} + y^3}{\mathfrak{K}}\right)^2$. -/
noncomputable def nonlinearEnergyLagrangian (T_c K_c y_f y dy : ℝ) : ℝ :=
  (y_f - y) ^ 2 + (nonlinearFlatControl T_c K_c y dy) ^ 2

/-- Section 6.2 (line 642): Linear-like quadratic Lagrangian
$\mathcal{L}_{\mathrm{lin}}(y, \dot{y}) = (y_f - y)^2 + \dot{y}^2$. -/
def nonlinearLinearLagrangian (y_f y dy : ℝ) : ℝ :=
  (y_f - y) ^ 2 + dy ^ 2

private lemma hasDerivAt_nonlinearEnergyLagrangian_y (T_c K_c y_f y dy : ℝ) :
    HasDerivAt (fun s ↦ nonlinearEnergyLagrangian T_c K_c y_f s dy)
      (-2 * (y_f - y) + 2 * nonlinearFlatControl T_c K_c y dy * (3 * y ^ 2 / K_c)) y := by
  unfold nonlinearEnergyLagrangian nonlinearFlatControl
  have hu : HasDerivAt (fun s ↦ (T_c * dy + s ^ 3) / K_c) ((3 * y ^ 2) / K_c) y :=
    ((hasDerivAt_id_cube (x := y)).const_add (T_c * dy)).div_const K_c
  convert hasDerivAt_add_comp (hasDerivAt_const_sub_sq (c := y_f) (x := y))
    (hasDerivAt_sq_comp hu) using 1

private lemma hasDerivAt_nonlinearEnergyLagrangian_dy (T_c K_c y_f y dy : ℝ) :
    HasDerivAt (fun v ↦ nonlinearEnergyLagrangian T_c K_c y_f y v)
      (2 * nonlinearFlatControl T_c K_c y dy * (T_c / K_c)) dy := by
  unfold nonlinearEnergyLagrangian nonlinearFlatControl
  have hu : HasDerivAt (fun v ↦ (T_c * v + y ^ 3) / K_c) (T_c * 1 / K_c) dy :=
    ((((hasDerivAt_id dy).const_mul T_c).add_const (y ^ 3))).div_const K_c
  convert hasDerivAt_add_comp (hasDerivAt_const dy ((y_f - y) ^ 2))
    (hasDerivAt_sq_comp hu) using 1
  ring

/-- Section 6.2 (line 638): Exact derivation of the nonlinear Euler-Lagrange ordinary differential
equation for the energy-oriented Lagrangian $\mathcal{L}_{\mathrm{energ}}$: for $\mathfrak{K} \neq
0$ and twice differentiable $y$, $\frac{\partial \mathcal{L}_{\mathrm{energ}}}{\partial y} -
\frac{d}{dt}\frac{\partial \mathcal{L}_{\mathrm{energ}}}{\partial \dot{y}} = 0$ holds at $t$ if
and only if $y(t) + \frac{1}{\mathfrak{K}^2}\left(3 y(t)^5 - \mathfrak{T}^2 \ddot{y}(t)\right) =
y_f$. -/
theorem nonlinearEnergy_eulerLagrange_iff {T_c K_c y_f : ℝ} (hK : K_c ≠ 0) {y : ℝ → ℝ}
    (hy : ContDiff ℝ 2 y) (t : ℝ) :
    eulerLagrangeOrder1 (nonlinearEnergyLagrangian T_c K_c y_f) y t = 0 ↔
      y t + (1 / K_c ^ 2) * (3 * (y t) ^ 5 - T_c ^ 2 * iteratedDeriv 2 y t) = y_f := by
  have hd0 : Differentiable ℝ y := by
    simpa using contDiff_iteratedDeriv_of_le hy (by decide : 0 < 2)
  have py : deriv (fun s ↦ nonlinearEnergyLagrangian T_c K_c y_f s (deriv y t)) (y t) =
      -2 * (y_f - y t) +
        2 * nonlinearFlatControl T_c K_c (y t) (deriv y t) * (3 * (y t) ^ 2 / K_c) :=
    (hasDerivAt_nonlinearEnergyLagrangian_y T_c K_c y_f (y t) (deriv y t)).deriv
  have pdy_fn : (fun s ↦ deriv (fun v ↦ nonlinearEnergyLagrangian T_c K_c y_f (y s) v)
      (deriv y s)) =
      fun s ↦ 2 * nonlinearFlatControl T_c K_c (y s) (deriv y s) * (T_c / K_c) :=
    funext fun s ↦ (hasDerivAt_nonlinearEnergyLagrangian_dy T_c K_c y_f (y s) (deriv y s)).deriv
  have dpdy : deriv (fun s ↦ 2 * nonlinearFlatControl T_c K_c (y s) (deriv y s) * (T_c / K_c)) t =
      2 * ((T_c * iteratedDeriv 2 y t + 3 * (y t) ^ 2 * deriv y t) / K_c) * (T_c / K_c) := by
    unfold nonlinearFlatControl
    have hy3 : HasDerivAt (fun s ↦ (y s) ^ 3) (3 * (y t) ^ 2 * deriv y t) t := by
      convert ((hd0 t).hasDerivAt.pow 3) using 1
    have hu : HasDerivAt (fun s ↦ (T_c * deriv y s + (y s) ^ 3) / K_c)
        ((T_c * iteratedDeriv 2 y t + 3 * (y t) ^ 2 * deriv y t) / K_c) t :=
      (((hasDerivAt_deriv_of_lt hy (by decide : 1 < 2) t).const_mul T_c).add hy3).div_const K_c
    exact ((hu.const_mul 2).mul_const (T_c / K_c)).deriv
  have hel : eulerLagrangeOrder1 (nonlinearEnergyLagrangian T_c K_c y_f) y t =
      2 * (y t + (1 / K_c ^ 2) * (3 * (y t) ^ 5 - T_c ^ 2 * iteratedDeriv 2 y t) - y_f) := by
    unfold eulerLagrangeOrder1
    rw [py, pdy_fn, dpdy]
    simp only [nonlinearFlatControl]
    field_simp [hK]
    ring
  rw [hel]
  constructor <;> intro h <;> linarith

/-- Section 6.2 (line 642): Exact derivation of the linear Euler-Lagrange ordinary differential
equation for $\mathcal{L}_{\mathrm{lin}}(y, \dot{y}) = (y_f - y)^2 + \dot{y}^2$: for twice
differentiable $y$, $\frac{\partial \mathcal{L}_{\mathrm{lin}}}{\partial y} -
\frac{d}{dt}\frac{\partial \mathcal{L}_{\mathrm{lin}}}{\partial \dot{y}} = 0$ holds at $t$ if
and only if $y(t) - \ddot{y}(t) = y_f$. -/
theorem nonlinearLinear_eulerLagrange_iff (y_f : ℝ) {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) (t : ℝ) :
    eulerLagrangeOrder1 (nonlinearLinearLagrangian y_f) y t = 0 ↔
      y t - iteratedDeriv 2 y t = y_f := by
  have py : deriv (fun s ↦ nonlinearLinearLagrangian y_f s (deriv y t)) (y t) =
      -2 * (y_f - y t) := by
    unfold nonlinearLinearLagrangian
    convert (hasDerivAt_add_comp (hasDerivAt_const_sub_sq (c := y_f) (x := y t))
      (hasDerivAt_const (y t) ((deriv y t) ^ 2))).deriv using 1
    ring
  have pdy_fn : (fun s ↦ deriv (fun v ↦ nonlinearLinearLagrangian y_f (y s) v) (deriv y s)) =
      fun s ↦ 2 * deriv y s := by
    ext s
    unfold nonlinearLinearLagrangian
    convert (hasDerivAt_add_comp (hasDerivAt_const (deriv y s) ((y_f - y s) ^ 2))
      (hasDerivAt_id_sq (x := deriv y s))).deriv using 1
    ring
  have dpdy : deriv (fun s ↦ 2 * deriv y s) t = 2 * iteratedDeriv 2 y t :=
    ((hasDerivAt_deriv_of_lt hy (by decide : 1 < 2) t).const_mul 2).deriv
  have hel : eulerLagrangeOrder1 (nonlinearLinearLagrangian y_f) y t =
      2 * (y t - iteratedDeriv 2 y t - y_f) := by
    unfold eulerLagrangeOrder1
    rw [py, pdy_fn, dpdy]
    ring
  rw [hel]
  constructor <;> intro h <;> linarith

/-- Section 6.2 (line 642): Closed-form boundary-value trajectory
$y(t) = y_f + (y_0 - y_f) \frac{\sinh(T - t)}{\sinh(T)}$ solving the linear Euler-Lagrange
equation $y - \ddot{y} = y_f$ on $[0, T]$ with $y(0) = y_0$ and $y(T) = y_f$. -/
noncomputable def nonlinearLinearBvpTraj (y₀ y_f T t : ℝ) : ℝ :=
  y_f + (y₀ - y_f) * (Real.sinh (T - t) / Real.sinh T)

/-- Exponential form of `nonlinearLinearBvpTraj` via $\sinh(x) = \frac{e^x - e^{-x}}{2}$. -/
theorem nonlinearLinearBvpTraj_exp_form (y₀ y_f T t : ℝ) :
    nonlinearLinearBvpTraj y₀ y_f T t =
      y_f + (y₀ - y_f) *
        ((Real.exp (T - t) - Real.exp (-(T - t))) / (Real.exp T - Real.exp (-T))) := by
  unfold nonlinearLinearBvpTraj
  rw [Real.sinh_eq, Real.sinh_eq, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Section 6.2 (line 642): For any horizon $T > 0$ and endpoints $y_0, y_f \in \mathbb{R}$,
`nonlinearLinearBvpTraj y₀ y_f T` is $C^\infty$, satisfies $y(0) = y_0$ and $y(T) = y_f$, and
solves the Euler-Lagrange equation $y(t) - \ddot{y}(t) = y_f$ for every $t \in \mathbb{R}$. -/
theorem nonlinearLinear_bvp_solution {y₀ y_f T : ℝ} (hT : 0 < T) :
    let y := nonlinearLinearBvpTraj y₀ y_f T
    ContDiff ℝ (⊤ : ℕ∞) y ∧
      y 0 = y₀ ∧
      y T = y_f ∧
      ∀ t, eulerLagrangeOrder1 (nonlinearLinearLagrangian y_f) y t = 0 ∧
        y t - iteratedDeriv 2 y t = y_f := by
  intro y
  have hsinhT : Real.sinh T ≠ 0 := Real.sinh_ne_zero.mpr hT.ne'
  have hcd : ContDiff ℝ (⊤ : ℕ∞) y := by
    unfold y nonlinearLinearBvpTraj
    have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ T - t) := contDiff_const.sub contDiff_id
    exact contDiff_const.add (contDiff_const.mul ((Real.contDiff_sinh.comp hsub).div_const _))
  have hy0 : y 0 = y₀ := by unfold y nonlinearLinearBvpTraj; simp [div_self hsinhT]
  have hyT : y T = y_f := by unfold y nonlinearLinearBvpTraj; simp
  have hode : ∀ t, y t - iteratedDeriv 2 y t = y_f := by
    intro t
    have hsub : ∀ s, HasDerivAt (fun r : ℝ ↦ T - r) (-1) s := fun s ↦ by
      simpa using (hasDerivAt_id s).const_sub T
    have hderiv1 : ∀ s, deriv y s = -(y₀ - y_f) * (Real.cosh (T - s) / Real.sinh T) := by
      intro s; unfold y nonlinearLinearBvpTraj
      have hsinh : HasDerivAt (fun r ↦ Real.sinh (T - r)) (Real.cosh (T - s) * (-1)) s :=
        (Real.hasDerivAt_sinh (T - s)).comp s (hsub s)
      convert ((hsinh.div_const (Real.sinh T)).const_mul (y₀ - y_f)).const_add y_f |>.deriv
        using 1; ring
    have hderiv2 : iteratedDeriv 2 y t = (y₀ - y_f) * (Real.sinh (T - t) / Real.sinh T) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, funext hderiv1]
      have hcosh : HasDerivAt (fun r ↦ Real.cosh (T - r)) (Real.sinh (T - t) * (-1)) t :=
        (Real.hasDerivAt_cosh (T - t)).comp t (hsub t)
      convert ((hcosh.div_const (Real.sinh T)).const_mul (-(y₀ - y_f))).deriv using 1; ring
    rw [hderiv2]; unfold y nonlinearLinearBvpTraj; ring
  have hy2 : ContDiff ℝ 2 y := hcd.of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨hcd, hy0, hyT, fun t ↦ ?_⟩
  exact ⟨(nonlinearLinear_eulerLagrange_iff y_f hy2 t).mpr (hode t), hode t⟩

/-- Lumped homeostat perturbation $F_{\mathrm{nl}}$ in the variational dynamics
$\frac{d}{dt}\Delta y = F_{\mathrm{nl}} + \mathfrak{K}\Delta u$ of the nonlinear system
$\mathfrak{T}_{\mathrm{sys}}\dot{y} + y^3 = \mathfrak{K}_{\mathrm{sys}} u$ around a nominal
trajectory $(y^\star, u^\star)$ of $\mathfrak{T}\dot{y}^\star + (y^\star)^3 = \mathfrak{K}
u^\star$. -/
noncomputable def nonlinearHomeostatPerturbation (T_c K_c T_sys K_sys y_star u_star y u : ℝ) : ℝ :=
  (K_sys * u - y ^ 3) / T_sys - (K_c * u_star - y_star ^ 3) / T_c - K_c * (u - u_star)

/-- Section 6.2 (lines 684–688): Variational homeostat for the perturbed nonlinear system with
uncertain parameters $(\mathfrak{T}_{\mathrm{sys}}, \mathfrak{K}_{\mathrm{sys}})$ around a
nominal trajectory $(y^\star, u^\star)$: the tracking error $\Delta y = y - y^\star$ satisfies
$\frac{d}{dt}\Delta y(t) = F_{\mathrm{nl}}(t) + \mathfrak{K}\Delta u(t)$. -/
theorem nonlinear_perturbed_homeostat {T_c K_c T_sys K_sys : ℝ} (hT : T_c ≠ 0)
    (hT_sys : T_sys ≠ 0) {y u y_star u_star : ℝ → ℝ}
    (hy : Differentiable ℝ y) (hy_star : Differentiable ℝ y_star) (t : ℝ)
    (hnom : T_c * deriv y_star t + (y_star t) ^ 3 = K_c * u_star t)
    (hpert : T_sys * deriv y t + (y t) ^ 3 = K_sys * u t) :
    let Δy : ℝ → ℝ := fun s ↦ y s - y_star s
    let Δu : ℝ → ℝ := fun s ↦ u s - u_star s
    deriv Δy t =
      nonlinearHomeostatPerturbation T_c K_c T_sys K_sys (y_star t) (u_star t) (y t) (u t) +
      K_c * Δu t := by
  intro Δy Δu
  have hderiv : deriv Δy t = deriv y t - deriv y_star t :=
    ((hy t).hasDerivAt.sub (hy_star t).hasDerivAt).deriv
  have hdy : deriv y t = (K_sys * u t - (y t) ^ 3) / T_sys := by rw [eq_div_iff hT_sys]; linarith
  have hdystar : deriv y_star t = (K_c * u_star t - (y_star t) ^ 3) / T_c := by
    rw [eq_div_iff hT]; linarith
  rw [hderiv, hdy, hdystar]; dsimp only [Δu, nonlinearHomeostatPerturbation]; ring

/-- Section 6.2 (line 687): Closing the nonlinear homeostat
$\frac{d}{dt}\Delta y(t) = F(t) + \mathfrak{K}\Delta u(t)$ ($\mathfrak{K} \neq 0$) with the iP
tracking law $u(t) = \frac{1}{\mathfrak{K}}\left(-F_e(t) + K_P \Delta y(t)\right) + u^\star(t)$
at $K_P = -10$ yields $\frac{d}{dt}\Delta y(t) + 10 \Delta y(t) = F(t) - F_e(t)$. -/
theorem nonlinear_ip_closed_loop {K_c : ℝ} (hK : K_c ≠ 0) {y y_star u u_star F F_e : ℝ → ℝ}
    (t : ℝ)
    (hhomeo : deriv (fun s ↦ y s - y_star s) t = F t + K_c * (u t - u_star t))
    (hip : u t = (1 / K_c) * (-F_e t + (-10 : ℝ) * (y t - y_star t)) + u_star t) :
    let Δy : ℝ → ℝ := fun s ↦ y s - y_star s
    deriv Δy t + 10 * Δy t = F t - F_e t := by
  intro Δy
  have hΔu : u t - u_star t = (1 / K_c) * (-F_e t + (-10 : ℝ) * Δy t) := by
    rw [hip]; dsimp only [Δy]; ring
  change deriv Δy t + 10 * Δy t = F t - F_e t
  rw [hhomeo, hΔu]; field_simp [hK]; ring

end NonlinearSystem

end Papers.arxiv_2410_07040
