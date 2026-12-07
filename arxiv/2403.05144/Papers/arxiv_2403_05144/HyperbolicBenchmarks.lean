module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Doehring, Michael
   Schlottke-Lakemper, Gregor J. Gassner, Manuel Torrilhon, "Multirate Time-Integration based on
   Dynamic ODE Partitioning through Adaptively Refined Meshes for Compressible Fluid Dynamics",
   arXiv:2403.05144, https://arxiv.org/abs/2403.05144v2, DOI:
   https://doi.org/10.1016/j.jcp.2024.113223. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Hyperbolic Benchmark Initial Conditions, Curved Half-Annular Mesh, and Ideal MHD Rotor

Formalizes Section 7.2 and Appendices A–B of
Daniel Doehring, Michael Schlottke-Lakemper, Gregor J. Gassner, and Manuel Torrilhon, *Multirate
Time-Integration based on Dynamic ODE Partitioning through Adaptively Refined Meshes for
Compressible Fluid Dynamics* (`arXiv:2403.05144v2`, DOI `10.1016/j.jcp.2024.113223`) in Lean with
standard axioms.

## Main declarations

- **Section 7.2**: `kelvinHelmholtzStrip`, `kelvinHelmholtzRho`, `kelvinHelmholtzVx`,
  `kelvinHelmholtzVy`, `kelvinHelmholtzIC`, `kelvinHelmholtzRho_bounds`, `kelvinHelmholtzVx_bounds`,
  `rayleighTaylorRho`, `rayleighTaylorPressure`, `acousticSoundSpeed`, `rayleighTaylorIC`,
  `not_continuousAt_rayleighTaylorRho`, `continuous_rayleighTaylorPressure`,
  `hasDerivAt_rayleighTaylorPressure`, `acousticSoundSpeed_pos`.
- **Appendices A & B**: `annularEdge1`–`annularEdge4`, `annularEdge2_norm_sq`,
  `annularEdge4_norm_sq`, `annularEdge_corner_12`–`annularEdge_corner_41`, `annularPressureIC`,
  `annularPressureIC_eq_two_iff`, `rotorRadius`, `rotorTaperPaper`, `rotorTaperRepaired`,
  `mhdRotorRhoPaper`, `mhdRotorVxPaper`, `mhdRotorVyPaper`, `mhdRotorRhoRepaired`,
  `mhdRotorVxRepaired`, `mhdRotorVyRepaired`, `rotorTaperPaper_benchmark`,
  `not_continuousAt_mhdRotorRhoPaper`, `not_continuous_mhdRotorRhoPaper_benchmark`,
  `continuous_mhdRotorRhoRepaired`, `continuous_mhdRotorVxRepaired`,
  `continuous_mhdRotorVyRepaired`, `mhdRotorRhoRepaired_bounds`, `mhdRotorRepaired_core`,
  `mhdRotorRepaired_exterior`.

## Source correspondence

- Section 7.2: `kelvinHelmholtzIC`,
  `rayleighTaylorIC`, `acousticSoundSpeed`.
- Appendix A:
  `annularEdge1`–`annularEdge4`, `annularPressureIC`.
- Appendix B: `rotorRadius`, `rotorTaperPaper`, `rotorTaperRepaired`,
  `mhdRotorRhoPaper`, `mhdRotorRhoRepaired`, `mhdRotorVxRepaired`, `mhdRotorVyRepaired`.

## Formalization notes

- **Statement discrepancy in Appendix B (`\label{sec:MHDRotorIC}`, line 2361,
  `arXiv:2403.05144v2`)**: The printed taper $f(r) \coloneqq (r_1 - r) / r_1$ gives
  $f(r_0) = 3/23 \ne 1$ and $1 + 9 f(r_0) = 50/23 \ne 10$ at $r_0 = 1/10, r_1 = 23/200$, creating a
  jump discontinuity on $r = r_0$ (`not_continuous_mhdRotorRhoPaper_benchmark`); the Derigs et al.
  taper $(r_1 - r) / (r_1 - r_0)$ (`rotorTaperRepaired`) restores continuity on $\mathbb{R}^2$.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2403_05144

section PrivateHelpers

private lemma tanh_eq_one_sub_two_div (x : ℝ) : Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hexp : 0 < Real.exp x := Real.exp_pos x
  rw [show 2 * x = x + x by ring, Real.exp_add, Real.exp_neg]; field_simp [hexp.ne']; ring
private lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [tanh_eq_one_sub_two_div, abs_lt]
  have hexp : 0 < Real.exp (2 * x) := Real.exp_pos (2 * x)
  have hpos : 0 < 2 / (Real.exp (2 * x) + 1) := by positivity
  have hlt : 2 / (Real.exp (2 * x) + 1) < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩
private lemma strictMono_tanh : StrictMono Real.tanh := fun a b hab ↦ by
  rw [tanh_eq_one_sub_two_div, tanh_eq_one_sub_two_div]
  have hexp : Real.exp (2 * a) < Real.exp (2 * b) := Real.exp_lt_exp.mpr (by linarith)
  linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by positivity) (by linarith :
    Real.exp (2 * a) + 1 < Real.exp (2 * b) + 1)]

end PrivateHelpers

/-! ### 1. Hyperbolic Benchmark Initial Conditions (Section 7.2) -/

section KelvinHelmholtz

/-- Smooth shear strip $B(y) = \tanh(15 y + 15/2) - \tanh(15 y - 15/2)$ of Kelvin–Helmholtz. -/
noncomputable def kelvinHelmholtzStrip (y : ℝ) : ℝ :=
  Real.tanh (15 * y + 15 / 2) - Real.tanh (15 * y - 15 / 2)
@[simp, grind =] theorem kelvinHelmholtzStrip_apply (y : ℝ) : kelvinHelmholtzStrip y =
    Real.tanh (15 * y + 15 / 2) - Real.tanh (15 * y - 15 / 2) := by rfl
/-- Initial density $\rho(y) = 1/2 + (3/4) B(y)$ of the Kelvin–Helmholtz instability. -/
noncomputable def kelvinHelmholtzRho (y : ℝ) : ℝ := 1 / 2 + 3 / 4 * kelvinHelmholtzStrip y
@[simp, grind =] theorem kelvinHelmholtzRho_apply (y : ℝ) :
    kelvinHelmholtzRho y = 1 / 2 + 3 / 4 * kelvinHelmholtzStrip y := by rfl
/-- Initial streamwise velocity $v_x(y) = \frac{1}{2}(B(y) - 1)$ of Kelvin–Helmholtz. -/
noncomputable def kelvinHelmholtzVx (y : ℝ) : ℝ := 1 / 2 * (kelvinHelmholtzStrip y - 1)
@[simp, grind =] theorem kelvinHelmholtzVx_apply (y : ℝ) :
    kelvinHelmholtzVx y = 1 / 2 * (kelvinHelmholtzStrip y - 1) := by rfl
/-- Initial transverse velocity $v_y(x) = \frac{1}{10} \sin(2\pi x)$ of Kelvin–Helmholtz. -/
noncomputable def kelvinHelmholtzVy (x : ℝ) : ℝ := 1 / 10 * Real.sin (2 * Real.pi * x)
@[simp, grind =] theorem kelvinHelmholtzVy_apply (x : ℝ) :
    kelvinHelmholtzVy x = 1 / 10 * Real.sin (2 * Real.pi * x) := by rfl
/-- Four-component primitive initial state $(\rho, v_x, v_y, 1)$ of Kelvin–Helmholtz. -/
noncomputable def kelvinHelmholtzIC (x y : ℝ) : Fin 4 → ℝ :=
  ![kelvinHelmholtzRho y, kelvinHelmholtzVx y, kelvinHelmholtzVy x, 1]
@[simp, grind =] theorem kelvinHelmholtzIC_apply (x y : ℝ) : kelvinHelmholtzIC x y =
    ![kelvinHelmholtzRho y, kelvinHelmholtzVx y, kelvinHelmholtzVy x, 1] := by rfl
/-- Even symmetry $B(-y) = B(y)$ of `kelvinHelmholtzStrip`. -/
theorem kelvinHelmholtzStrip_neg (y : ℝ) : kelvinHelmholtzStrip (-y) = kelvinHelmholtzStrip y := by
  rw [kelvinHelmholtzStrip_apply, kelvinHelmholtzStrip_apply,
    show 15 * (-y) + 15 / 2 = -(15 * y - 15 / 2) by ring,
    show 15 * (-y) - 15 / 2 = -(15 * y + 15 / 2) by ring, Real.tanh_neg, Real.tanh_neg]; ring
/-- Strict positivity $0 < B(y)$ of `kelvinHelmholtzStrip`. -/
theorem kelvinHelmholtzStrip_pos (y : ℝ) : 0 < kelvinHelmholtzStrip y :=
  sub_pos.mpr (strictMono_tanh (by linarith))
/-- Strict upper bound $B(y) < 2$ of `kelvinHelmholtzStrip`. -/
theorem kelvinHelmholtzStrip_lt_two (y : ℝ) : kelvinHelmholtzStrip y < 2 := by
  rw [kelvinHelmholtzStrip_apply]
  linarith [(abs_lt.mp (abs_tanh_lt_one (15 * y + 15 / 2))).2,
    (abs_lt.mp (abs_tanh_lt_one (15 * y - 15 / 2))).1]
/-- Strict global density bounds $1 / 2 < \rho(y) < 2$ for the Kelvin–Helmholtz initial state. -/
theorem kelvinHelmholtzRho_bounds (y : ℝ) :
    1 / 2 < kelvinHelmholtzRho y ∧ kelvinHelmholtzRho y < 2 :=
  ⟨by linarith [kelvinHelmholtzStrip_pos y, kelvinHelmholtzRho_apply y],
    by linarith [kelvinHelmholtzStrip_lt_two y, kelvinHelmholtzRho_apply y]⟩
/-- Strict global streamwise velocity bounds $-1 / 2 < v_x(y) < 1 / 2$ for Kelvin–Helmholtz. -/
theorem kelvinHelmholtzVx_bounds (y : ℝ) :
    -1 / 2 < kelvinHelmholtzVx y ∧ kelvinHelmholtzVx y < 1 / 2 :=
  ⟨by linarith [kelvinHelmholtzStrip_pos y, kelvinHelmholtzVx_apply y],
    by linarith [kelvinHelmholtzStrip_lt_two y, kelvinHelmholtzVx_apply y]⟩

end KelvinHelmholtz

section RayleighTaylor
/-- Stratified initial density $\rho(y)$ ($2$ for $y \le 1/2$, $1$ for $y > 1/2$). -/
noncomputable def rayleighTaylorRho (y : ℝ) : ℝ := if y ≤ 1 / 2 then 2 else 1
@[simp, grind =] theorem rayleighTaylorRho_apply (y : ℝ) :
    rayleighTaylorRho y = if y ≤ 1 / 2 then 2 else 1 := by rfl
/-- Piecewise-linear hydrostatic pressure $p(y)$ of the Rayleigh–Taylor instability. -/
noncomputable def rayleighTaylorPressure (y : ℝ) : ℝ := if y ≤ 1 / 2 then 2 * y + 1 else y + 3 / 2
theorem rayleighTaylorPressure_def :
    rayleighTaylorPressure = fun y ↦ if y ≤ 1 / 2 then 2 * y + 1 else y + 3 / 2 := by rfl
@[simp, grind =] theorem rayleighTaylorPressure_apply (y : ℝ) :
    rayleighTaylorPressure y = if y ≤ 1 / 2 then 2 * y + 1 else y + 3 / 2 := by rfl
/-- Isentropic acoustic sound speed $c = \sqrt{\gamma p / \rho}$. -/
noncomputable def acousticSoundSpeed (γ p ρ : ℝ) : ℝ := Real.sqrt (γ * p / ρ)
@[simp, grind =] theorem acousticSoundSpeed_apply (γ p ρ : ℝ) :
    acousticSoundSpeed γ p ρ = Real.sqrt (γ * p / ρ) := by rfl
/-- Four-component primitive initial state $(\rho, 0, c k \cos(8\pi x), p)$ of Rayleigh–Taylor. -/
noncomputable def rayleighTaylorIC (γ k x y : ℝ) : Fin 4 → ℝ :=
  ![rayleighTaylorRho y, 0, acousticSoundSpeed γ (rayleighTaylorPressure y) (rayleighTaylorRho y) *
    k * Real.cos (8 * Real.pi * x), rayleighTaylorPressure y]
@[simp, grind =] theorem rayleighTaylorIC_apply (γ k x y : ℝ) : rayleighTaylorIC γ k x y =
    ![rayleighTaylorRho y, 0, acousticSoundSpeed γ (rayleighTaylorPressure y)
      (rayleighTaylorRho y) * k * Real.cos (8 * Real.pi * x), rayleighTaylorPressure y] := by rfl
/-- Jump discontinuity of `rayleighTaylorRho` at the interface $y = 1/2$. -/
theorem not_continuousAt_rayleighTaylorRho : ¬ ContinuousAt rayleighTaylorRho (1 / 2) := by
  intro hcont; let seq : ℕ → ℝ := fun n ↦ 1 / 2 + 1 / ((n : ℝ) + 1)
  have hseq : Tendsto seq atTop (𝓝 (1 / 2)) := by
    simpa [seq] using
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have heval : (rayleighTaylorRho ∘ seq) = fun _ ↦ (1 : ℝ) := funext fun n ↦ by
    simp only [Function.comp_apply, rayleighTaylorRho_apply, seq]
    exact ite_eq_right (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  have hval : rayleighTaylorRho (1 / 2) = 2 := by simp
  have heq : (1 : ℝ) = 2 := tendsto_nhds_unique (heval ▸ tendsto_const_nhds)
    (hval ▸ (hcont.tendsto.comp hseq))
  norm_num at heq
/-- Global continuity of the hydrostatic pressure `rayleighTaylorPressure` across $y = 1/2$. -/
theorem continuous_rayleighTaylorPressure : Continuous rayleighTaylorPressure :=
  Continuous.if_le (by fun_prop : Continuous fun y : ℝ ↦ 2 * y + 1)
    (by fun_prop : Continuous fun y : ℝ ↦ y + (3 / 2 : ℝ))
    continuous_id continuous_const fun _ hy ↦ by linarith
/-- Away from $y = 1/2$, the hydrostatic pressure satisfies $p'(y) = \rho(y)$. -/
theorem hasDerivAt_rayleighTaylorPressure {y : ℝ} (hy : y ≠ 1 / 2) :
    HasDerivAt rayleighTaylorPressure (rayleighTaylorRho y) y := by
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · rw [rayleighTaylorRho_apply, ite_eq_left hlt.le]
    exact (((hasDerivAt_id y).const_mul (2 : ℝ)).add_const (1 : ℝ) |>.congr_deriv (by ring)
      |>.congr_of_eventuallyEq
        (by filter_upwards [Iio_mem_nhds hlt] with z hz using ite_eq_left hz.le))
  · rw [rayleighTaylorRho_apply, ite_eq_right (by linarith)]
    exact ((hasDerivAt_id y).add_const (3 / 2 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hgt] with z hz using ite_eq_right (not_le.mpr hz))
/-- Strict positivity $0 < \rho(y)$ of `rayleighTaylorRho` everywhere on $\mathbb{R}$. -/
theorem rayleighTaylorRho_pos (y : ℝ) : 0 < rayleighTaylorRho y := by
  rw [rayleighTaylorRho_apply]; split_ifs <;> norm_num
/-- Strict positivity $0 < p(y)$ of `rayleighTaylorPressure` for $y \ge 0$. -/
theorem rayleighTaylorPressure_pos {y : ℝ} (hy : 0 ≤ y) : 0 < rayleighTaylorPressure y := by
  rw [rayleighTaylorPressure_apply]; split_ifs <;> linarith
/-- Strict positivity of `acousticSoundSpeed` for $\gamma > 0$, $p > 0$, and $\rho > 0$. -/
theorem acousticSoundSpeed_pos {γ p ρ : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hρ : 0 < ρ) :
    0 < acousticSoundSpeed γ p ρ := Real.sqrt_pos.mpr (by positivity)
/-- Strict positivity of the Rayleigh–Taylor local sound speed on $y \ge 0$ for $\gamma > 0$. -/
theorem acousticSoundSpeed_rayleighTaylor_pos {γ y : ℝ} (hγ : 0 < γ) (hy : 0 ≤ y) :
    0 < acousticSoundSpeed γ (rayleighTaylorPressure y) (rayleighTaylorRho y) :=
  acousticSoundSpeed_pos hγ (rayleighTaylorPressure_pos hy) (rayleighTaylorRho_pos y)

end RayleighTaylor

/-! ### 2. Smooth Annular Mesh and Ideal MHD Rotor (Appendices A & B) -/

section SmoothAnnularMesh

/-- Bottom radial boundary segment $e_1(\xi) = (r_0 + \frac{1}{2}(r_1 - r_0)(\xi + 1),\, 0)$. -/
noncomputable def annularEdge1 (r₀ r₁ ξ : ℝ) : Fin 2 → ℝ :=
  ![r₀ + 1 / 2 * (r₁ - r₀) * (ξ + 1), 0]
@[simp, grind =] theorem annularEdge1_apply (r₀ r₁ ξ : ℝ) :
    annularEdge1 r₀ r₁ ξ = ![r₀ + 1 / 2 * (r₁ - r₀) * (ξ + 1), 0] := by rfl
/-- Outer semicircular boundary arc $e_2(\eta)$ of radius $r_1$ on $\eta \in [-1, 1]$. -/
noncomputable def annularEdge2 (r₁ η : ℝ) : Fin 2 → ℝ :=
  ![r₁ * Real.cos (1 / 2 * Real.pi * (η + 1)), r₁ * Real.sin (1 / 2 * Real.pi * (η + 1))]
@[simp, grind =] theorem annularEdge2_apply (r₁ η : ℝ) : annularEdge2 r₁ η =
    ![r₁ * Real.cos (1 / 2 * Real.pi * (η + 1)), r₁ * Real.sin (1 / 2 * Real.pi * (η + 1))] := by
  rfl
/-- Left radial boundary segment $e_3(\xi) = (-r_0 - \frac{1}{2}(r_1 - r_0)(\xi + 1),\, 0)$. -/
noncomputable def annularEdge3 (r₀ r₁ ξ : ℝ) : Fin 2 → ℝ :=
  ![-r₀ - 1 / 2 * (r₁ - r₀) * (ξ + 1), 0]
@[simp, grind =] theorem annularEdge3_apply (r₀ r₁ ξ : ℝ) :
    annularEdge3 r₀ r₁ ξ = ![-r₀ - 1 / 2 * (r₁ - r₀) * (ξ + 1), 0] := by rfl
/-- Inner semicircular boundary arc $e_4(\eta)$ of radius $r_0$ on $\eta \in [-1, 1]$. -/
noncomputable def annularEdge4 (r₀ η : ℝ) : Fin 2 → ℝ :=
  ![r₀ * Real.cos (1 / 2 * Real.pi * (η + 1)), r₀ * Real.sin (1 / 2 * Real.pi * (η + 1))]
@[simp, grind =] theorem annularEdge4_apply (r₀ η : ℝ) : annularEdge4 r₀ η =
    ![r₀ * Real.cos (1 / 2 * Real.pi * (η + 1)), r₀ * Real.sin (1 / 2 * Real.pi * (η + 1))] := by
  rfl
/-- Exact outer circular radius identity $e_{2,x}(\eta)^2 + e_{2,y}(\eta)^2 = r_1^2$. -/
theorem annularEdge2_norm_sq (r₁ η : ℝ) :
    (annularEdge2 r₁ η 0) ^ 2 + (annularEdge2 r₁ η 1) ^ 2 = r₁ ^ 2 := by
  dsimp [annularEdge2]
  linear_combination r₁ ^ 2 * Real.cos_sq_add_sin_sq (1 / 2 * Real.pi * (η + 1))
/-- Exact inner circular radius identity $e_{4,x}(\eta)^2 + e_{4,y}(\eta)^2 = r_0^2$. -/
theorem annularEdge4_norm_sq (r₀ η : ℝ) :
    (annularEdge4 r₀ η 0) ^ 2 + (annularEdge4 r₀ η 1) ^ 2 = r₀ ^ 2 := annularEdge2_norm_sq r₀ η
/-- Upper half-plane non-negativity $0 \le e_{2,y}(\eta)$ on $\eta \in [-1, 1]$ for $0 \le r_1$. -/
theorem annularEdge2_snd_nonneg {r₁ η : ℝ} (hr₁ : 0 ≤ r₁) (hη : η ∈ Icc (-1 : ℝ) 1) :
    0 ≤ annularEdge2 r₁ η 1 :=
  mul_nonneg hr₁ (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hη.1])
    (by nlinarith [Real.pi_pos, hη.2]))
/-- Upper half-plane non-negativity $0 \le e_{4,y}(\eta)$ on $\eta \in [-1, 1]$ for $0 \le r_0$. -/
theorem annularEdge4_snd_nonneg {r₀ η : ℝ} (hr₀ : 0 ≤ r₀) (hη : η ∈ Icc (-1 : ℝ) 1) :
    0 ≤ annularEdge4 r₀ η 1 := annularEdge2_snd_nonneg hr₀ hη
/-- Corner-matching continuity $e_1(1) = e_2(-1) = (r_1, 0)$ at the outer right vertex. -/
theorem annularEdge_corner_12 (r₀ r₁ : ℝ) : annularEdge1 r₀ r₁ 1 = annularEdge2 r₁ (-1) := by
  ext i; fin_cases i <;> dsimp [annularEdge1, annularEdge2] <;>
    rw [show (1 / 2 : ℝ) * Real.pi * (-1 + 1) = 0 by ring]
  · rw [Real.cos_zero]; ring
  · rw [Real.sin_zero, mul_zero]
/-- Corner-matching continuity $e_2(1) = e_3(1) = (-r_1, 0)$ at the outer left vertex. -/
theorem annularEdge_corner_23 (r₀ r₁ : ℝ) : annularEdge2 r₁ 1 = annularEdge3 r₀ r₁ 1 := by
  ext i; fin_cases i <;> dsimp [annularEdge2, annularEdge3] <;>
    rw [show (1 / 2 : ℝ) * Real.pi * (1 + 1) = Real.pi by ring]
  · rw [Real.cos_pi]; ring
  · rw [Real.sin_pi, mul_zero]
/-- Corner-matching continuity $e_3(-1) = e_4(1) = (-r_0, 0)$ at the inner left vertex. -/
theorem annularEdge_corner_34 (r₀ r₁ : ℝ) : annularEdge3 r₀ r₁ (-1) = annularEdge4 r₀ 1 := by
  ext i; fin_cases i <;> dsimp [annularEdge3, annularEdge4] <;>
    rw [show (1 / 2 : ℝ) * Real.pi * (1 + 1) = Real.pi by ring] <;> simp
/-- Corner-matching continuity $e_4(-1) = e_1(-1) = (r_0, 0)$ at the inner right vertex. -/
theorem annularEdge_corner_41 (r₀ r₁ : ℝ) : annularEdge4 r₀ (-1) = annularEdge1 r₀ r₁ (-1) := by
  ext i; fin_cases i <;> dsimp [annularEdge4, annularEdge1] <;>
    rw [show (1 / 2 : ℝ) * Real.pi * (-1 + 1) = 0 by ring] <;> simp
/-- Gaussian initial pressure perturbation on the smooth annular mesh. -/
noncomputable def annularPressureIC (r₁ x y : ℝ) : ℝ :=
  1 + (2 : ℝ) ^ (-(((x - 3 / 5 * r₁) ^ 2 + y ^ 2) / (9 / 20) ^ 2))
@[simp, grind =] theorem annularPressureIC_apply (r₁ x y : ℝ) : annularPressureIC r₁ x y =
    1 + (2 : ℝ) ^ (-(((x - 3 / 5 * r₁) ^ 2 + y ^ 2) / (9 / 20) ^ 2)) := by rfl
/-- Strict lower bound $1 < p(x, y)$ on `annularPressureIC` across $\mathbb{R}^2$. -/
theorem one_lt_annularPressureIC (r₁ x y : ℝ) : 1 < annularPressureIC r₁ x y := by
  rw [annularPressureIC_apply]
  linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
    (-(((x - 3 / 5 * r₁) ^ 2 + y ^ 2) / (9 / 20) ^ 2))]
/-- Upper bound $p(x, y) \le 2$ on `annularPressureIC` across $\mathbb{R}^2$. -/
theorem annularPressureIC_le_two (r₁ x y : ℝ) : annularPressureIC r₁ x y ≤ 2 := by
  rw [annularPressureIC_apply]
  have hexp : -(((x - 3 / 5 * r₁) ^ 2 + y ^ 2) / (9 / 20) ^ 2) ≤ 0 :=
    neg_nonpos.mpr (by positivity)
  linarith [Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2) hexp]
/-- Unique attainment of $p_{\max} = 2$ at $(x, y) = (\frac{3}{5} r_1, 0)$. -/
theorem annularPressureIC_eq_two_iff (r₁ x y : ℝ) :
    annularPressureIC r₁ x y = 2 ↔ x = 3 / 5 * r₁ ∧ y = 0 := by
  rw [annularPressureIC_apply]
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; norm_num⟩
  have hrpow : (2 : ℝ) ^ (-(((x - 3 / 5 * r₁) ^ 2 + y ^ 2) / (9 / 20) ^ 2)) = (2 : ℝ) ^ (0 : ℝ) :=
    by rw [Real.rpow_zero]; linarith
  have hexp := (Real.strictMono_rpow_of_base_gt_one (by norm_num)).injective hrpow
  have hsum : (x - 3 / 5 * r₁) ^ 2 + y ^ 2 = 0 :=
    (div_eq_zero_iff.mp (neg_eq_zero.mp hexp)).resolve_right (by norm_num)
  exact ⟨by nlinarith [sq_nonneg (x - 3 / 5 * r₁), sq_nonneg y],
    by nlinarith [sq_nonneg (x - 3 / 5 * r₁), sq_nonneg y]⟩

end SmoothAnnularMesh

section IdealMHDRotor

/-- Distance $r(x, y) = \sqrt{(x - 1/2)^2 + (y - 1/2)^2}$ from the rotor center $(1/2, 1/2)$. -/
noncomputable def rotorRadius (x y : ℝ) : ℝ := Real.sqrt ((x - 1 / 2) ^ 2 + (y - 1 / 2) ^ 2)
@[simp, grind =] theorem rotorRadius_apply (x y : ℝ) :
    rotorRadius x y = Real.sqrt ((x - 1 / 2) ^ 2 + (y - 1 / 2) ^ 2) := by rfl
private lemma continuous_rotorRadius : Continuous (fun p : ℝ × ℝ ↦ rotorRadius p.1 p.2) :=
  Real.continuous_sqrt.comp (by fun_prop)
/-- Literal transition taper $f(r) = (r_1 - r) / r_1$ printed in Appendix B. -/
noncomputable def rotorTaperPaper (r₁ r : ℝ) : ℝ := (r₁ - r) / r₁
@[simp, grind =] theorem rotorTaperPaper_apply (r₁ r : ℝ) :
    rotorTaperPaper r₁ r = (r₁ - r) / r₁ := by rfl
/-- Repaired linear transition taper $f(r) = (r_1 - r) / (r_1 - r_0)$ from Derigs et al. -/
noncomputable def rotorTaperRepaired (r₀ r₁ r : ℝ) : ℝ := (r₁ - r) / (r₁ - r₀)
@[simp, grind =] theorem rotorTaperRepaired_apply (r₀ r₁ r : ℝ) :
    rotorTaperRepaired r₀ r₁ r = (r₁ - r) / (r₁ - r₀) := by rfl
/-- Initial rotor density $\rho(x, y)$ defined with `rotorTaperPaper`. -/
noncomputable def mhdRotorRhoPaper (r₀ r₁ x y : ℝ) : ℝ :=
  if rotorRadius x y ≤ r₀ then 10
  else if rotorRadius x y ≤ r₁ then 1 + 9 * rotorTaperPaper r₁ (rotorRadius x y) else 1
@[simp, grind =] theorem mhdRotorRhoPaper_apply (r₀ r₁ x y : ℝ) :
    mhdRotorRhoPaper r₀ r₁ x y = if rotorRadius x y ≤ r₀ then 10
      else if rotorRadius x y ≤ r₁ then 1 + 9 * rotorTaperPaper r₁ (rotorRadius x y) else 1 := by
  rfl
/-- Initial horizontal velocity $v_x(x, y)$ defined with `rotorTaperPaper`. -/
noncomputable def mhdRotorVxPaper (r₀ r₁ x y : ℝ) : ℝ :=
  if rotorRadius x y ≤ r₀ then -20 * (y - 1 / 2)
  else if rotorRadius x y ≤ r₁ then -20 * (y - 1 / 2) * rotorTaperPaper r₁ (rotorRadius x y) else 0
@[simp, grind =] theorem mhdRotorVxPaper_apply (r₀ r₁ x y : ℝ) :
    mhdRotorVxPaper r₀ r₁ x y = if rotorRadius x y ≤ r₀ then -20 * (y - 1 / 2)
      else if rotorRadius x y ≤ r₁ then -20 * (y - 1 / 2) * rotorTaperPaper r₁ (rotorRadius x y)
      else 0 := by rfl
/-- Initial vertical velocity $v_y(x, y)$ defined with `rotorTaperPaper`. -/
noncomputable def mhdRotorVyPaper (r₀ r₁ x y : ℝ) : ℝ :=
  if rotorRadius x y ≤ r₀ then 20 * (x - 1 / 2)
  else if rotorRadius x y ≤ r₁ then 20 * (x - 1 / 2) * rotorTaperPaper r₁ (rotorRadius x y) else 0
@[simp, grind =] theorem mhdRotorVyPaper_apply (r₀ r₁ x y : ℝ) :
    mhdRotorVyPaper r₀ r₁ x y = if rotorRadius x y ≤ r₀ then 20 * (x - 1 / 2)
      else if rotorRadius x y ≤ r₁ then 20 * (x - 1 / 2) * rotorTaperPaper r₁ (rotorRadius x y)
      else 0 := by rfl
/-- Repaired initial rotor density $\rho(x, y)$ using `rotorTaperRepaired`. -/
noncomputable def mhdRotorRhoRepaired (r₀ r₁ x y : ℝ) : ℝ :=
  if rotorRadius x y ≤ r₀ then 10
  else if rotorRadius x y ≤ r₁ then 1 + 9 * rotorTaperRepaired r₀ r₁ (rotorRadius x y) else 1
@[simp, grind =] theorem mhdRotorRhoRepaired_apply (r₀ r₁ x y : ℝ) :
    mhdRotorRhoRepaired r₀ r₁ x y = if rotorRadius x y ≤ r₀ then 10
      else if rotorRadius x y ≤ r₁ then 1 + 9 * rotorTaperRepaired r₀ r₁ (rotorRadius x y)
      else 1 := by rfl
/-- Repaired initial horizontal velocity $v_x(x, y)$ using `rotorTaperRepaired`. -/
noncomputable def mhdRotorVxRepaired (r₀ r₁ x y : ℝ) : ℝ :=
  if rotorRadius x y ≤ r₀ then -20 * (y - 1 / 2)
  else if rotorRadius x y ≤ r₁ then -20 * (y - 1 / 2) * rotorTaperRepaired r₀ r₁ (rotorRadius x y)
  else 0
@[simp, grind =] theorem mhdRotorVxRepaired_apply (r₀ r₁ x y : ℝ) :
    mhdRotorVxRepaired r₀ r₁ x y = if rotorRadius x y ≤ r₀ then -20 * (y - 1 / 2)
      else if rotorRadius x y ≤ r₁ then
        -20 * (y - 1 / 2) * rotorTaperRepaired r₀ r₁ (rotorRadius x y) else 0 := by rfl
/-- Repaired initial vertical velocity $v_y(x, y)$ using `rotorTaperRepaired`. -/
noncomputable def mhdRotorVyRepaired (r₀ r₁ x y : ℝ) : ℝ :=
  if rotorRadius x y ≤ r₀ then 20 * (x - 1 / 2)
  else if rotorRadius x y ≤ r₁ then 20 * (x - 1 / 2) * rotorTaperRepaired r₀ r₁ (rotorRadius x y)
  else 0
@[simp, grind =] theorem mhdRotorVyRepaired_apply (r₀ r₁ x y : ℝ) :
    mhdRotorVyRepaired r₀ r₁ x y = if rotorRadius x y ≤ r₀ then 20 * (x - 1 / 2)
      else if rotorRadius x y ≤ r₁ then
        20 * (x - 1 / 2) * rotorTaperRepaired r₀ r₁ (rotorRadius x y) else 0 := by rfl

/-- At $r_0 = 1/10, r_1 = 23/200$, `rotorTaperPaper` gives $3/23 \ne 1$ and $50/23 \ne 10$. -/
theorem rotorTaperPaper_benchmark :
    rotorTaperPaper (23 / 200) (1 / 10) = 3 / 23 ∧ rotorTaperPaper (23 / 200) (1 / 10) ≠ 1 ∧
      1 + 9 * rotorTaperPaper (23 / 200) (1 / 10) = 50 / 23 ∧
      1 + 9 * rotorTaperPaper (23 / 200) (1 / 10) ≠ 10 := by rw [rotorTaperPaper_apply]; norm_num
/-- At $(3/5, 1/2)$, the rotor radius equals $r_0 = 1/10$. -/
theorem rotorRadius_three_fifths_half : rotorRadius (3 / 5) (1 / 2) = 1 / 10 := by
  rw [rotorRadius_apply, show ((3 / 5 : ℝ) - 1 / 2) ^ 2 + ((1 / 2 : ℝ) - 1 / 2) ^ 2 =
    (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
/-- For every $0 < r_0 < r_1$, `mhdRotorRhoPaper` fails to be continuous at $(1/2 + r_0, 1/2)$. -/
theorem not_continuousAt_mhdRotorRhoPaper {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) :
    ¬ ContinuousAt (fun p : ℝ × ℝ ↦ mhdRotorRhoPaper r₀ r₁ p.1 p.2) (1 / 2 + r₀, 1 / 2) := by
  intro hcont; have hr₁ : 0 < r₁ := lt_trans hr₀ hr
  let δ : ℕ → ℝ := fun n ↦ (r₁ - r₀) / 2 * (1 / ((n : ℝ) + 1))
  let seq : ℕ → ℝ × ℝ := fun n ↦ (1 / 2 + r₀ + δ n, 1 / 2)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using
      (tendsto_const_nhds (x := (r₁ - r₀) / 2)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hseq : Tendsto seq atTop (𝓝 (1 / 2 + r₀, 1 / 2)) :=
    Tendsto.prodMk_nhds (by simpa using (tendsto_const_nhds (x := 1 / 2 + r₀)).add hδ)
      tendsto_const_nhds
  have hrad_at : rotorRadius (1 / 2 + r₀) (1 / 2) = r₀ := by
    rw [rotorRadius_apply, show (1 / 2 + r₀ - 1 / 2) ^ 2 + ((1 / 2 : ℝ) - 1 / 2) ^ 2 = r₀ ^ 2 by
      ring, Real.sqrt_sq hr₀.le]
  have hval_at : mhdRotorRhoPaper r₀ r₁ (1 / 2 + r₀) (1 / 2) = 10 := by
    rw [mhdRotorRhoPaper_apply, hrad_at, ite_eq_left le_rfl]
  have heval : (fun n ↦ mhdRotorRhoPaper r₀ r₁ (seq n).1 (seq n).2) =
      fun n ↦ 1 + 9 * ((r₁ - (r₀ + δ n)) / r₁) := funext fun n ↦ by
    have hδ_pos : 0 < δ n := mul_pos (div_pos (sub_pos.mpr hr) (by norm_num)) (by positivity)
    have hinv_le : 1 / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hδ_lt : δ n < r₁ - r₀ := by
      linarith [show δ n ≤ (r₁ - r₀) / 2 by
        simpa [δ] using mul_le_of_le_one_right (div_pos (sub_pos.mpr hr) (by norm_num)).le hinv_le]
    have hrn : rotorRadius (seq n).1 (seq n).2 = r₀ + δ n := by
      rw [rotorRadius_apply, show (1 / 2 + r₀ + δ n - 1 / 2) ^ 2 + ((1 / 2 : ℝ) - 1 / 2) ^ 2 =
        (r₀ + δ n) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    rw [mhdRotorRhoPaper_apply, hrn, rotorTaperPaper_apply, ite_eq_right (by linarith),
      ite_eq_left (by linarith)]
  have hsum : Tendsto (fun n ↦ r₀ + δ n) atTop (𝓝 r₀) := by
    simpa using (tendsto_const_nhds (x := r₀)).add hδ
  have hlim1 : Tendsto (fun n ↦ mhdRotorRhoPaper r₀ r₁ (seq n).1 (seq n).2)
      atTop (𝓝 (1 + 9 * ((r₁ - r₀) / r₁))) :=
    heval.symm ▸ (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (9 : ℝ))).mul
        (((tendsto_const_nhds (x := r₁)).sub hsum).div_const r₁))
  have heq_lim : 1 + 9 * ((r₁ - r₀) / r₁) = 10 :=
    tendsto_nhds_unique hlim1 (hval_at ▸ (hcont.tendsto.comp hseq))
  linarith [(div_eq_one_iff_eq hr₁.ne').mp (by linarith : (r₁ - r₀) / r₁ = 1)]
/-- Discontinuity of `mhdRotorRhoPaper` on $\mathbb{R}^2$ at $r_0 = 1/10$, $r_1 = 23/200$. -/
theorem not_continuous_mhdRotorRhoPaper_benchmark :
    ¬ Continuous (fun p : ℝ × ℝ ↦ mhdRotorRhoPaper (1 / 10) (23 / 200) p.1 p.2) := by
  intro hcont
  have hpt : ((1 / 2 : ℝ) + 1 / 10, (1 / 2 : ℝ)) = (3 / 5, 1 / 2) := by norm_num
  have hca := hcont.continuousAt (x := (3 / 5, 1 / 2))
  rw [← hpt] at hca; exact not_continuousAt_mhdRotorRhoPaper (by norm_num) (by norm_num) hca
/-- Endpoint values $f(r_0) = 1$ and $f(r_1) = 0$ of `rotorTaperRepaired` for $r_0 < r_1$. -/
theorem rotorTaperRepaired_endpoints {r₀ r₁ : ℝ} (hr : r₀ < r₁) :
    rotorTaperRepaired r₀ r₁ r₀ = 1 ∧ rotorTaperRepaired r₀ r₁ r₁ = 0 :=
  ⟨div_self (sub_ne_zero.mpr hr.ne'), by simp [rotorTaperRepaired_apply]⟩
private lemma continuous_rotorInterp {r₀ r₁ c : ℝ} (hr : r₀ < r₁) {g : ℝ × ℝ → ℝ}
    (hg : Continuous g) :
    Continuous (fun p : ℝ × ℝ ↦ if rotorRadius p.1 p.2 ≤ r₀ then c + g p
      else if rotorRadius p.1 p.2 ≤ r₁ then
        c + g p * rotorTaperRepaired r₀ r₁ (rotorRadius p.1 p.2) else c) := by
  have htaper : Continuous (fun p : ℝ × ℝ ↦
      c + g p * rotorTaperRepaired r₀ r₁ (rotorRadius p.1 p.2)) := by
    simp only [rotorTaperRepaired_apply]
    exact continuous_const.add (hg.mul ((continuous_const.sub continuous_rotorRadius).div_const _))
  have houter := Continuous.if_le htaper continuous_const continuous_rotorRadius continuous_const
    fun p hp ↦ by rw [hp, (rotorTaperRepaired_endpoints hr).2, mul_zero, add_zero]
  exact Continuous.if_le (continuous_const.add hg) houter continuous_rotorRadius continuous_const
    fun p hp ↦ by rw [hp, ite_eq_left hr.le, (rotorTaperRepaired_endpoints hr).1, mul_one]

/-- Global continuity of `mhdRotorRhoRepaired` on $\mathbb{R}^2$ for every $r_0 < r_1$. -/
theorem continuous_mhdRotorRhoRepaired {r₀ r₁ : ℝ} (hr : r₀ < r₁) :
    Continuous (fun p : ℝ × ℝ ↦ mhdRotorRhoRepaired r₀ r₁ p.1 p.2) := by
  simpa [mhdRotorRhoRepaired_apply, show (1 : ℝ) + 9 = 10 by norm_num] using
    continuous_rotorInterp (c := 1) hr (continuous_const : Continuous fun _ : ℝ × ℝ ↦ (9 : ℝ))
/-- Global continuity of `mhdRotorVxRepaired` on $\mathbb{R}^2$ for every $r_0 < r_1$. -/
theorem continuous_mhdRotorVxRepaired {r₀ r₁ : ℝ} (hr : r₀ < r₁) :
    Continuous (fun p : ℝ × ℝ ↦ mhdRotorVxRepaired r₀ r₁ p.1 p.2) := by
  simpa [mhdRotorVxRepaired_apply] using continuous_rotorInterp (c := 0) hr
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ -20 * (p.2 - 1 / 2))
/-- Global continuity of `mhdRotorVyRepaired` on $\mathbb{R}^2$ for every $r_0 < r_1$. -/
theorem continuous_mhdRotorVyRepaired {r₀ r₁ : ℝ} (hr : r₀ < r₁) :
    Continuous (fun p : ℝ × ℝ ↦ mhdRotorVyRepaired r₀ r₁ p.1 p.2) := by
  simpa [mhdRotorVyRepaired_apply] using continuous_rotorInterp (c := 0) hr
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 20 * (p.1 - 1 / 2))
/-- Uniform density bounds $1 \le \rho(x, y) \le 10$ for `mhdRotorRhoRepaired` when $r_0 < r_1$. -/
theorem mhdRotorRhoRepaired_bounds {r₀ r₁ : ℝ} (hr : r₀ < r₁) (x y : ℝ) :
    1 ≤ mhdRotorRhoRepaired r₀ r₁ x y ∧ mhdRotorRhoRepaired r₀ r₁ x y ≤ 10 := by
  rw [mhdRotorRhoRepaired_apply]; split_ifs with h0 h1
  · norm_num
  · rw [rotorTaperRepaired_apply]
    have hgt : r₀ < rotorRadius x y := not_le.mp h0
    have hden : 0 < r₁ - r₀ := sub_pos.mpr hr
    exact ⟨by linarith [div_nonneg (sub_nonneg.mpr h1) hden.le],
      by linarith [(div_le_one hden).mpr (by linarith [hgt] : r₁ - rotorRadius x y ≤ r₁ - r₀)]⟩
  · norm_num
/-- Inside the spinning core $r(x, y) \le r_0$, the repaired MHD rotor state agrees with uniform
density $10$ and rigid rotation $(-20(y - 1/2),\, 20(x - 1/2))$. -/
theorem mhdRotorRepaired_core {r₀ r₁ x y : ℝ} (h : rotorRadius x y ≤ r₀) :
    mhdRotorRhoRepaired r₀ r₁ x y = 10 ∧
      mhdRotorVxRepaired r₀ r₁ x y = -20 * (y - 1 / 2) ∧
      mhdRotorVyRepaired r₀ r₁ x y = 20 * (x - 1 / 2) := by
  rw [mhdRotorRhoRepaired_apply, mhdRotorVxRepaired_apply, mhdRotorVyRepaired_apply,
    ite_eq_left h, ite_eq_left h, ite_eq_left h]; exact ⟨rfl, rfl, rfl⟩
/-- Outside the transition layer $r(x, y) \ge r_1$ (for $r_0 < r_1$), the repaired MHD rotor state
agrees with the ambient rest state $\rho = 1$, $v_x = 0$, $v_y = 0$. -/
theorem mhdRotorRepaired_exterior {r₀ r₁ x y : ℝ} (hr : r₀ < r₁) (h : r₁ ≤ rotorRadius x y) :
    mhdRotorRhoRepaired r₀ r₁ x y = 1 ∧
      mhdRotorVxRepaired r₀ r₁ x y = 0 ∧
      mhdRotorVyRepaired r₀ r₁ x y = 0 := by
  have hnot0 : ¬ rotorRadius x y ≤ r₀ := by linarith
  rcases eq_or_lt_of_le h with heq | hgt
  · rw [mhdRotorRhoRepaired_apply, mhdRotorVxRepaired_apply, mhdRotorVyRepaired_apply,
      ite_eq_right hnot0, ite_eq_right hnot0, ite_eq_right hnot0, ← heq, ite_eq_left le_rfl,
      ite_eq_left le_rfl, ite_eq_left le_rfl, (rotorTaperRepaired_endpoints hr).2]; norm_num
  · have hnot1 : ¬ rotorRadius x y ≤ r₁ := not_le.mpr hgt
    rw [mhdRotorRhoRepaired_apply, mhdRotorVxRepaired_apply, mhdRotorVyRepaired_apply,
      ite_eq_right hnot0, ite_eq_right hnot0, ite_eq_right hnot0, ite_eq_right hnot1,
      ite_eq_right hnot1, ite_eq_right hnot1]; exact ⟨rfl, rfl, rfl⟩

end IdealMHDRotor

end Papers.arxiv_2403_05144
