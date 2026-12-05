module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Amiri, Mehdi Hosseinzadeh,
   "Closed-Loop Model Identification and MPC-based Navigation of Quadcopters: A Case Study of
   Parrot Bebop 2", arXiv:2404.07267 (v1), https://arxiv.org/abs/2404.07267v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07267.QuadcopterModel
public import PaperLib.Optimization.Control.ZeroOrderHold
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.TransferFunction

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Zero-Order Hold Discretization, Controllability, and Frequency Response

Formalization of the continuous-to-discrete Zero-Order Hold (ZOH) discretization, discrete-time
controllability and observability of the Parrot Bebop 2 model, and single-axis frequency-domain
transfer function magnitude from Mohsen Amiri and Mehdi Hosseinzadeh, *"Closed-Loop Model
Identification and MPC-based Navigation of Quadcopters: A Case Study of Parrot Bebop 2"*,
`arXiv:2404.07267v1`, under standard Lean axioms.

## Main declarations

- `quadcopterZOHStateMat`, `quadcopterZOHInputMat`, `zohStateMat_stateMatrixAc_eq`,
  `zohInputMat_inputMatrixBc_eq`: closed-form $6 \times 6$ and $6 \times 3$ ZOH discretization
  matrices $(A_d(h), B_d(h))$ of the decoupled translational quadcopter model
  `(stateMatrixAc p, inputMatrixBc p)` and their exact equality with `Dynamics.zohStateMat` and
  `Dynamics.zohInputMat`.
- `surjective_forcedResponseLinearMap_quadcopterZOH_two`, `isControllable_quadcopterZOH`,
  `isObservable_quadcopterZOH`: two-step surjectivity of the forced-response map, Kalman
  controllability, and Kalman observability of the ZOH-discretized quadcopter model for $h > 0$
  and nonzero $\alpha_i, \beta_i$.
- `bebop2Ad`, `bebop2Bd`, `bebop2Cd`, `surjective_forcedResponseLinearMap_bebop2_two`,
  `surjective_forcedResponseLinearMap_bebop2_of_two_le`, `isControllable_bebop2`,
  `isObservable_bebop2`, `bebop2Ad_approx_zoh`: identified discrete-time Parrot Bebop 2 matrices
  at sampling period $T_s = 0.2\text{ s}$, two-step and multi-step reachability, controllability,
  observability, and entrywise $2 \times 10^{-5}$ error bound against
  `quadcopterZOHStateMat bebop2Params 0.2`.
- `axisStateMat`, `axisInputVec`, `axisOutputVec`, `sisoTransferFun_axis_eq`,
  `norm_sisoTransferFun_axis_imag`: single-axis SISO state-space realization, rational transfer
  function $G(s) = \beta / (s(s + \alpha))$, and Bode magnitude formula
  $|G(i\omega)| = |\beta| / (|\omega|\sqrt{\omega^2 + \alpha^2})$.

## Source correspondence

Corresponds to Section 2.2 (frequency-domain Bode magnitude verification) and Section 3.1
(Zero-Order Hold system discretization at $T_s = 0.2\text{ s}$) of `arXiv:2404.07267v1`:

- Closed-form ZOH discretization and Parrot Bebop 2 matrices: `quadcopterZOHStateMat`,
  `quadcopterZOHInputMat`, `zohStateMat_stateMatrixAc_eq`, `zohInputMat_inputMatrixBc_eq`,
  `bebop2Ad`, `bebop2Bd`, `bebop2Cd`, and `bebop2Ad_approx_zoh`.
- Discrete-time controllability and observability (Section 3.2):
  `surjective_forcedResponseLinearMap_quadcopterZOH_two`, `isControllable_quadcopterZOH`,
  `isObservable_quadcopterZOH`, `surjective_forcedResponseLinearMap_bebop2_two`,
  `surjective_forcedResponseLinearMap_bebop2_of_two_le`, `isControllable_bebop2`, and
  `isObservable_bebop2`.
- Single-axis SISO transfer function and Bode magnitude (Section 2.2):
  `axisStateMat`, `axisInputVec`, `axisOutputVec`, `sisoTransferFun_axis_eq`, and
  `norm_sisoTransferFun_axis_imag`.

## Formalization Notes

None for the discretization, controllability, observability, and transfer-function formulas
formalized in this module. (The numerical matrices `bebop2Ad` and `bebop2Bd` reported in the
preprint reflect finite-precision discretization of the unrounded identification parameters prior to
four-decimal rounding in Table 2; `bebop2Ad_approx_zoh` establishes the exact entrywise bound
$\le 2 \times 10^{-5}$ against `quadcopterZOHStateMat bebop2Params 0.2`.)
-/

@[expose] public section

namespace Papers.arxiv_2404_07267

open Matrix

/-! ### Closed-Form Zero-Order Hold Discretization of the 6-State Quadcopter Model -/

/-- Closed-form $6 \times 6$ Zero-Order Hold (ZOH) state-transition matrix $A_d(h)$ of the
decoupled quadcopter position model for sampling step $h \in \mathbb{R}$, consisting of three
$2 \times 2$ blocks $\begin{bmatrix} 1 & (1 - e^{-\alpha_i h})/\alpha_i \\ 0 & e^{-\alpha_i h}
\end{bmatrix}$ for $i \in \{x, y, z\}$. -/
noncomputable def quadcopterZOHStateMat (p : QuadcopterParams) (h : ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  ![![1, (1 - Real.exp (-p.αx * h)) / p.αx, 0, 0, 0, 0],
    ![0, Real.exp (-p.αx * h), 0, 0, 0, 0],
    ![0, 0, 1, (1 - Real.exp (-p.αy * h)) / p.αy, 0, 0],
    ![0, 0, 0, Real.exp (-p.αy * h), 0, 0],
    ![0, 0, 0, 0, 1, (1 - Real.exp (-p.αz * h)) / p.αz],
    ![0, 0, 0, 0, 0, Real.exp (-p.αz * h)]]

/-- Definitional entrywise formula for `quadcopterZOHStateMat`. -/
lemma quadcopterZOHStateMat_def (p : QuadcopterParams) (h : ℝ) :
    quadcopterZOHStateMat p h =
      ![![1, (1 - Real.exp (-p.αx * h)) / p.αx, 0, 0, 0, 0],
        ![0, Real.exp (-p.αx * h), 0, 0, 0, 0],
        ![0, 0, 1, (1 - Real.exp (-p.αy * h)) / p.αy, 0, 0],
        ![0, 0, 0, Real.exp (-p.αy * h), 0, 0],
        ![0, 0, 0, 0, 1, (1 - Real.exp (-p.αz * h)) / p.αz],
        ![0, 0, 0, 0, 0, Real.exp (-p.αz * h)]] :=
  rfl

/-- At $h = 0$, `quadcopterZOHStateMat p 0` equals the $6 \times 6$ identity matrix. -/
@[simp, grind =]
lemma quadcopterZOHStateMat_zero (p : QuadcopterParams) :
    quadcopterZOHStateMat p 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quadcopterZOHStateMat]

/-- Component-wise evaluation of `quadcopterZOHStateMat p h *ᵥ x`. -/
@[simp, grind =]
lemma quadcopterZOHStateMat_mulVec (p : QuadcopterParams) (h : ℝ) (x : Fin 6 → ℝ) :
    quadcopterZOHStateMat p h *ᵥ x =
      ![x 0 + ((1 - Real.exp (-p.αx * h)) / p.αx) * x 1,
        Real.exp (-p.αx * h) * x 1,
        x 2 + ((1 - Real.exp (-p.αy * h)) / p.αy) * x 3,
        Real.exp (-p.αy * h) * x 3,
        x 4 + ((1 - Real.exp (-p.αz * h)) / p.αz) * x 5,
        Real.exp (-p.αz * h) * x 5] := by
  ext i
  fin_cases i <;>
    simp [quadcopterZOHStateMat, Matrix.mulVec, dotProduct, Fin.sum_univ_six]

/-- Closed-form $6 \times 3$ Zero-Order Hold (ZOH) input matrix $B_d(h)$ of the decoupled
quadcopter position model for sampling step $h \in \mathbb{R}$, consisting of three $2 \times 1$
blocks $\begin{bmatrix} \frac{\beta_i}{\alpha_i}\bigl(h - \frac{1 - e^{-\alpha_i h}}{\alpha_i}
\bigr) \\ \frac{\beta_i}{\alpha_i}(1 - e^{-\alpha_i h}) \end{bmatrix}$ for $i \in \{x, y, z\}$. -/
noncomputable def quadcopterZOHInputMat (p : QuadcopterParams) (h : ℝ) :
    Matrix (Fin 6) (Fin 3) ℝ :=
  ![![(p.βx / p.αx) * (h - (1 - Real.exp (-p.αx * h)) / p.αx), 0, 0],
    ![(p.βx / p.αx) * (1 - Real.exp (-p.αx * h)), 0, 0],
    ![0, (p.βy / p.αy) * (h - (1 - Real.exp (-p.αy * h)) / p.αy), 0],
    ![0, (p.βy / p.αy) * (1 - Real.exp (-p.αy * h)), 0],
    ![0, 0, (p.βz / p.αz) * (h - (1 - Real.exp (-p.αz * h)) / p.αz)],
    ![0, 0, (p.βz / p.αz) * (1 - Real.exp (-p.αz * h))]]

/-- Definitional entrywise formula for `quadcopterZOHInputMat`. -/
lemma quadcopterZOHInputMat_def (p : QuadcopterParams) (h : ℝ) :
    quadcopterZOHInputMat p h =
      ![![(p.βx / p.αx) * (h - (1 - Real.exp (-p.αx * h)) / p.αx), 0, 0],
        ![(p.βx / p.αx) * (1 - Real.exp (-p.αx * h)), 0, 0],
        ![0, (p.βy / p.αy) * (h - (1 - Real.exp (-p.αy * h)) / p.αy), 0],
        ![0, (p.βy / p.αy) * (1 - Real.exp (-p.αy * h)), 0],
        ![0, 0, (p.βz / p.αz) * (h - (1 - Real.exp (-p.αz * h)) / p.αz)],
        ![0, 0, (p.βz / p.αz) * (1 - Real.exp (-p.αz * h))]] :=
  rfl

/-- At $h = 0$, `quadcopterZOHInputMat p 0` vanishes identically. -/
@[simp, grind =]
lemma quadcopterZOHInputMat_zero (p : QuadcopterParams) :
    quadcopterZOHInputMat p 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quadcopterZOHInputMat]

/-- Component-wise evaluation of `quadcopterZOHInputMat p h *ᵥ u`. -/
@[simp, grind =]
lemma quadcopterZOHInputMat_mulVec (p : QuadcopterParams) (h : ℝ) (u : Fin 3 → ℝ) :
    quadcopterZOHInputMat p h *ᵥ u =
      ![(p.βx / p.αx) * (h - (1 - Real.exp (-p.αx * h)) / p.αx) * u 0,
        (p.βx / p.αx) * (1 - Real.exp (-p.αx * h)) * u 0,
        (p.βy / p.αy) * (h - (1 - Real.exp (-p.αy * h)) / p.αy) * u 1,
        (p.βy / p.αy) * (1 - Real.exp (-p.αy * h)) * u 1,
        (p.βz / p.αz) * (h - (1 - Real.exp (-p.αz * h)) / p.αz) * u 2,
        (p.βz / p.αz) * (1 - Real.exp (-p.αz * h)) * u 2] := by
  ext i
  fin_cases i <;>
    simp [quadcopterZOHInputMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma hasDerivAt_axis_free {α : ℝ} (hα : α ≠ 0) (β p₀ v₀ t : ℝ) :
    HasDerivAt (fun s ↦ p₀ + freeVelocityPosition α v₀ s) (v₀ * Real.exp (-α * t)) t ∧
    HasDerivAt (fun s ↦ v₀ * Real.exp (-α * s)) (-α * (v₀ * Real.exp (-α * t)) + β * 0) t := by
  refine ⟨?_, ?_⟩
  · simpa [Pi.add_def] using (hasDerivAt_const t p₀).add (hasDerivAt_freeVelocityPosition hα v₀ t)
  · have hlin : HasDerivAt (fun s ↦ -α * s) (-α) t := by
      simpa using (hasDerivAt_id t).const_mul (-α)
    have hmul := hlin.exp.const_mul v₀
    have halg : v₀ * (Real.exp (-α * t) * (-α)) =
        -α * (v₀ * Real.exp (-α * t)) + β * 0 := by ring
    simpa only [halg] using hmul

private lemma hasDerivAt_axis_step {α : ℝ} (hα : α ≠ 0) (β σ t : ℝ) :
    HasDerivAt (stepInputPosition α β σ) ((β * σ / α) * (1 - Real.exp (-α * t))) t ∧
    HasDerivAt (fun s ↦ (β * σ / α) * (1 - Real.exp (-α * s)))
      (-α * ((β * σ / α) * (1 - Real.exp (-α * t))) + β * σ) t := by
  refine ⟨hasDerivAt_stepInputPosition hα β σ t, ?_⟩
  have hlin : HasDerivAt (fun s ↦ -α * s) (-α) t := by
    simpa using (hasDerivAt_id t).const_mul (-α)
  have hsub : HasDerivAt (fun s ↦ 1 - Real.exp (-α * s))
      (0 - Real.exp (-α * t) * (-α)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hlin.exp
  have hmul := hsub.const_mul (β * σ / α)
  have halg : (β * σ / α) * (0 - Real.exp (-α * t) * (-α)) =
      -α * ((β * σ / α) * (1 - Real.exp (-α * t))) + β * σ := by
    field_simp
    ring
  simpa only [halg] using hmul

private lemma quadcopter_zoh_step_of_isSecondOrder (p : QuadcopterParams) {h : ℝ} (hh : 0 ≤ h)
    {px py pz vx vy vz : ℝ → ℝ} {ux uy uz : ℝ}
    (htraj : IsSecondOrderPositionTrajectory p px py pz vx vy vz
      (fun _ ↦ ux) (fun _ ↦ uy) (fun _ ↦ uz)) :
    ![px h, vx h, py h, vy h, pz h, vz h] =
      Dynamics.zohStateMat (stateMatrixAc p) h *ᵥ ![px 0, vx 0, py 0, vy 0, pz 0, vz 0] +
        Dynamics.zohInputMat (stateMatrixAc p) (inputMatrixBc p) h *ᵥ ![ux, uy, uz] := by
  have hss := (isSecondOrderPositionTrajectory_iff_isStateSpaceTrajectory p px py pz vx vy vz
    (fun _ ↦ ux) (fun _ ↦ uy) (fun _ ↦ uz)).mp htraj
  rw [isStateSpaceTrajectory_def] at hss
  let x : ℝ → Fin 6 → ℝ := fun t ↦ ![px t, vx t, py t, vy t, pz t, vz t]
  have hderiv : ∀ t : ℝ,
      HasDerivAt x (stateMatrixAc p *ᵥ x t + inputMatrixBc p *ᵥ ![ux, uy, uz]) t :=
    fun t ↦ hasDerivAt_pi.mpr (hss t).1
  have hcont : ContinuousOn x (Set.Icc 0 h) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt).continuousOn
  have hzoh := Dynamics.eq_zohStateMat_mulVec_add_zohInputMat_of_hasDerivAt hh hcont
    (fun t _ ↦ hderiv t)
  simpa [x] using hzoh

/-- Exact closed-form evaluation of `Dynamics.zohStateMat (stateMatrixAc p) h` for $h \ge 0$
and nonzero velocity damping coefficients $\alpha_x, \alpha_y, \alpha_z \neq 0$. -/
theorem zohStateMat_stateMatrixAc_eq (p : QuadcopterParams) {h : ℝ} (hh : 0 ≤ h)
    (hαx : p.αx ≠ 0) (hαy : p.αy ≠ 0) (hαz : p.αz ≠ 0) :
    Dynamics.zohStateMat (stateMatrixAc p) h = quadcopterZOHStateMat p h := by
  have hvec : ∀ x₀ : Fin 6 → ℝ,
      Dynamics.zohStateMat (stateMatrixAc p) h *ᵥ x₀ = quadcopterZOHStateMat p h *ᵥ x₀ := by
    intro x₀
    have htraj : IsSecondOrderPositionTrajectory p
        (fun t ↦ x₀ 0 + freeVelocityPosition p.αx (x₀ 1) t)
        (fun t ↦ x₀ 2 + freeVelocityPosition p.αy (x₀ 3) t)
        (fun t ↦ x₀ 4 + freeVelocityPosition p.αz (x₀ 5) t)
        (fun t ↦ x₀ 1 * Real.exp (-p.αx * t))
        (fun t ↦ x₀ 3 * Real.exp (-p.αy * t))
        (fun t ↦ x₀ 5 * Real.exp (-p.αz * t))
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
      intro t
      obtain ⟨hpx, hvx⟩ := hasDerivAt_axis_free hαx p.βx (x₀ 0) (x₀ 1) t
      obtain ⟨hpy, hvy⟩ := hasDerivAt_axis_free hαy p.βy (x₀ 2) (x₀ 3) t
      obtain ⟨hpz, hvz⟩ := hasDerivAt_axis_free hαz p.βz (x₀ 4) (x₀ 5) t
      exact ⟨hpx, hvx, hpy, hvy, hpz, hvz⟩
    have hstep := quadcopter_zoh_step_of_isSecondOrder p hh htraj
    have hinit :
        ![x₀ 0 + freeVelocityPosition p.αx (x₀ 1) 0, x₀ 1 * Real.exp (-p.αx * 0),
          x₀ 2 + freeVelocityPosition p.αy (x₀ 3) 0, x₀ 3 * Real.exp (-p.αy * 0),
          x₀ 4 + freeVelocityPosition p.αz (x₀ 5) 0, x₀ 5 * Real.exp (-p.αz * 0)] = x₀ := by
      ext i
      fin_cases i <;> simp
    have hzero_u : (0 : Fin 3 → ℝ) = ![0, 0, 0] := by
      ext i
      fin_cases i <;> rfl
    rw [hinit, ← hzero_u, Matrix.mulVec_zero, add_zero] at hstep
    rw [← hstep, quadcopterZOHStateMat_mulVec]
    ext i
    fin_cases i <;> simp [freeVelocityPosition_def] <;> ring
  ext i j
  have hij := congr_fun (hvec (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using hij

/-- Exact closed-form evaluation of `Dynamics.zohInputMat (stateMatrixAc p) (inputMatrixBc p) h`
for $h \ge 0$ and nonzero velocity damping coefficients $\alpha_x, \alpha_y, \alpha_z \neq 0$. -/
theorem zohInputMat_inputMatrixBc_eq (p : QuadcopterParams) {h : ℝ} (hh : 0 ≤ h)
    (hαx : p.αx ≠ 0) (hαy : p.αy ≠ 0) (hαz : p.αz ≠ 0) :
    Dynamics.zohInputMat (stateMatrixAc p) (inputMatrixBc p) h = quadcopterZOHInputMat p h := by
  have hvec : ∀ u : Fin 3 → ℝ,
      Dynamics.zohInputMat (stateMatrixAc p) (inputMatrixBc p) h *ᵥ u =
        quadcopterZOHInputMat p h *ᵥ u := by
    intro u
    have htraj : IsSecondOrderPositionTrajectory p
        (stepInputPosition p.αx p.βx (u 0))
        (stepInputPosition p.αy p.βy (u 1))
        (stepInputPosition p.αz p.βz (u 2))
        (fun t ↦ (p.βx * u 0 / p.αx) * (1 - Real.exp (-p.αx * t)))
        (fun t ↦ (p.βy * u 1 / p.αy) * (1 - Real.exp (-p.αy * t)))
        (fun t ↦ (p.βz * u 2 / p.αz) * (1 - Real.exp (-p.αz * t)))
        (fun _ ↦ u 0) (fun _ ↦ u 1) (fun _ ↦ u 2) := by
      intro t
      obtain ⟨hpx, hvx⟩ := hasDerivAt_axis_step hαx p.βx (u 0) t
      obtain ⟨hpy, hvy⟩ := hasDerivAt_axis_step hαy p.βy (u 1) t
      obtain ⟨hpz, hvz⟩ := hasDerivAt_axis_step hαz p.βz (u 2) t
      exact ⟨hpx, hvx, hpy, hvy, hpz, hvz⟩
    have hstep := quadcopter_zoh_step_of_isSecondOrder p hh htraj
    have hinit :
        ![stepInputPosition p.αx p.βx (u 0) 0,
          (p.βx * u 0 / p.αx) * (1 - Real.exp (-p.αx * 0)),
          stepInputPosition p.αy p.βy (u 1) 0,
          (p.βy * u 1 / p.αy) * (1 - Real.exp (-p.αy * 0)),
          stepInputPosition p.αz p.βz (u 2) 0,
          (p.βz * u 2 / p.αz) * (1 - Real.exp (-p.αz * 0))] = 0 := by
      ext i
      fin_cases i <;> simp
    have hu_eq : ![u 0, u 1, u 2] = u := by
      ext i
      fin_cases i <;> rfl
    rw [hinit, Matrix.mulVec_zero, zero_add, hu_eq] at hstep
    rw [← hstep, quadcopterZOHInputMat_mulVec]
    ext i
    fin_cases i
    · simp [stepInputPosition_def]; field_simp; ring
    · simp; ring
    · simp [stepInputPosition_def]; field_simp; ring
    · simp; ring
    · simp [stepInputPosition_def]; field_simp; ring
    · simp; ring
  ext i j
  have hij := congr_fun (hvec (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using hij

/-! ### Block-Diagonal Two-Step Controllability and Observability Helpers -/

private def blockDiagStateMat (ax ex ay ey az ez : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  ![![1, ax, 0, 0, 0, 0],
    ![0, ex, 0, 0, 0, 0],
    ![0, 0, 1, ay, 0, 0],
    ![0, 0, 0, ey, 0, 0],
    ![0, 0, 0, 0, 1, az],
    ![0, 0, 0, 0, 0, ez]]

private def blockDiagInputMat (cx dx cy dy cz dz : ℝ) : Matrix (Fin 6) (Fin 3) ℝ :=
  ![![cx, 0, 0],
    ![dx, 0, 0],
    ![0, cy, 0],
    ![0, dy, 0],
    ![0, 0, cz],
    ![0, 0, dz]]

private lemma blockDiagStateMat_mulVec (ax ex ay ey az ez : ℝ) (x : Fin 6 → ℝ) :
    blockDiagStateMat ax ex ay ey az ez *ᵥ x =
      ![x 0 + ax * x 1, ex * x 1, x 2 + ay * x 3, ey * x 3, x 4 + az * x 5, ez * x 5] := by
  ext i
  fin_cases i <;>
    simp [blockDiagStateMat, Matrix.mulVec, dotProduct, Fin.sum_univ_six]

private lemma blockDiagInputMat_mulVec (cx dx cy dy cz dz : ℝ) (u : Fin 3 → ℝ) :
    blockDiagInputMat cx dx cy dy cz dz *ᵥ u =
      ![cx * u 0, dx * u 0, cy * u 1, dy * u 1, cz * u 2, dz * u 2] := by
  ext i
  fin_cases i <;>
    simp [blockDiagInputMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma exists_axis_control_two {a e c d p v : ℝ}
    (hd : d ≠ 0) (hdet : c * (1 - e) + a * d ≠ 0) :
    ∃ u₀ u₁ : ℝ, c * u₀ + (c + a * d) * u₁ = p ∧ d * u₀ + e * d * u₁ = v := by
  set Δ := c * (1 - e) + a * d
  refine ⟨v / d - e * ((d * p - c * v) / (d * Δ)), (d * p - c * v) / (d * Δ), ?_, ?_⟩
  · field_simp [hd, hdet]
    dsimp [Δ]
    ring
  · field_simp [hd, hdet]
    ring

private lemma surjective_forcedResponseLinearMap_blockDiag_two
    {ax ex ay ey az ez cx dx cy dy cz dz : ℝ}
    (hdx : dx ≠ 0) (hdetx : cx * (1 - ex) + ax * dx ≠ 0)
    (hdy : dy ≠ 0) (hdety : cy * (1 - ey) + ay * dy ≠ 0)
    (hdz : dz ≠ 0) (hdetz : cz * (1 - ez) + az * dz ≠ 0) :
    Function.Surjective
      (Matrix.forcedResponseLinearMap
        (blockDiagStateMat ax ex ay ey az ez)
        (blockDiagInputMat cx dx cy dy cz dz) 2) := by
  intro y
  obtain ⟨ux₀, ux₁, hxp, hxv⟩ := exists_axis_control_two hdx hdetx (p := y 0) (v := y 1)
  obtain ⟨uy₀, uy₁, hyp, hyv⟩ := exists_axis_control_two hdy hdety (p := y 2) (v := y 3)
  obtain ⟨uz₀, uz₁, hzp, hzv⟩ := exists_axis_control_two hdz hdetz (p := y 4) (v := y 5)
  let u : ℕ → Fin 3 → ℝ := fun k ↦ if k = 0 then ![ux₁, uy₁, uz₁] else ![ux₀, uy₀, uz₀]
  refine ⟨u, ?_⟩
  rw [Matrix.forcedResponseLinearMap_apply, Matrix.controlTrajectory_succ,
    Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero, Matrix.mulVec_zero, zero_add]
  have hu0 : u 0 = ![ux₁, uy₁, uz₁] := rfl
  have hu1 : u 1 = ![ux₀, uy₀, uz₀] := rfl
  rw [hu0, hu1, blockDiagInputMat_mulVec, blockDiagStateMat_mulVec, blockDiagInputMat_mulVec]
  ext i
  fin_cases i
  · dsimp; rw [← hxp]; ring
  · dsimp; rw [← hxv]; ring
  · dsimp; rw [← hyp]; ring
  · dsimp; rw [← hyv]; ring
  · dsimp; rw [← hzp]; ring
  · dsimp; rw [← hzv]; ring

private lemma isControllable_of_surjective_forcedResponse
    {A : Matrix (Fin 6) (Fin 6) ℝ} {B : Matrix (Fin 6) (Fin 3) ℝ} {N : ℕ}
    (hsurj : Function.Surjective (Matrix.forcedResponseLinearMap A B N)) :
    Matrix.IsControllable A B := by
  rw [Matrix.isControllable_iff]
  refine top_unique ?_
  rw [← LinearMap.range_eq_top.mpr hsurj, Matrix.range_forcedResponseLinearMap]
  exact Matrix.reachableSubmoduleUpTo_le_reachableSubmodule A B N

private lemma isObservable_blockDiag {ax ex ay ey az ez : ℝ}
    (hax : ax ≠ 0) (hay : ay ≠ 0) (haz : az ≠ 0) :
    Matrix.IsObservable (blockDiagStateMat ax ex ay ey az ez) outputMatrixCc := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have h0 := hx 0
  have h1 := hx 1
  rw [pow_zero, Matrix.mul_one, outputMatrixCc_mulVec] at h0
  rw [pow_one, ← Matrix.mulVec_mulVec] at h1
  have hx0 : x 0 = 0 := by simpa using congr_fun h0 0
  have hx2 : x 2 = 0 := by simpa using congr_fun h0 1
  have hx4 : x 4 = 0 := by simpa using congr_fun h0 2
  rw [blockDiagStateMat_mulVec, hx0, hx2, hx4, zero_add, zero_add, zero_add,
    outputMatrixCc_mulVec] at h1
  have hx1 : x 1 = 0 := (mul_eq_zero.mp (by simpa using congr_fun h1 0)).resolve_left hax
  have hx3 : x 3 = 0 := (mul_eq_zero.mp (by simpa using congr_fun h1 1)).resolve_left hay
  have hx5 : x 5 = 0 := (mul_eq_zero.mp (by simpa using congr_fun h1 2)).resolve_left haz
  ext i
  fin_cases i <;> assumption

private lemma exp_neg_mul_ne_one {α h : ℝ} (hα : α ≠ 0) (hh : 0 < h) :
    Real.exp (-α * h) ≠ 1 := by
  rw [← Real.exp_zero]
  exact Real.exp_strictMono.injective.ne (mul_ne_zero (neg_ne_zero.mpr hα) hh.ne')

private lemma axis_zoh_controllability_aux {α β h : ℝ}
    (hh : 0 < h) (hα : α ≠ 0) (hβ : β ≠ 0) :
    let e := Real.exp (-α * h)
    let a := (1 - e) / α
    let c := (β / α) * (h - a)
    let d := (β / α) * (1 - e)
    d ≠ 0 ∧ c * (1 - e) + a * d ≠ 0 := by
  intro e a c d
  have h1e : 1 - e ≠ 0 := sub_ne_zero.mpr (exp_neg_mul_ne_one hα hh).symm
  refine ⟨mul_ne_zero (div_ne_zero hβ hα) h1e, ?_⟩
  have halg : c * (1 - e) + a * d = β * ((1 - e) / α) * h := by
    dsimp [c, a, d]
    field_simp
    ring
  rw [halg]
  exact mul_ne_zero (mul_ne_zero hβ (div_ne_zero h1e hα)) hh.ne'

/-- For any positive sampling step $h > 0$ and nonzero parameters $\alpha_i, \beta_i \neq 0$,
the 2-step forced-response map of `(quadcopterZOHStateMat p h, quadcopterZOHInputMat p h)` is
surjective onto $\mathbb{R}^6$. -/
theorem surjective_forcedResponseLinearMap_quadcopterZOH_two (p : QuadcopterParams)
    {h : ℝ} (hh : 0 < h)
    (hαx : p.αx ≠ 0) (hαy : p.αy ≠ 0) (hαz : p.αz ≠ 0)
    (hβx : p.βx ≠ 0) (hβy : p.βy ≠ 0) (hβz : p.βz ≠ 0) :
    Function.Surjective
      (Matrix.forcedResponseLinearMap
        (quadcopterZOHStateMat p h) (quadcopterZOHInputMat p h) 2) := by
  obtain ⟨hdx, hdetx⟩ := axis_zoh_controllability_aux hh hαx hβx
  obtain ⟨hdy, hdety⟩ := axis_zoh_controllability_aux hh hαy hβy
  obtain ⟨hdz, hdetz⟩ := axis_zoh_controllability_aux hh hαz hβz
  exact surjective_forcedResponseLinearMap_blockDiag_two hdx hdetx hdy hdety hdz hdetz

/-- For any positive sampling step $h > 0$ and nonzero parameters $\alpha_i, \beta_i \neq 0$,
the ZOH-discretized quadcopter pair `(quadcopterZOHStateMat p h, quadcopterZOHInputMat p h)` is
Kalman controllable. -/
theorem isControllable_quadcopterZOH (p : QuadcopterParams)
    {h : ℝ} (hh : 0 < h)
    (hαx : p.αx ≠ 0) (hαy : p.αy ≠ 0) (hαz : p.αz ≠ 0)
    (hβx : p.βx ≠ 0) (hβy : p.βy ≠ 0) (hβz : p.βz ≠ 0) :
    Matrix.IsControllable (quadcopterZOHStateMat p h) (quadcopterZOHInputMat p h) :=
  isControllable_of_surjective_forcedResponse
    (surjective_forcedResponseLinearMap_quadcopterZOH_two p hh hαx hαy hαz hβx hβy hβz)

private lemma one_sub_exp_div_ne_zero {α h : ℝ} (hα : α ≠ 0) (hh : 0 < h) :
    (1 - Real.exp (-α * h)) / α ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (exp_neg_mul_ne_one hα hh).symm) hα

/-- For any positive sampling step $h > 0$ and nonzero velocity damping coefficients
$\alpha_x, \alpha_y, \alpha_z \neq 0$, the ZOH-discretized quadcopter pair
`(quadcopterZOHStateMat p h, outputMatrixCc)` is Kalman observable. -/
theorem isObservable_quadcopterZOH (p : QuadcopterParams)
    {h : ℝ} (hh : 0 < h)
    (hαx : p.αx ≠ 0) (hαy : p.αy ≠ 0) (hαz : p.αz ≠ 0) :
    Matrix.IsObservable (quadcopterZOHStateMat p h) outputMatrixCc :=
  isObservable_blockDiag
    (one_sub_exp_div_ne_zero hαx hh)
    (one_sub_exp_div_ne_zero hαy hh)
    (one_sub_exp_div_ne_zero hαz hh)

/-! ### Discretized Parrot Bebop 2 Matrices (`T_s = 0.2` s) and System Properties -/

/-- Identified discrete-time $6 \times 6$ state matrix $A_d$ of the Parrot Bebop 2 quadcopter at
sampling period $T_s = 0.2\text{ s}$. -/
def bebop2Ad : Matrix (Fin 6) (Fin 6) ℝ :=
  ![![1, 0.19895, 0, 0, 0, 0],
    ![0, 0.98952, 0, 0, 0, 0],
    ![0, 0, 1, 0.19963, 0, 0],
    ![0, 0, 0, 0.99627, 0, 0],
    ![0, 0, 0, 0, 1, 0.16816],
    ![0, 0, 0, 0, 0, 0.69946]]

/-- Definitional entrywise formula for `bebop2Ad`. -/
lemma bebop2Ad_def :
    bebop2Ad =
      ![![1, 0.19895, 0, 0, 0, 0],
        ![0, 0.98952, 0, 0, 0, 0],
        ![0, 0, 1, 0.19963, 0, 0],
        ![0, 0, 0, 0.99627, 0, 0],
        ![0, 0, 0, 0, 1, 0.16816],
        ![0, 0, 0, 0, 0, 0.69946]] :=
  rfl

/-- Component-wise evaluation of `bebop2Ad *ᵥ x`. -/
@[simp, grind =]
lemma bebop2Ad_mulVec (x : Fin 6 → ℝ) :
    bebop2Ad *ᵥ x =
      ![x 0 + 0.19895 * x 1, 0.98952 * x 1,
        x 2 + 0.19963 * x 3, 0.99627 * x 3,
        x 4 + 0.16816 * x 5, 0.69946 * x 5] := by
  ext i
  fin_cases i <;>
    simp [bebop2Ad, Matrix.mulVec, dotProduct, Fin.sum_univ_six]

/-- Identified discrete-time $6 \times 3$ input matrix $B_d$ of the Parrot Bebop 2 quadcopter at
sampling period $T_s = 0.2\text{ s}$. -/
def bebop2Bd : Matrix (Fin 6) (Fin 3) ℝ :=
  ![![-0.10917348, 0, 0],
    ![-1.08982035, 0, 0],
    ![0, -0.141040918, 0],
    ![0, -1.409531141, 0],
    ![0, 0, -0.030967224],
    ![0, 0, -0.292295416]]

/-- Definitional entrywise formula for `bebop2Bd`. -/
lemma bebop2Bd_def :
    bebop2Bd =
      ![![-0.10917348, 0, 0],
        ![-1.08982035, 0, 0],
        ![0, -0.141040918, 0],
        ![0, -1.409531141, 0],
        ![0, 0, -0.030967224],
        ![0, 0, -0.292295416]] :=
  rfl

/-- Component-wise evaluation of `bebop2Bd *ᵥ u`. -/
@[simp, grind =]
lemma bebop2Bd_mulVec (u : Fin 3 → ℝ) :
    bebop2Bd *ᵥ u =
      ![-0.10917348 * u 0, -1.08982035 * u 0,
        -0.141040918 * u 1, -1.409531141 * u 1,
        -0.030967224 * u 2, -0.292295416 * u 2] := by
  ext i
  fin_cases i <;>
    simp [bebop2Bd, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Discrete-time $3 \times 6$ position output matrix $C_d = C_c$ of the Parrot Bebop 2
quadcopter. -/
def bebop2Cd : Matrix (Fin 3) (Fin 6) ℝ := outputMatrixCc

/-- Definitional identity $C_d = C_c$ for `bebop2Cd`. -/
lemma bebop2Cd_def : bebop2Cd = outputMatrixCc := rfl

/-- Component-wise evaluation of `bebop2Cd *ᵥ x`. -/
@[simp, grind =]
lemma bebop2Cd_mulVec (x : Fin 6 → ℝ) : bebop2Cd *ᵥ x = ![x 0, x 2, x 4] :=
  outputMatrixCc_mulVec x

/-- The 2-step forced-response map of the discretized Parrot Bebop 2 pair `(bebop2Ad, bebop2Bd)` is
surjective onto $\mathbb{R}^6$. -/
theorem surjective_forcedResponseLinearMap_bebop2_two :
    Function.Surjective (Matrix.forcedResponseLinearMap bebop2Ad bebop2Bd 2) :=
  surjective_forcedResponseLinearMap_blockDiag_two
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- For every horizon $N \ge 2$, the $N$-step forced-response map of `(bebop2Ad, bebop2Bd)` is
surjective onto $\mathbb{R}^6$. -/
theorem surjective_forcedResponseLinearMap_bebop2_of_two_le {N : ℕ} (hN : 2 ≤ N) :
    Function.Surjective (Matrix.forcedResponseLinearMap bebop2Ad bebop2Bd N) := by
  rw [← LinearMap.range_eq_top, Matrix.range_forcedResponseLinearMap]
  refine top_unique (le_trans ?_ (Matrix.reachableSubmoduleUpTo_mono bebop2Ad bebop2Bd hN))
  rw [← Matrix.range_forcedResponseLinearMap,
    LinearMap.range_eq_top.mpr surjective_forcedResponseLinearMap_bebop2_two]

/-- The discretized Parrot Bebop 2 pair `(bebop2Ad, bebop2Bd)` is Kalman controllable. -/
theorem isControllable_bebop2 : Matrix.IsControllable bebop2Ad bebop2Bd :=
  isControllable_of_surjective_forcedResponse surjective_forcedResponseLinearMap_bebop2_two

/-- The discretized Parrot Bebop 2 pair `(bebop2Ad, bebop2Cd)` is Kalman observable. -/
theorem isObservable_bebop2 : Matrix.IsObservable bebop2Ad bebop2Cd :=
  isObservable_blockDiag (by norm_num) (by norm_num) (by norm_num)

private lemma bebop2Params_αx : bebop2Params.αx = 0.0527 := rfl
private lemma bebop2Params_αy : bebop2Params.αy = 0.0187 := rfl
private lemma bebop2Params_αz : bebop2Params.αz = 1.7873 := rfl

private lemma abs_exp_sub_approx_le {x approx bd : ℝ} (hx : |x| ≤ 1)
    (htaylor : |x| ^ 6 * (7 / 4320) +
      |∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ) - approx| ≤ bd) :
    |Real.exp x - approx| ≤ bd := by
  have hb := Real.exp_bound hx (by norm_num : 0 < 6)
  have htri := abs_sub_le (Real.exp x) (∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ)) approx
  have hnum : ((6 : ℕ).succ : ℝ) / (((6 : ℕ).factorial : ℝ) * (6 : ℕ)) = 7 / 4320 := by
    norm_num [Nat.factorial]
  rw [hnum] at hb
  linarith

private lemma abs_one_sub_exp_div_sub_le {α x approx bd : ℝ} (hα : 0 < α)
    (hexp : |Real.exp x - (1 - approx * α)| ≤ bd * α) :
    |(1 - Real.exp x) / α - approx| ≤ bd := by
  have heq : (1 - Real.exp x) / α - approx = -(Real.exp x - (1 - approx * α)) / α := by
    field_simp
    ring
  rw [heq, abs_div, abs_neg, abs_of_pos hα, div_le_iff₀ hα]
  exact hexp

/-- Entrywise error bound between `quadcopterZOHStateMat bebop2Params 0.2` and `bebop2Ad`:
$|A_{d,\mathrm{ZOH}}(i, j) - A_d(i, j)| \le 2 \times 10^{-5}$ for all $i, j \in \mathrm{Fin}\,6$. -/
theorem bebop2Ad_approx_zoh (i j : Fin 6) :
    |quadcopterZOHStateMat bebop2Params 0.2 i j - bebop2Ad i j| ≤ 2e-5 := by
  fin_cases i <;> fin_cases j <;>
    simp only [quadcopterZOHStateMat, bebop2Ad, bebop2Params_αx, bebop2Params_αy, bebop2Params_αz]
  all_goals
    try (norm_num; done)
  · refine abs_one_sub_exp_div_sub_le (by norm_num) (abs_exp_sub_approx_le (by norm_num) ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine abs_exp_sub_approx_le (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine abs_one_sub_exp_div_sub_le (by norm_num) (abs_exp_sub_approx_le (by norm_num) ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine abs_exp_sub_approx_le (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine abs_one_sub_exp_div_sub_le (by norm_num) (abs_exp_sub_approx_le (by norm_num) ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine abs_exp_sub_approx_le (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-! ### Single-Axis Complex Transfer Function and Bode Magnitude -/

/-- Single-axis $2 \times 2$ complex state matrix $\begin{bmatrix} 0 & 1 \\ 0 & -\alpha
\end{bmatrix}$ for position-velocity dynamics $\ddot{p} + \alpha \dot{p} = \beta u$. -/
def axisStateMat (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![0, 1], ![0, -(α : ℂ)]]

/-- Definitional entrywise formula for `axisStateMat`. -/
lemma axisStateMat_def (α : ℝ) :
    axisStateMat α = ![![0, 1], ![0, -(α : ℂ)]] :=
  rfl

/-- Component-wise evaluation of `axisStateMat α *ᵥ x`. -/
@[simp, grind =]
lemma axisStateMat_mulVec (α : ℝ) (x : Fin 2 → ℂ) :
    axisStateMat α *ᵥ x = ![x 1, -(α : ℂ) * x 1] := by
  ext i
  fin_cases i <;>
    simp [axisStateMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Single-axis $2 \times 1$ complex input column vector $[0, \beta]^\top$. -/
def axisInputVec (β : ℝ) : Fin 2 → ℂ :=
  ![0, (β : ℂ)]

/-- Definitional entrywise formula for `axisInputVec`. -/
lemma axisInputVec_def (β : ℝ) : axisInputVec β = ![0, (β : ℂ)] :=
  rfl

/-- Single-axis $1 \times 2$ complex position output row vector $[1, 0]^\top$. -/
def axisOutputVec : Fin 2 → ℂ :=
  ![1, 0]

/-- Definitional entrywise formula for `axisOutputVec`. -/
lemma axisOutputVec_def : axisOutputVec = ![1, 0] :=
  rfl

/-- Rational transfer function of the single-axis second-order model:
$G(s) = c \cdot ((s I - A)^{-1} b) = \frac{\beta}{s(s + \alpha)}$ whenever $s \neq 0$ and
$s + \alpha \neq 0$. -/
theorem sisoTransferFun_axis_eq (α β : ℝ) {s : ℂ} (hs₀ : s ≠ 0) (hsα : s + (α : ℂ) ≠ 0) :
    Matrix.sisoTransferFun (axisStateMat α) (axisInputVec β) axisOutputVec s =
      (β : ℂ) / (s * (s + (α : ℂ))) := by
  have hM : s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - axisStateMat α =
      ![![s, -1], ![0, s + (α : ℂ)]] := by
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, axisStateMat_def]
    fin_cases i <;> fin_cases j <;> simp
  have hden_eval : (Matrix.sisoDenomPoly (axisStateMat α)).eval s = s * (s + (α : ℂ)) := by
    rw [Matrix.sisoDenomPoly_eval, Matrix.det_fin_two, hM]
    simp
  have hden_ne : (Matrix.sisoDenomPoly (axisStateMat α)).eval s ≠ 0 := by
    rw [hden_eval]
    exact mul_ne_zero hs₀ hsα
  have hnum_eval :
      (Matrix.sisoNumerPoly (axisStateMat α) (axisInputVec β) axisOutputVec).eval s =
        (β : ℂ) := by
    rw [Matrix.sisoNumerPoly_eval, Matrix.adjugate_fin_two, hM]
    simp [axisOutputVec_def, axisInputVec_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  rw [Matrix.sisoTransferFun_eq_div (axisStateMat α) (axisInputVec β) axisOutputVec hden_ne,
    hnum_eval, hden_eval]

/-- Bode magnitude formula along the imaginary axis $s = i \omega$ ($\omega \neq 0$):
$\|G(i \omega)\| = \frac{|\beta|}{|\omega| \sqrt{\omega^2 + \alpha^2}}$. -/
theorem norm_sisoTransferFun_axis_imag (α β : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    ‖Matrix.sisoTransferFun (axisStateMat α) (axisInputVec β) axisOutputVec
        (Complex.I * (ω : ℂ))‖ =
      |β| / (|ω| * √(ω ^ 2 + α ^ 2)) := by
  have hs₀ : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hsα : Complex.I * (ω : ℂ) + (α : ℂ) ≠ 0 := by
    intro h
    have him : (Complex.I * (ω : ℂ) + (α : ℂ)).im = ω := by simp
    exact hω (him ▸ congrArg Complex.im h)
  rw [sisoTransferFun_axis_eq α β hs₀ hsα, norm_div, norm_mul, norm_mul]
  simp only [Complex.norm_real, Complex.norm_I, one_mul, Real.norm_eq_abs]
  congr 2
  rw [Complex.norm_def, Complex.normSq_apply]
  have hre : (Complex.I * (ω : ℂ) + (α : ℂ)).re = α := by simp
  have him : (Complex.I * (ω : ℂ) + (α : ℂ)).im = ω := by simp
  rw [hre, him, show α * α + ω * ω = ω ^ 2 + α ^ 2 by ring]

/-- Simplified Bode magnitude formula along the positive imaginary axis $\omega > 0$:
$\|G(i \omega)\| = \frac{|\beta|}{\omega \sqrt{\omega^2 + \alpha^2}}$. -/
theorem norm_sisoTransferFun_axis_imag_pos (α β : ℝ) {ω : ℝ} (hω : 0 < ω) :
    ‖Matrix.sisoTransferFun (axisStateMat α) (axisInputVec β) axisOutputVec
        (Complex.I * (ω : ℂ))‖ =
      |β| / (ω * √(ω ^ 2 + α ^ 2)) := by
  rw [norm_sisoTransferFun_axis_imag α β hω.ne', abs_of_pos hω]

end Papers.arxiv_2404_07267
