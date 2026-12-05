module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hrishav Das, Eliot Nychka, Raktim
   Bhattacharya, "Quantifying Maximum Actuator Degradation for a Given $H_2/H_{\infty}$
   Performance with Full-State Feedback Control", arXiv:2403.01333 (v1),
   https://arxiv.org/abs/2403.01333. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Papers.arxiv_2403_01333.TechnicalResults

/-!
# Section IV: F-16 Longitudinal Flight Control Application & Exact Feasibility Certificates

This module formalizes Section IV (`main.tex`, lines 50–137) of `arXiv:2403.01333v1`:

1. **F-16 Longitudinal Open-Loop Model (`f16System`)**:
   - The 4-state ($\theta, V_t, \alpha, q$), 3-input ($T, \delta_e, \delta_{lef}$),
     1-disturbance ($\alpha$-gust), 2-output ($\theta - \alpha, V_t$) linearized longitudinal F-16
     model trimmed at $10000\;\mathrm{ft}$ and $900\;\mathrm{ft/s}$ (`main.tex`, lines 52–85).
   - Trim operating point parameters (`f16TrimThetaDeg`, `f16TrimVt`, `f16TrimAlphaDeg`,
     `f16TrimQDegPerSec`, `f16TrimThrustLb`, `f16TrimElevatorDeg`, `f16TrimLefDeg`), disturbance
     weight `f16Wd = (1 / 100 : ℝ) • 1`, and performance bound `f16Gamma = 1 / 2`.
2. **Table 1 and Figures 3–5 Actuator Degradation Benchmarks (`f16Table1CutoffH2`, etc.)**:
   - All 18 numerical entries of Table 1 (`\label{tab1}`, `main.tex`, lines 93–102; plotted in
     Figs. 3–5 `\flab{act_cutoff}`, `\flab{act_mag}`, `\flab{act_noise}`) for minimum actuator
     cutoff frequencies $\boldsymbol{\omega}_c^\ast$, minimum actuator DC gains
     $\|\boldsymbol{x} \to x_{F_i}\|_\infty^\ast$, and maximum actuator noise scalings
     $1 / \sqrt{\kappa_i^\ast}$ under both $\mathcal{H}_2$ and $\mathcal{H}_\infty$ designs.
   - Structural comparative theorems (`f16Table1Cutoff_ordering`, `f16Table1Gain_ordering`,
     `f16Table1Noise_ordering`, `f16_h2_vs_hInfty_tradeoff`) proving the actuator-by-actuator and
     $\mathcal{H}_2$-vs-$\mathcal{H}_\infty$ rate/magnitude/precision trade-offs analyzed in
     Section IV-B (`main.tex`, lines 128–135).
3. **Exact Rational Lyapunov & LMI Feasibility Certificates (`f16LyapunovY`,
   `f16_exists_isHInftyFeasible`, `f16_exists_isH2Feasible`)**:
   - An explicit rational symmetric positive definite matrix
     `f16LyapunovY : Matrix (Fin 4) (Fin 4) ℝ` certifying open-loop Lyapunov stability of the F-16
     longitudinal plant (`f16_openLoop_lyapunov_stable : f16LyapunovY.PosDef ∧
     (-(f16LyapunovY * f16A + f16Aᵀ * f16LyapunovY)).PosDef`).
   - Exact intended-domain non-vacuity and closed-loop performance guarantee for Theorem 1
     ($\mathcal{H}_\infty$ formulation) on the F-16 system at $\gamma = 0.5, W_d = 0.01$ with a
     nonzero recovered state-feedback controller gain $\boldsymbol{K} \neq \boldsymbol{0}$
     (`f16_exists_isHInftyFeasible`, `f16_hInfty_closedLoop_guarantee`).
   - Exact intended-domain non-vacuity and closed-loop performance guarantee for Theorem 2
     ($\mathcal{H}_2$ formulation) on the F-16 system at $\gamma = 0.5, W_d = 0.01$ with
     $\boldsymbol{Q}_1 = \frac{1}{4}\boldsymbol{I}_2$
     ($\mathrm{tr}[\boldsymbol{Q}_1] = 0.5 = \gamma$) and a nonzero recovered state-feedback
     controller gain $\boldsymbol{K} \neq \boldsymbol{0}$
     (`f16_exists_isH2Feasible`, `f16_h2_closedLoop_guarantee`).
   - Concrete intended-domain counterexample on the F-16 system showing that the un-negated printed
     display in lines 15–19 of Theorem 1 is never negative semidefinite
     (`f16_not_negSemidef_hInftyLMIMatUnnegated`).

## Main declarations

- `Papers.«arxiv-2403.01333».f16A`, `f16Bu`, `f16Bd`, `f16Wz`, `f16Cz`, `f16Dd`, `f16System`
- `Papers.«arxiv-2403.01333».f16Wd`, `f16Gamma`
- `Papers.«arxiv-2403.01333».f16Table1CutoffH2`, `f16Table1CutoffHInfty`,
  `f16Table1GainH2`, `f16Table1GainHInfty`, `f16Table1NoiseH2`, `f16Table1NoiseHInfty`
- `Papers.«arxiv-2403.01333».f16Table1Cutoff_ordering`, `f16Table1Gain_ordering`,
  `f16Table1Noise_ordering`, `f16_h2_vs_hInfty_tradeoff`
- `Papers.«arxiv-2403.01333».f16LyapunovY`
- `Papers.«arxiv-2403.01333».f16_openLoop_lyapunov_stable`
- `Papers.«arxiv-2403.01333».f16_exists_isHInftyFeasible`
- `Papers.«arxiv-2403.01333».f16_hInfty_closedLoop_guarantee`
- `Papers.«arxiv-2403.01333».f16_exists_isH2Feasible`
- `Papers.«arxiv-2403.01333».f16_h2_closedLoop_guarantee`
- `Papers.«arxiv-2403.01333».f16_not_negSemidef_hInftyLMIMatUnnegated`

## Source correspondence

- `main.tex`, Section IV-A (lines 51–86): `f16A`, `f16Bu`, `f16Bd`, `f16Wz`, `f16Cz`, `f16Dd`,
  `f16System`, `f16Wd`, `f16Gamma`, `f16_openLoop_lyapunov_stable`.
- `main.tex`, Section IV-B, Table 1 (`\label{tab1}`, lines 88–102), Figs. 3–5 (lines 104–120),
  and comparative analysis (lines 128–137): `f16Table1CutoffH2`, `f16Table1CutoffHInfty`,
  `f16Table1GainH2`, `f16Table1GainHInfty`, `f16Table1NoiseH2`, `f16Table1NoiseHInfty`,
  `f16Table1Cutoff_ordering`, `f16Table1Gain_ordering`, `f16Table1Noise_ordering`,
  `f16_h2_vs_hInfty_tradeoff`, `f16_exists_isHInftyFeasible`, `f16_exists_isH2Feasible`.
-/

@[expose] public section

namespace Papers.arxiv_2403_01333

open Matrix
open scoped MatrixOrder

/-! ### 1. F-16 Longitudinal Open-Loop State-Space Model (Section IV-A) -/

section F16Model

/-- Trim altitude ($10000\;\mathrm{ft}$) for the F-16 longitudinal model (`main.tex`, line 52). -/
def f16TrimAltitudeFt : ℝ := 10000

/-- Trim total velocity $\bar{V}_t = 900\;\mathrm{ft/s}$ (`main.tex`, line 52). -/
def f16TrimVt : ℝ := 900

/-- Trim pitch angle $\bar{\theta} = 5.95^\circ$ (`main.tex`, line 52). -/
noncomputable def f16TrimThetaDeg : ℝ := 595 / 100

/-- Trim angle of attack $\bar{\alpha} = 5.95^\circ$ (`main.tex`, line 52). -/
noncomputable def f16TrimAlphaDeg : ℝ := 595 / 100

/-- Trim pitch rate $\bar{q} = 7.85\;\mathrm{deg/s}$ (`main.tex`, line 52). -/
noncomputable def f16TrimQDegPerSec : ℝ := 785 / 100

/-- Trim thrust $\bar{T} = 10461.84\;\mathrm{lb}$ (`main.tex`, line 52). -/
noncomputable def f16TrimThrustLb : ℝ := 1046184 / 100

/-- Trim elevator angle $\bar{\delta}_e = -3.82^\circ$ (`main.tex`, line 52). -/
noncomputable def f16TrimElevatorDeg : ℝ := -382 / 100

/-- Trim leading-edge flap angle $\bar{\delta}_{lef} = 12.42^\circ$ (`main.tex`, line 52). -/
noncomputable def f16TrimLefDeg : ℝ := 1242 / 100

/-- The $4 \times 4$ F-16 longitudinal state matrix $\boldsymbol{A}$ (`main.tex`, lines 57–62)
in the state coordinates $\boldsymbol{x} = [\theta, V_t, \alpha, q]^{\mathrm{T}}$. -/
noncomputable def f16A : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 1;
     -321699 / 10000, -358 / 10000, -131646 / 1000, -31099 / 10000;
     0, -2 / 10000, -15333 / 10000, 9281 / 10000;
     0, 3 / 10000, -46719 / 10000, -19076 / 10000]

/-- The $4 \times 3$ F-16 longitudinal control input matrix $\boldsymbol{B}_u$ (`main.tex`,
lines 63–68) for the actuators $\boldsymbol{u} = [T, \delta_e, \delta_{lef}]^{\mathrm{T}}$. -/
noncomputable def f16Bu : Matrix (Fin 4) (Fin 3) ℝ :=
  !![0, 0, 0;
     16 / 10000, 525 / 10000, 1574 / 10000;
     0, -31 / 10000, 8 / 10000;
     0, -4503 / 10000, -614 / 10000]

/-- The $4 \times 1$ F-16 disturbance input matrix $\boldsymbol{B}_d$ (`main.tex`, lines 69–74). -/
def f16Bd : Matrix (Fin 4) (Fin 1) ℝ :=
  !![0; 1; 0; 0]

/-- The $2 \times 2$ performance output weighting matrix
$\boldsymbol{W}_z = \mathrm{diag}(11.46, 0.1)$ (`main.tex`, line 84). -/
noncomputable def f16Wz : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal ![1146 / 100, 1 / 10]

/-- The unweighted $2 \times 4$ performance output selector matrix mapping
$[\theta, V_t, \alpha, q]^{\mathrm{T}} \mapsto [\theta - \alpha, V_t]^{\mathrm{T}}$
(`main.tex`, lines 79–81). -/
def f16CzUnweighted : Matrix (Fin 2) (Fin 4) ℝ :=
  !![1, 0, -1, 0;
     0, 1, 0, 0]

/-- The weighted $2 \times 4$ performance output matrix
$\boldsymbol{C}_z = \boldsymbol{W}_z \begin{bmatrix} 1 & 0 & -1 & 0 \\ 0 & 1 & 0 & 0 \end{bmatrix}$
(`main.tex`, lines 79–84). -/
noncomputable def f16Cz : Matrix (Fin 2) (Fin 4) ℝ :=
  f16Wz * f16CzUnweighted

/-- Explicit entrywise form of `f16Cz`. -/
theorem f16Cz_eq :
    f16Cz = !![1146 / 100, 0, -1146 / 100, 0;
               0, 1 / 10, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [f16Cz, f16Wz, f16CzUnweighted, Matrix.mul_apply, Fin.sum_univ_two]

/-- The $2 \times 1$ direct disturbance feedthrough matrix $\boldsymbol{D}_d = \boldsymbol{0}$
(`main.tex`, line 82). -/
def f16Dd : Matrix (Fin 2) (Fin 1) ℝ := 0

/-- The F-16 longitudinal open-loop LTI system (`main.tex`, lines 54–85). -/
noncomputable def f16System : OpenLoopLTISystem (Fin 4) (Fin 3) (Fin 1) (Fin 2) where
  A := f16A
  B_u := f16Bu
  B_d := f16Bd
  C_z := f16Cz

/-- Disturbance weighting matrix $\boldsymbol{W}_d = 0.01\,\boldsymbol{I}_1$ (`main.tex`,
line 52). -/
noncomputable def f16Wd : Matrix (Fin 1) (Fin 1) ℝ :=
  (1 / 100 : ℝ) • 1

/-- Target closed-loop $\mathcal{H}_2 / \mathcal{H}_\infty$ performance bound $\gamma = 0.5$
(`main.tex`, Table 1 caption, line 101, and `matlab/F16New.m`, line 52). -/
noncomputable def f16Gamma : ℝ := 1 / 2

/-- `f16Gamma` is strictly positive ($0 < 1/2$). -/
theorem f16Gamma_pos : 0 < f16Gamma := by
  norm_num [f16Gamma]

/-- `f16Wd` is invertible (a unit in `Matrix (Fin 1) (Fin 1) ℝ`). -/
theorem isUnit_f16Wd : IsUnit f16Wd := by
  refine isUnit_iff_exists.mpr ⟨(100 : ℝ) • 1, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; norm_num [f16Wd]
  · ext i j; fin_cases i; fin_cases j; norm_num [f16Wd]

/-- `f16Wd ^ 2` is positive definite. -/
theorem posDef_f16Wd_sq : (f16Wd ^ 2).PosDef := by
  have h : f16Wd ^ 2 = diagonal fun _ : Fin 1 ↦ (1 / 10000 : ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    norm_num [f16Wd, sq, Matrix.mul_apply]
  rw [h]
  exact PosDef.diagonal fun _ ↦ by norm_num

end F16Model

/-! ### 2. Table 1 & Figures 3–5 Actuator Degradation Benchmarks (Section IV-B) -/

section Table1Benchmarks

/-- Table 1 (`\label{tab1}`, col. 1; Fig. 3 `\flab{act_cutoff}`) minimum actuator cutoff
frequencies $\boldsymbol{\omega}_c^\ast$ (rad/s) under the $\mathcal{H}_2$ design for
$[T, \delta_e, \delta_{lef}]^{\mathrm{T}}$. -/
noncomputable def f16Table1CutoffH2 : Fin 3 → ℝ :=
  ![33 / 10000, 129757 / 10000, 20541 / 10000]

/-- Table 1 (`\label{tab1}`, col. 2; Fig. 3 `\flab{act_cutoff}`) minimum actuator cutoff
frequencies $\boldsymbol{\omega}_c^\ast$ (rad/s) under the $\mathcal{H}_\infty$ design for
$[T, \delta_e, \delta_{lef}]^{\mathrm{T}}$. -/
noncomputable def f16Table1CutoffHInfty : Fin 3 → ℝ :=
  ![24381 / 10000, 160792678 / 10000, 20337134 / 10000]

/-- Table 1 (`\label{tab1}`, col. 3; Fig. 4 `\flab{act_mag}`) minimum actuator DC gains
$\|\boldsymbol{x} \to x_{F_i}\|_\infty^\ast$ under the $\mathcal{H}_2$ design for
$[T, \delta_e, \delta_{lef}]^{\mathrm{T}}$. -/
noncomputable def f16Table1GainH2 : Fin 3 → ℝ :=
  ![24945 / 10000, 161579 / 10000, 178508 / 10000]

/-- Table 1 (`\label{tab1}`, col. 4; Fig. 4 `\flab{act_mag}`) minimum actuator DC gains
$\|\boldsymbol{x} \to x_{F_i}\|_\infty^\ast$ under the $\mathcal{H}_\infty$ design for
$[T, \delta_e, \delta_{lef}]^{\mathrm{T}}$. -/
noncomputable def f16Table1GainHInfty : Fin 3 → ℝ :=
  ![207 / 10000, 1707 / 10000, 4800 / 10000]

/-- Table 1 (`\label{tab1}`, col. 5; Fig. 5 `\flab{act_noise}`) maximum actuator noise scalings
$1 / \sqrt{\kappa_i^\ast}$ under the $\mathcal{H}_2$ design for
$[T, \delta_e, \delta_{lef}]^{\mathrm{T}}$. -/
noncomputable def f16Table1NoiseH2 : Fin 3 → ℝ :=
  ![7157 / 10000, 246 / 10000, 468 / 10000]

/-- Table 1 (`\label{tab1}`, col. 6; Fig. 5 `\flab{act_noise}`) maximum actuator noise scalings
$1 / \sqrt{\kappa_i^\ast}$ under the $\mathcal{H}_\infty$ design for
$[T, \delta_e, \delta_{lef}]^{\mathrm{T}}$. -/
noncomputable def f16Table1NoiseHInfty : Fin 3 → ℝ :=
  ![402 / 10000, 14 / 10000, 27 / 10000]

/-- **Actuator Cutoff Frequency Ordering (`main.tex`, lines 128–129)**:
In Table 1 and Fig. 3 (`\flab{act_cutoff}`):
1. Thrust ($T$, index `0`) has a strictly lower cutoff frequency than the leading-edge flap
   ($\delta_{lef}$, index `2`), which in turn has a strictly lower cutoff frequency than the
   elevator ($\delta_e$, index `1`), in both the $\mathcal{H}_2$ and $\mathcal{H}_\infty$ designs.
2. For every actuator $i \in \{T, \delta_e, \delta_{lef}\}$, the $\mathcal{H}_2$ cutoff frequency
   is strictly lower than the $\mathcal{H}_\infty$ cutoff frequency (by a factor $> 700$). -/
theorem f16Table1Cutoff_ordering :
    (f16Table1CutoffH2 0 < f16Table1CutoffH2 2 ∧
      f16Table1CutoffH2 2 < f16Table1CutoffH2 1) ∧
    (f16Table1CutoffHInfty 0 < f16Table1CutoffHInfty 2 ∧
      f16Table1CutoffHInfty 2 < f16Table1CutoffHInfty 1) ∧
    (∀ i : Fin 3, 700 * f16Table1CutoffH2 i < f16Table1CutoffHInfty i) := by
  refine ⟨⟨by norm_num [f16Table1CutoffH2], by norm_num [f16Table1CutoffH2]⟩,
    ⟨by norm_num [f16Table1CutoffHInfty], by norm_num [f16Table1CutoffHInfty]⟩, ?_⟩
  intro i
  fin_cases i <;> norm_num [f16Table1CutoffH2, f16Table1CutoffHInfty]

/-- **Actuator Magnitude / DC-Gain Ordering (`main.tex`, lines 130–131)**:
In Table 1 and Fig. 4 (`\flab{act_mag}`):
1. For every actuator $i \in \{T, \delta_e, \delta_{lef}\}$, the $\mathcal{H}_2$ control magnitude
   is strictly higher than the $\mathcal{H}_\infty$ control magnitude (by a factor $> 37$).
2. In both the $\mathcal{H}_2$ and $\mathcal{H}_\infty$ designs, thrust magnitude (index `0`) is
   strictly lower than elevator magnitude (index `1`), which is strictly lower than leading-edge
   flap magnitude (index `2`). -/
theorem f16Table1Gain_ordering :
    (∀ i : Fin 3, 37 * f16Table1GainHInfty i < f16Table1GainH2 i) ∧
    (f16Table1GainH2 0 < f16Table1GainH2 1 ∧
      f16Table1GainH2 1 < f16Table1GainH2 2) ∧
    (f16Table1GainHInfty 0 < f16Table1GainHInfty 1 ∧
      f16Table1GainHInfty 1 < f16Table1GainHInfty 2) := by
  refine ⟨?_, ⟨by norm_num [f16Table1GainH2], by norm_num [f16Table1GainH2]⟩,
    ⟨by norm_num [f16Table1GainHInfty], by norm_num [f16Table1GainHInfty]⟩⟩
  intro i
  fin_cases i <;> norm_num [f16Table1GainH2, f16Table1GainHInfty]

/-- **Actuator Noise Scaling / Precision Ordering (`main.tex`, lines 132–133)**:
In Table 1 and Fig. 5 (`\flab{act_noise}`):
1. For every actuator $i \in \{T, \delta_e, \delta_{lef}\}$, the $\mathcal{H}_\infty$ permissible
   noise scaling $1 / \sqrt{\kappa_i^\ast}$ is strictly lower than the $\mathcal{H}_2$ permissible
   noise scaling (by a factor $> 17$, requiring higher actuator precision in $\mathcal{H}_\infty$).
2. In both the $\mathcal{H}_2$ and $\mathcal{H}_\infty$ designs, the elevator (index `1`) has the
   lowest permissible noise scaling, followed by the leading-edge flap (index `2`), while thrust
   (index `0`) tolerates the largest noise scaling. -/
theorem f16Table1Noise_ordering :
    (∀ i : Fin 3, 17 * f16Table1NoiseHInfty i < f16Table1NoiseH2 i) ∧
    (f16Table1NoiseH2 1 < f16Table1NoiseH2 2 ∧
      f16Table1NoiseH2 2 < f16Table1NoiseH2 0) ∧
    (f16Table1NoiseHInfty 1 < f16Table1NoiseHInfty 2 ∧
      f16Table1NoiseHInfty 2 < f16Table1NoiseHInfty 0) := by
  refine ⟨?_, ⟨by norm_num [f16Table1NoiseH2], by norm_num [f16Table1NoiseH2]⟩,
    ⟨by norm_num [f16Table1NoiseHInfty], by norm_num [f16Table1NoiseHInfty]⟩⟩
  intro i
  fin_cases i <;> norm_num [f16Table1NoiseH2, f16Table1NoiseHInfty]

/-- **Summary Trade-off Between $\mathcal{H}_2$ and $\mathcal{H}_\infty$ Actuator Degradation
(`main.tex`, lines 134–135 and 141)**:
Across all three F-16 longitudinal actuators $i \in \{T, \delta_e, \delta_{lef}\}$, the
$\mathcal{H}_2$ design requires strictly lower cutoff frequency (control rate), strictly higher
control magnitude, and strictly larger permissible noise scaling (less precision) than the
$\mathcal{H}_\infty$ design. -/
theorem f16_h2_vs_hInfty_tradeoff (i : Fin 3) :
    f16Table1CutoffH2 i < f16Table1CutoffHInfty i ∧
      f16Table1GainHInfty i < f16Table1GainH2 i ∧
      f16Table1NoiseHInfty i < f16Table1NoiseH2 i := by
  fin_cases i <;>
    norm_num [f16Table1CutoffH2, f16Table1CutoffHInfty, f16Table1GainH2, f16Table1GainHInfty,
      f16Table1NoiseH2, f16Table1NoiseHInfty]

end Table1Benchmarks

/-! ### 3. Rational Lyapunov Certificate and Non-Vacuity of Theorems 1 & 2 on the F-16 System -/

section FeasibilityCertificates

/-- If `R * M * Rᵀ` is symmetric, has nonnegative diagonal entries, and is strictly row diagonally
dominant for a matrix `R` with right inverse `R_inv` (`R * R_inv = 1`), then `M` is positive
definite. -/
private theorem posDef_of_congruence_isStrictlyRowDiagDominant
    {n : Type*} [Fintype n] [DecidableEq n]
    {M R R_inv : Matrix n n ℝ}
    (hR : R * R_inv = 1)
    (hSymm : (R * M * Rᵀ).IsSymm)
    (hdiag : ∀ i, 0 ≤ (R * M * Rᵀ) i i)
    (hdom : (R * M * Rᵀ).IsStrictlyRowDiagDominant) :
    M.PosDef := by
  have hR' : R_inv * R = 1 := mul_eq_one_comm.mpr hR
  have hHerm : (R * M * Rᵀ).IsHermitian := by
    rwa [isHermitian_iff_isSymm]
  have hPos : (R * M * Rᵀ).PosDef :=
    hHerm.posDef_of_isStrictlyRowDiagDominant (by simpa using hdiag) hdom
  have hinj : Function.Injective R_invᵀ.mulVec := by
    intro x y hxy
    have h1 : Rᵀ *ᵥ (R_invᵀ *ᵥ x) = Rᵀ *ᵥ (R_invᵀ *ᵥ y) := congrArg Rᵀ.mulVec hxy
    rw [mulVec_mulVec, mulVec_mulVec, ← transpose_mul, hR', transpose_one, one_mulVec,
      one_mulVec] at h1
    exact h1
  have hPos' : (R_inv * (R * M * Rᵀ) * R_invᵀ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      hPos.conjTranspose_mul_mul_same hinj
  have hId : R_inv * (R * M * Rᵀ) * R_invᵀ = M := by
    calc R_inv * (R * M * Rᵀ) * R_invᵀ
      _ = (R_inv * R) * M * (R_inv * R)ᵀ := by
        simp only [transpose_mul, Matrix.mul_assoc]
      _ = M := by rw [hR', transpose_one, Matrix.one_mul, Matrix.mul_one]
  rwa [hId] at hPos'

/-- Explicit rational symmetric positive definite Lyapunov matrix
$\boldsymbol{Y}_{\mathrm{F16}} \in \mathbb{S}_{++}^4$ certifying open-loop stability of the F-16
longitudinal plant and joint LMI feasibility of Theorem 1 ($\mathcal{H}_\infty$) and Theorem 2
($\mathcal{H}_2$) at $\gamma = 0.5, W_d = 0.01$. -/
noncomputable def f16LyapunovY : Matrix (Fin 4) (Fin 4) ℝ :=
  !![32095833 / 100, 1341 / 100, -20693023 / 100, 6809685 / 100;
     1341 / 100, 191 / 100, -8963 / 100, -3223 / 100;
     -20693023 / 100, -8963 / 100, 13737786 / 100, -4246903 / 100;
     6809685 / 100, -3223 / 100, -4246903 / 100, 1524511 / 100]

/-- `f16LyapunovY` is symmetric. -/
theorem isSymm_f16LyapunovY : f16LyapunovY.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Lower-triangular rational congruence factor diagonalizing `f16LyapunovY` and
`f16LyapunovY - 4 • (f16Czᵀ * f16Cz)` into strictly row diagonally dominant matrices. -/
private noncomputable def f16CongruenceR : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 20, 0, 0, 0;
     0, 10, 0, 0;
     321 / 500, 10831 / 250, 1, 0;
     -1 / 125, 8161 / 250, 8 / 25, 1]

/-- Exact rational inverse of `f16CongruenceR`. -/
private noncomputable def f16CongruenceRInv : Matrix (Fin 4) (Fin 4) ℝ :=
  !![20, 0, 0, 0;
     0, 1 / 10, 0, 0;
     -321 / 25, -10831 / 2500, 1, 0;
     2668 / 625, -117377 / 62500, -8 / 25, 1]

private theorem f16CongruenceR_mul_inv : f16CongruenceR * f16CongruenceRInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [f16CongruenceR, f16CongruenceRInv, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit transpose of `f16CongruenceR` for `norm_num` evaluation. -/
private noncomputable def f16CongruenceRT : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 20, 0, 321 / 500, -1 / 125;
     0, 10, 10831 / 250, 8161 / 250;
     0, 0, 1, 8 / 25;
     0, 0, 0, 1]

private theorem f16CongruenceR_transpose : f16CongruenceRᵀ = f16CongruenceRT := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Diagonal scaling matrix `diag(1, 10, 1, 1)` making the F-16 open-loop Lyapunov derivative and
both closed-loop Schur complement blocks strictly row diagonally dominant. -/
private noncomputable def f16DiagScale : Matrix (Fin 4) (Fin 4) ℝ :=
  diagonal ![1, 10, 1, 1]

/-- Exact inverse `diag(1, 1/10, 1, 1)` of `f16DiagScale`. -/
private noncomputable def f16DiagScaleInv : Matrix (Fin 4) (Fin 4) ℝ :=
  diagonal ![1, 1 / 10, 1, 1]

private theorem f16DiagScale_mul_inv : f16DiagScale * f16DiagScaleInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [f16DiagScale, f16DiagScaleInv, Matrix.mul_apply, Fin.sum_univ_four]

/-- `f16LyapunovY` is strictly positive definite ($\boldsymbol{Y}_{\mathrm{F16}} > 0$). -/
theorem posDef_f16LyapunovY : f16LyapunovY.PosDef := by
  refine posDef_of_congruence_isStrictlyRowDiagDominant f16CongruenceR_mul_inv ?_ ?_ ?_
  · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, isSymm_f16LyapunovY.eq,
      Matrix.mul_assoc]
  · intro i
    rw [f16CongruenceR_transpose]
    fin_cases i <;>
      norm_num [f16CongruenceR, f16CongruenceRT, f16LyapunovY, Matrix.mul_apply,
        Fin.sum_univ_four]
  · intro i
    rw [f16CongruenceR_transpose]
    fin_cases i <;>
      norm_num [Matrix.offDiagRowSum_def, Fin.sum_univ_four, f16CongruenceR, f16CongruenceRT,
        f16LyapunovY, Matrix.mul_apply]

private theorem f16Cz_transpose_mul_self :
    f16Czᵀ * f16Cz =
      !![328329 / 2500, 0, -328329 / 2500, 0;
         0, 1 / 100, 0, 0;
         -328329 / 2500, 0, 328329 / 2500, 0;
         0, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [f16Cz_eq, Matrix.mul_apply, Fin.sum_univ_two]

private theorem f16_neg_lyapunov_deriv_eq :
    -(f16LyapunovY * f16A + f16Aᵀ * f16LyapunovY) =
      !![431398359 / 500000, 54743 / 500000, -262463421 / 1000000, 7081 / 200000;
         54743 / 500000, 60121 / 500000, 446371 / 1000000, 12391 / 1000000;
         -262463421 / 1000000, 446371 / 1000000, 430980501 / 500000, 91299 / 1000000;
         7081 / 200000, 12391 / 1000000, 91299 / 1000000, 149998251 / 250000] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [f16LyapunovY, f16A, Matrix.mul_apply, Fin.sum_univ_four]

private theorem f16LyapunovY_mul_f16Bd_eq :
    f16LyapunovY * f16Bd =
      !![1341 / 100;
         191 / 100;
         -8963 / 100;
         -3223 / 100] := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals norm_num [f16LyapunovY, f16Bd, Matrix.mul_apply, Fin.sum_univ_four]

private theorem f16LyapunovY_mul_f16Bu_eq :
    f16LyapunovY * f16Bu =
      !![1341 / 62500, -30021823817 / 1000000, -108614501 / 25000;
         191 / 62500, 14891297 / 1000000, 551963 / 250000;
         -8963 / 62500, 4673306817 / 250000, 337924121 / 125000;
         -3223 / 62500, -1346982223 / 200000, -48754899 / 50000] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [f16LyapunovY, f16Bu, Matrix.mul_apply, Fin.sum_univ_four]

private theorem f16_input_quad_eq :
    (f16LyapunovY * f16Bd) * (f16Wd ^ 2) * (f16LyapunovY * f16Bd)ᵀ +
        (f16LyapunovY * f16Bu) *
          diagonal (fun _ : Fin 3 ↦ (1 / 10000000000 : ℝ)) *
          (f16LyapunovY * f16Bu)ᵀ =
      !![44000535240936608441 / 400000000000000000000,
         25156443915394474807 / 10000000000000000000000,
         -443722045685790590681 / 2500000000000000000000,
         -225773593862469097853 / 10000000000000000000000;
         25156443915394474807 / 10000000000000000000000,
         3648326625346135249 / 10000000000000000000000,
         -42727241227432695879 / 2500000000000000000000,
         -61661744433864996923 / 10000000000000000000000;
         -443722045685790590681 / 2500000000000000000000,
         -42727241227432695879 / 2500000000000000000000,
         524392623703318527957 / 625000000000000000000,
         690060400720669493821 / 2500000000000000000000;
         -225773593862469097853 / 10000000000000000000000,
         -61661744433864996923 / 10000000000000000000000,
         690060400720669493821 / 2500000000000000000000,
         1085082743800209882249 / 10000000000000000000000] := by
  rw [f16LyapunovY_mul_f16Bd_eq, f16LyapunovY_mul_f16Bu_eq]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, diagonal_apply, sq,
    Fin.sum_univ_three, Fin.sum_univ_one]
  fin_cases i <;> fin_cases j <;>
    norm_num [f16Wd]

/-- `f16LyapunovY - 4 • (f16Czᵀ * f16Cz)` is strictly positive definite, certifying the
$\mathcal{H}_2$ output covariance LMI $\begin{bmatrix} \boldsymbol{Q}_1 & \boldsymbol{M}_{21} \\
\boldsymbol{M}_{21}^{\mathrm{T}} & \boldsymbol{X} \end{bmatrix} \ge 0$ with
$\boldsymbol{Q}_1 = \frac{1}{4}\boldsymbol{I}_2$ ($\mathrm{tr}[\boldsymbol{Q}_1] = 0.5$). -/
theorem posDef_f16LyapunovY_sub_four_Cz :
    (f16LyapunovY - (4 : ℝ) • (f16Czᵀ * f16Cz)).PosDef := by
  have hSymmBase : (f16LyapunovY - (4 : ℝ) • (f16Czᵀ * f16Cz)).IsSymm := by
    rw [IsSymm, transpose_sub, isSymm_f16LyapunovY.eq, transpose_smul, transpose_mul,
      transpose_transpose]
  refine posDef_of_congruence_isStrictlyRowDiagDominant f16CongruenceR_mul_inv ?_ ?_ ?_
  · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hSymmBase.eq,
      Matrix.mul_assoc]
  · intro i
    rw [f16Cz_transpose_mul_self, f16CongruenceR_transpose]
    fin_cases i <;>
      norm_num [f16CongruenceR, f16CongruenceRT, f16LyapunovY, Matrix.mul_apply,
        Fin.sum_univ_four]
  · intro i
    rw [f16Cz_transpose_mul_self, f16CongruenceR_transpose]
    fin_cases i <;>
      norm_num [Matrix.offDiagRowSum_def, Fin.sum_univ_four, f16CongruenceR, f16CongruenceRT,
        f16LyapunovY, Matrix.mul_apply]

/-- **Open-Loop Lyapunov Stability of the F-16 Longitudinal Plant (`main.tex`, Section IV-A and
line 139)**:
The F-16 longitudinal state matrix `f16A` satisfies $\boldsymbol{Y}_{\mathrm{F16}} > 0$ and
$-(\boldsymbol{Y}_{\mathrm{F16}}\boldsymbol{A} +
  \boldsymbol{A}^{\mathrm{T}}\boldsymbol{Y}_{\mathrm{F16}}) > 0$. -/
theorem f16_openLoop_lyapunov_stable :
    f16LyapunovY.PosDef ∧ (-(f16LyapunovY * f16A + f16Aᵀ * f16LyapunovY)).PosDef := by
  refine ⟨posDef_f16LyapunovY, ?_⟩
  have hSymmBase : (-(f16LyapunovY * f16A + f16Aᵀ * f16LyapunovY)).IsSymm := by
    rw [IsSymm, transpose_neg, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
      isSymm_f16LyapunovY.eq, add_comm]
  refine posDef_of_congruence_isStrictlyRowDiagDominant f16DiagScale_mul_inv ?_ ?_ ?_
  · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hSymmBase.eq,
      Matrix.mul_assoc]
  · intro i
    rw [f16_neg_lyapunov_deriv_eq, show f16DiagScaleᵀ = f16DiagScale from diagonal_transpose _]
    fin_cases i <;>
      norm_num [f16DiagScale, Matrix.mul_apply, Fin.sum_univ_four]
  · intro i
    rw [f16_neg_lyapunov_deriv_eq, show f16DiagScaleᵀ = f16DiagScale from diagonal_transpose _]
    fin_cases i <;>
      norm_num [Matrix.offDiagRowSum_def, Fin.sum_univ_four, f16DiagScale, Matrix.mul_apply]

/-- Certificate actuator noise precision parameter $\kappa_{a,i} = 10^{10}$ for the F-16 feasibility
witnesses. -/
noncomputable def f16KappaCert : Fin 3 → ℝ :=
  fun _ ↦ 10000000000

/-- Every entry of `f16KappaCert` is strictly positive. -/
theorem f16KappaCert_pos (i : Fin 3) : 0 < f16KappaCert i := by
  norm_num [f16KappaCert]

/-- `f16Wd` is symmetric. -/
theorem isSymm_f16Wd : f16Wd.IsSymm := by
  ext i j
  fin_cases i; fin_cases j; rfl

/-- The Theorem 1 ($\mathcal{H}_\infty$) plant Schur complement block for the F-16 system at
$\gamma = 0.5, W_d = 0.01, \kappa_{a,i} = 10^{10}$ is strictly positive definite. -/
theorem posDef_f16_hInftyPlantSchurBlock :
    (hInftyPlantSchurBlock f16System f16LyapunovY f16Wd f16KappaCert f16Gamma).PosDef := by
  have hkap_inv :
      (diagonal f16KappaCert)⁻¹ = diagonal fun _ : Fin 3 ↦ (1 / 10000000000 : ℝ) := by
    rw [inv_diagonal_of_ne_zero (fun i ↦ (f16KappaCert_pos i).ne')]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [f16KappaCert]
  have hBlock :
      hInftyPlantSchurBlock f16System f16LyapunovY f16Wd f16KappaCert f16Gamma =
        -(f16LyapunovY * f16A + f16Aᵀ * f16LyapunovY) -
          f16Gamma⁻¹ •
            ((f16LyapunovY * f16Bd) * (f16Wd ^ 2) * (f16LyapunovY * f16Bd)ᵀ +
              (f16LyapunovY * f16Bu) *
                diagonal (fun _ : Fin 3 ↦ (1 / 10000000000 : ℝ)) *
                (f16LyapunovY * f16Bu)ᵀ) -
          f16Gamma⁻¹ • (f16Czᵀ * f16Cz) := by
    rw [hInftyPlantSchurBlock_def, hkap_inv]
    rfl
  have hSymmBase :
      (hInftyPlantSchurBlock f16System f16LyapunovY f16Wd f16KappaCert f16Gamma).IsSymm := by
    rw [IsSymm, hBlock, f16_neg_lyapunov_deriv_eq, f16_input_quad_eq, f16Cz_transpose_mul_self]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [f16Gamma]
  refine posDef_of_congruence_isStrictlyRowDiagDominant f16DiagScale_mul_inv ?_ ?_ ?_
  · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hSymmBase.eq,
      Matrix.mul_assoc]
  · intro i
    rw [hBlock, f16_neg_lyapunov_deriv_eq, f16_input_quad_eq, f16Cz_transpose_mul_self,
      show f16DiagScaleᵀ = f16DiagScale from diagonal_transpose _]
    fin_cases i <;>
      norm_num [f16DiagScale, f16Gamma, Matrix.mul_apply, Fin.sum_univ_four]
  · intro i
    rw [hBlock, f16_neg_lyapunov_deriv_eq, f16_input_quad_eq, f16Cz_transpose_mul_self,
      show f16DiagScaleᵀ = f16DiagScale from diagonal_transpose _]
    fin_cases i <;>
      norm_num [Matrix.offDiagRowSum_def, f16DiagScale, f16Gamma, Matrix.mul_apply,
        Fin.sum_univ_four]

/-- The Theorem 2 ($\mathcal{H}_2$) plant Schur complement block for the F-16 system at
$W_d = 0.01, \kappa_{a,i} = 10^{10}$ is strictly positive definite. -/
theorem posDef_f16_h2PlantSchurBlock :
    (h2PlantSchurBlock f16System f16LyapunovY f16Wd f16KappaCert).PosDef := by
  have hkap_inv :
      (diagonal f16KappaCert)⁻¹ = diagonal fun _ : Fin 3 ↦ (1 / 10000000000 : ℝ) := by
    rw [inv_diagonal_of_ne_zero (fun i ↦ (f16KappaCert_pos i).ne')]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [f16KappaCert]
  have hBlock :
      h2PlantSchurBlock f16System f16LyapunovY f16Wd f16KappaCert =
        -(f16LyapunovY * f16A + f16Aᵀ * f16LyapunovY) -
          ((f16LyapunovY * f16Bd) * (f16Wd ^ 2) * (f16LyapunovY * f16Bd)ᵀ +
            (f16LyapunovY * f16Bu) *
              diagonal (fun _ : Fin 3 ↦ (1 / 10000000000 : ℝ)) *
              (f16LyapunovY * f16Bu)ᵀ) := by
    rw [h2PlantSchurBlock_def, hkap_inv]
    rfl
  have hSymmBase :
      (h2PlantSchurBlock f16System f16LyapunovY f16Wd f16KappaCert).IsSymm := by
    rw [IsSymm, hBlock, f16_neg_lyapunov_deriv_eq, f16_input_quad_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  refine posDef_of_congruence_isStrictlyRowDiagDominant f16DiagScale_mul_inv ?_ ?_ ?_
  · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hSymmBase.eq,
      Matrix.mul_assoc]
  · intro i
    rw [hBlock, f16_neg_lyapunov_deriv_eq, f16_input_quad_eq,
      show f16DiagScaleᵀ = f16DiagScale from diagonal_transpose _]
    fin_cases i <;>
      norm_num [f16DiagScale, Matrix.mul_apply, Fin.sum_univ_four]
  · intro i
    rw [hBlock, f16_neg_lyapunov_deriv_eq, f16_input_quad_eq,
      show f16DiagScaleᵀ = f16DiagScale from diagonal_transpose _]
    fin_cases i <;>
      norm_num [Matrix.offDiagRowSum_def, f16DiagScale, Matrix.mul_apply, Fin.sum_univ_four]

/-- The passive feedback auxiliary gain matrix
$\boldsymbol{V}_{\mathrm{F16}} = -\boldsymbol{B}_u^{\mathrm{T}}\boldsymbol{Y}_{\mathrm{F16}}$ on the
F-16 longitudinal system is nonzero (`V 0 0 = -1341 / 62500 ≠ 0`). -/
theorem passiveFeedbackV_f16_ne_zero :
    passiveFeedbackV f16System f16LyapunovY ≠ 0 := by
  intro h
  have h00 : passiveFeedbackV f16System f16LyapunovY 0 0 = 0 := by
    rw [h]
    rfl
  revert h00
  rw [passiveFeedbackV_def]
  norm_num [f16System, f16Bu, f16LyapunovY, Matrix.mul_apply, Fin.sum_univ_four]

/-- Strict positive definiteness of the Theorem 1 ($\mathcal{H}_\infty$) LMI on the F-16 system
under the passive feedback certificate `V = passiveFeedbackV f16System f16LyapunovY` and
$\omega_c = \boldsymbol{\omega}_{c,\infty}^\ast$. -/
theorem f16_posDef_neg_hInftyLMIMat :
    let ω_c : Fin 3 → ℝ := f16Table1CutoffHInfty
    let V : Matrix (Fin 3) (Fin 4) ℝ := passiveFeedbackV f16System f16LyapunovY
    (-hInftyLMIMat f16System f16LyapunovY ω_c V f16Wd f16KappaCert f16Gamma).PosDef := by
  intro ω_c V
  have hω : ∀ i, 0 < ω_c i := by
    intro i
    fin_cases i <;> norm_num [ω_c, f16Table1CutoffHInfty]
  rw [posDef_neg_hInftyLMIMat_iff_schur f16System f16LyapunovY ω_c V
    posDef_f16Wd_sq f16KappaCert_pos f16Gamma_pos]
  dsimp [V]
  rw [hInftySchurComplement_passiveFeedbackV f16System isSymm_f16LyapunovY ω_c f16Wd
    f16KappaCert f16Gamma]
  exact posDef_fromBlocks_smul_diagonal posDef_f16_hInftyPlantSchurBlock (by norm_num) hω

/-- Strict positive definiteness of the Theorem 2 ($\mathcal{H}_2$) Lyapunov LMI on the F-16 system
under the passive feedback certificate `V = passiveFeedbackV f16System f16LyapunovY` and
$\omega_c = \boldsymbol{\omega}_{c,2}^\ast$. -/
theorem f16_posDef_neg_h2LyapunovLMIMat :
    let ω_c : Fin 3 → ℝ := f16Table1CutoffH2
    let V : Matrix (Fin 3) (Fin 4) ℝ := passiveFeedbackV f16System f16LyapunovY
    (-h2LyapunovLMIMat f16System f16LyapunovY ω_c V f16Wd f16KappaCert).PosDef := by
  intro ω_c V
  have hω : ∀ i, 0 < ω_c i := by
    intro i
    fin_cases i <;> norm_num [ω_c, f16Table1CutoffH2]
  rw [posDef_neg_h2LyapunovLMIMat_iff_schur f16System f16LyapunovY ω_c V
    posDef_f16Wd_sq f16KappaCert_pos]
  dsimp [V]
  rw [h2SchurComplement_passiveFeedbackV f16System isSymm_f16LyapunovY ω_c f16Wd f16KappaCert]
  exact posDef_fromBlocks_smul_diagonal posDef_f16_h2PlantSchurBlock (by norm_num) hω

/-- **Intended-Domain Non-Vacuity of Theorem 1 ($\mathcal{H}_\infty$ Formulation) on the F-16
Longitudinal System**:
There exist strictly positive actuator degradation parameters $(\boldsymbol{\kappa}_a,
\boldsymbol{\omega}_c, \gamma_{\boldsymbol{x}_F})$, auxiliary gain $\boldsymbol{V}$, positive
definite Lyapunov block $\boldsymbol{Y} > 0$, and slack matrix $\boldsymbol{Q} \ge 0$ on the F-16
system `f16System` at $\gamma = 0.5, W_d = 0.01$ satisfying `IsHInftyFeasible` with strict
LMI feasibility and a nonzero recovered full-state feedback controller gain $\boldsymbol{K} =
\mathrm{diag}(\boldsymbol{\omega}_c)^{-1}\boldsymbol{V} \neq \boldsymbol{0}$. -/
theorem f16_exists_isHInftyFeasible :
    ∃ (κ_a ω_c : Fin 3 → ℝ) (γ_xF : ℝ) (V : Matrix (Fin 3) (Fin 4) ℝ)
      (Y Q : Matrix (Fin 4) (Fin 4) ℝ),
      IsHInftyFeasible f16System f16Wd f16Gamma κ_a ω_c γ_xF V Y Q ∧
      (-hInftyLMIMat f16System Y ω_c V f16Wd κ_a f16Gamma).PosDef ∧
      (∀ i, 0 < κ_a i) ∧
      (∀ i, 0 < ω_c i) ∧
      Y.PosDef ∧
      recoverGainMatrix ω_c V ≠ 0 := by
  let ω_c : Fin 3 → ℝ := f16Table1CutoffHInfty
  let V : Matrix (Fin 3) (Fin 4) ℝ := passiveFeedbackV f16System f16LyapunovY
  let Q : Matrix (Fin 4) (Fin 4) ℝ := Vᵀ * V
  let γ_xF : ℝ := Q.trace + 1
  have hω : ∀ i, 0 < ω_c i := by
    intro i
    fin_cases i <;> norm_num [ω_c, f16Table1CutoffHInfty]
  have hVV : Q.PosSemidef := by
    simpa [Q, conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self V
  have hγ_xF : 0 < γ_xF := by
    have htr : 0 ≤ Q.trace := hVV.trace_nonneg
    linarith [show γ_xF = Q.trace + 1 from rfl]
  have hBRL_pos :
      (-hInftyLMIMat f16System f16LyapunovY ω_c V f16Wd f16KappaCert f16Gamma).PosDef :=
    f16_posDef_neg_hInftyLMIMat
  have hGain : (actuatorGainLMIMat Q V).PosSemidef := by
    rw [posSemidef_actuatorGainLMIMat_iff]
  have htr_le : Q.trace ≤ γ_xF := by
    linarith [show γ_xF = Q.trace + 1 from rfl]
  refine ⟨f16KappaCert, ω_c, γ_xF, V, f16LyapunovY, Q,
    ⟨hBRL_pos.posSemidef, hGain, htr_le, fun i ↦ (f16KappaCert_pos i).le, fun i ↦ (hω i).le,
      hγ_xF.le, posDef_f16LyapunovY.posSemidef, hVV⟩,
    hBRL_pos, f16KappaCert_pos, hω, posDef_f16LyapunovY, ?_⟩
  intro hK
  have hV : auxGainMatrix ω_c (recoverGainMatrix ω_c V) = V :=
    auxGainMatrix_recoverGainMatrix (fun i ↦ (hω i).ne') V
  rw [hK, auxGainMatrix_def, Matrix.mul_zero] at hV
  exact passiveFeedbackV_f16_ne_zero hV.symm

section
open scoped Matrix.Norms.L2Operator

/-- **Closed-Loop $\mathcal{H}_\infty$ Performance Guarantee on the F-16 Longitudinal System**:
Applying Theorem 1 (`hInfty_performance_guarantee` and `hInfty_strict_performance_guarantee`) to
the F-16 certificate yields a positive definite closed-loop Lyapunov matrix
$\boldsymbol{X} = \mathrm{diag}(\boldsymbol{Y}_{\mathrm{F16}}, \boldsymbol{I}_3) > 0$, a nonzero
recovered controller gain $\boldsymbol{K} \neq \boldsymbol{0}$, closed-loop Hurwitz stability, the
Bounded Real Lemma LMI, the time-domain quadratic dissipation inequality, and the strict
closed-loop $\mathcal{H}_\infty$ norm bound $\|\boldsymbol{G}\|_{\mathcal{H}_\infty} < 0.5$. -/
theorem f16_hInfty_closedLoop_guarantee :
    ∃ (κ_a ω_c : Fin 3 → ℝ) (K : Matrix (Fin 3) (Fin 4) ℝ)
      (X : Matrix (Fin 4 ⊕ Fin 3) (Fin 4 ⊕ Fin 3) ℝ),
      K ≠ 0 ∧
      (∀ i, 0 < κ_a i) ∧
      (∀ i, 0 < ω_c i) ∧
      X.PosDef ∧
      (closedLoopA f16System ω_c (auxGainMatrix ω_c K)).IsHurwitzStable ∧
      (-brlMatrix f16System X ω_c K f16Wd (actuatorNoiseWeight κ_a) f16Gamma).PosSemidef ∧
      RobustControl.hInftyNorm
        (closedLoopFreqResponse f16System ω_c (auxGainMatrix ω_c K) f16Wd
          (actuatorNoiseWeight κ_a)) < f16Gamma ∧
      ∀ (ξ : (Fin 4 ⊕ Fin 3) → ℝ) (w_bar : (Fin 1 ⊕ Fin 3) → ℝ),
        (closedLoopC f16System *ᵥ ξ) ⬝ᵥ (closedLoopC f16System *ᵥ ξ) +
          2 * f16Gamma *
            (ξ ⬝ᵥ (X *ᵥ (closedLoopA f16System ω_c (auxGainMatrix ω_c K) *ᵥ ξ +
              weightedClosedLoopB f16System f16Wd (actuatorNoiseWeight κ_a) *ᵥ w_bar))) ≤
          f16Gamma ^ 2 * (w_bar ⬝ᵥ w_bar) := by
  rcases f16_exists_isHInftyFeasible with
    ⟨κ_a, ω_c, γ_xF, V, Y, Q, hFeas, hLMI_pos, hκ_pos, hω_pos, hY_pos, hK_ne⟩
  have hGuar :=
    hInfty_performance_guarantee f16System isSymm_f16Wd isUnit_f16Wd f16Gamma_pos hFeas hω_pos
      hκ_pos
  have hStrict :=
    hInfty_strict_performance_guarantee f16System isSymm_f16Wd isUnit_f16Wd f16Gamma_pos hFeas
      hY_pos hLMI_pos hω_pos hκ_pos
  exact ⟨κ_a, ω_c, recoverGainMatrix ω_c V, structuredLyapunov Y, hK_ne, hκ_pos, hω_pos,
    posDef_structuredLyapunov_iff.mpr hY_pos, hStrict.2.2.1, hGuar.2.1, hStrict.2.2.2.2.1,
    hGuar.2.2.2.2.1⟩

end

/-- **Intended-Domain Non-Vacuity of Theorem 2 ($\mathcal{H}_2$ Formulation) on the F-16
Longitudinal System**:
There exist strictly positive actuator degradation parameters $(\boldsymbol{\kappa}_a,
\boldsymbol{\omega}_c, \gamma_{\boldsymbol{x}_F})$, auxiliary gain $\boldsymbol{V}$, positive
definite Lyapunov block $\boldsymbol{Y} > 0$, positive definite output covariance bound
$\boldsymbol{Q}_1 = \frac{1}{4}\boldsymbol{I}_2$ ($\mathrm{tr}[\boldsymbol{Q}_1] = 0.5 = \gamma$),
and actuator slack matrix $\boldsymbol{Q}_2 \ge 0$ on the F-16 system `f16System` at
$\gamma = 0.5, W_d = 0.01$ satisfying `IsH2Feasible` with strict Lyapunov LMI feasibility and a
nonzero recovered full-state feedback controller gain $\boldsymbol{K} =
\mathrm{diag}(\boldsymbol{\omega}_c)^{-1}\boldsymbol{V} \neq \boldsymbol{0}$. -/
theorem f16_exists_isH2Feasible :
    ∃ (κ_a ω_c : Fin 3 → ℝ) (γ_xF : ℝ) (V : Matrix (Fin 3) (Fin 4) ℝ)
      (Y : Matrix (Fin 4) (Fin 4) ℝ) (Q₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (Q₂ : Matrix (Fin 4) (Fin 4) ℝ),
      IsH2Feasible f16System f16Wd f16Gamma κ_a ω_c γ_xF V Y Q₁ Q₂ ∧
      (-h2LyapunovLMIMat f16System Y ω_c V f16Wd κ_a).PosDef ∧
      (∀ i, 0 < κ_a i) ∧
      (∀ i, 0 < ω_c i) ∧
      Y.PosDef ∧
      recoverGainMatrix ω_c V ≠ 0 := by
  let ω_c : Fin 3 → ℝ := f16Table1CutoffH2
  let V : Matrix (Fin 3) (Fin 4) ℝ := passiveFeedbackV f16System f16LyapunovY
  let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1
  let Q₂ : Matrix (Fin 4) (Fin 4) ℝ := Vᵀ * V
  let γ_xF : ℝ := Q₂.trace + 1
  have hω : ∀ i, 0 < ω_c i := by
    intro i
    fin_cases i <;> norm_num [ω_c, f16Table1CutoffH2]
  have hVV : Q₂.PosSemidef := by
    simpa [Q₂, conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self V
  have hγ_xF : 0 < γ_xF := by
    have htr : 0 ≤ Q₂.trace := hVV.trace_nonneg
    linarith [show γ_xF = Q₂.trace + 1 from rfl]
  have hQ₁_pos : Q₁.PosDef := by
    have hQ₁_diag : Q₁ = diagonal fun _ : Fin 2 ↦ (1 / 4 : ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Q₁]
    rw [hQ₁_diag]
    exact PosDef.diagonal fun _ ↦ by norm_num
  have hLyap_pos :
      (-h2LyapunovLMIMat f16System f16LyapunovY ω_c V f16Wd f16KappaCert).PosDef :=
    f16_posDef_neg_h2LyapunovLMIMat
  have hOut : (h2OutputLMIMat f16System f16LyapunovY Q₁).PosSemidef := by
    rw [posSemidef_h2OutputLMIMat_iff_of_posDef_Q f16System f16LyapunovY hQ₁_pos]
    have hQ₁_inv : Q₁⁻¹ = (4 : ℝ) • 1 := by
      have h1 : Q₁ * ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [Q₁, Matrix.mul_apply, Fin.sum_univ_two]
      exact inv_eq_right_inv h1
    have hEq :
        f16LyapunovY - f16System.C_zᵀ * Q₁⁻¹ * f16System.C_z =
          f16LyapunovY - (4 : ℝ) • (f16Czᵀ * f16Cz) := by
      rw [hQ₁_inv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      rfl
    rw [hEq]
    exact posDef_f16LyapunovY_sub_four_Cz.posSemidef
  have htrQ₁ : Q₁.trace ≤ f16Gamma := by
    norm_num [Q₁, f16Gamma, Matrix.trace, Fin.sum_univ_two]
  have hGain : (actuatorGainLMIMat Q₂ V).PosSemidef := by
    rw [posSemidef_actuatorGainLMIMat_iff]
  have htrQ₂ : Q₂.trace ≤ γ_xF := by
    linarith [show γ_xF = Q₂.trace + 1 from rfl]
  refine ⟨f16KappaCert, ω_c, γ_xF, V, f16LyapunovY, Q₁, Q₂,
    ⟨hLyap_pos.posSemidef, hOut, hGain, htrQ₁, htrQ₂, fun i ↦ (f16KappaCert_pos i).le,
      fun i ↦ (hω i).le, hγ_xF.le, posDef_f16LyapunovY.posSemidef, hQ₁_pos.posSemidef, hVV⟩,
    hLyap_pos, f16KappaCert_pos, hω, posDef_f16LyapunovY, ?_⟩
  intro hK
  have hV : auxGainMatrix ω_c (recoverGainMatrix ω_c V) = V :=
    auxGainMatrix_recoverGainMatrix (fun i ↦ (hω i).ne') V
  rw [hK, auxGainMatrix_def, Matrix.mul_zero] at hV
  exact passiveFeedbackV_f16_ne_zero hV.symm

/-- **Closed-Loop $\mathcal{H}_2$ Performance Guarantee on the F-16 Longitudinal System**:
Applying Theorem 2 (`h2_performance_guarantee` and `h2_strict_performance_guarantee`) to the F-16
certificate yields a positive definite closed-loop Lyapunov matrix
$\boldsymbol{X} = \mathrm{diag}(\boldsymbol{Y}_{\mathrm{F16}}, \boldsymbol{I}_3) > 0$, a nonzero
recovered controller gain $\boldsymbol{K} \neq \boldsymbol{0}$, closed-loop Hurwitz stability, and
the closed-loop $\mathcal{H}_2$ controllability Gramian, squared $\mathcal{H}_2$ norm
$\|\boldsymbol{G}\|_2^2 \le 0.5$, and output covariance trace bounds at $\gamma = 0.5$. -/
theorem f16_h2_closedLoop_guarantee :
    ∃ (κ_a ω_c : Fin 3 → ℝ) (K : Matrix (Fin 3) (Fin 4) ℝ)
      (X : Matrix (Fin 4 ⊕ Fin 3) (Fin 4 ⊕ Fin 3) ℝ)
      (Q₁ : Matrix (Fin 2) (Fin 2) ℝ),
      K ≠ 0 ∧
      (∀ i, 0 < κ_a i) ∧
      (∀ i, 0 < ω_c i) ∧
      X.PosDef ∧
      (closedLoopA f16System ω_c (auxGainMatrix ω_c K)).IsHurwitzStable ∧
      (-(closedLoopA f16System ω_c (auxGainMatrix ω_c K) * X⁻¹ +
        X⁻¹ * (closedLoopA f16System ω_c (auxGainMatrix ω_c K))ᵀ +
        weightedClosedLoopB f16System f16Wd (actuatorNoiseWeight κ_a) *
          (weightedClosedLoopB f16System f16Wd (actuatorNoiseWeight κ_a))ᵀ)).PosSemidef ∧
      Q₁.PosSemidef ∧
      Q₁.trace ≤ f16Gamma ∧
      closedLoopC f16System * X⁻¹ * (closedLoopC f16System)ᵀ ≤ Q₁ ∧
      (closedLoopC f16System * X⁻¹ * (closedLoopC f16System)ᵀ).trace ≤ f16Gamma ∧
      Matrix.h2NormSq
        (closedLoopA f16System ω_c (auxGainMatrix ω_c K))
        (weightedClosedLoopB f16System f16Wd (actuatorNoiseWeight κ_a))
        (closedLoopC f16System) ≤ f16Gamma := by
  rcases f16_exists_isH2Feasible with
    ⟨κ_a, ω_c, γ_xF, V, Y, Q₁, Q₂, hFeas, hLMI_pos, hκ_pos, hω_pos, hY_pos, hK_ne⟩
  have hGuar :=
    h2_performance_guarantee f16System isSymm_f16Wd posDef_f16Wd_sq hFeas hY_pos hω_pos hκ_pos
  have hStrict :=
    h2_strict_performance_guarantee f16System isSymm_f16Wd posDef_f16Wd_sq hFeas hY_pos hLMI_pos
      hω_pos hκ_pos
  exact ⟨κ_a, ω_c, recoverGainMatrix ω_c V, structuredLyapunov Y, Q₁, hK_ne, hκ_pos, hω_pos,
    hGuar.1, hStrict.2.1, hGuar.2.2.1, hFeas.Q₁_posSemidef, hFeas.trace_Q₁_le, hGuar.2.2.2.1,
    hGuar.2.2.2.2.1, hStrict.2.2.2.1⟩

/-- **Concrete F-16 Counterexample to the Un-Negated Display in Theorem 1 (`technical_results.tex`,
lines 15–19)**:
For the F-16 longitudinal system `f16System` at $\gamma = 0.5$, the un-negated matrix
`hInftyLMIMatUnnegated` printed in lines 15–19 of `technical_results.tex` is never negative
semidefinite for any $(\boldsymbol{Y}, \boldsymbol{\omega}_c, \boldsymbol{V}, \boldsymbol{W}_d,
\boldsymbol{\kappa}_a)$. -/
theorem f16_not_negSemidef_hInftyLMIMatUnnegated
    (Y : Matrix (Fin 4) (Fin 4) ℝ) (ω_c : Fin 3 → ℝ)
    (V : Matrix (Fin 3) (Fin 4) ℝ) (W_d : Matrix (Fin 1) (Fin 1) ℝ) (κ_a : Fin 3 → ℝ) :
    ¬ (-hInftyLMIMatUnnegated f16System Y ω_c V W_d κ_a f16Gamma).PosSemidef :=
  not_negSemidef_hInftyLMIMatUnnegated_of_pos f16System Y ω_c V W_d κ_a f16Gamma_pos

end FeasibilityCertificates

end Papers.arxiv_2403_01333
