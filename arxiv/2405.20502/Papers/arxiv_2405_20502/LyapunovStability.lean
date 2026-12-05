module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Haocheng Chang, Jun Liu,
   "Reach-Avoid Control Synthesis for a Quadrotor UAV with Formal Safety Guarantees",
   arXiv:2405.20502 (v1), https://arxiv.org/abs/2405.20502. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20502.ErrorDynamics
public import Papers.arxiv_2405_20502.DifferentialInequalities

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Lyapunov Stability, Local Exponential Decay, and Uniform Tracking Bounds

This module formalizes Section VI (Theorem 11) of Mohamed Serry, Haocheng Chang, and Jun Liu,
*"Reach-Avoid Control Synthesis for a Quadrotor UAV with Formal Safety Guarantees"*,
arXiv:2405.20502v1, under standard Lean axioms.

## Main declarations

- **Lyapunov block matrices and parameter admissibility**: `lyapMatM1`, `lyapMatW1`, `lyapMatM21`,
  `lyapMatM22`, `lyapMatW2`, `validLyapC1`, `validLyapC2`, `exists_validLyapC1`,
  `exists_validLyapC2`, `posDef_lyapMatM1`, `posDef_lyapMatW1`, `posDef_lyapMatM21`,
  `posDef_lyapMatM22`, `posDef_lyapMatW2`.
- **Lyapunov functions, decay constants, bounding functions, and stability**: `transErrorVec`,
  `rotErrorVec`, `lyapV1`, `lyapV2`, `lyapV`, `lyapBeta`, `lyapAlpha0`, `lyapAlpha1`,
  `lyapAlpha2`, `lyapBoundL1`, `lyapBoundL2`, `lyapBoundL`, `configError_le_of_closedLoop`,
  `lyapunov_stability`.

## Source correspondence

- Section VI (lines 540–736): Theorem 11 `\label{thm:LyapunovStability}`, Lyapunov matrices
  `\label{eq:M1}`–`\label{eq:W2}`, coupling bounds `\label{eq:Boundc1}`–`\label{eq:Boundc2}`,
  Lyapunov functions `\label{eq:V1}`–`\label{eq:V}`, bounding functions `\label{eq:L}`–
  `\label{eq:L2}`, and constants `\label{eq:beta}`–`\label{eq:alpha2}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_20502

open Matrix Set MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

public section

/-! ### 1. Lyapunov Matrices, Admissible Coupling Constants, and Positive Definiteness -/

/-- Translational Lyapunov matrix
$M_1 = \frac{1}{2}\begin{pmatrix} k_p I_3 & c_1 I_3 \\ c_1 I_3 & m I_3 \end{pmatrix}$. -/
noncomputable def lyapMatM1 (m kp c1 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (1 / 2 : ℝ) • blockMat6 (kp • 1) (c1 • 1) (c1 • 1) (m • 1)

theorem lyapMatM1_def (m kp c1 : ℝ) :
    lyapMatM1 m kp c1 = (1 / 2 : ℝ) • blockMat6 (kp • 1) (c1 • 1) (c1 • 1) (m • 1) := by rfl

/-- Translational dissipation matrix
$W_1 = \begin{pmatrix} \frac{c_1 k_p}{m} I_3 & \frac{c_1 k_v}{2 m} I_3 \\
\frac{c_1 k_v}{2 m} I_3 & (k_v - c_1) I_3 \end{pmatrix}$. -/
noncomputable def lyapMatW1 (m kp kv c1 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  blockMat6 ((c1 * kp / m) • 1) ((c1 * kv / (2 * m)) • 1)
    ((c1 * kv / (2 * m)) • 1) ((kv - c1) • 1)

theorem lyapMatW1_def (m kp kv c1 : ℝ) :
    lyapMatW1 m kp kv c1 =
      blockMat6 ((c1 * kp / m) • 1) ((c1 * kv / (2 * m)) • 1)
        ((c1 * kv / (2 * m)) • 1) ((kv - c1) • 1) := by rfl

/-- Lower rotational Lyapunov comparison matrix
$M_{2,1} = \frac{1}{2}\begin{pmatrix} k_R I_3 & c_2 I_3 \\ c_2 I_3 & J \end{pmatrix}$. -/
noncomputable def lyapMatM21 (J : Matrix (Fin 3) (Fin 3) ℝ) (kR c2 : ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  (1 / 2 : ℝ) • blockMat6 (kR • 1) (c2 • 1) (c2 • 1) J

theorem lyapMatM21_def (J : Matrix (Fin 3) (Fin 3) ℝ) (kR c2 : ℝ) :
    lyapMatM21 J kR c2 = (1 / 2 : ℝ) • blockMat6 (kR • 1) (c2 • 1) (c2 • 1) J := by rfl

/-- Upper rotational Lyapunov comparison matrix
$M_{2,2} = \frac{1}{2}\begin{pmatrix} \frac{2 k_R}{2 - \overline{\Psi}} I_3 & c_2 I_3 \\
c_2 I_3 & J \end{pmatrix}$. -/
noncomputable def lyapMatM22 (J : Matrix (Fin 3) (Fin 3) ℝ) (kR c2 Ψbar : ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  (1 / 2 : ℝ) • blockMat6 ((2 * kR / (2 - Ψbar)) • 1) (c2 • 1) (c2 • 1) J

theorem lyapMatM22_def (J : Matrix (Fin 3) (Fin 3) ℝ) (kR c2 Ψbar : ℝ) :
    lyapMatM22 J kR c2 Ψbar =
      (1 / 2 : ℝ) • blockMat6 ((2 * kR / (2 - Ψbar)) • 1) (c2 • 1) (c2 • 1) J := by rfl

/-- Rotational dissipation matrix
$W_2 = \begin{pmatrix} c_2 k_R J^{-1} & \frac{c_2 k_\omega}{2} J^{-1} \\
\frac{c_2 k_\omega}{2} J^{-1} & (k_\omega - c_2) I_3 \end{pmatrix}$. -/
noncomputable def lyapMatW2 (J : Matrix (Fin 3) (Fin 3) ℝ) (kR kω c2 : ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  blockMat6 ((c2 * kR) • J⁻¹) ((c2 * kω / 2) • J⁻¹) ((c2 * kω / 2) • J⁻¹) ((kω - c2) • 1)

theorem lyapMatW2_def (J : Matrix (Fin 3) (Fin 3) ℝ) (kR kω c2 : ℝ) :
    lyapMatW2 J kR kω c2 =
      blockMat6 ((c2 * kR) • J⁻¹) ((c2 * kω / 2) • J⁻¹)
        ((c2 * kω / 2) • J⁻¹) ((kω - c2) • 1) := by rfl

/-- Admissibility condition on the translational cross-coupling parameter $c_1$:
$0 < c_1 < \min\left(\sqrt{k_p m}, \frac{4 m k_p k_v}{k_v^2 + 4 m k_p}\right)$. -/
def validLyapC1 (m kp kv c1 : ℝ) : Prop :=
  0 < c1 ∧ c1 < min (Real.sqrt (kp * m)) (4 * m * kp * kv / (kv ^ 2 + 4 * m * kp))

theorem validLyapC1_def (m kp kv c1 : ℝ) :
    validLyapC1 m kp kv c1 =
      (0 < c1 ∧ c1 < min (Real.sqrt (kp * m)) (4 * m * kp * kv / (kv ^ 2 + 4 * m * kp))) := by rfl

@[simp, grind =] theorem validLyapC1_iff {m kp kv c1 : ℝ} :
    validLyapC1 m kp kv c1 ↔
      0 < c1 ∧ c1 < min (Real.sqrt (kp * m)) (4 * m * kp * kv / (kv ^ 2 + 4 * m * kp)) := Iff.rfl

/-- Admissibility condition on the rotational cross-coupling parameter $c_2$:
$0 < c_2 < \min\left(\sqrt{k_R \underline{\lambda}(J)},
\frac{4 \underline{\lambda}(J) k_R k_\omega}{k_\omega^2 +
4 \underline{\lambda}(J) k_R}\right)$. -/
def validLyapC2 (J : Matrix (Fin 3) (Fin 3) ℝ) (kR kω c2 : ℝ) : Prop :=
  0 < c2 ∧
    c2 < min (Real.sqrt (kR * minEigenvalue J))
      (4 * minEigenvalue J * kR * kω / (kω ^ 2 + 4 * minEigenvalue J * kR))

theorem validLyapC2_def (J : Matrix (Fin 3) (Fin 3) ℝ) (kR kω c2 : ℝ) :
    validLyapC2 J kR kω c2 =
      (0 < c2 ∧
        c2 < min (Real.sqrt (kR * minEigenvalue J))
          (4 * minEigenvalue J * kR * kω / (kω ^ 2 + 4 * minEigenvalue J * kR))) := by rfl

@[simp, grind =] theorem validLyapC2_iff {J : Matrix (Fin 3) (Fin 3) ℝ} {kR kω c2 : ℝ} :
    validLyapC2 J kR kω c2 ↔
      0 < c2 ∧
        c2 < min (Real.sqrt (kR * minEigenvalue J))
          (4 * minEigenvalue J * kR * kω / (kω ^ 2 + 4 * minEigenvalue J * kR)) := Iff.rfl

/-- For any positive mass $m$ and positive translational gains $k_p, k_v$, there exists an
admissible coupling constant $c_1$ satisfying `validLyapC1 m kp kv c1`. -/
theorem exists_validLyapC1 {m kp kv : ℝ} (hm : 0 < m) (hkp : 0 < kp) (hkv : 0 < kv) :
    ∃ c1, validLyapC1 m kp kv c1 := by
  set B := min (Real.sqrt (kp * m)) (4 * m * kp * kv / (kv ^ 2 + 4 * m * kp))
  have hB : 0 < B := lt_min (Real.sqrt_pos.mpr (mul_pos hkp hm)) (by positivity)
  exact ⟨B / 2, by linarith, by linarith⟩

/-- For any symmetric positive definite inertia matrix $J$ and positive rotational gains
$k_R, k_\omega$, there exists an admissible coupling constant $c_2$ satisfying
`validLyapC2 J kR kω c2`. -/
theorem exists_validLyapC2 {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {kR kω : ℝ} (hkR : 0 < kR) (hkω : 0 < kω) :
    ∃ c2, validLyapC2 J kR kω c2 := by
  have hlam : 0 < minEigenvalue J := minEigenvalue_pos_of_posDef hJ
  set B := min (Real.sqrt (kR * minEigenvalue J))
    (4 * minEigenvalue J * kR * kω / (kω ^ 2 + 4 * minEigenvalue J * kR))
  have hB : 0 < B := lt_min (Real.sqrt_pos.mpr (mul_pos hkR hlam)) (by positivity)
  exact ⟨B / 2, by linarith, by linarith⟩

private lemma disc_lt_of_c_lt {p q c : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hc : c < 4 * p * q / (q ^ 2 + 4 * p)) :
    c * q ^ 2 < 4 * p * (q - c) := by
  have hden : 0 < q ^ 2 + 4 * p := by positivity
  have hmul : c * (q ^ 2 + 4 * p) < 4 * p * q := (lt_div_iff₀ hden).mp hc
  linarith

/-- Positive definiteness of $M_1$ under $k_p > 0$ and `validLyapC1`. -/
theorem posDef_lyapMatM1 {m kp kv c1 : ℝ} (hkp : 0 < kp)
    (hc1 : validLyapC1 m kp kv c1) : (lyapMatM1 m kp c1).PosDef := by
  rcases validLyapC1_iff.mp hc1 with ⟨hc1_pos, hc1_lt⟩
  have hlt : c1 < Real.sqrt (kp * m) := lt_of_lt_of_le hc1_lt (min_le_left _ _)
  have hsq : c1 ^ 2 < kp * m := (Real.lt_sqrt hc1_pos.le).mp hlt
  rw [lyapMatM1_def]
  exact (posDef_blockMat6_scalar hkp hsq).smul (by norm_num)

/-- Positive definiteness of $W_1$ under $m > 0$, $k_p > 0$, $k_v > 0$, and `validLyapC1`. -/
theorem posDef_lyapMatW1 {m kp kv c1 : ℝ} (hm : 0 < m) (hkp : 0 < kp) (hkv : 0 < kv)
    (hc1 : validLyapC1 m kp kv c1) : (lyapMatW1 m kp kv c1).PosDef := by
  rcases validLyapC1_iff.mp hc1 with ⟨hc1_pos, hc1_lt⟩
  have hlt : c1 < 4 * (m * kp) * kv / (kv ^ 2 + 4 * (m * kp)) := by
    simpa only [mul_assoc] using lt_of_lt_of_le hc1_lt (min_le_right _ _)
  have hdisc0 := disc_lt_of_c_lt (mul_pos hm hkp) hkv hlt
  have hdisc : (c1 * kv / (2 * m)) ^ 2 < (c1 * kp / m) * (kv - c1) := by
    have hm_ne : m ≠ 0 := hm.ne'
    have h4m2 : 0 < 4 * m ^ 2 := by positivity
    have h1 : (c1 * kv / (2 * m)) ^ 2 = c1 * (c1 * kv ^ 2) / (4 * m ^ 2) := by
      field_simp [hm_ne]; ring
    have h2 : (c1 * kp / m) * (kv - c1) = c1 * (4 * (m * kp) * (kv - c1)) / (4 * m ^ 2) := by
      field_simp [hm_ne]
    rw [h1, h2]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hdisc0 hc1_pos) h4m2
  rw [lyapMatW1_def]
  exact posDef_blockMat6_scalar (by positivity) hdisc

/-- Positive definiteness of $M_{2,1}$ under $J \in \mathcal{S}_{++}^3$, $k_R > 0$, and
`validLyapC2`. -/
theorem posDef_lyapMatM21 {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef) {kR kω c2 : ℝ}
    (hkR : 0 < kR) (hc2 : validLyapC2 J kR kω c2) : (lyapMatM21 J kR c2).PosDef := by
  rcases validLyapC2_iff.mp hc2 with ⟨hc2_pos, hc2_lt⟩
  have hlt : c2 < Real.sqrt (kR * minEigenvalue J) := lt_of_lt_of_le hc2_lt (min_le_left _ _)
  have hsq : c2 ^ 2 < kR * minEigenvalue J := (Real.lt_sqrt hc2_pos.le).mp hlt
  rw [lyapMatM21_def]
  exact (posDef_blockMat6_posDef_right hJ hkR hsq).smul (by norm_num)

/-- Positive definiteness of $M_{2,2}$ under $J \in \mathcal{S}_{++}^3$, $k_R > 0$,
$\overline{\Psi} \in (0, 2)$, and `validLyapC2`. -/
theorem posDef_lyapMatM22 {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef) {kR kω c2 Ψbar : ℝ}
    (hkR : 0 < kR) (hΨbar : Ψbar ∈ Set.Ioo 0 2) (hc2 : validLyapC2 J kR kω c2) :
    (lyapMatM22 J kR c2 Ψbar).PosDef := by
  rcases validLyapC2_iff.mp hc2 with ⟨hc2_pos, hc2_lt⟩
  have hlam : 0 < minEigenvalue J := minEigenvalue_pos_of_posDef hJ
  have hsub : 0 < 2 - Ψbar := sub_pos.mpr hΨbar.2
  have hlt : c2 < Real.sqrt (kR * minEigenvalue J) := lt_of_lt_of_le hc2_lt (min_le_left _ _)
  have hsq0 : c2 ^ 2 < kR * minEigenvalue J := (Real.lt_sqrt hc2_pos.le).mp hlt
  have hkR_le : kR ≤ 2 * kR / (2 - Ψbar) := by
    rw [le_div_iff₀ hsub]; nlinarith [hΨbar.1]
  have hsq : c2 ^ 2 < (2 * kR / (2 - Ψbar)) * minEigenvalue J :=
    lt_of_lt_of_le hsq0 (mul_le_mul_of_nonneg_right hkR_le hlam.le)
  rw [lyapMatM22_def]
  exact (posDef_blockMat6_posDef_right hJ (by positivity) hsq).smul (by norm_num)

/-- Positive definiteness of $W_2$ under $J \in \mathcal{S}_{++}^3$, $k_R > 0$, $k_\omega > 0$,
and `validLyapC2`. -/
theorem posDef_lyapMatW2 {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef) {kR kω c2 : ℝ}
    (hkR : 0 < kR) (hkω : 0 < kω) (hc2 : validLyapC2 J kR kω c2) :
    (lyapMatW2 J kR kω c2).PosDef := by
  rcases validLyapC2_iff.mp hc2 with ⟨hc2_pos, hc2_lt⟩
  have hlam : 0 < minEigenvalue J := minEigenvalue_pos_of_posDef hJ
  have hlt : c2 < 4 * (minEigenvalue J * kR) * kω / (kω ^ 2 + 4 * (minEigenvalue J * kR)) := by
    simpa only [mul_assoc] using lt_of_lt_of_le hc2_lt (min_le_right _ _)
  have hdisc0 := disc_lt_of_c_lt (mul_pos hlam hkR) hkω hlt
  have hdisc : (c2 * kω / 2) ^ 2 < (c2 * kR) * (kω - c2) * minEigenvalue J := by
    have hmul := mul_lt_mul_of_pos_left hdisc0 hc2_pos
    linarith
  rw [lyapMatW2_def]
  exact posDef_blockMat6_inv_left hJ (mul_pos hc2_pos hkR) hdisc

/-! ### 2. Lyapunov Functions, Decay Constants, Bounding Functions, and Stability -/

/-- Stacked translational tracking error vector $z_1 = (e_p^\intercal, e_v^\intercal)^\intercal
\in \mathbb{R}^6$. -/
def transErrorVec (ep ev : Fin 3 → ℝ) : Fin 6 → ℝ := stackVec6 ep ev

theorem transErrorVec_def (ep ev : Fin 3 → ℝ) :
    transErrorVec ep ev = stackVec6 ep ev := by rfl

/-- Stacked rotational tracking error vector $z_2 = (e_R^\intercal, e_\omega^\intercal)^\intercal
\in \mathbb{R}^6$. -/
def rotErrorVec (eR eω : Fin 3 → ℝ) : Fin 6 → ℝ := stackVec6 eR eω

theorem rotErrorVec_def (eR eω : Fin 3 → ℝ) :
    rotErrorVec eR eω = stackVec6 eR eω := by rfl

/-- Translational Lyapunov function $V_1 = z_1^\intercal M_1 z_1$. -/
noncomputable def lyapV1 (m kp c1 : ℝ) (ep ev : Fin 3 → ℝ) : ℝ :=
  transErrorVec ep ev ⬝ᵥ (lyapMatM1 m kp c1 *ᵥ transErrorVec ep ev)

theorem lyapV1_def (m kp c1 : ℝ) (ep ev : Fin 3 → ℝ) :
    lyapV1 m kp c1 ep ev =
      transErrorVec ep ev ⬝ᵥ (lyapMatM1 m kp c1 *ᵥ transErrorVec ep ev) := by rfl

/-- Explicit quadratic expansion of $V_1$:
$V_1 = \frac{1}{2} k_p (e_p \cdot e_p) + c_1 (e_p \cdot e_v) + \frac{1}{2} m (e_v \cdot e_v)$. -/
theorem lyapV1_eq (m kp c1 : ℝ) (ep ev : Fin 3 → ℝ) :
    lyapV1 m kp c1 ep ev =
      (1 / 2 : ℝ) * kp * (ep ⬝ᵥ ep) + c1 * (ep ⬝ᵥ ev) + (1 / 2 : ℝ) * m * (ev ⬝ᵥ ev) := by
  rw [lyapV1_def, transErrorVec_def, lyapMatM1_def, Matrix.smul_mulVec, dotProduct_smul,
    dotProduct_blockMat6_stackVec6]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_comm ev ep]
  ring

/-- Nonnegativity of $V_1$ whenever $M_1$ is positive definite. -/
theorem lyapV1_nonneg {m kp c1 : ℝ} (hM1 : (lyapMatM1 m kp c1).PosDef) (ep ev : Fin 3 → ℝ) :
    0 ≤ lyapV1 m kp c1 ep ev := by
  rw [lyapV1_def, dotProduct_mulVec_eq_euclideanNorm_posDefSqrt_sq hM1]
  exact sq_nonneg _

/-- Rotational Lyapunov function
$V_2 = \frac{1}{2} e_\omega^\intercal J e_\omega + k_R \Psi(R_d, R) + c_2 (e_R \cdot e_\omega)$. -/
noncomputable def lyapV2 (J : Matrix (Fin 3) (Fin 3) ℝ) (kR c2 : ℝ)
    (Rd R : Matrix (Fin 3) (Fin 3) ℝ) (ωd ω : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (angVelError Rd R ωd ω ⬝ᵥ (J *ᵥ angVelError Rd R ωd ω)) +
    kR * configError Rd R + c2 * (rotError Rd R ⬝ᵥ angVelError Rd R ωd ω)

theorem lyapV2_def (J : Matrix (Fin 3) (Fin 3) ℝ) (kR c2 : ℝ)
    (Rd R : Matrix (Fin 3) (Fin 3) ℝ) (ωd ω : Fin 3 → ℝ) :
    lyapV2 J kR c2 Rd R ωd ω =
      (1 / 2 : ℝ) * (angVelError Rd R ωd ω ⬝ᵥ (J *ᵥ angVelError Rd R ωd ω)) +
        kR * configError Rd R + c2 * (rotError Rd R ⬝ᵥ angVelError Rd R ωd ω) := by rfl

/-- Total Lyapunov function $V = V_1 + V_2$. -/
noncomputable def lyapV (m kp c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) (kR c2 : ℝ)
    (ep ev : Fin 3 → ℝ) (Rd R : Matrix (Fin 3) (Fin 3) ℝ) (ωd ω : Fin 3 → ℝ) : ℝ :=
  lyapV1 m kp c1 ep ev + lyapV2 J kR c2 Rd R ωd ω

theorem lyapV_def (m kp c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) (kR c2 : ℝ)
    (ep ev : Fin 3 → ℝ) (Rd R : Matrix (Fin 3) (Fin 3) ℝ) (ωd ω : Fin 3 → ℝ) :
    lyapV m kp c1 J kR c2 ep ev Rd R ωd ω =
      lyapV1 m kp c1 ep ev + lyapV2 J kR c2 Rd R ωd ω := by rfl

/-- Quadratic sandwich for $V_2$ on $\mathrm{SO}(3)$ whenever $\Psi(R_d, R) \le \overline{\Psi} < 2$
and $k_R \ge 0$: $z_2^\intercal M_{2,1} z_2 \le V_2 \le z_2^\intercal M_{2,2} z_2$. -/
theorem lyapV2_sandwich {J : Matrix (Fin 3) (Fin 3) ℝ} {kR c2 Ψbar : ℝ}
    {Rd R : Matrix (Fin 3) (Fin 3) ℝ} (hRd : Rd ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hkR : 0 ≤ kR) (hΨbar : Ψbar < 2) (hΨ : configError Rd R ≤ Ψbar)
    (ωd ω : Fin 3 → ℝ) :
    let z2 := rotErrorVec (rotError Rd R) (angVelError Rd R ωd ω)
    z2 ⬝ᵥ (lyapMatM21 J kR c2 *ᵥ z2) ≤ lyapV2 J kR c2 Rd R ωd ω ∧
      lyapV2 J kR c2 Rd R ωd ω ≤ z2 ⬝ᵥ (lyapMatM22 J kR c2 Ψbar *ᵥ z2) := by
  intro z2
  have hlow := half_euclideanNorm_rotError_sq_le_configError hRd hR
  have hhigh := configError_le_div_two_sub_mul_rotError_sq hRd hR hΨbar hΨ
  rw [euclideanNorm_sq] at hlow hhigh
  have hq1 : z2 ⬝ᵥ (lyapMatM21 J kR c2 *ᵥ z2) =
      (1 / 2 : ℝ) * (angVelError Rd R ωd ω ⬝ᵥ (J *ᵥ angVelError Rd R ωd ω)) +
        kR * ((1 / 2 : ℝ) * (rotError Rd R ⬝ᵥ rotError Rd R)) +
        c2 * (rotError Rd R ⬝ᵥ angVelError Rd R ωd ω) := by
    dsimp only [z2]
    rw [rotErrorVec_def, lyapMatM21_def, Matrix.smul_mulVec, dotProduct_smul,
      dotProduct_blockMat6_stackVec6]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (angVelError Rd R ωd ω) (rotError Rd R)]
    ring
  have hq2 : z2 ⬝ᵥ (lyapMatM22 J kR c2 Ψbar *ᵥ z2) =
      (1 / 2 : ℝ) * (angVelError Rd R ωd ω ⬝ᵥ (J *ᵥ angVelError Rd R ωd ω)) +
        kR * ((1 / (2 - Ψbar)) * (rotError Rd R ⬝ᵥ rotError Rd R)) +
        c2 * (rotError Rd R ⬝ᵥ angVelError Rd R ωd ω) := by
    dsimp only [z2]
    rw [rotErrorVec_def, lyapMatM22_def, Matrix.smul_mulVec, dotProduct_smul,
      dotProduct_blockMat6_stackVec6]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (angVelError Rd R ωd ω) (rotError Rd R)]
    ring
  rw [hq1, hq2, lyapV2_def]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Nonnegativity of $V_2$ whenever $M_{2,1}$ is positive definite, $R_d, R \in \mathrm{SO}(3)$,
and $k_R \ge 0$. -/
theorem lyapV2_nonneg {J : Matrix (Fin 3) (Fin 3) ℝ} {kR c2 : ℝ}
    (hM21 : (lyapMatM21 J kR c2).PosDef)
    {Rd R : Matrix (Fin 3) (Fin 3) ℝ} (hRd : Rd ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hkR : 0 ≤ kR) (ωd ω : Fin 3 → ℝ) :
    0 ≤ lyapV2 J kR c2 Rd R ωd ω := by
  have hlow := half_euclideanNorm_rotError_sq_le_configError hRd hR
  rw [euclideanNorm_sq] at hlow
  set z2 := rotErrorVec (rotError Rd R) (angVelError Rd R ωd ω)
  have hq1 : z2 ⬝ᵥ (lyapMatM21 J kR c2 *ᵥ z2) =
      (1 / 2 : ℝ) * (angVelError Rd R ωd ω ⬝ᵥ (J *ᵥ angVelError Rd R ωd ω)) +
        kR * ((1 / 2 : ℝ) * (rotError Rd R ⬝ᵥ rotError Rd R)) +
        c2 * (rotError Rd R ⬝ᵥ angVelError Rd R ωd ω) := by
    dsimp only [z2]
    rw [rotErrorVec_def, lyapMatM21_def, Matrix.smul_mulVec, dotProduct_smul,
      dotProduct_blockMat6_stackVec6]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (angVelError Rd R ωd ω) (rotError Rd R)]
    ring
  have hz2_nonneg : 0 ≤ z2 ⬝ᵥ (lyapMatM21 J kR c2 *ᵥ z2) := by
    rw [dotProduct_mulVec_eq_euclideanNorm_posDefSqrt_sq hM21]; exact sq_nonneg _
  rw [lyapV2_def]
  nlinarith

private lemma euclideanNorm_posDefSqrt_lyapMatM1 {m kp c1 : ℝ}
    (hM1 : (lyapMatM1 m kp c1).PosDef) (ep ev : Fin 3 → ℝ) :
    euclideanNorm (posDefSqrt (lyapMatM1 m kp c1) *ᵥ stackVec6 ep ev) =
      Real.sqrt (lyapV1 m kp c1 ep ev) := by
  rw [lyapV1_def, transErrorVec_def, dotProduct_mulVec_eq_euclideanNorm_posDefSqrt_sq hM1,
    Real.sqrt_sq (euclideanNorm_nonneg _)]

/-- Pointwise bound on $\|e_p\|$ via $\sqrt{V_1}$. -/
theorem euclideanNorm_posError_le_sqrt_lyapV1 {m kp c1 : ℝ}
    (hM1 : (lyapMatM1 m kp c1).PosDef) (ep ev : Fin 3 → ℝ) :
    euclideanNorm ep ≤
      ‖blockRow3x6 1 0 * posDefInvSqrt (lyapMatM1 m kp c1)‖ *
        Real.sqrt (lyapV1 m kp c1 ep ev) := by
  have h := euclideanNorm_mulVec_le_l2_opNorm_mul_posDefInvSqrt hM1 (blockRow3x6 1 0)
    (stackVec6 ep ev)
  simp only [blockRow3x6_mulVec_stackVec6, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero] at h
  rwa [euclideanNorm_posDefSqrt_lyapMatM1 hM1] at h

/-- Pointwise bound on $\|e_v\|$ via $\sqrt{V_1}$. -/
theorem euclideanNorm_velError_le_sqrt_lyapV1 {m kp c1 : ℝ}
    (hM1 : (lyapMatM1 m kp c1).PosDef) (ep ev : Fin 3 → ℝ) :
    euclideanNorm ev ≤
      ‖blockRow3x6 0 1 * posDefInvSqrt (lyapMatM1 m kp c1)‖ *
        Real.sqrt (lyapV1 m kp c1 ep ev) := by
  have h := euclideanNorm_mulVec_le_l2_opNorm_mul_posDefInvSqrt hM1 (blockRow3x6 0 1)
    (stackVec6 ep ev)
  simp only [blockRow3x6_mulVec_stackVec6, Matrix.one_mulVec, Matrix.zero_mulVec, zero_add] at h
  rwa [euclideanNorm_posDefSqrt_lyapMatM1 hM1] at h

/-- Pointwise bound on $\|a e_p + b e_v\|$ via $\sqrt{V_1}$. -/
theorem euclideanNorm_linearComb_le_sqrt_lyapV1 {m kp c1 : ℝ}
    (hM1 : (lyapMatM1 m kp c1).PosDef) (a b : ℝ) (ep ev : Fin 3 → ℝ) :
    euclideanNorm (a • ep + b • ev) ≤
      ‖blockRow3x6 (a • 1) (b • 1) * posDefInvSqrt (lyapMatM1 m kp c1)‖ *
        Real.sqrt (lyapV1 m kp c1 ep ev) := by
  have h := euclideanNorm_mulVec_le_l2_opNorm_mul_posDefInvSqrt hM1
    (blockRow3x6 (a • 1) (b • 1)) (stackVec6 ep ev)
  simp only [blockRow3x6_mulVec_stackVec6, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  rwa [euclideanNorm_posDefSqrt_lyapMatM1 hM1] at h

/-- Pointwise bound on $\|e_R\|$ via $\sqrt{V_2}$. -/
theorem euclideanNorm_rotError_le_sqrt_lyapV2 {J : Matrix (Fin 3) (Fin 3) ℝ} {kR c2 : ℝ}
    (hM21 : (lyapMatM21 J kR c2).PosDef)
    {Rd R : Matrix (Fin 3) (Fin 3) ℝ} (hRd : Rd ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hkR : 0 ≤ kR) (ωd ω : Fin 3 → ℝ) :
    euclideanNorm (rotError Rd R) ≤
      ‖blockRow3x6 1 0 * posDefInvSqrt (lyapMatM21 J kR c2)‖ *
        Real.sqrt (lyapV2 J kR c2 Rd R ωd ω) := by
  set z2 := stackVec6 (rotError Rd R) (angVelError Rd R ωd ω)
  have h := euclideanNorm_mulVec_le_l2_opNorm_mul_posDefInvSqrt hM21 (blockRow3x6 1 0) z2
  simp only [z2, blockRow3x6_mulVec_stackVec6, Matrix.one_mulVec, Matrix.zero_mulVec,
    add_zero] at h
  have hlow := half_euclideanNorm_rotError_sq_le_configError hRd hR
  rw [euclideanNorm_sq] at hlow
  have hle : z2 ⬝ᵥ (lyapMatM21 J kR c2 *ᵥ z2) ≤ lyapV2 J kR c2 Rd R ωd ω := by
    dsimp only [z2]
    rw [lyapMatM21_def, Matrix.smul_mulVec, dotProduct_smul, dotProduct_blockMat6_stackVec6,
      lyapV2_def]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (angVelError Rd R ωd ω) (rotError Rd R)]
    nlinarith
  have hsqrt : euclideanNorm (posDefSqrt (lyapMatM21 J kR c2) *ᵥ z2) ≤
      Real.sqrt (lyapV2 J kR c2 Rd R ωd ω) := by
    rw [← Real.sqrt_sq (euclideanNorm_nonneg _),
      ← dotProduct_mulVec_eq_euclideanNorm_posDefSqrt_sq hM21]
    exact Real.sqrt_le_sqrt hle
  exact h.trans (mul_le_mul_of_nonneg_left hsqrt (norm_nonneg _))

/-- Pointwise bound on $\|e_\omega\|$ via $\sqrt{V_2}$. -/
theorem euclideanNorm_angVelError_le_sqrt_lyapV2 {J : Matrix (Fin 3) (Fin 3) ℝ} {kR c2 : ℝ}
    (hM21 : (lyapMatM21 J kR c2).PosDef)
    {Rd R : Matrix (Fin 3) (Fin 3) ℝ} (hRd : Rd ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hkR : 0 ≤ kR) (ωd ω : Fin 3 → ℝ) :
    euclideanNorm (angVelError Rd R ωd ω) ≤
      ‖blockRow3x6 0 1 * posDefInvSqrt (lyapMatM21 J kR c2)‖ *
        Real.sqrt (lyapV2 J kR c2 Rd R ωd ω) := by
  set z2 := stackVec6 (rotError Rd R) (angVelError Rd R ωd ω)
  have h := euclideanNorm_mulVec_le_l2_opNorm_mul_posDefInvSqrt hM21 (blockRow3x6 0 1) z2
  simp only [z2, blockRow3x6_mulVec_stackVec6, Matrix.one_mulVec, Matrix.zero_mulVec,
    zero_add] at h
  have hlow := half_euclideanNorm_rotError_sq_le_configError hRd hR
  rw [euclideanNorm_sq] at hlow
  have hle : z2 ⬝ᵥ (lyapMatM21 J kR c2 *ᵥ z2) ≤ lyapV2 J kR c2 Rd R ωd ω := by
    dsimp only [z2]
    rw [lyapMatM21_def, Matrix.smul_mulVec, dotProduct_smul, dotProduct_blockMat6_stackVec6,
      lyapV2_def]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (angVelError Rd R ωd ω) (rotError Rd R)]
    nlinarith
  have hsqrt : euclideanNorm (posDefSqrt (lyapMatM21 J kR c2) *ᵥ z2) ≤
      Real.sqrt (lyapV2 J kR c2 Rd R ωd ω) := by
    rw [← Real.sqrt_sq (euclideanNorm_nonneg _),
      ← dotProduct_mulVec_eq_euclideanNorm_posDefSqrt_sq hM21]
    exact Real.sqrt_le_sqrt hle
  exact h.trans (mul_le_mul_of_nonneg_left hsqrt (norm_nonneg _))

/-- Attitude exponential decay rate
$\beta = \frac{1}{2}\underline{\lambda}(M_{2,2}^{-1/2} W_2 M_{2,2}^{-1/2})$. -/
noncomputable def lyapBeta (J : Matrix (Fin 3) (Fin 3) ℝ) (kR kω c2 Ψbar : ℝ) : ℝ :=
  minEigenvalue
    (posDefInvSqrt (lyapMatM22 J kR c2 Ψbar) * lyapMatW2 J kR kω c2 *
      posDefInvSqrt (lyapMatM22 J kR c2 Ψbar)) / 2

theorem lyapBeta_def (J : Matrix (Fin 3) (Fin 3) ℝ) (kR kω c2 Ψbar : ℝ) :
    lyapBeta J kR kω c2 Ψbar =
      minEigenvalue
        (posDefInvSqrt (lyapMatM22 J kR c2 Ψbar) * lyapMatW2 J kR kω c2 *
          posDefInvSqrt (lyapMatM22 J kR c2 Ψbar)) / 2 := by rfl

/-- Combined translational-rotational decay rate
$\alpha_0 = \min(\underline{\lambda}(M_1^{-1/2} W_1 M_1^{-1/2}), 2\beta)$. -/
noncomputable def lyapAlpha0 (m kp kv c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (kR kω c2 Ψbar : ℝ) : ℝ :=
  min
    (minEigenvalue
      (posDefInvSqrt (lyapMatM1 m kp c1) * lyapMatW1 m kp kv c1 *
        posDefInvSqrt (lyapMatM1 m kp c1)))
    (2 * lyapBeta J kR kω c2 Ψbar)

theorem lyapAlpha0_def (m kp kv c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (kR kω c2 Ψbar : ℝ) :
    lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar =
      min
        (minEigenvalue
          (posDefInvSqrt (lyapMatM1 m kp c1) * lyapMatW1 m kp kv c1 *
            posDefInvSqrt (lyapMatM1 m kp c1)))
        (2 * lyapBeta J kR kω c2 Ψbar) := by rfl

/-- Nonlinear state-coupling gain $\alpha_1$. -/
noncomputable def lyapAlpha1 (m kp kv c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (kR c2 Ψbar : ℝ) : ℝ :=
  ‖blockRow3x6 ((c1 / m) • 1) 1 * posDefInvSqrt (lyapMatM1 m kp c1)‖ *
    ‖blockRow3x6 (kp • 1) (kv • 1) * posDefInvSqrt (lyapMatM1 m kp c1)‖ *
    ‖blockRow3x6 1 0 * posDefInvSqrt (lyapMatM21 J kR c2)‖ *
    Real.sqrt (2 / (2 - Ψbar))

theorem lyapAlpha1_def (m kp kv c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (kR c2 Ψbar : ℝ) :
    lyapAlpha1 m kp kv c1 J kR c2 Ψbar =
      ‖blockRow3x6 ((c1 / m) • 1) 1 * posDefInvSqrt (lyapMatM1 m kp c1)‖ *
        ‖blockRow3x6 (kp • 1) (kv • 1) * posDefInvSqrt (lyapMatM1 m kp c1)‖ *
        ‖blockRow3x6 1 0 * posDefInvSqrt (lyapMatM21 J kR c2)‖ *
        Real.sqrt (2 / (2 - Ψbar)) := by rfl

/-- Reference-acceleration coupling gain $\alpha_2$. -/
noncomputable def lyapAlpha2 (m kp c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (kR c2 Ψbar : ℝ) (aMax : Fin 3 → ℝ) : ℝ :=
  m * euclideanNorm aMax *
    ‖blockRow3x6 ((c1 / m) • 1) 1 * posDefInvSqrt (lyapMatM1 m kp c1)‖ *
    ‖blockRow3x6 1 0 * posDefInvSqrt (lyapMatM21 J kR c2)‖ *
    Real.sqrt (2 / (2 - Ψbar))

theorem lyapAlpha2_def (m kp c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (kR c2 Ψbar : ℝ) (aMax : Fin 3 → ℝ) :
    lyapAlpha2 m kp c1 J kR c2 Ψbar aMax =
      m * euclideanNorm aMax *
        ‖blockRow3x6 ((c1 / m) • 1) 1 * posDefInvSqrt (lyapMatM1 m kp c1)‖ *
        ‖blockRow3x6 1 0 * posDefInvSqrt (lyapMatM21 J kR c2)‖ *
        Real.sqrt (2 / (2 - Ψbar)) := by rfl

/-- Strict positivity of $\beta$ under admissible rotational parameters. -/
theorem lyapBeta_pos {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef) {kR kω c2 Ψbar : ℝ}
    (hkR : 0 < kR) (hkω : 0 < kω) (hΨbar : Ψbar ∈ Set.Ioo 0 2)
    (hc2 : validLyapC2 J kR kω c2) :
    0 < lyapBeta J kR kω c2 Ψbar := by
  rw [lyapBeta_def]
  have hM22 := posDef_lyapMatM22 hJ hkR hΨbar hc2
  have hW2 := posDef_lyapMatW2 hJ hkR hkω hc2
  exact half_pos (minEigenvalue_pos_of_posDef (posDefInvSqrt_conj_posDef hM22 hW2))

/-- Strict positivity of $\alpha_0$ under admissible translational and rotational parameters. -/
theorem lyapAlpha0_pos {m kp kv c1 : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    {kR kω c2 Ψbar : ℝ} (hm : 0 < m) (hkp : 0 < kp) (hkv : 0 < kv)
    (hkR : 0 < kR) (hkω : 0 < kω) (hJ : J.PosDef) (hΨbar : Ψbar ∈ Set.Ioo 0 2)
    (hc1 : validLyapC1 m kp kv c1) (hc2 : validLyapC2 J kR kω c2) :
    0 < lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar := by
  rw [lyapAlpha0_def]
  have hM1 := posDef_lyapMatM1 hkp hc1
  have hW1 := posDef_lyapMatW1 hm hkp hkv hc1
  have h1 := minEigenvalue_pos_of_posDef (posDefInvSqrt_conj_posDef hM1 hW1)
  have h2 := lyapBeta_pos hJ hkR hkω hΨbar hc2
  exact lt_min h1 (by positivity)

/-- Structural inequality $\alpha_0 / 2 \le \beta$. -/
theorem lyapAlpha0_div_two_le_lyapBeta (m kp kv c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (kR kω c2 Ψbar : ℝ) :
    lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar / 2 ≤ lyapBeta J kR kω c2 Ψbar := by
  rw [lyapAlpha0_def]
  linarith [min_le_right
    (minEigenvalue
      (posDefInvSqrt (lyapMatM1 m kp c1) * lyapMatW1 m kp kv c1 *
        posDefInvSqrt (lyapMatM1 m kp c1)))
    (2 * lyapBeta J kR kω c2 Ψbar)]

/-- Nonnegativity of $\alpha_1$. -/
theorem lyapAlpha1_nonneg (m kp kv c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) (kR c2 Ψbar : ℝ) :
    0 ≤ lyapAlpha1 m kp kv c1 J kR c2 Ψbar := by
  rw [lyapAlpha1_def]; positivity

/-- Nonnegativity of $\alpha_2$ for $m \ge 0$. -/
theorem lyapAlpha2_nonneg {m : ℝ} (hm : 0 ≤ m) (kp c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (kR c2 Ψbar : ℝ) (aMax : Fin 3 → ℝ) :
    0 ≤ lyapAlpha2 m kp c1 J kR c2 Ψbar aMax := by
  rw [lyapAlpha2_def]
  have ha : 0 ≤ euclideanNorm aMax := euclideanNorm_nonneg aMax
  positivity

private lemma l2_opNorm_blockRow_mul_posDefInvSqrt_ge {M : Matrix (Fin 6) (Fin 6) ℝ}
    (hM : M.PosDef) (A B : Matrix (Fin 3) (Fin 3) ℝ) (u w : Fin 3 → ℝ) :
    euclideanNorm (A *ᵥ u + B *ᵥ w) ≤
      ‖blockRow3x6 A B * posDefInvSqrt M‖ *
        Real.sqrt (stackVec6 u w ⬝ᵥ (M *ᵥ stackVec6 u w)) := by
  have h := euclideanNorm_mulVec_le_l2_opNorm_mul_posDefInvSqrt hM (blockRow3x6 A B)
    (stackVec6 u w)
  rw [blockRow3x6_mulVec_stackVec6] at h
  rwa [dotProduct_mulVec_eq_euclideanNorm_posDefSqrt_sq hM,
    Real.sqrt_sq (euclideanNorm_nonneg _)]

/-- Strict positivity of $\alpha_2$ whenever $m > 0$, $M_1, M_{2,1} \in \mathcal{S}_{++}^6$,
$\overline{\Psi} < 2$, and $a_{\max} \neq 0$. -/
theorem lyapAlpha2_pos {m kp c1 : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ} {kR c2 Ψbar : ℝ}
    {aMax : Fin 3 → ℝ} (hm : 0 < m) (hM1 : (lyapMatM1 m kp c1).PosDef)
    (hM21 : (lyapMatM21 J kR c2).PosDef) (hΨbar : Ψbar < 2) (ha : aMax ≠ 0) :
    0 < lyapAlpha2 m kp c1 J kR c2 Ψbar aMax := by
  have hn1 : 0 < ‖blockRow3x6 ((c1 / m) • 1) 1 * posDefInvSqrt (lyapMatM1 m kp c1)‖ := by
    have h := l2_opNorm_blockRow_mul_posDefInvSqrt_ge hM1 ((c1 / m) • 1) 1 0 e1Vec
    simp only [Matrix.mulVec_zero, Matrix.one_mulVec, zero_add, euclideanNorm_e1Vec] at h
    by_contra! hle
    have h0 : ‖blockRow3x6 ((c1 / m) • 1) 1 * posDefInvSqrt (lyapMatM1 m kp c1)‖ = 0 :=
      le_antisymm hle (norm_nonneg _)
    rw [h0, zero_mul] at h; linarith
  have hn2 : 0 < ‖blockRow3x6 1 0 * posDefInvSqrt (lyapMatM21 J kR c2)‖ := by
    have h := l2_opNorm_blockRow_mul_posDefInvSqrt_ge hM21 1 0 e1Vec 0
    simp only [Matrix.one_mulVec, Matrix.mulVec_zero, add_zero, euclideanNorm_e1Vec] at h
    by_contra! hle
    have h0 : ‖blockRow3x6 1 0 * posDefInvSqrt (lyapMatM21 J kR c2)‖ = 0 :=
      le_antisymm hle (norm_nonneg _)
    rw [h0, zero_mul] at h; linarith
  have ha_pos : 0 < euclideanNorm aMax := euclideanNorm_pos_iff.mpr ha
  have hsq_pos : 0 < Real.sqrt (2 / (2 - Ψbar)) :=
    Real.sqrt_pos.mpr (div_pos zero_lt_two (sub_pos.mpr hΨbar))
  rw [lyapAlpha2_def]; positivity

/-- Homogeneous part $\mathcal{L}_1(x, y, t) =
e^{\frac{\alpha_1 \sqrt{y}}{2\beta}} \sqrt{x + y}\, e^{-\frac{\alpha_0}{2} t}$ of the Lyapunov
bounding function. -/
noncomputable def lyapBoundL1 (β α₀ α₁ x y t : ℝ) : ℝ :=
  Real.exp (α₁ * Real.sqrt y / (2 * β)) * Real.sqrt (x + y) * Real.exp (-(α₀ / 2) * t)

theorem lyapBoundL1_def (β α₀ α₁ x y t : ℝ) :
    lyapBoundL1 β α₀ α₁ x y t =
      Real.exp (α₁ * Real.sqrt y / (2 * β)) * Real.sqrt (x + y) * Real.exp (-(α₀ / 2) * t) := by
  rfl

/-- Convolution part $\mathcal{L}_2(y, t) =
e^{\frac{\alpha_1 \sqrt{y}}{2\beta}} \frac{\alpha_2 \sqrt{y}}{2} e^{-\frac{\alpha_0}{2} t}
\int_0^t e^{(\frac{\alpha_0}{2} - \beta) s}\, ds$ of the Lyapunov bounding function. -/
noncomputable def lyapBoundL2 (β α₀ α₁ α₂ y t : ℝ) : ℝ :=
  Real.exp (α₁ * Real.sqrt y / (2 * β)) * (α₂ * Real.sqrt y / 2) * Real.exp (-(α₀ / 2) * t) *
    ∫ s in (0 : ℝ)..t, Real.exp ((α₀ / 2 - β) * s)

theorem lyapBoundL2_def (β α₀ α₁ α₂ y t : ℝ) :
    lyapBoundL2 β α₀ α₁ α₂ y t =
      Real.exp (α₁ * Real.sqrt y / (2 * β)) * (α₂ * Real.sqrt y / 2) *
        Real.exp (-(α₀ / 2) * t) * ∫ s in (0 : ℝ)..t, Real.exp ((α₀ / 2 - β) * s) := by rfl

/-- Total Lyapunov bounding function $\mathcal{L}(x, y, t) = \mathcal{L}_1(x, y, t) +
\mathcal{L}_2(y, t)$. -/
noncomputable def lyapBoundL (β α₀ α₁ α₂ x y t : ℝ) : ℝ :=
  lyapBoundL1 β α₀ α₁ x y t + lyapBoundL2 β α₀ α₁ α₂ y t

theorem lyapBoundL_def (β α₀ α₁ α₂ x y t : ℝ) :
    lyapBoundL β α₀ α₁ α₂ x y t =
      lyapBoundL1 β α₀ α₁ x y t + lyapBoundL2 β α₀ α₁ α₂ y t := by rfl

private lemma hasDerivWithinAt_dotProduct {n : Type*} [Fintype n] {I : Set ℝ} {t : ℝ}
    {u w : ℝ → n → ℝ} {u' w' : n → ℝ}
    (hu : HasDerivWithinAt u u' I t) (hw : HasDerivWithinAt w w' I t) :
    HasDerivWithinAt (fun s ↦ u s ⬝ᵥ w s) (u' ⬝ᵥ w t + u t ⬝ᵥ w') I t := by
  have hu_i := hasDerivWithinAt_pi.mp hu
  have hw_i := hasDerivWithinAt_pi.mp hw
  have hsum : HasDerivWithinAt (fun s ↦ ∑ i : n, u s i * w s i)
      (∑ i : n, (u' i * w t i + u t i * w' i)) I t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ (hu_i i).mul (hw_i i)
  simpa only [dotProduct, Finset.sum_add_distrib] using hsum

private lemma hasDerivWithinAt_const_mulVec {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    {I : Set ℝ} {t : ℝ} {u : ℝ → n → ℝ} {u' : n → ℝ}
    (hu : HasDerivWithinAt u u' I t) :
    HasDerivWithinAt (fun s ↦ A *ᵥ u s) (A *ᵥ u') I t := by
  have hu_i := hasDerivWithinAt_pi.mp hu
  rw [hasDerivWithinAt_pi]; intro i
  have hsum : HasDerivWithinAt (fun s ↦ ∑ j : n, A i j * u s j)
      (∑ j : n, A i j * u' j) I t :=
    HasDerivWithinAt.fun_sum fun j _ ↦ (hu_i j).const_mul (A i j)
  simpa only [Matrix.mulVec, dotProduct] using hsum

private lemma hasDerivWithinAt_quadForm {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) {I : Set ℝ} {t : ℝ} {u : ℝ → n → ℝ} {u' : n → ℝ}
    (hu : HasDerivWithinAt u u' I t) :
    HasDerivWithinAt (fun s ↦ u s ⬝ᵥ (A *ᵥ u s)) (2 * (u t ⬝ᵥ (A *ᵥ u'))) I t := by
  have hd := hasDerivWithinAt_dotProduct hu (hasDerivWithinAt_const_mulVec A hu)
  refine hd.congr_deriv ?_
  have hsymm : u' ⬝ᵥ (A *ᵥ u t) = u t ⬝ᵥ (A *ᵥ u') := by
    calc u' ⬝ᵥ (A *ᵥ u t) = u' ⬝ᵥ (Aᵀ *ᵥ u t) := by rw [hA.eq]
      _ = (u' ᵥ* Aᵀ) ⬝ᵥ u t := Matrix.dotProduct_mulVec u' Aᵀ (u t)
      _ = (A *ᵥ u') ⬝ᵥ u t := by rw [Matrix.vecMul_transpose]
      _ = u t ⬝ᵥ (A *ᵥ u') := dotProduct_comm _ _
  rw [hsymm]; ring

/-- Forward invariance of the configuration attitude sublevel set $\Psi(t) \le \overline{\Psi}$
along closed-loop trajectories satisfying the initial attitude and angular-velocity bounds. -/
theorem configError_le_of_closedLoop {m g kp kv kR kω αψ Ψbar : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    {I : Set ℝ} [OrdConnected I] (h0 : (0 : ℝ) ∈ I) (hI_nonneg : ∀ t ∈ I, 0 ≤ t)
    (hm : 0 < m) (hkR : 0 < kR) (hkω : 0 < kω) (hJ : J.PosDef)
    {p v pd pd1 pd2 Fd ω ωd ωd_dot : ℝ → Fin 3 → ℝ}
    {R Rd : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hODE : quadrotorODE m g J I p v R ω (fun t ↦ thrustControl (Fd t) (R t))
      (fun t ↦ torqueControl J kR kω (Rd t) (R t) (ω t) (ωd t) (ωd_dot t)))
    (hFd_def : ∀ t ∈ I, Fd t =
      desiredForce m g kp kv (posError (p t) (pd t)) (velError (v t) (pd1 t)) (pd2 t))
    (hFd_wd : ∀ t ∈ I, forceWellDefined (Fd t))
    (hRd_def : ∀ t ∈ I, Rd t = desiredAttitude (Fd t))
    (hpd : ∀ t ∈ I, HasDerivWithinAt pd (pd1 t) I t)
    (hpd1 : ∀ t ∈ I, HasDerivWithinAt pd1 (pd2 t) I t)
    (hRd_deriv : ∀ t ∈ I, ∀ i j,
      HasDerivWithinAt (fun s ↦ Rd s i j) ((Rd t * hatMap (ωd t)) i j) I t)
    (hωd_deriv : ∀ t ∈ I, HasDerivWithinAt ωd (ωd_dot t) I t)
    (hΨ0 : configError (Rd 0) (R 0) ≤ αψ * Ψbar)
    (heω0 : (1 / 2 : ℝ) * (angVelError (Rd 0) (R 0) (ωd 0) (ω 0) ⬝ᵥ
      (J *ᵥ angVelError (Rd 0) (R 0) (ωd 0) (ω 0))) ≤ kR * (1 - αψ) * Ψbar) :
    ∀ t ∈ I, configError (Rd t) (R t) ≤ Ψbar := by
  have hevol := errorDynamics_evolution hm hJ hODE hFd_def hFd_wd hRd_def hpd hpd1
    hRd_deriv hωd_deriv
  have hJ_symm : J.IsSymm := Matrix.isHermitian_iff_isSymm.mp hJ.isHermitian
  have hJJinv : J * J⁻¹ = 1 :=
    Matrix.mul_nonsing_inv J ((Matrix.isUnit_iff_isUnit_det J).mp hJ.isUnit)
  set V2tilde : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) * (angVelError (Rd s) (R s) (ωd s) (ω s) ⬝ᵥ
      (J *ᵥ angVelError (Rd s) (R s) (ωd s) (ω s))) + kR * configError (Rd s) (R s)
  set V2tilde' : ℝ → ℝ := fun s ↦
    -kω * (angVelError (Rd s) (R s) (ωd s) (ω s) ⬝ᵥ angVelError (Rd s) (R s) (ωd s) (ω s))
  have hderiv : ∀ s ∈ I, HasDerivWithinAt V2tilde (V2tilde' s) I s := by
    intro s hs
    obtain ⟨_, _, hΨ_d, _, heω_d⟩ := hevol s hs
    have hq := (hasDerivWithinAt_quadForm hJ_symm heω_d).const_mul (1 / 2 : ℝ)
    refine (hq.add (hΨ_d.const_mul kR)).congr_deriv ?_
    rw [Matrix.mulVec_mulVec, hJJinv, Matrix.one_mulVec]
    simp only [V2tilde', dotProduct_sub, dotProduct_neg, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (angVelError (Rd s) (R s) (ωd s) (ω s)) (rotError (Rd s) (R s))]
    ring
  have hineq : ∀ s ∈ I, V2tilde' s ≤ (0 : ℝ) * V2tilde s := by
    intro s _
    rw [zero_mul]; dsimp only [V2tilde']
    rw [← euclideanNorm_sq]
    nlinarith [sq_nonneg (euclideanNorm (angVelError (Rd s) (R s) (ωd s) (ω s)))]
  intro t ht
  have hgron := gronwall_le_on_interval h0 hI_nonneg continuousOn_const hderiv hineq ht
  rw [intervalIntegral.integral_zero, Real.exp_zero, mul_one] at hgron
  have h0_bound : V2tilde 0 ≤ kR * Ψbar := by
    have hkRΨ : kR * configError (Rd 0) (R 0) ≤ kR * (αψ * Ψbar) :=
      mul_le_mul_of_nonneg_left hΨ0 hkR.le
    dsimp only [V2tilde]; linarith
  have heω_nonneg : 0 ≤ (1 / 2 : ℝ) * (angVelError (Rd t) (R t) (ωd t) (ω t) ⬝ᵥ
      (J *ᵥ angVelError (Rd t) (R t) (ωd t) (ω t))) := by
    rw [dotProduct_mulVec_eq_euclideanNorm_posDefSqrt_sq hJ]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  have hkR_Ψ : kR * configError (Rd t) (R t) ≤ kR * Ψbar := by
    have hle : V2tilde t ≤ kR * Ψbar := hgron.trans h0_bound
    dsimp only [V2tilde] at hle
    linarith
  exact le_of_mul_le_mul_left hkR_Ψ hkR

/-- Closed-loop Lyapunov stability and trajectory-error decay bounds over an interval
$I \subseteq \mathbb{R}_+$ containing $0$. -/
theorem lyapunov_stability {m g kp kv kR kω c1 c2 αψ Ψbar : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    {aMax : Fin 3 → ℝ} {I : Set ℝ} [OrdConnected I]
    (h0 : (0 : ℝ) ∈ I) (hI_nonneg : ∀ t ∈ I, 0 ≤ t)
    (hm : 0 < m) (hkp : 0 < kp) (hkv : 0 < kv) (hkR : 0 < kR) (hkω : 0 < kω) (hJ : J.PosDef)
    (hΨbar : Ψbar ∈ Set.Ioo 0 2)
    (hc1 : validLyapC1 m kp kv c1) (hc2 : validLyapC2 J kR kω c2)
    {p v pd pd1 pd2 Fd ω ωd ωd_dot : ℝ → Fin 3 → ℝ}
    {R Rd : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hODE : quadrotorODE m g J I p v R ω (fun t ↦ thrustControl (Fd t) (R t))
      (fun t ↦ torqueControl J kR kω (Rd t) (R t) (ω t) (ωd t) (ωd_dot t)))
    (hFd_def : ∀ t ∈ I, Fd t =
      desiredForce m g kp kv (posError (p t) (pd t)) (velError (v t) (pd1 t)) (pd2 t))
    (hFd_wd : ∀ t ∈ I, forceWellDefined (Fd t))
    (hRd_def : ∀ t ∈ I, Rd t = desiredAttitude (Fd t))
    (hpd : ∀ t ∈ I, HasDerivWithinAt pd (pd1 t) I t)
    (hpd1 : ∀ t ∈ I, HasDerivWithinAt pd1 (pd2 t) I t)
    (hRd_deriv : ∀ t ∈ I, ∀ i j,
      HasDerivWithinAt (fun s ↦ Rd s i j) ((Rd t * hatMap (ωd t)) i j) I t)
    (hωd_deriv : ∀ t ∈ I, HasDerivWithinAt ωd (ωd_dot t) I t)
    (hAcc : ∀ t ∈ I, vecAbs (g • e3Vec + pd2 t) ≤ aMax)
    (hΨ0 : configError (Rd 0) (R 0) ≤ αψ * Ψbar)
    (heω0 : (1 / 2 : ℝ) * (angVelError (Rd 0) (R 0) (ωd 0) (ω 0) ⬝ᵥ
      (J *ᵥ angVelError (Rd 0) (R 0) (ωd 0) (ω 0))) ≤ kR * (1 - αψ) * Ψbar) :
    let β := lyapBeta J kR kω c2 Ψbar
    let α₀ := lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar
    let α₁ := lyapAlpha1 m kp kv c1 J kR c2 Ψbar
    let α₂ := lyapAlpha2 m kp c1 J kR c2 Ψbar aMax
    let V1 := fun t ↦ lyapV1 m kp c1 (posError (p t) (pd t)) (velError (v t) (pd1 t))
    let V2 := fun t ↦ lyapV2 J kR c2 (Rd t) (R t) (ωd t) (ω t)
    let V := fun t ↦ lyapV m kp c1 J kR c2 (posError (p t) (pd t)) (velError (v t) (pd1 t))
      (Rd t) (R t) (ωd t) (ω t)
    (lyapMatM1 m kp c1).PosDef ∧
      (lyapMatW1 m kp kv c1).PosDef ∧
      (lyapMatM21 J kR c2).PosDef ∧
      (lyapMatM22 J kR c2 Ψbar).PosDef ∧
      (lyapMatW2 J kR kω c2).PosDef ∧
      (∀ t ∈ I, configError (Rd t) (R t) ≤ Ψbar) ∧
      (∀ t ∈ I,
        let z2 := rotErrorVec (rotError (Rd t) (R t)) (angVelError (Rd t) (R t) (ωd t) (ω t))
        z2 ⬝ᵥ (lyapMatM21 J kR c2 *ᵥ z2) ≤ V2 t ∧
          V2 t ≤ z2 ⬝ᵥ (lyapMatM22 J kR c2 Ψbar *ᵥ z2)) ∧
      (∀ t ∈ I, V2 t ≤ V2 0 * Real.exp (-2 * β * t)) ∧
      (∀ t ∈ I, Real.sqrt (V t) ≤ lyapBoundL β α₀ α₁ α₂ (V1 0) (V2 0) t) := by
  intro β α₀ α₁ α₂ V1 V2 V
  have hM1 := posDef_lyapMatM1 hkp hc1
  have hW1 := posDef_lyapMatW1 hm hkp hkv hc1
  have hM21 := posDef_lyapMatM21 hJ hkR hc2
  have hM22 := posDef_lyapMatM22 hJ hkR hΨbar hc2
  have hW2 := posDef_lyapMatW2 hJ hkR hkω hc2
  have hβ_pos : 0 < β := lyapBeta_pos hJ hkR hkω hΨbar hc2
  have hα₁_nonneg : 0 ≤ α₁ := lyapAlpha1_nonneg m kp kv c1 J kR c2 Ψbar
  have hα₂_nonneg : 0 ≤ α₂ := lyapAlpha2_nonneg hm.le kp c1 J kR c2 Ψbar aMax
  have hΨ_le := configError_le_of_closedLoop h0 hI_nonneg hm hkR hkω hJ hODE hFd_def hFd_wd
    hRd_def hpd hpd1 hRd_deriv hωd_deriv hΨ0 heω0
  have hR_SO : ∀ t ∈ I, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    (quadrotorODE_iff.mp hODE).1
  have hRd_SO : ∀ t ∈ I, Rd t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun t ht ↦ by
    rw [hRd_def t ht]; exact desiredAttitude_mem_specialOrthogonalGroup (hFd_wd t ht)
  have hsand : ∀ t ∈ I,
      let z2 := rotErrorVec (rotError (Rd t) (R t)) (angVelError (Rd t) (R t) (ωd t) (ω t))
      z2 ⬝ᵥ (lyapMatM21 J kR c2 *ᵥ z2) ≤ V2 t ∧
        V2 t ≤ z2 ⬝ᵥ (lyapMatM22 J kR c2 Ψbar *ᵥ z2) :=
    fun t ht ↦ lyapV2_sandwich (hRd_SO t ht) (hR_SO t ht) hkR.le hΨbar.2 (hΨ_le t ht) (ωd t) (ω t)
  have hevol := errorDynamics_evolution hm hJ hODE hFd_def hFd_wd hRd_def hpd hpd1
    hRd_deriv hωd_deriv
  have hJ_symm : J.IsSymm := Matrix.isHermitian_iff_isSymm.mp hJ.isHermitian
  have hJinv_symm : J⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hJ.inv.isHermitian
  have hJJinv : J * J⁻¹ = 1 :=
    Matrix.mul_nonsing_inv J ((Matrix.isUnit_iff_isUnit_det J).mp hJ.isUnit)
  -- Derivative and exponential decay of V2
  set V2' : ℝ → ℝ := fun s ↦
    -kω * (angVelError (Rd s) (R s) (ωd s) (ω s) ⬝ᵥ angVelError (Rd s) (R s) (ωd s) (ω s)) +
      c2 * (((attitudeJacobian (Rd s) (R s) *ᵥ angVelError (Rd s) (R s) (ωd s) (ω s)) ⬝ᵥ
        angVelError (Rd s) (R s) (ωd s) (ω s)) +
        rotError (Rd s) (R s) ⬝ᵥ (J⁻¹ *ᵥ (-(kR • rotError (Rd s) (R s)) -
          kω • angVelError (Rd s) (R s) (ωd s) (ω s))))
  have hV2_deriv : ∀ s ∈ I, HasDerivWithinAt V2 (V2' s) I s := by
    intro s hs
    obtain ⟨_, _, hΨ_d, heR_d, heω_d⟩ := hevol s hs
    have hq := (hasDerivWithinAt_quadForm hJ_symm heω_d).const_mul (1 / 2 : ℝ)
    have hcross := (hasDerivWithinAt_dotProduct heR_d heω_d).const_mul c2
    have hfun : V2 = fun u ↦
        (1 / 2 : ℝ) * (angVelError (Rd u) (R u) (ωd u) (ω u) ⬝ᵥ
          (J *ᵥ angVelError (Rd u) (R u) (ωd u) (ω u))) +
          kR * configError (Rd u) (R u) +
          c2 * (rotError (Rd u) (R u) ⬝ᵥ angVelError (Rd u) (R u) (ωd u) (ω u)) :=
      funext fun _ ↦ lyapV2_def _ _ _ _ _ _ _
    rw [hfun]
    refine ((hq.add (hΨ_d.const_mul kR)).add hcross).congr_deriv ?_
    rw [Matrix.mulVec_mulVec, hJJinv, Matrix.one_mulVec]
    dsimp only [V2']
    simp only [dotProduct_sub, dotProduct_neg, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (angVelError (Rd s) (R s) (ωd s) (ω s)) (rotError (Rd s) (R s))]
    ring
  have hc2_pos : 0 < c2 := (validLyapC2_iff.mp hc2).1
  have hV2'_le : ∀ s ∈ I, V2' s ≤ (-2 * β) * V2 s := by
    intro s hs
    set eR := rotError (Rd s) (R s)
    set eω := angVelError (Rd s) (R s) (ωd s) (ω s)
    set z2 := stackVec6 eR eω
    have hC_norm := l2_opNorm_attitudeJacobian_le_one (hRd_SO s hs) (hR_SO s hs)
    have hCeω : (attitudeJacobian (Rd s) (R s) *ᵥ eω) ⬝ᵥ eω ≤ eω ⬝ᵥ eω := by
      calc (attitudeJacobian (Rd s) (R s) *ᵥ eω) ⬝ᵥ eω
          ≤ |(attitudeJacobian (Rd s) (R s) *ᵥ eω) ⬝ᵥ eω| := le_abs_self _
        _ ≤ euclideanNorm (attitudeJacobian (Rd s) (R s) *ᵥ eω) * euclideanNorm eω :=
            abs_dotProduct_le_euclideanNorm_mul_euclideanNorm _ _
        _ ≤ (‖attitudeJacobian (Rd s) (R s)‖ * euclideanNorm eω) * euclideanNorm eω :=
            mul_le_mul_of_nonneg_right
              (euclideanNorm_mulVec_le_l2_opNorm _ _) (euclideanNorm_nonneg _)
        _ ≤ (1 * euclideanNorm eω) * euclideanNorm eω :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_norm (euclideanNorm_nonneg _))
              (euclideanNorm_nonneg _)
        _ = eω ⬝ᵥ eω := by rw [one_mul, ← sq, euclideanNorm_sq]
    have hJinv_comm : eω ⬝ᵥ (J⁻¹ *ᵥ eR) = eR ⬝ᵥ (J⁻¹ *ᵥ eω) := by
      calc eω ⬝ᵥ (J⁻¹ *ᵥ eR) = eω ⬝ᵥ ((J⁻¹)ᵀ *ᵥ eR) := by rw [hJinv_symm.eq]
        _ = (eω ᵥ* (J⁻¹)ᵀ) ⬝ᵥ eR := Matrix.dotProduct_mulVec eω (J⁻¹)ᵀ eR
        _ = (J⁻¹ *ᵥ eω) ⬝ᵥ eR := by rw [Matrix.vecMul_transpose]
        _ = eR ⬝ᵥ (J⁻¹ *ᵥ eω) := dotProduct_comm _ _
    have hW2_quad : z2 ⬝ᵥ (lyapMatW2 J kR kω c2 *ᵥ z2) =
        c2 * kR * (eR ⬝ᵥ (J⁻¹ *ᵥ eR)) + c2 * kω * (eR ⬝ᵥ (J⁻¹ *ᵥ eω)) +
          (kω - c2) * (eω ⬝ᵥ eω) := by
      dsimp only [z2]
      rw [lyapMatW2_def, dotProduct_blockMat6_stackVec6]
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hJinv_comm]
      ring
    have h1 : V2' s ≤ -(z2 ⬝ᵥ (lyapMatW2 J kR kω c2 *ᵥ z2)) := by
      dsimp only [V2']
      simp only [Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_smul, dotProduct_sub,
        dotProduct_neg, dotProduct_smul, smul_eq_mul]
      rw [hW2_quad]
      nlinarith
    have h2 := minEigenvalue_conj_mul_posDefSqrt_sq_le hM22 hW2 z2
    rw [← dotProduct_mulVec_eq_euclideanNorm_posDefSqrt_sq hM22,
      ← dotProduct_mulVec_eq_euclideanNorm_posDefSqrt_sq hW2] at h2
    have h2β : minEigenvalue
        (posDefInvSqrt (lyapMatM22 J kR c2 Ψbar) * lyapMatW2 J kR kω c2 *
          posDefInvSqrt (lyapMatM22 J kR c2 Ψbar)) = 2 * β := by
      dsimp only [β]; rw [lyapBeta_def]; ring
    rw [h2β] at h2
    have hup : V2 s ≤ z2 ⬝ᵥ (lyapMatM22 J kR c2 Ψbar *ᵥ z2) := (hsand s hs).2
    nlinarith
  have hV2_exp : ∀ t ∈ I, V2 t ≤ V2 0 * Real.exp (-2 * β * t) := by
    intro t ht
    have hgr := gronwall_le_on_interval h0 hI_nonneg continuousOn_const hV2_deriv hV2'_le ht
    have hint : (∫ s in (0 : ℝ)..t, (-2 * β)) = -2 * β * t := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rwa [hint] at hgr
  -- Derivative and bound for V1 and V = V1 + V2
  have hm_ne : m ≠ 0 := hm.ne'
  set V1' : ℝ → ℝ := fun s ↦
    let ep := posError (p s) (pd s)
    let ev := velError (v s) (pd1 s)
    let ev' := -(1 / m) • (kp • ep + kv • ev - thrustMismatch (Fd s) (R s))
    kp * (ep ⬝ᵥ ev) + c1 * (ev ⬝ᵥ ev + ep ⬝ᵥ ev') + m * (ev ⬝ᵥ ev')
  have hV1_deriv : ∀ s ∈ I, HasDerivWithinAt V1 (V1' s) I s := by
    intro s hs
    obtain ⟨hep_d, hev_d, _, _, _⟩ := hevol s hs
    have hfun : V1 = fun u ↦
        (1 / 2 : ℝ) * kp * (posError (p u) (pd u) ⬝ᵥ posError (p u) (pd u)) +
          c1 * (posError (p u) (pd u) ⬝ᵥ velError (v u) (pd1 u)) +
          (1 / 2 : ℝ) * m * (velError (v u) (pd1 u) ⬝ᵥ velError (v u) (pd1 u)) :=
      funext fun _ ↦ lyapV1_eq _ _ _ _ _
    rw [hfun]
    have hd1 := (hasDerivWithinAt_dotProduct hep_d hep_d).const_mul ((1 / 2 : ℝ) * kp)
    have hd2 := (hasDerivWithinAt_dotProduct hep_d hev_d).const_mul c1
    have hd3 := (hasDerivWithinAt_dotProduct hev_d hev_d).const_mul ((1 / 2 : ℝ) * m)
    refine ((hd1.add hd2).add hd3).congr_deriv ?_
    dsimp only [V1']
    rw [dotProduct_comm (velError (v s) (pd1 s)) (posError (p s) (pd s)),
      dotProduct_comm (-(1 / m) • (kp • posError (p s) (pd s) + kv • velError (v s) (pd1 s) -
        thrustMismatch (Fd s) (R s))) (velError (v s) (pd1 s))]
    ring
  have hV1_nonneg : ∀ s ∈ I, 0 ≤ V1 s := fun s _ ↦ lyapV1_nonneg hM1 _ _
  have hV2_nonneg : ∀ s ∈ I, 0 ≤ V2 s :=
    fun s hs ↦ lyapV2_nonneg hM21 (hRd_SO s hs) (hR_SO s hs) hkR.le _ _
  have hV_nonneg : ∀ s ∈ I, 0 ≤ V s := fun s hs ↦ add_nonneg (hV1_nonneg s hs) (hV2_nonneg s hs)
  have hV_deriv : ∀ s ∈ I, HasDerivWithinAt V (V1' s + V2' s) I s := fun s hs ↦ by
    have hfun : V = fun u ↦ V1 u + V2 u := funext fun _ ↦ lyapV_def _ _ _ _ _ _ _ _ _ _ _ _
    rw [hfun]; exact (hV1_deriv s hs).add (hV2_deriv s hs)
  have hV_ineq : ∀ s ∈ I,
      V1' s + V2' s ≤
        -(α₀ - (α₁ * Real.sqrt (V2 0)) * Real.exp (-β * s)) * V s +
          (α₂ * Real.sqrt (V2 0)) * Real.exp (-β * s) * Real.sqrt (V s) := by
    intro s hs
    set ep := posError (p s) (pd s)
    set ev := velError (v s) (pd1 s)
    set z1 := stackVec6 ep ev
    set Δf := thrustMismatch (Fd s) (R s)
    have hV1'_alg : V1' s =
        -(z1 ⬝ᵥ (lyapMatW1 m kp kv c1 *ᵥ z1)) + Δf ⬝ᵥ ((c1 / m) • ep + ev) := by
      dsimp only [V1', z1]
      rw [lyapMatW1_def, dotProduct_blockMat6_stackVec6]
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_add,
        dotProduct_sub, smul_eq_mul]
      rw [dotProduct_comm ev ep, dotProduct_comm Δf ep, dotProduct_comm Δf ev]
      field_simp [hm_ne]; ring
    have hΔf_dot : Δf ⬝ᵥ ((c1 / m) • ep + ev) ≤
        euclideanNorm Δf * euclideanNorm ((c1 / m) • ep + ev) :=
      (le_abs_self _).trans (abs_dotProduct_le_euclideanNorm_mul_euclideanNorm _ _)
    have hΨ_desired : configError (desiredAttitude (Fd s)) (R s) ≤ Ψbar := by
      rw [← hRd_def s hs]; exact hΨ_le s hs
    have hΔf_norm : euclideanNorm Δf ≤
        euclideanNorm (Fd s) * (Real.sqrt (2 / (2 - Ψbar)) *
          euclideanNorm (rotError (Rd s) (R s))) := by
      simpa only [← hRd_def s hs] using
        euclideanNorm_thrustMismatch_le (hFd_wd s hs) (hR_SO s hs) hΨbar.2 hΨ_desired
    have hFd_norm : euclideanNorm (Fd s) ≤
        euclideanNorm (kp • ep + kv • ev) + m * euclideanNorm aMax := by
      rw [hFd_def s hs]; exact euclideanNorm_desiredForce_le hm.le (hAcc s hs)
    have hcomb1 := euclideanNorm_linearComb_le_sqrt_lyapV1 hM1 (c1 / m) 1 ep ev
    simp only [one_smul] at hcomb1
    have hcomb2 : euclideanNorm (kp • ep + kv • ev) ≤
        ‖blockRow3x6 (kp • 1) (kv • 1) * posDefInvSqrt (lyapMatM1 m kp c1)‖ *
          Real.sqrt (V1 s) := euclideanNorm_linearComb_le_sqrt_lyapV1 hM1 kp kv ep ev
    have heR_bound : euclideanNorm (rotError (Rd s) (R s)) ≤
        ‖blockRow3x6 1 0 * posDefInvSqrt (lyapMatM21 J kR c2)‖ * Real.sqrt (V2 s) :=
      euclideanNorm_rotError_le_sqrt_lyapV2 hM21 (hRd_SO s hs) (hR_SO s hs)
        hkR.le (ωd s) (ω s)
    have hsqrtV1_sq : Real.sqrt (V1 s) * Real.sqrt (V1 s) = V1 s :=
      Real.mul_self_sqrt (hV1_nonneg s hs)
    have haMax_nonneg : 0 ≤ euclideanNorm aMax := euclideanNorm_nonneg _
    have hpert : Δf ⬝ᵥ ((c1 / m) • ep + ev) ≤
        α₁ * V1 s * Real.sqrt (V2 s) + α₂ * Real.sqrt (V1 s) * Real.sqrt (V2 s) := by
      have hFd_eR : euclideanNorm Δf ≤
          (‖blockRow3x6 (kp • 1) (kv • 1) * posDefInvSqrt (lyapMatM1 m kp c1)‖ *
            Real.sqrt (V1 s) + m * euclideanNorm aMax) *
          (Real.sqrt (2 / (2 - Ψbar)) *
            (‖blockRow3x6 1 0 * posDefInvSqrt (lyapMatM21 J kR c2)‖ *
              Real.sqrt (V2 s))) := by
        have hF_nonneg : 0 ≤ euclideanNorm (kp • ep + kv • ev) + m * euclideanNorm aMax :=
          add_nonneg (euclideanNorm_nonneg _) (mul_nonneg hm.le haMax_nonneg)
        calc euclideanNorm Δf
            ≤ euclideanNorm (Fd s) * (Real.sqrt (2 / (2 - Ψbar)) *
                euclideanNorm (rotError (Rd s) (R s))) := hΔf_norm
          _ ≤ (euclideanNorm (kp • ep + kv • ev) + m * euclideanNorm aMax) *
                (Real.sqrt (2 / (2 - Ψbar)) *
                  (‖blockRow3x6 1 0 * posDefInvSqrt (lyapMatM21 J kR c2)‖ *
                    Real.sqrt (V2 s))) := by
              refine mul_le_mul hFd_norm
                (mul_le_mul_of_nonneg_left heR_bound (Real.sqrt_nonneg _))
                (mul_nonneg (Real.sqrt_nonneg _) (euclideanNorm_nonneg _)) hF_nonneg
          _ ≤ (‖blockRow3x6 (kp • 1) (kv • 1) * posDefInvSqrt (lyapMatM1 m kp c1)‖ *
                Real.sqrt (V1 s) + m * euclideanNorm aMax) *
                (Real.sqrt (2 / (2 - Ψbar)) *
                  (‖blockRow3x6 1 0 * posDefInvSqrt (lyapMatM21 J kR c2)‖ *
                    Real.sqrt (V2 s))) := by
              refine mul_le_mul_of_nonneg_right
                (add_le_add_left hcomb2 (m * euclideanNorm aMax))
                (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))
      calc Δf ⬝ᵥ ((c1 / m) • ep + ev)
          ≤ euclideanNorm Δf * euclideanNorm ((c1 / m) • ep + ev) := hΔf_dot
        _ ≤ ((‖blockRow3x6 (kp • 1) (kv • 1) * posDefInvSqrt (lyapMatM1 m kp c1)‖ *
              Real.sqrt (V1 s) + m * euclideanNorm aMax) *
              (Real.sqrt (2 / (2 - Ψbar)) *
                (‖blockRow3x6 1 0 * posDefInvSqrt (lyapMatM21 J kR c2)‖ *
                  Real.sqrt (V2 s)))) *
            (‖blockRow3x6 ((c1 / m) • 1) 1 * posDefInvSqrt (lyapMatM1 m kp c1)‖ *
              Real.sqrt (V1 s)) :=
            mul_le_mul hFd_eR hcomb1 (euclideanNorm_nonneg _) (mul_nonneg
              (add_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
                (mul_nonneg hm.le haMax_nonneg))
              (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))))
        _ = α₁ * (Real.sqrt (V1 s) * Real.sqrt (V1 s)) * Real.sqrt (V2 s) +
              α₂ * Real.sqrt (V1 s) * Real.sqrt (V2 s) := by
            dsimp only [α₁, α₂]; rw [lyapAlpha1_def, lyapAlpha2_def]; ring
        _ = α₁ * V1 s * Real.sqrt (V2 s) + α₂ * Real.sqrt (V1 s) * Real.sqrt (V2 s) := by
            rw [hsqrtV1_sq]
    have hW1_est := minEigenvalue_conj_mul_posDefSqrt_sq_le hM1 hW1 z1
    rw [← dotProduct_mulVec_eq_euclideanNorm_posDefSqrt_sq hM1,
      ← dotProduct_mulVec_eq_euclideanNorm_posDefSqrt_sq hW1] at hW1_est
    have hV1_eq : z1 ⬝ᵥ (lyapMatM1 m kp c1 *ᵥ z1) = V1 s := rfl
    rw [hV1_eq] at hW1_est
    have hα₀_le1 : α₀ ≤ minEigenvalue
        (posDefInvSqrt (lyapMatM1 m kp c1) * lyapMatW1 m kp kv c1 *
          posDefInvSqrt (lyapMatM1 m kp c1)) := by
      dsimp only [α₀]; rw [lyapAlpha0_def]; exact min_le_left _ _
    have hα₀_le2 : α₀ ≤ 2 * β := by
      dsimp only [α₀]; rw [lyapAlpha0_def]; exact min_le_right _ _
    have hV1_le_V : V1 s ≤ V s := le_add_of_nonneg_right (hV2_nonneg s hs)
    have hsqrtV1_le_V : Real.sqrt (V1 s) ≤ Real.sqrt (V s) := Real.sqrt_le_sqrt hV1_le_V
    have hsqrtV2_exp : Real.sqrt (V2 s) ≤ Real.sqrt (V2 0) * Real.exp (-β * s) := by
      calc Real.sqrt (V2 s)
          ≤ Real.sqrt (V2 0 * Real.exp (-2 * β * s)) := Real.sqrt_le_sqrt (hV2_exp s hs)
        _ = Real.sqrt (V2 0) * Real.sqrt (Real.exp (-2 * β * s)) :=
            Real.sqrt_mul (hV2_nonneg 0 h0) _
        _ = Real.sqrt (V2 0) * Real.exp (-β * s) := by
            rw [show -2 * β * s = (-β * s) + (-β * s) by ring, Real.exp_add,
              Real.sqrt_mul_self (Real.exp_pos _).le]
    have hterm1 : α₁ * V1 s * Real.sqrt (V2 s) ≤
        (α₁ * Real.sqrt (V2 0)) * Real.exp (-β * s) * V s := by
      calc α₁ * V1 s * Real.sqrt (V2 s)
          ≤ α₁ * V s * (Real.sqrt (V2 0) * Real.exp (-β * s)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hV1_le_V hα₁_nonneg) hsqrtV2_exp
              (Real.sqrt_nonneg _) (mul_nonneg hα₁_nonneg (hV_nonneg s hs))
        _ = (α₁ * Real.sqrt (V2 0)) * Real.exp (-β * s) * V s := by ring
    have hterm2 : α₂ * Real.sqrt (V1 s) * Real.sqrt (V2 s) ≤
        (α₂ * Real.sqrt (V2 0)) * Real.exp (-β * s) * Real.sqrt (V s) := by
      calc α₂ * Real.sqrt (V1 s) * Real.sqrt (V2 s)
          ≤ α₂ * Real.sqrt (V s) * (Real.sqrt (V2 0) * Real.exp (-β * s)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsqrtV1_le_V hα₂_nonneg) hsqrtV2_exp
              (Real.sqrt_nonneg _) (mul_nonneg hα₂_nonneg (Real.sqrt_nonneg _))
        _ = (α₂ * Real.sqrt (V2 0)) * Real.exp (-β * s) * Real.sqrt (V s) := by ring
    have hdiss : -(z1 ⬝ᵥ (lyapMatW1 m kp kv c1 *ᵥ z1)) + V2' s ≤ -α₀ * V s := by
      have hV_def : V s = V1 s + V2 s := rfl
      rw [hV_def]
      have h2V2 := hV2'_le s hs
      nlinarith [hV1_nonneg s hs, hV2_nonneg s hs]
    rw [hV1'_alg]
    linarith
  have hV_bound : ∀ t ∈ I, Real.sqrt (V t) ≤ lyapBoundL β α₀ α₁ α₂ (V1 0) (V2 0) t := by
    intro t ht
    have hbern := specific_bernoulli_sqrt_le_on_interval_nonneg h0 hI_nonneg
      (mul_nonneg hα₁_nonneg (Real.sqrt_nonneg _))
      (mul_nonneg hα₂_nonneg (Real.sqrt_nonneg _))
      hβ_pos hV_nonneg hV_deriv hV_ineq ht
    have hV0 : V 0 = V1 0 + V2 0 := rfl
    rw [hV0] at hbern
    refine hbern.trans_eq ?_
    rw [lyapBoundL_def, lyapBoundL1_def, lyapBoundL2_def]
    ring
  exact ⟨hM1, hW1, hM21, hM22, hW2, hΨ_le, hsand, hV2_exp, hV_bound⟩

end

end Papers.arxiv_2405_20502
