module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred S. Carasso, "Data assimilation in 2D
   incompressible Navier-Stokes equations, using a stabilized explicit $O(\Delta t)^2$ leapfrog
   finite difference scheme run backward in time", arXiv:2411.14617,
   https://arxiv.org/abs/2411.14617, DOI: https://doi.org/10.6028/NIST.TN.2299. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14617.LinearStability

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Linear Data Assimilation Bounds and Table 1 Verification

This module formalizes Section 5.1 (data assimilation error accumulation, Table 1, and the
$10\times$ time-horizon blowup) and an intended-domain non-vacuity witness on smooth Fourier modes
for `arXiv:2411.14617`.

## Main declarations

* `Papers.arxiv_2411_14617.assimK1`, `Papers.arxiv_2411_14617.assimK2`,
  `Papers.arxiv_2411_14617.assimK3`, `Papers.arxiv_2411_14617.assimK3Paper`,
  `Papers.arxiv_2411_14617.assimK4`: data assimilation error-amplification constants
  $K_1, K_2, K_3, K_4$ (sharp $(12\lambda_J)^{-1}$ and printed $(24\lambda_J)^{-1}$ variants).
* `Papers.arxiv_2411_14617.swapVec2L2`,
  `Papers.arxiv_2411_14617.dataAssimilation_backward_error`,
  `Papers.arxiv_2411_14617.dataAssimilation_forward_error`,
  `Papers.arxiv_2411_14617.dataAssimilation_forward_error_of_backward`,
  `Papers.arxiv_2411_14617.dataAssimilation_total_error`,
  `Papers.arxiv_2411_14617.dataAssimilation_total_error_of_backward`: backward, forward, and
  end-to-end total data-assimilation error bounds.
* `Papers.arxiv_2411_14617.table1_numerical_bounds`: Table 1 numerical parameter verification
  ($T = 10^{-5}$, $|\Delta t| = 5 \times 10^{-8}$, $p = 3.25$, $\lambda_J = 3.8 \times 10^4$) and
  the $10\times$ time-horizon amplification bound $1 + K_1(10T)^2 \approx 1.6 \times 10^{13}$.
* `Papers.arxiv_2411_14617.linOpSymbol_le_of_advection_bound`,
  `Papers.arxiv_2411_14617.dataAssimilation_nonvacuity_witness`: sufficient spectral cutoff
  criterion and joint intended-domain inhabitation witness.

## Source correspondence

* Eq. (53) `\label{eq:3.055}`, Eq. (54) `\label{eq:3.056}`, Eq. (55) `\label{eq:3.057}`, Eq. (56)
  `\label{eq:3.058}`, Table 1: `assimK1`, `assimK2`, `assimK3`, `assimK3Paper`, `assimK4`,
  `dataAssimilation_backward_error`, `dataAssimilation_forward_error`,
  `dataAssimilation_forward_error_of_backward`, `dataAssimilation_total_error`,
  `dataAssimilation_total_error_of_backward`, `table1_numerical_bounds`.
* `\label{eq:3.005}` (sufficient condition): `linOpSymbol_le_of_advection_bound`.

## Formalization Notes

See `Papers/arxiv_2411_14617/LinearErrata.lean` and `Papers/arxiv_2411_14617/README.md`
(`## Formalization Notes`) for explicit counterexamples to the printed constants $1/6$ in Eq.
(25) and Eq. (43), unsquared $B$ in Eq. (45), and $(24\lambda_J)^{-1}$ in Eq. (46), Eq. (51),
and Eq. (53).
-/

public section

noncomputable section

open MeasureTheory Complex Filter UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace ContDiff

namespace Papers.arxiv_2411_14617

/-! ### 1. Data Assimilation Constants and Error Propagation (Section 5.1) -/

section DataAssimilationBounds

/-- Exponential growth factor $K_1 = \exp(4 \lambda_J T)$ over horizon $[0, T]$. -/
def assimK1 (lamJ T : ℝ) : ℝ := Real.exp (4 * lamJ * T)

theorem assimK1_def (lamJ T : ℝ) : assimK1 lamJ T = Real.exp (4 * lamJ * T) := by rfl

theorem assimK1_pos (lamJ T : ℝ) : 0 < assimK1 lamJ T := Real.exp_pos _

theorem assimK1_ge_one {lamJ T : ℝ} (hlam : 0 ≤ lamJ) (hT : 0 ≤ T) :
    1 ≤ assimK1 lamJ T := by
  rw [assimK1_def, Real.one_le_exp_iff]
  positivity

/-- Stabilization-penalty coefficient $K_2 = \sqrt{3} B \lambda_J^{-p} (K_1 - 1)$. -/
def assimK2 (B lamJ p T : ℝ) : ℝ :=
  Real.sqrt 3 * B * lamJ ^ (-p) * (assimK1 lamJ T - 1)

theorem assimK2_def (B lamJ p T : ℝ) :
    assimK2 B lamJ p T = Real.sqrt 3 * B * lamJ ^ (-p) * (assimK1 lamJ T - 1) := by rfl

theorem assimK2_nonneg {B lamJ : ℝ} (p : ℝ) {T : ℝ}
    (hB : 0 ≤ B) (hlam : 0 ≤ lamJ) (hT : 0 ≤ T) :
    0 ≤ assimK2 B lamJ p T := by
  rw [assimK2_def]
  have hK1 : 0 ≤ assimK1 lamJ T - 1 := sub_nonneg.mpr (assimK1_ge_one hlam hT)
  have hrp : 0 ≤ lamJ ^ (-p) := Real.rpow_nonneg hlam _
  positivity

/-- Sharp truncation-error coefficient $K_3 = (12 \lambda_J)^{-1} (\Delta t)^2 (K_1 - 1)$. -/
def assimK3 (lamJ dt T : ℝ) : ℝ :=
  (12 * lamJ)⁻¹ * dt ^ 2 * (assimK1 lamJ T - 1)

theorem assimK3_def (lamJ dt T : ℝ) :
    assimK3 lamJ dt T = (12 * lamJ)⁻¹ * dt ^ 2 * (assimK1 lamJ T - 1) := by rfl

theorem assimK3_nonneg {lamJ : ℝ} (dt : ℝ) {T : ℝ} (hlam : 0 ≤ lamJ) (hT : 0 ≤ T) :
    0 ≤ assimK3 lamJ dt T := by
  rw [assimK3_def]
  have hK1 : 0 ≤ assimK1 lamJ T - 1 := sub_nonneg.mpr (assimK1_ge_one hlam hT)
  positivity

/-- Printed source truncation coefficient $(24 \lambda_J)^{-1} (\Delta t)^2 (K_1 - 1)$
(strictly half of `assimK3`). -/
def assimK3Paper (lamJ dt T : ℝ) : ℝ :=
  (24 * lamJ)⁻¹ * dt ^ 2 * (assimK1 lamJ T - 1)

theorem assimK3Paper_def (lamJ dt T : ℝ) :
    assimK3Paper lamJ dt T = (24 * lamJ)⁻¹ * dt ^ 2 * (assimK1 lamJ T - 1) := by rfl

theorem assimK3Paper_lt_assimK3 {lamJ dt T : ℝ}
    (hlam : 0 < lamJ) (hdt : dt ≠ 0) (hT : 0 < T) :
    assimK3Paper lamJ dt T < assimK3 lamJ dt T := by
  rw [assimK3Paper_def, assimK3_def]
  have hK1_pos : 0 < assimK1 lamJ T - 1 := by
    rw [assimK1_def, sub_pos, Real.one_lt_exp_iff]
    positivity
  have hdt2 : 0 < dt ^ 2 := sq_pos_of_ne_zero hdt
  have hinv : (24 * lamJ)⁻¹ < (12 * lamJ)⁻¹ :=
    inv_strictAnti₀ (by positivity) (by linarith)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hinv hdt2) hK1_pos

/-- Combined discretization and stabilization penalty
$K_4 = K_2 |||P\omega|||_{2,\infty} + K_3 |||\omega_{ttt}|||_{2,\infty}$. -/
def assimK4 (ν a b p T dt lamJ : ℝ) (S : ExactLinSol ν a b p T) : ℝ :=
  assimK2 (sharpB ν a b p T dt S) lamJ p T *
      supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) +
    assimK3 lamJ dt T * supL2Norm T S.thirdDeriv

theorem assimK4_def (ν a b p T dt lamJ : ℝ) (S : ExactLinSol ν a b p T) :
    assimK4 ν a b p T dt lamJ S =
      assimK2 (sharpB ν a b p T dt S) lamJ p T *
          supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) +
        assimK3 lamJ dt T * supL2Norm T S.thirdDeriv := by rfl

theorem assimK4_nonneg {ν a b p T dt lamJ : ℝ} (hlam : 0 ≤ lamJ) (hT : 0 ≤ T)
    (S : ExactLinSol ν a b p T) : 0 ≤ assimK4 ν a b p T dt lamJ S := by
  rw [assimK4_def]
  have hK2 := assimK2_nonneg p (sharpB_nonneg ν a b p T dt S) hlam hT
  have hK3 := assimK3_nonneg dt hlam hT
  have h1 := supL2Norm_nonneg T (fun s ↦ powerOp ν p (S.traj s))
  have h2 := supL2Norm_nonneg T S.thirdDeriv
  positivity

@[simp]
theorem assimK4_neg (ν a b p T dt lamJ : ℝ) (S : ExactLinSol ν a b p T) :
    assimK4 ν a b p T (-dt) lamJ S = assimK4 ν a b p T dt lamJ S := by
  simp [assimK4_def, assimK3_def]

/-- Reverses the two components $(W_1, W_2) \mapsto (W_2, W_1)$ of a `Vec2L2` state vector,
matching the reversal between terminal backward data $[\omega(|\Delta t|), \omega(0)]^T$ and
initial forward data $[\omega(0), \omega(|\Delta t|)]^T$. -/
def swapVec2L2 (W : Vec2L2) : Vec2L2 := WithLp.toLp 2 (W.snd, W.fst)

@[simp]
theorem swapVec2L2_fst (W : Vec2L2) : (swapVec2L2 W).fst = W.snd := by rfl

@[simp]
theorem swapVec2L2_snd (W : Vec2L2) : (swapVec2L2 W).snd = W.fst := by rfl

@[simp]
theorem norm_swapVec2L2 (W : Vec2L2) : ‖swapVec2L2 W‖ = ‖W‖ := by
  have hsq : ‖swapVec2L2 W‖ ^ 2 = ‖W‖ ^ 2 := by
    rw [vec2L2_norm_sq, vec2L2_norm_sq, swapVec2L2_fst, swapVec2L2_snd, add_comm]
  nlinarith [norm_nonneg (swapVec2L2 W), norm_nonneg W]

theorem swapVec2L2_sub (W₁ W₂ : Vec2L2) :
    swapVec2L2 W₁ - swapVec2L2 W₂ = swapVec2L2 (W₁ - W₂) := by
  apply WithLp.ofLp_injective
  ext1 <;> simp

theorem swapVec2L2_exactLeapfrogVec_eq_init {ν a b p T dt_b : ℝ}
    (S : ExactLinSol ν a b p T) {N : ℕ} (hdt_b : dt_b < 0)
    (hT : T = ((N : ℝ) + 1) * |dt_b|) :
    swapVec2L2 (exactLeapfrogVec S dt_b (N + 1)) = exactLeapfrogVec S (-dt_b) 1 := by
  have hdt_f : 0 ≤ -dt_b := by linarith
  apply WithLp.ofLp_injective
  ext1
  · simp only [WithLp.ofLp_fst, swapVec2L2_fst, exactLeapfrogVec_snd, exactLeapfrogVec_fst]
    congr 1
    rw [leapfrogTime_of_neg T hdt_b, leapfrogTime_of_nonneg T hdt_f, Nat.sub_self, Nat.cast_zero,
      zero_mul, hT]
    push_cast
    ring
  · simp only [WithLp.ofLp_snd, swapVec2L2_snd, exactLeapfrogVec_fst, exactLeapfrogVec_snd,
      Nat.add_sub_cancel]
    congr 1
    rw [leapfrogTime_of_neg T hdt_b, leapfrogTime_of_nonneg T hdt_f, Nat.cast_one, one_mul,
      abs_of_neg hdt_b, hT, abs_of_neg hdt_b]
    ring

/-- Backward data-assimilation error bound $\|E_{\mathrm{back}}\|_2 \le \delta K_1 + K_4$ over
horizon $[0, T]$. -/
theorem dataAssimilation_backward_error {ν γ dt p a b T : ℝ} {J : ℕ}
    (hν : 0 < ν) (hp : 1 < p) (hJ_pos : 0 < J)
    (hJ : (∀ k : Fin 2 → ℤ, freqNormSq k ≤ (J : ℝ) → ‖linOpSymbol ν a b k‖ ≤ 2 * lambdaJ ν J) ∧
      (∀ k : Fin 2 → ℤ, (J : ℝ) < freqNormSq k → ‖linOpSymbol ν a b k‖ ≤ 2 * eigenval ν k))
    (hγ_pos : 0 < γ) (hγ_eq : γ = 4 * (lambdaJ ν J) ^ (1 - p))
    (hdt : dt < 0) (S : ExactLinSol ν a b p T) {n : ℕ}
    (hnT : ((n : ℝ) + 1) * |dt| ≤ T) {V1 : Vec2L2} {δ : ℝ}
    (hδ : ‖exactLeapfrogVec S dt 1 - V1‖ ≤ δ) :
    ‖exactLeapfrogVec S dt (n + 1) -
        stabilizedLeapfrogVec ν γ dt p a b hν hγ_pos hdt.ne hp V1 (n + 1)‖ ≤
      δ * assimK1 (lambdaJ ν J) T + assimK4 ν a b p T dt (lambdaJ ν J) S := by
  have hbase := backward_error_bound hν hp hJ_pos hJ hγ_pos hγ_eq hdt S hnT hδ
  have hlamJ_pos := lambdaJ_pos hν hJ_pos
  have hnt_le : (n : ℝ) * |dt| ≤ T :=
    (by nlinarith [abs_nonneg dt] : (n : ℝ) * |dt| ≤ ((n : ℝ) + 1) * |dt|).trans hnT
  have hexp_le : Real.exp (4 * (n : ℝ) * |dt| * lambdaJ ν J) ≤ assimK1 (lambdaJ ν J) T := by
    rw [assimK1_def]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [hlamJ_pos]
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hB := sharpB_nonneg ν a b p T dt S
  have hsup1 := supL2Norm_nonneg T (fun s ↦ powerOp ν p (S.traj s))
  have hsup2 := supL2Norm_nonneg T S.thirdDeriv
  have hrpow : 0 ≤ (lambdaJ ν J) ^ (-p) := Real.rpow_nonneg hlamJ_pos.le _
  calc ‖exactLeapfrogVec S dt (n + 1) -
          stabilizedLeapfrogVec ν γ dt p a b hν hγ_pos hdt.ne hp V1 (n + 1)‖
      ≤ Real.sqrt 3 * sharpB ν a b p T dt S * (lambdaJ ν J) ^ (-p) *
            (Real.exp (4 * (n : ℝ) * |dt| * lambdaJ ν J) - 1) *
            supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) +
          (12 * lambdaJ ν J)⁻¹ * dt ^ 2 *
            (Real.exp (4 * (n : ℝ) * |dt| * lambdaJ ν J) - 1) * supL2Norm T S.thirdDeriv +
          δ * Real.exp (4 * (n : ℝ) * |dt| * lambdaJ ν J) := hbase
    _ ≤ Real.sqrt 3 * sharpB ν a b p T dt S * (lambdaJ ν J) ^ (-p) *
            (assimK1 (lambdaJ ν J) T - 1) * supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) +
          (12 * lambdaJ ν J)⁻¹ * dt ^ 2 *
            (assimK1 (lambdaJ ν J) T - 1) * supL2Norm T S.thirdDeriv +
          δ * assimK1 (lambdaJ ν J) T := by gcongr
    _ = δ * assimK1 (lambdaJ ν J) T + assimK4 ν a b p T dt (lambdaJ ν J) S := by
          rw [assimK4_def, assimK2_def, assimK3_def]
          ring

/-- Forward re-assimilation error bound $\|E(T)\|_2 \le K_1 (\delta K_1 + K_4) + K_4$ from an
initial pair $V_1^{\mathrm{fwd}}$ whose $L^2$ error is at most $\delta K_1 + K_4$. -/
theorem dataAssimilation_forward_error {ν γ dt p a b T : ℝ} {J : ℕ}
    (hν : 0 < ν) (hp : 1 < p) (hJ_pos : 0 < J)
    (hJ : (∀ k : Fin 2 → ℤ, freqNormSq k ≤ (J : ℝ) → ‖linOpSymbol ν a b k‖ ≤ 2 * lambdaJ ν J) ∧
      (∀ k : Fin 2 → ℤ, (J : ℝ) < freqNormSq k → ‖linOpSymbol ν a b k‖ ≤ 2 * eigenval ν k))
    (hγ_pos : 0 < γ) (hγ_eq : γ = 4 * (lambdaJ ν J) ^ (1 - p))
    (hdt : 0 < dt) (S : ExactLinSol ν a b p T) {n : ℕ} (hn : 1 ≤ n)
    (hnT : (n : ℝ) * dt ≤ T) {V1 : Vec2L2} {δ : ℝ}
    (hinit : ‖exactLeapfrogVec S dt 1 - V1‖ ≤
      δ * assimK1 (lambdaJ ν J) T + assimK4 ν a b p T dt (lambdaJ ν J) S) :
    ‖exactLeapfrogVec S dt n -
        stabilizedLeapfrogVec ν γ dt p a b hν hγ_pos hdt.ne' hp V1 n‖ ≤
      assimK1 (lambdaJ ν J) T *
          (δ * assimK1 (lambdaJ ν J) T + assimK4 ν a b p T dt (lambdaJ ν J) S) +
        assimK4 ν a b p T dt (lambdaJ ν J) S := by
  have hbase := forward_error_bound hν hp hJ_pos hJ hγ_pos hγ_eq hdt S V1 hn hnT
  have hlamJ_pos := lambdaJ_pos hν hJ_pos
  have hexp_le : Real.exp (4 * lambdaJ ν J * ((n : ℝ) * dt)) ≤ assimK1 (lambdaJ ν J) T := by
    rw [assimK1_def]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnT (by positivity))
  have hB := sharpB_nonneg ν a b p T dt S
  have hsup1 := supL2Norm_nonneg T (fun s ↦ powerOp ν p (S.traj s))
  have hsup2 := supL2Norm_nonneg T S.thirdDeriv
  have hrpow : 0 ≤ (lambdaJ ν J) ^ (-p) := Real.rpow_nonneg hlamJ_pos.le _
  have hinit0 : 0 ≤ δ * assimK1 (lambdaJ ν J) T + assimK4 ν a b p T dt (lambdaJ ν J) S :=
    (norm_nonneg _).trans hinit
  calc ‖exactLeapfrogVec S dt n -
          stabilizedLeapfrogVec ν γ dt p a b hν hγ_pos hdt.ne' hp V1 n‖
      ≤ Real.exp (4 * lambdaJ ν J * ((n : ℝ) * dt)) * ‖exactLeapfrogVec S dt 1 - V1‖ +
          Real.sqrt 3 * sharpB ν a b p T dt S * (lambdaJ ν J) ^ (-p) *
            (Real.exp (4 * lambdaJ ν J * ((n : ℝ) * dt)) - 1) *
            supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) +
          (12 * lambdaJ ν J)⁻¹ * dt ^ 2 *
            (Real.exp (4 * lambdaJ ν J * ((n : ℝ) * dt)) - 1) * supL2Norm T S.thirdDeriv := hbase
    _ ≤ assimK1 (lambdaJ ν J) T *
            (δ * assimK1 (lambdaJ ν J) T + assimK4 ν a b p T dt (lambdaJ ν J) S) +
          Real.sqrt 3 * sharpB ν a b p T dt S * (lambdaJ ν J) ^ (-p) *
            (assimK1 (lambdaJ ν J) T - 1) * supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) +
          (12 * lambdaJ ν J)⁻¹ * dt ^ 2 *
            (assimK1 (lambdaJ ν J) T - 1) * supL2Norm T S.thirdDeriv := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul hexp_le hinit (norm_nonneg _) (assimK1_pos _ _).le
          · gcongr
          · gcongr
    _ = assimK1 (lambdaJ ν J) T *
            (δ * assimK1 (lambdaJ ν J) T + assimK4 ν a b p T dt (lambdaJ ν J) S) +
          assimK4 ν a b p T dt (lambdaJ ν J) S := by
          rw [assimK4_def, assimK2_def, assimK3_def]
          ring

/-- End-to-end backward-then-forward data-assimilation error bound when the forward run starts
from the component-swapped terminal backward state at $t = 0$ with matching time step
$\Delta t_{\mathrm{fwd}} = -\Delta t_{\mathrm{back}} = T / (N + 1)$. -/
theorem dataAssimilation_forward_error_of_backward {ν γ dt_b p a b T : ℝ} {J N : ℕ}
    (hν : 0 < ν) (hp : 1 < p) (hJ_pos : 0 < J)
    (hJ : (∀ k : Fin 2 → ℤ, freqNormSq k ≤ (J : ℝ) → ‖linOpSymbol ν a b k‖ ≤ 2 * lambdaJ ν J) ∧
      (∀ k : Fin 2 → ℤ, (J : ℝ) < freqNormSq k → ‖linOpSymbol ν a b k‖ ≤ 2 * eigenval ν k))
    (hγ_pos : 0 < γ) (hγ_eq : γ = 4 * (lambdaJ ν J) ^ (1 - p))
    (hdt_b : dt_b < 0) (hT : T = ((N : ℝ) + 1) * |dt_b|) (S : ExactLinSol ν a b p T)
    {V1_b : Vec2L2} {δ : ℝ} (hδ : ‖exactLeapfrogVec S dt_b 1 - V1_b‖ ≤ δ) :
    let dt_f : ℝ := -dt_b
    let V1_f : Vec2L2 :=
      swapVec2L2 (stabilizedLeapfrogVec ν γ dt_b p a b hν hγ_pos hdt_b.ne hp V1_b (N + 1))
    ‖exactLeapfrogVec S dt_f (N + 1) -
        stabilizedLeapfrogVec ν γ dt_f p a b hν hγ_pos (neg_pos.mpr hdt_b).ne' hp V1_f (N + 1)‖ ≤
      assimK1 (lambdaJ ν J) T *
          (δ * assimK1 (lambdaJ ν J) T + assimK4 ν a b p T dt_b (lambdaJ ν J) S) +
        assimK4 ν a b p T dt_b (lambdaJ ν J) S := by
  dsimp only
  have hdt_f : 0 < -dt_b := neg_pos.mpr hdt_b
  have hback := dataAssimilation_backward_error hν hp hJ_pos hJ hγ_pos hγ_eq hdt_b S
    (le_of_eq hT.symm) hδ
  have hinit : ‖exactLeapfrogVec S (-dt_b) 1 - swapVec2L2
        (stabilizedLeapfrogVec ν γ dt_b p a b hν hγ_pos hdt_b.ne hp V1_b (N + 1))‖ ≤
      δ * assimK1 (lambdaJ ν J) T + assimK4 ν a b p T (-dt_b) (lambdaJ ν J) S := by
    rw [← swapVec2L2_exactLeapfrogVec_eq_init S hdt_b hT, swapVec2L2_sub, norm_swapVec2L2,
      assimK4_neg]
    exact hback
  have hnT_f : ((N + 1 : ℕ) : ℝ) * (-dt_b) ≤ T := by
    rw [hT, abs_of_neg hdt_b]
    push_cast
    exact le_rfl
  simpa only [assimK4_neg] using
    dataAssimilation_forward_error hν hp hJ_pos hJ hγ_pos hγ_eq hdt_f S (Nat.succ_pos N)
      hnT_f hinit

/-- Total data assimilation discrepancy $\|E(T)\|_2 + \delta \le \delta (1 + K_1^2) +
K_4 (1 + K_1)$ against the target data at time $T$. -/
theorem dataAssimilation_total_error {ν γ dt p a b T : ℝ} {J : ℕ}
    (hν : 0 < ν) (hp : 1 < p) (hJ_pos : 0 < J)
    (hJ : (∀ k : Fin 2 → ℤ, freqNormSq k ≤ (J : ℝ) → ‖linOpSymbol ν a b k‖ ≤ 2 * lambdaJ ν J) ∧
      (∀ k : Fin 2 → ℤ, (J : ℝ) < freqNormSq k → ‖linOpSymbol ν a b k‖ ≤ 2 * eigenval ν k))
    (hγ_pos : 0 < γ) (hγ_eq : γ = 4 * (lambdaJ ν J) ^ (1 - p))
    (hdt : 0 < dt) (S : ExactLinSol ν a b p T) {n : ℕ} (hn : 1 ≤ n)
    (hnT : (n : ℝ) * dt ≤ T) {V1 : Vec2L2} {δ : ℝ}
    (hinit : ‖exactLeapfrogVec S dt 1 - V1‖ ≤
      δ * assimK1 (lambdaJ ν J) T + assimK4 ν a b p T dt (lambdaJ ν J) S) :
    ‖exactLeapfrogVec S dt n -
        stabilizedLeapfrogVec ν γ dt p a b hν hγ_pos hdt.ne' hp V1 n‖ + δ ≤
      δ * (1 + assimK1 (lambdaJ ν J) T ^ 2) +
        assimK4 ν a b p T dt (lambdaJ ν J) S * (1 + assimK1 (lambdaJ ν J) T) := by
  have hfwd := dataAssimilation_forward_error hν hp hJ_pos hJ hγ_pos hγ_eq hdt S hn hnT hinit
  linarith

/-- End-to-end backward-then-forward total data-assimilation discrepancy bound
$\|\mathrm{swap}(\tilde{V}_b^1) - \tilde{V}_f^{N+1}\|_2 \le \delta (1 + K_1^2) + K_4 (1 + K_1)$
against the noisy terminal data at time $T$ when $\Delta t_{\mathrm{fwd}} =
-\Delta t_{\mathrm{back}} = T / (N + 1)$. -/
theorem dataAssimilation_total_error_of_backward {ν γ dt_b p a b T : ℝ} {J N : ℕ}
    (hν : 0 < ν) (hp : 1 < p) (hJ_pos : 0 < J)
    (hJ : (∀ k : Fin 2 → ℤ, freqNormSq k ≤ (J : ℝ) → ‖linOpSymbol ν a b k‖ ≤ 2 * lambdaJ ν J) ∧
      (∀ k : Fin 2 → ℤ, (J : ℝ) < freqNormSq k → ‖linOpSymbol ν a b k‖ ≤ 2 * eigenval ν k))
    (hγ_pos : 0 < γ) (hγ_eq : γ = 4 * (lambdaJ ν J) ^ (1 - p))
    (hdt_b : dt_b < 0) (hT : T = ((N : ℝ) + 1) * |dt_b|) (S : ExactLinSol ν a b p T)
    {V1_b : Vec2L2} {δ : ℝ} (hδ : ‖exactLeapfrogVec S dt_b 1 - V1_b‖ ≤ δ) :
    let dt_f : ℝ := -dt_b
    let V1_f : Vec2L2 :=
      swapVec2L2 (stabilizedLeapfrogVec ν γ dt_b p a b hν hγ_pos hdt_b.ne hp V1_b (N + 1))
    ‖swapVec2L2 V1_b -
        stabilizedLeapfrogVec ν γ dt_f p a b hν hγ_pos (neg_pos.mpr hdt_b).ne' hp V1_f (N + 1)‖ ≤
      δ * (1 + assimK1 (lambdaJ ν J) T ^ 2) +
        assimK4 ν a b p T dt_b (lambdaJ ν J) S * (1 + assimK1 (lambdaJ ν J) T) := by
  dsimp only
  have hdt_f : 0 ≤ -dt_b := by linarith
  have hswap_term : swapVec2L2 (exactLeapfrogVec S dt_b 1) =
    exactLeapfrogVec S (-dt_b) (N + 1) := by
    apply WithLp.ofLp_injective
    ext1
    · simp only [WithLp.ofLp_fst, swapVec2L2_fst, exactLeapfrogVec_snd, exactLeapfrogVec_fst,
        Nat.add_sub_cancel]
      congr 1
      rw [leapfrogTime_of_neg T hdt_b, leapfrogTime_of_nonneg T hdt_f, Nat.cast_one, one_mul,
        hT, abs_of_neg hdt_b]
      ring
    · simp only [WithLp.ofLp_snd, swapVec2L2_snd, exactLeapfrogVec_fst, exactLeapfrogVec_snd,
        Nat.sub_self]
      congr 1
      rw [leapfrogTime_of_neg T hdt_b, leapfrogTime_of_nonneg T hdt_f, Nat.cast_zero, zero_mul,
        sub_zero, hT, abs_of_neg hdt_b]
      push_cast
      ring
  have hfwd := dataAssimilation_forward_error_of_backward hν hp hJ_pos hJ hγ_pos hγ_eq hdt_b hT S hδ
  dsimp only at hfwd
  set VfN := stabilizedLeapfrogVec ν γ (-dt_b) p a b hν hγ_pos (neg_pos.mpr hdt_b).ne' hp
    (swapVec2L2 (stabilizedLeapfrogVec ν γ dt_b p a b hν hγ_pos hdt_b.ne hp V1_b (N + 1))) (N + 1)
  have htri : ‖swapVec2L2 V1_b - VfN‖ ≤
      ‖swapVec2L2 V1_b - swapVec2L2 (exactLeapfrogVec S dt_b 1)‖ +
        ‖exactLeapfrogVec S (-dt_b) (N + 1) - VfN‖ := by
    rw [show swapVec2L2 V1_b - VfN =
        (swapVec2L2 V1_b - swapVec2L2 (exactLeapfrogVec S dt_b 1)) +
          (exactLeapfrogVec S (-dt_b) (N + 1) - VfN) by rw [hswap_term]; abel]
    exact norm_add_le _ _
  have h1 : ‖swapVec2L2 V1_b - swapVec2L2 (exactLeapfrogVec S dt_b 1)‖ ≤ δ := by
    rw [swapVec2L2_sub, norm_swapVec2L2, norm_sub_rev]
    exact hδ
  linarith

end DataAssimilationBounds

/-! ### 2. Table 1 Numerical Verification (Section 5.1) -/

section Table1

/-- Table 1 numerical bounds and $10\times$ time-horizon amplification estimate:
for $T = 10^{-5}$, $|\Delta t| = 5 \times 10^{-8}$, $p = 3.25$, $\lambda_J = 3.8 \times 10^4$, and
$B = 1$, we have $K_1 < 4.6$, $\lambda_J^{-p} < 1.31 \times 10^{-15}$, $K_2 < 8.2 \times 10^{-15}$,
printed $K_3^{\mathrm{paper}} < 1.1 \times 10^{-20} < K_3^{\mathrm{sharp}}$,
$1 + K_1^2 < 22$, and $1.5 \times 10^{13} < 1 + K_1(10T)^2 < 1.65 \times 10^{13}$. -/
theorem table1_numerical_bounds :
    let T : ℝ := 1e-5; let dt : ℝ := 5e-8; let p : ℝ := 3.25; let lamJ : ℝ := 3.8e4
    assimK1 lamJ T < 4.6 ∧
      lamJ ^ (-p) < 1.31e-15 ∧
      assimK2 1 lamJ p T < 8.2e-15 ∧
      assimK3Paper lamJ dt T < 1.1e-20 ∧
      1.1e-20 < assimK3 lamJ dt T ∧
      1 + assimK1 lamJ T ^ 2 < 22 ∧
      1.5e13 < 1 + assimK1 lamJ (10 * T) ^ 2 ∧
      1 + assimK1 lamJ (10 * T) ^ 2 < 1.65e13 := by
  dsimp only
  have hexp038 := Real.exp_bound (x := (0.38 : ℝ)) (by norm_num) (n := 8) (by norm_num)
  have hsum_038 : ∑ m ∈ Finset.range 8, (0.38 : ℝ) ^ m / (m.factorial : ℝ) =
      1 + 0.38 + 0.38 ^ 2 / 2 + 0.38 ^ 3 / 6 + 0.38 ^ 4 / 24 + 0.38 ^ 5 / 120 +
        0.38 ^ 6 / 720 + 0.38 ^ 7 / 5040 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hsum_038] at hexp038
  have hexp038_lo : 1.462284 < Real.exp 0.38 := by
    have h1 := (abs_le.mp hexp038).1; norm_num [Nat.factorial] at h1; linarith
  have hexp038_hi : Real.exp 0.38 < 1.462285 := by
    have h2 := (abs_le.mp hexp038).2; norm_num [Nat.factorial] at h2; linarith
  have hK1_eq : assimK1 3.8e4 1e-5 = (Real.exp 0.38) ^ 4 := by
    rw [assimK1_def, ← Real.exp_nat_mul]; congr 1; norm_num
  have hK1_lo : 4.5722 < assimK1 3.8e4 1e-5 := by
    rw [hK1_eq]
    have hpow := pow_lt_pow_left₀ hexp038_lo (by norm_num) (by norm_num : 4 ≠ 0)
    norm_num at hpow; linarith
  have hK1_hi : assimK1 3.8e4 1e-5 < 4.5723 := by
    rw [hK1_eq]
    have hpow := pow_lt_pow_left₀ hexp038_hi (Real.exp_pos 0.38).le (by norm_num : 4 ≠ 0)
    norm_num at hpow; linarith
  have h2375_gt : (6.98 : ℝ) < (2375 : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_lt_rpow (by positivity) (by norm_num : (6.98 : ℝ) ^ (4 : ℕ) < 2375)
      (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1; norm_num at h1; linarith
  have hlamJ_pow : (3.8e4 : ℝ) ^ (3.25 : ℝ) > 8192 * 2375 ^ 3 * 6.98 := by
    rw [show (3.25 : ℝ) = 13 / 4 by norm_num, show (3.8e4 : ℝ) = 2 ^ 4 * 2375 by norm_num,
      Real.mul_rpow (by positivity) (by positivity)]
    have h16 : ((2 : ℝ) ^ 4 : ℝ) ^ (13 / 4 : ℝ) = 8192 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h2375 : (2375 : ℝ) ^ (13 / 4 : ℝ) = 2375 ^ 3 * (2375 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (13 / 4 : ℝ) = 3 + 1 / 4 by norm_num, Real.rpow_add (by positivity),
        show (2375 : ℝ) ^ (3 : ℝ) = 2375 ^ 3 by norm_cast]
    rw [h16, h2375]; nlinarith
  have hlamJ_mp : (3.8e4 : ℝ) ^ (-(3.25 : ℝ)) < 1.3055e-15 := by
    rw [Real.rpow_neg (by norm_num), ← one_div, div_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
    have hnum : (1 : ℝ) < (1.3055e-15 : ℝ) * (8192 * 2375 ^ 3 * 6.98) := by
      norm_num [OfScientific.ofScientific]
    nlinarith
  have hsqrt3 : Real.sqrt 3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hK2 : assimK2 1 3.8e4 3.25 1e-5 < 8.2e-15 := by
    rw [assimK2_def, mul_one]
    have h1 : Real.sqrt 3 * (3.8e4 : ℝ) ^ (-(3.25 : ℝ)) < 1.7321 * 1.3055e-15 :=
      mul_lt_mul'' hsqrt3 hlamJ_mp (Real.sqrt_nonneg _) (Real.rpow_nonneg (by norm_num) _)
    have h2 : 0 ≤ Real.sqrt 3 * (3.8e4 : ℝ) ^ (-(3.25 : ℝ)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by norm_num) _)
    nlinarith
  have hK3p : assimK3Paper 3.8e4 5e-8 1e-5 < 1.1e-20 := by rw [assimK3Paper_def]; nlinarith
  have hK3s : 1.1e-20 < assimK3 3.8e4 5e-8 1e-5 := by rw [assimK3_def]; nlinarith
  have hsq : 1 + assimK1 3.8e4 1e-5 ^ 2 < 22 := by nlinarith
  have hK1_10_eq : assimK1 3.8e4 (10 * 1e-5) = (assimK1 3.8e4 1e-5) ^ 10 := by
    rw [assimK1_def, assimK1_def, ← Real.exp_nat_mul]; congr 1; ring
  have h10T_lo : 1.5e13 < 1 + assimK1 3.8e4 (10 * 1e-5) ^ 2 := by
    rw [hK1_10_eq, ← pow_mul]
    have hpow := pow_lt_pow_left₀ hK1_lo (by norm_num) (by norm_num : 20 ≠ 0)
    norm_num at hpow; linarith
  have h10T_hi : 1 + assimK1 3.8e4 (10 * 1e-5) ^ 2 < 1.65e13 := by
    rw [hK1_10_eq, ← pow_mul]
    have hpow := pow_lt_pow_left₀ hK1_hi (assimK1_pos 3.8e4 1e-5).le (by norm_num : 20 ≠ 0)
    norm_num at hpow; linarith
  refine ⟨by linarith, by linarith, hK2, hK3p, hK3s, hsq, h10T_lo, h10T_hi⟩

end Table1

/-! ### 3. Modal Analysis Helpers, Non-Vacuity Witness, and Errata Counterexamples -/

section ModalAnalysisAndErrata

private def lpCastVolDA {d : Type*} {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private theorem mFourierCoeff_lpCastVolDA {d : Type*} [Fintype d]
    {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁) (n : d → ℤ) :
    mFourierCoeff (lpCastVolDA h f) n = mFourierCoeff f n := by subst h; rfl

private def torusFourierReprDA : TorusL2 ≃ₗᵢ[ℂ] lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
  (lpCastVolDA (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin 2))).trans
    mFourierBasis.repr

private theorem torusFourierReprDA_apply (f : TorusL2) (k : Fin 2 → ℤ) :
    torusFourierReprDA f k = mFourierCoeff f k :=
  (mFourierBasis_repr _ k).trans (mFourierCoeff_lpCastVolDA _ f k)

private lemma mFourierCoeff_zero_da (k : Fin 2 → ℤ) :
    mFourierCoeff (0 : TorusL2) k = 0 := by
  rw [← torusFourierReprDA_apply, map_zero]
  rfl

private lemma hasSum_sq_mFourierCoeff_da (f : TorusL2) :
    HasSum (fun k : Fin 2 → ℤ ↦ ‖mFourierCoeff f k‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (torusFourierReprDA f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h
  exact h.congr_fun fun k ↦ by rw [torusFourierReprDA_apply]

private lemma norm_mFourierCoeff_le_norm (f : TorusL2) (k : Fin 2 → ℤ) :
    ‖mFourierCoeff f k‖ ≤ ‖f‖ := by
  have hs := hasSum_sq_mFourierCoeff_da f
  have hle : ‖mFourierCoeff f k‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [← hs.tsum_eq]
    exact hs.summable.le_tsum k fun _ _ ↦ sq_nonneg _
  nlinarith [norm_nonneg (mFourierCoeff f k), norm_nonneg f]

private lemma norm_eq_single_mode {f : TorusL2} {k₀ : Fin 2 → ℤ}
    (hzero : ∀ k : Fin 2 → ℤ, k ≠ k₀ → mFourierCoeff f k = 0) :
    ‖f‖ = ‖mFourierCoeff f k₀‖ := by
  have hs := hasSum_sq_mFourierCoeff_da f
  have hite : (fun k : Fin 2 → ℤ ↦ ‖mFourierCoeff f k‖ ^ 2) =
      fun k ↦ if k = k₀ then ‖mFourierCoeff f k₀‖ ^ 2 else 0 := by
    ext k
    by_cases hk : k = k₀
    · subst hk; simp
    · simp [hk, hzero k hk]
  rw [hite] at hs
  have hsq : ‖f‖ ^ 2 = ‖mFourierCoeff f k₀‖ ^ 2 :=
    hs.unique (hasSum_ite_eq k₀ (‖mFourierCoeff f k₀‖ ^ 2))
  nlinarith [norm_nonneg f, norm_nonneg (mFourierCoeff f k₀)]

private def modalEvalCLM (k : Fin 2 → ℤ) : TorusL2 →L[ℝ] ℂ :=
  ((lp.evalCLM ℂ (fun _ : Fin 2 → ℤ ↦ ℂ) 2 k).comp
    torusFourierReprDA.toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ

private lemma modalEvalCLM_apply (k : Fin 2 → ℤ) (f : TorusL2) :
    modalEvalCLM k f = mFourierCoeff f k :=
  torusFourierReprDA_apply f k

private lemma iteratedDerivWithin_linOp_cexp {ν a b T : ℝ} (hT : 0 < T)
    (k : Fin 2 → ℤ) (c₀ : ℂ) :
    ∀ (m : ℕ) (r : ℝ), r ∈ Set.Icc 0 T →
      iteratedDerivWithin m (fun s : ℝ ↦
          Complex.exp (linOpSymbol ν a b k * (s : ℂ)) * c₀) (Set.Icc 0 T) r =
        linOpSymbol ν a b k ^ m * Complex.exp (linOpSymbol ν a b k * (r : ℂ)) * c₀
  | 0, _, _ => by simp [iteratedDerivWithin_zero]
  | m + 1, r, hr => by
      have hcexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (linOpSymbol ν a b k * (s : ℂ)))
          (linOpSymbol ν a b k * Complex.exp (linOpSymbol ν a b k * (r : ℂ))) r := by
        have h1 : HasDerivAt (fun s : ℝ ↦ linOpSymbol ν a b k * (s : ℂ))
            (linOpSymbol ν a b k * 1) r :=
          (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (linOpSymbol ν a b k)
        rw [mul_one] at h1
        simpa only [mul_comm (Complex.exp _)] using h1.cexp
      have hd : HasDerivAt (fun s : ℝ ↦ linOpSymbol ν a b k ^ m *
            Complex.exp (linOpSymbol ν a b k * (s : ℂ)) * c₀)
          (linOpSymbol ν a b k ^ (m + 1) *
            Complex.exp (linOpSymbol ν a b k * (r : ℂ)) * c₀) r := by
        have h2 := (hcexp.const_mul (linOpSymbol ν a b k ^ m)).mul_const c₀
        rw [show linOpSymbol ν a b k ^ m *
            (linOpSymbol ν a b k * Complex.exp (linOpSymbol ν a b k * (r : ℂ))) * c₀ =
            linOpSymbol ν a b k ^ (m + 1) *
              Complex.exp (linOpSymbol ν a b k * (r : ℂ)) * c₀ by rw [pow_succ']; ring] at h2
        exact h2
      rw [iteratedDerivWithin_succ]
      exact (hd.hasDerivWithinAt.congr
        (fun s hs ↦ iteratedDerivWithin_linOp_cexp hT k c₀ m s hs)
        (iteratedDerivWithin_linOp_cexp hT k c₀ m r hr)).derivWithin (uniqueDiffOn_Icc hT r hr)

private lemma mFourierCoeff_thirdDeriv_single_mode {ν a b p T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    (k₀ : Fin 2 → ℤ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (k : Fin 2 → ℤ) :
    let S := smoothExactLinSol a b p hν hT (mFourier k₀)
      (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k₀)
    mFourierCoeff (S.thirdDeriv t) k =
      linOpSymbol ν a b k ^ 3 * Complex.exp (linOpSymbol ν a b k * (t : ℂ)) *
        mFourierCoeff S.initVal k := by
  intro S
  have hcomp : modalEvalCLM k (S.thirdDeriv t) =
      iteratedDerivWithin 3 (modalEvalCLM k ∘ S.traj) (Set.Icc 0 T) t := by
    rw [ExactLinSol.thirdDeriv_def, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedDerivWithin_eq_iteratedFDerivWithin,
      (modalEvalCLM k).iteratedFDerivWithin_comp_left (S.contDiffOn_traj t ht)
        (uniqueDiffOn_Icc hT) ht (by simp)]
    rfl
  rw [← modalEvalCLM_apply k (S.thirdDeriv t), hcomp]
  have hfun : Set.EqOn (modalEvalCLM k ∘ S.traj)
      (fun r : ℝ ↦ Complex.exp (linOpSymbol ν a b k * (r : ℂ)) * mFourierCoeff S.initVal k)
      (Set.Icc 0 T) := fun r hr ↦ by
    dsimp [Function.comp_def]
    rw [modalEvalCLM_apply, S.modal_eq r hr k]
  rw [iteratedDerivWithin_congr hfun ht]
  exact iteratedDerivWithin_linOp_cexp hT k (mFourierCoeff S.initVal k) 3 t ht

private lemma mFourierCoeff_smoothExactLinSol_single_mode {ν a b p T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    (k₀ : Fin 2 → ℤ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (k : Fin 2 → ℤ) :
    mFourierCoeff
        ((smoothExactLinSol a b p hν hT (mFourier k₀)
          (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k₀)).traj t) k =
      if k = k₀ then Complex.exp (linOpSymbol ν a b k₀ * (t : ℂ)) else 0 := by
  set S := smoothExactLinSol a b p hν hT (mFourier k₀)
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k₀)
  rw [S.modal_eq t ht k, smoothExactLinSol_initVal, mFourierCoeff_smoothToL2,
    TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
  by_cases hk : k = k₀
  · subst hk; simp
  · simp [hk]

private lemma norm_cexp_linOpSymbol_eq {ν a b : ℝ} (k : Fin 2 → ℤ) (t : ℝ) :
    ‖Complex.exp (linOpSymbol ν a b k * (t : ℂ))‖ = Real.exp (-eigenval ν k * t) := by
  rw [Complex.norm_exp, Complex.mul_re, ofReal_re, ofReal_im, re_linOpSymbol, mul_zero, sub_zero]

private lemma supL2Norm_single_mode_decay {ν a b T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    (k₀ : Fin 2 → ℤ) (c : ℂ) {F : ℝ → TorusL2}
    (hbdd : BddAbove ((fun t ↦ ‖F t‖) '' Set.Icc 0 T))
    (hF : ∀ s ∈ Set.Icc 0 T, ∀ k : Fin 2 → ℤ,
      mFourierCoeff (F s) k =
        if k = k₀ then c * Complex.exp (linOpSymbol ν a b k₀ * (s : ℂ)) else 0) :
    supL2Norm T F = ‖c‖ := by
  have hnorm_s : ∀ s ∈ Set.Icc 0 T, ‖F s‖ = ‖c‖ * Real.exp (-eigenval ν k₀ * s) :=
    fun s hs ↦ by
      have hz : ∀ k : Fin 2 → ℤ, k ≠ k₀ → mFourierCoeff (F s) k = 0 := fun k hk ↦ by
        simp [hF s hs k, hk]
      rw [norm_eq_single_mode hz, hF s hs k₀]
      simp only [↓reduceIte, norm_mul, norm_cexp_linOpSymbol_eq]
  rw [supL2Norm_def]
  refine le_antisymm ?_ ?_
  · refine Real.sSup_le (fun y hy ↦ ?_) (norm_nonneg c)
    obtain ⟨s, hs, rfl⟩ := hy
    dsimp only
    rw [hnorm_s s hs]
    have hexp : Real.exp (-eigenval ν k₀ * s) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [eigenval_nonneg hν k₀, hs.1]
    exact mul_le_of_le_one_right (norm_nonneg c) hexp
  · have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
    have hle := norm_le_supL2Norm hbdd h0
    rw [supL2Norm_def] at hle
    simpa [hnorm_s 0 h0] using hle

private lemma supL2Norm_powerOp_single_mode {ν a b p T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    (k₀ : Fin 2 → ℤ) :
    supL2Norm T (fun s ↦ powerOp ν p
        ((smoothExactLinSol a b p hν hT (mFourier k₀)
          (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k₀)).traj s)) =
      powerSymbol ν p k₀ := by
  set S := smoothExactLinSol a b p hν hT (mFourier k₀)
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k₀)
  have heq := supL2Norm_single_mode_decay (a := a) (b := b) hν hT k₀ (powerSymbol ν p k₀ : ℂ)
    S.bdd_powerOp fun s hs k ↦ by
      rw [mFourierCoeff_powerOp (S.in_powerOp s hs) k,
        mFourierCoeff_smoothExactLinSol_single_mode hν hT k₀ hs k]
      by_cases hk : k = k₀
      · subst hk; simp
      · simp [hk]
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (powerSymbol_nonneg p hν k₀)] using heq

private lemma supL2Norm_powerLinOp_single_mode {ν a b p T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    (k₀ : Fin 2 → ℤ) :
    supL2Norm T (fun s ↦ powerOp ν p (linOp ν a b
        ((smoothExactLinSol a b p hν hT (mFourier k₀)
          (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k₀)).traj s))) =
      powerSymbol ν p k₀ * ‖linOpSymbol ν a b k₀‖ := by
  set S := smoothExactLinSol a b p hν hT (mFourier k₀)
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k₀)
  have heq := supL2Norm_single_mode_decay (a := a) (b := b) hν hT k₀
    ((powerSymbol ν p k₀ : ℂ) * linOpSymbol ν a b k₀) S.bdd_powerLinOp fun s hs k ↦ by
      rw [mFourierCoeff_powerOp (S.in_powerLinOp s hs) k, mFourierCoeff_linOp (S.in_linOp s hs) k,
        mFourierCoeff_smoothExactLinSol_single_mode hν hT k₀ hs k]
      by_cases hk : k = k₀
      · subst hk; simp [mul_assoc]
      · simp [hk]
  simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (powerSymbol_nonneg p hν k₀)] using heq

private lemma supL2Norm_thirdDeriv_single_mode {ν a b p T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    (k₀ : Fin 2 → ℤ) :
    supL2Norm T
        (smoothExactLinSol a b p hν hT (mFourier k₀)
          (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k₀)).thirdDeriv =
      ‖linOpSymbol ν a b k₀‖ ^ 3 := by
  set S := smoothExactLinSol a b p hν hT (mFourier k₀)
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k₀)
  have hbdd : BddAbove ((fun t ↦ ‖S.thirdDeriv t‖) '' Set.Icc 0 T) := by
    simpa only [ExactLinSol.thirdDeriv_def] using S.bdd_thirdDeriv
  have heq := supL2Norm_single_mode_decay (a := a) (b := b) hν hT k₀ (linOpSymbol ν a b k₀ ^ 3)
    (F := S.thirdDeriv) hbdd fun s hs k ↦ by
      rw [mFourierCoeff_thirdDeriv_single_mode hν hT k₀ hs k, smoothExactLinSol_initVal,
        mFourierCoeff_smoothToL2, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
      by_cases hk : k = k₀
      · subst hk; simp
      · simp [hk]
  simpa [norm_pow] using heq

/-- Sufficient condition for Lemma 1's spectral cutoff hypothesis `hJ`: if $a^2 + b^2 \le
12 \pi^2 \nu^2 J$ with $\nu > 0$ and $J > 0$, then $|g_{j,k}| \le 2 \lambda_J$ for $j^2 + k^2
\le J$ and $|g_{j,k}| \le 2 \lambda_{j,k}$ for $j^2 + k^2 > J$. -/
theorem linOpSymbol_le_of_advection_bound {ν a b : ℝ} {J : ℕ}
    (hν : 0 < ν) (hJ_pos : 0 < J)
    (hadvec : a ^ 2 + b ^ 2 ≤ 12 * Real.pi ^ 2 * ν ^ 2 * (J : ℝ)) :
    (∀ k : Fin 2 → ℤ, freqNormSq k ≤ (J : ℝ) → ‖linOpSymbol ν a b k‖ ≤ 2 * lambdaJ ν J) ∧
      (∀ k : Fin 2 → ℤ, (J : ℝ) < freqNormSq k → ‖linOpSymbol ν a b k‖ ≤ 2 * eigenval ν k) := by
  have hpi := Real.pi_pos
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_pos
  have hcs (k : Fin 2 → ℤ) :
      (a * (k 0 : ℝ) + b * (k 1 : ℝ)) ^ 2 ≤ (a ^ 2 + b ^ 2) * freqNormSq k := by
    rw [freqNormSq_def]
    nlinarith [sq_nonneg (a * (k 1 : ℝ) - b * (k 0 : ℝ))]
  constructor
  · intro k hk
    have hlamJ := lambdaJ_pos hν hJ_pos
    have hfn0 := freqNormSq_nonneg k
    have hsq : ‖linOpSymbol ν a b k‖ ^ 2 ≤ (2 * lambdaJ ν J) ^ 2 := by
      rw [norm_sq_linOpSymbol, eigenval_def, lambdaJ_def]
      have h1 : (4 * Real.pi ^ 2 * ν * freqNormSq k) ^ 2 ≤ (4 * Real.pi ^ 2 * ν * (J : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by gcongr) 2
      have h2 : 4 * Real.pi ^ 2 * (a * (k 0 : ℝ) + b * (k 1 : ℝ)) ^ 2 ≤
          4 * Real.pi ^ 2 * (12 * Real.pi ^ 2 * ν ^ 2 * (J : ℝ) * (J : ℝ)) := by
        have h3 : (a * (k 0 : ℝ) + b * (k 1 : ℝ)) ^ 2 ≤
            12 * Real.pi ^ 2 * ν ^ 2 * (J : ℝ) * (J : ℝ) :=
          (hcs k).trans (mul_le_mul hadvec hk hfn0 (by positivity))
        gcongr
      nlinarith
    nlinarith [norm_nonneg (linOpSymbol ν a b k)]
  · intro k hk
    have hfn0 := freqNormSq_nonneg k
    have heig := eigenval_nonneg hν.le k
    have hJle : (J : ℝ) ≤ freqNormSq k := hk.le
    have hsq : ‖linOpSymbol ν a b k‖ ^ 2 ≤ (2 * eigenval ν k) ^ 2 := by
      rw [norm_sq_linOpSymbol, eigenval_def]
      have h3 : (a * (k 0 : ℝ) + b * (k 1 : ℝ)) ^ 2 ≤
          12 * Real.pi ^ 2 * ν ^ 2 * freqNormSq k * freqNormSq k :=
        (hcs k).trans (mul_le_mul_of_nonneg_right (hadvec.trans (by gcongr)) hfn0)
      have h2 : 4 * Real.pi ^ 2 * (a * (k 0 : ℝ) + b * (k 1 : ℝ)) ^ 2 ≤
          4 * Real.pi ^ 2 * (12 * Real.pi ^ 2 * ν ^ 2 * freqNormSq k * freqNormSq k) := by gcongr
      nlinarith
    nlinarith [norm_nonneg (linOpSymbol ν a b k)]

private lemma hJ_unit_one_one :
    (∀ k : Fin 2 → ℤ, freqNormSq k ≤ ((1 : ℕ) : ℝ) →
      ‖linOpSymbol 1 1 1 k‖ ≤ 2 * lambdaJ 1 1) ∧
    (∀ k : Fin 2 → ℤ, ((1 : ℕ) : ℝ) < freqNormSq k →
      ‖linOpSymbol 1 1 1 k‖ ≤ 2 * eigenval 1 k) := by
  refine linOpSymbol_le_of_advection_bound zero_lt_one Nat.one_pos ?_
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  norm_num; nlinarith

/-- Joint intended-domain non-vacuity witness for data assimilation: constructs an explicit
time-smooth `smoothExactLinSol` single-mode trajectory with $\nu = 1$, $a = 1$, $b = 1$,
$p = 2$, $J = 1$, $\Delta t_{\mathrm{back}} = -1/200$, $\Delta t_{\mathrm{fwd}} = 1/200$,
$T = 1/100$, and genuinely nonzero backward/forward initial states $\tilde{V}_b^1 \ne 0$,
$\tilde{V}_f^1 \ne 0$, and perturbation $\delta > 0$, jointly satisfying all hypotheses of the
backward, forward, and end-to-end total data-assimilation error bounds. -/
theorem dataAssimilation_nonvacuity_witness :
    let ν : ℝ := 1; let a : ℝ := 1; let b : ℝ := 1; let p : ℝ := 2; let J : ℕ := 1
    let T : ℝ := 1 / 100; let dt_b : ℝ := -(1 / 200); let dt_f : ℝ := -dt_b
    let γ : ℝ := 4 * (lambdaJ ν J) ^ (1 - p)
    let k₁ : Fin 2 → ℤ := ![1, -1]
    let S : ExactLinSol ν a b p T :=
      smoothExactLinSol a b p (by norm_num) (by norm_num) (mFourier k₁)
        (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k₁)
    let V1_b : Vec2L2 := (1 / 2 : ℂ) • exactLeapfrogVec S dt_b 1
    let δ : ℝ := ‖exactLeapfrogVec S dt_b 1 - V1_b‖
    let hγ_pos : 0 < γ :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos (lambdaJ_pos (by norm_num) (by norm_num)) _)
    let V1_f : Vec2L2 :=
      swapVec2L2 (stabilizedLeapfrogVec ν γ dt_b p a b (by norm_num) hγ_pos
        (by norm_num) (by norm_num) V1_b 2)
    V1_b ≠ 0 ∧
      V1_f ≠ 0 ∧
      0 < δ ∧
      ‖exactLeapfrogVec S dt_b 1 - V1_b‖ ≤ δ ∧
      ‖exactLeapfrogVec S dt_b 2 -
          stabilizedLeapfrogVec ν γ dt_b p a b (by norm_num) hγ_pos
            (by norm_num) (by norm_num) V1_b 2‖ ≤
        δ * assimK1 (lambdaJ ν J) T + assimK4 ν a b p T dt_b (lambdaJ ν J) S ∧
      ‖exactLeapfrogVec S dt_f 2 -
          stabilizedLeapfrogVec ν γ dt_f p a b (by norm_num) hγ_pos
            (by norm_num) (by norm_num) V1_f 2‖ + δ ≤
        δ * (1 + assimK1 (lambdaJ ν J) T ^ 2) +
          assimK4 ν a b p T dt_f (lambdaJ ν J) S * (1 + assimK1 (lambdaJ ν J) T) ∧
      ‖swapVec2L2 V1_b -
          stabilizedLeapfrogVec ν γ dt_f p a b (by norm_num) hγ_pos
            (by norm_num) (by norm_num) V1_f 2‖ ≤
        δ * (1 + assimK1 (lambdaJ ν J) T ^ 2) +
          assimK4 ν a b p T dt_b (lambdaJ ν J) S * (1 + assimK1 (lambdaJ ν J) T) := by
  dsimp only
  have hν : (0 : ℝ) < 1 := by norm_num
  have hp : (1 : ℝ) < 2 := by norm_num
  have hJ_pos : (0 : ℕ) < 1 := by norm_num
  have hT : (0 : ℝ) < 1 / 100 := by norm_num
  have hdt_b : (-(1 / 200) : ℝ) < 0 := by norm_num
  have hdt_f : (0 : ℝ) < -(-(1 / 200) : ℝ) := neg_pos.mpr hdt_b
  have hlamJ_pos := lambdaJ_pos hν hJ_pos
  have hγ_pos : 0 < 4 * (lambdaJ 1 1) ^ (1 - (2 : ℝ)) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hlamJ_pos _)
  set k₁ : Fin 2 → ℤ := ![1, -1]
  set S := smoothExactLinSol (ν := 1) 1 1 2 hν.le hT (mFourier k₁)
    (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k₁)
  set V1_b : Vec2L2 := (1 / 2 : ℂ) • exactLeapfrogVec S (-(1 / 200)) 1
  set γ : ℝ := 4 * (lambdaJ 1 1) ^ (1 - (2 : ℝ))
  set V1_f : Vec2L2 :=
    swapVec2L2 (stabilizedLeapfrogVec 1 γ (-(1 / 200)) 2 1 1 hν hγ_pos hdt_b.ne hp V1_b 2)
  have hinit_ne : exactLeapfrogVec S (-(1 / 200)) 1 ≠ 0 := by
    intro h0
    have hfst : mFourierCoeff (exactLeapfrogVec S (-(1 / 200)) 1).fst k₁ = 0 := by
      rw [h0]; exact mFourierCoeff_zero_da k₁
    have ht0 : leapfrogTime (1 / 100) (-(1 / 200)) 0 ∈ Set.Icc 0 (1 / 100 : ℝ) := by
      rw [leapfrogTime_zero_of_neg _ hdt_b]; norm_num
    rw [exactLeapfrogVec_fst, Nat.sub_self,
      mFourierCoeff_smoothExactLinSol_single_mode hν.le hT k₁ ht0 k₁] at hfst
    simp only [↓reduceIte] at hfst
    exact Complex.exp_ne_zero _ hfst
  have hV1b_ne : V1_b ≠ 0 := smul_ne_zero (by norm_num) hinit_ne
  have hdiff_eq : exactLeapfrogVec S (-(1 / 200)) 1 - V1_b = V1_b := by
    dsimp only [V1_b]
    rw [sub_eq_iff_eq_add, ← add_smul]
    norm_num
  have hδ_pos : 0 < ‖exactLeapfrogVec S (-(1 / 200)) 1 - V1_b‖ := by
    rw [hdiff_eq]; exact norm_pos_iff.mpr hV1b_ne
  have hV1f_ne : V1_f ≠ 0 := by
    intro h0
    have hsnd : mFourierCoeff V1_f.snd k₁ = 0 := by
      rw [h0]; exact mFourierCoeff_zero_da k₁
    have ht1 : leapfrogTime (1 / 100) (-(1 / 200)) 1 ∈ Set.Icc 0 (1 / 100 : ℝ) := by
      rw [leapfrogTime_of_neg _ hdt_b]; norm_num
    have hcoeff_smul : mFourierCoeff V1_b.snd k₁ =
        (1 / 2 : ℂ) * mFourierCoeff (exactLeapfrogVec S (-(1 / 200)) 1).snd k₁ := by
      dsimp only [V1_b]
      rw [WithLp.smul_snd, ← torusFourierReprDA_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, torusFourierReprDA_apply]
    have hstep2 : stabilizedLeapfrogVec 1 γ (-(1 / 200)) 2 1 1 hν hγ_pos hdt_b.ne hp V1_b 2 =
        lambdaGOp 1 γ (-(1 / 200)) 2 1 1 hν hγ_pos hdt_b.ne hp V1_b := by
      simpa using stabilizedLeapfrogVec_succ_eq_iterate 1 γ (-(1 / 200)) 2 1 1 hν hγ_pos
        hdt_b.ne hp V1_b 1
    rw [show V1_f.snd = (lambdaGOp 1 γ (-(1 / 200)) 2 1 1 hν hγ_pos hdt_b.ne hp V1_b).fst by
        dsimp only [V1_f]; rw [swapVec2L2_snd, hstep2],
      mFourierCoeff_lambdaGOp_fst, hcoeff_smul, exactLeapfrogVec_snd,
      mFourierCoeff_smoothExactLinSol_single_mode hν.le hT k₁ ht1 k₁] at hsnd
    simp only [↓reduceIte] at hsnd
    have hprod_ne : (smoothSymbol 1 γ (-(1 / 200)) 2 k₁ : ℂ) *
        ((1 / 2 : ℂ) * Complex.exp (linOpSymbol 1 1 1 k₁ *
          (leapfrogTime (1 / 100) (-(1 / 200)) 1 : ℂ))) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (smoothSymbol_pos _ _ _ _ _).ne')
        (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
    exact hprod_ne hsnd
  have hδ : ‖exactLeapfrogVec S (-(1 / 200)) 1 - V1_b‖ ≤
      ‖exactLeapfrogVec S (-(1 / 200)) 1 - V1_b‖ := le_rfl
  have hback := dataAssimilation_backward_error hν hp hJ_pos hJ_unit_one_one hγ_pos rfl hdt_b S
    (n := 1) (by norm_num) hδ
  have hT_eq : (1 / 100 : ℝ) = ((1 : ℕ) + 1) * |(-(1 / 200) : ℝ)| := by norm_num
  have hinit_f : ‖exactLeapfrogVec S (-(-(1 / 200))) 1 - V1_f‖ ≤
      ‖exactLeapfrogVec S (-(1 / 200)) 1 - V1_b‖ * assimK1 (lambdaJ 1 1) (1 / 100) +
        assimK4 1 1 1 2 (1 / 100) (-(-(1 / 200))) (lambdaJ 1 1) S := by
    rw [← swapVec2L2_exactLeapfrogVec_eq_init S hdt_b hT_eq, show V1_f = swapVec2L2
        (stabilizedLeapfrogVec 1 γ (-(1 / 200)) 2 1 1 hν hγ_pos hdt_b.ne hp V1_b 2) from rfl,
      swapVec2L2_sub, norm_swapVec2L2, assimK4_neg]
    exact hback
  have htot := dataAssimilation_total_error hν hp hJ_pos hJ_unit_one_one hγ_pos rfl hdt_f S (n := 2)
    (by norm_num) (by norm_num) hinit_f
  have htot_end := dataAssimilation_total_error_of_backward hν hp hJ_pos hJ_unit_one_one hγ_pos rfl
    hdt_b hT_eq S hδ
  exact ⟨hV1b_ne, hV1f_ne, hδ_pos, hδ, hback, htot, htot_end⟩

end ModalAnalysisAndErrata

end Papers.arxiv_2411_14617

end
