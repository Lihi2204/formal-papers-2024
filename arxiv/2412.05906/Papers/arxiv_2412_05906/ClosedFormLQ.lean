module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucky Li, "Reinforcement Learning for a
   Discrete-Time Linear-Quadratic Control Problem with an Application", arXiv:2412.05906 (v1),
   https://arxiv.org/abs/2412.05906v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2412_05906.Defs
public import Papers.arxiv_2412_05906.OptimalLQ
public import TauCeti.Probability.Distributions.Gaussian.LowDimension

import TauCeti.MeasureTheory.Constructions.EuclideanSpace

/-!
# Closed-Form Scalar-Control LQ Solution and Multi-Dimensional Degeneracy

This module formalizes the closed-form solution of the exploratory linear-quadratic (LQ) control
problem with terminal surplus penalty `QT = mat2 1 (-1) (-1) 1` (`\label{thm:Q}`, and Appendix
Section C) in
`LQMVL20250202.tex` (`arXiv:2412.05906v1`), together with:
1. the counterexample refuting the un-correlated `A \bar A + C \bar C` formula in
   `\label{eq:optimal_j}`–`\label{eq:optimal_policy}` (`thm_Q_paper_counterexample`);
2. the two-dimensional Schur-complement degeneracy proof (`thm_Q_dim_two_degenerate`); and
3. the joint non-vacuity check on `benchmarkMarketLQ` (`benchmarkMarketLQ_thm_Q_witness`).

## Main declarations

* `Papers.arxiv_2412_05906.repairedRiccatiMatrix_fin_one_closed`,
  `Papers.arxiv_2412_05906.thm_Q_repaired`: closed-form Riccati matrix entries, cumulative entropy
  constant, optimal value function, control Hessian, and Gaussian feedback policy for scalar
  controls (`m = 1`).
* `Papers.arxiv_2412_05906.paperQValue`,
  `Papers.arxiv_2412_05906.paperQPolicy`,
  `Papers.arxiv_2412_05906.thm_Q_paper_counterexample`: printed formulas omitting `\rho` and
  compiling counterexample on `correlatedWhiteNoiseStd`.
* `Papers.arxiv_2412_05906.thm_Q_dim_two_degenerate`: proof that for `m = 2` with invertible
  `Bᵀ B + Dᵀ D`, the Schur complement `(A² + C²) - (A B + C D)(Bᵀ B + Dᵀ D)⁻¹(A B + C D)ᵀ`
  vanishes identically.
* `Papers.arxiv_2412_05906.benchmarkMarketLQ_thm_Q_witness`: intended-domain non-vacuity check on
  `benchmarkMarketLQ`.

## Source correspondence

* Section 2 and Appendix
  Section C of `LQMVL20250202.tex` (`arXiv:2412.05906v1`).

## Formalization Notes

* In `\label{thm:Q}` and Appendix Section C
  of `arXiv:2412.05906v1`, the off-diagonal factor writes `A \bar A + C \bar C` instead of
  `A \bar A + \rho C \bar C`, and `\label{thm:Q}` omits the scalar-control restriction `m = 1`
  (for `m = 2` with invertible `Bᵀ B + Dᵀ D`, `r₁ = 0` identically). See
  `thm_Q_paper_counterexample` and `thm_Q_dim_two_degenerate`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2412_05906

private theorem repairedRiccatiStep_fin_one_entries (p : LQControlParameters 1)
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hSym : P.IsSymm) (hP00 : P 0 0 ≠ 0)
    (hs : p.B 0 ^ 2 + p.D 0 ^ 2 ≠ 0) :
    let s := p.B 0 ^ 2 + p.D 0 ^ 2
    let a := p.A * p.B 0 + p.C * p.D 0
    let c := p.aBar * p.B 0 + p.rho * p.cBar * p.D 0
    repairedRiccatiStep p P 0 0 = ((p.A ^ 2 + p.C ^ 2) - a ^ 2 / s) * P 0 0 ∧
    repairedRiccatiStep p P 0 1 =
      ((p.A * p.aBar + p.rho * p.C * p.cBar) - c * a / s) * P 0 1 ∧
    repairedRiccatiStep p P 1 1 =
      (p.aBar ^ 2 + p.cBar ^ 2) * P 1 1 - (P 0 1 ^ 2 / P 0 0) * (c ^ 2 / s) := by
  intro s a c
  have hs_ne : s ≠ 0 := hs
  have hP10 : P 1 0 = P 0 1 := (hSym.apply 1 0).symm
  have hG00 : repairedRiccatiG p P 0 0 = P 0 0 * s := by
    rw [repairedRiccatiG_eq, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]; dsimp only [s]; ring
  have hGinv : (repairedRiccatiG p P)⁻¹ 0 0 = (P 0 0 * s)⁻¹ := by
    rw [Matrix.inv_subsingleton, Matrix.diagonal_apply_eq, hG00, Ring.inverse_eq_inv']
  have hquad : ∀ i j : Fin 2,
      (repairedRiccatiH p P * (repairedRiccatiG p P)⁻¹ *
        Matrix.transpose (repairedRiccatiH p P)) i j =
      repairedRiccatiH p P i 0 * (P 0 0 * s)⁻¹ * repairedRiccatiH p P j 0 := fun i j ↦ by
    simp only [Matrix.mul_apply, Fin.sum_univ_one, hGinv, Matrix.transpose_apply]
  have havg : (P 0 1 + P 0 1) / 2 = P 0 1 := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [repairedRiccatiStep_def, Matrix.sub_apply, repairedRiccatiF_00, hquad 0 0,
      repairedRiccatiH_0]; field_simp [hP00, hs_ne]; ring
  · rw [repairedRiccatiStep_def, Matrix.sub_apply, repairedRiccatiF_01, hquad 0 1,
      repairedRiccatiH_0, repairedRiccatiH_1, hP10, havg]; field_simp [hP00, hs_ne]; ring
  · rw [repairedRiccatiStep_def, Matrix.sub_apply, repairedRiccatiF_11, hquad 1 1,
      repairedRiccatiH_1, hP10, havg]; field_simp [hP00, hs_ne]; ring

private theorem sum_Ico_sub_one_eq (t T : ℕ) :
    (2 : ℝ) * ∑ k ∈ Finset.Ico t T, ((T - k - 1 : ℕ) : ℝ) =
      ((T - t - 1 : ℕ) : ℝ) * ((T - t : ℕ) : ℝ) := by
  suffices h : ∀ d : ℕ, ∀ t T : ℕ, T - t = d →
      2 * ∑ k ∈ Finset.Ico t T, (T - k - 1) = (T - t - 1) * (T - t) from
    by exact_mod_cast h (T - t) t T rfl
  intro d; induction d with
  | zero =>
      intro t T hle
      rw [Finset.Ico_eq_empty_of_le (Nat.le_of_sub_eq_zero hle), Finset.sum_empty, mul_zero,
        hle, mul_zero]
  | succ d ih =>
      intro t T hsub; have hlt : t < T := by omega
      have h1 : T - t - 1 = d := by omega
      have h2 : T - (t + 1) = d := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot hlt, mul_add, ih (t + 1) T h2, h1, h2, hsub]
      cases d
      · rfl
      · simp only [Nat.add_sub_cancel]; ring

/-- Closed-form backward Riccati matrix entries for `m = 1` and `QT = mat2 1 (-1) (-1) 1`. -/
theorem repairedRiccatiMatrix_fin_one_closed (p : LQControlParameters 1)
    (hQT : p.QT = mat2 1 (-1) (-1) 1) (hBD : p.B 0 ≠ 0 ∨ p.D 0 ≠ 0)
    (hr1 : 0 < (p.A ^ 2 + p.C ^ 2) - (p.A * p.B 0 + p.C * p.D 0) ^ 2 / (p.B 0 ^ 2 + p.D 0 ^ 2)) :
    let s := p.B 0 ^ 2 + p.D 0 ^ 2
    let r1 := (p.A ^ 2 + p.C ^ 2) - (p.A * p.B 0 + p.C * p.D 0) ^ 2 / s
    let r2 := (p.A * p.aBar + p.rho * p.C * p.cBar) -
      (p.aBar * p.B 0 + p.rho * p.cBar * p.D 0) * (p.A * p.B 0 + p.C * p.D 0) / s
    let r3 := p.aBar ^ 2 + p.cBar ^ 2
    let b := (p.aBar * p.B 0 + p.rho * p.cBar * p.D 0) ^ 2 / s
    ∀ t : ℕ,
      repairedRiccatiMatrix p t 0 0 = r1 ^ (p.T - t) ∧
      repairedRiccatiMatrix p t 0 1 = -r2 ^ (p.T - t) ∧
      repairedRiccatiMatrix p t 1 0 = repairedRiccatiMatrix p t 0 1 ∧
      repairedRiccatiMatrix p t 1 1 =
        -(∑ j ∈ Finset.Ico t p.T,
          (r2 ^ 2 / r1) ^ (p.T - j - 1) * b * r3 ^ (j - t)) + r3 ^ (p.T - t) := by
  intro s r1 r2 r3 b
  have hs_pos : 0 < s := by rcases hBD with hB | hD <;> positivity
  have hQT_sym : p.QT.IsSymm := by rw [hQT]; exact mat2_isSymm 1 (-1) 1
  suffices h : ∀ d : ℕ, ∀ t : ℕ, p.T - t = d →
      repairedRiccatiMatrix p t 0 0 = r1 ^ (p.T - t) ∧
      repairedRiccatiMatrix p t 0 1 = -r2 ^ (p.T - t) ∧
      repairedRiccatiMatrix p t 1 0 = repairedRiccatiMatrix p t 0 1 ∧
      repairedRiccatiMatrix p t 1 1 =
        -(∑ j ∈ Finset.Ico t p.T,
          (r2 ^ 2 / r1) ^ (p.T - j - 1) * b * r3 ^ (j - t)) + r3 ^ (p.T - t) from
    fun t ↦ h (p.T - t) t rfl
  intro d; induction d with
  | zero =>
      intro t hle; have hle' := Nat.le_of_sub_eq_zero hle
      rw [repairedRiccatiMatrix_of_le p hle', hQT, hle, Finset.Ico_eq_empty_of_le hle']
      simp [pow_zero]
  | succ d ih =>
      intro t hsub; have hlt : t < p.T := by omega
      obtain ⟨h00_1, h01_1, _, h11_1⟩ := ih (t + 1) (by omega)
      have hsym1 := repairedRiccatiMatrix_isSymm p hQT_sym (t + 1)
      have hP00_pos : 0 < repairedRiccatiMatrix p (t + 1) 0 0 := by rw [h00_1]; exact pow_pos hr1 _
      obtain ⟨hs00, hs01, hs11⟩ :=
        repairedRiccatiStep_fin_one_entries p hsym1 hP00_pos.ne' hs_pos.ne'
      have hstep := repairedRiccatiMatrix_step p hlt
      have hexp : p.T - t = (p.T - (t + 1)) + 1 := by omega
      refine ⟨?_, ?_, ((repairedRiccatiMatrix_isSymm p hQT_sym t).apply 1 0).symm, ?_⟩
      · rw [hstep, hs00, h00_1, hexp, pow_succ']; dsimp only [r1]; ring
      · rw [hstep, hs01, h01_1, hexp, pow_succ']; dsimp only [r2]; ring
      · rw [hstep, hs11, h11_1, h01_1, h00_1, Finset.sum_eq_sum_Ico_succ_bot hlt]
        have hsum_congr : (∑ j ∈ Finset.Ico (t + 1) p.T,
            (r2 ^ 2 / r1) ^ (p.T - j - 1) * b * r3 ^ (j - t)) =
            r3 * ∑ j ∈ Finset.Ico (t + 1) p.T,
              (r2 ^ 2 / r1) ^ (p.T - j - 1) * b * r3 ^ (j - (t + 1)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [show j - t = (j - (t + 1)) + 1 by have := (Finset.mem_Ico.mp hj).1; omega, pow_succ]
          ring
        have hpow_div : ((-r2 ^ (p.T - (t + 1))) ^ 2 / r1 ^ (p.T - (t + 1))) * b =
            (r2 ^ 2 / r1) ^ (p.T - t - 1) * b * r3 ^ (t - t) := by
          rw [show p.T - (t + 1) = p.T - t - 1 by omega, Nat.sub_self, pow_zero, mul_one,
            neg_sq, div_pow, ← pow_mul, mul_comm _ 2, pow_mul]
        rw [hsum_congr, ← hpow_div, hexp, pow_succ']; dsimp only [r3, b]; ring

/-- Closed-form Riccati matrix entries, cumulative entropy constant, optimal value function,
control Hessian `G_t`, and Gaussian feedback policy for scalar controls (`m = 1`) and terminal
penalty `QT = mat2 1 (-1) (-1) 1`, retaining the correlation factor `rho` in
`A * aBar + rho * C * cBar`. -/
theorem thm_Q_repaired (p : LQControlParameters 1) (hQT : p.QT = mat2 1 (-1) (-1) 1)
    (hBD : p.B 0 ≠ 0 ∨ p.D 0 ≠ 0)
    (hr1 : 0 < (p.A ^ 2 + p.C ^ 2) - (p.A * p.B 0 + p.C * p.D 0) ^ 2 / (p.B 0 ^ 2 + p.D 0 ^ 2))
    (hlam : 0 < p.lam) :
    let s := p.B 0 ^ 2 + p.D 0 ^ 2
    let r1 := (p.A ^ 2 + p.C ^ 2) - (p.A * p.B 0 + p.C * p.D 0) ^ 2 / s
    let r2 := (p.A * p.aBar + p.rho * p.C * p.cBar) -
      (p.aBar * p.B 0 + p.rho * p.cBar * p.D 0) * (p.A * p.B 0 + p.C * p.D 0) / s
    let r3 := p.aBar ^ 2 + p.cBar ^ 2
    let b := (p.aBar * p.B 0 + p.rho * p.cBar * p.D 0) ^ 2 / s
    (∀ t ≤ p.T,
      repairedRiccatiMatrix p t 0 0 = r1 ^ (p.T - t) ∧
      repairedRiccatiMatrix p t 0 1 = -r2 ^ (p.T - t) ∧
      repairedRiccatiMatrix p t 1 0 = repairedRiccatiMatrix p t 0 1 ∧
      repairedRiccatiMatrix p t 1 1 =
        -(∑ j ∈ Finset.Ico t p.T,
          (r2 ^ 2 / r1) ^ (p.T - j - 1) * b * r3 ^ (j - t)) + r3 ^ (p.T - t) ∧
      optimalEntropyConstant p t =
        (p.lam / 2) * Real.log (1 / (Real.pi * p.lam)) * (p.T - t) +
        (p.lam / 2) * Real.log s * (p.T - t) +
        (p.lam / 4) * Real.log r1 * (p.T - t - 1) * (p.T - t) ∧
      ∀ {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
        (noise : CorrelatedWhiteNoise Ω p.rho) (x y : ℝ),
        optimalValueFunction p noise t x y =
          ⟪stateVec x y, (repairedRiccatiMatrix p t).toEuclideanLin (stateVec x y)⟫ +
            optimalEntropyConstant p t) ∧
    (∀ t < p.T, ∀ x y : ℝ,
      let g := -(r2 / r1) ^ (p.T - t - 1)
      let mean := -(s⁻¹ * (p.A * p.B 0 + p.C * p.D 0) * x +
        g * s⁻¹ * (p.aBar * p.B 0 + p.rho * p.cBar * p.D 0) * y)
      let var := (p.lam / 2) * (s * r1 ^ (p.T - t - 1))⁻¹
      (repairedRiccatiG p (repairedRiccatiMatrix p (t + 1))).PosDef ∧
      repairedRiccatiG p (repairedRiccatiMatrix p (t + 1)) 0 0 = s * r1 ^ (p.T - t - 1) ∧
      (-((repairedRiccatiG p (repairedRiccatiMatrix p (t + 1)))⁻¹.toEuclideanLin
        ((Matrix.transpose (repairedRiccatiH p (repairedRiccatiMatrix p (t + 1)))).toEuclideanLin
          (stateVec x y)))) 0 = mean ∧
      ((p.lam / 2) • (repairedRiccatiG p (repairedRiccatiMatrix p (t + 1)))⁻¹) 0 0 = var ∧
      optimalFeedbackPolicy p t x y =
        (gaussianReal mean var.toNNReal).map (EuclideanSpace.single 0)) := by
  intro s r1 r2 r3 b
  have hs_pos : 0 < s := by rcases hBD with hB | hD <;> positivity
  have hmat := repairedRiccatiMatrix_fin_one_closed p hQT hBD hr1
  have hG_all : ∀ k < p.T, (repairedRiccatiG p (repairedRiccatiMatrix p (k + 1))).PosDef :=
    fun k _ ↦ repairedRiccatiG_posDef_fin_one p
      (by rw [(hmat (k + 1)).1]; exact pow_pos hr1 _) hBD
  refine ⟨fun t ht ↦ ?_, fun t ht x y ↦ ?_⟩
  · obtain ⟨h00, h01, h10, h11⟩ := hmat t
    have hent : optimalEntropyConstant p t =
        (p.lam / 2) * Real.log (1 / (Real.pi * p.lam)) * (p.T - t) +
        (p.lam / 2) * Real.log s * (p.T - t) +
        (p.lam / 4) * Real.log r1 * (p.T - t - 1) * (p.T - t) := by
      rcases eq_or_lt_of_le ht with rfl | hlt
      · simp
      · rw [optimalEntropyConstant_def]
        have hterm : ∀ k ∈ Finset.Ico t p.T,
            ((1 : ℕ) : ℝ) * Real.log (1 / (Real.pi * p.lam)) +
              Real.log (repairedRiccatiG p (repairedRiccatiMatrix p (k + 1))).det =
            (Real.log (1 / (Real.pi * p.lam)) + Real.log s) +
              ((p.T - k - 1 : ℕ) : ℝ) * Real.log r1 := fun k hk ↦ by
          have hk_exp : p.T - (k + 1) = p.T - k - 1 := by
            have := (Finset.mem_Ico.mp hk).2; omega
          have hGdet : (repairedRiccatiG p (repairedRiccatiMatrix p (k + 1))).det =
              s * r1 ^ (p.T - k - 1) := by
            rw [Matrix.det_fin_one, repairedRiccatiG_eq, Matrix.smul_apply, Matrix.add_apply,
              Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, smul_eq_mul, (hmat (k + 1)).1, hk_exp]
            dsimp only [s]; ring
          rw [Nat.cast_one, one_mul, hGdet,
            Real.log_mul hs_pos.ne' (pow_pos hr1 _).ne', Real.log_pow]; ring
        have hsum_idx : (2 : ℝ) * ∑ k ∈ Finset.Ico t p.T, ((p.T - k - 1 : ℕ) : ℝ) =
            ((p.T : ℝ) - t - 1) * ((p.T : ℝ) - t) := by
          rw [sum_Ico_sub_one_eq, Nat.cast_sub (by omega), Nat.cast_sub ht]; simp
        have hhalf : (∑ k ∈ Finset.Ico t p.T, ((p.T - k - 1 : ℕ) : ℝ)) =
            ((p.T : ℝ) - t - 1) * ((p.T : ℝ) - t) / 2 := by linarith
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          Nat.card_Ico, Nat.cast_sub ht, ← Finset.sum_mul, hhalf]; ring
    refine ⟨h00, h01, h10, h11, hent, fun noise x y ↦ ?_⟩
    exact (thm_general_repaired p noise ht
      (fun k hk ↦ hG_all k (Finset.mem_Ico.mp hk).2) hlam x y).1
  · intro g mean var
    have hG := hG_all t ht
    have hexp : p.T - (t + 1) = p.T - t - 1 := by omega
    have hG00 : repairedRiccatiG p (repairedRiccatiMatrix p (t + 1)) 0 0 =
        s * r1 ^ (p.T - t - 1) := by
      simp only [repairedRiccatiG_eq, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, (hmat (t + 1)).1, hexp]; dsimp only [s]; ring
    have hGinv00 : (repairedRiccatiG p (repairedRiccatiMatrix p (t + 1)))⁻¹ 0 0 =
        (s * r1 ^ (p.T - t - 1))⁻¹ := by
      rw [Matrix.inv_subsingleton, Matrix.diagonal_apply_eq, hG00, Ring.inverse_eq_inv']
    have hvar : ((p.lam / 2) • (repairedRiccatiG p (repairedRiccatiMatrix p (t + 1)))⁻¹) 0 0 =
        var := by rw [Matrix.smul_apply, smul_eq_mul, hGinv00]
    have hH0 : repairedRiccatiH p (repairedRiccatiMatrix p (t + 1)) 0 0 =
        r1 ^ (p.T - t - 1) * (p.A * p.B 0 + p.C * p.D 0) := by
      rw [repairedRiccatiH_0, (hmat (t + 1)).1, hexp]
    have hH1 : repairedRiccatiH p (repairedRiccatiMatrix p (t + 1)) 1 0 =
        -(r2 ^ (p.T - t - 1) * (p.aBar * p.B 0 + p.rho * p.cBar * p.D 0)) := by
      rw [repairedRiccatiH_1, (hmat (t + 1)).2.2.1, (hmat (t + 1)).2.1, hexp]; ring
    have hmean : (-((repairedRiccatiG p (repairedRiccatiMatrix p (t + 1)))⁻¹.toEuclideanLin
        ((Matrix.transpose (repairedRiccatiH p (repairedRiccatiMatrix p (t + 1)))).toEuclideanLin
          (stateVec x y)))) 0 = mean := by
      simp only [PiLp.neg_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.transpose_apply,
        stateVec_0, stateVec_1, hGinv00, hH0, hH1]
      have hr1_ne : r1 ^ (p.T - t - 1) ≠ 0 := (pow_pos hr1 _).ne'
      simp only [mean, g, div_pow]; field_simp [hs_pos.ne', hr1_ne]
    refine ⟨hG, hG00, hmean, hvar, ?_⟩
    rw [optimalFeedbackPolicy_def]
    have hmap := EuclideanSpace.multivariateGaussian_eq_map_single
      (-((repairedRiccatiG p (repairedRiccatiMatrix p (t + 1)))⁻¹.toEuclideanLin
        ((Matrix.transpose (repairedRiccatiH p (repairedRiccatiMatrix p (t + 1)))).toEuclideanLin
          (stateVec x y))))
      ((p.lam / 2) • (repairedRiccatiG p (repairedRiccatiMatrix p (t + 1)))⁻¹)
    have hdef : (default : Fin 1) = 0 := rfl
    rw [hdef, hmean, hvar] at hmap; convert hmap using 1; congr 1

/-- Closed-form value expression written with `A * aBar + C * cBar` instead of
`A * aBar + rho * C * cBar`. -/
def paperQValue (p : LQControlParameters 1) (t : ℕ) (x y : ℝ) : ℝ :=
  let s := p.B 0 ^ 2 + p.D 0 ^ 2
  let r1 := (p.A ^ 2 + p.C ^ 2) - (p.A * p.B 0 + p.C * p.D 0) ^ 2 / s
  let r2 := (p.A * p.aBar + p.C * p.cBar) -
    (p.aBar * p.B 0 + p.rho * p.cBar * p.D 0) * (p.A * p.B 0 + p.C * p.D 0) / s
  let r3 := p.aBar ^ 2 + p.cBar ^ 2
  let b := (p.aBar * p.B 0 + p.rho * p.cBar * p.D 0) ^ 2 / s
  (r1 ^ (p.T - t) * x ^ 2 + 2 * (-r2 ^ (p.T - t)) * x * y +
    (-(∑ j ∈ Finset.Ico t p.T, (r2 ^ 2 / r1) ^ (p.T - j - 1) * b * r3 ^ (j - t)) +
      r3 ^ (p.T - t)) * y ^ 2) +
    (p.lam / 2) * Real.log (1 / (Real.pi * p.lam)) * (p.T - t) +
    (p.lam / 2) * Real.log s * (p.T - t) +
    (p.lam / 4) * Real.log r1 * (p.T - t - 1) * (p.T - t)

/-- Closed-form Gaussian feedback policy written with `A * aBar + C * cBar` instead of
`A * aBar + rho * C * cBar`. -/
def paperQPolicy (p : LQControlParameters 1) (t : ℕ) (x y : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 1)) :=
  let s := p.B 0 ^ 2 + p.D 0 ^ 2
  let r1 := (p.A ^ 2 + p.C ^ 2) - (p.A * p.B 0 + p.C * p.D 0) ^ 2 / s
  let r2 := (p.A * p.aBar + p.C * p.cBar) -
    (p.A * p.B 0 + p.C * p.D 0) * (p.aBar * p.B 0 + p.rho * p.cBar * p.D 0) / s
  let mean := -(s⁻¹ * (p.A * p.B 0 + p.C * p.D 0) * x +
    (-(r2 / r1) ^ (p.T - t - 1)) * s⁻¹ * (p.aBar * p.B 0 + p.rho * p.cBar * p.D 0) * y)
  let var := (p.lam / 2) * (s * r1 ^ (p.T - t - 1))⁻¹
  (gaussianReal mean var.toNNReal).map (EuclideanSpace.single 0)

/-- Counterexample refuting the un-correlated closed-form value and policy expressions: when
`C = 1, cBar = 1, rho = 0` and `QT = mat2 1 (-1) (-1) 1`, both `paperQValue` and `paperQPolicy`
disagree with `optimalValueFunction` and `optimalFeedbackPolicy`. -/
theorem thm_Q_paper_counterexample :
    ∃ (p : LQControlParameters 1) (hρ : p.rho ^ 2 ≤ 1),
      p.C = 1 ∧ p.cBar = 1 ∧ p.rho = 0 ∧ p.QT = mat2 1 (-1) (-1) 1 ∧
      (p.B 0 ≠ 0 ∨ p.D 0 ≠ 0) ∧
      0 < (p.A ^ 2 + p.C ^ 2) -
        (p.A * p.B 0 + p.C * p.D 0) ^ 2 / (p.B 0 ^ 2 + p.D 0 ^ 2) ∧
      0 < p.lam ∧
      optimalValueFunction p (correlatedWhiteNoiseStd p.rho hρ) 0 1 1 ≠ paperQValue p 0 1 1 ∧
      optimalFeedbackPolicy p 0 0 1 ≠ paperQPolicy p 0 0 1 := by
  let p : LQControlParameters 1 :=
    { T := 2, A := 2, B := WithLp.toLp 2 (fun _ ↦ 1), C := 1,
      D := WithLp.toLp 2 (fun _ ↦ 1), aBar := 1, cBar := 1, rho := 0, lam := 1,
      QT := mat2 1 (-1) (-1) 1 }
  have hρ : p.rho ^ 2 ≤ 1 := by norm_num [p]
  have hBD : p.B 0 ≠ 0 ∨ p.D 0 ≠ 0 := Or.inl (by simp [p])
  have hr1 : 0 < (p.A ^ 2 + p.C ^ 2) -
      (p.A * p.B 0 + p.C * p.D 0) ^ 2 / (p.B 0 ^ 2 + p.D 0 ^ 2) := by norm_num [p]
  have hlam : 0 < p.lam := by norm_num [p]
  obtain ⟨hmat, hpol⟩ := thm_Q_repaired p rfl hBD hr1 hlam
  refine ⟨p, hρ, rfl, rfl, rfl, rfl, hBD, hr1, hlam, ?_, ?_⟩
  · obtain ⟨h00, h01, h10, h11, hent, hval⟩ := hmat 0 (Nat.zero_le p.T)
    have hIco : Finset.Ico 0 p.T = {0, 1} := by decide
    rw [hval (correlatedWhiteNoiseStd p.rho hρ) 1 1, inner_matrix_stateVec, h10, h00, h01, h11,
      hent, paperQValue, hIco]
    simp only [zero_ne_one, Finset.mem_singleton, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton]; norm_num [p]; intro h; linarith
  · obtain ⟨_, _, _, _, hopt⟩ := hpol 0 (by simp [p]) 0 1
    rw [hopt, paperQPolicy]; intro heq
    have hint := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 1)) ↦ (∫ u, u ∂μ) 0) heq
    have hint_eq : ∀ m v, (∫ u : EuclideanSpace ℝ (Fin 1), u ∂
        ((gaussianReal m v).map (EuclideanSpace.single 0))) 0 = m := fun m v ↦ by
      rw [show (fun u : EuclideanSpace ℝ (Fin 1) ↦ u) = id from rfl,
        integral_map (EuclideanSpace.measurable_single 0).aemeasurable aestronglyMeasurable_id,
        show (fun x : ℝ ↦ id (EuclideanSpace.single (0 : Fin 1) x)) =
          fun x ↦ x • EuclideanSpace.single (0 : Fin 1) 1 from funext fun x ↦ by
            ext i; fin_cases i; simp,
        integral_smul_const, integral_id_gaussianReal]; simp [PiLp.smul_apply]
    rw [hint_eq, hint_eq] at hint; norm_num [p] at hint

/-- Two-dimensional Schur-complement degeneracy: when `m = 2` and `B, D ∈ ℝ²` satisfy
`B 0 * D 1 - B 1 * D 0 ≠ 0` (so `Bᵀ B + Dᵀ D` is invertible), the Schur complement
`(A² + C²) - (A B + C D)(Bᵀ B + Dᵀ D)⁻¹(A B + C D)ᵀ` vanishes identically for all `A, C ∈ ℝ`. -/
theorem thm_Q_dim_two_degenerate (p : LQControlParameters 2)
    (hdet : p.B 0 * p.D 1 - p.B 1 * p.D 0 ≠ 0) :
    let S := Matrix.vecMulVec p.B p.B + Matrix.vecMulVec p.D p.D
    let v : EuclideanSpace ℝ (Fin 2) := p.A • p.B + p.C • p.D
    (p.A ^ 2 + p.C ^ 2) - ⟪v, S⁻¹.toEuclideanLin v⟫ = 0 := by
  intro S v
  set Δ := p.B 0 * p.D 1 - p.B 1 * p.D 0
  have hΔ2 : Δ ^ 2 ≠ 0 := pow_ne_zero 2 hdet
  let Sinv : Matrix (Fin 2) (Fin 2) ℝ :=
    mat2 ((p.B 1 ^ 2 + p.D 1 ^ 2) / Δ ^ 2) (-(p.B 0 * p.B 1 + p.D 0 * p.D 1) / Δ ^ 2)
      (-(p.B 0 * p.B 1 + p.D 0 * p.D 1) / Δ ^ 2) ((p.B 0 ^ 2 + p.D 0 ^ 2) / Δ ^ 2)
  have hS_mul : S * Sinv = 1 := by
    ext i j
    simp only [S, Matrix.mul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      · simp [Sinv]
        field_simp [hΔ2]
        dsimp only [Δ]
        ring
  have hSinv_eq : S⁻¹ = Sinv := Matrix.inv_eq_right_inv hS_mul
  rw [hSinv_eq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, v, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Sinv, mat2_00, mat2_01, mat2_10, mat2_11]
  field_simp [hΔ2]
  dsimp only [Δ]
  ring

/-- Non-vacuity witness on `benchmarkMarketLQ`: verifies that `benchmarkMarketLQ` satisfies every
hypothesis of `thm_Q_repaired` and `thm_general_repaired` simultaneously, and instantiates the
closed-form optimal value on `benchmarkMarketLQ`. -/
theorem benchmarkMarketLQ_thm_Q_witness :
    ∃ hρ : benchmarkMarketLQ.rho ^ 2 ≤ 1,
      benchmarkMarketLQ.QT = mat2 1 (-1) (-1) 1 ∧
      (benchmarkMarketLQ.B 0 ≠ 0 ∨ benchmarkMarketLQ.D 0 ≠ 0) ∧
      0 < (benchmarkMarketLQ.A ^ 2 + benchmarkMarketLQ.C ^ 2) -
        (benchmarkMarketLQ.A * benchmarkMarketLQ.B 0 +
          benchmarkMarketLQ.C * benchmarkMarketLQ.D 0) ^ 2 /
          (benchmarkMarketLQ.B 0 ^ 2 + benchmarkMarketLQ.D 0 ^ 2) ∧
      0 < benchmarkMarketLQ.lam ∧
      (∀ t < benchmarkMarketLQ.T,
        (repairedRiccatiG benchmarkMarketLQ
          (repairedRiccatiMatrix benchmarkMarketLQ (t + 1))).PosDef) ∧
      (∀ t ≤ benchmarkMarketLQ.T, ∀ x y : ℝ,
        optimalValueFunction benchmarkMarketLQ
          (correlatedWhiteNoiseStd benchmarkMarketLQ.rho hρ) t x y =
          ⟪stateVec x y,
            (repairedRiccatiMatrix benchmarkMarketLQ t).toEuclideanLin (stateVec x y)⟫ +
            optimalEntropyConstant benchmarkMarketLQ t) := by
  have hρ : benchmarkMarketLQ.rho ^ 2 ≤ 1 := by simp; norm_num
  have hBD : benchmarkMarketLQ.B 0 ≠ 0 ∨ benchmarkMarketLQ.D 0 ≠ 0 := Or.inl (by simp; norm_num)
  have hr1 : 0 < (benchmarkMarketLQ.A ^ 2 + benchmarkMarketLQ.C ^ 2) -
      (benchmarkMarketLQ.A * benchmarkMarketLQ.B 0 +
        benchmarkMarketLQ.C * benchmarkMarketLQ.D 0) ^ 2 /
        (benchmarkMarketLQ.B 0 ^ 2 + benchmarkMarketLQ.D 0 ^ 2) := by simp; norm_num
  have hlam : 0 < benchmarkMarketLQ.lam := by simp; norm_num
  obtain ⟨hmat, hpol⟩ := thm_Q_repaired benchmarkMarketLQ rfl hBD hr1 hlam
  have hG : ∀ t < benchmarkMarketLQ.T,
      (repairedRiccatiG benchmarkMarketLQ
        (repairedRiccatiMatrix benchmarkMarketLQ (t + 1))).PosDef :=
    fun t ht ↦ (hpol t ht 0 0).1
  refine ⟨hρ, rfl, hBD, hr1, hlam, hG, fun t ht x y ↦ ?_⟩
  exact (hmat t ht).2.2.2.2.2 (correlatedWhiteNoiseStd benchmarkMarketLQ.rho hρ) x y

end Papers.arxiv_2412_05906
