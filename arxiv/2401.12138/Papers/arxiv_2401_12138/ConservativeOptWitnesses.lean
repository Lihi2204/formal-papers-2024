/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuwei Geng, Jasdeep Singh, Lili Ju, Boris
   Kramer, Zhu Wang, "Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models
   for Equations with Gradient Structure", arXiv:2401.12138, https://arxiv.org/abs/2401.12138,
   DOI: https://doi.org/10.1016/j.cma.2024.117033. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12138.ConservativeRegularization

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Conservative GP-OpInf Intended-Domain Witnesses and Obstruction Examples

Concrete `Fin 2` non-vacuity witnesses and errata counterexamples for Section 3.2
(`\label{ss:GPOPINF_conservative}`, lines 600–655) of Yuwei Geng, Jasdeep Singh, Lili Ju, Boris
Kramer, and Zhu Wang, *Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models
for Equations with Gradient Structure* (`arXiv:2401.12138`,
`manuscript_R1.tex`).

## Main declarations

- **Intended-domain witnesses & errata counterexamples (`Witnesses`)**:
  `Papers.«arxiv-2401.12138».epsilonReg_alpha_one_not_posDef_witness_fin_two`,
  `Papers.«arxiv-2401.12138».gpOpInf_singular_skewPart_witness_fin_two`,
  `Papers.«arxiv-2401.12138».gpOpInfP_regularized_witness_fin_two`.

## Source correspondence

- `manuscript_R1.tex`, Section `\label{ss:GPOPINF_conservative}`
  (L600–655), strictly before `\end{document}`:
  - L600–607 (`\eqref{eq:epsilon}`):
    `Papers.«arxiv-2401.12138».epsilonReg_alpha_one_not_posDef_witness_fin_two`.
  - L631–655 (`\eqref{eq:case1-op-r1}`–`\eqref{eq:case1-op5}`):
    `Papers.«arxiv-2401.12138».gpOpInf_singular_skewPart_witness_fin_two`,
    `Papers.«arxiv-2401.12138».gpOpInfP_regularized_witness_fin_two`.

## Formalization notes

- **Regularization parameter `\eqref{eq:epsilon}` (`manuscript_R1.tex`, L600–607)**:
  `Papers.«arxiv-2401.12138».epsilonReg_alpha_one_not_posDef_witness_fin_two` proves that for
  `M = diag(-1, 2)` and `c_0 = 1/2`, choosing `\alpha = 1` produces `\varepsilon = 1` and
  `M + \varepsilon I = diag(0, 3)`, which is not positive definite, whereas `\alpha = 3/2 > 1`
  restores positive definiteness.
- **Dropped transpose in `\eqref{eq:case1-op-r2}` (`manuscript_R1.tex`, L644–645)**:
  `Papers.«arxiv-2401.12138».gpOpInf_singular_skewPart_witness_fin_two` constructs a rank-1
  snapshot matrix `F_r` and non-skew solution `\widehat{D}_r` satisfying `\eqref{eq:case1-op-r1}`
  where literal `\eqref{eq:case1-op-r2}` fails while the transposed identity holds and
  `skewPart \widehat{D}_r` yields a skew-symmetric global minimizer.
-/

public section

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2401_12138

section Witnesses

/-- Sharp `Fin 2` witness showing `alpha = 1` can fail positive definiteness: for
`M = diagonal ![-1, 2]` and `c₀ = 1/2`, `alpha = 1` gives `ε = 1` and
`M + ε I = diagonal ![0, 3]`, which is NOT `PosDef`; `alpha = 3/2 > 1` restores `PosDef`. -/
theorem epsilonReg_alpha_one_not_posDef_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(-1 : ℝ), 2]
    ∃ hM : M.IsHermitian,
      epsilonReg M hM 1 (1 / 2) = 1 ∧
      ¬ (M + epsilonReg M hM 1 (1 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
      (M + epsilonReg M hM (3 / 2) (1 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(-1 : ℝ), 2]
  have hM : M.IsHermitian := Matrix.isHermitian_diagonal ![(-1 : ℝ), 2]
  set idx : Fin (Fintype.card (Fin 2)) :=
    ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlam_ge : (-1 : ℝ) ≤ hM.eigenvalues₀ idx :=
    Matrix.le_eigenvalues₀_last_diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have hlam_le : hM.eigenvalues₀ idx ≤ -1 := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hnorm : ‖e₀‖ = 1 := by simp [e₀]
    have hMe₀ : M.toEuclideanLin e₀ = (-1 : ℝ) • e₀ := by
      ext j; fin_cases j <;> simp [M, e₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hlo := hM.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin e₀
    rw [hMe₀, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm] at hlo
    linarith
  have hlam : hM.eigenvalues₀ idx = -1 := le_antisymm hlam_le hlam_ge
  have heps1 : epsilonReg M hM 1 (1 / 2) = 1 := by
    rw [epsilonReg_def]; dsimp only
    have hle : hM.eigenvalues₀ idx ≤ 1 / 2 := by rw [hlam]; norm_num
    split_ifs with h
    · rw [hlam]; norm_num
    · exact absurd hle h
  have hnot := not_posDef_add_epsilonReg_of_neg_eigenvalue hM (c0 := 1 / 2) (by rw [hlam]; norm_num)
    le_rfl (by norm_num) (by rw [hlam]; norm_num)
  exact ⟨hM, heps1, hnot, posDef_add_epsilonReg_of_one_lt_alpha hM (by norm_num) (by norm_num)⟩

/-- Sharp `Fin 2` singular-Gram and transposed-Lyapunov witness: with rank-1 `Fr`, the non-skew
matrix `Dhat = [[0, -1], [1, 5]]` solves `(Fr * Frᵀ) * Dhat + Dhat * (Fr * Frᵀ) = C` with `C ≠ 0`,
violates the untransposed negated equation while satisfying the transposed negated identity, and
yields a distinct skew-symmetric global minimizer `skewPart Dhat` of `frobFitObj`. -/
theorem gpOpInf_singular_skewPart_witness_fin_two :
    let Fr : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let Ydotr : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    let Dhat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 5 else 0
    ¬ (Fr * Frᵀ).PosDef ∧ Ydotr * Frᵀ - Fr * Ydotrᵀ ≠ 0 ∧ Dhatᵀ ≠ -Dhat ∧
      (Fr * Frᵀ) * Dhat + Dhat * (Fr * Frᵀ) = Ydotr * Frᵀ - Fr * Ydotrᵀ ∧
      -(Fr * Frᵀ) * Dhat - Dhat * (Fr * Frᵀ) ≠ Ydotr * Frᵀ - Fr * Ydotrᵀ ∧
      -(Fr * Frᵀ) * Dhatᵀ - Dhatᵀ * (Fr * Frᵀ) = Ydotr * Frᵀ - Fr * Ydotrᵀ ∧
      skewPart Dhat ≠ Dhat ∧ (skewPart Dhat)ᵀ = -skewPart Dhat ∧
      IsSkewSymmMinimizer Ydotr Fr (skewPart Dhat) := by
  dsimp only
  let Fr : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let Ydotr : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let Dhat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 5 else 0
  have hgram : Fr * Frᵀ = Matrix.diagonal ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Fr, Matrix.mul_apply]
  have hnot_pd : ¬ (Fr * Frᵀ).PosDef := by
    intro hpd
    have hpos := hpd.dotProduct_mulVec_pos (x := ![0, 1]) (fun h0 ↦ by
      have h1 := congrFun h0 1; norm_num at h1)
    rw [hgram] at hpos; simp [dotProduct, Matrix.mulVec_diagonal] at hpos
  have hrhs : Ydotr * Frᵀ - Fr * Ydotrᵀ =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (-1 : ℝ) else if i = 1 ∧ j = 0 then 1 else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Fr, Ydotr, Matrix.mul_apply]
  have hrhs_ne : Ydotr * Frᵀ - Fr * Ydotrᵀ ≠ 0 := by
    intro h0; have h10 := congrFun (congrFun h0 1) 0; rw [hrhs] at h10; norm_num at h10
  have hD_nonskew : Dhatᵀ ≠ -Dhat := by
    intro h0; have h11 := congrFun (congrFun h0 1) 1; norm_num [Dhat] at h11
  have hlyap : (Fr * Frᵀ) * Dhat + Dhat * (Fr * Frᵀ) = Ydotr * Frᵀ - Fr * Ydotrᵀ := by
    rw [hgram, hrhs]; ext i j; fin_cases i <;> fin_cases j <;> simp [Dhat, Matrix.mul_apply]
  have hneg_lit : -(Fr * Frᵀ) * Dhat - Dhat * (Fr * Frᵀ) ≠ Ydotr * Frᵀ - Fr * Ydotrᵀ :=
    fun h0 ↦ hrhs_ne (rhs_eq_zero_of_lyapunov_and_literal_neg_lyapunov hlyap h0)
  have hskew_ne : skewPart Dhat ≠ Dhat := by
    intro h0; have h11 := congrFun (congrFun h0 1) 1; simp [skewPart_apply, Dhat] at h11
  exact ⟨hnot_pd, hrhs_ne, hD_nonskew, hlyap, hneg_lit, lyapunov_neg_transpose_of_lyapunov hlyap,
    hskew_ne, skewPart_transpose Dhat, skewPart_isSkewSymmMinimizer hlyap⟩

/-- Intended-domain `Fin 2` witness for `GP-OpInf-P` and energy-conserving ROM integration:
with rank-1 `Fr`, adaptive `eps = epsilonReg ...`, explicit `Dr = lyapunovSolve ...`, and
quadratic `H(y) = (1/2)(y ⬝ᵥ y)` (`Phi = 1`), `Dr` is the unique minimizer, obeys the
consistency bound, and generates a conservative trajectory `yr` preserving `reducedH`. -/
theorem gpOpInfP_regularized_witness_fin_two :
    let Fr : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let Ydotr : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    let H : (Fin 2 → ℝ) → ℝ := fun y ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y)
    let gradH : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦ y
    let Phi : Matrix (Fin 2) (Fin 2) ℝ := 1
    ∃ hgram : (Fr * Frᵀ).PosSemidef,
      let eps := epsilonReg (Fr * Frᵀ) hgram.isHermitian 2 (1 / 2)
      let Dr := Matrix.lyapunovSolve (Fr * Frᵀ + eps • 1) (Ydotr * Frᵀ - Fr * Ydotrᵀ)
      let D0 := Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then (-1 : ℝ) else if i = 1 ∧ j = 0 then 1 else 0
      let yr : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.cos ((1 / 2 : ℝ) * t), Real.sin ((1 / 2 : ℝ) * t)]
      eps = 1 / 2 ∧ (Fr * Frᵀ + eps • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
        IsRegSkewMinimizer Ydotr Fr eps Dr ∧
        (∀ X : Matrix (Fin 2) (Fin 2) ℝ, IsRegSkewMinimizer Ydotr Fr eps X → X = Dr) ∧
        ‖D0 - Dr‖ ≤ ‖D0‖ ∧ IsGPOpInfTrajectoryOn Dr gradH Phi yr Set.univ ∧
        (∀ t : ℝ, reducedH H Phi (yr t) = reducedH H Phi (yr 0)) := by
  dsimp only
  let Fr : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let Ydotr : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let H : (Fin 2 → ℝ) → ℝ := fun y ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y)
  let gradH : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y ↦ y
  let Phi : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hgram_eq : Fr * Frᵀ = Matrix.diagonal ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Fr, Matrix.mul_apply]
  have hgram : (Fr * Frᵀ).PosSemidef := by
    rw [hgram_eq]; exact Matrix.PosSemidef.diagonal (fun i ↦ by fin_cases i <;> norm_num)
  set eps := epsilonReg (Fr * Frᵀ) hgram.isHermitian 2 (1 / 2)
  have heps_eq : eps = 1 / 2 := by
    set idx : Fin (Fintype.card (Fin 2)) :=
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
    have hlam_nn : 0 ≤ hgram.isHermitian.eigenvalues₀ idx := by
      have hnn := hgram.eigenvalues_nonneg (e idx)
      dsimp only [Matrix.IsHermitian.eigenvalues] at hnn
      rwa [Equiv.symm_apply_apply] at hnn
    have hlam_le : hgram.isHermitian.eigenvalues₀ idx ≤ 0 := by
      let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
      have hnorm : ‖e₁‖ = 1 := by simp [e₁]
      have hMe₁ : (Fr * Frᵀ).toEuclideanLin e₁ = 0 := by
        rw [hgram_eq]; ext j; fin_cases j <;> simp [e₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      have hlo := hgram.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin e₁
      rw [hMe₁, inner_zero_right, hnorm, one_pow, mul_one] at hlo; exact hlo
    have hlam0 : hgram.isHermitian.eigenvalues₀ idx = 0 := le_antisymm hlam_le hlam_nn
    rw [show eps = epsilonReg (Fr * Frᵀ) hgram.isHermitian 2 (1 / 2) from rfl, epsilonReg_def]
    dsimp only
    have hle : hgram.isHermitian.eigenvalues₀ idx ≤ 1 / 2 := by rw [hlam0]; norm_num
    split_ifs with h
    · rw [hlam0]; norm_num
    · exact absurd hle h
  have heps_pos : 0 < eps := by rw [heps_eq]; norm_num
  have hpd := posDef_add_epsilonReg_of_posSemidef hgram (alpha := 2) (by norm_num : (0 : ℝ) < 1 / 2)
  set Dr := Matrix.lyapunovSolve (Fr * Frᵀ + eps • 1) (Ydotr * Frᵀ - Fr * Ydotrᵀ)
  let D0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 1 then (-1 : ℝ) else if i = 1 ∧ j = 0 then 1 else 0
  have hrhs : Ydotr * Frᵀ - Fr * Ydotrᵀ = D0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Fr, Ydotr, D0, Matrix.mul_apply]
  have hD0_sol : (Fr * Frᵀ) * D0 + D0 * (Fr * Frᵀ) = Ydotr * Frᵀ - Fr * Ydotrᵀ := by
    rw [hgram_eq, hrhs]; ext i j; fin_cases i <;> fin_cases j <;> simp [D0, Matrix.mul_apply]
  have hDr_eq : Dr = (1 / 2 : ℝ) • D0 := by
    have hS : (Fr * Frᵀ + eps • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := hpd
    have heq : (Fr * Frᵀ + eps • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ((1 / 2 : ℝ) • D0) +
        ((1 / 2 : ℝ) • D0) * (Fr * Frᵀ + eps • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        Ydotr * Frᵀ - Fr * Ydotrᵀ := by
      rw [hgram_eq, heps_eq, hrhs]; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [D0, Matrix.mul_apply, Matrix.one_apply] <;> norm_num
    exact hS.lyapunovSolve_eq_of_eq heq
  obtain ⟨Du, hDu, huniq⟩ := existsUnique_regSkewMinimizer_of_pos Ydotr Fr heps_pos
  have hDr_lyap : Drᵀ = -Dr ∧
      (Fr * Frᵀ + eps • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Dr +
        Dr * (Fr * Frᵀ + eps • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        Ydotr * Frᵀ - Fr * Ydotrᵀ := by
    have hC : (Ydotr * Frᵀ - Fr * Ydotrᵀ)ᵀ = -(Ydotr * Frᵀ - Fr * Ydotrᵀ) := by
      rw [hrhs]; ext i j; fin_cases i <;> fin_cases j <;> simp [D0]
    exact ⟨hpd.transpose_lyapunovSolve_eq_neg_of_skew hC, hpd.mul_lyapunovSolve_add _⟩
  have hDr_min : IsRegSkewMinimizer Ydotr Fr eps Dr :=
    (isRegSkewMinimizer_iff_lyapunov Ydotr Fr heps_pos.le Dr).mpr hDr_lyap
  have hDr_uniq : ∀ X, IsRegSkewMinimizer Ydotr Fr eps X → X = Dr := fun X hX ↦ by
    rw [huniq X hX, huniq Dr hDr_min]
  have hcons : ‖D0 - Dr‖ ≤ ‖D0‖ := reg_lyapunov_consistency_norm_le heps_pos hD0_sol hDr_lyap.2
  let yr : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.cos ((1 / 2 : ℝ) * t), Real.sin ((1 / 2 : ℝ) * t)]
  have htraj : IsGPOpInfTrajectoryOn Dr gradH Phi yr Set.univ := by
    rw [isGPOpInfTrajectoryOn_iff]
    intro t _
    rw [hasDerivAt_pi, Fin.forall_fin_two]
    have htid : HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * τ) (1 / 2 : ℝ) t := by
      simpa only [mul_one] using HasDerivAt.const_mul (1 / 2 : ℝ) (hasDerivAt_id' t)
    have hcos : HasDerivAt (fun τ : ℝ ↦ Real.cos ((1 / 2 : ℝ) * τ))
        (-(1 / 2 : ℝ) * Real.sin ((1 / 2 : ℝ) * t)) t := by
      rw [show -(1 / 2 : ℝ) * Real.sin ((1 / 2 : ℝ) * t) =
          -Real.sin ((1 / 2 : ℝ) * t) * (1 / 2 : ℝ) by ring]
      exact (Real.hasDerivAt_cos ((1 / 2 : ℝ) * t)).comp t htid
    have hsin : HasDerivAt (fun τ : ℝ ↦ Real.sin ((1 / 2 : ℝ) * τ))
        ((1 / 2 : ℝ) * Real.cos ((1 / 2 : ℝ) * t)) t := by
      rw [show (1 / 2 : ℝ) * Real.cos ((1 / 2 : ℝ) * t) =
          Real.cos ((1 / 2 : ℝ) * t) * (1 / 2 : ℝ) by ring]
      exact (Real.hasDerivAt_sin ((1 / 2 : ℝ) * t)).comp t htid
    have hrhs0 : gpOpInfRhs Dr gradH Phi (yr t) 0 =
        -(1 / 2 : ℝ) * Real.sin ((1 / 2 : ℝ) * t) := by
      rw [gpOpInfRhs_def, reducedGradH_def]
      simp [Phi, gradH, hDr_eq, D0, yr, Matrix.mulVec, dotProduct]
    have hrhs1 : gpOpInfRhs Dr gradH Phi (yr t) 1 =
        (1 / 2 : ℝ) * Real.cos ((1 / 2 : ℝ) * t) := by
      rw [gpOpInfRhs_def, reducedGradH_def]
      simp [Phi, gradH, hDr_eq, D0, yr, Matrix.mulVec, dotProduct]
    exact ⟨by rw [hrhs0]; exact hcos, by rw [hrhs1]; exact hsin⟩
  have hH : ∀ x, HasFDerivAt H (Dynamics.dotProductCLM (gradH x)) x := fun x ↦ by
    have hq := Dynamics.hasFDerivAt_quadraticForm (Q := (1 : Matrix (Fin 2) (Fin 2) ℝ))
      transpose_one x
    simpa only [H, gradH, one_mulVec] using hq
  exact ⟨hgram, heps_eq, hpd, hDr_min, hDr_uniq, hcons, htraj,
    fun t ↦ gpOpInf_H_eq_H_of_skewSymm hDr_lyap.1 Phi hH (htraj.mono (Set.subset_univ _))⟩

end Witnesses

end Papers.arxiv_2401_12138
