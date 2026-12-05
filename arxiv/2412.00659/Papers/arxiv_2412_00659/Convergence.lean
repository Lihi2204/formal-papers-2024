module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianhui Li, Shi Pu, Jianqi Chen, Junfeng
   Wu, "Linear Convergence Analysis of Single-loop Algorithm for Bilevel Optimization via
   Small-gain Theorem", arXiv:2412.00659 (v1), https://arxiv.org/abs/2412.00659. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00659.NonlinearGain

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Linear Convergence of the Single-Loop Bilevel Optimization Algorithm

This module formalizes under standard Lean axioms Section 3.3 of `arXiv:2412.00659v1`:
1. The transformed linear system $P'$ on $\mathbb{R}^{m+n}$, its closed-loop trajectory equivalence
   with $[P, K]$ and the single-loop algorithm iterates $(\omega_k, v_k)$, and the exact
   $\mathcal{H}_\infty$ norm formulas for the frequency-scaled blocks $\hat P'_{\rho,1}$ and
   $\hat P'_{\rho,2}$.
2. Small-gain and exponential stability certification for $[P', K']$, transferring directly to
   exponential decay of `stateIter` and the single-loop iterates $(\omega_k, v_k)$ toward
   $(\omega^*, v_*(\omega^*))$.
3. Step-size feasibility of the multipliers $(\lambda_1, \lambda_2, \lambda_3, \lambda_4)$ and the
   main linear convergence theorem (`final_convergence`, alongside the tight factor-adjusted
   variant `final_convergence_derived`).
4. Explicit Lean verification of the coupled non-vacuity benchmark
   (`coupled_bilevel_satisfies_assumptions_and_converges`) and coupled $C^2$ bilevel witnesses for
   the Section 3.3 rate-formula discrepancies (`errata_coupled_rate_exceeds_one`,
   `errata_coupled_half_modulus_exceeds_printed`).

## Main declarations

* Transformed plant $P'$ and closed-loop equivalence:
  `transformedPlant`, `transformedPlant_def`, `transformedPlant_C`, `transformedPlant_D`,
  `isMinimal_transformedPlant`, `isWellPosed_transformedPlant`,
  `stateIter_eq_M1_closedLoopState_transformedPlant`,
  `closedLoopState_transformedPlant_eq_M1Inv_stateIter`.
* Exact $\mathcal{H}_\infty$ norm formulas and small-gain / exponential stability certification:
  `hInftyNorm_expScale_transformedPlant_block1_le_one`,
  `hInftyNorm_expScale_transformedPlant_block1_one_le`,
  `hInftyNorm_expScale_transformedPlant_block2_le_one`,
  `hInftyNorm_expScale_transformedPlant_block2_one_le`,
  `hInftyNorm_expScale_transformedPlant_of_opt_stepsize`,
  `operatorGain_expScale_transformedPlant_le_of_opt_stepsize`,
  `exp_stable_transformedPlant_of_iqc`, `exp_stable_stateIter_of_iqc`.
* Feasibility and linear convergence:
  `exists_feasible_multipliers`, `final_convergence_derived`, `final_convergence`.
* Parameterized coupled quadratic family, source discrepancy witnesses, and non-vacuity benchmark:
  `paramBilevelF`, `paramBilevelF_def`, `paramBilevelG`, `paramBilevelG_def`,
  `coupledBilevelF`, `coupledBilevelF_def`, `coupledBilevelG`, `coupledBilevelG_def`,
  `coupled_bilevel_satisfies_assumptions_and_converges`, `errata_coupled_rate_exceeds_one`,
  `errata_coupled_half_modulus_exceeds_printed`.

## Source correspondence

* `main.tex`, Section 3.3:
  `transformedPlant`, `hInftyNorm_expScale_transformedPlant_block1_le_one`,
  `hInftyNorm_expScale_transformedPlant_block1_one_le`,
  `hInftyNorm_expScale_transformedPlant_block2_le_one`,
  `hInftyNorm_expScale_transformedPlant_block2_one_le`,
  `exists_feasible_multipliers`, `final_convergence`, `final_convergence_derived`.

## Formalization Notes

In `main.tex` (`arXiv:2412.00659v1`), Section 3.3:
1. With $a = \frac{3\mu_f}{8}\lambda_1 - 2(H_\omega^2 + 2\frac{H_v^2 H^2}{\mu_g^2})\lambda_3$
   (corresponding to the $\mu_f/2$ monotonicity inequality used in Lemma `upper_iqc`) and
   $b = -\frac{2H_v^2}{\mu_f}\lambda_1 + \frac{3\mu_g}{8}\lambda_2 - 4H_v^2\lambda_3 -
   2L_g^2\lambda_4$ (corresponding to the $\mu_g/2$ monotonicity inequality used in Lemma
   `lower_iqc`), substituting $\alpha = \frac{2\lambda_3}{3\lambda_1}$,
   $\beta = \frac{2\lambda_4}{\lambda_2}$, and $\frac{\lambda_1}{\lambda_2} =
   \frac{\mu_g/8}{2H_v^2/\mu_f + 6H_v^2\alpha}$ gives
   $1 - \frac{4\lambda_4 b}{\lambda_2^2} = 1 - 2\beta(\frac{\mu_g}{4} - L_g^2\beta) =
   1 - \frac{\mu_g\beta}{2}(1 - \frac{4L_g^2\beta}{\mu_g})$ rather than the printed expression
   $1 - \frac{\mu_g\beta}{2}(1 - 4L_g^2\beta)$ (which omits division by $\mu_g$ in the
   $4L_g^2\beta$ term):
   * When $\mu_g > 1$ (for instance $\mu_g = 4, L_g = 4, H = 5, \mu_f = 2, H_\omega = 1,
     H_v = 1, \alpha = 10^{-5}, \beta = \frac{1}{40}$ on the coupled quadratic problem
     `paramBilevelF 1`, `paramBilevelG 4`), all standing assumptions and all three step-size
     inequalities of Theorem 3 hold while the printed `max` upper-bound expression strictly
     exceeds $1$ (`errata_coupled_rate_exceeds_one`), whereas the factor-adjusted bound in
     `final_convergence_derived` stays strictly in $(0, 1)$.
   * When $0 < \mu_g < 1$ (for instance $\mu_g = \frac{1}{2}, L_g = \frac{1}{2}, H = 1,
     \mu_f = 1, H_\omega = 1, H_v = 10^{-4}, \alpha = 10^{-2}, \beta = 10^{-3}$ on the coupled
     quadratic problem `paramBilevelF (1 / 10000)`, `paramBilevelG (1 / 2)`), all standing
     assumptions and all three step-size inequalities of Theorem 3 hold while the proof's
     half-modulus `max` rate bound strictly exceeds the printed `max` expression
     (`errata_coupled_half_modulus_exceeds_printed`).
2. Under the paper's standing strong-convexity assumptions (`AssumptionLower` and
   `AssumptionUpper` via `StrongConvexOn Set.univ`), the full-modulus sector weights
   `iqcCoeffASharp` and `iqcCoeffBSharp` hold and satisfy
   $1 - \frac{4\lambda_4 b_{\mathrm{sharp}}}{\lambda_2^2} = 1 - \frac{3\mu_g\beta}{2} +
   2 L_g^2\beta^2 < 1 - \frac{\mu_g\beta}{2}(1 - 4L_g^2\beta)$ for every valid $(\mu_g, L_g,
   \beta)$, so a genuine linear contraction rate $\rho \in (0, 1)$ bounded above by Theorem 3's
   printed `max` expression holds unconditionally (`final_convergence`) alongside the
   factor-adjusted rate theorem `final_convergence_derived`.
-/

@[expose] public section

namespace Papers.arxiv_2412_00659

open scoped Topology Gradient Matrix InnerProductSpace RealInnerProductSpace

/-! ### 1. Transformed Linear System $P'$ and Closed-Loop Equivalence -/

section TransformedPlant

private lemma toEuclideanLin_mul_apply_conv {p q r : ℕ}
    (A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin q) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin r)) :
    Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  ext i
  change ((A * B) *ᵥ (WithLp.equiv 2 (Fin r → ℝ) v)) i =
    (A *ᵥ (WithLp.equiv 2 (Fin q → ℝ) (Matrix.toEuclideanLin B v))) i
  exact congrFun (Matrix.mulVec_mulVec (WithLp.equiv 2 (Fin r → ℝ) v) A B).symm i

private lemma toEuclideanLin_one_apply_conv {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) v = v := by
  ext i
  change ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ (WithLp.equiv 2 (Fin d → ℝ) v)) i = v i
  simp

/-- Transformed linear system $P'$ on $\mathbb{R}^{m+n}$:
$\xi_{k+1} = \mathrm{diag}\bigl((1 - \frac{3\lambda_1}{2\lambda_3}\alpha)I_m,
(1 - \frac{\lambda_2}{2\lambda_4}\beta)I_n\bigr)\xi_k -
\mathrm{diag}\bigl(\alpha\sqrt{\frac{9\lambda_1^2}{4\lambda_3^2} - \frac{3a}{\lambda_3}}I_m,
\beta\sqrt{\frac{\lambda_2^2}{4\lambda_4^2} - \frac{b}{\lambda_4}}I_n\bigr)\sigma_k$,
$y_k = \xi_k$. -/
noncomputable def transformedPlant (m n : ℕ) (a b l₁ l₂ l₃ l₄ α β : ℝ) :
    DiscreteLTI (m + n) (m + n) (m + n) :=
  twoBlockDiagLTI m n
    (1 - 3 * l₁ / (2 * l₃) * α)
    (1 - l₂ / (2 * l₄) * β)
    (α * Real.sqrt (9 * l₁ ^ 2 / (4 * l₃ ^ 2) - 3 * a / l₃))
    (β * Real.sqrt (l₂ ^ 2 / (4 * l₄ ^ 2) - b / l₄))

/-- Defining formula for `transformedPlant`. -/
theorem transformedPlant_def (m n : ℕ) (a b l₁ l₂ l₃ l₄ α β : ℝ) :
    transformedPlant m n a b l₁ l₂ l₃ l₄ α β =
      twoBlockDiagLTI m n
        (1 - 3 * l₁ / (2 * l₃) * α)
        (1 - l₂ / (2 * l₄) * β)
        (α * Real.sqrt (9 * l₁ ^ 2 / (4 * l₃ ^ 2) - 3 * a / l₃))
        (β * Real.sqrt (l₂ ^ 2 / (4 * l₄ ^ 2) - b / l₄)) := rfl

@[simp]
lemma transformedPlant_C (m n : ℕ) (a b l₁ l₂ l₃ l₄ α β : ℝ) :
    (transformedPlant m n a b l₁ l₂ l₃ l₄ α β).C = 1 := by
  rw [transformedPlant_def, twoBlockDiagLTI_C]

@[simp]
lemma transformedPlant_D (m n : ℕ) (a b l₁ l₂ l₃ l₄ α β : ℝ) :
    (transformedPlant m n a b l₁ l₂ l₃ l₄ α β).D = 0 := by
  rw [transformedPlant_def, twoBlockDiagLTI_D]

private lemma transformedPlant_B_pos_of_lt {a b l₁ l₂ l₃ l₄ α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hl₃ : 0 < l₃) (hl₄ : 0 < l₄)
    (ha : a < 3 * l₁ ^ 2 / (4 * l₃)) (hb : b < l₂ ^ 2 / (4 * l₄)) :
    0 < α * Real.sqrt (9 * l₁ ^ 2 / (4 * l₃ ^ 2) - 3 * a / l₃) ∧
      0 < β * Real.sqrt (l₂ ^ 2 / (4 * l₄ ^ 2) - b / l₄) := by
  have hrad₁ : 0 < 9 * l₁ ^ 2 / (4 * l₃ ^ 2) - 3 * a / l₃ := by
    have h1 : 3 * a / l₃ < 9 * l₁ ^ 2 / (4 * l₃ ^ 2) := by
      have := mul_lt_mul_of_pos_left ha (div_pos (by norm_num : (0 : ℝ) < 3) hl₃)
      ring_nf at this ⊢; exact this
    linarith
  have hrad₂ : 0 < l₂ ^ 2 / (4 * l₄ ^ 2) - b / l₄ := by
    have h2 : b / l₄ < l₂ ^ 2 / (4 * l₄ ^ 2) := by
      have := div_lt_div_of_pos_right hb hl₄
      ring_nf at this ⊢; exact this
    linarith
  exact ⟨mul_pos hα (Real.sqrt_pos.mpr hrad₁), mul_pos hβ (Real.sqrt_pos.mpr hrad₂)⟩

/-- Minimality of `transformedPlant m n a b l₁ l₂ l₃ l₄ α β` when $\alpha, \beta, \lambda_3,
\lambda_4 > 0$ and $a < \frac{3\lambda_1^2}{4\lambda_3}$, $b < \frac{\lambda_2^2}{4\lambda_4}$. -/
theorem isMinimal_transformedPlant (m n : ℕ) {a b l₁ l₂ l₃ l₄ α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hl₃ : 0 < l₃) (hl₄ : 0 < l₄)
    (ha : a < 3 * l₁ ^ 2 / (4 * l₃)) (hb : b < l₂ ^ 2 / (4 * l₄)) :
    (transformedPlant m n a b l₁ l₂ l₃ l₄ α β).IsMinimal := by
  obtain ⟨hb₁, hb₂⟩ := transformedPlant_B_pos_of_lt hα hβ hl₃ hl₄ ha hb
  exact isMinimal_twoBlockDiagLTI m n _ _ hb₁.ne' hb₂.ne'

/-- Well-posedness of `[transformedPlant m n a b l₁ l₂ l₃ l₄ α β,
memorylessOp (transformedPhi f g a b l₁ l₂ l₃ l₄ α β)]`. -/
theorem isWellPosed_transformedPlant (m n : ℕ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (a b l₁ l₂ l₃ l₄ α β : ℝ) :
    IsWellPosed (transformedPlant m n a b l₁ l₂ l₃ l₄ α β)
      (memorylessOp (transformedPhi f g a b l₁ l₂ l₃ l₄ α β)) :=
  isWellPosed_of_D_eq_zero (transformedPlant_D m n a b l₁ l₂ l₃ l₄ α β)
    (isCausal_memorylessOp _)

private lemma transformedPlant_B_mul_M3Inv (m n : ℕ) {a b l₁ l₂ l₃ l₄ α β : ℝ}
    (hl₃ : 0 < l₃) (hl₄ : 0 < l₄)
    (ha : a < 3 * l₁ ^ 2 / (4 * l₃)) (hb : b < l₂ ^ 2 / (4 * l₄)) :
    (transformedPlant m n a b l₁ l₂ l₃ l₄ α β).B * sectorBlockM3Inv m n l₃ l₄ =
      twoBlockDiagMat m n α β * sectorBlockM1Inv m n a b l₁ l₂ l₃ l₄ := by
  rw [transformedPlant_def, twoBlockDiagLTI_B, sectorBlockM3Inv_def, sectorBlockM1Inv_def,
    twoBlockDiagMat_mul_twoBlockDiagMat, twoBlockDiagMat_mul_twoBlockDiagMat]
  have hrad₁ : 0 ≤ 9 * l₁ ^ 2 / (4 * l₃ ^ 2) - 3 * a / l₃ := by
    have h1 : 3 * a / l₃ < 9 * l₁ ^ 2 / (4 * l₃ ^ 2) := by
      have := mul_lt_mul_of_pos_left ha (div_pos (by norm_num : (0 : ℝ) < 3) hl₃)
      ring_nf at this ⊢; exact this
    linarith
  have hrad₂ : 0 ≤ l₂ ^ 2 / (4 * l₄ ^ 2) - b / l₄ := by
    have h2 : b / l₄ < l₂ ^ 2 / (4 * l₄ ^ 2) := by
      have := div_lt_div_of_pos_right hb hl₄
      ring_nf at this ⊢; exact this
    linarith
  have h1 :
      α * Real.sqrt (9 * l₁ ^ 2 / (4 * l₃ ^ 2) - 3 * a / l₃) * Real.sqrt (l₃ / 3) =
        α * Real.sqrt (3 * l₁ ^ 2 / (4 * l₃) - a) := by
    rw [mul_assoc, ← Real.sqrt_mul hrad₁]
    congr 2; field_simp [hl₃.ne']; ring
  have h2 :
      β * Real.sqrt (l₂ ^ 2 / (4 * l₄ ^ 2) - b / l₄) * Real.sqrt l₄ =
        β * Real.sqrt (l₂ ^ 2 / (4 * l₄) - b) := by
    rw [mul_assoc, ← Real.sqrt_mul hrad₂]
    congr 2; field_simp [hl₄.ne']
  rw [h1, h2]

private lemma transformedPlant_step_conjugate (m n : ℕ) {a b l₁ l₂ l₃ l₄ α β : ℝ}
    (hl₃ : 0 < l₃) (hl₄ : 0 < l₄)
    (ha : a < 3 * l₁ ^ 2 / (4 * l₃)) (hb : b < l₂ ^ 2 / (4 * l₄))
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin (m + n))) :
    Matrix.toEuclideanLin (sectorBlockM1 m n a b l₁ l₂ l₃ l₄)
      (Matrix.toEuclideanLin (transformedPlant m n a b l₁ l₂ l₃ l₄ α β).A ξ -
        Matrix.toEuclideanLin (transformedPlant m n a b l₁ l₂ l₃ l₄ α β).B
          (transformedPhi f g a b l₁ l₂ l₃ l₄ α β ξ)) =
      Matrix.toEuclideanLin (sectorBlockM1 m n a b l₁ l₂ l₃ l₄) ξ -
        Matrix.toEuclideanLin (twoBlockDiagMat m n α β)
          (controlPhi f g α β
            (Matrix.toEuclideanLin (sectorBlockM1 m n a b l₁ l₂ l₃ l₄) ξ)) := by
  set M1 := sectorBlockM1 m n a b l₁ l₂ l₃ l₄
  set M2 := sectorBlockM2 m n a b l₁ l₂ l₃ l₄
  set M3i := sectorBlockM3Inv m n l₃ l₄
  set P' := transformedPlant m n a b l₁ l₂ l₃ l₄ α β
  set B := twoBlockDiagMat m n α β
  have hcomm : M1 * B = B * M1 := by
    dsimp only [M1, B]
    rw [sectorBlockM1_def, twoBlockDiagMat_mul_twoBlockDiagMat,
      twoBlockDiagMat_mul_twoBlockDiagMat]
    congr 1 <;> ring
  have hB : M1 * P'.B * M3i = B := by
    rw [Matrix.mul_assoc, transformedPlant_B_mul_M3Inv m n hl₃ hl₄ ha hb,
      ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc,
      sectorBlockM1_mul_inv m n ha hb, Matrix.mul_one]
  have hM1B : Matrix.toEuclideanLin M1 (Matrix.toEuclideanLin P'.B
      (transformedPhi f g a b l₁ l₂ l₃ l₄ α β ξ)) =
      Matrix.toEuclideanLin B (controlPhi f g α β (Matrix.toEuclideanLin M1 ξ)) -
        Matrix.toEuclideanLin (B * M2) ξ := by
    rw [transformedPhi_def, ← toEuclideanLin_mul_apply_conv M1 P'.B,
      ← toEuclideanLin_mul_apply_conv (M1 * P'.B) M3i, hB,
      map_sub, toEuclideanLin_mul_apply_conv B M2]
  have hM1A : M1 * P'.A = M1 - B * M2 := by
    dsimp only [M1, P', B, M2]
    rw [sectorBlockM1_def, transformedPlant_def, twoBlockDiagLTI_A, sectorBlockM2_def,
      twoBlockDiagMat_mul_twoBlockDiagMat, twoBlockDiagMat_mul_twoBlockDiagMat]
    ext i j
    simp only [twoBlockDiagMat_def, Matrix.sub_apply, Matrix.diagonal_apply]
    split_ifs <;> ring
  rw [map_sub, ← toEuclideanLin_mul_apply_conv M1 P'.A, hM1A, hM1B]
  rw [show Matrix.toEuclideanLin (M1 - B * M2) ξ =
      Matrix.toEuclideanLin M1 ξ - Matrix.toEuclideanLin (B * M2) ξ by
    ext i
    change ((M1 - B * M2) *ᵥ (WithLp.equiv 2 (Fin (m + n) → ℝ) ξ)) i = _
    rw [Matrix.sub_mulVec]
    rfl]
  abel

/-- Equivalence expressing $M_1 \cdot \mathrm{closedLoopState}(P', K')$ (with zero exogenous
inputs, initialized at $M_1^{-1} x_0$) as `stateIter f g α β ω₀ v₀ k` when $\beta \neq 0$. -/
theorem stateIter_eq_M1_closedLoopState_transformedPlant {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    {a b l₁ l₂ l₃ l₄ α β : ℝ}
    (hl₃ : 0 < l₃) (hl₄ : 0 < l₄)
    (ha : a < 3 * l₁ ^ 2 / (4 * l₃)) (hb : b < l₂ ^ 2 / (4 * l₄))
    (hβ : β ≠ 0) (ω₀ : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Matrix.toEuclideanLin (sectorBlockM1 m n a b l₁ l₂ l₃ l₄)
      (closedLoopState (transformedPlant m n a b l₁ l₂ l₃ l₄ α β)
        (memorylessOp (transformedPhi f g a b l₁ l₂ l₃ l₄ α β))
        (Matrix.toEuclideanLin (sectorBlockM1Inv m n a b l₁ l₂ l₃ l₄) (statePoint f g ω₀ v₀))
        0 0 k) =
      stateIter f g α β ω₀ v₀ k := by
  set M1 := sectorBlockM1 m n a b l₁ l₂ l₃ l₄
  set M1i := sectorBlockM1Inv m n a b l₁ l₂ l₃ l₄
  set P' := transformedPlant m n a b l₁ l₂ l₃ l₄ α β
  set K' := memorylessOp (transformedPhi f g a b l₁ l₂ l₃ l₄ α β)
  set x₀ := statePoint f g ω₀ v₀
  set ξ := closedLoopState P' K' (Matrix.toEuclideanLin M1i x₀) 0 0
  have hWP' : IsWellPosed P' K' := isWellPosed_transformedPlant m n f g a b l₁ l₂ l₃ l₄ α β
  have hSol : IsClosedLoopSol P' K' (Matrix.toEuclideanLin M1i x₀) 0 0
      (closedLoopState P' K' (Matrix.toEuclideanLin M1i x₀) 0 0)
      (closedLoopInput P' K' (Matrix.toEuclideanLin M1i x₀) 0 0)
      (closedLoopOutput P' K' (Matrix.toEuclideanLin M1i x₀) 0 0) :=
    isClosedLoopSol_closedLoop hWP' (Matrix.toEuclideanLin M1i x₀) 0 0
  have hy_eq : closedLoopOutput P' K' (Matrix.toEuclideanLin M1i x₀) 0 0 = ξ := by
    funext t
    rw [hSol.2.1, DiscreteLTI.outTraj_def, ← hSol.1]
    have hC : P'.C = 1 := transformedPlant_C m n a b l₁ l₂ l₃ l₄ α β
    have hD : P'.D = 0 := transformedPlant_D m n a b l₁ l₂ l₃ l₄ α β
    rw [hC, hD, toEuclideanLin_one_apply_conv]
    simp [ξ]
  have hu_eq : ∀ t : ℕ, closedLoopInput P' K' (Matrix.toEuclideanLin M1i x₀) 0 0 t =
      transformedPhi f g a b l₁ l₂ l₃ l₄ α β (ξ t) := fun t ↦ by
    have ht := congrFun hSol.2.2 t
    rw [ht, hy_eq]
    simp [K']
  induction k with
  | zero =>
    have h0 : ξ 0 = Matrix.toEuclideanLin M1i x₀ := by
      have hz := congrFun hSol.1 0
      simpa [ξ] using hz
    rw [h0, ← toEuclideanLin_mul_apply_conv M1 M1i, sectorBlockM1_mul_inv m n ha hb,
      toEuclideanLin_one_apply_conv]
    rfl
  | succ k ih =>
    have hsucc : ξ (k + 1) = Matrix.toEuclideanLin P'.A (ξ k) -
        Matrix.toEuclideanLin P'.B (transformedPhi f g a b l₁ l₂ l₃ l₄ α β (ξ k)) := by
      have hs := congrFun hSol.1 (k + 1)
      dsimp only [ξ]
      rw [hs, DiscreteLTI.stateTraj_succ, ← hSol.1, hu_eq k]
      simp [ξ, sub_eq_add_neg]
    rw [hsucc, transformedPlant_step_conjugate m n hl₃ hl₄ ha hb f g (ξ k), ih,
      stateIter_succ f g α hβ ω₀ v₀ k]
    rfl

/-- Equivalence expressing `closedLoopState (transformedPlant ...)` (with zero exogenous inputs,
initialized at $M_1^{-1} x_0$) as $M_1^{-1} \cdot \mathrm{stateIter}$ when $\beta \neq 0$. -/
theorem closedLoopState_transformedPlant_eq_M1Inv_stateIter {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    {a b l₁ l₂ l₃ l₄ α β : ℝ}
    (hl₃ : 0 < l₃) (hl₄ : 0 < l₄)
    (ha : a < 3 * l₁ ^ 2 / (4 * l₃)) (hb : b < l₂ ^ 2 / (4 * l₄))
    (hβ : β ≠ 0) (ω₀ : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    closedLoopState (transformedPlant m n a b l₁ l₂ l₃ l₄ α β)
        (memorylessOp (transformedPhi f g a b l₁ l₂ l₃ l₄ α β))
        (Matrix.toEuclideanLin (sectorBlockM1Inv m n a b l₁ l₂ l₃ l₄) (statePoint f g ω₀ v₀))
        0 0 k =
      Matrix.toEuclideanLin (sectorBlockM1Inv m n a b l₁ l₂ l₃ l₄)
        (stateIter f g α β ω₀ v₀ k) := by
  rw [← stateIter_eq_M1_closedLoopState_transformedPlant f g hl₃ hl₄ ha hb hβ ω₀ v₀ k,
    ← toEuclideanLin_mul_apply_conv, sectorBlockM1Inv_mul_sectorBlockM1 m n ha hb,
    toEuclideanLin_one_apply_conv]

end TransformedPlant

/-! ### 2. Exact $\mathcal{H}_\infty$ Norms and Exponential Stability Certification -/

section HInftyAndSmallGain

private lemma block1_sqrt_factor {a l₁ l₃ : ℝ} (hl₁ : 0 < l₁) (hl₃ : 0 < l₃) (α : ℝ) :
    α * Real.sqrt (9 * l₁ ^ 2 / (4 * l₃ ^ 2) - 3 * a / l₃) =
      (3 * l₁ / (2 * l₃) * α) * Real.sqrt (1 - 4 * l₃ * a / (3 * l₁ ^ 2)) := by
  have hrad : 9 * l₁ ^ 2 / (4 * l₃ ^ 2) - 3 * a / l₃ =
      (3 * l₁ / (2 * l₃)) ^ 2 * (1 - 4 * l₃ * a / (3 * l₁ ^ 2)) := by
    field_simp [hl₁.ne', hl₃.ne']; ring
  rw [hrad, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (div_nonneg (mul_nonneg (by norm_num) hl₁.le)
      (mul_nonneg (by norm_num) hl₃.le))]
  ring

private lemma block2_sqrt_factor {b l₂ l₄ : ℝ} (hl₂ : 0 < l₂) (hl₄ : 0 < l₄) (β : ℝ) :
    β * Real.sqrt (l₂ ^ 2 / (4 * l₄ ^ 2) - b / l₄) =
      (l₂ / (2 * l₄) * β) * Real.sqrt (1 - 4 * l₄ * b / l₂ ^ 2) := by
  have hrad : l₂ ^ 2 / (4 * l₄ ^ 2) - b / l₄ =
      (l₂ / (2 * l₄)) ^ 2 * (1 - 4 * l₄ * b / l₂ ^ 2) := by
    field_simp [hl₂.ne', hl₄.ne']; ring
  rw [hrad, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (div_nonneg hl₂.le (mul_nonneg (by norm_num) hl₄.le))]
  ring

/-- Exact $\mathcal{H}_\infty$ norm formula for the first diagonal block $\hat P'_{\rho,1}(z)$
when $0 < \alpha \le \frac{2\lambda_3}{3\lambda_1}$. -/
theorem hInftyNorm_expScale_transformedPlant_block1_le_one (d : ℕ) [NeZero d]
    {a l₁ l₃ α ρ : ℝ} (hρ : 0 < ρ) (hl₁ : 0 < l₁) (hl₃ : 0 < l₃) (hα0 : 0 < α)
    (hα1 : α ≤ 2 * l₃ / (3 * l₁)) (hstab : |1 - 3 * l₁ / (2 * l₃) * α| < ρ) :
    ((oneBlockDiagLTI d (1 - 3 * l₁ / (2 * l₃) * α)
      (α * Real.sqrt (9 * l₁ ^ 2 / (4 * l₃ ^ 2) - 3 * a / l₃))).expScale ρ).hInftyNorm =
      Real.sqrt (1 - 4 * l₃ * a / (3 * l₁ ^ 2)) / (2 * l₃ / (3 * l₁ * α) * (ρ - 1) + 1) := by
  set q := 3 * l₁ / (2 * l₃) * α
  have hq0 : 0 < q := mul_pos (div_pos (mul_pos (by norm_num) hl₁) (mul_pos (by norm_num) hl₃)) hα0
  have hq1 : q ≤ 1 := by
    dsimp [q]; rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    have := (le_div_iff₀ (by positivity)).mp hα1
    linarith
  rw [block1_sqrt_factor hl₁ hl₃ α,
    hInftyNorm_expScale_oneBlockDiagLTI_of_le_one d hρ hq0 hq1 (Real.sqrt_nonneg _) hstab]
  congr 1
  dsimp [q]; field_simp [hl₁.ne', hl₃.ne', hα0.ne']

/-- Exact $\mathcal{H}_\infty$ norm formula for the first diagonal block $\hat P'_{\rho,1}(z)$
when $\alpha \ge \frac{2\lambda_3}{3\lambda_1}$. -/
theorem hInftyNorm_expScale_transformedPlant_block1_one_le (d : ℕ) [NeZero d]
    {a l₁ l₃ α ρ : ℝ} (hρ : 0 < ρ) (hl₁ : 0 < l₁) (hl₃ : 0 < l₃)
    (hα1 : 2 * l₃ / (3 * l₁) ≤ α) (hstab : |1 - 3 * l₁ / (2 * l₃) * α| < ρ) :
    ((oneBlockDiagLTI d (1 - 3 * l₁ / (2 * l₃) * α)
      (α * Real.sqrt (9 * l₁ ^ 2 / (4 * l₃ ^ 2) - 3 * a / l₃))).expScale ρ).hInftyNorm =
      Real.sqrt (1 - 4 * l₃ * a / (3 * l₁ ^ 2)) / (2 * l₃ / (3 * l₁ * α) * (1 + ρ) - 1) := by
  set q := 3 * l₁ / (2 * l₃) * α
  have hα0 : 0 < α := lt_of_lt_of_le (div_pos (by positivity) (by positivity)) hα1
  have hq1 : 1 ≤ q := by
    dsimp [q]; rw [div_mul_eq_mul_div, one_le_div (by positivity)]
    have := (div_le_iff₀ (by positivity)).mp hα1
    linarith
  rw [block1_sqrt_factor hl₁ hl₃ α,
    hInftyNorm_expScale_oneBlockDiagLTI_of_one_le d hρ hq1 (Real.sqrt_nonneg _) hstab]
  congr 1
  dsimp [q]; field_simp [hl₁.ne', hl₃.ne', hα0.ne']

/-- Exact $\mathcal{H}_\infty$ norm formula for the second diagonal block $\hat P'_{\rho,2}(z)$
when $0 < \beta \le \frac{2\lambda_4}{\lambda_2}$. -/
theorem hInftyNorm_expScale_transformedPlant_block2_le_one (d : ℕ) [NeZero d]
    {b l₂ l₄ β ρ : ℝ} (hρ : 0 < ρ) (hl₂ : 0 < l₂) (hl₄ : 0 < l₄) (hβ0 : 0 < β)
    (hβ1 : β ≤ 2 * l₄ / l₂) (hstab : |1 - l₂ / (2 * l₄) * β| < ρ) :
    ((oneBlockDiagLTI d (1 - l₂ / (2 * l₄) * β)
      (β * Real.sqrt (l₂ ^ 2 / (4 * l₄ ^ 2) - b / l₄))).expScale ρ).hInftyNorm =
      Real.sqrt (1 - 4 * l₄ * b / l₂ ^ 2) / (2 * l₄ / (l₂ * β) * (ρ - 1) + 1) := by
  set q := l₂ / (2 * l₄) * β
  have hq0 : 0 < q := mul_pos (div_pos hl₂ (mul_pos (by norm_num) hl₄)) hβ0
  have hq1 : q ≤ 1 := by
    dsimp [q]; rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    have := (le_div_iff₀ hl₂).mp hβ1
    linarith
  rw [block2_sqrt_factor hl₂ hl₄ β,
    hInftyNorm_expScale_oneBlockDiagLTI_of_le_one d hρ hq0 hq1 (Real.sqrt_nonneg _) hstab]
  congr 1
  dsimp [q]; field_simp [hl₂.ne', hl₄.ne', hβ0.ne']

/-- Exact $\mathcal{H}_\infty$ norm formula for the second diagonal block $\hat P'_{\rho,2}(z)$
when $\beta \ge \frac{2\lambda_4}{\lambda_2}$. -/
theorem hInftyNorm_expScale_transformedPlant_block2_one_le (d : ℕ) [NeZero d]
    {b l₂ l₄ β ρ : ℝ} (hρ : 0 < ρ) (hl₂ : 0 < l₂) (hl₄ : 0 < l₄)
    (hβ1 : 2 * l₄ / l₂ ≤ β) (hstab : |1 - l₂ / (2 * l₄) * β| < ρ) :
    ((oneBlockDiagLTI d (1 - l₂ / (2 * l₄) * β)
      (β * Real.sqrt (l₂ ^ 2 / (4 * l₄ ^ 2) - b / l₄))).expScale ρ).hInftyNorm =
      Real.sqrt (1 - 4 * l₄ * b / l₂ ^ 2) / (2 * l₄ / (l₂ * β) * (1 + ρ) - 1) := by
  set q := l₂ / (2 * l₄) * β
  have hβ0 : 0 < β := lt_of_lt_of_le (div_pos (by positivity) hl₂) hβ1
  have hq1 : 1 ≤ q := by
    dsimp [q]; rw [div_mul_eq_mul_div, one_le_div (by positivity)]
    have := (div_le_iff₀ hl₂).mp hβ1
    linarith
  rw [block2_sqrt_factor hl₂ hl₄ β,
    hInftyNorm_expScale_oneBlockDiagLTI_of_one_le d hρ hq1 (Real.sqrt_nonneg _) hstab]
  congr 1
  dsimp [q]; field_simp [hl₂.ne', hl₄.ne', hβ0.ne']

private lemma twoBlockDiagLTI_expScale {m n : ℕ} (a₁ a₂ b₁ b₂ ρ : ℝ) :
    (twoBlockDiagLTI m n a₁ a₂ b₁ b₂).expScale ρ =
      twoBlockDiagLTI m n (ρ⁻¹ * a₁) (ρ⁻¹ * a₂) (ρ⁻¹ * b₁) (ρ⁻¹ * b₂) := by
  refine DiscreteLTI.ext ?_ ?_ ?_ ?_
  · rw [DiscreteLTI.expScale_A, twoBlockDiagLTI_A, twoBlockDiagLTI_A, twoBlockDiagMat_def,
      twoBlockDiagMat_def]
    ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  · rw [DiscreteLTI.expScale_B, twoBlockDiagLTI_B, twoBlockDiagLTI_B, twoBlockDiagMat_def,
      twoBlockDiagMat_def]
    ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  · rw [DiscreteLTI.expScale_C, twoBlockDiagLTI_C, twoBlockDiagLTI_C]
  · rw [DiscreteLTI.expScale_D, twoBlockDiagLTI_D, twoBlockDiagLTI_D]

private lemma transformedPlant_expScale_eq_of_opt {m n : ℕ} {a b l₁ l₂ l₃ l₄ α β ρ : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 < l₃) (hl₄ : 0 < l₄)
    (hα : α = 2 * l₃ / (3 * l₁)) (hβ : β = 2 * l₄ / l₂) :
    (transformedPlant m n a b l₁ l₂ l₃ l₄ α β).expScale ρ =
      twoBlockDiagLTI m n 0 0
        (ρ⁻¹ * Real.sqrt (1 - 4 * l₃ * a / (3 * l₁ ^ 2)))
        (ρ⁻¹ * Real.sqrt (1 - 4 * l₄ * b / l₂ ^ 2)) := by
  rw [transformedPlant_def, twoBlockDiagLTI_expScale]
  have ha1 : 1 - 3 * l₁ / (2 * l₃) * α = 0 := by
    rw [hα]; field_simp [hl₁.ne', hl₃.ne']; ring
  have ha2 : 1 - l₂ / (2 * l₄) * β = 0 := by
    rw [hβ]; field_simp [hl₂.ne', hl₄.ne']; ring
  have hb1 : α * Real.sqrt (9 * l₁ ^ 2 / (4 * l₃ ^ 2) - 3 * a / l₃) =
      Real.sqrt (1 - 4 * l₃ * a / (3 * l₁ ^ 2)) := by
    rw [block1_sqrt_factor hl₁ hl₃ α, ← sub_eq_zero.mp ha1, one_mul]
  have hb2 : β * Real.sqrt (l₂ ^ 2 / (4 * l₄ ^ 2) - b / l₄) =
      Real.sqrt (1 - 4 * l₄ * b / l₂ ^ 2) := by
    rw [block2_sqrt_factor hl₂ hl₄ β, ← sub_eq_zero.mp ha2, one_mul]
  rw [ha1, ha2, hb1, hb2, mul_zero]

/-- Exact $\mathcal{H}_\infty$ norm of `(transformedPlant m n a b l₁ l₂ l₃ l₄ α β).expScale ρ`
when $\alpha = \frac{2\lambda_3}{3\lambda_1}$, $\beta = \frac{2\lambda_4}{\lambda_2}$, and
$m > 0, n > 0$. -/
theorem hInftyNorm_expScale_transformedPlant_of_opt_stepsize {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {a b l₁ l₂ l₃ l₄ α β ρ : ℝ} (hρ : 0 < ρ)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 < l₃) (hl₄ : 0 < l₄)
    (hα : α = 2 * l₃ / (3 * l₁)) (hβ : β = 2 * l₄ / l₂) :
    ((transformedPlant m n a b l₁ l₂ l₃ l₄ α β).expScale ρ).hInftyNorm =
      max (Real.sqrt (1 - 4 * l₃ * a / (3 * l₁ ^ 2)) / ρ)
        (Real.sqrt (1 - 4 * l₄ * b / l₂ ^ 2) / ρ) := by
  rw [transformedPlant_expScale_eq_of_opt hl₁ hl₂ hl₃ hl₄ hα hβ,
    hInftyNorm_twoBlockDiagLTI hm hn (by norm_num) (by norm_num)
      (mul_nonneg (inv_nonneg.mpr hρ.le) (Real.sqrt_nonneg _))
      (mul_nonneg (inv_nonneg.mpr hρ.le) (Real.sqrt_nonneg _))]
  simp only [abs_zero, sub_zero, div_one, inv_mul_eq_div]

/-- Operator gain bound for `(transformedPlant m n a b l₁ l₂ l₃ l₄ α β).expScale ρ` for all
$m, n \in \mathbb{N}$ when $\alpha = \frac{2\lambda_3}{3\lambda_1}$ and
$\beta = \frac{2\lambda_4}{\lambda_2}$. -/
theorem operatorGain_expScale_transformedPlant_le_of_opt_stepsize (m n : ℕ)
    {a b l₁ l₂ l₃ l₄ α β ρ : ℝ} (hρ : 0 < ρ)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 < l₃) (hl₄ : 0 < l₄)
    (hα : α = 2 * l₃ / (3 * l₁)) (hβ : β = 2 * l₄ / l₂) :
    IsBoundedCausal ((transformedPlant m n a b l₁ l₂ l₃ l₄ α β).expScale ρ).ioMap ∧
      operatorGain ((transformedPlant m n a b l₁ l₂ l₃ l₄ α β).expScale ρ).ioMap ≤
        max (Real.sqrt (1 - 4 * l₃ * a / (3 * l₁ ^ 2)) / ρ)
          (Real.sqrt (1 - 4 * l₄ * b / l₂ ^ 2) / ρ) := by
  rw [transformedPlant_expScale_eq_of_opt hl₁ hl₂ hl₃ hl₄ hα hβ]
  have hb₁ : 0 ≤ ρ⁻¹ * Real.sqrt (1 - 4 * l₃ * a / (3 * l₁ ^ 2)) :=
    mul_nonneg (inv_nonneg.mpr hρ.le) (Real.sqrt_nonneg _)
  have hb₂ : 0 ≤ ρ⁻¹ * Real.sqrt (1 - 4 * l₄ * b / l₂ ^ 2) :=
    mul_nonneg (inv_nonneg.mpr hρ.le) (Real.sqrt_nonneg _)
  refine ⟨isBoundedCausal_ioMap_twoBlockDiagLTI m n (by norm_num) (by norm_num) hb₁ hb₂, ?_⟩
  have hle := operatorGain_ioMap_twoBlockDiagLTI_le m n (a₁ := 0) (a₂ := 0)
    (by norm_num) (by norm_num) hb₁ hb₂
  simpa [abs_zero, sub_zero, div_one, inv_mul_eq_div] using hle

/-- Exponential stability of `[transformedPlant, memorylessOp transformedPhi]` with rate $\rho$
from any valid quadratic IQC and rate $\rho \in (0, 1)$ strictly exceeding both diagonal block
gains. -/
theorem exp_stable_transformedPlant_of_iqc {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {a b l₁ l₂ l₃ l₄ α β ρ : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 < l₃) (hl₄ : 0 < l₄)
    (hα : α = 2 * l₃ / (3 * l₁)) (hβ : β = 2 * l₄ / l₂)
    (ha : a < 3 * l₁ ^ 2 / (4 * l₃)) (hb : b < l₂ ^ 2 / (4 * l₄))
    (hIQC : ∀ x : EuclideanSpace ℝ (Fin (m + n)),
      ⟪blockJoin x (controlPhi f g α β x),
        Matrix.toEuclideanLin (iqcMatrixN0 m n a b l₁ l₂ l₃ l₄)
          (blockJoin x (controlPhi f g α β x))⟫_ℝ ≤ 0)
    (hρ_pos : Real.sqrt (1 - 4 * l₃ * a / (3 * l₁ ^ 2)) < ρ)
    (hρ_pos2 : Real.sqrt (1 - 4 * l₄ * b / l₂ ^ 2) < ρ) (hρ_lt_one : ρ < 1) :
    IsExpStableWithRate (transformedPlant m n a b l₁ l₂ l₃ l₄ α β)
      (memorylessOp (transformedPhi f g a b l₁ l₂ l₃ l₄ α β)) ρ := by
  have hρ_gt_zero : 0 < ρ := lt_of_le_of_lt (Real.sqrt_nonneg _) hρ_pos
  have hα_pos : 0 < α := by rw [hα]; positivity
  have hβ_pos : 0 < β := by rw [hβ]; positivity
  have hMin : (transformedPlant m n a b l₁ l₂ l₃ l₄ α β).IsMinimal :=
    isMinimal_transformedPlant m n hα_pos hβ_pos hl₃ hl₄ ha hb
  obtain ⟨hP_bc, hP_gain⟩ :=
    operatorGain_expScale_transformedPlant_le_of_opt_stepsize m n hρ_gt_zero hl₁ hl₂ hl₃ hl₄ hα hβ
  have hK_bc := isBoundedCausal_expModified_transformedPhi_of_iqc hρ_gt_zero hl₃ hl₄ ha hb hIQC
  have hK_gain := operatorGain_expModified_transformedPhi_le_one_of_iqc
    hρ_gt_zero hl₃ hl₄ ha hb hIQC
  have hP_lt_one :
      operatorGain ((transformedPlant m n a b l₁ l₂ l₃ l₄ α β).expScale ρ).ioMap < 1 := by
    have hmax : max (Real.sqrt (1 - 4 * l₃ * a / (3 * l₁ ^ 2)) / ρ)
        (Real.sqrt (1 - 4 * l₄ * b / l₂ ^ 2) / ρ) < 1 :=
      max_lt ((div_lt_one hρ_gt_zero).mpr hρ_pos) ((div_lt_one hρ_gt_zero).mpr hρ_pos2)
    exact lt_of_le_of_lt hP_gain hmax
  have hProd :
      operatorGain (expModifiedMemoryless (transformedPhi f g a b l₁ l₂ l₃ l₄ α β) ρ) *
        operatorGain ((transformedPlant m n a b l₁ l₂ l₃ l₄ α β).expScale ρ).ioMap < 1 := by
    calc
      operatorGain (expModifiedMemoryless (transformedPhi f g a b l₁ l₂ l₃ l₄ α β) ρ) *
          operatorGain ((transformedPlant m n a b l₁ l₂ l₃ l₄ α β).expScale ρ).ioMap
        ≤ 1 * operatorGain ((transformedPlant m n a b l₁ l₂ l₃ l₄ α β).expScale ρ).ioMap :=
          mul_le_mul_of_nonneg_right hK_gain (operatorGain_nonneg _)
      _ = operatorGain ((transformedPlant m n a b l₁ l₂ l₃ l₄ α β).expScale ρ).ioMap := one_mul _
      _ < 1 := hP_lt_one
  have hWP_scaled : IsWellPosed ((transformedPlant m n a b l₁ l₂ l₃ l₄ α β).expScale ρ)
      (expModifiedMemoryless (transformedPhi f g a b l₁ l₂ l₃ l₄ α β) ρ) :=
    isWellPosed_of_D_eq_zero (by rw [DiscreteLTI.expScale_D, transformedPlant_D])
      (isCausal_expModifiedMemoryless _ _)
  have hBIBO := small_gain_bibo hWP_scaled hP_bc hK_bc hProd
  exact exp_stable_of_expModified_bibo hMin ⟨hρ_gt_zero, hρ_lt_one⟩ hBIBO

/-- Transfer of exponential stability from `[transformedPlant, memorylessOp transformedPhi]`
to the shifted single-loop state trajectory `stateIter f g α β ω₀ v₀`. -/
theorem exp_stable_stateIter_of_iqc {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {a b l₁ l₂ l₃ l₄ α β ρ : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 < l₃) (hl₄ : 0 < l₄)
    (hα : α = 2 * l₃ / (3 * l₁)) (hβ : β = 2 * l₄ / l₂)
    (ha : a < 3 * l₁ ^ 2 / (4 * l₃)) (hb : b < l₂ ^ 2 / (4 * l₄))
    (hIQC : ∀ x : EuclideanSpace ℝ (Fin (m + n)),
      ⟪blockJoin x (controlPhi f g α β x),
        Matrix.toEuclideanLin (iqcMatrixN0 m n a b l₁ l₂ l₃ l₄)
          (blockJoin x (controlPhi f g α β x))⟫_ℝ ≤ 0)
    (hρ_pos : Real.sqrt (1 - 4 * l₃ * a / (3 * l₁ ^ 2)) < ρ)
    (hρ_pos2 : Real.sqrt (1 - 4 * l₄ * b / l₂ ^ 2) < ρ) (hρ_lt_one : ρ < 1) :
    ∃ c > 0, ∀ (ω₀ : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ),
      ‖stateIter f g α β ω₀ v₀ k‖ ≤ c * ρ ^ k * ‖statePoint f g ω₀ v₀‖ := by
  obtain ⟨_, _, c', hc'_pos, hdecay⟩ := exp_stable_transformedPlant_of_iqc
    hl₁ hl₂ hl₃ hl₄ hα hβ ha hb hIQC hρ_pos hρ_pos2 hρ_lt_one
  have hβ_ne : β ≠ 0 := by rw [hβ]; positivity
  let c₁ : ℝ := max (1 / Real.sqrt (3 * l₁ ^ 2 / (4 * l₃) - a))
    (1 / Real.sqrt (l₂ ^ 2 / (4 * l₄) - b))
  let c₂ : ℝ := max (Real.sqrt (3 * l₁ ^ 2 / (4 * l₃) - a)) (Real.sqrt (l₂ ^ 2 / (4 * l₄) - b))
  have hc₁_nn : 0 ≤ c₁ := le_trans (by positivity) (le_max_left _ _)
  refine ⟨c₁ * c' * c₂ + 1, by positivity, fun ω₀ v₀ k ↦ ?_⟩
  have hlink := stateIter_eq_M1_closedLoopState_transformedPlant f g (α := α)
    hl₃ hl₄ ha hb hβ_ne ω₀ v₀ k
  have hm1 : ‖stateIter f g α β ω₀ v₀ k‖ ≤
      c₁ * ‖closedLoopState (transformedPlant m n a b l₁ l₂ l₃ l₄ α β)
        (memorylessOp (transformedPhi f g a b l₁ l₂ l₃ l₄ α β))
        (Matrix.toEuclideanLin (sectorBlockM1Inv m n a b l₁ l₂ l₃ l₄) (statePoint f g ω₀ v₀))
        0 0 k‖ := by
    rw [← hlink, sectorBlockM1_def]
    exact norm_toEuclideanLin_twoBlockDiagMat_le (by positivity) (by positivity) _
  have hm1i : ‖Matrix.toEuclideanLin (sectorBlockM1Inv m n a b l₁ l₂ l₃ l₄)
      (statePoint f g ω₀ v₀)‖ ≤ c₂ * ‖statePoint f g ω₀ v₀‖ := by
    rw [sectorBlockM1Inv_def]
    exact norm_toEuclideanLin_twoBlockDiagMat_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) _
  have hdec := hdecay (Matrix.toEuclideanLin (sectorBlockM1Inv m n a b l₁ l₂ l₃ l₄)
    (statePoint f g ω₀ v₀)) k
  have hρ_nn : 0 ≤ ρ := (lt_of_le_of_lt (Real.sqrt_nonneg _) hρ_pos).le
  calc
    ‖stateIter f g α β ω₀ v₀ k‖
      ≤ c₁ * (c' * ρ ^ k * ‖Matrix.toEuclideanLin (sectorBlockM1Inv m n a b l₁ l₂ l₃ l₄)
          (statePoint f g ω₀ v₀)‖) :=
        hm1.trans (mul_le_mul_of_nonneg_left hdec hc₁_nn)
    _ ≤ c₁ * (c' * ρ ^ k * (c₂ * ‖statePoint f g ω₀ v₀‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hm1i (mul_nonneg hc'_pos.le (pow_nonneg hρ_nn k))) hc₁_nn
    _ = (c₁ * c' * c₂) * ρ ^ k * ‖statePoint f g ω₀ v₀‖ := by ring
    _ ≤ (c₁ * c' * c₂ + 1) * ρ ^ k * ‖statePoint f g ω₀ v₀‖ := by
        have hpos : 0 ≤ ρ ^ k * ‖statePoint f g ω₀ v₀‖ :=
          mul_nonneg (pow_nonneg hρ_nn k) (norm_nonneg _)
        nlinarith

end HInftyAndSmallGain

/-! ### 3. Parameter Feasibility and Main Linear Convergence Theorems -/

section FeasibilityAndConvergence

private lemma hv_pos_of_stepsize_ratio {μ_f μ_g H_v H α β : ℝ}
    (hH_v : 0 ≤ H_v) (hα : 0 < α) (hβ : 0 < β)
    (hRatio : α / β ^ 2 < 2 * μ_f * μ_g ^ 4 / (81 * H_v ^ 2 * H ^ 2)) :
    0 < H_v := by
  by_contra hle
  have h0 : H_v = 0 := le_antisymm (not_lt.mp hle) hH_v
  rw [h0] at hRatio
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
    div_zero] at hRatio
  linarith [div_pos hα (sq_pos_of_pos hβ)]

private lemma feasible_iqcCoeffA_props {μ_g μ_f H_ω H_v H α l₁ : ℝ}
    (hμ_g : 0 < μ_g) (hμ_f : 0 < μ_f) (hH_v : 0 < H_v) (hH : 0 < H)
    (hα0 : 0 < α) (hl₁ : 0 < l₁)
    (hα_1 : α < μ_f / (8 * (H_ω ^ 2 + 2 * H_v ^ 2 * H ^ 2 / μ_g ^ 2)))
    (hα_2 : α < 1 / (24 * μ_f)) :
    let l₃ : ℝ := 3 / 2 * α * l₁
    0 < iqcCoeffA μ_f H_ω H_v μ_g H l₁ l₃ ∧
      iqcCoeffA μ_f H_ω H_v μ_g H l₁ l₃ < 3 * l₁ ^ 2 / (4 * l₃) ∧
      iqcCoeffASharp μ_f H_ω H_v μ_g H l₁ l₃ < 3 * l₁ ^ 2 / (4 * l₃) ∧
      (1 - 4 * l₃ * iqcCoeffA μ_f H_ω H_v μ_g H l₁ l₃ / (3 * l₁ ^ 2) =
        1 - 3 * μ_f * α / 4 *
          (1 - 8 * (H_ω ^ 2 + 2 * H_v ^ 2 * H ^ 2 / μ_g ^ 2) * α / μ_f)) ∧
      (1 - 4 * l₃ * iqcCoeffASharp μ_f H_ω H_v μ_g H l₁ l₃ / (3 * l₁ ^ 2) <
        1 - 3 * μ_f * α / 4 *
          (1 - 8 * (H_ω ^ 2 + 2 * H_v ^ 2 * H ^ 2 / μ_g ^ 2) * α / μ_f)) := by
  intro l₃
  have hl₃ : 0 < l₃ := by dsimp [l₃]; positivity
  have hrhs : 3 * l₁ ^ 2 / (4 * l₃) = l₁ / (2 * α) := by
    dsimp [l₃]; field_simp [hl₁.ne', hα0.ne']; ring
  have hμα : μ_f * α < 1 / 24 := by
    have := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 24) hμ_f)).mp hα_2
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hsum_pos : 0 < H_ω ^ 2 + 2 * H_v ^ 2 * H ^ 2 / μ_g ^ 2 := by positivity
    have hmul : 3 * (H_ω ^ 2 + 2 * H_v ^ 2 * H ^ 2 / μ_g ^ 2) * α < 3 * μ_f / 8 := by
      have h1 := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8) hsum_pos)).mp hα_1
      linarith
    have ha_eq : iqcCoeffA μ_f H_ω H_v μ_g H l₁ l₃ =
        l₁ * (3 * μ_f / 8 - 3 * (H_ω ^ 2 + 2 * H_v ^ 2 * H ^ 2 / μ_g ^ 2) * α) := by
      rw [iqcCoeffA_def]; dsimp [l₃]; ring
    rw [ha_eq]
    exact mul_pos hl₁ (sub_pos.mpr hmul)
  · rw [hrhs, lt_div_iff₀ (mul_pos (by norm_num) hα0), iqcCoeffA_def]
    have hnn : 0 ≤ 2 * (H_ω ^ 2 + 2 * (H_v ^ 2 * H ^ 2 / μ_g ^ 2)) * l₃ * (2 * α) := by
      positivity
    nlinarith
  · rw [hrhs, lt_div_iff₀ (mul_pos (by norm_num) hα0), iqcCoeffASharp_def]
    have hnn : 0 ≤ 2 * (H_ω ^ 2 + 2 * (H_v ^ 2 * H ^ 2 / μ_g ^ 2)) * l₃ * (2 * α) := by
      positivity
    nlinarith
  · rw [iqcCoeffA_def]; dsimp [l₃]
    field_simp [hl₁.ne', hμ_f.ne', hμ_g.ne']; ring
  · rw [iqcCoeffASharp_def]
    have hsub :
        (1 - 3 * μ_f * α / 4 *
            (1 - 8 * (H_ω ^ 2 + 2 * H_v ^ 2 * H ^ 2 / μ_g ^ 2) * α / μ_f)) -
          (1 - 4 * l₃ *
            (7 * μ_f / 8 * l₁ - 2 * (H_ω ^ 2 + 2 * (H_v ^ 2 * H ^ 2 / μ_g ^ 2)) * l₃) /
            (3 * l₁ ^ 2)) = μ_f * α := by
      dsimp [l₃]; field_simp [hl₁.ne', hμ_f.ne', hμ_g.ne']; ring
    linarith [mul_pos hμ_f hα0]

private lemma feasible_iqcCoeffB_props {μ_g L_g μ_f H_v α β : ℝ}
    (hμ_g : 0 < μ_g) (hL_g : 0 < L_g) (hμ_f : 0 < μ_f) (hH_v : 0 < H_v)
    (hα0 : 0 < α) (hβ0 : 0 < β)
    (hβ_1 : β < μ_g / (8 * L_g ^ 2)) (hβ_2 : β < 1 / (4 * μ_g)) :
    let l₁ : ℝ := μ_g / 8
    let l₂ : ℝ := 2 * H_v ^ 2 / μ_f + 6 * H_v ^ 2 * α
    let l₃ : ℝ := 3 / 2 * α * l₁
    let l₄ : ℝ := 1 / 2 * β * l₂
    0 < iqcCoeffB μ_f H_v μ_g L_g l₁ l₂ l₃ l₄ ∧
      iqcCoeffB μ_f H_v μ_g L_g l₁ l₂ l₃ l₄ < l₂ ^ 2 / (4 * l₄) ∧
      iqcCoeffBSharp μ_f H_v μ_g L_g l₁ l₂ l₃ l₄ < l₂ ^ 2 / (4 * l₄) ∧
      (1 - 4 * l₄ * iqcCoeffB μ_f H_v μ_g L_g l₁ l₂ l₃ l₄ / l₂ ^ 2 =
        1 - μ_g * β / 2 * (1 - 4 * L_g ^ 2 * β / μ_g)) ∧
      (1 - 4 * l₄ * iqcCoeffBSharp μ_f H_v μ_g L_g l₁ l₂ l₃ l₄ / l₂ ^ 2 <
        1 - μ_g * β / 2 * (1 - 4 * L_g ^ 2 * β)) := by
  intro l₁ l₂ l₃ l₄
  have hl₂ : 0 < l₂ := by dsimp [l₂]; positivity
  have hrhs : l₂ ^ 2 / (4 * l₄) = l₂ / (2 * β) := by
    dsimp [l₄]; field_simp [hl₂.ne', hβ0.ne']; ring
  have hb_eq : iqcCoeffB μ_f H_v μ_g L_g l₁ l₂ l₃ l₄ = l₂ * (μ_g / 4 - L_g ^ 2 * β) := by
    rw [iqcCoeffB_def]; dsimp [l₁, l₂, l₃, l₄]
    field_simp [hμ_f.ne', hl₂.ne']; ring
  have hbS_eq : iqcCoeffBSharp μ_f H_v μ_g L_g l₁ l₂ l₃ l₄ =
      l₂ * (3 * μ_g / 4 - L_g ^ 2 * β) := by
    rw [iqcCoeffBSharp_def]; dsimp [l₁, l₂, l₃, l₄]
    field_simp [hμ_f.ne', hl₂.ne']; ring
  have hL : L_g ^ 2 * β < μ_g / 8 := by
    have := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8) (sq_pos_of_pos hL_g))).mp hβ_1
    linarith
  have hμβ : μ_g * β < 1 / 4 := by
    have := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hμ_g)).mp hβ_2
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hb_eq]; exact mul_pos hl₂ (by linarith)
  · rw [hb_eq, hrhs, lt_div_iff₀ (mul_pos (by norm_num) hβ0)]
    have hpos_L : 0 ≤ L_g ^ 2 * β * (2 * β) := by positivity
    nlinarith
  · rw [hbS_eq, hrhs, lt_div_iff₀ (mul_pos (by norm_num) hβ0)]
    have hpos_L : 0 ≤ L_g ^ 2 * β * (2 * β) := by positivity
    nlinarith
  · rw [hb_eq]; dsimp [l₄]
    field_simp [hμ_g.ne', hl₂.ne']
  · rw [hbS_eq]
    have hsub :
        (1 - μ_g * β / 2 * (1 - 4 * L_g ^ 2 * β)) -
          (1 - 4 * l₄ * (l₂ * (3 * μ_g / 4 - L_g ^ 2 * β)) / l₂ ^ 2) =
          μ_g * β + 2 * (μ_g - 1) * L_g ^ 2 * β ^ 2 := by
      dsimp [l₄]; field_simp [hl₂.ne']; ring
    have hpos : 0 < μ_g * β + 2 * (μ_g - 1) * L_g ^ 2 * β ^ 2 := by
      by_cases hμ1 : 1 ≤ μ_g
      · have hnn : 0 ≤ 2 * (μ_g - 1) * L_g ^ 2 * β ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hμ1)) (sq_nonneg L_g))
            (sq_nonneg β)
        linarith [mul_pos hμ_g hβ0]
      · push Not at hμ1
        have h1 : (1 - μ_g) * (2 * L_g ^ 2 * β ^ 2) ≤ 1 * (2 * L_g ^ 2 * β ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h2 : 2 * L_g ^ 2 * β ^ 2 < μ_g * β / 4 := by
          have := mul_lt_mul_of_pos_right hL hβ0
          linarith
        linarith [mul_pos hμ_g hβ0]
    linarith

private lemma feasible_assum3_prop {μ_g μ_f H_v H α β : ℝ}
    (hμ_g : 0 < μ_g) (hμ_f : 0 < μ_f) (hH_v : 0 < H_v) (hH : 0 < H)
    (hα0 : 0 < α) (hβ0 : 0 < β)
    (hα_2 : α < 1 / (24 * μ_f)) (hβ_2 : β < 1 / (4 * μ_g))
    (hRatio : α / β ^ 2 < 2 * μ_f * μ_g ^ 4 / (81 * H_v ^ 2 * H ^ 2)) :
    let l₁ : ℝ := μ_g / 8
    let l₂ : ℝ := 2 * H_v ^ 2 / μ_f + 6 * H_v ^ 2 * α
    let l₃ : ℝ := 3 / 2 * α * l₁
    let l₄ : ℝ := 1 / 2 * β * l₂
    2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3) * l₂ +
      2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2) * l₄ ≤ 2 / 3 * l₃ := by
  intro l₁ l₂ l₃ l₄
  have hl₁ : 0 < l₁ := by dsimp [l₁]; positivity
  have hl₂ : 0 < l₂ := by dsimp [l₂]; positivity
  have hβμ : 2 / (β * μ_g) + 1 < 9 / (4 * β * μ_g) := by
    have h1 : 1 < 1 / (4 * β * μ_g) := by
      have hlt := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hμ_g)).mp hβ_2
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have h2 : 2 / (β * μ_g) + 1 / (4 * β * μ_g) = 9 / (4 * β * μ_g) := by
      field_simp [hβ0.ne', hμ_g.ne']; ring
    linarith
  have hden : l₂ < 9 * H_v ^ 2 / (4 * μ_f) := by
    dsimp [l₂]
    have h1 : μ_f * α < 1 / 24 := by
      have := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 24) hμ_f)).mp hα_2
      linarith
    have h6 : 6 * H_v ^ 2 * α < H_v ^ 2 / (4 * μ_f) := by
      rw [lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hμ_f)]
      nlinarith [sq_pos_of_pos hH_v]
    have hsum : 2 * H_v ^ 2 / μ_f + H_v ^ 2 / (4 * μ_f) = 9 * H_v ^ 2 / (4 * μ_f) := by
      field_simp [hμ_f.ne']; ring
    linarith
  have hrat_ub : α / β ^ 2 * (27 * H_v ^ 2 * H ^ 2 / (μ_f * μ_g ^ 4)) < 2 / 3 := by
    have hpos_c : 0 < 27 * H_v ^ 2 * H ^ 2 / (μ_f * μ_g ^ 4) := by positivity
    have hmul := mul_lt_mul_of_pos_right hRatio hpos_c
    have heq : 2 * μ_f * μ_g ^ 4 / (81 * H_v ^ 2 * H ^ 2) *
        (27 * H_v ^ 2 * H ^ 2 / (μ_f * μ_g ^ 4)) = 2 / 3 := by
      field_simp [hμ_f.ne', hμ_g.ne', hH_v.ne', hH.ne']; ring
    linarith
  have hlhs_eq :
      2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3) * l₂ +
        2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2) * l₄ =
        l₁ * α * ((2 / (β * μ_g) + 1) * (α * H ^ 2 / (β * μ_g ^ 2)) * (l₂ / l₁)) := by
    dsimp [l₄]; field_simp [hl₁.ne', hβ0.ne', hμ_g.ne']
  have hl₂_l₁ : l₂ / l₁ < 18 * H_v ^ 2 / (μ_f * μ_g) := by
    dsimp [l₁]
    have h8 : l₂ / (μ_g / 8) = 8 * l₂ / μ_g := by ring
    rw [h8, div_lt_iff₀ hμ_g]
    exact (mul_lt_mul_of_pos_left hden (by norm_num : (0 : ℝ) < 8)).trans_eq
      (by field_simp [hμ_f.ne', hμ_g.ne']; ring)
  have hprod1 : (2 / (β * μ_g) + 1) * (α * H ^ 2 / (β * μ_g ^ 2)) * (l₂ / l₁) <
      (9 / (4 * β * μ_g)) * (α * H ^ 2 / (β * μ_g ^ 2)) * (18 * H_v ^ 2 / (μ_f * μ_g)) := by
    have ha_pos : 0 < α * H ^ 2 / (β * μ_g ^ 2) := by positivity
    have hc_pos : 0 < 9 / (4 * β * μ_g) := by positivity
    have hd_pos : 0 < l₂ / l₁ := div_pos hl₂ hl₁
    calc
      (2 / (β * μ_g) + 1) * (α * H ^ 2 / (β * μ_g ^ 2)) * (l₂ / l₁)
        < (9 / (4 * β * μ_g)) * (α * H ^ 2 / (β * μ_g ^ 2)) * (l₂ / l₁) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hβμ ha_pos) hd_pos
      _ < (9 / (4 * β * μ_g)) * (α * H ^ 2 / (β * μ_g ^ 2)) * (18 * H_v ^ 2 / (μ_f * μ_g)) :=
          mul_lt_mul_of_pos_left hl₂_l₁ (mul_pos hc_pos ha_pos)
  have hsimp : (9 / (4 * β * μ_g)) * (α * H ^ 2 / (β * μ_g ^ 2)) *
      (18 * H_v ^ 2 / (μ_f * μ_g)) =
      α / β ^ 2 * (27 * H_v ^ 2 * H ^ 2 / (μ_f * μ_g ^ 4)) * (3 / 2) := by
    field_simp [hβ0.ne', hμ_g.ne', hμ_f.ne']; ring
  have hrhs_eq : 2 / 3 * l₃ = l₁ * α * 1 := by dsimp [l₃]; ring
  rw [hlhs_eq, hrhs_eq]
  have hlt1 : (2 / (β * μ_g) + 1) * (α * H ^ 2 / (β * μ_g ^ 2)) * (l₂ / l₁) < 1 := by
    nlinarith
  exact mul_le_mul_of_nonneg_left hlt1.le (mul_nonneg hl₁.le hα0.le)

/-- Multiplier feasibility for `(iqcCoeffA, iqcCoeffB)` and `(iqcCoeffASharp, iqcCoeffBSharp)`
under the step-size conditions on $\alpha$, $\beta$, and $\alpha / \beta^2$. -/
theorem exists_feasible_multipliers {μ_g L_g μ_f H_ω H_v H α β : ℝ}
    (hμ_g : 0 < μ_g) (hL_g : 0 < L_g) (hμ_f : 0 < μ_f) (hH_v : 0 ≤ H_v)
    (hH : 0 < H) (hα0 : 0 < α) (hβ0 : 0 < β)
    (hα_lt : α < min (μ_f / (8 * (H_ω ^ 2 + 2 * H_v ^ 2 * H ^ 2 / μ_g ^ 2))) (1 / (24 * μ_f)))
    (hβ_lt : β < min (μ_g / (8 * L_g ^ 2)) (1 / (4 * μ_g)))
    (hRatio : α / β ^ 2 < 2 * μ_f * μ_g ^ 4 / (81 * H_v ^ 2 * H ^ 2)) :
    ∃ l₁ l₂ l₃ l₄ : ℝ,
      0 < l₁ ∧ 0 < l₂ ∧ 0 < l₃ ∧ 0 < l₄ ∧
      α = 2 * l₃ / (3 * l₁) ∧ β = 2 * l₄ / l₂ ∧
      0 < iqcCoeffA μ_f H_ω H_v μ_g H l₁ l₃ ∧
      iqcCoeffA μ_f H_ω H_v μ_g H l₁ l₃ < 3 * l₁ ^ 2 / (4 * l₃) ∧
      iqcCoeffASharp μ_f H_ω H_v μ_g H l₁ l₃ < 3 * l₁ ^ 2 / (4 * l₃) ∧
      0 < iqcCoeffB μ_f H_v μ_g L_g l₁ l₂ l₃ l₄ ∧
      iqcCoeffB μ_f H_v μ_g L_g l₁ l₂ l₃ l₄ < l₂ ^ 2 / (4 * l₄) ∧
      iqcCoeffBSharp μ_f H_v μ_g L_g l₁ l₂ l₃ l₄ < l₂ ^ 2 / (4 * l₄) ∧
      (2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3) * l₂ +
        2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2) * l₄ ≤ 2 / 3 * l₃) ∧
      (1 - 4 * l₃ * iqcCoeffA μ_f H_ω H_v μ_g H l₁ l₃ / (3 * l₁ ^ 2) =
        1 - 3 * μ_f * α / 4 *
          (1 - 8 * (H_ω ^ 2 + 2 * H_v ^ 2 * H ^ 2 / μ_g ^ 2) * α / μ_f)) ∧
      (1 - 4 * l₄ * iqcCoeffB μ_f H_v μ_g L_g l₁ l₂ l₃ l₄ / l₂ ^ 2 =
        1 - μ_g * β / 2 * (1 - 4 * L_g ^ 2 * β / μ_g)) ∧
      (1 - 4 * l₃ * iqcCoeffASharp μ_f H_ω H_v μ_g H l₁ l₃ / (3 * l₁ ^ 2) <
        1 - 3 * μ_f * α / 4 *
          (1 - 8 * (H_ω ^ 2 + 2 * H_v ^ 2 * H ^ 2 / μ_g ^ 2) * α / μ_f)) ∧
      (1 - 4 * l₄ * iqcCoeffBSharp μ_f H_v μ_g L_g l₁ l₂ l₃ l₄ / l₂ ^ 2 <
        1 - μ_g * β / 2 * (1 - 4 * L_g ^ 2 * β)) := by
  have hH_v_pos : 0 < H_v := hv_pos_of_stepsize_ratio hH_v hα0 hβ0 hRatio
  have hα_1 : α < μ_f / (8 * (H_ω ^ 2 + 2 * H_v ^ 2 * H ^ 2 / μ_g ^ 2)) :=
    lt_of_lt_of_le hα_lt (min_le_left _ _)
  have hα_2 : α < 1 / (24 * μ_f) := lt_of_lt_of_le hα_lt (min_le_right _ _)
  have hβ_1 : β < μ_g / (8 * L_g ^ 2) := lt_of_lt_of_le hβ_lt (min_le_left _ _)
  have hβ_2 : β < 1 / (4 * μ_g) := lt_of_lt_of_le hβ_lt (min_le_right _ _)
  let l₁ : ℝ := μ_g / 8
  let l₂ : ℝ := 2 * H_v ^ 2 / μ_f + 6 * H_v ^ 2 * α
  let l₃ : ℝ := 3 / 2 * α * l₁
  let l₄ : ℝ := 1 / 2 * β * l₂
  have hl₁_pos : 0 < l₁ := by dsimp [l₁]; positivity
  have hl₂_pos : 0 < l₂ := by dsimp [l₂]; positivity
  have hl₃_pos : 0 < l₃ := by dsimp [l₃]; positivity
  have hl₄_pos : 0 < l₄ := by dsimp [l₄]; positivity
  obtain ⟨ha0, ha_lt, haS_lt, hrate1, hrate1S⟩ :=
    feasible_iqcCoeffA_props hμ_g hμ_f hH_v_pos hH hα0 hl₁_pos hα_1 hα_2
  obtain ⟨hb0, hb_lt, hbS_lt, hrate2, hrate2S⟩ :=
    feasible_iqcCoeffB_props hμ_g hL_g hμ_f hH_v_pos hα0 hβ0 hβ_1 hβ_2
  have hAssum3 := feasible_assum3_prop hμ_g hμ_f hH_v_pos hH hα0 hβ0 hα_2 hβ_2 hRatio
  refine ⟨l₁, l₂, l₃, l₄, hl₁_pos, hl₂_pos, hl₃_pos, hl₄_pos, ?_, ?_,
    ha0, ha_lt, haS_lt, hb0, hb_lt, hbS_lt, hAssum3, hrate1, hrate2, hrate1S, hrate2S⟩
  · dsimp [l₃]; field_simp [hl₁_pos.ne']
  · dsimp [l₄]; field_simp [hl₂_pos.ne']

private lemma state_to_iter_bounds {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ_g H α β c ρ : ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLowerStrongly g μ_g)
    (hCross : AssumptionCrossHessianBound g H)
    (hc : 0 < c) (hρ0 : 0 < ρ)
    (hdecay : ∀ ω₀ v₀ k, ‖stateIter f g α β ω₀ v₀ k‖ ≤ c * ρ ^ k * ‖statePoint f g ω₀ v₀‖) :
    ∃ c_ω > 0, ∃ c_v > 0, ∀ (ω₀ : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin n))
      (k : ℕ),
      ‖omegaIter f g α β ω₀ v₀ k - upperMin f g‖ ≤
        c_ω * ρ ^ k * (‖ω₀ - upperMin f g‖ + ‖v₀ - lowerSol g ω₀‖) ∧
      ‖vIter f g α β ω₀ v₀ k - lowerSol g (upperMin f g)‖ ≤
        c_v * ρ ^ k * (‖ω₀ - upperMin f g‖ + ‖v₀ - lowerSol g ω₀‖) := by
  let H_star : ℝ := H / μ_g
  have hH_star_nn : 0 ≤ H_star := div_nonneg hCross.1.le hLower.1.le
  refine ⟨c, hc, c * (1 + H_star), mul_pos hc (by linarith), fun ω₀ v₀ k ↦ ?_⟩
  have hst := hdecay ω₀ v₀ k
  have hinit : ‖statePoint f g ω₀ v₀‖ ≤
      ‖ω₀ - upperMin f g‖ + ‖v₀ - lowerSol g ω₀‖ := by
    rw [statePoint_def]
    exact norm_blockJoin_le_add _ _
  have hω_le : ‖omegaIter f g α β ω₀ v₀ k - upperMin f g‖ ≤
      ‖stateIter f g α β ω₀ v₀ k‖ := by
    simpa [blockFst_stateIter] using norm_blockFst_le (stateIter f g α β ω₀ v₀ k)
  have hvk_le : ‖vIter f g α β ω₀ v₀ k - lowerSol g (omegaIter f g α β ω₀ v₀ k)‖ ≤
      ‖stateIter f g α β ω₀ v₀ k‖ := by
    simpa [blockSnd_stateIter] using norm_blockSnd_le (stateIter f g α β ω₀ v₀ k)
  have hlip := lowerSol_lipschitz hg hLower hCross (omegaIter f g α β ω₀ v₀ k) (upperMin f g)
  have hv_tri : ‖vIter f g α β ω₀ v₀ k - lowerSol g (upperMin f g)‖ ≤
      (1 + H_star) * ‖stateIter f g α β ω₀ v₀ k‖ := by
    have hsplit : vIter f g α β ω₀ v₀ k - lowerSol g (upperMin f g) =
        (vIter f g α β ω₀ v₀ k - lowerSol g (omegaIter f g α β ω₀ v₀ k)) +
          (lowerSol g (omegaIter f g α β ω₀ v₀ k) - lowerSol g (upperMin f g)) := by abel
    rw [hsplit]
    calc
      ‖(vIter f g α β ω₀ v₀ k - lowerSol g (omegaIter f g α β ω₀ v₀ k)) +
          (lowerSol g (omegaIter f g α β ω₀ v₀ k) - lowerSol g (upperMin f g))‖
        ≤ ‖vIter f g α β ω₀ v₀ k - lowerSol g (omegaIter f g α β ω₀ v₀ k)‖ +
            ‖lowerSol g (omegaIter f g α β ω₀ v₀ k) - lowerSol g (upperMin f g)‖ :=
          norm_add_le _ _
      _ ≤ ‖stateIter f g α β ω₀ v₀ k‖ +
            H_star * ‖omegaIter f g α β ω₀ v₀ k - upperMin f g‖ :=
          add_le_add hvk_le hlip
      _ ≤ ‖stateIter f g α β ω₀ v₀ k‖ + H_star * ‖stateIter f g α β ω₀ v₀ k‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hω_le hH_star_nn)
      _ = (1 + H_star) * ‖stateIter f g α β ω₀ v₀ k‖ := by ring
  have hρk : 0 ≤ c * ρ ^ k := mul_nonneg hc.le (pow_nonneg hρ0.le k)
  have h1 : ‖omegaIter f g α β ω₀ v₀ k - upperMin f g‖ ≤
      c * ρ ^ k * (‖ω₀ - upperMin f g‖ + ‖v₀ - lowerSol g ω₀‖) :=
    hω_le.trans (hst.trans (mul_le_mul_of_nonneg_left hinit hρk))
  have h2 : ‖vIter f g α β ω₀ v₀ k - lowerSol g (upperMin f g)‖ ≤
      (c * (1 + H_star)) * ρ ^ k * (‖ω₀ - upperMin f g‖ + ‖v₀ - lowerSol g ω₀‖) := by
    calc
      ‖vIter f g α β ω₀ v₀ k - lowerSol g (upperMin f g)‖
        ≤ (1 + H_star) * ‖stateIter f g α β ω₀ v₀ k‖ := hv_tri
      _ ≤ (1 + H_star) * (c * ρ ^ k * (‖ω₀ - upperMin f g‖ + ‖v₀ - lowerSol g ω₀‖)) :=
          mul_le_mul_of_nonneg_left (hst.trans (mul_le_mul_of_nonneg_left hinit hρk))
            (by linarith)
      _ = (c * (1 + H_star)) * ρ ^ k * (‖ω₀ - upperMin f g‖ + ‖v₀ - lowerSol g ω₀‖) := by ring
  exact ⟨h1, h2⟩

/-- Tight factor-adjusted linear convergence theorem with lower-level contraction radicand
$1 - \frac{\mu_g\beta}{2}(1 - \frac{4L_g^2\beta}{\mu_g})$. -/
theorem final_convergence_derived {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ_g L_g μ_f H_ω H_v H α β : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLower g μ_g L_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v)
    (hCross : AssumptionCrossHessianBound g H)
    (hα0 : 0 < α) (hβ0 : 0 < β)
    (hα_lt : α < min (μ_f / (8 * (H_ω ^ 2 + 2 * H_v ^ 2 * H ^ 2 / μ_g ^ 2))) (1 / (24 * μ_f)))
    (hβ_lt : β < min (μ_g / (8 * L_g ^ 2)) (1 / (4 * μ_g)))
    (hRatio : α / β ^ 2 < 2 * μ_f * μ_g ^ 4 / (81 * H_v ^ 2 * H ^ 2)) :
    let ρ₀ := max
      (Real.sqrt (1 - 3 * μ_f * α / 4 *
        (1 - 8 * (H_ω ^ 2 + 2 * H_v ^ 2 * H ^ 2 / μ_g ^ 2) * α / μ_f)))
      (Real.sqrt (1 - μ_g * β / 2 * (1 - 4 * L_g ^ 2 * β / μ_g)))
    ∀ ρ ∈ Set.Ioo ρ₀ 1,
      ∃ c_ω > 0, ∃ c_v > 0, ∀ (ω₀ : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin n))
        (k : ℕ),
        ‖omegaIter f g α β ω₀ v₀ k - upperMin f g‖ ≤
          c_ω * ρ ^ k * (‖ω₀ - upperMin f g‖ + ‖v₀ - lowerSol g ω₀‖) ∧
        ‖vIter f g α β ω₀ v₀ k - lowerSol g (upperMin f g)‖ ≤
          c_v * ρ ^ k * (‖ω₀ - upperMin f g‖ + ‖v₀ - lowerSol g ω₀‖) := by
  intro ρ₀ ρ hρ
  obtain ⟨l₁, l₂, l₃, l₄, hl₁, hl₂, hl₃, hl₄, hα_opt, hβ_opt, _, ha_lt, _, _, hb_lt, _,
    hAssum3, hrate1, hrate2, _, _⟩ :=
    exists_feasible_multipliers (H_ω := H_ω) hLower.1.1 hLower.2.1 hUpper.1 hUpper.2.2.1.le
      hCross.1 hα0 hβ0 hα_lt hβ_lt hRatio
  let a := iqcCoeffA μ_f H_ω H_v μ_g H l₁ l₃
  let b := iqcCoeffB μ_f H_v μ_g L_g l₁ l₂ l₃ l₄
  have hIQC := iqc_quadForm_le_zero hf hg hLower hUpper hCross hl₁ hl₂ hl₃ hl₄ hβ0.ne' hAssum3
  have hρ₁ : Real.sqrt (1 - 4 * l₃ * a / (3 * l₁ ^ 2)) < ρ := by
    have hle : Real.sqrt (1 - 4 * l₃ * a / (3 * l₁ ^ 2)) ≤ ρ₀ := by
      dsimp [ρ₀, a]; rw [hrate1]; exact le_max_left _ _
    exact lt_of_le_of_lt hle hρ.1
  have hρ₂ : Real.sqrt (1 - 4 * l₄ * b / l₂ ^ 2) < ρ := by
    have hle : Real.sqrt (1 - 4 * l₄ * b / l₂ ^ 2) ≤ ρ₀ := by
      dsimp [ρ₀, b]; rw [hrate2]; exact le_max_right _ _
    exact lt_of_le_of_lt hle hρ.1
  have hρ_gt0 : 0 < ρ := lt_of_le_of_lt (Real.sqrt_nonneg _) hρ₁
  obtain ⟨c, hc, hdec⟩ := exp_stable_stateIter_of_iqc hl₁ hl₂ hl₃ hl₄
    hα_opt hβ_opt ha_lt hb_lt hIQC hρ₁ hρ₂ hρ.2
  exact state_to_iter_bounds hg hLower.1 hCross hc hρ_gt0 hdec

/-- Linear convergence of the single-loop bilevel optimization algorithm: under the standing
smoothness, strong-convexity, and cross-Hessian assumptions and the three step-size bounds on
$\alpha$, $\beta$, and $\alpha / \beta^2$, the iterates $(\omega_k, v_k)$ converge linearly to
$(\omega^*, v_*(\omega^*))$ at a rate $\rho \in (0, 1)$ satisfying
$\rho \le \max\bigl\{\sqrt{1 - \frac{3\mu_f\alpha}{4}
(1 - \frac{8(H_\omega^2 + 2 H_v^2 H^2/\mu_g^2)\alpha}{\mu_f})}, \sqrt{1 - \frac{\mu_g\beta}{2}
(1 - 4 L_g^2\beta)}\bigr\}$. -/
theorem final_convergence {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ_g L_g μ_f H_ω H_v H α β : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLower g μ_g L_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v)
    (hCross : AssumptionCrossHessianBound g H)
    (hα0 : 0 < α) (hβ0 : 0 < β)
    (hα_lt : α < min (μ_f / (8 * (H_ω ^ 2 + 2 * H_v ^ 2 * H ^ 2 / μ_g ^ 2))) (1 / (24 * μ_f)))
    (hβ_lt : β < min (μ_g / (8 * L_g ^ 2)) (1 / (4 * μ_g)))
    (hRatio : α / β ^ 2 < 2 * μ_f * μ_g ^ 4 / (81 * H_v ^ 2 * H ^ 2)) :
    ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ρ ≤ max
        (Real.sqrt (1 - 3 * μ_f * α / 4 *
          (1 - 8 * (H_ω ^ 2 + 2 * H_v ^ 2 * H ^ 2 / μ_g ^ 2) * α / μ_f)))
        (Real.sqrt (1 - μ_g * β / 2 * (1 - 4 * L_g ^ 2 * β))) ∧
      ∃ c_ω > 0, ∃ c_v > 0, ∀ (ω₀ : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin n))
        (k : ℕ),
        ‖omegaIter f g α β ω₀ v₀ k - upperMin f g‖ ≤
          c_ω * ρ ^ k * (‖ω₀ - upperMin f g‖ + ‖v₀ - lowerSol g ω₀‖) ∧
        ‖vIter f g α β ω₀ v₀ k - lowerSol g (upperMin f g)‖ ≤
          c_v * ρ ^ k * (‖ω₀ - upperMin f g‖ + ‖v₀ - lowerSol g ω₀‖) := by
  obtain ⟨l₁, l₂, l₃, l₄, hl₁, hl₂, hl₃, hl₄, hα_opt, hβ_opt, ha_pos, _, ha_sharp_lt,
    hb_pos, _, hb_sharp_lt, hAssum3, _, _, hrate1_sharp, hrate2_sharp⟩ :=
    exists_feasible_multipliers (H_ω := H_ω) hLower.1.1 hLower.2.1 hUpper.1 hUpper.2.2.1.le
      hCross.1 hα0 hβ0 hα_lt hβ_lt hRatio
  let a := iqcCoeffASharp μ_f H_ω H_v μ_g H l₁ l₃
  let b := iqcCoeffBSharp μ_f H_v μ_g L_g l₁ l₂ l₃ l₄
  have ha_sharp_pos : 0 < a := by
    dsimp [a]; rw [iqcCoeffASharp_def]
    have ha0 := ha_pos; rw [iqcCoeffA_def] at ha0
    linarith [mul_pos hUpper.1 hl₁]
  have hb_sharp_pos : 0 < b := by
    dsimp [b]; rw [iqcCoeffBSharp_def]
    have hb0 := hb_pos; rw [iqcCoeffB_def] at hb0
    linarith [mul_pos hLower.1.1 hl₂]
  have h1_lt : 1 - 4 * l₃ * a / (3 * l₁ ^ 2) < 1 := by
    have : 0 < 4 * l₃ * a / (3 * l₁ ^ 2) := by positivity
    linarith
  have h2_lt : 1 - 4 * l₄ * b / l₂ ^ 2 < 1 := by
    have : 0 < 4 * l₄ * b / l₂ ^ 2 := by positivity
    linarith
  let r_sharp := max (Real.sqrt (1 - 4 * l₃ * a / (3 * l₁ ^ 2)))
    (Real.sqrt (1 - 4 * l₄ * b / l₂ ^ 2))
  let ρ_thm := max
    (Real.sqrt (1 - 3 * μ_f * α / 4 *
      (1 - 8 * (H_ω ^ 2 + 2 * H_v ^ 2 * H ^ 2 / μ_g ^ 2) * α / μ_f)))
    (Real.sqrt (1 - μ_g * β / 2 * (1 - 4 * L_g ^ 2 * β)))
  have hr_sharp_lt_one : r_sharp < 1 :=
    max_lt ((Real.sqrt_lt' zero_lt_one).mpr (by linarith))
      ((Real.sqrt_lt' zero_lt_one).mpr (by linarith))
  have hr_sharp_lt_thm : r_sharp < ρ_thm := by
    have h1 : Real.sqrt (1 - 4 * l₃ * a / (3 * l₁ ^ 2)) <
        Real.sqrt (1 - 3 * μ_f * α / 4 *
          (1 - 8 * (H_ω ^ 2 + 2 * H_v ^ 2 * H ^ 2 / μ_g ^ 2) * α / μ_f)) := by
      apply Real.sqrt_lt_sqrt (sub_nonneg.mpr ?_) hrate1_sharp
      have : 4 * l₃ * a / (3 * l₁ ^ 2) < 1 := by
        rw [div_lt_one (by positivity)]
        have hmul := mul_lt_mul_of_pos_right ha_sharp_lt
          (mul_pos (by norm_num : (0 : ℝ) < 4) hl₃)
        calc
          4 * l₃ * a = a * (4 * l₃) := by ring
          _ < (3 * l₁ ^ 2 / (4 * l₃)) * (4 * l₃) := hmul
          _ = 3 * l₁ ^ 2 := by field_simp [hl₃.ne']
      linarith
    have h2 : Real.sqrt (1 - 4 * l₄ * b / l₂ ^ 2) <
        Real.sqrt (1 - μ_g * β / 2 * (1 - 4 * L_g ^ 2 * β)) := by
      apply Real.sqrt_lt_sqrt (sub_nonneg.mpr ?_) hrate2_sharp
      have : 4 * l₄ * b / l₂ ^ 2 < 1 := by
        rw [div_lt_one (sq_pos_of_pos hl₂)]
        have hmul := mul_lt_mul_of_pos_right hb_sharp_lt
          (mul_pos (by norm_num : (0 : ℝ) < 4) hl₄)
        calc
          4 * l₄ * b = b * (4 * l₄) := by ring
          _ < (l₂ ^ 2 / (4 * l₄)) * (4 * l₄) := hmul
          _ = l₂ ^ 2 := by field_simp [hl₄.ne']
      linarith
    exact max_lt (lt_of_lt_of_le h1 (le_max_left _ _)) (lt_of_lt_of_le h2 (le_max_right _ _))
  let ρ : ℝ := min ((r_sharp + 1) / 2) ρ_thm
  have hr_sharp_lt_ρ : r_sharp < ρ := lt_min (by linarith) hr_sharp_lt_thm
  have hρ_lt_one : ρ < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρ_le_thm : ρ ≤ ρ_thm := min_le_right _ _
  have hρ_gt0 : 0 < ρ :=
    lt_of_le_of_lt (le_trans (Real.sqrt_nonneg _) (le_max_left _ _)) hr_sharp_lt_ρ
  have hIQC :=
    iqc_quadForm_sharp_le_zero hf hg hLower hUpper hCross hl₁ hl₂ hl₃ hl₄ hβ0.ne' hAssum3
  have hρ₁ : Real.sqrt (1 - 4 * l₃ * a / (3 * l₁ ^ 2)) < ρ :=
    lt_of_le_of_lt (le_max_left _ _) hr_sharp_lt_ρ
  have hρ₂ : Real.sqrt (1 - 4 * l₄ * b / l₂ ^ 2) < ρ :=
    lt_of_le_of_lt (le_max_right _ _) hr_sharp_lt_ρ
  obtain ⟨c, hc, hdec⟩ := exp_stable_stateIter_of_iqc hl₁ hl₂ hl₃ hl₄
    hα_opt hβ_opt ha_sharp_lt hb_sharp_lt hIQC hρ₁ hρ₂ hρ_lt_one
  obtain ⟨c_ω, hc_ω, c_v, hc_v, hbounds⟩ :=
    state_to_iter_bounds hg hLower.1 hCross hc hρ_gt0 hdec
  exact ⟨ρ, ⟨hρ_gt0, hρ_lt_one⟩, hρ_le_thm, c_ω, hc_ω, c_v, hc_v, hbounds⟩

end FeasibilityAndConvergence

/-! ### 4. Source Discrepancy Witnesses and Coupled Non-Vacuity Benchmark -/

section ErrataAndBenchmark

/-- Parameterized coupled quadratic upper objective
$f_{c_v}(\omega, v) = \frac{1}{2}\Vert \omega \Vert^2 + \frac{c_v}{2}\Vert v \Vert^2$ on
$\mathbb{R}^1 \times \mathbb{R}^1$. -/
noncomputable def paramBilevelF (c_v : ℝ) (ω v : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * ‖ω‖ ^ 2 + (c_v / 2) * ‖v‖ ^ 2

/-- Defining formula for `paramBilevelF`. -/
theorem paramBilevelF_def (c_v : ℝ) (ω v : EuclideanSpace ℝ (Fin 1)) :
    paramBilevelF c_v ω v = (1 / 2 : ℝ) * ‖ω‖ ^ 2 + (c_v / 2) * ‖v‖ ^ 2 := rfl

/-- Parameterized coupled quadratic lower objective
$g_{\mu_g}(\omega, v) = \frac{\mu_g}{2}\Vert v \Vert^2 - \mu_g \langle \omega, v \rangle$ on
$\mathbb{R}^1 \times \mathbb{R}^1$ with non-constant lower-level solution $v_*(\omega) = \omega$. -/
noncomputable def paramBilevelG (μ_g : ℝ) (ω v : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (μ_g / 2) * ‖v‖ ^ 2 - μ_g * ⟪ω, v⟫_ℝ

/-- Defining formula for `paramBilevelG`. -/
theorem paramBilevelG_def (μ_g : ℝ) (ω v : EuclideanSpace ℝ (Fin 1)) :
    paramBilevelG μ_g ω v = (μ_g / 2) * ‖v‖ ^ 2 - μ_g * ⟪ω, v⟫_ℝ := rfl

/-- Coupled non-vacuous benchmark upper objective
$f(\omega, v) = \frac{1}{2}\Vert \omega \Vert^2 + \frac{1}{2}\Vert v \Vert^2$ on
$\mathbb{R}^1 \times \mathbb{R}^1$. -/
noncomputable def coupledBilevelF (ω v : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * ‖ω‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2

/-- Defining formula for `coupledBilevelF`. -/
theorem coupledBilevelF_def (ω v : EuclideanSpace ℝ (Fin 1)) :
    coupledBilevelF ω v = (1 / 2 : ℝ) * ‖ω‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 := rfl

/-- Coupled non-vacuous benchmark lower objective
$g(\omega, v) = \frac{1}{2}\Vert v \Vert^2 - \langle \omega, v \rangle$ on
$\mathbb{R}^1 \times \mathbb{R}^1$ with non-constant lower-level solution $v_*(\omega) = \omega$. -/
noncomputable def coupledBilevelG (ω v : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * ‖v‖ ^ 2 - ⟪ω, v⟫_ℝ

/-- Defining formula for `coupledBilevelG`. -/
theorem coupledBilevelG_def (ω v : EuclideanSpace ℝ (Fin 1)) :
    coupledBilevelG ω v = (1 / 2 : ℝ) * ‖v‖ ^ 2 - ⟪ω, v⟫_ℝ := rfl

private lemma paramBilevelF_contDiff (c_v : ℝ) :
    ContDiff ℝ 2 (Function.uncurry (paramBilevelF c_v)) := by
  change ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
    (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + (c_v / 2) * ‖p.2‖ ^ 2)
  exact (contDiff_const.mul (contDiff_fst.norm_sq ℝ)).add
    (contDiff_const.mul (contDiff_snd.norm_sq ℝ))

private lemma paramBilevelG_contDiff (μ_g : ℝ) :
    ContDiff ℝ 2 (Function.uncurry (paramBilevelG μ_g)) := by
  change ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
    (μ_g / 2) * ‖p.2‖ ^ 2 - μ_g * ⟪p.1, p.2⟫_ℝ)
  exact (contDiff_const.mul (contDiff_snd.norm_sq ℝ)).sub
    (contDiff_const.mul (contDiff_fst.inner ℝ contDiff_snd))

private lemma param_gradV_g (μ_g : ℝ) (ω v : EuclideanSpace ℝ (Fin 1)) :
    gradV (paramBilevelG μ_g) ω v = μ_g • (v - ω) := by
  rw [gradV_def]
  have hfd : HasFDerivAt (fun v' : EuclideanSpace ℝ (Fin 1) ↦
      (μ_g / 2) * ‖v'‖ ^ 2 - μ_g * ⟪ω, v'⟫_ℝ)
      ((μ_g / 2) • (2 • innerSL ℝ v) - μ_g • innerSL ℝ ω) v :=
    ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (μ_g / 2)).sub
      ((innerSL ℝ ω).hasFDerivAt.const_mul μ_g)
  refine ext_inner_right ℝ fun y ↦ ?_
  change ⟪gradient (fun v' ↦ (μ_g / 2) * ‖v'‖ ^ 2 - μ_g * ⟪ω, v'⟫_ℝ) v, y⟫_ℝ =
    ⟪μ_g • (v - ω), y⟫_ℝ
  rw [inner_gradient_left, hfd.fderiv]
  simp only [sub_apply, smul_apply, innerSL_apply_apply, inner_smul_left, inner_sub_left,
    RCLike.conj_to_real]; ring

private lemma param_gradOmega_f (c_v : ℝ) (ω v : EuclideanSpace ℝ (Fin 1)) :
    gradOmega (paramBilevelF c_v) ω v = ω := by
  rw [gradOmega_def]
  have hfd : HasFDerivAt (fun ω' : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 2 : ℝ) * ‖ω'‖ ^ 2 + (c_v / 2) * ‖v‖ ^ 2) ((1 / 2 : ℝ) • (2 • innerSL ℝ ω)) ω := by
    simpa using ((hasStrictFDerivAt_norm_sq ω).hasFDerivAt.const_mul (1 / 2 : ℝ)).add_const
      ((c_v / 2) * ‖v‖ ^ 2)
  refine ext_inner_right ℝ fun y ↦ ?_
  change ⟪gradient (fun ω' ↦ (1 / 2 : ℝ) * ‖ω'‖ ^ 2 + (c_v / 2) * ‖v‖ ^ 2) ω, y⟫_ℝ = ⟪ω, y⟫_ℝ
  rw [inner_gradient_left, hfd.fderiv]; simp

private lemma param_gradV_f (c_v : ℝ) (ω v : EuclideanSpace ℝ (Fin 1)) :
    gradV (paramBilevelF c_v) ω v = c_v • v := by
  rw [gradV_def]
  have hfd : HasFDerivAt (fun v' : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 2 : ℝ) * ‖ω‖ ^ 2 + (c_v / 2) * ‖v'‖ ^ 2) ((c_v / 2) • (2 • innerSL ℝ v)) v := by
    simpa using ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (c_v / 2)).const_add
      ((1 / 2 : ℝ) * ‖ω‖ ^ 2)
  refine ext_inner_right ℝ fun y ↦ ?_
  change ⟪gradient (fun v' ↦ (1 / 2 : ℝ) * ‖ω‖ ^ 2 + (c_v / 2) * ‖v'‖ ^ 2) v, y⟫_ℝ =
    ⟪c_v • v, y⟫_ℝ
  rw [inner_gradient_left, hfd.fderiv]
  simp only [smul_apply, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real]; ring

private lemma param_hessVV (μ_g : ℝ) (ω v : EuclideanSpace ℝ (Fin 1)) :
    hessVV (paramBilevelG μ_g) ω v =
      μ_g • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  rw [hessVV_def]
  have hfn : (fun v' : EuclideanSpace ℝ (Fin 1) ↦ gradient (paramBilevelG μ_g ω) v') =
      fun v' ↦ μ_g • (v' - ω) := funext (param_gradV_g μ_g ω)
  have hfd : HasFDerivAt (fun v' : EuclideanSpace ℝ (Fin 1) ↦ μ_g • (v' - ω))
      (μ_g • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) v :=
    ((hasFDerivAt_id v).sub_const ω).const_smul μ_g
  rw [hfn, hfd.fderiv]

private lemma param_hessOmegaV (μ_g : ℝ) (ω v : EuclideanSpace ℝ (Fin 1)) :
    hessOmegaV (paramBilevelG μ_g) ω v =
      -(μ_g • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) := by
  rw [hessOmegaV_def]
  have hfn : (fun ω' : EuclideanSpace ℝ (Fin 1) ↦ gradient (paramBilevelG μ_g ω') v) =
      fun ω' ↦ μ_g • (v - ω') := funext fun ω' ↦ param_gradV_g μ_g ω' v
  have hfd : HasFDerivAt (fun ω' : EuclideanSpace ℝ (Fin 1) ↦ μ_g • (v - ω'))
      (μ_g • -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) ω :=
    ((hasFDerivAt_id ω).const_sub v).const_smul μ_g
  rw [hfn, hfd.fderiv]
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [smul_apply, neg_apply, ContinuousLinearMap.id_apply, smul_neg, inner_neg_right,
    inner_neg_left, inner_smul_right, inner_smul_left, RCLike.conj_to_real]

private lemma param_hessOmegaV_ne_zero {μ_g : ℝ} (hμ_g : μ_g ≠ 0)
    (ω v : EuclideanSpace ℝ (Fin 1)) : hessOmegaV (paramBilevelG μ_g) ω v ≠ 0 := fun h0 ↦ by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have happ := congrArg (fun T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) ↦
    T e₀ 0) h0
  rw [param_hessOmegaV] at happ; simp [e₀, hμ_g] at happ

private lemma param_lowerStrongly {μ_g : ℝ} (hμ_g : 0 < μ_g) :
    AssumptionLowerStrongly (paramBilevelG μ_g) μ_g := by
  refine ⟨hμ_g, fun ω' ↦ ?_⟩; rw [strongConvexOn_iff_convex]
  have hlin : (fun v : EuclideanSpace ℝ (Fin 1) ↦
      paramBilevelG μ_g ω' v - μ_g / (2 : ℝ) * ‖v‖ ^ 2) = fun v ↦ -⟪μ_g • ω', v⟫_ℝ := by
    ext v; simp [paramBilevelG, inner_smul_left]
  rw [hlin]; exact ((-innerSL ℝ (μ_g • ω')).toLinearMap).convexOn convex_univ

private lemma param_lowerSol {μ_g : ℝ} (hμ_g : 0 < μ_g) (ω : EuclideanSpace ℝ (Fin 1)) :
    lowerSol (paramBilevelG μ_g) ω = ω := by
  have hd : Differentiable ℝ (paramBilevelG μ_g ω) :=
    ((differentiable_id.norm_sq ℝ).const_mul (μ_g / 2)).sub
      (((innerSL ℝ ω).differentiable).const_mul μ_g)
  rw [lowerSol_eq_iff_gradV_eq_zero hd (param_lowerStrongly hμ_g),
    param_gradV_g, sub_self, smul_zero]

private lemma param_approxGrad {c_v μ_g : ℝ} (hμ_g : 0 < μ_g)
    (ω v : EuclideanSpace ℝ (Fin 1)) :
    approxGrad (paramBilevelF c_v) (paramBilevelG μ_g) ω v = ω + c_v • v := by
  have hinv := isInvertible_hessVV (paramBilevelG_contDiff μ_g) (param_lowerStrongly hμ_g) ω v
  have hrel : hessOmegaV (paramBilevelG μ_g) ω v = -hessVV (paramBilevelG μ_g) ω v := by
    rw [param_hessOmegaV, param_hessVV]
  rw [approxGrad_def, param_gradOmega_f, param_gradV_f, hrel, neg_apply,
    hinv.self_apply_inverse, sub_neg_eq_add]

private lemma convexOn_const_mul_norm_sq {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun ω : EuclideanSpace ℝ (Fin 1) ↦ c * ‖ω‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hconv : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq; nlinarith [mul_nonneg ha hb, sq_nonneg (‖x‖ - ‖y‖)]
  nlinarith [hsq.trans hconv]

private lemma param_bilevel_assumptions {c_v μ_g L_g μ_f H_ω H_v H : ℝ}
    (hμ_g : 0 < μ_g) (hL_g : μ_g ≤ L_g) (hc_v : 0 < c_v) (hH_v : c_v ≤ H_v)
    (hH_ω : 1 ≤ H_ω) (hμ_f : 0 < μ_f) (hμ_f_ub : μ_f ≤ 1 + c_v) (hH : μ_g < H) :
    AssumptionLower (paramBilevelG μ_g) μ_g L_g ∧
      AssumptionUpper (paramBilevelF c_v) (paramBilevelG μ_g) μ_f H_ω H_v ∧
      AssumptionCrossHessianBound (paramBilevelG μ_g) H := by
  refine ⟨⟨param_lowerStrongly hμ_g, lt_of_lt_of_le hμ_g hL_g, fun ω v v' ↦ ?_⟩,
    ⟨hμ_f, by linarith, lt_of_lt_of_le hc_v hH_v, ?_, fun ω ω' v ↦ ?_, fun ω v v' ↦ ?_⟩,
    ⟨lt_trans hμ_g hH, fun ω v ↦ ?_⟩⟩
  · rw [param_gradV_g, param_gradV_g, ← smul_sub,
      show v - ω - (v' - ω) = v - v' by abel, norm_smul, Real.norm_of_nonneg hμ_g.le]
    exact mul_le_mul_of_nonneg_right hL_g (norm_nonneg _)
  · rw [strongConvexOn_iff_convex]
    have hobj : (fun ω : EuclideanSpace ℝ (Fin 1) ↦
        upperObj (paramBilevelF c_v) (paramBilevelG μ_g) ω - μ_f / (2 : ℝ) * ‖ω‖ ^ 2) =
        fun ω ↦ ((1 + c_v - μ_f) / 2) * ‖ω‖ ^ 2 := by
      ext ω; simp only [upperObj_apply, param_lowerSol hμ_g, paramBilevelF_def]; ring
    rw [hobj]; exact convexOn_const_mul_norm_sq (by linarith)
  · rw [param_approxGrad hμ_g, param_approxGrad hμ_g,
      show ω + c_v • v - (ω' + c_v • v) = ω - ω' by abel]
    nlinarith [norm_nonneg (ω - ω')]
  · rw [param_approxGrad hμ_g, param_approxGrad hμ_g,
      show ω + c_v • v - (ω + c_v • v') = c_v • (v - v') by rw [smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg hc_v.le]
    exact mul_le_mul_of_nonneg_right hH_v (norm_nonneg _)
  · rw [param_hessOmegaV, norm_neg, norm_smul, Real.norm_of_nonneg hμ_g.le,
      ContinuousLinearMap.norm_id, mul_one]; exact hH

/-- Coupled non-vacuity benchmark: the coupled quadratic bilevel problem
`coupledBilevelF`, `coupledBilevelG` (with non-constant `lowerSol g ω = ω` and nonzero
cross-Hessian) satisfies all standing assumptions (`AssumptionLower`, `AssumptionUpper`,
`AssumptionCrossHessianBound`) and all step-size hypotheses at `(α, β) = (1/10000, 1/10)`,
converges linearly via `final_convergence`, and refutes both literal all-pairs strong-convexity
inequalities. -/
theorem coupled_bilevel_satisfies_assumptions_and_converges :
    let α : ℝ := 1 / 10000; let β : ℝ := 1 / 10
    ContDiff ℝ 2 (Function.uncurry coupledBilevelF) ∧
      ContDiff ℝ 2 (Function.uncurry coupledBilevelG) ∧
      (∀ ω, lowerSol coupledBilevelG ω = ω) ∧
      AssumptionLower coupledBilevelG 1 1 ∧
      AssumptionUpper coupledBilevelF coupledBilevelG 2 1 1 ∧
      AssumptionCrossHessianBound coupledBilevelG 2 ∧
      (¬ ∀ ω v v' : EuclideanSpace ℝ (Fin 1),
          ⟪gradV coupledBilevelG ω v, v' - v⟫_ℝ ≤ -(1 / 2 : ℝ) * ‖v - v'‖ ^ 2) ∧
      (¬ ∀ ω ω' : EuclideanSpace ℝ (Fin 1),
          ⟪gradient (upperObj coupledBilevelF coupledBilevelG) ω, ω' - ω⟫_ℝ ≤
            -((2 : ℝ) / 2) * ‖ω - ω'‖ ^ 2) ∧
      (∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
        ρ ≤ max
          (Real.sqrt (1 - 3 * 2 * α / 4 *
            (1 - 8 * (1 ^ 2 + 2 * 1 ^ 2 * 2 ^ 2 / 1 ^ 2) * α / 2)))
          (Real.sqrt (1 - 1 * β / 2 * (1 - 4 * 1 ^ 2 * β))) ∧
        ∃ c_ω > 0, ∃ c_v > 0, ∀ (ω₀ v₀ : EuclideanSpace ℝ (Fin 1)) (k : ℕ),
          ‖omegaIter coupledBilevelF coupledBilevelG α β ω₀ v₀ k -
              upperMin coupledBilevelF coupledBilevelG‖ ≤
            c_ω * ρ ^ k * (‖ω₀ - upperMin coupledBilevelF coupledBilevelG‖ +
              ‖v₀ - lowerSol coupledBilevelG ω₀‖) ∧
          ‖vIter coupledBilevelF coupledBilevelG α β ω₀ v₀ k -
              lowerSol coupledBilevelG (upperMin coupledBilevelF coupledBilevelG)‖ ≤
            c_v * ρ ^ k * (‖ω₀ - upperMin coupledBilevelF coupledBilevelG‖ +
              ‖v₀ - lowerSol coupledBilevelG ω₀‖)) := by
  have hf_eq : coupledBilevelF = paramBilevelF 1 := by
    ext ω v; simp [coupledBilevelF, paramBilevelF]
  have hg_eq : coupledBilevelG = paramBilevelG 1 := by
    ext ω v; simp [coupledBilevelG, paramBilevelG]
  rw [hf_eq, hg_eq]
  have hcf := paramBilevelF_contDiff 1; have hcg := paramBilevelG_contDiff 1
  obtain ⟨hLower, hUpper, hCross⟩ := param_bilevel_assumptions
    (c_v := 1) (μ_g := 1) (L_g := 1) (μ_f := 2) (H_ω := 1) (H_v := 1) (H := 2)
    zero_lt_one le_rfl zero_lt_one le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hrefute_g : ¬ ∀ ω v v' : EuclideanSpace ℝ (Fin 1),
      ⟪gradV (paramBilevelG 1) ω v, v' - v⟫_ℝ ≤ -(1 / 2 : ℝ) * ‖v - v'‖ ^ 2 := fun hall ↦
    not_exists_all_pairs_strong_convex_ineq (d := 1) zero_lt_one
      ⟨gradV (paramBilevelG 1) 0, fun v v' ↦ hall 0 v v'⟩
  have hrefute_f : ¬ ∀ ω ω' : EuclideanSpace ℝ (Fin 1),
      ⟪gradient (upperObj (paramBilevelF 1) (paramBilevelG 1)) ω, ω' - ω⟫_ℝ ≤
        -((2 : ℝ) / 2) * ‖ω - ω'‖ ^ 2 := fun hall ↦
    not_exists_all_pairs_strong_convex_ineq (d := 1) zero_lt_two
      ⟨gradient (upperObj (paramBilevelF 1) (paramBilevelG 1)), hall⟩
  have hconv := final_convergence (α := (1 / 10000 : ℝ)) (β := (1 / 10 : ℝ))
    (hcf.of_le (by norm_num)) hcg hLower hUpper hCross
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hcf, hcg, param_lowerSol zero_lt_one, hLower, hUpper, hCross,
    hrefute_g, hrefute_f, hconv⟩

/-- Standing-assumption-compliant coupled $C^2$ bilevel counterexample (`paramBilevelF 1`,
`paramBilevelG 4` with $\mu_g = L_g = 4$, $H = 5$, $\mu_f = 2$, $H_\omega = H_v = 1$,
$\alpha = 10^{-5}$, $\beta = \frac{1}{40}$) satisfying all standing regularity assumptions and all
three step-size bounds while the printed `max` rate-bound expression strictly exceeds $1$. -/
theorem errata_coupled_rate_exceeds_one :
    let f := paramBilevelF 1; let g := paramBilevelG 4
    let μ_g : ℝ := 4; let L_g : ℝ := 4; let H : ℝ := 5
    let μ_f : ℝ := 2; let H_ω : ℝ := 1; let H_v : ℝ := 1
    let α : ℝ := 1 / 100000; let β : ℝ := 1 / 40
    ContDiff ℝ 2 (Function.uncurry f) ∧ ContDiff ℝ 2 (Function.uncurry g) ∧
      (∀ ω, lowerSol g ω = ω) ∧ (∀ ω v, hessOmegaV g ω v ≠ 0) ∧
      AssumptionLower g μ_g L_g ∧ AssumptionUpper f g μ_f H_ω H_v ∧
      AssumptionCrossHessianBound g H ∧ 0 < α ∧ 0 < β ∧
      α < min (μ_f / (8 * (H_ω ^ 2 + 2 * H_v ^ 2 * H ^ 2 / μ_g ^ 2))) (1 / (24 * μ_f)) ∧
      β < min (μ_g / (8 * L_g ^ 2)) (1 / (4 * μ_g)) ∧
      α / β ^ 2 < 2 * μ_f * μ_g ^ 4 / (81 * H_v ^ 2 * H ^ 2) ∧
      1 < max
        (Real.sqrt (1 - 3 * μ_f * α / 4 *
          (1 - 8 * (H_ω ^ 2 + 2 * H_v ^ 2 * H ^ 2 / μ_g ^ 2) * α / μ_f)))
        (Real.sqrt (1 - μ_g * β / 2 * (1 - 4 * L_g ^ 2 * β))) := by
  intro f g μ_g L_g H μ_f H_ω H_v α β
  obtain ⟨hLower, hUpper, hCross⟩ := param_bilevel_assumptions
    (c_v := 1) (μ_g := μ_g) (L_g := L_g) (μ_f := μ_f) (H_ω := H_ω) (H_v := H_v) (H := H)
    (by norm_num) le_rfl zero_lt_one le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
  refine ⟨paramBilevelF_contDiff 1, paramBilevelG_contDiff 4,
    param_lowerSol (by norm_num), param_hessOmegaV_ne_zero (by norm_num),
    hLower, hUpper, hCross, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num [μ_g, L_g, β])

/-- Standing-assumption-compliant coupled $C^2$ bilevel counterexample
(`paramBilevelF (1 / 10000)`, `paramBilevelG (1 / 2)` with $\mu_g = L_g = \frac{1}{2}$,
$H = 1$, $\mu_f = 1$, $H_\omega = 1$, $H_v = 10^{-4}$, $\alpha = 10^{-2}$, $\beta = 10^{-3}$)
satisfying all standing regularity assumptions and all three step-size bounds, where at the
multiplier assignment $\lambda_1 = \frac{\mu_g}{8}$,
$\lambda_2 = \frac{2H_v^2}{\mu_f} + 6H_v^2\alpha$, $\lambda_3 = \frac{3}{2}\alpha\lambda_1$,
$\lambda_4 = \frac{1}{2}\beta\lambda_2$ the half-modulus `max` rate bound strictly exceeds the
printed `max` expression. -/
theorem errata_coupled_half_modulus_exceeds_printed :
    let f := paramBilevelF (1 / 10000); let g := paramBilevelG (1 / 2)
    let μ_g : ℝ := 1 / 2; let L_g : ℝ := 1 / 2; let H : ℝ := 1
    let μ_f : ℝ := 1; let H_ω : ℝ := 1; let H_v : ℝ := 1 / 10000
    let α : ℝ := 1 / 100; let β : ℝ := 1 / 1000
    let l₁ : ℝ := μ_g / 8; let l₂ : ℝ := 2 * H_v ^ 2 / μ_f + 6 * H_v ^ 2 * α
    let l₃ : ℝ := 3 / 2 * α * l₁; let l₄ : ℝ := 1 / 2 * β * l₂
    ContDiff ℝ 2 (Function.uncurry f) ∧ ContDiff ℝ 2 (Function.uncurry g) ∧
      (∀ ω, lowerSol g ω = ω) ∧ (∀ ω v, hessOmegaV g ω v ≠ 0) ∧
      AssumptionLower g μ_g L_g ∧ AssumptionUpper f g μ_f H_ω H_v ∧
      AssumptionCrossHessianBound g H ∧ 0 < α ∧ 0 < β ∧
      α < min (μ_f / (8 * (H_ω ^ 2 + 2 * H_v ^ 2 * H ^ 2 / μ_g ^ 2))) (1 / (24 * μ_f)) ∧
      β < min (μ_g / (8 * L_g ^ 2)) (1 / (4 * μ_g)) ∧
      α / β ^ 2 < 2 * μ_f * μ_g ^ 4 / (81 * H_v ^ 2 * H ^ 2) ∧
      max
        (Real.sqrt (1 - 3 * μ_f * α / 4 *
          (1 - 8 * (H_ω ^ 2 + 2 * H_v ^ 2 * H ^ 2 / μ_g ^ 2) * α / μ_f)))
        (Real.sqrt (1 - μ_g * β / 2 * (1 - 4 * L_g ^ 2 * β))) <
      max
        (Real.sqrt (1 - 4 * l₃ * iqcCoeffA μ_f H_ω H_v μ_g H l₁ l₃ / (3 * l₁ ^ 2)))
        (Real.sqrt (1 - 4 * l₄ * iqcCoeffB μ_f H_v μ_g L_g l₁ l₂ l₃ l₄ / l₂ ^ 2)) := by
  intro f g μ_g L_g H μ_f H_ω H_v α β l₁ l₂ l₃ l₄
  obtain ⟨hLower, hUpper, hCross⟩ := param_bilevel_assumptions
    (c_v := 1 / 10000) (μ_g := μ_g) (L_g := L_g) (μ_f := μ_f)
    (H_ω := H_ω) (H_v := H_v) (H := H)
    (by norm_num) le_rfl (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
  refine ⟨paramBilevelF_contDiff (1 / 10000), paramBilevelG_contDiff (1 / 2),
    param_lowerSol (by norm_num), param_hessOmegaV_ne_zero (by norm_num),
    hLower, hUpper, hCross, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hb_rate : 1 - 4 * l₄ * iqcCoeffB μ_f H_v μ_g L_g l₁ l₂ l₃ l₄ / l₂ ^ 2 =
      1 - μ_g * β / 2 * (1 - 4 * L_g ^ 2 * β / μ_g) :=
    (feasible_iqcCoeffB_props (μ_g := μ_g) (L_g := L_g) (μ_f := μ_f) (H_v := H_v) (α := α) (β := β)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2.2.2.1
  refine lt_of_lt_of_le (max_lt ?_ ?_) (le_max_right _ _)
  · rw [hb_rate]
    exact Real.sqrt_lt_sqrt (by norm_num [μ_f, H_ω, H_v, H, μ_g, α])
      (by norm_num [μ_f, H_ω, H_v, H, μ_g, L_g, α, β])
  · rw [hb_rate]
    exact Real.sqrt_lt_sqrt (by norm_num [μ_g, L_g, β]) (by norm_num [μ_g, L_g, β])

end ErrataAndBenchmark

end Papers.arxiv_2412_00659
