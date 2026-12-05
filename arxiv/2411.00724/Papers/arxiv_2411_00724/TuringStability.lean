module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valentina Bucur and Bakhtier Vasiev, "Formation of stationary periodic patterns in a model of two
competing populations with chemotaxis", arXiv:2411.00724 (v1), https://arxiv.org/abs/2411.00724v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import Papers.arxiv_2411_00724.ChemotaxisPDE

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Turing Instability at Coexistence and Unconditional Stability of Extinction States

This module formalizes Section 2 (`k = 0` well-mixed bridge and `(0, 0, 0)` PDE instability)
together with Sections 2.1 and 2.2 of Bucur–Vasiev (`arXiv:2411.00724v1`):

1. **Well-mixed (`k = 0`) bridge to `\eqref{LW}` and `(0, 0, 0)` PDE instability (Section 2)**:
   - `charpoly_charMatrix_zero_wavenumber`: factorization `(X + C 1)` times the scaled `2 × 2`
     Lotka–Volterra Jacobian characteristic polynomial at `k = 0`.
   - `isHurwitzStable_charMatrix_zero_wavenumber_iff`: exact Hurwitz equivalence at `k = 0` to
     `lotkaVolterraJacobian (r₂ / r₁) b₁ b₂ u₀ v₀` (`0 < r₁`), plus instability at `(0, 0, 0)`
     (`not_isHurwitzStable_charMatrix_zero`, `exists_pos_eigenvalue_charMatrix_zero`).

2. **Coexistence characteristic polynomial and Routh–Hurwitz criterion (Section 2.1)**:
   - `coexCharCoeff₁`, `coexCharCoeff₂`, `coexCharCoeff₃`: the monic cubic characteristic
     coefficients of `charMatrix` at `(coexU b₁ b₂, coexV b₁ b₂)` (`\eqref{carpol}`), explicit
     rational/polynomial expansions in `k ^ 2`, and the exact Routh–Hurwitz equivalence
     `isHurwitzStable_charMatrix_coexistence_iff` (`\eqref{RHcriteria}`).
   - **Chemorepulsion Turing instability (`δ₁` vs `δ₂`)**: under weak competition
     (`0 < b₁ < 1`, `0 < b₂ < 1`) and positive parameters, `coexCharCoeff₁ > 0` and
     `coexCharCoeff₂ > 0` hold unconditionally; when `χ ≤ 0`, `coexCharCoeff₃ < coexCharCoeff₁ *
     coexCharCoeff₂` also holds unconditionally, so stability reduces to `0 < coexCharCoeff₃`
     (`isHurwitzStable_charMatrix_coexistence_iff_of_weak_of_nonpos`).
     Whenever `coexCharCoeff₃ < 0`, there is a strictly positive real eigenvalue `μ > 0` with an
     exponentially growing cosine-mode solution of the linearized PDE
     (`exists_pos_eigenvalue_coexistence_of_coeff₃_neg`).
   - **Necessity of chemorepulsion, `(D₁, D₂)` symmetry, and `∂a₃/∂k`**: for `χ ≥ 0`,
     `0 < coexCharCoeff₃` for all `k` (`coexCharCoeff₃_pos_of_weak_of_nonneg`), and when `χ = 0`
     the coexistence state is unconditionally Hurwitz stable. When `b₁ = b₂` and `r₁ = r₂`,
     swapping `D₁` and `D₂` leaves `coexCharCoeff₁`, `coexCharCoeff₂`, `coexCharCoeff₃`, the full
     `.charpoly`, and `.IsHurwitzStable` invariant (`coexCharCoeff₃_symm_diffusion`,
     `charpoly_charMatrix_coexistence_symm_diffusion`,
     `isHurwitzStable_charMatrix_coexistence_symm_diffusion`), and `hasDerivAt_coexCharCoeff₃` gives
     the exact wavenumber derivative `∂a₃/∂k`.
   - **Concrete `δ₁`/`δ₂` parameter witnesses** from Section 2.1 (`D₁ = D₂ = 1`, `r₁ = r₂ = 0.1`,
     `χ = -10`, `k = 0.2`, unstable at `b₁ = b₂ = 0.7` vs stable at `b₁ = b₂ = 0.5`).

3. **Extinction steady states `(1, 0, 0)` and `(0, 1, 1)` (Section 2.2)**:
   - Exact factorizations of the cubic characteristic polynomials at `(1, 0, 0)` and `(0, 1, 1)`
     (`charpoly_charMatrix_one_zero`, `charpoly_charMatrix_zero_one`), showing their eigenvalues are
     `-1 - k ^ 2`, `-D₁ k ^ 2 - r₁`, `-D₂ k ^ 2 - r₂ (b₂ - 1)` (resp. `-D₁ k ^ 2 - r₁ (b₁ - 1)`,
     `-D₂ k ^ 2 - r₂`), and proving unconditional Hurwitz stability for all `k : ℝ` and **all**
     `χ : ℝ` whenever `1 < b₂` (resp. `1 < b₁`).

4. **Counterexample witnesses for Section 2 sign discrepancies**:
   - `erratum_charMatrix_neg_chi_coeff₃_pos` and `erratum_charMatrix_neg_chi_witness`: replacing
     entry `(0, 2)` by `-χ u₀ k ^ 2` forces `a₃ > 0` for all `χ ≤ 0` in weak competition,
     contradicting instability at `b₁ = b₂ = 0.7, χ = -10, k = 0.2`.
   - `erratum_twospecieschem_neg_r2_unstable`: flipping `+r₂` to `-r₂` in the second PDE makes
     `(0, 1, 1)` have positive eigenvalue `r₂ > 0` even when `1 < b₁`.

## Main declarations

* `Papers.arxiv_2411_00724.charpoly_charMatrix_zero_wavenumber`,
  `Papers.arxiv_2411_00724.isHurwitzStable_charMatrix_zero_wavenumber_iff`,
  `Papers.arxiv_2411_00724.not_isHurwitzStable_charMatrix_zero`,
  `Papers.arxiv_2411_00724.exists_pos_eigenvalue_charMatrix_zero`.
* `Papers.arxiv_2411_00724.coexCharCoeff₁`, `Papers.arxiv_2411_00724.coexCharCoeff₂`,
  `Papers.arxiv_2411_00724.coexCharCoeff₃`,
  `Papers.arxiv_2411_00724.charpoly_charMatrix_coexistence`,
  `Papers.arxiv_2411_00724.isHurwitzStable_charMatrix_coexistence_iff`,
  `Papers.arxiv_2411_00724.isHurwitzStable_charMatrix_coexistence_iff_of_weak_of_nonpos`,
  `Papers.arxiv_2411_00724.exists_pos_eigenvalue_coexistence_of_coeff₃_neg`,
  `Papers.arxiv_2411_00724.exists_growing_cosMode_coexistence_of_coeff₃_neg`,
  `Papers.arxiv_2411_00724.coexCharCoeff₃_pos_of_weak_of_nonneg`,
  `Papers.arxiv_2411_00724.isHurwitzStable_charMatrix_coexistence_of_weak_of_chi_zero`,
  `Papers.arxiv_2411_00724.neg_chi_of_coexCharCoeff₃_le_zero`,
  `Papers.arxiv_2411_00724.coexU_coexV_diag_eq`,
  `Papers.arxiv_2411_00724.coexCharCoeff₁_symm_diffusion`,
  `Papers.arxiv_2411_00724.coexCharCoeff₂_symm_diffusion`,
  `Papers.arxiv_2411_00724.coexCharCoeff₃_symm_diffusion`,
  `Papers.arxiv_2411_00724.charpoly_charMatrix_coexistence_symm_diffusion`,
  `Papers.arxiv_2411_00724.isHurwitzStable_charMatrix_coexistence_symm_diffusion`,
  `Papers.arxiv_2411_00724.hasDerivAt_coexCharCoeff₃`,
  `Papers.arxiv_2411_00724.coexistence_delta2_witness`,
  `Papers.arxiv_2411_00724.coexistence_delta1_witness`.
* `Papers.arxiv_2411_00724.charpoly_charMatrix_one_zero`,
  `Papers.arxiv_2411_00724.aeval_charpoly_charMatrix_one_zero_iff`,
  `Papers.arxiv_2411_00724.isHurwitzStable_charMatrix_one_zero_iff`,
  `Papers.arxiv_2411_00724.isHurwitzStable_charMatrix_one_zero_of_gt_one`,
  `Papers.arxiv_2411_00724.charpoly_charMatrix_zero_one`,
  `Papers.arxiv_2411_00724.aeval_charpoly_charMatrix_zero_one_iff`,
  `Papers.arxiv_2411_00724.isHurwitzStable_charMatrix_zero_one_iff`,
  `Papers.arxiv_2411_00724.isHurwitzStable_charMatrix_zero_one_of_gt_one`.
* `Papers.arxiv_2411_00724.printedCharMatrix`, `Papers.arxiv_2411_00724.printedCharMatrix_def`,
  `Papers.arxiv_2411_00724.printedNegR₂Op`, `Papers.arxiv_2411_00724.printedNegR₂Op_def`,
  `Papers.arxiv_2411_00724.erratum_charMatrix_neg_chi_coeff₃_pos`,
  `Papers.arxiv_2411_00724.erratum_charMatrix_neg_chi_witness`,
  `Papers.arxiv_2411_00724.erratum_twospecieschem_neg_r2_unstable`.

## Source correspondence

Read against `manuscript_arxiv.tex` (`arXiv:2411.00724v1`):
- Section 2, lines 116–128 (well-mixed reduction to `\eqref{LW}` and instability of `(0, 0, 0)`):
  `charpoly_charMatrix_zero_wavenumber`, `isHurwitzStable_charMatrix_zero_wavenumber_iff`,
  `not_isHurwitzStable_charMatrix_zero`, `exists_pos_eigenvalue_charMatrix_zero`.
- Section 2.1, Eqs. `\eqref{carpol}`–`\eqref{RHcriteria}` and lines 130–215:
  `coexCharCoeff₁`, `coexCharCoeff₂`, `coexCharCoeff₃`, `charpoly_charMatrix_coexistence`,
  `isHurwitzStable_charMatrix_coexistence_iff`,
  `isHurwitzStable_charMatrix_coexistence_iff_of_weak_of_nonpos`,
  `exists_pos_eigenvalue_coexistence_of_coeff₃_neg`,
  `coexCharCoeff₃_pos_of_weak_of_nonneg`, `coexCharCoeff₃_symm_diffusion`,
  `charpoly_charMatrix_coexistence_symm_diffusion`,
  `isHurwitzStable_charMatrix_coexistence_symm_diffusion`,
  `hasDerivAt_coexCharCoeff₃`, `coexistence_delta2_witness`, `coexistence_delta1_witness`.
- Section 2.2, lines 217–236 (`M_{(1,0,0)}` and `(0, 1, 1)`):
  `charpoly_charMatrix_one_zero`, `aeval_charpoly_charMatrix_one_zero_iff`,
  `isHurwitzStable_charMatrix_one_zero_iff`, `isHurwitzStable_charMatrix_one_zero_of_gt_one`,
  `charpoly_charMatrix_zero_one`, `aeval_charpoly_charMatrix_zero_one_iff`,
  `isHurwitzStable_charMatrix_zero_one_iff`, `isHurwitzStable_charMatrix_zero_one_of_gt_one`.

## Formalization Notes

See `README.md#formalization-notes` for full details on the printed `-χ u^* k^2` entry in
Eq. `\eqref{Mrda}` / `M_{(1,0,0)}` (`erratum_charMatrix_neg_chi_coeff₃_pos`,
`erratum_charMatrix_neg_chi_witness`) and the printed `- r_2 v (1 - v - b_2 u)` sign in
Eq. `\eqref{twospecieschem}` (`erratum_twospecieschem_neg_r2_unstable`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_00724

open Matrix Polynomial

/-! ### 0. Well-Mixed (`k = 0`) Bridge to `\eqref{LW}` and `(0, 0, 0)` Instability -/

/-- At homogeneous wavenumber `k = 0`, the characteristic polynomial of the `3 × 3` PDE matrix
`charMatrix` factors as `(X + C 1)` times the characteristic polynomial of the scaled Lotka–Volterra
Jacobian `r₁ • lotkaVolterraJacobian (r₂ / r₁) b₁ b₂ u₀ v₀` (`r₁ ≠ 0`). -/
theorem charpoly_charMatrix_zero_wavenumber (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ : ℝ)
    (hr₁ : r₁ ≠ 0) :
    (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ 0).charpoly =
      (X + C 1) * (r₁ • lotkaVolterraJacobian (r₂ / r₁) b₁ b₂ u₀ v₀).charpoly := by
  rw [Matrix.charpoly_fin_three, Matrix.trace_fin_three, Matrix.principalMinorSum_two_fin_three,
    Matrix.det_fin_three, Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [charMatrix_zero_zero, charMatrix_zero_one, charMatrix_zero_two,
    charMatrix_one_zero, charMatrix_one_one, charMatrix_one_two,
    charMatrix_two_zero, charMatrix_two_one, charMatrix_two_two,
    Matrix.smul_apply, smul_eq_mul,
    lotkaVolterraJacobian_apply_zero_zero, lotkaVolterraJacobian_apply_zero_one,
    lotkaVolterraJacobian_apply_one_zero, lotkaVolterraJacobian_apply_one_one]
  have hrdiv : r₁ * (r₂ / r₁) = r₂ := mul_div_cancel₀ r₂ hr₁
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero,
    zero_add, sub_zero, zero_sub, mul_one, map_add, map_sub, map_mul, map_neg, map_one,
    map_zero]
  have hCdiv : C r₁ * C (r₂ / r₁) = C r₂ := by rw [← C_mul, hrdiv]
  calc
    X ^ 3 - (C r₁ * (1 - C 2 * C u₀ - C b₁ * C v₀) + C r₂ * (1 - C 2 * C v₀ - C b₂ * C u₀) +
          -1) * X ^ 2 +
        (C r₁ * (1 - C 2 * C u₀ - C b₁ * C v₀) * (C r₂ * (1 - C 2 * C v₀ - C b₂ * C u₀)) -
            -C r₁ * C b₁ * C u₀ * (-C r₂ * C b₂ * C v₀) +
          C r₁ * (1 - C 2 * C u₀ - C b₁ * C v₀) * -1 +
          C r₂ * (1 - C 2 * C v₀ - C b₂ * C u₀) * -1) * X -
      (C r₁ * (1 - C 2 * C u₀ - C b₁ * C v₀) * (C r₂ * (1 - C 2 * C v₀ - C b₂ * C u₀)) * -1 -
        -C r₁ * C b₁ * C u₀ * (-C r₂ * C b₂ * C v₀) * -1 + 0 + 0 * (-C r₂ * C b₂ * C v₀))
      = X ^ 3 - (C r₁ * (1 - C 2 * C u₀ - C b₁ * C v₀) +
            (C r₁ * C (r₂ / r₁)) * (1 - C 2 * C v₀ - C b₂ * C u₀) + -1) * X ^ 2 +
          (C r₁ * (1 - C 2 * C u₀ - C b₁ * C v₀) *
              ((C r₁ * C (r₂ / r₁)) * (1 - C 2 * C v₀ - C b₂ * C u₀)) -
              -C r₁ * C b₁ * C u₀ * (-(C r₁ * C (r₂ / r₁)) * C b₂ * C v₀) +
            C r₁ * (1 - C 2 * C u₀ - C b₁ * C v₀) * -1 +
            (C r₁ * C (r₂ / r₁)) * (1 - C 2 * C v₀ - C b₂ * C u₀) * -1) * X -
        (C r₁ * (1 - C 2 * C u₀ - C b₁ * C v₀) *
            ((C r₁ * C (r₂ / r₁)) * (1 - C 2 * C v₀ - C b₂ * C u₀)) * -1 -
          -C r₁ * C b₁ * C u₀ * (-(C r₁ * C (r₂ / r₁)) * C b₂ * C v₀) * -1 + 0 +
          0 * (-(C r₁ * C (r₂ / r₁)) * C b₂ * C v₀)) := by
        rw [hCdiv]
    _ = (X + 1) *
          (X ^ 2 - (C r₁ * (1 - C 2 * C u₀ - C b₁ * C v₀) +
              C r₁ * (C (r₂ / r₁) * (1 - C 2 * C v₀ - C b₂ * C u₀))) * X +
            (C r₁ * (1 - C 2 * C u₀ - C b₁ * C v₀) *
                (C r₁ * (C (r₂ / r₁) * (1 - C 2 * C v₀ - C b₂ * C u₀))) -
              C r₁ * (-C b₁ * C u₀) * (C r₁ * (-C (r₂ / r₁) * C b₂ * C v₀)))) := by
        ring

/-- **Well-mixed (`k = 0`) stability equivalence**: for `0 < r₁` and arbitrary `D₁, D₂, χ, b₁, b₂`,
`charMatrix` at `k = 0` is Hurwitz stable around `(u₀, v₀, c₀)` if and only if the Lotka–Volterra
Jacobian `lotkaVolterraJacobian (r₂ / r₁) b₁ b₂ u₀ v₀` is Hurwitz stable. -/
theorem isHurwitzStable_charMatrix_zero_wavenumber_iff (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ : ℝ)
    (hr₁ : 0 < r₁) :
    (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ 0).IsHurwitzStable ↔
      (lotkaVolterraJacobian (r₂ / r₁) b₁ b₂ u₀ v₀).IsHurwitzStable := by
  have hchar := charpoly_charMatrix_zero_wavenumber D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ hr₁.ne'
  rw [Matrix.isHurwitzStable_iff, hchar]
  have hlv :
      (lotkaVolterraJacobian (r₂ / r₁) b₁ b₂ u₀ v₀).IsHurwitzStable ↔
        (r₁ • lotkaVolterraJacobian (r₂ / r₁) b₁ b₂ u₀ v₀).IsHurwitzStable :=
    (Matrix.isHurwitzStable_smul_iff hr₁ _).symm
  rw [hlv, Matrix.isHurwitzStable_iff]
  constructor
  · intro hall z hz
    refine hall z ?_
    simp [map_mul, hz]
  · intro hall z hz
    simp only [map_mul, map_add, aeval_X, aeval_C, mul_eq_zero] at hz
    rcases hz with hz1 | hz2
    · have hzm1 : z = (-1 : ℂ) := eq_neg_of_add_eq_zero_left hz1
      rw [hzm1]
      norm_num
    · exact hall z hz2

/-- **Linear instability of `(0, 0, 0)` at homogeneous mode `k = 0`**: for `0 < r₁`, the trivial
equilibrium `(0, 0, 0)` of the competition-chemotaxis PDE is never Hurwitz stable (for any
`D₁, D₂, χ, r₂, b₁, b₂`). -/
theorem not_isHurwitzStable_charMatrix_zero (D₁ D₂ χ r₁ r₂ b₁ b₂ : ℝ) (hr₁ : 0 < r₁) :
    ¬ (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ 0 0 0).IsHurwitzStable := by
  rw [isHurwitzStable_charMatrix_zero_wavenumber_iff D₁ D₂ χ r₁ r₂ b₁ b₂ 0 0 hr₁]
  exact not_isHurwitzStable_lotkaVolterraJacobian_zero (r₂ / r₁) b₁ b₂

/-- At homogeneous mode `k = 0` and `(0, 0, 0)`, for `0 < r₁`, `charMatrix` has a strictly
positive real eigenvalue `μ > 0` (`μ = r₁`) with nonzero eigenvector `![1, 0, 0]`. -/
theorem exists_pos_eigenvalue_charMatrix_zero (D₁ D₂ χ r₁ r₂ b₁ b₂ : ℝ) (hr₁ : 0 < r₁) :
    ∃ μ : ℝ, 0 < μ ∧
      aeval (μ : ℂ) (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ 0 0 0).charpoly = 0 ∧
      ∃ ξ : Fin 3 → ℝ, ξ ≠ 0 ∧
        charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ 0 0 0 *ᵥ ξ = μ • ξ := by
  have hmv : charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ 0 0 0 *ᵥ ![1, 0, 0] = r₁ • ![1, 0, 0] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdet0 : (Matrix.scalar (Fin 3) r₁ - charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ 0 0 0).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨![1, 0, 0], fun h0 ↦ one_ne_zero (congrFun h0 0), ?_⟩
    rw [Matrix.sub_mulVec, hmv, Matrix.scalar_apply]
    ext i
    fin_cases i <;> simp
  have heval : (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ 0 0 0).charpoly.eval r₁ = 0 := by
    rw [Matrix.eval_charpoly]
    exact hdet0
  have haeval : aeval (r₁ : ℂ) (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ 0 0 0).charpoly =
      ((charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ 0 0 0).charpoly.eval r₁ : ℝ) := by
    change aeval (algebraMap ℝ ℂ r₁) _ =
      algebraMap ℝ ℂ ((charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ 0 0 0).charpoly.eval r₁)
    rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
      Polynomial.eval₂_id]
  rw [heval, Complex.ofReal_zero] at haeval
  exact ⟨r₁, hr₁, haeval, ![1, 0, 0], fun h0 ↦ one_ne_zero (congrFun h0 0), hmv⟩

/-! ### 1. Coexistence Characteristic Coefficients and Routh–Hurwitz Criteria -/

/-- Characteristic polynomial coefficient `a₁ = -tr(M)` at the coexistence steady state
`(coexU b₁ b₂, coexV b₁ b₂)` for wavenumber `k`. -/
def coexCharCoeff₁ (D₁ D₂ χ r₁ r₂ b₁ b₂ k : ℝ) : ℝ :=
  -(charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ (coexU b₁ b₂) (coexV b₁ b₂) k).trace

/-- Characteristic polynomial coefficient `a₂ = M.principalMinorSum 2` at the coexistence steady
state `(coexU b₁ b₂, coexV b₁ b₂)` for wavenumber `k`. -/
def coexCharCoeff₂ (D₁ D₂ χ r₁ r₂ b₁ b₂ k : ℝ) : ℝ :=
  (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ (coexU b₁ b₂) (coexV b₁ b₂) k).principalMinorSum 2

/-- Characteristic polynomial coefficient `a₃ = -det(M)` at the coexistence steady state
`(coexU b₁ b₂, coexV b₁ b₂)` for wavenumber `k`. -/
def coexCharCoeff₃ (D₁ D₂ χ r₁ r₂ b₁ b₂ k : ℝ) : ℝ :=
  -(charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ (coexU b₁ b₂) (coexV b₁ b₂) k).det

/-- Definitional unfolding of `coexCharCoeff₁`. -/
theorem coexCharCoeff₁_def (D₁ D₂ χ r₁ r₂ b₁ b₂ k : ℝ) :
    coexCharCoeff₁ D₁ D₂ χ r₁ r₂ b₁ b₂ k =
      -(charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ (coexU b₁ b₂) (coexV b₁ b₂) k).trace :=
  rfl

/-- Definitional unfolding of `coexCharCoeff₂`. -/
theorem coexCharCoeff₂_def (D₁ D₂ χ r₁ r₂ b₁ b₂ k : ℝ) :
    coexCharCoeff₂ D₁ D₂ χ r₁ r₂ b₁ b₂ k =
      (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ (coexU b₁ b₂) (coexV b₁ b₂) k).principalMinorSum 2 :=
  rfl

/-- Definitional unfolding of `coexCharCoeff₃`. -/
theorem coexCharCoeff₃_def (D₁ D₂ χ r₁ r₂ b₁ b₂ k : ℝ) :
    coexCharCoeff₃ D₁ D₂ χ r₁ r₂ b₁ b₂ k =
      -(charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ (coexU b₁ b₂) (coexV b₁ b₂) k).det :=
  rfl

private lemma coex_identity_one {b₁ b₂ : ℝ} (hb : b₁ * b₂ ≠ 1) :
    1 - 2 * coexU b₁ b₂ - b₁ * coexV b₁ b₂ = -coexU b₁ b₂ := by
  have hden : b₁ * b₂ - 1 ≠ 0 := sub_ne_zero.mpr hb
  rw [coexU_def, coexV_def]
  apply mul_right_cancel₀ hden
  calc
    (1 - 2 * ((b₁ - 1) / (b₁ * b₂ - 1)) - b₁ * ((b₂ - 1) / (b₁ * b₂ - 1))) * (b₁ * b₂ - 1)
      = (b₁ * b₂ - 1) - 2 * (((b₁ - 1) / (b₁ * b₂ - 1)) * (b₁ * b₂ - 1)) -
          b₁ * (((b₂ - 1) / (b₁ * b₂ - 1)) * (b₁ * b₂ - 1)) := by ring
    _ = (b₁ * b₂ - 1) - 2 * (b₁ - 1) - b₁ * (b₂ - 1) := by
          rw [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]
    _ = -(b₁ - 1) := by ring
    _ = -((b₁ - 1) / (b₁ * b₂ - 1)) * (b₁ * b₂ - 1) := by
          rw [neg_mul, div_mul_cancel₀ _ hden]

private lemma coex_identity_two {b₁ b₂ : ℝ} (hb : b₁ * b₂ ≠ 1) :
    1 - 2 * coexV b₁ b₂ - b₂ * coexU b₁ b₂ = -coexV b₁ b₂ := by
  have hden : b₁ * b₂ - 1 ≠ 0 := sub_ne_zero.mpr hb
  rw [coexU_def, coexV_def]
  apply mul_right_cancel₀ hden
  calc
    (1 - 2 * ((b₂ - 1) / (b₁ * b₂ - 1)) - b₂ * ((b₁ - 1) / (b₁ * b₂ - 1))) * (b₁ * b₂ - 1)
      = (b₁ * b₂ - 1) - 2 * (((b₂ - 1) / (b₁ * b₂ - 1)) * (b₁ * b₂ - 1)) -
          b₂ * (((b₁ - 1) / (b₁ * b₂ - 1)) * (b₁ * b₂ - 1)) := by ring
    _ = (b₁ * b₂ - 1) - 2 * (b₂ - 1) - b₂ * (b₁ - 1) := by
          rw [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]
    _ = -(b₂ - 1) := by ring
    _ = -((b₂ - 1) / (b₁ * b₂ - 1)) * (b₁ * b₂ - 1) := by
          rw [neg_mul, div_mul_cancel₀ _ hden]

/-- Explicit entrywise simplification of `charMatrix` at the coexistence steady state when
`b₁ * b₂ ≠ 1`. -/
theorem charMatrix_coexistence_entries {D₁ D₂ χ r₁ r₂ b₁ b₂ k : ℝ} (hb : b₁ * b₂ ≠ 1) :
    charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ (coexU b₁ b₂) (coexV b₁ b₂) k 0 0 =
      -(D₁ * k ^ 2 + r₁ * coexU b₁ b₂) ∧
    charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ (coexU b₁ b₂) (coexV b₁ b₂) k 1 1 =
      -(D₂ * k ^ 2 + r₂ * coexV b₁ b₂) := by
  simp only [charMatrix_zero_zero, charMatrix_one_one, coex_identity_one hb, coex_identity_two hb]
  exact ⟨by ring, by ring⟩

/-- Explicit expression for `coexCharCoeff₁` when `b₁ * b₂ ≠ 1`. -/
theorem coexCharCoeff₁_eq (D₁ D₂ χ r₁ r₂ b₁ b₂ k : ℝ) (hb : b₁ * b₂ ≠ 1) :
    coexCharCoeff₁ D₁ D₂ χ r₁ r₂ b₁ b₂ k =
      (D₁ * k ^ 2 + r₁ * coexU b₁ b₂) + (D₂ * k ^ 2 + r₂ * coexV b₁ b₂) + (k ^ 2 + 1) := by
  obtain ⟨h00, h11⟩ := charMatrix_coexistence_entries (D₁ := D₁) (D₂ := D₂)
    (χ := χ) (r₁ := r₁) (r₂ := r₂) (k := k) hb
  rw [coexCharCoeff₁_def, Matrix.trace_fin_three, h00, h11, charMatrix_two_two]
  ring

/-- Explicit expression for `coexCharCoeff₂` when `b₁ * b₂ ≠ 1`. -/
theorem coexCharCoeff₂_eq (D₁ D₂ χ r₁ r₂ b₁ b₂ k : ℝ) (hb : b₁ * b₂ ≠ 1) :
    coexCharCoeff₂ D₁ D₂ χ r₁ r₂ b₁ b₂ k =
      ((D₁ * k ^ 2 + r₁ * coexU b₁ b₂) * (D₂ * k ^ 2 + r₂ * coexV b₁ b₂) -
        r₁ * r₂ * b₁ * b₂ * coexU b₁ b₂ * coexV b₁ b₂) +
      (k ^ 2 + 1) * ((D₁ * k ^ 2 + r₁ * coexU b₁ b₂) + (D₂ * k ^ 2 + r₂ * coexV b₁ b₂)) := by
  obtain ⟨h00, h11⟩ := charMatrix_coexistence_entries (D₁ := D₁) (D₂ := D₂)
    (χ := χ) (r₁ := r₁) (r₂ := r₂) (k := k) hb
  rw [coexCharCoeff₂_def, Matrix.principalMinorSum_two_fin_three, h00, h11, charMatrix_zero_one,
    charMatrix_zero_two, charMatrix_one_zero, charMatrix_one_two, charMatrix_two_zero,
    charMatrix_two_one, charMatrix_two_two]
  ring

/-- Explicit expression for `coexCharCoeff₃` when `b₁ * b₂ ≠ 1`. -/
theorem coexCharCoeff₃_eq (D₁ D₂ χ r₁ r₂ b₁ b₂ k : ℝ) (hb : b₁ * b₂ ≠ 1) :
    coexCharCoeff₃ D₁ D₂ χ r₁ r₂ b₁ b₂ k =
      (k ^ 2 + 1) *
        ((D₁ * k ^ 2 + r₁ * coexU b₁ b₂) * (D₂ * k ^ 2 + r₂ * coexV b₁ b₂) -
          r₁ * r₂ * b₁ * b₂ * coexU b₁ b₂ * coexV b₁ b₂) +
      χ * r₂ * b₂ * coexU b₁ b₂ * coexV b₁ b₂ * k ^ 2 := by
  obtain ⟨h00, h11⟩ := charMatrix_coexistence_entries (D₁ := D₁) (D₂ := D₂)
    (χ := χ) (r₁ := r₁) (r₂ := r₂) (k := k) hb
  rw [coexCharCoeff₃_def, Matrix.det_fin_three, h00, h11, charMatrix_zero_one, charMatrix_zero_two,
    charMatrix_one_zero, charMatrix_one_two, charMatrix_two_zero, charMatrix_two_one,
    charMatrix_two_two]
  ring

/-- Expansion of `coexCharCoeff₃` as a cubic polynomial in `s = k ^ 2` when `b₁ * b₂ ≠ 1`. -/
theorem coexCharCoeff₃_eq_poly_sq (D₁ D₂ χ r₁ r₂ b₁ b₂ k : ℝ) (hb : b₁ * b₂ ≠ 1) :
    coexCharCoeff₃ D₁ D₂ χ r₁ r₂ b₁ b₂ k =
      D₁ * D₂ * (k ^ 2) ^ 3 +
      (D₁ * D₂ + D₁ * r₂ * coexV b₁ b₂ + D₂ * r₁ * coexU b₁ b₂) * (k ^ 2) ^ 2 +
      (D₁ * r₂ * coexV b₁ b₂ + D₂ * r₁ * coexU b₁ b₂ +
        r₁ * r₂ * coexU b₁ b₂ * coexV b₁ b₂ * (1 - b₁ * b₂) +
        χ * r₂ * b₂ * coexU b₁ b₂ * coexV b₁ b₂) * k ^ 2 +
      r₁ * r₂ * coexU b₁ b₂ * coexV b₁ b₂ * (1 - b₁ * b₂) := by
  rw [coexCharCoeff₃_eq D₁ D₂ χ r₁ r₂ b₁ b₂ k hb]
  ring

/-- The characteristic polynomial of `charMatrix` at `(coexU b₁ b₂, coexV b₁ b₂)` is
`λ ^ 3 + a₁ λ ^ 2 + a₂ λ + a₃` with `aᵢ = coexCharCoeffᵢ`. -/
theorem charpoly_charMatrix_coexistence (D₁ D₂ χ r₁ r₂ b₁ b₂ k : ℝ) :
    (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ (coexU b₁ b₂) (coexV b₁ b₂) k).charpoly =
      X ^ 3 + C (coexCharCoeff₁ D₁ D₂ χ r₁ r₂ b₁ b₂ k) * X ^ 2 +
        C (coexCharCoeff₂ D₁ D₂ χ r₁ r₂ b₁ b₂ k) * X +
        C (coexCharCoeff₃ D₁ D₂ χ r₁ r₂ b₁ b₂ k) := by
  rw [Matrix.charpoly_fin_three, coexCharCoeff₁_def, coexCharCoeff₂_def, coexCharCoeff₃_def,
    map_neg, map_neg]
  ring

/-- **Routh–Hurwitz criterion at coexistence**: for `b₁ * b₂ ≠ 1`, the coexistence characteristic
matrix is Hurwitz stable if and only if `a₁ > 0`, `a₂ > 0`, `a₃ > 0`, and `a₃ - a₁ * a₂ < 0`. -/
theorem isHurwitzStable_charMatrix_coexistence_iff (D₁ D₂ χ r₁ r₂ b₁ b₂ k : ℝ)
    (hb : b₁ * b₂ ≠ 1) :
    (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ (coexU b₁ b₂) (coexV b₁ b₂) k).IsHurwitzStable ↔
      0 < coexCharCoeff₁ D₁ D₂ χ r₁ r₂ b₁ b₂ k ∧
      0 < coexCharCoeff₂ D₁ D₂ χ r₁ r₂ b₁ b₂ k ∧
      0 < coexCharCoeff₃ D₁ D₂ χ r₁ r₂ b₁ b₂ k ∧
      coexCharCoeff₃ D₁ D₂ χ r₁ r₂ b₁ b₂ k -
        coexCharCoeff₁ D₁ D₂ χ r₁ r₂ b₁ b₂ k * coexCharCoeff₂ D₁ D₂ χ r₁ r₂ b₁ b₂ k < 0 := by
  have h1eq := coexCharCoeff₁_eq D₁ D₂ χ r₁ r₂ b₁ b₂ k hb
  have h2eq := coexCharCoeff₂_eq D₁ D₂ χ r₁ r₂ b₁ b₂ k hb
  have h3eq := coexCharCoeff₃_eq D₁ D₂ χ r₁ r₂ b₁ b₂ k hb
  have hchar : (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ (coexU b₁ b₂) (coexV b₁ b₂) k).charpoly =
      X ^ 3 + C (coexCharCoeff₁ D₁ D₂ χ r₁ r₂ b₁ b₂ k) * X ^ 2 +
        C (coexCharCoeff₂ D₁ D₂ χ r₁ r₂ b₁ b₂ k) * X +
        C (coexCharCoeff₃ D₁ D₂ χ r₁ r₂ b₁ b₂ k) := by
    obtain ⟨h00, h11⟩ := charMatrix_coexistence_entries (D₁ := D₁) (D₂ := D₂)
      (χ := χ) (r₁ := r₁) (r₂ := r₂) (k := k) hb
    rw [Matrix.charpoly_fin_three, Matrix.trace_fin_three,
      Matrix.principalMinorSum_two_fin_three, Matrix.det_fin_three, h00, h11,
      charMatrix_zero_one, charMatrix_zero_two, charMatrix_one_zero, charMatrix_one_two,
      charMatrix_two_zero, charMatrix_two_one, charMatrix_two_two, h1eq, h2eq, h3eq]
    simp only [map_neg, map_add, map_sub, map_mul, map_one, map_pow, map_zero]
    ring
  rw [Matrix.isHurwitzStable_fin_three_iff_of_charpoly hchar]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, sub_neg.mpr h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, sub_neg.mp h4⟩

/-! ### 2. Weak-Competition Sign Analysis and Chemorepulsion Turing Instability -/

/-- In the weak competition regime (`0 < b₁ < 1`, `0 < b₂ < 1`), `coexU b₁ b₂` and `coexV b₁ b₂`
are strictly positive. -/
theorem coexU_coexV_pos_of_weak {b₁ b₂ : ℝ}
    (hb₁₀ : 0 < b₁) (hb₁ : b₁ < 1) (hb₂₀ : 0 < b₂) (hb₂ : b₂ < 1) :
    0 < coexU b₁ b₂ ∧ 0 < coexV b₁ b₂ := by
  have hprod : b₁ * b₂ < 1 := by
    simpa only [one_mul] using mul_lt_mul'' hb₁ hb₂ hb₁₀.le hb₂₀.le
  have hden : b₁ * b₂ - 1 < 0 := sub_neg.mpr hprod
  rw [coexU_def, coexV_def]
  exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr hb₁) hden,
    div_pos_of_neg_of_neg (sub_neg.mpr hb₂) hden⟩

/-- Under weak competition and positive diffusion/growth parameters, `coexCharCoeff₁ > 0` for all
`χ` and all wavenumbers `k`. -/
theorem coexCharCoeff₁_pos_of_weak {D₁ D₂ r₁ r₂ b₁ b₂ : ℝ} (χ k : ℝ)
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hb₁₀ : 0 < b₁) (hb₁ : b₁ < 1) (hb₂₀ : 0 < b₂) (hb₂ : b₂ < 1) :
    0 < coexCharCoeff₁ D₁ D₂ χ r₁ r₂ b₁ b₂ k := by
  have hb : b₁ * b₂ ≠ 1 := ne_of_lt (by nlinarith)
  obtain ⟨hu, hv⟩ := coexU_coexV_pos_of_weak hb₁₀ hb₁ hb₂₀ hb₂
  rw [coexCharCoeff₁_eq D₁ D₂ χ r₁ r₂ b₁ b₂ k hb]
  positivity

private lemma coex_two_by_two_minor_pos_of_weak {D₁ D₂ r₁ r₂ b₁ b₂ : ℝ} (k : ℝ)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hb₁₀ : 0 < b₁) (hb₁ : b₁ < 1) (hb₂₀ : 0 < b₂) (hb₂ : b₂ < 1) :
    0 < (D₁ * k ^ 2 + r₁ * coexU b₁ b₂) * (D₂ * k ^ 2 + r₂ * coexV b₁ b₂) -
      r₁ * r₂ * b₁ * b₂ * coexU b₁ b₂ * coexV b₁ b₂ := by
  obtain ⟨hu, hv⟩ := coexU_coexV_pos_of_weak hb₁₀ hb₁ hb₂₀ hb₂
  have h1m : 0 < 1 - b₁ * b₂ := by nlinarith
  have heq :
      (D₁ * k ^ 2 + r₁ * coexU b₁ b₂) * (D₂ * k ^ 2 + r₂ * coexV b₁ b₂) -
        r₁ * r₂ * b₁ * b₂ * coexU b₁ b₂ * coexV b₁ b₂ =
      D₁ * D₂ * (k ^ 2) ^ 2 + (D₁ * r₂ * coexV b₁ b₂ + D₂ * r₁ * coexU b₁ b₂) * k ^ 2 +
        r₁ * r₂ * coexU b₁ b₂ * coexV b₁ b₂ * (1 - b₁ * b₂) := by
    ring
  rw [heq]
  have hterm1 : 0 ≤ D₁ * D₂ * (k ^ 2) ^ 2 := by positivity
  have hterm2 : 0 ≤ (D₁ * r₂ * coexV b₁ b₂ + D₂ * r₁ * coexU b₁ b₂) * k ^ 2 := by positivity
  have hterm3 : 0 < r₁ * r₂ * coexU b₁ b₂ * coexV b₁ b₂ * (1 - b₁ * b₂) := by positivity
  linarith

/-- Under weak competition and positive parameters, `coexCharCoeff₂ > 0` for all `χ` and all
wavenumbers `k`. -/
theorem coexCharCoeff₂_pos_of_weak {D₁ D₂ r₁ r₂ b₁ b₂ : ℝ} (χ k : ℝ)
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hb₁₀ : 0 < b₁) (hb₁ : b₁ < 1) (hb₂₀ : 0 < b₂) (hb₂ : b₂ < 1) :
    0 < coexCharCoeff₂ D₁ D₂ χ r₁ r₂ b₁ b₂ k := by
  have hb : b₁ * b₂ ≠ 1 := ne_of_lt (by nlinarith)
  obtain ⟨hu, hv⟩ := coexU_coexV_pos_of_weak hb₁₀ hb₁ hb₂₀ hb₂
  rw [coexCharCoeff₂_eq D₁ D₂ χ r₁ r₂ b₁ b₂ k hb]
  have hminor := coex_two_by_two_minor_pos_of_weak k hD₁.le hD₂.le hr₁ hr₂ hb₁₀ hb₁ hb₂₀ hb₂
  have hpos : 0 < (k ^ 2 + 1) * ((D₁ * k ^ 2 + r₁ * coexU b₁ b₂) +
    (D₂ * k ^ 2 + r₂ * coexV b₁ b₂)) := by positivity
  linarith

/-- Under weak competition and chemorepulsion (`χ ≤ 0`), the third Routh–Hurwitz inequality
`a₃ - a₁ * a₂ < 0` holds unconditionally for all wavenumbers `k`. -/
theorem coexCharCoeff₃_sub_prod_neg_of_weak_of_nonpos {D₁ D₂ χ r₁ r₂ b₁ b₂ : ℝ} (k : ℝ)
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hb₁₀ : 0 < b₁) (hb₁ : b₁ < 1) (hb₂₀ : 0 < b₂) (hb₂ : b₂ < 1) (hχ : χ ≤ 0) :
    coexCharCoeff₃ D₁ D₂ χ r₁ r₂ b₁ b₂ k -
      coexCharCoeff₁ D₁ D₂ χ r₁ r₂ b₁ b₂ k * coexCharCoeff₂ D₁ D₂ χ r₁ r₂ b₁ b₂ k < 0 := by
  have hb : b₁ * b₂ ≠ 1 := ne_of_lt (by nlinarith)
  obtain ⟨hu, hv⟩ := coexU_coexV_pos_of_weak hb₁₀ hb₁ hb₂₀ hb₂
  rw [coexCharCoeff₁_eq D₁ D₂ χ r₁ r₂ b₁ b₂ k hb,
    coexCharCoeff₂_eq D₁ D₂ χ r₁ r₂ b₁ b₂ k hb,
    coexCharCoeff₃_eq D₁ D₂ χ r₁ r₂ b₁ b₂ k hb]
  set A : ℝ := D₁ * k ^ 2 + r₁ * coexU b₁ b₂
  set B : ℝ := D₂ * k ^ 2 + r₂ * coexV b₁ b₂
  set K : ℝ := k ^ 2 + 1
  set Δ : ℝ := A * B - r₁ * r₂ * b₁ * b₂ * coexU b₁ b₂ * coexV b₁ b₂
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hK : 0 < K := by positivity
  have hΔ : 0 < Δ := coex_two_by_two_minor_pos_of_weak k hD₁.le hD₂.le hr₁ hr₂ hb₁₀ hb₁ hb₂₀ hb₂
  have hchi : χ * r₂ * b₂ * coexU b₁ b₂ * coexV b₁ b₂ * k ^ 2 ≤ 0 := by
    have hpos : 0 ≤ r₂ * b₂ * coexU b₁ b₂ * coexV b₁ b₂ * k ^ 2 := by positivity
    nlinarith
  have hid :
      K * Δ + χ * r₂ * b₂ * coexU b₁ b₂ * coexV b₁ b₂ * k ^ 2 -
        (A + B + K) * (Δ + K * (A + B)) =
      -((A + B) * (Δ + K * (A + B + K)) - χ * r₂ * b₂ * coexU b₁ b₂ * coexV b₁ b₂ * k ^ 2) := by
    ring
  rw [hid]
  have hmain : 0 < (A + B) * (Δ + K * (A + B + K)) := by positivity
  linarith

/-- **Chemorepulsion instability characterization**: under weak competition and chemorepulsion
(`χ ≤ 0`), `charMatrix` at coexistence is Hurwitz stable if and only if `0 < coexCharCoeff₃`. -/
theorem isHurwitzStable_charMatrix_coexistence_iff_of_weak_of_nonpos
    {D₁ D₂ χ r₁ r₂ b₁ b₂ : ℝ} (k : ℝ)
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hb₁₀ : 0 < b₁) (hb₁ : b₁ < 1) (hb₂₀ : 0 < b₂) (hb₂ : b₂ < 1) (hχ : χ ≤ 0) :
    (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ (coexU b₁ b₂) (coexV b₁ b₂) k).IsHurwitzStable ↔
      0 < coexCharCoeff₃ D₁ D₂ χ r₁ r₂ b₁ b₂ k := by
  have hb : b₁ * b₂ ≠ 1 := ne_of_lt (by nlinarith)
  rw [isHurwitzStable_charMatrix_coexistence_iff D₁ D₂ χ r₁ r₂ b₁ b₂ k hb]
  have h1 := coexCharCoeff₁_pos_of_weak χ k hD₁ hD₂ hr₁ hr₂ hb₁₀ hb₁ hb₂₀ hb₂
  have h2 := coexCharCoeff₂_pos_of_weak χ k hD₁ hD₂ hr₁ hr₂ hb₁₀ hb₁ hb₂₀ hb₂
  have h4 := coexCharCoeff₃_sub_prod_neg_of_weak_of_nonpos k
    hD₁ hD₂ hr₁ hr₂ hb₁₀ hb₁ hb₂₀ hb₂ hχ
  exact ⟨fun ⟨_, _, h3, _⟩ ↦ h3, fun h3 ↦ ⟨h1, h2, h3, h4⟩⟩

/-- **Existence of an unstable positive real mode whenever `a₃ < 0`**: when `b₁ * b₂ ≠ 1` and
`coexCharCoeff₃ < 0`, the coexistence characteristic matrix has a strictly positive real eigenvalue
`μ > 0`, a nonzero real eigenvector `ξ`, and is not Hurwitz stable. -/
theorem exists_pos_eigenvalue_coexistence_of_coeff₃_neg
    {D₁ D₂ χ r₁ r₂ b₁ b₂ k : ℝ} (hb : b₁ * b₂ ≠ 1)
    (ha₃ : coexCharCoeff₃ D₁ D₂ χ r₁ r₂ b₁ b₂ k < 0) :
    ∃ μ : ℝ, 0 < μ ∧
      aeval (μ : ℂ) (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂
        (coexU b₁ b₂) (coexV b₁ b₂) k).charpoly = 0 ∧
      (∃ ξ : Fin 3 → ℝ, ξ ≠ 0 ∧
        charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ (coexU b₁ b₂) (coexV b₁ b₂) k *ᵥ ξ = μ • ξ) ∧
      ¬ (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ (coexU b₁ b₂) (coexV b₁ b₂) k).IsHurwitzStable := by
  set M := charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ (coexU b₁ b₂) (coexV b₁ b₂) k
  set a₁ := coexCharCoeff₁ D₁ D₂ χ r₁ r₂ b₁ b₂ k
  set a₂ := coexCharCoeff₂ D₁ D₂ χ r₁ r₂ b₁ b₂ k
  set a₃ := coexCharCoeff₃ D₁ D₂ χ r₁ r₂ b₁ b₂ k
  let f : ℝ → ℝ := fun μ ↦ μ ^ 3 + a₁ * μ ^ 2 + a₂ * μ + a₃
  have hf_cont : Continuous f := by fun_prop
  have hf0 : f 0 < 0 := by simpa [f] using ha₃
  let R : ℝ := 1 + |a₁| + |a₂| + |a₃|
  have hR_ge : 1 ≤ R := by
    have h1 : 0 ≤ |a₁| := abs_nonneg a₁
    have h2 : 0 ≤ |a₂| := abs_nonneg a₂
    have h3 : 0 ≤ |a₃| := abs_nonneg a₃
    dsimp [R]
    linarith
  have hfR : 0 ≤ f R := by
    have hsq : R ≤ R ^ 2 := by nlinarith
    have ha1_le : -(|a₁| * R ^ 2) ≤ a₁ * R ^ 2 := by
      have := neg_abs_le a₁
      nlinarith [sq_nonneg R]
    have ha2_le : -(|a₂| * R ^ 2) ≤ a₂ * R := by
      have hle := neg_abs_le a₂
      have hmul : -|a₂| ≤ a₂ := hle
      have h1' : -|a₂| * R ≤ a₂ * R := mul_le_mul_of_nonneg_right hmul (by linarith)
      have h2' : -(|a₂| * R ^ 2) ≤ -(|a₂| * R) := by
        have : |a₂| * R ≤ |a₂| * R ^ 2 := mul_le_mul_of_nonneg_left hsq (abs_nonneg a₂)
        linarith
      linarith
    have ha3_le : -(|a₃| * R ^ 2) ≤ a₃ := by
      have hle := neg_abs_le a₃
      have h2' : |a₃| ≤ |a₃| * R ^ 2 := by
        have hR2 : 1 ≤ R ^ 2 := by nlinarith
        simpa using mul_le_mul_of_nonneg_left hR2 (abs_nonneg a₃)
      linarith
    have hsum : |a₁| * R ^ 2 + |a₂| * R ^ 2 + |a₃| * R ^ 2 ≤ R ^ 3 := by
      have hR_eq : R ^ 3 = R * R ^ 2 := by ring
      rw [hR_eq]
      dsimp [R]
      have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
      nlinarith
    dsimp [f]
    linarith
  obtain ⟨μ, hμ_mem, hμ_zero⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ R)
    hf_cont.continuousOn ⟨hf0.le, hfR⟩
  have hμ_pos : 0 < μ := by
    refine lt_of_le_of_ne hμ_mem.1 ?_
    intro h0
    rw [← h0] at hμ_zero
    linarith [hf0]
  have hchar : M.charpoly = X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃ :=
    charpoly_charMatrix_coexistence D₁ D₂ χ r₁ r₂ b₁ b₂ k
  have hchar_eval_real : M.charpoly.eval μ = 0 := by
    rw [hchar]
    simpa [f, eval_add, eval_mul, eval_pow, eval_X, eval_C] using hμ_zero
  have hchar_aeval_C : aeval (μ : ℂ) M.charpoly = 0 := by
    have hmap : aeval (μ : ℂ) M.charpoly = ((M.charpoly.eval μ : ℝ) : ℂ) := by
      rw [hchar]
      simp
    rw [hmap, hchar_eval_real, Complex.ofReal_zero]
  have hdet0 : (μ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M).det = 0 := by
    have heval := Matrix.eval_charpoly M μ
    rw [hchar_eval_real] at heval
    have hdiag : Matrix.scalar (Fin 3) μ = μ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hdiag] at heval
    exact heval.symm
  obtain ⟨ξ, hξ_ne, hξ_mv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hξ_eig : M *ᵥ ξ = μ • ξ := by
    have hsub : (μ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M) *ᵥ ξ = 0 := hξ_mv
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
    exact hsub.symm
  have hnot_stab : ¬ M.IsHurwitzStable := by
    rw [isHurwitzStable_charMatrix_coexistence_iff D₁ D₂ χ r₁ r₂ b₁ b₂ k hb]
    rintro ⟨_, _, ha₃_pos, _⟩
    exact absurd ha₃_pos (not_lt.mpr ha₃.le)
  exact ⟨μ, hμ_pos, hchar_aeval_C, ⟨ξ, hξ_ne, hξ_eig⟩, hnot_stab⟩

/-- **Exponentially growing cosine-mode solution when `a₃ < 0`**: whenever `b₁ * b₂ ≠ 1` and
`coexCharCoeff₃ < 0` at wavenumber `k = m * π / L` (`0 < L`), there exists `μ > 0` and a nonzero
amplitude vector `ξ` such that `exp (μ t) * cos (k x) * ξ` solves the linearized
competition-chemotaxis PDE with homogeneous Neumann boundary conditions on `(0, L)`. -/
theorem exists_growing_cosMode_coexistence_of_coeff₃_neg
    {D₁ D₂ χ r₁ r₂ b₁ b₂ L : ℝ} {m : ℤ} (hL : 0 < L) (hb : b₁ * b₂ ≠ 1)
    (ha₃ : coexCharCoeff₃ D₁ D₂ χ r₁ r₂ b₁ b₂ ((m : ℝ) * Real.pi / L) < 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ ξ : Fin 3 → ℝ, ξ ≠ 0 ∧
      (∀ t x i,
        HasDerivAt
          (fun s ↦ Real.exp (μ * s) * Real.cos (((m : ℝ) * Real.pi / L) * x) * ξ i)
          (linearizedSpatialOp D₁ D₂ χ r₁ r₂ b₁ b₂ (coexU b₁ b₂) (coexV b₁ b₂)
            (fun y ↦ Real.exp (μ * t) * Real.cos (((m : ℝ) * Real.pi / L) * y) * ξ 0)
            (fun y ↦ Real.exp (μ * t) * Real.cos (((m : ℝ) * Real.pi / L) * y) * ξ 1)
            (fun y ↦ Real.exp (μ * t) * Real.cos (((m : ℝ) * Real.pi / L) * y) * ξ 2) x i) t) ∧
      (∀ t i, HasNeumannBC L
        (fun x ↦ Real.exp (μ * t) * Real.cos (((m : ℝ) * Real.pi / L) * x) * ξ i)) := by
  obtain ⟨μ, hμ_pos, _, ⟨ξ, hξ_ne, hξ_eig⟩, _⟩ :=
    exists_pos_eigenvalue_coexistence_of_coeff₃_neg hb ha₃
  refine ⟨μ, hμ_pos, ξ, hξ_ne,
    (linearizedPDE_exp_cos_iff_mulVec D₁ D₂ χ r₁ r₂ b₁ b₂
      (coexU b₁ b₂) (coexV b₁ b₂) μ ((m : ℝ) * Real.pi / L) ξ).mpr hξ_eig,
    fun t i ↦ hasNeumannBC_exp_cos_of_exists_int hL ⟨m, rfl⟩ μ t ξ i⟩

/-- For non-repulsive chemotaxis (`χ ≥ 0`) in weak competition, `coexCharCoeff₃ > 0` for every
wavenumber `k : ℝ`. -/
theorem coexCharCoeff₃_pos_of_weak_of_nonneg {D₁ D₂ χ r₁ r₂ b₁ b₂ : ℝ} (k : ℝ)
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hb₁₀ : 0 < b₁) (hb₁ : b₁ < 1) (hb₂₀ : 0 < b₂) (hb₂ : b₂ < 1) (hχ : 0 ≤ χ) :
    0 < coexCharCoeff₃ D₁ D₂ χ r₁ r₂ b₁ b₂ k := by
  have hb : b₁ * b₂ ≠ 1 := ne_of_lt (by nlinarith)
  obtain ⟨hu, hv⟩ := coexU_coexV_pos_of_weak hb₁₀ hb₁ hb₂₀ hb₂
  rw [coexCharCoeff₃_eq D₁ D₂ χ r₁ r₂ b₁ b₂ k hb]
  have hminor := coex_two_by_two_minor_pos_of_weak k hD₁.le hD₂.le hr₁ hr₂ hb₁₀ hb₁ hb₂₀ hb₂
  have hK : 0 < k ^ 2 + 1 := by positivity
  have hterm1 : 0 < (k ^ 2 + 1) * ((D₁ * k ^ 2 + r₁ * coexU b₁ b₂) *
    (D₂ * k ^ 2 + r₂ * coexV b₁ b₂) - r₁ * r₂ * b₁ * b₂ * coexU b₁ b₂ * coexV b₁ b₂) :=
    mul_pos hK hminor
  have hterm2 : 0 ≤ χ * r₂ * b₂ * coexU b₁ b₂ * coexV b₁ b₂ * k ^ 2 := by positivity
  linarith

/-- In the absence of chemotaxis (`χ = 0`), the weak-competition coexistence steady state is
unconditionally Hurwitz stable for all wavenumbers `k` and all diffusion coefficients `D₁, D₂ > 0`:
diffusion alone cannot destabilize coexistence. -/
theorem isHurwitzStable_charMatrix_coexistence_of_weak_of_chi_zero
    {D₁ D₂ r₁ r₂ b₁ b₂ : ℝ} (k : ℝ)
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hb₁₀ : 0 < b₁) (hb₁ : b₁ < 1) (hb₂₀ : 0 < b₂) (hb₂ : b₂ < 1) :
    (charMatrix D₁ D₂ 0 r₁ r₂ b₁ b₂ (coexU b₁ b₂) (coexV b₁ b₂) k).IsHurwitzStable := by
  rw [isHurwitzStable_charMatrix_coexistence_iff_of_weak_of_nonpos k
    hD₁ hD₂ hr₁ hr₂ hb₁₀ hb₁ hb₂₀ hb₂ le_rfl]
  exact coexCharCoeff₃_pos_of_weak_of_nonneg k hD₁ hD₂ hr₁ hr₂ hb₁₀ hb₁ hb₂₀ hb₂ le_rfl

/-- Necessary conditions for `coexCharCoeff₃ ≤ 0` in weak competition: strict chemorepulsion
`χ < 0`, nonzero wavenumber `k ≠ 0`, and negativity of the linear-in-`k²` coefficient. -/
theorem neg_chi_of_coexCharCoeff₃_le_zero {D₁ D₂ χ r₁ r₂ b₁ b₂ k : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hb₁₀ : 0 < b₁) (hb₁ : b₁ < 1) (hb₂₀ : 0 < b₂) (hb₂ : b₂ < 1)
    (h3 : coexCharCoeff₃ D₁ D₂ χ r₁ r₂ b₁ b₂ k ≤ 0) :
    χ < 0 ∧ k ≠ 0 ∧
      D₁ * r₂ * coexV b₁ b₂ + D₂ * r₁ * coexU b₁ b₂ +
        r₁ * r₂ * coexU b₁ b₂ * coexV b₁ b₂ * (1 - b₁ * b₂) +
        χ * r₂ * b₂ * coexU b₁ b₂ * coexV b₁ b₂ < 0 := by
  have hb : b₁ * b₂ ≠ 1 := ne_of_lt (by nlinarith)
  obtain ⟨hu, hv⟩ := coexU_coexV_pos_of_weak hb₁₀ hb₁ hb₂₀ hb₂
  have hχ : χ < 0 := by
    by_contra hnonneg
    push Not at hnonneg
    exact absurd (coexCharCoeff₃_pos_of_weak_of_nonneg k hD₁ hD₂ hr₁ hr₂ hb₁₀ hb₁ hb₂₀ hb₂
      hnonneg) (not_lt.mpr h3)
  have h1m : 0 < 1 - b₁ * b₂ := by nlinarith
  have hk : k ≠ 0 := by
    intro hk0
    rw [hk0, coexCharCoeff₃_eq_poly_sq D₁ D₂ χ r₁ r₂ b₁ b₂ 0 hb] at h3
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      zero_add] at h3
    have hpos : 0 < r₁ * r₂ * coexU b₁ b₂ * coexV b₁ b₂ * (1 - b₁ * b₂) := by positivity
    linarith
  have hk_sq : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  rw [coexCharCoeff₃_eq_poly_sq D₁ D₂ χ r₁ r₂ b₁ b₂ k hb] at h3
  set c₁ : ℝ := D₁ * r₂ * coexV b₁ b₂ + D₂ * r₁ * coexU b₁ b₂ +
    r₁ * r₂ * coexU b₁ b₂ * coexV b₁ b₂ * (1 - b₁ * b₂) +
    χ * r₂ * b₂ * coexU b₁ b₂ * coexV b₁ b₂
  have h3_nonneg : 0 ≤ D₁ * D₂ * (k ^ 2) ^ 3 := by positivity
  have h2_nonneg : 0 ≤ (D₁ * D₂ + D₁ * r₂ * coexV b₁ b₂ + D₂ * r₁ * coexU b₁ b₂) *
    (k ^ 2) ^ 2 := by positivity
  have h0_pos : 0 < r₁ * r₂ * coexU b₁ b₂ * coexV b₁ b₂ * (1 - b₁ * b₂) := by positivity
  have hlin_neg : c₁ * k ^ 2 < 0 := by linarith
  have hc₁ : c₁ < 0 := neg_of_mul_neg_left hlin_neg hk_sq.le
  exact ⟨hχ, hk, hc₁⟩

/-- On the diagonal `b₁ = b₂ = b` with `b ≠ 1` and `b ≠ -1` (nondegenerate denominator
`b * b - 1 ≠ 0`), `coexU b b = (1 + b)⁻¹` and `coexV b b = (1 + b)⁻¹`. -/
theorem coexU_coexV_diag_eq {b : ℝ} (hb₁ : b ≠ 1) (hb₂ : b ≠ -1) :
    coexU b b = (1 + b)⁻¹ ∧ coexV b b = (1 + b)⁻¹ := by
  have h1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb₁
  have h2 : 1 + b ≠ 0 := by intro h; exact hb₂ (by linarith)
  have heq : (b - 1) / (b * b - 1) = (1 + b)⁻¹ := by
    rw [show b * b - 1 = (b - 1) * (1 + b) by ring]
    field_simp [h1, h2]
  rw [coexU_def, coexV_def, heq]
  exact ⟨rfl, rfl⟩

/-- **Diffusion symmetry (`b₁ = b₂ = b`, `r₁ = r₂ = r`, `b * b ≠ 1`)**: exchanging `D₁` and `D₂`
leaves `coexCharCoeff₁` invariant. -/
theorem coexCharCoeff₁_symm_diffusion (D₁ D₂ χ r b k : ℝ) (hb : b * b ≠ 1) :
    coexCharCoeff₁ D₁ D₂ χ r r b b k = coexCharCoeff₁ D₂ D₁ χ r r b b k := by
  rw [coexCharCoeff₁_eq D₁ D₂ χ r r b b k hb, coexCharCoeff₁_eq D₂ D₁ χ r r b b k hb]
  have hu : coexU b b = coexV b b := rfl
  rw [hu]
  ring

/-- **Diffusion symmetry (`b₁ = b₂ = b`, `r₁ = r₂ = r`, `b * b ≠ 1`)**: exchanging `D₁` and `D₂`
leaves `coexCharCoeff₂` invariant. -/
theorem coexCharCoeff₂_symm_diffusion (D₁ D₂ χ r b k : ℝ) (hb : b * b ≠ 1) :
    coexCharCoeff₂ D₁ D₂ χ r r b b k = coexCharCoeff₂ D₂ D₁ χ r r b b k := by
  rw [coexCharCoeff₂_eq D₁ D₂ χ r r b b k hb, coexCharCoeff₂_eq D₂ D₁ χ r r b b k hb]
  have hu : coexU b b = coexV b b := rfl
  rw [hu]
  ring

/-- **Diffusion symmetry (`b₁ = b₂ = b`, `r₁ = r₂ = r`, `b * b ≠ 1`)**: exchanging `D₁` and `D₂`
leaves `coexCharCoeff₃` invariant. -/
theorem coexCharCoeff₃_symm_diffusion (D₁ D₂ χ r b k : ℝ) (hb : b * b ≠ 1) :
    coexCharCoeff₃ D₁ D₂ χ r r b b k = coexCharCoeff₃ D₂ D₁ χ r r b b k := by
  rw [coexCharCoeff₃_eq D₁ D₂ χ r r b b k hb, coexCharCoeff₃_eq D₂ D₁ χ r r b b k hb]
  have hu : coexU b b = coexV b b := rfl
  rw [hu]
  ring

/-- **Full characteristic polynomial diffusion symmetry (`b₁ = b₂ = b`, `r₁ = r₂ = r`,
`b * b ≠ 1`)**: exchanging `D₁` and `D₂` leaves the coexistence characteristic polynomial invariant
for every chemotactic sensitivity `χ : ℝ` and wavenumber `k : ℝ`. -/
theorem charpoly_charMatrix_coexistence_symm_diffusion (D₁ D₂ χ r b k : ℝ) (hb : b * b ≠ 1) :
    (charMatrix D₁ D₂ χ r r b b (coexU b b) (coexV b b) k).charpoly =
      (charMatrix D₂ D₁ χ r r b b (coexU b b) (coexV b b) k).charpoly := by
  rw [charpoly_charMatrix_coexistence, charpoly_charMatrix_coexistence,
    coexCharCoeff₁_symm_diffusion D₁ D₂ χ r b k hb,
    coexCharCoeff₂_symm_diffusion D₁ D₂ χ r b k hb,
    coexCharCoeff₃_symm_diffusion D₁ D₂ χ r b k hb]

/-- **Full coexistence stability diffusion symmetry (`b₁ = b₂ = b`, `r₁ = r₂ = r`,
`b * b ≠ 1`)**: fixing `D₁` and varying `D₂` has the exact same linear stability effect at
coexistence as fixing `D₂` and varying `D₁`, for arbitrary `χ, k : ℝ`. -/
theorem isHurwitzStable_charMatrix_coexistence_symm_diffusion (D₁ D₂ χ r b k : ℝ)
    (hb : b * b ≠ 1) :
    (charMatrix D₁ D₂ χ r r b b (coexU b b) (coexV b b) k).IsHurwitzStable ↔
      (charMatrix D₂ D₁ χ r r b b (coexU b b) (coexV b b) k).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff, Matrix.isHurwitzStable_iff,
    charpoly_charMatrix_coexistence_symm_diffusion D₁ D₂ χ r b k hb]

/-- Exact wavenumber derivative `∂a₃/∂k` of `coexCharCoeff₃` (used to locate the boundary curve
`a₃ = 0`, `∂a₃/∂k = 0` for the most unstable wavenumber). -/
theorem hasDerivAt_coexCharCoeff₃ {D₁ D₂ χ r₁ r₂ b₁ b₂ : ℝ} (hb : b₁ * b₂ ≠ 1) (k : ℝ) :
    HasDerivAt (fun κ ↦ coexCharCoeff₃ D₁ D₂ χ r₁ r₂ b₁ b₂ κ)
      (2 * k * (3 * D₁ * D₂ * k ^ 4 +
        2 * (D₁ * D₂ + D₁ * r₂ * coexV b₁ b₂ + D₂ * r₁ * coexU b₁ b₂) * k ^ 2 +
        (D₁ * r₂ * coexV b₁ b₂ + D₂ * r₁ * coexU b₁ b₂ +
          r₁ * r₂ * coexU b₁ b₂ * coexV b₁ b₂ * (1 - b₁ * b₂) +
          χ * r₂ * b₂ * coexU b₁ b₂ * coexV b₁ b₂))) k := by
  have hfun : (fun κ ↦ coexCharCoeff₃ D₁ D₂ χ r₁ r₂ b₁ b₂ κ) =
      fun κ ↦ D₁ * D₂ * κ ^ 6 +
        (D₁ * D₂ + D₁ * r₂ * coexV b₁ b₂ + D₂ * r₁ * coexU b₁ b₂) * κ ^ 4 +
        (D₁ * r₂ * coexV b₁ b₂ + D₂ * r₁ * coexU b₁ b₂ +
          r₁ * r₂ * coexU b₁ b₂ * coexV b₁ b₂ * (1 - b₁ * b₂) +
          χ * r₂ * b₂ * coexU b₁ b₂ * coexV b₁ b₂) * κ ^ 2 +
        r₁ * r₂ * coexU b₁ b₂ * coexV b₁ b₂ * (1 - b₁ * b₂) := by
    funext κ
    rw [coexCharCoeff₃_eq_poly_sq D₁ D₂ χ r₁ r₂ b₁ b₂ κ hb]
    ring
  rw [hfun]
  have hd6 := (hasDerivAt_pow 6 k).const_mul (D₁ * D₂)
  have hd4 := (hasDerivAt_pow 4 k).const_mul
    (D₁ * D₂ + D₁ * r₂ * coexV b₁ b₂ + D₂ * r₁ * coexU b₁ b₂)
  have hd2 := (hasDerivAt_pow 2 k).const_mul
    (D₁ * r₂ * coexV b₁ b₂ + D₂ * r₁ * coexU b₁ b₂ +
      r₁ * r₂ * coexU b₁ b₂ * coexV b₁ b₂ * (1 - b₁ * b₂) +
      χ * r₂ * b₂ * coexU b₁ b₂ * coexV b₁ b₂)
  exact (((hd6.add hd4).add hd2).add_const _).congr_deriv (by ring)

/-- **Coexistence instability witness (`(7/10, 7/10) ∈ δ₂`)**: for `D₁ = D₂ = 1`, `r₁ = r₂ = 1/10`,
`χ = -10`, `k = 1/5`, and `b₁ = b₂ = 7/10`, we have `coexCharCoeff₃ < 0`, so `charMatrix` is not
Hurwitz stable and admits a strictly positive real eigenvalue with an unstable cosine mode. -/
theorem coexistence_delta2_witness :
    coexCharCoeff₃ 1 1 (-10) (1 / 10) (1 / 10) (7 / 10) (7 / 10) (1 / 5) < 0 ∧
    ¬ (charMatrix 1 1 (-10) (1 / 10) (1 / 10) (7 / 10) (7 / 10)
        (coexU (7 / 10) (7 / 10)) (coexV (7 / 10) (7 / 10)) (1 / 5)).IsHurwitzStable ∧
    (∃ μ : ℝ, 0 < μ ∧
      aeval (μ : ℂ) (charMatrix 1 1 (-10) (1 / 10) (1 / 10) (7 / 10) (7 / 10)
        (coexU (7 / 10) (7 / 10)) (coexV (7 / 10) (7 / 10)) (1 / 5)).charpoly = 0) := by
  have ha3 : coexCharCoeff₃ 1 1 (-10) (1 / 10) (1 / 10) (7 / 10) (7 / 10) (1 / 5) < 0 := by
    rw [coexCharCoeff₃_eq 1 1 (-10) (1 / 10) (1 / 10) (7 / 10) (7 / 10) (1 / 5) (by norm_num)]
    norm_num [coexU_def, coexV_def]
  obtain ⟨μ, hμ_pos, hμ_char, _, hnot⟩ :=
    exists_pos_eigenvalue_coexistence_of_coeff₃_neg (by norm_num) ha3
  exact ⟨ha3, hnot, μ, hμ_pos, hμ_char⟩

/-- **Coexistence stability witness (`(1/2, 1/2) ∈ δ₁`)**: for `D₁ = D₂ = 1`, `r₁ = r₂ = 1/10`,
`χ = -10`, `k = 1/5`, and `b₁ = b₂ = 1/2`, all Routh–Hurwitz criteria hold and `charMatrix` is
Hurwitz stable. -/
theorem coexistence_delta1_witness :
    0 < coexCharCoeff₃ 1 1 (-10) (1 / 10) (1 / 10) (1 / 2) (1 / 2) (1 / 5) ∧
    (charMatrix 1 1 (-10) (1 / 10) (1 / 10) (1 / 2) (1 / 2)
      (coexU (1 / 2) (1 / 2)) (coexV (1 / 2) (1 / 2)) (1 / 5)).IsHurwitzStable := by
  have ha3 : 0 < coexCharCoeff₃ 1 1 (-10) (1 / 10) (1 / 10) (1 / 2) (1 / 2) (1 / 5) := by
    rw [coexCharCoeff₃_eq 1 1 (-10) (1 / 10) (1 / 10) (1 / 2) (1 / 2) (1 / 5) (by norm_num)]
    norm_num [coexU_def, coexV_def]
  refine ⟨ha3, ?_⟩
  rw [isHurwitzStable_charMatrix_coexistence_iff_of_weak_of_nonpos (1 / 5)
    one_pos one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)]
  exact ha3

/-! ### 3. Unconditional Linear Stability of the Extinction Steady States -/

/-- Explicit factorization of the characteristic polynomial of `charMatrix` at `(1, 0, 0)`:
its roots are `-1 - k ^ 2`, `-D₁ * k ^ 2 - r₁`, and `-D₂ * k ^ 2 - r₂ * (b₂ - 1)`,
independently of `χ`. -/
theorem charpoly_charMatrix_one_zero (D₁ D₂ χ r₁ r₂ b₁ b₂ k : ℝ) :
    (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ 1 0 k).charpoly =
      (X - C (-1 - k ^ 2)) * (X - C (-D₁ * k ^ 2 - r₁)) *
        (X - C (-D₂ * k ^ 2 - r₂ * (b₂ - 1))) := by
  rw [Matrix.charpoly_fin_three, Matrix.trace_fin_three, Matrix.principalMinorSum_two_fin_three,
    Matrix.det_fin_three]
  simp only [charMatrix_zero_zero, charMatrix_zero_one, charMatrix_zero_two,
    charMatrix_one_zero, charMatrix_one_one, charMatrix_one_two,
    charMatrix_two_zero, charMatrix_two_one, charMatrix_two_two,
    mul_one, mul_zero, zero_mul, sub_zero, add_zero,
    map_add, map_sub, map_mul, map_neg, map_one, map_pow, map_ofNat]
  ring

/-- Eigenvalues of `charMatrix` at `(1, 0, 0)` are precisely `-1 - k ^ 2`, `-D₁ * k ^ 2 - r₁`, and
`-D₂ * k ^ 2 - r₂ * (b₂ - 1)`. -/
theorem aeval_charpoly_charMatrix_one_zero_iff (D₁ D₂ χ r₁ r₂ b₁ b₂ k : ℝ) (z : ℂ) :
    aeval z (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ 1 0 k).charpoly = 0 ↔
      z = ((-1 - k ^ 2 : ℝ) : ℂ) ∨ z = ((-D₁ * k ^ 2 - r₁ : ℝ) : ℂ) ∨
        z = ((-D₂ * k ^ 2 - r₂ * (b₂ - 1) : ℝ) : ℂ) := by
  rw [charpoly_charMatrix_one_zero]
  simp only [map_mul, map_sub, aeval_X, aeval_C, mul_eq_zero, sub_eq_zero,
    Complex.coe_algebraMap, or_assoc]
  norm_cast

/-- For `0 ≤ D₁` and `0 < r₁`, the extinction steady state `(1, 0, 0)` is Hurwitz stable
at wavenumber `k` if and only if `0 < D₂ * k ^ 2 + r₂ * (b₂ - 1)`. -/
theorem isHurwitzStable_charMatrix_one_zero_iff {D₁ r₁ : ℝ} (D₂ χ r₂ b₁ b₂ k : ℝ)
    (hD₁ : 0 ≤ D₁) (hr₁ : 0 < r₁) :
    (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ 1 0 k).IsHurwitzStable ↔
      0 < D₂ * k ^ 2 + r₂ * (b₂ - 1) := by
  rw [Matrix.isHurwitzStable_iff]
  simp_rw [aeval_charpoly_charMatrix_one_zero_iff]
  constructor
  · intro hall
    have h3 := hall ((-D₂ * k ^ 2 - r₂ * (b₂ - 1) : ℝ) : ℂ) (Or.inr (Or.inr rfl))
    rw [Complex.ofReal_re] at h3
    linarith
  · intro hpos z hz
    rcases hz with rfl | rfl | rfl <;> rw [Complex.ofReal_re]
    · have hk : 0 ≤ k ^ 2 := sq_nonneg k
      linarith
    · have hk : 0 ≤ D₁ * k ^ 2 := mul_nonneg hD₁ (sq_nonneg k)
      linarith
    · linarith

/-- **Unconditional linear stability of `(1, 0, 0)` when `1 < b₂`**: for `0 ≤ D₁, D₂`, `0 < r₁, r₂`,
`1 < b₂`, **arbitrary** chemotactic sensitivity `χ : ℝ`, and **arbitrary** wavenumber `k : ℝ`, the
extinction steady state `(1, 0, 0)` remains Hurwitz stable. -/
theorem isHurwitzStable_charMatrix_one_zero_of_gt_one {D₁ D₂ r₁ r₂ b₂ : ℝ} (χ b₁ k : ℝ)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hb₂ : 1 < b₂) :
    (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ 1 0 k).IsHurwitzStable := by
  rw [isHurwitzStable_charMatrix_one_zero_iff D₂ χ r₂ b₁ b₂ k hD₁ hr₁]
  have h1 : 0 ≤ D₂ * k ^ 2 := mul_nonneg hD₂ (sq_nonneg k)
  have h2 : 0 < r₂ * (b₂ - 1) := mul_pos hr₂ (sub_pos.mpr hb₂)
  linarith

/-- Explicit factorization of the characteristic polynomial of `charMatrix` at `(0, 1, 1)`:
its roots are `-1 - k ^ 2`, `-D₁ * k ^ 2 - r₁ * (b₁ - 1)`, and `-D₂ * k ^ 2 - r₂`,
independently of `χ`. -/
theorem charpoly_charMatrix_zero_one (D₁ D₂ χ r₁ r₂ b₁ b₂ k : ℝ) :
    (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ 0 1 k).charpoly =
      (X - C (-1 - k ^ 2)) * (X - C (-D₁ * k ^ 2 - r₁ * (b₁ - 1))) *
        (X - C (-D₂ * k ^ 2 - r₂)) := by
  rw [Matrix.charpoly_fin_three, Matrix.trace_fin_three, Matrix.principalMinorSum_two_fin_three,
    Matrix.det_fin_three]
  simp only [charMatrix_zero_zero, charMatrix_zero_one, charMatrix_zero_two,
    charMatrix_one_zero, charMatrix_one_one, charMatrix_one_two,
    charMatrix_two_zero, charMatrix_two_one, charMatrix_two_two,
    mul_one, mul_zero, zero_mul, sub_zero, add_zero,
    map_add, map_sub, map_mul, map_neg, map_one, map_pow, map_ofNat]
  ring

/-- Eigenvalues of `charMatrix` at `(0, 1, 1)` are precisely `-1 - k ^ 2`,
`-D₁ * k ^ 2 - r₁ * (b₁ - 1)`, and `-D₂ * k ^ 2 - r₂`. -/
theorem aeval_charpoly_charMatrix_zero_one_iff (D₁ D₂ χ r₁ r₂ b₁ b₂ k : ℝ) (z : ℂ) :
    aeval z (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ 0 1 k).charpoly = 0 ↔
      z = ((-1 - k ^ 2 : ℝ) : ℂ) ∨ z = ((-D₁ * k ^ 2 - r₁ * (b₁ - 1) : ℝ) : ℂ) ∨
        z = ((-D₂ * k ^ 2 - r₂ : ℝ) : ℂ) := by
  rw [charpoly_charMatrix_zero_one]
  simp only [map_mul, map_sub, aeval_X, aeval_C, mul_eq_zero, sub_eq_zero,
    Complex.coe_algebraMap, or_assoc]
  norm_cast

/-- For `0 ≤ D₂` and `0 < r₂`, the extinction steady state `(0, 1, 1)` is Hurwitz stable
at wavenumber `k` if and only if `0 < D₁ * k ^ 2 + r₁ * (b₁ - 1)`. -/
theorem isHurwitzStable_charMatrix_zero_one_iff {D₂ r₂ : ℝ} (D₁ χ r₁ b₁ b₂ k : ℝ)
    (hD₂ : 0 ≤ D₂) (hr₂ : 0 < r₂) :
    (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ 0 1 k).IsHurwitzStable ↔
      0 < D₁ * k ^ 2 + r₁ * (b₁ - 1) := by
  rw [Matrix.isHurwitzStable_iff]
  simp_rw [aeval_charpoly_charMatrix_zero_one_iff]
  constructor
  · intro hall
    have h2 := hall ((-D₁ * k ^ 2 - r₁ * (b₁ - 1) : ℝ) : ℂ) (Or.inr (Or.inl rfl))
    rw [Complex.ofReal_re] at h2
    linarith
  · intro hpos z hz
    rcases hz with rfl | rfl | rfl <;> rw [Complex.ofReal_re]
    · have hk : 0 ≤ k ^ 2 := sq_nonneg k
      linarith
    · linarith
    · have hk : 0 ≤ D₂ * k ^ 2 := mul_nonneg hD₂ (sq_nonneg k)
      linarith

/-- **Unconditional linear stability of `(0, 1, 1)` when `1 < b₁`**: for `0 ≤ D₁, D₂`, `0 < r₁, r₂`,
`1 < b₁`, **arbitrary** chemotactic sensitivity `χ : ℝ`, and **arbitrary** wavenumber `k : ℝ`, the
extinction steady state `(0, 1, 1)` remains Hurwitz stable. -/
theorem isHurwitzStable_charMatrix_zero_one_of_gt_one {D₁ D₂ r₁ r₂ b₁ : ℝ} (χ b₂ k : ℝ)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hb₁ : 1 < b₁) :
    (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ 0 1 k).IsHurwitzStable := by
  rw [isHurwitzStable_charMatrix_zero_one_iff D₁ χ r₁ b₁ b₂ k hD₂ hr₂]
  have h1 : 0 ≤ D₁ * k ^ 2 := mul_nonneg hD₁ (sq_nonneg k)
  have h2 : 0 < r₁ * (b₁ - 1) := mul_pos hr₁ (sub_pos.mpr hb₁)
  linarith

/-! ### 4. Compiling Counterexamples for Printed Sign Discrepancies in Section 2 -/

/-- Printed characteristic matrix of Eq. `\eqref{Mrda}` with `-χ * u₀ * k ^ 2` in entry `(0, 2)`
(differing in sign from the true derivative `+χ * u₀ * k ^ 2` of `-χ (u c_x)_x` on `cos (k x)`). -/
def printedCharMatrix (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -D₁ * k ^ 2 + r₁ * (1 - 2 * u₀ - b₁ * v₀)
    | 0, 1 => -r₁ * b₁ * u₀
    | 0, 2 => -(χ * u₀ * k ^ 2)
    | 1, 0 => -r₂ * b₂ * v₀
    | 1, 1 => -D₂ * k ^ 2 + r₂ * (1 - 2 * v₀ - b₂ * u₀)
    | 1, 2 => 0
    | 2, 0 => 0
    | 2, 1 => 1
    | 2, 2 => -k ^ 2 - 1

/-- Definitional unfolding of `printedCharMatrix`. -/
theorem printedCharMatrix_def (D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k : ℝ) :
    printedCharMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ u₀ v₀ k =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => -D₁ * k ^ 2 + r₁ * (1 - 2 * u₀ - b₁ * v₀)
        | 0, 1 => -r₁ * b₁ * u₀
        | 0, 2 => -(χ * u₀ * k ^ 2)
        | 1, 0 => -r₂ * b₂ * v₀
        | 1, 1 => -D₂ * k ^ 2 + r₂ * (1 - 2 * v₀ - b₂ * u₀)
        | 1, 2 => 0
        | 2, 0 => 0
        | 2, 1 => 1
        | 2, 2 => -k ^ 2 - 1 :=
  rfl

/-- **Counterexample to the printed `-χ u^* k^2` entry in Eq. `\eqref{Mrda}`**: using
`printedCharMatrix` at coexistence forces `-det = a₃ > 0` for *every* chemorepulsion `χ ≤ 0`,
*every* weak-competition pair `0 < b₁, b₂ < 1`, and *every* wavenumber `k : ℝ`, making Turing
instability via `a₃ < 0` impossible under chemorepulsion. -/
theorem erratum_charMatrix_neg_chi_coeff₃_pos {D₁ D₂ χ r₁ r₂ b₁ b₂ : ℝ} (k : ℝ)
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hb₁₀ : 0 < b₁) (hb₁ : b₁ < 1) (hb₂₀ : 0 < b₂) (hb₂ : b₂ < 1) (hχ : χ ≤ 0) :
    0 < -(printedCharMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ (coexU b₁ b₂) (coexV b₁ b₂) k).det := by
  have hb : b₁ * b₂ ≠ 1 := ne_of_lt (by nlinarith)
  obtain ⟨hu, hv⟩ := coexU_coexV_pos_of_weak hb₁₀ hb₁ hb₂₀ hb₂
  have h1 : 1 - 2 * coexU b₁ b₂ - b₁ * coexV b₁ b₂ = -coexU b₁ b₂ := coex_identity_one hb
  have h2 : 1 - 2 * coexV b₁ b₂ - b₂ * coexU b₁ b₂ = -coexV b₁ b₂ := coex_identity_two hb
  have hdet :
      -(printedCharMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ (coexU b₁ b₂) (coexV b₁ b₂) k).det =
        (k ^ 2 + 1) *
          ((D₁ * k ^ 2 + r₁ * coexU b₁ b₂) * (D₂ * k ^ 2 + r₂ * coexV b₁ b₂) -
            r₁ * r₂ * b₁ * b₂ * coexU b₁ b₂ * coexV b₁ b₂) +
          (-χ) * r₂ * b₂ * coexU b₁ b₂ * coexV b₁ b₂ * k ^ 2 := by
    rw [Matrix.det_fin_three]
    simp only [printedCharMatrix, Matrix.of_apply]
    rw [h1, h2]
    ring
  rw [hdet]
  have hminor := coex_two_by_two_minor_pos_of_weak k hD₁.le hD₂.le hr₁ hr₂ hb₁₀ hb₁ hb₂₀ hb₂
  have hK : 0 < k ^ 2 + 1 := by positivity
  have hterm1 : 0 < (k ^ 2 + 1) * ((D₁ * k ^ 2 + r₁ * coexU b₁ b₂) *
    (D₂ * k ^ 2 + r₂ * coexV b₁ b₂) - r₁ * r₂ * b₁ * b₂ * coexU b₁ b₂ * coexV b₁ b₂) :=
    mul_pos hK hminor
  have hterm2 : 0 ≤ (-χ) * r₂ * b₂ * coexU b₁ b₂ * coexV b₁ b₂ * k ^ 2 := by
    have hnonneg : 0 ≤ -χ := neg_nonneg.mpr hχ
    positivity
  linarith

/-- Concrete witness separating `printedCharMatrix` (`a₃ > 0`) from the true linearization
`charMatrix` (`a₃ < 0`) at the paper's benchmark `D₁ = D₂ = 1`, `r₁ = r₂ = 1/10`, `χ = -10`,
`b₁ = b₂ = 7/10`, `k = 1/5`. -/
theorem erratum_charMatrix_neg_chi_witness :
    0 < -(printedCharMatrix 1 1 (-10) (1 / 10) (1 / 10) (7 / 10) (7 / 10)
      (coexU (7 / 10) (7 / 10)) (coexV (7 / 10) (7 / 10)) (1 / 5)).det ∧
    coexCharCoeff₃ 1 1 (-10) (1 / 10) (1 / 10) (7 / 10) (7 / 10) (1 / 5) < 0 :=
  ⟨erratum_charMatrix_neg_chi_coeff₃_pos (1 / 5) one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
   coexistence_delta2_witness.1⟩

/-- Printed second-species operator from line 112 of Eq. `\eqref{twospecieschem}` with negated
reaction sign `-r₂ * v * (1 - v - b₂ * u)`: `chemotaxisSpatial₂ D₂ (-r₂) b₂`. -/
def printedNegR₂Op (D₂ r₂ b₂ : ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  chemotaxisSpatial₂ D₂ (-r₂) b₂ u v x

/-- Definitional unfolding of `printedNegR₂Op`. -/
theorem printedNegR₂Op_def (D₂ r₂ b₂ : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    printedNegR₂Op D₂ r₂ b₂ u v x = chemotaxisSpatial₂ D₂ (-r₂) b₂ u v x :=
  rfl

/-- **Counterexample to the printed `-r₂ v (1 - v - b₂ u)` sign in Eq. `\eqref{twospecieschem}`**:
the directional linearization of `(chemotaxisSpatial₁, printedNegR₂Op, chemotaxisSpatial₃)` around
the extinction steady state `(0, 1, 1)` at homogeneous mode `k = 0` equals
`charMatrix D₁ D₂ χ r₁ (-r₂) b₁ b₂ 0 1 0`, which has positive eigenvalue `+r₂ > 0` and is not
Hurwitz stable for *every* `0 < r₂` (even when `1 < b₁`), whereas the true system `(0, 1, 1)` is
Hurwitz stable for `1 < b₁`. -/
theorem erratum_twospecieschem_neg_r2_unstable {D₁ D₂ χ r₁ r₂ b₁ b₂ : ℝ}
    (hr₂ : 0 < r₂) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hr₁ : 0 < r₁) (hb₁ : 1 < b₁) :
    (∀ x (du dv : ℝ → ℝ), ContDiff ℝ 2 dv →
      HasDerivAt (fun eps ↦ printedNegR₂Op D₂ r₂ b₂
        (fun y ↦ 0 + eps * du y) (fun y ↦ 1 + eps * dv y) x)
        (linearizedSpatialOp D₁ D₂ χ r₁ (-r₂) b₁ b₂ 0 1 du dv (fun _ ↦ 0) x 1) 0) ∧
    aeval (r₂ : ℂ) (charMatrix D₁ D₂ χ r₁ (-r₂) b₁ b₂ 0 1 0).charpoly = 0 ∧
    ¬ (charMatrix D₁ D₂ χ r₁ (-r₂) b₁ b₂ 0 1 0).IsHurwitzStable ∧
    (charMatrix D₁ D₂ χ r₁ r₂ b₁ b₂ 0 1 0).IsHurwitzStable := by
  refine ⟨fun x du dv hdv ↦ ?_, ?_, ?_, ?_⟩
  · simpa [printedNegR₂Op_def] using
      hasDerivAt_chemotaxisSpatial₂_perturbation D₂ (-r₂) b₂ 0 1 du hdv (x := x)
  · rw [aeval_charpoly_charMatrix_zero_one_iff]
    right; right
    simp
  · intro hstab
    have hre := (Matrix.isHurwitzStable_iff.mp hstab) (r₂ : ℂ) (by
      rw [aeval_charpoly_charMatrix_zero_one_iff]
      right; right
      simp)
    rw [Complex.ofReal_re] at hre
    linarith
  · exact isHurwitzStable_charMatrix_zero_one_of_gt_one χ b₂ 0 hD₁ hD₂ hr₁ hr₂ hb₁

end Papers.arxiv_2411_00724
