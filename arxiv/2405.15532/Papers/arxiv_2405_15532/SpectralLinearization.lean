module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Moulay Rchid Sidi Ammi,
   Matthias Ehrhardt, Ahmed Bachir, "Dynamical Analysis of a Cocaine-Heroin Epidemiological
   Model with Spatial Distributions", arXiv:2405.15532 (v1), https://arxiv.org/abs/2405.15532,
   DOI: https://doi.org/10.1186/s13662-025-03924-w. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15532.Trajectory
public import PaperLib.Analysis.PDE.NeumannEvolution.Spectral
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Spectral Linearization, Characteristic Equations, and Endemic Lyapunov Matrix

This module formalizes Section 5 (`\label{S5}`, Equations `(5.1)`–`(5.3)`) of `arXiv:2405.15532v1`
under standard Lean axioms:

1. **Fourier-Neumann mode matrices and characteristic polynomials**:
   the `3 × 3` and `4 × 4` Neumann mode matrices `schrModeMatrix` and `schrFullModeMatrix`,
   characteristic equations `(5.1)`, `(5.2)`, and `(5.3)` over `ℝ` and `ℂ`, and block-triangular
   determinant factorizations decoupling the recovered compartment `R`.
2. **Uniform Hurwitz spectral gaps and mode instability**:
   uniform complex real-part bounds across all non-negative Neumann eigenvalues `λ ≥ 0`
   (instantiated on the orthonormal Neumann eigenbasis of any smooth bounded planar domain `𝒰`)
   at `E_f` when `R₀ < 1` and at `E*` when `R₀ > 1`, together with existence of a strictly positive
   real eigenvalue of the `λ₁ = 0` homogeneous mode at `E_f` when `R₀ > 1`.
3. **Bartels-Stewart symmetric positive-definite Lyapunov quadratic form**:
   the explicit `2 × 2` SPD matrix `(P₁₁, P₁₂; P₁₂, P₂₂)` for the `(S - S*, C - C*)` subsystem at
   `E*`, its coercivity and upper bounds when `R₀ > 1`, and its exact linear and nonlinear reaction
   dissipation identities.

## Main declarations

- `Papers.arxiv_2405_15532.schrModeMatrix`, `schrFullModeMatrix`, `det_sub_schrModeMatrix`,
  `charpoly_schrModeMatrix_eval`: reduced `3 × 3` and full `4 × 4` Neumann mode matrices and
  characteristic determinant `(5.1)`.
- `Papers.arxiv_2405_15532.det_sub_schrModeMatrix_drugFree`,
  `re_le_neg_of_det_sub_schrModeMatrix_drugFree_eq_zero`, `exists_spectralGap_drugFree_of_lt_one`,
  `exists_pos_eigenvalue_drugFree_of_one_lt`: Equation `(5.2)` and spectral stability/instability
  of `E_f`.
- `Papers.arxiv_2405_15532.endemicAlpha1`, `endemicAlpha2`, `det_sub_schrModeMatrix_endemic`,
  `exists_spectralGap_endemic_of_one_lt`, `exists_neumannEigenbasis_schrSpectralGap`:
  Equation `(5.3)`, Routh-Hurwitz positivity, and uniform spectral gap at `E*`.
- `Papers.arxiv_2405_15532.endemicLyapunovP11`, `endemicLyapunovP12`, `endemicLyapunovP22`,
  `exists_endemicLyapunov_bounds`, `endemicLyapunov_linear_identity`,
  `endemicLyapunov_nonlinear_identity`: explicit `2 × 2` SPD Bartels-Stewart Lyapunov matrix and
  exact linear/nonlinear reaction identities at `E*`.

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`):
  Section 5 (`\label{S5}`, `\label{E5.1}`–`\label{E5.3}`, Theorem 3 spectral analysis).
-/

public section

namespace Papers.arxiv_2405_15532

open MeasureTheory TopologicalSpace Matrix Polynomial TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace

/-! ### Spectral Mode Matrices and Characteristic Equations `(5.1)`–`(5.3)` -/

/-- Reduced `3 × 3` Neumann mode matrix `𝒩(λ) = -(d λ) I₃ + 𝒥(y)` for the `(S, C, H)` subsystem. -/
def schrModeMatrix (r : EpidemicRates) (lam : ℝ) (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  -(r.d * lam) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + schrReducedJacobian r y

theorem schrModeMatrix_def (r : EpidemicRates) (lam : ℝ) (y : Fin 3 → ℝ) :
    schrModeMatrix r lam y =
      -(r.d * lam) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + schrReducedJacobian r y := by rfl

/-- Full `4 × 4` Neumann mode matrix `-(d λ) I₄ + J(y)` including the decoupled `R` compartment. -/
def schrFullModeMatrix (r : EpidemicRates) (lam : ℝ) (y : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  -(r.d * lam) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + schrJacobian r y

theorem schrFullModeMatrix_def (r : EpidemicRates) (lam : ℝ) (y : Fin 4 → ℝ) :
    schrFullModeMatrix r lam y =
      -(r.d * lam) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + schrJacobian r y := by rfl

/-- Exact real characteristic determinant `det(X I₃ - 𝒩(λ))` of `schrModeMatrix` at state `y`. -/
theorem det_sub_schrModeMatrix (r : EpidemicRates) (lam X : ℝ) (y : Fin 3 → ℝ) :
    Matrix.det (X • (1 : Matrix (Fin 3) (Fin 3) ℝ) - schrModeMatrix r lam y) =
      (X + r.d * lam + r.η₃ + r.γ₂) *
        ((X + r.d * lam + r.η₁ + r.β * y 1) *
          (X + r.d * lam + (r.η₂ + r.σ + r.γ₁) - r.β * y 0) +
          r.β ^ 2 * y 0 * y 1) := by
  rw [schrModeMatrix_def, schrReducedJacobian_def, Matrix.det_fin_three]
  simp
  ring

/-- Evaluation of the characteristic polynomial `Matrix.charpoly (schrModeMatrix r lam y)` at
`X : ℝ`. -/
theorem charpoly_schrModeMatrix_eval (r : EpidemicRates) (lam X : ℝ) (y : Fin 3 → ℝ) :
    (Matrix.charpoly (schrModeMatrix r lam y)).eval X =
      (X + r.d * lam + r.η₃ + r.γ₂) *
        ((X + r.d * lam + r.η₁ + r.β * y 1) *
          (X + r.d * lam + (r.η₂ + r.σ + r.γ₁) - r.β * y 0) +
          r.β ^ 2 * y 0 * y 1) := by
  rw [Matrix.eval_charpoly, ← det_sub_schrModeMatrix]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Exact complex characteristic determinant `det(X I₃ - 𝒩(λ))` of `schrModeMatrix` over `ℂ`. -/
theorem det_sub_schrModeMatrix_complex (r : EpidemicRates) (lam : ℝ) (X : ℂ) (y : Fin 3 → ℝ) :
    Matrix.det
        (X • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          (schrModeMatrix r lam y).map (algebraMap ℝ ℂ)) =
      (X + (r.d * lam : ℝ) + r.η₃ + r.γ₂) *
        ((X + (r.d * lam : ℝ) + r.η₁ + r.β * y 1) *
          (X + (r.d * lam : ℝ) + (r.η₂ + r.σ + r.γ₁) - r.β * y 0) +
          (r.β : ℂ) ^ 2 * y 0 * y 1) := by
  rw [schrModeMatrix_def, schrReducedJacobian_def, Matrix.det_fin_three]
  simp
  ring

/-- Block-triangular determinant factorization relating `schrFullModeMatrix` and `schrModeMatrix`
over `ℝ`. -/
theorem det_sub_schrFullModeMatrix (r : EpidemicRates) (lam X : ℝ) (y : Fin 4 → ℝ) :
    Matrix.det (X • (1 : Matrix (Fin 4) (Fin 4) ℝ) - schrFullModeMatrix r lam y) =
      (X + r.d * lam + r.η₄) *
        Matrix.det
          (X • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
            schrModeMatrix r lam (fun i ↦ y (Fin.castSucc i))) := by
  rw [Matrix.det_succ_column _ 3, Fin.sum_univ_four]
  have h0 :
      (X • (1 : Matrix (Fin 4) (Fin 4) ℝ) - schrFullModeMatrix r lam y) 0 3 = 0 := by
    simp [schrFullModeMatrix_def, schrJacobian_def]
  have h1 :
      (X • (1 : Matrix (Fin 4) (Fin 4) ℝ) - schrFullModeMatrix r lam y) 1 3 = 0 := by
    simp [schrFullModeMatrix_def, schrJacobian_def]
  have h2 :
      (X • (1 : Matrix (Fin 4) (Fin 4) ℝ) - schrFullModeMatrix r lam y) 2 3 = 0 := by
    simp [schrFullModeMatrix_def, schrJacobian_def]
  rw [h0, h1, h2]
  simp only [mul_zero, zero_mul, zero_add]
  have h33 :
      (X • (1 : Matrix (Fin 4) (Fin 4) ℝ) - schrFullModeMatrix r lam y) 3 3 =
        X + r.d * lam + r.η₄ := by
    simp [schrFullModeMatrix_def, schrJacobian_def]
    ring
  have hsuccAbove : Fin.succAbove (3 : Fin 4) = Fin.castSucc := by
    ext i; fin_cases i <;> rfl
  have hsub :
      (X • (1 : Matrix (Fin 4) (Fin 4) ℝ) - schrFullModeMatrix r lam y).submatrix
          Fin.castSucc Fin.castSucc =
        X • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
          schrModeMatrix r lam (fun i ↦ y (Fin.castSucc i)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [schrFullModeMatrix_def, schrModeMatrix_def, schrJacobian_def, schrReducedJacobian_def]
  have hsign : ((-1 : ℝ) ^ ((3 : Fin 4).val + (3 : Fin 4).val)) = 1 := by norm_num
  rw [h33, hsign, one_mul, hsuccAbove, hsub]

/-- Block-triangular determinant factorization relating `schrFullModeMatrix` and `schrModeMatrix`
over `ℂ`. -/
theorem det_sub_schrFullModeMatrix_complex (r : EpidemicRates) (lam : ℝ) (X : ℂ)
    (y : Fin 4 → ℝ) :
    Matrix.det
        (X • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
          (schrFullModeMatrix r lam y).map (algebraMap ℝ ℂ)) =
      (X + (r.d * lam : ℝ) + r.η₄) *
        Matrix.det
          (X • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
            (schrModeMatrix r lam (fun i ↦ y (Fin.castSucc i))).map (algebraMap ℝ ℂ)) := by
  rw [Matrix.det_succ_column _ 3, Fin.sum_univ_four]
  have h0 :
      (X • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (schrFullModeMatrix r lam y).map (algebraMap ℝ ℂ)) 0 3 = 0 := by
    simp [schrFullModeMatrix_def, schrJacobian_def]
  have h1 :
      (X • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (schrFullModeMatrix r lam y).map (algebraMap ℝ ℂ)) 1 3 = 0 := by
    simp [schrFullModeMatrix_def, schrJacobian_def]
  have h2 :
      (X • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (schrFullModeMatrix r lam y).map (algebraMap ℝ ℂ)) 2 3 = 0 := by
    simp [schrFullModeMatrix_def, schrJacobian_def]
  rw [h0, h1, h2]
  simp only [mul_zero, zero_mul, zero_add]
  have h33 :
      (X • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (schrFullModeMatrix r lam y).map (algebraMap ℝ ℂ)) 3 3 =
        X + (r.d * lam : ℝ) + r.η₄ := by
    simp [schrFullModeMatrix_def, schrJacobian_def]
    ring
  have hsuccAbove : Fin.succAbove (3 : Fin 4) = Fin.castSucc := by
    ext i; fin_cases i <;> rfl
  have hsub :
      (X • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (schrFullModeMatrix r lam y).map (algebraMap ℝ ℂ)).submatrix
          Fin.castSucc Fin.castSucc =
        X • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          (schrModeMatrix r lam (fun i ↦ y (Fin.castSucc i))).map (algebraMap ℝ ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [schrFullModeMatrix_def, schrModeMatrix_def, schrJacobian_def, schrReducedJacobian_def]
  have hsign : ((-1 : ℂ) ^ ((3 : Fin 4).val + (3 : Fin 4).val)) = 1 := by norm_num
  rw [h33, hsign, one_mul, hsuccAbove, hsub]

private lemma drugFree_rate_sub_eq (r : EpidemicRates) :
    (r.η₂ + r.σ + r.γ₁) - r.β * (r.Λ / r.η₁) =
      (r.η₂ + r.σ + r.γ₁) * (1 - basicReproductionNumber r) := by
  rw [basicReproductionNumber_def]
  have hη₁ : r.η₁ ≠ 0 := r.η₁_pos.ne'
  have ha : r.η₂ + r.σ + r.γ₁ ≠ 0 := by linarith [r.η₂_pos, r.σ_pos, r.γ₁_pos]
  field_simp

/-- Real characteristic determinant of `schrModeMatrix` evaluated at the drug-free equilibrium
`E_f`. -/
theorem det_sub_schrModeMatrix_drugFree (r : EpidemicRates) (lam X : ℝ) :
    Matrix.det
        (X • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
          schrModeMatrix r lam (fun i ↦ drugFreeEquilibrium r (Fin.castSucc i))) =
      (X + r.d * lam + r.η₃ + r.γ₂) * (X + r.d * lam + r.η₁) *
        (X + r.d * lam + (r.η₂ + r.σ + r.γ₁) * (1 - basicReproductionNumber r)) := by
  rw [det_sub_schrModeMatrix]
  simp only [Fin.castSucc_zero, Fin.castSucc_one, drugFreeEquilibrium_zero,
    drugFreeEquilibrium_one, mul_zero, add_zero]
  have h := drugFree_rate_sub_eq r
  linarith [congr_arg (fun t ↦ (X + r.d * lam + r.η₃ + r.γ₂) * (X + r.d * lam + r.η₁) * t) h]

/-- Complex characteristic determinant of `schrModeMatrix` evaluated at the drug-free equilibrium
`E_f`. -/
theorem det_sub_schrModeMatrix_drugFree_complex (r : EpidemicRates) (lam : ℝ) (X : ℂ) :
    Matrix.det
        (X • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          (schrModeMatrix r lam (fun i ↦ drugFreeEquilibrium r (Fin.castSucc i))).map
            (algebraMap ℝ ℂ)) =
      (X + (r.d * lam : ℝ) + r.η₃ + r.γ₂) * (X + (r.d * lam : ℝ) + r.η₁) *
        (X + (r.d * lam : ℝ) +
          ((r.η₂ + r.σ + r.γ₁) * (1 - basicReproductionNumber r) : ℝ)) := by
  rw [det_sub_schrModeMatrix_complex]
  simp only [Fin.castSucc_zero, Fin.castSucc_one, drugFreeEquilibrium_zero,
    drugFreeEquilibrium_one, Complex.ofReal_zero, mul_zero, add_zero]
  have h :
      ((r.η₂ : ℂ) + r.σ + r.γ₁) - r.β * ↑(r.Λ / r.η₁) =
        ↑((r.η₂ + r.σ + r.γ₁) * (1 - basicReproductionNumber r)) := by
    exact_mod_cast drugFree_rate_sub_eq r
  calc
    (X + (r.d * lam : ℝ) + r.η₃ + r.γ₂) *
        ((X + (r.d * lam : ℝ) + r.η₁) *
          (X + (r.d * lam : ℝ) + (r.η₂ + r.σ + r.γ₁) - r.β * ↑(r.Λ / r.η₁))) =
      (X + (r.d * lam : ℝ) + r.η₃ + r.γ₂) * (X + (r.d * lam : ℝ) + r.η₁) *
        (X + (r.d * lam : ℝ) + (((r.η₂ : ℂ) + r.σ + r.γ₁) - r.β * ↑(r.Λ / r.η₁))) := by ring
    _ = (X + (r.d * lam : ℝ) + r.η₃ + r.γ₂) * (X + (r.d * lam : ℝ) + r.η₁) *
        (X + (r.d * lam : ℝ) +
          ((r.η₂ + r.σ + r.γ₁) * (1 - basicReproductionNumber r) : ℝ)) := by rw [h]

/-- Explicit spectral bound at `E_f` for `schrModeMatrix` when `R₀ < 1`: every complex root `z` for
any `lam ≥ 0` satisfies
`z.re ≤ -min r.η₁ (min (r.η₃ + r.γ₂) ((r.η₂ + r.σ + r.γ₁) * (1 - R₀))) < 0`. -/
theorem re_le_neg_of_det_sub_schrModeMatrix_drugFree_eq_zero (r : EpidemicRates)
    (hR0 : basicReproductionNumber r < 1) :
    let ν₀ :=
      min r.η₁ (min (r.η₃ + r.γ₂) ((r.η₂ + r.σ + r.γ₁) * (1 - basicReproductionNumber r)))
    0 < ν₀ ∧
      ∀ lam : ℝ, 0 ≤ lam → ∀ z : ℂ,
        Matrix.det
            (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
              (schrModeMatrix r lam (fun i ↦ drugFreeEquilibrium r (Fin.castSucc i))).map
                (algebraMap ℝ ℂ)) = 0 →
          z.re ≤ -ν₀ := by
  intro ν₀
  have ha : 0 < r.η₂ + r.σ + r.γ₁ := by linarith [r.η₂_pos, r.σ_pos, r.γ₁_pos]
  have h1R : 0 < 1 - basicReproductionNumber r := sub_pos.mpr hR0
  have h32 : 0 < r.η₃ + r.γ₂ := by linarith [r.η₃_pos, r.γ₂_pos]
  have hν₀ : 0 < ν₀ := lt_min r.η₁_pos (lt_min h32 (mul_pos ha h1R))
  refine ⟨hν₀, fun lam hlam z hdet ↦ ?_⟩
  have hdlam : 0 ≤ r.d * lam := mul_nonneg r.d_pos.le hlam
  rw [det_sub_schrModeMatrix_drugFree_complex] at hdet
  have hle1 : ν₀ ≤ r.η₁ := min_le_left _ _
  have hle2 : ν₀ ≤ r.η₃ + r.γ₂ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hle3 : ν₀ ≤ (r.η₂ + r.σ + r.γ₁) * (1 - basicReproductionNumber r) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  rcases mul_eq_zero.mp hdet with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · have hre := congr_arg Complex.re h1
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith
    · have hre := congr_arg Complex.re h2
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith
  · have hre := congr_arg Complex.re h3
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith

/-- Uniform complex Hurwitz bound across all `lam ≥ 0` for both `schrModeMatrix` and
`schrFullModeMatrix` at `E_f` when `R₀ < 1`. -/
theorem exists_spectralGap_drugFree_of_lt_one (r : EpidemicRates)
    (hR0 : basicReproductionNumber r < 1) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧
      (∀ lam : ℝ, 0 ≤ lam → ∀ z : ℂ,
        Matrix.det
            (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
              (schrModeMatrix r lam (fun i ↦ drugFreeEquilibrium r (Fin.castSucc i))).map
                (algebraMap ℝ ℂ)) = 0 →
          z.re ≤ -ν₀) ∧
      (∀ lam : ℝ, 0 ≤ lam → ∀ z : ℂ,
        Matrix.det
            (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
              (schrFullModeMatrix r lam (drugFreeEquilibrium r)).map (algebraMap ℝ ℂ)) = 0 →
          z.re ≤ -ν₀) := by
  obtain ⟨hν, hmode⟩ := re_le_neg_of_det_sub_schrModeMatrix_drugFree_eq_zero r hR0
  set ν_red :=
    min r.η₁ (min (r.η₃ + r.γ₂) ((r.η₂ + r.σ + r.γ₁) * (1 - basicReproductionNumber r)))
  refine ⟨min r.η₄ ν_red, lt_min r.η₄_pos hν, ?_, ?_⟩
  · intro lam hlam z hz
    have h := hmode lam hlam z hz
    linarith [min_le_right r.η₄ ν_red]
  · intro lam hlam z hz
    rw [det_sub_schrFullModeMatrix_complex] at hz
    rcases mul_eq_zero.mp hz with h4 | hred
    · have hdlam : 0 ≤ r.d * lam := mul_nonneg r.d_pos.le hlam
      have hre := congr_arg Complex.re h4
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith [min_le_left r.η₄ ν_red]
    · have h := hmode lam hlam z hred
      linarith [min_le_right r.η₄ ν_red]

/-- Instability of `E_f` at the homogeneous Neumann mode `lam = 0` when `1 < R₀`:
`X₂ = (η₂ + σ + γ₁) (R₀ - 1) > 0` is a strictly positive real eigenvalue of both `schrModeMatrix`
and `schrFullModeMatrix`. -/
theorem exists_pos_eigenvalue_drugFree_of_one_lt (r : EpidemicRates)
    (hR0 : 1 < basicReproductionNumber r) :
    let X₂ := (r.η₂ + r.σ + r.γ₁) * (basicReproductionNumber r - 1)
    0 < X₂ ∧
      Matrix.det
          (X₂ • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
            schrModeMatrix r 0 (fun i ↦ drugFreeEquilibrium r (Fin.castSucc i))) = 0 ∧
      Matrix.det
          (X₂ • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
            schrFullModeMatrix r 0 (drugFreeEquilibrium r)) = 0 := by
  intro X₂
  have ha : 0 < r.η₂ + r.σ + r.γ₁ := by linarith [r.η₂_pos, r.σ_pos, r.γ₁_pos]
  have hX₂ : 0 < X₂ := mul_pos ha (sub_pos.mpr hR0)
  have hred :
      Matrix.det
          (X₂ • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
            schrModeMatrix r 0 (fun i ↦ drugFreeEquilibrium r (Fin.castSucc i))) = 0 := by
    rw [det_sub_schrModeMatrix_drugFree]
    dsimp only [X₂]
    ring
  refine ⟨hX₂, hred, ?_⟩
  rw [det_sub_schrFullModeMatrix, hred, mul_zero]

/-- Linear coefficient `α₁ = η₁ + (η₂ + σ + γ₁) + β (C* - S*)` of the endemic quadratic factor. -/
noncomputable def endemicAlpha1 (r : EpidemicRates) : ℝ :=
  r.η₁ + (r.η₂ + r.σ + r.γ₁) + r.β * (endemicEquilibrium r 1 - endemicEquilibrium r 0)

theorem endemicAlpha1_def (r : EpidemicRates) :
    endemicAlpha1 r =
      r.η₁ + (r.η₂ + r.σ + r.γ₁) + r.β * (endemicEquilibrium r 1 - endemicEquilibrium r 0) := by
  rfl

/-- Constant coefficient `α₂ = (η₁ + β C*) (η₂ + σ + γ₁) - η₁ β S*` of the endemic quadratic
factor. -/
noncomputable def endemicAlpha2 (r : EpidemicRates) : ℝ :=
  (r.η₁ + r.β * endemicEquilibrium r 1) * (r.η₂ + r.σ + r.γ₁) -
    r.η₁ * r.β * endemicEquilibrium r 0

theorem endemicAlpha2_def (r : EpidemicRates) :
    endemicAlpha2 r =
      (r.η₁ + r.β * endemicEquilibrium r 1) * (r.η₂ + r.σ + r.γ₁) -
        r.η₁ * r.β * endemicEquilibrium r 0 := by
  rfl

/-- Simplification `α₁ = η₁ + β C*` using `β S* = η₂ + σ + γ₁`. -/
theorem endemicAlpha1_eq (r : EpidemicRates) :
    endemicAlpha1 r = r.η₁ + r.β * endemicEquilibrium r 1 := by
  rw [endemicAlpha1_def]
  linarith [mul_endemicEquilibrium_zero r]

/-- Simplification `α₂ = β² S* C*` using `β S* = η₂ + σ + γ₁`. -/
theorem endemicAlpha2_eq (r : EpidemicRates) :
    endemicAlpha2 r = r.β ^ 2 * endemicEquilibrium r 0 * endemicEquilibrium r 1 := by
  rw [endemicAlpha2_def, ← mul_endemicEquilibrium_zero r]
  ring

/-- Positivity `α₁ > 0` when `1 < R₀`. -/
theorem endemicAlpha1_pos (r : EpidemicRates) (hR0 : 1 < basicReproductionNumber r) :
    0 < endemicAlpha1 r := by
  rw [endemicAlpha1_eq]
  have hC := (endemicEquilibrium_pos_iff r).mpr hR0 1
  have hη₁ := r.η₁_pos; have hβ := r.β_pos
  positivity

/-- Positivity `α₂ > 0` when `1 < R₀`. -/
theorem endemicAlpha2_pos (r : EpidemicRates) (hR0 : 1 < basicReproductionNumber r) :
    0 < endemicAlpha2 r := by
  rw [endemicAlpha2_eq]
  have hS := (endemicEquilibrium_pos_iff r).mpr hR0 0
  have hC := (endemicEquilibrium_pos_iff r).mpr hR0 1
  have hβ := r.β_pos
  positivity

/-- Real characteristic determinant of `schrModeMatrix` evaluated at the endemic equilibrium
`E*`. -/
theorem det_sub_schrModeMatrix_endemic (r : EpidemicRates) (lam X : ℝ) :
    Matrix.det
        (X • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
          schrModeMatrix r lam (fun i ↦ endemicEquilibrium r (Fin.castSucc i))) =
      (X + r.d * lam + r.η₃ + r.γ₂) *
        ((X + r.d * lam) ^ 2 + endemicAlpha1 r * (X + r.d * lam) + endemicAlpha2 r) := by
  rw [det_sub_schrModeMatrix, endemicAlpha1_eq, endemicAlpha2_eq]
  simp only [Fin.castSucc_zero, Fin.castSucc_one]
  have hS := mul_endemicEquilibrium_zero r
  have hfac :
      X + r.d * lam + (r.η₂ + r.σ + r.γ₁) - r.β * endemicEquilibrium r 0 = X + r.d * lam := by
    linarith
  rw [hfac]
  ring

/-- Complex characteristic determinant of `schrModeMatrix` evaluated at the endemic equilibrium
`E*`. -/
theorem det_sub_schrModeMatrix_endemic_complex (r : EpidemicRates) (lam : ℝ) (X : ℂ) :
    Matrix.det
        (X • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          (schrModeMatrix r lam (fun i ↦ endemicEquilibrium r (Fin.castSucc i))).map
            (algebraMap ℝ ℂ)) =
      (X + (r.d * lam : ℝ) + r.η₃ + r.γ₂) *
        ((X + (r.d * lam : ℝ)) ^ 2 +
          (endemicAlpha1 r : ℂ) * (X + (r.d * lam : ℝ)) + endemicAlpha2 r) := by
  rw [det_sub_schrModeMatrix_complex, endemicAlpha1_eq, endemicAlpha2_eq]
  simp only [Fin.castSucc_zero, Fin.castSucc_one, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_pow]
  have hS : (r.β : ℂ) * endemicEquilibrium r 0 = (r.η₂ : ℂ) + r.σ + r.γ₁ := by
    exact_mod_cast mul_endemicEquilibrium_zero r
  rw [hS]
  ring

private lemma hurwitz_quadratic_re_le {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {w : ℂ}
    (hw : w ^ 2 + (α₁ : ℂ) * w + α₂ = 0) :
    w.re ≤ -min (α₁ / 2) (α₂ / (2 * α₁)) := by
  by_cases him : w.im = 0
  · have hre := congr_arg Complex.re hw
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      him, mul_zero, sub_zero, Complex.zero_re] at hre
    by_contra hgt
    push Not at hgt
    by_cases hnonneg : 0 ≤ w.re
    · nlinarith
    · push Not at hnonneg
      have hmin : -(α₂ / (2 * α₁)) < w.re := by
        have hle : min (α₁ / 2) (α₂ / (2 * α₁)) ≤ α₂ / (2 * α₁) := min_le_right _ _
        linarith
      have hmul : -α₂ / 2 < α₁ * w.re := by
        have h1 : -(α₂ / (2 * α₁)) * α₁ < w.re * α₁ := mul_lt_mul_of_pos_right hmin hα₁
        have h2 : -(α₂ / (2 * α₁)) * α₁ = -α₂ / 2 := by
          field_simp [hα₁.ne']
        linarith
      nlinarith [sq_nonneg w.re]
  · have him_eq := congr_arg Complex.im hw
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.zero_im] at him_eq
    have hfac : (2 * w.re + α₁) * w.im = 0 := by linarith
    have h2 : 2 * w.re + α₁ = 0 := (mul_eq_zero.mp hfac).resolve_right him
    have hle : min (α₁ / 2) (α₂ / (2 * α₁)) ≤ α₁ / 2 := min_le_left _ _
    linarith

/-- Uniform complex Hurwitz bound across all `lam ≥ 0` for both `schrModeMatrix` and
`schrFullModeMatrix` at `E*` when `1 < R₀`. -/
theorem exists_spectralGap_endemic_of_one_lt (r : EpidemicRates)
    (hR0 : 1 < basicReproductionNumber r) :
    ∃ ν₁ : ℝ, 0 < ν₁ ∧
      (∀ lam : ℝ, 0 ≤ lam → ∀ z : ℂ,
        Matrix.det
            (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
              (schrModeMatrix r lam (fun i ↦ endemicEquilibrium r (Fin.castSucc i))).map
                (algebraMap ℝ ℂ)) = 0 →
          z.re ≤ -ν₁) ∧
      (∀ lam : ℝ, 0 ≤ lam → ∀ z : ℂ,
        Matrix.det
            (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
              (schrFullModeMatrix r lam (endemicEquilibrium r)).map (algebraMap ℝ ℂ)) = 0 →
          z.re ≤ -ν₁) := by
  have hα₁ := endemicAlpha1_pos r hR0
  have hα₂ := endemicAlpha2_pos r hR0
  have h32 : 0 < r.η₃ + r.γ₂ := by linarith [r.η₃_pos, r.γ₂_pos]
  set qGap := min (endemicAlpha1 r / 2) (endemicAlpha2 r / (2 * endemicAlpha1 r))
  have hqGap : 0 < qGap := lt_min (half_pos hα₁) (div_pos hα₂ (by positivity))
  set ν₁ := min r.η₄ (min (r.η₃ + r.γ₂) qGap)
  have hν₁ : 0 < ν₁ := lt_min r.η₄_pos (lt_min h32 hqGap)
  have hred : ∀ lam : ℝ, 0 ≤ lam → ∀ z : ℂ,
      Matrix.det
          (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
            (schrModeMatrix r lam (fun i ↦ endemicEquilibrium r (Fin.castSucc i))).map
              (algebraMap ℝ ℂ)) = 0 →
        z.re ≤ -ν₁ := by
    intro lam hlam z hz
    have hdlam : 0 ≤ r.d * lam := mul_nonneg r.d_pos.le hlam
    rw [det_sub_schrModeMatrix_endemic_complex] at hz
    rcases mul_eq_zero.mp hz with hlin | hquad
    · have hre := congr_arg Complex.re hlin
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      have hle : ν₁ ≤ r.η₃ + r.γ₂ := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    · have hw := hurwitz_quadratic_re_le hα₁ hα₂ hquad
      simp only [Complex.add_re, Complex.ofReal_re] at hw
      have hle : ν₁ ≤ qGap := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith
  refine ⟨ν₁, hν₁, hred, fun lam hlam z hz ↦ ?_⟩
  rw [det_sub_schrFullModeMatrix_complex] at hz
  rcases mul_eq_zero.mp hz with h4 | h3
  · have hdlam : 0 ≤ r.d * lam := mul_nonneg r.d_pos.le hlam
    have hre := congr_arg Complex.re h4
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [min_le_left r.η₄ (min (r.η₃ + r.γ₂) qGap)]
  · exact hred lam hlam z h3

/-- Countable orthonormal Neumann eigenbasis on any smooth bounded planar domain `𝒰` with uniform
Hurwitz spectral gap for `schrFullModeMatrix` at `E_f` (`R₀ < 1`) and `E*` (`R₀ > 1`). -/
theorem exists_neumannEigenbasis_schrSpectralGap
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))) (r : EpidemicRates) :
    ∃ (ι : Type) (_ : Countable ι)
      (b : HilbertBasis ι ℝ (SpatialL2 𝒰))
      (e : ι → W1p volume 𝒰 2) (μ : ι → ℝ),
      (∀ j, 0 ≤ μ j) ∧
      (∀ j, W1p.value (e j) = b j) ∧
      (∀ j (v : W1p volume 𝒰 2),
        ⟪W1p.gradient (e j), W1p.gradient v⟫_ℝ = μ j * ⟪W1p.value (e j), W1p.value v⟫_ℝ) ∧
      (basicReproductionNumber r < 1 →
        ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ j : ι, ∀ z : ℂ,
          Matrix.det
              (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
                (schrFullModeMatrix r (μ j) (drugFreeEquilibrium r)).map (algebraMap ℝ ℂ)) = 0 →
            z.re ≤ -ν₀) ∧
      (1 < basicReproductionNumber r →
        ∃ ν₁ : ℝ, 0 < ν₁ ∧ ∀ j : ι, ∀ z : ℂ,
          Matrix.det
              (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
                (schrFullModeMatrix r (μ j) (endemicEquilibrium r)).map (algebraMap ℝ ℂ)) = 0 →
            z.re ≤ -ν₁) := by
  obtain ⟨ι, hcount, b, e, μ, hμ, he_val, he_eig, _, _⟩ :=
    exists_neumannEigenbasis_of_isSmoothBoundedDomain (by decide : 1 ≤ 2) h𝒰
  refine ⟨ι, hcount, b, e, μ, hμ, he_val, he_eig, ?_, ?_⟩
  · intro hR0
    obtain ⟨ν₀, hν₀, _, hfull⟩ := exists_spectralGap_drugFree_of_lt_one r hR0
    exact ⟨ν₀, hν₀, fun j z hz ↦ hfull (μ j) (hμ j) z hz⟩
  · intro hR0
    obtain ⟨ν₁, hν₁, _, hfull⟩ := exists_spectralGap_endemic_of_one_lt r hR0
    exact ⟨ν₁, hν₁, fun j z hz ↦ hfull (μ j) (hμ j) z hz⟩

/-! ### Explicit `2 × 2` Bartels-Stewart SPD Lyapunov Matrix for `(S - S*, C - C*)` -/

/-- `(1, 1)` entry `P₁₁ = (β C*)² + β² S* C*` of the `2 × 2` Bartels-Stewart Lyapunov matrix at
`E*`. -/
noncomputable def endemicLyapunovP11 (r : EpidemicRates) : ℝ :=
  (r.β * endemicEquilibrium r 1) ^ 2 +
    r.β ^ 2 * endemicEquilibrium r 0 * endemicEquilibrium r 1

theorem endemicLyapunovP11_def (r : EpidemicRates) :
    endemicLyapunovP11 r =
      (r.β * endemicEquilibrium r 1) ^ 2 +
        r.β ^ 2 * endemicEquilibrium r 0 * endemicEquilibrium r 1 := by rfl

/-- Off-diagonal entry `P₁₂ = (η₁ + β C*) (β C*)` of the `2 × 2` Bartels-Stewart Lyapunov matrix at
`E*`. -/
noncomputable def endemicLyapunovP12 (r : EpidemicRates) : ℝ :=
  (r.η₁ + r.β * endemicEquilibrium r 1) * (r.β * endemicEquilibrium r 1)

theorem endemicLyapunovP12_def (r : EpidemicRates) :
    endemicLyapunovP12 r =
      (r.η₁ + r.β * endemicEquilibrium r 1) * (r.β * endemicEquilibrium r 1) := by rfl

/-- `(2, 2)` entry `P₂₂ = (η₁ + β C*)² + (β S*)² + β² S* C*` of the `2 × 2` Bartels-Stewart
Lyapunov matrix at `E*`. -/
noncomputable def endemicLyapunovP22 (r : EpidemicRates) : ℝ :=
  (r.η₁ + r.β * endemicEquilibrium r 1) ^ 2 + (r.β * endemicEquilibrium r 0) ^ 2 +
    r.β ^ 2 * endemicEquilibrium r 0 * endemicEquilibrium r 1

theorem endemicLyapunovP22_def (r : EpidemicRates) :
    endemicLyapunovP22 r =
      (r.η₁ + r.β * endemicEquilibrium r 1) ^ 2 + (r.β * endemicEquilibrium r 0) ^ 2 +
        r.β ^ 2 * endemicEquilibrium r 0 * endemicEquilibrium r 1 := by rfl

/-- Coercivity and upper bound of the quadratic form `P₁₁ u² + 2 P₁₂ u v + P₂₂ v²` when
`1 < R₀`. -/
theorem exists_endemicLyapunov_bounds (r : EpidemicRates)
    (hR0 : 1 < basicReproductionNumber r) :
    ∃ c_min c_max : ℝ, 0 < c_min ∧ 0 < c_max ∧
      ∀ u v : ℝ,
        c_min * (u ^ 2 + v ^ 2) ≤
          endemicLyapunovP11 r * u ^ 2 + 2 * endemicLyapunovP12 r * u * v +
            endemicLyapunovP22 r * v ^ 2 ∧
        endemicLyapunovP11 r * u ^ 2 + 2 * endemicLyapunovP12 r * u * v +
            endemicLyapunovP22 r * v ^ 2 ≤
          c_max * (u ^ 2 + v ^ 2) := by
  have hS := (endemicEquilibrium_pos_iff r).mpr hR0 0
  have hC := (endemicEquilibrium_pos_iff r).mpr hR0 1
  have hβ := r.β_pos
  have hη₁ := r.η₁_pos
  set δ := r.β ^ 2 * endemicEquilibrium r 0 * endemicEquilibrium r 1
  have hδ : 0 < δ := by positivity
  have hP11 : 0 < endemicLyapunovP11 r := by rw [endemicLyapunovP11_def]; positivity
  have hP12 : 0 < endemicLyapunovP12 r := by rw [endemicLyapunovP12_def]; positivity
  have hP22 : 0 < endemicLyapunovP22 r := by rw [endemicLyapunovP22_def]; positivity
  refine ⟨δ, endemicLyapunovP11 r + endemicLyapunovP12 r + endemicLyapunovP22 r,
    hδ, by linarith, fun u v ↦ ⟨?_, ?_⟩⟩
  · have hsos :
        endemicLyapunovP11 r * u ^ 2 + 2 * endemicLyapunovP12 r * u * v +
            endemicLyapunovP22 r * v ^ 2 - δ * (u ^ 2 + v ^ 2) =
          (r.β * endemicEquilibrium r 1 * u +
              (r.η₁ + r.β * endemicEquilibrium r 1) * v) ^ 2 +
            (r.β * endemicEquilibrium r 0 * v) ^ 2 := by
      rw [endemicLyapunovP11_def, endemicLyapunovP12_def, endemicLyapunovP22_def]
      dsimp only [δ]
      ring
    nlinarith [sq_nonneg (r.β * endemicEquilibrium r 1 * u +
      (r.η₁ + r.β * endemicEquilibrium r 1) * v),
      sq_nonneg (r.β * endemicEquilibrium r 0 * v)]
  · nlinarith [sq_nonneg (u - v), sq_nonneg u, sq_nonneg v]

/-- Exact linear Bartels-Stewart Lyapunov identity for the linearized `(S, C)` subsystem at `E*`:
`2 (P z) · (A z) = -2 τ δ (s̃² + c̃²)`. -/
theorem endemicLyapunov_linear_identity (r : EpidemicRates) (sTilde cTilde : ℝ) :
    let linS :=
      -(r.η₁ + r.β * endemicEquilibrium r 1) * sTilde -
        r.β * endemicEquilibrium r 0 * cTilde
    let linC := r.β * endemicEquilibrium r 1 * sTilde
    2 * (endemicLyapunovP11 r * sTilde + endemicLyapunovP12 r * cTilde) * linS +
        2 * (endemicLyapunovP12 r * sTilde + endemicLyapunovP22 r * cTilde) * linC =
      -2 * (r.η₁ + r.β * endemicEquilibrium r 1) *
        (r.β ^ 2 * endemicEquilibrium r 0 * endemicEquilibrium r 1) *
        (sTilde ^ 2 + cTilde ^ 2) := by
  intro linS linC
  dsimp only [linS, linC]
  rw [endemicLyapunovP11_def, endemicLyapunovP12_def, endemicLyapunovP22_def]
  ring

/-- Exact nonlinear Bartels-Stewart Lyapunov reaction identity for `(S - S*, C - C*)` along
`schrReaction`, separating the negative-definite quadratic dissipation from the cubic deviation
remainder. -/
theorem endemicLyapunov_nonlinear_identity (r : EpidemicRates) (y : Fin 4 → ℝ) :
    let sStar := endemicEquilibrium r 0
    let cStar := endemicEquilibrium r 1
    let sTilde := y 0 - sStar
    let cTilde := y 1 - cStar
    2 * (endemicLyapunovP11 r * sTilde + endemicLyapunovP12 r * cTilde) *
        schrReaction r y 0 +
      2 * (endemicLyapunovP12 r * sTilde + endemicLyapunovP22 r * cTilde) *
        schrReaction r y 1 =
      -2 * (r.η₁ + r.β * cStar) * (r.β ^ 2 * sStar * cStar) * (sTilde ^ 2 + cTilde ^ 2) +
        2 * r.β *
          ((endemicLyapunovP12 r - endemicLyapunovP11 r) * sTilde +
            (endemicLyapunovP22 r - endemicLyapunovP12 r) * cTilde) *
          sTilde * cTilde := by
  intro sStar cStar sTilde cTilde
  have hΛ := recruitment_eq_endemicEquilibrium r
  have hS := mul_endemicEquilibrium_zero r
  simp only [schrReaction_zero, schrReaction_one]
  dsimp only [sTilde, cTilde, sStar, cStar]
  rw [hΛ, ← hS, endemicLyapunovP11_def, endemicLyapunovP12_def, endemicLyapunovP22_def]
  ring

end Papers.arxiv_2405_15532
