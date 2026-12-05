module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Kaushik, "Cyclicity Analysis of the
   Ornstein-Uhlenbeck Process", arXiv:2409.12102v1, https://arxiv.org/abs/2409.12102. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2409_12102.IteratedIntegralsAndLead

/-!
# Stationary OU Probability Flux and Euler–Maruyama Discretization

This module formalizes the stationary Ornstein–Uhlenbeck probability flux, the Euler–Maruyama
discretization and empirical shoelace lead matrix, and the exact discrete stationary Lyapunov
equation with its lead-matrix discrepancy from Chapters 1 and 5 of Vivek Kaushik,
*Cyclicity Analysis of the Ornstein-Uhlenbeck Process* (`arXiv:2409.12102v1`).

## Main declarations

* `ouProbFlux`, `ouProbFlux_eq_neg_smul`, `ouProbFlux_eq_zero_iff_and_isSymm`: stationary
  Ornstein–Uhlenbeck probability flux factorization `J(x) = -p(x) (Q S⁻¹) x` and vanishing
  characterization `Q = 0 ↔ (B * S).IsSymm`.
* `ouEulerMaruyama`, `ouEmpiricalLeadMatrix`, `ouEmpiricalLeadMatrix_succ_succ`: Euler–Maruyama
  time-series recursion and empirical shoelace lead matrices.
* `discreteLyapunov_iff`, `discreteLyapunov_eq`, `discreteLeadLimit_eq`,
  `eulerMaruyama_leadMatrix_ne_continuous_counterexample`: equivalence between the discrete
  Euler–Maruyama stationary covariance equation and the `O(Δ)`-perturbed continuous Lyapunov
  equation, the discrete cross-covariance lead-matrix limit formula, and a concrete `2 × 2`
  Hurwitz counterexample showing that the fixed-step discrete ergodic lead limit differs from the
  continuous-time theoretical lead matrix.
-/

public section

namespace Papers.arxiv_2409_12102

open Matrix
open scoped Matrix

/-! ### 1. Stationary Ornstein–Uhlenbeck Probability Flux -/

/-- Stationary Ornstein–Uhlenbeck probability flux `J(x) = -p(x) • (B *ᵥ x) - D *ᵥ gradP(x)` for
drift matrix `B`, diffusion matrix `D`, density `p`, and density gradient `gradP`. -/
def ouProbFlux {N : ℕ} (B D : Matrix (Fin N) (Fin N) ℝ)
    (p : (Fin N → ℝ) → ℝ) (gradP : (Fin N → ℝ) → Fin N → ℝ)
    (x : Fin N → ℝ) : Fin N → ℝ :=
  -(p x) • (B *ᵥ x) - D *ᵥ gradP x

/-- Unfolding formula for `ouProbFlux`. -/
theorem ouProbFlux_def {N : ℕ} (B D : Matrix (Fin N) (Fin N) ℝ)
    (p : (Fin N → ℝ) → ℝ) (gradP : (Fin N → ℝ) → Fin N → ℝ) (x : Fin N → ℝ) :
    ouProbFlux B D p gradP x = -(p x) • (B *ᵥ x) - D *ᵥ gradP x := by rfl

/-- Under the Lyapunov equation `2 • D = B * S + S * Bᵀ`, lead matrix
`Q = (1 / 2) • (B * S - S * Bᵀ)`, invertible covariance `S`, and Gaussian score relation
`gradP x = -(p x) • (S⁻¹ *ᵥ x)`, the probability flux equals `-(p x) • ((Q * S⁻¹) *ᵥ x)`. -/
theorem ouProbFlux_eq_neg_smul {N : ℕ} {B D S Q : Matrix (Fin N) (Fin N) ℝ}
    {p : (Fin N → ℝ) → ℝ} {gradP : (Fin N → ℝ) → Fin N → ℝ} {x : Fin N → ℝ}
    (hS : IsUnit S) (hLyap : (2 : ℝ) • D = B * S + S * Bᵀ)
    (hQ : Q = (1 / 2 : ℝ) • (B * S - S * Bᵀ))
    (hgrad : gradP x = -(p x) • (S⁻¹ *ᵥ x)) :
    ouProbFlux B D p gradP x = -(p x) • ((Q * S⁻¹) *ᵥ x) := by
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  have hD : D = B * S - Q := by
    rw [hQ]; ext i j
    have hij := congrFun (congrFun hLyap i) j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul] at hij ⊢
    linarith
  have hDS : D * S⁻¹ - B = -(Q * S⁻¹) := by
    rw [hD, Matrix.sub_mul, Matrix.mul_assoc, hSS, Matrix.mul_one, sub_sub_cancel_left]
  rw [ouProbFlux, hgrad, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  ext i
  have hi := congrFun (congrArg (· *ᵥ x) hDS) i
  simp only [Matrix.sub_mulVec, Matrix.neg_mulVec, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul] at hi ⊢
  linear_combination p x * hi

/-- When `S` is symmetric and invertible, `2 • D = B * S + S * Bᵀ`,
`Q = (1 / 2) • (B * S - S * Bᵀ)`, `gradP x = -(p x) • (S⁻¹ *ᵥ x)`, and `p` is nowhere zero, the
probability flux vanishes identically iff `Q = 0`, and `Q = 0` iff `B * S` is symmetric. -/
theorem ouProbFlux_eq_zero_iff_and_isSymm {N : ℕ} {B D S Q : Matrix (Fin N) (Fin N) ℝ}
    {p : (Fin N → ℝ) → ℝ} {gradP : (Fin N → ℝ) → Fin N → ℝ}
    (hS_symm : S.IsSymm) (hS_unit : IsUnit S) (hLyap : (2 : ℝ) • D = B * S + S * Bᵀ)
    (hQ : Q = (1 / 2 : ℝ) • (B * S - S * Bᵀ))
    (hgrad : ∀ x, gradP x = -(p x) • (S⁻¹ *ᵥ x)) (hp : ∀ x, p x ≠ 0) :
    ((∀ x, ouProbFlux B D p gradP x = 0) ↔ Q = 0) ∧ (Q = 0 ↔ (B * S).IsSymm) := by
  have hinvS : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS_unit)
  constructor
  · constructor
    · intro hflux
      have hQS : Q * S⁻¹ = 0 := by
        ext i j
        have hx := hflux (Pi.single j 1)
        rw [ouProbFlux_eq_neg_smul hS_unit hLyap hQ (hgrad _), neg_smul, neg_eq_zero,
          smul_eq_zero] at hx
        simpa [Matrix.mulVec_single_one] using congrFun (hx.resolve_left (hp _)) i
      calc Q = Q * (S⁻¹ * S) := by rw [hinvS, Matrix.mul_one]
        _ = (Q * S⁻¹) * S := (Matrix.mul_assoc Q S⁻¹ S).symm
        _ = 0 := by rw [hQS, Matrix.zero_mul]
    · rintro rfl x
      rw [ouProbFlux_eq_neg_smul hS_unit hLyap hQ (hgrad x)]; simp
  · rw [hQ, Matrix.IsSymm]
    constructor
    · intro h0
      ext i j
      have htr_ji := congrFun (congrFun h0 i) j
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul] at htr_ji
      rw [Matrix.transpose_mul, hS_symm.eq]; linarith
    · intro hBS
      have hSB : S * Bᵀ = B * S := by rw [← hBS, Matrix.transpose_mul, hS_symm.eq]
      rw [hSB, sub_self, smul_zero]

/-! ### 2. Euler–Maruyama Discretization and Empirical Lead Matrix -/

section EulerMaruyama

variable {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (σ : Matrix (Fin N) (Fin M) ℝ)
  (Δ : ℝ) (x₀ : Fin N → ℝ) (ξ : ℕ → Fin M → ℝ)

/-- Euler–Maruyama recursion `x_{k+1} = x_k - Δ • (B *ᵥ x_k) + σ *ᵥ ξ_k` approximating an
`N`-dimensional Ornstein–Uhlenbeck realization with drift `B`, volatility `σ`, step size `Δ`,
initial state `x₀`, and Wiener increments `ξ`. -/
def ouEulerMaruyama : ℕ → Fin N → ℝ
  | 0 => x₀
  | k + 1 =>
    let xk := ouEulerMaruyama k
    xk - Δ • (B *ᵥ xk) + σ *ᵥ ξ k

@[simp, grind =]
theorem ouEulerMaruyama_zero : ouEulerMaruyama B σ Δ x₀ ξ 0 = x₀ := by
  simp [ouEulerMaruyama]

@[simp, grind =]
theorem ouEulerMaruyama_succ (k : ℕ) :
    ouEulerMaruyama B σ Δ x₀ ξ (k + 1) =
      ouEulerMaruyama B σ Δ x₀ ξ k - Δ • (B *ᵥ ouEulerMaruyama B σ Δ x₀ ξ k) + σ *ᵥ ξ k := by
  simp [ouEulerMaruyama]

/-- Empirical shoelace lead matrix `A(K, Δ)` of the first `K` Euler–Maruyama states
`{x_k}_{k=0}^{K-1}`. -/
noncomputable def ouEmpiricalLeadMatrix (K : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  discreteLeadMatrix (fun k : Fin K ↦ ouEulerMaruyama B σ Δ x₀ ξ k.1)

/-- Unfolding formula for `ouEmpiricalLeadMatrix` in terms of `discreteLeadMatrix`. -/
theorem ouEmpiricalLeadMatrix_def (K : ℕ) :
    ouEmpiricalLeadMatrix B σ Δ x₀ ξ K =
      discreteLeadMatrix (fun k : Fin K ↦ ouEulerMaruyama B σ Δ x₀ ξ k.1) := by rfl

@[simp, grind =]
theorem ouEmpiricalLeadMatrix_zero : ouEmpiricalLeadMatrix B σ Δ x₀ ξ 0 = 0 := by
  simp [ouEmpiricalLeadMatrix]

@[simp, grind =]
theorem ouEmpiricalLeadMatrix_one : ouEmpiricalLeadMatrix B σ Δ x₀ ξ 1 = 0 := by
  simp [ouEmpiricalLeadMatrix]

@[simp, grind =]
theorem ouEmpiricalLeadMatrix_succ_succ (K : ℕ) :
    ouEmpiricalLeadMatrix B σ Δ x₀ ξ (K + 2) =
      ouEmpiricalLeadMatrix B σ Δ x₀ ξ (K + 1) +
        (1 / 2 : ℝ) •
          (vecMulVec (ouEulerMaruyama B σ Δ x₀ ξ K) (ouEulerMaruyama B σ Δ x₀ ξ (K + 1)) -
            vecMulVec (ouEulerMaruyama B σ Δ x₀ ξ (K + 1))
              (ouEulerMaruyama B σ Δ x₀ ξ K)) := by
  simpa only [ouEmpiricalLeadMatrix_def, Fin.val_castSucc] using
    discreteLeadMatrix_succ_succ (fun k : Fin (K + 2) ↦ ouEulerMaruyama B σ Δ x₀ ξ k.1)

@[simp, grind =]
theorem transpose_ouEmpiricalLeadMatrix (K : ℕ) :
    (ouEmpiricalLeadMatrix B σ Δ x₀ ξ K)ᵀ = -ouEmpiricalLeadMatrix B σ Δ x₀ ξ K := by
  simp [ouEmpiricalLeadMatrix]

@[simp, grind =]
theorem ouEmpiricalLeadMatrix_diag (K : ℕ) (n : Fin N) :
    ouEmpiricalLeadMatrix B σ Δ x₀ ξ K n n = 0 := by
  simp [ouEmpiricalLeadMatrix]

/-- Entrywise skew-symmetry of `ouEmpiricalLeadMatrix`. -/
theorem ouEmpiricalLeadMatrix_swap (K : ℕ) (m n : Fin N) :
    ouEmpiricalLeadMatrix B σ Δ x₀ ξ K m n = -ouEmpiricalLeadMatrix B σ Δ x₀ ξ K n m := by
  simpa using congrFun (congrFun (transpose_ouEmpiricalLeadMatrix B σ Δ x₀ ξ K) n) m

end EulerMaruyama

/-! ### 3. Discrete Euler–Maruyama Lyapunov Equation and Lead-Matrix Discrepancy -/

/-- For `Δ ≠ 0`, the discrete Euler–Maruyama stationary covariance equation
`S_Δ = (1 - Δ • B) * S_Δ * (1 - Δ • B)ᵀ + (2 * Δ) • D` holds if and only if
`B * S_Δ + S_Δ * Bᵀ - Δ • (B * S_Δ * Bᵀ) = 2 • D`. -/
theorem discreteLyapunov_iff {N : ℕ} (B D S_Δ : Matrix (Fin N) (Fin N) ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    S_Δ = (1 - Δ • B) * S_Δ * (1 - Δ • B)ᵀ + (2 * Δ) • D ↔
      B * S_Δ + S_Δ * Bᵀ - Δ • (B * S_Δ * Bᵀ) = (2 : ℝ) • D := by
  have hexp : (1 - Δ • B) * S_Δ * (1 - Δ • B)ᵀ =
      S_Δ - Δ • (B * S_Δ + S_Δ * Bᵀ - Δ • (B * S_Δ * Bᵀ)) := by
    rw [transpose_sub, transpose_one, transpose_smul, sub_mul, one_mul, mul_sub, mul_one,
      sub_mul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hexp]
  constructor
  · intro h
    ext i j
    have hij := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i j) h
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    exact mul_left_cancel₀ hΔ (by linarith)
  · intro h
    ext i j
    have hij := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i j) h
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linear_combination Δ * hij

/-- Forward implication from the discrete Euler–Maruyama stationary covariance equation
`S_Δ = (1 - Δ • B) * S_Δ * (1 - Δ • B)ᵀ + (2 * Δ) • D` (with `Δ ≠ 0`) to the perturbed Lyapunov
identity `B * S_Δ + S_Δ * Bᵀ - Δ • (B * S_Δ * Bᵀ) = 2 • D`. -/
theorem discreteLyapunov_eq {N : ℕ} {B D S_Δ : Matrix (Fin N) (Fin N) ℝ} {Δ : ℝ} (hΔ : Δ ≠ 0)
    (hS : S_Δ = (1 - Δ • B) * S_Δ * (1 - Δ • B)ᵀ + (2 * Δ) • D) :
    B * S_Δ + S_Δ * Bᵀ - Δ • (B * S_Δ * Bᵀ) = (2 : ℝ) • D :=
  (discreteLyapunov_iff B D S_Δ hΔ).mp hS

/-- For `Δ ≠ 0`, the stationary one-step cross-covariance antisymmetrization of the Euler–Maruyama
chain equals `(1 / 2) • (B * S_Δ - S_Δ * Bᵀ)`. -/
theorem discreteLeadLimit_eq {N : ℕ} (B S_Δ : Matrix (Fin N) (Fin N) ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    (1 / (2 * Δ)) • (S_Δ * (1 - Δ • B)ᵀ - (1 - Δ • B) * S_Δ) =
      (1 / 2 : ℝ) • (B * S_Δ - S_Δ * Bᵀ) := by
  rw [transpose_sub, transpose_one, transpose_smul, mul_sub, mul_one, sub_mul, one_mul,
    mul_smul_comm, smul_mul_assoc]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp; ring

/-- Concrete `2 × 2` Hurwitz counterexample showing that for a fixed Euler–Maruyama step size
`Δ > 0`, the discrete stationary covariance `S_Δ` and discrete ergodic lead limit
`(1 / 2) • (B * S_Δ - S_Δ * Bᵀ)` differ from their continuous-time counterparts `S` and
`(1 / 2) • (B * S - S * Bᵀ)`. -/
theorem eulerMaruyama_leadMatrix_ne_continuous_counterexample :
    ∃ (B D S S_Δ : Matrix (Fin 2) (Fin 2) ℝ) (Δ : ℝ),
      0 < Δ ∧ (-B).IsHurwitzStable ∧
      D = (1 / 2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) ∧
      S.IsSymm ∧ S.PosDef ∧ S_Δ.IsSymm ∧ S_Δ.PosDef ∧
      B * S + S * Bᵀ = (2 : ℝ) • D ∧
      S_Δ = (1 - Δ • B) * S_Δ * (1 - Δ • B)ᵀ + (2 * Δ) • D ∧
      (1 / 2 : ℝ) • (B * S_Δ - S_Δ * Bᵀ) ≠ (1 / 2 : ℝ) • (B * S - S * Bᵀ) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  let D : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, 1 / 2]
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, -1 / 4; -1 / 4, 1 / 2]
  let S_Δ : Matrix (Fin 2) (Fin 2) ℝ := !![28 / 27, -2 / 9; -2 / 9, 2 / 3]
  let Δ : ℝ := 1 / 2
  refine ⟨B, D, S, S_Δ, Δ, by norm_num [Δ], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isHurwitzStable_fin_two_iff]
    simp [B, Matrix.trace, Matrix.det_fin_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  · apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · ext i j; fin_cases i <;> fin_cases j <;> simp [S]
    · intro x hx
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h; push Not at h
        exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
      have hq : star x ⬝ᵥ (S *ᵥ x) = 3 / 4 * (x 0 - x 1 / 3) ^ 2 + 5 / 12 * x 1 ^ 2 := by
        simp [dotProduct, mulVec, Fin.sum_univ_two, S]; ring
      rw [hq]
      rcases hne with h0 | h1
      · by_cases h1' : x 1 = 0
        · rw [h1']; nlinarith [sq_pos_of_ne_zero h0]
        · nlinarith [sq_nonneg (x 0 - x 1 / 3), sq_pos_of_ne_zero h1']
      · nlinarith [sq_nonneg (x 0 - x 1 / 3), sq_pos_of_ne_zero h1]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [S_Δ]
  · apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · ext i j; fin_cases i <;> fin_cases j <;> simp [S_Δ]
    · intro x hx
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h; push Not at h
        exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
      have hq : star x ⬝ᵥ (S_Δ *ᵥ x) = 28 / 27 * (x 0 - 3 / 14 * x 1) ^ 2 + 13 / 21 * x 1 ^ 2 := by
        simp [dotProduct, mulVec, Fin.sum_univ_two, S_Δ]; ring
      rw [hq]
      rcases hne with h0 | h1
      · by_cases h1' : x 1 = 0
        · rw [h1']; nlinarith [sq_pos_of_ne_zero h0]
        · nlinarith [sq_nonneg (x 0 - 3 / 14 * x 1), sq_pos_of_ne_zero h1']
      · nlinarith [sq_nonneg (x 0 - 3 / 14 * x 1), sq_pos_of_ne_zero h1]
  · ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [B, S, D] <;> norm_num
  · ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [B, S_Δ, D, Δ] <;> norm_num
  · intro heq
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) heq
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      smul_eq_mul, Fin.sum_univ_two] at h01
    simp [B, S, S_Δ] at h01; norm_num at h01

end Papers.arxiv_2409_12102
