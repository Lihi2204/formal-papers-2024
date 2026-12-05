module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Johannes J. Brust and Michael A. Saunders, "Structured Sketching for Linear Systems",
arXiv:2407.00746 (v1), https://arxiv.org/abs/2407.00746. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import Papers.arxiv_2407_00746.ResidualRecurrence

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algorithms 1–3 for Symmetric Systems, Conjugate Gradient Equivalence, and Indefinite Breakdown

This module formalizes Algorithms 1, 2, and 3 of the Projected Linear Systems Solver (PLSS) for
symmetric positive definite, normal-equation least-squares, and symmetric indefinite linear systems,
following Brust and Saunders (`arXiv:2407.00746v1`, Sections 3.1.1, 3.1.2, 3.2, and 3.3). It proves
exact state-by-state equivalence with the residual short recurrence `plssResSeq`, unconditional
residual tracking `r_k = b - A *ᵥ x_k` for all symmetric matrices (including singular systems),
breakdown-free finite termination for SPD systems and full-column-rank normal equations, exact
iterate and residual equivalence of Algorithm 2 with the Conjugate Gradient method
(`Matrix.cgIterate`), algebraic characterizations of symmetric indefinite breakdown in Algorithm 3,
and concrete `Fin 2` and `Fin 3` convergence and breakdown witnesses.

## Main declarations

- **Algorithm 1 (`B = A⁻¹`, `W = A`)**:
  `Papers.«arxiv-2407.00746».PlssAlg1State`, `Papers.«arxiv-2407.00746».plssAlg1Seq`,
  `Papers.«arxiv-2407.00746».plssAlg1Seq_zero`, `Papers.«arxiv-2407.00746».plssAlg1Seq_one`,
  `Papers.«arxiv-2407.00746».plssAlg1Seq_add_two`,
  `Papers.«arxiv-2407.00746».plssAlg1Seq_residual`,
  `Papers.«arxiv-2407.00746».plssAlg1Seq_symm_w_eq`,
  `Papers.«arxiv-2407.00746».plssAlg1Seq_eq_plssResSeq`,
  `Papers.«arxiv-2407.00746».plssAlg1Seq_finite_termination_of_posDef`.
- **Algorithms 2 and 3 (`B = A`, `W = A⁻¹`), normal equations, CG equivalence, and breakdown**:
  `Papers.«arxiv-2407.00746».PlssAlg2State`, `Papers.«arxiv-2407.00746».plssAlg2Seq`,
  `Papers.«arxiv-2407.00746».plssAlg2Seq_zero`, `Papers.«arxiv-2407.00746».plssAlg2Seq_one`,
  `Papers.«arxiv-2407.00746».plssAlg2Seq_add_two`,
  `Papers.«arxiv-2407.00746».plssAlg2Seq_v_and_residual_of_symm`,
  `Papers.«arxiv-2407.00746».plssAlg2Seq_residual`,
  `Papers.«arxiv-2407.00746».plssAlg2Seq_eq_plssResSeq`,
  `Papers.«arxiv-2407.00746».plssAlg2Seq_finite_termination_of_posDef`,
  `Papers.«arxiv-2407.00746».plssAlg2Seq_normalEquations_finite_termination`,
  `Papers.«arxiv-2407.00746».plssAlg2Seq_finite_termination_of_symm`,
  `Papers.«arxiv-2407.00746».plssAlg2Seq_eq_cgIterate`,
  `Papers.«arxiv-2407.00746».plssAlg2Seq_terminated_eq_cgIterate`,
  `Papers.«arxiv-2407.00746».plssAlg2Seq_omega_eq_zero_iff`,
  `Papers.«arxiv-2407.00746».plssAlg2Seq_beta_denom_eq_zero_iff`,
  `Papers.«arxiv-2407.00746».plssAlg2Seq_restart_phi_ne_zero_of_beta_denom_zero`.
- **Concrete SPD and symmetric indefinite witnesses**:
  `Papers.«arxiv-2407.00746».plssAlg12_spd_fin_two_witness`,
  `Papers.«arxiv-2407.00746».plssAlg3_indefinite_fin_two_witness`,
  `Papers.«arxiv-2407.00746».plssAlg3_indefinite_step1_breakdown_fin_two`,
  `Papers.«arxiv-2407.00746».plssAlg3_indefinite_step2_breakdown_fin_three`.

## Source correspondence

- `article.tex` (`arXiv:2407.00746v1`):
  - Section 3.1.1 (`\label{sec:spdai}`, `\label{alg:plssai}`, lines 569–648):
    `PlssAlg1State`, `plssAlg1Seq`, `plssAlg1Seq_residual`, `plssAlg1Seq_symm_w_eq`,
    `plssAlg1Seq_eq_plssResSeq`, `plssAlg1Seq_finite_termination_of_posDef`,
    `plssAlg12_spd_fin_two_witness`.
  - Section 3.1.2 (`\label{sec:spda}`, `\label{alg:plssa}`, lines 649–725):
    `PlssAlg2State`, `plssAlg2Seq`, `plssAlg2Seq_v_and_residual_of_symm`, `plssAlg2Seq_residual`,
    `plssAlg2Seq_eq_plssResSeq`, `plssAlg2Seq_finite_termination_of_posDef`,
    `plssAlg2Seq_eq_cgIterate`, `plssAlg2Seq_terminated_eq_cgIterate`,
    `plssAlg12_spd_fin_two_witness`.
  - Section 3.2 (`\label{sec:leastsquares}`, lines 765–777):
    `plssAlg2Seq_normalEquations_finite_termination`.
  - Section 3.3 (`\label{sec:symindef}`, `\label{alg:plssid}`, lines 778–834):
    `plssAlg2Seq_finite_termination_of_symm`, `plssAlg2Seq_omega_eq_zero_iff`,
    `plssAlg2Seq_beta_denom_eq_zero_iff`, `plssAlg2Seq_restart_phi_ne_zero_of_beta_denom_zero`,
    `plssAlg3_indefinite_fin_two_witness`, `plssAlg3_indefinite_step1_breakdown_fin_two`,
    `plssAlg3_indefinite_step2_breakdown_fin_three`.
-/

@[expose] public section

namespace Papers.arxiv_2407_00746

open Matrix
open scoped InnerProductSpace

/-! ### 1. Algorithm 1: SPD Weight `B = A⁻¹`, `W = A` -/

section Algorithm1

variable {n : Type*}

/-- State of the inverse-weighted PLSS short recurrence (`B = A⁻¹`, `W = A`) tracking
`u_k = A⁻¹ *ᵥ p_k`, `p_k`, `x_k`, and `r_k` without matrix inversions. -/
@[ext]
structure PlssAlg1State (n : Type*) where
  /-- Auxiliary vector `u_k = A⁻¹ *ᵥ p_k`. -/
  u : n → ℝ
  /-- Step update `p_k`. -/
  p : n → ℝ
  /-- Current iterate `x_k`. -/
  x : n → ℝ
  /-- Current residual `r_k = b - A *ᵥ x_k`. -/
  r : n → ℝ

/-- Inverse-weighted PLSS short recurrence (`B = A⁻¹`, `W = A`), using only matrix-vector
multiplications by `A` and `Aᵀ`. -/
noncomputable def plssAlg1Seq [Fintype n] (A : Matrix n n ℝ) (b x₀ : n → ℝ) :
    ℕ → PlssAlg1State n
  | 0 => ⟨0, 0, x₀, residual A b x₀⟩
  | 1 =>
    let r₀ := residual A b x₀; let y₀ := Aᵀ *ᵥ r₀; let w₀ := A *ᵥ y₀
    let ω₀ := r₀ ⬝ᵥ r₀; let φ₀ := y₀ ⬝ᵥ w₀
    let u₁ := (ω₀ / φ₀) • y₀; let p₁ := (ω₀ / φ₀) • w₀; let x₁ := x₀ + p₁
    ⟨u₁, p₁, x₁, residual A b x₁⟩
  | k + 2 =>
    let prev := plssAlg1Seq A b x₀ (k + 1)
    let y := Aᵀ *ᵥ prev.r; let w := A *ᵥ y
    let θ := prev.p ⬝ᵥ prev.u; let φ := y ⬝ᵥ w; let ω := prev.r ⬝ᵥ prev.r
    let β := plssResBeta θ φ ω; let γ := plssResGamma θ φ ω
    let u' := β • prev.u + γ • y; let p' := β • prev.p + γ • w; let x' := prev.x + p'
    ⟨u', p', x', residual A b x'⟩

@[simp]
theorem plssAlg1Seq_zero [Fintype n] (A : Matrix n n ℝ) (b x₀ : n → ℝ) :
    plssAlg1Seq A b x₀ 0 = ⟨0, 0, x₀, residual A b x₀⟩ := rfl

/-- Step-1 formula for `plssAlg1Seq`. -/
theorem plssAlg1Seq_one [Fintype n] (A : Matrix n n ℝ) (b x₀ : n → ℝ) :
    plssAlg1Seq A b x₀ 1 =
      let r₀ := residual A b x₀; let y₀ := Aᵀ *ᵥ r₀; let w₀ := A *ᵥ y₀
      let ω₀ := r₀ ⬝ᵥ r₀; let φ₀ := y₀ ⬝ᵥ w₀
      let u₁ := (ω₀ / φ₀) • y₀; let p₁ := (ω₀ / φ₀) • w₀; let x₁ := x₀ + p₁
      ⟨u₁, p₁, x₁, residual A b x₁⟩ := rfl

/-- Inductive step formula (`k + 2`) for `plssAlg1Seq`. -/
theorem plssAlg1Seq_add_two [Fintype n] (A : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) :
    plssAlg1Seq A b x₀ (k + 2) =
      let prev := plssAlg1Seq A b x₀ (k + 1)
      let y := Aᵀ *ᵥ prev.r; let w := A *ᵥ y
      let θ := prev.p ⬝ᵥ prev.u; let φ := y ⬝ᵥ w; let ω := prev.r ⬝ᵥ prev.r
      let β := plssResBeta θ φ ω; let γ := plssResGamma θ φ ω
      let u' := β • prev.u + γ • y; let p' := β • prev.p + γ • w; let x' := prev.x + p'
      ⟨u', p', x', residual A b x'⟩ := rfl

/-- At every step `k`, the `r` field of `plssAlg1Seq` equals `residual A b x_k`. -/
theorem plssAlg1Seq_residual [Fintype n] (A : Matrix n n ℝ) (b x₀ : n → ℝ) :
    ∀ k : ℕ, (plssAlg1Seq A b x₀ k).r = residual A b (plssAlg1Seq A b x₀ k).x
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- For symmetric `A : Matrix n n ℝ`, the auxiliary vectors `y_k = Aᵀ *ᵥ r_k` and
`w_k = A *ᵥ (Aᵀ *ᵥ r_k)` in `plssAlg1Seq` simplify to `A *ᵥ r_k` and `A *ᵥ (A *ᵥ r_k)`, so every
occurrence of `Aᵀ` can be replaced by `A`. -/
theorem plssAlg1Seq_symm_w_eq [Fintype n] {A : Matrix n n ℝ} (hA_symm : A.IsSymm)
    (b x₀ : n → ℝ) (k : ℕ) :
    let r := (plssAlg1Seq A b x₀ k).r
    Aᵀ *ᵥ r = A *ᵥ r ∧ A *ᵥ (Aᵀ *ᵥ r) = A *ᵥ (A *ᵥ r) := by
  intro r
  exact ⟨by rw [hA_symm.eq], by rw [hA_symm.eq]⟩

private lemma inv_mulVec_mulVec [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA_det : IsUnit A.det) (v : n → ℝ) : A⁻¹ *ᵥ (A *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_det, Matrix.one_mulVec]

/-- **Exact equivalence of `plssAlg1Seq` with `plssResSeq A⁻¹ A A`:** for any invertible
`A : Matrix n n ℝ`, `u_k = A⁻¹ *ᵥ p_k` and `(p_k, x_k, r_k)` coincides identically with
`plssResSeq A⁻¹ A A b x₀ k` at every step `k : ℕ`. -/
theorem plssAlg1Seq_eq_plssResSeq [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : IsUnit A)
    (b x₀ : n → ℝ) :
    ∀ k : ℕ,
      (plssAlg1Seq A b x₀ k).u = A⁻¹ *ᵥ (plssAlg1Seq A b x₀ k).p ∧
      (plssAlg1Seq A b x₀ k).p = (plssResSeq A⁻¹ A A b x₀ k).p ∧
      (plssAlg1Seq A b x₀ k).x = (plssResSeq A⁻¹ A A b x₀ k).x ∧
      (plssAlg1Seq A b x₀ k).r = (plssResSeq A⁻¹ A A b x₀ k).r := by
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      rw [plssAlg1Seq_one, plssResSeq_one]; dsimp only
      refine ⟨?_, rfl, rfl, ?_⟩
      · rw [Matrix.mulVec_smul, inv_mulVec_mulVec hA_det]
      · rw [residual_add_update]
    | succ t =>
      obtain ⟨hu, hp, hx, hr⟩ := ih
      rw [plssAlg1Seq_add_two, plssResSeq_add_two]; dsimp only
      have hθ : (plssAlg1Seq A b x₀ (t + 1)).p ⬝ᵥ (plssAlg1Seq A b x₀ (t + 1)).u =
          (plssResSeq A⁻¹ A A b x₀ (t + 1)).p ⬝ᵥ
            (A⁻¹ *ᵥ (plssResSeq A⁻¹ A A b x₀ (t + 1)).p) := by rw [hu, hp]
      rw [hθ, hr, hx, hp]
      refine ⟨?_, rfl, rfl, ?_⟩
      · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← hp, hu,
          inv_mulVec_mulVec hA_det]
      · rw [residual_add_update, ← plssResSeq_residual A⁻¹ A A b x₀ (t + 1)]

/-- **Finite termination of `plssAlg1Seq` for SPD `A`:** for `A.PosDef`, `plssAlg1Seq` terminates
with `r_k = 0` and `x_k = A⁻¹ *ᵥ b` in `k ≤ Fintype.card n` steps without breakdown. -/
theorem plssAlg1Seq_finite_termination_of_posDef [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosDef) (b x₀ : n → ℝ) :
    ∃ k ≤ Fintype.card n,
      (∀ j < k, (plssAlg1Seq A b x₀ j).r ≠ 0) ∧
      (plssAlg1Seq A b x₀ k).r = 0 ∧
      (plssAlg1Seq A b x₀ k).x = A⁻¹ *ᵥ b := by
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hW : A = A⁻¹⁻¹ := (Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ hA_det)).symm
  have hb : ∃ xStar : n → ℝ, A *ᵥ xStar = b :=
    ⟨A⁻¹ *ᵥ b, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_det, Matrix.one_mulVec]⟩
  obtain ⟨k, hk_le, hnz, hrz, hAx⟩ := plssResSeq_finite_termination_of_posDef hA.inv hW hb x₀
  rw [min_self] at hk_le
  refine ⟨k, hk_le, fun j hj ↦ ?_, ?_, ?_⟩
  · simpa only [(plssAlg1Seq_eq_plssResSeq hA.isUnit b x₀ j).2.2.2] using hnz j hj
  · simpa only [(plssAlg1Seq_eq_plssResSeq hA.isUnit b x₀ k).2.2.2] using hrz
  · rw [(plssAlg1Seq_eq_plssResSeq hA.isUnit b x₀ k).2.2.1]
    have hmul := congrArg (A⁻¹ *ᵥ ·) hAx
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_det, Matrix.one_mulVec] using hmul

end Algorithm1

/-! ### 2. Algorithms 2 and 3 (`B = A`, `W = A⁻¹`), Normal Equations, CG, and Breakdown -/

section Algorithm2And3

variable {m n : Type*}

/-- State of the `A`-weighted PLSS short recurrence (`B = A`, `W = A⁻¹`) tracking `v_k = A *ᵥ p_k`,
`p_k`, `x_k`, and `r_k` with one matrix-vector multiply per step. -/
@[ext]
structure PlssAlg2State (n : Type*) where
  /-- Auxiliary vector `v_k = A *ᵥ p_k`. -/
  v : n → ℝ
  /-- Step update `p_k`. -/
  p : n → ℝ
  /-- Current iterate `x_k`. -/
  x : n → ℝ
  /-- Current residual `r_k = b - A *ᵥ x_k`. -/
  r : n → ℝ

/-- `A`-weighted PLSS short recurrence (`B = A`, `W = A⁻¹`), computing only one matrix-vector
multiply `y = Aᵀ *ᵥ r` per iteration after initialization. -/
noncomputable def plssAlg2Seq [Fintype n] (A : Matrix n n ℝ) (b x₀ : n → ℝ) :
    ℕ → PlssAlg2State n
  | 0 => ⟨0, 0, x₀, residual A b x₀⟩
  | 1 =>
    let r₀ := residual A b x₀; let y₀ := Aᵀ *ᵥ r₀
    let ω₀ := r₀ ⬝ᵥ r₀; let φ₀ := y₀ ⬝ᵥ r₀
    let p₁ := (ω₀ / φ₀) • r₀; let v₁ := A *ᵥ p₁
    ⟨v₁, p₁, x₀ + p₁, r₀ - v₁⟩
  | k + 2 =>
    let prev := plssAlg2Seq A b x₀ (k + 1)
    let y := Aᵀ *ᵥ prev.r; let θ := prev.p ⬝ᵥ prev.v
    let φ := y ⬝ᵥ prev.r; let ω := prev.r ⬝ᵥ prev.r
    let β := plssResBeta θ φ ω; let γ := plssResGamma θ φ ω
    let v' := β • prev.v + γ • y; let p' := β • prev.p + γ • prev.r
    ⟨v', p', prev.x + p', prev.r - v'⟩

@[simp]
theorem plssAlg2Seq_zero [Fintype n] (A : Matrix n n ℝ) (b x₀ : n → ℝ) :
    plssAlg2Seq A b x₀ 0 = ⟨0, 0, x₀, residual A b x₀⟩ := rfl

/-- Step-1 formula for `plssAlg2Seq`. -/
theorem plssAlg2Seq_one [Fintype n] (A : Matrix n n ℝ) (b x₀ : n → ℝ) :
    plssAlg2Seq A b x₀ 1 =
      let r₀ := residual A b x₀; let y₀ := Aᵀ *ᵥ r₀
      let ω₀ := r₀ ⬝ᵥ r₀; let φ₀ := y₀ ⬝ᵥ r₀
      let p₁ := (ω₀ / φ₀) • r₀; let v₁ := A *ᵥ p₁
      ⟨v₁, p₁, x₀ + p₁, r₀ - v₁⟩ := rfl

/-- Inductive step formula (`k + 2`) for `plssAlg2Seq`. -/
theorem plssAlg2Seq_add_two [Fintype n] (A : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) :
    plssAlg2Seq A b x₀ (k + 2) =
      let prev := plssAlg2Seq A b x₀ (k + 1)
      let y := Aᵀ *ᵥ prev.r; let θ := prev.p ⬝ᵥ prev.v
      let φ := y ⬝ᵥ prev.r; let ω := prev.r ⬝ᵥ prev.r
      let β := plssResBeta θ φ ω; let γ := plssResGamma θ φ ω
      let v' := β • prev.v + γ • y; let p' := β • prev.p + γ • prev.r
      ⟨v', p', prev.x + p', prev.r - v'⟩ := rfl

/-- **Unconditional step-direction and residual tracking for symmetric `A`:** for any symmetric
matrix `A : Matrix n n ℝ` (whether nonsingular or singular), `v_k = A *ᵥ p_k` and
`r_k = residual A b x_k` hold at every step `k : ℕ` of `plssAlg2Seq`. -/
theorem plssAlg2Seq_v_and_residual_of_symm [Fintype n] {A : Matrix n n ℝ} (hA_symm : A.IsSymm)
    (b x₀ : n → ℝ) :
    ∀ k : ℕ,
      (plssAlg2Seq A b x₀ k).v = A *ᵥ (plssAlg2Seq A b x₀ k).p ∧
      (plssAlg2Seq A b x₀ k).r = residual A b (plssAlg2Seq A b x₀ k).x
  | 0 => by simp
  | 1 => by
    rw [plssAlg2Seq_one]; dsimp only
    exact ⟨rfl, (residual_add_update A b x₀ _).symm⟩
  | k + 2 => by
    obtain ⟨hv, hr⟩ := plssAlg2Seq_v_and_residual_of_symm hA_symm b x₀ (k + 1)
    rw [plssAlg2Seq_add_two]; dsimp only
    refine ⟨?_, ?_⟩
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv, hA_symm.eq]
    · rw [hr, residual_add_update, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv,
        hA_symm.eq]

/-- For any symmetric `A : Matrix n n ℝ`, `(plssAlg2Seq A b x₀ k).r` equals the true residual
`residual A b (plssAlg2Seq A b x₀ k).x` at every step `k : ℕ`. -/
theorem plssAlg2Seq_residual [Fintype n] {A : Matrix n n ℝ} (hA_symm : A.IsSymm)
    (b x₀ : n → ℝ) (k : ℕ) :
    (plssAlg2Seq A b x₀ k).r = residual A b (plssAlg2Seq A b x₀ k).x :=
  (plssAlg2Seq_v_and_residual_of_symm hA_symm b x₀ k).2

/-- **Exact equivalence of `plssAlg2Seq` with `plssResSeq A A⁻¹ A`:** for any symmetric invertible
`A : Matrix n n ℝ`, `v_k = A *ᵥ p_k` and `(p_k, x_k, r_k)` agrees identically with
`plssResSeq A A⁻¹ A b x₀ k` at every step `k : ℕ`. -/
theorem plssAlg2Seq_eq_plssResSeq [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA_symm : A.IsSymm) (hA_unit : IsUnit A) (b x₀ : n → ℝ) :
    ∀ k : ℕ,
      (plssAlg2Seq A b x₀ k).v = A *ᵥ (plssAlg2Seq A b x₀ k).p ∧
      (plssAlg2Seq A b x₀ k).p = (plssResSeq A A⁻¹ A b x₀ k).p ∧
      (plssAlg2Seq A b x₀ k).x = (plssResSeq A A⁻¹ A b x₀ k).x ∧
      (plssAlg2Seq A b x₀ k).r = (plssResSeq A A⁻¹ A b x₀ k).r := by
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA_unit
  have hWinv_mul : ∀ v : n → ℝ, A⁻¹ *ᵥ (Aᵀ *ᵥ v) = v := fun v ↦ by
    rw [hA_symm.eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_det, Matrix.one_mulVec]
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      rw [plssAlg2Seq_one, plssResSeq_one]; dsimp only; rw [hWinv_mul]
      exact ⟨rfl, rfl, rfl, rfl⟩
    | succ t =>
      obtain ⟨hv, hp, hx, hr⟩ := ih
      rw [plssAlg2Seq_add_two, plssResSeq_add_two]; dsimp only
      have hθ : (plssAlg2Seq A b x₀ (t + 1)).p ⬝ᵥ (plssAlg2Seq A b x₀ (t + 1)).v =
          (plssResSeq A A⁻¹ A b x₀ (t + 1)).p ⬝ᵥ
            (A *ᵥ (plssResSeq A A⁻¹ A b x₀ (t + 1)).p) := by rw [hv, hp]
      rw [hθ, hr, hx, hp, hWinv_mul]
      refine ⟨?_, rfl, rfl, ?_⟩
      · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← hp, hv, hA_symm.eq]
      · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← hp, hv, hA_symm.eq]

/-- **Finite termination of `plssAlg2Seq` for SPD `A`:** for `A.PosDef`, `plssAlg2Seq` terminates
with `r_k = 0` and `x_k = A⁻¹ *ᵥ b` in `k ≤ Fintype.card n` steps without breakdown. -/
theorem plssAlg2Seq_finite_termination_of_posDef [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosDef) (b x₀ : n → ℝ) :
    ∃ k ≤ Fintype.card n,
      (∀ j < k, (plssAlg2Seq A b x₀ j).r ≠ 0) ∧
      (plssAlg2Seq A b x₀ k).r = 0 ∧
      (plssAlg2Seq A b x₀ k).x = A⁻¹ *ᵥ b := by
  have hA_symm : A.IsSymm := by
    simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hb : ∃ xStar : n → ℝ, A *ᵥ xStar = b :=
    ⟨A⁻¹ *ᵥ b, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_det, Matrix.one_mulVec]⟩
  obtain ⟨k, hk_le, hnz, hrz, hAx⟩ := plssResSeq_finite_termination_of_posDef hA rfl hb x₀
  rw [min_self] at hk_le
  refine ⟨k, hk_le, fun j hj ↦ ?_, ?_, ?_⟩
  · simpa only [(plssAlg2Seq_eq_plssResSeq hA_symm hA.isUnit b x₀ j).2.2.2] using hnz j hj
  · simpa only [(plssAlg2Seq_eq_plssResSeq hA_symm hA.isUnit b x₀ k).2.2.2] using hrz
  · rw [(plssAlg2Seq_eq_plssResSeq hA_symm hA.isUnit b x₀ k).2.2.1]
    have hmul := congrArg (A⁻¹ *ᵥ ·) hAx
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_det, Matrix.one_mulVec] using hmul

/-- **Normal-equation least-squares solver via `plssAlg2Seq`:** for any full-column-rank matrix
`A : Matrix m n ℝ` (`Function.Injective A.mulVec`), `Aᵀ * A` is positive definite, each
normal-matrix product `(Aᵀ * A) *ᵥ r` factors into two matrix-vector products `Aᵀ *ᵥ (A *ᵥ r)`, and
applying `plssAlg2Seq` to `Aᵀ * A` and `Aᵀ *ᵥ b` terminates in at most `Fintype.card n` steps at
the unique minimizer of `residual A b x ⬝ᵥ residual A b x`. -/
theorem plssAlg2Seq_normalEquations_finite_termination [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) (b : m → ℝ) (x₀ : n → ℝ) :
    (Aᵀ * A).PosDef ∧
    (∀ r : n → ℝ, (Aᵀ * A) *ᵥ r = Aᵀ *ᵥ (A *ᵥ r) ∧ (Aᵀ * A)ᵀ *ᵥ r = Aᵀ *ᵥ (A *ᵥ r)) ∧
    ∃ k ≤ Fintype.card n,
      (∀ j < k, (plssAlg2Seq (Aᵀ * A) (Aᵀ *ᵥ b) x₀ j).r ≠ 0) ∧
      (plssAlg2Seq (Aᵀ * A) (Aᵀ *ᵥ b) x₀ k).r = 0 ∧
      (Aᵀ * A) *ᵥ (plssAlg2Seq (Aᵀ * A) (Aᵀ *ᵥ b) x₀ k).x = Aᵀ *ᵥ b ∧
      (plssAlg2Seq (Aᵀ * A) (Aᵀ *ᵥ b) x₀ k).x = (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b) ∧
      ∀ x : n → ℝ,
        residual A b (plssAlg2Seq (Aᵀ * A) (Aᵀ *ᵥ b) x₀ k).x ⬝ᵥ
          residual A b (plssAlg2Seq (Aᵀ * A) (Aᵀ *ᵥ b) x₀ k).x ≤
          residual A b x ⬝ᵥ residual A b x := by
  have hsymm : (Aᵀ * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hATA : (Aᵀ * A).PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hsymm.eq, fun x hx ↦ by
      have hAx_ne : A *ᵥ x ≠ 0 := fun h ↦ hx (hA (h.trans (Matrix.mulVec_zero A).symm))
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
      exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
        (Ne.symm (mt dotProduct_self_eq_zero.mp hAx_ne))⟩
  obtain ⟨k, hk_le, hnz, hrz, hx_inv⟩ :=
    plssAlg2Seq_finite_termination_of_posDef hATA (Aᵀ *ᵥ b) x₀
  let xk := (plssAlg2Seq (Aᵀ * A) (Aᵀ *ᵥ b) x₀ k).x
  have hnorm_eq : (Aᵀ * A) *ᵥ xk = Aᵀ *ᵥ b := (residual_eq_zero_iff (Aᵀ * A) (Aᵀ *ᵥ b) xk).mp
    ((plssAlg2Seq_residual hsymm (Aᵀ *ᵥ b) x₀ k).symm.trans hrz)
  refine ⟨hATA, fun r ↦ ⟨by rw [Matrix.mulVec_mulVec], by
    rw [hsymm.eq, Matrix.mulVec_mulVec]⟩, k, hk_le, hnz, hrz, hnorm_eq, hx_inv, fun x ↦ ?_⟩
  let d := x - xk
  have hres : residual A b x = residual A b xk - A *ᵥ d := by
    simpa only [d, add_sub_cancel] using residual_add_update A b xk d
  have horth : residual A b xk ⬝ᵥ (A *ᵥ d) = 0 := by
    rw [← Matrix.dotProduct_transpose_mulVec, residual_def, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, hnorm_eq, sub_self, dotProduct_zero]
  rw [show residual A b x ⬝ᵥ residual A b x =
      residual A b xk ⬝ᵥ residual A b xk + (A *ᵥ d) ⬝ᵥ (A *ᵥ d) by
    rw [hres, dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm (A *ᵥ d), horth]
    ring]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- **Finite termination of `plssAlg2Seq` for general symmetric nonsingular `A`:** under
non-breakdown up to step `N = Fintype.card n`, `plssAlg2Seq` yields `r_N = 0` and
`x_N = A⁻¹ *ᵥ b`. -/
theorem plssAlg2Seq_finite_termination_of_symm [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA_symm : A.IsSymm) (hA_unit : IsUnit A) (b x₀ : n → ℝ)
    (hφ₀ : 1 ≤ Fintype.card n → (Aᵀ *ᵥ (plssAlg2Seq A b x₀ 0).r) ⬝ᵥ (plssAlg2Seq A b x₀ 0).r ≠ 0)
    (hstep : ∀ j, 1 ≤ j → j < Fintype.card n →
      let s := plssAlg2Seq A b x₀ j
      s.r ⬝ᵥ s.r ≠ 0 ∧ (s.p ⬝ᵥ s.v) * ((Aᵀ *ᵥ s.r) ⬝ᵥ s.r) - (s.r ⬝ᵥ s.r) ^ 2 ≠ 0) :
    (plssAlg2Seq A b x₀ (Fintype.card n)).r = 0 ∧
      (plssAlg2Seq A b x₀ (Fintype.card n)).x = A⁻¹ *ᵥ b := by
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA_unit
  have hWinv_mul : ∀ v : n → ℝ, A⁻¹ *ᵥ (Aᵀ *ᵥ v) = v := fun v ↦ by
    rw [hA_symm.eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_det, Matrix.one_mulVec]
  have heq := plssAlg2Seq_eq_plssResSeq hA_symm hA_unit b x₀
  obtain ⟨hrN, hxN⟩ := plssResSeq_finite_termination_of_square hA_symm hA_unit rfl hA_unit b x₀
    (fun hN ↦ by rw [weightedNormSq_def, hWinv_mul, ← (heq 0).2.2.2]; exact hφ₀ hN)
    (fun j hj1 hj2 ↦ by
      dsimp only; obtain ⟨hv, hp, _, hr⟩ := heq j
      rw [weightedNormSq_def, weightedNormSq_def, hWinv_mul, ← hp, ← hr, ← hv]
      exact hstep j hj1 hj2)
  exact ⟨(heq _).2.2.2.trans hrN, (heq _).2.2.1.trans hxN⟩

private lemma map_mem_krylovSubspace_succ
    (fA : Module.End ℝ (EuclideanSpace ℝ n)) (r₀ : EuclideanSpace ℝ n) (j : ℕ)
    {v : EuclideanSpace ℝ n} (hv : v ∈ fA.krylovSubspace r₀ j) :
    fA v ∈ fA.krylovSubspace r₀ (j + 1) := by
  rw [Module.End.mem_krylovSubspace_iff_exists_degreeLT] at hv ⊢
  obtain ⟨q, hq, rfl⟩ := hv
  refine ⟨Polynomial.X * q, ?_, by rw [map_mul, Polynomial.aeval_X]; rfl⟩
  rw [Polynomial.mem_degreeLT] at hq ⊢
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp (mt Polynomial.degree_eq_bot.mp hq0)
    have hlt : d < j := WithBot.coe_lt_coe.mp (hd ▸ hq)
    have hd1 : (1 : WithBot ℕ) + (d : WithBot ℕ) < ((j + 1 : ℕ) : WithBot ℕ) := by
      exact_mod_cast (by omega : 1 + d < j + 1)
    exact ((Polynomial.degree_mul_le _ _).trans
      (add_le_add Polynomial.degree_X_le (le_of_eq hd.symm))).trans_lt hd1

private lemma plssAlg2Seq_krylov_props [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosDef) (b x₀ : EuclideanSpace ℝ n) :
    ∀ k : ℕ, (∀ j < k, (plssAlg2Seq A b.ofLp x₀.ofLp j).r ≠ 0) →
      let fA : Module.End ℝ (EuclideanSpace ℝ n) := A.toEuclideanLin
      let r₀ : EuclideanSpace ℝ n := b - fA x₀
      let s j := plssAlg2Seq A b.ofLp x₀.ofLp j
      (WithLp.toLp 2 (s k).x - x₀ ∈ fA.krylovSubspace r₀ k) ∧
      (1 ≤ k → WithLp.toLp 2 (s k).p ∈ fA.krylovSubspace r₀ k) ∧
      (WithLp.toLp 2 (s k).r ∈ fA.krylovSubspace r₀ (k + 1)) ∧
      (fA.krylovSubspace r₀ k ≤
        Submodule.span ℝ (Set.range fun j : Fin k ↦ WithLp.toLp 2 (s j.1).r)) := by
  have hA_symm : A.IsSymm := by
    simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hb_cons : ∃ xStar : n → ℝ, A *ᵥ xStar = b.ofLp := ⟨A⁻¹ *ᵥ b.ofLp, by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_det, Matrix.one_mulVec]⟩
  have htoLp_mul : ∀ v : n → ℝ, A.toEuclideanLin (WithLp.toLp 2 v) = WithLp.toLp 2 (A *ᵥ v) :=
    fun v ↦ by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  intro k; induction k with
  | zero =>
    intro _
    have hres_r0 : WithLp.toLp 2 (plssAlg2Seq A b.ofLp x₀.ofLp 0).r = b - A.toEuclideanLin x₀ := by
      apply WithLp.ofLp_injective 2; ext i
      simp [residual_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    exact ⟨by simp, fun h ↦ absurd h (by omega),
      hres_r0 ▸ Module.End.mem_krylovSubspace_self le_rfl, by simp⟩
  | succ m ihm =>
    intro hnz
    let fA : Module.End ℝ (EuclideanSpace ℝ n) := A.toEuclideanLin
    let r₀ : EuclideanSpace ℝ n := b - fA x₀
    let s j := plssAlg2Seq A b.ofLp x₀.ofLp j
    have heq := plssAlg2Seq_eq_plssResSeq hA_symm hA.isUnit b.ofLp x₀.ofLp
    have hres_r0 : WithLp.toLp 2 (s 0).r = r₀ := by
      apply WithLp.ofLp_injective 2; ext i
      simp [s, r₀, fA, residual_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hnb := plssResSeq_nonBreakdown_of_posDef hA rfl hb_cons x₀.ofLp (m + 1)
      fun j hj ↦ (heq j).2.2.2 ▸ hnz j hj
    have hprops := plssResSeq_properties hA_symm hA.isUnit rfl A b.ofLp x₀.ofLp (m + 1)
      (fun h ↦ (hnb.1 h).ne')
      (fun j hj1 hj2 ↦ ⟨(hnb.2 j hj1 hj2).1.ne', (hnb.2 j hj1 hj2).2.ne'⟩)
    obtain ⟨ihx, ihp, ihr, ihspan⟩ := ihm (fun j hj ↦ hnz j (by omega))
    cases m with
    | zero =>
      have hp1 : WithLp.toLp 2 (s 1).p =
          (((s 0).r ⬝ᵥ (s 0).r) / ((Aᵀ *ᵥ (s 0).r) ⬝ᵥ (s 0).r)) • r₀ := by
        rw [← hres_r0]; apply WithLp.ofLp_injective 2; ext i; simp [s, plssAlg2Seq_one]
      have hp1_mem : WithLp.toLp 2 (s 1).p ∈ fA.krylovSubspace r₀ 1 :=
        hp1 ▸ Submodule.smul_mem _ _ (Module.End.mem_krylovSubspace_self le_rfl)
      have hx1_mem : WithLp.toLp 2 (s 1).x - x₀ ∈ fA.krylovSubspace r₀ 1 := by
        rwa [show WithLp.toLp 2 (s 1).x - x₀ = WithLp.toLp 2 (s 1).p by
          apply WithLp.ofLp_injective 2; ext i; simp [s, plssAlg2Seq_one]]
      have hr1_mem : WithLp.toLp 2 (s 1).r ∈ fA.krylovSubspace r₀ 2 := by
        rw [show WithLp.toLp 2 (s 1).r = r₀ - fA (WithLp.toLp 2 (s 1).p) by
          rw [← hres_r0, htoLp_mul]; apply WithLp.ofLp_injective 2; ext i
          simp [s, plssAlg2Seq_one]]
        exact Submodule.sub_mem _ (Module.End.mem_krylovSubspace_self (by omega))
          (map_mem_krylovSubspace_succ fA r₀ 1 hp1_mem)
      have hspan1 : fA.krylovSubspace r₀ 1 ≤
          Submodule.span ℝ (Set.range fun j : Fin 1 ↦ WithLp.toLp 2 (s j.1).r) := by
        rw [Module.End.krylovSubspace_one, Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span ⟨0, hres_r0⟩
      exact ⟨hx1_mem, fun _ ↦ hp1_mem, hr1_mem, hspan1⟩
    | succ t =>
      let prev := s (t + 1)
      let β := plssResBeta (prev.p ⬝ᵥ prev.v) ((Aᵀ *ᵥ prev.r) ⬝ᵥ prev.r) (prev.r ⬝ᵥ prev.r)
      let γ := plssResGamma (prev.p ⬝ᵥ prev.v) ((Aᵀ *ᵥ prev.r) ⬝ᵥ prev.r) (prev.r ⬝ᵥ prev.r)
      have hp2_eq : WithLp.toLp 2 (s (t + 2)).p =
          β • WithLp.toLp 2 prev.p + γ • WithLp.toLp 2 prev.r := by
        apply WithLp.ofLp_injective 2; ext i; simp [s, plssAlg2Seq_add_two, prev, β, γ]
      have hp2_mem : WithLp.toLp 2 (s (t + 2)).p ∈ fA.krylovSubspace r₀ (t + 2) :=
        hp2_eq ▸ Submodule.add_mem _
          (Submodule.smul_mem _ β (fA.krylovSubspace_mono r₀ (by omega) (ihp (by omega))))
          (Submodule.smul_mem _ γ ihr)
      have hx2_mem : WithLp.toLp 2 (s (t + 2)).x - x₀ ∈ fA.krylovSubspace r₀ (t + 2) := by
        have hx_step : (s (t + 2)).x = prev.x + (s (t + 2)).p := by
          dsimp only [s, prev]; rw [plssAlg2Seq_add_two]
        rw [hx_step, WithLp.toLp_add,
          show WithLp.toLp 2 prev.x + WithLp.toLp 2 (s (t + 2)).p - x₀ =
            (WithLp.toLp 2 prev.x - x₀) + WithLp.toLp 2 (s (t + 2)).p by abel]
        exact Submodule.add_mem _ (fA.krylovSubspace_mono r₀ (by omega) ihx) hp2_mem
      have hr2_mem : WithLp.toLp 2 (s (t + 2)).r ∈ fA.krylovSubspace r₀ (t + 3) := by
        have hr_step : (s (t + 2)).r = prev.r - A *ᵥ (s (t + 2)).p := by
          rw [(heq (t + 2)).2.2.2, (heq (t + 2)).2.1, (heq (t + 1)).2.2.2,
            plssResSeq_mulVec_p A A⁻¹ A b.ofLp x₀.ofLp (t + 1)]; abel
        rw [show WithLp.toLp 2 (s (t + 2)).r =
            WithLp.toLp 2 prev.r - fA (WithLp.toLp 2 (s (t + 2)).p) by
          rw [htoLp_mul]; apply WithLp.ofLp_injective 2; ext i; simp [hr_step]]
        exact Submodule.sub_mem _ (fA.krylovSubspace_mono r₀ (by omega) ihr)
          (map_mem_krylovSubspace_succ fA r₀ (t + 2) hp2_mem)
      have hspan2 : fA.krylovSubspace r₀ (t + 2) ≤
          Submodule.span ℝ (Set.range fun j : Fin (t + 2) ↦ WithLp.toLp 2 (s j.1).r) := by
        rw [Module.End.krylovSubspace_def, Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        let S := Submodule.span ℝ (Set.range fun l : Fin (t + 2) ↦ WithLp.toLp 2 (s l.1).r)
        have hsub :
            Submodule.span ℝ (Set.range fun i : Fin (t + 1) ↦ WithLp.toLp 2 (s i.1).r) ≤ S :=
          Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ Submodule.subset_span ⟨⟨i.1, by omega⟩, rfl⟩
        by_cases hjt1 : j < t + 1
        · exact hsub (ihspan (fA.pow_apply_mem_krylovSubspace r₀ hjt1))
        · obtain rfl : j = t + 1 := by have : j < t + 2 := hj; omega
          have hmem : ∀ l ≤ t + 1, WithLp.toLp 2 (plssResSeq A A⁻¹ A b.ofLp x₀.ofLp l).r ∈ S :=
            fun l hl ↦ Submodule.subset_span ⟨⟨l, by omega⟩, by simp only [s]; rw [(heq l).2.2.2]⟩
          have hmap_r : ∀ i : Fin (t + 1), fA (WithLp.toLp 2 (s i.1).r) ∈ S := fun i ↦ by
            have hγi : plssResStepCoeff A A⁻¹ A b.ofLp x₀.ofLp i.1 ≠ 0 :=
              hprops.2.2.1 i.1 (by omega)
            have hAi : A⁻¹ *ᵥ (Aᵀ *ᵥ (plssResSeq A A⁻¹ A b.ofLp x₀.ofLp i.1).r) =
                (plssResSeq A A⁻¹ A b.ofLp x₀.ofLp i.1).r := by
              rw [hA_symm.eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_det,
                Matrix.one_mulVec]
            rw [htoLp_mul, (heq i.1).2.2.2, ← hAi]
            cases hi0 : i.1 with
            | zero =>
              rw [plssResSeq_w_zero _ _ _ _ _ (hi0 ▸ hγi), Matrix.mulVec_smul, plssResSeq_mulVec_p]
              exact Submodule.smul_mem _ _
                (Submodule.sub_mem _ (hmem 0 (by omega)) (hmem 1 (by omega)))
            | succ i' =>
              rw [plssResSeq_w_succ _ _ _ _ _ i' (hi0 ▸ hγi), Matrix.mulVec_smul, Matrix.mulVec_sub,
                Matrix.mulVec_smul, plssResSeq_mulVec_p, plssResSeq_mulVec_p]
              exact Submodule.smul_mem _ _ (Submodule.sub_mem _
                (Submodule.sub_mem _ (hmem (i' + 1) (by omega)) (hmem (i' + 2) (by omega)))
                (Submodule.smul_mem _ _ (Submodule.sub_mem _
                  (hmem i' (by omega)) (hmem (i' + 1) (by omega)))))
          have hle_map : (Submodule.span ℝ
              (Set.range fun i : Fin (t + 1) ↦ WithLp.toLp 2 (s i.1).r)).map fA ≤ S := by
            rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hmap_r i
          change (fA ^ (t + 1)) r₀ ∈ S
          rw [show (fA ^ (t + 1)) r₀ = fA ((fA ^ t) r₀) by rw [pow_succ']; rfl]
          exact hle_map (Submodule.mem_map_of_mem
            (ihspan (fA.pow_apply_mem_krylovSubspace r₀ (Nat.lt_succ_self t))))
      exact ⟨hx2_mem, fun _ ↦ hp2_mem, hr2_mem, hspan2⟩

/-- **Equivalence of `plssAlg2Seq` with Conjugate Gradients (`Matrix.cgIterate`):** for positive
definite `A : Matrix n n ℝ`, `b x₀ : EuclideanSpace ℝ n`, and every step `k` prior to residual
vanishing (`∀ j < k, r_j ≠ 0`), `plssAlg2Seq` coincides with `A.cgIterate b x₀ k`. -/
theorem plssAlg2Seq_eq_cgIterate [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosDef)
    (b x₀ : EuclideanSpace ℝ n) (k : ℕ)
    (hr : ∀ j < k, (plssAlg2Seq A b.ofLp x₀.ofLp j).r ≠ 0) :
    WithLp.toLp 2 (plssAlg2Seq A b.ofLp x₀.ofLp k).x = A.cgIterate b x₀ k ∧
      WithLp.toLp 2 (plssAlg2Seq A b.ofLp x₀.ofLp k).r =
        b - A.toEuclideanLin (A.cgIterate b x₀ k) := by
  have hA_symm : A.IsSymm := by
    simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hb_cons : ∃ xStar : n → ℝ, A *ᵥ xStar = b.ofLp := ⟨A⁻¹ *ᵥ b.ofLp, by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_det, Matrix.one_mulVec]⟩
  have heq := plssAlg2Seq_eq_plssResSeq hA_symm hA.isUnit b.ofLp x₀.ofLp
  have hnb := plssResSeq_nonBreakdown_of_posDef hA rfl hb_cons x₀.ofLp k
    fun j hj ↦ (heq j).2.2.2 ▸ hr j hj
  have hprops := plssResSeq_properties hA_symm hA.isUnit rfl A b.ofLp x₀.ofLp k
    (fun h ↦ (hnb.1 h).ne')
    (fun j hj1 hj2 ↦ ⟨(hnb.2 j hj1 hj2).1.ne', (hnb.2 j hj1 hj2).2.ne'⟩)
  obtain ⟨hx_mem, _, _, hspan⟩ := plssAlg2Seq_krylov_props hA b x₀ k hr
  have hr_eq_lin : WithLp.toLp 2 (plssAlg2Seq A b.ofLp x₀.ofLp k).r =
      b - A.toEuclideanLin (WithLp.toLp 2 (plssAlg2Seq A b.ofLp x₀.ofLp k).x) := by
    apply WithLp.ofLp_injective 2; ext i
    rw [plssAlg2Seq_residual hA_symm, residual_def]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have horth : ∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k,
      ⟪b - A.toEuclideanLin (WithLp.toLp 2 (plssAlg2Seq A b.ofLp x₀.ofLp k).x), w⟫_ℝ = 0 := by
    intro w hw; rw [← hr_eq_lin]
    refine Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by rw [inner_add_right, hu, hv, add_zero])
      (fun a u _ hu ↦ by rw [inner_smul_right, hu, mul_zero]) (hspan hw)
    rw [← hj, PiLp.inner_apply]
    have hdot : (plssAlg2Seq A b.ofLp x₀.ofLp j.1).r ⬝ᵥ
        (plssAlg2Seq A b.ofLp x₀.ofLp k).r = 0 := by
      rw [(heq j.1).2.2.2, (heq k).2.2.2]; exact hprops.1 k le_rfl j.1 j.2
    simpa [dotProduct, Real.inner_apply] using hdot
  have hcg := ((Matrix.existsUnique_cgIterate_orthog hA b x₀ k).2
    (WithLp.toLp 2 (plssAlg2Seq A b.ofLp x₀.ofLp k).x) hx_mem).2.mp horth
  exact ⟨hcg, hr_eq_lin.trans (by rw [hcg])⟩

/-- **Post-termination agreement with `Matrix.cgIterate`:** if `plssAlg2Seq` reaches exact residual
`r_{k₀} = 0` at step `k₀`, then `x_{k₀} = A⁻¹ b = A.cgIterate b x₀ k` for all `k ≥ k₀`. -/
theorem plssAlg2Seq_terminated_eq_cgIterate [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosDef) (b x₀ : EuclideanSpace ℝ n) {k₀ k : ℕ}
    (hr_pos : ∀ j < k₀, (plssAlg2Seq A b.ofLp x₀.ofLp j).r ≠ 0)
    (hr_zero : (plssAlg2Seq A b.ofLp x₀.ofLp k₀).r = 0) (hk : k₀ ≤ k) :
    WithLp.toLp 2 (plssAlg2Seq A b.ofLp x₀.ofLp k₀).x = A.cgIterate b x₀ k ∧
      A.cgIterate b x₀ k = A⁻¹.toEuclideanLin b := by
  have hA_symm : A.IsSymm := by
    simpa only [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hAx : A *ᵥ (plssAlg2Seq A b.ofLp x₀.ofLp k₀).x = b.ofLp :=
    (residual_eq_zero_iff A b.ofLp _).mp
      ((plssAlg2Seq_residual hA_symm b.ofLp x₀.ofLp k₀).symm.trans hr_zero)
  have hx_star : WithLp.toLp 2 (plssAlg2Seq A b.ofLp x₀.ofLp k₀).x = A⁻¹.toEuclideanLin b := by
    apply WithLp.ofLp_injective 2; ext i
    have hmul := congrArg (A⁻¹ *ᵥ ·) hAx
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA_det, Matrix.one_mulVec] at hmul
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrFun hmul i
  have hx_mem : A⁻¹.toEuclideanLin b - x₀ ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k := by
    rw [← hx_star]
    exact Module.End.krylovSubspace_mono _ _ hk (plssAlg2Seq_krylov_props hA b x₀ k₀ hr_pos).1
  have horth : ∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k,
      ⟪b - A.toEuclideanLin (A⁻¹.toEuclideanLin b), w⟫_ℝ = 0 := fun w _ ↦ by
    have hAb : A.toEuclideanLin (A⁻¹.toEuclideanLin b) = b := by
      apply WithLp.ofLp_injective 2; ext i
      have h1 : (A *ᵥ (A⁻¹ *ᵥ b.ofLp)) i = b.ofLp i := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_det, Matrix.one_mulVec]
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h1
    rw [hAb, sub_self, inner_zero_left]
  have hcg := ((Matrix.existsUnique_cgIterate_orthog hA b x₀ k).2
    (A⁻¹.toEuclideanLin b) hx_mem).2.mp horth
  exact ⟨hx_star.trans hcg, hcg.symm⟩

/-- **Zero-`ω` characterization:** `ω_k = r_k ⬝ᵥ r_k = 0` holds if and only if the residual `r_k`
has already vanished (`r_k = 0`). -/
theorem plssAlg2Seq_omega_eq_zero_iff [Fintype n] (A : Matrix n n ℝ) (b x₀ : n → ℝ) (k : ℕ) :
    (plssAlg2Seq A b x₀ k).r ⬝ᵥ (plssAlg2Seq A b x₀ k).r = 0 ↔
      (plssAlg2Seq A b x₀ k).r = 0 :=
  dotProduct_self_eq_zero

/-- **Indefinite `β` denominator breakdown characterization:** for any symmetric matrix
`A : Matrix n n ℝ`, nonzero residual `r_k ≠ 0`, `θ_k = p_k ⬝ᵥ v_k`, `φ_k = (Aᵀ *ᵥ r_k) ⬝ᵥ r_k`, and
`ω_k = r_k ⬝ᵥ r_k`, the denominator `θ_k * φ_k / (ω_k * ω_k) - 1` vanishes if and only if
`(p_k ⬝ᵥ (A *ᵥ p_k)) * (r_k ⬝ᵥ (A *ᵥ r_k)) = (r_k ⬝ᵥ r_k) ^ 2`. -/
theorem plssAlg2Seq_beta_denom_eq_zero_iff [Fintype n] {A : Matrix n n ℝ}
    (hA_symm : A.IsSymm) (b x₀ : n → ℝ) {k : ℕ}
    (hr : (plssAlg2Seq A b x₀ k).r ≠ 0) :
    let s := plssAlg2Seq A b x₀ k
    let θ := s.p ⬝ᵥ s.v; let φ := (Aᵀ *ᵥ s.r) ⬝ᵥ s.r; let ω := s.r ⬝ᵥ s.r
    θ * φ / (ω * ω) - 1 = 0 ↔
      (s.p ⬝ᵥ (A *ᵥ s.p)) * (s.r ⬝ᵥ (A *ᵥ s.r)) = (s.r ⬝ᵥ s.r) ^ 2 := by
  intro s θ φ ω
  have hv : s.v = A *ᵥ s.p := (plssAlg2Seq_v_and_residual_of_symm hA_symm b x₀ k).1
  have hφ : φ = s.r ⬝ᵥ (A *ᵥ s.r) := by
    dsimp only [φ]; rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec]
  have hω2 : ω * ω ≠ 0 := mul_ne_zero (mt dotProduct_self_eq_zero.mp hr)
    (mt dotProduct_self_eq_zero.mp hr)
  rw [show θ = s.p ⬝ᵥ s.v from rfl, hv, hφ, sub_eq_zero, div_eq_one_iff_eq hω2, sq ω]

/-- **Restart non-degeneracy after a `β`-denominator breakdown:** whenever a step-`k` denominator
breakdown `(p_k ⬝ᵥ (A *ᵥ p_k)) * (r_k ⬝ᵥ (A *ᵥ r_k)) = (r_k ⬝ᵥ r_k) ^ 2` occurs at a nonzero
residual `r_k ≠ 0` for symmetric `A`, restarting `plssAlg2Seq` from `x_k` has nonzero step-1
denominator `(Aᵀ *ᵥ r_0') ⬝ᵥ r_0' ≠ 0`. -/
theorem plssAlg2Seq_restart_phi_ne_zero_of_beta_denom_zero [Fintype n] {A : Matrix n n ℝ}
    (hA_symm : A.IsSymm) (b x₀ : n → ℝ) {k : ℕ}
    (hr : (plssAlg2Seq A b x₀ k).r ≠ 0)
    (hdeg : let s := plssAlg2Seq A b x₀ k
      (s.p ⬝ᵥ (A *ᵥ s.p)) * (s.r ⬝ᵥ (A *ᵥ s.r)) = (s.r ⬝ᵥ s.r) ^ 2) :
    let s := plssAlg2Seq A b x₀ k
    (Aᵀ *ᵥ (plssAlg2Seq A b s.x 0).r) ⬝ᵥ (plssAlg2Seq A b s.x 0).r ≠ 0 := by
  intro s
  have hr_eq : (plssAlg2Seq A b s.x 0).r = s.r := by
    rw [plssAlg2Seq_zero]
    exact (plssAlg2Seq_residual hA_symm b x₀ k).symm
  have hω2 : (s.r ⬝ᵥ s.r) ^ 2 ≠ 0 := pow_ne_zero 2 (mt dotProduct_self_eq_zero.mp hr)
  have hrAr : s.r ⬝ᵥ (A *ᵥ s.r) ≠ 0 := right_ne_zero_of_mul (hdeg.symm ▸ hω2)
  rw [hr_eq, dotProduct_comm, Matrix.dotProduct_transpose_mulVec]
  simpa only [dotProduct_comm] using hrAr

end Algorithm2And3

/-! ### 3. Concrete SPD and Symmetric Indefinite Witnesses -/

section Witnesses

private lemma diagonal_isUnit_of_forall_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) : IsUnit (Matrix.diagonal d) := by
  refine ⟨⟨Matrix.diagonal d, Matrix.diagonal (fun i ↦ (d i)⁻¹), ?_, ?_⟩, rfl⟩ <;>
    · rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases h : i = j
      · subst h; simp [hd i]
      · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

private lemma finTwo_diag_mulVec (a c x y : ℝ) :
    Matrix.diagonal ![a, c] *ᵥ ![x, y] = ![a * x, c * y] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]

private lemma finTwo_dot (a b c d : ℝ) : (![a, b] : Fin 2 → ℝ) ⬝ᵥ ![c, d] = a * c + b * d := by
  simp [dotProduct, Fin.sum_univ_two]

private lemma finThree_diag_mulVec (a b c x y z : ℝ) :
    Matrix.diagonal ![a, b, c] *ᵥ ![x, y, z] = ![a * x, b * y, c * z] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]

private lemma finThree_dot (a b c x y z : ℝ) :
    (![a, b, c] : Fin 3 → ℝ) ⬝ᵥ ![x, y, z] = a * x + b * y + c * z := by
  simp [dotProduct, Fin.sum_univ_three]

/-- Non-degenerate SPD `Fin 2` witness verifying `plssAlg1Seq`, `plssAlg2Seq`, and Conjugate
Gradient equivalence on `A = diagonal ![1, 2]`, `b = ![1, 1]`, `x₀ = 0`. -/
theorem plssAlg12_spd_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let b : Fin 2 → ℝ := ![1, 1]; let x₀ : Fin 2 → ℝ := 0
    A.PosDef ∧ A ≠ 1 ∧
      (plssAlg1Seq A b x₀ 2).r = 0 ∧ (plssAlg1Seq A b x₀ 2).x = ![1, 1 / 2] ∧
      (plssAlg2Seq A b x₀ 2).r = 0 ∧ (plssAlg2Seq A b x₀ 2).x = ![1, 1 / 2] ∧
      WithLp.toLp 2 (plssAlg2Seq A b x₀ 2).x =
        A.cgIterate (WithLp.toLp 2 b) (WithLp.toLp 2 x₀) 2 := by
  intro A b x₀
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hA_ne : A ≠ 1 := fun h ↦ by have h11 := congrFun (congrFun h 1) 1; simp [A] at h11
  have hA_tr : Aᵀ = A := Matrix.diagonal_transpose _
  have hr0 : residual A b x₀ = ![1, 1] := by simp [residual_def, b, x₀]
  have hy0 : A *ᵥ ![1, 1] = ![1, 2] := by
    dsimp only [A]; rw [finTwo_diag_mulVec]; ext i; fin_cases i <;> norm_num
  have ha1_1 : plssAlg1Seq A b x₀ 1 =
      ⟨![2 / 9, 4 / 9], ![2 / 9, 8 / 9], ![2 / 9, 8 / 9], ![7 / 9, -7 / 9]⟩ := by
    rw [plssAlg1Seq_one]; dsimp only; rw [hr0, hA_tr, hy0]
    have hw0 : A *ᵥ ![1, 2] = ![1, 4] := by
      dsimp only [A]; rw [finTwo_diag_mulVec]; ext i; fin_cases i <;> norm_num
    rw [hw0, finTwo_dot, finTwo_dot, residual_def]
    have hmul1 : A *ᵥ (((1 * 1 + 1 * 1) / (1 * 1 + 2 * 4) : ℝ) • (![1, 4] : Fin 2 → ℝ)) =
        ![2 / 9, 16 / 9] := by
      rw [Matrix.mulVec_smul]; dsimp only [A]; rw [finTwo_diag_mulVec]
      ext i; fin_cases i <;> norm_num
    ext i <;> fin_cases i <;> simp only [x₀, zero_add, hmul1, b, Pi.smul_apply, Pi.sub_apply] <;>
      norm_num
  have ha1_2 : (plssAlg1Seq A b x₀ 2).r = 0 ∧ (plssAlg1Seq A b x₀ 2).x = ![1, 1 / 2] := by
    rw [plssAlg1Seq_add_two, ha1_1]; dsimp only; rw [hA_tr]
    have hy1 : A *ᵥ ![7 / 9, -7 / 9] = ![7 / 9, -14 / 9] := by
      dsimp only [A]; rw [finTwo_diag_mulVec]; ext i; fin_cases i <;> norm_num
    have hw1 : A *ᵥ ![7 / 9, -14 / 9] = ![7 / 9, -28 / 9] := by
      dsimp only [A]; rw [finTwo_diag_mulVec]; ext i; fin_cases i <;> norm_num
    have hθ1 : (![2 / 9, 8 / 9] : Fin 2 → ℝ) ⬝ᵥ ![2 / 9, 4 / 9] = 4 / 9 := by
      rw [finTwo_dot]; norm_num
    have hφ1 : (![7 / 9, -14 / 9] : Fin 2 → ℝ) ⬝ᵥ ![7 / 9, -28 / 9] = 49 / 9 := by
      rw [finTwo_dot]; norm_num
    have hω1 : (![7 / 9, -7 / 9] : Fin 2 → ℝ) ⬝ᵥ ![7 / 9, -7 / 9] = 98 / 81 := by
      rw [finTwo_dot]; norm_num
    rw [hy1, hw1, hθ1, hφ1, hω1, plssResBeta_eq (by norm_num), plssResGamma_eq (by norm_num)]
    have hx2 : (![2 / 9, 8 / 9] : Fin 2 → ℝ) +
        (((98 / 81 : ℝ) ^ 2 / (4 / 9 * (49 / 9) - (98 / 81) ^ 2)) • (![2 / 9, 8 / 9] : Fin 2 → ℝ) +
          (((4 / 9 : ℝ) * (98 / 81) / (4 / 9 * (49 / 9) - (98 / 81) ^ 2)) •
            (![7 / 9, -28 / 9] : Fin 2 → ℝ))) = ![1, 1 / 2] := by
      ext i; fin_cases i <;> norm_num
    refine ⟨?_, hx2⟩
    rw [hx2, residual_eq_zero_iff]; dsimp only [A, b]; rw [finTwo_diag_mulVec]
    ext i; fin_cases i <;> norm_num
  have ha2_1 : plssAlg2Seq A b x₀ 1 =
      ⟨![2 / 3, 4 / 3], ![2 / 3, 2 / 3], ![2 / 3, 2 / 3], ![1 / 3, -1 / 3]⟩ := by
    rw [plssAlg2Seq_one]; dsimp only
    rw [hr0, hA_tr, hy0, finTwo_dot, finTwo_dot, Matrix.mulVec_smul, hy0]
    ext i <;> fin_cases i <;> norm_num [x₀]
  have ha2_0_ne : (plssAlg2Seq A b x₀ 0).r ≠ 0 := by
    rw [plssAlg2Seq_zero, hr0]; intro h; have h0 := congrFun h 0; norm_num at h0
  have ha2_1_ne : (plssAlg2Seq A b x₀ 1).r ≠ 0 := by
    rw [ha2_1]; intro h; have h0 := congrFun h 0; norm_num at h0
  have ha2_2 : (plssAlg2Seq A b x₀ 2).r = 0 ∧ (plssAlg2Seq A b x₀ 2).x = ![1, 1 / 2] := by
    rw [plssAlg2Seq_add_two, ha2_1]; dsimp only; rw [hA_tr]
    have hy1 : A *ᵥ ![1 / 3, -1 / 3] = ![1 / 3, -2 / 3] := by
      dsimp only [A]; rw [finTwo_diag_mulVec]; ext i; fin_cases i <;> norm_num
    rw [hy1, finTwo_dot, finTwo_dot, finTwo_dot,
      plssResBeta_eq (by norm_num), plssResGamma_eq (by norm_num)]
    constructor <;> ext i <;> fin_cases i <;> norm_num
  have hcg := (plssAlg2Seq_eq_cgIterate hA (WithLp.toLp 2 b) (WithLp.toLp 2 x₀) 2
    fun j hj ↦ by rcases j with _ | _ | _ <;> [exact ha2_0_ne; exact ha2_1_ne; omega]).1
  exact ⟨hA, hA_ne, ha1_2.1, ha1_2.2, ha2_2.1, ha2_2.2, hcg⟩

/-- Concrete symmetric indefinite `Fin 2` convergence witness for `plssAlg2Seq`: for
`A = diagonal ![2, -1]`, `b = ![2, 1]`, `x₀ = 0`, `A` is symmetric invertible and indefinite, and
`plssAlg2Seq` converges in 2 steps to `x₂ = ![1, -1]` (`r₂ = 0`). -/
theorem plssAlg3_indefinite_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, -1]
    let b : Fin 2 → ℝ := ![2, 1]; let x₀ : Fin 2 → ℝ := 0
    A.IsSymm ∧ IsUnit A ∧ ¬ A.PosSemidef ∧ ¬ (-A).PosSemidef ∧
      (plssAlg2Seq A b x₀ 2).r = 0 ∧ (plssAlg2Seq A b x₀ 2).x = ![1, -1] ∧
      A *ᵥ (plssAlg2Seq A b x₀ 2).x = b := by
  intro A b x₀
  have hA_tr : Aᵀ = A := Matrix.diagonal_transpose _
  have hnot_psd : ¬ A.PosSemidef := fun h ↦ by
    have hnn := h.dotProduct_mulVec_nonneg ![0, 1]
    simp only [star_trivial] at hnn
    dsimp only [A] at hnn; rw [finTwo_diag_mulVec, finTwo_dot] at hnn; norm_num at hnn
  have hnot_nsd : ¬ (-A).PosSemidef := fun h ↦ by
    have hnn := h.dotProduct_mulVec_nonneg ![1, 0]
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at hnn
    dsimp only [A] at hnn; rw [finTwo_diag_mulVec, finTwo_dot] at hnn; norm_num at hnn
  have hr0 : residual A b x₀ = ![2, 1] := by simp [residual_def, b, x₀]
  have hy0 : A *ᵥ ![2, 1] = ![4, -1] := by
    dsimp only [A]; rw [finTwo_diag_mulVec]; ext i; fin_cases i <;> norm_num
  have hs1 : plssAlg2Seq A b x₀ 1 =
      ⟨![20 / 7, -5 / 7], ![10 / 7, 5 / 7], ![10 / 7, 5 / 7], ![-6 / 7, 12 / 7]⟩ := by
    rw [plssAlg2Seq_one]; dsimp only
    rw [hr0, hA_tr, hy0, finTwo_dot, finTwo_dot, Matrix.mulVec_smul, hy0]
    ext i <;> fin_cases i <;> norm_num [x₀]
  have hs2 : (plssAlg2Seq A b x₀ 2).r = 0 ∧ (plssAlg2Seq A b x₀ 2).x = ![1, -1] := by
    rw [plssAlg2Seq_add_two, hs1]; dsimp only; rw [hA_tr]
    have hy1 : A *ᵥ ![-6 / 7, 12 / 7] = ![-12 / 7, -12 / 7] := by
      dsimp only [A]; rw [finTwo_diag_mulVec]; ext i; fin_cases i <;> norm_num
    rw [hy1, finTwo_dot, finTwo_dot, finTwo_dot,
      plssResBeta_eq (by norm_num), plssResGamma_eq (by norm_num)]
    constructor <;> ext i <;> fin_cases i <;> norm_num
  have hAx : A *ᵥ (plssAlg2Seq A b x₀ 2).x = b := by
    rw [hs2.2]; dsimp only [A, b]; rw [finTwo_diag_mulVec]; ext i; fin_cases i <;> norm_num
  exact ⟨Matrix.isSymm_diagonal _,
    diagonal_isUnit_of_forall_ne_zero _ (fun i ↦ by fin_cases i <;> norm_num),
    hnot_psd, hnot_nsd, hs2.1, hs2.2, hAx⟩

/-- Concrete step-1 indefinite breakdown witness for `plssAlg2Seq` on `Fin 2`: with
`A = diagonal ![1, -1]`, `b = ![1, 1]`, `x₀ = 0`, `r₀ ≠ 0` yet `φ₀ = (Aᵀ *ᵥ r₀) ⬝ᵥ r₀ = 0`. -/
theorem plssAlg3_indefinite_step1_breakdown_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let b : Fin 2 → ℝ := ![1, 1]; let x₀ : Fin 2 → ℝ := 0
    let s₀ := plssAlg2Seq A b x₀ 0
    A.IsSymm ∧ IsUnit A ∧ ¬ A.PosSemidef ∧ s₀.r ≠ 0 ∧ (Aᵀ *ᵥ s₀.r) ⬝ᵥ s₀.r = 0 := by
  intro A b x₀ s₀
  have hnot_psd : ¬ A.PosSemidef := fun h ↦ by
    have hnn := h.dotProduct_mulVec_nonneg ![0, 1]
    simp only [star_trivial] at hnn
    dsimp only [A] at hnn; rw [finTwo_diag_mulVec, finTwo_dot] at hnn; norm_num at hnn
  have hr0 : s₀.r = ![1, 1] := by simp [s₀, residual_def, b, x₀]
  have hr0_ne : s₀.r ≠ 0 := by rw [hr0]; intro h; have h0 := congrFun h 0; norm_num at h0
  have hφ0 : (Aᵀ *ᵥ s₀.r) ⬝ᵥ s₀.r = 0 := by
    rw [hr0, show Aᵀ = A from Matrix.diagonal_transpose _]
    dsimp only [A]; rw [finTwo_diag_mulVec, finTwo_dot]; norm_num
  exact ⟨Matrix.isSymm_diagonal _,
    diagonal_isUnit_of_forall_ne_zero _ (fun i ↦ by fin_cases i <;> norm_num),
    hnot_psd, hr0_ne, hφ0⟩

/-- Concrete step-2 indefinite breakdown witness for `plssAlg2Seq` on `Fin 3`: with
`A = diagonal ![1, 2, -1]`, `b = ![18, 3, 2]`, `x₀ = 0`, step 1 succeeds (`φ₀ = 338 ≠ 0`,
`r₁ ≠ 0`), yet `(p₁ ⬝ᵥ (A *ᵥ p₁)) * (r₁ ⬝ᵥ (A *ᵥ r₁)) = (r₁ ⬝ᵥ r₁) ^ 2` and the denominator of
`β₁` vanishes. -/
theorem plssAlg3_indefinite_step2_breakdown_fin_three :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, -1]
    let b : Fin 3 → ℝ := ![18, 3, 2]; let x₀ : Fin 3 → ℝ := 0
    let s₀ := plssAlg2Seq A b x₀ 0; let s₁ := plssAlg2Seq A b x₀ 1
    A.IsSymm ∧ IsUnit A ∧ ¬ A.PosSemidef ∧
      (Aᵀ *ᵥ s₀.r) ⬝ᵥ s₀.r ≠ 0 ∧ s₁.r ≠ 0 ∧
      (s₁.p ⬝ᵥ (A *ᵥ s₁.p)) * (s₁.r ⬝ᵥ (A *ᵥ s₁.r)) = (s₁.r ⬝ᵥ s₁.r) ^ 2 ∧
      (s₁.p ⬝ᵥ s₁.v) * ((Aᵀ *ᵥ s₁.r) ⬝ᵥ s₁.r) / ((s₁.r ⬝ᵥ s₁.r) * (s₁.r ⬝ᵥ s₁.r)) - 1 = 0 := by
  intro A b x₀ s₀ s₁
  have hA_symm : A.IsSymm := Matrix.isSymm_diagonal _
  have hA_tr : Aᵀ = A := Matrix.diagonal_transpose _
  have hA_unit : IsUnit A :=
    diagonal_isUnit_of_forall_ne_zero _ (fun i ↦ by fin_cases i <;> norm_num)
  have hnot_psd : ¬ A.PosSemidef := fun h ↦ by
    have hnn := h.dotProduct_mulVec_nonneg ![0, 0, 1]
    simp only [star_trivial] at hnn
    dsimp only [A] at hnn; rw [finThree_diag_mulVec, finThree_dot] at hnn; norm_num at hnn
  have hr0 : s₀.r = ![18, 3, 2] := by simp [s₀, residual_def, b, x₀]
  have hy0 : A *ᵥ ![18, 3, 2] = ![18, 6, -2] := by
    dsimp only [A]; rw [finThree_diag_mulVec]; ext i; fin_cases i <;> norm_num
  have hφ0 : (Aᵀ *ᵥ s₀.r) ⬝ᵥ s₀.r = 338 := by
    rw [hr0, hA_tr, hy0, finThree_dot]; norm_num
  have hs1 : s₁ = ⟨(337 / 338 : ℝ) • ![18, 6, -2], (337 / 338 : ℝ) • ![18, 3, 2],
      (337 / 338 : ℝ) • ![18, 3, 2], ![9 / 169, -504 / 169, 675 / 169]⟩ := by
    change plssAlg2Seq A b x₀ 1 = _; rw [plssAlg2Seq_one]; dsimp only
    rw [show residual A b x₀ = ![18, 3, 2] from hr0, hA_tr, hy0, finThree_dot, finThree_dot,
      Matrix.mulVec_smul, hy0]
    ext i <;> fin_cases i <;> norm_num [x₀]
  have hr1_ne : s₁.r ≠ 0 := by rw [hs1]; intro h; have h0 := congrFun h 0; norm_num at h0
  have heq_deg : (s₁.p ⬝ᵥ (A *ᵥ s₁.p)) * (s₁.r ⬝ᵥ (A *ᵥ s₁.r)) = (s₁.r ⬝ᵥ s₁.r) ^ 2 := by
    rw [hs1, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hy0,
      finThree_dot]
    dsimp only [A]; rw [finThree_diag_mulVec, finThree_dot, finThree_dot]; norm_num
  exact ⟨hA_symm, hA_unit, hnot_psd, by rw [hφ0]; norm_num, hr1_ne, heq_deg,
    (plssAlg2Seq_beta_denom_eq_zero_iff hA_symm b x₀ hr1_ne).mpr heq_deg⟩

end Witnesses

end Papers.arxiv_2407_00746
