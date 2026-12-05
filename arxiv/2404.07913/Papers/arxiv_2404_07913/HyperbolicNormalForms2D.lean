module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Agrachev, Bettina Kazandjian,
   "Optimal Control for Linear Systems with L1-norm cost", arXiv:2404.07913,
   https://arxiv.org/abs/2404.07913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2404_07913.FiniteHorizon
public import Papers.arxiv_2404_07913.Uniqueness

import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Dimensional Hyperbolic Systems: Normal Forms, Basis Transport, and Two-Branch Switching

Formalization of the real normal-form reduction, basis-change transport, two-dimensional Kalman
controllability criteria, exponential ODE comparison, and shared two-branch switching structure
for Section 4.2 (`\subsection{Hyperbolic systems}`, lines 656–737 and 818–845) of Andrei Agrachev
and Bettina Kazandjian, *Optimal Control for Linear Systems with $L^1$-norm Cost*,
`arXiv:2404.07913`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2404.07913».diagMat2`, `Papers.«arxiv-2404.07913».shearMat2`,
  `Papers.«arxiv-2404.07913».spiralMat2`, `Papers.«arxiv-2404.07913».colVec2`:
  canonical $2 \times 2$ real normal-form matrices and single-input column vectors.
- `Papers.«arxiv-2404.07913».exists_similarity_fin_two`,
  `Papers.«arxiv-2404.07913».exists_similarity_fin_two_of_neg_isHurwitzStable`:
  classification of $2 \times 2$ real matrices up to similarity and specialization to positive
  real-part eigenvalues (`L1.tex:658–673`).
- `Papers.«arxiv-2404.07913».stateTrajectory_conj`,
  `Papers.«arxiv-2404.07913».mem_attainableSet_conj_iff`,
  `Papers.«arxiv-2404.07913».optCostFinite_conj`,
  `Papers.«arxiv-2404.07913».mem_attainableSetInf_conj_iff`,
  `Papers.«arxiv-2404.07913».optCostInf_conj`,
  `Papers.«arxiv-2404.07913».isOptimalFinite_conj_iff`,
  `Papers.«arxiv-2404.07913».isControllable_conj_iff`,
  `Papers.«arxiv-2404.07913».isControllable_fin_two_col_iff`:
  basis-change invariance of trajectories, attainable sets, optimal costs, and 2D Kalman test.
- `Papers.«arxiv-2404.07913».IsTwoBranchSwitchControl`,
  `Papers.«arxiv-2404.07913».exists_twoBranchSwitch_of_isOptimalFinite_fun`:
  abstract finite-switch bang-off-bang structure theorem for Propositions 7 and 8
  (`L1.tex:703–737, 818–845`).
- `Papers.«arxiv-2404.07913».exp_smul_eq_of_hasDerivAt`,
  `Papers.«arxiv-2404.07913».integral_exp_neg_mul`:
  shared ODE exponential and scalar exponential integral helpers.

## Source correspondence

Formalizes the shared normal-form, basis-change, and switching-function machinery of Section 4.2
(`L1.tex:656–737, 818–845`) of `L1.tex`.

## Formalization notes

None in this foundational reduction module; case-specific typographical notes are recorded in
`Papers/arxiv-2404.07913/HyperbolicDiag2D.lean`,
`Papers/arxiv-2404.07913/HyperbolicShear2D.lean`, and
`Papers/arxiv-2404.07913/HyperbolicSpiral2D.lean`.
-/

public section

open Filter MeasureTheory NormedSpace Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_07913

/-! ### Canonical `2 × 2` Matrices and Real Similarity Classification (`L1.tex:658–677`) -/

section NormalForms2D

/-- Canonical `2 × 2` diagonal matrix `diag(lam₁, lam₂)`. -/
@[expose] def diagMat2 (lam₁ lam₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then lam₁ else if i = 1 ∧ j = 1 then lam₂ else 0

/-- Definitional unfolding of `diagMat2`. -/
theorem diagMat2_def (lam₁ lam₂ : ℝ) :
    diagMat2 lam₁ lam₂ =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then lam₁ else if i = 1 ∧ j = 1 then lam₂ else 0 :=
  rfl

/-- Entrywise evaluation of `diagMat2`. -/
@[simp]
theorem diagMat2_apply (lam₁ lam₂ : ℝ) (i j : Fin 2) :
    diagMat2 lam₁ lam₂ i j =
      if i = 0 ∧ j = 0 then lam₁ else if i = 1 ∧ j = 1 then lam₂ else 0 :=
  rfl

/-- Canonical `2 × 2` upper-triangular Jordan block `[[lam, 1], [0, lam]]`. -/
@[expose] def shearMat2 (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then lam else if i = 0 ∧ j = 1 then 1 else 0

/-- Definitional unfolding of `shearMat2`. -/
theorem shearMat2_def (lam : ℝ) :
    shearMat2 lam =
      Matrix.of fun i j ↦ if i = j then lam else if i = 0 ∧ j = 1 then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `shearMat2`. -/
@[simp]
theorem shearMat2_apply (lam : ℝ) (i j : Fin 2) :
    shearMat2 lam i j = if i = j then lam else if i = 0 ∧ j = 1 then 1 else 0 :=
  rfl

/-- Canonical `2 × 2` real rotation-scaling matrix `[[α, β], [-β, α]]`. -/
@[expose] def spiralMat2 (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = j then α else if i = 0 ∧ j = 1 then β else if i = 1 ∧ j = 0 then -β else 0

/-- Definitional unfolding of `spiralMat2`. -/
theorem spiralMat2_def (α β : ℝ) :
    spiralMat2 α β = Matrix.of fun i j ↦
      if i = j then α else if i = 0 ∧ j = 1 then β else if i = 1 ∧ j = 0 then -β else 0 :=
  rfl

/-- Entrywise evaluation of `spiralMat2`. -/
@[simp]
theorem spiralMat2_apply (α β : ℝ) (i j : Fin 2) :
    spiralMat2 α β i j =
      if i = j then α else if i = 0 ∧ j = 1 then β else if i = 1 ∧ j = 0 then -β else 0 :=
  rfl

/-- Single-input `2 × 1` column matrix `(b₁, b₂)ᵀ`. -/
@[expose] def colVec2 (b₁ b₂ : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then b₁ else b₂

/-- Definitional unfolding of `colVec2`. -/
theorem colVec2_def (b₁ b₂ : ℝ) :
    colVec2 b₁ b₂ = Matrix.of fun i _ ↦ if i = 0 then b₁ else b₂ :=
  rfl

/-- Entrywise evaluation of `colVec2`. -/
@[simp]
theorem colVec2_apply (b₁ b₂ : ℝ) (i : Fin 2) (j : Fin 1) :
    colVec2 b₁ b₂ i j = if i = 0 then b₁ else b₂ :=
  rfl

/-- Construct a `2 × 2` matrix from two column vectors `v₁, v₂ : Fin 2 → ℝ`. -/
private def matOfCols2 (v₁ v₂ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then v₁ i else v₂ i

@[simp]
private theorem matOfCols2_apply (v₁ v₂ : Fin 2 → ℝ) (i j : Fin 2) :
    matOfCols2 v₁ v₂ i j = if j = 0 then v₁ i else v₂ i :=
  rfl

private theorem similarity_of_mul_eq {A Q N : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.det ≠ 0) (hmul : A * Q = Q * N) :
    Q⁻¹ * A * Q = N := by
  calc Q⁻¹ * A * Q = Q⁻¹ * (A * Q) := Matrix.mul_assoc Q⁻¹ A Q
    _ = Q⁻¹ * (Q * N) := by rw [hmul]
    _ = (Q⁻¹ * Q) * N := (Matrix.mul_assoc Q⁻¹ Q N).symm
    _ = 1 * N := by rw [Matrix.nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hQ)]
    _ = N := Matrix.one_mul N

/-- Every real `2 × 2` matrix is similar over `ℝ` to one of `diagMat2 lam₁ lam₂`, `shearMat2 lam`,
or `spiralMat2 α β` (`β ≠ 0`) (`L1.tex:658–672`). -/
theorem exists_similarity_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.det ≠ 0 ∧
      ((∃ lam₁ lam₂ : ℝ, Q⁻¹ * A * Q = diagMat2 lam₁ lam₂) ∨
       (∃ lam : ℝ, Q⁻¹ * A * Q = shearMat2 lam) ∨
       (∃ α β : ℝ, β ≠ 0 ∧ Q⁻¹ * A * Q = spiralMat2 α β)) := by
  set a := A 0 0; set b := A 0 1; set c := A 1 0; set d := A 1 1
  set Δ : ℝ := (a - d) ^ 2 + 4 * b * c
  rcases lt_trichotomy 0 Δ with hΔ_pos | hΔ_zero | hΔ_neg
  · set s : ℝ := Real.sqrt Δ
    have hs_sq : s ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
    set lam₁ : ℝ := (a + d + s) / 2
    set lam₂ : ℝ := (a + d - s) / 2
    have hlam₁ : lam₁ ^ 2 - (a + d) * lam₁ + (a * d - b * c) = 0 := by
      dsimp only [lam₁]; linear_combination (1 / 4 : ℝ) * hs_sq
    have hlam₂ : lam₂ ^ 2 - (a + d) * lam₂ + (a * d - b * c) = 0 := by
      dsimp only [lam₂]; linear_combination (1 / 4 : ℝ) * hs_sq
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ_pos
    by_cases hb : b ≠ 0
    · refine ⟨matOfCols2 ![b, lam₁ - a] ![b, lam₂ - a], ?_,
        Or.inl ⟨lam₁, lam₂, similarity_of_mul_eq ?_ ?_⟩⟩
      · rw [Matrix.det_fin_two]; simp only [matOfCols2_apply, Fin.isValue]; norm_num
        have hdet : b * (lam₂ - a) - b * (lam₁ - a) = -b * s := by
          dsimp only [lam₁, lam₂]; ring
        rw [hdet]; exact mul_ne_zero (neg_ne_zero.mpr hb) hs_pos.ne'
      · rw [Matrix.det_fin_two]; simp only [matOfCols2_apply, Fin.isValue]; norm_num
        have hdet : b * (lam₂ - a) - b * (lam₁ - a) = -b * s := by
          dsimp only [lam₁, lam₂]; ring
        rw [hdet]; exact mul_ne_zero (neg_ne_zero.mpr hb) hs_pos.ne'
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        · dsimp only [a, b]; ring
        · dsimp only [a, b]; ring
        · dsimp only [a, b, c, d] at hlam₁ ⊢; linear_combination -hlam₁
        · dsimp only [a, b, c, d] at hlam₂ ⊢; linear_combination -hlam₂
    · rw [not_not] at hb
      by_cases hc : c ≠ 0
      · refine ⟨matOfCols2 ![lam₁ - d, c] ![lam₂ - d, c], ?_,
          Or.inl ⟨lam₁, lam₂, similarity_of_mul_eq ?_ ?_⟩⟩
        · rw [Matrix.det_fin_two]; simp only [matOfCols2_apply, Fin.isValue]; norm_num
          have hdet : (lam₁ - d) * c - (lam₂ - d) * c = c * s := by
            dsimp only [lam₁, lam₂]; ring
          rw [hdet]; exact mul_ne_zero hc hs_pos.ne'
        · rw [Matrix.det_fin_two]; simp only [matOfCols2_apply, Fin.isValue]; norm_num
          have hdet : (lam₁ - d) * c - (lam₂ - d) * c = c * s := by
            dsimp only [lam₁, lam₂]; ring
          rw [hdet]; exact mul_ne_zero hc hs_pos.ne'
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp only [Matrix.mul_apply, Fin.sum_univ_two, matOfCols2_apply, diagMat2_apply,
              Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
              zero_ne_one, one_ne_zero, and_self, and_false, false_and,
              ↓reduceIte, mul_zero, add_zero, zero_add]
          · dsimp only [a, b, c, d] at hb hlam₁ ⊢; rw [hb] at hlam₁ ⊢; linear_combination -hlam₁
          · dsimp only [a, b, c, d] at hb hlam₂ ⊢; rw [hb] at hlam₂ ⊢; linear_combination -hlam₂
          · dsimp only [c, d]; ring
          · dsimp only [c, d]; ring
      · rw [not_not] at hc
        refine ⟨1, by simp, Or.inl ⟨a, d, ?_⟩⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, hb, hc]
  · set lam : ℝ := (a + d) / 2
    set h : ℝ := (a - d) / 2
    have hquad : h ^ 2 + b * c = 0 := by dsimp only [h]; linear_combination -hΔ_zero / 4
    by_cases hb : b ≠ 0
    · refine ⟨matOfCols2 ![b, -h] ![0, 1], ?_,
        Or.inr (Or.inl ⟨lam, similarity_of_mul_eq ?_ ?_⟩)⟩
      · rw [Matrix.det_fin_two]; simp [hb]
      · rw [Matrix.det_fin_two]; simp [hb]
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        all_goals dsimp only [a, b, c, d, h, lam] at hquad ⊢
        all_goals ring_nf at hquad ⊢
        linarith
    · rw [not_not] at hb
      have hh0 : h = 0 := by
        dsimp only [a, b, c, d, h] at hb hquad ⊢
        rw [hb] at hquad
        nlinarith
      have ha_eq : a = lam := by dsimp only [lam, h] at hh0 ⊢; linarith
      have hd_eq : d = lam := by dsimp only [lam, h] at hh0 ⊢; linarith
      by_cases hc : c ≠ 0
      · refine ⟨matOfCols2 ![0, c] ![1, 0], ?_,
          Or.inr (Or.inl ⟨lam, similarity_of_mul_eq ?_ ?_⟩)⟩
        · rw [Matrix.det_fin_two]; simp [hc]
        · rw [Matrix.det_fin_two]; simp [hc]
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, ha_eq, hd_eq, hb, a, b, c, d]; ring
      · rw [not_not] at hc
        refine ⟨1, by simp, Or.inl ⟨lam, lam, ?_⟩⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha_eq, hd_eq, hb, hc, a, b, c, d]
  · set α : ℝ := (a + d) / 2
    set h : ℝ := (a - d) / 2
    set β : ℝ := Real.sqrt (-Δ) / 2
    have hβ_pos : 0 < β := div_pos (Real.sqrt_pos.mpr (neg_pos.mpr hΔ_neg)) zero_lt_two
    have hβ_sq : β ^ 2 = -h ^ 2 - b * c := by
      dsimp only [β, h]
      rw [div_pow, Real.sq_sqrt (neg_pos.mpr hΔ_neg).le]
      dsimp only [Δ]; ring
    have hc_ne : c ≠ 0 := by
      intro hc0; rw [hc0, mul_zero, sub_zero] at hβ_sq
      nlinarith [sq_nonneg h, sq_pos_of_pos hβ_pos]
    refine ⟨matOfCols2 ![1, 0] ![-h / β, -c / β], ?_,
      Or.inr (Or.inr ⟨α, β, hβ_pos.ne', similarity_of_mul_eq ?_ ?_⟩)⟩
    · rw [Matrix.det_fin_two]; simp [hc_ne, hβ_pos.ne']
    · rw [Matrix.det_fin_two]; simp [hc_ne, hβ_pos.ne']
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, matOfCols2_apply, spiralMat2_apply,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_ne_one, one_ne_zero, and_self, and_false,
          ↓reduceIte, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
      · dsimp only [a, α, h]; field_simp [hβ_pos.ne']; ring
      · have h1 : a * (-h / β) + b * (-c / β) = β + (-h / β) * α := by
          field_simp [hβ_pos.ne']
          have hbc : b * c = -h ^ 2 - β ^ 2 := by linarith
          dsimp only [a, α, h] at hbc ⊢; linear_combination -hbc
        exact h1
      · dsimp only [c]; field_simp [hβ_pos.ne']
      · dsimp only [c, d, α, h]; field_simp [hβ_pos.ne']; ring

/-- Spectral hyperbolicity of `diagMat2 lam₁ lam₂`. -/
theorem isSpectrallyHyperbolic_diagMat2_iff (lam₁ lam₂ : ℝ) :
    (diagMat2 lam₁ lam₂).IsSpectrallyHyperbolic ↔ lam₁ ≠ 0 ∧ lam₂ ≠ 0 := by
  have hchar : (diagMat2 lam₁ lam₂).charpoly =
      (Polynomial.X - Polynomial.C lam₁) * (Polynomial.X - Polynomial.C lam₂) := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp; ring
  rw [Matrix.isSpectrallyHyperbolic_iff]
  simp_rw [hchar, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, mul_eq_zero,
    sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun h1 ↦ h lam₁ (Or.inl (by simp [h1])) (by simp [h1]),
      fun h2 ↦ h lam₂ (Or.inr (by simp [h2])) (by simp [h2])⟩
  · rintro ⟨h1, h2⟩ z (hz | hz)
    · rw [hz]; simp [h1]
    · rw [hz]; simp [h2]

/-- Spectral hyperbolicity of `shearMat2 lam`. -/
theorem isSpectrallyHyperbolic_shearMat2_iff (lam : ℝ) :
    (shearMat2 lam).IsSpectrallyHyperbolic ↔ lam ≠ 0 := by
  have hchar : (shearMat2 lam).charpoly = (Polynomial.X - Polynomial.C lam) ^ 2 := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp; ring
  rw [Matrix.isSpectrallyHyperbolic_iff]
  simp_rw [hchar, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sq_eq_zero_iff,
    sub_eq_zero]
  exact ⟨fun h h0 ↦ h lam (by simp [h0]) (by simp [h0]), fun h z hz ↦ hz ▸ by simp [h]⟩

/-- Spectral hyperbolicity of `spiralMat2 α β`. -/
theorem isSpectrallyHyperbolic_spiralMat2_iff (α β : ℝ) :
    (spiralMat2 α β).IsSpectrallyHyperbolic ↔ α ≠ 0 := by
  have hchar : (spiralMat2 α β).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (2 * α) * Polynomial.X +
        Polynomial.C (α ^ 2 + β ^ 2) := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp [map_mul, map_ofNat]; ring
  rw [Matrix.isSpectrallyHyperbolic_iff]
  simp_rw [hchar, map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  constructor
  · intro h hα
    have h0 :
        (⟨0, β⟩ : ℂ) ^ 2 - (algebraMap ℝ ℂ) (2 * α) * ⟨0, β⟩ +
          (algebraMap ℝ ℂ) (α ^ 2 + β ^ 2) = 0 := by
      apply Complex.ext <;> simp [hα, sq]
    have h0' :
        (⟨0, β⟩ : ℂ) ^ 2 - (algebraMap ℝ ℂ) 2 * (algebraMap ℝ ℂ) α * ⟨0, β⟩ +
          ((algebraMap ℝ ℂ) α ^ 2 + (algebraMap ℝ ℂ) β ^ 2) = 0 := by
      simpa only [map_mul, map_ofNat, map_add, map_pow] using h0
    exact h ⟨0, β⟩ h0' rfl
  · intro hα z hz
    have hz' : z ^ 2 - ((2 * α : ℝ) : ℂ) * z + ((α ^ 2 + β ^ 2 : ℝ) : ℂ) = 0 := by
      simpa only [← Complex.coe_algebraMap, map_mul, map_ofNat, map_add, map_pow] using hz
    have hre := congrArg Complex.re hz'
    have him := congrArg Complex.im hz'
    simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re, Complex.add_im, Complex.sub_im,
      Complex.mul_im, add_zero, Complex.zero_im] at hre him
    have him' : (2 * z.re - 2 * α) * z.im = 0 := by linarith
    rcases mul_eq_zero.mp him' with hlin | him0
    · have hzre : z.re = α := by linarith
      rwa [hzre]
    · have hsq : (z.re - α) ^ 2 + β ^ 2 = 0 := by
        rw [him0] at hre; nlinarith
      have hzre : z.re = α := by nlinarith [sq_nonneg β]
      rwa [hzre]

/-- If `(-A)` is Hurwitz stable (all eigenvalues of `A` have positive real part), then `A` is
similar over `ℝ` to `diagMat2 lam₁ lam₂` (`0 < lam₁, lam₂`), `shearMat2 lam` (`0 < lam`), or
`spiralMat2 α β` (`0 < α`, `β ≠ 0`) (`L1.tex:658–673`). -/
theorem exists_similarity_fin_two_of_neg_isHurwitzStable {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hhurw : (-A).IsHurwitzStable) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.det ≠ 0 ∧
      ((∃ lam₁ lam₂ : ℝ, 0 < lam₁ ∧ 0 < lam₂ ∧ Q⁻¹ * A * Q = diagMat2 lam₁ lam₂) ∨
       (∃ lam : ℝ, 0 < lam ∧ Q⁻¹ * A * Q = shearMat2 lam) ∨
       (∃ α β : ℝ, 0 < α ∧ β ≠ 0 ∧ Q⁻¹ * A * Q = spiralMat2 α β)) := by
  have hneg := (Matrix.isHurwitzStable_fin_two_iff (-A)).mp hhurw
  have htr : 0 < A.trace := by
    have : (-A).trace = -A.trace := Matrix.trace_neg A
    linarith
  have hdet : 0 < A.det := by
    have : (-A).det = A.det := by
      rw [Matrix.det_neg, Fintype.card_fin]; norm_num
    linarith
  obtain ⟨Q, hQ, hcases⟩ := exists_similarity_fin_two A
  have htr_sim : (Q⁻¹ * A * Q).trace = A.trace := by
    rw [Matrix.trace_mul_comm (Q⁻¹ * A) Q, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ), Matrix.one_mul]
  have hdet_sim : (Q⁻¹ * A * Q).det = A.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      mul_assoc, mul_comm A.det Q.det, ← mul_assoc, inv_mul_cancel₀ hQ, one_mul]
  refine ⟨Q, hQ, ?_⟩
  rcases hcases with ⟨lam₁, lam₂, hsim⟩ | ⟨lam, hsim⟩ | ⟨α, β, hβ, hsim⟩
  · left
    have htr' : lam₁ + lam₂ = A.trace := by
      simpa [hsim, Matrix.trace_fin_two] using htr_sim
    have hdet' : lam₁ * lam₂ = A.det := by
      simpa [hsim, Matrix.det_fin_two] using hdet_sim
    have h1 : 0 < lam₁ := by
      by_contra hle; push Not at hle
      have h2 : 0 < lam₂ := by linarith
      nlinarith
    have h2 : 0 < lam₂ := by
      by_contra hle; push Not at hle
      nlinarith
    exact ⟨lam₁, lam₂, h1, h2, hsim⟩
  · right; left
    have htr' : 2 * lam = A.trace := by
      have : (shearMat2 lam).trace = lam + lam := by simp [Matrix.trace_fin_two]
      linarith [hsim ▸ htr_sim]
    exact ⟨lam, by linarith, hsim⟩
  · right; right
    have htr' : 2 * α = A.trace := by
      have : (spiralMat2 α β).trace = α + α := by simp [Matrix.trace_fin_two]
      linarith [hsim ▸ htr_sim]
    exact ⟨α, β, by linarith, hβ, hsim⟩

end NormalForms2D

/-! ### Basis-Change Transport and 2D Kalman Controllability (`L1.tex:674–677`) -/

section SimilarityTransport

variable {n m : ℕ}

private theorem matCLM_injective_of_det_ne_zero {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.det ≠ 0) :
    Function.Injective (matCLM P) := by
  have hPdet : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  intro x y hxy
  have := congrArg (matCLM P⁻¹) hxy
  rwa [← matCLM_mul, ← matCLM_mul, Matrix.nonsing_inv_mul P hPdet, matCLM_one,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply] at this

/-- Invertible linear change of state coordinates `x = P y` (`P.det ≠ 0`) transports
`stateTrajectory A B x₀ u t` to `stateTrajectory (P * A * P⁻¹) (P * B) (matCLM P x₀) u t`. -/
theorem stateTrajectory_conj {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.det ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : 0 ≤ t)
    (hu : IsAdmissibleControl t u) :
    stateTrajectory (P * A * P⁻¹) (P * B) (matCLM P x₀) u t =
      matCLM P (stateTrajectory A B x₀ u t) := by
  have hPdet : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have hPu : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr hPdet
  have hexp (s : ℝ) : NormedSpace.exp (s • (P * A * P⁻¹)) =
      P * NormedSpace.exp (s • A) * P⁻¹ := by
    rw [show s • (P * A * P⁻¹) = P * (s • A) * P⁻¹ by
      ext i j
      simp only [Matrix.smul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, smul_eq_mul]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring]
    exact Matrix.exp_conj P (s • A) hPu
  rw [stateTrajectory_def, stateTrajectory_def, hexp t, matCLM_mul, matCLM_mul]
  congr 1
  have hint_conj := intervalIntegrable_exp_mul_control
    (A := P * A * P⁻¹) (B := P * B) ht hu
  rw [map_add, ← matCLM_mul, Matrix.nonsing_inv_mul P hPdet, matCLM_one,
    ContinuousLinearMap.id_apply]
  congr 1
  rw [← (matCLM P⁻¹).intervalIntegral_comp_comm hint_conj]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [← matCLM_mul]
  congr 1
  rw [hexp (-τ)]
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hPdet, Matrix.one_mul]
  rw [Matrix.mul_assoc (NormedSpace.exp (-τ • A)) P⁻¹ P,
    Matrix.nonsing_inv_mul P hPdet, Matrix.mul_one]

/-- Invertible state transformation preserves finite-horizon attainability for `0 ≤ T`. -/
theorem mem_attainableSet_conj_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.det ≠ 0) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    matCLM P x₀ ∈ attainableSet (P * A * P⁻¹) (P * B) T ↔ x₀ ∈ attainableSet A B T := by
  have hinj := matCLM_injective_of_det_ne_zero hP
  constructor
  · rintro ⟨u, hu, hxu⟩
    refine ⟨u, hu, hinj ?_⟩
    rw [← stateTrajectory_conj hP x₀ u hT hu, hxu, map_zero]
  · rintro ⟨u, hu, hxu⟩
    exact ⟨u, hu, by rw [stateTrajectory_conj hP x₀ u hT hu, hxu, map_zero]⟩

/-- Invertible state transformation preserves `optCostFinite` for `0 ≤ T`. -/
theorem optCostFinite_conj {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.det ≠ 0) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    optCostFinite (P * A * P⁻¹) (P * B) T (matCLM P x₀) = optCostFinite A B T x₀ := by
  have hinj := matCLM_injective_of_det_ne_zero hP
  rw [optCostFinite_def, optCostFinite_def]
  congr 1; ext c; constructor
  · rintro ⟨u, ⟨hu, hxu⟩, rfl⟩
    refine ⟨u, ⟨hu, hinj ?_⟩, rfl⟩
    rw [← stateTrajectory_conj hP x₀ u hT hu, hxu, map_zero]
  · rintro ⟨u, ⟨hu, hxu⟩, rfl⟩
    exact ⟨u, ⟨hu, by rw [stateTrajectory_conj hP x₀ u hT hu, hxu, map_zero]⟩, rfl⟩

/-- Invertible state transformation preserves `attainableSetInf`. -/
theorem mem_attainableSetInf_conj_iff {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.det ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    matCLM P x₀ ∈ attainableSetInf (P * A * P⁻¹) (P * B) ↔ x₀ ∈ attainableSetInf A B := by
  simp only [mem_attainableSetInf_iff]
  constructor
  · rintro ⟨T, hT, hx⟩; exact ⟨T, hT, (mem_attainableSet_conj_iff hP hT.le x₀).mp hx⟩
  · rintro ⟨T, hT, hx⟩; exact ⟨T, hT, (mem_attainableSet_conj_iff hP hT.le x₀).mpr hx⟩

/-- Invertible state transformation preserves `optCostInf`. -/
theorem optCostInf_conj {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.det ≠ 0) (x₀ : EuclideanSpace ℝ (Fin n)) :
    optCostInf (P * A * P⁻¹) (P * B) (matCLM P x₀) = optCostInf A B x₀ := by
  have hPdet : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have hstate (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : IsAdmissibleControlInf u) :
      Tendsto (stateTrajectory (P * A * P⁻¹) (P * B) (matCLM P x₀) u) atTop (𝓝 0) ↔
        Tendsto (stateTrajectory A B x₀ u) atTop (𝓝 0) := by
    have hu_adm (t : ℝ) (ht : 0 ≤ t) : IsAdmissibleControl t u := by
      refine ⟨?_, fun s hs ↦ hu.2 s hs.1⟩
      exact hu.1.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono Icc_subset_Ici_self le_rfl)
    have hev : ∀ᶠ t : ℝ in atTop,
        stateTrajectory (P * A * P⁻¹) (P * B) (matCLM P x₀) u t =
          matCLM P (stateTrajectory A B x₀ u t) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact stateTrajectory_conj hP x₀ u ht (hu_adm t ht)
    rw [tendsto_congr' hev]
    constructor
    · intro htend
      have := ((matCLM P⁻¹).continuous.tendsto 0).comp htend
      rw [map_zero] at this
      refine this.congr fun t ↦ ?_
      dsimp only [Function.comp_def]
      rw [← matCLM_mul, Matrix.nonsing_inv_mul P hPdet, matCLM_one, ContinuousLinearMap.id_apply]
    · intro htend
      have := ((matCLM P).continuous.tendsto 0).comp htend
      rwa [map_zero] at this
  rw [optCostInf_def, optCostInf_def]
  congr 1; ext c; constructor
  · rintro ⟨u, ⟨hu, ht⟩, rfl⟩; exact ⟨u, ⟨hu, (hstate u hu).mp ht⟩, rfl⟩
  · rintro ⟨u, ⟨hu, ht⟩, rfl⟩; exact ⟨u, ⟨hu, (hstate u hu).mpr ht⟩, rfl⟩

/-- Invertible state transformation preserves `IsOptimalFinite` for `0 ≤ T`. -/
theorem isOptimalFinite_conj_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.det ≠ 0) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsOptimalFinite (P * A * P⁻¹) (P * B) T (matCLM P x₀) u ↔ IsOptimalFinite A B T x₀ u := by
  have hinj := matCLM_injective_of_det_ne_zero hP
  simp only [isOptimalFinite_iff, optCostFinite_conj hP hT]
  constructor <;> rintro ⟨hu, hxu, hcost⟩ <;> refine ⟨hu, ?_, hcost⟩
  · exact hinj (by rw [← stateTrajectory_conj hP x₀ u hT hu, hxu, map_zero])
  · rw [stateTrajectory_conj hP x₀ u hT hu, hxu, map_zero]

/-- Invertible state transformation preserves `Matrix.IsControllable`. -/
theorem isControllable_conj_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.det ≠ 0) :
    Matrix.IsControllable (P * A * P⁻¹) (P * B) ↔ Matrix.IsControllable A B := by
  have hPdet : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have hpow (k : ℕ) : (P * A * P⁻¹) ^ k * (P * B) = P * (A ^ k * B) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc (P * A * P⁻¹) ^ (k + 1) * (P * B)
          = (P * A * P⁻¹) * ((P * A * P⁻¹) ^ k * (P * B)) := by rw [pow_succ', Matrix.mul_assoc]
        _ = (P * A * P⁻¹) * (P * (A ^ k * B)) := by rw [ih]
        _ = P * A * (P⁻¹ * P) * (A ^ k * B) := by simp only [Matrix.mul_assoc]
        _ = P * (A ^ (k + 1) * B) := by
            rw [Matrix.nonsing_inv_mul P hPdet, Matrix.mul_one, pow_succ', Matrix.mul_assoc,
              Matrix.mul_assoc]
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := P.mulVec
      invFun := P⁻¹.mulVec
      map_add' := P.mulVec_add
      map_smul' := fun c v ↦ P.mulVec_smul c v
      left_inv := fun v ↦ by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hPdet, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hPdet, Matrix.one_mulVec] }
  have himg : Matrix.reachableSubmodule (P * A * P⁻¹) (P * B) =
      Submodule.map (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (Matrix.reachableSubmodule A B) := by
    simp only [Matrix.reachableSubmodule_def, Submodule.map_iSup]
    refine iSup_congr fun k ↦ ?_
    ext y; constructor
    · rintro ⟨v, rfl⟩
      exact ⟨(A ^ k * B) *ᵥ v, ⟨v, rfl⟩, by
        change P *ᵥ ((A ^ k * B) *ᵥ v) = ((P * A * P⁻¹) ^ k * (P * B)) *ᵥ v
        rw [hpow k, Matrix.mulVec_mulVec]⟩
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨v, by
        change ((P * A * P⁻¹) ^ k * (P * B)) *ᵥ v = P *ᵥ ((A ^ k * B) *ᵥ v)
        rw [hpow k, Matrix.mulVec_mulVec]⟩
  rw [Matrix.isControllable_iff, Matrix.isControllable_iff, himg]
  constructor
  · intro htop
    have hmap := congrArg (Submodule.map (e.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) htop
    simpa [Submodule.map_comp, LinearEquiv.symm_comp, Submodule.map_top] using hmap
  · intro htop
    rw [htop, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective

/-- When `P` is invertible and commutes with `A` (`P * A = A * P`), `P * A * P⁻¹ = A`
(`L1.tex:674–677`). -/
theorem mul_inv_eq_of_commute {A P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.det ≠ 0) (hcomm : P * A = A * P) :
    P * A * P⁻¹ = A := by
  rw [hcomm, Matrix.mul_assoc, Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP),
    Matrix.mul_one]

/-- Single-input `2 × 2` Kalman controllability determinant criterion: `(A, B)` is controllable iff
`det [b, A b] ≠ 0`, where `b = B · 0`. -/
theorem isControllable_fin_two_col_iff (A : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 2) (Fin 1) ℝ) :
    Matrix.IsControllable A B ↔
      B 0 0 * (A *ᵥ fun i ↦ B i 0) 1 - B 1 0 * (A *ᵥ fun i ↦ B i 0) 0 ≠ 0 := by
  let b : Fin 2 → ℝ := fun i ↦ B i 0
  let M : Matrix (Fin 2) (Fin 2) ℝ := matOfCols2 b (A *ᵥ b)
  have hM_det : M.det = B 0 0 * (A *ᵥ b) 1 - B 1 0 * (A *ᵥ b) 0 := by
    rw [Matrix.det_fin_two]; simp [M, b]; ring
  rw [← hM_det, ← Matrix.controllabilityRank_eq_card_iff_isControllable, Fintype.card_fin]
  have hB_eq : B = Matrix.replicateCol (Fin 1) b := by
    ext i j; fin_cases j; rfl
  rw [hB_eq, Matrix.controllabilityRank_replicateCol_eq_rank_controllabilityVectorMatrix]
  have hcv : Matrix.controllabilityVectorMatrix A b = M := by
    ext i j; fin_cases j <;> simp [Matrix.controllabilityVectorMatrix_apply, M, matOfCols2] <;> rfl
  rw [hcv]
  constructor
  · intro hrank hdet
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hker_ne : LinearMap.ker M.mulVecLin ≠ ⊥ := by
      intro hbot
      apply hv_ne
      rw [← Submodule.mem_bot (R := ℝ), ← hbot]
      exact hv_ker
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker M.mulVecLin) :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hker_ne)
    have hnull := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fin_fun] at hnull
    have hrank' : Module.finrank ℝ (LinearMap.range M.mulVecLin) = 2 := hrank
    omega
  · intro hdet
    have hle : M.rank ≤ 2 := by simpa using Matrix.rank_le_height M
    have hmul : (1 : Matrix (Fin 2) (Fin 2) ℝ).rank ≤ M.rank := by
      have : (M * M⁻¹).rank ≤ M.rank := Matrix.rank_mul_le_left M M⁻¹
      rwa [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)] at this
    rw [Matrix.rank_one, Fintype.card_fin] at hmul
    exact le_antisymm hle hmul

end SimilarityTransport

/-! ### Two-Branch Switching Structure (`L1.tex:703–737, 818–845`) -/

section TwoBranchSwitching

/-- The three finite-switch bang-off-bang control forms on `[0, ∞)` from Propositions 7 and 8
(`L1.tex:711–730, 819–840`): `ε → 0`, `0 → ε → 0`, or `-ε → 0 → ε → 0` for `ε ∈ {-1, 1}`. -/
@[expose] def IsTwoBranchSwitchControl (u : ℝ → EuclideanSpace ℝ (Fin 1)) : Prop :=
  ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    ((∃ t₁ ≥ 0, ∀ t : ℝ, 0 ≤ t →
        u t = EuclideanSpace.single 0 (if t < t₁ then ε else 0)) ∨
     (∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ ∀ t : ℝ, 0 ≤ t →
        u t = EuclideanSpace.single 0 (if t₁ ≤ t ∧ t < t₂ then ε else 0)) ∨
     (∃ t₁ t₂ t₃ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ t₃ ∧ ∀ t : ℝ, 0 ≤ t →
        u t = EuclideanSpace.single 0
          (if t < t₁ then -ε else if t₂ ≤ t ∧ t < t₃ then ε else 0)))

/-- Definitional unfolding of `IsTwoBranchSwitchControl`. -/
theorem isTwoBranchSwitchControl_def (u : ℝ → EuclideanSpace ℝ (Fin 1)) :
    IsTwoBranchSwitchControl u =
      (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ((∃ t₁ ≥ 0, ∀ t : ℝ, 0 ≤ t →
            u t = EuclideanSpace.single 0 (if t < t₁ then ε else 0)) ∨
         (∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ ∀ t : ℝ, 0 ≤ t →
            u t = EuclideanSpace.single 0 (if t₁ ≤ t ∧ t < t₂ then ε else 0)) ∨
         (∃ t₁ t₂ t₃ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ t₃ ∧ ∀ t : ℝ, 0 ≤ t →
            u t = EuclideanSpace.single 0
              (if t < t₁ then -ε else if t₂ ≤ t ∧ t < t₃ then ε else 0)))) :=
  rfl

/-- Characterization of `IsTwoBranchSwitchControl`. -/
theorem isTwoBranchSwitchControl_iff {u : ℝ → EuclideanSpace ℝ (Fin 1)} :
    IsTwoBranchSwitchControl u ↔
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ((∃ t₁ ≥ 0, ∀ t : ℝ, 0 ≤ t →
            u t = EuclideanSpace.single 0 (if t < t₁ then ε else 0)) ∨
         (∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ ∀ t : ℝ, 0 ≤ t →
            u t = EuclideanSpace.single 0 (if t₁ ≤ t ∧ t < t₂ then ε else 0)) ∨
         (∃ t₁ t₂ t₃ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ t₃ ∧ ∀ t : ℝ, 0 ≤ t →
            u t = EuclideanSpace.single 0
              (if t < t₁ then -ε else if t₂ ≤ t ∧ t < t₃ then ε else 0))) :=
  Iff.rfl

private theorem finite_levelSet_of_deriv_at_most_one_root {f f' : ℝ → ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hcrit : ∀ a b : ℝ, f' a = 0 → f' b = 0 → a = b) (c : ℝ) :
    {t : ℝ | f t = c}.Finite := by
  by_contra hinf
  have hS : {t : ℝ | f t = c}.Infinite := hinf
  have h3 : ∃ t₁ t₂ t₃ : ℝ, t₁ < t₂ ∧ t₂ < t₃ ∧ f t₁ = c ∧ f t₂ = c ∧ f t₃ = c := by
    obtain ⟨t₁, ht₁⟩ := hS.nonempty
    obtain ⟨t₂, ht₂, hne12⟩ := (hS.sdiff (Set.finite_singleton t₁)).nonempty
    obtain ⟨t₃, ht₃, hne123⟩ := (hS.sdiff (Set.toFinite {t₁, t₂})).nonempty
    have hne1 : t₂ ≠ t₁ := fun h ↦ hne12 (by simp [h])
    have hne2 : t₃ ≠ t₁ := fun h ↦ hne123 (by simp [h])
    have hne3 : t₃ ≠ t₂ := fun h ↦ hne123 (by simp [h])
    rcases lt_trichotomy t₁ t₂ with h12 | rfl | h21
    · rcases lt_trichotomy t₃ t₁ with h31 | rfl | h13
      · exact ⟨t₃, t₁, t₂, h31, h12, ht₃, ht₁, ht₂⟩
      · exact absurd rfl hne2
      · rcases lt_trichotomy t₃ t₂ with h32 | rfl | h23
        · exact ⟨t₁, t₃, t₂, h13, h32, ht₁, ht₃, ht₂⟩
        · exact absurd rfl hne3
        · exact ⟨t₁, t₂, t₃, h12, h23, ht₁, ht₂, ht₃⟩
    · exact absurd rfl hne1
    · rcases lt_trichotomy t₃ t₂ with h32 | rfl | h23
      · exact ⟨t₃, t₂, t₁, h32, h21, ht₃, ht₂, ht₁⟩
      · exact absurd rfl hne3
      · rcases lt_trichotomy t₃ t₁ with h31 | rfl | h13
        · exact ⟨t₂, t₃, t₁, h23, h31, ht₂, ht₃, ht₁⟩
        · exact absurd rfl hne2
        · exact ⟨t₂, t₁, t₃, h21, h13, ht₂, ht₁, ht₃⟩
  obtain ⟨t₁, t₂, t₃, h12, h23, hf1, hf2, hf3⟩ := h3
  obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ := exists_hasDerivAt_eq_zero (f := fun t ↦ f t - c) h12
    (fun t _ ↦ ((hf t).continuousAt.continuousWithinAt).sub continuousWithinAt_const)
    (by simp [hf1, hf2]) (fun t _ ↦ (hf t).sub_const c)
  obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ := exists_hasDerivAt_eq_zero (f := fun t ↦ f t - c) h23
    (fun t _ ↦ ((hf t).continuousAt.continuousWithinAt).sub continuousWithinAt_const)
    (by simp [hf2, hf3]) (fun t _ ↦ (hf t).sub_const c)
  have heq : ξ₁ = ξ₂ := hcrit ξ₁ ξ₂ hξ₁ hξ₂
  linarith [hξ₁_mem.2, hξ₂_mem.1]

private theorem interval_above_one_of_twoBranch {f f' : ℝ → ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t) (hlim : Tendsto f atTop (𝓝 0))
    (hcrit : ∀ a b : ℝ, f' a = 0 → f' b = 0 → a = b)
    {a b c : ℝ} (hab : a < b) (hbc : b < c) (ha : 1 < f a) (hc : 1 < f c) :
    1 < f b := by
  by_contra hle; push Not at hle
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨a, ⟨le_rfl, (hab.trans hbc).le⟩⟩ hf_cont.continuousOn
  have hξ₁_lt_a : ξ₁ ≠ a := fun h ↦ by
    have hfa : f ξ₁ ≤ f b := hξ₁_min ⟨hab.le, hbc.le⟩
    rw [h] at hfa; linarith
  have hξ₁_lt_c : ξ₁ ≠ c := fun h ↦ by
    have hfc : f ξ₁ ≤ f b := hξ₁_min ⟨hab.le, hbc.le⟩
    rw [h] at hfc; linarith
  have hξ₁_Ioo : ξ₁ ∈ Ioo a c := ⟨lt_of_le_of_ne hξ₁_mem.1 hξ₁_lt_a.symm,
    lt_of_le_of_ne hξ₁_mem.2 hξ₁_lt_c⟩
  have hξ₁_d : f' ξ₁ = 0 :=
    (hξ₁_min.isLocalMin (Icc_mem_nhds hξ₁_Ioo.1 hξ₁_Ioo.2)).hasDerivAt_eq_zero (hf ξ₁)
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num)
  let M : ℝ := max (c + 1) M₀
  have hcM : c < M := by linarith [le_max_left (c + 1) M₀]
  have hfM : f M < 1 / 2 := by
    have := hM₀ M (le_max_right (c + 1) M₀)
    rw [Real.dist_eq, sub_zero] at this
    exact (abs_lt.mp this).2
  have hξ₁M : ξ₁ ≤ M := (hξ₁_Ioo.2.trans hcM).le
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨ξ₁, ⟨le_rfl, hξ₁M⟩⟩ hf_cont.continuousOn
  have hξ₁_le_f : f ξ₁ ≤ 1 := (hξ₁_min ⟨hab.le, hbc.le⟩ : f ξ₁ ≤ f b).trans hle
  have hξ₂_ne1 : ξ₂ ≠ ξ₁ := fun h ↦ by
    have hle1 : f c ≤ f ξ₂ := hξ₂_max ⟨hξ₁_Ioo.2.le, hcM.le⟩
    rw [h] at hle1; linarith
  have hξ₂_neM : ξ₂ ≠ M := fun h ↦ by
    have hleM : f c ≤ f ξ₂ := hξ₂_max ⟨hξ₁_Ioo.2.le, hcM.le⟩
    rw [h] at hleM; linarith
  have hξ₂_Ioo : ξ₂ ∈ Ioo ξ₁ M := ⟨lt_of_le_of_ne hξ₂_mem.1 hξ₂_ne1.symm,
    lt_of_le_of_ne hξ₂_mem.2 hξ₂_neM⟩
  have hξ₂_d : f' ξ₂ = 0 :=
    (hξ₂_max.isLocalMax (Icc_mem_nhds hξ₂_Ioo.1 hξ₂_Ioo.2)).hasDerivAt_eq_zero (hf ξ₂)
  exact hξ₂_Ioo.1.ne (hcrit ξ₁ ξ₂ hξ₁_d hξ₂_d)

private theorem prefix_above_one_of_cross {f f' : ℝ → ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t) (hlim : Tendsto f atTop (𝓝 0))
    (hcrit : ∀ a b : ℝ, f' a = 0 → f' b = 0 → a = b)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b < c) (hb : 1 < f b) (hc : f c < -1) :
    1 < f a := by
  by_contra hle; push Not at hle
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨a, ⟨le_rfl, (hab.trans hbc.le)⟩⟩ hf_cont.continuousOn
  have hξ₁_nea : ξ₁ ≠ a := fun h ↦ by
    have hfa : f b ≤ f ξ₁ := hξ₁_max ⟨hab, hbc.le⟩
    rw [h] at hfa; linarith
  have hξ₁_nec : ξ₁ ≠ c := fun h ↦ by
    have hfc : f b ≤ f ξ₁ := hξ₁_max ⟨hab, hbc.le⟩
    rw [h] at hfc; linarith
  have hξ₁_Ioo : ξ₁ ∈ Ioo a c := ⟨lt_of_le_of_ne hξ₁_mem.1 hξ₁_nea.symm,
    lt_of_le_of_ne hξ₁_mem.2 hξ₁_nec⟩
  have hξ₁_d : f' ξ₁ = 0 :=
    (hξ₁_max.isLocalMax (Icc_mem_nhds hξ₁_Ioo.1 hξ₁_Ioo.2)).hasDerivAt_eq_zero (hf ξ₁)
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num)
  let M : ℝ := max (c + 1) M₀
  have hcM : c < M := by linarith [le_max_left (c + 1) M₀]
  have hfM : -(1 / 2 : ℝ) < f M := by
    have := hM₀ M (le_max_right (c + 1) M₀)
    rw [Real.dist_eq, sub_zero] at this
    exact (abs_lt.mp this).1
  have hξ₁M : ξ₁ ≤ M := (hξ₁_Ioo.2.trans hcM).le
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨ξ₁, ⟨le_rfl, hξ₁M⟩⟩ hf_cont.continuousOn
  have hξ₁_ge_f : 1 < f ξ₁ := hb.trans_le (hξ₁_max ⟨hab, hbc.le⟩)
  have hξ₂_ne1 : ξ₂ ≠ ξ₁ := fun h ↦ by
    have hge1 : f ξ₂ ≤ f c := hξ₂_min ⟨hξ₁_Ioo.2.le, hcM.le⟩
    rw [h] at hge1; linarith
  have hξ₂_neM : ξ₂ ≠ M := fun h ↦ by
    have hgeM : f ξ₂ ≤ f c := hξ₂_min ⟨hξ₁_Ioo.2.le, hcM.le⟩
    rw [h] at hgeM; linarith
  have hξ₂_Ioo : ξ₂ ∈ Ioo ξ₁ M := ⟨lt_of_le_of_ne hξ₂_mem.1 hξ₂_ne1.symm,
    lt_of_le_of_ne hξ₂_mem.2 hξ₂_neM⟩
  have hξ₂_d : f' ξ₂ = 0 :=
    (hξ₂_min.isLocalMin (Icc_mem_nhds hξ₂_Ioo.1 hξ₂_Ioo.2)).hasDerivAt_eq_zero (hf ξ₂)
  exact hξ₂_Ioo.1.ne (hcrit ξ₁ ξ₂ hξ₁_d hξ₂_d)

private theorem exists_twoBranchSwitch_of_normalExtremal_fun
    {A : Matrix (Fin 2) (Fin 2) ℝ} {B : Matrix (Fin 2) (Fin 1) ℝ}
    {T : ℝ} (hT : 0 < T) {x₀ : EuclideanSpace ℝ (Fin 2)} {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hnorm : IsNormalExtremal A B T x₀ u)
    {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀_max : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ ≤ 1 →
        normalHamiltonian A B (adjointTrajectory A p₀ t) (stateTrajectory A B x₀ u t) v ≤
          normalHamiltonian A B (adjointTrajectory A p₀ t) (stateTrajectory A B x₀ u t) (u t))
    {f f' : ℝ → ℝ}
    (hf_eq : ∀ t : ℝ, (matCLM Bᵀ (adjointTrajectory A p₀ t)).ofLp 0 = f t)
    (hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hlim : Tendsto f atTop (𝓝 0))
    (hcrit : ∀ a b : ℝ, f' a = 0 → f' b = 0 → a = b) :
    ∃ v : ℝ → EuclideanSpace ℝ (Fin 1),
      IsTwoBranchSwitchControl v ∧
      u =ᵐ[volume.restrict (Icc 0 T)] v ∧
      ∀ t : ℝ, T < t → v t = 0 := by
  have hu := hnorm.1
  have hnorm_eq (t : ℝ) : ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖ = |f t| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs,
      abs_abs, hf_eq]
  have hval_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (1 < f t → u t = EuclideanSpace.single 0 1) ∧
      (f t < -1 → u t = EuclideanSpace.single 0 (-1)) ∧
      (|f t| < 1 → u t = 0) := by
    filter_upwards [hp₀_max,
      ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hu.2 t ht] with t ht_max hut
    obtain ⟨hgt, hlt, _⟩ := (normalHamiltonian_max_iff A B _ _ hut).mp ht_max
    rw [hnorm_eq] at hgt hlt
    refine ⟨fun hf1 ↦ ?_, fun hf1 ↦ ?_, fun hf1 ↦ hlt hf1⟩
    · have habs : 1 < |f t| := hf1.trans_le (le_abs_self _)
      have hsmul := hgt habs
      ext j; fin_cases j
      rw [hsmul, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, hf_eq, abs_of_pos (by linarith),
        inv_mul_cancel₀ (by linarith)]
      simp
    · have habs : 1 < |f t| := by rw [abs_of_neg (by linarith)]; linarith
      have hsmul := hgt habs
      ext j; fin_cases j
      rw [hsmul, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, hf_eq, abs_of_neg (by linarith)]
      have hne : f t ≠ 0 := by linarith
      simp [inv_neg, mul_comm, mul_inv_cancel₀ hne]
  have hae_ne_set : ∀ c : ℝ,
      ∀ᵐ t ∂volume.restrict (Icc 0 T), f t ≠ c := fun c ↦ by
    refine ae_restrict_of_ae ?_
    have h0 : volume {t : ℝ | f t = c} = 0 :=
      (finite_levelSet_of_deriv_at_most_one_root hf_deriv hcrit c).countable.measure_zero volume
    exact ae_iff.mpr (by simpa [not_not] using h0)
  have hfinite_ae (s : Set ℝ) (hs : s.Finite) :
      ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∉ s :=
    ae_restrict_of_ae (ae_iff.mpr (by simpa [not_not] using hs.countable.measure_zero volume))
  have hae_ne1 : ∀ᵐ t ∂volume.restrict (Icc 0 T), f t ≠ 1 ∧ f t ≠ -1 :=
    (hae_ne_set 1).and (hae_ne_set (-1))
  have h_one_sign : ∀ (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (g g' : ℝ → ℝ)
      (hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t) (hglim : Tendsto g atTop (𝓝 0))
      (hgcrit : ∀ a b : ℝ, g' a = 0 → g' b = 0 → a = b)
      (hpos : ({t ∈ Icc 0 T | 1 < g t}).Nonempty)
      (hneg : ¬ ({t ∈ Icc 0 T | g t < -1}).Nonempty)
      (hagree : ∀ᵐ t ∂volume.restrict (Icc 0 T),
        (1 < g t → u t = EuclideanSpace.single 0 ε) ∧
        (|g t| < 1 → u t = 0) ∧ g t ≠ 1 ∧ g t ≠ -1),
      ∃ v : ℝ → EuclideanSpace ℝ (Fin 1),
        IsTwoBranchSwitchControl v ∧ u =ᵐ[volume.restrict (Icc 0 T)] v ∧
        ∀ t : ℝ, T < t → v t = 0 := by
    intro ε hε g g' hg_deriv hglim hgcrit hpos hneg hagree
    let S := {t ∈ Icc 0 T | 1 < g t}
    have hSbdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    have hSbddA : BddAbove S := ⟨T, fun _ ht ↦ ht.1.2⟩
    let s₁ := sInf S
    let s₂ := sSup S
    have hs1_ge : 0 ≤ s₁ := le_csInf hpos fun _ ht ↦ ht.1.1
    have hs12 : s₁ ≤ s₂ := csInf_le_csSup hpos hSbdd hSbddA
    have hs2_le : s₂ ≤ T := csSup_le hpos fun _ ht ↦ ht.1.2
    have hnot_neg (t : ℝ) (ht : t ∈ Icc 0 T) : -1 ≤ g t := by
      by_contra hlt; push Not at hlt; exact hneg ⟨t, ht, hlt⟩
    by_cases hg0 : 1 < g 0
    · let v : ℝ → EuclideanSpace ℝ (Fin 1) :=
        fun t ↦ EuclideanSpace.single 0 (if t < s₂ then ε else 0)
      refine ⟨v, ⟨ε, hε, Or.inl ⟨s₂, hs1_ge.trans hs12, fun _ _ ↦ rfl⟩⟩, ?_, fun t ht ↦ ?_⟩
      · have hpts := hfinite_ae {s₂} (Set.finite_singleton s₂)
        filter_upwards [hagree, hpts, ae_restrict_mem measurableSet_Icc] with t
          ⟨hgt, hlt, hne1, hnem1⟩ hts₂ htIcc
        dsimp only [v]
        by_cases hlt_s2 : t < s₂
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt_s2 h]
          refine hgt ?_
          obtain ⟨b, hbS, htb⟩ := exists_lt_of_lt_csSup hpos hlt_s2
          rcases eq_or_lt_of_le htIcc.1 with rfl | ht_pos
          · exact hg0
          · exact interval_above_one_of_twoBranch hg_deriv hglim hgcrit ht_pos htb hg0 hbS.2
        · have hgt_s2 : s₂ < t := lt_of_le_of_ne (not_lt.mp hlt_s2) (Ne.symm (by simpa using hts₂))
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt_s2]
          refine (fun (h : |g t| < 1) ↦ by ext j; simp [hlt h]) ?_
          have hle1 : g t ≤ 1 := by
            by_contra hgt1; push Not at hgt1
            exact hgt_s2.not_ge (le_csSup hSbddA ⟨htIcc, hgt1⟩)
          have hge1 : -1 ≤ g t := hnot_neg t htIcc
          rw [abs_lt]
          exact ⟨lt_of_le_of_ne hge1 hnem1.symm, lt_of_le_of_ne hle1 hne1⟩
      · simp [v, not_lt.mpr (hs2_le.trans ht.le)]
    · let v : ℝ → EuclideanSpace ℝ (Fin 1) :=
        fun t ↦ EuclideanSpace.single 0 (if s₁ ≤ t ∧ t < s₂ then ε else 0)
      refine ⟨v, ⟨ε, hε, Or.inr (Or.inl ⟨s₁, s₂, hs1_ge, hs12, fun _ _ ↦ rfl⟩)⟩, ?_,
        fun t ht ↦ ?_⟩
      · have hpts := hfinite_ae {s₁, s₂} (Set.toFinite _)
        filter_upwards [hagree, hpts, ae_restrict_mem measurableSet_Icc] with t
          ⟨hgt, hlt, hne1, hnem1⟩ hts htIcc
        have hnes1 : t ≠ s₁ := fun h ↦ hts (by simp [h])
        have hnes2 : t ≠ s₂ := fun h ↦ hts (by simp [h])
        dsimp only [v]
        by_cases hmid : s₁ ≤ t ∧ t < s₂
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmid h]
          refine hgt ?_
          have hs1_lt : s₁ < t := lt_of_le_of_ne hmid.1 hnes1.symm
          obtain ⟨a, haS, hat⟩ := exists_lt_of_csInf_lt hpos hs1_lt
          obtain ⟨b, hbS, htb⟩ := exists_lt_of_lt_csSup hpos hmid.2
          exact interval_above_one_of_twoBranch hg_deriv hglim hgcrit hat htb haS.2 hbS.2
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmid]
          refine (fun (h : |g t| < 1) ↦ by ext j; simp [hlt h]) ?_
          have hge1 : -1 ≤ g t := hnot_neg t htIcc
          have hle1 : g t ≤ 1 := by
            by_contra hgt1; push Not at hgt1
            have hmem : t ∈ S := ⟨htIcc, hgt1⟩
            have h1 : s₁ ≤ t := csInf_le hSbdd hmem
            have h2 : t ≤ s₂ := le_csSup hSbddA hmem
            exact hmid ⟨h1, lt_of_le_of_ne h2 hnes2⟩
          rw [abs_lt]
          exact ⟨lt_of_le_of_ne hge1 hnem1.symm, lt_of_le_of_ne hle1 hne1⟩
      · simp [v, not_lt.mpr (hs2_le.trans ht.le)]
  have h_two_signs : ∀ (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (g g' : ℝ → ℝ)
      (hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t) (hglim : Tendsto g atTop (𝓝 0))
      (hgcrit : ∀ a b : ℝ, g' a = 0 → g' b = 0 → a = b)
      (hpos : ({t ∈ Icc 0 T | 1 < g t}).Nonempty)
      (hneg : ({t ∈ Icc 0 T | g t < -1}).Nonempty)
      (horder : ∀ a ∈ ({t ∈ Icc 0 T | 1 < g t}), ∀ b ∈ ({t ∈ Icc 0 T | g t < -1}), a < b)
      (hagree : ∀ᵐ t ∂volume.restrict (Icc 0 T),
        (1 < g t → u t = EuclideanSpace.single 0 (-ε)) ∧
        (g t < -1 → u t = EuclideanSpace.single 0 ε) ∧
        (|g t| < 1 → u t = 0) ∧ g t ≠ 1 ∧ g t ≠ -1),
      ∃ v : ℝ → EuclideanSpace ℝ (Fin 1),
        IsTwoBranchSwitchControl v ∧ u =ᵐ[volume.restrict (Icc 0 T)] v ∧
        ∀ t : ℝ, T < t → v t = 0 := by
    intro ε hε g g' hg_deriv hglim hgcrit hpos hneg horder hagree
    let Spos := {t ∈ Icc 0 T | 1 < g t}
    let Sneg := {t ∈ Icc 0 T | g t < -1}
    have hPbdd : BddBelow Spos := ⟨0, fun _ ht ↦ ht.1.1⟩
    have hPbddA : BddAbove Spos := ⟨T, fun _ ht ↦ ht.1.2⟩
    have hNbdd : BddBelow Sneg := ⟨0, fun _ ht ↦ ht.1.1⟩
    have hNbddA : BddAbove Sneg := ⟨T, fun _ ht ↦ ht.1.2⟩
    let s₂ := sSup Spos
    let r₁ := sInf Sneg
    let r₂ := sSup Sneg
    have hs2_ge : 0 ≤ s₂ := by
      obtain ⟨a, ha⟩ := hpos; exact ha.1.1.trans (le_csSup hPbddA ha)
    have hr1_ge : s₂ ≤ r₁ := le_csInf hneg fun b hb ↦ csSup_le hpos fun a ha ↦ (horder a ha b hb).le
    have hr12 : r₁ ≤ r₂ := csInf_le_csSup hneg hNbdd hNbddA
    have hr2_le : r₂ ≤ T := csSup_le hneg fun _ ht ↦ ht.1.2
    have hg0 : 1 < g 0 := by
      obtain ⟨a, ha⟩ := hpos; obtain ⟨b, hb⟩ := hneg
      exact prefix_above_one_of_cross hg_deriv hglim hgcrit ha.1.1 (horder a ha b hb) ha.2 hb.2
    let v : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦
      EuclideanSpace.single 0
        (if t < s₂ then -ε else if r₁ ≤ t ∧ t < r₂ then ε else 0)
    refine ⟨v, ⟨ε, hε, Or.inr (Or.inr ⟨s₂, r₁, r₂, hs2_ge, hr1_ge, hr12, fun _ _ ↦ rfl⟩)⟩, ?_,
      fun t ht ↦ ?_⟩
    · have hpts := hfinite_ae {s₂, r₁, r₂} (Set.toFinite _)
      filter_upwards [hagree, hpts, ae_restrict_mem measurableSet_Icc] with t
        ⟨hgt, hlt_neg, hlt_abs, hne1, hnem1⟩ hts htIcc
      have hnes2 : t ≠ s₂ := fun h ↦ hts (by simp [h])
      have hner1 : t ≠ r₁ := fun h ↦ hts (by simp [h])
      have hner2 : t ≠ r₂ := fun h ↦ hts (by simp [h])
      dsimp only [v]
      by_cases ht_s2 : t < s₂
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht_s2 h]
        refine hgt ?_
        obtain ⟨a, haP, hta⟩ := exists_lt_of_lt_csSup hpos ht_s2
        rcases eq_or_lt_of_le htIcc.1 with rfl | ht_pos
        · exact hg0
        · exact interval_above_one_of_twoBranch hg_deriv hglim hgcrit ht_pos hta hg0 haP.2
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht_s2]
        by_cases hmid : r₁ ≤ t ∧ t < r₂
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmid h]
          refine hlt_neg ?_
          have hr1_lt : r₁ < t := lt_of_le_of_ne hmid.1 hner1.symm
          obtain ⟨a, haN, hat⟩ := exists_lt_of_csInf_lt hneg hr1_lt
          obtain ⟨b, hbN, htb⟩ := exists_lt_of_lt_csSup hneg hmid.2
          have h := interval_above_one_of_twoBranch (f := fun s ↦ -g s) (f' := fun s ↦ -g' s)
            (fun s ↦ (hg_deriv s).neg) (by simpa only [neg_zero] using hglim.neg)
            (fun a b ha hb ↦ hgcrit a b (by linarith) (by linarith))
            hat htb (by linarith [haN.2]) (by linarith [hbN.2])
          linarith
        · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hmid]
          refine (fun (h : |g t| < 1) ↦ by ext j; simp [hlt_abs h]) ?_
          have hle1 : g t ≤ 1 := by
            by_contra hgt1; push Not at hgt1
            have hmem : t ∈ Spos := ⟨htIcc, hgt1⟩
            exact ht_s2 (lt_of_le_of_ne (le_csSup hPbddA hmem) hnes2)
          have hge1 : -1 ≤ g t := by
            by_contra hlt1; push Not at hlt1
            have hmem : t ∈ Sneg := ⟨htIcc, hlt1⟩
            exact hmid ⟨csInf_le hNbdd hmem, lt_of_le_of_ne (le_csSup hNbddA hmem) hner2⟩
          rw [abs_lt]
          exact ⟨lt_of_le_of_ne hge1 hnem1.symm, lt_of_le_of_ne hle1 hne1⟩
    · have hnot1 : ¬ t < s₂ :=
        not_lt.mpr (hr1_ge.trans (hr12.trans (hr2_le.trans ht.le)))
      have hnot2 : ¬ (r₁ ≤ t ∧ t < r₂) := fun h ↦ (hr2_le.trans ht.le).not_gt h.2
      simp [v, hnot1, hnot2]
  by_cases hpos : ({t ∈ Icc 0 T | 1 < f t}).Nonempty
  · by_cases hneg : ({t ∈ Icc 0 T | f t < -1}).Nonempty
    · by_cases hord : ∀ a ∈ ({t ∈ Icc 0 T | 1 < f t}), ∀ b ∈ ({t ∈ Icc 0 T | f t < -1}), a < b
      · refine h_two_signs (-1) (Or.inr rfl) f f' hf_deriv hlim hcrit hpos hneg hord ?_
        filter_upwards [hval_ae, hae_ne1] with t ⟨h1, h2, h3⟩ ⟨hn1, hnm1⟩
        exact ⟨by simpa using h1, h2, h3, hn1, hnm1⟩
      · push Not at hord
        obtain ⟨a, ha, b, hb, hba⟩ := hord
        have hord_neg : ∀ b' ∈ ({t ∈ Icc 0 T | 1 < -f t}),
            ∀ a' ∈ ({t ∈ Icc 0 T | -f t < -1}), b' < a' := by
          intro b' hb' a' ha'
          by_contra hle; push Not at hle
          have ha'_pos : 1 < f a' := by linarith [ha'.2]
          have hb'_neg : f b' < -1 := by linarith [hb'.2]
          have hlt_ab : a' < b' := lt_of_le_of_ne hle fun heq ↦ by rw [heq] at ha'_pos; linarith
          have hf0 : 1 < f 0 :=
            prefix_above_one_of_cross hf_deriv hlim hcrit ha'.1.1 hlt_ab ha'_pos hb'_neg
          rcases eq_or_lt_of_le hb.1.1 with rfl | hb_pos
          · linarith [hb.2]
          · have hlt_ba : b < a :=
              lt_of_le_of_ne hba fun heq ↦ by rw [heq] at hb; linarith [ha.2, hb.2]
            have hfb := interval_above_one_of_twoBranch hf_deriv hlim hcrit hb_pos hlt_ba hf0 ha.2
            linarith [hb.2]
        refine h_two_signs 1 (Or.inl rfl) (fun s ↦ -f s) (fun s ↦ -f' s)
          (fun t ↦ (hf_deriv t).neg) (by simpa only [neg_zero] using hlim.neg)
          (fun x y hx hy ↦ hcrit x y (by linarith) (by linarith))
          ⟨b, hb.1, by linarith [hb.2]⟩
          ⟨a, ha.1, by linarith [ha.2]⟩ hord_neg ?_
        filter_upwards [hval_ae, hae_ne1] with t ⟨h1, h2, h3⟩ ⟨hn1, hnm1⟩
        refine ⟨fun h ↦ h2 (by linarith),
          fun h ↦ by simpa using h1 (by linarith),
          fun h ↦ h3 (by simpa [abs_neg] using h),
          fun h ↦ hnm1 (by linarith),
          fun h ↦ hn1 (by linarith)⟩
    · refine h_one_sign 1 (Or.inl rfl) f f' hf_deriv hlim hcrit hpos hneg ?_
      filter_upwards [hval_ae, hae_ne1] with t ⟨h1, _, h3⟩ ⟨hn1, hnm1⟩
      exact ⟨h1, h3, hn1, hnm1⟩
  · by_cases hneg : ({t ∈ Icc 0 T | f t < -1}).Nonempty
    · refine h_one_sign (-1) (Or.inr rfl) (fun s ↦ -f s) (fun s ↦ -f' s)
        (fun t ↦ (hf_deriv t).neg) (by simpa only [neg_zero] using hlim.neg)
        (fun x y hx hy ↦ hcrit x y (by linarith) (by linarith))
        (by obtain ⟨b, hb⟩ := hneg; exact ⟨b, hb.1, by linarith [hb.2]⟩)
        (fun ⟨a, ha⟩ ↦ hpos ⟨a, ha.1, by linarith [ha.2]⟩) ?_
      filter_upwards [hval_ae, hae_ne1] with t ⟨_, h2, h3⟩ ⟨hn1, hnm1⟩
      refine ⟨fun h ↦ h2 (by linarith),
        fun h ↦ h3 (by simpa [abs_neg] using h),
        fun h ↦ hnm1 (by linarith),
        fun h ↦ hn1 (by linarith)⟩
    · let v : ℝ → EuclideanSpace ℝ (Fin 1) :=
        fun t ↦ EuclideanSpace.single 0 (if t < 0 then (1 : ℝ) else 0)
      refine ⟨v, ⟨1, Or.inl rfl, Or.inl ⟨0, le_rfl, fun _ _ ↦ rfl⟩⟩, ?_, fun t ht ↦ ?_⟩
      · filter_upwards [hval_ae, hae_ne1, ae_restrict_mem measurableSet_Icc] with t
          ⟨_, _, h3⟩ ⟨hn1, hnm1⟩ htIcc
        have hle1 : f t ≤ 1 := by by_contra hgt; push Not at hgt; exact hpos ⟨t, htIcc, hgt⟩
        have hge1 : -1 ≤ f t := by by_contra hlt; push Not at hlt; exact hneg ⟨t, htIcc, hlt⟩
        have habs : |f t| < 1 := abs_lt.mpr
          ⟨lt_of_le_of_ne hge1 hnm1.symm, lt_of_le_of_ne hle1 hn1⟩
        have hnot : ¬ t < 0 := not_lt.mpr htIcc.1
        ext j; simp [v, hnot, h3 habs]
      · simp [v, not_lt.mpr (hT.le.trans ht.le)]

private theorem exists_twoBranchSwitch_of_abnormalExtremal_fun
    {A : Matrix (Fin 2) (Fin 2) ℝ} {B : Matrix (Fin 2) (Fin 1) ℝ}
    {T : ℝ} (hT : 0 < T) {x₀ : EuclideanSpace ℝ (Fin 2)} {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (habn : IsAbnormalExtremal A B T x₀ u)
    {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀_max : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ ≤ 1 →
        abnormalHamiltonian A B (adjointTrajectory A p₀ t) (stateTrajectory A B x₀ u t) v ≤
          abnormalHamiltonian A B (adjointTrajectory A p₀ t) (stateTrajectory A B x₀ u t) (u t))
    {f : ℝ → ℝ}
    (hf_eq : ∀ t : ℝ, (matCLM Bᵀ (adjointTrajectory A p₀ t)).ofLp 0 = f t)
    (hf_cont : Continuous f)
    (hzero : ∀ a b : ℝ, f a = 0 → f b = 0 → a = b) :
    ∃ v : ℝ → EuclideanSpace ℝ (Fin 1),
      IsTwoBranchSwitchControl v ∧
      u =ᵐ[volume.restrict (Icc 0 T)] v ∧
      ∀ t : ℝ, T < t → v t = 0 := by
  have hu := habn.1
  have hval_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (0 < f t → u t = EuclideanSpace.single 0 1) ∧
      (f t < 0 → u t = EuclideanSpace.single 0 (-1)) := by
    filter_upwards [hp₀_max,
      ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hu.2 t ht] with t ht_max hut
    have hmax := (abnormalHamiltonian_max_iff A B _ _ hut).mp ht_max
    have hne : ∀ h : f t ≠ 0, matCLM Bᵀ (adjointTrajectory A p₀ t) ≠ 0 := fun hf h0 ↦ by
      apply hf; rw [← hf_eq t, h0]; rfl
    refine ⟨fun hf_pos ↦ ?_, fun hf_neg ↦ ?_⟩
    · have hsmul := hmax (hne hf_pos.ne')
      ext j; fin_cases j
      rw [hsmul, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.norm_eq, Fin.sum_univ_one,
        Fin.zero_eta, hf_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs,
        abs_of_pos hf_pos, inv_mul_cancel₀ hf_pos.ne']
      simp
    · have hsmul := hmax (hne hf_neg.ne)
      ext j; fin_cases j
      rw [hsmul, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.norm_eq, Fin.sum_univ_one,
        Fin.zero_eta, hf_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs, abs_of_neg hf_neg]
      simp [inv_neg, mul_comm, mul_inv_cancel₀ hf_neg.ne]
  have hfinite_ae (s : Set ℝ) (hs : s.Finite) :
      ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∉ s :=
    ae_restrict_of_ae (ae_iff.mpr (by simpa [not_not] using hs.countable.measure_zero volume))
  have hno_cross {x y : ℝ} (hno : ∀ z ∈ Set.uIcc x y, f z ≠ 0) :
      (0 < f x → 0 < f y) ∧ (f x < 0 → f y < 0) := by
    have hne : f y ≠ 0 := hno y right_mem_uIcc
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩ <;> by_contra hbad <;> push Not at hbad
    · obtain ⟨z, hz, hfz⟩ := intermediate_value_uIcc hf_cont.continuousOn
        (Set.mem_uIcc.mpr (Or.inr ⟨hbad, hx.le⟩))
      exact hno z hz hfz
    · obtain ⟨z, hz, hfz⟩ := intermediate_value_uIcc hf_cont.continuousOn
        (Set.mem_uIcc.mpr (Or.inl ⟨hx.le, hbad⟩))
      exact hno z hz hfz
  by_cases hroot : ∃ r ∈ Ioo 0 T, f r = 0
  · obtain ⟨r, hrIoo, hfr⟩ := hroot
    have hf0 : f 0 ≠ 0 := fun h0 ↦ hrIoo.1.ne' (hzero 0 r h0 hfr).symm
    have hfT : f T ≠ 0 := fun hT0 ↦ hrIoo.2.ne (hzero r T hfr hT0)
    have hno_left {t : ℝ} (ht0 : 0 ≤ t) (htr : t < r) : ∀ z ∈ Set.uIcc 0 t, f z ≠ 0 :=
      fun z hz hfz ↦ by
        have hzeq := hzero z r hfz hfr
        rw [Set.uIcc_of_le ht0] at hz
        linarith [hz.2]
    have hno_right {t : ℝ} (hrt : r < t) (htT : t ≤ T) : ∀ z ∈ Set.uIcc T t, f z ≠ 0 :=
      fun z hz hfz ↦ by
        have hzeq := hzero z r hfz hfr
        rw [Set.uIcc_comm, Set.uIcc_of_le htT] at hz
        linarith [hz.1]
    let ε₀ : ℝ := if 0 < f 0 then 1 else -1
    let εT : ℝ := if 0 < f T then 1 else -1
    by_cases hsame : ε₀ = εT
    · let v : ℝ → EuclideanSpace ℝ (Fin 1) :=
        fun t ↦ EuclideanSpace.single 0 (if t < T then ε₀ else 0)
      have hε₀ : ε₀ = 1 ∨ ε₀ = -1 := by dsimp only [ε₀]; split_ifs <;> simp
      refine ⟨v, ⟨ε₀, hε₀, Or.inl ⟨T, hT.le, fun _ _ ↦ rfl⟩⟩, ?_, fun t ht ↦ ?_⟩
      · filter_upwards [hval_ae, hfinite_ae {r, T} (Set.toFinite _),
            ae_restrict_mem measurableSet_Icc] with t ⟨h1, h2⟩ hts htIcc
        have hner : t ≠ r := fun h ↦ hts (by simp [h])
        have hneT : t ≠ T := fun h ↦ hts (by simp [h])
        have ht_ltT : t < T := lt_of_le_of_ne htIcc.2 hneT
        dsimp only [v]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht_ltT h]
        rcases lt_or_gt_of_ne hner with htr | hrt
        · have hs0 := hno_cross (hno_left htIcc.1 htr)
          dsimp only [ε₀]; split_ifs with hp
          · exact h1 (hs0.1 hp)
          · exact h2 (hs0.2 (lt_of_le_of_ne (not_lt.mp hp) hf0))
        · have hsT := hno_cross (hno_right hrt htIcc.2)
          by_cases hp0 : 0 < f 0 <;> by_cases hpT : 0 < f T <;>
            simp only [ε₀, εT, hp0, hpT, ↓reduceIte] at hsame ⊢
          · exact h1 (hsT.1 hpT)
          · norm_num at hsame
          · norm_num at hsame
          · exact h2 (hsT.2 (lt_of_le_of_ne (not_lt.mp hpT) hfT))
      · simp [v, not_lt.mpr ht.le]
    · let v : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦
        EuclideanSpace.single 0 (if t < r then -εT else if r ≤ t ∧ t < T then εT else 0)
      have hεT : εT = 1 ∨ εT = -1 := by dsimp only [εT]; split_ifs <;> simp
      refine ⟨v, ⟨εT, hεT, Or.inr (Or.inr ⟨r, r, T, hrIoo.1.le, le_rfl, hrIoo.2.le,
        fun _ _ ↦ rfl⟩)⟩, ?_, fun t ht ↦ ?_⟩
      · filter_upwards [hval_ae, hfinite_ae {r, T} (Set.toFinite _),
            ae_restrict_mem measurableSet_Icc] with t ⟨h1, h2⟩ hts htIcc
        have hner : t ≠ r := fun h ↦ hts (by simp [h])
        have hneT : t ≠ T := fun h ↦ hts (by simp [h])
        dsimp only [v]
        rcases lt_or_gt_of_ne hner with htr | hrt
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd htr h]
          have hs0 := hno_cross (hno_left htIcc.1 htr)
          have hopp : -εT = ε₀ := by
            dsimp only [ε₀, εT] at hsame ⊢; split_ifs at hsame ⊢ <;> simp_all
          rw [hopp]; dsimp only [ε₀]; split_ifs with hp
          · exact h1 (hs0.1 hp)
          · exact h2 (hs0.2 (lt_of_le_of_ne (not_lt.mp hp) hf0))
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hrt.le),
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hrt.le, lt_of_le_of_ne htIcc.2 hneT⟩ h]
          have hsT := hno_cross (hno_right hrt htIcc.2)
          dsimp only [εT]; split_ifs with hpT
          · exact h1 (hsT.1 hpT)
          · exact h2 (hsT.2 (lt_of_le_of_ne (not_lt.mp hpT) hfT))
      · simp [v, not_lt.mpr (hrIoo.2.le.trans ht.le), not_lt.mpr ht.le]
  · have hno_Ioo : ∀ z ∈ Ioo 0 T, f z ≠ 0 := fun z hz hfz ↦ hroot ⟨z, hz, hfz⟩
    have hm : 0 < T / 2 ∧ T / 2 < T := ⟨half_pos hT, by linarith⟩
    have hno_half {t : ℝ} (ht : t ∈ Ioo 0 T) : ∀ z ∈ Set.uIcc (T / 2) t, f z ≠ 0 :=
      fun z hz ↦ hno_Ioo z ⟨lt_of_lt_of_le (lt_min hm.1 ht.1) hz.1,
        lt_of_le_of_lt hz.2 (max_lt hm.2 ht.2)⟩
    let ε : ℝ := if 0 < f (T / 2) then 1 else -1
    have hε : ε = 1 ∨ ε = -1 := by dsimp only [ε]; split_ifs <;> simp
    let v : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ EuclideanSpace.single 0 (if t < T then ε else 0)
    refine ⟨v, ⟨ε, hε, Or.inl ⟨T, hT.le, fun _ _ ↦ rfl⟩⟩, ?_, fun t ht ↦ ?_⟩
    · filter_upwards [hval_ae, hfinite_ae {0, T} (Set.toFinite _),
          ae_restrict_mem measurableSet_Icc] with t ⟨h1, h2⟩ hts htIcc
      have hne0 : t ≠ 0 := fun h ↦ hts (by simp [h])
      have hneT : t ≠ T := fun h ↦ hts (by simp [h])
      have htIoo : t ∈ Ioo 0 T := ⟨lt_of_le_of_ne htIcc.1 hne0.symm, lt_of_le_of_ne htIcc.2 hneT⟩
      have hsm := hno_cross (hno_half htIoo)
      dsimp only [v]; rw [ite_eq_left_iff.mpr fun h ↦ absurd htIoo.2 h]
      dsimp only [ε]; split_ifs with hp
      · exact h1 (hsm.1 hp)
      · exact h2 (hsm.2 (lt_of_le_of_ne (not_lt.mp hp) (hno_Ioo (T / 2) hm)))
    · simp [v, not_lt.mpr ht.le]

/-- General Proposition 7/8 switching-structure deduction for `2 × 1` linear systems whose
nontrivial switching functions decay to `0` at `+∞` and have at most one critical point and at most
one root on `ℝ`. -/
theorem exists_twoBranchSwitch_of_isOptimalFinite_fun
    {A : Matrix (Fin 2) (Fin 2) ℝ} {B : Matrix (Fin 2) (Fin 1) ℝ}
    (hctrl : Matrix.IsControllable A B) {T : ℝ} (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin 2)} {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hu : IsOptimalFinite A B T x₀ u)
    (hsw : ∀ p₀ : EuclideanSpace ℝ (Fin 2), p₀ ≠ 0 →
      ∃ f f' : ℝ → ℝ,
        (∀ t : ℝ, (matCLM Bᵀ (adjointTrajectory A p₀ t)).ofLp 0 = f t) ∧
        (∀ t : ℝ, HasDerivAt f (f' t) t) ∧
        Tendsto f atTop (𝓝 0) ∧
        (∀ a b : ℝ, f' a = 0 → f' b = 0 → a = b) ∧
        (∀ a b : ℝ, f a = 0 → f b = 0 → a = b)) :
    ∃ v : ℝ → EuclideanSpace ℝ (Fin 1),
      IsTwoBranchSwitchControl v ∧
      u =ᵐ[volume.restrict (Icc 0 T)] v ∧
      ∀ t : ℝ, T < t → v t = 0 := by
  rcases exists_extremal_of_optimalFinite hctrl hT hu.1 hu.2.1
    (fun v hv hxv ↦ hu.2.2 ▸ optCostFinite_le_costFinite hT.le hv hxv) with hnorm | habn
  · have hnorm' := hnorm
    obtain ⟨_, _, p₀, hp₀_max⟩ := hnorm'
    by_cases hp₀ : p₀ = 0
    · let v : ℝ → EuclideanSpace ℝ (Fin 1) :=
        fun t ↦ EuclideanSpace.single 0 (if t < 0 then (1 : ℝ) else 0)
      refine ⟨v, ⟨1, Or.inl rfl, Or.inl ⟨0, le_rfl, fun _ _ ↦ rfl⟩⟩, ?_, fun t ht ↦ ?_⟩
      · filter_upwards [hp₀_max,
          ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hu.1.2 t ht,
          ae_restrict_mem measurableSet_Icc] with t ht_max hut htIcc
        have hlt1 : ‖matCLM Bᵀ (adjointTrajectory A p₀ t)‖ < 1 := by
          simp [hp₀, adjointTrajectory_def]
        rw [((normalHamiltonian_max_iff A B _ _ hut).mp ht_max).2.1 hlt1]
        ext j; simp [v, not_lt.mpr htIcc.1]
      · simp [v, not_lt.mpr (hT.le.trans ht.le)]
    · obtain ⟨f, f', hf_eq, hf_deriv, hlim, hcrit, _⟩ := hsw p₀ hp₀
      exact exists_twoBranchSwitch_of_normalExtremal_fun hT hnorm hp₀_max hf_eq hf_deriv hlim hcrit
  · have habn' := habn
    obtain ⟨_, _, p₀, hp₀, hp₀_max⟩ := habn'
    obtain ⟨f, f', hf_eq, hf_deriv, _, _, hzero⟩ := hsw p₀ hp₀
    exact exists_twoBranchSwitch_of_abnormalExtremal_fun hT habn hp₀_max hf_eq
      (continuous_iff_continuousAt.mpr fun t ↦ (hf_deriv t).continuousAt) hzero

end TwoBranchSwitching

/-! ### Shared Exponential ODE and Scalar Integral Helpers -/

section SharedHelpers

/-- Characterizes `NormedSpace.exp (t • A)` by the matrix linear ODE `M' = A M`, `M(0) = 1`. -/
theorem exp_smul_eq_of_hasDerivAt {A : Matrix (Fin 2) (Fin 2) ℝ}
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (h0 : M 0 = 1)
    (hderiv : ∀ t : ℝ, HasDerivAt M (A * M t) t) (t : ℝ) :
    NormedSpace.exp (t • A) = M t := by
  let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    (LinearMap.mulLeft ℝ A).toContinuousLinearMap
  have hL_M : ODE.IsLinearSol L 0 M :=
    ODE.isLinearSol_iff.mpr fun s ↦ by simpa [L] using hderiv s
  have hL_exp : ODE.IsLinearSol L 0 (fun s : ℝ ↦ NormedSpace.exp (s • A)) :=
    ODE.isLinearSol_iff.mpr fun s ↦ by simpa [L] using hasDerivAt_exp_smul_const' A s
  have h1 := ODE.eq_exp_smul_of_isLinearSol_zero hL_M t 0
  have h2 := ODE.eq_exp_smul_of_isLinearSol_zero hL_exp t 0
  have he0 : NormedSpace.exp ((0 : ℝ) • A) = 1 := by simp
  rw [h2, he0, ← h0, ← h1]

/-- Closed-form definite integral `∫_a^b exp(-c t) dt = (exp(-c a) - exp(-c b)) / c` (`c ≠ 0`). -/
theorem integral_exp_neg_mul (c a b : ℝ) (hc : c ≠ 0) :
    (∫ t in a..b, Real.exp (-c * t)) = (Real.exp (-c * a) - Real.exp (-c * b)) / c := by
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ (-Real.exp (-c * s)) / c) (Real.exp (-c * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) t := by
      simpa using (hasDerivAt_id t).const_mul (-c)
    refine (((Real.hasDerivAt_exp (-c * t)).comp t h1).neg.div_const c).congr_deriv ?_
    field_simp [hc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  ring

end SharedHelpers

end Papers.arxiv_2404_07913
