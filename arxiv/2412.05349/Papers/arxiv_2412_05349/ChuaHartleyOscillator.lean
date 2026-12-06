module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilyasse Lamrani, Hanaa Zitane, Delfim F. M.
   Torres, "Controllability and observability of tempered fractional differential systems",
   arXiv:2412.05349, https://arxiv.org/abs/2412.05349, DOI:
   https://doi.org/10.1016/j.cnsns.2024.108501. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2412_05349.Observability

/-!
# Chua--Hartley Oscillator Model

Formalizes Example 2 (Section 4.2, `\label{subsec:C:H:oscil}`) of Ilyasse Lamrani, Hanaa Zitane,
and Delfim F. M. Torres, *Controllability and observability of tempered fractional differential
systems* (`arXiv:2412.05349`): the cubic nonlinear Chua--Hartley oscillator (`\label{oscia2}`),
augmented output (`\label{augobs}`), linearization around the origin (`\label{oscia2l}`), exact
entrywise Kalman observability matrix, unconditional observability and rank `3` for every parameter
`δ : ℝ`, and the Section 3.2 observability Gramian, initial-state reconstruction, and classical
solution uniqueness bridges.

## Main declarations

- `Papers.«arxiv-2412.05349».chuaHartleyNonlinearRhs`,
  `Papers.«arxiv-2412.05349».chuaHartleyLinearA`, `Papers.«arxiv-2412.05349».chuaHartleyB`,
  `Papers.«arxiv-2412.05349».chuaHartleyC`,
  `Papers.«arxiv-2412.05349».chuaHartleyNonlinearRhs_sub_linear`.
- `Papers.«arxiv-2412.05349».chuaHartleyC_mul_A`,
  `Papers.«arxiv-2412.05349».chuaHartleyC_mul_A_sq`,
  `Papers.«arxiv-2412.05349».chuaHartleyObservabilityEntry`,
  `Papers.«arxiv-2412.05349».chuaHartleyObservabilityMatrix`,
  `Papers.«arxiv-2412.05349».chuaHartleyC_mul_A_sq_ne_printed`.
- `Papers.«arxiv-2412.05349».isObservable_chuaHartley`,
  `Papers.«arxiv-2412.05349».observabilityRank_chuaHartley`,
  `Papers.«arxiv-2412.05349».isObservableOn_chuaHartley`,
  `Papers.«arxiv-2412.05349».posDef_chuaHartleyObservabilityGramian`,
  `Papers.«arxiv-2412.05349».isUnit_chuaHartleyObservabilityGramian`,
  `Papers.«arxiv-2412.05349».observabilityReconstruction_chuaHartley`,
  `Papers.«arxiv-2412.05349».eqOn_of_isTemperedLinearSolution_chuaHartley`.

## Source correspondence

* `Lamrani-Zitane-Torres-rv.tex` (`\label{subsec:C:H:oscil}`):
  - `\label{oscia2}`, `\label{augobs}`, `\label{oscia2l}`: `chuaHartleyNonlinearRhs`,
    `chuaHartleyLinearA`, `chuaHartleyB`, `chuaHartleyC`, `chuaHartleyNonlinearRhs_sub_linear`,
    `chuaHartleyC_mul_A`, `chuaHartleyC_mul_A_sq`, `chuaHartleyObservabilityMatrix`,
    `isObservable_chuaHartley`, `observabilityRank_chuaHartley`, `isObservableOn_chuaHartley`,
    `posDef_chuaHartleyObservabilityGramian`.
-/

public section

namespace Papers.arxiv_2412_05349

open Set
open scoped Matrix

section ChuaHartleyOscillator

/-- Right-hand side of the nonlinear Chua--Hartley oscillator (`\eqref{oscia2}`). -/
noncomputable def chuaHartleyNonlinearRhs (δ : ℝ) (y : Fin 3 → ℝ) (u : ℝ) : Fin 3 → ℝ :=
  fun i ↦
    if i = 0 then δ * (y 1 + (y 0 - 2 * y 0 ^ 3) / 7)
    else if i = 1 then y 0 - y 1 + y 2 + u
    else -(100 / 7 : ℝ) * y 1

/-- Definitional unfolding of `chuaHartleyNonlinearRhs`. -/
theorem chuaHartleyNonlinearRhs_def (δ : ℝ) (y : Fin 3 → ℝ) (u : ℝ) :
    chuaHartleyNonlinearRhs δ y u =
      fun i ↦
        if i = 0 then δ * (y 1 + (y 0 - 2 * y 0 ^ 3) / 7)
        else if i = 1 then y 0 - y 1 + y 2 + u
        else -(100 / 7 : ℝ) * y 1 := by rfl

/-- Componentwise evaluation of `chuaHartleyNonlinearRhs`. -/
@[simp, grind =]
theorem chuaHartleyNonlinearRhs_apply (δ : ℝ) (y : Fin 3 → ℝ) (u : ℝ) (i : Fin 3) :
    chuaHartleyNonlinearRhs δ y u i =
      if i = 0 then δ * (y 1 + (y 0 - 2 * y 0 ^ 3) / 7)
      else if i = 1 then y 0 - y 1 + y 2 + u
      else -(100 / 7 : ℝ) * y 1 := by rfl

/-- Linearized state matrix `A` of the Chua--Hartley oscillator (`\eqref{oscia2l}`). -/
noncomputable def chuaHartleyLinearA (δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then δ / 7 else if j = 1 then δ else 0)
    else if i = 1 then
      (if j = 0 then 1 else if j = 1 then -1 else 1)
    else
      (if j = 1 then -(100 / 7 : ℝ) else 0)

/-- Definitional unfolding of `chuaHartleyLinearA`. -/
theorem chuaHartleyLinearA_def (δ : ℝ) :
    chuaHartleyLinearA δ =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then δ / 7 else if j = 1 then δ else 0)
        else if i = 1 then
          (if j = 0 then 1 else if j = 1 then -1 else 1)
        else
          (if j = 1 then -(100 / 7 : ℝ) else 0) := by rfl

/-- Entrywise evaluation of `chuaHartleyLinearA`. -/
@[simp, grind =]
theorem chuaHartleyLinearA_apply (δ : ℝ) (i j : Fin 3) :
    chuaHartleyLinearA δ i j =
      if i = 0 then
        (if j = 0 then δ / 7 else if j = 1 then δ else 0)
      else if i = 1 then
        (if j = 0 then 1 else if j = 1 then -1 else 1)
      else
        (if j = 1 then -(100 / 7 : ℝ) else 0) := by rfl

/-- Input column matrix `B = [0; 1; 0]` of the Chua--Hartley oscillator (`\eqref{oscia2l}`). -/
def chuaHartleyB : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

/-- Definitional unfolding of `chuaHartleyB`. -/
theorem chuaHartleyB_def :
    chuaHartleyB = Matrix.of fun i (_ : Fin 1) ↦ if i = 1 then 1 else 0 := by rfl

/-- Entrywise evaluation of `chuaHartleyB`. -/
@[simp, grind =]
theorem chuaHartleyB_apply (i : Fin 3) (j : Fin 1) :
    chuaHartleyB i j = if i = 1 then 1 else 0 := by rfl

/-- Augmented output matrix `C = [1, 0, 1; 2, -1, 0]` of the Chua--Hartley oscillator
(`\eqref{augobs}`). -/
def chuaHartleyC : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 1 then 0 else 1)
    else (if j = 0 then 2 else if j = 1 then -1 else 0)

/-- Definitional unfolding of `chuaHartleyC`. -/
theorem chuaHartleyC_def :
    chuaHartleyC =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 1 then 0 else 1)
        else (if j = 0 then 2 else if j = 1 then -1 else 0) := by rfl

/-- Entrywise evaluation of `chuaHartleyC`. -/
@[simp, grind =]
theorem chuaHartleyC_apply (i : Fin 2) (j : Fin 3) :
    chuaHartleyC i j =
      if i = 0 then (if j = 1 then 0 else 1)
      else (if j = 0 then 2 else if j = 1 then -1 else 0) := by rfl

/-- Exact nonlinear residual between `chuaHartleyNonlinearRhs` and its linearization
`chuaHartleyLinearA δ *ᵥ y + chuaHartleyB *ᵥ (fun _ ↦ u)`. -/
theorem chuaHartleyNonlinearRhs_sub_linear (δ : ℝ) (y : Fin 3 → ℝ) (u : ℝ) :
    chuaHartleyNonlinearRhs δ y u - (chuaHartleyLinearA δ *ᵥ y + chuaHartleyB *ᵥ (fun _ ↦ u)) =
      fun i ↦ if i = 0 then -(2 * δ / 7) * y 0 ^ 3 else 0 := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- Exact entrywise formula for the product `chuaHartleyC * chuaHartleyLinearA δ`. -/
theorem chuaHartleyC_mul_A (δ : ℝ) :
    chuaHartleyC * chuaHartleyLinearA δ =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then δ / 7 else if j = 1 then δ - 100 / 7 else 0)
        else
          (if j = 0 then 2 * δ / 7 - 1 else if j = 1 then 2 * δ + 1 else -1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

/-- Exact entrywise formula for `chuaHartleyC * (chuaHartleyLinearA δ) ^ 2`:
row `0` is `(δ^2/49 + δ - 100/7, δ^2/7 - δ + 100/7, δ - 100/7)` and row `1` is
`(2*δ^2/49 + 13*δ/7 + 1, 2*δ^2/7 - 3*δ + 93/7, 2*δ + 1)`. -/
theorem chuaHartleyC_mul_A_sq (δ : ℝ) :
    chuaHartleyC * chuaHartleyLinearA δ ^ 2 =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then δ ^ 2 / 49 + δ - 100 / 7
          else if j = 1 then δ ^ 2 / 7 - δ + 100 / 7
          else δ - 100 / 7)
        else
          (if j = 0 then 2 * δ ^ 2 / 49 + 13 * δ / 7 + 1
          else if j = 1 then 2 * δ ^ 2 / 7 - 3 * δ + 93 / 7
          else 2 * δ + 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

/-- Exact entry formula for the three-block Kalman observability matrix of the linearized
Chua--Hartley oscillator indexed by `p : Fin 3 × Fin 2` and `j : Fin 3`. -/
noncomputable def chuaHartleyObservabilityEntry (δ : ℝ) (p : Fin 3 × Fin 2) (j : Fin 3) : ℝ :=
  if p.1 = 0 then chuaHartleyC p.2 j
  else if p.1 = 1 then
    if p.2 = 0 then
      (if j = 0 then δ / 7 else if j = 1 then δ - 100 / 7 else 0)
    else
      (if j = 0 then 2 * δ / 7 - 1 else if j = 1 then 2 * δ + 1 else -1)
  else
    if p.2 = 0 then
      (if j = 0 then δ ^ 2 / 49 + δ - 100 / 7
      else if j = 1 then δ ^ 2 / 7 - δ + 100 / 7
      else δ - 100 / 7)
    else
      (if j = 0 then 2 * δ ^ 2 / 49 + 13 * δ / 7 + 1
      else if j = 1 then 2 * δ ^ 2 / 7 - 3 * δ + 93 / 7
      else 2 * δ + 1)

/-- Definitional unfolding of `chuaHartleyObservabilityEntry`. -/
theorem chuaHartleyObservabilityEntry_def (δ : ℝ) (p : Fin 3 × Fin 2) (j : Fin 3) :
    chuaHartleyObservabilityEntry δ p j =
      if p.1 = 0 then chuaHartleyC p.2 j
      else if p.1 = 1 then
        if p.2 = 0 then
          (if j = 0 then δ / 7 else if j = 1 then δ - 100 / 7 else 0)
        else
          (if j = 0 then 2 * δ / 7 - 1 else if j = 1 then 2 * δ + 1 else -1)
      else
        if p.2 = 0 then
          (if j = 0 then δ ^ 2 / 49 + δ - 100 / 7
          else if j = 1 then δ ^ 2 / 7 - δ + 100 / 7
          else δ - 100 / 7)
        else
          (if j = 0 then 2 * δ ^ 2 / 49 + 13 * δ / 7 + 1
          else if j = 1 then 2 * δ ^ 2 / 7 - 3 * δ + 93 / 7
          else 2 * δ + 1) := by rfl

/-- Entrywise evaluation of `chuaHartleyObservabilityEntry`. -/
@[simp, grind =]
theorem chuaHartleyObservabilityEntry_apply (δ : ℝ) (p : Fin 3 × Fin 2) (j : Fin 3) :
    chuaHartleyObservabilityEntry δ p j =
      if p.1 = 0 then chuaHartleyC p.2 j
      else if p.1 = 1 then
        if p.2 = 0 then
          (if j = 0 then δ / 7 else if j = 1 then δ - 100 / 7 else 0)
        else
          (if j = 0 then 2 * δ / 7 - 1 else if j = 1 then 2 * δ + 1 else -1)
      else
        if p.2 = 0 then
          (if j = 0 then δ ^ 2 / 49 + δ - 100 / 7
          else if j = 1 then δ ^ 2 / 7 - δ + 100 / 7
          else δ - 100 / 7)
        else
          (if j = 0 then 2 * δ ^ 2 / 49 + 13 * δ / 7 + 1
          else if j = 1 then 2 * δ ^ 2 / 7 - 3 * δ + 93 / 7
          else 2 * δ + 1) := by rfl

/-- The Kalman observability matrix of the linearized Chua--Hartley oscillator. -/
noncomputable def chuaHartleyObservabilityMatrix (δ : ℝ) : Matrix (Fin 3 × Fin 2) (Fin 3) ℝ :=
  Matrix.observabilityMatrix (chuaHartleyLinearA δ) chuaHartleyC

/-- Definitional unfolding of `chuaHartleyObservabilityMatrix`. -/
theorem chuaHartleyObservabilityMatrix_def (δ : ℝ) :
    chuaHartleyObservabilityMatrix δ =
      Matrix.observabilityMatrix (chuaHartleyLinearA δ) chuaHartleyC := by rfl

/-- Explicit entrywise identity for `chuaHartleyObservabilityMatrix`. -/
theorem chuaHartleyObservabilityMatrix_eq (δ : ℝ) :
    chuaHartleyObservabilityMatrix δ = Matrix.of (chuaHartleyObservabilityEntry δ) := by
  ext p j
  have happly := Matrix.observabilityMatrix_apply (chuaHartleyLinearA δ) chuaHartleyC p j
  rw [chuaHartleyObservabilityMatrix_def]
  refine happly.trans ?_
  rcases p with ⟨k, i⟩
  fin_cases k
  · simp
  · simpa using congrFun (congrFun (chuaHartleyC_mul_A δ) i) j
  · simpa using congrFun (congrFun (chuaHartleyC_mul_A_sq δ) i) j

/-- Entrywise evaluation of `chuaHartleyObservabilityMatrix`. -/
@[simp, grind =]
theorem chuaHartleyObservabilityMatrix_apply (δ : ℝ) (p : Fin 3 × Fin 2) (j : Fin 3) :
    chuaHartleyObservabilityMatrix δ p j = chuaHartleyObservabilityEntry δ p j := by
  rw [chuaHartleyObservabilityMatrix_eq, Matrix.of_apply]

/-- Comparison witness showing that the printed `C A^2` entries in Section 4.2 (lines 1250–1253)
differ from the true matrix product `chuaHartleyC * (chuaHartleyLinearA δ) ^ 2` (for instance at
`δ = 7`). -/
theorem chuaHartleyC_mul_A_sq_ne_printed :
    (chuaHartleyC * chuaHartleyLinearA 7 ^ 2 : Matrix (Fin 2) (Fin 3) ℝ) 0 0 ≠
      2 * 7 ^ 2 / 49 + 2 * 7 - 100 / 7 ∧
    (chuaHartleyC * chuaHartleyLinearA 7 ^ 2 : Matrix (Fin 2) (Fin 3) ℝ) 1 0 ≠
      2 * 7 ^ 2 / 49 + 10 * 7 / 7 + 1 := by
  rw [chuaHartleyC_mul_A_sq]
  constructor <;> norm_num

/-- For every parameter `δ : ℝ`, the linearized Chua--Hartley oscillator
`(chuaHartleyLinearA δ, chuaHartleyC)` is observable. -/
theorem isObservable_chuaHartley (δ : ℝ) :
    Matrix.IsObservable (chuaHartleyLinearA δ) chuaHartleyC := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro v hv
  have h00 : v 0 + v 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (hv 0) 0
  have h01 : 2 * v 0 - v 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg] using congrFun (hv 0) 1
  have h10 : δ / 7 * v 0 + (δ - 100 / 7) * v 1 = 0 := by
    simpa [chuaHartleyC_mul_A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      congrFun (hv 1) 0
  have h11 : (2 * δ / 7 - 1) * v 0 + (2 * δ + 1) * v 1 - v 2 = 0 := by
    simpa [chuaHartleyC_mul_A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg] using
      congrFun (hv 1) 1
  have hv2 : v 2 = -v 0 := by linarith
  have hv1 : v 1 = 2 * v 0 := by linarith
  have hlin1 : (15 * δ - 200) * v 0 = 0 := by
    rw [hv1] at h10
    linarith
  have hlin2 : (30 * δ + 14) * v 0 = 0 := by
    rw [hv1, hv2] at h11
    linarith
  have hv0 : v 0 = 0 := by
    have h414 : (-414 : ℝ) * v 0 = 0 := by linarith
    linarith
  ext i
  fin_cases i <;> simp [hv0, hv1, hv2]

/-- For every parameter `δ : ℝ`, the linearized Chua--Hartley oscillator has Kalman observability
rank `3`. -/
theorem observabilityRank_chuaHartley (δ : ℝ) :
    Matrix.observabilityRank (chuaHartleyLinearA δ) chuaHartleyC = 3 := by
  simpa using (Matrix.observabilityRank_eq_card_iff_isObservable
    (chuaHartleyLinearA δ) chuaHartleyC).mpr (isObservable_chuaHartley δ)

section ObservabilityBridges

/-- For every parameter `δ : ℝ`, `α > 0`, `t_f > 0`, and arbitrary input matrices `B, D` and
control `u`, the linearized Chua--Hartley oscillator is state observable on `[0, t_f]`. -/
theorem isObservableOn_chuaHartley {m : Type*} [Fintype m] {α ρ tf : ℝ} (hα : 0 < α)
    (htf : 0 < tf) (δ : ℝ) (B : Matrix (Fin 3) m ℝ) (D : Matrix (Fin 2) m ℝ)
    (u : ℝ → m → ℝ) :
    IsObservableOn α ρ (chuaHartleyLinearA δ) B chuaHartleyC D tf u :=
  (isObservableOn_iff_isObservable hα htf _ B _ D u).mpr (isObservable_chuaHartley δ)

/-- For every `δ : ℝ`, `α > 0`, and `t_f > 0`, the tempered observability Gramian of the
linearized Chua--Hartley oscillator on `[0, t_f]` is positive definite. -/
theorem posDef_chuaHartleyObservabilityGramian {α ρ tf : ℝ} (hα : 0 < α) (htf : 0 < tf)
    (δ : ℝ) :
    (temperedObservabilityGramian α ρ (chuaHartleyLinearA δ) chuaHartleyC tf).PosDef :=
  (posDef_temperedObservabilityGramian_iff_isObservable hα htf _ _).mpr
    (isObservable_chuaHartley δ)

/-- For every `δ : ℝ`, `α > 0`, and `t_f > 0`, the tempered observability Gramian of the
linearized Chua--Hartley oscillator on `[0, t_f]` is invertible. -/
theorem isUnit_chuaHartleyObservabilityGramian {α ρ tf : ℝ} (hα : 0 < α) (htf : 0 < tf)
    (δ : ℝ) :
    IsUnit (temperedObservabilityGramian α ρ (chuaHartleyLinearA δ) chuaHartleyC tf) :=
  (posDef_chuaHartleyObservabilityGramian (ρ := ρ) hα htf δ).isUnit

/-- Exact initial-state reconstruction from zero-input output history on `(0, t_f)` for the
linearized Chua--Hartley oscillator. -/
theorem observabilityReconstruction_chuaHartley {α ρ tf : ℝ} (hα : 0 < α) (htf : 0 < tf)
    (δ : ℝ) (y₀ : Fin 3 → ℝ) :
    observabilityReconstruction α ρ (chuaHartleyLinearA δ) chuaHartleyC tf
      (temperedOutput α ρ (chuaHartleyLinearA δ) chuaHartleyB chuaHartleyC 0 y₀ 0) = y₀ :=
  observabilityReconstruction_temperedOutput_zero hα htf.le chuaHartleyB 0 y₀
    (isUnit_chuaHartleyObservabilityGramian hα htf δ)

/-- Classical Caputo tempered ODE uniqueness from output measurements on `[0, t_f]` for the
linearized Chua--Hartley oscillator (`0 < α < 1`, `t_f > 0`). -/
theorem eqOn_of_isTemperedLinearSolution_chuaHartley {α ρ tf : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (htf : 0 < tf) (δ : ℝ) {y₁₀ y₂₀ : Fin 3 → ℝ} {u : ℝ → Fin 1 → ℝ} {y₁ y₂ : ℝ → Fin 3 → ℝ}
    (hu : ContinuousOn u (Icc 0 tf))
    (hy₁ : IsTemperedLinearSolution α ρ (chuaHartleyLinearA δ) chuaHartleyB y₁₀ u tf y₁)
    (hy₂ : IsTemperedLinearSolution α ρ (chuaHartleyLinearA δ) chuaHartleyB y₂₀ u tf y₂)
    (hz : ∀ t ∈ Icc 0 tf, chuaHartleyC *ᵥ y₁ t = chuaHartleyC *ᵥ y₂ t) :
    y₁₀ = y₂₀ ∧ EqOn y₁ y₂ (Icc 0 tf) :=
  eqOn_of_isTemperedLinearSolution_of_isObservableOn hα0 hα1 htf.le hu
    (isObservableOn_chuaHartley hα0 htf δ chuaHartleyB 0 u) hy₁ hy₂ (fun t ht ↦ by
      simpa using hz t ht)

end ObservabilityBridges

end ChuaHartleyOscillator

end Papers.arxiv_2412_05349
