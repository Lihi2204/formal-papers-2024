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
public import Papers.arxiv_2412_05349.Controllability

/-!
# Fractional-Order Chua's Circuit Model

Formalizes Example 1 (Section 4.1, `\label{subsec:Chua:Circuit}`) of Ilyasse Lamrani, Hanaa
Zitane, and Delfim F. M. Torres, *Controllability and observability of tempered fractional
differential systems* (`arXiv:2412.05349`): the piecewise-linear nonlinear circuit equations
(`\label{Circuitapp}`), linearization around the origin (`\label{linCircuitapp}`,
`\label{linCircuitapp2}`), exact Kalman controllability matrix, signed determinant `-δ`,
rank-`3` characterization for `δ ≠ 0`, Gramian positivity and open-loop steering
(`\eqref{Control1}`, `\eqref{Control2}`) via Section 3.1, numerical parameter instantiation, and
refutations of positive semidefiniteness for the two printed numerical Gramian tables.

## Main declarations

- `Papers.«arxiv-2412.05349».chuaNonlinearRhs`, `Papers.«arxiv-2412.05349».chuaLinearA`,
  `Papers.«arxiv-2412.05349».chuaB`, `Papers.«arxiv-2412.05349».chuaLinearRhs_eq`.
- `Papers.«arxiv-2412.05349».chuaControllabilityMatrix`,
  `Papers.«arxiv-2412.05349».det_chuaControllabilityMatrix`,
  `Papers.«arxiv-2412.05349».controllabilityRank_chuaLinear_of_ne_zero`,
  `Papers.«arxiv-2412.05349».isControllable_chuaLinear_of_ne_zero`,
  `Papers.«arxiv-2412.05349».not_isControllable_chuaLinear_zero`.
- `Papers.«arxiv-2412.05349».isCompleteControllableOn_chuaLinear`,
  `Papers.«arxiv-2412.05349».isClassicalCompleteControllableOn_chuaLinear`,
  `Papers.«arxiv-2412.05349».posDef_chuaControllabilityGramian`,
  `Papers.«arxiv-2412.05349».isUnit_chuaControllabilityGramian`.
- `Papers.«arxiv-2412.05349».chuaNumericalA`,
  `Papers.«arxiv-2412.05349».isControllable_chuaNumerical`,
  `Papers.«arxiv-2412.05349».controllabilityRank_chuaNumerical`,
  `Papers.«arxiv-2412.05349».posDef_chuaNumericalGramian`,
  `Papers.«arxiv-2412.05349».chuaNumericalPaperControl_steers_to_zero`,
  `Papers.«arxiv-2412.05349».chuaNumericalTargetSteering_reaches_desired_state`.
- `Papers.«arxiv-2412.05349».chuaPaperPrintedMatrixOne`,
  `Papers.«arxiv-2412.05349».chuaPaperPrintedMatrixTwo`,
  `Papers.«arxiv-2412.05349».not_posSemidef_chuaPaperPrintedMatrixOne`,
  `Papers.«arxiv-2412.05349».not_posSemidef_chuaPaperPrintedMatrixTwo`,
  `Papers.«arxiv-2412.05349».temperedControllabilityGramian_chuaNumerical_ne_printed`.

## Source correspondence

* `Lamrani-Zitane-Torres-rv.tex` (`\label{subsec:Chua:Circuit}`):
  - `\label{Circuitapp}`, `\label{linCircuitapp}`, `\label{linCircuitapp2}`,
    `\eqref{Control1}`, `\eqref{Control2}`: `chuaNonlinearRhs`, `chuaLinearA`, `chuaB`,
    `chuaLinearRhs_eq`, `chuaControllabilityMatrix`, `det_chuaControllabilityMatrix`,
    `controllabilityRank_chuaLinear_of_ne_zero`, `isControllable_chuaLinear_of_ne_zero`,
    `isCompleteControllableOn_chuaLinear`, `posDef_chuaControllabilityGramian`,
    `chuaNumericalA`, `isControllable_chuaNumerical`, `posDef_chuaNumericalGramian`,
    `chuaNumericalPaperControl_steers_to_zero`, `chuaNumericalTargetSteering_reaches_desired_state`,
    `chuaPaperPrintedMatrixOne`, `chuaPaperPrintedMatrixTwo`.
-/

public section

namespace Papers.arxiv_2412_05349

open MeasureTheory Set
open scoped Matrix

section ChuaCircuit

/-- Right-hand side of the nonlinear fractional-order Chua's circuit (`\eqref{Circuitapp}`). -/
noncomputable def chuaNonlinearRhs (δ β γ m₀ m₁ : ℝ) (y : Fin 3 → ℝ) (u : ℝ) : Fin 3 → ℝ :=
  fun i ↦
    if i = 0 then
      δ * (y 1 - y 0 - m₁ * y 0 - (1 / 2 : ℝ) * (m₀ - m₁) * (|y 0 + 1| - |y 0 - 1|))
    else if i = 1 then y 0 - y 1 + y 2
    else -β * y 1 - γ * y 2 + u

/-- Definitional unfolding of `chuaNonlinearRhs`. -/
theorem chuaNonlinearRhs_def (δ β γ m₀ m₁ : ℝ) (y : Fin 3 → ℝ) (u : ℝ) :
    chuaNonlinearRhs δ β γ m₀ m₁ y u =
      fun i ↦
        if i = 0 then
          δ * (y 1 - y 0 - m₁ * y 0 - (1 / 2 : ℝ) * (m₀ - m₁) * (|y 0 + 1| - |y 0 - 1|))
        else if i = 1 then y 0 - y 1 + y 2
        else -β * y 1 - γ * y 2 + u := by rfl

/-- Componentwise evaluation of `chuaNonlinearRhs`. -/
@[simp, grind =]
theorem chuaNonlinearRhs_apply (δ β γ m₀ m₁ : ℝ) (y : Fin 3 → ℝ) (u : ℝ) (i : Fin 3) :
    chuaNonlinearRhs δ β γ m₀ m₁ y u i =
      if i = 0 then
        δ * (y 1 - y 0 - m₁ * y 0 - (1 / 2 : ℝ) * (m₀ - m₁) * (|y 0 + 1| - |y 0 - 1|))
      else if i = 1 then y 0 - y 1 + y 2
      else -β * y 1 - γ * y 2 + u := by rfl

/-- Linearized state matrix `A` of Chua's circuit around the origin (`\eqref{linCircuitapp2}`). -/
def chuaLinearA (δ β γ m₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then -δ * (1 + m₀) else if j = 1 then δ else 0)
    else if i = 1 then
      (if j = 0 then 1 else if j = 1 then -1 else 1)
    else
      (if j = 0 then 0 else if j = 1 then -β else -γ)

/-- Definitional unfolding of `chuaLinearA`. -/
theorem chuaLinearA_def (δ β γ m₀ : ℝ) :
    chuaLinearA δ β γ m₀ =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then -δ * (1 + m₀) else if j = 1 then δ else 0)
        else if i = 1 then
          (if j = 0 then 1 else if j = 1 then -1 else 1)
        else
          (if j = 0 then 0 else if j = 1 then -β else -γ) := by rfl

/-- Entrywise evaluation of `chuaLinearA`. -/
@[simp, grind =]
theorem chuaLinearA_apply (δ β γ m₀ : ℝ) (i j : Fin 3) :
    chuaLinearA δ β γ m₀ i j =
      if i = 0 then
        (if j = 0 then -δ * (1 + m₀) else if j = 1 then δ else 0)
      else if i = 1 then
        (if j = 0 then 1 else if j = 1 then -1 else 1)
      else
        (if j = 0 then 0 else if j = 1 then -β else -γ) := by rfl

/-- Input column matrix `B = [0; 0; 1]` of Chua's circuit (`\eqref{linCircuitapp2}`). -/
def chuaB : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 2 then 1 else 0

/-- Definitional unfolding of `chuaB`. -/
theorem chuaB_def : chuaB = Matrix.of fun i (_ : Fin 1) ↦ if i = 2 then 1 else 0 := by rfl

/-- Entrywise evaluation of `chuaB`. -/
@[simp, grind =]
theorem chuaB_apply (i : Fin 3) (j : Fin 1) :
    chuaB i j = if i = 2 then 1 else 0 := by rfl

/-- `chuaB` is the single-column replication of its column `0`. -/
theorem chuaB_eq_replicateCol :
    chuaB = Matrix.replicateCol (Fin 1) (fun i ↦ chuaB i 0) := by
  ext i j
  fin_cases j
  rfl

/-- On the linear region `|y 0| ≤ 1`, the piecewise-linear Chua right-hand side `chuaNonlinearRhs`
coincides exactly with the affine linear system `chuaLinearA δ β γ m₀ *ᵥ y + chuaB *ᵥ (fun _ ↦ u)`.
-/
theorem chuaLinearRhs_eq {δ β γ m₀ m₁ : ℝ} {y : Fin 3 → ℝ} {u : ℝ} (hy : |y 0| ≤ 1) :
    chuaNonlinearRhs δ β γ m₀ m₁ y u =
      chuaLinearA δ β γ m₀ *ᵥ y + chuaB *ᵥ (fun _ ↦ u) := by
  have hbounds : -1 ≤ y 0 ∧ y 0 ≤ 1 := abs_le.mp hy
  have hpos : |y 0 + 1| = y 0 + 1 := abs_of_nonneg (by linarith)
  have hneg : |y 0 - 1| = -(y 0 - 1) := abs_of_nonpos (by linarith)
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, chuaNonlinearRhs_apply, ↓reduceIte, Pi.add_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_one, chuaLinearA_apply,
      Fin.reduceEq, chuaB_apply, hpos, hneg]
    ring
  · simp only [Fin.mk_one, Fin.isValue, chuaNonlinearRhs_apply, Fin.reduceEq, ↓reduceIte,
      Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_one,
      chuaLinearA_apply, chuaB_apply]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, chuaNonlinearRhs_apply, Fin.reduceEq, ↓reduceIte,
      Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_one,
      chuaLinearA_apply, chuaB_apply]
    ring

/-- Single-input Kalman controllability matrix `[b, A b, A^2 b]` of the linearized Chua's circuit,
where `b = fun i ↦ chuaB i 0`. -/
def chuaControllabilityMatrix (δ β γ m₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.controllabilityVectorMatrix (chuaLinearA δ β γ m₀) (fun i ↦ chuaB i 0)

/-- Definitional unfolding of `chuaControllabilityMatrix`. -/
theorem chuaControllabilityMatrix_def (δ β γ m₀ : ℝ) :
    chuaControllabilityMatrix δ β γ m₀ =
      Matrix.controllabilityVectorMatrix (chuaLinearA δ β γ m₀) (fun i ↦ chuaB i 0) := by rfl

/-- Explicit matrix formula for `chuaControllabilityMatrix`:
`[0, 0, δ; 0, 1, -1 - γ; 1, -γ, -β + γ^2]`. -/
theorem chuaControllabilityMatrix_eq (δ β γ m₀ : ℝ) :
    chuaControllabilityMatrix δ β γ m₀ =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 2 then δ else 0)
        else if i = 1 then
          (if j = 0 then 0 else if j = 1 then 1 else -1 - γ)
        else
          (if j = 0 then 1 else if j = 1 then -γ else -β + γ ^ 2) := by
  ext i j
  have happly :=
    Matrix.controllabilityVectorMatrix_apply (chuaLinearA δ β γ m₀) (fun r ↦ chuaB r 0) i j
  rw [chuaControllabilityMatrix_def]
  refine happly.trans ?_
  fin_cases j <;> fin_cases i <;>
    simp [pow_two, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three];
    ring

/-- Entrywise evaluation of `chuaControllabilityMatrix`. -/
@[simp, grind =]
theorem chuaControllabilityMatrix_apply (δ β γ m₀ : ℝ) (i j : Fin 3) :
    chuaControllabilityMatrix δ β γ m₀ i j =
      if i = 0 then
        (if j = 2 then δ else 0)
      else if i = 1 then
        (if j = 0 then 0 else if j = 1 then 1 else -1 - γ)
      else
        (if j = 0 then 1 else if j = 1 then -γ else -β + γ ^ 2) := by
  rw [chuaControllabilityMatrix_eq, Matrix.of_apply]

/-- Exact signed determinant of the Chua's circuit controllability matrix:
`det [b, A b, A^2 b] = -δ`. -/
theorem det_chuaControllabilityMatrix (δ β γ m₀ : ℝ) :
    (chuaControllabilityMatrix δ β γ m₀).det = -δ := by
  rw [Matrix.det_fin_three]
  simp

/-- Whenever `δ ≠ 0`, the true determinant `-δ` of the Chua controllability matrix differs from
the unsigned value `δ` printed in the source paper. -/
theorem det_chuaControllabilityMatrix_ne {δ : ℝ} (β γ m₀ : ℝ) (hδ : δ ≠ 0) :
    (chuaControllabilityMatrix δ β γ m₀).det ≠ δ := by
  rw [det_chuaControllabilityMatrix]
  intro h
  apply hδ
  linarith

/-- For `δ ≠ 0`, the Chua's circuit controllability matrix has full rank `3`. -/
theorem rank_chuaControllabilityMatrix_of_ne_zero {δ : ℝ} (β γ m₀ : ℝ) (hδ : δ ≠ 0) :
    (chuaControllabilityMatrix δ β γ m₀).rank = 3 := by
  have hdet : (chuaControllabilityMatrix δ β γ m₀).det ≠ 0 := by
    rw [det_chuaControllabilityMatrix]
    exact neg_ne_zero.mpr hδ
  simpa using Matrix.rank_of_det_ne_zero hdet

/-- For `δ ≠ 0`, the linearized Chua's circuit has Kalman controllability rank `3`. -/
theorem controllabilityRank_chuaLinear_of_ne_zero {δ : ℝ} (β γ m₀ : ℝ) (hδ : δ ≠ 0) :
    Matrix.controllabilityRank (chuaLinearA δ β γ m₀) chuaB = 3 := by
  rw [chuaB_eq_replicateCol,
    Matrix.controllabilityRank_replicateCol_eq_rank_controllabilityVectorMatrix]
  exact rank_chuaControllabilityMatrix_of_ne_zero β γ m₀ hδ

/-- For `δ ≠ 0`, the linearized Chua's circuit `(chuaLinearA δ β γ m₀, chuaB)` is controllable. -/
theorem isControllable_chuaLinear_of_ne_zero {δ : ℝ} (β γ m₀ : ℝ) (hδ : δ ≠ 0) :
    Matrix.IsControllable (chuaLinearA δ β γ m₀) chuaB := by
  rw [← Matrix.controllabilityRank_eq_card_iff_isControllable, Fintype.card_fin]
  exact controllabilityRank_chuaLinear_of_ne_zero β γ m₀ hδ

/-- At `δ = 0`, the Chua's circuit controllability matrix has rank `2`. -/
theorem rank_chuaControllabilityMatrix_zero (β γ m₀ : ℝ) :
    (chuaControllabilityMatrix 0 β γ m₀).rank = 2 := by
  let M := chuaControllabilityMatrix 0 β γ m₀
  have hle : M.rank ≤ 2 := by
    have hrange : LinearMap.range M.mulVecLin ≤
        Submodule.span ℝ {fun i : Fin 3 ↦ if i = 1 then 1 else 0,
          fun i : Fin 3 ↦ if i = 2 then 1 else 0} := by
      rintro y ⟨u, rfl⟩
      have hy0 : (M *ᵥ u) 0 = 0 := by
        simp [M, Matrix.mulVec, dotProduct]
      have hdecomp : M *ᵥ u =
          (M *ᵥ u) 1 • (fun i : Fin 3 ↦ if i = 1 then 1 else 0) +
          (M *ᵥ u) 2 • (fun i : Fin 3 ↦ if i = 2 then 1 else 0) := by
        ext i
        fin_cases i <;> simp [hy0]
      rw [Matrix.mulVecLin_apply, hdecomp]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hfin := Submodule.finrank_mono hrange
    have hspan : Module.finrank ℝ (Submodule.span ℝ
        ({fun i : Fin 3 ↦ if i = 1 then 1 else 0,
          fun i : Fin 3 ↦ if i = 2 then 1 else 0} : Set (Fin 3 → ℝ))) ≤ 2 := by
      refine le_trans (finrank_span_le_card _) ?_
      simpa using (Finset.card_le_two : ({_, _} : Finset (Fin 3 → ℝ)).card ≤ 2)
    exact le_trans hfin hspan
  have hge : 2 ≤ M.rank := by
    let e₁ : Fin 3 → ℝ := fun i ↦ if i = 2 then 1 else 0
    let e₂ : Fin 3 → ℝ := fun i ↦ if i = 1 then 1 else if i = 2 then -γ else 0
    have he₁ : e₁ ∈ LinearMap.range M.mulVecLin := by
      refine ⟨fun j ↦ if j = 0 then 1 else 0, ?_⟩
      ext i
      fin_cases i <;> simp [M, e₁, Matrix.mulVec, dotProduct]
    have he₂ : e₂ ∈ LinearMap.range M.mulVecLin := by
      refine ⟨fun j ↦ if j = 1 then 1 else 0, ?_⟩
      ext i
      fin_cases i <;> simp [M, e₂, Matrix.mulVec, dotProduct]
    let vec : Fin 2 → (Fin 3 → ℝ) := fun j ↦ if j = 0 then e₁ else e₂
    have hli : LinearIndependent ℝ vec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h1 : c 1 = 0 := by
        simpa [vec, Fin.sum_univ_two, e₁, e₂] using congrFun hc 1
      have h2 : c 0 - c 1 * γ = 0 := by
        simpa [vec, Fin.sum_univ_two, e₁, e₂, sub_eq_add_neg] using congrFun hc 2
      have hc0 : c 0 = 0 := by
        rw [h1, zero_mul, sub_zero] at h2
        exact h2
      fin_cases i <;> simp [hc0, h1]
    have hspan_le : Submodule.span ℝ (Set.range vec) ≤ LinearMap.range M.mulVecLin := by
      refine Submodule.span_le.mpr ?_
      rintro y ⟨j, rfl⟩
      fin_cases j
      · simpa [vec] using he₁
      · simpa [vec] using he₂
    have hdim := Submodule.finrank_mono hspan_le
    rw [finrank_span_eq_card hli, Fintype.card_fin] at hdim
    exact hdim
  exact le_antisymm hle hge

/-- At `δ = 0`, the linearized Chua's circuit has controllability rank `2`. -/
theorem controllabilityRank_chuaLinear_zero (β γ m₀ : ℝ) :
    Matrix.controllabilityRank (chuaLinearA 0 β γ m₀) chuaB = 2 := by
  rw [chuaB_eq_replicateCol,
    Matrix.controllabilityRank_replicateCol_eq_rank_controllabilityVectorMatrix]
  exact rank_chuaControllabilityMatrix_zero β γ m₀

/-- Sharpness of `δ ≠ 0`: at `δ = 0`, the linearized Chua's circuit is not controllable. -/
theorem not_isControllable_chuaLinear_zero (β γ m₀ : ℝ) :
    ¬ Matrix.IsControllable (chuaLinearA 0 β γ m₀) chuaB := by
  rw [← Matrix.controllabilityRank_eq_card_iff_isControllable, Fintype.card_fin,
    controllabilityRank_chuaLinear_zero]
  norm_num

/-- Numerical state matrix of Chua's circuit for `δ = 2`, `β = 1 / 2`, `γ = -1`, `m₀ = 3`. -/
noncomputable def chuaNumericalA : Matrix (Fin 3) (Fin 3) ℝ :=
  chuaLinearA 2 (1 / 2) (-1) 3

/-- Definitional unfolding of `chuaNumericalA`. -/
theorem chuaNumericalA_def :
    chuaNumericalA = chuaLinearA 2 (1 / 2) (-1) 3 := by rfl

/-- Explicit numerical entries `[-8, 2, 0; 1, -1, 1; 0, -1/2, 1]` for `chuaNumericalA`. -/
theorem chuaNumericalA_eq :
    chuaNumericalA =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then (-8 : ℝ) else if j = 1 then 2 else 0)
        else if i = 1 then
          (if j = 0 then 1 else if j = 1 then -1 else 1)
        else
          (if j = 0 then 0 else if j = 1 then -(1 / 2 : ℝ) else 1) := by
  ext i j
  rw [chuaNumericalA_def, chuaLinearA_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Entrywise evaluation of `chuaNumericalA`. -/
@[simp, grind =]
theorem chuaNumericalA_apply (i j : Fin 3) :
    chuaNumericalA i j =
      if i = 0 then
        (if j = 0 then (-8 : ℝ) else if j = 1 then 2 else 0)
      else if i = 1 then
        (if j = 0 then 1 else if j = 1 then -1 else 1)
      else
        (if j = 0 then 0 else if j = 1 then -(1 / 2 : ℝ) else 1) := by
  rw [chuaNumericalA_eq, Matrix.of_apply]

/-- The numerical Chua's circuit `(chuaNumericalA, chuaB)` is controllable. -/
theorem isControllable_chuaNumerical :
    Matrix.IsControllable chuaNumericalA chuaB := by
  rw [chuaNumericalA_def]
  exact isControllable_chuaLinear_of_ne_zero (1 / 2) (-1) 3 (by norm_num)

/-- The numerical Chua's circuit `(chuaNumericalA, chuaB)` has controllability rank `3`. -/
theorem controllabilityRank_chuaNumerical :
    Matrix.controllabilityRank chuaNumericalA chuaB = 3 := by
  rw [chuaNumericalA_def]
  exact controllabilityRank_chuaLinear_of_ne_zero (1 / 2) (-1) 3 (by norm_num)

/-- First numerical $3 \times 3$ matrix printed for $W_c[0, 1.5]$ at $\rho = 0.5$ in Section 4.1
(lines 1029–1033). -/
noncomputable def chuaPaperPrintedMatrixOne : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then 17412 / 1000 else if j = 1 then 97422 / 10000 else 100512 / 10000)
    else if i = 1 then
      (if j = 0 then 97422 / 10000 else if j = 1 then 28135 / 10000 else 243021 / 10000)
    else
      (if j = 0 then 100512 / 10000 else if j = 1 then 243021 / 10000 else 253369 / 10000)

/-- Definitional unfolding of `chuaPaperPrintedMatrixOne`. -/
theorem chuaPaperPrintedMatrixOne_def :
    chuaPaperPrintedMatrixOne =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then 17412 / 1000 else if j = 1 then 97422 / 10000 else 100512 / 10000)
        else if i = 1 then
          (if j = 0 then 97422 / 10000 else if j = 1 then 28135 / 10000 else 243021 / 10000)
        else
          (if j = 0 then 100512 / 10000 else if j = 1 then 243021 / 10000 else 253369 / 10000) := by
  rfl

/-- Entrywise evaluation of `chuaPaperPrintedMatrixOne`. -/
@[simp, grind =]
theorem chuaPaperPrintedMatrixOne_apply (i j : Fin 3) :
    chuaPaperPrintedMatrixOne i j =
      if i = 0 then
        (if j = 0 then 17412 / 1000 else if j = 1 then 97422 / 10000 else 100512 / 10000)
      else if i = 1 then
        (if j = 0 then 97422 / 10000 else if j = 1 then 28135 / 10000 else 243021 / 10000)
      else
        (if j = 0 then 100512 / 10000 else if j = 1 then 243021 / 10000 else 253369 / 10000) := by
  rfl

/-- Second numerical $3 \times 3$ matrix printed for $W_c[0, 1.5]$ at $\rho = 1$ in Section 4.1
(lines 1100–1104). -/
noncomputable def chuaPaperPrintedMatrixTwo : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then 182342 / 10000 else if j = 1 then 102913 / 10000 else 104490 / 10000)
    else if i = 1 then
      (if j = 0 then 102913 / 10000 else if j = 1 then 37710 / 10000 else 241524 / 10000)
    else
      (if j = 0 then 104490 / 10000 else if j = 1 then 241524 / 10000 else 275196 / 10000)

/-- Definitional unfolding of `chuaPaperPrintedMatrixTwo`. -/
theorem chuaPaperPrintedMatrixTwo_def :
    chuaPaperPrintedMatrixTwo =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then 182342 / 10000 else if j = 1 then 102913 / 10000 else 104490 / 10000)
        else if i = 1 then
          (if j = 0 then 102913 / 10000 else if j = 1 then 37710 / 10000 else 241524 / 10000)
        else
          (if j = 0 then 104490 / 10000 else if j = 1 then 241524 / 10000 else 275196 / 10000) := by
  rfl

/-- Entrywise evaluation of `chuaPaperPrintedMatrixTwo`. -/
@[simp, grind =]
theorem chuaPaperPrintedMatrixTwo_apply (i j : Fin 3) :
    chuaPaperPrintedMatrixTwo i j =
      if i = 0 then
        (if j = 0 then 182342 / 10000 else if j = 1 then 102913 / 10000 else 104490 / 10000)
      else if i = 1 then
        (if j = 0 then 102913 / 10000 else if j = 1 then 37710 / 10000 else 241524 / 10000)
      else
        (if j = 0 then 104490 / 10000 else if j = 1 then 241524 / 10000 else 275196 / 10000) := by
  rfl

/-- The first printed numerical Gramian table `chuaPaperPrintedMatrixOne` is not positive
semidefinite, as witnessed by `v = (0, -1, 1)` (`v ⬝ᵥ (M *ᵥ v) = -20.4538 < 0`). -/
theorem not_posSemidef_chuaPaperPrintedMatrixOne :
    ¬ chuaPaperPrintedMatrixOne.PosSemidef := by
  intro hpsd
  let v : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then -1 else 1
  have hnonneg : 0 ≤ v ⬝ᵥ (chuaPaperPrintedMatrixOne *ᵥ v) := by
    simpa using hpsd.dotProduct_mulVec_nonneg v
  have hneg : v ⬝ᵥ (chuaPaperPrintedMatrixOne *ᵥ v) < 0 := by
    simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  linarith

/-- The second printed numerical Gramian table `chuaPaperPrintedMatrixTwo` is not positive
semidefinite, as witnessed by `v = (0, -1, 1)` (`v ⬝ᵥ (M *ᵥ v) = -17.0142 < 0`). -/
theorem not_posSemidef_chuaPaperPrintedMatrixTwo :
    ¬ chuaPaperPrintedMatrixTwo.PosSemidef := by
  intro hpsd
  let v : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then -1 else 1
  have hnonneg : 0 ≤ v ⬝ᵥ (chuaPaperPrintedMatrixTwo *ᵥ v) := by
    simpa using hpsd.dotProduct_mulVec_nonneg v
  have hneg : v ⬝ᵥ (chuaPaperPrintedMatrixTwo *ᵥ v) < 0 := by
    simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  linarith

section ControllabilityBridges

/-- Whenever `δ ≠ 0`, `0 < α < 1`, and `0 < T`, the linearized Chua's circuit is classically
($C^1$) completely controllable on `[0, T]`. -/
theorem isClassicalCompleteControllableOn_chuaLinear {α ρ T δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) (β γ m₀ : ℝ) (hδ : δ ≠ 0) :
    IsClassicalCompleteControllableOn α ρ (chuaLinearA δ β γ m₀) chuaB T :=
  (isClassicalCompleteControllableOn_iff_isControllable hα0 hα1 hT _ _).mpr
    (isControllable_chuaLinear_of_ne_zero β γ m₀ hδ)

/-- Whenever `δ ≠ 0`, `0 < α < 1`, and `0 < T`, the linearized Chua's circuit is mildly ($L^2$)
completely controllable on `[0, T]`. -/
theorem isCompleteControllableOn_chuaLinear {α ρ T δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) (β γ m₀ : ℝ) (hδ : δ ≠ 0) :
    IsCompleteControllableOn α ρ (chuaLinearA δ β γ m₀) chuaB T :=
  (isCompleteControllableOn_iff_isControllable hα0 hα1 hT _ _).mpr
    (isControllable_chuaLinear_of_ne_zero β γ m₀ hδ)

/-- Whenever `δ ≠ 0`, `1 / 2 < α < 1`, and `0 < T`, the tempered controllability Gramian of
Chua's circuit on `[0, T]` is positive definite. -/
theorem posDef_chuaControllabilityGramian {α ρ T δ : ℝ} (hα0 : 1 / 2 < α) (hα1 : α < 1)
    (hT : 0 < T) (β γ m₀ : ℝ) (hδ : δ ≠ 0) :
    (temperedControllabilityGramian α ρ (chuaLinearA δ β γ m₀) chuaB T).PosDef :=
  (posDef_temperedControllabilityGramian_iff_isControllable hα0 hα1 hT _ _).mpr
    (isControllable_chuaLinear_of_ne_zero β γ m₀ hδ)

/-- Whenever `δ ≠ 0`, `1 / 2 < α < 1`, and `0 < T`, the tempered controllability Gramian of
Chua's circuit on `[0, T]` is invertible. -/
theorem isUnit_chuaControllabilityGramian {α ρ T δ : ℝ} (hα0 : 1 / 2 < α) (hα1 : α < 1)
    (hT : 0 < T) (β γ m₀ : ℝ) (hδ : δ ≠ 0) :
    IsUnit (temperedControllabilityGramian α ρ (chuaLinearA δ β γ m₀) chuaB T) :=
  (posDef_chuaControllabilityGramian (ρ := ρ) hα0 hα1 hT β γ m₀ hδ).isUnit

/-- For any `1 / 2 < α < 1` and `0 < T`, the tempered controllability Gramian of the numerical
Chua's circuit `(chuaNumericalA, chuaB)` is positive definite. -/
theorem posDef_chuaNumericalGramian {α ρ T : ℝ} (hα0 : 1 / 2 < α) (hα1 : α < 1) (hT : 0 < T) :
    (temperedControllabilityGramian α ρ chuaNumericalA chuaB T).PosDef := by
  rw [chuaNumericalA_def]
  exact posDef_chuaControllabilityGramian hα0 hα1 hT (1 / 2) (-1) 3 (by norm_num)

/-- The Section 4.1 Gramian steering control formula (`\eqref{Control1}`, `\eqref{Control2}`)
lies in $L^2([0, T])$ and steers every initial state `y₀` to the origin `0` at time `T`, not
to the nonzero targets `[1; -3.5; 3.5]` or `[5; 9; 15]`. -/
theorem chuaNumericalPaperControl_steers_to_zero {α ρ T : ℝ} (hα0 : 1 / 2 < α) (hα1 : α < 1)
    (hT : 0 < T) (y₀ : Fin 3 → ℝ) :
    MeasureTheory.MemLp (gramianSteeringControl α ρ chuaNumericalA chuaB T y₀) 2
        (volume.restrict (Icc 0 T)) ∧
      temperedVariationOfConstants α ρ chuaNumericalA chuaB y₀
        (gramianSteeringControl α ρ chuaNumericalA chuaB T y₀) T = 0 :=
  ⟨memℒp_two_gramianSteeringControl hα0 hT.le chuaNumericalA chuaB y₀,
    temperedVariationOfConstants_gramianSteeringControl hα0 hT.le
      (posDef_chuaNumericalGramian hα0 hα1 hT).isUnit y₀⟩

/-- Explicit Section 4.1 comparison: at `α = 0.7`, `T = 1.5`, the paper's controls
`\eqref{Control1}` ($\rho = 0.5$) and `\eqref{Control2}` ($\rho = 1$) reach `0`, which differs
from `[1; -3.5; 3.5]` and `[5; 9; 15]`. -/
theorem chuaNumericalPaperControls_ne_nonzero_targets :
    temperedVariationOfConstants (7 / 10) (1 / 2) chuaNumericalA chuaB ![2, 5, 3]
        (gramianSteeringControl (7 / 10) (1 / 2) chuaNumericalA chuaB (3 / 2) ![2, 5, 3])
        (3 / 2) = 0 ∧
      (0 : Fin 3 → ℝ) ≠ ![1, -(7 / 2), 7 / 2] ∧
      temperedVariationOfConstants (7 / 10) 1 chuaNumericalA chuaB ![4, 2, -3]
        (gramianSteeringControl (7 / 10) 1 chuaNumericalA chuaB (3 / 2) ![4, 2, -3])
        (3 / 2) = 0 ∧
      (0 : Fin 3 → ℝ) ≠ ![5, 9, 15] := by
  refine ⟨(chuaNumericalPaperControl_steers_to_zero (by norm_num) (by norm_num) (by norm_num)
    ![2, 5, 3]).2, ?_, (chuaNumericalPaperControl_steers_to_zero (by norm_num) (by norm_num)
    (by norm_num) ![4, 2, -3]).2, ?_⟩
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · intro h
    have h0 := congrFun h 0
    norm_num at h0

/-- The target steering control `targetSteeringControl` lies in $L^2([0, T])$ and steers the
numerical Chua's circuit from any `y₀` to any desired target state `y₁` at time `T` (for
instance `[2; 5; 3]` to `[1; -3.5; 3.5]` and `[4; 2; -3]` to `[5; 9; 15]`). -/
theorem chuaNumericalTargetSteering_reaches_desired_state {α ρ T : ℝ} (hα0 : 1 / 2 < α)
    (hα1 : α < 1) (hT : 0 < T) (y₀ y₁ : Fin 3 → ℝ) :
    MeasureTheory.MemLp (targetSteeringControl α ρ chuaNumericalA chuaB T y₀ y₁) 2
        (volume.restrict (Icc 0 T)) ∧
      temperedVariationOfConstants α ρ chuaNumericalA chuaB y₀
        (targetSteeringControl α ρ chuaNumericalA chuaB T y₀ y₁) T = y₁ :=
  ⟨memℒp_two_targetSteeringControl hα0 hT.le chuaNumericalA chuaB y₀ y₁,
    temperedVariationOfConstants_targetSteeringControl hα0 hT.le
      (posDef_chuaNumericalGramian hα0 hα1 hT).isUnit y₀ y₁⟩

/-- Because the true Gramians `temperedControllabilityGramian` for `α = 0.7`, `T = 1.5`,
`ρ ∈ {0.5, 1}` are positive definite (hence positive semidefinite) while the two printed numerical
tables in Section 4.1 are not positive semidefinite, neither printed matrix equals the true
tempered controllability Gramian. -/
theorem temperedControllabilityGramian_chuaNumerical_ne_printed :
    temperedControllabilityGramian (7 / 10) (1 / 2) chuaNumericalA chuaB (3 / 2) ≠
        chuaPaperPrintedMatrixOne ∧
      temperedControllabilityGramian (7 / 10) 1 chuaNumericalA chuaB (3 / 2) ≠
        chuaPaperPrintedMatrixTwo := by
  refine ⟨fun h ↦ not_posSemidef_chuaPaperPrintedMatrixOne ?_,
      fun h ↦ not_posSemidef_chuaPaperPrintedMatrixTwo ?_⟩
  · rw [← h]
    exact (posDef_chuaNumericalGramian (ρ := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num)).posSemidef
  · rw [← h]
    exact (posDef_chuaNumericalGramian (ρ := 1) (by norm_num) (by norm_num)
      (by norm_num)).posSemidef

end ControllabilityBridges

end ChuaCircuit

end Papers.arxiv_2412_05349
