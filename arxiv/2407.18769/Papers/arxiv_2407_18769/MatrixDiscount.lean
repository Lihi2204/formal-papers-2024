module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanhao Zhang, Steen Hørsholt, John Bagterp
   Jørgensen, "Numerical Discretization Methods for the Discounted Linear Quadratic Control
   Problem", arXiv:2407.18769v1, https://arxiv.org/abs/2407.18769. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18769.NoDelay

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Diagonal Matrix Discount Factor Differential Equations

Formalization of Remark 1 in Section 2.1 of Zhanhao Zhang, Steen Hørsholt, and John Bagterp
Jørgensen, *Numerical Discretization Methods for the Discounted Linear Quadratic Control Problem*
(`arXiv:2407.18769v1`), proved under standard Lean axioms:
1. Diagonal discount generator `diagDiscountMat` and matrix-discounted analytic functions
   `matrixDiscHq`, `matrixDiscHm`, `matrixDiscQ`, and `matrixDiscM`.
2. Initial conditions and Sylvester-type ODE verification (`hasDerivAt_matrixDiscHq`,
   `hasDerivAt_matrixDiscHm`, `hasDerivAt_matrixDiscQ`, `hasDerivAt_matrixDiscM`).
3. Repaired single-interval cost equivalence (`matrixDisc_cost_eq_of_commute`) when
   `diagDiscountMat μVec` commutes with `Qc`.

## Main declarations

- `diagDiscountMat`: diagonal discount rate matrix `diag(μ₁, ..., μ_{n_z})`.
- `matrixDiscHq`, `matrixDiscHm`, `matrixDiscQ`, `matrixDiscM`: matrix-discount ODE solutions.
- `hasDerivAt_matrixDiscHq`, `hasDerivAt_matrixDiscHm`, `hasDerivAt_matrixDiscQ`,
  `hasDerivAt_matrixDiscM`: differential equation verification.
- `matrixDisc_cost_eq_of_commute`: repaired cost equivalence theorem under commutation.

## Source correspondence

- Section 2.1, Remark 1, Eq. (9): `diagDiscountMat`, `matrixDiscHq`, `matrixDiscHm`,
  `matrixDiscQ`, `matrixDiscM`, `hasDerivAt_matrixDiscHq`, `hasDerivAt_matrixDiscHm`,
  `hasDerivAt_matrixDiscQ`, `hasDerivAt_matrixDiscM`, `matrixDisc_cost_eq_of_commute`.
-/

public section

open MeasureTheory NormedSpace
open scoped Matrix

namespace Papers.arxiv_2407_18769

section DiagDiscount

variable {ιz : Type*}

/-- Diagonal matrix discount factor `diag(μ₁, ..., μ_{n_z})`. -/
def diagDiscountMat [DecidableEq ιz] (μVec : ιz → ℝ) : Matrix ιz ιz ℝ :=
  Matrix.diagonal μVec

/-- Definitional unfolding of `diagDiscountMat`. -/
lemma diagDiscountMat_def [DecidableEq ιz] (μVec : ιz → ℝ) :
    diagDiscountMat μVec = Matrix.diagonal μVec := by rfl

/-- Entrywise evaluation of `diagDiscountMat`. -/
@[simp, grind =]
lemma diagDiscountMat_apply [DecidableEq ιz] (μVec : ιz → ℝ) (i j : ιz) :
    diagDiscountMat μVec i j = if i = j then μVec i else 0 :=
  Matrix.diagonal_apply μVec i j

/-- Symmetry of the diagonal discount matrix `diagDiscountMat`. -/
lemma diagDiscountMat_transpose [DecidableEq ιz] (μVec : ιz → ℝ) :
    (diagDiscountMat μVec)ᵀ = diagDiscountMat μVec :=
  Matrix.diagonal_transpose μVec

end DiagDiscount

section MatrixDiscountDefs

variable {ιx ιu ιz : Type*}

/-- Half-rate matrix-discounted output propagator `H_q(t) = exp (-0.5 M t) * [C_c D_c] * Γ(t)`. -/
noncomputable def matrixDiscHq [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz] [DecidableEq ιz]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ)
    (μVec : ιz → ℝ) (t : ℝ) : Matrix ιz (ιx ⊕ ιu) ℝ :=
  exp ((-(1 / 2 : ℝ) * t) • diagDiscountMat μVec) *
    Matrix.fromCols Cc Dc * noDelayGamma Ac Bc t

/-- Definitional unfolding of `matrixDiscHq`. -/
lemma matrixDiscHq_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz] [DecidableEq ιz]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ)
    (μVec : ιz → ℝ) (t : ℝ) :
    matrixDiscHq Ac Bc Cc Dc μVec t =
      exp ((-(1 / 2 : ℝ) * t) • diagDiscountMat μVec) *
        Matrix.fromCols Cc Dc * noDelayGamma Ac Bc t := by rfl

/-- Full-rate matrix-discounted output propagator `H_m(t) = exp (-0.5 M t) * H_q(t)`. -/
noncomputable def matrixDiscHm [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz] [DecidableEq ιz]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ)
    (μVec : ιz → ℝ) (t : ℝ) : Matrix ιz (ιx ⊕ ιu) ℝ :=
  exp ((-(1 / 2 : ℝ) * t) • diagDiscountMat μVec) * matrixDiscHq Ac Bc Cc Dc μVec t

/-- Definitional unfolding of `matrixDiscHm`. -/
lemma matrixDiscHm_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz] [DecidableEq ιz]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ)
    (μVec : ιz → ℝ) (t : ℝ) :
    matrixDiscHm Ac Bc Cc Dc μVec t =
      exp ((-(1 / 2 : ℝ) * t) • diagDiscountMat μVec) * matrixDiscHq Ac Bc Cc Dc μVec t := by rfl

/-- Matrix-discounted quadratic weight `Q(t) = ∫₀ᵗ H_q(s)' Q_c H_q(s) ds`. -/
noncomputable def matrixDiscQ [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz] [DecidableEq ιz]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ)
    (Qc : Matrix ιz ιz ℝ) (μVec : ιz → ℝ) (t : ℝ) : Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  let _ : NormedAddCommGroup (Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) := Matrix.frobeniusNormedSpace
  ∫ s in (0 : ℝ)..t,
    (matrixDiscHq Ac Bc Cc Dc μVec s)ᵀ * Qc * matrixDiscHq Ac Bc Cc Dc μVec s

/-- Definitional unfolding of `matrixDiscQ`. -/
lemma matrixDiscQ_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz] [DecidableEq ιz]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ)
    (Qc : Matrix ιz ιz ℝ) (μVec : ιz → ℝ) (t : ℝ) :
    matrixDiscQ Ac Bc Cc Dc Qc μVec t =
      (let _ : NormedAddCommGroup (Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) :=
        Matrix.frobeniusNormedAddCommGroup
      let _ : NormedSpace ℝ (Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) := Matrix.frobeniusNormedSpace
      ∫ s in (0 : ℝ)..t,
        (matrixDiscHq Ac Bc Cc Dc μVec s)ᵀ * Qc * matrixDiscHq Ac Bc Cc Dc μVec s) := by rfl

/-- Matrix-discounted cross weight `M(t) = ∫₀ᵗ (-H_m(s)' Q_c) ds`. -/
noncomputable def matrixDiscM [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz] [DecidableEq ιz]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ)
    (Qc : Matrix ιz ιz ℝ) (μVec : ιz → ℝ) (t : ℝ) : Matrix (ιx ⊕ ιu) ιz ℝ :=
  let _ : NormedAddCommGroup (Matrix (ιx ⊕ ιu) ιz ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (ιx ⊕ ιu) ιz ℝ) := Matrix.frobeniusNormedSpace
  ∫ s in (0 : ℝ)..t, -(matrixDiscHm Ac Bc Cc Dc μVec s)ᵀ * Qc

/-- Definitional unfolding of `matrixDiscM`. -/
lemma matrixDiscM_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz] [DecidableEq ιz]
    (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ)
    (Qc : Matrix ιz ιz ℝ) (μVec : ιz → ℝ) (t : ℝ) :
    matrixDiscM Ac Bc Cc Dc Qc μVec t =
      (let _ : NormedAddCommGroup (Matrix (ιx ⊕ ιu) ιz ℝ) := Matrix.frobeniusNormedAddCommGroup
      let _ : NormedSpace ℝ (Matrix (ιx ⊕ ιu) ιz ℝ) := Matrix.frobeniusNormedSpace
      ∫ s in (0 : ℝ)..t, -(matrixDiscHm Ac Bc Cc Dc μVec s)ᵀ * Qc) := by rfl

/-- Initial condition `H_q(0) = [C_c D_c]`. -/
@[simp] lemma matrixDiscHq_zero [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz] [DecidableEq ιz] (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ) (μVec : ιz → ℝ) :
    matrixDiscHq Ac Bc Cc Dc μVec 0 = Matrix.fromCols Cc Dc := by
  simp [matrixDiscHq_def, noDelayGamma_def]

/-- Initial condition `H_m(0) = [C_c D_c]`. -/
@[simp] lemma matrixDiscHm_zero [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz] [DecidableEq ιz] (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ) (μVec : ιz → ℝ) :
    matrixDiscHm Ac Bc Cc Dc μVec 0 = Matrix.fromCols Cc Dc := by
  simp [matrixDiscHm_def, matrixDiscHq_zero]

/-- Initial condition `Q(0) = 0`. -/
@[simp] lemma matrixDiscQ_zero [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz] [DecidableEq ιz] (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μVec : ιz → ℝ) :
    matrixDiscQ Ac Bc Cc Dc Qc μVec 0 = 0 := by
  simp [matrixDiscQ_def]

/-- Initial condition `M(0) = 0`. -/
@[simp] lemma matrixDiscM_zero [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz] [DecidableEq ιz] (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μVec : ιz → ℝ) :
    matrixDiscM Ac Bc Cc Dc Qc μVec 0 = 0 := by
  simp [matrixDiscM_def]

end MatrixDiscountDefs

section MatrixDiscountTheorems

variable {ιx ιu ιz : Type*}
  [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
  [Fintype ιz] [DecidableEq ιz]

private lemma continuous_mat_mul' {a b c : Type*} [Fintype b] {F : ℝ → Matrix a b ℝ}
    {G : ℝ → Matrix b c ℝ} (hF : Continuous F) (hG : Continuous G) :
    Continuous fun t ↦ F t * G t :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_finsetSum _ fun k _ ↦
    (hF.matrix_elem i k).mul (hG.matrix_elem k j)

private lemma continuous_exp_smul_mat' {m : Type*} [Fintype m] [DecidableEq m]
    (K : Matrix m m ℝ) : Continuous fun t : ℝ ↦ exp (t • K) := by
  open scoped Matrix.Norms.L2Operator in
  exact continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const K t).continuousAt

private lemma integral_matrix_hasDerivAt' {a b : Type*} [Fintype a] [Fintype b]
    {f : ℝ → Matrix a b ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt
      (fun s ↦
        let _ : NormedAddCommGroup (Matrix a b ℝ) := Matrix.frobeniusNormedAddCommGroup
        let _ : NormedSpace ℝ (Matrix a b ℝ) := Matrix.frobeniusNormedSpace
        ∫ u in (0 : ℝ)..s, f u)
      (f t) t := by
  have hev : ∀ i j,
      (fun s ↦
        (let _ : NormedAddCommGroup (Matrix a b ℝ) := Matrix.frobeniusNormedAddCommGroup
        let _ : NormedSpace ℝ (Matrix a b ℝ) := Matrix.frobeniusNormedSpace
        ∫ u in (0 : ℝ)..s, f u) i j) =
      fun s ↦ ∫ u in (0 : ℝ)..s, f u i j := fun i j ↦ funext fun s ↦ by
    let _ : NormedAddCommGroup (Matrix a b ℝ) := Matrix.frobeniusNormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix a b ℝ) := Matrix.frobeniusNormedSpace
    let ev : Matrix a b ℝ →L[ℝ] ℝ :=
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_id.matrix_elem i j }
    exact (ev.intervalIntegral_comp_comm (hf.intervalIntegrable 0 s)).symm
  let _ : ∀ _ : a, PseudoMetricSpace (b → ℝ) := fun _ ↦ inferInstance
  let _ : PseudoMetricSpace (a → b → ℝ) := inferInstance
  change HasDerivAt (fun s i j ↦
    (let _ : NormedAddCommGroup (Matrix a b ℝ) := Matrix.frobeniusNormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix a b ℝ) := Matrix.frobeniusNormedSpace
    ∫ u in (0 : ℝ)..s, f u) i j) (fun i j ↦ f t i j) t
  rw [hasDerivAt_pi]
  intro i
  rw [hasDerivAt_pi]
  intro j
  rw [hev i j]
  have hfij : Continuous fun u ↦ f u i j := hf.matrix_elem i j
  exact intervalIntegral.integral_hasDerivAt_right (hfij.intervalIntegrable 0 t)
    (hfij.stronglyMeasurableAtFilter volume (nhds t)) hfij.continuousAt

private lemma intervalIntegral_dotProduct_mat'' {m : Type*} [Fintype m]
    (a b : ℝ) (K : ℝ → Matrix m m ℝ) (hK : Continuous K) (v : m → ℝ) :
    dotProduct v ((let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := m) (α := ℝ)
      let _ := Matrix.frobeniusNormedSpace (R := ℝ) (m := m) (n := m) (α := ℝ)
      ∫ s in a..b, K s) *ᵥ v) = ∫ s in a..b, dotProduct v (K s *ᵥ v) := by
  let _ : NormedAddCommGroup (Matrix m m ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix m m ℝ) := Matrix.frobeniusNormedSpace
  let L : Matrix m m ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ dotProduct v (M *ᵥ v)
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec]
      cont := continuous_finsetSum _ fun i _ ↦ continuous_const.mul
        (continuous_finsetSum _ fun j _ ↦
          (continuous_id.matrix_elem i j).mul continuous_const) }
  exact (L.intervalIntegral_comp_comm (hK.intervalIntegrable a b)).symm

private lemma intervalIntegral_dotProduct_vec'' {m n : Type*} [Fintype m] [Fintype n]
    (a b : ℝ) (K : ℝ → Matrix m n ℝ) (hK : Continuous K) (w : n → ℝ) (v : m → ℝ) :
    dotProduct ((let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℝ)
      let _ := Matrix.frobeniusNormedSpace (R := ℝ) (m := m) (n := n) (α := ℝ)
      ∫ s in a..b, K s) *ᵥ w) v = ∫ s in a..b, dotProduct (K s *ᵥ w) v := by
  let _ : NormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix m n ℝ) := Matrix.frobeniusNormedSpace
  let L : Matrix m n ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ dotProduct (M *ᵥ w) v
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, add_dotProduct]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec]
      cont := continuous_finsetSum _ fun i _ ↦
        (continuous_finsetSum _ fun j _ ↦
          (continuous_id.matrix_elem i j).mul continuous_const).mul continuous_const }
  exact (L.intervalIntegral_comp_comm (hK.intervalIntegrable a b)).symm

/-- Product identity `H_m(t) = exp (-t • M) * [C_c D_c] * Γ(t)`. -/
theorem matrixDiscHm_eq_exp_neg (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ) (μVec : ιz → ℝ) (t : ℝ) :
    matrixDiscHm Ac Bc Cc Dc μVec t =
      exp ((-t) • diagDiscountMat μVec) * Matrix.fromCols Cc Dc * noDelayGamma Ac Bc t := by
  rw [matrixDiscHm_def, matrixDiscHq_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 2
  have hcomm : Commute ((-(1 / 2 : ℝ) * t) • diagDiscountMat μVec)
      ((-(1 / 2 : ℝ) * t) • diagDiscountMat μVec) := Commute.refl _
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
  congr 2
  ring

private lemma hasDerivAt_mul_triple {a b : Type*} [Fintype a] [Fintype b]
    {L : ℝ → Matrix a a ℝ} {L' : Matrix a a ℝ} (M : Matrix a b ℝ)
    {R : ℝ → Matrix b b ℝ} {R' : Matrix b b ℝ} {t : ℝ}
    (hL : HasDerivAt L L' t) (hR : HasDerivAt R R' t) :
    HasDerivAt (fun s ↦ L s * M * R s) (L' * M * R t + L t * M * R') t := by
  change HasDerivAt (fun s i j ↦ (L s * M * R s) i j)
    (fun i j ↦ (L' * M * R t + L t * M * R') i j) t
  rw [hasDerivAt_pi]
  intro i
  rw [hasDerivAt_pi]
  intro j
  have hi : ∀ s, (L s * M * R s) i j =
      ∑ k : b, ∑ l : a, L s i l * M l k * R s k j := fun s ↦ by
    simp only [Matrix.mul_apply, Finset.sum_mul]
  simp_rw [hi]
  have hterm : ∀ k : b, ∀ l : a,
      HasDerivAt (fun s ↦ L s i l * M l k * R s k j)
        (L' i l * M l k * R t k j + L t i l * M l k * R' k j) t := fun k l ↦ by
    have hLi := (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hL) i)) l
    have hRj := (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hR) k)) j
    convert (hLi.mul_const (M l k)).mul hRj using 1
  convert HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦ hterm k l using 1
  simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib, Finset.sum_mul]

private lemma hasDerivAt_exp_neg_half (μVec : ιz → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ exp ((-(1 / 2 : ℝ) * s) • diagDiscountMat μVec))
      ((-(1 / 2 : ℝ) • diagDiscountMat μVec) *
        exp ((-(1 / 2 : ℝ) * t) • diagDiscountMat μVec)) t := by
  open scoped Matrix.Norms.L2Operator in
  let h : ℝ → Matrix ιz ιz ℝ := fun s ↦ (-(1 / 2 : ℝ) * s) • diagDiscountMat μVec
  have hexp : HasDerivAt (fun s : ℝ ↦ exp (s • diagDiscountMat μVec))
      (diagDiscountMat μVec * exp ((-(1 / 2 : ℝ) * t) • diagDiscountMat μVec))
      (-(1 / 2 : ℝ) * t) := by
    let _ : NormedAlgebra ℚ (Matrix ιz ιz ℝ) := .restrictScalars ℚ ℝ _
    exact hasDerivAt_exp_smul_const' (diagDiscountMat μVec) (-(1 / 2 : ℝ) * t)
  have hlin : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * s) (-(1 / 2 : ℝ)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(1 / 2 : ℝ))
  have hc : HasDerivAt (fun s : ℝ ↦ exp (h s))
      ((-(1 / 2 : ℝ)) • (diagDiscountMat μVec *
        exp ((-(1 / 2 : ℝ) * t) • diagDiscountMat μVec))) t :=
    HasDerivAt.scomp t hexp hlin
  convert hc using 1
  simp

private lemma continuous_noDelayGamma (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) :
    Continuous (noDelayGamma Ac Bc) := by
  rw [funext (noDelayGamma_def Ac Bc)]
  exact continuous_exp_smul_mat' (noDelayHc Ac Bc)

private lemma hasDerivAt_noDelayGamma_right (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ) (t : ℝ) :
    HasDerivAt (noDelayGamma Ac Bc) (noDelayGamma Ac Bc t * noDelayHc Ac Bc) t := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℚ (Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) := .restrictScalars ℚ ℝ _
  rw [funext (noDelayGamma_def Ac Bc)]
  exact hasDerivAt_exp_smul_const (noDelayHc Ac Bc) t

/-- Sylvester-type differential equation `Ḣ_q(t) = H_q(t) H_c - (1 / 2) • (M H_q(t))`. -/
theorem hasDerivAt_matrixDiscHq (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ) (μVec : ιz → ℝ) (t : ℝ) :
    HasDerivAt (matrixDiscHq Ac Bc Cc Dc μVec)
      (matrixDiscHq Ac Bc Cc Dc μVec t * noDelayHc Ac Bc -
        (1 / 2 : ℝ) • (diagDiscountMat μVec * matrixDiscHq Ac Bc Cc Dc μVec t)) t := by
  have hL := hasDerivAt_exp_neg_half μVec t
  have hR := hasDerivAt_noDelayGamma_right Ac Bc t
  have hprod := hasDerivAt_mul_triple (Matrix.fromCols Cc Dc) hL hR
  have heq : matrixDiscHq Ac Bc Cc Dc μVec =
      fun s ↦ exp ((-(1 / 2 : ℝ) * s) • diagDiscountMat μVec) *
        Matrix.fromCols Cc Dc * noDelayGamma Ac Bc s := by
    funext s; exact matrixDiscHq_def Ac Bc Cc Dc μVec s
  rw [heq]
  convert hprod using 1
  simp only [sub_eq_add_neg, add_comm]
  congr 1
  · simp only [← neg_smul, Matrix.smul_mul, Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc]

/-- Sylvester-type differential equation `Ḣ_m(t) = H_m(t) H_c - M H_m(t)`. -/
theorem hasDerivAt_matrixDiscHm (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ) (μVec : ιz → ℝ) (t : ℝ) :
    HasDerivAt (matrixDiscHm Ac Bc Cc Dc μVec)
      (matrixDiscHm Ac Bc Cc Dc μVec t * noDelayHc Ac Bc -
        diagDiscountMat μVec * matrixDiscHm Ac Bc Cc Dc μVec t) t := by
  open scoped Matrix.Norms.L2Operator in
  have heq : matrixDiscHm Ac Bc Cc Dc μVec =
      fun s ↦ exp ((-s) • diagDiscountMat μVec) * Matrix.fromCols Cc Dc * noDelayGamma Ac Bc s := by
    funext s; exact matrixDiscHm_eq_exp_neg Ac Bc Cc Dc μVec s
  rw [heq]
  have hlin : HasDerivAt (fun s : ℝ ↦ -s) (-1 : ℝ) t := (hasDerivAt_id t).neg
  have hexp : HasDerivAt (fun u : ℝ ↦ exp (u • diagDiscountMat μVec))
      (diagDiscountMat μVec * exp ((-t) • diagDiscountMat μVec)) (-t) := by
    let _ : NormedAlgebra ℚ (Matrix ιz ιz ℝ) := .restrictScalars ℚ ℝ _
    exact hasDerivAt_exp_smul_const' (diagDiscountMat μVec) (-t)
  have hL : HasDerivAt (fun s ↦ exp ((-s) • diagDiscountMat μVec))
      (-diagDiscountMat μVec * exp ((-t) • diagDiscountMat μVec)) t := by
    have hc : HasDerivAt (fun s : ℝ ↦ exp ((-s) • diagDiscountMat μVec))
        ((-1 : ℝ) • (diagDiscountMat μVec * exp ((-t) • diagDiscountMat μVec))) t :=
      HasDerivAt.scomp t hexp hlin
    convert hc using 1
    simp
  have hR := hasDerivAt_noDelayGamma_right Ac Bc t
  have hprod := hasDerivAt_mul_triple (Matrix.fromCols Cc Dc) hL hR
  convert hprod using 1
  simp only [Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg, add_comm]

/-- Differential equation `Q̇(t) = H_q(t)' Q_c H_q(t)`. -/
theorem hasDerivAt_matrixDiscQ (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ)
    (μVec : ιz → ℝ) (t : ℝ) :
    HasDerivAt (matrixDiscQ Ac Bc Cc Dc Qc μVec)
      ((matrixDiscHq Ac Bc Cc Dc μVec t)ᵀ * Qc * matrixDiscHq Ac Bc Cc Dc μVec t) t := by
  have hHq : Continuous (matrixDiscHq Ac Bc Cc Dc μVec) := by
    have heq : matrixDiscHq Ac Bc Cc Dc μVec =
        fun s ↦ exp ((-(1 / 2 : ℝ) * s) • diagDiscountMat μVec) *
          Matrix.fromCols Cc Dc * noDelayGamma Ac Bc s := by
      funext s; exact matrixDiscHq_def Ac Bc Cc Dc μVec s
    rw [heq]
    exact continuous_mat_mul' (continuous_mat_mul' ((continuous_exp_smul_mat' _).comp
      (continuous_const.mul continuous_id)) continuous_const) (continuous_noDelayGamma Ac Bc)
  have hHqT : Continuous fun s ↦ (matrixDiscHq Ac Bc Cc Dc μVec s)ᵀ :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ hHq.matrix_elem j i
  have hQeq : matrixDiscQ Ac Bc Cc Dc Qc μVec = fun s ↦
      let _ : NormedAddCommGroup (Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) :=
        Matrix.frobeniusNormedAddCommGroup
      let _ : NormedSpace ℝ (Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ) := Matrix.frobeniusNormedSpace
      ∫ u in (0 : ℝ)..s,
        (matrixDiscHq Ac Bc Cc Dc μVec u)ᵀ * Qc * matrixDiscHq Ac Bc Cc Dc μVec u := by
    funext s; exact matrixDiscQ_def Ac Bc Cc Dc Qc μVec s
  rw [hQeq]
  exact integral_matrix_hasDerivAt'
    (continuous_mat_mul' (continuous_mat_mul' hHqT continuous_const) hHq) t

/-- Differential equation `Ṁ(t) = -H_m(t)' Q_c`. -/
theorem hasDerivAt_matrixDiscM (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ)
    (μVec : ιz → ℝ) (t : ℝ) :
    HasDerivAt (matrixDiscM Ac Bc Cc Dc Qc μVec)
      (-(matrixDiscHm Ac Bc Cc Dc μVec t)ᵀ * Qc) t := by
  have hHm : Continuous (matrixDiscHm Ac Bc Cc Dc μVec) := by
    have heq : matrixDiscHm Ac Bc Cc Dc μVec =
        fun s ↦ exp ((-s) • diagDiscountMat μVec) *
          Matrix.fromCols Cc Dc * noDelayGamma Ac Bc s := by
      funext s; exact matrixDiscHm_eq_exp_neg Ac Bc Cc Dc μVec s
    rw [heq]
    exact continuous_mat_mul' (continuous_mat_mul' ((continuous_exp_smul_mat' _).comp
      continuous_neg) continuous_const) (continuous_noDelayGamma Ac Bc)
  have hHmT : Continuous fun s ↦ -(matrixDiscHm Ac Bc Cc Dc μVec s)ᵀ :=
    (continuous_pi fun i ↦ continuous_pi fun j ↦ hHm.matrix_elem j i).neg
  have hMeq : matrixDiscM Ac Bc Cc Dc Qc μVec = fun s ↦
      let _ : NormedAddCommGroup (Matrix (ιx ⊕ ιu) ιz ℝ) := Matrix.frobeniusNormedAddCommGroup
      let _ : NormedSpace ℝ (Matrix (ιx ⊕ ιu) ιz ℝ) := Matrix.frobeniusNormedSpace
      ∫ u in (0 : ℝ)..s, -(matrixDiscHm Ac Bc Cc Dc μVec u)ᵀ * Qc := by
    funext s; exact matrixDiscM_def Ac Bc Cc Dc Qc μVec s
  rw [hMeq]
  exact integral_matrix_hasDerivAt' (continuous_mat_mul' hHmT continuous_const) t

/-- When `diagDiscountMat μVec` commutes with `Qc` and `Qcᵀ = Qc`, the single-interval continuous
discounted cost with weight `exp (-t • M) * Q_c` coincides with the discrete
quadratic-linear-constant form built from `matrixDiscQ` and `matrixDiscM`. -/
theorem matrixDisc_cost_eq_of_commute (Ac : Matrix ιx ιx ℝ) (Bc : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Dc : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ)
    (μVec : ιz → ℝ) (hcomm : Commute (diagDiscountMat μVec) Qc) (hQc : Qcᵀ = Qc)
    (Ts : ℝ) (x₀ : ιx → ℝ) (u₀ : ιu → ℝ) (zBar₀ : ιz → ℝ) :
    let xu := Sum.elim x₀ u₀
    let z : ℝ → ιz → ℝ := fun t ↦ Matrix.fromCols Cc Dc *ᵥ (noDelayGamma Ac Bc t *ᵥ xu)
    (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..Ts,
        dotProduct (z t - zBar₀) ((exp ((-t) • diagDiscountMat μVec) * Qc) *ᵥ (z t - zBar₀)) =
      (1 / 2 : ℝ) * dotProduct xu (matrixDiscQ Ac Bc Cc Dc Qc μVec Ts *ᵥ xu) +
        dotProduct (matrixDiscM Ac Bc Cc Dc Qc μVec Ts *ᵥ zBar₀) xu +
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..Ts,
          dotProduct zBar₀ ((exp ((-t) • diagDiscountMat μVec) * Qc) *ᵥ zBar₀) := by
  intro xu z
  open scoped Matrix.Norms.Operator in
  have hcomm_exp : ∀ c : ℝ, Commute (exp (c • diagDiscountMat μVec)) Qc := fun c ↦
    (hcomm.smul_left c).exp_left
  have hexp_symm : ∀ c : ℝ, (exp (c • diagDiscountMat μVec))ᵀ = exp (c • diagDiscountMat μVec) := by
    intro c
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, diagDiscountMat_transpose]
  have hweight_symm : ∀ t : ℝ,
      (exp ((-t) • diagDiscountMat μVec) * Qc)ᵀ = exp ((-t) • diagDiscountMat μVec) * Qc := by
    intro t
    rw [Matrix.transpose_mul, hexp_symm, hQc, (hcomm_exp (-t)).eq]
  have hsplit_exp : ∀ t : ℝ,
      exp ((-(1 / 2 : ℝ) * t) • diagDiscountMat μVec) * Qc *
          exp ((-(1 / 2 : ℝ) * t) • diagDiscountMat μVec) =
        exp ((-t) • diagDiscountMat μVec) * Qc := by
    intro t
    rw [Matrix.mul_assoc, (hcomm_exp (-(1 / 2 : ℝ) * t)).symm.eq, ← Matrix.mul_assoc,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    congr 2; ring_nf
  have hcontHq : Continuous (matrixDiscHq Ac Bc Cc Dc μVec) := by
    have heq : matrixDiscHq Ac Bc Cc Dc μVec =
        fun s ↦ exp ((-(1 / 2 : ℝ) * s) • diagDiscountMat μVec) *
          Matrix.fromCols Cc Dc * noDelayGamma Ac Bc s := by
      funext s; exact matrixDiscHq_def Ac Bc Cc Dc μVec s
    rw [heq]
    exact continuous_mat_mul' (continuous_mat_mul' ((continuous_exp_smul_mat' _).comp
      (continuous_const.mul continuous_id)) continuous_const) (continuous_noDelayGamma Ac Bc)
  have hcontHq_mat : Continuous fun s ↦
      (matrixDiscHq Ac Bc Cc Dc μVec s)ᵀ * Qc * matrixDiscHq Ac Bc Cc Dc μVec s :=
    continuous_mat_mul' (continuous_mat_mul'
      (continuous_pi fun i ↦ continuous_pi fun j ↦ hcontHq.matrix_elem j i) continuous_const)
      hcontHq
  have hcontHm : Continuous (matrixDiscHm Ac Bc Cc Dc μVec) := by
    have heq : matrixDiscHm Ac Bc Cc Dc μVec =
        fun s ↦ exp ((-s) • diagDiscountMat μVec) *
          Matrix.fromCols Cc Dc * noDelayGamma Ac Bc s := by
      funext s; exact matrixDiscHm_eq_exp_neg Ac Bc Cc Dc μVec s
    rw [heq]
    exact continuous_mat_mul' (continuous_mat_mul' ((continuous_exp_smul_mat' _).comp
      continuous_neg) continuous_const) (continuous_noDelayGamma Ac Bc)
  have hcontHm_mat : Continuous fun s ↦ -(matrixDiscHm Ac Bc Cc Dc μVec s)ᵀ * Qc :=
    continuous_mat_mul'
      ((continuous_pi fun i ↦ continuous_pi fun j ↦ hcontHm.matrix_elem j i).neg) continuous_const
  have hcont_w : Continuous fun t : ℝ ↦ exp ((-t) • diagDiscountMat μVec) * Qc :=
    continuous_mat_mul' ((continuous_exp_smul_mat' _).comp continuous_neg) continuous_const
  let termQ : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * dotProduct xu
      (((matrixDiscHq Ac Bc Cc Dc μVec t)ᵀ * Qc * matrixDiscHq Ac Bc Cc Dc μVec t) *ᵥ xu)
  let termM : ℝ → ℝ := fun t ↦
    dotProduct ((-(matrixDiscHm Ac Bc Cc Dc μVec t)ᵀ * Qc) *ᵥ zBar₀) xu
  let termC : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * dotProduct zBar₀ ((exp ((-t) • diagDiscountMat μVec) * Qc) *ᵥ zBar₀)
  have hterm_eq : ∀ t : ℝ,
      (1 / 2 : ℝ) * dotProduct (z t - zBar₀)
          ((exp ((-t) • diagDiscountMat μVec) * Qc) *ᵥ (z t - zBar₀)) =
        termQ t + termM t + termC t := by
    intro t
    have hsym : dotProduct zBar₀ ((exp ((-t) • diagDiscountMat μVec) * Qc) *ᵥ z t) =
        dotProduct (z t) ((exp ((-t) • diagDiscountMat μVec) * Qc) *ᵥ zBar₀) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hweight_symm t, dotProduct_comm]
    have hq1 : dotProduct xu
          (((matrixDiscHq Ac Bc Cc Dc μVec t)ᵀ * Qc * matrixDiscHq Ac Bc Cc Dc μVec t) *ᵥ xu) =
        dotProduct (z t) ((exp ((-t) • diagDiscountMat μVec) * Qc) *ᵥ z t) := by
      rw [matrixDiscHq_def, Matrix.transpose_mul, Matrix.transpose_mul, hexp_symm]
      have hmid :
          exp ((-(1 / 2 : ℝ) * t) • diagDiscountMat μVec) * Qc *
              (exp ((-(1 / 2 : ℝ) * t) • diagDiscountMat μVec) *
                (Matrix.fromCols Cc Dc * noDelayGamma Ac Bc t)) =
            (exp ((-t) • diagDiscountMat μVec) * Qc) *
              (Matrix.fromCols Cc Dc * noDelayGamma Ac Bc t) := by
        rw [← Matrix.mul_assoc, hsplit_exp t]
      have hmul :
          (noDelayGamma Ac Bc t)ᵀ * ((Matrix.fromCols Cc Dc)ᵀ *
              exp ((-(1 / 2 : ℝ) * t) • diagDiscountMat μVec)) * Qc *
              (exp ((-(1 / 2 : ℝ) * t) • diagDiscountMat μVec) * Matrix.fromCols Cc Dc *
                noDelayGamma Ac Bc t) =
            (Matrix.fromCols Cc Dc * noDelayGamma Ac Bc t)ᵀ *
              (exp ((-t) • diagDiscountMat μVec) * Qc) *
              (Matrix.fromCols Cc Dc * noDelayGamma Ac Bc t) := by
        calc
          _ = (noDelayGamma Ac Bc t)ᵀ * ((Matrix.fromCols Cc Dc)ᵀ *
                (exp ((-(1 / 2 : ℝ) * t) • diagDiscountMat μVec) * Qc *
                  (exp ((-(1 / 2 : ℝ) * t) • diagDiscountMat μVec) *
                    (Matrix.fromCols Cc Dc * noDelayGamma Ac Bc t)))) := by
            simp only [Matrix.mul_assoc]
          _ = (noDelayGamma Ac Bc t)ᵀ * ((Matrix.fromCols Cc Dc)ᵀ *
                ((exp ((-t) • diagDiscountMat μVec) * Qc) *
                  (Matrix.fromCols Cc Dc * noDelayGamma Ac Bc t))) := by
            rw [hmid]
          _ = _ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      rw [hmul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
      simp only [z, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    have hm1 : dotProduct ((-(matrixDiscHm Ac Bc Cc Dc μVec t)ᵀ * Qc) *ᵥ zBar₀) xu =
        -dotProduct (z t) ((exp ((-t) • diagDiscountMat μVec) * Qc) *ᵥ zBar₀) := by
      rw [matrixDiscHm_eq_exp_neg, Matrix.transpose_mul, Matrix.transpose_mul, hexp_symm,
        Matrix.neg_mul, Matrix.neg_mulVec, neg_dotProduct]
      congr 1
      rw [← Matrix.mul_assoc ((noDelayGamma Ac Bc t)ᵀ), ← Matrix.transpose_mul,
        Matrix.mul_assoc ((Matrix.fromCols Cc Dc * noDelayGamma Ac Bc t)ᵀ), ← Matrix.mulVec_mulVec,
        dotProduct_comm _ xu, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [z, Matrix.mulVec_mulVec]
    dsimp only [termQ, termM, termC]
    rw [hq1, hm1, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hsym]
    ring
  have hintQ : IntervalIntegrable termQ volume 0 Ts :=
    (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (continuous_finsetSum _ fun j _ ↦
        (hcontHq_mat.matrix_elem i j).mul continuous_const))).intervalIntegrable 0 Ts
  have hintM : IntervalIntegrable termM volume 0 Ts :=
    (continuous_finsetSum _ fun i _ ↦
      (continuous_finsetSum _ fun j _ ↦
        (hcontHm_mat.matrix_elem i j).mul continuous_const).mul continuous_const).intervalIntegrable
      0 Ts
  have hintC : IntervalIntegrable termC volume 0 Ts :=
    (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (continuous_finsetSum _ fun j _ ↦
        (hcont_w.matrix_elem i j).mul continuous_const))).intervalIntegrable 0 Ts
  rw [← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_congr (fun t _ ↦ hterm_eq t),
    intervalIntegral.integral_add (hintQ.add hintM) hintC,
    intervalIntegral.integral_add hintQ hintM]
  congr 1
  · congr 1
    · dsimp only [termQ]
      rw [intervalIntegral.integral_const_mul,
        ← intervalIntegral_dotProduct_mat'' 0 Ts _ hcontHq_mat xu, ← matrixDiscQ_def]
    · dsimp only [termM]
      rw [← intervalIntegral_dotProduct_vec'' 0 Ts _ hcontHm_mat zBar₀ xu, ← matrixDiscM_def]
  · dsimp only [termC]
    rw [intervalIntegral.integral_const_mul]

end MatrixDiscountTheorems

end Papers.arxiv_2407_18769
