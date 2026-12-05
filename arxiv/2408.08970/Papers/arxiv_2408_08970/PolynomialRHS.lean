module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas A. Corbin, Boris Kramer, "Scalable
   Computation of $\mathcal{H}_\infty$ Energy Functions for Polynomial Control-Affine Systems",
   arXiv:2408.08970v1, https://arxiv.org/abs/2408.08970v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08970.ComplexityAndBeam
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial $\mathcal{H}_\infty$ HJB Equations and Kronecker Linear-System Right-Hand Sides

This module formalizes polynomial control-affine dynamical systems, degree-$d$ Kronecker polynomial
energy approximations and their Fréchet gradients, the explicit nested Kronecker-vectorization
right-hand sides for the past and future $\mathcal{H}_\infty$ energy coefficients, and the complete
degree-by-degree Hamilton–Jacobi–Bellman (HJB) polynomial decomposition under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_08970.PolyControlAffineSystem`: polynomial control-affine dynamical system
  with drift, input, and output Kronecker coefficient families (`polyDrift`, `polyInput`,
  `polyOutput`, `driftCoeff`, `inputCoeff`, `outputCoeff`).
* `Papers.arxiv_2408_08970.polyEnergy`, `Papers.arxiv_2408_08970.polyEnergyGrad`,
  `Papers.arxiv_2408_08970.hasFDerivAt_polyEnergy`,
  `Papers.arxiv_2408_08970.hasFDerivAt_polyEnergy_of_isSymmetricCoeff`: degree-$d$ polynomial
  energy approximations and general/symmetric Kronecker Fréchet derivative formulas.
* `Papers.arxiv_2408_08970.gCouplingMat`, `Papers.arxiv_2408_08970.gCouplingTerm`,
  `Papers.arxiv_2408_08970.gCouplingTerm_dotProduct_kronPow`: nested Kronecker/perfect-shuffle
  input-coupling block and exact polynomial contraction identity.
* `Papers.arxiv_2408_08970.pastLinearSysRHS`, `Papers.arxiv_2408_08970.futureLinearSysRHS`,
  `Papers.arxiv_2408_08970.pastLinearSysRHS_congr`,
  `Papers.arxiv_2408_08970.futureLinearSysRHS_congr`,
  `Papers.arxiv_2408_08970.pastLinearSysRHS_deg_two_drift_only`,
  `Papers.arxiv_2408_08970.futureLinearSysRHS_deg_two_drift_only`: explicit degree-$k$ linear
  system right-hand sides, triangular dependence on lower-degree coefficients, and quadratic-drift
  specialization.

## Source correspondence

Corresponds to Nicholas A. Corbin and Boris Kramer, `arXiv:2408.08970v1`:
* Section III, Eq. (8) and Eq. (9): `PolyControlAffineSystem`, `polyDrift`, `polyInput`,
  `polyOutput`,
  `polyEnergy`.
* Section III.A, Theorems 1–3, Eqs. (10)–(13), Lemmas 1–3, Corollaries 1–2, Eqs. (15), (17),
  (19), (28)–(30), and Remarks 2–3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_08970

open Matrix Filter
open scoped Kronecker Topology Asymptotics

/-! ### 1. Polynomial control-affine systems and degree-$d$ energy polynomials -/

/-- A polynomial control-affine dynamical system on state space `ℝ^n` with `m` inputs, `pOut`
outputs, polynomial truncation degree `deg`, linear matrices `(A, B, C)`, and Kronecker-power
coefficient matrices `F p ∈ ℝ^{n × n^p}`, `G p ∈ ℝ^{n × (n^p m)}`, `H p ∈ ℝ^{pOut × n^p}`. -/
@[ext]
structure PolyControlAffineSystem (n m pOut : ℕ) where
  /-- Maximum polynomial degree `ℓ` of the drift, input, and output expansions. -/
  deg : ℕ
  /-- Linear state-drift matrix `A ∈ ℝ^{n × n}`. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Constant control-input matrix `B ∈ ℝ^{n × m}`. -/
  B : Matrix (Fin n) (Fin m) ℝ
  /-- Linear output matrix `C ∈ ℝ^{pOut × n}`. -/
  C : Matrix (Fin pOut) (Fin n) ℝ
  /-- Degree-`p` drift coefficient matrices `F_p ∈ ℝ^{n × n^p}` (active for `2 ≤ p ≤ deg`). -/
  F : ∀ p : ℕ, Matrix (Fin n) (Fin (n ^ p)) ℝ
  /-- Degree-`p` input coefficient matrices `G_p ∈ ℝ^{n × (n^p m)}` (active for `1 ≤ p ≤ deg`). -/
  G : ∀ p : ℕ, Matrix (Fin n) (Fin (n ^ p * m)) ℝ
  /-- Degree-`p` output coefficient matrices `H_p ∈ ℝ^{pOut × n^p}` (active for `2 ≤ p ≤ deg`). -/
  H : ∀ p : ℕ, Matrix (Fin pOut) (Fin (n ^ p)) ℝ

/-- Degree-bounded nonlinear drift coefficient `F_p`, equal to `sys.F p` for `2 ≤ p ≤ sys.deg`
and `0` otherwise. -/
def PolyControlAffineSystem.driftCoeff {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (p : ℕ) : Matrix (Fin n) (Fin (n ^ p)) ℝ :=
  if 2 ≤ p ∧ p ≤ sys.deg then sys.F p else 0

/-- Definitional expansion of `PolyControlAffineSystem.driftCoeff`. -/
theorem PolyControlAffineSystem.driftCoeff_def {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (p : ℕ) :
    sys.driftCoeff p = if 2 ≤ p ∧ p ≤ sys.deg then sys.F p else 0 := by rfl

/-- `sys.driftCoeff p = sys.F p` when `p ∈ Finset.Icc 2 sys.deg`. -/
@[simp, grind =]
theorem PolyControlAffineSystem.driftCoeff_of_mem_Icc {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) {p : ℕ} (hp : p ∈ Finset.Icc 2 sys.deg) :
    sys.driftCoeff p = sys.F p := by
  rw [driftCoeff_def, ite_eq_left (Finset.mem_Icc.mp hp)]

/-- `sys.driftCoeff p = 0` for `p < 2`. -/
theorem PolyControlAffineSystem.driftCoeff_of_lt_two {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) {p : ℕ} (hp : p < 2) :
    sys.driftCoeff p = 0 := by
  rw [driftCoeff_def, ite_eq_right (by omega)]

/-- `sys.driftCoeff p = 0` for `sys.deg < p`. -/
theorem PolyControlAffineSystem.driftCoeff_of_gt_deg {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) {p : ℕ} (hp : sys.deg < p) :
    sys.driftCoeff p = 0 := by
  rw [driftCoeff_def, ite_eq_right (by omega)]

/-- Extended input coefficient `G_p`, setting `G_0 := B` for all `sys.deg`, `G_p := sys.G p` for
`1 ≤ p ≤ sys.deg`, and `0` for `p > sys.deg`. -/
def PolyControlAffineSystem.inputCoeff {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (p : ℕ) : Matrix (Fin n) (Fin (n ^ p * m)) ℝ :=
  if hp0 : p = 0 then reindexMat rfl (by subst hp0; simp) sys.B
  else if p ≤ sys.deg then sys.G p
  else 0

/-- Definitional expansion of `PolyControlAffineSystem.inputCoeff`. -/
theorem PolyControlAffineSystem.inputCoeff_def {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (p : ℕ) :
    sys.inputCoeff p =
      if hp0 : p = 0 then reindexMat rfl (by subst hp0; simp) sys.B
      else if p ≤ sys.deg then sys.G p
      else 0 := by rfl

/-- At `p = 0`, `sys.inputCoeff 0` always equals `sys.B` reindexed along `m = n ^ 0 * m`. -/
@[simp, grind =]
theorem PolyControlAffineSystem.inputCoeff_zero {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) :
    sys.inputCoeff 0 = reindexMat rfl (by simp : m = n ^ 0 * m) sys.B := by rfl

/-- For `p ∈ Finset.Icc 1 sys.deg`, `sys.inputCoeff p = sys.G p`. -/
@[simp, grind =]
theorem PolyControlAffineSystem.inputCoeff_of_mem_Icc {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) {p : ℕ} (hp : p ∈ Finset.Icc 1 sys.deg) :
    sys.inputCoeff p = sys.G p := by
  rcases Finset.mem_Icc.mp hp with ⟨hp1, hp2⟩
  rw [inputCoeff_def, dite_eq_right (by omega), ite_eq_left hp2]

/-- For `p > sys.deg` and `p ≠ 0`, `sys.inputCoeff p = 0`. -/
theorem PolyControlAffineSystem.inputCoeff_of_gt_deg {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) {p : ℕ} (hp : sys.deg < p) :
    sys.inputCoeff p = 0 := by
  rw [inputCoeff_def, dite_eq_right (by omega), ite_eq_right (by omega)]

/-- Extended output coefficient `H_p`, setting `H_1 := C` for all `sys.deg`, `H_p := sys.H p` for
`2 ≤ p ≤ sys.deg`, and `0` otherwise. -/
def PolyControlAffineSystem.outputCoeff {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (p : ℕ) : Matrix (Fin pOut) (Fin (n ^ p)) ℝ :=
  if hp1 : p = 1 then reindexMat rfl (by subst hp1; exact (pow_one n).symm) sys.C
  else if 2 ≤ p ∧ p ≤ sys.deg then sys.H p
  else 0

/-- Definitional expansion of `PolyControlAffineSystem.outputCoeff`. -/
theorem PolyControlAffineSystem.outputCoeff_def {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (p : ℕ) :
    sys.outputCoeff p =
      if hp1 : p = 1 then reindexMat rfl (by subst hp1; exact (pow_one n).symm) sys.C
      else if 2 ≤ p ∧ p ≤ sys.deg then sys.H p
      else 0 := by rfl

/-- At `p = 0`, `sys.outputCoeff 0 = 0`. -/
@[simp, grind =]
theorem PolyControlAffineSystem.outputCoeff_zero {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) :
    sys.outputCoeff 0 = 0 := by rfl

/-- At `p = 1`, `sys.outputCoeff 1` always equals `sys.C` reindexed along `n = n ^ 1`. -/
@[simp, grind =]
theorem PolyControlAffineSystem.outputCoeff_one {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) :
    sys.outputCoeff 1 = reindexMat rfl (pow_one n).symm sys.C := by rfl

/-- For `p ∈ Finset.Icc 2 sys.deg`, `sys.outputCoeff p = sys.H p`. -/
@[simp, grind =]
theorem PolyControlAffineSystem.outputCoeff_of_mem_Icc {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) {p : ℕ} (hp : p ∈ Finset.Icc 2 sys.deg) :
    sys.outputCoeff p = sys.H p := by
  rcases Finset.mem_Icc.mp hp with ⟨hp2, hple⟩
  rw [outputCoeff_def, dite_eq_right (by omega), ite_eq_left ⟨hp2, hple⟩]

/-- For `p > max 1 sys.deg`, `sys.outputCoeff p = 0`. -/
theorem PolyControlAffineSystem.outputCoeff_of_gt_max {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) {p : ℕ} (hp : max 1 sys.deg < p) :
    sys.outputCoeff p = 0 := by
  have hp1 : p ≠ 1 := by omega
  have hn : ¬(2 ≤ p ∧ p ≤ sys.deg) := by omega
  rw [outputCoeff_def, dite_eq_right hp1, ite_eq_right hn]

/-- Polynomial drift vector field `f(x) = A x + ∑_{p = 2}^{deg} F_p x^{[p]}`. -/
def PolyControlAffineSystem.polyDrift {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (x : Fin n → ℝ) : Fin n → ℝ :=
  sys.A *ᵥ x + ∑ p ∈ Finset.Icc 2 sys.deg, sys.F p *ᵥ kronPow x p

/-- Definitional expansion of `PolyControlAffineSystem.polyDrift`. -/
theorem PolyControlAffineSystem.polyDrift_def {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (x : Fin n → ℝ) :
    sys.polyDrift x = sys.A *ᵥ x + ∑ p ∈ Finset.Icc 2 sys.deg, sys.F p *ᵥ kronPow x p := by rfl

/-- Polynomial input matrix map `g(x) = ∑_{p = 1}^{deg} G_p (x^{[p]} ⊗ I_m) + B`. -/
def PolyControlAffineSystem.polyInput {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (x : Fin n → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  (∑ p ∈ Finset.Icc 1 sys.deg,
      sys.G p * reindexMat rfl (Nat.one_mul m)
        (kronMat (colMat (kronPow x p)) (1 : Matrix (Fin m) (Fin m) ℝ))) +
    sys.B

/-- Definitional expansion of `PolyControlAffineSystem.polyInput`. -/
theorem PolyControlAffineSystem.polyInput_def {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (x : Fin n → ℝ) :
    sys.polyInput x =
      (∑ p ∈ Finset.Icc 1 sys.deg,
          sys.G p * reindexMat rfl (Nat.one_mul m)
            (kronMat (colMat (kronPow x p)) (1 : Matrix (Fin m) (Fin m) ℝ))) +
        sys.B := by rfl

/-- At `p = 0`, `sys.inputCoeff 0 * (x^{[0]} ⊗ I_m) = sys.B`. -/
theorem PolyControlAffineSystem.inputCoeff_zero_mul_kronMat {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (x : Fin n → ℝ) :
    sys.inputCoeff 0 * reindexMat rfl (Nat.one_mul m)
        (kronMat (colMat (kronPow x 0)) (1 : Matrix (Fin m) (Fin m) ℝ)) = sys.B := by
  have hmul : ∀ u : Fin m → ℝ,
      (sys.inputCoeff 0 * reindexMat rfl (Nat.one_mul m)
        (kronMat (colMat (kronPow x 0)) (1 : Matrix (Fin m) (Fin m) ℝ))) *ᵥ u = sys.B *ᵥ u := by
    intro u
    have hu : u = reindexVec (Nat.one_mul m) (kronVec (fun _ : Fin 1 ↦ 1) u) := by
      simpa using (one_kronVec (fun _ : Fin 1 ↦ 1) u).symm
    have hk : kronVec (kronPow x 0) u = reindexVec (by simp : m = n ^ 0 * m) u := by
      ext ik
      obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective ik
      have hi : i.val = 0 := Nat.lt_one_iff.mp (by simpa using i.isLt)
      rw [kronVec_apply_finProdFinEquiv, kronPow_zero, one_mul, reindexVec_apply]
      congr 1; ext; rw [Fin.val_cast, finProdFinEquiv_apply_val, hi]; dsimp
    have hact : reindexMat rfl (Nat.one_mul m)
        (kronMat (colMat (kronPow x 0)) (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ u =
        kronVec (kronPow x 0) u := by
      conv_lhs => rw [hu]
      rw [reindexMat_mulVec, reindexVec_rfl, kronMat_mulVec_kronVec, Matrix.one_mulVec]
      congr 1; ext i; simp [mulVec, dotProduct, colMat_def]; rfl
    rw [← Matrix.mulVec_mulVec, hact, hk, sys.inputCoeff_zero, reindexMat_mulVec, reindexVec_rfl]
  refine Matrix.ext fun r c ↦ ?_
  simpa [mulVec] using congr_fun (hmul (Pi.single c 1)) r

/-- Unified input sum identity: `sys.polyInput x` equals the single sum over
`p ∈ Finset.Iic sys.deg` using `sys.inputCoeff p` (`G_0 = B`), valid for all `sys.deg : ℕ`. -/
theorem PolyControlAffineSystem.polyInput_eq_sum_Iic_inputCoeff {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (x : Fin n → ℝ) :
    sys.polyInput x =
      ∑ p ∈ Finset.Iic sys.deg,
        sys.inputCoeff p * reindexMat rfl (Nat.one_mul m)
          (kronMat (colMat (kronPow x p)) (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  have hIic : Finset.Iic sys.deg = insert 0 (Finset.Icc 1 sys.deg) := by
    ext p; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega
  have hnot : (0 : ℕ) ∉ Finset.Icc 1 sys.deg := by simp
  rw [polyInput_def, hIic, Finset.sum_insert hnot, add_comm]
  congr 1
  · exact (sys.inputCoeff_zero_mul_kronMat x).symm
  · exact Finset.sum_congr rfl fun p hp ↦ by rw [sys.inputCoeff_of_mem_Icc hp]

/-- Polynomial output map `h(x) = C x + ∑_{p = 2}^{deg} H_p x^{[p]}`. -/
def PolyControlAffineSystem.polyOutput {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (x : Fin n → ℝ) : Fin pOut → ℝ :=
  sys.C *ᵥ x + ∑ p ∈ Finset.Icc 2 sys.deg, sys.H p *ᵥ kronPow x p

/-- Definitional expansion of `PolyControlAffineSystem.polyOutput`. -/
theorem PolyControlAffineSystem.polyOutput_def {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (x : Fin n → ℝ) :
    sys.polyOutput x = sys.C *ᵥ x + ∑ p ∈ Finset.Icc 2 sys.deg, sys.H p *ᵥ kronPow x p := by rfl

/-- Unified output sum identity: `sys.polyOutput x` equals
`∑ p ∈ Finset.Icc 1 (max 1 sys.deg), sys.outputCoeff p *ᵥ kronPow x p` for all `sys.deg : ℕ`
(including `sys.deg = 0` and `sys.deg = 1`, where `H_1 = C` still contributes `C *ᵥ x`). -/
theorem PolyControlAffineSystem.polyOutput_eq_sum_Icc_outputCoeff {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (x : Fin n → ℝ) :
    sys.polyOutput x =
      ∑ p ∈ Finset.Icc 1 (max 1 sys.deg), sys.outputCoeff p *ᵥ kronPow x p := by
  have hsplit : Finset.Icc 1 (max 1 sys.deg) = insert 1 (Finset.Icc 2 sys.deg) := by
    ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 sys.deg := by simp
  rw [polyOutput_def, hsplit, Finset.sum_insert hnot]
  congr 1
  · rw [sys.outputCoeff_one]
    have hx : kronPow x 1 = reindexVec (pow_one n).symm x := by
      conv_rhs => rw [← kronPow_one x]
      rw [reindexVec_trans, reindexVec_rfl]
    rw [hx, reindexMat_mulVec, reindexVec_rfl]
  · exact Finset.sum_congr rfl fun p hp ↦ by rw [sys.outputCoeff_of_mem_Icc hp]

/-- Homogeneous scaling of repeated Kronecker powers: `(t • x)^{[k]} = t ^ k • x^{[k]}`. -/
@[simp, grind =]
theorem kronPow_smul {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (k : ℕ) :
    kronPow (t • x) k = (t ^ k) • kronPow x k := by
  ext idx
  obtain ⟨α, rfl⟩ := (finTensorEquiv n k).surjective idx
  rw [Pi.smul_apply, smul_eq_mul, kronPow_apply_finTensorEquiv, kronPow_apply_finTensorEquiv]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- For every positive exponent `1 ≤ k`, `kronPow 0 k = 0`. -/
@[simp, grind =]
theorem kronPow_zero_vec {n k : ℕ} (hk : 1 ≤ k) :
    kronPow (0 : Fin n → ℝ) k = 0 := by
  ext idx
  obtain ⟨α, rfl⟩ := (finTensorEquiv n k).surjective idx
  rw [kronPow_apply_finTensorEquiv, Pi.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) rfl

/-- Sup-norm bound on repeated Kronecker powers: `‖kronPow x k‖ ≤ ‖x‖ ^ k`. -/
theorem norm_kronPow_le {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    ‖kronPow x k‖ ≤ ‖x‖ ^ k := by
  induction k with
  | zero =>
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun idx ↦ ?_
    simp
  | succ k ih =>
    refine (pi_norm_le_iff_of_nonneg (pow_nonneg (norm_nonneg x) (k + 1))).mpr fun idx ↦ ?_
    rw [kronPow_succ, reindexVec_apply]
    obtain ⟨⟨u, j⟩, huv⟩ := finProdFinEquiv.surjective (Fin.cast (pow_succ n k) idx)
    rw [← huv, kronVec_apply_finProdFinEquiv, Real.norm_eq_abs, abs_mul, pow_succ]
    have hu : |kronPow x k u| ≤ ‖x‖ ^ k :=
      le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (kronPow x k) u) ih
    have hj : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
    exact mul_le_mul hu hj (abs_nonneg _) (pow_nonneg (norm_nonneg x) k)

/-- Degree-`i` matricization `V_i ∈ ℝ^{n × n^{i - 1}}` of a polynomial coefficient family
`coeff : ∀ i : ℕ, Fin (n ^ i) → ℝ` (`0` for `i = 0`). -/
def degreeCoeffMat {n : ℕ} (coeff : ∀ i : ℕ, Fin (n ^ i) → ℝ) (i : ℕ) :
    Matrix (Fin n) (Fin (n ^ (i - 1))) ℝ :=
  if hi : 1 ≤ i then
    coeffMat (i - 1) (reindexVec (congr_arg (n ^ ·) (Nat.sub_add_cancel hi).symm) (coeff i))
  else 0

/-- Definitional expansion of `degreeCoeffMat`. -/
theorem degreeCoeffMat_def {n : ℕ} (coeff : ∀ i : ℕ, Fin (n ^ i) → ℝ) (i : ℕ) :
    degreeCoeffMat coeff i =
      if hi : 1 ≤ i then
        coeffMat (i - 1) (reindexVec (congr_arg (n ^ ·) (Nat.sub_add_cancel hi).symm) (coeff i))
      else 0 := by rfl

/-- Unfolding `degreeCoeffMat` for `1 ≤ i`. -/
theorem degreeCoeffMat_of_one_le {n : ℕ} (coeff : ∀ i : ℕ, Fin (n ^ i) → ℝ)
    {i : ℕ} (hi : 1 ≤ i) :
    degreeCoeffMat coeff i =
      coeffMat (i - 1)
        (reindexVec (congr_arg (n ^ ·) (Nat.sub_add_cancel hi).symm) (coeff i)) := by
  rw [degreeCoeffMat_def, dite_eq_left hi]

/-- Quadratic `n × n` matrix `V₂` associated to a degree-`2` coefficient vector
`v₂ : Fin (n ^ 2) → ℝ`, obtained by reindexing `quadCoeffMat (rfl : 1 + 1 = 2) v₂` along
`n ^ 1 = n`. -/
def quadEnergyMat {n : ℕ} (v₂ : Fin (n ^ 2) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  reindexMat (pow_one n) (pow_one n) (quadCoeffMat (rfl : 1 + 1 = 2) v₂)

/-- Definitional expansion of `quadEnergyMat`. -/
theorem quadEnergyMat_def {n : ℕ} (v₂ : Fin (n ^ 2) → ℝ) :
    quadEnergyMat v₂ =
      reindexMat (pow_one n) (pow_one n) (quadCoeffMat (rfl : 1 + 1 = 2) v₂) := by rfl

/-- If `v₂ : Fin (n ^ 2) → ℝ` is a symmetric coefficient vector, then `quadEnergyMat v₂` is a
symmetric `n × n` matrix. -/
theorem IsSymmetricCoeff.isSymm_quadEnergyMat {n : ℕ} {v₂ : Fin (n ^ 2) → ℝ}
    (hv₂ : IsSymmetricCoeff v₂) : (quadEnergyMat v₂).IsSymm := by
  change (quadEnergyMat v₂)ᵀ = quadEnergyMat v₂
  rw [quadEnergyMat_def, reindexMat_transpose, hv₂.transpose_quadCoeffMat (rfl : 1 + 1 = 2)]

/-- Quadratic form identity: `v₂ ⬝ᵥ kronPow x 2 = x ⬝ᵥ (quadEnergyMat v₂ *ᵥ x)`. -/
theorem dotProduct_kronPow_two_eq_quadEnergyMat {n : ℕ} (v₂ : Fin (n ^ 2) → ℝ) (x : Fin n → ℝ) :
    v₂ ⬝ᵥ kronPow x 2 = x ⬝ᵥ (quadEnergyMat v₂ *ᵥ x) := by
  rw [dotProduct_kronPow_eq_dotProduct_quadCoeffMat_mulVec (rfl : 1 + 1 = 2) v₂ x,
    quadEnergyMat_def]
  have hx : x = reindexVec (pow_one n) (kronPow x 1) := (kronPow_one x).symm
  conv_rhs => rw [hx, reindexMat_mulVec, reindexVec_dotProduct]

/-- Vectorizing `quadEnergyMat v₂` for symmetric `v₂` recovers `v₂` up to `n * n = n ^ 2`. -/
theorem IsSymmetricCoeff.vecFlat_quadEnergyMat {n : ℕ} {v₂ : Fin (n ^ 2) → ℝ}
    (hv₂ : IsSymmetricCoeff v₂) :
    reindexVec (sq n).symm (vecFlat (quadEnergyMat v₂)) = v₂ := by
  have hq := hv₂.vecFlat_quadCoeffMat (rfl : 1 + 1 = 2)
  conv_rhs => rw [← hq]
  rw [quadEnergyMat_def]
  ext idx
  obtain ⟨γ, rfl⟩ := (finTensorEquiv n 2).surjective idx
  simp only [reindexVec_apply]
  let p1 := finProdFinEquiv.symm (Fin.cast (pow_add n 1 1) (finTensorEquiv n 2 γ))
  have hp1 : Fin.cast (pow_add n 1 1) (finTensorEquiv n 2 γ) = finProdFinEquiv (p1.1, p1.2) :=
    (finProdFinEquiv.apply_symm_apply _).symm
  have hp2 : Fin.cast (sq n) (finTensorEquiv n 2 γ) =
      finProdFinEquiv (Fin.cast (pow_one n) p1.1, Fin.cast (pow_one n) p1.2) := by
    ext
    have hval := congr_arg Fin.val hp1
    simpa [finProdFinEquiv_apply_val, pow_one] using hval
  change vecFlat (reindexMat (pow_one n) (pow_one n) (quadCoeffMat rfl v₂))
      (Fin.cast (sq n) (finTensorEquiv n 2 γ)) =
    vecFlat (quadCoeffMat rfl v₂) (Fin.cast (pow_add n 1 1) (finTensorEquiv n 2 γ))
  rw [hp1, hp2, vecFlat_apply_finProdFinEquiv, vecFlat_apply_finProdFinEquiv, reindexMat_apply,
    Fin.cast_cast, Fin.cast_refl, id_eq, Fin.cast_cast, Fin.cast_refl, id_eq]

/-- For symmetric `v 2`, `degreeCoeffMat v 2 *ᵥ kronPow x 1 = quadEnergyMat (v 2) *ᵥ x`. -/
theorem IsSymmetricCoeff.degreeCoeffMat_two_mulVec {n : ℕ}
    {v : ∀ i : ℕ, Fin (n ^ i) → ℝ} (hv₂ : IsSymmetricCoeff (v 2)) (x : Fin n → ℝ) :
    degreeCoeffMat v 2 *ᵥ kronPow x 1 = quadEnergyMat (v 2) *ᵥ x := by
  rw [degreeCoeffMat_of_one_le v (by omega : 1 ≤ 2), reindexVec_rfl]
  have hmat : reindexMat rfl (pow_one n) (coeffMat 1 (v 2)) = quadEnergyMat (v 2) := by
    apply vecFlat_injective
    have h1 : vecFlat (reindexMat rfl (pow_one n) (coeffMat 1 (v 2))) =
        reindexVec (sq n) (v 2) := by
      ext ji
      obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective ji
      rw [vecFlat_apply_finProdFinEquiv, reindexMat_apply, Fin.cast_refl, id_eq, coeffMat_apply,
        reindexVec_apply]
      congr 1
    have h2 : vecFlat (quadEnergyMat (v 2)) = reindexVec (sq n) (v 2) := by
      conv_rhs => rw [← hv₂.vecFlat_quadEnergyMat]
      rw [reindexVec_trans, reindexVec_rfl]
    rw [h1, h2]
  rw [← hmat]
  conv_rhs => rw [← kronPow_one x]
  rw [reindexMat_mulVec, reindexVec_rfl]

/-- Row-Kronecker gradient identity for symmetric coefficients: for `1 ≤ i` and symmetric `v i`,
`((I_n ⊗ x^{[i - 1]})ᵀ *ᵥ v i) = degreeCoeffMat v i *ᵥ x^{[i - 1]}`. -/
theorem IsSymmetricCoeff.kronMat_one_kronPow_transpose_mulVec {n : ℕ}
    {v : ∀ r : ℕ, Fin (n ^ r) → ℝ} {i : ℕ} (hi : 1 ≤ i) (hvi : IsSymmetricCoeff (v i))
    (x : Fin n → ℝ) :
    (reindexMat ((pow_succ' n (i - 1)).symm.trans (congr_arg (n ^ ·) (Nat.sub_add_cancel hi)))
        (Nat.mul_one n)
        (kronMat (1 : Matrix (Fin n) (Fin n) ℝ) (colMat (kronPow x (i - 1)))))ᵀ *ᵥ v i =
      degreeCoeffMat v i *ᵥ kronPow x (i - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hi
  ext r
  let e : Fin n → ℝ := Pi.single r 1
  have he : ∀ w : Fin n → ℝ, w r = e ⬝ᵥ w := fun w ↦ by simp [e]
  have hsplit : reindexMat
      ((pow_succ' n (k + 1 - 1)).symm.trans (congr_arg (n ^ ·) (Nat.sub_add_cancel hi)))
      (Nat.mul_one n)
      (kronMat (1 : Matrix (Fin n) (Fin n) ℝ) (colMat (kronPow x (k + 1 - 1)))) =
      reindexMat ((pow_succ' n k).symm) rfl
        (reindexMat rfl (Nat.mul_one n)
          (kronMat (1 : Matrix (Fin n) (Fin n) ℝ) (colMat (kronPow x k)))) := by
    rw [reindexMat_trans]; congr 1
  rw [hsplit, he (_ *ᵥ _), he (_ *ᵥ _), dotProduct_comm e, mulVec_transpose, ← dotProduct_mulVec,
    ← reindexVec_rfl e, reindexMat_mulVec, reindexVec_rfl, kronMat_one_colMat_mulVec,
    degreeCoeffMat_of_one_le v hi]
  have hc_rfl : congr_arg (n ^ ·) (Nat.sub_add_cancel hi).symm = rfl := Subsingleton.elim _ _
  rw [hc_rfl, reindexVec_rfl, dotProduct_reindexVec_right]
  change reindexVec (pow_succ' n k) (v (k + 1)) ⬝ᵥ kronVec e (kronPow x k) =
    e ⬝ᵥ (coeffMat k (v (k + 1)) *ᵥ kronPow x k)
  rw [← hvi.vecFlat_transpose_coeffMat, ← dotProduct_mulVec_eq_vecFlat_kronVec,
    mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]

/-- Degree-`d` polynomial energy approximation
`E(x) = (1 / 2) * ∑_{i = 2}^d coeff_i ⬝ᵥ x^{[i]}`. -/
noncomputable def polyEnergy {n : ℕ} (d : ℕ) (coeff : ∀ i : ℕ, Fin (n ^ i) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 2 d, coeff i ⬝ᵥ kronPow x i

/-- Definitional expansion of `polyEnergy`. -/
theorem polyEnergy_def {n : ℕ} (d : ℕ) (coeff : ∀ i : ℕ, Fin (n ^ i) → ℝ)
    (x : Fin n → ℝ) :
    polyEnergy d coeff x = (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 2 d, coeff i ⬝ᵥ kronPow x i := by rfl

/-- Every polynomial energy function `polyEnergy d coeff` vanishes at the origin `x = 0`. -/
@[simp, grind =]
theorem polyEnergy_zero_at_zero {n : ℕ} (d : ℕ) (coeff : ∀ i : ℕ, Fin (n ^ i) → ℝ) :
    polyEnergy d coeff (0 : Fin n → ℝ) = 0 := by
  rw [polyEnergy_def]
  have hsum : (∑ i ∈ Finset.Icc 2 d, coeff i ⬝ᵥ kronPow (0 : Fin n → ℝ) i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi1 : 1 ≤ i := le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hi).1
      rw [kronPow_zero_vec hi1, dotProduct_zero]
  rw [hsum, mul_zero]

/-- Continuous linear functional `dx ↦ w ⬝ᵥ multiKron (Function.update (fun _ ↦ x) r dx)` for
any degree `i : ℕ` and slot `r : Fin i`. -/
noncomputable def polySlotCLM {n i : ℕ} (w : Fin (n ^ i) → ℝ) (x : Fin n → ℝ) (r : Fin i) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.mk
    ({ toFun := fun dx ↦ w ⬝ᵥ multiKron (Function.update (fun _ ↦ x) r dx)
       map_add' := fun dx₁ dx₂ ↦ by
         simp only [dotProduct, ← (finTensorEquiv n i).sum_comp,
           multiKron_apply_finTensorEquiv, ← Finset.sum_add_distrib]
         refine Finset.sum_congr rfl fun α _ ↦ ?_
         have hp : ∀ y : Fin n → ℝ,
             (∏ q : Fin i, Function.update (fun _ ↦ x) r y q (α q)) =
               y (α r) * ∏ q ∈ Finset.univ.erase r, x (α q) := fun y ↦ by
           rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), Function.update_self]
           congr 1; exact Finset.prod_congr rfl fun q hq ↦
             by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
         rw [hp (dx₁ + dx₂), hp dx₁, hp dx₂, Pi.add_apply]; ring
       map_smul' := fun c dx ↦ by
         simp only [dotProduct, ← (finTensorEquiv n i).sum_comp,
           multiKron_apply_finTensorEquiv, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
         refine Finset.sum_congr rfl fun α _ ↦ ?_
         have hp : ∀ y : Fin n → ℝ,
             (∏ q : Fin i, Function.update (fun _ ↦ x) r y q (α q)) =
               y (α r) * ∏ q ∈ Finset.univ.erase r, x (α q) := fun y ↦ by
           rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), Function.update_self]
           congr 1; exact Finset.prod_congr rfl fun q hq ↦
             by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
         rw [hp (c • dx), hp dx, Pi.smul_apply, smul_eq_mul]; ring } : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (LinearMap.continuous_of_finiteDimensional _)

/-- Evaluation of `polySlotCLM`. -/
@[simp, grind =]
theorem polySlotCLM_apply {n i : ℕ} (w : Fin (n ^ i) → ℝ) (x dx : Fin n → ℝ) (r : Fin i) :
    polySlotCLM w x r dx = w ⬝ᵥ multiKron (Function.update (fun _ ↦ x) r dx) := by rfl

/-- Product-rule Fréchet derivative of `polyEnergy d coeff` at `x` for general (not necessarily
symmetric) coefficient vectors `coeff i`. -/
theorem hasFDerivAt_polyEnergy {n : ℕ} (d : ℕ) (coeff : ∀ i : ℕ, Fin (n ^ i) → ℝ)
    (x : Fin n → ℝ) :
    HasFDerivAt (polyEnergy d coeff)
      ((1 / 2 : ℝ) • ∑ i ∈ Finset.Icc 2 d, ∑ r : Fin i, polySlotCLM (coeff i) x r) x := by
  have hterm : ∀ i ∈ Finset.Icc 2 d,
      HasFDerivAt (fun y : Fin n → ℝ ↦ coeff i ⬝ᵥ kronPow y i)
        (∑ r : Fin i, polySlotCLM (coeff i) x r) x := by
    intro i hi
    have hi1 : 1 ≤ i := le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hi).1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hi1
    have htwo := (hasFDerivAt_half_dotProduct_kronPow (coeff (k + 1)) x).const_mul (2 : ℝ)
    convert htwo using 1
    · funext y; ring
    · ext dx
      simp only [smul_apply, sum_apply, polySlotCLM_apply, kronSlotCLM_apply, smul_eq_mul]
      ring
  have hsum := (HasFDerivAt.sum hterm).const_mul (1 / 2 : ℝ)
  convert hsum using 1
  funext y; simp [polyEnergy_def, Finset.sum_apply]

/-- Directional evaluation of `fderiv ℝ (polyEnergy d coeff) x dx` for general coefficients. -/
theorem fderiv_polyEnergy_apply {n : ℕ} (d : ℕ) (coeff : ∀ i : ℕ, Fin (n ^ i) → ℝ)
    (x dx : Fin n → ℝ) :
    fderiv ℝ (polyEnergy d coeff) x dx =
      (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 2 d,
        ∑ r : Fin i, coeff i ⬝ᵥ multiKron (Function.update (fun _ ↦ x) r dx) := by
  rw [(hasFDerivAt_polyEnergy d coeff x).fderiv]
  simp

/-- Gradient column vector `(1 / 2) • ∑_{i = 2}^d i • (V_i *ᵥ x^{[i - 1]})` of a degree-`d`
polynomial energy function with symmetric coefficients. -/
noncomputable def polyEnergyGrad {n : ℕ} (d : ℕ) (coeff : ∀ i : ℕ, Fin (n ^ i) → ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  (1 / 2 : ℝ) • ∑ i ∈ Finset.Icc 2 d, (i : ℝ) • (degreeCoeffMat coeff i *ᵥ kronPow x (i - 1))

/-- Definitional expansion of `polyEnergyGrad`. -/
theorem polyEnergyGrad_def {n : ℕ} (d : ℕ) (coeff : ∀ i : ℕ, Fin (n ^ i) → ℝ)
    (x : Fin n → ℝ) :
    polyEnergyGrad d coeff x =
      (1 / 2 : ℝ) • ∑ i ∈ Finset.Icc 2 d,
        (i : ℝ) • (degreeCoeffMat coeff i *ᵥ kronPow x (i - 1)) := by rfl

/-- Continuous linear map `dx ↦ g ⬝ᵥ dx` representing the inner product with `g : Fin n → ℝ`. -/
def dotProductCLM {n : ℕ} (g : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.mk
    ({ toFun := fun dx ↦ g ⬝ᵥ dx
       map_add' := fun dx₁ dx₂ ↦ dotProduct_add g dx₁ dx₂
       map_smul' := fun c dx ↦ by simp [dotProduct_smul] } : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (LinearMap.continuous_of_finiteDimensional _)

/-- Evaluation of `dotProductCLM`. -/
@[simp, grind =]
theorem dotProductCLM_apply {n : ℕ} (g dx : Fin n → ℝ) : dotProductCLM g dx = g ⬝ᵥ dx := by rfl

/-- Compact Fréchet derivative of `polyEnergy d coeff` when `coeff 2, ..., coeff d` are symmetric:
the Fréchet derivative at `x` is inner product with `polyEnergyGrad d coeff x`. -/
theorem hasFDerivAt_polyEnergy_of_isSymmetricCoeff {n : ℕ} (d : ℕ)
    {coeff : ∀ i : ℕ, Fin (n ^ i) → ℝ}
    (hcoeff : ∀ i ∈ Finset.Icc 2 d, IsSymmetricCoeff (coeff i)) (x : Fin n → ℝ) :
    HasFDerivAt (polyEnergy d coeff) (dotProductCLM (polyEnergyGrad d coeff x)) x := by
  convert hasFDerivAt_polyEnergy d coeff x using 1
  ext dx
  simp only [dotProductCLM_apply, polyEnergyGrad_def, smul_dotProduct, sum_dotProduct,
    smul_apply, sum_apply, polySlotCLM_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hi).1
  have hvi : IsSymmetricCoeff (coeff i) := hcoeff i hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hi1
  have hc_rfl : congr_arg (n ^ ·) (Nat.sub_add_cancel hi1).symm = rfl := Subsingleton.elim _ _
  rw [degreeCoeffMat_of_one_le coeff hi1, hc_rfl, reindexVec_rfl]
  have hsym := (hasFDerivAt_half_dotProduct_kronPow_symmetric hvi x).fderiv
  have heq := congr_arg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ (2 : ℝ) * L dx) hsym
  dsimp at heq ⊢
  rw [fderiv_half_dotProduct_kronPow_apply, smul_dotProduct, smul_eq_mul] at heq
  push_cast
  linarith

/-- Directional evaluation of `fderiv ℝ (polyEnergy d coeff) x dx` for symmetric coefficients. -/
theorem fderiv_polyEnergy_apply_of_isSymmetricCoeff {n : ℕ} (d : ℕ)
    {coeff : ∀ i : ℕ, Fin (n ^ i) → ℝ}
    (hcoeff : ∀ i ∈ Finset.Icc 2 d, IsSymmetricCoeff (coeff i)) (x dx : Fin n → ℝ) :
    fderiv ℝ (polyEnergy d coeff) x dx = polyEnergyGrad d coeff x ⬝ᵥ dx := by
  rw [(hasFDerivAt_polyEnergy_of_isSymmetricCoeff d hcoeff x).fderiv, dotProductCLM_apply]

/-! ### 2. Nested Kronecker right-hand sides, Equations (28)–(30), and Corollaries 1–2 -/

private lemma transpose_mulVec_dotProduct {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (u : Fin a → ℝ) (w : Fin b → ℝ) : (Mᵀ *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (M *ᵥ w) := by
  rw [mulVec_transpose, dotProduct_mulVec]

private lemma kronVec_reindexVec_left {a₁ a₂ b : ℕ} (h : a₁ = a₂)
    (u : Fin a₁ → ℝ) (v : Fin b → ℝ) :
    kronVec (reindexVec h u) v = reindexVec (congr_arg (· * b) h) (kronVec u v) := by
  subst h; simp

private lemma kronVec_reindexVec_right {a b₁ b₂ : ℕ} (h : b₁ = b₂)
    (u : Fin a → ℝ) (v : Fin b₁ → ℝ) :
    kronVec u (reindexVec h v) = reindexVec (congr_arg (a * ·) h) (kronVec u v) := by
  subst h; simp

private lemma reindexMat_mulVec_reindex {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (M : Matrix (Fin p₁) (Fin q₁) ℝ) (v : Fin q₂ → ℝ) :
    reindexMat hp hq M *ᵥ v = reindexVec hp (M *ᵥ reindexVec hq.symm v) := by
  subst hp; subst hq; simp

private lemma kronPow_congr {n a b : ℕ} (h : a = b) (x : Fin n → ℝ) :
    kronPow x a = reindexVec (congr_arg (n ^ ·) h.symm) (kronPow x b) := by
  subst h; simp

/-- Dimension identity `n ^ (j - 1) * (n ^ (i - 1) * (n ^ q * m)) * m = n ^ (k - p) * (m * m)`
whenever `(i - 1) + (j - 1) + q = k - p`. -/
theorem gCoupling_shuffle_col_dim {n m k p q i j : ℕ}
    (h : (i - 1) + (j - 1) + q = k - p) :
    n ^ (j - 1) * (n ^ (i - 1) * (n ^ q * m)) * m = n ^ (k - p) * (m * m) := by
  calc n ^ (j - 1) * (n ^ (i - 1) * (n ^ q * m)) * m
      = (n ^ (i - 1) * n ^ (j - 1) * n ^ q) * (m * m) := by ring
    _ = n ^ ((i - 1) + (j - 1) + q) * (m * m) := by simp [pow_add, mul_assoc]
    _ = n ^ (k - p) * (m * m) := by rw [h]

/-- Nested 4-factor Kronecker/vec/perfect-shuffle matrix
`(I_{n^p} ⊗ vec[I_m]ᵀ) * (vec[G_qᵀ V_j]ᵀ ⊗ (G_pᵀ V_i ⊗ I_m)) *
  (I_{n^{j-1}} ⊗ S_{n^{i-1} × (n^q m)} ⊗ I_m) * (I_{n^{k-p}} ⊗ vec[I_m])`
of size `n^p × n^{k - p}` when `(i - 1) + (j - 1) + q = k - p` (`0` otherwise). -/
noncomputable def gCouplingMat {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    (coeff : ∀ r : ℕ, Fin (n ^ r) → ℝ) (k p q i j : ℕ) :
    Matrix (Fin (n ^ p)) (Fin (n ^ (k - p))) ℝ :=
  if h : (i - 1) + (j - 1) + q = k - p then
    reindexMat (Nat.mul_one (n ^ p)) rfl
        (kronMat (1 : Matrix (Fin (n ^ p)) (Fin (n ^ p)) ℝ)
          (rowMat (vecFlat (1 : Matrix (Fin m) (Fin m) ℝ)))) *
      reindexMat (by ring) rfl
        (kronMat (rowMat (vecFlat ((sys.inputCoeff q)ᵀ * degreeCoeffMat coeff j)))
          (kronMat ((sys.inputCoeff p)ᵀ * degreeCoeffMat coeff i)
            (1 : Matrix (Fin m) (Fin m) ℝ))) *
      reindexMat (by ring) (gCoupling_shuffle_col_dim h)
        (kronMat (kronMat (1 : Matrix (Fin (n ^ (j - 1))) (Fin (n ^ (j - 1))) ℝ)
            (perfectShuffle (n ^ (i - 1)) (n ^ q * m)))
          (1 : Matrix (Fin m) (Fin m) ℝ)) *
      reindexMat rfl (Nat.mul_one (n ^ (k - p)))
        (kronMat (1 : Matrix (Fin (n ^ (k - p))) (Fin (n ^ (k - p))) ℝ)
          (colMat (vecFlat (1 : Matrix (Fin m) (Fin m) ℝ))))
  else 0

/-- Definitional expansion of `gCouplingMat`. -/
theorem gCouplingMat_def {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    (coeff : ∀ r : ℕ, Fin (n ^ r) → ℝ) (k p q i j : ℕ) :
    gCouplingMat sys coeff k p q i j =
      if h : (i - 1) + (j - 1) + q = k - p then
        reindexMat (Nat.mul_one (n ^ p)) rfl
            (kronMat (1 : Matrix (Fin (n ^ p)) (Fin (n ^ p)) ℝ)
              (rowMat (vecFlat (1 : Matrix (Fin m) (Fin m) ℝ)))) *
          reindexMat (by ring) rfl
            (kronMat (rowMat (vecFlat ((sys.inputCoeff q)ᵀ * degreeCoeffMat coeff j)))
              (kronMat ((sys.inputCoeff p)ᵀ * degreeCoeffMat coeff i)
                (1 : Matrix (Fin m) (Fin m) ℝ))) *
          reindexMat (by ring) (gCoupling_shuffle_col_dim h)
            (kronMat (kronMat (1 : Matrix (Fin (n ^ (j - 1))) (Fin (n ^ (j - 1))) ℝ)
                (perfectShuffle (n ^ (i - 1)) (n ^ q * m)))
              (1 : Matrix (Fin m) (Fin m) ℝ)) *
          reindexMat rfl (Nat.mul_one (n ^ (k - p)))
            (kronMat (1 : Matrix (Fin (n ^ (k - p))) (Fin (n ^ (k - p))) ℝ)
              (colMat (vecFlat (1 : Matrix (Fin m) (Fin m) ℝ))))
      else 0 := by rfl

/-- Vectorized degree-`k` input-coupling term `ij * vecFlat(gCouplingMat ...)` reindexed along
`n ^ (k - p) * n ^ p = n ^ k` (`0` if `k < p`). -/
noncomputable def gCouplingTerm {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    (coeff : ∀ r : ℕ, Fin (n ^ r) → ℝ) (k p q i j : ℕ) : Fin (n ^ k) → ℝ :=
  if hp : p ≤ k then
    ((i : ℝ) * (j : ℝ)) •
      reindexVec ((pow_add n (k - p) p).symm.trans (congr_arg (n ^ ·) (Nat.sub_add_cancel hp)))
        (vecFlat (gCouplingMat sys coeff k p q i j))
  else 0

/-- Definitional expansion of `gCouplingTerm`. -/
theorem gCouplingTerm_def {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    (coeff : ∀ r : ℕ, Fin (n ^ r) → ℝ) (k p q i j : ℕ) :
    gCouplingTerm sys coeff k p q i j =
      if hp : p ≤ k then
        ((i : ℝ) * (j : ℝ)) •
          reindexVec ((pow_add n (k - p) p).symm.trans (congr_arg (n ^ ·) (Nat.sub_add_cancel hp)))
            (vecFlat (gCouplingMat sys coeff k p q i j))
      else 0 := by rfl

/-- If `sys.inputCoeff p = 0`, then `gCouplingTerm sys coeff k p q i j = 0`. -/
theorem gCouplingTerm_eq_zero_of_inputCoeff_left {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (coeff : ∀ r : ℕ, Fin (n ^ r) → ℝ)
    {k p q i j : ℕ} (hp0 : sys.inputCoeff p = 0) :
    gCouplingTerm sys coeff k p q i j = 0 := by
  rw [gCouplingTerm_def]
  split_ifs with hp
  · have hmat : gCouplingMat sys coeff k p q i j = 0 := by
      rw [gCouplingMat_def]; split_ifs <;> simp [hp0]
    simp [hmat]
  · rfl

/-- If `sys.inputCoeff q = 0`, then `gCouplingTerm sys coeff k p q i j = 0`. -/
theorem gCouplingTerm_eq_zero_of_inputCoeff_right {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (coeff : ∀ r : ℕ, Fin (n ^ r) → ℝ)
    {k p q i j : ℕ} (hq0 : sys.inputCoeff q = 0) :
    gCouplingTerm sys coeff k p q i j = 0 := by
  have hrow0 : ∀ {s : ℕ}, rowMat (0 : Fin s → ℝ) = 0 := fun {s} ↦ by ext a b; simp
  rw [gCouplingTerm_def]
  split_ifs with hp
  · have hmat : gCouplingMat sys coeff k p q i j = 0 := by
      rw [gCouplingMat_def]; split_ifs <;> simp [hq0, hrow0]
    simp [hmat]
  · rfl

/-- **Nested Kronecker contraction identity for polynomial input couplings**: for `2 ≤ i`,
`2 ≤ j`, and `i + j + p + q = k + 2`, the product of degree-`p` and degree-`q` input-gradient
factors equals `gCouplingTerm sys v k p q i j ⬝ᵥ kronPow x k`. -/
theorem gCouplingTerm_dotProduct_kronPow {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (v : ∀ r : ℕ, Fin (n ^ r) → ℝ)
    {k p q i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hsum : i + j + p + q = k + 2)
    (x : Fin n → ℝ) :
    ((i : ℝ) * (j : ℝ)) *
      ((((sys.inputCoeff p * reindexMat rfl (Nat.one_mul m)
            (kronMat (colMat (kronPow x p)) (1 : Matrix (Fin m) (Fin m) ℝ)))ᵀ *ᵥ
          (degreeCoeffMat v i *ᵥ kronPow x (i - 1))) ⬝ᵥ
        ((sys.inputCoeff q * reindexMat rfl (Nat.one_mul m)
            (kronMat (colMat (kronPow x q)) (1 : Matrix (Fin m) (Fin m) ℝ)))ᵀ *ᵥ
          (degreeCoeffMat v j *ᵥ kronPow x (j - 1))))) =
      gCouplingTerm sys v k p q i j ⬝ᵥ kronPow x k := by
  have hp_le : p ≤ k := by omega
  have hkp : (i - 1) + (j - 1) + q = k - p := by omega
  rw [gCouplingTerm_def, dite_eq_left hp_le, smul_dotProduct, smul_eq_mul]
  congr 1
  rw [gCouplingMat_def, dite_eq_left hkp]
  let i' := i - 1
  let j' := j - 1
  let V_i := degreeCoeffMat v i
  let V_j := degreeCoeffMat v j
  let G_p := sys.inputCoeff p
  let G_q := sys.inputCoeff q
  let X_p := reindexMat rfl (Nat.one_mul m)
    (kronMat (colMat (kronPow x p)) (1 : Matrix (Fin m) (Fin m) ℝ))
  let X_q := reindexMat rfl (Nat.one_mul m)
    (kronMat (colMat (kronPow x q)) (1 : Matrix (Fin m) (Fin m) ℝ))
  let A_p : Matrix (Fin (n ^ i')) (Fin m) ℝ := V_iᵀ * G_p * X_p
  let B_q : Matrix (Fin (n ^ q * m)) (Fin (n ^ j')) ℝ := G_qᵀ * V_j
  let M₁ : Matrix (Fin (n ^ p)) (Fin (n ^ p * (m * m))) ℝ :=
    reindexMat (Nat.mul_one (n ^ p)) rfl
      (kronMat (1 : Matrix (Fin (n ^ p)) (Fin (n ^ p)) ℝ)
        (rowMat (vecFlat (1 : Matrix (Fin m) (Fin m) ℝ))))
  let M₂ : Matrix (Fin (n ^ p * (m * m))) (Fin ((n ^ j' * (n ^ q * m)) * (n ^ i' * m))) ℝ :=
    reindexMat (by ring) rfl
      (kronMat (rowMat (vecFlat B_q)) (kronMat (G_pᵀ * V_i) (1 : Matrix (Fin m) (Fin m) ℝ)))
  let M₃ : Matrix (Fin ((n ^ j' * (n ^ q * m)) * (n ^ i' * m)))
      (Fin (n ^ (k - p) * (m * m))) ℝ :=
    reindexMat (by ring) (gCoupling_shuffle_col_dim hkp)
      (kronMat (kronMat (1 : Matrix (Fin (n ^ j')) (Fin (n ^ j')) ℝ)
          (perfectShuffle (n ^ i') (n ^ q * m))) (1 : Matrix (Fin m) (Fin m) ℝ))
  let M₄ : Matrix (Fin (n ^ (k - p) * (m * m))) (Fin (n ^ (k - p))) ℝ :=
    reindexMat rfl (Nat.mul_one (n ^ (k - p)))
      (kronMat (1 : Matrix (Fin (n ^ (k - p))) (Fin (n ^ (k - p))) ℝ)
        (colMat (vecFlat (1 : Matrix (Fin m) (Fin m) ℝ))))
  change ((G_p * X_p)ᵀ *ᵥ (V_i *ᵥ kronPow x i')) ⬝ᵥ ((G_q * X_q)ᵀ *ᵥ (V_j *ᵥ kronPow x j')) =
    reindexVec ((pow_add n (k - p) p).symm.trans (congr_arg (n ^ ·) (Nat.sub_add_cancel hp_le)))
      (vecFlat (M₁ * M₂ * M₃ * M₄)) ⬝ᵥ kronPow x k
  have hstep0 : ((G_p * X_p)ᵀ *ᵥ (V_i *ᵥ kronPow x i')) ⬝ᵥ
      ((G_q * X_q)ᵀ *ᵥ (V_j *ᵥ kronPow x j')) =
      kronPow x i' ⬝ᵥ ((A_p * X_qᵀ * B_q) *ᵥ kronPow x j') := by
    have hL : (G_p * X_p)ᵀ *ᵥ (V_i *ᵥ kronPow x i') = A_pᵀ *ᵥ kronPow x i' := by
      simp [A_p, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    have hR : (G_q * X_q)ᵀ *ᵥ (V_j *ᵥ kronPow x j') = (X_qᵀ * B_q) *ᵥ kronPow x j' := by
      simp [B_q, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hL, hR, transpose_mulVec_dotProduct, Matrix.mulVec_mulVec]
    simp only [A_p, Matrix.mul_assoc]
  have hstep123 : kronPow x i' ⬝ᵥ ((A_p * X_qᵀ * B_q) *ᵥ kronPow x j') =
      vecFlat (kronMat B_q A_pᵀ) ⬝ᵥ
        kronVec (kronVec (kronPow x j') (kronPow x i')) (vecFlat X_qᵀ) := by
    have hT : kronMat B_qᵀ A_p = (kronMat B_q A_pᵀ)ᵀ := by simp
    rw [dotProduct_mulVec_eq_vecFlat_kronVec, vecFlat_mul_mul, hT,
      transpose_mulVec_dotProduct, dotProduct_mulVec_eq_vecFlat_kronVec]
  have hXq_vec : vecFlat X_qᵀ =
      reindexVec (Nat.mul_assoc (n ^ q) m m).symm
        (kronVec (kronPow x q) (vecFlat (1 : Matrix (Fin m) (Fin m) ℝ))) := by
    dsimp [X_q]
    rw [reindexMat_transpose, transpose_kronMat, transpose_colMat, transpose_one]
    exact vecFlat_kronMat_rowMat_one (kronPow x q) m
  have hXp_vec : vecFlat X_pᵀ =
      reindexVec (Nat.mul_assoc (n ^ p) m m).symm (M₁ᵀ *ᵥ kronPow x p) := by
    have h1 : vecFlat X_pᵀ =
        reindexVec (Nat.mul_assoc (n ^ p) m m).symm
          (kronVec (kronPow x p) (vecFlat (1 : Matrix (Fin m) (Fin m) ℝ))) := by
      dsimp [X_p]
      rw [reindexMat_transpose, transpose_kronMat, transpose_colMat, transpose_one]
      exact vecFlat_kronMat_rowMat_one (kronPow x p) m
    have h2 : M₁ᵀ *ᵥ kronPow x p =
        kronVec (kronPow x p) (vecFlat (1 : Matrix (Fin m) (Fin m) ℝ)) := by
      dsimp [M₁]
      rw [reindexMat_transpose, transpose_kronMat, transpose_one, transpose_rowMat]
      exact kronMat_one_colMat_mulVec (kronPow x p) (vecFlat (1 : Matrix (Fin m) (Fin m) ℝ))
    rw [h1, h2]
  have hstep4 : kronVec (kronVec (kronPow x j') (kronPow x i')) (vecFlat X_qᵀ) =
      reindexVec (by
        calc n ^ (k - p) * (m * m)
            = n ^ ((j' + i') + q) * (m * m) := by
                congr 2; change k - p = ((j - 1) + (i - 1)) + q; omega
          _ = ((n ^ j' * n ^ i') * n ^ q) * (m * m) := by simp [pow_add]
          _ = (n ^ j' * n ^ i') * ((n ^ q * m) * m) := by ring)
        (M₄ *ᵥ kronPow x (k - p)) := by
    have hjiq : (j' + i') + q = k - p := by change ((j - 1) + (i - 1)) + q = k - p; omega
    have hM4 : M₄ *ᵥ kronPow x (k - p) =
        kronVec (kronPow x (k - p)) (vecFlat (1 : Matrix (Fin m) (Fin m) ℝ)) :=
      kronMat_one_colMat_mulVec (kronPow x (k - p)) (vecFlat (1 : Matrix (Fin m) (Fin m) ℝ))
    have hassoc : kronVec (kronPow x (j' + i'))
          (kronVec (kronPow x q) (vecFlat (1 : Matrix (Fin m) (Fin m) ℝ))) =
        reindexVec (Nat.mul_assoc (n ^ (j' + i')) (n ^ q) (m * m))
          (kronVec (kronVec (kronPow x (j' + i')) (kronPow x q))
            (vecFlat (1 : Matrix (Fin m) (Fin m) ℝ))) :=
      (kronVec_assoc _ _ _).symm
    rw [hM4, hXq_vec, kronVec_kronPow x j' i', kronVec_reindexVec_left, kronVec_reindexVec_right,
      reindexVec_trans, hassoc, reindexVec_trans, kronVec_kronPow x (j' + i') q,
      kronPow_congr hjiq, kronVec_reindexVec_left, kronVec_reindexVec_left,
      reindexVec_trans, reindexVec_trans]
  have hstep5 : vecFlat (kronMat B_q A_pᵀ) =
      reindexVec (by
        calc n ^ (k - p) * (m * m)
            = n ^ ((i - 1) + (j - 1) + q) * (m * m) := by rw [hkp]
          _ = (n ^ j' * n ^ i') * ((n ^ q * m) * m) := by
              change n ^ (i' + j' + q) * (m * m) = _; simp [pow_add]; ring)
        ((M₁ * M₂ * M₃)ᵀ *ᵥ kronPow x p) := by
    have hApT : A_pᵀ = X_pᵀ * (G_pᵀ * V_i) := by simp [A_p, Matrix.mul_assoc]
    have hvecAp : vecFlat A_pᵀ =
        kronMat (V_iᵀ * G_p) (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ vecFlat X_pᵀ := by
      rw [hApT]
      simpa [Matrix.mul_assoc] using vecFlat_mul_right_one X_pᵀ (G_pᵀ * V_i)
    have hcolB : colMat (vecFlat B_q) *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = vecFlat B_q := by
      ext idx; simp [mulVec, dotProduct, colMat_apply]
    have h1kron : kronVec (fun _ : Fin 1 ↦ (1 : ℝ)) (vecFlat X_pᵀ) =
        reindexVec (by ring) (M₁ᵀ *ᵥ kronPow x p) := by
      have hu := (one_kronVec (fun _ : Fin 1 ↦ (1 : ℝ)) (vecFlat X_pᵀ)).symm
      rw [one_smul] at hu
      have hu' : kronVec (fun _ : Fin 1 ↦ (1 : ℝ)) (vecFlat X_pᵀ) =
          reindexVec (Nat.one_mul ((n ^ p * m) * m)).symm (vecFlat X_pᵀ) := by
        conv_rhs => rw [hu]
        rw [reindexVec_trans, reindexVec_rfl]
      rw [hu', hXp_vec, reindexVec_trans]
    have hM2_act : kronVec (vecFlat B_q) (vecFlat A_pᵀ) =
        M₂ᵀ *ᵥ (M₁ᵀ *ᵥ kronPow x p) := by
      dsimp [M₂]
      rw [reindexMat_transpose, transpose_kronMat, transpose_rowMat, transpose_kronMat,
        transpose_one, show (G_pᵀ * V_i)ᵀ = V_iᵀ * G_p by simp,
        reindexMat_mulVec_reindex, reindexVec_rfl, ← h1kron, kronMat_mulVec_kronVec,
        hcolB, hvecAp]
    have hvk := vecFlat_kronMat B_q A_pᵀ
    have hM3T : M₃ᵀ =
        reindexMat (gCoupling_shuffle_col_dim hkp) (by ring)
          (kronMat (kronMat (1 : Matrix (Fin (n ^ j')) (Fin (n ^ j')) ℝ)
              (perfectShuffle (n ^ q * m) (n ^ i'))) (1 : Matrix (Fin m) (Fin m) ℝ)) := by
      dsimp [M₃]
      rw [reindexMat_transpose, transpose_kronMat, transpose_kronMat, transpose_one,
        transpose_one, transpose_perfectShuffle]
    rw [hvk, hM2_act]
    have hmulT : (M₁ * M₂ * M₃)ᵀ *ᵥ kronPow x p = M₃ᵀ *ᵥ (M₂ᵀ *ᵥ (M₁ᵀ *ᵥ kronPow x p)) := by
      simp [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hmulT, hM3T, reindexMat_mulVec_reindex, reindexVec_trans]
  rw [hstep0, hstep123, hstep4, hstep5, reindexVec_dotProduct, transpose_mulVec_dotProduct,
    Matrix.mulVec_mulVec, dotProduct_mulVec_eq_vecFlat_kronVec, kronVec_kronPow x (k - p) p,
    kronPow_congr (Nat.sub_add_cancel hp_le), reindexVec_trans, dotProduct_reindexVec_right]

/-- Row-Kronecker form of `gCouplingTerm_dotProduct_kronPow` for symmetric `v i` and `v j`:
`ij * (((I_n ⊗ x^{[i-1]})ᵀ v_i)ᵀ G_p (x^{[p]} ⊗ I_m) ((x^{[q]})ᵀ ⊗ I_m) G_qᵀ
  ((I_n ⊗ x^{[j-1]})ᵀ v_j)) = gCouplingTerm sys v k p q i j ⬝ᵥ kronPow x k`. -/
theorem gCouplingTerm_dotProduct_kronPow_of_isSymmetricCoeff {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) {v : ∀ r : ℕ, Fin (n ^ r) → ℝ}
    {k p q i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hsum : i + j + p + q = k + 2)
    (hvi : IsSymmetricCoeff (v i)) (hvj : IsSymmetricCoeff (v j)) (x : Fin n → ℝ) :
    ((i : ℝ) * (j : ℝ)) *
      ((((sys.inputCoeff p * reindexMat rfl (Nat.one_mul m)
            (kronMat (colMat (kronPow x p)) (1 : Matrix (Fin m) (Fin m) ℝ)))ᵀ *ᵥ
          ((reindexMat ((pow_succ' n (i - 1)).symm.trans
              (congr_arg (n ^ ·) (Nat.sub_add_cancel (by omega : 1 ≤ i))))
            (Nat.mul_one n)
            (kronMat (1 : Matrix (Fin n) (Fin n) ℝ) (colMat (kronPow x (i - 1)))))ᵀ *ᵥ v i)) ⬝ᵥ
        ((sys.inputCoeff q * reindexMat rfl (Nat.one_mul m)
            (kronMat (colMat (kronPow x q)) (1 : Matrix (Fin m) (Fin m) ℝ)))ᵀ *ᵥ
          ((reindexMat ((pow_succ' n (j - 1)).symm.trans
              (congr_arg (n ^ ·) (Nat.sub_add_cancel (by omega : 1 ≤ j))))
            (Nat.mul_one n)
            (kronMat (1 : Matrix (Fin n) (Fin n) ℝ) (colMat (kronPow x (j - 1)))))ᵀ *ᵥ v j)))) =
      gCouplingTerm sys v k p q i j ⬝ᵥ kronPow x k := by
  rw [hvi.kronMat_one_kronPow_transpose_mulVec (by omega) x,
    hvj.kronMat_one_kronPow_transpose_mulVec (by omega) x]
  exact gCouplingTerm_dotProduct_kronPow sys v hi hj hsum x

/-- Index set `{(i, p) | 2 ≤ i, 2 ≤ p, i + p = k + 1}` for the degree-`k` drift sum. -/
def fIndexSet (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 2 (k - 1) ×ˢ Finset.Icc 2 (k - 1)).filter fun ip ↦ ip.1 + ip.2 = k + 1

/-- Membership characterization of `fIndexSet k`. -/
@[simp, grind =]
theorem mem_fIndexSet {k : ℕ} {ip : ℕ × ℕ} :
    ip ∈ fIndexSet k ↔ 2 ≤ ip.1 ∧ 2 ≤ ip.2 ∧ ip.1 + ip.2 = k + 1 := by
  simp only [fIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega

/-- Index set `{(i, j) | 2 < i, 2 < j, i + j = k + 2}` for the degree-`k` `B`-coupling sum. -/
def bIndexSet (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 3 (k - 1) ×ˢ Finset.Icc 3 (k - 1)).filter fun ij ↦ ij.1 + ij.2 = k + 2

/-- Membership characterization of `bIndexSet k`. -/
@[simp, grind =]
theorem mem_bIndexSet {k : ℕ} {ij : ℕ × ℕ} :
    ij ∈ bIndexSet k ↔ 2 < ij.1 ∧ 2 < ij.2 ∧ ij.1 + ij.2 = k + 2 := by
  simp only [bIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega

/-- Index set `{(p, q) | 1 ≤ p, 1 ≤ q, p + q = k}` for the degree-`k` output sum. -/
def hIndexSet (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (k - 1) ×ˢ Finset.Icc 1 (k - 1)).filter fun pq ↦ pq.1 + pq.2 = k

/-- Membership characterization of `hIndexSet k`. -/
@[simp, grind =]
theorem mem_hIndexSet {k : ℕ} {pq : ℕ × ℕ} :
    pq ∈ hIndexSet k ↔ 1 ≤ pq.1 ∧ 1 ≤ pq.2 ∧ pq.1 + pq.2 = k := by
  simp only [hIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega

/-- Index set `{(p, q) | p + q = o}` for input polynomial orders summing to `o`. -/
def pqIndexSet (o : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Iic o ×ˢ Finset.Iic o).filter fun pq ↦ pq.1 + pq.2 = o

/-- Membership characterization of `pqIndexSet o`. -/
@[simp, grind =]
theorem mem_pqIndexSet {o : ℕ} {pq : ℕ × ℕ} :
    pq ∈ pqIndexSet o ↔ pq.1 + pq.2 = o := by
  simp only [pqIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]; omega

/-- Index set `{(i, j) | 2 ≤ i, 2 ≤ j, i + j + o = k + 2}` for `1 ≤ o` in the `G`-triple sum. -/
def gIJIndexSet (k o : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 2 (k - 1) ×ˢ Finset.Icc 2 (k - 1)).filter fun ij ↦ ij.1 + ij.2 + o = k + 2

/-- Membership characterization of `gIJIndexSet k o` when `1 ≤ o`. -/
theorem mem_gIJIndexSet {k o : ℕ} (ho : 1 ≤ o) {ij : ℕ × ℕ} :
    ij ∈ gIJIndexSet k o ↔ 2 ≤ ij.1 ∧ 2 ≤ ij.2 ∧ ij.1 + ij.2 + o = k + 2 := by
  simp only [gIJIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega

/-- Single degree-`k` drift term `ℒ_i(F_p)ᵀ *ᵥ coeff i` reindexed along
`n ^ (i - 1) * n ^ p = n ^ k` when `(i - 1) + p = k` (`0` otherwise). -/
def fCouplingTerm {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    (coeff : ∀ r : ℕ, Fin (n ^ r) → ℝ) (k i p : ℕ) : Fin (n ^ k) → ℝ :=
  if h : (i - 1) + p = k then
    reindexVec ((pow_add n (i - 1) p).symm.trans (congr_arg (n ^ ·) h))
      ((kWayLyapunovRect i (sys.driftCoeff p))ᵀ *ᵥ coeff i)
  else 0

/-- Definitional expansion of `fCouplingTerm`. -/
theorem fCouplingTerm_def {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    (coeff : ∀ r : ℕ, Fin (n ^ r) → ℝ) (k i p : ℕ) :
    fCouplingTerm sys coeff k i p =
      if h : (i - 1) + p = k then
        reindexVec ((pow_add n (i - 1) p).symm.trans (congr_arg (n ^ ·) h))
          ((kWayLyapunovRect i (sys.driftCoeff p))ᵀ *ᵥ coeff i)
      else 0 := by rfl

/-- Contraction identity for a single `F_p` term with symmetric `v i`:
`i * ((V_i *ᵥ x^{[i - 1]}) ⬝ᵥ (driftCoeff p *ᵥ x^{[p]})) =
  fCouplingTerm sys v k i p ⬝ᵥ x^{[k]}`. -/
theorem fCouplingTerm_dotProduct_kronPow {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) {v : ∀ r : ℕ, Fin (n ^ r) → ℝ}
    {k i p : ℕ} (hi : 1 ≤ i) (hk : (i - 1) + p = k) (hvi : IsSymmetricCoeff (v i))
    (x : Fin n → ℝ) :
    (i : ℝ) * ((degreeCoeffMat v i *ᵥ kronPow x (i - 1)) ⬝ᵥ
        (sys.driftCoeff p *ᵥ kronPow x p)) =
      fCouplingTerm sys v k i p ⬝ᵥ kronPow x k := by
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_one.mpr hi
  subst hk
  have hc_rfl : congr_arg (n ^ ·) (Nat.sub_add_cancel hi).symm = rfl := Subsingleton.elim _ _
  rw [fCouplingTerm_def, dite_eq_left rfl, degreeCoeffMat_of_one_le v hi, hc_rfl, reindexVec_rfl]
  simpa [Nat.cast_add, Nat.cast_one] using
    kWayLyapunovRect_contraction_symmetric (sys.driftCoeff p) hvi x

/-- Single degree-`k` `B`-coupling term `ij • vecFlat(V_iᵀ * B * Bᵀ * V_j)` reindexed along
`n ^ (j - 1) * n ^ (i - 1) = n ^ k` when `(j - 1) + (i - 1) = k` (`0` otherwise). -/
noncomputable def bCouplingTerm {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    (coeff : ∀ r : ℕ, Fin (n ^ r) → ℝ) (k i j : ℕ) : Fin (n ^ k) → ℝ :=
  if h : (j - 1) + (i - 1) = k then
    ((i : ℝ) * (j : ℝ)) •
      reindexVec ((pow_add n (j - 1) (i - 1)).symm.trans (congr_arg (n ^ ·) h))
        (vecFlat ((degreeCoeffMat coeff i)ᵀ * sys.B * sys.Bᵀ * degreeCoeffMat coeff j))
  else 0

/-- Definitional expansion of `bCouplingTerm`. -/
theorem bCouplingTerm_def {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    (coeff : ∀ r : ℕ, Fin (n ^ r) → ℝ) (k i j : ℕ) :
    bCouplingTerm sys coeff k i j =
      if h : (j - 1) + (i - 1) = k then
        ((i : ℝ) * (j : ℝ)) •
          reindexVec ((pow_add n (j - 1) (i - 1)).symm.trans (congr_arg (n ^ ·) h))
            (vecFlat ((degreeCoeffMat coeff i)ᵀ * sys.B * sys.Bᵀ * degreeCoeffMat coeff j))
      else 0 := by rfl

/-- **Kronecker vectorization identity for `B`-coupling terms**: when `(j - 1) + (i - 1) = k`,
`(i * j) * ((Bᵀ *ᵥ (V_i *ᵥ x^{[i-1]})) ⬝ᵥ (Bᵀ *ᵥ (V_j *ᵥ x^{[j-1]}))) =
  bCouplingTerm sys v k i j ⬝ᵥ kronPow x k`. -/
theorem bCouplingTerm_dotProduct_kronPow {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (v : ∀ r : ℕ, Fin (n ^ r) → ℝ)
    {k i j : ℕ} (hk : (j - 1) + (i - 1) = k) (x : Fin n → ℝ) :
    ((i : ℝ) * (j : ℝ)) *
      ((sys.Bᵀ *ᵥ (degreeCoeffMat v i *ᵥ kronPow x (i - 1))) ⬝ᵥ
        (sys.Bᵀ *ᵥ (degreeCoeffMat v j *ᵥ kronPow x (j - 1)))) =
      bCouplingTerm sys v k i j ⬝ᵥ kronPow x k := by
  rw [bCouplingTerm_def, dite_eq_left hk, smul_dotProduct, smul_eq_mul]
  congr 1
  have h1 : (sys.Bᵀ *ᵥ (degreeCoeffMat v i *ᵥ kronPow x (i - 1))) ⬝ᵥ
      (sys.Bᵀ *ᵥ (degreeCoeffMat v j *ᵥ kronPow x (j - 1))) =
      kronPow x (i - 1) ⬝ᵥ
        (((degreeCoeffMat v i)ᵀ * sys.B * sys.Bᵀ * degreeCoeffMat v j) *ᵥ kronPow x (j - 1)) := by
    have hL : sys.Bᵀ *ᵥ (degreeCoeffMat v i *ᵥ kronPow x (i - 1)) =
        ((degreeCoeffMat v i)ᵀ * sys.B)ᵀ *ᵥ kronPow x (i - 1) := by
      simp [Matrix.mulVec_mulVec]
    rw [hL, transpose_mulVec_dotProduct, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, Matrix.mul_assoc]
  rw [h1, dotProduct_mulVec_eq_vecFlat_kronVec, kronVec_kronPow x (j - 1) (i - 1),
    dotProduct_reindexVec_right]
  subst hk; simp

/-- Single degree-`k` output term `vecFlat (H_pᵀ * H_q)` reindexed along
`n ^ q * n ^ p = n ^ k` when `q + p = k` (`0` otherwise). -/
def hCouplingTerm {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    (k p q : ℕ) : Fin (n ^ k) → ℝ :=
  if h : q + p = k then
    reindexVec ((pow_add n q p).symm.trans (congr_arg (n ^ ·) h))
      (vecFlat ((sys.outputCoeff p)ᵀ * sys.outputCoeff q))
  else 0

/-- Definitional expansion of `hCouplingTerm`. -/
theorem hCouplingTerm_def {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    (k p q : ℕ) :
    hCouplingTerm sys k p q =
      if h : q + p = k then
        reindexVec ((pow_add n q p).symm.trans (congr_arg (n ^ ·) h))
          (vecFlat ((sys.outputCoeff p)ᵀ * sys.outputCoeff q))
      else 0 := by rfl

/-- **Kronecker vectorization identity for output `H`-terms**: when `p + q = k`,
`(outputCoeff p *ᵥ x^{[p]}) ⬝ᵥ (outputCoeff q *ᵥ x^{[q]}) = hCouplingTerm sys k p q ⬝ᵥ x^{[k]}`. -/
theorem hCouplingTerm_dotProduct_kronPow {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) {k p q : ℕ} (hk : p + q = k)
    (x : Fin n → ℝ) :
    (sys.outputCoeff p *ᵥ kronPow x p) ⬝ᵥ (sys.outputCoeff q *ᵥ kronPow x q) =
      hCouplingTerm sys k p q ⬝ᵥ kronPow x k := by
  have hqp : q + p = k := by omega
  have hL : sys.outputCoeff p *ᵥ kronPow x p = ((sys.outputCoeff p)ᵀ)ᵀ *ᵥ kronPow x p := by simp
  rw [hCouplingTerm_def, dite_eq_left hqp, hL, transpose_mulVec_dotProduct,
    Matrix.mulVec_mulVec, dotProduct_mulVec_eq_vecFlat_kronVec, kronVec_kronPow x q p,
    dotProduct_reindexVec_right]
  subst hqp; simp

/-- Total degree-`k` drift right-hand-side sum `∑_{i, p ≥ 2, i + p = k + 1} ℒ_i(F_p)ᵀ coeff_i`. -/
def rhsFSum {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    (coeff : ∀ r : ℕ, Fin (n ^ r) → ℝ) (k : ℕ) : Fin (n ^ k) → ℝ :=
  ∑ ip ∈ fIndexSet k, fCouplingTerm sys coeff k ip.1 ip.2

/-- Definitional expansion of `rhsFSum`. -/
theorem rhsFSum_def {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    (coeff : ∀ r : ℕ, Fin (n ^ r) → ℝ) (k : ℕ) :
    rhsFSum sys coeff k = ∑ ip ∈ fIndexSet k, fCouplingTerm sys coeff k ip.1 ip.2 := by rfl

/-- Total degree-`k` `B`-coupling sum `∑_{i, j > 2, i + j = k + 2} ij vecFlat[V_iᵀ B Bᵀ V_j]`. -/
noncomputable def rhsBSum {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    (coeff : ∀ r : ℕ, Fin (n ^ r) → ℝ) (k : ℕ) : Fin (n ^ k) → ℝ :=
  ∑ ij ∈ bIndexSet k, bCouplingTerm sys coeff k ij.1 ij.2

/-- Definitional expansion of `rhsBSum`. -/
theorem rhsBSum_def {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    (coeff : ∀ r : ℕ, Fin (n ^ r) → ℝ) (k : ℕ) :
    rhsBSum sys coeff k = ∑ ij ∈ bIndexSet k, bCouplingTerm sys coeff k ij.1 ij.2 := by rfl

/-- Total degree-`k` output sum `∑_{p, q ≥ 1, p + q = k} vecFlat[H_pᵀ H_q]`. -/
def rhsHSum {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut) (k : ℕ) : Fin (n ^ k) → ℝ :=
  ∑ pq ∈ hIndexSet k, hCouplingTerm sys k pq.1 pq.2

/-- Definitional expansion of `rhsHSum`. -/
theorem rhsHSum_def {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut) (k : ℕ) :
    rhsHSum sys k = ∑ pq ∈ hIndexSet k, hCouplingTerm sys k pq.1 pq.2 := by rfl

/-- Total degree-`k` input-coupling triple sum over `o ∈ Icc 1 (2 * sys.deg)`, `p + q = o`, and
`i, j ≥ 2` with `i + j + o = k + 2`. -/
noncomputable def rhsGSum {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    (coeff : ∀ r : ℕ, Fin (n ^ r) → ℝ) (k : ℕ) : Fin (n ^ k) → ℝ :=
  ∑ o ∈ Finset.Icc 1 (2 * sys.deg),
    ∑ pq ∈ pqIndexSet o,
      ∑ ij ∈ gIJIndexSet k o,
        gCouplingTerm sys coeff k pq.1 pq.2 ij.1 ij.2

/-- Definitional expansion of `rhsGSum`. -/
theorem rhsGSum_def {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    (coeff : ∀ r : ℕ, Fin (n ^ r) → ℝ) (k : ℕ) :
    rhsGSum sys coeff k =
      ∑ o ∈ Finset.Icc 1 (2 * sys.deg),
        ∑ pq ∈ pqIndexSet o,
          ∑ ij ∈ gIJIndexSet k o,
            gCouplingTerm sys coeff k pq.1 pq.2 ij.1 ij.2 := by rfl

/-- Explicit Kronecker right-hand side of the degree-`k` linear system for the past
$\mathcal{H}_\infty$ energy polynomial coefficient `v_k`. -/
noncomputable def pastLinearSysRHS {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ)
    (v : ∀ i : ℕ, Fin (n ^ i) → ℝ) (k : ℕ) : Fin (n ^ k) → ℝ :=
  -rhsFSum sys v k - (1 / 4 : ℝ) • rhsBSum sys v k +
    η • rhsHSum sys k - (1 / 4 : ℝ) • rhsGSum sys v k

/-- Definitional expansion of `pastLinearSysRHS`. -/
theorem pastLinearSysRHS_def {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ)
    (v : ∀ i : ℕ, Fin (n ^ i) → ℝ) (k : ℕ) :
    pastLinearSysRHS sys η v k =
      -rhsFSum sys v k - (1 / 4 : ℝ) • rhsBSum sys v k +
        η • rhsHSum sys k - (1 / 4 : ℝ) • rhsGSum sys v k := by rfl

/-- Explicit Kronecker right-hand side of the degree-`k` linear system for the future
$\mathcal{H}_\infty$ energy polynomial coefficient `w_k`. -/
noncomputable def futureLinearSysRHS {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ)
    (w : ∀ i : ℕ, Fin (n ^ i) → ℝ) (k : ℕ) : Fin (n ^ k) → ℝ :=
  -rhsFSum sys w k + (η / 4 : ℝ) • rhsBSum sys w k -
    rhsHSum sys k + (η / 4 : ℝ) • rhsGSum sys w k

/-- Definitional expansion of `futureLinearSysRHS`. -/
theorem futureLinearSysRHS_def {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ)
    (w : ∀ i : ℕ, Fin (n ^ i) → ℝ) (k : ℕ) :
    futureLinearSysRHS sys η w k =
      -rhsFSum sys w k + (η / 4 : ℝ) • rhsBSum sys w k -
        rhsHSum sys k + (η / 4 : ℝ) • rhsGSum sys w k := by rfl

/-- Left-hand-side coefficient matrix `ℒ_k(A + B Bᵀ V₂)ᵀ` for the degree-`k` past energy linear
system. -/
def pastLinearSysLHS {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    (v₂ : Fin (n ^ 2) → ℝ) (k : ℕ) : Matrix (Fin (n ^ k)) (Fin (n ^ k)) ℝ :=
  (kWayLyapunov k (sys.A + sys.B * sys.Bᵀ * quadEnergyMat v₂))ᵀ

/-- Definitional expansion of `pastLinearSysLHS`. -/
theorem pastLinearSysLHS_def {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    (v₂ : Fin (n ^ 2) → ℝ) (k : ℕ) :
    pastLinearSysLHS sys v₂ k =
      (kWayLyapunov k (sys.A + sys.B * sys.Bᵀ * quadEnergyMat v₂))ᵀ := by rfl

/-- Left-hand-side coefficient matrix `ℒ_k(A - η B Bᵀ W₂)ᵀ` for the degree-`k` future energy
linear system. -/
noncomputable def futureLinearSysLHS {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    (η : ℝ) (w₂ : Fin (n ^ 2) → ℝ) (k : ℕ) : Matrix (Fin (n ^ k)) (Fin (n ^ k)) ℝ :=
  (kWayLyapunov k (sys.A - η • (sys.B * sys.Bᵀ * quadEnergyMat w₂)))ᵀ

/-- Definitional expansion of `futureLinearSysLHS`. -/
theorem futureLinearSysLHS_def {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    (η : ℝ) (w₂ : Fin (n ^ 2) → ℝ) (k : ℕ) :
    futureLinearSysLHS sys η w₂ k =
      (kWayLyapunov k (sys.A - η • (sys.B * sys.Bᵀ * quadEnergyMat w₂)))ᵀ := by rfl

/-- Nonlinear dynamics `(deg, F, G, H)` do not enter the degree-`k` left-hand-side matrix
`pastLinearSysLHS`: any two systems sharing `(A, B)` have identical `pastLinearSysLHS`. -/
theorem pastLinearSysLHS_congr {n m pOut : ℕ}
    (sys₁ sys₂ : PolyControlAffineSystem n m pOut)
    (hA : sys₁.A = sys₂.A) (hB : sys₁.B = sys₂.B) (v₂ : Fin (n ^ 2) → ℝ) (k : ℕ) :
    pastLinearSysLHS sys₁ v₂ k = pastLinearSysLHS sys₂ v₂ k := by
  rw [pastLinearSysLHS_def, pastLinearSysLHS_def, hA, hB]

/-- Nonlinear dynamics `(deg, F, G, H)` do not enter `futureLinearSysLHS`: any two systems sharing
`(A, B)` have identical `futureLinearSysLHS`. -/
theorem futureLinearSysLHS_congr {n m pOut : ℕ}
    (sys₁ sys₂ : PolyControlAffineSystem n m pOut)
    (hA : sys₁.A = sys₂.A) (hB : sys₁.B = sys₂.B) (η : ℝ) (w₂ : Fin (n ^ 2) → ℝ) (k : ℕ) :
    futureLinearSysLHS sys₁ η w₂ k = futureLinearSysLHS sys₂ η w₂ k := by
  rw [futureLinearSysLHS_def, futureLinearSysLHS_def, hA, hB]

private lemma degreeCoeffMat_congr {n : ℕ} {v₁ v₂ : ∀ r : ℕ, Fin (n ^ r) → ℝ}
    {i : ℕ} (h : v₁ i = v₂ i) :
    degreeCoeffMat v₁ i = degreeCoeffMat v₂ i := by
  rw [degreeCoeffMat_def, degreeCoeffMat_def, h]

private lemma rhsFSum_congr {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    {v₁ v₂ : ∀ r : ℕ, Fin (n ^ r) → ℝ} {k : ℕ}
    (hv : ∀ i ∈ Finset.Icc 2 (k - 1), v₁ i = v₂ i) :
    rhsFSum sys v₁ k = rhsFSum sys v₂ k := by
  rw [rhsFSum_def, rhsFSum_def]
  refine Finset.sum_congr rfl fun ip hip ↦ ?_
  rcases mem_fIndexSet.mp hip with ⟨hi2, hp2, hsum⟩
  have hmem : ip.1 ∈ Finset.Icc 2 (k - 1) := Finset.mem_Icc.mpr ⟨hi2, by omega⟩
  rw [fCouplingTerm_def, fCouplingTerm_def, hv ip.1 hmem]

private lemma rhsBSum_congr {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    {v₁ v₂ : ∀ r : ℕ, Fin (n ^ r) → ℝ} {k : ℕ}
    (hv : ∀ i ∈ Finset.Icc 2 (k - 1), v₁ i = v₂ i) :
    rhsBSum sys v₁ k = rhsBSum sys v₂ k := by
  rw [rhsBSum_def, rhsBSum_def]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rcases mem_bIndexSet.mp hij with ⟨hi2, hj2, hsum⟩
  have hi : ij.1 ∈ Finset.Icc 2 (k - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hj : ij.2 ∈ Finset.Icc 2 (k - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [bCouplingTerm_def, bCouplingTerm_def, degreeCoeffMat_congr (hv ij.1 hi),
    degreeCoeffMat_congr (hv ij.2 hj)]

private lemma rhsGSum_congr {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    {v₁ v₂ : ∀ r : ℕ, Fin (n ^ r) → ℝ} {k : ℕ}
    (hv : ∀ i ∈ Finset.Icc 2 (k - 1), v₁ i = v₂ i) :
    rhsGSum sys v₁ k = rhsGSum sys v₂ k := by
  rw [rhsGSum_def, rhsGSum_def]
  refine Finset.sum_congr rfl fun o ho ↦ Finset.sum_congr rfl fun pq _ ↦
    Finset.sum_congr rfl fun ij hij ↦ ?_
  have ho1 : 1 ≤ o := (Finset.mem_Icc.mp ho).1
  rcases (mem_gIJIndexSet ho1).mp hij with ⟨hi2, hj2, hsum⟩
  have hi : ij.1 ∈ Finset.Icc 2 (k - 1) := Finset.mem_Icc.mpr ⟨hi2, by omega⟩
  have hj : ij.2 ∈ Finset.Icc 2 (k - 1) := Finset.mem_Icc.mpr ⟨hj2, by omega⟩
  rw [gCouplingTerm_def, gCouplingTerm_def, gCouplingMat_def, gCouplingMat_def,
    degreeCoeffMat_congr (hv ij.1 hi), degreeCoeffMat_congr (hv ij.2 hj)]

/-- **Triangular dependence of `pastLinearSysRHS`**: at every degree `k`,
`pastLinearSysRHS sys η v k` depends only on the strictly lower-order coefficients
`v 2, ..., v (k - 1)`. -/
theorem pastLinearSysRHS_congr {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut) (η : ℝ)
    {v₁ v₂ : ∀ i : ℕ, Fin (n ^ i) → ℝ} {k : ℕ}
    (hv : ∀ i ∈ Finset.Icc 2 (k - 1), v₁ i = v₂ i) :
    pastLinearSysRHS sys η v₁ k = pastLinearSysRHS sys η v₂ k := by
  rw [pastLinearSysRHS_def, pastLinearSysRHS_def, rhsFSum_congr sys hv,
    rhsBSum_congr sys hv, rhsGSum_congr sys hv]

/-- **Triangular dependence of `futureLinearSysRHS`**: at every degree `k`,
`futureLinearSysRHS sys η w k` depends only on `w 2, ..., w (k - 1)`. -/
theorem futureLinearSysRHS_congr {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut) (η : ℝ)
    {w₁ w₂ : ∀ i : ℕ, Fin (n ^ i) → ℝ} {k : ℕ}
    (hw : ∀ i ∈ Finset.Icc 2 (k - 1), w₁ i = w₂ i) :
    futureLinearSysRHS sys η w₁ k = futureLinearSysRHS sys η w₂ k := by
  rw [futureLinearSysRHS_def, futureLinearSysRHS_def, rhsFSum_congr sys hw,
    rhsBSum_congr sys hw, rhsGSum_congr sys hw]

/-- When `sys.G = 0`, the polynomial input-coupling triple sum `rhsGSum sys coeff k` vanishes for
all `k`. -/
theorem rhsGSum_eq_zero_of_G_eq_zero {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    (hG : sys.G = 0) (coeff : ∀ i : ℕ, Fin (n ^ i) → ℝ) (k : ℕ) :
    rhsGSum sys coeff k = 0 := by
  rw [rhsGSum_def]
  refine Finset.sum_eq_zero fun o ho ↦ Finset.sum_eq_zero fun pq hpq ↦
    Finset.sum_eq_zero fun ij _ ↦ ?_
  have ho1 : 1 ≤ o := (Finset.mem_Icc.mp ho).1
  have hpq_sum : pq.1 + pq.2 = o := mem_pqIndexSet.mp hpq
  have hinput_zero : ∀ r : ℕ, 1 ≤ r → sys.inputCoeff r = 0 := fun r hr ↦ by
    rw [PolyControlAffineSystem.inputCoeff_def, dite_eq_right (by omega)]
    split_ifs <;> simp [hG]
  rcases (by omega : 1 ≤ pq.1 ∨ 1 ≤ pq.2) with hp1 | hq1
  · exact gCouplingTerm_eq_zero_of_inputCoeff_left sys coeff (hinput_zero pq.1 hp1)
  · exact gCouplingTerm_eq_zero_of_inputCoeff_right sys coeff (hinput_zero pq.2 hq1)

/-- When `sys.H = 0`, the output sum `rhsHSum sys k` vanishes for every degree `k ≥ 3`. -/
theorem rhsHSum_eq_zero_of_H_eq_zero {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut)
    (hH : sys.H = 0) {k : ℕ} (hk : 3 ≤ k) :
    rhsHSum sys k = 0 := by
  rw [rhsHSum_def]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  rcases mem_hIndexSet.mp hpq with ⟨hp1, hq1, hsum⟩
  have hout_zero : ∀ r : ℕ, 2 ≤ r → sys.outputCoeff r = 0 := fun r hr ↦ by
    rw [PolyControlAffineSystem.outputCoeff_def, dite_eq_right (by omega)]
    split_ifs <;> simp [hH]
  have hqp : pq.2 + pq.1 = k := by omega
  rw [hCouplingTerm_def, dite_eq_left hqp]
  rcases (by omega : 2 ≤ pq.1 ∨ 2 ≤ pq.2) with hp2 | hq2
  · simp [hout_zero pq.1 hp2]
  · simp [hout_zero pq.2 hq2]

private lemma rhsFSum_deg_two {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (hdeg : sys.deg = 2)
    (coeff : ∀ i : ℕ, Fin (n ^ i) → ℝ) {k : ℕ} (hk : 3 ≤ k) :
    rhsFSum sys coeff k =
      reindexVec ((pow_add n (k - 2) 2).symm.trans (congr_arg (n ^ ·) (by omega)))
        ((kWayLyapunovRect (k - 1) (sys.F 2))ᵀ *ᵥ coeff (k - 1)) := by
  rw [rhsFSum_def, Finset.sum_eq_single (k - 1, 2)]
  · have hmem2 : (2 : ℕ) ∈ Finset.Icc 2 sys.deg := by simp [hdeg]
    have hsub : (k - 1) - 1 + 2 = k := by omega
    rw [fCouplingTerm_def, dite_eq_left hsub, sys.driftCoeff_of_mem_Icc hmem2]
  · intro ip hip hne
    rcases mem_fIndexSet.mp hip with ⟨hi2, hp2, hsum⟩
    have hp_gt : sys.deg < ip.2 := by
      have hp_ne : ip.2 ≠ 2 := fun hp_eq ↦ hne (Prod.ext (by omega) hp_eq)
      omega
    rw [fCouplingTerm_def, sys.driftCoeff_of_gt_deg hp_gt]
    by_cases hc : ip.1 - 1 + ip.2 = k
    · rw [dite_eq_left hc]; simp
    · rw [dite_eq_right hc]
  · intro hnot
    exact absurd (mem_fIndexSet.mpr ⟨by omega, le_rfl, by omega⟩) hnot

/-- Quadratic-drift simplification: when `sys.deg = 2`, `sys.G = 0`, and `sys.H = 0`, for every
`k ≥ 3` both `rhsGSum` and `rhsHSum` vanish and `pastLinearSysRHS sys η v k` reduces solely to the
`F 2` Lyapunov term and the `B`-coupling sum. -/
theorem pastLinearSysRHS_deg_two_drift_only {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (hdeg : sys.deg = 2)
    (hG : sys.G = 0) (hH : sys.H = 0) (η : ℝ) (v : ∀ i : ℕ, Fin (n ^ i) → ℝ)
    {k : ℕ} (hk : 3 ≤ k) :
    pastLinearSysRHS sys η v k =
      -reindexVec ((pow_add n (k - 2) 2).symm.trans (congr_arg (n ^ ·) (by omega)))
          ((kWayLyapunovRect (k - 1) (sys.F 2))ᵀ *ᵥ v (k - 1)) -
        (1 / 4 : ℝ) • rhsBSum sys v k := by
  rw [pastLinearSysRHS_def, rhsGSum_eq_zero_of_G_eq_zero sys hG v k,
    rhsHSum_eq_zero_of_H_eq_zero sys hH hk, rhsFSum_deg_two sys hdeg v hk]
  simp only [smul_zero, add_zero, sub_zero]

/-- Future-energy counterpart of `pastLinearSysRHS_deg_two_drift_only` when `sys.deg = 2`,
`sys.G = 0`, and `sys.H = 0`. -/
theorem futureLinearSysRHS_deg_two_drift_only {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (hdeg : sys.deg = 2)
    (hG : sys.G = 0) (hH : sys.H = 0) (η : ℝ) (w : ∀ i : ℕ, Fin (n ^ i) → ℝ)
    {k : ℕ} (hk : 3 ≤ k) :
    futureLinearSysRHS sys η w k =
      -reindexVec ((pow_add n (k - 2) 2).symm.trans (congr_arg (n ^ ·) (by omega)))
          ((kWayLyapunovRect (k - 1) (sys.F 2))ᵀ *ᵥ w (k - 1)) +
        (η / 4 : ℝ) • rhsBSum sys w k := by
  rw [futureLinearSysRHS_def, rhsGSum_eq_zero_of_G_eq_zero sys hG w k,
    rhsHSum_eq_zero_of_H_eq_zero sys hH hk, rhsFSum_deg_two sys hdeg w hk]
  simp only [smul_zero, sub_zero, add_zero]

end Papers.arxiv_2408_08970
