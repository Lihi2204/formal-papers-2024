module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna Kirchhoff, Frank K. Wilhelm, Felix
   Motzoi, "Correction Formulas for the Mølmer-Sørensen Gate Under Strong Driving",
   arXiv:2404.17478, https://arxiv.org/abs/2404.17478, DOI:
   https://doi.org/10.1103/PRXQuantum.6.010328. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.LinearAlgebra.Matrix.Pauli
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.Analysis.ODE.DysonSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Qubit Collective Spin Algebra, Bosonic Fock Space, and Sideband Operators (`arXiv:2404.17478`)

This module formalizes the system operators and algebraic foundations of Section II.C
(`main.tex:200–260`, `main.tex:356–365`, `main.tex:545`) of `arXiv:2404.17478`:

## Main definitions

* `pauliX`, `pauliY`, `pauliZ`: single-qubit Pauli matrices built directly from `TauCeti.pauli`.
* `spinJx`, `spinJy`, `spinJz`, `spinJPlus`, `spinJMinus`, `spinJm`, `spinJxy`: two-qubit
  collective spin operators on `Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ` (`main.tex:205, 227,
  250, 545`).
* `projPhiPlus`, `projPhiMinus`, `projPsiPlus`, `projPsiMinus`: rank-1 Bell-basis orthogonal
  projectors diagonalizing `spinJx ^ 2`, `spinJy ^ 2`, and `spinJz ^ 2`.
* `FockSpace`, `fockKet`, `fockInner`, `fockAnnih`, `fockCreate`, `fockNumber`: exact
  untruncated bosonic Fock space `ℕ →₀ ℂ` with creation, annihilation, and number operators.
* `assocLaguerre`: associated Laguerre polynomials `L_p^{(α)}(x)` (`main.tex:364`).
* `sidebandOp`: exact `m`-th sideband transition operator `A_m(η)` (`main.tex:257`, Eq. `eq:Am`).
* `sidebandCoeff`: exact `η^r` Lamb–Dicke Taylor coefficient operator `A_{m, r}` of `A_m(η)`.
* `CompositeOp`: the exact composite operator algebra
  `Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ⊗[ℂ] Module.End ℂ FockSpace`.

## Main results

* Two-qubit spin algebra identities: `spinJm_eq_ite`, `su(2)` commutators, mutual commutativity
  of `spinJx ^ 2, spinJy ^ 2, spinJz ^ 2`, `spinJx_mul_spinJy_mul_spinJx`,
  `spinJy_mul_spinJx_mul_spinJy`, `commutator_spinJx_spinJy_sq`,
  `spinJx_mul_one_sub_spinJy_sq_not_antiHermitian`, `spin_quartic_Jy_sq`, `spin_quartic_Jz_sq`,
  and exact matrix exponential `exp_neg_I_diag_spin_sq`.
* Exact bosonic canonical commutation relation `fockAnnih_mul_fockCreate_sub` (`[a, a†] = 1`),
  formal adjointness `fockInner_annih`, and exact number-state actions.
* Exact associated Laguerre matrix elements `sidebandOp_ket_eq_laguerre`, exact diagonal product
  `sidebandOp_mul_neg_ket` (`main.tex:361–364`, Eq. `eq:Z2 coeffs`), matrix-element BCH
  factorization `bch_trap_matrix_element` (`main.tex:235`, Eq. `eq:BCH trap`), sign symmetry
  `sidebandOp_neg_eta`, and exact Lamb–Dicke power series `hasSum_sidebandCoeff_matrixElem`.
-/

public section

noncomputable section

open Matrix Complex
open scoped Kronecker TensorProduct Matrix.Norms.Frobenius

namespace Papers.arxiv_2404_17478

/-! ### Two-Qubit Collective Spin Operators (`main.tex:204–228, 250–254, 545`) -/

/-- Operator algebra on the two-qubit Hilbert space `ℂ² ⊗ ℂ²`. -/
abbrev TwoQubitOp : Type := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- Single-qubit Pauli `σ_x` matrix via `TauCeti.pauli`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]

/-- Single-qubit Pauli `σ_y` matrix via `TauCeti.pauli`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]

/-- Single-qubit Pauli `σ_z` matrix via `TauCeti.pauli`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]

/-- Collective two-qubit spin operator `J_x = (1/2)(I ⊗ σ_x + σ_x ⊗ I)` (`main.tex:205`,
Eq. `eq:def J`). -/
def spinJx : TwoQubitOp :=
  ((1 : ℂ) / 2) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX + pauliX ⊗ₖ 1)

/-- Collective two-qubit spin operator `J_y = (1/2)(I ⊗ σ_y + σ_y ⊗ I)` (`main.tex:205`,
Eq. `eq:def J`). -/
def spinJy : TwoQubitOp :=
  ((1 : ℂ) / 2) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliY + pauliY ⊗ₖ 1)

/-- Collective two-qubit spin operator `J_z = (1/2)(I ⊗ σ_z + σ_z ⊗ I)` (`main.tex:205`,
Eq. `eq:def J`). -/
def spinJz : TwoQubitOp :=
  ((1 : ℂ) / 2) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ + pauliZ ⊗ₖ 1)

/-- Collective spin raising operator `J_+ = J_x + i J_y` (`main.tex:227`). -/
def spinJPlus : TwoQubitOp := spinJx + Complex.I • spinJy

/-- Collective spin lowering operator `J_- = J_x - i J_y` (`main.tex:227`). -/
def spinJMinus : TwoQubitOp := spinJx - Complex.I • spinJy

/-- Sideband-parity collective spin operator `J_m = (1/2)(J_+ + (-1)^m J_-)` (`main.tex:250`,
Eq. `eq:Jm`). -/
def spinJm (m : ℤ) : TwoQubitOp :=
  ((1 : ℂ) / 2) • (spinJPlus + (-1 : ℂ) ^ m • spinJMinus)

/-- Symmetric cross-Pauli entangling operator `J_{xy} = (1/2)(σ_x ⊗ σ_y + σ_y ⊗ σ_x)`
(`main.tex:545`). -/
def spinJxy : TwoQubitOp :=
  ((1 : ℂ) / 2) • (pauliX ⊗ₖ pauliY + pauliY ⊗ₖ pauliX)

/-- Parity characterization of `J_m`: `J_m = J_x` for even `m`, `J_m = i J_y` for odd `m`
(`main.tex:250–253`, Eq. `eq:Jm`). -/
theorem spinJm_eq_ite (m : ℤ) :
    spinJm m = if Even m then spinJx else Complex.I • spinJy := by
  unfold spinJm spinJPlus spinJMinus
  by_cases hm : Even m
  · simp only [hm, ↓reduceIte, hm.neg_one_zpow, one_smul]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  · have hodd : Odd m := Int.not_even_iff_odd.mp hm
    simp only [hm, ↓reduceIte, hodd.neg_one_zpow, neg_one_smul]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
    ring

/-- Product `J_m * J_{-m} = J_x^2` for even `m` and `-J_y^2` for odd `m`. -/
theorem spinJm_mul_neg (m : ℤ) :
    spinJm m * spinJm (-m) = if Even m then spinJx ^ 2 else -(spinJy ^ 2) := by
  rw [spinJm_eq_ite m, spinJm_eq_ite (-m)]
  by_cases hm : Even m
  · have hm' : Even (-m) := even_neg.mpr hm
    simp only [hm, hm', ↓reduceIte, sq]
  · have hm' : ¬ Even (-m) := fun h ↦ hm (even_neg.mp h)
    simp only [hm, hm', ↓reduceIte, smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, sq]

private lemma spinJx_apply (i j : Fin 2 × Fin 2) :
    spinJx i j = ((1 : ℂ) / 2) *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) i.1 j.1 * pauliX i.2 j.2 +
        pauliX i.1 j.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i.2 j.2) := by
  simp [spinJx, Matrix.kroneckerMap_apply]

private lemma spinJy_apply (i j : Fin 2 × Fin 2) :
    spinJy i j = ((1 : ℂ) / 2) *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) i.1 j.1 * pauliY i.2 j.2 +
        pauliY i.1 j.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i.2 j.2) := by
  simp [spinJy, Matrix.kroneckerMap_apply]

private lemma spinJz_apply (i j : Fin 2 × Fin 2) :
    spinJz i j = ((1 : ℂ) / 2) *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) i.1 j.1 * pauliZ i.2 j.2 +
        pauliZ i.1 j.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i.2 j.2) := by
  simp [spinJz, Matrix.kroneckerMap_apply]

private lemma spinJxy_apply (i j : Fin 2 × Fin 2) :
    spinJxy i j = ((1 : ℂ) / 2) *
      (pauliX i.1 j.1 * pauliY i.2 j.2 + pauliY i.1 j.1 * pauliX i.2 j.2) := by
  simp [spinJxy, Matrix.kroneckerMap_apply]

/-- `J_x` is Hermitian. -/
theorem isHermitian_spinJx : spinJx.IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.conjTranspose_apply, spinJx_apply, pauliX, TauCeti.pauli_apply]

/-- `J_y` is Hermitian. -/
theorem isHermitian_spinJy : spinJy.IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.conjTranspose_apply, spinJy_apply, pauliY, TauCeti.pauli_apply]

/-- `J_z` is Hermitian. -/
theorem isHermitian_spinJz : spinJz.IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.conjTranspose_apply, spinJz_apply, pauliZ, TauCeti.pauli_apply]

/-- `J_{xy}` is Hermitian. -/
theorem isHermitian_spinJxy : spinJxy.IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.conjTranspose_apply, spinJxy_apply, pauliX, pauliY, TauCeti.pauli_apply]

/-- Collective spin commutation relation `[J_x, J_y] = i J_z`. -/
theorem spinJx_mul_spinJy_sub : spinJx * spinJy - spinJy * spinJx = Complex.I • spinJz := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, spinJx_apply, spinJy_apply,
      spinJz_apply, pauliX, pauliY, pauliZ, TauCeti.pauli_apply] <;> ring

/-- Collective spin commutation relation `[J_y, J_z] = i J_x`. -/
theorem spinJy_mul_spinJz_sub : spinJy * spinJz - spinJz * spinJy = Complex.I • spinJx := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, spinJx_apply, spinJy_apply,
      spinJz_apply, pauliX, pauliY, pauliZ, TauCeti.pauli_apply] <;> ring

/-- Collective spin commutation relation `[J_z, J_x] = i J_y`. -/
theorem spinJz_mul_spinJx_sub : spinJz * spinJx - spinJx * spinJz = Complex.I • spinJy := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, spinJx_apply, spinJy_apply,
      spinJz_apply, pauliX, pauliY, pauliZ, TauCeti.pauli_apply] <;> ring_nf <;> simp <;> norm_num

/-! ### Bell-Basis Orthogonal Projectors and Spectral Decomposition (`main.tex:801–839`) -/

/-- Rank-1 projector `|Φ⁺⟩⟨Φ⁺|` onto `(|00⟩ + |11⟩)/√2`. -/
def projPhiPlus : TwoQubitOp :=
  Matrix.of fun i j ↦
    if (i = (0, 0) ∨ i = (1, 1)) ∧ (j = (0, 0) ∨ j = (1, 1)) then (1 : ℂ) / 2 else 0

/-- Rank-1 projector `|Φ⁻⟩⟨Φ⁻|` onto `(|00⟩ - |11⟩)/√2`. -/
def projPhiMinus : TwoQubitOp :=
  Matrix.of fun i j ↦
    if i = (0, 0) ∧ j = (0, 0) then (1 : ℂ) / 2
    else if i = (1, 1) ∧ j = (1, 1) then (1 : ℂ) / 2
    else if (i = (0, 0) ∧ j = (1, 1)) ∨ (i = (1, 1) ∧ j = (0, 0)) then -((1 : ℂ) / 2)
    else 0

/-- Rank-1 projector `|Ψ⁺⟩⟨Ψ⁺|` onto `(|01⟩ + |10⟩)/√2`. -/
def projPsiPlus : TwoQubitOp :=
  Matrix.of fun i j ↦
    if (i = (0, 1) ∨ i = (1, 0)) ∧ (j = (0, 1) ∨ j = (1, 0)) then (1 : ℂ) / 2 else 0

/-- Rank-1 projector `|Ψ⁻⟩⟨Ψ⁻|` onto `(|01⟩ - |10⟩)/√2`. -/
def projPsiMinus : TwoQubitOp :=
  Matrix.of fun i j ↦
    if i = (0, 1) ∧ j = (0, 1) then (1 : ℂ) / 2
    else if i = (1, 0) ∧ j = (1, 0) then (1 : ℂ) / 2
    else if (i = (0, 1) ∧ j = (1, 0)) ∨ (i = (1, 0) ∧ j = (0, 1)) then -((1 : ℂ) / 2)
    else 0

theorem projPhiPlus_apply (i j : Fin 2 × Fin 2) :
    projPhiPlus i j =
      if (i = (0, 0) ∨ i = (1, 1)) ∧ (j = (0, 0) ∨ j = (1, 1)) then (1 : ℂ) / 2 else 0 := by rfl

theorem projPhiMinus_apply (i j : Fin 2 × Fin 2) :
    projPhiMinus i j =
      if i = (0, 0) ∧ j = (0, 0) then (1 : ℂ) / 2
      else if i = (1, 1) ∧ j = (1, 1) then (1 : ℂ) / 2
      else if (i = (0, 0) ∧ j = (1, 1)) ∨ (i = (1, 1) ∧ j = (0, 0)) then -((1 : ℂ) / 2)
      else 0 := by rfl

theorem projPsiPlus_apply (i j : Fin 2 × Fin 2) :
    projPsiPlus i j =
      if (i = (0, 1) ∨ i = (1, 0)) ∧ (j = (0, 1) ∨ j = (1, 0)) then (1 : ℂ) / 2 else 0 := by rfl

theorem projPsiMinus_apply (i j : Fin 2 × Fin 2) :
    projPsiMinus i j =
      if i = (0, 1) ∧ j = (0, 1) then (1 : ℂ) / 2
      else if i = (1, 0) ∧ j = (1, 0) then (1 : ℂ) / 2
      else if (i = (0, 1) ∧ j = (1, 0)) ∨ (i = (1, 0) ∧ j = (0, 1)) then -((1 : ℂ) / 2)
      else 0 := by rfl

/-- Completeness of the four Bell-basis projectors. -/
theorem bell_projectors_sum_eq_one :
    projPhiPlus + projPhiMinus + projPsiPlus + projPsiMinus = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [projPhiPlus, projPhiMinus, projPsiPlus, projPsiMinus] <;> norm_num

/-- Orthogonality and idempotency of the four Bell-basis projectors. -/
theorem bell_projectors_mul :
    (projPhiPlus * projPhiPlus = projPhiPlus ∧ projPhiMinus * projPhiMinus = projPhiMinus ∧
     projPsiPlus * projPsiPlus = projPsiPlus ∧ projPsiMinus * projPsiMinus = projPsiMinus) ∧
    (projPhiPlus * projPhiMinus = 0 ∧ projPhiPlus * projPsiPlus = 0 ∧
     projPhiPlus * projPsiMinus = 0 ∧ projPhiMinus * projPhiPlus = 0 ∧
     projPhiMinus * projPsiPlus = 0 ∧ projPhiMinus * projPsiMinus = 0 ∧
     projPsiPlus * projPhiPlus = 0 ∧ projPsiPlus * projPhiMinus = 0 ∧
     projPsiPlus * projPsiMinus = 0 ∧ projPsiMinus * projPhiPlus = 0 ∧
     projPsiMinus * projPhiMinus = 0 ∧ projPsiMinus * projPsiPlus = 0) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    (ext ⟨a, b⟩ ⟨c, d⟩
     fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
       simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
         projPhiPlus, projPhiMinus, projPsiPlus, projPsiMinus] <;> norm_num)

/-- Spectral decomposition of `J_x^2` in the Bell basis. -/
theorem spinJx_sq_eq_bell_projectors : spinJx ^ 2 = projPhiPlus + projPsiPlus := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [sq, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, spinJx_apply,
      pauliX, TauCeti.pauli_apply, projPhiPlus, projPsiPlus] <;> norm_num

/-- Spectral decomposition of `J_y^2` in the Bell basis. -/
theorem spinJy_sq_eq_bell_projectors : spinJy ^ 2 = projPhiMinus + projPsiPlus := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [sq, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, spinJy_apply,
      pauliY, TauCeti.pauli_apply, projPhiMinus, projPsiPlus] <;> ring_nf <;> simp <;> norm_num

/-- Spectral decomposition of `J_z^2` in the Bell basis. -/
theorem spinJz_sq_eq_bell_projectors : spinJz ^ 2 = projPhiPlus + projPhiMinus := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [sq, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, spinJz_apply,
      pauliZ, TauCeti.pauli_apply, projPhiPlus, projPhiMinus] <;> norm_num

/-- `J_x^2` and `J_y^2` commute on the two-qubit Hilbert space. -/
theorem commute_spinJx_sq_spinJy_sq : Commute (spinJx ^ 2) (spinJy ^ 2) := by
  change spinJx ^ 2 * spinJy ^ 2 = spinJy ^ 2 * spinJx ^ 2
  obtain ⟨⟨_, _, h33, _⟩, ⟨h12, h13, _, h21, h23, _, h31, h32, _, _, _, _⟩⟩ := bell_projectors_mul
  rw [spinJx_sq_eq_bell_projectors, spinJy_sq_eq_bell_projectors]
  simp only [add_mul, mul_add, h12, h13, h21, h23, h31, h32, h33, zero_add, add_zero]

/-- `J_y^2` and `J_z^2` commute on the two-qubit Hilbert space. -/
theorem commute_spinJy_sq_spinJz_sq : Commute (spinJy ^ 2) (spinJz ^ 2) := by
  change spinJy ^ 2 * spinJz ^ 2 = spinJz ^ 2 * spinJy ^ 2
  obtain ⟨⟨_, h22, _, _⟩, ⟨h12, h13, _, h21, h23, _, h31, h32, _, _, _, _⟩⟩ := bell_projectors_mul
  rw [spinJy_sq_eq_bell_projectors, spinJz_sq_eq_bell_projectors]
  simp only [add_mul, mul_add, h12, h13, h21, h22, h23, h31, h32, zero_add, add_zero]

/-- `J_z^2` and `J_x^2` commute on the two-qubit Hilbert space. -/
theorem commute_spinJz_sq_spinJx_sq : Commute (spinJz ^ 2) (spinJx ^ 2) := by
  change spinJz ^ 2 * spinJx ^ 2 = spinJx ^ 2 * spinJz ^ 2
  obtain ⟨⟨h11, _, _, _⟩, ⟨h12, h13, _, h21, h23, _, h31, h32, _, _, _, _⟩⟩ := bell_projectors_mul
  rw [spinJz_sq_eq_bell_projectors, spinJx_sq_eq_bell_projectors]
  simp only [add_mul, mul_add, h11, h12, h13, h21, h23, h31, h32, add_zero]

/-- Cubic identity `J_x^3 = J_x` on two qubits. -/
theorem spinJx_pow_three : spinJx ^ 3 = spinJx := by
  rw [pow_succ, spinJx_sq_eq_bell_projectors]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, spinJx_apply,
      pauliX, TauCeti.pauli_apply, projPhiPlus, projPsiPlus] <;> norm_num

/-- Cubic identity `J_y^3 = J_y` on two qubits. -/
theorem spinJy_pow_three : spinJy ^ 3 = spinJy := by
  rw [pow_succ, spinJy_sq_eq_bell_projectors]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, spinJy_apply,
      pauliY, TauCeti.pauli_apply, projPhiMinus, projPsiPlus] <;> ring

/-- Alternating cubic vanishing `J_x J_y J_x = 0` on two qubits. -/
theorem spinJx_mul_spinJy_mul_spinJx : spinJx * spinJy * spinJx = 0 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, spinJx_apply, spinJy_apply,
      pauliX, pauliY, TauCeti.pauli_apply] <;> ring

/-- Alternating cubic vanishing `J_y J_x J_y = 0` on two qubits. -/
theorem spinJy_mul_spinJx_mul_spinJy : spinJy * spinJx * spinJy = 0 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, spinJx_apply, spinJy_apply,
      pauliX, pauliY, TauCeti.pauli_apply]

/-- Anticommutator `J_x J_y + J_y J_x = J_{xy}` (`main.tex:545`). -/
theorem spinJx_mul_spinJy_add : spinJx * spinJy + spinJy * spinJx = spinJxy := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, spinJx_apply, spinJy_apply,
      spinJxy_apply, pauliX, pauliY, TauCeti.pauli_apply] <;> ring

/-- Anticommutator `J_x J_y^2 + J_y^2 J_x = J_x` on two qubits. -/
theorem spinJx_mul_spinJy_sq_add : spinJx * spinJy ^ 2 + spinJy ^ 2 * spinJx = spinJx := by
  rw [spinJy_sq_eq_bell_projectors]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, spinJx_apply,
      pauliX, TauCeti.pauli_apply, projPhiMinus, projPsiPlus] <;> norm_num

/-- Anticommutator `J_y J_x^2 + J_x^2 J_y = J_y` on two qubits. -/
theorem spinJy_mul_spinJx_sq_add : spinJy * spinJx ^ 2 + spinJx ^ 2 * spinJy = spinJy := by
  rw [spinJx_sq_eq_bell_projectors]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, spinJy_apply,
      pauliY, TauCeti.pauli_apply, projPhiPlus, projPsiPlus] <;> ring

/-- Identity relating the commutator `[J_x, J_y^2]` appearing in `Z_3^{(m=2)}` to
`-J_x (1 - 2 J_y^2)` (repairing the missing factor of `2` in `main.tex:424, 529`). -/
theorem commutator_spinJx_spinJy_sq :
    spinJx * spinJy ^ 2 - spinJy ^ 2 * spinJx = -(spinJx * (1 - (2 : ℂ) • spinJy ^ 2)) := by
  have h := spinJx_mul_spinJy_sq_add
  calc
    spinJx * spinJy ^ 2 - spinJy ^ 2 * spinJx
      = (2 : ℂ) • (spinJx * spinJy ^ 2) - (spinJx * spinJy ^ 2 + spinJy ^ 2 * spinJx) := by
          rw [two_smul]; abel
    _ = (2 : ℂ) • (spinJx * spinJy ^ 2) - spinJx := by rw [h]
    _ = -(spinJx * (1 - (2 : ℂ) • spinJy ^ 2)) := by
          rw [mul_sub, mul_one, mul_smul_comm]; abel

/-- The repaired qubit factor `[J_x, J_y^2]` is anti-Hermitian, so `[J_x, J_y^2] ⊗ (a^2 - (a†)^2)`
is Hermitian. -/
theorem commutator_spinJx_spinJy_sq_conjTranspose :
    (spinJx * spinJy ^ 2 - spinJy ^ 2 * spinJx)ᴴ =
      -(spinJx * spinJy ^ 2 - spinJy ^ 2 * spinJx) := by
  have hx := isHermitian_spinJx.eq
  have hy2 : (spinJy ^ 2)ᴴ = spinJy ^ 2 := by
    rw [sq, Matrix.conjTranspose_mul, isHermitian_spinJy.eq]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hx, hy2,
    neg_sub]

/-- Counterexample witness for `main.tex:424, 529`: the printed qubit factor `J_x (1 - J_y^2)` is
not anti-Hermitian (so multiplying by the anti-Hermitian operator `a^2 - (a†)^2` produces a
non-Hermitian operator that cannot equal a Hermitian Magnus term `Z_3^{(m=2)}`). -/
theorem spinJx_mul_one_sub_spinJy_sq_not_antiHermitian :
    (spinJx * (1 - spinJy ^ 2))ᴴ ≠ -(spinJx * (1 - spinJy ^ 2)) := by
  intro h
  have h01 := congrFun (congrFun h (0, 0)) (0, 1)
  rw [spinJy_sq_eq_bell_projectors] at h01
  simp [Matrix.conjTranspose_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    spinJx_apply, pauliX, TauCeti.pauli_apply, projPhiMinus, projPsiPlus] at h01
  norm_num at h01

/-- Quartic two-qubit spin identity yielding the `J_y^2` coefficient in `Z_4^{(m=1)}`
(Table I row 8, `main.tex:441–442`). -/
theorem spin_quartic_Jy_sq :
    spinJx ^ 2 * spinJy ^ 2 + spinJy ^ 2 * spinJx ^ 2 + (2 : ℂ) • (spinJy * spinJx ^ 2 * spinJy) =
      (2 : ℂ) • spinJy ^ 2 := by
  have h := spinJy_mul_spinJx_sq_add
  calc
    spinJx ^ 2 * spinJy ^ 2 + spinJy ^ 2 * spinJx ^ 2 +
        (2 : ℂ) • (spinJy * spinJx ^ 2 * spinJy)
      = (spinJx ^ 2 * spinJy + spinJy * spinJx ^ 2) * spinJy +
          spinJy * (spinJy * spinJx ^ 2 + spinJx ^ 2 * spinJy) := by
        rw [two_smul, sq spinJy]; noncomm_ring
    _ = spinJy * spinJy + spinJy * spinJy := by rw [add_comm (spinJx ^ 2 * spinJy), h]
    _ = (2 : ℂ) • spinJy ^ 2 := by rw [← sq, two_smul]

/-- Quartic two-qubit spin identity yielding the `J_z^2` coefficient in `Z_4^{(m=1)}`
(Table I row 7, `main.tex:435–436`). -/
theorem spin_quartic_Jz_sq :
    spinJx * spinJy ^ 2 * spinJx + spinJy * spinJx ^ 2 * spinJy = spinJz ^ 2 := by
  have hcomm := spinJx_mul_spinJy_sub
  have hsq : (spinJx * spinJy - spinJy * spinJx) ^ 2 = -(spinJz ^ 2) := by
    rw [hcomm, sq, smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, sq]
  have h1 := spinJx_mul_spinJy_mul_spinJx
  have h2 := spinJy_mul_spinJx_mul_spinJy
  have hexp : (spinJx * spinJy - spinJy * spinJx) ^ 2 =
      -(spinJx * spinJy ^ 2 * spinJx + spinJy * spinJx ^ 2 * spinJy) := by
    have ha : (spinJx * spinJy) * (spinJx * spinJy) = 0 := by
      rw [← mul_assoc, h1, zero_mul]
    have hb : (spinJy * spinJx) * (spinJy * spinJx) = 0 := by
      rw [← mul_assoc, h2, zero_mul]
    calc
      (spinJx * spinJy - spinJy * spinJx) ^ 2
        = (spinJx * spinJy) * (spinJx * spinJy) - spinJx * spinJy ^ 2 * spinJx -
            spinJy * spinJx ^ 2 * spinJy + (spinJy * spinJx) * (spinJy * spinJx) := by
          rw [sq, sq spinJy, sq spinJx]; noncomm_ring
      _ = -(spinJx * spinJy ^ 2 * spinJx + spinJy * spinJx ^ 2 * spinJy) := by
          rw [ha, hb]; abel
  rw [hexp] at hsq
  exact neg_injective hsq

/-- Exact matrix exponential of any Bell-diagonal two-qubit operator via ODE uniqueness
(`TauCeti.eq_dysonSeriesLeft_mul`). -/
theorem exp_bell_diagonal (α β γ δ : ℂ) :
    NormedSpace.exp
        (α • projPhiPlus + β • projPhiMinus + γ • projPsiPlus + δ • projPsiMinus) =
      Complex.exp α • projPhiPlus + Complex.exp β • projPhiMinus +
        Complex.exp γ • projPsiPlus + Complex.exp δ • projPsiMinus := by
  let A : TwoQubitOp :=
    α • projPhiPlus + β • projPhiMinus + γ • projPsiPlus + δ • projPsiMinus
  let f : ℝ → TwoQubitOp := fun t ↦
    Complex.exp ((t : ℂ) * α) • projPhiPlus + Complex.exp ((t : ℂ) * β) • projPhiMinus +
      Complex.exp ((t : ℂ) * γ) • projPsiPlus + Complex.exp ((t : ℂ) * δ) • projPsiMinus
  have hterm : ∀ (c : ℂ) (P : TwoQubitOp) (t : ℝ),
      HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) * c) • P)
        ((c * Complex.exp ((t : ℂ) * c)) • P) t := by
    intro c P t
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * c) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const c
    have h2 : HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) * c))
        (Complex.exp ((t : ℂ) * c) * c) t := h1.cexp
    have hL : ContinuousLinearMap.toSpanSingleton ℂ P ∘
        (fun u : ℝ ↦ Complex.exp ((u : ℂ) * c)) =
        fun u : ℝ ↦ Complex.exp ((u : ℂ) * c) • P := rfl
    have h3 : HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) * c) • P)
        ((Complex.exp ((t : ℂ) * c) * c) • P) t :=
      ((ContinuousLinearMap.toSpanSingleton ℂ P).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h2
    exact h3.congr_deriv (by rw [mul_comm])
  have hdf : ∀ t : ℝ, HasDerivAt f (A * f t) t := by
    intro t
    have h1 := (((hterm α projPhiPlus t).add (hterm β projPhiMinus t)).add
      (hterm γ projPsiPlus t)).add (hterm δ projPsiMinus t)
    refine h1.congr_deriv ?_
    obtain ⟨⟨h11, h22, h33, h44⟩,
      ⟨h12, h13, h14, h21, h23, h24, h31, h32, h34, h41, h42, h43⟩⟩ := bell_projectors_mul
    simp only [A, f, add_mul, mul_add, smul_mul_smul_comm, h11, h22, h33, h44,
      h12, h13, h14, h21, h23, h24, h31, h32, h34, h41, h42, h43, smul_zero, add_zero, zero_add]
  have heq := TauCeti.eq_dysonSeriesLeft_mul (B := TwoQubitOp) continuous_const hdf 1
  rw [TauCeti.dysonSeriesLeft_const] at heq
  have hf0 : f 0 = 1 := by
    simp only [f, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    exact bell_projectors_sum_eq_one
  rw [hf0, mul_one, one_smul] at heq
  simp only [f, A, Complex.ofReal_one, one_mul] at heq
  exact heq.symm

/-- Exact matrix exponential of the diagonal effective Hamiltonian generator
`-i (d_x J_x^2 + d_y J_y^2 + d_z J_z^2)` (`main.tex:801`, Eq. `eq:eff Hamiltonian diag`). -/
theorem exp_neg_I_diag_spin_sq (dx dy dz : ℝ) :
    NormedSpace.exp
        (-Complex.I • ((dx : ℂ) • spinJx ^ 2 + (dy : ℂ) • spinJy ^ 2 + (dz : ℂ) • spinJz ^ 2)) =
      Complex.exp (-Complex.I * ((dx : ℂ) + (dz : ℂ))) • projPhiPlus +
        Complex.exp (-Complex.I * ((dy : ℂ) + (dz : ℂ))) • projPhiMinus +
        Complex.exp (-Complex.I * ((dx : ℂ) + (dy : ℂ))) • projPsiPlus +
        projPsiMinus := by
  have hgen :
      -Complex.I • ((dx : ℂ) • spinJx ^ 2 + (dy : ℂ) • spinJy ^ 2 + (dz : ℂ) • spinJz ^ 2) =
        (-Complex.I * ((dx : ℂ) + (dz : ℂ))) • projPhiPlus +
          (-Complex.I * ((dy : ℂ) + (dz : ℂ))) • projPhiMinus +
          (-Complex.I * ((dx : ℂ) + (dy : ℂ))) • projPsiPlus +
          (0 : ℂ) • projPsiMinus := by
    rw [spinJx_sq_eq_bell_projectors, spinJy_sq_eq_bell_projectors, spinJz_sq_eq_bell_projectors]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, zero_mul, add_zero]
    ring
  rw [hgen, exp_bell_diagonal, Complex.exp_zero, one_smul]

/-! ### Exact Infinite-Dimensional Bosonic Fock Space (`ℕ →₀ ℂ`) -/

/-- Exact untruncated bosonic Fock space of finite linear combinations of number states `|n⟩`. -/
abbrev FockSpace : Type := ℕ →₀ ℂ

/-- The `n`-th Fock number state `|n⟩`. -/
def fockKet (n : ℕ) : FockSpace := Finsupp.single n 1

theorem fockKet_apply (n m : ℕ) : fockKet n m = if n = m then 1 else 0 := by
  simp [fockKet, Finsupp.single_apply]

theorem lsum_fockKet {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : ℕ → ℂ →ₗ[ℂ] M) (n : ℕ) :
    Finsupp.lsum ℂ f (fockKet n) = f n 1 := by
  simp [fockKet]

/-- Standard sesquilinear inner product `⟨ψ | φ⟩ = ∑_n conj(ψ n) * φ n` on `FockSpace`. -/
def fockInner (ψ φ : FockSpace) : ℂ := ψ.sum fun n c ↦ star c * φ n

@[simp]
theorem fockInner_ket (p n : ℕ) :
    fockInner (fockKet p) (fockKet n) = if p = n then 1 else 0 := by
  simp [fockInner, fockKet, Finsupp.single_apply, eq_comm]

theorem fockInner_ket_apply (p : ℕ) (φ : FockSpace) :
    fockInner (fockKet p) φ = φ p := by
  simp [fockInner, fockKet]

/-- Bosonic annihilation operator `a` acting by `a |0⟩ = 0`, `a |n+1⟩ = √(n+1) |n⟩`. -/
def fockAnnih : Module.End ℂ FockSpace :=
  Finsupp.lsum ℂ fun n ↦
    match n with
    | 0 => 0
    | k + 1 => LinearMap.toSpanSingleton ℂ FockSpace ((Real.sqrt (k + 1) : ℂ) • fockKet k)

/-- Bosonic creation operator `a†` acting by `a† |n⟩ = √(n+1) |n+1⟩`. -/
def fockCreate : Module.End ℂ FockSpace :=
  Finsupp.lsum ℂ fun n ↦
    LinearMap.toSpanSingleton ℂ FockSpace ((Real.sqrt (n + 1) : ℂ) • fockKet (n + 1))

/-- Bosonic number operator `N = a† a`. -/
def fockNumber : Module.End ℂ FockSpace := fockCreate * fockAnnih

@[simp]
theorem fockAnnih_ket_zero : fockAnnih (fockKet 0) = 0 := by
  simp [fockAnnih, fockKet]

@[simp]
theorem fockAnnih_ket_succ (n : ℕ) :
    fockAnnih (fockKet (n + 1)) = (Real.sqrt (n + 1) : ℂ) • fockKet n := by
  simp [fockAnnih, fockKet]

@[simp]
theorem fockCreate_ket (n : ℕ) :
    fockCreate (fockKet n) = (Real.sqrt (n + 1) : ℂ) • fockKet (n + 1) := by
  simp [fockCreate, fockKet]

/-- Action of the number operator on Fock states: `a† a |n⟩ = n |n⟩`. -/
@[simp]
theorem fockNumber_ket (n : ℕ) : fockNumber (fockKet n) = (n : ℂ) • fockKet n := by
  cases n with
  | zero => simp [fockNumber]
  | succ k =>
    simp only [fockNumber, mul_apply_eq_comp, fockAnnih_ket_succ, map_smul, fockCreate_ket,
      smul_smul, ← Complex.ofReal_mul]
    have hsq : Real.sqrt (k + 1) * Real.sqrt (k + 1) = (k + 1 : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    rw [hsq]
    push_cast
    rfl

/-- Helper extensionality on `Module.End ℂ FockSpace`: two linear operators agree iff they agree
on every number state `|n⟩`. -/
theorem fockEnd_ext {A B : Module.End ℂ FockSpace} (h : ∀ n : ℕ, A (fockKet n) = B (fockKet n)) :
    A = B := by
  apply Finsupp.lhom_ext'
  intro n
  apply LinearMap.ext_ring
  simpa [fockKet] using h n

/-- Exact bosonic canonical commutation relation `[a, a†] = 1` on `FockSpace`. -/
theorem fockAnnih_mul_fockCreate_sub : fockAnnih * fockCreate - fockCreate * fockAnnih = 1 := by
  apply fockEnd_ext
  intro n
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self, fockCreate_ket,
    map_smul, fockAnnih_ket_succ, smul_smul, ← Complex.ofReal_mul]
  have h1 : Real.sqrt (n + 1) * Real.sqrt (n + 1) = (n + 1 : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  rw [h1]
  have h2 : fockCreate (fockAnnih (fockKet n)) = (n : ℂ) • fockKet n := fockNumber_ket n
  rw [h2, ← sub_smul]
  push_cast
  simp

/-- Formal adjointness `⟨ψ | a φ⟩ = ⟨a† ψ | φ⟩` on `FockSpace`. -/
theorem fockInner_annih (ψ φ : FockSpace) :
    fockInner ψ (fockAnnih φ) = fockInner (fockCreate ψ) φ := by
  have hzeroR : ∀ x : FockSpace, fockInner x 0 = 0 := fun x ↦ by
    simp [fockInner, Finsupp.sum]
  induction ψ using Finsupp.induction_linear with
  | zero => simp [fockInner]
  | add x y hx hy =>
    have hadd : ∀ a b c : FockSpace, fockInner (a + b) c = fockInner a c + fockInner b c := by
      intro a b c
      simp only [fockInner]
      rw [Finsupp.sum_add_index']
      · intro n; simp
      · intro n u v; simp [add_mul]
    rw [hadd, map_add, hadd, hx, hy]
  | single p c =>
    induction φ using Finsupp.induction_linear with
    | zero =>
      rw [map_zero, hzeroR, hzeroR]
    | add u v hu hv =>
      have haddR : ∀ a b c : FockSpace, fockInner a (b + c) = fockInner a b + fockInner a c := by
        intro a b c
        simp only [fockInner, Finsupp.add_apply, mul_add]
        rw [Finsupp.sum_add]
      rw [map_add, haddR, haddR, hu, hv]
    | single n d =>
      have hsc : Finsupp.single p c = c • fockKet p := by simp [fockKet]
      have hsd : Finsupp.single n d = d • fockKet n := by simp [fockKet]
      rw [hsc, hsd, map_smul, map_smul]
      have hl : ∀ (z : ℂ) (x y : FockSpace), fockInner (z • x) y = star z * fockInner x y := by
        intro z x y
        simp only [fockInner]
        rw [Finsupp.sum_smul_index' (by intro _; simp), Finsupp.mul_sum]
        refine Finsupp.sum_congr fun k _ ↦ ?_
        simp [mul_assoc]
      have hr : ∀ (z : ℂ) (x y : FockSpace), fockInner x (z • y) = z * fockInner x y := by
        intro z x y
        simp only [fockInner, Finsupp.smul_apply, smul_eq_mul, Finsupp.mul_sum]
        refine Finsupp.sum_congr fun k _ ↦ ?_
        ring
      rw [hl, hr, hl, hr]
      congr 2
      cases n with
      | zero =>
        rw [fockAnnih_ket_zero, hzeroR, fockCreate_ket, hl, fockInner_ket]
        simp
      | succ k =>
        rw [fockAnnih_ket_succ, fockCreate_ket, hr, hl, fockInner_ket, fockInner_ket]
        simp only [Complex.star_def, Complex.conj_ofReal]
        by_cases hpk : p = k
        · subst hpk; simp
        · simp [hpk]

/-- Exact action of `a^k` on a number state `|n⟩`. -/
theorem fockAnnih_pow_ket (k n : ℕ) :
    (fockAnnih ^ k) (fockKet n) =
      if n < k then 0
      else (Real.sqrt ((n.factorial : ℝ) / ((n - k).factorial : ℝ)) : ℂ) • fockKet (n - k) := by
  induction k generalizing n with
  | zero =>
    simp [Nat.factorial_ne_zero]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    split_ifs with h1 h2 h3
    · simp
    · omega
    · have hnk : n - k = 0 := by omega
      rw [hnk, map_smul, fockAnnih_ket_zero, smul_zero]
    · have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub, map_smul, fockAnnih_ket_succ, smul_smul, ← Complex.ofReal_mul]
      congr 2
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      have hfac : (((n - (k + 1)) + 1).factorial : ℝ) =
          (((n - (k + 1)) + 1 : ℕ) : ℝ) * ((n - (k + 1)).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (n - (k + 1))
      rw [hfac]
      have hne : ((n - (k + 1) : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hne]

/-- Exact action of `(a†)^k` on a number state `|n⟩`. -/
theorem fockCreate_pow_ket (k n : ℕ) :
    (fockCreate ^ k) (fockKet n) =
      (Real.sqrt (((n + k).factorial : ℝ) / (n.factorial : ℝ)) : ℂ) • fockKet (n + k) := by
  induction k generalizing n with
  | zero =>
    simp [Nat.factorial_ne_zero]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, fockCreate_ket, smul_smul,
      ← Complex.ofReal_mul]
    have hadd : n + k + 1 = n + (k + 1) := by omega
    rw [hadd]
    congr 2
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    have hfac : ((n + (k + 1)).factorial : ℝ) =
        ((n + k + 1 : ℕ) : ℝ) * ((n + k).factorial : ℝ) := by
      rw [← hadd]
      exact_mod_cast Nat.factorial_succ (n + k)
    rw [hfac]
    have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast
    field_simp [hne]

/-! ### Associated Laguerre Polynomials and Sideband Operators `A_m` (`main.tex:257, 361–364`) -/

/-- Associated Laguerre polynomial `L_p^{(α)}(x) = ∑_{j=0}^p (-1)^j C(p+α, p-j) x^j / j!`
(`main.tex:364`). -/
def assocLaguerre (p α : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (p + 1),
    (-1 : ℝ) ^ j * (Nat.choose (p + α) (p - j) : ℝ) * x ^ j / (j.factorial : ℝ)

@[simp]
theorem assocLaguerre_zero (α : ℕ) (x : ℝ) : assocLaguerre 0 α x = 1 := by
  simp [assocLaguerre]

/-- The `m`-th sideband transition operator `A_m(η)` (`main.tex:257`, Eq. `eq:Am`), acting on
each Fock state `|n⟩` via the exact terminating normal-ordered series. -/
def sidebandOp (m : ℤ) (η : ℝ) : Module.End ℂ FockSpace :=
  Finsupp.lsum ℂ fun n ↦
    LinearMap.toSpanSingleton ℂ FockSpace <|
      ∑ k ∈ Finset.Icc (Int.toNat (-m)) n,
        ((Real.exp (-(η ^ 2) / 2) : ℂ) *
          ((Complex.I * (η : ℂ)) ^ (2 * (k : ℤ) + m).toNat /
            ((((k : ℤ) + m).toNat.factorial * k.factorial : ℕ) : ℂ))) •
          (fockCreate ^ ((k : ℤ) + m).toNat * fockAnnih ^ k) (fockKet n)

/-- Action of `A_m(η)` on a Fock state `|n⟩`. -/
theorem sidebandOp_ket (m : ℤ) (η : ℝ) (n : ℕ) :
    sidebandOp m η (fockKet n) =
      ∑ k ∈ Finset.Icc (Int.toNat (-m)) n,
        ((Real.exp (-(η ^ 2) / 2) : ℂ) *
          ((Complex.I * (η : ℂ)) ^ (2 * (k : ℤ) + m).toNat /
            ((((k : ℤ) + m).toNat.factorial * k.factorial : ℕ) : ℂ))) •
          (fockCreate ^ ((k : ℤ) + m).toNat * fockAnnih ^ k) (fockKet n) := by
  simp [sidebandOp, fockKet]

private lemma finsupp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → FockSpace) (p : ℕ) :
    (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p :=
  map_sum (Finsupp.applyAddHom p) f s

/-- The infinite normal-ordered series of Eq. `eq:Am` (`main.tex:257`) converges (finitely) on
every Fock matrix element `⟨p | A_m(η) | n⟩`. -/
theorem hasSum_sidebandOp_matrixElem (m : ℤ) (η : ℝ) (p n : ℕ) :
    HasSum
      (fun k : ℕ ↦
        if Int.toNat (-m) ≤ k then
          (Real.exp (-(η ^ 2) / 2) : ℂ) *
            ((Complex.I * (η : ℂ)) ^ (2 * (k : ℤ) + m).toNat /
              ((((k : ℤ) + m).toNat.factorial * k.factorial : ℕ) : ℂ)) *
            fockInner (fockKet p) ((fockCreate ^ ((k : ℤ) + m).toNat * fockAnnih ^ k) (fockKet n))
        else 0)
      (fockInner (fockKet p) (sidebandOp m η (fockKet n))) := by
  have hfin : ∀ k : ℕ, k ∉ Finset.Icc (Int.toNat (-m)) n →
      (if Int.toNat (-m) ≤ k then
          (Real.exp (-(η ^ 2) / 2) : ℂ) *
            ((Complex.I * (η : ℂ)) ^ (2 * (k : ℤ) + m).toNat /
              ((((k : ℤ) + m).toNat.factorial * k.factorial : ℕ) : ℂ)) *
            fockInner (fockKet p) ((fockCreate ^ ((k : ℤ) + m).toNat * fockAnnih ^ k) (fockKet n))
        else 0) = 0 := by
    intro k hk
    rw [Finset.mem_Icc, not_and_or] at hk
    rcases hk with hlt | hgt
    · simp only [hlt, ↓reduceIte]
    · push Not at hgt
      split_ifs
      · simp only [mul_apply_eq_comp, fockAnnih_pow_ket, hgt, ↓reduceIte, map_zero,
          fockInner_ket_apply, Finsupp.zero_apply, mul_zero]
      · rfl
  have hsum :
      ∑ k ∈ Finset.Icc (Int.toNat (-m)) n,
        (if Int.toNat (-m) ≤ k then
          (Real.exp (-(η ^ 2) / 2) : ℂ) *
            ((Complex.I * (η : ℂ)) ^ (2 * (k : ℤ) + m).toNat /
              ((((k : ℤ) + m).toNat.factorial * k.factorial : ℕ) : ℂ)) *
            fockInner (fockKet p) ((fockCreate ^ ((k : ℤ) + m).toNat * fockAnnih ^ k) (fockKet n))
        else 0) =
      fockInner (fockKet p) (sidebandOp m η (fockKet n)) := by
    rw [sidebandOp_ket, fockInner_ket_apply, finsupp_sum_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [(Finset.mem_Icc.mp hk).1, ↓reduceIte, Finsupp.smul_apply, smul_eq_mul,
      fockInner_ket_apply]
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero hfin

/-- Parity sign symmetry `A_m(-η) = (-1)^m A_m(η)` (`main.tex:246–257`), which turns
`J_+ e^{ikq} + J_- e^{-ikq}` into `2 ∑_m e^{i m ν t} J_m A_m`. -/
theorem sidebandOp_neg_eta (m : ℤ) (η : ℝ) :
    sidebandOp m (-η) = (-1 : ℂ) ^ m • sidebandOp m η := by
  apply fockEnd_ext
  intro n
  rw [LinearMap.smul_apply, sidebandOp_ket, sidebandOp_ket, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hge : Int.toNat (-m) ≤ k := (Finset.mem_Icc.mp hk).1
  have h2km_nonneg : 0 ≤ 2 * (k : ℤ) + m := by omega
  have hpow : (Complex.I * ((-η : ℝ) : ℂ)) ^ (2 * (k : ℤ) + m).toNat =
      (-1 : ℂ) ^ m * (Complex.I * (η : ℂ)) ^ (2 * (k : ℤ) + m).toNat := by
    rw [Complex.ofReal_neg, mul_neg, neg_eq_neg_one_mul, mul_pow]
    congr 1
    have hnat : (-1 : ℂ) ^ (2 * (k : ℤ) + m).toNat = (-1 : ℂ) ^ (2 * (k : ℤ) + m) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg h2km_nonneg]
    rw [hnat, zpow_add₀ (by norm_num), _root_.zpow_mul]
    simp
  rw [smul_smul, neg_sq, hpow]
  congr 1
  ring

/-- Exact associated Laguerre polynomial formula for the action of `A_m(η)` on every Fock state
`|n⟩` (`main.tex:361–364`, Wineland et al. 1998):
* if `n + m < 0`, `A_m(η) |n⟩ = 0`;
* if `n' = n + m ≥ 0`, `A_m(η) |n⟩ = e^{-η^2/2} (i η)^{|m|} √(min(n,n')!/max(n,n')!)`
  times `L_{min(n,n')}^{(|m|)}(η^2) |n'⟩`. -/
theorem sidebandOp_ket_eq_laguerre (m : ℤ) (η : ℝ) (n : ℕ) :
    sidebandOp m η (fockKet n) =
      if (n : ℤ) + m < 0 then 0
      else
        let n' : ℕ := ((n : ℤ) + m).toNat
        ((Real.exp (-(η ^ 2) / 2) : ℂ) * (Complex.I * (η : ℂ)) ^ m.natAbs *
          (Real.sqrt (((min n n').factorial : ℝ) / ((max n n').factorial : ℝ)) : ℂ) *
          (assocLaguerre (min n n') m.natAbs (η ^ 2) : ℂ)) • fockKet n' := by
  rw [sidebandOp_ket]
  split_ifs with hlt
  · have hemp : Finset.Icc (Int.toNat (-m)) n = ∅ := by
      rw [Finset.Icc_eq_empty_iff]
      omega
    rw [hemp, Finset.sum_empty]
  · push Not at hlt
    set n' : ℕ := ((n : ℤ) + m).toNat
    have hterm : ∀ k ∈ Finset.Icc (Int.toNat (-m)) n,
        ((Real.exp (-(η ^ 2) / 2) : ℂ) *
          ((Complex.I * (η : ℂ)) ^ (2 * (k : ℤ) + m).toNat /
            ((((k : ℤ) + m).toNat.factorial * k.factorial : ℕ) : ℂ))) •
          (fockCreate ^ ((k : ℤ) + m).toNat * fockAnnih ^ k) (fockKet n) =
        ((Real.exp (-(η ^ 2) / 2) : ℂ) *
          ((Complex.I * (η : ℂ)) ^ (2 * (k : ℤ) + m).toNat /
            ((((k : ℤ) + m).toNat.factorial * k.factorial : ℕ) : ℂ)) *
          ((Real.sqrt ((n'.factorial : ℝ) * (n.factorial : ℝ)) /
            ((n - k).factorial : ℝ) : ℝ) : ℂ)) • fockKet n' := by
      intro k hk
      have hk1 : Int.toNat (-m) ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2 : k ≤ n := (Finset.mem_Icc.mp hk).2
      rw [mul_apply_eq_comp, fockAnnih_pow_ket, ite_eq_right (fun h ↦ (Nat.not_lt.mpr hk2 h).elim),
        map_smul, fockCreate_pow_ket, smul_smul, smul_smul]
      have hidx : n - k + ((k : ℤ) + m).toNat = n' := by omega
      rw [hidx, mul_assoc]
      congr 1
      congr 1
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
      have hfac_pos : (0 : ℝ) < ((n - k).factorial : ℝ) := by positivity
      have heq : (n.factorial : ℝ) / ((n - k).factorial : ℝ) *
          ((n'.factorial : ℝ) / ((n - k).factorial : ℝ)) =
          ((n'.factorial : ℝ) * (n.factorial : ℝ)) / (((n - k).factorial : ℝ) ^ 2) := by ring
      rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq hfac_pos.le]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
    congr 1
    by_cases hm : 0 ≤ m
    · set α : ℕ := m.natAbs
      have hm_eq : m = (α : ℤ) := (Int.natAbs_of_nonneg hm).symm
      have hn'_eq : n' = n + α := by omega
      have hmin : min n n' = n := Nat.min_eq_left (by omega)
      have hmax : max n n' = n + α := by rw [hn'_eq]; exact Nat.max_eq_right (by omega)
      have hIcc : Finset.Icc (Int.toNat (-m)) n = Finset.range (n + 1) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_range]
        omega
      rw [hIcc, hmin, hmax, assocLaguerre]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h2jm : (2 * (j : ℤ) + m).toNat = 2 * j + α := by omega
      have hjm : ((j : ℤ) + m).toNat = j + α := by omega
      rw [h2jm, hjm, pow_add, pow_mul, mul_pow, Complex.I_sq]
      have hchoose : (Nat.choose (n + α) (n - j) : ℂ) =
          ((n + α).factorial : ℂ) / (((n - j).factorial : ℂ) * ((j + α).factorial : ℂ)) := by
        have h1 : n - j ≤ n + α := by omega
        have h2 : (n + α) - (n - j) = j + α := by omega
        have hnat := Nat.choose_mul_factorial_mul_factorial h1
        rw [h2] at hnat
        have hC : (Nat.choose (n + α) (n - j) : ℂ) * ((n - j).factorial : ℂ) *
            ((j + α).factorial : ℂ) = ((n + α).factorial : ℂ) := by exact_mod_cast hnat
        have hd : ((n - j).factorial : ℂ) * ((j + α).factorial : ℂ) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        rw [eq_div_iff hd]
        linear_combination hC
      have hsqrt_rel :
          Real.sqrt (((n + α).factorial : ℝ) * (n.factorial : ℝ)) =
            ((n + α).factorial : ℝ) *
              Real.sqrt ((n.factorial : ℝ) / ((n + α).factorial : ℝ)) := by
        have hpos : (0 : ℝ) < ((n + α).factorial : ℝ) := by positivity
        rw [Real.sqrt_div (by positivity), mul_div_assoc',
          eq_div_iff (Real.sqrt_ne_zero'.mpr hpos), ← Real.sqrt_mul (by positivity)]
        have hsq : ((n + α).factorial : ℝ) * (n.factorial : ℝ) * ((n + α).factorial : ℝ) =
            ((n + α).factorial : ℝ) ^ 2 * (n.factorial : ℝ) := by ring
        rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq hpos.le]
      rw [hn'_eq, hchoose, hsqrt_rel]
      have hne1 : ((j + α).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne3 : ((n - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      field_simp [hne1, hne2, hne3]
      ring
    · push Not at hm
      set α : ℕ := m.natAbs
      have hm_eq : m = -(α : ℤ) := by omega
      have hn_eq : n = n' + α := by omega
      have hmin : min n n' = n' := Nat.min_eq_right (by omega)
      have hmax : max n n' = n' + α := by rw [hn_eq]; exact Nat.max_eq_left (by omega)
      have hlow : Int.toNat (-m) = α := by omega
      rw [hlow, hmin, hmax, assocLaguerre]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun k ↦ k - α) (fun j ↦ j + α) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc]; omega
      · intro k hk
        rw [Finset.mem_Icc] at hk; omega
      · intro j _
        omega
      · intro k hk
        have hk1 : α ≤ k := (Finset.mem_Icc.mp hk).1
        have hk2 : k ≤ n := (Finset.mem_Icc.mp hk).2
        set j : ℕ := k - α
        have hk_eq : k = j + α := by omega
        have h2km : (2 * (k : ℤ) + m).toNat = 2 * j + α := by omega
        have hkm : ((k : ℤ) + m).toNat = j := by omega
        have hnk : n - k = n' - j := by omega
        rw [h2km, hkm, hnk, hk_eq, pow_add, pow_mul, mul_pow, Complex.I_sq]
        have hchoose : (Nat.choose (n' + α) (n' - j) : ℂ) =
            ((n' + α).factorial : ℂ) / (((n' - j).factorial : ℂ) * ((j + α).factorial : ℂ)) := by
          have h1 : n' - j ≤ n' + α := by omega
          have h2 : (n' + α) - (n' - j) = j + α := by omega
          have hnat := Nat.choose_mul_factorial_mul_factorial h1
          rw [h2] at hnat
          have hC : (Nat.choose (n' + α) (n' - j) : ℂ) * ((n' - j).factorial : ℂ) *
              ((j + α).factorial : ℂ) = ((n' + α).factorial : ℂ) := by exact_mod_cast hnat
          have hd : ((n' - j).factorial : ℂ) * ((j + α).factorial : ℂ) ≠ 0 :=
            mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
              (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          rw [eq_div_iff hd]
          linear_combination hC
        have hsqrt_rel :
            Real.sqrt ((n'.factorial : ℝ) * ((n' + α).factorial : ℝ)) =
              ((n' + α).factorial : ℝ) *
                Real.sqrt ((n'.factorial : ℝ) / ((n' + α).factorial : ℝ)) := by
          have hpos : (0 : ℝ) < ((n' + α).factorial : ℝ) := by positivity
          rw [Real.sqrt_div (by positivity), mul_div_assoc',
            eq_div_iff (Real.sqrt_ne_zero'.mpr hpos), ← Real.sqrt_mul (by positivity)]
          have hsq : (n'.factorial : ℝ) * ((n' + α).factorial : ℝ) * ((n' + α).factorial : ℝ) =
              ((n' + α).factorial : ℝ) ^ 2 * (n'.factorial : ℝ) := by ring
          rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq hpos.le]
        rw [hn_eq, hchoose, hsqrt_rel]
        have hne1 : ((j + α).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne2 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne3 : ((n' - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        push_cast
        field_simp [hne1, hne2, hne3]
        ring

/-- Exact diagonal Laguerre form factor of `A_m(η) A_{-m}(η)` on every Fock state `|n⟩`
(`main.tex:361–364`, Eq. `eq:Z2 coeffs`). -/
theorem sidebandOp_mul_neg_ket (m : ℤ) (η : ℝ) (n : ℕ) :
    (sidebandOp m η * sidebandOp (-m) η) (fockKet n) =
      if (n : ℤ) < m then 0
      else
        let n' : ℕ := ((n : ℤ) - m).toNat
        ((Real.exp (-(η ^ 2)) : ℂ) * (-(η ^ 2 : ℂ)) ^ m.natAbs *
          (((assocLaguerre (min n n') m.natAbs (η ^ 2)) ^ 2 : ℝ) : ℂ) *
          (((min n n').factorial : ℂ) / ((max n n').factorial : ℂ))) • fockKet n := by
  rw [mul_apply_eq_comp, sidebandOp_ket_eq_laguerre (-m) η n]
  split_ifs with h1 h2
  · simp
  · omega
  · omega
  · set n' : ℕ := ((n : ℤ) - m).toNat
    have hn'_eq : ((n : ℤ) + -m).toNat = n' := rfl
    rw [hn'_eq, map_smul, sidebandOp_ket_eq_laguerre m η n']
    have hnot : ¬ ((n' : ℤ) + m < 0) := by omega
    rw [ite_eq_right (fun h ↦ (hnot h).elim)]
    have hback : ((n' : ℤ) + m).toNat = n := by omega
    rw [hback, smul_smul]
    congr 1
    have habs : (-m).natAbs = m.natAbs := Int.natAbs_neg m
    have hmin_comm : min n' n = min n n' := Nat.min_comm _ _
    have hmax_comm : max n' n = max n n' := Nat.max_comm _ _
    rw [habs, hmin_comm, hmax_comm]
    have hexp : (Real.exp (-(η ^ 2) / 2) : ℂ) * (Real.exp (-(η ^ 2) / 2) : ℂ) =
        (Real.exp (-(η ^ 2)) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2; ring
    have hpow : (Complex.I * (η : ℂ)) ^ m.natAbs * (Complex.I * (η : ℂ)) ^ m.natAbs =
        (-(η ^ 2 : ℂ)) ^ m.natAbs := by
      rw [← mul_pow]
      congr 1
      calc
        Complex.I * (η : ℂ) * (Complex.I * (η : ℂ)) = (Complex.I * Complex.I) * (η : ℂ) ^ 2 := by
          ring
        _ = -(η ^ 2 : ℂ) := by rw [Complex.I_mul_I]; ring
    have hsqrt :
        (Real.sqrt (((min n n').factorial : ℝ) / ((max n n').factorial : ℝ)) : ℂ) *
          (Real.sqrt (((min n n').factorial : ℝ) / ((max n n').factorial : ℝ)) : ℂ) =
        (((min n n').factorial : ℂ) / ((max n n').factorial : ℂ)) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast; rfl
    rw [Complex.ofReal_pow]
    calc
      (Real.exp (-(η ^ 2) / 2) : ℂ) * (Complex.I * (η : ℂ)) ^ m.natAbs *
          (Real.sqrt (((min n n').factorial : ℝ) / ((max n n').factorial : ℝ)) : ℂ) *
          (assocLaguerre (min n n') m.natAbs (η ^ 2) : ℂ) *
        ((Real.exp (-(η ^ 2) / 2) : ℂ) * (Complex.I * (η : ℂ)) ^ m.natAbs *
          (Real.sqrt (((min n n').factorial : ℝ) / ((max n n').factorial : ℝ)) : ℂ) *
          (assocLaguerre (min n n') m.natAbs (η ^ 2) : ℂ))
        = ((Real.exp (-(η ^ 2) / 2) : ℂ) * (Real.exp (-(η ^ 2) / 2) : ℂ)) *
          ((Complex.I * (η : ℂ)) ^ m.natAbs * (Complex.I * (η : ℂ)) ^ m.natAbs) *
          ((assocLaguerre (min n n') m.natAbs (η ^ 2) : ℂ) ^ 2) *
          ((Real.sqrt (((min n n').factorial : ℝ) / ((max n n').factorial : ℝ)) : ℂ) *
            (Real.sqrt (((min n n').factorial : ℝ) / ((max n n').factorial : ℝ)) : ℂ)) := by ring
      _ = (Real.exp (-(η ^ 2)) : ℂ) * (-(η ^ 2 : ℂ)) ^ m.natAbs *
          (assocLaguerre (min n n') m.natAbs (η ^ 2) : ℂ) ^ 2 *
          (((min n n').factorial : ℂ) / ((max n n').factorial : ℂ)) := by
        rw [hexp, hpow, hsqrt]

/-- Exact BCH normal-ordering matrix element identity (`main.tex:235, 257`, Eqs. `eq:BCH trap`,
`eq:Am`): expanding `e^{i η a† e^{i ν t}} e^{i η a e^{-i ν t}} e^{-η^2/2}` between number states
`⟨p|` and `|n⟩` picks out the single sideband `m = p - n` with phase `e^{i (p - n) ν t}`. -/
theorem bch_trap_matrix_element (p n : ℕ) (η ν t : ℝ) :
    (Real.exp (-(η ^ 2) / 2) : ℂ) *
      ∑ k ∈ Finset.Icc (Int.toNat (-((p : ℤ) - (n : ℤ)))) n,
        (((Complex.I * (η : ℂ) * Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ))) ^
            ((k : ℤ) + ((p : ℤ) - (n : ℤ))).toNat /
            ((((k : ℤ) + ((p : ℤ) - (n : ℤ))).toNat.factorial : ℕ) : ℂ)) *
         ((Complex.I * (η : ℂ) * Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ))) ^ k /
            (k.factorial : ℂ))) *
          fockInner (fockKet p)
            ((fockCreate ^ ((k : ℤ) + ((p : ℤ) - (n : ℤ))).toNat * fockAnnih ^ k) (fockKet n)) =
    Complex.exp (Complex.I * (((p : ℤ) - (n : ℤ)) : ℂ) * (ν : ℂ) * (t : ℂ)) *
      fockInner (fockKet p) (sidebandOp ((p : ℤ) - (n : ℤ)) η (fockKet n)) := by
  set m : ℤ := (p : ℤ) - (n : ℤ)
  rw [sidebandOp_ket, fockInner_ket_apply, finsupp_sum_apply,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : Int.toNat (-m) ≤ k := (Finset.mem_Icc.mp hk).1
  have hkm_nonneg : 0 ≤ (k : ℤ) + m := by omega
  have h2km_eq : ((k : ℤ) + m).toNat + k = (2 * (k : ℤ) + m).toNat := by omega
  rw [Finsupp.smul_apply, smul_eq_mul, fockInner_ket_apply]
  have hexp_prod :
      (Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ))) ^ ((k : ℤ) + m).toNat *
        (Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ))) ^ k =
      Complex.exp (Complex.I * (m : ℂ) * (ν : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have hcast : (((k : ℤ) + m).toNat : ℂ) = (k : ℂ) + (m : ℂ) := by
      have : (((k : ℤ) + m).toNat : ℤ) = (k : ℤ) + m := Int.toNat_of_nonneg hkm_nonneg
      exact_mod_cast this
    rw [hcast]
    ring
  have hmC : ((p : ℤ) : ℂ) - ((n : ℤ) : ℂ) = (m : ℂ) := by simp [m]
  rw [hmC, mul_pow (Complex.I * (η : ℂ)), mul_pow (Complex.I * (η : ℂ))]
  have hpow_eta :
      (Complex.I * (η : ℂ)) ^ ((k : ℤ) + m).toNat * (Complex.I * (η : ℂ)) ^ k =
        (Complex.I * (η : ℂ)) ^ (2 * (k : ℤ) + m).toNat := by
    rw [← pow_add, h2km_eq]
  have hne1 : (((k : ℤ) + m).toNat.factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Nat.cast_mul]
  calc
    (Real.exp (-(η ^ 2) / 2) : ℂ) *
        ((Complex.I * (η : ℂ)) ^ ((k : ℤ) + m).toNat *
            Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ)) ^ ((k : ℤ) + m).toNat /
            (((k : ℤ) + m).toNat.factorial : ℂ) *
          ((Complex.I * (η : ℂ)) ^ k *
            Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ)) ^ k / (k.factorial : ℂ)) *
          ((fockCreate ^ ((k : ℤ) + m).toNat * fockAnnih ^ k) (fockKet n)) p)
      = (Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ)) ^ ((k : ℤ) + m).toNat *
          Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ)) ^ k) *
        ((Real.exp (-(η ^ 2) / 2) : ℂ) *
          (((Complex.I * (η : ℂ)) ^ ((k : ℤ) + m).toNat * (Complex.I * (η : ℂ)) ^ k) /
            ((((k : ℤ) + m).toNat.factorial : ℂ) * (k.factorial : ℂ))) *
          ((fockCreate ^ ((k : ℤ) + m).toNat * fockAnnih ^ k) (fockKet n)) p) := by
        field_simp [hne1, hne2]
    _ = Complex.exp (Complex.I * (m : ℂ) * (ν : ℂ) * (t : ℂ)) *
        ((Real.exp (-(η ^ 2) / 2) : ℂ) *
          ((Complex.I * (η : ℂ)) ^ (2 * (k : ℤ) + m).toNat /
            ((((k : ℤ) + m).toNat.factorial : ℂ) * (k.factorial : ℂ))) *
          ((fockCreate ^ ((k : ℤ) + m).toNat * fockAnnih ^ k) (fockKet n)) p) := by
        rw [hexp_prod, hpow_eta]

/-! ### Exact Lamb–Dicke Taylor Coefficients `A_{m, r}` of `A_m(η)` -/

/-- The exact `η^r` Taylor coefficient operator `A_{m, r}` in the Lamb–Dicke expansion
`A_m(η) = ∑_{r=0}^∞ η^r A_{m, r}` (`main.tex:257`). -/
def sidebandCoeff (m : ℤ) (r : ℕ) : Module.End ℂ FockSpace :=
  ∑ k ∈ Finset.Icc (Int.toNat (-m)) r,
    if 0 ≤ 2 * (k : ℤ) + m ∧ (2 * (k : ℤ) + m).toNat ≤ r ∧ Even (r - (2 * (k : ℤ) + m).toNat) then
      let j := (r - (2 * (k : ℤ) + m).toNat) / 2
      (((-(1 : ℂ) / 2) ^ j / (j.factorial : ℂ)) *
        (Complex.I ^ (2 * (k : ℤ) + m).toNat /
          ((((k : ℤ) + m).toNat.factorial * k.factorial : ℕ) : ℂ))) •
        (fockCreate ^ ((k : ℤ) + m).toNat * fockAnnih ^ k)
    else 0

/-- Every `A_{m, r}` vanishes whenever `r < |m|`. -/
theorem sidebandCoeff_eq_zero_of_lt_natAbs {m : ℤ} {r : ℕ} (h : r < m.natAbs) :
    sidebandCoeff m r = 0 := by
  unfold sidebandCoeff
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk1 : Int.toNat (-m) ≤ k := (Finset.mem_Icc.mp hk).1
  have hcond : ¬ (0 ≤ 2 * (k : ℤ) + m ∧ (2 * (k : ℤ) + m).toNat ≤ r ∧
      Even (r - (2 * (k : ℤ) + m).toNat)) := by
    intro ⟨h1, h2, _⟩
    omega
  simp only [hcond, ↓reduceIte]

/-- Every `A_{m, r}` vanishes when `r` and `m` have opposite parity. -/
theorem sidebandCoeff_eq_zero_of_odd_diff {m : ℤ} {r : ℕ} (h : ¬ Even ((r : ℤ) - m)) :
    sidebandCoeff m r = 0 := by
  unfold sidebandCoeff
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hcond : ¬ (0 ≤ 2 * (k : ℤ) + m ∧ (2 * (k : ℤ) + m).toNat ≤ r ∧
      Even (r - (2 * (k : ℤ) + m).toNat)) := by
    rintro ⟨h1, h2, ⟨t, ht⟩⟩
    apply h
    refine ⟨(t : ℤ) + (k : ℤ), ?_⟩
    omega
  simp only [hcond, ↓reduceIte]

/-- Exact convergence of the Lamb–Dicke Taylor series
`∑_{r=0}^∞ η^r ⟨q | A_{m, r} | n⟩ = ⟨q | A_m(η) | n⟩` on every Fock matrix element. -/
theorem hasSum_sidebandCoeff_matrixElem (m : ℤ) (η : ℝ) (q n : ℕ) :
    HasSum (fun r : ℕ ↦ (η : ℂ) ^ r * fockInner (fockKet q) (sidebandCoeff m r (fockKet n)))
      (fockInner (fockKet q) (sidebandOp m η (fockKet n))) := by
  let S : Finset ℕ := Finset.Icc (Int.toNat (-m)) n
  let p : ℕ → ℕ := fun k ↦ (2 * (k : ℤ) + m).toNat
  let v : ℕ → ℂ := fun k ↦
    (Complex.I ^ p k / ((((k : ℤ) + m).toNat.factorial * k.factorial : ℕ) : ℂ)) *
      fockInner (fockKet q) ((fockCreate ^ ((k : ℤ) + m).toNat * fockAnnih ^ k) (fockKet n))
  let term : ℕ → ℕ → ℂ := fun k r ↦
    if p k ≤ r ∧ Even (r - p k) then
      let j := (r - p k) / 2
      (η : ℂ) ^ r * ((-(1 : ℂ) / 2) ^ j / (j.factorial : ℂ)) * v k
    else 0
  have hterm_hasSum : ∀ k ∈ S,
      HasSum (fun r : ℕ ↦ term k r)
        ((Real.exp (-(η ^ 2) / 2) : ℂ) * (η : ℂ) ^ p k * v k) := by
    intro k _
    have hexp_C : HasSum (fun j : ℕ ↦ ((-(1 : ℂ) / 2 * (η : ℂ) ^ 2) ^ j) / (j.factorial : ℂ))
        (Complex.exp (-(1 : ℂ) / 2 * (η : ℂ) ^ 2)) := by
      have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (-(1 : ℂ) / 2 * (η : ℂ) ^ 2)
      simpa [Complex.exp_eq_exp_ℂ] using h
    have hexp_real : Complex.exp (-(1 : ℂ) / 2 * (η : ℂ) ^ 2) = (Real.exp (-(η ^ 2) / 2) : ℂ) := by
      have harg : (-(1 : ℂ) / 2 * (η : ℂ) ^ 2) = ((-(η ^ 2) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [harg, Complex.ofReal_exp]
    rw [hexp_real] at hexp_C
    have hmul := (hexp_C.mul_right ((η : ℂ) ^ p k)).mul_right (v k)
    have hinj : Function.Injective (fun j : ℕ ↦ 2 * j + p k) := by
      intro a b hab
      dsimp only at hab
      omega
    rw [← hinj.hasSum_iff]
    · refine hmul.congr_fun fun j ↦ ?_
      have hcond : p k ≤ 2 * j + p k ∧ Even (2 * j + p k - p k) :=
        ⟨by omega, ⟨j, by omega⟩⟩
      dsimp only [Function.comp_def, term]
      simp only [hcond, and_self, ↓reduceIte]
      have hdiv : (2 * j + p k - p k) / 2 = j := by omega
      rw [hdiv]
      congr 1
      rw [pow_add, pow_mul, mul_pow]
      ring
    · intro r hr
      simp only [Set.mem_range, not_exists] at hr
      have hnot : ¬ (p k ≤ r ∧ Even (r - p k)) := by
        rintro ⟨hle, ⟨j, hj⟩⟩
        exact hr j (by omega)
      simp only [term, hnot, ↓reduceIte]
  have hsum := hasSum_sum hterm_hasSum
  have hrhs : ∑ k ∈ S, (Real.exp (-(η ^ 2) / 2) : ℂ) * (η : ℂ) ^ p k * v k =
      fockInner (fockKet q) (sidebandOp m η (fockKet n)) := by
    rw [sidebandOp_ket, fockInner_ket_apply, finsupp_sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [v, p, mul_pow, Finsupp.smul_apply, smul_eq_mul, fockInner_ket_apply]
    ring
  rw [hrhs] at hsum
  refine hsum.congr_fun fun r ↦ ?_
  rw [sidebandCoeff, LinearMap.sum_apply, fockInner_ket_apply, finsupp_sum_apply, Finset.mul_sum]
  have hterm_eq : ∀ k : ℕ, Int.toNat (-m) ≤ k →
      term k r =
      (η : ℂ) ^ r *
        ((if 0 ≤ 2 * (k : ℤ) + m ∧ (2 * (k : ℤ) + m).toNat ≤ r ∧
            Even (r - (2 * (k : ℤ) + m).toNat) then
          let j := (r - (2 * (k : ℤ) + m).toNat) / 2
          (((-(1 : ℂ) / 2) ^ j / (j.factorial : ℂ)) *
            (Complex.I ^ (2 * (k : ℤ) + m).toNat /
              ((((k : ℤ) + m).toNat.factorial * k.factorial : ℕ) : ℂ))) •
            (fockCreate ^ ((k : ℤ) + m).toNat * fockAnnih ^ k)
        else (0 : Module.End ℂ FockSpace)) (fockKet n)) q := by
    intro k hk
    have hnonneg : 0 ≤ 2 * (k : ℤ) + m := by omega
    by_cases hc : p k ≤ r ∧ Even (r - p k)
    · have hc' : 0 ≤ 2 * (k : ℤ) + m ∧ (2 * (k : ℤ) + m).toNat ≤ r ∧
          Even (r - (2 * (k : ℤ) + m).toNat) := ⟨hnonneg, hc.1, hc.2⟩
      simp only [term, hc, hc', and_self, ↓reduceIte, LinearMap.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, v, p, fockInner_ket_apply]
      ring
    · have hc' : ¬ (0 ≤ 2 * (k : ℤ) + m ∧ (2 * (k : ℤ) + m).toNat ≤ r ∧
          Even (r - (2 * (k : ℤ) + m).toNat)) := fun h ↦ hc ⟨h.2.1, h.2.2⟩
      simp only [term, hc, hc', ↓reduceIte, LinearMap.zero_apply, Finsupp.zero_apply, mul_zero]
  rw [Finset.sum_congr rfl (fun k hk ↦ hterm_eq k (Finset.mem_Icc.mp hk).1)]
  let U : Finset ℕ := Finset.Icc (Int.toNat (-m)) (max n r)
  have h1 : ∀ k ∈ U, k ∉ S →
      (η : ℂ) ^ r *
        ((if 0 ≤ 2 * (k : ℤ) + m ∧ (2 * (k : ℤ) + m).toNat ≤ r ∧
            Even (r - (2 * (k : ℤ) + m).toNat) then
          let j := (r - (2 * (k : ℤ) + m).toNat) / 2
          (((-(1 : ℂ) / 2) ^ j / (j.factorial : ℂ)) *
            (Complex.I ^ (2 * (k : ℤ) + m).toNat /
              ((((k : ℤ) + m).toNat.factorial * k.factorial : ℕ) : ℂ))) •
            (fockCreate ^ ((k : ℤ) + m).toNat * fockAnnih ^ k)
        else (0 : Module.End ℂ FockSpace)) (fockKet n)) q = 0 := by
    intro k hk hnot
    have hk_low : Int.toNat (-m) ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_gt : n < k := by
      simp only [S, Finset.mem_Icc] at hnot
      omega
    split_ifs
    · simp only [LinearMap.smul_apply, mul_apply_eq_comp, fockAnnih_pow_ket,
        hk_gt, ↓reduceIte, map_zero, smul_zero, Finsupp.zero_apply, mul_zero]
    · simp
  have h2 : ∀ k ∈ U, k ∉ Finset.Icc (Int.toNat (-m)) r →
      (η : ℂ) ^ r *
        ((if 0 ≤ 2 * (k : ℤ) + m ∧ (2 * (k : ℤ) + m).toNat ≤ r ∧
            Even (r - (2 * (k : ℤ) + m).toNat) then
          let j := (r - (2 * (k : ℤ) + m).toNat) / 2
          (((-(1 : ℂ) / 2) ^ j / (j.factorial : ℂ)) *
            (Complex.I ^ (2 * (k : ℤ) + m).toNat /
              ((((k : ℤ) + m).toNat.factorial * k.factorial : ℕ) : ℂ))) •
            (fockCreate ^ ((k : ℤ) + m).toNat * fockAnnih ^ k)
        else (0 : Module.End ℂ FockSpace)) (fockKet n)) q = 0 := by
    intro k hk hnot
    have hk_low : Int.toNat (-m) ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_gt : r < k := by
      simp only [Finset.mem_Icc] at hnot
      omega
    have hcond : ¬ (0 ≤ 2 * (k : ℤ) + m ∧ (2 * (k : ℤ) + m).toNat ≤ r ∧
        Even (r - (2 * (k : ℤ) + m).toNat)) := by
      intro ⟨hpos, hle, _⟩
      omega
    simp only [hcond, ↓reduceIte, LinearMap.zero_apply, Finsupp.zero_apply, mul_zero]
  have hsub1 : S ⊆ U := Finset.Icc_subset_Icc_right (le_max_left n r)
  have hsub2 : Finset.Icc (Int.toNat (-m)) r ⊆ U := Finset.Icc_subset_Icc_right (le_max_right n r)
  rw [Finset.sum_subset hsub1 h1, ← Finset.sum_subset hsub2 h2]

/-! ### Explicit Low-Order Lamb–Dicke Coefficients (`m ∈ {-2, -1, 0, 1, 2}`) -/

/-- `A_{0, 0} = 1`. -/
theorem sidebandCoeff_zero_zero : sidebandCoeff 0 0 = 1 := by
  unfold sidebandCoeff
  simp

/-- `A_{0, 1} = 0`. -/
theorem sidebandCoeff_zero_one : sidebandCoeff 0 1 = 0 := by
  apply sidebandCoeff_eq_zero_of_odd_diff
  decide

/-- `A_{0, 2} = -(1/2) • 1 - a† a`. -/
theorem sidebandCoeff_zero_two :
    sidebandCoeff 0 2 = (-(1 : ℂ) / 2) • (1 : Module.End ℂ FockSpace) - fockNumber := by
  unfold sidebandCoeff
  have hIcc : Finset.Icc (Int.toNat (-(0 : ℤ))) 2 = {0, 1, 2} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  norm_num [fockNumber, sub_eq_add_neg, neg_one_smul]

/-- `A_{1, 0} = 0`. -/
theorem sidebandCoeff_one_zero : sidebandCoeff 1 0 = 0 :=
  sidebandCoeff_eq_zero_of_lt_natAbs (by decide)

/-- `A_{1, 1} = i • a†`. -/
theorem sidebandCoeff_one_one : sidebandCoeff 1 1 = Complex.I • fockCreate := by
  unfold sidebandCoeff
  have hIcc : Finset.Icc (Int.toNat (-(1 : ℤ))) 1 = {0, 1} := by decide
  rw [hIcc]
  simp

/-- `A_{1, 2} = 0`. -/
theorem sidebandCoeff_one_two : sidebandCoeff 1 2 = 0 :=
  sidebandCoeff_eq_zero_of_odd_diff (by decide)

/-- `A_{1, 3} = -(i/2) • a† - (i/2) • (a†)^2 a`. -/
theorem sidebandCoeff_one_three :
    sidebandCoeff 1 3 =
      (-Complex.I / 2) • fockCreate + (-Complex.I / 2) • (fockCreate ^ 2 * fockAnnih) := by
  unfold sidebandCoeff
  have hIcc : Finset.Icc (Int.toNat (-(1 : ℤ))) 3 = {0, 1, 2, 3} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  norm_num [pow_succ, ← neg_smul]
  congr 1
  ring

/-- `A_{-1, 0} = 0`. -/
theorem sidebandCoeff_neg_one_zero : sidebandCoeff (-1) 0 = 0 :=
  sidebandCoeff_eq_zero_of_lt_natAbs (by decide)

/-- `A_{-1, 1} = i • a`. -/
theorem sidebandCoeff_neg_one_one : sidebandCoeff (-1) 1 = Complex.I • fockAnnih := by
  unfold sidebandCoeff
  have hIcc : Finset.Icc (Int.toNat (-(-1 : ℤ))) 1 = {1} := by decide
  rw [hIcc]
  simp

/-- `A_{-1, 2} = 0`. -/
theorem sidebandCoeff_neg_one_two : sidebandCoeff (-1) 2 = 0 :=
  sidebandCoeff_eq_zero_of_odd_diff (by decide)

/-- `A_{-1, 3} = -(i/2) • a - (i/2) • a† a^2`. -/
theorem sidebandCoeff_neg_one_three :
    sidebandCoeff (-1) 3 =
      (-Complex.I / 2) • fockAnnih + (-Complex.I / 2) • (fockCreate * fockAnnih ^ 2) := by
  unfold sidebandCoeff
  have hIcc : Finset.Icc (Int.toNat (-(-1 : ℤ))) 3 = {1, 2, 3} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  norm_num [pow_succ, ← neg_smul]
  congr 1
  ring

/-- `A_{2, 2} = -(1/2) • (a†)^2`. -/
theorem sidebandCoeff_two_two :
    sidebandCoeff 2 2 = (-(1 : ℂ) / 2) • (fockCreate ^ 2) := by
  unfold sidebandCoeff
  have hIcc : Finset.Icc (Int.toNat (-(2 : ℤ))) 2 = {0, 1, 2} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  norm_num [neg_div]

/-- `A_{-2, 2} = -(1/2) • a^2`. -/
theorem sidebandCoeff_neg_two_two :
    sidebandCoeff (-2) 2 = (-(1 : ℂ) / 2) • (fockAnnih ^ 2) := by
  unfold sidebandCoeff
  have hIcc : Finset.Icc (Int.toNat (-(-2 : ℤ))) 2 = {2} := by decide
  rw [hIcc]
  simp only [Finset.sum_singleton]
  norm_num [neg_div]

/-- The composite two-qubit + bosonic Fock operator algebra
`M_4(ℂ) ⊗_ℂ End_ℂ(FockSpace)` (`main.tex:152`). -/
abbrev CompositeOp : Type := TwoQubitOp ⊗[ℂ] Module.End ℂ FockSpace

end Papers.arxiv_2404_17478
