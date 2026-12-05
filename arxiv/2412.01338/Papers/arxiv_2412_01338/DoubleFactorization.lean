module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Deka, Emil Zak, "Simultaneously
   optimizing symmetry shifts and tensor factorizations for cost-efficient Fault-Tolerant
   Quantum Simulations of electronic Hamiltonians", arXiv:2412.01338,
   https://arxiv.org/abs/2412.01338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
public import Papers.arxiv_2412_01338.BlockEncoding
public import Papers.arxiv_2412_01338.JordanWigner
public import Papers.arxiv_2412_01338.NuclearNormOpt

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Double-Factorized Electronic Hamiltonians and Their Block Encodings (Sections 2.2 & 3)

This module formalizes the electronic Hamiltonian (`eq:general_form_of_hamiltonian`), the first and
second tensor factorizations (`eq:g-tilde`, `eq:first_decomp_step`, `eq:hamiltonian_form_SF`,
`eq:one-to-B`), and the complete block-encoding chain `T₁(A) → T₂(A) → T₃ → U[H]` (`eq:temp1`,
`eqn:block-enc-one`, `eq:almost-tbt`, `eq:temp3`, `eq:temp2`, `eq:lambda_DF`, `problem1`) from
Sections 2.2 and 3 (`main.tex` lines 355–559) of `arXiv:2412.01338`.

## Main definitions

* `Papers.arxiv_2412_01338.HasEightfoldSymm`: standard 8-fold orbital-permutation symmetry of
  real two-electron integrals `g_{ijkl} = g_{jikl} = g_{ijlk} = g_{klij}`.
* `Papers.arxiv_2412_01338.oneBodyOp` and `Papers.arxiv_2412_01338.electronicHamiltonian`:
  `One(A) = ∑_{ij} A_{ij} E_{ij}` and `H = One(h) + ∑_{ijkl} g_{ijkl} E_{ij} E_{kl}`.
* `Papers.arxiv_2412_01338.reconstructedTensor`, `tensorResidual`, `frobeniusNorm4`:
  rank-4-to-rank-2 factorization `g̃_{ijkl}(R) = ∑_r A_{rij} A_{rkl}` and Frobenius residual.
* `Papers.arxiv_2412_01338.blockEncodedOneBody` (`T₁(A)`),
  `Papers.arxiv_2412_01338.blockEncodedTwoBodyTerm` (`T₂(A)`),
  `Papers.arxiv_2412_01338.shiftedOneBodyMatrix` (`h'_{ij} = h_{ij} + 2 ∑_k g_{ijkk}`),
  `Papers.arxiv_2412_01338.lambdaDFOfNorms`, and `Papers.arxiv_2412_01338.dfConstTerm`.

## Main results

* `Papers.arxiv_2412_01338.electronicHamiltonian_isHermitian` and
  `Papers.arxiv_2412_01338.electronicHamiltonian_comm_numberOp`: Hermiticity and electron-number
  conservation of `H`.
* `Papers.arxiv_2412_01338.singleFactorizedHamiltonian_eq`: `H̃(R) = One(h) + ∑_r One(A_r)²`.
* `Papers.arxiv_2412_01338.oneBodyOp_eq_sum_rotatedNumber`:
  `One(A) = ∑_{t,σ} λ_t B_{u_tσ}† B_{u_tσ}`.
* `Papers.arxiv_2412_01338.blockEncodedOneBody_eq_lcu` and
  `Papers.arxiv_2412_01338.isBlockEncodable_blockEncodedOneBody`: `T₁(A)` (`eq:temp1`).
* `Papers.arxiv_2412_01338.blockEncodedTwoBodyTerm_eq` and
  `Papers.arxiv_2412_01338.isBlockEncodable_blockEncodedTwoBodyTerm`:
  `T₂(A)` (`eqn:block-enc-one`).
* `Papers.arxiv_2412_01338.sum_trace_mul_oneBodyOp`: trace contraction (lines 501–505).
* `Papers.arxiv_2412_01338.isBlockEncodable_doubleFactorizedHamiltonian_of_decomps` and
  `Papers.arxiv_2412_01338.isBlockEncodable_doubleFactorizedHamiltonian_nuclearNorm`:
  complete block encoding of `(H + c I) / λ_DF` (`eq:temp2`, `eq:lambda_DF`), including the
  optimal nuclear-norm scaling constant `λ_DF = ½ ∑_r ‖A_r‖_nuc² + ‖h'‖_nuc`.
-/

public section

namespace Papers.arxiv_2412_01338

open scoped Matrix

/-- Standard 8-fold orbital-permutation symmetry of real two-electron integrals `g_{ijkl}`:
`g_{ijkl} = g_{jikl} = g_{ijlk} = g_{klij}` (`main.tex` line 361). -/
def HasEightfoldSymm {N : ℕ} (g : Fin N → Fin N → Fin N → Fin N → ℝ) : Prop :=
  (∀ i j k l, g i j k l = g j i k l) ∧
  (∀ i j k l, g i j k l = g i j l k) ∧
  (∀ i j k l, g i j k l = g k l i j)

/-- Characterization of 8-fold orbital-permutation symmetry. -/
theorem hasEightfoldSymm_iff {N : ℕ} {g : Fin N → Fin N → Fin N → Fin N → ℝ} :
    HasEightfoldSymm g ↔
      (∀ i j k l, g i j k l = g j i k l) ∧
      (∀ i j k l, g i j k l = g i j l k) ∧
      (∀ i j k l, g i j k l = g k l i j) :=
  Iff.rfl

/-- Derived reversal symmetry `g_{ijkl} = g_{lkji}` from 8-fold symmetry. -/
theorem HasEightfoldSymm.adjoint_symm {N : ℕ} {g : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hg : HasEightfoldSymm g) (i j k l : Fin N) : g i j k l = g l k j i := by
  calc g i j k l = g k l i j := hg.2.2 i j k l
    _ = g l k i j := hg.1 k l i j
    _ = g l k j i := hg.2.1 l k i j

/-- One-body electronic operator `One(A) = ∑_{i,j} A_{ij} E_{ij}` (`main.tex` line 416). -/
noncomputable def oneBodyOp (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) : QubitOp (2 * N) :=
  ∑ i : Fin N, ∑ j : Fin N, (A i j : ℂ) • orbitalExcitation N i j

/-- Sum expansion of `One(A)`. -/
theorem oneBodyOp_eq_sum (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    oneBodyOp N A = ∑ i : Fin N, ∑ j : Fin N, (A i j : ℂ) • orbitalExcitation N i j := by
  simp [oneBodyOp]

/-- Additivity of `oneBodyOp`. -/
theorem oneBodyOp_add (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℝ) :
    oneBodyOp N (A + B) = oneBodyOp N A + oneBodyOp N B := by
  simp only [oneBodyOp, Matrix.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]

/-- Scalar multiplication of `oneBodyOp`. -/
theorem oneBodyOp_smul (N : ℕ) (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    oneBodyOp N (c • A) = (c : ℂ) • oneBodyOp N A := by
  simp only [oneBodyOp, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.smul_sum,
    smul_smul]

/-- `One(0) = 0`. -/
@[simp]
theorem oneBodyOp_zero (N : ℕ) : oneBodyOp N 0 = 0 := by
  simp [oneBodyOp]

/-- `One(I) = N_e`. -/
theorem oneBodyOp_one (N : ℕ) : oneBodyOp N 1 = numberOp N := by
  rw [oneBodyOp, numberOp_eq_sum_orbital]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `One(A)` is Hermitian whenever `A` is a real symmetric matrix. -/
theorem oneBodyOp_isHermitian (N : ℕ) {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    (oneBodyOp N A).IsHermitian := by
  rw [Matrix.IsHermitian, oneBodyOp, Matrix.conjTranspose_sum]
  conv_lhs =>
    arg 2; ext i
    rw [Matrix.conjTranspose_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    orbitalExcitation_conjTranspose, hA.apply i j]

/-- Every one-body operator `One(A)` commutes with the electron number operator `N_e`. -/
theorem oneBodyOp_comm_numberOp (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    oneBodyOp N A * numberOp N = numberOp N * oneBodyOp N A := by
  simp only [oneBodyOp, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, orbitalExcitation_comm_numberOp]

/-- Electronic Hamiltonian `H = ∑_{i,j} h_{ij} E_{ij} + ∑_{i,j,k,l} g_{ijkl} E_{ij} E_{kl}`
(`eqn:hamiltonian_form_first`, `eq:general_form_of_hamiltonian`, lines 314, 357). -/
noncomputable def electronicHamiltonian (N : ℕ) (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) : QubitOp (2 * N) :=
  oneBodyOp N h +
    ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      (g i j k l : ℂ) • (orbitalExcitation N i j * orbitalExcitation N k l)

/-- Expansion of `electronicHamiltonian`. -/
theorem electronicHamiltonian_eq (N : ℕ) (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) :
    electronicHamiltonian N h g =
      oneBodyOp N h +
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          (g i j k l : ℂ) • (orbitalExcitation N i j * orbitalExcitation N k l) := by
  simp [electronicHamiltonian]

/-- The electronic Hamiltonian `H` is Hermitian when `h` is symmetric and `g` has 8-fold
symmetry. -/
theorem electronicHamiltonian_isHermitian (N : ℕ) {h : Matrix (Fin N) (Fin N) ℝ}
    {g : Fin N → Fin N → Fin N → Fin N → ℝ} (hh : h.IsSymm) (hg : HasEightfoldSymm g) :
    (electronicHamiltonian N h g).IsHermitian := by
  rw [Matrix.IsHermitian, electronicHamiltonian, Matrix.conjTranspose_add,
    (oneBodyOp_isHermitian N hh).eq]
  congr 1
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Complex.star_def, Complex.conj_ofReal, orbitalExcitation_conjTranspose]
  let rev : (Fin N × Fin N × Fin N × Fin N) ≃ (Fin N × Fin N × Fin N × Fin N) :=
    ⟨fun p ↦ (p.2.2.2, p.2.2.1, p.2.1, p.1), fun p ↦ (p.2.2.2, p.2.2.1, p.2.1, p.1),
      fun ⟨_, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩
  let f : Fin N × Fin N × Fin N × Fin N → QubitOp (2 * N) := fun p ↦
    (g p.1 p.2.1 p.2.2.1 p.2.2.2 : ℂ) •
      (orbitalExcitation N p.2.2.2 p.2.2.1 * orbitalExcitation N p.2.1 p.1)
  let f' : Fin N × Fin N × Fin N × Fin N → QubitOp (2 * N) := fun p ↦
    (g p.1 p.2.1 p.2.2.1 p.2.2.2 : ℂ) •
      (orbitalExcitation N p.1 p.2.1 * orbitalExcitation N p.2.2.1 p.2.2.2)
  have hL : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      (g i j k l : ℂ) • (orbitalExcitation N l k * orbitalExcitation N j i)) = ∑ p, f p := by
    simp only [f, Fintype.sum_prod_type]
  have hR : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      (g i j k l : ℂ) • (orbitalExcitation N i j * orbitalExcitation N k l)) = ∑ p, f' p := by
    simp only [f', Fintype.sum_prod_type]
  rw [hL, hR]
  exact Fintype.sum_equiv rev f f' fun ⟨i, j, k, l⟩ ↦ by
    simp only [f, f', rev, Equiv.coe_fn_mk]
    rw [hg.adjoint_symm i j k l]

/-- The electronic Hamiltonian `H` commutes with the electron number operator `N_e`. -/
theorem electronicHamiltonian_comm_numberOp (N : ℕ) (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) :
    electronicHamiltonian N h g * numberOp N = numberOp N * electronicHamiltonian N h g := by
  rw [electronicHamiltonian, Matrix.add_mul, Matrix.mul_add, oneBodyOp_comm_numberOp]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, orbitalExcitation_comm_numberOp,
    ← Matrix.mul_assoc, orbitalExcitation_comm_numberOp, Matrix.mul_assoc]

/-! ### First factorization: rank-4 to rank-2 (`eq:g-tilde` – `eq:hamiltonian_form_SF`) -/

/-- Reconstructed two-body tensor `g̃_{ijkl}(R) = ∑_{r=0}^{R-1} A_{rij} A_{rkl}`
(`eq:first_decomp_step`, line 397). -/
def reconstructedTensor {N R : ℕ} (A : Fin R → Matrix (Fin N) (Fin N) ℝ)
    (i j k l : Fin N) : ℝ :=
  ∑ r : Fin R, A r i j * A r k l

/-- Entry evaluation of `reconstructedTensor`. -/
@[simp]
theorem reconstructedTensor_apply {N R : ℕ} (A : Fin R → Matrix (Fin N) (Fin N) ℝ)
    (i j k l : Fin N) :
    reconstructedTensor A i j k l = ∑ r : Fin R, A r i j * A r k l := by
  simp [reconstructedTensor]

/-- Tensor approximation residual `ε_{ijkl} = g_{ijkl} - g̃_{ijkl}(R)` (`eq:g-tilde`, line 392). -/
def tensorResidual {N R : ℕ} (g : Fin N → Fin N → Fin N → Fin N → ℝ)
    (A : Fin R → Matrix (Fin N) (Fin N) ℝ) (i j k l : Fin N) : ℝ :=
  g i j k l - reconstructedTensor A i j k l

/-- Entry evaluation of `tensorResidual`. -/
@[simp]
theorem tensorResidual_apply {N R : ℕ} (g : Fin N → Fin N → Fin N → Fin N → ℝ)
    (A : Fin R → Matrix (Fin N) (Fin N) ℝ) (i j k l : Fin N) :
    tensorResidual g A i j k l = g i j k l - reconstructedTensor A i j k l := by
  simp [tensorResidual]

/-- Frobenius norm `‖T‖_F = √(∑_{i,j,k,l} T_{ijkl}²)` of a 4-index real tensor
(`main.tex` line 403). -/
noncomputable def frobeniusNorm4 {N : ℕ} (T : Fin N → Fin N → Fin N → Fin N → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, (T i j k l) ^ 2)

/-- Squared Frobenius norm of a 4-tensor. -/
theorem frobeniusNorm4_sq {N : ℕ} (T : Fin N → Fin N → Fin N → Fin N → ℝ) :
    frobeniusNorm4 T ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, (T i j k l) ^ 2 := by
  rw [frobeniusNorm4, Real.sq_sqrt]
  refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The Frobenius norm of a 4-tensor is nonnegative. -/
theorem frobeniusNorm4_nonneg {N : ℕ} (T : Fin N → Fin N → Fin N → Fin N → ℝ) :
    0 ≤ frobeniusNorm4 T :=
  Real.sqrt_nonneg _

/-- Any sum of squares of symmetric matrices `g̃_{ijkl} = ∑_r A_{rij} A_{rkl}` has 8-fold
symmetry. -/
theorem reconstructedTensor_hasEightfoldSymm {N R : ℕ}
    (A : Fin R → Matrix (Fin N) (Fin N) ℝ) (hA : ∀ r, (A r).IsSymm) :
    HasEightfoldSymm (reconstructedTensor A) := by
  refine ⟨fun i j k l ↦ ?_, fun i j k l ↦ ?_, fun i j k l ↦ ?_⟩
  · simp only [reconstructedTensor]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [(hA r).apply i j]
  · simp only [reconstructedTensor]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [(hA r).apply k l]
  · simp only [reconstructedTensor]
    refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- Single-factorized Hamiltonian identity (`eq:hamiltonian_form_SF`, lines 411–414):
`One(h) + ∑_{i,j,k,l} g̃_{ijkl}(R) E_{ij} E_{kl} = One(h) + ∑_r One(A_r)²`. -/
theorem singleFactorizedHamiltonian_eq {N R : ℕ} (h : Matrix (Fin N) (Fin N) ℝ)
    (A : Fin R → Matrix (Fin N) (Fin N) ℝ) :
    electronicHamiltonian N h (reconstructedTensor A) =
      oneBodyOp N h + ∑ r : Fin R, oneBodyOp N (A r) * oneBodyOp N (A r) := by
  rw [electronicHamiltonian]
  congr 1
  have hterm : ∀ r : Fin R,
      oneBodyOp N (A r) * oneBodyOp N (A r) =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          ((A r i j * A r k l : ℝ) : ℂ) • (orbitalExcitation N i j * orbitalExcitation N k l) := by
    intro r
    rw [oneBodyOp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
  simp_rw [hterm]
  simp only [reconstructedTensor, Complex.ofReal_sum, Finset.sum_smul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]

/-! ### Second factorization and block encoding `T₁(A) → T₂(A) → T₃ → U[H]` -/

/-- The `ℓ¹`-norm `Λ = ∑_t |λ_t|` of real rank-1 weights. -/
def l1Norm {ι : Type*} [Fintype ι] (lam : ι → ℝ) : ℝ :=
  ∑ t : ι, |lam t|

/-- `l1Norm` is nonnegative. -/
theorem l1Norm_nonneg {ι : Type*} [Fintype ι] (lam : ι → ℝ) : 0 ≤ l1Norm lam :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Equation (`eq:one-to-B`, lines 451–460): if `A = ∑_t λ_t u_t u_tᵀ`, then
`One(A) = ∑_{t,σ} λ_t B_{u_tσ}† B_{u_tσ}`. -/
theorem oneBodyOp_eq_sum_rotatedNumber {N : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin N) (Fin N) ℝ) (lam : ι → ℝ) (u : ι → Fin N → ℝ)
    (hA : A = ∑ t : ι, lam t • rankOneSymm (u t)) :
    oneBodyOp N A =
      ∑ t : ι, ∑ σ : Bool,
        (lam t : ℂ) • (rotatedCreation N (u t) σ * rotatedAnnihilation N (u t) σ) := by
  have hrhs : ∀ t : ι,
      ∑ σ : Bool, (lam t : ℂ) • (rotatedCreation N (u t) σ * rotatedAnnihilation N (u t) σ) =
        ∑ i : Fin N, ∑ j : Fin N,
          ((lam t * (u t i * u t j) : ℝ) : ℂ) • orbitalExcitation N i j := by
    intro t
    have h1 : ∀ σ : Bool,
        (lam t : ℂ) • (rotatedCreation N (u t) σ * rotatedAnnihilation N (u t) σ) =
          ∑ i : Fin N, ∑ j : Fin N,
            ((lam t * (u t i * u t j) : ℝ) : ℂ) • (creationOp N i σ * annihilationOp N j σ) := by
      intro σ
      rw [rotatedCreation_eq_sum, rotatedAnnihilation_eq_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, Complex.ofReal_mul,
        Complex.ofReal_mul, mul_assoc]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [orbitalExcitation_eq_sum, Finset.smul_sum]
  simp_rw [hrhs]
  rw [Finset.sum_comm]
  conv_lhs => rw [oneBodyOp, hA]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, rankOneSymm_apply, smul_eq_mul,
    Complex.ofReal_sum, Finset.sum_smul]

/-- Block-encoded one-body operator `T₁(A) = Λ⁻¹ (One(A) - (tr A) I)` (`eq:temp1`, line 469). -/
noncomputable def blockEncodedOneBody (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) (Λ : ℝ) :
    QubitOp (2 * N) :=
  ((Λ : ℂ)⁻¹) • (oneBodyOp N A - (A.trace : ℂ) • (1 : QubitOp (2 * N)))

/-- `T₁(A)` is Hermitian whenever `A` is symmetric. -/
theorem blockEncodedOneBody_isHermitian (N : ℕ) {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    (Λ : ℝ) : (blockEncodedOneBody N A Λ).IsHermitian := by
  rw [Matrix.IsHermitian, blockEncodedOneBody, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub, (oneBodyOp_isHermitian N hA).eq, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one]
  simp

/-- Equation (`eq:temp1`, lines 463–470): for any rank-1 unit-vector decomposition
`A = ∑_t λ_t u_t u_tᵀ` with `Λ = ∑_t |λ_t|`,
`T₁(A) = (2 Λ)⁻¹ ∑_{t,σ} λ_t V_{u_tσ}`. -/
theorem blockEncodedOneBody_eq_lcu {N : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin N) (Fin N) ℝ) (lam : ι → ℝ) (u : ι → Fin N → ℝ)
    (hu : ∀ t, IsUnitVec (u t))
    (hA : A = ∑ t : ι, lam t • rankOneSymm (u t)) :
    blockEncodedOneBody N A (l1Norm lam) =
      (((2 * l1Norm lam : ℝ) : ℂ)⁻¹) •
        ∑ t : ι, ∑ σ : Bool, (lam t : ℂ) • rotatedUnitary N (u t) σ := by
  have hsumV : ∑ t : ι, ∑ σ : Bool, (lam t : ℂ) • rotatedUnitary N (u t) σ =
      (2 : ℂ) • (oneBodyOp N A - (A.trace : ℂ) • (1 : QubitOp (2 * N))) := by
    have h1 : ∀ t : ι,
        ∑ σ : Bool, (lam t : ℂ) • rotatedUnitary N (u t) σ =
          (2 : ℂ) • (∑ σ : Bool,
              (lam t : ℂ) • (rotatedCreation N (u t) σ * rotatedAnnihilation N (u t) σ)) -
            (2 * (lam t : ℂ)) • (1 : QubitOp (2 * N)) := by
      intro t
      simp only [rotatedUnitary_eq, smul_sub, Finset.sum_sub_distrib,
        smul_comm (lam t : ℂ) (2 : ℂ), ← Finset.smul_sum]
      congr 1
      simp only [Fintype.sum_bool, two_mul, smul_add, add_smul]
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum]
    rw [← oneBodyOp_eq_sum_rotatedNumber A lam u hA]
    rw [trace_eq_sum_of_rankOneDecomp A lam u hu hA]
    simp only [Complex.ofReal_sum, smul_sub, ← Finset.sum_smul, ← Finset.mul_sum]
    congr 1
    rw [smul_smul]
  rw [hsumV, smul_smul, blockEncodedOneBody]
  by_cases hL : l1Norm lam = 0
  · simp [hL]
  · have hLc : (l1Norm lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
    have hcoeff : ((2 * l1Norm lam : ℝ) : ℂ)⁻¹ * (2 : ℂ) = (l1Norm lam : ℂ)⁻¹ := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [hLc]
    rw [hcoeff]

/-- `T₁(A)` is block-encodable (Proposition 1(i) + (iii), `eq:temp1`). -/
theorem isBlockEncodable_blockEncodedOneBody {N : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin N) (Fin N) ℝ) (lam : ι → ℝ) (u : ι → Fin N → ℝ)
    (hu : ∀ t, IsUnitVec (u t))
    (hA : A = ∑ t : ι, lam t • rankOneSymm (u t)) :
    IsBlockEncodable (blockEncodedOneBody N A (l1Norm lam)) := by
  rw [blockEncodedOneBody_eq_lcu A lam u hu hA]
  have hnorm : ∑ p : ι × Bool, ‖(lam p.1 : ℂ)‖ = 2 * l1Norm lam := by
    rw [Fintype.sum_prod_type]
    simp only [Complex.norm_real, Real.norm_eq_abs, Fintype.sum_bool, ← two_mul,
      ← Finset.mul_sum, l1Norm]
  have hsum : ∑ t : ι, ∑ σ : Bool, (lam t : ℂ) • rotatedUnitary N (u t) σ =
      ∑ p : ι × Bool, (lam p.1 : ℂ) • rotatedUnitary N (u p.1) p.2 :=
    (Fintype.sum_prod_type (fun p : ι × Bool ↦ (lam p.1 : ℂ) • rotatedUnitary N (u p.1) p.2)).symm
  rw [← hnorm, hsum]
  exact isBlockEncodable_linearCombination_fintype
    (fun p : ι × Bool ↦ rotatedUnitary N (u p.1) p.2)
    (fun p ↦ isBlockEncodable_of_mem_unitaryGroup (rotatedUnitary_mem_unitaryGroup N (hu p.1) p.2))
    (fun p ↦ (lam p.1 : ℂ))

/-- Block-encoded squared one-body operator `T₂(A) = 2 T₁(A)² - I` (`eqn:block-enc-one`). -/
noncomputable def blockEncodedTwoBodyTerm (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) (Λ : ℝ) :
    QubitOp (2 * N) :=
  (2 : ℂ) • (blockEncodedOneBody N A Λ * blockEncodedOneBody N A Λ) - 1

/-- Explicit expansion of `T₂(A)` (`eqn:block-enc-one`, lines 476–480). -/
theorem blockEncodedTwoBodyTerm_eq (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    blockEncodedTwoBodyTerm N A Λ =
      (((2 / Λ ^ 2 : ℝ) : ℂ)) •
        (oneBodyOp N A * oneBodyOp N A - (2 * A.trace : ℂ) • oneBodyOp N A +
          ((A.trace ^ 2 : ℝ) : ℂ) • (1 : QubitOp (2 * N))) - 1 := by
  rw [blockEncodedTwoBodyTerm, blockEncodedOneBody, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    smul_smul]
  have hcoeff : (2 : ℂ) * (Λ : ℂ)⁻¹ * (Λ : ℂ)⁻¹ = ((2 / Λ ^ 2 : ℝ) : ℂ) := by
    have hΛc : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
    field_simp [hΛc]
  rw [hcoeff]
  congr 2
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_pow]
  ring

/-- Cleared-denominator identity `(Λ² / 2) • T₂(A)` valid even when `Λ = 0` and `A = 0`. -/
theorem smul_blockEncodedTwoBodyTerm (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) (Λ : ℝ)
    (h : Λ ≠ 0 ∨ A = 0) :
    (((Λ ^ 2 / 2 : ℝ) : ℂ)) • blockEncodedTwoBodyTerm N A Λ =
      oneBodyOp N A * oneBodyOp N A - (2 * A.trace : ℂ) • oneBodyOp N A +
        ((A.trace ^ 2 - Λ ^ 2 / 2 : ℝ) : ℂ) • (1 : QubitOp (2 * N)) := by
  rcases h with hΛ | rfl
  · rw [blockEncodedTwoBodyTerm_eq N A hΛ, smul_sub, smul_smul]
    have hΛc : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ
    have h1 : ((Λ ^ 2 / 2 : ℝ) : ℂ) * ((2 / Λ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
      field_simp [hΛc]
    rw [h1, one_smul]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  · by_cases hΛ : Λ = 0
    · subst hΛ
      simp [blockEncodedTwoBodyTerm, blockEncodedOneBody]
    · rw [blockEncodedTwoBodyTerm_eq N 0 hΛ, smul_sub, smul_smul]
      have hΛc : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ
      have h1 : ((Λ ^ 2 / 2 : ℝ) : ℂ) * ((2 / Λ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
        field_simp [hΛc]
      rw [h1, one_smul]
      ext x y
      simp only [oneBodyOp_zero, Matrix.trace_zero, Matrix.zero_mul, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
        Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
      ring

/-- `T₂(A)` is block-encodable (Proposition 1(ii), `eqn:block-enc-one`). -/
theorem isBlockEncodable_blockEncodedTwoBodyTerm {N : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin N) (Fin N) ℝ) (hSymm : A.IsSymm)
    (lam : ι → ℝ) (u : ι → Fin N → ℝ)
    (hu : ∀ t, IsUnitVec (u t))
    (hA : A = ∑ t : ι, lam t • rankOneSymm (u t)) :
    IsBlockEncodable (blockEncodedTwoBodyTerm N A (l1Norm lam)) :=
  isBlockEncodable_chebyshevT2
    (isBlockEncodable_blockEncodedOneBody A lam u hu hA)
    (blockEncodedOneBody_isHermitian N hSymm (l1Norm lam))

/-- Trace-contraction identity (`main.tex` lines 501–505):
`∑_r (tr A_r) One(A_r) = One(i, j ↦ ∑_k g̃_{ijkk}(R))`. -/
theorem sum_trace_mul_oneBodyOp {N R : ℕ} (A : Fin R → Matrix (Fin N) (Fin N) ℝ) :
    ∑ r : Fin R, ((A r).trace : ℂ) • oneBodyOp N (A r) =
      oneBodyOp N (Matrix.of fun i j ↦ ∑ k : Fin N, reconstructedTensor A i j k k) := by
  simp only [oneBodyOp, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [Matrix.of_apply, reconstructedTensor, Matrix.trace, Matrix.diag_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Modified one-body matrix `h'_{ij} = h_{ij} + 2 ∑_k g_{ijkk}` (`main.tex` line 508). -/
def shiftedOneBodyMatrix {N : ℕ} (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ h i j + 2 * ∑ k : Fin N, g i j k k

/-- Entry evaluation of `shiftedOneBodyMatrix`. -/
@[simp]
theorem shiftedOneBodyMatrix_apply {N : ℕ} (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) (i j : Fin N) :
    shiftedOneBodyMatrix h g i j = h i j + 2 * ∑ k : Fin N, g i j k k := by
  simp [shiftedOneBodyMatrix]

/-- `h'` is symmetric whenever `h` is symmetric and `g` has 8-fold symmetry. -/
theorem shiftedOneBodyMatrix_isSymm {N : ℕ} {h : Matrix (Fin N) (Fin N) ℝ}
    {g : Fin N → Fin N → Fin N → Fin N → ℝ} (hh : h.IsSymm) (hg : HasEightfoldSymm g) :
    (shiftedOneBodyMatrix h g).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    simp only [shiftedOneBodyMatrix_apply, hh.apply i j]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ (hg.1 i j k k).symm

/-- Double-factorization scaling constant `λ_DF = ½ ∑_r Λ_r² + Λ_{-1}` (`eq:lambda_DF`). -/
noncomputable def lambdaDFOfNorms {R : ℕ} (ΛA : Fin R → ℝ) (Λh : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ r : Fin R, ΛA r ^ 2) + Λh

/-- Formula for `lambdaDFOfNorms`. -/
theorem lambdaDFOfNorms_eq {R : ℕ} (ΛA : Fin R → ℝ) (Λh : ℝ) :
    lambdaDFOfNorms ΛA Λh = (1 / 2 : ℝ) * (∑ r : Fin R, ΛA r ^ 2) + Λh := by
  simp [lambdaDFOfNorms]

/-- Constant energy offset accumulated in the double-factorization block encoding (`eq:temp2`). -/
noncomputable def dfConstTerm {N R : ℕ} (A : Fin R → Matrix (Fin N) (Fin N) ℝ)
    (h' : Matrix (Fin N) (Fin N) ℝ) (ΛA : Fin R → ℝ) : ℝ :=
  (∑ r : Fin R, ((A r).trace ^ 2 - ΛA r ^ 2 / 2)) - h'.trace

/-- Two-body LCU operator `T₃` (`eq:almost-tbt`, line 492). -/
noncomputable def blockEncodedTwoBodySum {N R : ℕ} (A : Fin R → Matrix (Fin N) (Fin N) ℝ)
    (ΛA : Fin R → ℝ) : QubitOp (2 * N) :=
  ((((1 / 2 : ℝ) * ∑ r : Fin R, ΛA r ^ 2 : ℝ) : ℂ)⁻¹) •
    ∑ r : Fin R, ((ΛA r ^ 2 / 2 : ℝ) : ℂ) • blockEncodedTwoBodyTerm N (A r) (ΛA r)

/-- `T₃` is block-encodable (Proposition 1(i), `eq:almost-tbt`). -/
theorem isBlockEncodable_blockEncodedTwoBodySum {N R : ℕ} {ι : Fin R → Type*}
    [∀ r, Fintype (ι r)]
    (A : Fin R → Matrix (Fin N) (Fin N) ℝ) (hSymm : ∀ r, (A r).IsSymm)
    (lamA : ∀ r, ι r → ℝ) (uA : ∀ r, ι r → Fin N → ℝ)
    (huA : ∀ r t, IsUnitVec (uA r t))
    (hDecompA : ∀ r, A r = ∑ t : ι r, lamA r t • rankOneSymm (uA r t)) :
    IsBlockEncodable (blockEncodedTwoBodySum A (fun r ↦ l1Norm (lamA r))) := by
  rw [blockEncodedTwoBodySum]
  have hnorm : ∑ r : Fin R, ‖((l1Norm (lamA r) ^ 2 / 2 : ℝ) : ℂ)‖ =
      (1 / 2 : ℝ) * ∑ r : Fin R, l1Norm (lamA r) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    ring
  rw [← hnorm]
  exact isBlockEncodable_linearCombination
    (fun r ↦ blockEncodedTwoBodyTerm N (A r) (l1Norm (lamA r)))
    (fun r ↦ isBlockEncodable_blockEncodedTwoBodyTerm (A r) (hSymm r) (lamA r) (uA r)
      (huA r) (hDecompA r))
    (fun r ↦ ((l1Norm (lamA r) ^ 2 / 2 : ℝ) : ℂ))

private theorem eq_zero_of_l1Norm_eq_zero {N : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin N) (Fin N) ℝ) (lam : ι → ℝ) (u : ι → Fin N → ℝ)
    (hA : A = ∑ t : ι, lam t • rankOneSymm (u t)) (h0 : l1Norm lam = 0) : A = 0 := by
  have hall : ∀ t : ι, lam t = 0 := fun t ↦
    abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp h0 t
      (Finset.mem_univ t))
  rw [hA]
  exact Finset.sum_eq_zero fun t _ ↦ by rw [hall t, zero_smul]

/-- Complete double-factorized block-encoding identity and existence (`eq:temp2`, `eq:lambda_DF`,
lines 520–541): given any rank-1 unit-vector decompositions of `A_0, ..., A_{R-1}` and
`h' = shiftedOneBodyMatrix h (reconstructedTensor A)` with `λ_DF > 0`, the rescaled shifted
Hamiltonian `λ_DF⁻¹ (H̃(R) + c I)` is block-encodable. -/
theorem isBlockEncodable_doubleFactorizedHamiltonian_of_decomps {N R : ℕ}
    {ι : Fin R → Type*} [∀ r, Fintype (ι r)] {ιh : Type*} [Fintype ιh]
    (h : Matrix (Fin N) (Fin N) ℝ)
    (A : Fin R → Matrix (Fin N) (Fin N) ℝ) (hSymm : ∀ r, (A r).IsSymm)
    (lamA : ∀ r, ι r → ℝ) (uA : ∀ r, ι r → Fin N → ℝ)
    (huA : ∀ r t, IsUnitVec (uA r t))
    (hDecompA : ∀ r, A r = ∑ t : ι r, lamA r t • rankOneSymm (uA r t))
    (lamH : ιh → ℝ) (uH : ιh → Fin N → ℝ)
    (huH : ∀ t, IsUnitVec (uH t))
    (hDecompH : shiftedOneBodyMatrix h (reconstructedTensor A) =
      ∑ t : ιh, lamH t • rankOneSymm (uH t)) :
    let ΛA := fun r ↦ l1Norm (lamA r)
    let Λh := l1Norm lamH
    let h' := shiftedOneBodyMatrix h (reconstructedTensor A)
    IsBlockEncodable
      ((((lambdaDFOfNorms ΛA Λh : ℝ) : ℂ)⁻¹) •
        (electronicHamiltonian N h (reconstructedTensor A) +
          (dfConstTerm A h' ΛA : ℂ) • (1 : QubitOp (2 * N)))) := by
  intro ΛA Λh h'
  let w₂ : ℝ := (1 / 2 : ℝ) * ∑ r : Fin R, ΛA r ^ 2
  have hw₂_nn : 0 ≤ w₂ := by positivity
  have hΛh_nn : 0 ≤ Λh := l1Norm_nonneg lamH
  have hT3_eq : ((w₂ : ℝ) : ℂ) • blockEncodedTwoBodySum A ΛA =
      ∑ r : Fin R, (oneBodyOp N (A r) * oneBodyOp N (A r) -
        (2 * (A r).trace : ℂ) • oneBodyOp N (A r) +
        (((A r).trace ^ 2 - ΛA r ^ 2 / 2 : ℝ) : ℂ) • (1 : QubitOp (2 * N))) := by
    have hterm : ∀ r : Fin R,
        ((ΛA r ^ 2 / 2 : ℝ) : ℂ) • blockEncodedTwoBodyTerm N (A r) (ΛA r) =
          oneBodyOp N (A r) * oneBodyOp N (A r) - (2 * (A r).trace : ℂ) • oneBodyOp N (A r) +
            (((A r).trace ^ 2 - ΛA r ^ 2 / 2 : ℝ) : ℂ) • (1 : QubitOp (2 * N)) := by
      intro r
      apply smul_blockEncodedTwoBodyTerm
      by_cases h0 : ΛA r = 0
      · exact Or.inr (eq_zero_of_l1Norm_eq_zero (A r) (lamA r) (uA r) (hDecompA r) h0)
      · exact Or.inl h0
    by_cases hw₂ : w₂ = 0
    · have hall0 : ∀ r : Fin R, ΛA r = 0 := by
        intro r
        have hsum0 : ∑ r : Fin R, ΛA r ^ 2 = 0 := by
          have hw₂' : (1 / 2 : ℝ) * ∑ r : Fin R, ΛA r ^ 2 = 0 := hw₂
          linarith
        have hsq0 : ΛA r ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum0 r (Finset.mem_univ r)
        exact sq_eq_zero_iff.mp hsq0
      rw [hw₂, Complex.ofReal_zero, zero_smul]
      symm
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hAr0 : A r = 0 := eq_zero_of_l1Norm_eq_zero (A r) (lamA r) (uA r) (hDecompA r) (hall0 r)
      simp [hAr0, hall0 r]
    · rw [blockEncodedTwoBodySum, smul_smul]
      have hw₂c : (w₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw₂
      have hinv : (w₂ : ℂ) * (w₂ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hw₂c
      change ((w₂ : ℂ) * (w₂ : ℂ)⁻¹) • _ = _
      rw [hinv, one_smul]
      exact Finset.sum_congr rfl fun r _ ↦ hterm r
  have hT1_eq : ((Λh : ℝ) : ℂ) • blockEncodedOneBody N h' Λh =
      oneBodyOp N h' - (h'.trace : ℂ) • (1 : QubitOp (2 * N)) := by
    by_cases h0 : Λh = 0
    · have hh'0 : h' = 0 := eq_zero_of_l1Norm_eq_zero h' lamH uH hDecompH h0
      simp [h0, hh'0]
    · rw [blockEncodedOneBody, smul_smul]
      have h0c : (Λh : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
      rw [mul_inv_cancel₀ h0c, one_smul]
  have hone_h' : oneBodyOp N h' =
      oneBodyOp N h + (2 : ℂ) • ∑ r : Fin R, ((A r).trace : ℂ) • oneBodyOp N (A r) := by
    have hmat : h' = h + (2 : ℝ) • Matrix.of fun i j ↦
        ∑ k : Fin N, reconstructedTensor A i j k k := by
      ext i j
      simp [h', shiftedOneBodyMatrix_apply]
    rw [hmat, oneBodyOp_add, oneBodyOp_smul, Complex.ofReal_ofNat, ← sum_trace_mul_oneBodyOp]
  have hcomb : ((w₂ : ℝ) : ℂ) • blockEncodedTwoBodySum A ΛA +
      ((Λh : ℝ) : ℂ) • blockEncodedOneBody N h' Λh =
      electronicHamiltonian N h (reconstructedTensor A) +
        (dfConstTerm A h' ΛA : ℂ) • (1 : QubitOp (2 * N)) := by
    rw [hT3_eq, hT1_eq, hone_h', singleFactorizedHamiltonian_eq]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul,
      dfConstTerm, Complex.ofReal_sub, Complex.ofReal_sum]
    have h2sum : (2 : ℂ) • ∑ r : Fin R, ((A r).trace : ℂ) • oneBodyOp N (A r) =
        ∑ r : Fin R, (2 * (A r).trace : ℂ) • oneBodyOp N (A r) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [smul_smul]
    rw [h2sum]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  let ops : Fin 2 → QubitOp (2 * N) := ![blockEncodedTwoBodySum A ΛA, blockEncodedOneBody N h' Λh]
  let coeffs : Fin 2 → ℂ := ![(w₂ : ℂ), (Λh : ℂ)]
  have hops : ∀ j : Fin 2, IsBlockEncodable (ops j) := fun j ↦ by
    fin_cases j
    · exact isBlockEncodable_blockEncodedTwoBodySum A hSymm lamA uA huA hDecompA
    · exact isBlockEncodable_blockEncodedOneBody h' lamH uH huH hDecompH
  have hnorm2 : ∑ j : Fin 2, ‖coeffs j‖ = lambdaDFOfNorms ΛA Λh := by
    simp only [Fin.sum_univ_two, coeffs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw₂_nn, abs_of_nonneg hΛh_nn,
      lambdaDFOfNorms, w₂]
  have hsum2 : ∑ j : Fin 2, coeffs j • ops j =
      electronicHamiltonian N h (reconstructedTensor A) +
        (dfConstTerm A h' ΛA : ℂ) • (1 : QubitOp (2 * N)) := by
    simp only [Fin.sum_univ_two, coeffs, ops, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hcomb
  rw [← hnorm2, ← hsum2]
  exact isBlockEncodable_linearCombination ops hops coeffs

/-- Nuclear-norm double-factorized block-encoding theorem (Sections 2.2, 3, and Appendix A):
for any symmetric `h` and symmetric `A_0, ..., A_{R-1}` reconstructing `g = g̃(R)`, using the
optimal eigenvalue decompositions of `A_r` and `h'`, the rescaled shifted Hamiltonian
`(H + c I) / λ_DF` with `λ_DF = ½ ∑_r ‖A_r‖_nuc² + ‖h'‖_nuc` is block-encodable. -/
theorem isBlockEncodable_doubleFactorizedHamiltonian_nuclearNorm {N R : ℕ}
    (h : Matrix (Fin N) (Fin N) ℝ) (hh : h.IsSymm)
    (A : Fin R → Matrix (Fin N) (Fin N) ℝ) (hA : ∀ r, (A r).IsSymm) :
    let ΛA := fun r ↦ Matrix.OrderedSVD.nuclearNorm (A r)
    let h' := shiftedOneBodyMatrix h (reconstructedTensor A)
    let Λh := Matrix.OrderedSVD.nuclearNorm h'
    IsBlockEncodable
      ((((lambdaDFOfNorms ΛA Λh : ℝ) : ℂ)⁻¹) •
        (electronicHamiltonian N h (reconstructedTensor A) +
          (dfConstTerm A h' ΛA : ℂ) • (1 : QubitOp (2 * N)))) := by
  intro ΛA h' Λh
  have hh' : h'.IsSymm :=
    shiftedOneBodyMatrix_isSymm hh (reconstructedTensor_hasEightfoldSymm A hA)
  choose lamA uA huA _ hDecompA hNormA using
    fun r ↦ exists_eigvalDecomp_achieving_nuclearNorm (hA r)
  obtain ⟨lamH, uH, huH, _, hDecompH, hNormH⟩ := exists_eigvalDecomp_achieving_nuclearNorm hh'
  have hmain := isBlockEncodable_doubleFactorizedHamiltonian_of_decomps h A hA lamA uA huA
    hDecompA lamH uH huH hDecompH
  have hEqA : (fun r ↦ l1Norm (lamA r)) = ΛA := funext fun r ↦ hNormA r
  have hEqH : l1Norm lamH = Λh := hNormH
  simpa only [hEqA, hEqH] using hmain

end Papers.arxiv_2412_01338
