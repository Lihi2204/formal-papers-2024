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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
public import Papers.arxiv_2412_01338.DoubleFactorization

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetry-Shifted Hamiltonians, Joint Optimization, and End-to-End Block Encoding (Sections 4 & 5)

This module formalizes Section 4 (`sec:symm-shift`, `eq:Htilde_form`, `problem2`,
`main.tex` lines 561–604) and Section 5 (`sec:implementation`,
`eqn:err_and_lambda`, lines 606–625) of `arXiv:2412.01338`, combining block-invariant symmetry
shifts (BLISS) with double factorization and nuclear-norm optimality, together with a concrete
non-degenerate `N = 2` electronic Hamiltonian witness demonstrating joint satisfiability and strict
reduction of the block-encoding scaling constant `λ`.

## Main definitions

* `Papers.arxiv_2412_01338.symmetryShiftedHamiltonian`:
  `H̃ = H + (One(ξ) + κ I) (N_e - n_e I)` (`main.tex` line 567).
* `Papers.arxiv_2412_01338.shiftedConst`, `shiftedOneBody`, `shiftedTwoBody`:
  canonical shifted coefficients `c̃`, `h̃_{ij}`, `g̃_{ijkl}` (`eq:Htilde_form`, lines 574–584).
* `Papers.arxiv_2412_01338.factorizationErr`, `dfScalingConstant`, `totalObjective`:
  `Err(κ, ξ, A)`, `λ(κ, ξ, A)`, and `Total(κ, ξ, A)` (`eqn:err_and_lambda`, lines 609–618).
* `Papers.arxiv_2412_01338.matricizeTensor`: `(N × N) × (N × N)` matricization of `g_{ijkl}`
  (line 620).

## Main results

* `Papers.arxiv_2412_01338.symmetryShiftedHamiltonian_isHermitian` and
  `Papers.arxiv_2412_01338.symmetryShiftedHamiltonian_eq_on_sector`: Hermiticity of `H̃` and
  agreement `H̃ ψ = H ψ` on every `n_e`-electron state `ψ` (`(N_e - n_e I) ψ = 0`).
* `Papers.arxiv_2412_01338.symmetrized_excitation_mul_numberShift`: symmetrized orbital-shift
  identity (line 570, with orbital sum index `r = 0, ..., N - 1`).
* `Papers.arxiv_2412_01338.shiftedOneBody_isSymm`,
  `Papers.arxiv_2412_01338.shiftedTwoBody_hasEightfoldSymm`, and
  `Papers.arxiv_2412_01338.symmetryShiftedHamiltonian_eq_canonical`: preservation of 8-fold
  symmetry and exact canonical form (`eq:Htilde_form`).
* `Papers.arxiv_2412_01338.exists_standardDF_initialization`: standard double-factorization
  PSD eigendecomposition initialization `A_{rij} = √d_r V_{rij}` yielding symmetric `A_r` and
  `Err(0, 0, A) = 0` (lines 619–622).
* `Papers.arxiv_2412_01338.exists_blockEncoding_symmetryShifted_doubleFactorized`:
  end-to-end block encoding of the symmetry-shifted double-factorized Hamiltonian at scaling
  constant `λ(κ, ξ, A)`.
* `Papers.arxiv_2412_01338.witness_twoOrbital_joint_and_strict_reduction`: concrete
  non-degenerate `N = 2` (`4`-qubit, `n_e = 2`) witness satisfying all main-theorem hypotheses
  and achieving strict scaling-constant reduction `λ_shifted = 4 < 14 = λ_unshifted`.
-/

public section

namespace Papers.arxiv_2412_01338

open scoped Matrix

/-- Symmetry-shifted electronic Hamiltonian
`H̃ = H + (∑_{ijσ} ξ_{ij} a_{iσ}† a_{jσ} + κ I) (N_e - n_e I)` (`main.tex` line 567). -/
noncomputable def symmetryShiftedHamiltonian (N : ℕ) (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) (κ : ℝ) (ξ : Matrix (Fin N) (Fin N) ℝ)
    (n_e : ℝ) : QubitOp (2 * N) :=
  electronicHamiltonian N h g +
    (oneBodyOp N ξ + (κ : ℂ) • (1 : QubitOp (2 * N))) *
      (numberOp N - (n_e : ℂ) • (1 : QubitOp (2 * N)))

/-- The symmetry-shifted Hamiltonian `H̃` is Hermitian whenever `h` and `ξ` are symmetric and `g`
has 8-fold symmetry (`main.tex` line 565). -/
theorem symmetryShiftedHamiltonian_isHermitian (N : ℕ) {h : Matrix (Fin N) (Fin N) ℝ}
    {g : Fin N → Fin N → Fin N → Fin N → ℝ} (hh : h.IsSymm) (hg : HasEightfoldSymm g)
    (κ n_e : ℝ) {ξ : Matrix (Fin N) (Fin N) ℝ} (hξ : ξ.IsSymm) :
    (symmetryShiftedHamiltonian N h g κ ξ n_e).IsHermitian := by
  let B : QubitOp (2 * N) := oneBodyOp N ξ + (κ : ℂ) • (1 : QubitOp (2 * N))
  let S : QubitOp (2 * N) := numberOp N - (n_e : ℂ) • (1 : QubitOp (2 * N))
  have hB : B.IsHermitian := by
    dsimp only [B]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, (oneBodyOp_isHermitian N hξ).eq,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  have hS : S.IsHermitian := by
    dsimp only [S]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, (numberOp_isHermitian N).eq,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  have hBS : B * S = S * B := by
    simp only [B, S, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, oneBodyOp_comm_numberOp]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [Matrix.IsHermitian, symmetryShiftedHamiltonian, Matrix.conjTranspose_add,
    (electronicHamiltonian_isHermitian N hh hg).eq, Matrix.conjTranspose_mul, hS.eq, hB.eq, ← hBS]

/-- On any `n_e`-electron state `ψ` (`N_e ψ = n_e ψ`), the symmetry-shifted Hamiltonian `H̃` agrees
with `H`: `H̃ ψ = H ψ` (`main.tex` lines 323, 563). -/
theorem symmetryShiftedHamiltonian_eq_on_sector (N : ℕ) (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) (κ : ℝ) (ξ : Matrix (Fin N) (Fin N) ℝ)
    (n_e : ℝ) {ψ : QubitState (2 * N) → ℂ} (hψ : numberOp N *ᵥ ψ = (n_e : ℂ) • ψ) :
    symmetryShiftedHamiltonian N h g κ ξ n_e *ᵥ ψ = electronicHamiltonian N h g *ᵥ ψ := by
  have hshift : (numberOp N - (n_e : ℂ) • (1 : QubitOp (2 * N))) *ᵥ ψ = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hψ, sub_self]
  rw [symmetryShiftedHamiltonian, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hshift,
    Matrix.mulVec_zero, add_zero]

/-- Symmetrized orbital-excitation shift identity (`main.tex` line 570, with orbital sum index
`r = 0, ..., N - 1` matching `N_e = ∑_{r=0}^{N-1} E_{rr}`):
`(E_{ij} + E_{ji})(N_e - n_e I) = -n_e E_{ij} - n_e E_{ji} + ½ ∑_r (E_{ij}E_{rr} + E_{ji}E_{rr} +`
`E_{rr}E_{ij} + E_{rr}E_{ji})`. -/
theorem symmetrized_excitation_mul_numberShift (N : ℕ) (i j : Fin N) (n_e : ℝ) :
    (orbitalExcitation N i j + orbitalExcitation N j i) *
        (numberOp N - (n_e : ℂ) • (1 : QubitOp (2 * N))) =
      ((-n_e : ℝ) : ℂ) • orbitalExcitation N i j + ((-n_e : ℝ) : ℂ) • orbitalExcitation N j i +
        ∑ r : Fin N, (1 / 2 : ℂ) •
          (orbitalExcitation N i j * orbitalExcitation N r r +
           orbitalExcitation N j i * orbitalExcitation N r r +
           orbitalExcitation N r r * orbitalExcitation N i j +
           orbitalExcitation N r r * orbitalExcitation N j i) := by
  have hsum : ∑ r : Fin N, (1 / 2 : ℂ) •
      (orbitalExcitation N i j * orbitalExcitation N r r +
       orbitalExcitation N j i * orbitalExcitation N r r +
       orbitalExcitation N r r * orbitalExcitation N i j +
       orbitalExcitation N r r * orbitalExcitation N j i) =
      (1 / 2 : ℂ) • (orbitalExcitation N i j * numberOp N +
        orbitalExcitation N j i * numberOp N +
        numberOp N * orbitalExcitation N i j +
        numberOp N * orbitalExcitation N j i) := by
    rw [← Finset.smul_sum, numberOp_eq_sum_orbital]
    congr 1
    simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [hsum, ← orbitalExcitation_comm_numberOp N i j, ← orbitalExcitation_comm_numberOp N j i]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_neg]
  ring

/-- Shifted constant energy term `c̃ = -κ n_e` (`eq:Htilde_form`, line 575). -/
def shiftedConst (κ n_e : ℝ) : ℝ := -(κ * n_e)

/-- Shifted one-body matrix `h̃_{ij} = h_{ij} - n_e ξ_{ij} + κ δ_{ij}` (`main.tex` line 582). -/
def shiftedOneBody {N : ℕ} (h : Matrix (Fin N) (Fin N) ℝ) (κ : ℝ)
    (ξ : Matrix (Fin N) (Fin N) ℝ) (n_e : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ h i j - n_e * ξ i j + if i = j then κ else 0

/-- Entry evaluation of `shiftedOneBody`. -/
@[simp]
theorem shiftedOneBody_apply {N : ℕ} (h : Matrix (Fin N) (Fin N) ℝ) (κ : ℝ)
    (ξ : Matrix (Fin N) (Fin N) ℝ) (n_e : ℝ) (i j : Fin N) :
    shiftedOneBody h κ ξ n_e i j = h i j - n_e * ξ i j + if i = j then κ else 0 := by
  simp [shiftedOneBody]

/-- Shifted two-body tensor `g̃_{ijkl} = g_{ijkl} + ½ (ξ_{ij} δ_{kl} + δ_{ij} ξ_{kl})`
(`main.tex` line 583). -/
noncomputable def shiftedTwoBody {N : ℕ} (g : Fin N → Fin N → Fin N → Fin N → ℝ)
    (ξ : Matrix (Fin N) (Fin N) ℝ) (i j k l : Fin N) : ℝ :=
  g i j k l + (1 / 2 : ℝ) *
    (ξ i j * (if k = l then 1 else 0) + (if i = j then 1 else 0) * ξ k l)

/-- Entry evaluation of `shiftedTwoBody`. -/
@[simp]
theorem shiftedTwoBody_apply {N : ℕ} (g : Fin N → Fin N → Fin N → Fin N → ℝ)
    (ξ : Matrix (Fin N) (Fin N) ℝ) (i j k l : Fin N) :
    shiftedTwoBody g ξ i j k l =
      g i j k l + (1 / 2 : ℝ) *
        (ξ i j * (if k = l then 1 else 0) + (if i = j then 1 else 0) * ξ k l) := by
  simp [shiftedTwoBody]

/-- Zero symmetry shift leaves `h` unchanged. -/
@[simp]
theorem shiftedOneBody_zero {N : ℕ} (h : Matrix (Fin N) (Fin N) ℝ) (n_e : ℝ) :
    shiftedOneBody h 0 0 n_e = h := by
  ext i j; simp

/-- Zero symmetry shift leaves `g` unchanged. -/
@[simp]
theorem shiftedTwoBody_zero {N : ℕ} (g : Fin N → Fin N → Fin N → Fin N → ℝ) :
    shiftedTwoBody g 0 = g := by
  funext i j k l; simp

/-- `h̃` is symmetric whenever `h` and `ξ` are symmetric. -/
theorem shiftedOneBody_isSymm {N : ℕ} {h : Matrix (Fin N) (Fin N) ℝ} (hh : h.IsSymm)
    (κ n_e : ℝ) {ξ : Matrix (Fin N) (Fin N) ℝ} (hξ : ξ.IsSymm) :
    (shiftedOneBody h κ ξ n_e).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    simp only [shiftedOneBody_apply, hh.apply i j, hξ.apply i j, eq_comm]

/-- `g̃` preserves 8-fold orbital-permutation symmetry whenever `g` has 8-fold symmetry and `ξ` is
symmetric (`main.tex` lines 569, 583). -/
theorem shiftedTwoBody_hasEightfoldSymm {N : ℕ} {g : Fin N → Fin N → Fin N → Fin N → ℝ}
    (hg : HasEightfoldSymm g) {ξ : Matrix (Fin N) (Fin N) ℝ} (hξ : ξ.IsSymm) :
    HasEightfoldSymm (shiftedTwoBody g ξ) := by
  rw [hasEightfoldSymm_iff] at hg ⊢
  refine ⟨fun i j k l ↦ ?_, fun i j k l ↦ ?_, fun i j k l ↦ ?_⟩
  · simp only [shiftedTwoBody_apply, hg.1 i j k l, hξ.apply i j, eq_comm (a := i) (b := j)]
  · simp only [shiftedTwoBody_apply, hg.2.1 i j k l, hξ.apply k l, eq_comm (a := k) (b := l)]
  · simp only [shiftedTwoBody_apply, hg.2.2 i j k l]
    ring

/-- Canonical electronic-Hamiltonian representation of the symmetry-shifted Hamiltonian
(`eq:Htilde_form`, lines 574–584):
`H̃ = c̃ I + One(h̃) + ∑_{ijkl} g̃_{ijkl} E_{ij} E_{kl}`. -/
theorem symmetryShiftedHamiltonian_eq_canonical (N : ℕ) (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) (κ : ℝ) (ξ : Matrix (Fin N) (Fin N) ℝ)
    (n_e : ℝ) :
    symmetryShiftedHamiltonian N h g κ ξ n_e =
      (shiftedConst κ n_e : ℂ) • (1 : QubitOp (2 * N)) +
        electronicHamiltonian N (shiftedOneBody h κ ξ n_e) (shiftedTwoBody g ξ) := by
  have hone_shift : oneBodyOp N (shiftedOneBody h κ ξ n_e) =
      oneBodyOp N h - (n_e : ℂ) • oneBodyOp N ξ + (κ : ℂ) • numberOp N := by
    have hmat : shiftedOneBody h κ ξ n_e = h + (-n_e) • ξ + κ • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      ext i j
      simp [shiftedOneBody_apply, Matrix.one_apply, sub_eq_add_neg]
    rw [hmat, oneBodyOp_add, oneBodyOp_add, oneBodyOp_smul, oneBodyOp_smul, oneBodyOp_one,
      Complex.ofReal_neg, neg_smul, sub_eq_add_neg]
  have htwo_left : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      ((ξ i j * (if k = l then (1 : ℝ) else 0) : ℝ) : ℂ) •
        (orbitalExcitation N i j * orbitalExcitation N k l) =
      oneBodyOp N ξ * numberOp N := by
    rw [oneBodyOp_eq_sum, numberOp_eq_sum_orbital, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk; simp [Ne.symm hlk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htwo_right : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      (((if i = j then (1 : ℝ) else 0) * ξ k l : ℝ) : ℂ) •
        (orbitalExcitation N i j * orbitalExcitation N k l) =
      numberOp N * oneBodyOp N ξ := by
    rw [numberOp_eq_sum_orbital, oneBodyOp_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp
    · intro j _ hji
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htwo_shift :
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (shiftedTwoBody g ξ i j k l : ℂ) • (orbitalExcitation N i j * orbitalExcitation N k l) =
      (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (g i j k l : ℂ) • (orbitalExcitation N i j * orbitalExcitation N k l)) +
        oneBodyOp N ξ * numberOp N := by
    have hsplit : ∀ i j k l : Fin N,
        (shiftedTwoBody g ξ i j k l : ℂ) • (orbitalExcitation N i j * orbitalExcitation N k l) =
          (g i j k l : ℂ) • (orbitalExcitation N i j * orbitalExcitation N k l) +
          (1 / 2 : ℂ) • (((ξ i j * (if k = l then (1 : ℝ) else 0) : ℝ) : ℂ) •
              (orbitalExcitation N i j * orbitalExcitation N k l)) +
          (1 / 2 : ℂ) • ((((if i = j then (1 : ℝ) else 0) * ξ k l : ℝ) : ℂ) •
              (orbitalExcitation N i j * orbitalExcitation N k l)) := by
      intro i j k l
      rw [shiftedTwoBody_apply, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_add]
      rw [smul_smul, smul_smul, ← add_smul, ← add_smul]
      congr 1
      push_cast
      ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.smul_sum, htwo_left, htwo_right,
      ← oneBodyOp_comm_numberOp]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [symmetryShiftedHamiltonian, electronicHamiltonian_eq, electronicHamiltonian_eq, hone_shift,
    htwo_shift, shiftedConst]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_neg, Complex.ofReal_mul]
  ring

/-! ### Parametrized optimization functionals and PSD initialization (Section 5) -/

/-- Squared Frobenius residual `Err(κ, ξ, A) = ∑_{ijkl} (g̃_{ijkl} - ∑_r A_{rij} A_{rkl})²`
(`eqn:err_and_lambda`, line 611). -/
noncomputable def factorizationErr {N R : ℕ} (g : Fin N → Fin N → Fin N → Fin N → ℝ)
    (ξ : Matrix (Fin N) (Fin N) ℝ) (A : Fin R → Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
    (shiftedTwoBody g ξ i j k l - reconstructedTensor A i j k l) ^ 2

/-- `Err(κ, ξ, A)` is nonnegative. -/
theorem factorizationErr_nonneg {N R : ℕ} (g : Fin N → Fin N → Fin N → Fin N → ℝ)
    (ξ : Matrix (Fin N) (Fin N) ℝ) (A : Fin R → Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ factorizationErr g ξ A := by
  rw [factorizationErr]
  refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `Err(κ, ξ, A)` equals the squared Frobenius norm of the shifted residual tensor. -/
theorem factorizationErr_eq_frobeniusNorm4_sq {N R : ℕ}
    (g : Fin N → Fin N → Fin N → Fin N → ℝ)
    (ξ : Matrix (Fin N) (Fin N) ℝ) (A : Fin R → Matrix (Fin N) (Fin N) ℝ) :
    factorizationErr g ξ A = frobeniusNorm4 (tensorResidual (shiftedTwoBody g ξ) A) ^ 2 := by
  rw [factorizationErr, frobeniusNorm4_sq]
  simp only [tensorResidual_apply]

/-- `Err(κ, ξ, A) = 0` if and only if `A` reconstructs `g̃` exactly (`main.tex` line 615). -/
theorem factorizationErr_eq_zero_iff {N R : ℕ} (g : Fin N → Fin N → Fin N → Fin N → ℝ)
    (ξ : Matrix (Fin N) (Fin N) ℝ) (A : Fin R → Matrix (Fin N) (Fin N) ℝ) :
    factorizationErr g ξ A = 0 ↔ shiftedTwoBody g ξ = reconstructedTensor A := by
  constructor
  · intro h0
    rw [factorizationErr] at h0
    funext i j k l
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h0 i
      (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hj k (Finset.mem_univ k)
    have hl := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hk l (Finset.mem_univ l)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hl)
  · intro heq
    rw [factorizationErr, heq]
    simp

/-- Parametrized double-factorization block-encoding scaling constant
`λ(κ, ξ, A) = ½ ∑_r ‖A_r‖_nuc² + ‖h̃'‖_nuc` (`eqn:err_and_lambda`, line 612). -/
noncomputable def dfScalingConstant {N R : ℕ} (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) (κ : ℝ) (ξ : Matrix (Fin N) (Fin N) ℝ)
    (n_e : ℝ) (A : Fin R → Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  lambdaDFOfNorms (fun r ↦ Matrix.OrderedSVD.nuclearNorm (A r))
    (Matrix.OrderedSVD.nuclearNorm
      (shiftedOneBodyMatrix (shiftedOneBody h κ ξ n_e) (shiftedTwoBody g ξ)))

/-- `λ(κ, ξ, A)` is nonnegative. -/
theorem dfScalingConstant_nonneg {N R : ℕ} (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) (κ : ℝ) (ξ : Matrix (Fin N) (Fin N) ℝ)
    (n_e : ℝ) (A : Fin R → Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ dfScalingConstant h g κ ξ n_e A := by
  rw [dfScalingConstant, lambdaDFOfNorms_eq]
  have h1 : 0 ≤ ∑ r : Fin R, (Matrix.OrderedSVD.nuclearNorm (A r)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 := Matrix.OrderedSVD.nuclearNorm_nonneg
    (shiftedOneBodyMatrix (shiftedOneBody h κ ξ n_e) (shiftedTwoBody g ξ))
  linarith

/-- Combined optimization cost function `Total(κ, ξ, A) = C_approx Err(κ, ξ, A) + λ(κ, ξ, A)`
(`main.tex` line 617). -/
noncomputable def totalObjective {N R : ℕ} (C_approx : ℝ) (h : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) (κ : ℝ) (ξ : Matrix (Fin N) (Fin N) ℝ)
    (n_e : ℝ) (A : Fin R → Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  C_approx * factorizationErr g ξ A + dfScalingConstant h g κ ξ n_e A

/-- Matricization of the 4-index two-body tensor `g_{ijkl}` into an `(N × N) × (N × N)` real
matrix `G_{(i,j),(k,l)} = g_{ijkl}` (`main.tex` line 620). -/
def matricizeTensor {N : ℕ} (g : Fin N → Fin N → Fin N → Fin N → ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  Matrix.of fun p q ↦ g p.1 p.2 q.1 q.2

/-- Standard double-factorization initialization (`main.tex` lines 619–622): if `g` has 8-fold
symmetry and its `N² × N²` matricization `G` is positive semidefinite, then the spectral
initialization `A_{rij} = √d_r V_{rij}` yields `N²` symmetric `N × N` matrices achieving
`reconstructedTensor A = g` (and hence `Err(0, 0, A) = 0`). -/
theorem exists_standardDF_initialization {N : ℕ}
    (g : Fin N → Fin N → Fin N → Fin N → ℝ) (hg : HasEightfoldSymm g)
    (hpsd : (matricizeTensor g).PosSemidef) :
    ∃ A : Fin (N * N) → Matrix (Fin N) (Fin N) ℝ,
      (∀ r, (A r).IsSymm) ∧
      reconstructedTensor A = g ∧
      factorizationErr g 0 A = 0 := by
  have hH : (matricizeTensor g).IsHermitian := hpsd.isHermitian
  let e : Fin (N * N) ≃ Fin N × Fin N := finProdFinEquiv.symm
  let U : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
    (hH.eigenvectorUnitary : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ)
  let d : Fin N × Fin N → ℝ := hH.eigenvalues
  have hd_nn : ∀ p, 0 ≤ d p := hpsd.eigenvalues_nonneg
  let A : Fin (N * N) → Matrix (Fin N) (Fin N) ℝ := fun r ↦
    Matrix.of fun i j ↦ Real.sqrt (d (e r)) * U (i, j) (e r)
  have hspec : matricizeTensor g = U * Matrix.diagonal d * Uᵀ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hH.spectral_theorem
  have hUtU : Uᵀ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hGU : matricizeTensor g * U = U * Matrix.diagonal d := by
    calc matricizeTensor g * U
        = U * Matrix.diagonal d * (Uᵀ * U) := by rw [hspec]; simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d := by rw [hUtU, Matrix.mul_one]
  have hG_eig : ∀ (p : Fin N × Fin N) (i j : Fin N),
      ∑ q : Fin N × Fin N, g i j q.1 q.2 * U q p = d p * U (i, j) p := by
    intro p i j
    have hij := congrFun (congrFun hGU (i, j)) p
    simp only [Matrix.mul_apply, matricizeTensor, Matrix.of_apply, Matrix.diagonal_apply] at hij
    rw [hij, Finset.sum_eq_single p]
    · simp [mul_comm]
    · intro q _ hqp; simp [hqp]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hA_symm : ∀ r : Fin (N * N), (A r).IsSymm := by
    intro r
    refine Matrix.IsSymm.ext fun i j ↦ ?_
    simp only [A, Matrix.of_apply]
    by_cases hd0 : d (e r) = 0
    · simp [hd0]
    · have h1 := hG_eig (e r) j i
      have h2 := hG_eig (e r) i j
      have hsum_eq : ∑ q : Fin N × Fin N, g j i q.1 q.2 * U q (e r) =
          ∑ q : Fin N × Fin N, g i j q.1 q.2 * U q (e r) := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [(hasEightfoldSymm_iff.mp hg).1 i j q.1 q.2]
      have hmul_eq : d (e r) * U (j, i) (e r) = d (e r) * U (i, j) (e r) := by
        rw [← h1, hsum_eq, h2]
      have hU_eq : U (j, i) (e r) = U (i, j) (e r) := mul_left_cancel₀ hd0 hmul_eq
      rw [hU_eq]
  have hrecon : reconstructedTensor A = g := by
    funext i j k l
    have hentry := congrFun (congrFun hspec (i, j)) (k, l)
    simp only [matricizeTensor, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply] at hentry
    have hinner : ∀ p : Fin N × Fin N,
        (∑ q : Fin N × Fin N, U (i, j) q * if q = p then d q else 0) * U (k, l) p =
          d p * U (i, j) p * U (k, l) p := by
      intro p
      rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte]; ring
      · intro q _ hqp; simp [hqp]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner] at hentry
    rw [reconstructedTensor_apply, hentry]
    refine Fintype.sum_equiv e _ _ fun r ↦ ?_
    simp only [A, Matrix.of_apply]
    have hsq : Real.sqrt (d (e r)) * Real.sqrt (d (e r)) = d (e r) := Real.mul_self_sqrt (hd_nn _)
    calc Real.sqrt (d (e r)) * U (i, j) (e r) * (Real.sqrt (d (e r)) * U (k, l) (e r))
        = (Real.sqrt (d (e r)) * Real.sqrt (d (e r))) * U (i, j) (e r) * U (k, l) (e r) := by ring
      _ = d (e r) * U (i, j) (e r) * U (k, l) (e r) := by rw [hsq]
  refine ⟨A, hA_symm, hrecon, ?_⟩
  rw [factorizationErr_eq_zero_iff, shiftedTwoBody_zero, hrecon]

/-! ### Main End-to-End Symmetry-Shifted Double-Factorized Block-Encoding Theorem -/

/-- End-to-end symmetry-shifted double-factorization block-encoding theorem (Sections 2–4 and
Appendix A of `arXiv:2412.01338`): given a symmetric one-body matrix `h`, an 8-fold symmetric
two-body tensor `g`, symmetry-shift parameters `(κ, ξ)` with `ξ` symmetric, electron count `n_e`,
and symmetric matrices `A_0, ..., A_{R-1}` achieving `Err(κ, ξ, A) = 0`, there exists a real
constant energy shift `c_tot` such that:
1. `B := λ(κ, ξ, A)⁻¹ (H̃ + c_tot I)` is block-encodable (`IsBlockEncodable B`);
2. on every `n_e`-electron state `ψ` (`N_e ψ = n_e ψ`), `B` acts identically to
   `λ(κ, ξ, A)⁻¹ (H + c_tot I)`. -/
theorem exists_blockEncoding_symmetryShifted_doubleFactorized {N R : ℕ}
    (h : Matrix (Fin N) (Fin N) ℝ) (hh : h.IsSymm)
    (g : Fin N → Fin N → Fin N → Fin N → ℝ)
    (κ n_e : ℝ) (ξ : Matrix (Fin N) (Fin N) ℝ) (hξ : ξ.IsSymm)
    (A : Fin R → Matrix (Fin N) (Fin N) ℝ) (hA : ∀ r, (A r).IsSymm)
    (herr : factorizationErr g ξ A = 0) :
    ∃ c_tot : ℝ,
      let lam := dfScalingConstant h g κ ξ n_e A
      let B := ((lam : ℝ) : ℂ)⁻¹ •
        (symmetryShiftedHamiltonian N h g κ ξ n_e + (c_tot : ℂ) • (1 : QubitOp (2 * N)))
      IsBlockEncodable B ∧
      (∀ ψ : QubitState (2 * N) → ℂ,
        numberOp N *ᵥ ψ = (n_e : ℂ) • ψ →
        B *ᵥ ψ = ((lam : ℝ) : ℂ)⁻¹ •
          ((electronicHamiltonian N h g + (c_tot : ℂ) • (1 : QubitOp (2 * N))) *ᵥ ψ)) := by
  have hrecon : shiftedTwoBody g ξ = reconstructedTensor A :=
    (factorizationErr_eq_zero_iff g ξ A).mp herr
  let hShift := shiftedOneBody h κ ξ n_e
  have hhShift : hShift.IsSymm := shiftedOneBody_isSymm hh κ n_e hξ
  let ΛA : Fin R → ℝ := fun r ↦ Matrix.OrderedSVD.nuclearNorm (A r)
  let hShift' := shiftedOneBodyMatrix hShift (reconstructedTensor A)
  let c_tot : ℝ := dfConstTerm A hShift' ΛA - shiftedConst κ n_e
  refine ⟨c_tot, ?_, ?_⟩
  · have hbe := isBlockEncodable_doubleFactorizedHamiltonian_nuclearNorm hShift hhShift A hA
    have hlam_eq : dfScalingConstant h g κ ξ n_e A =
        lambdaDFOfNorms ΛA (Matrix.OrderedSVD.nuclearNorm hShift') := by
      simp only [dfScalingConstant, hrecon, hShift, hShift', ΛA]
    have hH_eq : symmetryShiftedHamiltonian N h g κ ξ n_e + (c_tot : ℂ) • (1 : QubitOp (2 * N)) =
        electronicHamiltonian N hShift (reconstructedTensor A) +
          (dfConstTerm A hShift' ΛA : ℂ) • (1 : QubitOp (2 * N)) := by
      rw [symmetryShiftedHamiltonian_eq_canonical, hrecon]
      simp only [hShift, c_tot, Complex.ofReal_sub, sub_smul]
      abel
    simpa only [hlam_eq, hH_eq] using hbe
  · intro ψ hψ
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec]
    rw [symmetryShiftedHamiltonian_eq_on_sector N h g κ ξ n_e hψ]

/-! ### Concrete Non-Degenerate `N = 2` Joint Non-Vacuity & Strict Symmetry-Shift Reduction -/

/-- Non-diagonal symmetric `2 × 2` Pauli-`X`-like real matrix `[[0, 1], [1, 0]]`. -/
def witnessFlipMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Non-diagonal symmetric `2 × 2` one-body matrix `[[1, 1], [1, 1]]`. -/
def witnessOneBody : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Rank-2, 8-fold symmetric two-body tensor `g_{ijkl} = δ_{ij} δ_{kl} + X_{ij} X_{kl}` on
`N = 2` orbitals (`4` qubits). -/
def witnessTwoBody (i j k l : Fin 2) : ℝ :=
  (if i = j then 1 else 0) * (if k = l then 1 else 0) +
    witnessFlipMatrix i j * witnessFlipMatrix k l

private theorem witness_nuclearNorm_one :
    Matrix.OrderedSVD.nuclearNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [h1, nuclearNorm_diagonal]
  simp

private theorem witness_inv_sqrt_two_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

private theorem witness_nuclearNorm_flip :
    Matrix.OrderedSVD.nuclearNorm witnessFlipMatrix = 2 := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 / Real.sqrt 2 : ℝ) • Matrix.of fun i j : Fin 2 ↦
      if i = 1 ∧ j = 1 then (-1 : ℝ) else 1
  have hQ_unit : Q ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.one_apply, Q, smul_eq_mul, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [witness_inv_sqrt_two_sq] <;> norm_num
  have hQt_unit : Qᵀ ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    have h := Matrix.mem_unitaryGroup_iff'.mp hQ_unit
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hdiag : Q * witnessFlipMatrix * Qᵀ = Matrix.diagonal ![1, (-1 : ℝ)] := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.diagonal_apply, witnessFlipMatrix, Q, smul_eq_mul, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [witness_inv_sqrt_two_sq] <;> norm_num
  have hunit := Matrix.OrderedSVD.nuclearNorm_unitary_mul_mul_unitary
    witnessFlipMatrix ⟨Q, hQ_unit⟩ ⟨Qᵀ, hQt_unit⟩
  rw [← hunit]
  change Matrix.OrderedSVD.nuclearNorm (Q * witnessFlipMatrix * Qᵀ) = 2
  rw [hdiag, nuclearNorm_diagonal]
  simp [Fin.sum_univ_two]; norm_num

private theorem witness_nuclearNorm_unshiftedHPrime :
    Matrix.OrderedSVD.nuclearNorm
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (5 : ℝ) else 1) = 10 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (5 : ℝ) else 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 / Real.sqrt 2 : ℝ) • Matrix.of fun i j : Fin 2 ↦
      if i = 1 ∧ j = 1 then (-1 : ℝ) else 1
  have hQ_unit : Q ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.one_apply, Q, smul_eq_mul, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [witness_inv_sqrt_two_sq] <;> norm_num
  have hQt_unit : Qᵀ ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    have h := Matrix.mem_unitaryGroup_iff'.mp hQ_unit
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hdiag : Q * M * Qᵀ = Matrix.diagonal ![6, (4 : ℝ)] := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.diagonal_apply, M, Q, smul_eq_mul, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp <;> nlinarith [witness_inv_sqrt_two_sq]
  have hunit := Matrix.OrderedSVD.nuclearNorm_unitary_mul_mul_unitary
    M ⟨Q, hQ_unit⟩ ⟨Qᵀ, hQt_unit⟩
  rw [← hunit]
  change Matrix.OrderedSVD.nuclearNorm (Q * M * Qᵀ) = 10
  rw [hdiag, nuclearNorm_diagonal]
  simp [Fin.sum_univ_two]; norm_num

/-- Concrete non-degenerate `N = 2` (`4`-qubit, `n_e = 2`) joint non-vacuity and strict
symmetry-shift reduction witness:
* `witnessOneBody` is symmetric and non-diagonal; `witnessTwoBody` is 8-fold symmetric and PSD;
* `A_unshifted = ![I₂, X]` satisfies `Err(0, 0, A_unshifted) = 0` with `λ = 14`;
* under the symmetry shift `κ = -3`, `ξ = -I₂`, `A_shifted = ![X]` satisfies
  `Err(-3, -I₂, A_shifted) = 0` with `λ = 4 < 14`;
* there exists a nonzero `2`-electron state `ψ` (`N_e ψ = 2 ψ`) on which both block-encoded
  Hamiltonians agree with `H` up to their respective scalar constants and scaling factors. -/
theorem witness_twoOrbital_joint_and_strict_reduction :
    let h := witnessOneBody
    let g := witnessTwoBody
    let A_unshifted : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, witnessFlipMatrix]
    let ξ : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    let A_shifted : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := ![witnessFlipMatrix]
    h.IsSymm ∧
    HasEightfoldSymm g ∧
    (matricizeTensor g).PosSemidef ∧
    ξ.IsSymm ∧
    (∀ r, (A_unshifted r).IsSymm) ∧
    (∀ r, (A_shifted r).IsSymm) ∧
    factorizationErr g 0 A_unshifted = 0 ∧
    factorizationErr g ξ A_shifted = 0 ∧
    dfScalingConstant h g (-3) ξ 2 A_shifted = 4 ∧
    dfScalingConstant h g 0 0 2 A_unshifted = 14 ∧
    dfScalingConstant h g (-3) ξ 2 A_shifted < dfScalingConstant h g 0 0 2 A_unshifted ∧
    (∃ ψ : QubitState (2 * 2) → ℂ, ψ ≠ 0 ∧ numberOp 2 *ᵥ ψ = (2 : ℂ) • ψ) := by
  intro h g A_unshifted ξ A_shifted
  have hflip_symm : witnessFlipMatrix.IsSymm :=
    Matrix.IsSymm.ext fun i j ↦ by simp [witnessFlipMatrix, eq_comm]
  have hh : h.IsSymm := Matrix.IsSymm.ext fun i j ↦ by simp [h, witnessOneBody]
  have hξ : ξ.IsSymm := Matrix.isSymm_one.neg
  have hAu_symm : ∀ r : Fin 2, (A_unshifted r).IsSymm := fun r ↦ by
    fin_cases r
    · exact Matrix.isSymm_one
    · exact hflip_symm
  have hAs_symm : ∀ r : Fin 1, (A_shifted r).IsSymm := fun r ↦ by
    fin_cases r; exact hflip_symm
  have hrecon_u : reconstructedTensor A_unshifted = g := by
    funext i j k l
    simp only [reconstructedTensor_apply, Fin.sum_univ_two, A_unshifted, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply, g, witnessTwoBody]
  have hg : HasEightfoldSymm g := by
    rw [← hrecon_u]
    exact reconstructedTensor_hasEightfoldSymm A_unshifted hAu_symm
  have hpsd : (matricizeTensor g).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext p q
      simp only [Matrix.transpose_apply, matricizeTensor, Matrix.of_apply]
      exact (hasEightfoldSymm_iff.mp hg).2.2 q.1 q.2 p.1 p.2
    · have hexp : star x ⬝ᵥ matricizeTensor g *ᵥ x =
          (∑ p : Fin 2 × Fin 2, (if p.1 = p.2 then (1 : ℝ) else 0) * x p) ^ 2 +
          (∑ p : Fin 2 × Fin 2, witnessFlipMatrix p.1 p.2 * x p) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, matricizeTensor, Matrix.of_apply, g, witnessTwoBody,
          star_trivial, sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hexp]
      positivity
  have herr_u : factorizationErr g 0 A_unshifted = 0 := by
    rw [factorizationErr_eq_zero_iff, shiftedTwoBody_zero, hrecon_u]
  have hrecon_s : shiftedTwoBody g ξ = reconstructedTensor A_shifted := by
    funext i j k l
    simp only [shiftedTwoBody_apply, g, witnessTwoBody, ξ, Matrix.neg_apply, Matrix.one_apply,
      reconstructedTensor_apply, Fin.sum_univ_one, A_shifted, Matrix.cons_val_zero]
    split_ifs <;> ring
  have herr_s : factorizationErr g ξ A_shifted = 0 :=
    (factorizationErr_eq_zero_iff g ξ A_shifted).mpr hrecon_s
  have hlam_s : dfScalingConstant h g (-3) ξ 2 A_shifted = 4 := by
    rw [dfScalingConstant, lambdaDFOfNorms_eq]
    have hprime : shiftedOneBodyMatrix (shiftedOneBody h (-3) ξ 2) (shiftedTwoBody g ξ) =
        witnessFlipMatrix := by
      ext i j
      rw [shiftedOneBodyMatrix_apply, hrecon_s]
      simp only [shiftedOneBody_apply, h, witnessOneBody, Matrix.of_apply, ξ, Matrix.neg_apply,
        Matrix.one_apply, reconstructedTensor_apply, Fin.sum_univ_one, A_shifted,
        Matrix.cons_val_zero, Fin.sum_univ_two, witnessFlipMatrix]
      fin_cases i <;> fin_cases j <;> norm_num
    rw [hprime, Fin.sum_univ_one]
    simp only [A_shifted, Matrix.cons_val_zero, witness_nuclearNorm_flip]
    norm_num
  have hlam_u : dfScalingConstant h g 0 0 2 A_unshifted = 14 := by
    rw [dfScalingConstant, lambdaDFOfNorms_eq, shiftedOneBody_zero, shiftedTwoBody_zero]
    have hprime : shiftedOneBodyMatrix h g =
        Matrix.of fun i j : Fin 2 ↦ if i = j then (5 : ℝ) else 1 := by
      ext i j
      rw [shiftedOneBodyMatrix_apply]
      simp only [h, witnessOneBody, Matrix.of_apply, g, witnessTwoBody, witnessFlipMatrix,
        Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> norm_num
    rw [hprime, witness_nuclearNorm_unshiftedHPrime, Fin.sum_univ_two]
    simp only [A_unshifted, Matrix.cons_val_zero, Matrix.cons_val_one, witness_nuclearNorm_one,
      witness_nuclearNorm_flip]
    norm_num
  have hψ : ∃ ψ : QubitState (2 * 2) → ℂ, ψ ≠ 0 ∧ numberOp 2 *ᵥ ψ = (2 : ℂ) • ψ := by
    let x₀ : QubitState (2 * 2) := fun p ↦ decide (p.val < 2)
    let ψ : QubitState (2 * 2) → ℂ := fun x ↦ if x = x₀ then 1 else 0
    refine ⟨ψ, ?_, ?_⟩
    · intro h0
      have := congrFun h0 x₀
      simp [ψ] at this
    · rw [numberOp_eq_diagonal]
      ext x
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, ψ]
      by_cases hx : x = x₀
      · subst hx
        have hcnt : electronCount x₀ = 2 := by
          rw [electronCount_eq]
          decide
        simp [hcnt]
      · simp [hx]
  exact ⟨hh, hg, hpsd, hξ, hAu_symm, hAs_symm, herr_u, herr_s, hlam_s, hlam_u, by linarith, hψ⟩

end Papers.arxiv_2412_01338
