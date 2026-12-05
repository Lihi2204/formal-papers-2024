module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, Alfio Borzì, Denis Janković,
   Jean-Gabriel Hartmann, Paul-Antoine Hervieux, "Full- and Low-Rank Exponential Euler
   Integrators for the Lindblad Equation", arXiv:2408.13601, https://arxiv.org/abs/2408.13601,
   DOI: https://doi.org/10.1137/24m1690795. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2408_13601.ColumnCompression

import TauCeti.Analysis.Matrix.SingularValues

/-!
# Qudit Spin-Chain Hamiltonians, GHZ States, and Low-Rank Benchmark Initial States

This module formalizes the concrete `K`-qudit open-quantum-system models and initial density
operators used to benchmark full-rank and low-rank exponential Euler integrators for the Lindblad
master equation in Lean 4 under standard Lean axioms:

1. **Single-qudit spin operators `J_x` and `J_z`**: the `d × d` tridiagonal spin operator
   `quditJxReal` / `quditJx` and diagonal spin operator `quditJzReal` / `quditJz`, together with
   their symmetry, Hermiticity, tracelessness, nondegeneracy for `2 ≤ d`, and `d = 2` spin-`1/2`
   specializations.
2. **`K`-qudit computational basis, local tensor-product lifts, and the X-X Ising chain
   Hamiltonian**: the big-endian base-`d` multi-index equivalence
   `quditIndexEquiv : (Fin K → Fin d) ≃ Fin (d ^ K)`, single-site Kronecker lifts
   `localQuditOp K d M k = I_d^{⊗ k} ⊗ M ⊗ I_d^{⊗ (K - 1 - k)}` with inductive bridges to
   `Matrix.kroneckerMap (*)`, `⋆`-algebra homomorphism laws, inter-site commutativity, Kronecker
   trace-norm multiplicativity, and the `K`-qudit X-X Ising chain Hamiltonian
   `isingChainHamiltonian` with arbitrary or nearest-neighbor couplings.
3. **`K`-qudit GHZ state and rank-two mixed initial states**: the normalized GHZ factor
   `ghzFactor`, its density matrix `ghzState = ghzFactor * (ghzFactor)ᴴ` with exact four-corner
   `(1 / 2)` entries, unit Frobenius norm, unit trace, and unit trace norm for `2 ≤ d` and `1 ≤ K`,
   together with rank-one projections `rankOneProj`, rank-two mixed states `mixedTwoRankState`, and
   the exact initial low-rank trace-norm error identity
   `(mixedTwoRankState q₁ q₂ δ - rankOneProj q₁).traceNorm = δ`.

## Main declarations

* `Papers.arxiv_2408_13601.quditJxReal`, `Papers.arxiv_2408_13601.quditJx`,
  `Papers.arxiv_2408_13601.quditJzReal`, `Papers.arxiv_2408_13601.quditJz`,
  `Papers.arxiv_2408_13601.isHermitian_quditJx`, `Papers.arxiv_2408_13601.isHermitian_quditJz`,
  `Papers.arxiv_2408_13601.trace_quditJx`, `Papers.arxiv_2408_13601.trace_quditJz`.
* `Papers.arxiv_2408_13601.quditStepEquiv`, `Papers.arxiv_2408_13601.quditIndexEquiv`,
  `Papers.arxiv_2408_13601.localQuditOp`, `Papers.arxiv_2408_13601.localQuditOp_succ_last`,
  `Papers.arxiv_2408_13601.localQuditOp_succ_castSucc`,
  `Papers.arxiv_2408_13601.commute_localQuditOp_of_ne`,
  `Papers.arxiv_2408_13601.traceNorm_kronecker`,
  `Papers.arxiv_2408_13601.traceNorm_localQuditOp`,
  `Papers.arxiv_2408_13601.nearestNeighborCoupling`,
  `Papers.arxiv_2408_13601.isingChainHamiltonian`,
  `Papers.arxiv_2408_13601.isHermitian_isingChainHamiltonian`.
* `Papers.arxiv_2408_13601.ghzFactor`, `Papers.arxiv_2408_13601.ghzState`,
  `Papers.arxiv_2408_13601.ghzState_apply`,
  `Papers.arxiv_2408_13601.frobeniusNorm_ghzFactor_eq_one`,
  `Papers.arxiv_2408_13601.trace_ghzState_eq_one`,
  `Papers.arxiv_2408_13601.traceNorm_ghzState_eq_one`.
* `Papers.arxiv_2408_13601.rankOneProj`, `Papers.arxiv_2408_13601.mixedTwoRankState`,
  `Papers.arxiv_2408_13601.posSemidef_mixedTwoRankState`,
  `Papers.arxiv_2408_13601.trace_mixedTwoRankState_eq_one`,
  `Papers.arxiv_2408_13601.traceNorm_mixedTwoRankState_sub_rankOneProj`.

## Source correspondence

Corresponds to `EE_Lindbladv08.tex`, Section 6 (lines 631–782):
* GHZ initial state and low-rank factor (lines 631–642, 731): `ghzFactor`, `ghzState`,
  `two_le_pow_of_two_le`, `ghzState_apply`, `ghzState_quditIndexEquiv_apply`,
  `posSemidef_ghzState`, `isHermitian_ghzState`, `trace_ghzState_eq_one`,
  `frobeniusNorm_ghzFactor_eq_one`, `traceNorm_ghzState_eq_one`.
* `K`-qudit X-X Ising chain Hamiltonian `\label{equ6.1}` and local spin operators (lines 646–672,
  695–698, 782): `quditJxReal`, `quditJx`, `quditJzReal`, `quditJz`, `quditStepEquiv`,
  `quditIndexEquiv`, `localQuditOp`, `isingJumpJz`, `isingJumpJx`, `nearestNeighborCoupling`,
  `isingChainHamiltonian`, `isHermitian_isingChainHamiltonian`,
  `isingChainHamiltonian_zero_coupling_eq_diagonal`.
* Orthonormal rank-`2` mixed initial state and exact low-rank error `δ` (lines 717–720):
  `rankOneProj`, `mixedTwoRankState`, `posSemidef_mixedTwoRankState`,
  `trace_mixedTwoRankState_eq_one`, `traceNorm_rankOneProj_sub_rankOneProj`,
  `traceNorm_mixedTwoRankState_sub_rankOneProj`, `exists_qudit_orthonormal_ghz_mixedTwoRankState`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2408_13601

/-! ### 1. Single-Qudit Spin Operators `J_x` and `J_z` -/

section SingleQuditSpinOperators

/-- Real `d × d` single-qudit spin operator `J_x` with super- and sub-diagonal entries
`(1 / 2) √((i + 1) (d - 1 - i))` and zero elsewhere. -/
def quditJxReal (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun (i j : Fin d) ↦
    if (j : ℕ) = (i : ℕ) + 1 then
      (1 / 2 : ℝ) * Real.sqrt (((i : ℕ) + 1 : ℝ) * ((d - 1 - (i : ℕ) : ℕ) : ℝ))
    else if (i : ℕ) = (j : ℕ) + 1 then
      (1 / 2 : ℝ) * Real.sqrt (((j : ℕ) + 1 : ℝ) * ((d - 1 - (j : ℕ) : ℕ) : ℝ))
    else 0

/-- Definitional expansion of `quditJxReal`. -/
theorem quditJxReal_def (d : ℕ) :
    quditJxReal d = Matrix.of fun (i j : Fin d) ↦
      if (j : ℕ) = (i : ℕ) + 1 then
        (1 / 2 : ℝ) * Real.sqrt (((i : ℕ) + 1 : ℝ) * ((d - 1 - (i : ℕ) : ℕ) : ℝ))
      else if (i : ℕ) = (j : ℕ) + 1 then
        (1 / 2 : ℝ) * Real.sqrt (((j : ℕ) + 1 : ℝ) * ((d - 1 - (j : ℕ) : ℕ) : ℝ))
      else 0 := by rfl

/-- Entrywise evaluation of `quditJxReal`. -/
@[simp, grind =]
theorem quditJxReal_apply (d : ℕ) (i j : Fin d) :
    quditJxReal d i j =
      if (j : ℕ) = (i : ℕ) + 1 then
        (1 / 2 : ℝ) * Real.sqrt (((i : ℕ) + 1 : ℝ) * ((d - 1 - (i : ℕ) : ℕ) : ℝ))
      else if (i : ℕ) = (j : ℕ) + 1 then
        (1 / 2 : ℝ) * Real.sqrt (((j : ℕ) + 1 : ℝ) * ((d - 1 - (j : ℕ) : ℕ) : ℝ))
      else 0 := by rfl

/-- Complex `d × d` single-qudit spin operator `J_x`, embedding `quditJxReal d` into `ℂ`. -/
def quditJx (d : ℕ) : Matrix (Fin d) (Fin d) ℂ := (quditJxReal d).map Complex.ofReal

/-- Definitional expansion of `quditJx`. -/
theorem quditJx_def (d : ℕ) : quditJx d = (quditJxReal d).map Complex.ofReal := by rfl

/-- Entrywise evaluation of `quditJx`. -/
@[simp, grind =]
theorem quditJx_apply (d : ℕ) (i j : Fin d) : quditJx d i j = (quditJxReal d i j : ℂ) := by rfl

/-- Real `d × d` diagonal single-qudit spin operator `J_z` with `i`-th diagonal entry
`(d - 1 - 2 i) / 2`. -/
def quditJzReal (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i : Fin d ↦ ((d : ℝ) - 1 - 2 * ((i : ℕ) : ℝ)) / 2

/-- Definitional expansion of `quditJzReal`. -/
theorem quditJzReal_def (d : ℕ) :
    quditJzReal d = Matrix.diagonal fun i : Fin d ↦ ((d : ℝ) - 1 - 2 * ((i : ℕ) : ℝ)) / 2 := by
  rfl

/-- Entrywise evaluation of `quditJzReal`. -/
@[simp, grind =]
theorem quditJzReal_apply (d : ℕ) (i j : Fin d) :
    quditJzReal d i j = if i = j then ((d : ℝ) - 1 - 2 * ((i : ℕ) : ℝ)) / 2 else 0 := by
  rw [quditJzReal_def, Matrix.diagonal_apply]

/-- Complex `d × d` diagonal single-qudit spin operator `J_z`, embedding `quditJzReal d` into `ℂ`.
-/
def quditJz (d : ℕ) : Matrix (Fin d) (Fin d) ℂ := (quditJzReal d).map Complex.ofReal

/-- Definitional expansion of `quditJz`. -/
theorem quditJz_def (d : ℕ) : quditJz d = (quditJzReal d).map Complex.ofReal := by rfl

/-- Entrywise evaluation of `quditJz`. -/
@[simp, grind =]
theorem quditJz_apply (d : ℕ) (i j : Fin d) :
    quditJz d i j = if i = j then (((d : ℂ) - 1 - 2 * ((i : ℕ) : ℂ)) / 2) else 0 := by
  rw [quditJz_def, Matrix.map_apply, quditJzReal_apply]
  split_ifs <;> push_cast <;> rfl

/-- Representation of `quditJz d` directly as a complex diagonal matrix. -/
theorem quditJz_eq_diagonal (d : ℕ) :
    quditJz d = Matrix.diagonal fun i : Fin d ↦ (((d : ℂ) - 1 - 2 * ((i : ℕ) : ℂ)) / 2) := by
  ext i j; rw [quditJz_apply, Matrix.diagonal_apply]

/-- Every diagonal entry of `quditJxReal d` vanishes. -/
theorem quditJxReal_apply_diag (d : ℕ) (i : Fin d) : quditJxReal d i i = 0 := by simp

/-- Every diagonal entry of `quditJx d` vanishes. -/
theorem quditJx_apply_diag (d : ℕ) (i : Fin d) : quditJx d i i = 0 := by simp

/-- The real single-qudit spin matrix `quditJxReal d` is symmetric. -/
theorem isSymm_quditJxReal (d : ℕ) : (quditJxReal d).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, quditJxReal_apply, quditJxReal_apply]
  by_cases h1 : (i : ℕ) = (j : ℕ) + 1
  · have h2 : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1]
  · by_cases h2 : (j : ℕ) = (i : ℕ) + 1
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h1]

/-- The real single-qudit spin matrix `quditJzReal d` is symmetric. -/
theorem isSymm_quditJzReal (d : ℕ) : (quditJzReal d).IsSymm := Matrix.isSymm_diagonal _

/-- The complex single-qudit spin operator `quditJx d` is Hermitian. -/
theorem isHermitian_quditJx (d : ℕ) : (quditJx d).IsHermitian := by
  ext i j
  have hsym := congr_fun₂ (isSymm_quditJxReal d).eq i j
  rw [Matrix.transpose_apply] at hsym
  rw [Matrix.conjTranspose_apply, quditJx_apply, quditJx_apply, Complex.star_def,
    Complex.conj_ofReal, hsym]

/-- The complex single-qudit spin operator `quditJz d` is Hermitian. -/
theorem isHermitian_quditJz (d : ℕ) : (quditJz d).IsHermitian := by
  ext i j
  have hsym := congr_fun₂ (isSymm_quditJzReal d).eq i j
  rw [Matrix.transpose_apply] at hsym
  rw [Matrix.conjTranspose_apply, quditJz_def, Matrix.map_apply, Matrix.map_apply,
    Complex.star_def, Complex.conj_ofReal, hsym]

/-- The real single-qudit spin matrix `quditJxReal d` has zero trace. -/
@[simp, grind =]
theorem trace_quditJxReal (d : ℕ) : (quditJxReal d).trace = 0 :=
  Finset.sum_eq_zero fun i _ ↦ quditJxReal_apply_diag d i

/-- The complex single-qudit spin operator `quditJx d` has zero trace. -/
@[simp, grind =]
theorem trace_quditJx (d : ℕ) : (quditJx d).trace = 0 :=
  Finset.sum_eq_zero fun i _ ↦ quditJx_apply_diag d i

/-- The real single-qudit spin matrix `quditJzReal d` has zero trace for every `d : ℕ`. -/
@[simp, grind =]
theorem trace_quditJzReal (d : ℕ) : (quditJzReal d).trace = 0 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [Matrix.trace]
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
    rw [quditJzReal_def, Matrix.trace_diagonal,
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (((d : ℝ) - 1 - 2 * (k : ℝ)) / 2)) d]
    set S : ℝ := ∑ k ∈ Finset.range d, (((d : ℝ) - 1 - 2 * (k : ℝ)) / 2)
    have hrefl : S = -S := by
      calc S
          = ∑ k ∈ Finset.range d, (((d : ℝ) - 1 - 2 * ((d - 1 - k : ℕ) : ℝ)) / 2) := by
              simpa [S] using
                (Finset.sum_range_reflect (fun k : ℕ ↦ (((d : ℝ) - 1 - 2 * (k : ℝ)) / 2)) d).symm
        _ = ∑ k ∈ Finset.range d, -(((d : ℝ) - 1 - 2 * (k : ℝ)) / 2) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hlt : k < d := Finset.mem_range.mp hk
              rw [Nat.cast_sub (by omega : k ≤ d - 1), Nat.cast_sub hd1, Nat.cast_one]; ring
        _ = -S := by rw [Finset.sum_neg_distrib]
    linarith

/-- The complex single-qudit spin operator `quditJz d` has zero trace for every `d : ℕ`. -/
@[simp, grind =]
theorem trace_quditJz (d : ℕ) : (quditJz d).trace = 0 := by
  have hmap : (quditJz d).trace = ((quditJzReal d).trace : ℂ) := by simp [quditJz_def, Matrix.trace]
  rw [hmap, trace_quditJzReal, Complex.ofReal_zero]

/-- For `2 ≤ d`, the real spin matrix `quditJzReal d` is nonzero. -/
theorem quditJzReal_ne_zero {d : ℕ} (hd : 2 ≤ d) : quditJzReal d ≠ 0 := by
  intro h0
  have hval := congr_fun₂ h0 ⟨0, by omega⟩ ⟨0, by omega⟩
  simp only [quditJzReal_apply, ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero,
    Matrix.zero_apply] at hval
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

/-- For `2 ≤ d`, the complex spin operator `quditJz d` is nonzero. -/
theorem quditJz_ne_zero {d : ℕ} (hd : 2 ≤ d) : quditJz d ≠ 0 := fun h0 ↦
  quditJzReal_ne_zero hd <| Matrix.ext fun i j ↦ by
    have hij := congr_fun₂ h0 i j
    rw [quditJz_def, Matrix.map_apply, Matrix.zero_apply, Complex.ofReal_eq_zero] at hij
    exact hij

/-- For `2 ≤ d`, the real spin matrix `quditJxReal d` is nonzero. -/
theorem quditJxReal_ne_zero {d : ℕ} (hd : 2 ≤ d) : quditJxReal d ≠ 0 := by
  intro h0
  have hval := congr_fun₂ h0 ⟨0, by omega⟩ ⟨1, by omega⟩
  simp only [quditJxReal_apply, zero_add, ↓reduceIte, Nat.cast_zero, Nat.sub_zero,
    one_mul, Matrix.zero_apply] at hval
  have hpos : 0 < (1 / 2 : ℝ) * Real.sqrt ((d - 1 : ℕ) : ℝ) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (by omega)))
  linarith

/-- For `2 ≤ d`, the complex spin operator `quditJx d` is nonzero. -/
theorem quditJx_ne_zero {d : ℕ} (hd : 2 ≤ d) : quditJx d ≠ 0 := fun h0 ↦
  quditJxReal_ne_zero hd <| Matrix.ext fun i j ↦ by
    simpa [quditJx_apply] using congr_fun₂ h0 i j

/-- Qubit (`d = 2`) check: `quditJxReal 2 0 1 = 1 / 2`. -/
theorem quditJxReal_two_zero_one : quditJxReal 2 0 1 = 1 / 2 := by simp

/-- Qubit (`d = 2`) check: `quditJxReal 2 1 0 = 1 / 2`. -/
theorem quditJxReal_two_one_zero : quditJxReal 2 1 0 = 1 / 2 := by simp

/-- Qubit (`d = 2`) check: `quditJzReal 2 0 0 = 1 / 2`. -/
theorem quditJzReal_two_zero_zero : quditJzReal 2 0 0 = 1 / 2 := by simp; norm_num

/-- Qubit (`d = 2`) check: `quditJzReal 2 1 1 = -1 / 2`. -/
theorem quditJzReal_two_one_one : quditJzReal 2 1 1 = -1 / 2 := by simp

/-- Qubit (`d = 2`) check: `quditJx 2 0 1 = 1 / 2`. -/
theorem quditJx_two_zero_one : quditJx 2 0 1 = 1 / 2 := by simp [quditJx_apply]

/-- Qubit (`d = 2`) check: `quditJz 2 0 0 = 1 / 2`. -/
theorem quditJz_two_zero_zero : quditJz 2 0 0 = 1 / 2 := by simp; norm_num

/-- Qubit (`d = 2`) check: `quditJz 2 1 1 = -1 / 2`. -/
theorem quditJz_two_one_one : quditJz 2 1 1 = -1 / 2 := by simp

end SingleQuditSpinOperators

/-! ### 2. `K`-Qudit Tensor-Product Basis, Local Operators `J_w^{(k)}`, and Ising Hamiltonian -/

section MultiQuditAndIsingHamiltonian

/-- Big-endian step equivalence `Fin (d ^ K) × Fin d ≃ Fin (d ^ (K + 1))` mapping `(q, r)` to
`q * d + r`. -/
def quditStepEquiv (K d : ℕ) : Fin (d ^ K) × Fin d ≃ Fin (d ^ (K + 1)) :=
  finProdFinEquiv.trans (finCongr (Nat.pow_succ d K).symm)

/-- Numerical value of `quditStepEquiv K d (q, r)`. -/
@[simp, grind =]
theorem val_quditStepEquiv (K d : ℕ) (q : Fin (d ^ K)) (r : Fin d) :
    (quditStepEquiv K d (q, r) : ℕ) = (q : ℕ) * d + (r : ℕ) := by
  simp [quditStepEquiv, Nat.mul_comm, Nat.add_comm]

/-- Big-endian base-`d` multi-index equivalence `(Fin K → Fin d) ≃ Fin (d ^ K)` identifying
`K`-qudit computational basis tuples with `Fin (d ^ K)`. -/
def quditIndexEquiv : (K d : ℕ) → (Fin K → Fin d) ≃ Fin (d ^ K)
  | 0, _ =>
    { toFun := fun _ ↦ ⟨0, by simp⟩
      invFun := fun _ ↦ Fin.elim0
      left_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun y ↦ Fin.ext (Nat.lt_one_iff.mp (by simpa using y.isLt)).symm }
  | K + 1, d =>
    ((Fin.succFunEquiv (Fin d) K).trans
      ((quditIndexEquiv K d).prodCongr (Equiv.refl (Fin d)))).trans (quditStepEquiv K d)

private lemma succFunEquiv_apply_eq {α : Type*} (K : ℕ) (x : Fin (K + 1) → α) :
    Fin.succFunEquiv α K x = (fun i : Fin K ↦ x (Fin.castSucc i), x (Fin.last K)) := by
  ext i
  · rfl
  · simp [Fin.succFunEquiv, Fin.appendEquiv, Equiv.funUnique]; congr 1

/-- Inductive step formula for `quditIndexEquiv (K + 1) d`. -/
theorem quditIndexEquiv_succ_apply (K d : ℕ) (x : Fin (K + 1) → Fin d) :
    quditIndexEquiv (K + 1) d x =
      quditStepEquiv K d (quditIndexEquiv K d (fun i ↦ x (Fin.castSucc i)), x (Fin.last K)) := by
  change quditStepEquiv K d
      (((quditIndexEquiv K d).prodCongr (Equiv.refl (Fin d))) (Fin.succFunEquiv (Fin d) K x)) =
    quditStepEquiv K d (quditIndexEquiv K d (fun i ↦ x (Fin.castSucc i)), x (Fin.last K))
  rw [succFunEquiv_apply_eq]; rfl

/-- Exact big-endian base-`d` numerical value of `quditIndexEquiv K d x`:
`∑ j : Fin K, x j * d ^ (K - 1 - j)`. -/
theorem val_quditIndexEquiv (K d : ℕ) (x : Fin K → Fin d) :
    (quditIndexEquiv K d x : ℕ) = ∑ j : Fin K, (x j : ℕ) * d ^ (K - 1 - (j : ℕ)) := by
  induction K with
  | zero => simp [quditIndexEquiv]
  | succ K ih =>
    rw [quditIndexEquiv_succ_apply, val_quditStepEquiv, ih, Fin.sum_univ_castSucc, Finset.sum_mul]
    simp only [Nat.add_sub_cancel, Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show K - (i : ℕ) = K - 1 - (i : ℕ) + 1 by omega, pow_succ, mul_assoc]

/-- For `1 ≤ d`, `quditIndexEquiv K d` maps the all-zero `K`-qudit tuple `|0⟩^{⊗ K}` to index `0`.
-/
theorem quditIndexEquiv_const_zero (K : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    quditIndexEquiv K d (fun _ ↦ ⟨0, hd⟩) = ⟨0, Nat.pow_pos hd⟩ := by
  apply Fin.ext; simp [val_quditIndexEquiv]

/-- Inverse image of index `0` under `quditIndexEquiv K d` for `1 ≤ d`. -/
theorem quditIndexEquiv_symm_zero (K : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (quditIndexEquiv K d).symm ⟨0, Nat.pow_pos hd⟩ = fun _ ↦ ⟨0, hd⟩ :=
  (quditIndexEquiv K d).symm_apply_eq.mpr (quditIndexEquiv_const_zero K hd).symm

/-- For `1 ≤ d`, `quditIndexEquiv K d` maps the all-`(d - 1)` tuple `|d - 1⟩^{⊗ K}` to the final
index `d ^ K - 1`. -/
theorem quditIndexEquiv_const_pred (K : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    quditIndexEquiv K d (fun _ ↦ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) =
      ⟨d ^ K - 1, Nat.sub_lt (Nat.pow_pos hd) zero_lt_one⟩ := by
  induction K with
  | zero => apply Fin.ext; simp [quditIndexEquiv]
  | succ K ih =>
    apply Fin.ext
    rw [quditIndexEquiv_succ_apply, val_quditStepEquiv, congrArg Fin.val ih]
    have hd_le : d ≤ d ^ K * d := Nat.le_mul_of_pos_left d (Nat.one_le_pow K d hd)
    have hcalc : (d ^ K - 1) * d + (d - 1) = d ^ K * d - 1 := by rw [Nat.sub_mul, one_mul]; omega
    simpa [Nat.pow_succ] using hcalc

/-- Inverse image of the final index `d ^ K - 1` under `quditIndexEquiv K d` for `1 ≤ d`. -/
theorem quditIndexEquiv_symm_pred (K : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (quditIndexEquiv K d).symm ⟨d ^ K - 1, Nat.sub_lt (Nat.pow_pos hd) zero_lt_one⟩ =
      fun _ ↦ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ :=
  (quditIndexEquiv K d).symm_apply_eq.mpr (quditIndexEquiv_const_pred K hd).symm

private def localQuditPiOp (K d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) (k : Fin K) :
    Matrix (Fin K → Fin d) (Fin K → Fin d) ℂ :=
  Matrix.of fun (x y : Fin K → Fin d) ↦
    (∏ j ∈ Finset.univ.erase k, if x j = y j then (1 : ℂ) else 0) * M (x k) (y k)

private lemma prod_erase_ite_eq {K d : ℕ} (k : Fin K) (x y : Fin K → Fin d) :
    (∏ j ∈ Finset.univ.erase k, if x j = y j then (1 : ℂ) else 0) =
      if ∀ j, j ≠ k → x j = y j then 1 else 0 := by
  by_cases h : ∀ j, j ≠ k → x j = y j
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun j hj ↦ ite_eq_left (h j (Finset.ne_of_mem_erase hj))
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨j, hjk, hxy⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩) (ite_eq_right hxy)

private lemma localQuditPiOp_apply {K d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (k : Fin K)
    (x y : Fin K → Fin d) :
    localQuditPiOp K d M k x y = if ∀ j, j ≠ k → x j = y j then M (x k) (y k) else 0 := by
  rw [localQuditPiOp, Matrix.of_apply, prod_erase_ite_eq]; split_ifs <;> simp

/-- Single-site operator lift `J_w^{(k)} = I_d^{⊗ k} ⊗ M ⊗ I_d^{⊗ (K - 1 - k)}` on the `K`-qudit
space `ℂ^{d^K × d^K}`, defined on `(Fin K → Fin d)` and transported along `quditIndexEquiv K d`. -/
def localQuditOp (K d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) (k : Fin K) :
    Matrix (Fin (d ^ K)) (Fin (d ^ K)) ℂ :=
  (Matrix.of fun (x y : Fin K → Fin d) ↦
    (∏ j ∈ Finset.univ.erase k, if x j = y j then (1 : ℂ) else 0) * M (x k) (y k)).submatrix
      (quditIndexEquiv K d).symm (quditIndexEquiv K d).symm

/-- Definitional expansion of `localQuditOp`. -/
theorem localQuditOp_def (K d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) (k : Fin K) :
    localQuditOp K d M k =
      (Matrix.of fun (x y : Fin K → Fin d) ↦
        (∏ j ∈ Finset.univ.erase k, if x j = y j then (1 : ℂ) else 0) * M (x k) (y k)).submatrix
          (quditIndexEquiv K d).symm (quditIndexEquiv K d).symm := by rfl

private lemma localQuditOp_eq_submatrix_piOp (K d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) (k : Fin K) :
    localQuditOp K d M k =
      (localQuditPiOp K d M k).submatrix (quditIndexEquiv K d).symm (quditIndexEquiv K d).symm :=
  rfl

/-- Entrywise evaluation of `localQuditOp K d M k` at `(p, q) : Fin (d ^ K) × Fin (d ^ K)`. -/
@[simp, grind =]
theorem localQuditOp_apply (K d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) (k : Fin K)
    (p q : Fin (d ^ K)) :
    localQuditOp K d M k p q =
      (∏ j ∈ Finset.univ.erase k,
        if (quditIndexEquiv K d).symm p j = (quditIndexEquiv K d).symm q j then (1 : ℂ) else 0) *
        M ((quditIndexEquiv K d).symm p k) ((quditIndexEquiv K d).symm q k) := by rfl

/-- Multi-index coordinate evaluation of `localQuditOp K d M k` at `quditIndexEquiv K d x` and
`quditIndexEquiv K d y`. -/
theorem localQuditOp_quditIndexEquiv_apply (K d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) (k : Fin K)
    (x y : Fin K → Fin d) :
    localQuditOp K d M k (quditIndexEquiv K d x) (quditIndexEquiv K d y) =
      (∏ j ∈ Finset.univ.erase k, if x j = y j then (1 : ℂ) else 0) * M (x k) (y k) := by
  simp [localQuditOp_apply]

/-- Product-over-sites tensor representation of `localQuditOp K d M k` in multi-index coordinates:
the `(x, y)` entry is `∏ j : Fin K, (if j = k then M else 1) (x j) (y j)`. -/
theorem localQuditOp_quditIndexEquiv_eq_prod (K d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) (k : Fin K)
    (x y : Fin K → Fin d) :
    localQuditOp K d M k (quditIndexEquiv K d x) (quditIndexEquiv K d y) =
      ∏ j : Fin K, (if j = k then M else (1 : Matrix (Fin d) (Fin d) ℂ)) (x j) (y j) := by
  let f : Fin K → ℂ := fun j ↦ (if j = k then M else (1 : Matrix (Fin d) (Fin d) ℂ)) (x j) (y j)
  have hsplit : (∏ j : Fin K, f j) = (∏ j ∈ Finset.univ.erase k, f j) * f k := by
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ k), mul_comm]
  change localQuditOp K d M k (quditIndexEquiv K d x) (quditIndexEquiv K d y) = ∏ j : Fin K, f j
  rw [localQuditOp_quditIndexEquiv_apply, hsplit]
  congr 1
  · exact Finset.prod_congr rfl fun j hj ↦ by simp [f, Finset.ne_of_mem_erase hj, Matrix.one_apply]
  · simp [f]

/-- Single-qudit (`K = 1`) specialization: `localQuditOp 1 d M 0` is `M` reindexed along
`d ^ 1 = d`. -/
theorem localQuditOp_one_qudit (d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) :
    localQuditOp 1 d M 0 = M.submatrix (finCongr (Nat.pow_one d)) (finCongr (Nat.pow_one d)) := by
  have hsymm (p : Fin (d ^ 1)) : (quditIndexEquiv 1 d).symm p 0 = finCongr (Nat.pow_one d) p := by
    have hval := val_quditIndexEquiv 1 d ((quditIndexEquiv 1 d).symm p)
    rw [(quditIndexEquiv 1 d).apply_symm_apply p, Fin.sum_univ_one] at hval
    exact Fin.ext (by simpa using hval.symm)
  ext p q
  have hempty : (Finset.univ.erase (0 : Fin 1)) = ∅ := by ext j; simp [Fin.eq_zero j]
  rw [localQuditOp_apply, Matrix.submatrix_apply, ← hsymm p, ← hsymm q, hempty,
    Finset.prod_empty, one_mul]

/-- Inductive Kronecker bridge at the last site `Fin.last K`:
`localQuditOp (K + 1) d M (Fin.last K)` equals `(1_{d^K} ⊗ₖ M)` reindexed along `quditStepEquiv`. -/
theorem localQuditOp_succ_last (K d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) :
    localQuditOp (K + 1) d M (Fin.last K) =
      ((1 : Matrix (Fin (d ^ K)) (Fin (d ^ K)) ℂ) ⊗ₖ M).submatrix
        (quditStepEquiv K d).symm (quditStepEquiv K d).symm := by
  ext p q
  obtain ⟨x, rfl⟩ := (quditIndexEquiv (K + 1) d).surjective p
  obtain ⟨y, rfl⟩ := (quditIndexEquiv (K + 1) d).surjective q
  rw [localQuditOp_eq_submatrix_piOp, Matrix.submatrix_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, localQuditPiOp_apply,
    quditIndexEquiv_succ_apply, quditIndexEquiv_succ_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hiff : (∀ j : Fin (K + 1), j ≠ Fin.last K → x j = y j) ↔
      (fun i : Fin K ↦ x (Fin.castSucc i)) = (fun i : Fin K ↦ y (Fin.castSucc i)) := by
    rw [funext_iff]
    refine ⟨fun h i ↦ h (Fin.castSucc i) (Fin.castSucc_ne_last i), fun h j hj ↦ ?_⟩
    exact Fin.lastCases (fun hlast ↦ (hlast rfl).elim) (fun i _ ↦ h i) j hj
  by_cases h : (fun i : Fin K ↦ x (Fin.castSucc i)) = (fun i : Fin K ↦ y (Fin.castSucc i))
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left (congrArg _ h), one_mul]
  · rw [ite_eq_right (mt hiff.mp h),
      ite_eq_right (fun heq ↦ h ((quditIndexEquiv K d).injective heq)), zero_mul]

/-- Inductive Kronecker bridge at an earlier site `Fin.castSucc j`:
`localQuditOp (K + 1) d M (Fin.castSucc j)` equals `(localQuditOp K d M j ⊗ₖ 1_d)` reindexed along
`quditStepEquiv`. -/
theorem localQuditOp_succ_castSucc (K d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) (j : Fin K) :
    localQuditOp (K + 1) d M (Fin.castSucc j) =
      (localQuditOp K d M j ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)).submatrix
        (quditStepEquiv K d).symm (quditStepEquiv K d).symm := by
  ext p q
  obtain ⟨x, rfl⟩ := (quditIndexEquiv (K + 1) d).surjective p
  obtain ⟨y, rfl⟩ := (quditIndexEquiv (K + 1) d).surjective q
  rw [localQuditOp_eq_submatrix_piOp, localQuditOp_eq_submatrix_piOp, Matrix.submatrix_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, localQuditPiOp_apply,
    quditIndexEquiv_succ_apply, quditIndexEquiv_succ_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, localQuditPiOp_apply, Matrix.one_apply]
  have hiff : (∀ i : Fin (K + 1), i ≠ Fin.castSucc j → x i = y i) ↔
      (∀ i : Fin K, i ≠ j → x (Fin.castSucc i) = y (Fin.castSucc i)) ∧
        x (Fin.last K) = y (Fin.last K) := by
    refine ⟨fun h ↦ ⟨fun i hi ↦ h (Fin.castSucc i) (fun heq ↦ hi (Fin.castSucc_inj.mp heq)),
      h (Fin.last K) (Fin.castSucc_ne_last j).symm⟩, fun ⟨h1, h2⟩ i hi ↦ ?_⟩
    exact Fin.lastCases (fun _ ↦ h2) (fun i' hi' ↦ h1 i' (fun heq ↦ hi' (heq ▸ rfl))) i hi
  by_cases hlast : x (Fin.last K) = y (Fin.last K)
  · by_cases hinit : ∀ i : Fin K, i ≠ j → x (Fin.castSucc i) = y (Fin.castSucc i)
    · rw [ite_eq_left (hiff.mpr ⟨hinit, hlast⟩), ite_eq_left hinit, ite_eq_left hlast, mul_one]
    · rw [ite_eq_right (fun hall ↦ hinit (hiff.mp hall).1), ite_eq_right hinit, zero_mul]
  · rw [ite_eq_right (fun hall ↦ hlast (hiff.mp hall).2), ite_eq_right hlast, mul_zero]

/-- Lifting the zero single-qudit matrix yields zero. -/
@[simp, grind =]
theorem localQuditOp_zero (K d : ℕ) (k : Fin K) :
    localQuditOp K d (0 : Matrix (Fin d) (Fin d) ℂ) k = 0 := by ext; simp

/-- Lifting the single-qudit identity matrix yields the `K`-qudit identity matrix. -/
@[simp, grind =]
theorem localQuditOp_one (K d : ℕ) (k : Fin K) :
    localQuditOp K d (1 : Matrix (Fin d) (Fin d) ℂ) k = 1 := by
  ext p q
  rw [localQuditOp_eq_submatrix_piOp, Matrix.submatrix_apply, localQuditPiOp_apply,
    Matrix.one_apply, Matrix.one_apply]
  set x := (quditIndexEquiv K d).symm p
  set y := (quditIndexEquiv K d).symm q
  have hpq : (p = q) ↔ (x = y) := by simp [x, y]
  by_cases hxy : x = y
  · rw [ite_eq_left (fun j _ ↦ congrFun hxy j), ite_eq_left (congrFun hxy k),
      ite_eq_left (hpq.mpr hxy)]
  · rw [ite_eq_right (mt hpq.mp hxy)]
    by_cases hall : ∀ j, j ≠ k → x j = y j
    · have hxk : x k ≠ y k := fun hxk ↦ hxy (funext fun j ↦
        if hj : j = k then hj ▸ hxk else hall j hj)
      rw [ite_eq_left hall, ite_eq_right hxk]
    · rw [ite_eq_right hall]

/-- Linearity of `localQuditOp` under matrix addition. -/
theorem localQuditOp_add (K d : ℕ) (M₁ M₂ : Matrix (Fin d) (Fin d) ℂ) (k : Fin K) :
    localQuditOp K d (M₁ + M₂) k = localQuditOp K d M₁ k + localQuditOp K d M₂ k := by
  ext; simp [mul_add]

/-- Linearity of `localQuditOp` under matrix subtraction. -/
theorem localQuditOp_sub (K d : ℕ) (M₁ M₂ : Matrix (Fin d) (Fin d) ℂ) (k : Fin K) :
    localQuditOp K d (M₁ - M₂) k = localQuditOp K d M₁ k - localQuditOp K d M₂ k := by
  ext; simp [mul_sub]

/-- Scalar homogeneity of `localQuditOp`. -/
@[simp, grind =]
theorem localQuditOp_smul (K d : ℕ) (c : ℂ) (M : Matrix (Fin d) (Fin d) ℂ) (k : Fin K) :
    localQuditOp K d (c • M) k = c • localQuditOp K d M k := by ext; simp [mul_left_comm]

/-- Multiplicativity of `localQuditOp` at the same site `k`. -/
theorem localQuditOp_mul (K d : ℕ) (M₁ M₂ : Matrix (Fin d) (Fin d) ℂ) (k : Fin K) :
    localQuditOp K d (M₁ * M₂) k = localQuditOp K d M₁ k * localQuditOp K d M₂ k := by
  induction K with
  | zero => exact Fin.elim0 k
  | succ K ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · rw [localQuditOp_succ_last, localQuditOp_succ_last, localQuditOp_succ_last,
        Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, one_mul]
    · rw [localQuditOp_succ_castSucc, localQuditOp_succ_castSucc, localQuditOp_succ_castSucc,
        Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, ih j, one_mul]

/-- Natural-number power compatibility of `localQuditOp`. -/
theorem localQuditOp_pow (K d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) (k : Fin K) (n : ℕ) :
    localQuditOp K d (M ^ n) k = localQuditOp K d M k ^ n := by
  induction n with
  | zero => simp [pow_zero]
  | succ n ih => rw [pow_succ, localQuditOp_mul, ih, pow_succ]

/-- Conjugate-transpose compatibility of `localQuditOp`. -/
@[simp, grind =]
theorem localQuditOp_conjTranspose (K d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) (k : Fin K) :
    (localQuditOp K d M k)ᴴ = localQuditOp K d Mᴴ k := by
  ext p q
  rw [Matrix.conjTranspose_apply, localQuditOp_eq_submatrix_piOp, localQuditOp_eq_submatrix_piOp,
    Matrix.submatrix_apply, Matrix.submatrix_apply, localQuditPiOp_apply, localQuditPiOp_apply]
  have hsymm : (∀ j, j ≠ k →
        (quditIndexEquiv K d).symm q j = (quditIndexEquiv K d).symm p j) ↔
      (∀ j, j ≠ k →
        (quditIndexEquiv K d).symm p j = (quditIndexEquiv K d).symm q j) :=
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ eq_comm
  by_cases h : ∀ j, j ≠ k → (quditIndexEquiv K d).symm p j = (quditIndexEquiv K d).symm q j
  · rw [ite_eq_left (hsymm.mpr h), ite_eq_left h, Matrix.conjTranspose_apply]
  · rw [ite_eq_right (mt hsymm.mp h), ite_eq_right h, star_zero]

/-- Lifting a Hermitian single-qudit operator produces a Hermitian `K`-qudit operator. -/
theorem isHermitian_localQuditOp (K d : ℕ) {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) (k : Fin K) : (localQuditOp K d M k).IsHermitian := by
  rw [Matrix.IsHermitian, localQuditOp_conjTranspose, hM.eq]

/-- Alias of `isHermitian_localQuditOp` with implicit `K` and `d`. -/
theorem IsHermitian.localQuditOp {K d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) (k : Fin K) : (localQuditOp K d M k).IsHermitian :=
  isHermitian_localQuditOp K d hM k

/-- Single-site operator lifts acting on distinct qudit sites `k ≠ l` commute. -/
theorem commute_localQuditOp_of_ne (K d : ℕ) (M₁ M₂ : Matrix (Fin d) (Fin d) ℂ) {k l : Fin K}
    (hkl : k ≠ l) : Commute (localQuditOp K d M₁ k) (localQuditOp K d M₂ l) := by
  induction K with
  | zero => exact Fin.elim0 k
  | succ K ih =>
    rw [Commute, SemiconjBy]
    refine Fin.lastCases ?_ (fun i ↦ ?_) k hkl
    · intro hlast_l
      refine Fin.lastCases (fun hll ↦ (hll rfl).elim) (fun j _ ↦ ?_) l hlast_l.symm
      rw [localQuditOp_succ_last, localQuditOp_succ_castSucc, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        one_mul, mul_one, mul_one, one_mul]
    · intro hi_l
      refine Fin.lastCases (fun _ ↦ ?_) (fun j hij ↦ ?_) l hi_l
      · rw [localQuditOp_succ_castSucc, localQuditOp_succ_last, Matrix.submatrix_mul_equiv,
          Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          mul_one, one_mul, one_mul, mul_one]
      · rw [localQuditOp_succ_castSucc, localQuditOp_succ_castSucc, Matrix.submatrix_mul_equiv,
          Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          mul_one, (ih fun heq ↦ hij (congrArg Fin.castSucc heq)).eq]

/-- Lifting a diagonal single-qudit matrix produces a diagonal `K`-qudit matrix reading the `k`-th
coordinate of `(quditIndexEquiv K d).symm`. -/
theorem localQuditOp_diagonal (K d : ℕ) (v : Fin d → ℂ) (k : Fin K) :
    localQuditOp K d (Matrix.diagonal v) k =
      Matrix.diagonal fun p : Fin (d ^ K) ↦ v ((quditIndexEquiv K d).symm p k) := by
  ext p q
  rw [localQuditOp_eq_submatrix_piOp, Matrix.submatrix_apply, localQuditPiOp_apply,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  set x := (quditIndexEquiv K d).symm p
  set y := (quditIndexEquiv K d).symm q
  have hpq : (p = q) ↔ (x = y) := by simp [x, y]
  by_cases hxy : x = y
  · have hxk : x k = y k := congrFun hxy k
    rw [ite_eq_left (fun j _ ↦ congrFun hxy j), ite_eq_left hxk, ite_eq_left (hpq.mpr hxy), hxk]
  · rw [ite_eq_right (mt hpq.mp hxy)]
    by_cases hall : ∀ j, j ≠ k → x j = y j
    · have hxk : x k ≠ y k := fun hxk ↦ hxy (funext fun j ↦
        if hj : j = k then hj ▸ hxk else hall j hj)
      rw [ite_eq_left hall, ite_eq_right hxk]
    · rw [ite_eq_right hall]

private lemma trace_submatrix_equiv_self {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (e : α ≃ β) (A : Matrix β β R) : (A.submatrix e e).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e fun i ↦ A i i

/-- Trace of `localQuditOp K d M k`: `(localQuditOp K d M k).trace = d ^ (K - 1) * M.trace`. -/
theorem trace_localQuditOp (K d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) (k : Fin K) :
    (localQuditOp K d M k).trace = ((d : ℂ) ^ (K - 1)) * M.trace := by
  induction K with
  | zero => exact Fin.elim0 k
  | succ K ih =>
    cases K with
    | zero => rw [Fin.eq_zero k, localQuditOp_one_qudit, trace_submatrix_equiv_self]; simp
    | succ m =>
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · rw [localQuditOp_succ_last, trace_submatrix_equiv_self, Matrix.trace_kronecker,
          Matrix.trace_one, Fintype.card_fin, Nat.cast_pow, Nat.add_sub_cancel]
      · rw [localQuditOp_succ_castSucc, trace_submatrix_equiv_self, Matrix.trace_kronecker,
          ih j, Matrix.trace_one, Fintype.card_fin]
        simp only [Nat.add_sub_cancel, pow_succ]; ring

private lemma kronecker_mem_unitaryGroup {m n : ℕ}
    (U : Matrix.unitaryGroup (Fin m) ℂ) (V : Matrix.unitaryGroup (Fin n) ℂ) :
    ((U : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (V : Matrix (Fin n) (Fin n) ℂ)) ∈
      Matrix.unitaryGroup (Fin m × Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
    Unitary.mul_star_self_of_mem U.2, Unitary.mul_star_self_of_mem V.2, Matrix.one_kronecker_one]

/-- **Trace-norm multiplicativity under Kronecker products**: for complex square matrices `A` and
`B`, `(A ⊗ₖ B).traceNorm = A.traceNorm * B.traceNorm`. -/
theorem traceNorm_kronecker {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    (A ⊗ₖ B).traceNorm = A.traceNorm * B.traceNorm := by
  obtain ⟨UA, VA, hA⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  obtain ⟨UB, VB, hB⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary B
  set σA : Fin m → ℝ := fun i ↦ (Matrix.toEuclideanLin A).singularValues i
  set σB : Fin n → ℝ := fun j ↦ (Matrix.toEuclideanLin B).singularValues j
  let U : Matrix.unitaryGroup (Fin m × Fin n) ℂ :=
    ⟨(UA : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (UB : Matrix (Fin n) (Fin n) ℂ),
      kronecker_mem_unitaryGroup UA UB⟩
  let V : Matrix.unitaryGroup (Fin m × Fin n) ℂ :=
    ⟨(VA : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (VB : Matrix (Fin n) (Fin n) ℂ),
      kronecker_mem_unitaryGroup VA VB⟩
  have hAB : A ⊗ₖ B =
      (U : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) *
        Matrix.diagonal (fun p : Fin m × Fin n ↦ (σA p.1 : ℂ) * (σB p.2 : ℂ)) *
        (V : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) := by
    conv_lhs => rw [hA, hB]
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, Matrix.diagonal_kronecker_diagonal]
    rfl
  rw [hAB, Matrix.traceNorm_mul_unitary, Matrix.traceNorm_unitary_mul, Matrix.traceNorm_diagonal,
    Fintype.sum_prod_type, Matrix.traceNorm_eq_sum_singularValues_fin,
    Matrix.traceNorm_eq_sum_singularValues_fin, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_mul, Complex.norm_of_nonneg ((Matrix.toEuclideanLin A).singularValues_nonneg i),
    Complex.norm_of_nonneg ((Matrix.toEuclideanLin B).singularValues_nonneg j)]

/-- Exact trace norm of a single-site lift:
`(localQuditOp K d M k).traceNorm = d ^ (K - 1) * M.traceNorm`. -/
theorem traceNorm_localQuditOp (K d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) (k : Fin K) :
    (localQuditOp K d M k).traceNorm = (d : ℝ) ^ (K - 1) * M.traceNorm := by
  induction K with
  | zero => exact Fin.elim0 k
  | succ K ih =>
    cases K with
    | zero => rw [Fin.eq_zero k, localQuditOp_one_qudit, Matrix.traceNorm_submatrix_equiv]; simp
    | succ m =>
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · rw [localQuditOp_succ_last, Matrix.traceNorm_submatrix_equiv, traceNorm_kronecker,
          Matrix.traceNorm_one, Fintype.card_fin, Nat.cast_pow, Nat.add_sub_cancel]
      · rw [localQuditOp_succ_castSucc, Matrix.traceNorm_submatrix_equiv, traceNorm_kronecker,
          ih j, Matrix.traceNorm_one, Fintype.card_fin]
        simp only [Nat.add_sub_cancel, pow_succ]; ring

/-- Strict positivity of `(localQuditOp K d M k).traceNorm` when `1 ≤ d` and `M ≠ 0`. -/
theorem traceNorm_localQuditOp_pos {K d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hd : 1 ≤ d)
    (hM : M ≠ 0) (k : Fin K) : 0 < (localQuditOp K d M k).traceNorm := by
  rw [traceNorm_localQuditOp]
  exact mul_pos (pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (by omega)) (K - 1))
    (Matrix.traceNorm_pos_iff_ne_zero.mpr hM)

/-- For `1 ≤ d` and `M ≠ 0`, the lifted `K`-qudit operator `localQuditOp K d M k` is nonzero. -/
theorem localQuditOp_ne_zero {K d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hd : 1 ≤ d) (hM : M ≠ 0)
    (k : Fin K) : localQuditOp K d M k ≠ 0 :=
  Matrix.traceNorm_pos_iff_ne_zero.mp (traceNorm_localQuditOp_pos hd hM k)

/-- Family of local dephasing jump operators `L_k = J_z^{(k)}` on the `K`-qudit chain. -/
def isingJumpJz (K d : ℕ) : Fin K → Matrix (Fin (d ^ K)) (Fin (d ^ K)) ℂ :=
  fun k ↦ localQuditOp K d (quditJz d) k

/-- Definitional expansion of `isingJumpJz`. -/
theorem isingJumpJz_def (K d : ℕ) : isingJumpJz K d = fun k ↦ localQuditOp K d (quditJz d) k := by
  rfl

/-- Evaluation of `isingJumpJz K d` at site `k`. -/
@[simp, grind =]
theorem isingJumpJz_apply (K d : ℕ) (k : Fin K) :
    isingJumpJz K d k = localQuditOp K d (quditJz d) k := by rfl

/-- Every jump operator `isingJumpJz K d k` is Hermitian. -/
theorem isHermitian_isingJumpJz (K d : ℕ) (k : Fin K) : (isingJumpJz K d k).IsHermitian :=
  isHermitian_localQuditOp K d (isHermitian_quditJz d) k

/-- Family of local bit-flip jump operators `L_k = J_x^{(k)}` on the `K`-qudit chain. -/
def isingJumpJx (K d : ℕ) : Fin K → Matrix (Fin (d ^ K)) (Fin (d ^ K)) ℂ :=
  fun k ↦ localQuditOp K d (quditJx d) k

/-- Definitional expansion of `isingJumpJx`. -/
theorem isingJumpJx_def (K d : ℕ) : isingJumpJx K d = fun k ↦ localQuditOp K d (quditJx d) k := by
  rfl

/-- Evaluation of `isingJumpJx K d` at site `k`. -/
@[simp, grind =]
theorem isingJumpJx_apply (K d : ℕ) (k : Fin K) :
    isingJumpJx K d k = localQuditOp K d (quditJx d) k := by rfl

/-- Every jump operator `isingJumpJx K d k` is Hermitian. -/
theorem isHermitian_isingJumpJx (K d : ℕ) (k : Fin K) : (isingJumpJx K d k).IsHermitian :=
  isHermitian_localQuditOp K d (isHermitian_quditJx d) k

/-- Nearest-neighbor coupling matrix `g_{k, l} = δ_{k + 1, l} · gt` on `Fin K`. -/
def nearestNeighborCoupling (K : ℕ) (gt : ℝ) : Fin K → Fin K → ℝ :=
  fun (k l : Fin K) ↦ if (k : ℕ) + 1 = (l : ℕ) then gt else 0

/-- Definitional expansion of `nearestNeighborCoupling`. -/
theorem nearestNeighborCoupling_def (K : ℕ) (gt : ℝ) :
    nearestNeighborCoupling K gt = fun (k l : Fin K) ↦
      if (k : ℕ) + 1 = (l : ℕ) then gt else 0 := by rfl

/-- Evaluation of `nearestNeighborCoupling` at `(k, l)`. -/
@[simp, grind =]
theorem nearestNeighborCoupling_apply (K : ℕ) (gt : ℝ) (k l : Fin K) :
    nearestNeighborCoupling K gt k l = if (k : ℕ) + 1 = (l : ℕ) then gt else 0 := by rfl

/-- **`K`-qudit X-X Ising chain Hamiltonian**:
`∑_{k} (a J_z^{(k)} + b (J_z^{(k)})^2) + ∑_{k < l} g_{k, l} J_x^{(k)} J_x^{(l)}` on `ℂ^{d^K}`. -/
def isingChainHamiltonian (K d : ℕ) (a b : ℝ) (g : Fin K → Fin K → ℝ) :
    Matrix (Fin (d ^ K)) (Fin (d ^ K)) ℂ :=
  (∑ k : Fin K,
      ((a : ℂ) • localQuditOp K d (quditJz d) k +
        (b : ℂ) • (localQuditOp K d (quditJz d) k ^ 2))) +
    ∑ k : Fin K, ∑ l ∈ Finset.univ.filter (k < ·),
      (g k l : ℂ) • (localQuditOp K d (quditJx d) k * localQuditOp K d (quditJx d) l)

/-- Definitional expansion of `isingChainHamiltonian`. -/
theorem isingChainHamiltonian_def (K d : ℕ) (a b : ℝ) (g : Fin K → Fin K → ℝ) :
    isingChainHamiltonian K d a b g =
      (∑ k : Fin K,
          ((a : ℂ) • localQuditOp K d (quditJz d) k +
            (b : ℂ) • (localQuditOp K d (quditJz d) k ^ 2))) +
        ∑ k : Fin K, ∑ l ∈ Finset.univ.filter (k < ·),
          (g k l : ℂ) • (localQuditOp K d (quditJx d) k * localQuditOp K d (quditJx d) l) := by
  rfl

private lemma isHermitian_ofReal_smul {n : Type*} (r : ℝ) {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

/-- The `K`-qudit X-X Ising chain Hamiltonian is Hermitian for all `K`, `d`, drift coefficients
`a, b : ℝ`, and coupling arrays `g : Fin K → Fin K → ℝ`. -/
theorem isHermitian_isingChainHamiltonian (K d : ℕ) (a b : ℝ) (g : Fin K → Fin K → ℝ) :
    (isingChainHamiltonian K d a b g).IsHermitian := by
  rw [isingChainHamiltonian_def]
  refine Matrix.IsHermitian.add ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hJz : (localQuditOp K d (quditJz d) k).IsHermitian :=
      isHermitian_localQuditOp K d (isHermitian_quditJz d) k
    have hJz2 : (localQuditOp K d (quditJz d) k ^ 2).IsHermitian := by
      rw [sq, Matrix.IsHermitian, Matrix.conjTranspose_mul, hJz.eq]
    exact ((isHermitian_ofReal_smul a hJz).add (isHermitian_ofReal_smul b hJz2)).eq
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hkl : k ≠ l := ne_of_lt (Finset.mem_filter.mp hl).2
    have hJx_k := isHermitian_localQuditOp K d (isHermitian_quditJx d) k
    have hJx_l := isHermitian_localQuditOp K d (isHermitian_quditJx d) l
    have hcomm := commute_localQuditOp_of_ne K d (quditJx d) (quditJx d) hkl
    have hprod : (localQuditOp K d (quditJx d) k * localQuditOp K d (quditJx d) l).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hJx_l.eq, hJx_k.eq, hcomm.symm.eq]
    exact (isHermitian_ofReal_smul (g k l) hprod).eq

/-- At zero X-X coupling (`g = 0`), `isingChainHamiltonian K d a b 0` reduces to an explicit
diagonal drift matrix in the computational `K`-qudit basis. -/
theorem isingChainHamiltonian_zero_coupling_eq_diagonal (K d : ℕ) (a b : ℝ) :
    isingChainHamiltonian K d a b 0 =
      Matrix.diagonal fun p : Fin (d ^ K) ↦
        ∑ k : Fin K,
          ((a : ℂ) * (((d : ℂ) - 1 - 2 * (((quditIndexEquiv K d).symm p k : ℕ) : ℂ)) / 2) +
            (b : ℂ) *
              (((d : ℂ) - 1 - 2 * (((quditIndexEquiv K d).symm p k : ℕ) : ℂ)) / 2) ^ 2) := by
  rw [isingChainHamiltonian_def]
  have hint : (∑ k : Fin K, ∑ l ∈ Finset.univ.filter (k < ·),
      ((0 : Fin K → Fin K → ℝ) k l : ℂ) •
        (localQuditOp K d (quditJx d) k * localQuditOp K d (quditJx d) l)) = 0 := by simp
  rw [hint, add_zero]
  ext p q
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq; simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← localQuditOp_pow, quditJz_eq_diagonal, Matrix.diagonal_pow, localQuditOp_diagonal,
      localQuditOp_diagonal]; simp
  · simp only [hpq, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← localQuditOp_pow, quditJz_eq_diagonal, Matrix.diagonal_pow, localQuditOp_diagonal,
      localQuditOp_diagonal]; simp [hpq]

/-- At zero coupling (`g = 0`), `isingChainHamiltonian K d a b 0` satisfies `Matrix.IsDiag`. -/
theorem isDiag_isingChainHamiltonian_zero_coupling (K d : ℕ) (a b : ℝ) :
    Matrix.IsDiag (isingChainHamiltonian K d a b 0) := by
  rw [isingChainHamiltonian_zero_coupling_eq_diagonal]; exact Matrix.isDiag_diagonal _

/-- When the quadratic drift coefficient `b` vanishes, `isingChainHamiltonian K d a 0 g` has trace
zero for all `K`, `d`, `a`, and `g`. -/
theorem trace_isingChainHamiltonian_zero_b (K d : ℕ) (a : ℝ) (g : Fin K → Fin K → ℝ) :
    (isingChainHamiltonian K d a 0 g).trace = 0 := by
  rw [isingChainHamiltonian_def, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_sum]
  have h1 : ∑ k : Fin K, ((a : ℂ) • localQuditOp K d (quditJz d) k +
      ((0 : ℝ) : ℂ) • (localQuditOp K d (quditJz d) k ^ 2)).trace = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [trace_localQuditOp]
  have h2 : ∑ k : Fin K, (∑ l ∈ Finset.univ.filter (k < ·),
      (g k l : ℂ) •
        (localQuditOp K d (quditJx d) k * localQuditOp K d (quditJx d) l)).trace = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Matrix.trace_sum]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hkl : k ≠ l := ne_of_lt (Finset.mem_filter.mp hl).2
    rw [Matrix.trace_smul, Matrix.trace]
    have htr0 : ∑ p : Fin (d ^ K),
        (localQuditOp K d (quditJx d) k * localQuditOp K d (quditJx d) l) p p = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [localQuditOp_eq_submatrix_piOp, localQuditOp_eq_submatrix_piOp, Matrix.submatrix_apply,
        Matrix.submatrix_apply, localQuditPiOp_apply, localQuditPiOp_apply]
      by_cases h : ∀ j, j ≠ k →
          (quditIndexEquiv K d).symm p j = (quditIndexEquiv K d).symm q j
      · rw [← h l hkl.symm, quditJx_apply_diag]; simp
      · simp [h]
    simp [htr0]
  rw [h1, h2, add_zero]

end MultiQuditAndIsingHamiltonian

/-! ### 3. `K`-Qudit GHZ State and Orthonormal Rank-Two Mixed Initial State -/

section GHZAndMixedInitialStates

/-- For `2 ≤ d` and `1 ≤ K`, the `K`-qudit Hilbert-space dimension satisfies `2 ≤ d ^ K`. -/
theorem two_le_pow_of_two_le {K d : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) : 2 ≤ d ^ K :=
  calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hK
    _ ≤ d ^ K := Nat.pow_le_pow_left hd K

/-- Normalized low-rank GHZ factor `Z₀ = (1 / √2) [1, 0, …, 0, 1]ᵀ ∈ ℂ^{d^K × 1}`. -/
def ghzFactor (K d : ℕ) : Matrix (Fin (d ^ K)) (Fin 1) ℂ :=
  Matrix.of fun (i : Fin (d ^ K)) (_ : Fin 1) ↦
    ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      ((if (i : ℕ) = 0 then 1 else 0) + (if (i : ℕ) = d ^ K - 1 then 1 else 0))

/-- Definitional expansion of `ghzFactor`. -/
theorem ghzFactor_def (K d : ℕ) :
    ghzFactor K d = Matrix.of fun (i : Fin (d ^ K)) (_ : Fin 1) ↦
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((if (i : ℕ) = 0 then 1 else 0) + (if (i : ℕ) = d ^ K - 1 then 1 else 0)) := by rfl

/-- Entrywise evaluation of `ghzFactor K d`. -/
@[simp, grind =]
theorem ghzFactor_apply (K d : ℕ) (i : Fin (d ^ K)) (c : Fin 1) :
    ghzFactor K d i c =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((if (i : ℕ) = 0 then 1 else 0) + (if (i : ℕ) = d ^ K - 1 then 1 else 0)) := by rfl

/-- When `2 ≤ d` and `1 ≤ K`, the two boundary indices `0` and `d ^ K - 1` are distinct, so
`ghzFactor K d i c` equals `1 / √2` at the two ends and `0` elsewhere. -/
theorem ghzFactor_apply_of_two_le {K d : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K)
    (i : Fin (d ^ K)) (c : Fin 1) :
    ghzFactor K d i c =
      if (i : ℕ) = 0 ∨ (i : ℕ) = d ^ K - 1 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0 := by
  have hpow : 2 ≤ d ^ K := two_le_pow_of_two_le hd hK
  rw [ghzFactor_apply]
  by_cases h0 : (i : ℕ) = 0
  · have hlast : (i : ℕ) ≠ d ^ K - 1 := by omega
    rw [ite_eq_left h0, ite_eq_right hlast, ite_eq_left (Or.inl h0), add_zero, mul_one]
  · by_cases hlast : (i : ℕ) = d ^ K - 1
    · rw [ite_eq_right h0, ite_eq_left hlast, ite_eq_left (Or.inr hlast), zero_add, mul_one]
    · rw [ite_eq_right h0, ite_eq_right hlast, ite_eq_right (not_or.mpr ⟨h0, hlast⟩), add_zero,
        mul_zero]

/-- `K`-qudit Greenberger–Horne–Zeilinger density matrix `ρ(0) = Z₀ Z₀ᴴ ∈ ℂ^{d^K × d^K}`. -/
def ghzState (K d : ℕ) : Matrix (Fin (d ^ K)) (Fin (d ^ K)) ℂ := ghzFactor K d * (ghzFactor K d)ᴴ

/-- Definitional expansion of `ghzState`. -/
theorem ghzState_def (K d : ℕ) : ghzState K d = ghzFactor K d * (ghzFactor K d)ᴴ := by rfl

/-- The `K`-qudit GHZ density matrix `ghzState K d` is positive semidefinite. -/
theorem posSemidef_ghzState (K d : ℕ) : (ghzState K d).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose (ghzFactor K d)

/-- The `K`-qudit GHZ density matrix `ghzState K d` is Hermitian. -/
theorem isHermitian_ghzState (K d : ℕ) : (ghzState K d).IsHermitian :=
  (posSemidef_ghzState K d).isHermitian

/-- **Four-corner entrywise formula for `ghzState`**: for `2 ≤ d` and `1 ≤ K`, `ghzState K d i j`
equals `1 / 2` on the four corners `{0, d ^ K - 1} × {0, d ^ K - 1}` and `0` everywhere else. -/
theorem ghzState_apply {K d : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) (i j : Fin (d ^ K)) :
    ghzState K d i j =
      if ((i : ℕ) = 0 ∨ (i : ℕ) = d ^ K - 1) ∧ ((j : ℕ) = 0 ∨ (j : ℕ) = d ^ K - 1) then
        (1 / 2 : ℂ)
      else 0 := by
  rw [ghzState_def, Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
    ghzFactor_apply_of_two_le hd hK i 0, ghzFactor_apply_of_two_le hd hK j 0]
  have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * star ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, div_mul_div_comm, one_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; rfl
  by_cases hi : (i : ℕ) = 0 ∨ (i : ℕ) = d ^ K - 1
  · by_cases hj : (j : ℕ) = 0 ∨ (j : ℕ) = d ^ K - 1
    · rw [ite_eq_left hi, ite_eq_left hj, ite_eq_left ⟨hi, hj⟩, hsq]
    · rw [ite_eq_left hi, ite_eq_right hj, ite_eq_right (fun h ↦ hj h.2), star_zero, mul_zero]
  · rw [ite_eq_right hi, zero_mul,
      ite_eq_right (fun h : ((i : ℕ) = 0 ∨ (i : ℕ) = d ^ K - 1) ∧
        ((j : ℕ) = 0 ∨ (j : ℕ) = d ^ K - 1) ↦ hi h.1)]

private lemma quditIndexEquiv_val_eq_zero_iff {K d : ℕ} (hd : 1 ≤ d) (x : Fin K → Fin d) :
    (quditIndexEquiv K d x : ℕ) = 0 ↔ ∀ k : Fin K, (x k : ℕ) = 0 := by
  have h0 := quditIndexEquiv_const_zero K hd
  refine ⟨fun hx k ↦ ?_, fun hx ↦ ?_⟩
  · have hfin : quditIndexEquiv K d x = quditIndexEquiv K d (fun _ ↦ ⟨0, hd⟩) :=
      Fin.ext (by rw [hx, h0])
    simpa using congrArg Fin.val (congrFun ((quditIndexEquiv K d).injective hfin) k)
  · rw [show x = fun _ ↦ ⟨0, hd⟩ from funext fun k ↦ Fin.ext (hx k), h0]

private lemma quditIndexEquiv_val_eq_pred_iff {K d : ℕ} (hd : 1 ≤ d) (x : Fin K → Fin d) :
    (quditIndexEquiv K d x : ℕ) = d ^ K - 1 ↔ ∀ k : Fin K, (x k : ℕ) = d - 1 := by
  have hp := quditIndexEquiv_const_pred K hd
  refine ⟨fun hx k ↦ ?_, fun hx ↦ ?_⟩
  · have hfin : quditIndexEquiv K d x =
        quditIndexEquiv K d (fun _ ↦ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) :=
      Fin.ext (by rw [hx, hp])
    simpa using congrArg Fin.val (congrFun ((quditIndexEquiv K d).injective hfin) k)
  · rw [show x = fun _ ↦ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ from funext fun k ↦ Fin.ext (hx k), hp]

/-- Multi-index computational basis formula for `ghzState K d` matching
`(1 / 2) (|0⟩^{⊗ K} + |d - 1⟩^{⊗ K}) (⟨0|^{⊗ K} + ⟨d - 1|^{⊗ K})`. -/
theorem ghzState_quditIndexEquiv_apply {K d : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K)
    (x y : Fin K → Fin d) :
    ghzState K d (quditIndexEquiv K d x) (quditIndexEquiv K d y) =
      if ((∀ k, (x k : ℕ) = 0) ∨ (∀ k, (x k : ℕ) = d - 1)) ∧
          ((∀ k, (y k : ℕ) = 0) ∨ (∀ k, (y k : ℕ) = d - 1)) then
        (1 / 2 : ℂ)
      else 0 := by
  have hd1 : 1 ≤ d := by omega
  rw [ghzState_apply hd hK]
  simp only [quditIndexEquiv_val_eq_zero_iff hd1, quditIndexEquiv_val_eq_pred_iff hd1]

/-- For `2 ≤ d` and `1 ≤ K`, the `K`-qudit GHZ density matrix has unit trace. -/
theorem trace_ghzState_eq_one {K d : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) :
    (ghzState K d).trace = 1 := by
  have hpow : 2 ≤ d ^ K := two_le_pow_of_two_le hd hK
  let i₀ : Fin (d ^ K) := ⟨0, by omega⟩
  let i₁ : Fin (d ^ K) := ⟨d ^ K - 1, by omega⟩
  have hne : i₀ ≠ i₁ := fun heq ↦ by
    have hval := congrArg Fin.val heq; dsimp [i₀, i₁] at hval; omega
  rw [Matrix.trace]
  have hsum : (∑ i : Fin (d ^ K), (ghzState K d).diag i) =
      ∑ i ∈ ({i₀, i₁} : Finset (Fin (d ^ K))), (ghzState K d).diag i := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [Matrix.diag_apply, ghzState_apply hd hK]
    simp [show (i : ℕ) ≠ 0 from fun h ↦ hi.1 (Fin.ext h),
      show (i : ℕ) ≠ d ^ K - 1 from fun h ↦ hi.2 (Fin.ext h)]
  rw [hsum, Finset.sum_pair hne, Matrix.diag_apply, Matrix.diag_apply,
    ghzState_apply hd hK i₀ i₀, ghzState_apply hd hK i₁ i₁]
  simp only [show (i₀ : ℕ) = 0 from rfl, show (i₁ : ℕ) = d ^ K - 1 from rfl,
    true_or, or_true, and_self, ↓reduceIte]
  norm_num

/-- For `2 ≤ d` and `1 ≤ K`, the GHZ low-rank factor `ghzFactor K d` has unit Frobenius norm. -/
theorem frobeniusNorm_ghzFactor_eq_one {K d : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) :
    frobeniusNorm (ghzFactor K d) = 1 := by
  refine (sq_eq_sq₀ (frobeniusNorm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, frobeniusNorm_sq_eq_re_trace_mul_conjTranspose, ← ghzState_def,
    trace_ghzState_eq_one hd hK, Complex.one_re]

/-- For `2 ≤ d` and `1 ≤ K`, the `K`-qudit GHZ density matrix has unit trace norm. -/
theorem traceNorm_ghzState_eq_one {K d : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) :
    (ghzState K d).traceNorm = 1 := by
  rw [ghzState_def, traceNorm_mul_conjTranspose_eq_frobeniusNorm_sq,
    frobeniusNorm_ghzFactor_eq_one hd hK, one_pow]

/-- Rank-one Hermitian operator `q qᴴ` associated with a complex vector `q : n → ℂ`. -/
def rankOneProj {n : Type*} (q : n → ℂ) : Matrix n n ℂ := Matrix.vecMulVec q (star q)

/-- Definitional expansion of `rankOneProj`. -/
theorem rankOneProj_def {n : Type*} (q : n → ℂ) : rankOneProj q = Matrix.vecMulVec q (star q) := by
  rfl

/-- Entrywise evaluation of `rankOneProj q`. -/
@[simp, grind =]
theorem rankOneProj_apply {n : Type*} (q : n → ℂ) (i j : n) :
    rankOneProj q i j = q i * star (q j) := by rfl

/-- Column-matrix Gram factorization `rankOneProj q = col * colᴴ` with `col i 0 = q i`. -/
theorem rankOneProj_eq_col_mul_conjTranspose {n : Type*} (q : n → ℂ) :
    rankOneProj q =
      (Matrix.of fun i (_ : Fin 1) ↦ q i) * (Matrix.of fun i (_ : Fin 1) ↦ q i)ᴴ := by
  ext i j; simp [Matrix.mul_apply]

/-- Every rank-one operator `rankOneProj q` is Hermitian. -/
theorem isHermitian_rankOneProj {n : Type*} (q : n → ℂ) : (rankOneProj q).IsHermitian := by
  ext i j; simp [mul_comm]

/-- Every rank-one operator `rankOneProj q` on a finite index type is positive semidefinite. -/
theorem posSemidef_rankOneProj {n : Type*} [Finite n] (q : n → ℂ) :
    (rankOneProj q).PosSemidef := by
  rw [rankOneProj_eq_col_mul_conjTranspose]; exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Trace of `rankOneProj q` equals the Euclidean inner product `star q ⬝ᵥ q`. -/
@[simp, grind =]
theorem trace_rankOneProj {n : Type*} [Fintype n] (q : n → ℂ) :
    (rankOneProj q).trace = star q ⬝ᵥ q := by
  simp only [Matrix.trace, Matrix.diag_apply, rankOneProj_apply, dotProduct, Pi.star_apply,
    mul_comm]

/-- Trace norm of `rankOneProj q` equals `(star q ⬝ᵥ q).re`. -/
theorem traceNorm_rankOneProj {n : Type*} [Fintype n] (q : n → ℂ) :
    (rankOneProj q).traceNorm = (star q ⬝ᵥ q).re := by
  rw [(posSemidef_rankOneProj q).traceNorm_eq_re_trace, RCLike.re_to_complex, trace_rankOneProj]

/-- Product identity `(q₁ q₁ᴴ) * (q₂ q₂ᴴ) = (q₁ᴴ q₂) • (q₁ q₂ᴴ)`. -/
theorem rankOneProj_mul {n : Type*} [Fintype n] (q₁ q₂ : n → ℂ) :
    rankOneProj q₁ * rankOneProj q₂ = (star q₁ ⬝ᵥ q₂) • Matrix.vecMulVec q₁ (star q₂) := by
  ext i j
  simp only [Matrix.mul_apply, rankOneProj_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, dotProduct, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For a unit vector `q` (`star q ⬝ᵥ q = 1`), `rankOneProj q` is idempotent. -/
theorem rankOneProj_mul_self_of_dotProduct_eq_one {n : Type*} [Fintype n] {q : n → ℂ}
    (hq : star q ⬝ᵥ q = 1) : rankOneProj q * rankOneProj q = rankOneProj q := by
  rw [rankOneProj_mul, hq, one_smul, rankOneProj_def]

/-- Orthogonal vectors `q₁, q₂` (`star q₁ ⬝ᵥ q₂ = 0`) yield `rankOneProj q₁ * rankOneProj q₂ = 0`.
-/
theorem rankOneProj_mul_of_dotProduct_eq_zero {n : Type*} [Fintype n] {q₁ q₂ : n → ℂ}
    (horth : star q₁ ⬝ᵥ q₂ = 0) : rankOneProj q₁ * rankOneProj q₂ = 0 := by
  rw [rankOneProj_mul, horth, zero_smul]

/-- Rank-two mixed initial density state `ρ(0) = (1 - δ / 2) q₁ q₁ᴴ + (δ / 2) q₂ q₂ᴴ`. -/
def mixedTwoRankState {n : Type*} (q₁ q₂ : n → ℂ) (δ : ℝ) : Matrix n n ℂ :=
  ((1 - δ / 2 : ℝ) : ℂ) • rankOneProj q₁ + ((δ / 2 : ℝ) : ℂ) • rankOneProj q₂

/-- Definitional expansion of `mixedTwoRankState`. -/
theorem mixedTwoRankState_def {n : Type*} (q₁ q₂ : n → ℂ) (δ : ℝ) :
    mixedTwoRankState q₁ q₂ δ =
      ((1 - δ / 2 : ℝ) : ℂ) • rankOneProj q₁ + ((δ / 2 : ℝ) : ℂ) • rankOneProj q₂ := by rfl

/-- Entrywise evaluation of `mixedTwoRankState`. -/
@[simp, grind =]
theorem mixedTwoRankState_apply {n : Type*} (q₁ q₂ : n → ℂ) (δ : ℝ) (i j : n) :
    mixedTwoRankState q₁ q₂ δ i j =
      ((1 - δ / 2 : ℝ) : ℂ) * (q₁ i * star (q₁ j)) +
        ((δ / 2 : ℝ) : ℂ) * (q₂ i * star (q₂ j)) := by rfl

/-- `mixedTwoRankState q₁ q₂ δ` is Hermitian for all `q₁, q₂` and `δ : ℝ`. -/
theorem isHermitian_mixedTwoRankState {n : Type*} (q₁ q₂ : n → ℂ) (δ : ℝ) :
    (mixedTwoRankState q₁ q₂ δ).IsHermitian :=
  (isHermitian_ofReal_smul (1 - δ / 2) (isHermitian_rankOneProj q₁)).add
    (isHermitian_ofReal_smul (δ / 2) (isHermitian_rankOneProj q₂))

/-- When `0 ≤ δ ≤ 2`, `mixedTwoRankState q₁ q₂ δ` is positive semidefinite. -/
theorem posSemidef_mixedTwoRankState {n : Type*} [Finite n] (q₁ q₂ : n → ℂ) {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₂ : δ ≤ 2) : (mixedTwoRankState q₁ q₂ δ).PosSemidef := by
  have hw₁_real : (0 : ℝ) ≤ 1 - δ / 2 := by linarith
  have hw₂_real : (0 : ℝ) ≤ δ / 2 := by linarith
  exact ((posSemidef_rankOneProj q₁).smul (RCLike.ofReal_nonneg.mpr hw₁_real)).add
    ((posSemidef_rankOneProj q₂).smul (RCLike.ofReal_nonneg.mpr hw₂_real))

/-- For unit vectors `q₁, q₂` (`star q₁ ⬝ᵥ q₁ = 1`, `star q₂ ⬝ᵥ q₂ = 1`),
`mixedTwoRankState q₁ q₂ δ` has unit trace for every `δ : ℝ`. -/
theorem trace_mixedTwoRankState_eq_one {n : Type*} [Fintype n] {q₁ q₂ : n → ℂ}
    (hq₁ : star q₁ ⬝ᵥ q₁ = 1) (hq₂ : star q₂ ⬝ᵥ q₂ = 1) (δ : ℝ) :
    (mixedTwoRankState q₁ q₂ δ).trace = 1 := by
  rw [mixedTwoRankState_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    trace_rankOneProj, trace_rankOneProj, hq₁, hq₂, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  push_cast; ring

/-- For unit vectors `q₁, q₂` and `0 ≤ δ ≤ 2`, `mixedTwoRankState q₁ q₂ δ` has unit trace norm. -/
theorem traceNorm_mixedTwoRankState_eq_one {n : Type*} [Fintype n] {q₁ q₂ : n → ℂ}
    (hq₁ : star q₁ ⬝ᵥ q₁ = 1) (hq₂ : star q₂ ⬝ᵥ q₂ = 1) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₂ : δ ≤ 2) :
    (mixedTwoRankState q₁ q₂ δ).traceNorm = 1 := by
  rw [(posSemidef_mixedTwoRankState q₁ q₂ hδ₀ hδ₂).traceNorm_eq_re_trace, RCLike.re_to_complex,
    trace_mixedTwoRankState_eq_one hq₁ hq₂ δ, Complex.one_re]

/-- For unit orthogonal vectors `q₁, q₂ : n → ℂ`, the difference of rank-one projections
`rankOneProj q₂ - rankOneProj q₁` has trace norm `2`. -/
theorem traceNorm_rankOneProj_sub_rankOneProj {n : Type*} [Fintype n] {q₁ q₂ : n → ℂ}
    (hq₁ : star q₁ ⬝ᵥ q₁ = 1) (hq₂ : star q₂ ⬝ᵥ q₂ = 1) (horth : star q₁ ⬝ᵥ q₂ = 0) :
    (rankOneProj q₂ - rankOneProj q₁).traceNorm = 2 := by
  classical
  let P₁ : Matrix n n ℂ := rankOneProj q₁
  let P₂ : Matrix n n ℂ := rankOneProj q₂
  let U : Matrix n n ℂ := 1 - (2 : ℂ) • P₁
  have hP₁_sq : P₁ * P₁ = P₁ := rankOneProj_mul_self_of_dotProduct_eq_one hq₁
  have hP₁P₂ : P₁ * P₂ = 0 := rankOneProj_mul_of_dotProduct_eq_zero horth
  have hU_herm : Uᴴ = U := by
    dsimp [U, P₁]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      star_ofNat, (isHermitian_rankOneProj q₁).eq]
  have hU_sq : U * U = 1 := by
    have hexp : U * U = 1 - (2 : ℂ) • P₁ - (2 : ℂ) • P₁ + (4 : ℂ) • (P₁ * P₁) := by
      ext i j
      simp only [U, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub,
        Matrix.mul_one, Matrix.mul_smul, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]; ring
    rw [hexp, hP₁_sq]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hU_mem : U ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hU_herm, hU_sq]
  have hmul : U * (P₂ - P₁) = P₂ + P₁ := by
    have hexp : U * (P₂ - P₁) = P₂ - P₁ - (2 : ℂ) • (P₁ * P₂) + (2 : ℂ) • (P₁ * P₁) := by
      ext i j
      simp only [U, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hexp, hP₁P₂, hP₁_sq, smul_zero, sub_zero]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hpsd : (P₂ + P₁).PosSemidef := (posSemidef_rankOneProj q₂).add (posSemidef_rankOneProj q₁)
  calc (P₂ - P₁).traceNorm
      = (((⟨U, hU_mem⟩ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * (P₂ - P₁)).traceNorm :=
          (Matrix.traceNorm_unitary_mul ⟨U, hU_mem⟩ (P₂ - P₁)).symm
    _ = (P₂ + P₁).traceNorm := by change (U * (P₂ - P₁)).traceNorm = _; rw [hmul]
    _ = (P₂ + P₁).trace.re := by rw [hpsd.traceNorm_eq_re_trace, RCLike.re_to_complex]
    _ = 2 := by rw [Matrix.trace_add, trace_rankOneProj, trace_rankOneProj, hq₂, hq₁]; norm_num

/-- **Exact initial low-rank trace-norm error identity**: for unit orthogonal vectors
`q₁, q₂ : n → ℂ` and `0 ≤ δ`, `(mixedTwoRankState q₁ q₂ δ - rankOneProj q₁).traceNorm = δ`. -/
theorem traceNorm_mixedTwoRankState_sub_rankOneProj {n : Type*} [Fintype n]
    {q₁ q₂ : n → ℂ} (hq₁ : star q₁ ⬝ᵥ q₁ = 1) (hq₂ : star q₂ ⬝ᵥ q₂ = 1)
    (horth : star q₁ ⬝ᵥ q₂ = 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    (mixedTwoRankState q₁ q₂ δ - rankOneProj q₁).traceNorm = δ := by
  have hdiff : mixedTwoRankState q₁ q₂ δ - rankOneProj q₁ =
      ((δ / 2 : ℝ) : ℂ) • (rankOneProj q₂ - rankOneProj q₁) := by
    ext i j
    simp only [mixedTwoRankState_apply, rankOneProj_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]; push_cast; ring
  have hhalf : 0 ≤ δ / 2 := by linarith
  rw [hdiff, Matrix.traceNorm_smul, Complex.norm_of_nonneg hhalf,
    traceNorm_rankOneProj_sub_rankOneProj hq₁ hq₂ horth]; ring

/-- Non-vacuity witness on the `K`-qudit space `Fin (d ^ K)` for every `2 ≤ d`, `1 ≤ K`, and
`0 ≤ δ ≤ 2`: the symmetric and antisymmetric GHZ vectors `q₁, q₂` are unit orthogonal with
`rankOneProj q₁ = ghzState K d`, so `mixedTwoRankState q₁ q₂ δ` is a positive-semidefinite
unit-trace density state at exact trace-norm distance `δ` from `ghzState K d`. -/
theorem exists_qudit_orthonormal_ghz_mixedTwoRankState {K d : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₂ : δ ≤ 2) :
    ∃ q₁ q₂ : Fin (d ^ K) → ℂ,
      star q₁ ⬝ᵥ q₁ = 1 ∧ star q₂ ⬝ᵥ q₂ = 1 ∧ star q₁ ⬝ᵥ q₂ = 0 ∧
        rankOneProj q₁ = ghzState K d ∧
        (mixedTwoRankState q₁ q₂ δ).PosSemidef ∧
        (mixedTwoRankState q₁ q₂ δ).trace = 1 ∧
        (mixedTwoRankState q₁ q₂ δ - ghzState K d).traceNorm = δ := by
  have hpow : 2 ≤ d ^ K := two_le_pow_of_two_le hd hK
  let i₀ : Fin (d ^ K) := ⟨0, by omega⟩
  let i₁ : Fin (d ^ K) := ⟨d ^ K - 1, by omega⟩
  have hne : i₀ ≠ i₁ := fun heq ↦ by
    have hval := congrArg Fin.val heq; dsimp [i₀, i₁] at hval; omega
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hc_conj : star c = c := by simp [c]
  have hc_sq : c * c = (1 / 2 : ℂ) := by
    dsimp [c]
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; rfl
  let q₁ : Fin (d ^ K) → ℂ := fun i ↦ ghzFactor K d i 0
  let q₂ : Fin (d ^ K) → ℂ := fun i ↦
    c * ((if (i : ℕ) = 0 then 1 else 0) - (if (i : ℕ) = d ^ K - 1 then 1 else 0))
  have hq₁_eq : rankOneProj q₁ = ghzState K d := by
    have hcol : (Matrix.of fun i (_ : Fin 1) ↦ q₁ i) = ghzFactor K d := by
      ext i r; rw [Fin.eq_zero r]; rfl
    rw [ghzState_def, rankOneProj_eq_col_mul_conjTranspose, hcol]
  have hq₁_norm : star q₁ ⬝ᵥ q₁ = 1 := by
    rw [← trace_rankOneProj, hq₁_eq, trace_ghzState_eq_one hd hK]
  have hdot_pair (f : Fin (d ^ K) → ℂ) (hf : ∀ i, i ≠ i₀ → i ≠ i₁ → f i = 0) :
      (∑ i : Fin (d ^ K), f i) = f i₀ + f i₁ := by
    rw [← Finset.sum_subset (s₁ := {i₀, i₁}) (Finset.subset_univ _) fun i _ hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; exact hf i hi.1 hi.2]
    exact Finset.sum_pair hne
  have hv0_ne : (0 : ℕ) ≠ d ^ K - 1 := by omega
  have hq₂_i₀ : q₂ i₀ = c := by simp [q₂, i₀, hv0_ne]
  have hq₂_i₁ : q₂ i₁ = -c := by simp [q₂, i₁, hv0_ne.symm]
  have hq₁_i₀ : q₁ i₀ = c := by simp [q₁, ghzFactor_apply, c, i₀, hv0_ne]
  have hq₁_i₁ : q₁ i₁ = c := by simp [q₁, ghzFactor_apply, c, i₁, hv0_ne.symm]
  have hq₂_norm : star q₂ ⬝ᵥ q₂ = 1 := by
    rw [dotProduct, hdot_pair _ fun i h0 h1 ↦ by
      simp [q₂, show (i : ℕ) ≠ 0 from fun h ↦ h0 (Fin.ext h),
        show (i : ℕ) ≠ d ^ K - 1 from fun h ↦ h1 (Fin.ext h)]]
    rw [Pi.star_apply, Pi.star_apply, hq₂_i₀, hq₂_i₁, star_neg, hc_conj, neg_mul_neg, hc_sq]
    norm_num
  have horth : star q₁ ⬝ᵥ q₂ = 0 := by
    rw [dotProduct, hdot_pair _ fun i h0 h1 ↦ by
      simp [q₂, show (i : ℕ) ≠ 0 from fun h ↦ h0 (Fin.ext h),
        show (i : ℕ) ≠ d ^ K - 1 from fun h ↦ h1 (Fin.ext h)]]
    rw [Pi.star_apply, Pi.star_apply, hq₁_i₀, hq₁_i₁, hq₂_i₀, hq₂_i₁, hc_conj]; ring
  refine ⟨q₁, q₂, hq₁_norm, hq₂_norm, horth, hq₁_eq,
    posSemidef_mixedTwoRankState q₁ q₂ hδ₀ hδ₂,
    trace_mixedTwoRankState_eq_one hq₁_norm hq₂_norm δ, ?_⟩
  rw [← hq₁_eq]
  exact traceNorm_mixedTwoRankState_sub_rankOneProj hq₁_norm hq₂_norm horth hδ₀

end GHZAndMixedInitialStates

end Papers.arxiv_2408_13601
