module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi
   Wu, "Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding",
   arXiv:2401.08550 (v1), https://arxiv.org/abs/2401.08550, DOI:
   https://doi.org/10.22331/q-2025-09-11-1857. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08550.SparseEmbeddings.Circulant

import PaperLib.InformationTheory.QuantumCode.PauliStabilizer

/-!
# Circulant Antiferromagnetic Embedding for Cycle Adjacency Matrices

Formalizes the `m`-qubit circulant antiferromagnetic computational-basis encoding
(`tab:antiferro_code_circulant`), gauge equivalence with `circUnaryCode`, penalty Hamiltonian
`circAntiferroHpen` (vanishing at `m = 2`, `n = 8` spectrum, and uniform gap `4` for `m ≥ 3`),
and cycle-adjacency embedding `circAntiferroQ` (`append:circ-antiferro`).

## Main declarations

- `Papers.«arxiv-2401.08550».circAntiferroMask`, `circAntiferroCode`, `circAntiferroIsometry`,
  `isIsometry_circAntiferroIsometry`, `circAntiferro_table_n8`.
- `Papers.«arxiv-2401.08550».circAntiferroHpen`, `circAntiferroHpen_two_eq_zero`,
  `circAntiferro_eight_spectrum`, `circAntiferroHpen_ground_energy`,
  `circAntiferroIsometry_conjTranspose_mul_circAntiferroHpen`, `circAntiferroHpen_gap_four`.
- `Papers.«arxiv-2401.08550».circAntiferroQ`, `isHermitian_circAntiferroQ`,
  `hasMaxPauliWeight_circAntiferroQ`, `circAntiferroQ_compress_eq`.

## Source correspondence

Corresponds to `arXiv:2401.08550v1`:
- `appendix.tex:582-650` (`\label{append:circ-antiferro}`, `\label{tab:antiferro_code_circulant}`):
  circulant antiferromagnetic code, `n = 8` spectrum, and Circulant antiferromagnetic embedding
  proposition.

## Formalization notes

1. In `appendix.tex:625`, the text claims spectral gap `4` for all even `n ≥ 4`. At `n = 4`
   (`m = 2`), `circAntiferroHpen 2 = 0` because all `4 = 2^2` basis states are codewords; spectral
   gap `4` holds for all `m ≥ 3` (`n ≥ 6` even).
2. In `appendix.tex:645`, the off-diagonal condition `|k - l| = 1` omits the cyclic wrap-around
   edge `(1, n)`. `circAntiferroQ_compress_eq` proves compression to
   `(SimpleGraph.cycleGraph (2 * m)).adjMatrix ℂ` for all `m ≥ 2`.
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator

noncomputable section

/-! ### 1. Circulant Antiferromagnetic Code and Gauge Mask (`append:circ-antiferro`) -/

/-- `m`-qubit circulant antiferromagnetic gauge mask: `1` at odd 0-based qubit positions. -/
def circAntiferroMask (m : ℕ) : QubitBasis m :=
  fun i ↦ if i.1 % 2 = 1 then 1 else 0

@[simp, grind =] theorem circAntiferroMask_apply (m : ℕ) (i : Fin m) :
    circAntiferroMask m i = if i.1 % 2 = 1 then 1 else 0 := by
  unfold circAntiferroMask; rfl

/-- `m`-qubit circulant antiferromagnetic codeword for `j : Fin (2 * m)`
(`tab:antiferro_code_circulant`, `appendix.tex:584-590`). -/
def circAntiferroCode (m : ℕ) (j : Fin (2 * m)) : QubitBasis m :=
  fun i ↦
    if j.1 < m then
      (if i.1 < j.1 then (if i.1 % 2 = 0 then 1 else 0) else (if i.1 % 2 = 1 then 1 else 0))
    else
      (if i.1 < j.1 - m then (if i.1 % 2 = 1 then 1 else 0) else (if i.1 % 2 = 0 then 1 else 0))

theorem circAntiferroCode_def (m : ℕ) (j : Fin (2 * m)) :
    circAntiferroCode m j = fun i ↦
      if j.1 < m then
        (if i.1 < j.1 then (if i.1 % 2 = 0 then 1 else 0) else (if i.1 % 2 = 1 then 1 else 0))
      else
        (if i.1 < j.1 - m then (if i.1 % 2 = 1 then 1 else 0)
          else (if i.1 % 2 = 0 then 1 else 0)) := by
  unfold circAntiferroCode; rfl

@[simp, grind =] theorem circAntiferroCode_apply (m : ℕ) (j : Fin (2 * m)) (i : Fin m) :
    circAntiferroCode m j i =
      if j.1 < m then
        (if i.1 < j.1 then (if i.1 % 2 = 0 then 1 else 0) else (if i.1 % 2 = 1 then 1 else 0))
      else
        (if i.1 < j.1 - m then (if i.1 % 2 = 1 then 1 else 0)
          else (if i.1 % 2 = 0 then 1 else 0)) := by
  unfold circAntiferroCode; rfl

/-- Gauge relation: `circAntiferroCode m j = circUnaryCode m j + circAntiferroMask m`. -/
theorem circAntiferroCode_eq_circUnaryCode_add_mask (m : ℕ) (j : Fin (2 * m)) :
    circAntiferroCode m j = circUnaryCode m j + circAntiferroMask m := by
  ext i
  simp only [circAntiferroCode_apply, Pi.add_apply, circUnaryCode_apply, circAntiferroMask_apply]
  rcases Nat.mod_two_eq_zero_or_one i.1 with h0 | h1
  · by_cases hjm : j.1 < m <;> by_cases hij : i.1 < j.1 <;> by_cases hijm : i.1 < j.1 - m <;>
      simp only [h0, hjm, hij, hijm, ↓reduceIte] <;> decide
  · by_cases hjm : j.1 < m <;> by_cases hij : i.1 < j.1 <;> by_cases hijm : i.1 < j.1 - m <;>
      simp only [h1, hjm, hij, hijm, ↓reduceIte] <;> decide

private lemma circAntiferroMask_add_self (m : ℕ) :
    circAntiferroMask m + circAntiferroMask m = 0 := by
  ext i; simp only [Pi.add_apply, Pi.zero_apply, circAntiferroMask_apply]
  split_ifs <;> decide

/-- Distinct indices `j ≠ k` have distinct circulant antiferromagnetic codewords. -/
theorem circAntiferroCode_injective (m : ℕ) : Function.Injective (circAntiferroCode m) := by
  intro j k hjk
  apply circUnaryCode_injective m
  have h1 := congrArg (· + circAntiferroMask m) hjk
  rw [circAntiferroCode_eq_circUnaryCode_add_mask, circAntiferroCode_eq_circUnaryCode_add_mask,
    add_assoc, add_assoc, circAntiferroMask_add_self, add_zero, add_zero] at h1
  exact h1

/-- Column isometry lifting the `2 * m` circulant antiferromagnetic codewords into `ℂ^(2^m)`. -/
def circAntiferroIsometry (m : ℕ) : Matrix (QubitBasis m) (Fin (2 * m)) ℂ :=
  basisLift (circAntiferroCode m)

theorem circAntiferroIsometry_def (m : ℕ) :
    circAntiferroIsometry m = basisLift (circAntiferroCode m) := by
  unfold circAntiferroIsometry; rfl

/-- `circAntiferroIsometry m` is an isometric embedding (`Vᴴ * V = 1`). -/
theorem isIsometry_circAntiferroIsometry (m : ℕ) : IsIsometry (circAntiferroIsometry m) :=
  isIsometry_basisLift (circAntiferroCode_injective m)

/-- Verification of `tab:antiferro_code_circulant` (`appendix.tex:594-610`) for `n = 8` (`m = 4`).
-/
theorem circAntiferro_table_n8 :
    circAntiferroCode 4 0 = codeBits 4 0b1010 ∧
    circAntiferroCode 4 1 = codeBits 4 0b1011 ∧
    circAntiferroCode 4 2 = codeBits 4 0b1001 ∧
    circAntiferroCode 4 3 = codeBits 4 0b1101 ∧
    circAntiferroCode 4 4 = codeBits 4 0b0101 ∧
    circAntiferroCode 4 5 = codeBits 4 0b0100 ∧
    circAntiferroCode 4 6 = codeBits 4 0b0110 ∧
    circAntiferroCode 4 7 = codeBits 4 0b0010 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;>
    simp only [circAntiferroCode_apply, codeBits_apply] <;> fin_cases i <;> decide

/-! ### 2. Penalty Hamiltonian and Spectral Gap (`append:circ-antiferro`) -/

/-- Penalty Hamiltonian `Hpen_{circ-antiferro} = ∑_{j=1}^{m-1} Z_{j+1} Z_j - (-1)^m Z_m Z_1`
(`appendix.tex:616`) on `m` qubits (zero when `m < 2`). -/
def circAntiferroHpen (m : ℕ) : QubitOp m :=
  if h : 2 ≤ m then
    (∑ j : Fin (m - 1), pauliZAt ⟨j.1 + 1, by omega⟩ * pauliZAt ⟨j.1, by omega⟩) -
      (((-1 : ℝ) ^ m : ℝ) : ℂ) • (pauliZAt ⟨m - 1, by omega⟩ * pauliZAt ⟨0, by omega⟩)
  else 0

theorem circAntiferroHpen_def (m : ℕ) :
    circAntiferroHpen m = if h : 2 ≤ m then
      (∑ j : Fin (m - 1), pauliZAt ⟨j.1 + 1, by omega⟩ * pauliZAt ⟨j.1, by omega⟩) -
        (((-1 : ℝ) ^ m : ℝ) : ℂ) • (pauliZAt ⟨m - 1, by omega⟩ * pauliZAt ⟨0, by omega⟩)
    else 0 := by
  unfold circAntiferroHpen; rfl

/-- `circAntiferroHpen m` is Hermitian. -/
theorem isHermitian_circAntiferroHpen (m : ℕ) : (circAntiferroHpen m).IsHermitian := by
  rw [circAntiferroHpen_def]
  split_ifs with h
  · refine Matrix.IsHermitian.sub ?_ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (isHermitian_pauliZAt_mul _ _).eq
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (isHermitian_pauliZAt_mul _ _).eq]
  · exact Matrix.isHermitian_zero

/-- `circAntiferroHpen m` is 2-local (`HasMaxPauliWeight 2`). -/
theorem hasMaxPauliWeight_circAntiferroHpen (m : ℕ) :
    HasMaxPauliWeight 2 (circAntiferroHpen m) := by
  rw [circAntiferroHpen_def]
  split_ifs with h
  · exact hasMaxPauliWeight_sub
      (hasMaxPauliWeight_sum _ _ fun j _ ↦ hasMaxPauliWeight_pauliZAt_mul _ _)
      (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_pauliZAt_mul _ _))
  · exact hasMaxPauliWeight_zero 2

/-- At `m = 2` (`n = 4`), `circAntiferroHpen 2 = 0` (`appendix.tex:625` spectral-gap erratum). -/
theorem circAntiferroHpen_two_eq_zero : circAntiferroHpen 2 = 0 := by
  rw [circAntiferroHpen_def]
  simp only [le_refl, ↓reduceDIte]
  have hsum : (∑ j : Fin (2 - 1),
      pauliZAt (⟨j.1 + 1, by omega⟩ : Fin 2) * pauliZAt ⟨j.1, by omega⟩) =
      pauliZAt ⟨1, by omega⟩ * pauliZAt ⟨0, by omega⟩ :=
    Fin.sum_univ_one _
  rw [hsum]
  norm_num [sub_self]

private lemma neg_one_pow_add_circMask {m : ℕ} (σ : QubitBasis m) (i : Fin m) :
    (-1 : ℂ) ^ ((σ + circAntiferroMask m) i).val =
      (if i.1 % 2 = 1 then (-1 : ℂ) else 1) * (-1 : ℂ) ^ (σ i).val := by
  simp only [Pi.add_apply, circAntiferroMask_apply]
  rcases Nat.mod_two_eq_zero_or_one i.1 with h0 | h1
  · simp [h0]
  · simp only [h1, ↓reduceIte]
    have hx : σ i = 0 ∨ σ i = 1 :=
      match σ i with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
    rcases hx with hx0 | hx1
    · simp [hx0, show (1 : ZMod 2).val = 1 by rfl]
    · simp [hx1, show (1 : ZMod 2).val = 1 by rfl, show (1 + 1 : ZMod 2) = 0 by decide]

/-- Gauge equivalence of penalty operators:
`circAntiferroHpen m σ τ = circUnaryHpen m (σ + circAntiferroMask m) (τ + circAntiferroMask m)`. -/
theorem circAntiferroHpen_apply_shift (m : ℕ) (σ τ : QubitBasis m) :
    circAntiferroHpen m σ τ =
      circUnaryHpen m (σ + circAntiferroMask m) (τ + circAntiferroMask m) := by
  by_cases hm : 2 ≤ m
  · rw [circAntiferroHpen_def, circUnaryHpen_apply hm]
    simp only [hm, ↓reduceDIte, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      pauliZAt_mul_pauliZAt_apply]
    have heq_iff : (σ = τ) ↔ (σ + circAntiferroMask m = τ + circAntiferroMask m) :=
      ⟨fun h ↦ by subst h; rfl, fun h ↦ by
        simpa [add_assoc, circAntiferroMask_add_self] using
          congrArg (· + circAntiferroMask m) h⟩
    by_cases hst : σ = τ
    · subst hst
      simp only [↓reduceIte, neg_one_pow_add_circMask]
      have hbond : ∀ j : Fin (m - 1),
          -((if (j.1 + 1) % 2 = 1 then (-1 : ℂ) else 1) *
            (-1 : ℂ) ^ (σ ⟨j.1 + 1, by omega⟩).val *
            ((if j.1 % 2 = 1 then (-1 : ℂ) else 1) *
              (-1 : ℂ) ^ (σ ⟨j.1, by omega⟩).val)) =
          (-1 : ℂ) ^ (σ ⟨j.1 + 1, by omega⟩).val * (-1 : ℂ) ^ (σ ⟨j.1, by omega⟩).val := by
        intro j
        rcases Nat.mod_two_eq_zero_or_one j.1 with h0 | h1
        · simp [h0, show (j.1 + 1) % 2 = 1 by omega]
        · simp [h1, show (j.1 + 1) % 2 = 0 by omega]
      have hwrap : (if (m - 1) % 2 = 1 then (-1 : ℂ) else 1) *
          (-1 : ℂ) ^ (σ ⟨m - 1, by omega⟩).val *
          ((if (0 : ℕ) % 2 = 1 then (-1 : ℂ) else 1) * (-1 : ℂ) ^ (σ ⟨0, by omega⟩).val) =
          -((-1 : ℝ) ^ m : ℂ) *
            ((-1 : ℂ) ^ (σ ⟨m - 1, by omega⟩).val * (-1 : ℂ) ^ (σ ⟨0, by omega⟩).val) := by
        have h0b : (0 : ℕ) % 2 = 0 := rfl
        rcases Nat.mod_two_eq_zero_or_one (m - 1) with h0 | h1
        · have hodd : Odd m := ⟨(m - 1) / 2, by omega⟩
          simp [h0, h0b, hodd.neg_one_pow]
        · have heven : Even m := ⟨m / 2, by omega⟩
          simp [h1, h0b, heven.neg_one_pow]
      rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl fun j _ ↦ hbond j, hwrap]
      simp [sub_eq_add_neg]
    · have hst' : σ + circAntiferroMask m ≠ τ + circAntiferroMask m := mt heq_iff.mpr hst
      simp [hst, hst']
  · rw [circAntiferroHpen_def, circUnaryHpen_def]; simp [hm]

/-- Exact eigenspace spectrum of `circAntiferroHpen 4` (`n = 8`, `appendix.tex:620-625`). -/
theorem circAntiferro_eight_spectrum :
    (∀ σ ∈ ({codeBits 4 0b0010, codeBits 4 0b0100, codeBits 4 0b0101, codeBits 4 0b0110,
        codeBits 4 0b1001, codeBits 4 0b1010, codeBits 4 0b1011, codeBits 4 0b1101} :
        Finset (QubitBasis 4)), circAntiferroHpen 4 σ σ = (-2 : ℂ)) ∧
    (∀ σ ∈ ({codeBits 4 0b0000, codeBits 4 0b0001, codeBits 4 0b0011, codeBits 4 0b0111,
        codeBits 4 0b1000, codeBits 4 0b1100, codeBits 4 0b1110, codeBits 4 0b1111} :
        Finset (QubitBasis 4)), circAntiferroHpen 4 σ σ = (2 : ℂ)) := by
  have hshift : ∀ w : ℕ, codeBits 4 w + circAntiferroMask 4 = codeBits 4 (w ^^^ 0b1010) :=
    fun w ↦ by
      ext i; simp only [Pi.add_apply, codeBits_apply, circAntiferroMask_apply, Nat.testBit_xor]
      fin_cases i
      · cases Nat.testBit w 0 <;> decide
      · cases Nat.testBit w 1 <;> decide
      · cases Nat.testBit w 2 <;> decide
      · cases Nat.testBit w 3 <;> decide
  constructor <;> intro σ hσ <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hσ <;>
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [circAntiferroHpen_apply_shift, hshift]
  · exact circUnary_eight_spectrum.1 _ (by simp [show 0b0010 ^^^ 0b1010 = 0b1000 by decide])
  · exact circUnary_eight_spectrum.1 _ (by simp [show 0b0100 ^^^ 0b1010 = 0b1110 by decide])
  · exact circUnary_eight_spectrum.1 _ (by simp [show 0b0101 ^^^ 0b1010 = 0b1111 by decide])
  · exact circUnary_eight_spectrum.1 _ (by simp [show 0b0110 ^^^ 0b1010 = 0b1100 by decide])
  · exact circUnary_eight_spectrum.1 _ (by simp [show 0b1001 ^^^ 0b1010 = 0b0011 by decide])
  · exact circUnary_eight_spectrum.1 _ (by simp [show 0b1010 ^^^ 0b1010 = 0b0000 by decide])
  · exact circUnary_eight_spectrum.1 _ (by simp [show 0b1011 ^^^ 0b1010 = 0b0001 by decide])
  · exact circUnary_eight_spectrum.1 _ (by simp [show 0b1101 ^^^ 0b1010 = 0b0111 by decide])
  · exact circUnary_eight_spectrum.2 _ (by simp [show 0b0000 ^^^ 0b1010 = 0b1010 by decide])
  · exact circUnary_eight_spectrum.2 _ (by simp [show 0b0001 ^^^ 0b1010 = 0b1011 by decide])
  · exact circUnary_eight_spectrum.2 _ (by simp [show 0b0011 ^^^ 0b1010 = 0b1001 by decide])
  · exact circUnary_eight_spectrum.2 _ (by simp [show 0b0111 ^^^ 0b1010 = 0b1101 by decide])
  · exact circUnary_eight_spectrum.2 _ (by simp [show 0b1000 ^^^ 0b1010 = 0b0010 by decide])
  · exact circUnary_eight_spectrum.2 _ (by simp [show 0b1100 ^^^ 0b1010 = 0b0110 by decide])
  · exact circUnary_eight_spectrum.2 _ (by simp [show 0b1110 ^^^ 0b1010 = 0b0100 by decide])
  · exact circUnary_eight_spectrum.2 _ (by simp [show 0b1111 ^^^ 0b1010 = 0b0101 by decide])

/-- Every circulant antiferromagnetic codeword has `circAntiferroHpen m` eigenvalue `-(m - 2)`
(`m ≥ 2`). -/
theorem circAntiferroHpen_ground_energy {m : ℕ} (hm : 2 ≤ m) (j : Fin (2 * m)) :
    circAntiferroHpen m (circAntiferroCode m j) (circAntiferroCode m j) =
      ((-(m - 2 : ℝ) : ℝ) : ℂ) := by
  rw [circAntiferroHpen_apply_shift, circAntiferroCode_eq_circUnaryCode_add_mask, add_assoc,
    circAntiferroMask_add_self, add_zero]
  exact circUnaryHpen_ground_energy hm j

/-- `Vᴴ * circAntiferroHpen m * V = -(m - 2) • 1` on the circulant antiferromagnetic subspace
(`m ≥ 2`). -/
theorem circAntiferroIsometry_conjTranspose_mul_circAntiferroHpen {m : ℕ} (hm : 2 ≤ m) :
    (circAntiferroIsometry m)ᴴ * circAntiferroHpen m * circAntiferroIsometry m =
      ((-(m - 2 : ℝ) : ℝ) : ℂ) • 1 := by
  ext j k
  rw [circAntiferroIsometry_def, basisLift_conjTranspose_mul_mul, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, circAntiferroHpen_apply_shift,
    circAntiferroCode_eq_circUnaryCode_add_mask, circAntiferroCode_eq_circUnaryCode_add_mask,
    add_assoc, add_assoc, circAntiferroMask_add_self, add_zero, add_zero]
  have h := congr_fun₂ (circUnaryIsometry_conjTranspose_mul_circUnaryHpen hm) j k
  simpa [circUnaryIsometry_def, basisLift_conjTranspose_mul_mul, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul] using h

/-- Non-codewords have `circAntiferroHpen m` energy at least `-(m - 2 : ℝ) + 4` (`m ≥ 2`). -/
theorem circAntiferroHpen_excited_energy_ge {m : ℕ} (hm : 2 ≤ m) {σ : QubitBasis m}
    (hσ : σ ∉ Set.range (circAntiferroCode m)) :
    -(m - 2 : ℝ) + 4 ≤ (circAntiferroHpen m σ σ).re ∧ (circAntiferroHpen m σ σ).im = 0 := by
  rw [circAntiferroHpen_apply_shift]
  refine circUnaryHpen_excited_energy_ge hm ?_
  rintro ⟨j, hj⟩
  apply hσ
  refine ⟨j, ?_⟩
  rw [circAntiferroCode_eq_circUnaryCode_add_mask, hj, add_assoc,
    circAntiferroMask_add_self, add_zero]

/-- Ground-eigenspace characterization and exact spectral gap `4` of `circAntiferroHpen m` for
`m ≥ 3` (`n = 2 * m ≥ 6` even). -/
theorem circAntiferroHpen_gap_four {m : ℕ} (hm : 3 ≤ m) :
    (∀ j : Fin (2 * m), circAntiferroHpen m (circAntiferroCode m j) (circAntiferroCode m j) =
      ((-(m - 2 : ℝ) : ℝ) : ℂ)) ∧
    (∀ σ : QubitBasis m, σ ∉ Set.range (circAntiferroCode m) →
      -(m - 2 : ℝ) + 4 ≤ (circAntiferroHpen m σ σ).re ∧ (circAntiferroHpen m σ σ).im = 0) ∧
    (∃ σ : QubitBasis m, σ ∉ Set.range (circAntiferroCode m) ∧
      circAntiferroHpen m σ σ = ((-(m - 2 : ℝ) + 4 : ℝ) : ℂ)) := by
  obtain ⟨_, _, τ₀, hτnot, hτval⟩ := circUnaryHpen_gap_four hm
  refine ⟨fun j ↦ circAntiferroHpen_ground_energy (by omega) j,
    fun σ hσ ↦ circAntiferroHpen_excited_energy_ge (by omega) hσ,
    τ₀ + circAntiferroMask m, ?_, ?_⟩
  · rintro ⟨j, hj⟩
    apply hτnot
    refine ⟨j, ?_⟩
    have h1 := congrArg (· + circAntiferroMask m) hj
    rw [circAntiferroCode_eq_circUnaryCode_add_mask, add_assoc, add_assoc,
      circAntiferroMask_add_self, add_zero, add_zero] at h1
    exact h1
  · rw [circAntiferroHpen_apply_shift, add_assoc, circAntiferroMask_add_self, add_zero, hτval]

/-! ### 3. Cycle-Graph Adjacency Operator (`append:circ-antiferro`) -/

/-- Circulant antiferromagnetic embedding operator `Q_C = ∑_{j=1}^m X_j` (`appendix.tex:631`)
for the `2m`-cycle adjacency matrix. -/
def circAntiferroQ (m : ℕ) : QubitOp m :=
  ∑ j : Fin m, pauliXAt j

theorem circAntiferroQ_def (m : ℕ) : circAntiferroQ m = ∑ j : Fin m, pauliXAt j := by
  unfold circAntiferroQ; rfl

theorem circAntiferroQ_eq_circUnaryQ (m : ℕ) : circAntiferroQ m = circUnaryQ m := by
  rw [circAntiferroQ_def, circUnaryQ_def]

/-- `circAntiferroQ m` is Hermitian and 1-local (`HasMaxPauliWeight 1`). -/
theorem isHermitian_circAntiferroQ (m : ℕ) : (circAntiferroQ m).IsHermitian := by
  rw [circAntiferroQ_eq_circUnaryQ]; exact isHermitian_circUnaryQ m

theorem hasMaxPauliWeight_circAntiferroQ (m : ℕ) : HasMaxPauliWeight 1 (circAntiferroQ m) := by
  rw [circAntiferroQ_eq_circUnaryQ]; exact hasMaxPauliWeight_circUnaryQ m

/-- Gauge equivalence between `circAntiferroQ m` and `circUnaryQ m`:
`circAntiferroQ m σ τ = circUnaryQ m (σ + circAntiferroMask m) (τ + circAntiferroMask m)`. -/
theorem circAntiferroQ_apply_shift (m : ℕ) (σ τ : QubitBasis m) :
    circAntiferroQ m σ τ =
      circUnaryQ m (σ + circAntiferroMask m) (τ + circAntiferroMask m) := by
  rw [circAntiferroQ_eq_circUnaryQ, circUnaryQ_def, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [pauliXAt_apply]
  have heq : (σ = τ + Pi.single j 1) ↔
      (σ + circAntiferroMask m = τ + circAntiferroMask m + Pi.single j 1) := by
    constructor
    · intro h; subst h; abel
    · intro h
      have h1 := congrArg (· + circAntiferroMask m) h
      have h2 : τ + circAntiferroMask m + Pi.single j 1 + circAntiferroMask m =
          τ + Pi.single j 1 + (circAntiferroMask m + circAntiferroMask m) := by abel
      rw [add_assoc, circAntiferroMask_add_self, add_zero, h2, circAntiferroMask_add_self,
        add_zero] at h1
      exact h1
  simp [heq]

/-- Exact subspace compression for `circAntiferroQ m` (`appendix.tex:628-649`, repaired with cyclic
wrap-around edge): `(circAntiferroIsometry m)ᴴ * circAntiferroQ m * circAntiferroIsometry m`
equals the adjacency matrix of `cycleGraph (2 * m)` for all `m ≥ 2`. -/
theorem circAntiferroQ_compress_eq {m : ℕ} (hm : 2 ≤ m) :
    (circAntiferroIsometry m)ᴴ * circAntiferroQ m * circAntiferroIsometry m =
      (SimpleGraph.cycleGraph (2 * m)).adjMatrix ℂ := by
  ext l r
  rw [circAntiferroIsometry_def, basisLift_conjTranspose_mul_mul, circAntiferroQ_apply_shift,
    circAntiferroCode_eq_circUnaryCode_add_mask, circAntiferroCode_eq_circUnaryCode_add_mask,
    add_assoc, add_assoc, circAntiferroMask_add_self, add_zero, add_zero]
  have h := congr_fun₂ (circUnaryQ_compress_eq hm) l r
  simpa [circUnaryIsometry_def, basisLift_conjTranspose_mul_mul] using h

end

end Papers.arxiv_2401_08550
