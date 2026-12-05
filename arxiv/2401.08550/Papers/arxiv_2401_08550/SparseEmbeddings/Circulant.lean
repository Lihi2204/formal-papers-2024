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

public import Papers.arxiv_2401_08550.SparseEmbeddings.IsingChain
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.InformationTheory.QuantumCode.PauliStabilizer

/-!
# Circulant Unary Embedding for Cycle Adjacency Matrices

Formalizes the `m`-qubit circulant unary computational-basis encoding (`tab:unary_code_circulant`),
penalty Hamiltonian `circUnaryHpen` (vanishing at `m = 2`, `n = 8` spectrum, and uniform gap `4`
for `m ≥ 3`), and cycle-adjacency embedding `circUnaryQ` (`Vᴴ * circUnaryQ m * V = adjMatrix cycle`)
(`append:circulant`, `append:circ-unary`).

## Main declarations

- `Papers.«arxiv-2401.08550».circUnaryCode`, `circUnaryIsometry`, `isIsometry_circUnaryIsometry`,
  `circUnary_table_n8`.
- `Papers.«arxiv-2401.08550».circUnaryHpen`, `circUnaryHpen_two_eq_zero`,
  `circUnary_eight_spectrum`, `circUnaryHpen_ground_energy`,
  `circUnaryIsometry_conjTranspose_mul_circUnaryHpen`, `circUnaryHpen_gap_four`.
- `Papers.«arxiv-2401.08550».circUnaryQ`, `isHermitian_circUnaryQ`,
  `hasMaxPauliWeight_circUnaryQ`, `circUnaryQ_compress_eq`.

## Source correspondence

Corresponds to `arXiv:2401.08550v1`:
- `appendix.tex:497-579` (`\label{append:circulant}`, `\label{append:circ-unary}`,
  `\label{tab:unary_code_circulant}`): circulant unary code, `n = 8` spectrum, and Circulant
  unary embedding proposition.

## Formalization notes

1. In `appendix.tex:554`, the text claims spectral gap `4` for all even `n ≥ 4`. At `n = 4`
   (`m = 2`), `circUnaryHpen 2 = 0` because all `4 = 2^2` basis states are codewords; spectral
   gap `4` holds for all `m ≥ 3` (`n ≥ 6` even).
2. In `appendix.tex:574`, the off-diagonal condition `|k - l| = 1` omits the cyclic wrap-around
   edge `(1, n)`. `circUnaryQ_compress_eq` proves compression to
   `(SimpleGraph.cycleGraph (2 * m)).adjMatrix ℂ` for all `m ≥ 2`.
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator

noncomputable section

/-! ### 1. Circulant Unary Code, Penalty, and Spectral Gap (`append:circ-unary`) -/

/-- `m`-qubit circulant unary codeword for `j : Fin (2 * m)` (`tab:unary_code_circulant`,
`appendix.tex:515-520`). -/
def circUnaryCode (m : ℕ) (j : Fin (2 * m)) : QubitBasis m :=
  fun i ↦ if j.1 < m then (if i.1 < j.1 then 1 else 0) else (if i.1 < j.1 - m then 0 else 1)

theorem circUnaryCode_def (m : ℕ) (j : Fin (2 * m)) :
    circUnaryCode m j = fun i ↦
      if j.1 < m then (if i.1 < j.1 then 1 else 0) else (if i.1 < j.1 - m then 0 else 1) := by
  unfold circUnaryCode; rfl

@[simp, grind =] theorem circUnaryCode_apply (m : ℕ) (j : Fin (2 * m)) (i : Fin m) :
    circUnaryCode m j i =
      if j.1 < m then (if i.1 < j.1 then 1 else 0) else (if i.1 < j.1 - m then 0 else 1) := by
  unfold circUnaryCode; rfl

/-- Distinct vertices `j ≠ k` of `Fin (2 * m)` have distinct circulant unary codewords. -/
theorem circUnaryCode_injective (m : ℕ) : Function.Injective (circUnaryCode m) := by
  intro j k hjk
  have hj2 := j.2; have hk2 := k.2
  have hm0 : 1 ≤ m := by omega
  by_contra hne
  by_cases hj : j.1 < m <;> by_cases hk : k.1 < m
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h := congrFun hjk ⟨j.1, by omega⟩; simp [hj, hk, hlt] at h
    · have h := congrFun hjk ⟨k.1, by omega⟩; simp [hj, hk, hlt] at h
  · have hm1 := congrFun hjk ⟨m - 1, by omega⟩
    simp [hj, hk, show ¬ m - 1 < j.1 by omega, show ¬ m - 1 < k.1 - m by omega] at hm1
  · have hm1 := congrFun hjk ⟨m - 1, by omega⟩
    simp [hj, hk, show ¬ m - 1 < k.1 by omega, show ¬ m - 1 < j.1 - m by omega] at hm1
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h := congrFun hjk ⟨j.1 - m, by omega⟩
      simp [hj, hk, show j.1 - m < k.1 - m by omega] at h
    · have h := congrFun hjk ⟨k.1 - m, by omega⟩
      simp [hj, hk, show k.1 - m < j.1 - m by omega] at h

/-- Column isometry lifting the `2 * m` circulant unary codewords into `ℂ^(2^m)`. -/
def circUnaryIsometry (m : ℕ) : Matrix (QubitBasis m) (Fin (2 * m)) ℂ :=
  basisLift (circUnaryCode m)

theorem circUnaryIsometry_def (m : ℕ) :
    circUnaryIsometry m = basisLift (circUnaryCode m) := by
  unfold circUnaryIsometry; rfl

/-- `circUnaryIsometry m` is an isometric embedding (`Vᴴ * V = 1`). -/
theorem isIsometry_circUnaryIsometry (m : ℕ) : IsIsometry (circUnaryIsometry m) :=
  isIsometry_basisLift (circUnaryCode_injective m)

/-- Verification of `tab:unary_code_circulant` (`appendix.tex:524-540`) for `n = 8` (`m = 4`). -/
theorem circUnary_table_n8 :
    circUnaryCode 4 0 = codeBits 4 0b0000 ∧
    circUnaryCode 4 1 = codeBits 4 0b0001 ∧
    circUnaryCode 4 2 = codeBits 4 0b0011 ∧
    circUnaryCode 4 3 = codeBits 4 0b0111 ∧
    circUnaryCode 4 4 = codeBits 4 0b1111 ∧
    circUnaryCode 4 5 = codeBits 4 0b1110 ∧
    circUnaryCode 4 6 = codeBits 4 0b1100 ∧
    circUnaryCode 4 7 = codeBits 4 0b1000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;>
    simp only [circUnaryCode_apply, codeBits_apply] <;> fin_cases i <;> decide

/-- Penalty Hamiltonian `Hpen_{circ-unary} = -∑_{j=1}^{m-1} Z_{j+1} Z_j + Z_m Z_1`
(`appendix.tex:545`) on `m` qubits (zero when `m < 2`). -/
def circUnaryHpen (m : ℕ) : QubitOp m :=
  if h : 2 ≤ m then
    -(∑ j : Fin (m - 1), pauliZAt ⟨j.1 + 1, by omega⟩ * pauliZAt ⟨j.1, by omega⟩) +
      pauliZAt ⟨m - 1, by omega⟩ * pauliZAt ⟨0, by omega⟩
  else 0

theorem circUnaryHpen_def (m : ℕ) :
    circUnaryHpen m = if h : 2 ≤ m then
      -(∑ j : Fin (m - 1), pauliZAt ⟨j.1 + 1, by omega⟩ * pauliZAt ⟨j.1, by omega⟩) +
        pauliZAt ⟨m - 1, by omega⟩ * pauliZAt ⟨0, by omega⟩
    else 0 := by
  unfold circUnaryHpen; rfl

/-- `circUnaryHpen m` is Hermitian. -/
theorem isHermitian_circUnaryHpen (m : ℕ) : (circUnaryHpen m).IsHermitian := by
  rw [circUnaryHpen_def]
  split_ifs with h
  · refine Matrix.IsHermitian.add (Matrix.IsHermitian.neg ?_) (isHermitian_pauliZAt_mul _ _)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (isHermitian_pauliZAt_mul _ _).eq
  · exact Matrix.isHermitian_zero

/-- `circUnaryHpen m` is 2-local (`HasMaxPauliWeight 2`). -/
theorem hasMaxPauliWeight_circUnaryHpen (m : ℕ) : HasMaxPauliWeight 2 (circUnaryHpen m) := by
  rw [circUnaryHpen_def]
  split_ifs with h
  · refine hasMaxPauliWeight_add ?_ (hasMaxPauliWeight_pauliZAt_mul _ _)
    rw [← neg_one_smul ℝ, show (-1 : ℝ) • ∑ j : Fin (m - 1), _ =
      ((-1 : ℝ) : ℂ) • ∑ j : Fin (m - 1), _ by rfl]
    exact hasMaxPauliWeight_smul _ (hasMaxPauliWeight_sum _ _ fun j _ ↦
      hasMaxPauliWeight_pauliZAt_mul _ _)
  · exact hasMaxPauliWeight_zero 2

/-- At `m = 2` (`n = 4`), `circUnaryHpen 2 = 0` (`appendix.tex:554` spectral-gap erratum). -/
theorem circUnaryHpen_two_eq_zero : circUnaryHpen 2 = 0 := by
  rw [circUnaryHpen_def]
  simp only [le_refl, ↓reduceDIte]
  have hsum : (∑ j : Fin (2 - 1),
      pauliZAt (⟨j.1 + 1, by omega⟩ : Fin 2) * pauliZAt ⟨j.1, by omega⟩) =
      pauliZAt ⟨1, by omega⟩ * pauliZAt ⟨0, by omega⟩ :=
    Fin.sum_univ_one _
  rw [hsum, neg_add_cancel]

/-- Computational-basis diagonal evaluation of `circUnaryHpen m` (`m ≥ 2`). -/
theorem circUnaryHpen_apply {m : ℕ} (hm : 2 ≤ m) (σ τ : QubitBasis m) :
    circUnaryHpen m σ τ =
      if σ = τ then
        -(∑ j : Fin (m - 1),
          (-1 : ℂ) ^ (σ ⟨j.1 + 1, by omega⟩).val * (-1 : ℂ) ^ (σ ⟨j.1, by omega⟩).val) +
          (-1 : ℂ) ^ (σ ⟨m - 1, by omega⟩).val * (-1 : ℂ) ^ (σ ⟨0, by omega⟩).val
      else 0 := by
  rw [circUnaryHpen_def]
  simp only [hm, ↓reduceDIte, Matrix.add_apply, Matrix.neg_apply, Matrix.sum_apply,
    pauliZAt_mul_pauliZAt_apply]
  by_cases hst : σ = τ
  · subst hst; simp
  · simp [hst]

/-- Exact eigenspace spectrum of `circUnaryHpen 4` (`n = 8`, `appendix.tex:549-554`). -/
theorem circUnary_eight_spectrum :
    (∀ σ ∈ ({codeBits 4 0b0000, codeBits 4 0b0001, codeBits 4 0b0011, codeBits 4 0b0111,
        codeBits 4 0b1000, codeBits 4 0b1100, codeBits 4 0b1110, codeBits 4 0b1111} :
        Finset (QubitBasis 4)), circUnaryHpen 4 σ σ = (-2 : ℂ)) ∧
    (∀ σ ∈ ({codeBits 4 0b0010, codeBits 4 0b0100, codeBits 4 0b0101, codeBits 4 0b0110,
        codeBits 4 0b1001, codeBits 4 0b1010, codeBits 4 0b1011, codeBits 4 0b1101} :
        Finset (QubitBasis 4)), circUnaryHpen 4 σ σ = (2 : ℂ)) := by
  have h0v : (0 : ZMod 2).val = 0 := rfl
  have h1v : (1 : ZMod 2).val = 1 := rfl
  have hEval : ∀ σ : QubitBasis 4, circUnaryHpen 4 σ σ =
      -((-1 : ℂ) ^ (σ 1).val * (-1 : ℂ) ^ (σ 0).val +
        (-1 : ℂ) ^ (σ 2).val * (-1 : ℂ) ^ (σ 1).val +
        (-1 : ℂ) ^ (σ 3).val * (-1 : ℂ) ^ (σ 2).val) +
        (-1 : ℂ) ^ (σ 3).val * (-1 : ℂ) ^ (σ 0).val := fun σ ↦ by
    rw [circUnaryHpen_apply (by omega)]; simp [Fin.sum_univ_three, add_assoc]
  constructor <;> intro σ hσ <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hσ <;>
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hEval] <;>
    norm_num [codeBits_apply, Nat.testBit, h0v, h1v]

private lemma circUnaryHpen_diag_eq_ising {m : ℕ} (hm : 2 ≤ m) (σ : QubitBasis m) :
    circUnaryHpen m σ σ = (circIsingEnergy (fun i ↦ (-1 : ℝ) ^ (σ i).val) : ℂ) := by
  rw [circUnaryHpen_apply hm, circIsingEnergy_def]
  simp only [hm, ↓reduceDIte, ↓reduceIte, Complex.ofReal_add, Complex.ofReal_neg,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one]

/-- Every circulant unary codeword has `circUnaryHpen m` eigenvalue `-(m - 2 : ℝ)` (`m ≥ 2`). -/
theorem circUnaryHpen_ground_energy {m : ℕ} (hm : 2 ≤ m) (j : Fin (2 * m)) :
    circUnaryHpen m (circUnaryCode m j) (circUnaryCode m j) = ((-(m - 2 : ℝ) : ℝ) : ℂ) := by
  rw [circUnaryHpen_diag_eq_ising hm]
  congr 1
  refine (circIsingEnergy_analysis hm _ (fun i ↦ neg_one_pow_val_cases _)).1 j fun i ↦ ?_
  simp only [circUnaryCode_apply]
  split_ifs <;> simp [show (1 : ZMod 2).val = 1 by rfl]

/-- `Vᴴ * circUnaryHpen m * V = -(m - 2) • 1` on the circulant unary subspace (`m ≥ 2`). -/
theorem circUnaryIsometry_conjTranspose_mul_circUnaryHpen {m : ℕ} (hm : 2 ≤ m) :
    (circUnaryIsometry m)ᴴ * circUnaryHpen m * circUnaryIsometry m =
      ((-(m - 2 : ℝ) : ℝ) : ℂ) • 1 := by
  ext j k
  rw [circUnaryIsometry_def, basisLift_conjTranspose_mul_mul, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk; simp [circUnaryHpen_ground_energy hm j]
  · have hne : circUnaryCode m j ≠ circUnaryCode m k := fun h ↦ hjk (circUnaryCode_injective m h)
    rw [circUnaryHpen_apply hm]; simp [hne, hjk]

/-- Non-codewords have `circUnaryHpen m` energy at least `-(m - 2 : ℝ) + 4` (`m ≥ 2`). -/
theorem circUnaryHpen_excited_energy_ge {m : ℕ} (hm : 2 ≤ m) {σ : QubitBasis m}
    (hσ : σ ∉ Set.range (circUnaryCode m)) :
    -(m - 2 : ℝ) + 4 ≤ (circUnaryHpen m σ σ).re ∧ (circUnaryHpen m σ σ).im = 0 := by
  rw [circUnaryHpen_diag_eq_ising hm, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨(circIsingEnergy_analysis hm _ (fun i ↦ neg_one_pow_val_cases _)).2 ?_, rfl⟩
  rintro ⟨j₀, hj₀⟩
  apply hσ
  refine ⟨j₀, funext fun i ↦ ?_⟩
  rw [circUnaryCode_apply, ← neg_one_pow_val_eq_iff, hj₀ i]
  split_ifs <;> simp [show (1 : ZMod 2).val = 1 by rfl]

/-- Ground-eigenspace characterization and exact spectral gap `4` of `circUnaryHpen m` for
`m ≥ 3` (`n = 2 * m ≥ 6` even). -/
theorem circUnaryHpen_gap_four {m : ℕ} (hm : 3 ≤ m) :
    (∀ j : Fin (2 * m), circUnaryHpen m (circUnaryCode m j) (circUnaryCode m j) =
      ((-(m - 2 : ℝ) : ℝ) : ℂ)) ∧
    (∀ σ : QubitBasis m, σ ∉ Set.range (circUnaryCode m) →
      -(m - 2 : ℝ) + 4 ≤ (circUnaryHpen m σ σ).re ∧ (circUnaryHpen m σ σ).im = 0) ∧
    (∃ σ : QubitBasis m, σ ∉ Set.range (circUnaryCode m) ∧
      circUnaryHpen m σ σ = ((-(m - 2 : ℝ) + 4 : ℝ) : ℂ)) := by
  refine ⟨fun j ↦ circUnaryHpen_ground_energy (by omega) j,
    fun σ hσ ↦ circUnaryHpen_excited_energy_ge (by omega) hσ, ?_⟩
  let σ₀ : QubitBasis m := Pi.single ⟨1, by omega⟩ 1
  have hnot : σ₀ ∉ Set.range (circUnaryCode m) := by
    rintro ⟨j, hj⟩
    have h0 := congrFun hj ⟨0, by omega⟩
    have h1 := congrFun hj ⟨1, by omega⟩
    have h2 := congrFun hj ⟨m - 1, by omega⟩
    simp only [σ₀, Pi.single_apply, circUnaryCode_apply, Fin.ext_iff] at h0 h1 h2
    split_ifs at h0 h1 h2 <;> simp at h0 h1 h2 <;> omega
  refine ⟨σ₀, hnot, ?_⟩
  rw [circUnaryHpen_apply (by omega)]
  simp only [↓reduceIte]
  have hsplit : ∑ j : Fin (m - 1),
      (-1 : ℂ) ^ (σ₀ ⟨j.1 + 1, by omega⟩).val * (-1 : ℂ) ^ (σ₀ ⟨j.1, by omega⟩).val =
      (m : ℂ) - 5 := by
    have hcongr : ∑ j : Fin (m - 1),
        (-1 : ℂ) ^ (σ₀ ⟨j.1 + 1, by omega⟩).val * (-1 : ℂ) ^ (σ₀ ⟨j.1, by omega⟩).val =
        ∑ j : Fin (m - 1), (1 - if j.1 = 0 ∨ j.1 = 1 then (2 : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hs0 : σ₀ ⟨j.1 + 1, by omega⟩ = if j.1 = 0 then 1 else 0 := by
        simp [σ₀, Pi.single_apply, Fin.ext_iff]
      have hs1 : σ₀ ⟨j.1, by omega⟩ = if j.1 = 1 then 1 else 0 := by
        simp [σ₀, Pi.single_apply, Fin.ext_iff]
      rw [hs0, hs1]
      by_cases h0 : j.1 = 0
      · simp [h0, show (1 : ZMod 2).val = 1 by rfl]; norm_num
      · by_cases h1 : j.1 = 1
        · simp [h1, show (1 : ZMod 2).val = 1 by rfl]; norm_num
        · simp [h0, h1]
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      Finset.sum_eq_add ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
        (fun j _ hj ↦ by
          have hne0 : j.1 ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
          have hne1 : j.1 ≠ 1 := fun h ↦ hj.2 (Fin.ext h)
          simp [hne0, hne1])
        (fun hm' ↦ absurd (Finset.mem_univ _) hm')
        (fun hm' ↦ absurd (Finset.mem_univ _) hm')]
    norm_num [Nat.cast_sub (by omega : 1 ≤ m)]; ring
  have h0val : σ₀ ⟨0, by omega⟩ = 0 := by simp [σ₀, Fin.ext_iff]
  have hm1val : σ₀ ⟨m - 1, by omega⟩ = 0 := by
    simp [σ₀, Fin.ext_iff, show m - 1 ≠ 1 by omega]
  rw [hsplit, h0val, hm1val]; norm_num; ring

/-! ### 2. Cycle-Graph Adjacency Operator (`append:circ-unary`) -/

/-- Circulant unary embedding operator `Q_C = ∑_{j=1}^m X_j` (`appendix.tex:560`) for the
`2m`-cycle adjacency matrix. -/
def circUnaryQ (m : ℕ) : QubitOp m :=
  ∑ j : Fin m, pauliXAt j

theorem circUnaryQ_def (m : ℕ) : circUnaryQ m = ∑ j : Fin m, pauliXAt j := by
  unfold circUnaryQ; rfl

/-- `circUnaryQ m` is Hermitian and 1-local (`HasMaxPauliWeight 1`). -/
theorem isHermitian_circUnaryQ (m : ℕ) : (circUnaryQ m).IsHermitian := by
  rw [circUnaryQ_def, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (isHermitian_pauliXAt j).eq

theorem hasMaxPauliWeight_circUnaryQ (m : ℕ) : HasMaxPauliWeight 1 (circUnaryQ m) :=
  hasMaxPauliWeight_sum _ _ fun j _ ↦ hasMaxPauliWeight_pauliXAt j

private lemma fin_2m_sub_eq_one_iff {m : ℕ} (a b : Fin (2 * m)) :
    (b - a).val = 1 ↔ b.1 = (a.1 + 1) % (2 * m) := by
  rw [Fin.val_sub]
  have ha := a.2; have hb := b.2
  by_cases h1 : a.1 + 1 < 2 * m
  · rw [Nat.mod_eq_of_lt h1]
    by_cases hba : a.1 ≤ b.1
    · rw [show 2 * m - a.1 + b.1 = 2 * m + (b.1 - a.1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : b.1 - a.1 < 2 * m)]; omega
    · rw [Nat.mod_eq_of_lt (by omega : 2 * m - a.1 + b.1 < 2 * m)]; omega
  · rw [show a.1 + 1 = 2 * m by omega, Nat.mod_self]
    by_cases hba : a.1 ≤ b.1
    · rw [show 2 * m - a.1 + b.1 = 2 * m + (b.1 - a.1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : b.1 - a.1 < 2 * m)]; omega
    · rw [Nat.mod_eq_of_lt (by omega : 2 * m - a.1 + b.1 < 2 * m)]; omega

private lemma circUnary_cycle_adj_iff {m : ℕ} (hm : 2 ≤ m) (l r : Fin (2 * m)) :
    (∃ i : Fin m, circUnaryCode m l = circUnaryCode m r + Pi.single i 1) ↔
      (SimpleGraph.cycleGraph (2 * m)).Adj l r := by
  rw [SimpleGraph.cycleGraph_adj']
  have hl2 := l.2; have hr2 := r.2
  have hstep : ∀ a b : Fin (2 * m), (b - a).val = 1 →
      ∃ i : Fin m, circUnaryCode m a = circUnaryCode m b + Pi.single i 1 := fun a b hba ↦ by
    have ha2 := a.2; have hb2 := b.2
    have hab := (fin_2m_sub_eq_one_iff a b).mp hba
    by_cases ham : a.1 + 1 < m
    · have hb_eq : b.1 = a.1 + 1 := by rw [hab, Nat.mod_eq_of_lt (by omega)]
      refine ⟨⟨a.1, by omega⟩, funext fun p ↦ ?_⟩
      simp only [Pi.add_apply, circUnaryCode_apply, Pi.single_apply, Fin.ext_iff, hb_eq,
        show a.1 < m by omega, ham, ↓reduceIte]
      by_cases hp : p.1 = a.1
      · simp only [hp, show ¬ a.1 < a.1 by omega, show a.1 < a.1 + 1 by omega, ↓reduceIte]; decide
      · simp [hp, show p.1 < a.1 ↔ p.1 < a.1 + 1 by omega]
    · by_cases ham' : a.1 + 1 = m
      · have hb_eq : b.1 = m := by rw [hab, ham', Nat.mod_eq_of_lt (by omega)]
        refine ⟨⟨m - 1, by omega⟩, funext fun p ↦ ?_⟩
        simp only [Pi.add_apply, circUnaryCode_apply, Pi.single_apply, Fin.ext_iff, hb_eq,
          show a.1 < m by omega, show ¬ m < m by omega, ↓reduceIte]
        by_cases hp : p.1 = m - 1
        · simp only [hp, show ¬ m - 1 < a.1 by omega, tsub_self, not_lt_zero, ↓reduceIte]; decide
        · have hp2 := p.2; simp [hp, show p.1 < a.1 by omega]
      · by_cases ha2m : a.1 + 1 < 2 * m
        · have hb_eq : b.1 = a.1 + 1 := by rw [hab, Nat.mod_eq_of_lt ha2m]
          refine ⟨⟨a.1 - m, by omega⟩, funext fun p ↦ ?_⟩
          simp only [Pi.add_apply, circUnaryCode_apply, Pi.single_apply, Fin.ext_iff, hb_eq,
            show ¬ a.1 < m by omega, show ¬ a.1 + 1 < m by omega, ↓reduceIte]
          by_cases hp : p.1 = a.1 - m
          · simp [hp, show a.1 - m < a.1 + 1 - m by omega]
          · simp [hp, show p.1 < a.1 - m ↔ p.1 < a.1 + 1 - m by omega]
        · have hb0 : b.1 = 0 := by rw [hab, show a.1 + 1 = 2 * m by omega, Nat.mod_self]
          refine ⟨⟨m - 1, by omega⟩, funext fun p ↦ ?_⟩
          simp only [Pi.add_apply, circUnaryCode_apply, Pi.single_apply, Fin.ext_iff, hb0,
            show ¬ a.1 < m by omega, show 0 < m by omega, ↓reduceIte]
          by_cases hp : p.1 = m - 1
          · simp [hp, show ¬ m - 1 < a.1 - m by omega]
          · have hp2 := p.2; simp [hp, show p.1 < a.1 - m by omega]
  constructor
  · rintro ⟨i, heq⟩
    have hpt := fun p ↦ congrFun heq p
    by_cases hl : l.1 < m <;> by_cases hr : r.1 < m
    · have hne : l ≠ r := fun h ↦ by subst h; have hi := hpt i; simp at hi
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have h1 : l.1 + 1 = r.1 := by
          by_contra hneq
          have hi := hpt ⟨l.1, by omega⟩; have hi' := hpt ⟨l.1 + 1, by omega⟩
          simp only [Pi.add_apply, circUnaryCode_apply, Pi.single_apply, Fin.ext_iff, hl, hr,
            ↓reduceIte, show ¬ l.1 < l.1 by omega, show l.1 < r.1 by omega,
            show l.1 + 1 < r.1 by omega, show ¬ l.1 + 1 < l.1 by omega] at hi hi'
          split_ifs at hi hi' with he1 he2
          · omega
          · exact absurd hi' (by decide)
          · exact absurd hi (by decide)
          · exact absurd hi (by decide)
        right; rw [fin_2m_sub_eq_one_iff, h1, Nat.mod_eq_of_lt (by omega)]
      · have h1 : r.1 + 1 = l.1 := by
          by_contra hneq
          have hi := hpt ⟨r.1, by omega⟩; have hi' := hpt ⟨r.1 + 1, by omega⟩
          simp only [Pi.add_apply, circUnaryCode_apply, Pi.single_apply, Fin.ext_iff, hl, hr,
            ↓reduceIte, show r.1 < l.1 by omega, show ¬ r.1 < r.1 by omega,
            show r.1 + 1 < l.1 by omega, show ¬ r.1 + 1 < r.1 by omega] at hi hi'
          split_ifs at hi hi' with he1 he2
          · omega
          · exact absurd hi' (by decide)
          · exact absurd hi (by decide)
          · exact absurd hi (by decide)
        left; rw [fin_2m_sub_eq_one_iff, h1, Nat.mod_eq_of_lt (by omega)]
    · have him : i = ⟨m - 1, by omega⟩ := by
        by_contra hne; have hm1 := hpt ⟨m - 1, by omega⟩
        simp [circUnaryCode_apply, hl, hr, hne,
          show ¬ m - 1 < l.1 by omega, show ¬ m - 1 < r.1 - m by omega] at hm1
      subst him
      by_cases hl0 : l.1 = 0
      · have hr2m : r.1 = 2 * m - 1 := by
          by_contra hneq; have h0 := hpt ⟨r.1 - m, by omega⟩
          simp [circUnaryCode_apply, hr, hl0, Fin.ext_iff,
            show r.1 - m ≠ m - 1 by omega] at h0
          omega
        left; rw [fin_2m_sub_eq_one_iff, hl0, hr2m, show 2 * m - 1 + 1 = 2 * m by omega,
          Nat.mod_self]
      · have hrm : r.1 = m := by
          by_contra hneq; have h0 := hpt ⟨0, by omega⟩
          simp [circUnaryCode_apply, hl, hr, Fin.ext_iff,
            show 0 < l.1 by omega, show 0 < r.1 - m by omega,
            show (0 : ℕ) ≠ m - 1 by omega] at h0
        have hlm1 : l.1 = m - 1 := by
          by_contra hneq; have hp := hpt ⟨l.1, by omega⟩
          simp [circUnaryCode_apply, hl, hrm, Fin.ext_iff, show l.1 ≠ m - 1 by omega] at hp
        right; rw [fin_2m_sub_eq_one_iff, hlm1, hrm, show m - 1 + 1 = m by omega,
          Nat.mod_eq_of_lt (by omega)]
    · have him : i = ⟨m - 1, by omega⟩ := by
        by_contra hne; have hm1 := hpt ⟨m - 1, by omega⟩
        simp [circUnaryCode_apply, hl, hr, hne,
          show ¬ m - 1 < r.1 by omega, show ¬ m - 1 < l.1 - m by omega] at hm1
      subst him
      by_cases hr0 : r.1 = 0
      · have hl2m : l.1 = 2 * m - 1 := by
          by_contra hneq; have h0 := hpt ⟨l.1 - m, by omega⟩
          simp [circUnaryCode_apply, hl, hr0, Fin.ext_iff,
            show l.1 - m ≠ m - 1 by omega] at h0
          omega
        right; rw [fin_2m_sub_eq_one_iff, hr0, hl2m, show 2 * m - 1 + 1 = 2 * m by omega,
          Nat.mod_self]
      · have hlm : l.1 = m := by
          by_contra hneq; have h0 := hpt ⟨0, by omega⟩
          simp [circUnaryCode_apply, hl, hr, Fin.ext_iff,
            show 0 < r.1 by omega, show 0 < l.1 - m by omega,
            show (0 : ℕ) ≠ m - 1 by omega] at h0
        have hrm1 : r.1 = m - 1 := by
          by_contra hneq; have hp := hpt ⟨r.1, by omega⟩
          simp [circUnaryCode_apply, hr, hlm, Fin.ext_iff, show r.1 ≠ m - 1 by omega] at hp
        left; rw [fin_2m_sub_eq_one_iff, hrm1, hlm, show m - 1 + 1 = m by omega,
          Nat.mod_eq_of_lt (by omega)]
    · have hne : l ≠ r := fun h ↦ by subst h; have hi := hpt i; simp at hi
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have h1 : l.1 + 1 = r.1 := by
          by_contra hneq
          have hi := hpt ⟨l.1 - m, by omega⟩; have hi' := hpt ⟨l.1 - m + 1, by omega⟩
          simp only [Pi.add_apply, circUnaryCode_apply, Pi.single_apply, Fin.ext_iff, hl, hr,
            ↓reduceIte, show ¬ l.1 - m < l.1 - m by omega, show l.1 - m < r.1 - m by omega,
            show l.1 - m + 1 < r.1 - m by omega, show ¬ l.1 - m + 1 < l.1 - m by omega] at hi hi'
          split_ifs at hi hi' with he1 he2
          · omega
          · exact absurd hi' (by decide)
          · exact absurd hi (by decide)
          · exact absurd hi (by decide)
        right; rw [fin_2m_sub_eq_one_iff, h1, Nat.mod_eq_of_lt (by omega)]
      · have h1 : r.1 + 1 = l.1 := by
          by_contra hneq
          have hi := hpt ⟨r.1 - m, by omega⟩; have hi' := hpt ⟨r.1 - m + 1, by omega⟩
          simp only [Pi.add_apply, circUnaryCode_apply, Pi.single_apply, Fin.ext_iff, hl, hr,
            ↓reduceIte, show r.1 - m < l.1 - m by omega, show ¬ r.1 - m < r.1 - m by omega,
            show r.1 - m + 1 < l.1 - m by omega, show ¬ r.1 - m + 1 < r.1 - m by omega] at hi hi'
          split_ifs at hi hi' with he1 he2
          · omega
          · exact absurd hi' (by decide)
          · exact absurd hi (by decide)
          · exact absurd hi (by decide)
        left; rw [fin_2m_sub_eq_one_iff, h1, Nat.mod_eq_of_lt (by omega)]
  · rintro (h | h)
    · obtain ⟨i, hi⟩ := hstep r l h
      refine ⟨i, funext fun p ↦ ?_⟩
      have hp := congrFun hi p; simp only [Pi.add_apply] at hp ⊢
      rw [hp, add_assoc]
      have h01 : ((Pi.single i (1 : ZMod 2) : QubitBasis m) p) = 0 ∨
          ((Pi.single i (1 : ZMod 2) : QubitBasis m) p) = 1 := by
        simp only [Pi.single_apply]; split_ifs <;> simp
      rcases h01 with hp0 | hp1
      · simp [hp0]
      · simp [hp1, show (1 + 1 : ZMod 2) = 0 by decide]
    · exact hstep l r h

/-- Exact subspace compression for `circUnaryQ m` (`appendix.tex:557-578`, repaired with cyclic
wrap-around edge): `(circUnaryIsometry m)ᴴ * circUnaryQ m * circUnaryIsometry m` equals the
adjacency matrix of `cycleGraph (2 * m)` for all `m ≥ 2`. -/
theorem circUnaryQ_compress_eq {m : ℕ} (hm : 2 ≤ m) :
    (circUnaryIsometry m)ᴴ * circUnaryQ m * circUnaryIsometry m =
      (SimpleGraph.cycleGraph (2 * m)).adjMatrix ℂ := by
  ext l r
  rw [circUnaryIsometry_def, basisLift_conjTranspose_mul_mul, circUnaryQ_def, Matrix.sum_apply,
    SimpleGraph.adjMatrix_apply]
  simp only [pauliXAt_apply]
  by_cases hadj : (SimpleGraph.cycleGraph (2 * m)).Adj l r
  · obtain ⟨i₀, hi₀⟩ := (circUnary_cycle_adj_iff hm l r).mpr hadj
    simp only [hadj, ↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro i _ hne
      have hne' : circUnaryCode m l ≠ circUnaryCode m r + Pi.single i 1 := by
        intro hi
        have h0 := congrFun (hi₀.symm.trans hi) i₀
        simp [Pi.single_eq_same, Pi.single_eq_of_ne hne.symm] at h0
      simp [hne']
    · intro hm'; exact absurd (Finset.mem_univ i₀) hm'
  · simp only [hadj, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne' : circUnaryCode m l ≠ circUnaryCode m r + Pi.single i 1 := fun hi ↦
      hadj ((circUnary_cycle_adj_iff hm l r).mp ⟨i, hi⟩)
    simp [hne']

end

end Papers.arxiv_2401_08550
