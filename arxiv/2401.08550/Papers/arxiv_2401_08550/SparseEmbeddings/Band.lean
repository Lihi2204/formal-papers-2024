module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi
   Wu, "Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding",
   arXiv:2401.08550 (v2), https://arxiv.org/abs/2401.08550, DOI:
   https://doi.org/10.22331/q-2025-09-11-1857. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08550.SparseEmbeddings.IsingChain

import PaperLib.InformationTheory.QuantumCode.PauliStabilizer

/-!
# Unary Embedding for Hermitian Band Matrices

Formalizes the unary computational-basis encoding (`tab:unary_code`), penalty Hamiltonian
`unaryHpen` (with `n = 4` spectrum and uniform spectral gap `4` for all `n ≥ 3`), and embedding
operator `unaryQ` (`Vᴴ * unaryQ A * V = A`) with Pauli-locality bounds (`append:unary`).

## Main declarations

- `Papers.«arxiv-2401.08550».unaryCode`, `unaryIsometry`, `isIsometry_unaryIsometry`,
  `unary_table_n8`.
- `Papers.«arxiv-2401.08550».unaryHpen`, `unaryHpen_four_spectrum`, `unaryHpen_ground_energy`,
  `unaryIsometry_conjTranspose_mul_unaryHpen`, `unaryHpen_gap_four`.
- `Papers.«arxiv-2401.08550».unaryQ`, `isHermitian_unaryQ`, `unaryQ_compress_eq`,
  `hasMaxPauliWeight_unaryQ_of_bound`.

## Source correspondence

Corresponds to `arXiv:2401.08550v2`:
- `appendix.tex:323-403` (`\label{append:unary}`, `\label{tab:unary_code}`): unary encoding,
  `n = 4` spectrum (`appendix.tex:355-360`), and Unary embedding proposition.

## Formalization notes

In `appendix.tex:386, 401`, `Q_A` contains single-qubit number operators `\hat{n}_{j-1}`, so for a
diagonal matrix (`d = 0`), `Q_A` is `1`-local (`max d 1`), while `g H_pen + Q_A` is
`max(d, 2)`-local for all `d ≥ 0`.
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator

noncomputable section

/-! ### 1. Unary Codewords, Isometry, and Table Check (`append:unary`) -/

/-- `(n - 1)`-bit unary codeword for `j : Fin n` (`tab:unary_code`, `appendix.tex:325`):
bits `0 .. j-1` are `1` and bits `j .. n-2` are `0` (little-endian). -/
def unaryCode (n : ℕ) (j : Fin n) : QubitBasis (n - 1) :=
  fun i ↦ if i.1 < j.1 then 1 else 0

theorem unaryCode_def (n : ℕ) (j : Fin n) :
    unaryCode n j = fun i ↦ if i.1 < j.1 then 1 else 0 := by
  unfold unaryCode; rfl

@[simp, grind =] theorem unaryCode_apply (n : ℕ) (j : Fin n) (i : Fin (n - 1)) :
    unaryCode n j i = if i.1 < j.1 then 1 else 0 := by
  unfold unaryCode; rfl

/-- Distinct indices `j ≠ k` have distinct unary codewords. -/
theorem unaryCode_injective (n : ℕ) : Function.Injective (unaryCode n) := by
  intro j k hjk
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have hbit := congrFun hjk ⟨j.1, by omega⟩; simp [hlt] at hbit
  · have hbit := congrFun hjk ⟨k.1, by omega⟩; simp [hlt] at hbit

/-- Column isometry lifting the `n` unary codewords into `ℂ^(2^(n-1))`. -/
def unaryIsometry (n : ℕ) : Matrix (QubitBasis (n - 1)) (Fin n) ℂ :=
  basisLift (unaryCode n)

theorem unaryIsometry_def (n : ℕ) : unaryIsometry n = basisLift (unaryCode n) := by
  unfold unaryIsometry; rfl

/-- `unaryIsometry n` is an isometric embedding (`Vᴴ * V = 1`). -/
theorem isIsometry_unaryIsometry (n : ℕ) : IsIsometry (unaryIsometry n) :=
  isIsometry_basisLift (unaryCode_injective n)

/-- Verification of `tab:unary_code` (`appendix.tex:330-346`) for `n = 8`. -/
theorem unary_table_n8 :
    unaryCode 8 0 = codeBits 7 0b0000000 ∧
    unaryCode 8 1 = codeBits 7 0b0000001 ∧
    unaryCode 8 2 = codeBits 7 0b0000011 ∧
    unaryCode 8 3 = codeBits 7 0b0000111 ∧
    unaryCode 8 4 = codeBits 7 0b0001111 ∧
    unaryCode 8 5 = codeBits 7 0b0011111 ∧
    unaryCode 8 6 = codeBits 7 0b0111111 ∧
    unaryCode 8 7 = codeBits 7 0b1111111 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;>
    simp only [unaryCode_apply, codeBits_apply] <;> fin_cases i <;> decide

/-! ### 2. Unary Penalty Hamiltonian and Spectral Gap (`appendix.tex:351-360`) -/

/-- Penalty Hamiltonian `Hpen_unary = -∑_{j=1}^{n-2} Z_{j+1} Z_j + Z_1 - Z_{n-1}`
(`appendix.tex:351`) on `n - 1` qubits (zero when `n < 2`). -/
def unaryHpen (n : ℕ) : QubitOp (n - 1) :=
  if h : 2 ≤ n then
    -(∑ j : Fin (n - 2),
        pauliZAt ⟨j.1 + 1, by omega⟩ * pauliZAt ⟨j.1, by omega⟩) +
      pauliZAt ⟨0, by omega⟩ - pauliZAt ⟨n - 2, by omega⟩
  else 0

theorem unaryHpen_def (n : ℕ) :
    unaryHpen n = if h : 2 ≤ n then
      -(∑ j : Fin (n - 2),
          pauliZAt ⟨j.1 + 1, by omega⟩ * pauliZAt ⟨j.1, by omega⟩) +
        pauliZAt ⟨0, by omega⟩ - pauliZAt ⟨n - 2, by omega⟩
    else 0 := by
  unfold unaryHpen; rfl

/-- `unaryHpen n` is Hermitian. -/
theorem isHermitian_unaryHpen (n : ℕ) : (unaryHpen n).IsHermitian := by
  rw [unaryHpen_def]
  split_ifs with h
  · refine Matrix.IsHermitian.sub (Matrix.IsHermitian.add (Matrix.IsHermitian.neg ?_)
      (isHermitian_pauliZAt _)) (isHermitian_pauliZAt _)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (isHermitian_pauliZAt_mul _ _).eq
  · exact Matrix.isHermitian_zero

/-- `unaryHpen n` is 2-local (`HasMaxPauliWeight 2`). -/
theorem hasMaxPauliWeight_unaryHpen (n : ℕ) : HasMaxPauliWeight 2 (unaryHpen n) := by
  rw [unaryHpen_def]
  split_ifs with h
  · refine hasMaxPauliWeight_sub (hasMaxPauliWeight_add ?_ (hasMaxPauliWeight_mono (by omega)
      (hasMaxPauliWeight_pauliZAt _))) (hasMaxPauliWeight_mono (by omega)
      (hasMaxPauliWeight_pauliZAt _))
    rw [← neg_one_smul ℝ, show (-1 : ℝ) • ∑ j : Fin (n - 2), _ =
      ((-1 : ℝ) : ℂ) • ∑ j : Fin (n - 2), _ by rfl]
    exact hasMaxPauliWeight_smul _ (hasMaxPauliWeight_sum _ _ fun j _ ↦
      hasMaxPauliWeight_pauliZAt_mul _ _)
  · exact hasMaxPauliWeight_zero 2

/-- Computational-basis diagonal evaluation of `unaryHpen n` (`n ≥ 2`). -/
theorem unaryHpen_apply {n : ℕ} (hn : 2 ≤ n) (σ τ : QubitBasis (n - 1)) :
    unaryHpen n σ τ =
      if σ = τ then
        -(∑ j : Fin (n - 2),
          (-1 : ℂ) ^ (σ ⟨j.1 + 1, by omega⟩).val * (-1 : ℂ) ^ (σ ⟨j.1, by omega⟩).val) +
          (-1 : ℂ) ^ (σ ⟨0, by omega⟩).val - (-1 : ℂ) ^ (σ ⟨n - 2, by omega⟩).val
      else 0 := by
  rw [unaryHpen_def]
  simp only [hn, ↓reduceDIte, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
    Matrix.sum_apply, pauliZAt_mul_pauliZAt_apply, pauliZAt_apply]
  by_cases hst : σ = τ
  · subst hst; simp [sub_eq_add_neg, add_assoc]
  · simp [hst]

private lemma unaryHpen_diag_eq_ising {n : ℕ} (hn : 2 ≤ n) (σ : QubitBasis (n - 1)) :
    unaryHpen n σ σ = (isingChainEnergy (fun i ↦ (-1 : ℝ) ^ (σ i).val) : ℂ) := by
  rw [unaryHpen_apply hn, isingChainEnergy_def]
  simp only [hn, ↓reduceDIte, ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_one]

/-- Exact eigenspace spectrum of `unaryHpen 4` (`appendix.tex:355-359`): `-2` on the 4
codewords and `+2` on the 4 non-codewords. -/
theorem unaryHpen_four_spectrum :
    (∀ σ ∈ ({codeBits 3 0b000, codeBits 3 0b001, codeBits 3 0b011, codeBits 3 0b111} :
        Finset (QubitBasis 3)), unaryHpen 4 σ σ = (-2 : ℂ)) ∧
    (∀ σ ∈ ({codeBits 3 0b010, codeBits 3 0b100, codeBits 3 0b101, codeBits 3 0b110} :
        Finset (QubitBasis 3)), unaryHpen 4 σ σ = (2 : ℂ)) := by
  have h0v : (0 : ZMod 2).val = 0 := rfl
  have h1v : (1 : ZMod 2).val = 1 := rfl
  have hEval : ∀ σ : QubitBasis 3, unaryHpen 4 σ σ =
      -((-1 : ℂ) ^ (σ 1).val * (-1 : ℂ) ^ (σ 0).val +
        (-1 : ℂ) ^ (σ 2).val * (-1 : ℂ) ^ (σ 1).val) +
        (-1 : ℂ) ^ (σ 0).val - (-1 : ℂ) ^ (σ 2).val := fun σ ↦ by
    rw [unaryHpen_apply (by omega)]; simp [Fin.sum_univ_two]
  constructor <;> intro σ hσ <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hσ <;>
    rcases hσ with rfl | rfl | rfl | rfl <;> rw [hEval] <;>
    norm_num [codeBits_apply, Nat.testBit, h0v, h1v]

/-- Every unary codeword has `unaryHpen n` eigenvalue `-(n - 2 : ℝ)` (`n ≥ 2`). -/
theorem unaryHpen_ground_energy {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    unaryHpen n (unaryCode n j) (unaryCode n j) = ((-(n - 2 : ℝ) : ℝ) : ℂ) := by
  rw [unaryHpen_diag_eq_ising hn]
  congr 1
  refine (isingChainEnergy_analysis hn _ (fun i ↦ neg_one_pow_val_cases _)).1 j fun i ↦ ?_
  simp only [unaryCode_apply]
  split_ifs with h <;> simp [show (1 : ZMod 2).val = 1 by rfl]

/-- `Vᴴ * unaryHpen n * V = -(n - 2) • 1` on the unary subspace (`n ≥ 2`). -/
theorem unaryIsometry_conjTranspose_mul_unaryHpen {n : ℕ} (hn : 2 ≤ n) :
    (unaryIsometry n)ᴴ * unaryHpen n * unaryIsometry n = ((-(n - 2 : ℝ) : ℝ) : ℂ) • 1 := by
  ext j k
  rw [unaryIsometry_def, basisLift_conjTranspose_mul_mul, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk; simp [unaryHpen_ground_energy hn j]
  · have hne : unaryCode n j ≠ unaryCode n k := fun h ↦ hjk (unaryCode_injective n h)
    rw [unaryHpen_apply hn]; simp [hne, hjk]

/-- Non-codewords have `unaryHpen n` energy at least `-(n - 2 : ℝ) + 4` (`n ≥ 2`), giving an
exact spectral gap of `4` for all `n ≥ 3`. -/
theorem unaryHpen_excited_energy_ge {n : ℕ} (hn : 2 ≤ n) {σ : QubitBasis (n - 1)}
    (hσ : σ ∉ Set.range (unaryCode n)) :
    -(n - 2 : ℝ) + 4 ≤ (unaryHpen n σ σ).re ∧ (unaryHpen n σ σ).im = 0 := by
  rw [unaryHpen_diag_eq_ising hn, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨(isingChainEnergy_analysis hn _ (fun i ↦ neg_one_pow_val_cases _)).2 ?_, rfl⟩
  rintro ⟨j₀, hj₀⟩
  apply hσ
  refine ⟨j₀, funext fun i ↦ ?_⟩
  rw [unaryCode_apply, ← neg_one_pow_val_eq_iff, hj₀ i]
  split_ifs <;> simp [show (1 : ZMod 2).val = 1 by rfl]

/-- Ground-eigenspace characterization and exact spectral gap `4` of `unaryHpen n` for `n ≥ 3`. -/
theorem unaryHpen_gap_four {n : ℕ} (hn : 3 ≤ n) :
    (∀ j : Fin n, unaryHpen n (unaryCode n j) (unaryCode n j) = ((-(n - 2 : ℝ) : ℝ) : ℂ)) ∧
    (∀ σ : QubitBasis (n - 1), σ ∉ Set.range (unaryCode n) →
      -(n - 2 : ℝ) + 4 ≤ (unaryHpen n σ σ).re ∧ (unaryHpen n σ σ).im = 0) ∧
    (∃ σ : QubitBasis (n - 1), σ ∉ Set.range (unaryCode n) ∧
      unaryHpen n σ σ = ((-(n - 2 : ℝ) + 4 : ℝ) : ℂ)) := by
  refine ⟨fun j ↦ unaryHpen_ground_energy (by omega) j,
    fun σ hσ ↦ unaryHpen_excited_energy_ge (by omega) hσ, ?_⟩
  let σ₀ : QubitBasis (n - 1) := Pi.single ⟨1, by omega⟩ 1
  have hnot : σ₀ ∉ Set.range (unaryCode n) := by
    rintro ⟨j, hj⟩
    have h0 := congrFun hj ⟨0, by omega⟩
    have h1 := congrFun hj ⟨1, by omega⟩
    simp only [σ₀, Pi.single_apply, unaryCode_apply, Fin.ext_iff] at h0 h1
    split_ifs at h0 h1 <;> simp at h0 h1 <;> omega
  refine ⟨σ₀, hnot, ?_⟩
  rw [unaryHpen_apply (by omega)]
  simp only [↓reduceIte]
  by_cases hn3 : n = 3
  · subst hn3
    simp only [σ₀, Pi.single_apply, Fin.ext_iff]
    norm_num [show (0 : ZMod 2).val = 0 by rfl, show (1 : ZMod 2).val = 1 by rfl]
  · have hn4 : 4 ≤ n := by omega
    have hsplit : ∑ j : Fin (n - 2),
        (-1 : ℂ) ^ (σ₀ ⟨j.1 + 1, by omega⟩).val * (-1 : ℂ) ^ (σ₀ ⟨j.1, by omega⟩).val =
        ∑ j : Fin (n - 2), (1 - if j.1 = 0 ∨ j.1 = 1 then (2 : ℂ) else 0) := by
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
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      Finset.sum_eq_add ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
        (fun j _ hj ↦ by
          have hne0 : j.1 ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
          have hne1 : j.1 ≠ 1 := fun h ↦ hj.2 (Fin.ext h)
          simp [hne0, hne1])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    have h0val : σ₀ ⟨0, by omega⟩ = 0 := by simp [σ₀, Fin.ext_iff]
    have hn2val : σ₀ ⟨n - 2, by omega⟩ = 0 := by
      simp [σ₀, Fin.ext_iff, show n - 2 ≠ 1 by omega]
    rw [h0val, hn2val, Nat.cast_sub (by omega : 2 ≤ n)]
    norm_num [show (0 : ZMod 2).val = 0 by rfl]; ring

/-! ### 3. Unary Embedding Operator and Locality (`append:unary`) -/

/-- Unary embedding target operator `Q_A` (`appendix.tex:380`) on `n - 1` qubits. -/
def unaryQ {n : ℕ} (A : TargetOp (Fin n)) : QubitOp (n - 1) :=
  if h : 1 ≤ n then
    ((A ⟨0, h⟩ ⟨0, h⟩).re : ℂ) • (1 : QubitOp (n - 1)) +
      (∑ j : Fin (n - 1),
        (((A ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).re -
          (A ⟨j.1, by omega⟩ ⟨j.1, by omega⟩).re : ℝ) : ℂ) • numberOpAt j) +
      ∑ j : Fin n, ∑ k : Fin n, if hjk : j.1 < k.1 then
        pauliXRange (q := n - 1) (j.1 + 1) k.1 *
          (((A j k).re : ℂ) • pauliXAt ⟨j.1, by omega⟩ -
            ((A j k).im : ℂ) • pauliYAt ⟨j.1, by omega⟩)
      else 0
  else 0

theorem unaryQ_def {n : ℕ} (A : TargetOp (Fin n)) :
    unaryQ A = if h : 1 ≤ n then
      ((A ⟨0, h⟩ ⟨0, h⟩).re : ℂ) • (1 : QubitOp (n - 1)) +
        (∑ j : Fin (n - 1),
          (((A ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).re -
            (A ⟨j.1, by omega⟩ ⟨j.1, by omega⟩).re : ℝ) : ℂ) • numberOpAt j) +
        ∑ j : Fin n, ∑ k : Fin n, if hjk : j.1 < k.1 then
          pauliXRange (q := n - 1) (j.1 + 1) k.1 *
            (((A j k).re : ℂ) • pauliXAt ⟨j.1, by omega⟩ -
              ((A j k).im : ℂ) • pauliYAt ⟨j.1, by omega⟩)
        else 0
    else 0 := by
  unfold unaryQ; rfl

/-- `unaryQ A` is Hermitian for every `A`. -/
theorem isHermitian_unaryQ {n : ℕ} (A : TargetOp (Fin n)) : (unaryQ A).IsHermitian := by
  rw [unaryQ_def]
  split_ifs with h
  · refine Matrix.IsHermitian.add (Matrix.IsHermitian.add ?_ ?_) ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_one]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          (isHermitian_numberOpAt j).eq]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hjk
      · rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
          pauliXRange_mul_pauliXAt_eq hjk (by omega),
          pauliXRange_mul_pauliYAt_eq hjk (by omega)]
        refine (Matrix.IsHermitian.sub ?_ ?_).eq
        · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
            Complex.conj_ofReal, (isHermitian_pauliHermOp _ _).eq]
        · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
            Complex.conj_ofReal, (isHermitian_pauliHermOp _ _).eq]
      · simp
  · exact Matrix.isHermitian_zero

private lemma unary_interval_match {n : ℕ} {j k l m : Fin n} (hjk : j.1 < k.1) :
    (unaryCode n l = unaryCode n m +
      fun p : Fin (n - 1) ↦ if j.1 ≤ p.1 ∧ p.1 < k.1 then (1 : ZMod 2) else 0) ↔
    (l = j ∧ m = k) ∨ (l = k ∧ m = j) := by
  have hl : l.1 < n := l.2
  have hm : m.1 < n := m.2
  have hk : k.1 < n := k.2
  constructor
  · intro heq
    have hiff : ∀ p : Fin (n - 1),
        (min l.1 m.1 ≤ p.1 ∧ p.1 < max l.1 m.1) ↔ (j.1 ≤ p.1 ∧ p.1 < k.1) := fun p ↦ by
      have hp := congrFun heq p
      simp only [Pi.add_apply, unaryCode_apply] at hp
      by_cases h1 : p.1 < l.1 <;> by_cases h2 : p.1 < m.1 <;>
        by_cases h3 : j.1 ≤ p.1 ∧ p.1 < k.1 <;>
        simp [h1, h2, h3] at hp ⊢ <;> omega
    have hlt_lm : min l.1 m.1 < max l.1 m.1 := by
      by_contra hge
      have h1 := (hiff ⟨j.1, by omega⟩).mpr ⟨le_rfl, hjk⟩
      dsimp only at h1; omega
    have ha : min l.1 m.1 = j.1 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with h1 | h1
      · have hw := (hiff ⟨min l.1 m.1, by omega⟩).mp ⟨le_rfl, hlt_lm⟩
        dsimp only at hw; omega
      · have hw := (hiff ⟨j.1, by omega⟩).mpr ⟨le_rfl, hjk⟩
        dsimp only at hw; omega
    have hb : max l.1 m.1 = k.1 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with h1 | h1
      · have hw := (hiff ⟨k.1 - 1, by omega⟩).mpr (by dsimp only; exact ⟨by omega, by omega⟩)
        dsimp only at hw; omega
      · have hw := (hiff ⟨max l.1 m.1 - 1, by omega⟩).mp (by dsimp only; exact ⟨by omega, by omega⟩)
        dsimp only at hw; omega
    rcases le_total l.1 m.1 with hlm | hlm
    · left; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ext p <;> simp only [Pi.add_apply, unaryCode_apply]
    · by_cases h1 : p.1 < l.1 <;> by_cases h2 : p.1 < m.1 <;>
        simp only [h1, h2, ↓reduceIte, show l.1 ≤ p.1 ↔ ¬ p.1 < l.1 by omega]
      all_goals (first | omega | decide)
    · by_cases h1 : p.1 < m.1 <;> by_cases h2 : p.1 < l.1 <;>
        simp only [h1, h2, ↓reduceIte, show m.1 ≤ p.1 ↔ ¬ p.1 < m.1 by omega]
      all_goals (first | omega | decide)

private lemma unary_offdiag_term_apply {n : ℕ} {A : TargetOp (Fin n)} (hA : A.IsHermitian)
    {j k l m : Fin n} (hjk : j.1 < k.1) :
    ((pauliXRange (q := n - 1) (j.1 + 1) k.1 *
      (((A j k).re : ℂ) • pauliXAt ⟨j.1, by omega⟩ -
        ((A j k).im : ℂ) • pauliYAt ⟨j.1, by omega⟩) : QubitOp (n - 1))
        (unaryCode n l) (unaryCode n m)) =
      if (l = j ∧ m = k) ∨ (l = k ∧ m = j) then A l m else 0 := by
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, pauliXRange_mul_pauliXAt_eq hjk (by omega),
    pauliXRange_mul_pauliYAt_eq hjk (by omega), Matrix.sub_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  let a : QubitBasis (n - 1) := fun p ↦ if j.1 ≤ p.1 ∧ p.1 < k.1 then 1 else 0
  let jidx : Fin (n - 1) := ⟨j.1, by omega⟩
  let b : QubitBasis (n - 1) := Pi.single jidx 1
  have hsumY : ∑ p : Fin (n - 1), (a p * b p).val = 1 := by
    rw [Finset.sum_eq_single jidx (fun _ _ hp ↦ by simp [b, Pi.single_eq_of_ne hp])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [a, b, jidx, hjk, show (1 : ZMod 2).val = 1 by rfl]
  by_cases hcond : unaryCode n l = unaryCode n m + a
  · have hX : Matrix.pauliHermOp a 0 (unaryCode n l) (unaryCode n m) = 1 := by
      rw [Matrix.pauliHermOp_eq_smul_pauliOp, Matrix.smul_apply, Matrix.pauliOp_apply]
      simp [hcond]
    have hY : Matrix.pauliHermOp a b (unaryCode n l) (unaryCode n m) =
        Complex.I * (-1 : ℂ) ^ (unaryCode n m jidx).val := by
      rw [Matrix.pauliHermOp_eq_smul_pauliOp, Matrix.smul_apply, Matrix.pauliOp_apply, hsumY,
        pow_one, smul_eq_mul]
      simp only [hcond, ↓reduceIte]
      congr 2; rw [dotProduct, Finset.sum_eq_single jidx
        (fun _ _ hp ↦ by simp [b, Pi.single_eq_of_ne hp]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp [b]
    have hlm := (unary_interval_match hjk).mp hcond
    rw [hX, hY]
    simp only [hlm, ↓reduceIte, mul_one]
    rcases hlm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hum : unaryCode n m jidx = 1 := by simp [unaryCode_apply, jidx, hjk]
      rw [hum, show (1 : ZMod 2).val = 1 by rfl, pow_one]
      apply Complex.ext <;> simp
    · have hum : unaryCode n m jidx = 0 := by simp [unaryCode_apply, jidx]
      rw [hum, ZMod.val_zero, pow_zero, mul_one]
      have hconj := congr_fun₂ hA.eq m l
      rw [Matrix.conjTranspose_apply, Complex.star_def] at hconj
      rw [← hconj]; apply Complex.ext <;> simp
  · have hX : Matrix.pauliHermOp a 0 (unaryCode n l) (unaryCode n m) = 0 := by
      rw [Matrix.pauliHermOp_eq_smul_pauliOp, Matrix.smul_apply, Matrix.pauliOp_apply]
      simp [hcond]
    have hY : Matrix.pauliHermOp a b (unaryCode n l) (unaryCode n m) = 0 := by
      rw [Matrix.pauliHermOp_eq_smul_pauliOp, Matrix.smul_apply, Matrix.pauliOp_apply]
      simp [hcond]
    have hlm : ¬ ((l = j ∧ m = k) ∨ (l = k ∧ m = j)) := mt (unary_interval_match hjk).mpr hcond
    rw [hX, hY]; simp [hlm]

/-- Exact subspace compression for unary embedding (`appendix.tex:377-403`):
`(unaryIsometry n)ᴴ * unaryQ A * unaryIsometry n = A` for any Hermitian `A`. -/
theorem unaryQ_compress_eq {n : ℕ} {A : TargetOp (Fin n)} (hA : A.IsHermitian) :
    (unaryIsometry n)ᴴ * unaryQ A * unaryIsometry n = A := by
  ext l m
  rw [unaryIsometry_def, basisLift_conjTranspose_mul_mul]
  by_cases hn : 1 ≤ n
  · rw [unaryQ_def]
    simp only [hn, ↓reduceDIte, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have hdiag : ((A ⟨0, hn⟩ ⟨0, hn⟩).re : ℂ) * (1 : QubitOp (n - 1))
        (unaryCode n l) (unaryCode n m) +
        ∑ j : Fin (n - 1),
          (((A ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).re -
            (A ⟨j.1, by omega⟩ ⟨j.1, by omega⟩).re : ℝ) : ℂ) *
            numberOpAt j (unaryCode n l) (unaryCode n m) =
        if l = m then A l l else 0 := by
      by_cases hlm : l = m
      · subst hlm
        simp only [↓reduceIte, Matrix.one_apply_eq, mul_one, numberOpAt_apply, unaryCode_apply,
          true_and]
        have hre : A l l = ((A l l).re : ℂ) := by
          have hh := congr_fun₂ hA.eq l l
          rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_re] at hh
          exact hh.symm
        rw [hre]
        have hc := congrArg Complex.ofReal
          (sum_fin_diff_lt hn (fun k ↦ if hk : k < n then (A ⟨k, hk⟩ ⟨k, hk⟩).re else 0) l)
        simp only [Complex.ofReal_add, Complex.ofReal_sum, l.2, ↓reduceDIte, Fin.eta] at hc
        rw [← hc]
        have h0n : 0 < n := by omega
        have h01 : (0 : ZMod 2) ≠ 1 := by decide
        congr 1
        · simp [h0n]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hjl : j.1 < l.1
          · simp [hjl, show j.1 + 1 < n by omega, show j.1 < n by omega, Complex.ofReal_sub]
          · simp [hjl, h01]
      · have hne : unaryCode n l ≠ unaryCode n m := fun h ↦ hlm (unaryCode_injective n h)
        simp [hlm, hne, Matrix.one_apply_ne hne, numberOpAt_apply]
    have hoff : ∑ j : Fin n, ∑ k : Fin n,
        (if hjk : j.1 < k.1 then
          pauliXRange (q := n - 1) (j.1 + 1) k.1 *
            (((A j k).re : ℂ) • pauliXAt ⟨j.1, by omega⟩ -
              ((A j k).im : ℂ) • pauliYAt ⟨j.1, by omega⟩)
        else (0 : QubitOp (n - 1))) (unaryCode n l) (unaryCode n m) =
        if l = m then 0 else A l m := by
      refine offdiag_double_sum_eval _ A fun j k ↦ ?_
      by_cases hjk : j.1 < k.1
      · simp only [hjk, ↓reduceDIte, true_and, unary_offdiag_term_apply hA hjk]
        by_cases hcond : (j = l ∧ k = m) ∨ (j = m ∧ k = l)
        · have hcond' : (l = j ∧ m = k) ∨ (l = k ∧ m = j) := by tauto
          simp only [hcond, hcond', ↓reduceIte]
        · have hcond' : ¬ ((l = j ∧ m = k) ∨ (l = k ∧ m = j)) := by tauto
          simp [hcond, hcond']
      · simp [hjk]
    rw [hdiag, hoff]
    by_cases hlm : l = m
    · subst hlm; simp
    · simp [hlm]
  · have hn0 : n = 0 := by omega
    subst hn0; exact Fin.elim0 l

/-- Pauli-weight bound for `unaryQ A`: if `A j k = 0` for `|j - k| > d`, then
`HasMaxPauliWeight (max d 1) (unaryQ A)` (in particular weight `≤ d` for `d ≥ 1`). -/
theorem hasMaxPauliWeight_unaryQ_of_bound {n d : ℕ} {A : TargetOp (Fin n)}
    (hA : ∀ j k : Fin n, d < Int.natAbs ((j : ℤ) - k) → A j k = 0) :
    HasMaxPauliWeight (max d 1) (unaryQ A) := by
  rw [unaryQ_def]
  split_ifs with hn
  · refine hasMaxPauliWeight_add (hasMaxPauliWeight_add
      (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_one _))
      (hasMaxPauliWeight_sum _ _ fun j _ ↦
        hasMaxPauliWeight_smul _
          (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_numberOpAt j))))
      (hasMaxPauliWeight_sum _ _ fun j _ ↦ hasMaxPauliWeight_sum _ _ fun k _ ↦ ?_)
    split_ifs with hjk
    · by_cases hdist : k.1 - j.1 ≤ d
      · rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
          pauliXRange_mul_pauliXAt_eq hjk (by omega), pauliXRange_mul_pauliYAt_eq hjk (by omega)]
        refine hasMaxPauliWeight_sub (hasMaxPauliWeight_smul _ ?_) (hasMaxPauliWeight_smul _ ?_)
        · exact hasMaxPauliWeight_mono ((pauliHermOp_interval_weight_le j.1 k.1 0
            (fun _ hm ↦ absurd rfl hm)).trans (by omega)) (hasMaxPauliWeight_pauliHermOp _ _)
        · refine hasMaxPauliWeight_mono ?_ (hasMaxPauliWeight_pauliHermOp _ _)
          refine (pauliHermOp_interval_weight_le j.1 k.1 (Pi.single ⟨j.1, by omega⟩ 1)
            (fun m hm ↦ ?_)).trans (by omega)
          by_cases hmj : m = ⟨j.1, by omega⟩
          · subst hmj; exact ⟨le_rfl, hjk⟩
          · simp only [Pi.single_eq_of_ne hmj] at hm; exact absurd rfl hm
      · have hzero : A j k = 0 := hA j k (by omega)
        simp [hzero, hasMaxPauliWeight_zero]
    · exact hasMaxPauliWeight_zero _
  · exact hasMaxPauliWeight_zero _

end

end Papers.arxiv_2401_08550
