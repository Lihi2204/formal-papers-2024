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

public import Papers.arxiv_2401_08550.SparseEmbeddings.Band

/-!
# One-Hot and Penalty-Free One-Hot Hamiltonian Embeddings

Formalizes the `n`-qubit one-hot codewords (`tab:one_hot_code`), both the sum-of-`Z` and
quadratic ground-state penalty Hamiltonians (`oneHotHpenSumZ`, `oneHotHpenGround`) with the
repaired `n = 3` spectrum (`appendix.tex:707-722`), the penalty one-hot embedding operator
`oneHotQ` (`appendix.tex:727`), and the excitation-preserving penalty-free one-hot embedding
`oneHotPenFreeH` (`appendix.tex:807`) with `IsBlockDiag`, exact `(n, 0, 0)`-embedding, and
2-locality.

## Main declarations

- `Papers.«arxiv-2401.08550».oneHotCode`, `oneHotIsometry`, `oneHotHpenSumZ`,
  `oneHotHpenGround`, `oneHotQ`, `oneHotPenFreeH`.
- `Papers.«arxiv-2401.08550».oneHotHpenGround_gap_one`, `oneHot_three_spectrum`,
  `oneHotQ_compress_eq`.
- `Papers.«arxiv-2401.08550».isBlockDiag_oneHotPenFreeH`, `oneHotPenFreeH_compress_eq`,
  `oneHotPenFreeH_isEmbeddingWith`, `oneHotPenFreeH_isEmbedding`.

## Source correspondence

Corresponds to `arXiv:2401.08550v1`:
- `appendix.tex:651-750` (`\label{append:one-hot}`, `\label{tab:one_hot_code}`,
  `\label{append:onehot}`, `\label{eqn:one-hot-ground}`): one-hot code, `n = 3` penalty spectra,
  and One-hot embedding with penalty proposition.
- `appendix.tex:751-828` (`\label{append:onehot_penfree}`): excitation-preserving `X̂`, `Ŷ`
  gates, invariant single-excitation subspace, and Penalty-free one-hot embedding proposition.

## Formalization notes

In `appendix.tex:717`, the `n = 3` ground-energy eigenspace `E₀ = 0` of `\Hpen_{\mathrm{one-hot,g}}`
is misprinted as `{|011⟩, |101⟩, |110⟩}` (which have Hamming weight `2` and energy `1`); the true
`E₀ = 0` eigenstates are `{|001⟩, |010⟩, |100⟩}` (`oneHot_three_spectrum`). Also
`appendix.tex:785` prints `X_k ⊗ X_j - Y_k ⊗ Y_j` for `X_k ⊗ Y_j - Y_k ⊗ X_j`, and
`appendix.tex:674, 690, 743, 798` contain minor caption/subscript typos.
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator

noncomputable section

/-! ### 1. One-hot codewords, isometry, and Hamming weight -/

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

/-- `n`-qubit one-hot codeword for `j : Fin n` (`tab:one_hot_code`, `appendix.tex:655`):
bit `j` is `1` and all other bits are `0`. -/
def oneHotCode (n : ℕ) (j : Fin n) : QubitBasis n :=
  Pi.single j 1

theorem oneHotCode_def (n : ℕ) (j : Fin n) : oneHotCode n j = Pi.single j 1 := by
  unfold oneHotCode; rfl

@[simp, grind =] theorem oneHotCode_apply (n : ℕ) (j i : Fin n) :
    oneHotCode n j i = if i = j then 1 else 0 := by
  simp [oneHotCode_def, Pi.single_apply]

/-- Distinct indices `j ≠ k` have distinct one-hot codewords. -/
theorem oneHotCode_injective (n : ℕ) : Function.Injective (oneHotCode n) := by
  intro j k hjk; by_contra hne
  have hj := congrFun hjk j; simp [oneHotCode_apply, hne] at hj

/-- Column isometry lifting the `n` one-hot codewords into `ℂ^(2^n)`. -/
def oneHotIsometry (n : ℕ) : Matrix (QubitBasis n) (Fin n) ℂ :=
  basisLift (oneHotCode n)

theorem oneHotIsometry_def (n : ℕ) : oneHotIsometry n = basisLift (oneHotCode n) := by
  unfold oneHotIsometry; rfl

/-- `oneHotIsometry n` is an isometric embedding (`Vᴴ * V = 1`). -/
theorem isIsometry_oneHotIsometry (n : ℕ) : IsIsometry (oneHotIsometry n) :=
  isIsometry_basisLift (oneHotCode_injective n)

/-- A computational-basis string `σ` is a one-hot codeword iff its Hamming weight is `1`. -/
theorem mem_range_oneHotCode_iff {n : ℕ} (σ : QubitBasis n) :
    σ ∈ Set.range (oneHotCode n) ↔
      (Finset.univ.filter fun i : Fin n ↦ σ i = 1).card = 1 := by
  constructor
  · rintro ⟨j, rfl⟩
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ oneHotCode n j i = 1) = {j} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        oneHotCode_apply]
      split_ifs with h <;> simp [h]
    rw [hfilt, Finset.card_singleton]
  · intro hcard
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
    refine ⟨j, funext fun i ↦ ?_⟩
    have hmem : i ∈ Finset.univ.filter (fun k : Fin n ↦ σ k = 1) ↔ i = j := by
      rw [hj, Finset.mem_singleton]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [oneHotCode_apply]
    by_cases hij : i = j
    · subst hij; simp [(hmem.mpr rfl).symm]
    · simp only [hij, ↓reduceIte]
      rcases zmod2_cases (σ i) with h0 | h1
      · exact h0.symm
      · exact absurd (hmem.mp h1) hij

/-- Verification of `tab:one_hot_code` (`appendix.tex:660-676`) for `n = 8`. -/
theorem oneHot_table_n8 :
    oneHotCode 8 0 = codeBits 8 0b00000001 ∧ oneHotCode 8 1 = codeBits 8 0b00000010 ∧
    oneHotCode 8 2 = codeBits 8 0b00000100 ∧ oneHotCode 8 3 = codeBits 8 0b00001000 ∧
    oneHotCode 8 4 = codeBits 8 0b00010000 ∧ oneHotCode 8 5 = codeBits 8 0b00100000 ∧
    oneHotCode 8 6 = codeBits 8 0b01000000 ∧ oneHotCode 8 7 = codeBits 8 0b10000000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;>
    simp only [oneHotCode_apply, codeBits_apply] <;> fin_cases i <;> decide

/-! ### 2. Sum-of-`Z` and quadratic ground-state penalty Hamiltonians (`append:onehot`) -/

/-- Sum-of-`Z` penalty operator `Hpen_{one-hot} = ∑_{j=1}^n Z_j` (`appendix.tex:700`). -/
def oneHotHpenSumZ (n : ℕ) : QubitOp n := ∑ j : Fin n, pauliZAt j

theorem oneHotHpenSumZ_def (n : ℕ) : oneHotHpenSumZ n = ∑ j : Fin n, pauliZAt j := by
  unfold oneHotHpenSumZ; rfl

/-- `oneHotHpenSumZ n` is Hermitian. -/
theorem isHermitian_oneHotHpenSumZ (n : ℕ) : (oneHotHpenSumZ n).IsHermitian := by
  rw [oneHotHpenSumZ_def, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (isHermitian_pauliZAt j).eq

/-- `oneHotHpenSumZ n` is 1-local (`HasMaxPauliWeight 1`). -/
theorem hasMaxPauliWeight_oneHotHpenSumZ (n : ℕ) : HasMaxPauliWeight 1 (oneHotHpenSumZ n) :=
  hasMaxPauliWeight_sum _ _ fun j _ ↦ hasMaxPauliWeight_pauliZAt j

/-- Computational-basis diagonal evaluation of `oneHotHpenSumZ n`. -/
theorem oneHotHpenSumZ_apply (n : ℕ) (σ τ : QubitBasis n) :
    oneHotHpenSumZ n σ τ =
      if σ = τ then
        ((n : ℝ) - 2 * ((Finset.univ.filter fun i : Fin n ↦ σ i = 1).card : ℝ) : ℂ)
      else 0 := by
  rw [oneHotHpenSumZ_def, Matrix.sum_apply]
  by_cases hst : σ = τ
  · subst hst; simp only [↓reduceIte]
    have hterm : ∀ j : Fin n, pauliZAt j σ σ = 1 - 2 * (if σ j = 1 then (1 : ℂ) else 0) :=
      fun j ↦ by
        rw [pauliZAt_apply]; simp only [↓reduceIte]
        rcases zmod2_cases (σ j) with h0 | h1
        · simp [h0]
        · simp [h1, show (1 : ZMod 2).val = 1 by rfl]; norm_num
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum, Finset.sum_boole]
    push_cast; rfl
  · simp [hst, pauliZAt_apply]

/-- The one-hot subspace lies in the `(n - 2)`-eigenspace of `oneHotHpenSumZ n`. -/
theorem oneHotHpenSumZ_compress_eq (n : ℕ) :
    (oneHotIsometry n)ᴴ * oneHotHpenSumZ n * oneHotIsometry n = (((n : ℝ) - 2 : ℝ) : ℂ) • 1 := by
  ext j k
  rw [oneHotIsometry_def, basisLift_conjTranspose_mul_mul, oneHotHpenSumZ_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk
    have hcard : (Finset.univ.filter fun i : Fin n ↦ oneHotCode n j i = 1).card = 1 :=
      (mem_range_oneHotCode_iff (oneHotCode n j)).mp ⟨j, rfl⟩
    simp only [↓reduceIte, hcard, Nat.cast_one, mul_one]; push_cast; ring
  · simp [show oneHotCode n j ≠ oneHotCode n k from fun h ↦ hjk (oneHotCode_injective n h), hjk]

/-- Quadratic ground-state penalty operator `Hpen_{one-hot,g} = (∑_{j=1}^n n̂_j - 1)^2`
(`eqn:one-hot-ground`, `appendix.tex:704`). -/
def oneHotHpenGround (n : ℕ) : QubitOp n := (∑ j : Fin n, numberOpAt j - 1) ^ 2

theorem oneHotHpenGround_def (n : ℕ) :
    oneHotHpenGround n = (∑ j : Fin n, numberOpAt j - 1) ^ 2 := by
  unfold oneHotHpenGround; rfl

/-- `oneHotHpenGround n` is Hermitian. -/
theorem isHermitian_oneHotHpenGround (n : ℕ) : (oneHotHpenGround n).IsHermitian := by
  have hL : (∑ j : Fin n, numberOpAt j - 1).IsHermitian := by
    refine Matrix.IsHermitian.sub ?_ Matrix.isHermitian_one
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (isHermitian_numberOpAt j).eq
  rw [oneHotHpenGround_def, sq, Matrix.IsHermitian, Matrix.conjTranspose_mul, hL.eq]

/-- `oneHotHpenGround n` is 2-local (`HasMaxPauliWeight 2`). -/
theorem hasMaxPauliWeight_oneHotHpenGround (n : ℕ) :
    HasMaxPauliWeight 2 (oneHotHpenGround n) := by
  let N : QubitOp n := ∑ j : Fin n, numberOpAt j
  have hN1 : HasMaxPauliWeight 2 N :=
    hasMaxPauliWeight_sum _ _ fun j _ ↦
      hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_numberOpAt j)
  have hNmul : ∀ j k : Fin n, HasMaxPauliWeight 2 (numberOpAt j * numberOpAt k) := fun j k ↦ by
    have heq : numberOpAt j * numberOpAt k =
        ((4⁻¹ : ℝ) : ℂ) • (1 - pauliZAt j - pauliZAt k + pauliZAt j * pauliZAt k) := by
      rw [numberOpAt_def, numberOpAt_def, smul_mul_smul_comm,
        show ((2 : ℂ)⁻¹) * ((2 : ℂ)⁻¹) = ((4⁻¹ : ℝ) : ℂ) by norm_num]
      congr 1; noncomm_ring
    rw [heq]
    exact hasMaxPauliWeight_smul _ (hasMaxPauliWeight_add (hasMaxPauliWeight_sub
      (hasMaxPauliWeight_sub (hasMaxPauliWeight_one 2)
        (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_pauliZAt j)))
      (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_pauliZAt k)))
      (hasMaxPauliWeight_pauliZAt_mul j k))
  have hNsq : HasMaxPauliWeight 2 (N * N) := by
    rw [show N * N = ∑ j : Fin n, ∑ k : Fin n, numberOpAt j * numberOpAt k by
      simp only [N, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm]
    exact hasMaxPauliWeight_sum _ _ fun j _ ↦ hasMaxPauliWeight_sum _ _ fun k _ ↦ hNmul j k
  have hsq : oneHotHpenGround n = N * N - ((2 : ℝ) : ℂ) • N + 1 := by
    rw [oneHotHpenGround_def, sq]; change (N - 1) * (N - 1) = _
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    ext σ τ; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring
  rw [hsq]
  exact hasMaxPauliWeight_add (hasMaxPauliWeight_sub hNsq (hasMaxPauliWeight_smul 2 hN1))
    (hasMaxPauliWeight_one 2)

/-- Computational-basis diagonal evaluation of `oneHotHpenGround n`. -/
theorem oneHotHpenGround_apply (n : ℕ) (σ τ : QubitBasis n) :
    oneHotHpenGround n σ τ =
      if σ = τ then
        ((((Finset.univ.filter fun i : Fin n ↦ σ i = 1).card : ℝ) - 1) ^ 2 : ℂ)
      else 0 := by
  let L : QubitOp n := ∑ j : Fin n, numberOpAt j - 1
  have hL : ∀ x y : QubitBasis n, L x y =
      if x = y then (((Finset.univ.filter fun i : Fin n ↦ x i = 1).card : ℝ) - 1 : ℂ) else 0 :=
    fun x y ↦ by
      simp only [L, Matrix.sub_apply, Matrix.sum_apply, numberOpAt_apply, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy; simp [Finset.sum_boole]
      · simp [hxy]
  rw [oneHotHpenGround_def, sq]; change (L * L) σ τ = _; rw [Matrix.mul_apply]
  by_cases hst : σ = τ
  · subst hst; simp only [↓reduceIte]
    rw [Finset.sum_eq_single σ (fun ρ _ hρ ↦ by simp [hL, Ne.symm hρ])
      (fun h ↦ absurd (Finset.mem_univ σ) h)]
    simp [hL, sq]
  · simp only [hst, ↓reduceIte]
    refine Finset.sum_eq_zero fun ρ _ ↦ ?_
    by_cases h1 : σ = ρ
    · subst h1; simp [hL, hst]
    · simp [hL, h1]

/-- `Vᴴ * oneHotHpenGround n * V = 0` on the one-hot subspace. -/
theorem oneHotHpenGround_compress_eq (n : ℕ) :
    (oneHotIsometry n)ᴴ * oneHotHpenGround n * oneHotIsometry n = 0 := by
  ext j k
  rw [oneHotIsometry_def, basisLift_conjTranspose_mul_mul, oneHotHpenGround_apply,
    Matrix.zero_apply]
  by_cases hjk : j = k
  · subst hjk
    have hcard : (Finset.univ.filter fun i : Fin n ↦ oneHotCode n j i = 1).card = 1 :=
      (mem_range_oneHotCode_iff (oneHotCode n j)).mp ⟨j, rfl⟩
    simp only [↓reduceIte, hcard]; norm_num
  · simp [show oneHotCode n j ≠ oneHotCode n k from fun h ↦ hjk (oneHotCode_injective n h)]

/-- Ground-eigenspace characterization and exact spectral gap `1` of `oneHotHpenGround n`
(non-codeword `0` achieves energy `1`). -/
theorem oneHotHpenGround_gap_one (n : ℕ) :
    (∀ j : Fin n, oneHotHpenGround n (oneHotCode n j) (oneHotCode n j) = 0) ∧
    (∀ σ : QubitBasis n, σ ∉ Set.range (oneHotCode n) →
      1 ≤ (oneHotHpenGround n σ σ).re ∧ (oneHotHpenGround n σ σ).im = 0) ∧
    (∃ σ : QubitBasis n, σ ∉ Set.range (oneHotCode n) ∧ oneHotHpenGround n σ σ = 1) := by
  refine ⟨fun j ↦ ?_, fun σ hσ ↦ ?_, ?_⟩
  · rw [oneHotHpenGround_apply]
    have hcard : (Finset.univ.filter fun i : Fin n ↦ oneHotCode n j i = 1).card = 1 :=
      (mem_range_oneHotCode_iff (oneHotCode n j)).mp ⟨j, rfl⟩
    simp only [↓reduceIte, hcard]; norm_num
  · rw [oneHotHpenGround_apply]; simp only [↓reduceIte]
    have hne1 : (Finset.univ.filter fun i : Fin n ↦ σ i = 1).card ≠ 1 :=
      mt (mem_range_oneHotCode_iff σ).mpr hσ
    set w := (Finset.univ.filter fun i : Fin n ↦ σ i = 1).card
    rw [show (((w : ℝ) : ℂ) - 1) ^ 2 = ((((w : ℝ) - 1) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨?_, rfl⟩
    rcases Nat.lt_trichotomy w 1 with hw | hw | hw
    · norm_num [show w = 0 by omega]
    · exact absurd hw hne1
    · have hw2 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
      nlinarith
  · let σ₀ : QubitBasis n := 0
    have hnot : σ₀ ∉ Set.range (oneHotCode n) := by
      rintro ⟨j, hj⟩; have h0 := congrFun hj j; simp [σ₀, oneHotCode_apply] at h0
    refine ⟨σ₀, hnot, ?_⟩
    rw [oneHotHpenGround_apply]
    simp [show (Finset.univ.filter fun i : Fin n ↦ σ₀ i = 1) = ∅ by ext i; simp [σ₀]]

/-- Exact `n = 3` spectra of `oneHotHpenSumZ 3` and `oneHotHpenGround 3`
(`appendix.tex:707-722`, correcting the misprinted `E₀ = 0` eigenspace at `appendix.tex:717`). -/
theorem oneHot_three_spectrum :
    (oneHotHpenSumZ 3 (codeBits 3 0b111) (codeBits 3 0b111) = (-3 : ℂ)) ∧
    (∀ σ ∈ ({codeBits 3 0b011, codeBits 3 0b101, codeBits 3 0b110} : Finset (QubitBasis 3)),
      oneHotHpenSumZ 3 σ σ = (-1 : ℂ)) ∧
    (∀ σ ∈ ({codeBits 3 0b001, codeBits 3 0b010, codeBits 3 0b100} : Finset (QubitBasis 3)),
      oneHotHpenSumZ 3 σ σ = (1 : ℂ)) ∧
    (oneHotHpenSumZ 3 (codeBits 3 0b000) (codeBits 3 0b000) = (3 : ℂ)) ∧
    (∀ σ ∈ ({codeBits 3 0b001, codeBits 3 0b010, codeBits 3 0b100} : Finset (QubitBasis 3)),
      oneHotHpenGround 3 σ σ = (0 : ℂ)) ∧
    (∀ σ ∈ ({codeBits 3 0b000, codeBits 3 0b011, codeBits 3 0b101, codeBits 3 0b110} :
      Finset (QubitBasis 3)), oneHotHpenGround 3 σ σ = (1 : ℂ)) ∧
    (oneHotHpenGround 3 (codeBits 3 0b111) (codeBits 3 0b111) = (4 : ℂ)) := by
  have hc : ∀ w : ℕ, (Finset.univ.filter fun i : Fin 3 ↦ codeBits 3 w i = 1).card =
      (Finset.univ.filter fun i : Fin 3 ↦ Nat.testBit w i.1).card := fun w ↦ by
    congr 1; refine Finset.filter_congr fun i _ ↦ ?_
    simp only [codeBits_apply]
    by_cases h : Nat.testBit w i.1
    · simp [h]
    · simp [h, show (0 : ZMod 2) ≠ 1 by decide]
  have hS : ∀ w (c : ℕ), (Finset.univ.filter fun i : Fin 3 ↦ Nat.testBit w i.1).card = c →
      oneHotHpenSumZ 3 (codeBits 3 w) (codeBits 3 w) = ((3 : ℝ) - 2 * (c : ℝ) : ℝ) :=
    fun w c hwc ↦ by rw [oneHotHpenSumZ_apply]; simp only [↓reduceIte, hc, hwc]; push_cast; rfl
  have hG : ∀ w (c : ℕ), (Finset.univ.filter fun i : Fin 3 ↦ Nat.testBit w i.1).card = c →
      oneHotHpenGround 3 (codeBits 3 w) (codeBits 3 w) = (((c : ℝ) - 1) ^ 2 : ℝ) :=
    fun w c hwc ↦ by rw [oneHotHpenGround_apply]; simp only [↓reduceIte, hc, hwc]; push_cast; rfl
  refine ⟨by rw [hS 0b111 3 (by decide)]; norm_num, ?_, ?_,
      by rw [hS 0b000 0 (by decide)]; norm_num, ?_, ?_,
      by rw [hG 0b111 3 (by decide)]; norm_num⟩
  · intro σ hσ; simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl
    · rw [hS 0b011 2 (by decide)]; norm_num
    · rw [hS 0b101 2 (by decide)]; norm_num
    · rw [hS 0b110 2 (by decide)]; norm_num
  · intro σ hσ; simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl
    · rw [hS 0b001 1 (by decide)]; norm_num
    · rw [hS 0b010 1 (by decide)]; norm_num
    · rw [hS 0b100 1 (by decide)]; norm_num
  · intro σ hσ; simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl
    · rw [hG 0b001 1 (by decide)]; norm_num
    · rw [hG 0b010 1 (by decide)]; norm_num
    · rw [hG 0b100 1 (by decide)]; norm_num
  · intro σ hσ; simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl | rfl
    · rw [hG 0b000 0 (by decide)]; norm_num
    · rw [hG 0b011 2 (by decide)]; norm_num
    · rw [hG 0b101 2 (by decide)]; norm_num
    · rw [hG 0b110 2 (by decide)]; norm_num

/-! ### 3. One-Hot Embedding Operator with Penalty (`append:onehot`) -/

private lemma pauliXAt_mul_pauliXAt_apply {q : ℕ} (k j : Fin q) (σ τ : QubitBasis q) :
    (pauliXAt k * pauliXAt j) σ τ =
      if σ = τ + Pi.single j (1 : ZMod 2) + Pi.single k 1 then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ + Pi.single j (1 : ZMod 2))
    (fun ρ _ hρ ↦ by simp only [pauliXAt_apply, hρ, ↓reduceIte, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [pauliXAt_apply, add_assoc]

private lemma pauliXAt_mul_pauliYAt_apply {q : ℕ} (k j : Fin q) (σ τ : QubitBasis q) :
    (pauliXAt k * pauliYAt j) σ τ =
      if σ = τ + Pi.single j (1 : ZMod 2) + Pi.single k 1 then
        Complex.I * (-1 : ℂ) ^ (τ j).val
      else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ + Pi.single j (1 : ZMod 2))
    (fun ρ _ hρ ↦ by simp only [pauliYAt_apply, hρ, ↓reduceIte, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  by_cases h : σ = τ + Pi.single j (1 : ZMod 2) + Pi.single k 1 <;>
    simp [pauliXAt_apply, pauliYAt_apply, h]

private lemma pauliYAt_mul_pauliXAt_apply {q : ℕ} (k j : Fin q) (σ τ : QubitBasis q) :
    (pauliYAt k * pauliXAt j) σ τ =
      if σ = τ + Pi.single j (1 : ZMod 2) + Pi.single k 1 then
        Complex.I * (-1 : ℂ) ^ ((τ + Pi.single j (1 : ZMod 2) : QubitBasis q) k).val
      else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ + Pi.single j (1 : ZMod 2))
    (fun ρ _ hρ ↦ by simp only [pauliXAt_apply, hρ, ↓reduceIte, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  by_cases h : σ = τ + Pi.single j (1 : ZMod 2) + Pi.single k 1 <;>
    simp [pauliYAt_apply, pauliXAt_apply, h]

private lemma pauliYAt_mul_pauliYAt_apply {q : ℕ} (k j : Fin q) (σ τ : QubitBasis q) :
    (pauliYAt k * pauliYAt j) σ τ =
      if σ = τ + Pi.single j (1 : ZMod 2) + Pi.single k 1 then
        -((-1 : ℂ) ^ ((τ + Pi.single j (1 : ZMod 2) : QubitBasis q) k).val *
          (-1 : ℂ) ^ (τ j).val)
      else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ + Pi.single j (1 : ZMod 2))
    (fun ρ _ hρ ↦ by simp only [pauliYAt_apply, hρ, ↓reduceIte, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  by_cases h : σ = τ + Pi.single j (1 : ZMod 2) + Pi.single k 1
  · simp only [pauliYAt_apply, h, ↓reduceIte]
    calc Complex.I * (-1 : ℂ) ^ ((τ + Pi.single j (1 : ZMod 2) : QubitBasis q) k).val *
          (Complex.I * (-1 : ℂ) ^ (τ j).val)
        = (Complex.I * Complex.I) *
            ((-1 : ℂ) ^ ((τ + Pi.single j (1 : ZMod 2) : QubitBasis q) k).val *
              (-1 : ℂ) ^ (τ j).val) := by ring
      _ = -((-1 : ℂ) ^ ((τ + Pi.single j (1 : ZMod 2) : QubitBasis q) k).val *
            (-1 : ℂ) ^ (τ j).val) := by rw [Complex.I_mul_I, neg_one_mul]
  · simp [pauliYAt_apply, h]

private lemma isHermitian_pauli_pair_mul {q : ℕ} {k j : Fin q} (hkj : k ≠ j) :
    (pauliXAt k * pauliXAt j).IsHermitian ∧ (pauliYAt k * pauliYAt j).IsHermitian ∧
    (pauliXAt k * pauliYAt j).IsHermitian ∧ (pauliYAt k * pauliXAt j).IsHermitian := by
  have hcomm : ∀ (M₁ M₂ : QubitOp q), M₁.IsHermitian → M₂.IsHermitian →
      M₁ * M₂ = M₂ * M₁ → (M₁ * M₂).IsHermitian := fun M₁ M₂ h1 h2 hc ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, h1.eq, h2.eq, hc]
  have htk : ∀ τ : QubitBasis q,
      ((τ + Pi.single j (1 : ZMod 2) : QubitBasis q) k) = τ k := fun τ ↦ by simp [hkj.symm]
  have htj : ∀ τ : QubitBasis q,
      ((τ + Pi.single k (1 : ZMod 2) : QubitBasis q) j) = τ j := fun τ ↦ by simp [hkj]
  have hadd : ∀ τ : QubitBasis q,
      τ + Pi.single j (1 : ZMod 2) + Pi.single k (1 : ZMod 2) =
      τ + Pi.single k (1 : ZMod 2) + Pi.single j (1 : ZMod 2) := fun τ ↦ by abel
  refine ⟨hcomm _ _ (isHermitian_pauliXAt k) (isHermitian_pauliXAt j) (by
      ext σ τ; simp only [pauliXAt_mul_pauliXAt_apply, hadd]),
    hcomm _ _ (isHermitian_pauliYAt k) (isHermitian_pauliYAt j) (by
      ext σ τ
      simp only [pauliYAt_mul_pauliYAt_apply, htk, htj, hadd, mul_comm]),
    hcomm _ _ (isHermitian_pauliXAt k) (isHermitian_pauliYAt j) (by
      ext σ τ
      simp only [pauliXAt_mul_pauliYAt_apply, pauliYAt_mul_pauliXAt_apply, htj, hadd]),
    hcomm _ _ (isHermitian_pauliYAt k) (isHermitian_pauliXAt j) (by
      ext σ τ
      simp only [pauliYAt_mul_pauliXAt_apply, pauliXAt_mul_pauliYAt_apply, htk, hadd])⟩

private lemma oneHot_pair_match {n : ℕ} {j k l m : Fin n} (hjk : j < k) :
    (oneHotCode n l = oneHotCode n m + Pi.single j 1 + Pi.single k 1) ↔
      (l = j ∧ m = k) ∨ (l = k ∧ m = j) := by
  have hne : j ≠ k := Fin.ne_of_lt hjk
  constructor
  · intro heq; have hpt := fun i ↦ congrFun heq i
    by_cases hmj : m = j
    · subst hmj; right; refine ⟨?_, rfl⟩
      by_contra hlk; have hk := hpt k; simp [oneHotCode_apply, hne.symm] at hk; exact hlk hk.symm
    · by_cases hmk : m = k
      · subst hmk; left; refine ⟨?_, rfl⟩
        by_contra hlj; have hj := hpt j; simp [oneHotCode_apply, hne] at hj; exact hlj hj.symm
      · exfalso
        have hj := hpt j; have hk := hpt k
        simp [oneHotCode_apply, Ne.symm hmj, hne] at hj
        simp [oneHotCode_apply, Ne.symm hmk, hne.symm] at hk
        exact hne (hj.trans hk.symm)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ext i <;>
      simp only [Pi.add_apply, oneHotCode_apply, Pi.single_apply]
    · by_cases hi1 : i = l <;> by_cases hi2 : i = m <;>
        simp only [hi1, hi2, hne, hne.symm, ↓reduceIte] <;> decide
    · by_cases hi1 : i = l <;> by_cases hi2 : i = m <;>
        simp only [hi1, hi2, hne, hne.symm, ↓reduceIte] <;> decide

/-- One-hot embedding target operator `Q_A` (`appendix.tex:727`) on `n` qubits. -/
def oneHotQ {n : ℕ} (A : TargetOp (Fin n)) : QubitOp n :=
  (∑ j : Fin n, ((A j j).re : ℂ) • numberOpAt j) +
    ∑ j : Fin n, ∑ k : Fin n, if j < k then
      ((A j k).re : ℂ) • (pauliXAt k * pauliXAt j) +
        ((A j k).im : ℂ) • (pauliXAt k * pauliYAt j)
    else 0

theorem oneHotQ_def {n : ℕ} (A : TargetOp (Fin n)) :
    oneHotQ A = (∑ j : Fin n, ((A j j).re : ℂ) • numberOpAt j) +
      ∑ j : Fin n, ∑ k : Fin n, if j < k then
        ((A j k).re : ℂ) • (pauliXAt k * pauliXAt j) +
          ((A j k).im : ℂ) • (pauliXAt k * pauliYAt j)
      else 0 := by
  unfold oneHotQ; rfl

/-- `oneHotQ A` is Hermitian for every `A`. -/
theorem isHermitian_oneHotQ {n : ℕ} (A : TargetOp (Fin n)) : (oneHotQ A).IsHermitian := by
  rw [oneHotQ_def]
  refine Matrix.IsHermitian.add ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (isHermitian_numberOpAt j).eq]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hjk
    · have hp := isHermitian_pauli_pair_mul (Fin.ne_of_lt hjk).symm
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, hp.1.eq, hp.2.2.1.eq]
    · simp

/-- `oneHotQ A` is always 2-local (`HasMaxPauliWeight 2`). -/
theorem hasMaxPauliWeight_oneHotQ {n : ℕ} (A : TargetOp (Fin n)) :
    HasMaxPauliWeight 2 (oneHotQ A) := by
  rw [oneHotQ_def]
  refine hasMaxPauliWeight_add (hasMaxPauliWeight_sum _ _ fun j _ ↦
    hasMaxPauliWeight_smul _ (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_numberOpAt j)))
    (hasMaxPauliWeight_sum _ _ fun j _ ↦ hasMaxPauliWeight_sum _ _ fun k _ ↦ ?_)
  split_ifs with hjk
  · exact hasMaxPauliWeight_add (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_pauliXAt_mul k j))
      (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_pauliXAt_mul_pauliYAt (Fin.ne_of_lt hjk).symm))
  · exact hasMaxPauliWeight_zero 2

private lemma oneHot_diag_eval {n : ℕ} {A : TargetOp (Fin n)} (hA : A.IsHermitian)
    (l m : Fin n) :
    (∑ j : Fin n, (((A j j).re : ℂ) • numberOpAt j) (oneHotCode n l) (oneHotCode n m)) =
      if l = m then A l l else 0 := by
  by_cases hlm : l = m
  · subst hlm; simp only [↓reduceIte]
    rw [Finset.sum_eq_single l
      (fun j _ hjl ↦ by simp [Matrix.smul_apply, numberOpAt_apply, oneHotCode_apply, hjl])
      (fun hl ↦ absurd (Finset.mem_univ l) hl)]
    simp only [Matrix.smul_apply, numberOpAt_apply, oneHotCode_apply, ↓reduceIte, and_self,
      smul_eq_mul, mul_one]
    have hh := congr_fun₂ hA.eq l l
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_re] at hh
    exact hh
  · simp [hlm, Matrix.smul_apply, numberOpAt_apply,
      show oneHotCode n l ≠ oneHotCode n m from fun h ↦ hlm (oneHotCode_injective n h)]

/-- Exact subspace compression for `oneHotQ A` (`appendix.tex:724-749`):
`(oneHotIsometry n)ᴴ * oneHotQ A * oneHotIsometry n = A` for any Hermitian `A`. -/
theorem oneHotQ_compress_eq {n : ℕ} {A : TargetOp (Fin n)} (hA : A.IsHermitian) :
    (oneHotIsometry n)ᴴ * oneHotQ A * oneHotIsometry n = A := by
  ext l m
  rw [oneHotIsometry_def, basisLift_conjTranspose_mul_mul, oneHotQ_def, Matrix.add_apply,
    Matrix.sum_apply]
  simp_rw [Matrix.sum_apply]
  have hoff : ∑ j : Fin n, ∑ k : Fin n,
      (if j < k then
        ((A j k).re : ℂ) • (pauliXAt k * pauliXAt j) +
          ((A j k).im : ℂ) • (pauliXAt k * pauliYAt j)
      else (0 : QubitOp n)) (oneHotCode n l) (oneHotCode n m) =
      if l = m then 0 else A l m := by
    refine offdiag_double_sum_eval _ A fun j k ↦ ?_
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
        pauliXAt_mul_pauliXAt_apply, pauliXAt_mul_pauliYAt_apply, oneHot_pair_match hjk,
        smul_eq_mul]
      by_cases hcond : (j = l ∧ k = m) ∨ (j = m ∧ k = l)
      · have hcond' : (l = j ∧ m = k) ∨ (l = k ∧ m = j) := by tauto
        simp only [hcond, hcond', Fin.lt_def.mp hjk, true_and, ↓reduceIte, mul_one]
        rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hmj : oneHotCode n k j = 0 := by simp [oneHotCode_apply, Fin.ne_of_lt hjk]
          simp only [hmj, ZMod.val_zero, pow_zero, mul_one]; exact Complex.re_add_im (A j k)
        · have hlj : oneHotCode n j j = 1 := by simp [oneHotCode_apply]
          simp only [hlj, show (1 : ZMod 2).val = 1 by rfl, pow_one]
          have hconj := congr_fun₂ hA.eq k j
          rw [Matrix.conjTranspose_apply, Complex.star_def] at hconj
          rw [← hconj]; apply Complex.ext <;> simp
      · have hcond' : ¬ ((l = j ∧ m = k) ∨ (l = k ∧ m = j)) := by tauto
        simp [hcond, hcond']
    · simp [hjk]
  rw [oneHot_diag_eval hA l m, hoff]
  by_cases hlm : l = m
  · subst hlm; simp
  · simp [hlm]

/-! ### 4. Penalty-Free One-Hot Embedding (`append:onehot_penfree`) -/

/-- Penalty-free excitation-preserving one-hot embedding `H_ebd` (`appendix.tex:807`). -/
def oneHotPenFreeH {n : ℕ} (A : TargetOp (Fin n)) : QubitOp n :=
  (∑ j : Fin n, ((A j j).re : ℂ) • numberOpAt j) +
    ((2 : ℂ)⁻¹) • ∑ j : Fin n, ∑ k : Fin n, if j < k then
      ((A j k).re : ℂ) • (pauliXAt k * pauliXAt j + pauliYAt k * pauliYAt j) +
        ((A j k).im : ℂ) • (pauliXAt k * pauliYAt j - pauliYAt k * pauliXAt j)
    else 0

theorem oneHotPenFreeH_def {n : ℕ} (A : TargetOp (Fin n)) :
    oneHotPenFreeH A = (∑ j : Fin n, ((A j j).re : ℂ) • numberOpAt j) +
      ((2 : ℂ)⁻¹) • ∑ j : Fin n, ∑ k : Fin n, if j < k then
        ((A j k).re : ℂ) • (pauliXAt k * pauliXAt j + pauliYAt k * pauliYAt j) +
          ((A j k).im : ℂ) • (pauliXAt k * pauliYAt j - pauliYAt k * pauliXAt j)
      else 0 := by
  unfold oneHotPenFreeH; rfl

/-- `oneHotPenFreeH A` is Hermitian for every `A`. -/
theorem isHermitian_oneHotPenFreeH {n : ℕ} (A : TargetOp (Fin n)) :
    (oneHotPenFreeH A).IsHermitian := by
  rw [oneHotPenFreeH_def]
  refine Matrix.IsHermitian.add ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (isHermitian_numberOpAt j).eq]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, map_inv₀, map_ofNat]
    congr 1; rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hjk
    · have hp := isHermitian_pauli_pair_mul (Fin.ne_of_lt hjk).symm
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, hp.1.eq, hp.2.1.eq, hp.2.2.1.eq, hp.2.2.2.eq]
    · simp

/-- `oneHotPenFreeH A` is 2-local (`HasMaxPauliWeight 2`). -/
theorem hasMaxPauliWeight_oneHotPenFreeH {n : ℕ} (A : TargetOp (Fin n)) :
    HasMaxPauliWeight 2 (oneHotPenFreeH A) := by
  rw [oneHotPenFreeH_def, show ((2 : ℂ)⁻¹) = ((2⁻¹ : ℝ) : ℂ) by norm_num]
  refine hasMaxPauliWeight_add (hasMaxPauliWeight_sum _ _ fun j _ ↦
    hasMaxPauliWeight_smul _ (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_numberOpAt j)))
    (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_sum _ _ fun j _ ↦
      hasMaxPauliWeight_sum _ _ fun k _ ↦ ?_))
  split_ifs with hjk
  · have hkj : k ≠ j := (Fin.ne_of_lt hjk).symm
    exact hasMaxPauliWeight_add
      (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_add (hasMaxPauliWeight_pauliXAt_mul k j)
        (hasMaxPauliWeight_pauliYAt_mul hkj)))
      (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_sub (hasMaxPauliWeight_pauliXAt_mul_pauliYAt hkj)
        (hasMaxPauliWeight_pauliYAt_mul_pauliXAt hkj)))
  · exact hasMaxPauliWeight_zero 2

private lemma ex_swap_zero_off_range {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    {σ τ : QubitBasis n}
    (hdiff : (σ ∈ Set.range (oneHotCode n)) ≠ (τ ∈ Set.range (oneHotCode n))) :
    (pauliXAt k * pauliXAt j + pauliYAt k * pauliYAt j) σ τ = 0 ∧
    (pauliXAt k * pauliYAt j - pauliYAt k * pauliXAt j) σ τ = 0 := by
  simp only [Matrix.add_apply, Matrix.sub_apply, pauliXAt_mul_pauliXAt_apply,
    pauliYAt_mul_pauliYAt_apply, pauliXAt_mul_pauliYAt_apply, pauliYAt_mul_pauliXAt_apply]
  by_cases hst : σ = τ + Pi.single j (1 : ZMod 2) + Pi.single k 1
  · have htkj : ((τ + Pi.single j (1 : ZMod 2) : QubitBasis n) k) = τ k := by simp [hjk.symm]
    simp only [hst, ↓reduceIte]
    rw [htkj]
    by_cases heq_jk : τ j = τ k
    · rw [heq_jk]
      have hsq : (-1 : ℂ) ^ (τ k).val * (-1 : ℂ) ^ (τ k).val = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      simp only [hsq, add_neg_cancel, sub_self, and_self]
    · exfalso; apply hdiff
      have hperm : ∀ i : Fin n, σ i = τ (Equiv.swap j k i) := fun i ↦ by
        rw [hst]
        by_cases hij : i = j
        · subst hij; simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjk,
            add_zero, Equiv.swap_apply_left]
          rcases zmod2_cases (τ i) with h1 | h1 <;> rcases zmod2_cases (τ k) with h2 | h2
          · exact absurd (h1.trans h2.symm) heq_jk
          · rw [h1, h2]; decide
          · rw [h1, h2]; decide
          · exact absurd (h1.trans h2.symm) heq_jk
        · by_cases hik : i = k
          · subst hik; simp only [Pi.add_apply, Pi.single_eq_of_ne hij, Pi.single_eq_same,
              add_zero, Equiv.swap_apply_right]
            rcases zmod2_cases (τ j) with h1 | h1 <;> rcases zmod2_cases (τ i) with h2 | h2
            · exact absurd (h1.trans h2.symm) heq_jk
            · rw [h1, h2]; decide
            · rw [h1, h2]; decide
            · exact absurd (h1.trans h2.symm) heq_jk
          · simp [Equiv.swap_apply_of_ne_of_ne hij hik, Pi.single_eq_of_ne hij,
              Pi.single_eq_of_ne hik]
      have hcard : (Finset.univ.filter fun i : Fin n ↦ σ i = 1).card =
          (Finset.univ.filter fun i : Fin n ↦ τ i = 1).card :=
        Finset.card_bij (fun i _ ↦ Equiv.swap j k i)
          (fun i hi ↦ by simpa [← hperm i] using hi)
          (fun _ _ _ _ h ↦ (Equiv.swap j k).injective h)
          (fun b hb ↦ ⟨Equiv.swap j k b, by simpa [hperm] using hb, by simp⟩)
      exact eq_iff_iff.mpr (by rw [mem_range_oneHotCode_iff, mem_range_oneHotCode_iff, hcard])
  · simp [hst]

/-- `oneHotPenFreeH A` is block-diagonal with respect to the one-hot subspace projector
`V * Vᴴ` (`appendix.tex:779-786, 825`). -/
theorem isBlockDiag_oneHotPenFreeH {n : ℕ} (A : TargetOp (Fin n)) :
    IsBlockDiag (oneHotIsometry n * (oneHotIsometry n)ᴴ) (oneHotPenFreeH A) := by
  set P := oneHotIsometry n * (oneHotIsometry n)ᴴ
  have hP_apply : ∀ σ τ : QubitBasis n,
      P σ τ = if σ = τ ∧ σ ∈ Set.range (oneHotCode n) then 1 else 0 :=
    fun σ τ ↦ basisLift_proj_apply (oneHotCode_injective n) σ τ
  have hoff_zero : ∀ σ τ : QubitBasis n,
      (σ ∈ Set.range (oneHotCode n)) ≠ (τ ∈ Set.range (oneHotCode n)) →
      oneHotPenFreeH A σ τ = 0 := by
    intro σ τ hdiff
    have hne : σ ≠ τ := fun h ↦ hdiff (by rw [h])
    rw [oneHotPenFreeH_def, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul]
    simp_rw [Matrix.sum_apply]
    have h1 : (∑ j : Fin n, (((A j j).re : ℂ) • numberOpAt j) σ τ) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [numberOpAt_apply, hne]
    have h2 : ∑ j : Fin n, ∑ k : Fin n,
        (if j < k then
          ((A j k).re : ℂ) • (pauliXAt k * pauliXAt j + pauliYAt k * pauliYAt j) +
            ((A j k).im : ℂ) • (pauliXAt k * pauliYAt j - pauliYAt k * pauliXAt j)
        else 0) σ τ = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hjk
      · obtain ⟨hXX, hXY⟩ := ex_swap_zero_off_range (Fin.ne_of_lt hjk) hdiff
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hXX hXY ⊢
        rw [hXX, hXY, mul_zero, mul_zero, add_zero]
      · simp
    rw [h1, h2, mul_zero, add_zero]
  refine isBlockDiag_of_isHermitian (isHermitian_isometry_proj _) (isHermitian_oneHotPenFreeH A) ?_
  ext σ τ
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, hP_apply, Matrix.zero_apply]
  by_cases hσ : σ ∈ Set.range (oneHotCode n)
  · rw [Finset.sum_eq_single τ]
    · by_cases hτ : τ ∈ Set.range (oneHotCode n)
      · simp [hτ]
      · rw [Finset.sum_eq_single σ (fun ρ _ hρ ↦ by simp [Ne.symm hρ])
          (fun hm ↦ absurd (Finset.mem_univ σ) hm)]
        simp [hσ, hτ, hoff_zero σ τ (by simp [hσ, hτ])]
    · intro ρ _ hρ; simp [hρ]
    · intro hm; exact absurd (Finset.mem_univ τ) hm
  · refine Finset.sum_eq_zero fun ρ _ ↦ ?_
    have hL : (∑ μ : QubitBasis n,
        (if σ = μ ∧ σ ∈ Set.range (oneHotCode n) then (1 : ℂ) else 0) *
          oneHotPenFreeH A μ ρ) = 0 := Finset.sum_eq_zero fun μ _ ↦ by simp [hσ]
    rw [hL, zero_mul]

/-- Exact subspace compression for `oneHotPenFreeH A` (`appendix.tex:804-827`):
`(oneHotIsometry n)ᴴ * oneHotPenFreeH A * oneHotIsometry n = A` for any Hermitian `A`. -/
theorem oneHotPenFreeH_compress_eq {n : ℕ} {A : TargetOp (Fin n)} (hA : A.IsHermitian) :
    (oneHotIsometry n)ᴴ * oneHotPenFreeH A * oneHotIsometry n = A := by
  ext l m
  rw [oneHotIsometry_def, basisLift_conjTranspose_mul_mul, oneHotPenFreeH_def, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp_rw [Matrix.sum_apply]
  have hoff : ∑ j : Fin n, ∑ k : Fin n,
      (if j < k then
        ((A j k).re : ℂ) • (pauliXAt k * pauliXAt j + pauliYAt k * pauliYAt j) +
          ((A j k).im : ℂ) • (pauliXAt k * pauliYAt j - pauliYAt k * pauliXAt j)
      else (0 : QubitOp n)) (oneHotCode n l) (oneHotCode n m) =
      if l = m then 0 else 2 * A l m := by
    refine offdiag_double_sum_eval _ ((2 : ℂ) • A) fun j k ↦ ?_
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceIte, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        pauliXAt_mul_pauliXAt_apply, pauliYAt_mul_pauliYAt_apply,
        pauliXAt_mul_pauliYAt_apply, pauliYAt_mul_pauliXAt_apply,
        oneHot_pair_match hjk, smul_eq_mul]
      by_cases hcond : (j = l ∧ k = m) ∨ (j = m ∧ k = l)
      · have hcond' : (l = j ∧ m = k) ∨ (l = k ∧ m = j) := by tauto
        simp only [hcond, hcond', Fin.lt_def.mp hjk, true_and, ↓reduceIte]
        rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hmk : oneHotCode n k k = 1 := by simp [oneHotCode_apply]
          have hmkj : ((oneHotCode n k + Pi.single j (1 : ZMod 2) : QubitBasis n) k) = 1 := by
            simp only [Pi.add_apply, hmk, Pi.single_apply, (Fin.ne_of_lt hjk).symm, ↓reduceIte,
              add_zero]
          simp only [hmkj, oneHotCode_apply, Fin.ne_of_lt hjk, ↓reduceIte, ZMod.val_zero,
            pow_zero, show (1 : ZMod 2).val = 1 by rfl, pow_one, mul_neg, mul_one,
            sub_neg_eq_add]
          rw [← Complex.re_add_im (A j k)]; apply Complex.ext <;> simp <;> ring
        · have hlj : oneHotCode n j j = 1 := by simp [oneHotCode_apply]
          have hljk : ((oneHotCode n j + Pi.single j (1 : ZMod 2) : QubitBasis n) k) = 0 := by
            simp only [Pi.add_apply, Pi.single_apply, (Fin.ne_of_lt hjk).symm, ↓reduceIte,
              oneHotCode_apply, add_zero]
          simp only [hlj, hljk, ZMod.val_zero, pow_zero, show (1 : ZMod 2).val = 1 by rfl, pow_one,
            mul_neg, mul_one]
          have hconj := congr_fun₂ hA.eq k j
          rw [Matrix.conjTranspose_apply, Complex.star_def] at hconj
          rw [← hconj, show starRingEnd ℂ (A j k) = ((A j k).re : ℂ) - ((A j k).im : ℂ) * Complex.I
            from by apply Complex.ext <;> simp]
          ring
      · have hcond' : ¬ ((l = j ∧ m = k) ∨ (l = k ∧ m = j)) := by tauto
        simp [hcond, hcond']
    · simp [hjk]
  rw [oneHot_diag_eval hA l m, hoff]
  by_cases hlm : l = m
  · subst hlm; simp
  · simp [hlm]

/-- `oneHotPenFreeH A` is an exact `(n, 0, 0)`-Hamiltonian embedding of any Hermitian `A`
via `oneHotIsometry n` and `U = 1` (`appendix.tex:804-811`). -/
theorem oneHotPenFreeH_isEmbeddingWith {n : ℕ} {A : TargetOp (Fin n)} (hA : A.IsHermitian) :
    IsEmbeddingWith n 0 0 (oneHotPenFreeH A) A (oneHotIsometry n) 1 :=
  isEmbeddingWith_exact (isIsometry_oneHotIsometry n) (isBlockDiag_oneHotPenFreeH A)
    (oneHotPenFreeH_compress_eq hA)

/-- Existential form of `oneHotPenFreeH_isEmbeddingWith`. -/
theorem oneHotPenFreeH_isEmbedding {n : ℕ} {A : TargetOp (Fin n)} (hA : A.IsHermitian) :
    IsEmbedding n 0 0 (oneHotPenFreeH A) A :=
  (oneHotPenFreeH_isEmbeddingWith hA).toIsEmbedding

end

end Papers.arxiv_2401_08550
