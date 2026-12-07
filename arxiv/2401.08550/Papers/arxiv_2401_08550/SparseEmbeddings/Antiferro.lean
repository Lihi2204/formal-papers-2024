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

public import Papers.arxiv_2401_08550.SparseEmbeddings.Band

import PaperLib.InformationTheory.QuantumCode.PauliStabilizer

/-!
# Antiferromagnetic Embedding for Hermitian Band Matrices

Formalizes the antiferromagnetic computational-basis encoding (`tab:antiferro_code`), penalty
Hamiltonian `antiferroHpen` (with `n = 4` spectrum and uniform spectral gap `4` for all `n ≥ 3`),
and embedding operator `antiferroQ` (`Vᴴ * antiferroQ A * V = A`) with Pauli-locality bounds
(`append:antiferro`).

## Main declarations

- `Papers.«arxiv-2401.08550».antiferroCode`, `antiferroIsometry`, `isIsometry_antiferroIsometry`,
  `antiferro_table_n8`.
- `Papers.«arxiv-2401.08550».antiferroHpen`, `antiferro_four_spectrum`,
  `antiferroHpen_ground_energy`, `antiferroIsometry_conjTranspose_mul_antiferroHpen`,
  `antiferroHpen_gap_four`.
- `Papers.«arxiv-2401.08550».antiferroGamma`, `antiferroQ`, `isHermitian_antiferroQ`,
  `antiferroQ_compress_eq`, `hasMaxPauliWeight_antiferroQ_of_bound`.

## Source correspondence

Corresponds to `arXiv:2401.08550v2`:
- `appendix.tex:405-494` (`\label{append:antiferro}`, `\label{tab:antiferro_code}`,
  `\label{eqn:pen_antiferro}`): antiferromagnetic code, `n = 4` spectrum, and Antiferromagnetic
  embedding proposition.

## Formalization notes

In `appendix.tex:453-454, 460-464`, the paper states `⟨a_j | X_{k-1} ⋯ X_{j+1} Y_j | a_k⟩ = -i`
for all `1 ≤ j < k ≤ n` and defines `γ = ∑_{j=1}^n (-1)^{j+1} α_j`. However, for 0-based odd `j`
(e.g., `j = 1, k = 2`, i.e., 1-based `a_2, a_3`), bit `j` of `a_k` is `0` rather than `1`, so
`⟨a_j | X_{k-1} ⋯ X_{j+1} Y_j | a_k⟩ = +i` and `Q_A` requires `-(-1)^j β_{j,k} Y_j` (in 0-based
indexing). Moreover, for even `n`, the `n`-th term `(-1)^{n+1} α_n` in `γ` is spurious because the
`n - 1` number operators only sum differences up to `n - 1`; the exact constant offset is
`antiferroGamma A = ∑_{j=0}^{n - 1 - (1 - n % 2)} (-1)^j α_j`. Also `appendix.tex:493` prints
`\Hpen_{\mathrm{unary}}` for `\Hpen_{\mathrm{antiferro}}`.
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator

noncomputable section

/-! ### 1. Antiferromagnetic codewords and gauge relation to unary -/

/-- `(n - 1)`-bit antiferromagnetic gauge mask: `1` at odd 0-based qubit positions. -/
def antiferroMask (n : ℕ) : QubitBasis (n - 1) :=
  fun i ↦ if i.1 % 2 = 1 then 1 else 0

@[simp, grind =] theorem antiferroMask_apply (n : ℕ) (i : Fin (n - 1)) :
    antiferroMask n i = if i.1 % 2 = 1 then 1 else 0 := by
  unfold antiferroMask; rfl

/-- `(n - 1)`-bit antiferromagnetic codeword for `j : Fin n` (`tab:antiferro_code`,
`appendix.tex:407-412`): `a_0` alternates `0, 1, 0, ...` from bit `0` (little-endian), and `a_j`
flips bits `0 .. j-1`. -/
def antiferroCode (n : ℕ) (j : Fin n) : QubitBasis (n - 1) :=
  fun i ↦ if i.1 < j.1 then (if i.1 % 2 = 0 then 1 else 0) else (if i.1 % 2 = 1 then 1 else 0)

theorem antiferroCode_def (n : ℕ) (j : Fin n) :
    antiferroCode n j = fun i ↦
      if i.1 < j.1 then (if i.1 % 2 = 0 then 1 else 0) else (if i.1 % 2 = 1 then 1 else 0) := by
  unfold antiferroCode; rfl

@[simp, grind =] theorem antiferroCode_apply (n : ℕ) (j : Fin n) (i : Fin (n - 1)) :
    antiferroCode n j i =
      if i.1 < j.1 then (if i.1 % 2 = 0 then 1 else 0) else (if i.1 % 2 = 1 then 1 else 0) := by
  unfold antiferroCode; rfl

/-- Gauge relation: `antiferroCode n j = unaryCode n j + antiferroMask n`. -/
theorem antiferroCode_eq_unaryCode_add_mask (n : ℕ) (j : Fin n) :
    antiferroCode n j = unaryCode n j + antiferroMask n := by
  ext i
  simp only [antiferroCode_apply, Pi.add_apply, unaryCode_apply, antiferroMask_apply]
  rcases Nat.mod_two_eq_zero_or_one i.1 with h | h <;> by_cases hij : i.1 < j.1 <;>
    simp only [h, hij, ↓reduceIte] <;> decide

private lemma antiferroMask_add_self (n : ℕ) :
    antiferroMask n + antiferroMask n = 0 := by
  ext i; simp only [Pi.add_apply, Pi.zero_apply, antiferroMask_apply]
  split_ifs <;> decide

/-- Distinct indices `j ≠ k` have distinct antiferromagnetic codewords. -/
theorem antiferroCode_injective (n : ℕ) : Function.Injective (antiferroCode n) := by
  intro j k hjk
  apply unaryCode_injective n
  have h1 := congrArg (· + antiferroMask n) hjk
  rw [antiferroCode_eq_unaryCode_add_mask, antiferroCode_eq_unaryCode_add_mask,
    add_assoc, add_assoc, antiferroMask_add_self, add_zero, add_zero] at h1
  exact h1

/-- Column isometry lifting the `n` antiferromagnetic codewords into `ℂ^(2^(n-1))`. -/
def antiferroIsometry (n : ℕ) : Matrix (QubitBasis (n - 1)) (Fin n) ℂ :=
  basisLift (antiferroCode n)

theorem antiferroIsometry_def (n : ℕ) :
    antiferroIsometry n = basisLift (antiferroCode n) := by
  unfold antiferroIsometry; rfl

/-- `antiferroIsometry n` is an isometric embedding (`Vᴴ * V = 1`). -/
theorem isIsometry_antiferroIsometry (n : ℕ) : IsIsometry (antiferroIsometry n) :=
  isIsometry_basisLift (antiferroCode_injective n)

/-- Verification of `tab:antiferro_code` (`appendix.tex:416-432`) for `n = 8`. -/
theorem antiferro_table_n8 :
    antiferroCode 8 0 = codeBits 7 0b0101010 ∧
    antiferroCode 8 1 = codeBits 7 0b0101011 ∧
    antiferroCode 8 2 = codeBits 7 0b0101001 ∧
    antiferroCode 8 3 = codeBits 7 0b0101101 ∧
    antiferroCode 8 4 = codeBits 7 0b0100101 ∧
    antiferroCode 8 5 = codeBits 7 0b0110101 ∧
    antiferroCode 8 6 = codeBits 7 0b0010101 ∧
    antiferroCode 8 7 = codeBits 7 0b1010101 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;>
    simp only [antiferroCode_apply, codeBits_apply] <;> fin_cases i <;> decide

/-! ### 2. Antiferromagnetic Penalty Hamiltonian and Spectral Gap (`append:antiferro`) -/

/-- Penalty Hamiltonian `Hpen_antiferro = ∑_{j=1}^{n-2} Z_{j+1} Z_j + Z_1 + (-1)^{n-1} Z_{n-1}`
(`eqn:pen_antiferro`, `appendix.tex:437`) on `n - 1` qubits (zero when `n < 2`). -/
def antiferroHpen (n : ℕ) : QubitOp (n - 1) :=
  if h : 2 ≤ n then
    (∑ j : Fin (n - 2),
      pauliZAt ⟨j.1 + 1, by omega⟩ * pauliZAt ⟨j.1, by omega⟩) +
      pauliZAt ⟨0, by omega⟩ + (((-1 : ℝ) ^ (n - 1) : ℝ) : ℂ) • pauliZAt ⟨n - 2, by omega⟩
  else 0

theorem antiferroHpen_def (n : ℕ) :
    antiferroHpen n = if h : 2 ≤ n then
      (∑ j : Fin (n - 2),
        pauliZAt ⟨j.1 + 1, by omega⟩ * pauliZAt ⟨j.1, by omega⟩) +
        pauliZAt ⟨0, by omega⟩ + (((-1 : ℝ) ^ (n - 1) : ℝ) : ℂ) • pauliZAt ⟨n - 2, by omega⟩
    else 0 := by
  unfold antiferroHpen; rfl

/-- `antiferroHpen n` is Hermitian. -/
theorem isHermitian_antiferroHpen (n : ℕ) : (antiferroHpen n).IsHermitian := by
  rw [antiferroHpen_def]
  split_ifs with h
  · refine Matrix.IsHermitian.add (Matrix.IsHermitian.add ?_ (isHermitian_pauliZAt _)) ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (isHermitian_pauliZAt_mul _ _).eq
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (isHermitian_pauliZAt _).eq]
  · exact Matrix.isHermitian_zero

/-- `antiferroHpen n` is 2-local (`HasMaxPauliWeight 2`). -/
theorem hasMaxPauliWeight_antiferroHpen (n : ℕ) : HasMaxPauliWeight 2 (antiferroHpen n) := by
  rw [antiferroHpen_def]
  split_ifs with h
  · exact hasMaxPauliWeight_add (hasMaxPauliWeight_add
      (hasMaxPauliWeight_sum _ _ fun j _ ↦ hasMaxPauliWeight_pauliZAt_mul _ _)
      (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_pauliZAt _)))
      (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_pauliZAt _)))
  · exact hasMaxPauliWeight_zero 2

private lemma neg_one_pow_add_mask {n : ℕ} (σ : QubitBasis (n - 1)) (i : Fin (n - 1)) :
    (-1 : ℂ) ^ ((σ + antiferroMask n) i).val =
      (if i.1 % 2 = 1 then (-1 : ℂ) else 1) * (-1 : ℂ) ^ (σ i).val := by
  simp only [Pi.add_apply, antiferroMask_apply]
  rcases Nat.mod_two_eq_zero_or_one i.1 with h0 | h1
  · simp [h0]
  · simp only [h1, ↓reduceIte]
    have h0v : (0 : ZMod 2).val = 0 := rfl
    have h1v : (1 : ZMod 2).val = 1 := rfl
    have h2v : (1 + 1 : ZMod 2) = 0 := by decide
    have hx : σ i = 0 ∨ σ i = 1 := match σ i with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
    rcases hx with hx | hx <;> simp [hx, h0v, h1v, h2v]

/-- Gauge equivalence of penalty operators:
`antiferroHpen n σ τ = unaryHpen n (σ + antiferroMask n) (τ + antiferroMask n)`. -/
theorem antiferroHpen_apply_shift (n : ℕ) (σ τ : QubitBasis (n - 1)) :
    antiferroHpen n σ τ = unaryHpen n (σ + antiferroMask n) (τ + antiferroMask n) := by
  by_cases hn : 2 ≤ n
  · rw [antiferroHpen_def, unaryHpen_apply hn]
    simp only [hn, ↓reduceDIte, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      pauliZAt_mul_pauliZAt_apply, pauliZAt_apply]
    have heq_iff : (σ = τ) ↔ (σ + antiferroMask n = τ + antiferroMask n) :=
      ⟨fun h ↦ by subst h; rfl, fun h ↦ by
        have h1 := congrArg (· + antiferroMask n) h
        rwa [add_assoc, add_assoc, antiferroMask_add_self, add_zero, add_zero] at h1⟩
    by_cases hst : σ = τ
    · subst hst
      simp only [↓reduceIte, neg_one_pow_add_mask]
      have hbond : ∀ j : Fin (n - 2),
          -((if (j.1 + 1) % 2 = 1 then (-1 : ℂ) else 1) *
            (-1 : ℂ) ^ (σ ⟨j.1 + 1, by omega⟩).val *
            ((if j.1 % 2 = 1 then (-1 : ℂ) else 1) * (-1 : ℂ) ^ (σ ⟨j.1, by omega⟩).val)) =
          (-1 : ℂ) ^ (σ ⟨j.1 + 1, by omega⟩).val * (-1 : ℂ) ^ (σ ⟨j.1, by omega⟩).val := by
        intro j
        rcases Nat.mod_two_eq_zero_or_one j.1 with h0 | h1
        · simp [h0, show (j.1 + 1) % 2 = 1 by omega]
        · simp [h1, show (j.1 + 1) % 2 = 0 by omega]
      have h0b : (0 : ℕ) % 2 = 0 := rfl
      have hn2 : -((if (n - 2) % 2 = 1 then (-1 : ℂ) else 1) *
          (-1 : ℂ) ^ (σ ⟨n - 2, by omega⟩).val) =
          (((-1 : ℝ) ^ (n - 1) : ℝ) : ℂ) * (-1 : ℂ) ^ (σ ⟨n - 2, by omega⟩).val := by
        rcases Nat.mod_two_eq_zero_or_one (n - 2) with h0 | h1
        · have hodd : Odd (n - 1) := ⟨(n - 2) / 2, by omega⟩
          rw [hodd.neg_one_pow]; simp [h0]
        · have heven : Even (n - 1) := ⟨(n - 1) / 2, by omega⟩
          rw [heven.neg_one_pow]; simp [h1]
      rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl fun j _ ↦ hbond j, sub_eq_add_neg, hn2]
      simp only [h0b]; norm_num
    · have hst' : σ + antiferroMask n ≠ τ + antiferroMask n := mt heq_iff.mpr hst
      simp [hst, hst']
  · rw [antiferroHpen_def, unaryHpen_def]
    simp [hn]

/-- Exact eigenspace spectrum of `antiferroHpen 4` (`appendix.tex:441-446`): `-2` on the 4
codewords and `+2` on the 4 non-codewords. -/
theorem antiferro_four_spectrum :
    (∀ σ ∈ ({codeBits 3 0b001, codeBits 3 0b010, codeBits 3 0b011, codeBits 3 0b101} :
        Finset (QubitBasis 3)), antiferroHpen 4 σ σ = (-2 : ℂ)) ∧
    (∀ σ ∈ ({codeBits 3 0b000, codeBits 3 0b100, codeBits 3 0b110, codeBits 3 0b111} :
        Finset (QubitBasis 3)), antiferroHpen 4 σ σ = (2 : ℂ)) := by
  have hshift : ∀ w : ℕ, codeBits 3 w + antiferroMask 4 = codeBits 3 (w ^^^ 2) := fun w ↦ by
    ext i; simp only [Pi.add_apply, codeBits_apply, antiferroMask_apply, Nat.testBit_xor]
    fin_cases i
    · cases Nat.testBit w 0 <;> decide
    · cases Nat.testBit w 1 <;> decide
    · cases Nat.testBit w 2 <;> decide
  constructor <;> intro σ hσ <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hσ <;>
    rcases hσ with rfl | rfl | rfl | rfl <;> rw [antiferroHpen_apply_shift, hshift]
  · exact unaryHpen_four_spectrum.1 _ (by simp [show 0b001 ^^^ 2 = 0b011 by decide])
  · exact unaryHpen_four_spectrum.1 _ (by simp [show 0b010 ^^^ 2 = 0b000 by decide])
  · exact unaryHpen_four_spectrum.1 _ (by simp [show 0b011 ^^^ 2 = 0b001 by decide])
  · exact unaryHpen_four_spectrum.1 _ (by simp [show 0b101 ^^^ 2 = 0b111 by decide])
  · exact unaryHpen_four_spectrum.2 _ (by simp [show 0b000 ^^^ 2 = 0b010 by decide])
  · exact unaryHpen_four_spectrum.2 _ (by simp [show 0b100 ^^^ 2 = 0b110 by decide])
  · exact unaryHpen_four_spectrum.2 _ (by simp [show 0b110 ^^^ 2 = 0b100 by decide])
  · exact unaryHpen_four_spectrum.2 _ (by simp [show 0b111 ^^^ 2 = 0b101 by decide])

/-- Every antiferromagnetic codeword has `antiferroHpen n` eigenvalue `-(n - 2 : ℝ)` (`n ≥ 2`). -/
theorem antiferroHpen_ground_energy {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    antiferroHpen n (antiferroCode n j) (antiferroCode n j) = ((-(n - 2 : ℝ) : ℝ) : ℂ) := by
  rw [antiferroHpen_apply_shift, antiferroCode_eq_unaryCode_add_mask, add_assoc,
    antiferroMask_add_self, add_zero]
  exact unaryHpen_ground_energy hn j

/-- `Vᴴ * antiferroHpen n * V = -(n - 2) • 1` on the antiferromagnetic subspace (`n ≥ 2`). -/
theorem antiferroIsometry_conjTranspose_mul_antiferroHpen {n : ℕ} (hn : 2 ≤ n) :
    (antiferroIsometry n)ᴴ * antiferroHpen n * antiferroIsometry n =
      ((-(n - 2 : ℝ) : ℝ) : ℂ) • 1 := by
  ext j k
  rw [antiferroIsometry_def, basisLift_conjTranspose_mul_mul, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, antiferroHpen_apply_shift, antiferroCode_eq_unaryCode_add_mask,
    antiferroCode_eq_unaryCode_add_mask, add_assoc, add_assoc, antiferroMask_add_self,
    add_zero, add_zero]
  have h := congr_fun₂ (unaryIsometry_conjTranspose_mul_unaryHpen hn) j k
  simpa [unaryIsometry_def, basisLift_conjTranspose_mul_mul, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] using h

/-- Non-codewords have `antiferroHpen n` energy at least `-(n - 2 : ℝ) + 4` (`n ≥ 2`). -/
theorem antiferroHpen_excited_energy_ge {n : ℕ} (hn : 2 ≤ n) {σ : QubitBasis (n - 1)}
    (hσ : σ ∉ Set.range (antiferroCode n)) :
    -(n - 2 : ℝ) + 4 ≤ (antiferroHpen n σ σ).re ∧ (antiferroHpen n σ σ).im = 0 := by
  rw [antiferroHpen_apply_shift]
  refine unaryHpen_excited_energy_ge hn ?_
  rintro ⟨j, hj⟩
  apply hσ
  refine ⟨j, ?_⟩
  rw [antiferroCode_eq_unaryCode_add_mask, hj, add_assoc, antiferroMask_add_self, add_zero]

/-- Ground-eigenspace characterization and exact spectral gap `4` of `antiferroHpen n` (`n ≥ 3`).
-/
theorem antiferroHpen_gap_four {n : ℕ} (hn : 3 ≤ n) :
    (∀ j : Fin n, antiferroHpen n (antiferroCode n j) (antiferroCode n j) =
      ((-(n - 2 : ℝ) : ℝ) : ℂ)) ∧
    (∀ σ : QubitBasis (n - 1), σ ∉ Set.range (antiferroCode n) →
      -(n - 2 : ℝ) + 4 ≤ (antiferroHpen n σ σ).re ∧ (antiferroHpen n σ σ).im = 0) ∧
    (∃ σ : QubitBasis (n - 1), σ ∉ Set.range (antiferroCode n) ∧
      antiferroHpen n σ σ = ((-(n - 2 : ℝ) + 4 : ℝ) : ℂ)) := by
  obtain ⟨h0, hexc, τ₀, hτnot, hτval⟩ := unaryHpen_gap_four hn
  refine ⟨fun j ↦ antiferroHpen_ground_energy (by omega) j,
    fun σ hσ ↦ antiferroHpen_excited_energy_ge (by omega) hσ,
    τ₀ + antiferroMask n, ?_, ?_⟩
  · rintro ⟨j, hj⟩
    apply hτnot
    refine ⟨j, ?_⟩
    have h1 := congrArg (· + antiferroMask n) hj
    rw [antiferroCode_eq_unaryCode_add_mask, add_assoc, add_assoc, antiferroMask_add_self,
      add_zero, add_zero] at h1
    exact h1
  · rw [antiferroHpen_apply_shift, add_assoc, antiferroMask_add_self, add_zero, hτval]

/-! ### 3. Antiferromagnetic Embedding Operator (`append:antiferro`) -/

/-- Repaired scalar offset `γ` for the antiferromagnetic diagonal sum (`appendix.tex:464`):
sums `(-1)^j α_j` over `0 ≤ j < n - (1 - n % 2)` (stopping at `n - 2` when `n` is even). -/
def antiferroGamma {n : ℕ} (A : TargetOp (Fin n)) : ℝ :=
  if 1 ≤ n then
    ∑ j : Fin n, if j.1 < n - (1 - n % 2) then (-1 : ℝ) ^ j.1 * (A j j).re else 0
  else 0

theorem antiferroGamma_def {n : ℕ} (A : TargetOp (Fin n)) :
    antiferroGamma A = if 1 ≤ n then
      ∑ j : Fin n, if j.1 < n - (1 - n % 2) then (-1 : ℝ) ^ j.1 * (A j j).re else 0
    else 0 := by
  unfold antiferroGamma; rfl

/-- Telescoping expression for `antiferroGamma A`: equals `α_0 + ∑_{j odd < n-1} (α_{j+1} - α_j)`.
-/
theorem antiferroGamma_eq_odd_diff {n : ℕ} (hn : 1 ≤ n) (A : TargetOp (Fin n)) :
    antiferroGamma A = (A ⟨0, hn⟩ ⟨0, hn⟩).re +
      ∑ j : Fin (n - 1),
        if j.1 % 2 = 1 then
          (A ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).re - (A ⟨j.1, by omega⟩ ⟨j.1, by omega⟩).re
        else 0 := by
  rw [antiferroGamma_def]
  simp only [hn, ↓reduceIte]
  let f : ℕ → ℝ := fun k ↦ if hk : k < n then (A ⟨k, hk⟩ ⟨k, hk⟩).re else 0
  have hf_eq : ∀ k (hk : k < n), (A ⟨k, hk⟩ ⟨k, hk⟩).re = f k := fun k hk ↦ by simp [f, hk]
  let m : ℕ := (n - 1) / 2
  have hm_bound : 2 * m + 1 = n - (1 - n % 2) := by omega
  have hLHS : (∑ j : Fin n, if j.1 < n - (1 - n % 2) then (-1 : ℝ) ^ j.1 * (A j j).re else 0) =
      ∑ j ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ j * f j := by
    have hcongr : (∑ j : Fin n, if j.1 < n - (1 - n % 2) then (-1 : ℝ) ^ j.1 * (A j j).re else 0) =
        ∑ j : Fin n, if j.1 < n - (1 - n % 2) then (-1 : ℝ) ^ j.1 * f j.1 else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hf_eq j.1 j.2]
    rw [hcongr, Fin.sum_univ_eq_sum_range (fun j ↦
        if j < n - (1 - n % 2) then (-1 : ℝ) ^ j * f j else 0) n,
      ← Finset.sum_subset (Finset.range_mono (by omega : 2 * m + 1 ≤ n))
        (fun j _ hj ↦ by
          simp only [Finset.mem_range, not_lt] at hj
          simp [show ¬ j < n - (1 - n % 2) by omega])]
    exact Finset.sum_congr rfl fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      simp [show j < n - (1 - n % 2) by omega]
  have hRHS : f 0 + ∑ j : Fin (n - 1), (if j.1 % 2 = 1 then f (j.1 + 1) - f j.1 else 0) =
      ∑ j ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ j * f j := by
    clear hLHS
    have hsplit : ∑ j : Fin (n - 1), (if j.1 % 2 = 1 then f (j.1 + 1) - f j.1 else 0) =
        ∑ k ∈ Finset.range m, (f (2 * k + 2) - f (2 * k + 1)) := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j % 2 = 1 then f (j + 1) - f j else 0) (n - 1)]
      have hid : ∀ K, 2 * K ≤ n - 1 →
          ∑ j ∈ Finset.range (2 * K), (if j % 2 = 1 then f (j + 1) - f j else 0) =
          ∑ k ∈ Finset.range K, (f (2 * k + 2) - f (2 * k + 1)) := fun K _ ↦ by
        induction K with
        | zero => simp
        | succ K ih =>
          rw [show 2 * (K + 1) = 2 * K + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ]
          simp [show (2 * K) % 2 = 0 by omega, show (2 * K + 1) % 2 = 1 by omega]
      rcases Nat.mod_two_eq_zero_or_one (n - 1) with he | ho
      · rw [show n - 1 = 2 * m by omega]; exact hid m (by omega)
      · rw [show n - 1 = 2 * m + 1 by omega, Finset.sum_range_succ, hid m (by omega)]
        simp [show (2 * m) % 2 = 0 by omega]
    rw [hsplit]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      conv_rhs =>
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
      simp [pow_add, pow_mul]; ring
  rw [hLHS, ← hRHS]
  have h0n : 0 < n := by omega
  have hf0 : f 0 = (A ⟨0, hn⟩ ⟨0, hn⟩).re := by simp [f, h0n]
  rw [hf0]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjp : j.1 % 2 = 1
  · simp [hjp, f, show j.1 + 1 < n by omega, show j.1 < n by omega]
  · simp [hjp]

/-- Antiferromagnetic embedding target operator `Q_A` (`appendix.tex:460`, with repaired
`antiferroGamma` and repaired `(-1)^j.1` alternating `Y_j` signs) on `n - 1` qubits. -/
def antiferroQ {n : ℕ} (A : TargetOp (Fin n)) : QubitOp (n - 1) :=
  if h : 1 ≤ n then
    (antiferroGamma A : ℂ) • (1 : QubitOp (n - 1)) +
      (∑ j : Fin (n - 1),
        ((-1 : ℝ) ^ j.1 *
          ((A ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).re -
            (A ⟨j.1, by omega⟩ ⟨j.1, by omega⟩).re) : ℂ) • numberOpAt j) +
      ∑ j : Fin n, ∑ k : Fin n, if hjk : j.1 < k.1 then
        pauliXRange (q := n - 1) (j.1 + 1) k.1 *
          (((A j k).re : ℂ) • pauliXAt ⟨j.1, by omega⟩ -
            ((-1 : ℝ) ^ j.1 * (A j k).im : ℂ) • pauliYAt ⟨j.1, by omega⟩)
      else 0
  else 0

theorem antiferroQ_def {n : ℕ} (A : TargetOp (Fin n)) :
    antiferroQ A = if h : 1 ≤ n then
      (antiferroGamma A : ℂ) • (1 : QubitOp (n - 1)) +
        (∑ j : Fin (n - 1),
          ((-1 : ℝ) ^ j.1 *
            ((A ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).re -
              (A ⟨j.1, by omega⟩ ⟨j.1, by omega⟩).re) : ℂ) • numberOpAt j) +
        ∑ j : Fin n, ∑ k : Fin n, if hjk : j.1 < k.1 then
          pauliXRange (q := n - 1) (j.1 + 1) k.1 *
            (((A j k).re : ℂ) • pauliXAt ⟨j.1, by omega⟩ -
              ((-1 : ℝ) ^ j.1 * (A j k).im : ℂ) • pauliYAt ⟨j.1, by omega⟩)
        else 0
    else 0 := by
  unfold antiferroQ; rfl

/-- Gauge equivalence between `antiferroQ A` and `unaryQ A`:
`antiferroQ A σ τ = unaryQ A (σ + antiferroMask n) (τ + antiferroMask n)`. -/
theorem antiferroQ_apply_shift {n : ℕ} (A : TargetOp (Fin n)) (σ τ : QubitBasis (n - 1)) :
    antiferroQ A σ τ = unaryQ A (σ + antiferroMask n) (τ + antiferroMask n) := by
  by_cases hn : 1 ≤ n
  · rw [antiferroQ_def, unaryQ_def]
    simp only [hn, ↓reduceDIte, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have heq_iff : (σ = τ) ↔ (σ + antiferroMask n = τ + antiferroMask n) :=
      ⟨fun h ↦ by subst h; rfl, fun h ↦ by
        have h1 := congrArg (· + antiferroMask n) h
        rwa [add_assoc, add_assoc, antiferroMask_add_self, add_zero, add_zero] at h1⟩
    have hdiag : (antiferroGamma A : ℂ) * (1 : QubitOp (n - 1)) σ τ +
        ∑ j : Fin (n - 1),
          ((-1 : ℝ) ^ j.1 *
            ((A ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).re -
              (A ⟨j.1, by omega⟩ ⟨j.1, by omega⟩).re) : ℂ) * numberOpAt j σ τ =
        ((A ⟨0, hn⟩ ⟨0, hn⟩).re : ℂ) *
          (1 : QubitOp (n - 1)) (σ + antiferroMask n) (τ + antiferroMask n) +
        ∑ j : Fin (n - 1),
          ((((A ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).re -
            (A ⟨j.1, by omega⟩ ⟨j.1, by omega⟩).re : ℝ) : ℂ) *
            numberOpAt j (σ + antiferroMask n) (τ + antiferroMask n)) := by
      by_cases hst : σ = τ
      · subst hst
        simp only [Matrix.one_apply_eq, mul_one, antiferroGamma_eq_odd_diff hn, Complex.ofReal_add,
          Complex.ofReal_sum]
        have hterm : ∀ j : Fin (n - 1),
            ((if j.1 % 2 = 1 then
              (A ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).re -
                (A ⟨j.1, by omega⟩ ⟨j.1, by omega⟩).re
            else 0 : ℝ) : ℂ) +
            (-1 : ℂ) ^ j.1 *
              (((A ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).re -
                (A ⟨j.1, by omega⟩ ⟨j.1, by omega⟩).re : ℝ) : ℂ) *
              numberOpAt j σ σ =
            (((A ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).re -
              (A ⟨j.1, by omega⟩ ⟨j.1, by omega⟩).re : ℝ) : ℂ) *
              numberOpAt j (σ + antiferroMask n) (σ + antiferroMask n) := fun j ↦ by
          simp only [numberOpAt_apply, true_and, Pi.add_apply, antiferroMask_apply]
          rcases Nat.mod_two_eq_zero_or_one j.1 with h0 | h1
          · have hpow : (-1 : ℂ) ^ j.1 = 1 := by
              rw [show j.1 = 2 * (j.1 / 2) by omega, pow_mul]; norm_num
            simp [h0, hpow]
          · have hpow : (-1 : ℂ) ^ j.1 = -1 := by
              rw [show j.1 = 2 * (j.1 / 2) + 1 by omega, pow_add, pow_mul]; norm_num
            have h0v : (0 : ZMod 2) ≠ 1 := by decide
            have hx : σ j = 0 ∨ σ j = 1 :=
              match σ j with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
            rcases hx with hx0 | hx1
            · simp [h1, hpow, hx0]
            · simp [h1, hpow, hx1, show (1 + 1 : ZMod 2) = 0 by decide, h0v]
        rw [add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simpa [Complex.ofReal_sub] using hterm j
      · have hst' : σ + antiferroMask n ≠ τ + antiferroMask n := mt heq_iff.mpr hst
        simp [Matrix.one_apply_ne hst, Matrix.one_apply_ne hst', numberOpAt_apply, hst, hst']
    have hoff : ∀ j k : Fin n, (hjk : j.1 < k.1) →
        (pauliXRange (q := n - 1) (j.1 + 1) k.1 *
          (((A j k).re : ℂ) • pauliXAt ⟨j.1, by omega⟩ -
            ((-1 : ℝ) ^ j.1 * (A j k).im : ℂ) • pauliYAt ⟨j.1, by omega⟩) : QubitOp (n - 1)) σ τ =
        (pauliXRange (q := n - 1) (j.1 + 1) k.1 *
          (((A j k).re : ℂ) • pauliXAt ⟨j.1, by omega⟩ -
            ((A j k).im : ℂ) • pauliYAt ⟨j.1, by omega⟩) : QubitOp (n - 1))
          (σ + antiferroMask n) (τ + antiferroMask n) := fun j k hjk ↦ by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul,
        Matrix.mul_smul, pauliXRange_mul_pauliXAt_eq hjk (by omega),
        pauliXRange_mul_pauliYAt_eq hjk (by omega), Matrix.sub_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      let a : QubitBasis (n - 1) := fun p ↦ if j.1 ≤ p.1 ∧ p.1 < k.1 then 1 else 0
      let jidx : Fin (n - 1) := ⟨j.1, by omega⟩
      let b : QubitBasis (n - 1) := Pi.single jidx 1
      have hadd_eq : (σ = τ + a) ↔ (σ + antiferroMask n = τ + antiferroMask n + a) := by
        constructor
        · intro h; subst h; abel
        · intro h
          have h1 := congrArg (· + antiferroMask n) h
          have hL : ∀ x : QubitBasis (n - 1),
              x + antiferroMask n + antiferroMask n = x := fun x ↦ by
            rw [add_assoc, antiferroMask_add_self, add_zero]
          have hR : τ + antiferroMask n + a + antiferroMask n = τ + a := by
            rw [show τ + antiferroMask n + a + antiferroMask n =
              (τ + antiferroMask n + antiferroMask n) + a by abel, hL]
          rwa [hL, hR] at h1
      have hX1 : Matrix.pauliHermOp a 0 σ τ =
          Matrix.pauliHermOp a 0 (σ + antiferroMask n) (τ + antiferroMask n) := by
        simp [Matrix.pauliHermOp_eq_smul_pauliOp, Matrix.pauliOp_apply, hadd_eq]
      have hsumY : ∑ p : Fin (n - 1), (a p * b p).val = 1 := by
        rw [Finset.sum_eq_single jidx (fun _ _ hp ↦ by simp [b, Pi.single_eq_of_ne hp])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [a, b, jidx, hjk, show (1 : ZMod 2).val = 1 by rfl]
      have hY : ((-1 : ℂ) ^ j.1) * Matrix.pauliHermOp a b σ τ =
          Matrix.pauliHermOp a b (σ + antiferroMask n) (τ + antiferroMask n) := by
        simp only [Matrix.pauliHermOp_eq_smul_pauliOp, Matrix.smul_apply, Matrix.pauliOp_apply,
          hsumY, pow_one, smul_eq_mul, hadd_eq]
        split_ifs with h
        · rw [dotProduct, dotProduct,
            Finset.sum_eq_single jidx (fun _ _ hp ↦ by simp [b, Pi.single_eq_of_ne hp])
              (fun h ↦ absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single jidx (fun _ _ hp ↦ by simp [b, Pi.single_eq_of_ne hp])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp only [b, Pi.single_eq_same, one_mul, neg_one_pow_add_mask]
          rcases Nat.mod_two_eq_zero_or_one j.1 with h0 | h1
          · have hpow : (-1 : ℂ) ^ j.1 = 1 := by
              rw [show j.1 = 2 * (j.1 / 2) by omega, pow_mul]; norm_num
            simp [jidx, h0, hpow]
          · have hpow : (-1 : ℂ) ^ j.1 = -1 := by
              rw [show j.1 = 2 * (j.1 / 2) + 1 by omega, pow_add, pow_mul]; norm_num
            simp [jidx, h1, hpow]
        · simp
      rw [hX1, ← hY]; push_cast; ring
    have hoff_sum : ∑ j : Fin n, ∑ k : Fin n,
        (if hjk : j.1 < k.1 then
          pauliXRange (q := n - 1) (j.1 + 1) k.1 *
            (((A j k).re : ℂ) • pauliXAt ⟨j.1, by omega⟩ -
              ((-1 : ℝ) ^ j.1 * (A j k).im : ℂ) • pauliYAt ⟨j.1, by omega⟩)
        else (0 : QubitOp (n - 1))) σ τ =
        ∑ j : Fin n, ∑ k : Fin n,
          (if hjk : j.1 < k.1 then
            pauliXRange (q := n - 1) (j.1 + 1) k.1 *
              (((A j k).re : ℂ) • pauliXAt ⟨j.1, by omega⟩ -
                ((A j k).im : ℂ) • pauliYAt ⟨j.1, by omega⟩)
          else (0 : QubitOp (n - 1))) (σ + antiferroMask n) (τ + antiferroMask n) := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hjk
      · exact hoff j k hjk
      · simp
    rw [hdiag, hoff_sum]
  · rw [antiferroQ_def, unaryQ_def]; simp [hn]

/-- `antiferroQ A` is Hermitian for every `A`. -/
theorem isHermitian_antiferroQ {n : ℕ} (A : TargetOp (Fin n)) :
    (antiferroQ A).IsHermitian := by
  ext σ τ
  rw [Matrix.conjTranspose_apply, antiferroQ_apply_shift, antiferroQ_apply_shift]
  exact congr_fun₂ (isHermitian_unaryQ A).eq (σ + antiferroMask n) (τ + antiferroMask n)

/-- Exact subspace compression for antiferromagnetic embedding (`appendix.tex:457-494`):
`(antiferroIsometry n)ᴴ * antiferroQ A * antiferroIsometry n = A` for any Hermitian `A`. -/
theorem antiferroQ_compress_eq {n : ℕ} {A : TargetOp (Fin n)} (hA : A.IsHermitian) :
    (antiferroIsometry n)ᴴ * antiferroQ A * antiferroIsometry n = A := by
  ext l m
  rw [antiferroIsometry_def, basisLift_conjTranspose_mul_mul, antiferroQ_apply_shift,
    antiferroCode_eq_unaryCode_add_mask, antiferroCode_eq_unaryCode_add_mask,
    add_assoc, add_assoc, antiferroMask_add_self, add_zero, add_zero]
  have h := congr_fun₂ (unaryQ_compress_eq hA) l m
  simpa [unaryIsometry_def, basisLift_conjTranspose_mul_mul] using h

/-- Pauli-weight bound for `antiferroQ A`: if `A j k = 0` for `|j - k| > d`, then
`HasMaxPauliWeight (max d 1) (antiferroQ A)`. -/
theorem hasMaxPauliWeight_antiferroQ_of_bound {n d : ℕ} {A : TargetOp (Fin n)}
    (hA : ∀ j k : Fin n, d < Int.natAbs ((j : ℤ) - k) → A j k = 0) :
    HasMaxPauliWeight (max d 1) (antiferroQ A) := by
  rw [antiferroQ_def]
  split_ifs with hn
  · refine hasMaxPauliWeight_add (hasMaxPauliWeight_add
      (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_one _))
      (hasMaxPauliWeight_sum _ _ fun j _ ↦ ?_))
      (hasMaxPauliWeight_sum _ _ fun j _ ↦ hasMaxPauliWeight_sum _ _ fun k _ ↦ ?_)
    · rw [show ((-1 : ℝ) ^ j.1 * ((A ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).re -
          (A ⟨j.1, by omega⟩ ⟨j.1, by omega⟩).re) : ℂ) =
          (((-1 : ℝ) ^ j.1 * ((A ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩).re -
            (A ⟨j.1, by omega⟩ ⟨j.1, by omega⟩).re) : ℝ) : ℂ) by push_cast; rfl]
      exact hasMaxPauliWeight_smul _ (hasMaxPauliWeight_mono (by omega)
        (hasMaxPauliWeight_numberOpAt j))
    · split_ifs with hjk
      · by_cases hdist : k.1 - j.1 ≤ d
        · rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
            pauliXRange_mul_pauliXAt_eq hjk (by omega), pauliXRange_mul_pauliYAt_eq hjk (by omega),
            show ((-1 : ℝ) ^ j.1 * (A j k).im : ℂ) =
              (((-1 : ℝ) ^ j.1 * (A j k).im : ℝ) : ℂ) by push_cast; rfl]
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
