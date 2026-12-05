module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Goh, "The Overlap Gap Property limits
   limit swapping in the QAOA", arXiv:2404.06087, https://arxiv.org/abs/2404.06087, DOI:
   https://doi.org/10.2478/qic-2025-0018. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Measurement
public import Papers.arxiv_2404_06087.Defs
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Approximate Optimization Algorithm (QAOA)

Formalization of the Quantum Approximate Optimization Algorithm (QAOA) on `n` qubits
(`main.tex`, Section 2.4, lines 231–236), built on
`Cslib.Quantum.Qubits`, `Cslib.Quantum.measure`, and `TauCeti.pauli`.

## Main definitions

- `plusState`: uniform superposition `|+⟩^{⊗ n} = 2^{-n/2} ∑_z |z⟩`.
- `pauliXMatrix`, `singleQubitMixer`, `mixerUnitary`: Pauli-`X` mixer `e^{-i β ∑_j X_j}`.
- `phaseSeparator`: diagonal cost unitary `e^{-i γ C}`.
- `qaoaState`, `qaoaPMF`, `qaoaExpectation`: depth-`p` QAOA state `|γ, β⟩`, computational-basis
  measurement distribution, and objective expectation `⟨γ, β | C | γ, β⟩`.
- `qaoaMaxQXorsatAlg`: depth-`p` QAOA viewed as a randomized algorithm on signed `q`-uniform
  hypergraphs.

## Main results

- `norm_plusState`, `norm_qaoaState`: unit-norm preservation of QAOA states.
- `qaoaExpectation_eq_pmf_expect`, `qaoaExpectation_le_maxObjective`, `qaoaExpectation_zero`:
  measurement-expectation equivalence, optimality bound, and depth-`0` uniform average.
- `qaoaMaxQXorsatAlg_isIsoInvariant`: QAOA is invariant under all vertex permutations.
-/

public section

namespace Papers.arxiv_2404_06087

open Finset Complex Cslib.Quantum TauCeti
open scoped BigOperators ENNReal

/-! ### Initial state, Pauli-X mixer, and phase separator -/

/-- The `n`-qubit uniform superposition `|s⟩ = |+⟩^{⊗ n} = 2^{-n/2} ∑_z |z⟩`
(`main.tex:231`). -/
noncomputable def plusState (n : ℕ) : Qubits n :=
  WithLp.toLp 2 (fun _ : SpinString n ↦ (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ))

/-- Entry value of `plusState n`. -/
@[simp]
theorem plusState_apply (n : ℕ) (z : SpinString n) :
    (plusState n).ofLp z = (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) := by rfl

/-- `plusState n` is a unit vector in `Qubits n`. -/
theorem norm_plusState (n : ℕ) : ‖plusState n‖ = 1 := by
  have hsq : ‖plusState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hterm : ∀ z : SpinString n, ‖(plusState n).ofLp z‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
      intro z
      rw [plusState_apply, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hpos.le]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (plusState n)]

/-- Bit-flip involution on qubit `j`. -/
def flipBit {n : ℕ} (j : Fin n) (z : SpinString n) : SpinString n :=
  Function.update z j (!z j)

/-- Entry value of `flipBit j z`. -/
theorem flipBit_apply {n : ℕ} (j : Fin n) (z : SpinString n) (k : Fin n) :
    flipBit j z k = if k = j then !z j else z k := by
  by_cases h : k = j
  · subst h; simp [flipBit]
  · simp [flipBit, h]

/-- Applying `flipBit j` twice is the identity. -/
@[simp]
theorem flipBit_flipBit {n : ℕ} (j : Fin n) (z : SpinString n) :
    flipBit j (flipBit j z) = z := by
  ext k
  by_cases hkj : k = j
  · subst hkj; simp [flipBit]
  · simp [flipBit, hkj]

/-- Bit flips on distinct qubits commute. -/
theorem flipBit_comm {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (z : SpinString n) :
    flipBit j (flipBit k z) = flipBit k (flipBit j z) := by
  ext i
  by_cases hij : i = j
  · subst hij; simp [flipBit, hjk]
  · by_cases hik : i = k
    · subst hik; simp [flipBit, hij]
    · simp [flipBit, hij, hik]

/-- `flipBit j` as an equivalence on `SpinString n`. -/
def flipBitEquiv {n : ℕ} (j : Fin n) : SpinString n ≃ SpinString n where
  toFun := flipBit j
  invFun := flipBit j
  left_inv := flipBit_flipBit j
  right_inv := flipBit_flipBit j

/-- Action of `flipBitEquiv j`. -/
@[simp]
theorem flipBitEquiv_apply {n : ℕ} (j : Fin n) (z : SpinString n) :
    flipBitEquiv j z = flipBit j z := by rfl

/-- The single-qubit Pauli-`X` matrix via `TauCeti.pauli`. -/
def pauliXMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- `pauliXMatrix` squares to the identity. -/
theorem pauliXMatrix_sq : pauliXMatrix * pauliXMatrix = 1 := by
  rw [pauliXMatrix, TauCeti.pauli_mul_self]
  have hdot : (![(1 : ℝ), 0, 0] ⬝ᵥ ![1, 0, 0]) = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [hdot]
  simp

/-- Single-qubit mixer matrix `e^{-i β X} = cos β · I - i sin β · X`. -/
noncomputable def singleQubitMixerMat (β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos β : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (Complex.I * (Real.sin β : ℂ)) • pauliXMatrix

/-- `singleQubitMixerMat β` is unitary (`U† U = I`). -/
theorem singleQubitMixerMat_conjTranspose_mul_self (β : ℝ) :
    (singleQubitMixerMat β).conjTranspose * singleQubitMixerMat β = 1 := by
  have hXH : pauliXMatrix.conjTranspose = pauliXMatrix := TauCeti.isHermitian_pauli _
  have hcsC : (Real.cos β : ℂ) ^ 2 + (Real.sin β : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq β
  have h1 :
      (Real.cos β : ℂ) * (Real.cos β : ℂ) -
        (Complex.I * (Real.sin β : ℂ)) * (Complex.I * (Real.sin β : ℂ)) = 1 := by
    calc (Real.cos β : ℂ) * (Real.cos β : ℂ) -
            (Complex.I * (Real.sin β : ℂ)) * (Complex.I * (Real.sin β : ℂ))
        = (Real.cos β : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sin β : ℂ) ^ 2 := by ring
      _ = (Real.cos β : ℂ) ^ 2 + (Real.sin β : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      _ = 1 := hcsC
  have hct : (singleQubitMixerMat β).conjTranspose =
      (Real.cos β : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.I * (Real.sin β : ℂ)) • pauliXMatrix := by
    simp only [singleQubitMixerMat, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hXH, star_def, map_mul, Complex.conj_ofReal, Complex.conj_I,
      neg_mul, neg_smul, sub_neg_eq_add]
  rw [hct, singleQubitMixerMat, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, pauliXMatrix_sq,
    smul_smul, smul_smul, smul_smul, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (1 : Matrix (Fin 2) (Fin 2) ℂ) i j * h1

private lemma norm_sq_mixer_pair (β : ℝ) (a b : ℂ) :
    ‖(Real.cos β : ℂ) * a - Complex.I * (Real.sin β : ℂ) * b‖ ^ 2 +
      ‖(Real.cos β : ℂ) * b - Complex.I * (Real.sin β : ℂ) * a‖ ^ 2 =
    ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have hcs := Real.cos_sq_add_sin_sq β
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  nlinarith [sq_nonneg (Real.cos β), sq_nonneg (Real.sin β)]

/-- Linear map implementing the single-qubit mixer `e^{-i β X_j}` on `Qubits n`. -/
noncomputable def singleQubitMixerLinear {n : ℕ} (j : Fin n) (β : ℝ) :
    Qubits n →ₗ[ℂ] Qubits n where
  toFun ψ := WithLp.toLp 2 (fun z ↦
    (Real.cos β : ℂ) * ψ.ofLp z - Complex.I * (Real.sin β : ℂ) * ψ.ofLp (flipBit j z))
  map_add' ψ₁ ψ₂ := by ext z; simp only [WithLp.ofLp_add, Pi.add_apply]; ring
  map_smul' c ψ := by ext z; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    RingHom.id_apply]; ring

/-- The single-qubit mixer `e^{-i β X_j}` as a linear isometry on `Qubits n`. -/
noncomputable def singleQubitMixer {n : ℕ} (j : Fin n) (β : ℝ) :
    Qubits n →ₗᵢ[ℂ] Qubits n where
  toLinearMap := singleQubitMixerLinear j β
  norm_map' ψ := by
    have hsq : ‖singleQubitMixerLinear j β ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      have h2 : 2 * ‖singleQubitMixerLinear j β ψ‖ ^ 2 = 2 * ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, two_mul, two_mul]
        have hflip :
            ∑ z : SpinString n, ‖(singleQubitMixerLinear j β ψ).ofLp z‖ ^ 2 =
              ∑ z : SpinString n, ‖(singleQubitMixerLinear j β ψ).ofLp (flipBit j z)‖ ^ 2 :=
          Fintype.sum_equiv (flipBitEquiv j) _ _ (fun z ↦ by simp [flipBitEquiv])
        have hflip2 :
            ∑ z : SpinString n, ‖ψ.ofLp z‖ ^ 2 =
              ∑ z : SpinString n, ‖ψ.ofLp (flipBit j z)‖ ^ 2 :=
          Fintype.sum_equiv (flipBitEquiv j) _ _ (fun z ↦ by simp [flipBitEquiv])
        conv_lhs => rhs; rw [hflip]
        conv_rhs => rhs; rw [hflip2]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        change ‖(Real.cos β : ℂ) * ψ.ofLp z -
            Complex.I * (Real.sin β : ℂ) * ψ.ofLp (flipBit j z)‖ ^ 2 +
          ‖(Real.cos β : ℂ) * ψ.ofLp (flipBit j z) -
            Complex.I * (Real.sin β : ℂ) * ψ.ofLp (flipBit j (flipBit j z))‖ ^ 2 =
          ‖ψ.ofLp z‖ ^ 2 + ‖ψ.ofLp (flipBit j z)‖ ^ 2
        rw [flipBit_flipBit]
        exact norm_sq_mixer_pair β (ψ.ofLp z) (ψ.ofLp (flipBit j z))
      linarith
    nlinarith [norm_nonneg (singleQubitMixerLinear j β ψ), norm_nonneg ψ]

/-- Entry formula for `singleQubitMixer j β`. -/
theorem singleQubitMixer_apply {n : ℕ} (j : Fin n) (β : ℝ) (ψ : Qubits n) (z : SpinString n) :
    (singleQubitMixer j β ψ).ofLp z =
      (Real.cos β : ℂ) * ψ.ofLp z -
        Complex.I * (Real.sin β : ℂ) * ψ.ofLp (flipBit j z) := by rfl

/-- Single-qubit mixers on distinct qubits commute. -/
theorem singleQubitMixer_comm {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (β₁ β₂ : ℝ) (ψ : Qubits n) :
    singleQubitMixer j β₁ (singleQubitMixer k β₂ ψ) =
      singleQubitMixer k β₂ (singleQubitMixer j β₁ ψ) := by
  ext z
  simp only [singleQubitMixer_apply, flipBit_comm hjk]
  ring

/-- Additive composition law `e^{-i β₁ X_j} e^{-i β₂ X_j} = e^{-i (β₁ + β₂) X_j}`. -/
theorem singleQubitMixer_add {n : ℕ} (j : Fin n) (β₁ β₂ : ℝ) (ψ : Qubits n) :
    singleQubitMixer j β₁ (singleQubitMixer j β₂ ψ) = singleQubitMixer j (β₁ + β₂) ψ := by
  ext z
  simp only [singleQubitMixer_apply, flipBit_flipBit]
  have hcos : (Real.cos (β₁ + β₂) : ℂ) =
      (Real.cos β₁ : ℂ) * (Real.cos β₂ : ℂ) - (Real.sin β₁ : ℂ) * (Real.sin β₂ : ℂ) := by
    exact_mod_cast Real.cos_add β₁ β₂
  have hsin : (Real.sin (β₁ + β₂) : ℂ) =
      (Real.sin β₁ : ℂ) * (Real.cos β₂ : ℂ) + (Real.cos β₁ : ℂ) * (Real.sin β₂ : ℂ) := by
    exact_mod_cast Real.sin_add β₁ β₂
  rw [hcos, hsin]
  linear_combination (Real.sin β₁ : ℂ) * (Real.sin β₂ : ℂ) * ψ.ofLp z * Complex.I_sq

/-- `singleQubitMixer j 0` is the identity. -/
@[simp]
theorem singleQubitMixer_zero {n : ℕ} (j : Fin n) (ψ : Qubits n) :
    singleQubitMixer j 0 ψ = ψ := by
  ext z
  simp [singleQubitMixer_apply]

/-- `singleQubitMixer j (-β)` is the left inverse of `singleQubitMixer j β`. -/
@[simp]
theorem singleQubitMixer_neg_self {n : ℕ} (j : Fin n) (β : ℝ) (ψ : Qubits n) :
    singleQubitMixer j (-β) (singleQubitMixer j β ψ) = ψ := by
  rw [singleQubitMixer_add, neg_add_cancel, singleQubitMixer_zero]

/-- Apply single-qubit mixers over a list of qubits. -/
noncomputable def mixerList {n : ℕ} (l : List (Fin n)) (β : ℝ) : Qubits n →ₗᵢ[ℂ] Qubits n :=
  l.foldr (fun j acc ↦ (singleQubitMixer j β).comp acc) LinearIsometry.id

/-- Empty-list mixer is the identity. -/
@[simp]
theorem mixerList_nil {n : ℕ} (β : ℝ) (ψ : Qubits n) : mixerList [] β ψ = ψ := by rfl

/-- Step equation for `mixerList`. -/
@[simp]
theorem mixerList_cons {n : ℕ} (j : Fin n) (js : List (Fin n)) (β : ℝ) (ψ : Qubits n) :
    mixerList (j :: js) β ψ = singleQubitMixer j β (mixerList js β ψ) := by rfl

/-- The full `n`-qubit mixer unitary `e^{-i β B} = ∏_j e^{-i β X_j}` (`main.tex:233`). -/
noncomputable def mixerUnitary {n : ℕ} (β : ℝ) : Qubits n →ₗᵢ[ℂ] Qubits n :=
  mixerList (List.finRange n) β

/-- `mixerUnitary` equals `mixerList (List.finRange n)`. -/
theorem mixerUnitary_eq_mixerList {n : ℕ} (β : ℝ) :
    mixerUnitary (n := n) β = mixerList (List.finRange n) β := by rfl

/-- The diagonal phase-separator unitary `e^{-i γ C}` (`main.tex:233`). -/
noncomputable def phaseSeparator {n : ℕ} (C : SpinString n → ℝ) (γ : ℝ) :
    Qubits n →ₗᵢ[ℂ] Qubits n where
  toLinearMap :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun z ↦
        Complex.exp (-Complex.I * ((γ * C z : ℝ) : ℂ)) * ψ.ofLp z)
      map_add' := fun ψ₁ ψ₂ ↦ by ext z; simp [mul_add]
      map_smul' := fun c ψ ↦ by ext z; simp; ring }
  norm_map' ψ := by
    let φ : Qubits n := WithLp.toLp 2 (fun z ↦
      Complex.exp (-Complex.I * ((γ * C z : ℝ) : ℂ)) * ψ.ofLp z)
    have hsq : ‖φ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have harg : -Complex.I * ((γ * C z : ℝ) : ℂ) = ((-(γ * C z) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      change ‖Complex.exp (-Complex.I * ((γ * C z : ℝ) : ℂ)) * ψ.ofLp z‖ ^ 2 = ‖ψ.ofLp z‖ ^ 2
      rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg φ) (norm_nonneg ψ)).mp hsq

/-- Entry formula for `phaseSeparator C γ`. -/
theorem phaseSeparator_apply {n : ℕ} (C : SpinString n → ℝ) (γ : ℝ)
    (ψ : Qubits n) (z : SpinString n) :
    (phaseSeparator C γ ψ).ofLp z =
      Complex.exp (-Complex.I * ((γ * C z : ℝ) : ℂ)) * ψ.ofLp z := by rfl

/-! ### Depth-`p` QAOA state, measurement PMF, expectation, and symmetry -/

/-- Depth-`p` QAOA state `|γ, β⟩ = e^{-i β_p B} e^{-i γ_p C} ... e^{-i β_1 B} e^{-i γ_1 C} |s⟩`
(`main.tex:233-234`). -/
noncomputable def qaoaState {n : ℕ} :
    ∀ {p : ℕ}, (SpinString n → ℝ) → (Fin p → ℝ) → (Fin p → ℝ) → Qubits n
  | 0, _, _, _ => plusState n
  | p + 1, C, γ, β =>
      mixerUnitary (β (Fin.last p))
        (phaseSeparator C (γ (Fin.last p))
          (qaoaState C (fun i ↦ γ i.castSucc) (fun i ↦ β i.castSucc)))

/-- Depth-`0` QAOA state equals `plusState n`. -/
@[simp]
theorem qaoaState_zero {n : ℕ} (C : SpinString n → ℝ) (γ β : Fin 0 → ℝ) :
    qaoaState C γ β = plusState n := by rfl

/-- Recursive step equation for `qaoaState`. -/
@[simp]
theorem qaoaState_succ {n p : ℕ} (C : SpinString n → ℝ) (γ β : Fin (p + 1) → ℝ) :
    qaoaState C γ β =
      mixerUnitary (β (Fin.last p))
        (phaseSeparator C (γ (Fin.last p))
          (qaoaState C (fun i ↦ γ i.castSucc) (fun i ↦ β i.castSucc))) := by rfl

/-- Every QAOA state is a unit vector. -/
theorem norm_qaoaState {n p : ℕ} (C : SpinString n → ℝ) (γ β : Fin p → ℝ) :
    ‖qaoaState C γ β‖ = 1 := by
  induction p with
  | zero => exact norm_plusState n
  | succ p ih =>
    simp only [qaoaState_succ, LinearIsometry.norm_map]
    exact ih (fun i ↦ γ i.castSucc) (fun i ↦ β i.castSucc)

/-- Computational-basis measurement distribution of the depth-`p` QAOA state (`main.tex:236`). -/
noncomputable def qaoaPMF {n p : ℕ} (C : SpinString n → ℝ) (γ β : Fin p → ℝ) :
    PMF (SpinString n) :=
  Cslib.Quantum.measure (qaoaState C γ β) (norm_qaoaState C γ β)

/-- `qaoaPMF` equals `Cslib.Quantum.measure` of `qaoaState`. -/
theorem qaoaPMF_eq_measure {n p : ℕ} (C : SpinString n → ℝ) (γ β : Fin p → ℝ) :
    qaoaPMF C γ β = Cslib.Quantum.measure (qaoaState C γ β) (norm_qaoaState C γ β) := by rfl

/-- QAOA objective expectation value `⟨γ, β | C | γ, β⟩ = ∑_z |⟨z | γ, β⟩|² C(z)`
(`main.tex:236`). -/
noncomputable def qaoaExpectation {n p : ℕ} (C : SpinString n → ℝ) (γ β : Fin p → ℝ) : ℝ :=
  ∑ z : SpinString n, ‖(qaoaState C γ β).ofLp z‖ ^ 2 * C z

/-- `qaoaExpectation` equals the expectation of `C` under `qaoaPMF`. -/
theorem qaoaExpectation_eq_pmf_expect {n p : ℕ} (C : SpinString n → ℝ) (γ β : Fin p → ℝ) :
    qaoaExpectation C γ β = ∑ z : SpinString n, (qaoaPMF C γ β z).toReal * C z := by
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [qaoaPMF_eq_measure, Cslib.Quantum.measure_apply, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- QAOA expectation never exceeds the optimal classical value `maxObjective C`. -/
theorem qaoaExpectation_le_maxObjective {n p : ℕ} (C : SpinString n → ℝ) (γ β : Fin p → ℝ) :
    qaoaExpectation C γ β ≤ maxObjective C := by
  have hsum : ∑ z : SpinString n, ‖(qaoaState C γ β).ofLp z‖ ^ 2 = 1 := by
    have hn := norm_qaoaState C γ β
    have hsq : ‖qaoaState C γ β‖ ^ 2 = 1 := by rw [hn]; norm_num
    rwa [EuclideanSpace.norm_sq_eq] at hsq
  calc qaoaExpectation C γ β
      ≤ ∑ z : SpinString n, ‖(qaoaState C γ β).ofLp z‖ ^ 2 * maxObjective C :=
        Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (le_maxObjective C z) (sq_nonneg _)
    _ = (∑ z : SpinString n, ‖(qaoaState C γ β).ofLp z‖ ^ 2) * maxObjective C := by
        rw [Finset.sum_mul]
    _ = maxObjective C := by rw [hsum, one_mul]

/-- Depth-`0` QAOA expectation equals the uniform average of `C`. -/
theorem qaoaExpectation_zero {n : ℕ} (C : SpinString n → ℝ) (γ β : Fin 0 → ℝ) :
    qaoaExpectation C γ β = ((2 : ℝ) ^ n)⁻¹ * ∑ z : SpinString n, C z := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [qaoaExpectation, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  congr 1
  rw [qaoaState_zero, plusState_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hpos.le]

/-- Depth-`p` QAOA for Max-`q`-XORSAT viewed as a randomized algorithm on signed hypergraphs. -/
noncomputable def qaoaMaxQXorsatAlg {n q p : ℕ} (γ β : Fin p → ℝ)
    (G : SignedHypergraph n q) : PMF (SpinString n) :=
  qaoaPMF (maxQXorsatCost G.graph G.weights) γ β

/-- Formula for `qaoaMaxQXorsatAlg`. -/
theorem qaoaMaxQXorsatAlg_eq {n q p : ℕ} (γ β : Fin p → ℝ) (G : SignedHypergraph n q) :
    qaoaMaxQXorsatAlg γ β G = qaoaPMF (maxQXorsatCost G.graph G.weights) γ β := by rfl

/-- QAOA for Max-`q`-XORSAT is invariant under all vertex permutations. -/
theorem qaoaMaxQXorsatAlg_isIsoInvariant {n q p : ℕ} (γ β : Fin p → ℝ) :
    IsIsoInvariant (qaoaMaxQXorsatAlg (n := n) (q := q) γ β) := by
  rw [isIsoInvariant_iff]
  intro σ G
  have hstate : ∀ (k : ℕ) (γ' β' : Fin k → ℝ) (z : SpinString n),
      (qaoaState (maxQXorsatCost (G.permute σ).graph (G.permute σ).weights) γ' β').ofLp
          (permuteSpin σ z) =
        (qaoaState (maxQXorsatCost G.graph G.weights) γ' β').ofLp z := by
    intro k
    induction k with
    | zero => intro _ _ _; simp
    | succ k ih =>
      intro γ' β' z
      have hmix_perm : ∀ (l : List (Fin n)) (ψ₁ ψ₂ : Qubits n),
          (∀ u, ψ₁.ofLp (permuteSpin σ u) = ψ₂.ofLp u) →
          ∀ u, (mixerList (l.map σ) (β' (Fin.last k)) ψ₁).ofLp (permuteSpin σ u) =
            (mixerList l (β' (Fin.last k)) ψ₂).ofLp u := by
        intro l
        induction l with
        | nil => intro ψ₁ ψ₂ h u; exact h u
        | cons j js ihl =>
          intro ψ₁ ψ₂ h u
          simp only [List.map_cons, mixerList_cons, singleQubitMixer_apply]
          have hflip : flipBit (σ j) (permuteSpin σ u) = permuteSpin σ (flipBit j u) := by
            ext v
            by_cases hv : v = σ j
            · subst hv; simp [flipBit, permuteSpin_apply]
            · have hne : σ.symm v ≠ j := fun h ↦ hv (by rw [← h, Equiv.apply_symm_apply])
              simp [flipBit, permuteSpin_apply, hv, hne]
          rw [hflip, ihl ψ₁ ψ₂ h u, ihl ψ₁ ψ₂ h (flipBit j u)]
      have hmix_perm_finRange : ∀ (φ : Qubits n),
          mixerList ((List.finRange n).map σ) (β' (Fin.last k)) φ =
            mixerList (List.finRange n) (β' (Fin.last k)) φ := by
        have hperm : ∀ {l₁ l₂ : List (Fin n)}, l₁.Perm l₂ → l₁.Nodup →
            ∀ (φ : Qubits n),
              mixerList l₁ (β' (Fin.last k)) φ = mixerList l₂ (β' (Fin.last k)) φ := by
          intro l₁ l₂ hp
          induction hp with
          | nil => intro _ _; rfl
          | cons _ _ ihp =>
            intro hnd φ
            simp only [mixerList_cons]
            rw [ihp (List.nodup_cons.mp hnd).2]
          | swap a b l =>
            intro hnd φ
            have hab : b ≠ a := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
            simp only [mixerList_cons]
            exact singleQubitMixer_comm hab _ _ _
          | trans hp₁ _ ih₁ ih₂ =>
            intro hnd φ
            rw [ih₁ hnd, ih₂ (hp₁.nodup_iff.mp hnd)]
        intro φ
        have hnd1 : ((List.finRange n).map σ).Nodup := (List.nodup_finRange n).map σ.injective
        have hnd2 : (List.finRange n).Nodup := List.nodup_finRange n
        have hp : ((List.finRange n).map σ).Perm (List.finRange n) := by
          rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
          intro a
          simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
          exact ⟨σ.symm a, σ.apply_symm_apply a⟩
        exact hperm hp hnd1 φ
      simp only [qaoaState_succ, mixerUnitary_eq_mixerList]
      rw [← hmix_perm_finRange]
      refine hmix_perm (List.finRange n) _ _ (fun u ↦ ?_) z
      rw [phaseSeparator_apply, phaseSeparator_apply, ih]
      have hcost : maxQXorsatCost (G.permute σ).graph (G.permute σ).weights (permuteSpin σ u) =
          maxQXorsatCost G.graph G.weights u := maxQXorsatCost_permute σ G u
      rw [hcost]
  ext z
  rw [qaoaMaxQXorsatAlg_eq, qaoaPMF_eq_measure, PMF.map_apply,
    tsum_eq_single (permuteSpin σ.symm z)]
  · have hinv : permuteSpin σ (permuteSpin σ.symm z) = z := by ext v; simp [permuteSpin_apply]
    have hs := hstate p γ β (permuteSpin σ.symm z)
    rw [hinv] at hs
    simp only [hinv, ↓reduceIte, qaoaMaxQXorsatAlg_eq, qaoaPMF_eq_measure,
      Cslib.Quantum.measure_apply, hs]
  · intro u hu
    have hne : z ≠ permuteSpin σ u := by
      intro h
      apply hu
      ext v
      have hv := congrFun h (σ v)
      simpa [permuteSpin_apply] using hv.symm
    simp [hne]

end Papers.arxiv_2404_06087
