module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Chen Zhao, "Note on Dirac monopole
   theory and Berry geometric phase", arXiv:2409.02144 (v1), https://arxiv.org/abs/2409.02144.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_02144.Defs
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Dirac Strings, Eigenstates, and Multi-Monopole Hamiltonians

Formalizes Sections 2–4 (Hamiltonian spectrum, unnormalized eigenstates, Dirac strings,
non-integrable phase factor invariance, gauge freedom, and modified multi-monopole parameter maps)
of Li-Chen Zhao, "Note on Dirac monopole theory and Berry geometric phase" (`arXiv:2409.02144v1`),
under standard Lean axioms.

## Main results

* **Eq. (1) spectrum**: `diracHam_isHermitian`, `diracHam_trace`, `diracHam_eq_matrix`,
  `diracHam_sq`, `diracHam_det`, `diracHam_eigenvalues₀_zero`, `diracHam_eigenvalues₀_one`,
  `diracHam_spectrum_real`, and `eigenEnergy_degeneracy_iff`.
* **Eq. (2) eigenstates & Dirac strings**: `diracHam_mulVec_eigenStatePos`,
  `diracHam_mulVec_eigenStateNeg`, `eigenStatePos_norm_sq`, `eigenStateNeg_norm_sq`,
  `eigenStatePos_inner_eigenStateNeg`, `eigenStatePos_eq_zero_iff`, `eigenStateNeg_eq_zero_iff`,
  `normalized_eigenStatePos_norm`, `normalized_eigenStateNeg_norm`, `diracStringPos_endpoint`,
  and `diracStringNeg_endpoint`.
* **Eq. (4) phase invariance**: `diracHam_mulVec_phase_eigenStatePos`,
  `diracHam_mulVec_phase_eigenStateNeg`, `phase_eigenStatePos_eq_zero_iff`,
  `phase_eigenStateNeg_eq_zero_iff`.
* **Gauge freedom**: `diracHam_mulVec_altEigenStatePos`, `diracHam_mulVec_altEigenStateNeg`,
  `normalized_altEigenStatePos_norm`, `normalized_altEigenStateNeg_norm`,
  `altEigenStatePos_eq_zero_iff`, `altEigenStateNeg_eq_zero_iff`,
  `altEigenStatePos_smul_relation`, `altEigenStateNeg_smul_relation`,
  `altEigenStatePos_eq_gauge_smul`, and `altEigenStateNeg_eq_gauge_smul`.
* **Multi-monopole Hamiltonians**: `mappedDiracHam_isHermitian`,
  `doubleMonopole_degeneracy_iff`, `doubleMonopole_diracStringPos_iff`,
  `doubleMonopole_diracStringNeg_iff`, `tripleMonopole_degeneracy_iff`,
  `tripleMonopole_diracStringPos_iff`, `tripleMonopole_diracStringNeg_iff`,
  `degen_implies_eigenState_zero`, and `exists_eigenState_zero_nondegenerate`.

## Source correspondence

Corresponds to `Dirac_and_Berry_MS.tex` (`arXiv:2409.02144v1`):
* Eq. (1) `\label{Hamiltonian}` (lines 47–56): `diracHam_*`, `eigenEnergy_degeneracy_iff`.
* Eq. (2) `\label{positiveV}` (lines 57–64, 70): `eigenStatePos_*`, `eigenStateNeg_*`,
  `diracStringPos_endpoint`, `diracStringNeg_endpoint`.
* Eq. (4) `\label{rightvector}` (lines 78–82): `diracHam_mulVec_phase_eigenState*`,
  `phase_eigenState*_eq_zero_iff`.
* Gauge choice (line 120): `altEigenStatePos_*`, `altEigenStateNeg_*`.
* Multi-monopole maps & Fig. 4 `\label{Fig3}` (lines 137–158): `mappedDiracHam_*`,
  `doubleMonopole_*`, `tripleMonopole_*`, `degen_implies_eigenState_zero`,
  `exists_eigenState_zero_nondegenerate`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_02144

open Complex EuclideanSpace InnerProductSpace Matrix TauCeti
open scoped ComplexConjugate

/-! ### 1. Hamiltonian Properties and Spectrum (Eq. 1) -/

/-- The two-mode Dirac Hamiltonian $H(\mathbf{R})$ is Hermitian for every $\mathbf{R}$. -/
theorem diracHam_isHermitian (R : ParamVec) : (diracHam R).IsHermitian := by
  rw [diracHam_def]
  exact TauCeti.isHermitian_pauli (WithLp.ofLp R)

/-- The two-mode Dirac Hamiltonian $H(\mathbf{R})$ is traceless. -/
@[simp]
theorem diracHam_trace (R : ParamVec) : (diracHam R).trace = 0 := by
  rw [diracHam_def]
  exact TauCeti.trace_pauli (WithLp.ofLp R)

/-- Explicit $2 \times 2$ matrix form of $H(\mathbf{R}) = X\sigma_x + Y\sigma_y + Z\sigma_z$. -/
theorem diracHam_eq_matrix (R : ParamVec) :
    diracHam R =
      !![(R 2 : ℂ), (R 0 : ℂ) - (R 1 : ℂ) * Complex.I;
         (R 0 : ℂ) + (R 1 : ℂ) * Complex.I, -(R 2 : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diracHam_apply, TauCeti.pauli_apply]

private lemma paramRadius_sq_complex (R : ParamVec) :
    (‖R‖ : ℂ) ^ 2 = (R 0 : ℂ) ^ 2 + (R 1 : ℂ) ^ 2 + (R 2 : ℂ) ^ 2 := by
  have h : ‖R‖ ^ 2 = R 0 ^ 2 + R 1 ^ 2 + R 2 ^ 2 := by
    have h0 := paramRadius_sq_eq R
    rwa [paramRadius_apply] at h0
  exact_mod_cast h

private lemma ofLp_dotProduct_self (R : ParamVec) :
    WithLp.ofLp R ⬝ᵥ WithLp.ofLp R = ‖R‖ ^ 2 := by
  rw [← paramRadius_apply, paramRadius_sq_eq]
  simp only [dotProduct, Fin.sum_univ_three, Fin.isValue]
  ring

/-- The square of the Hamiltonian satisfies $H(\mathbf{R})^2 = \|\mathbf{R}\|^2 I_2$. -/
theorem diracHam_sq (R : ParamVec) :
    diracHam R * diracHam R = ((‖R‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [diracHam_def, TauCeti.pauli_mul_self, ofLp_dotProduct_self]

/-- The determinant of $H(\mathbf{R})$ equals $-\|\mathbf{R}\|^2$. -/
theorem diracHam_det (R : ParamVec) : (diracHam R).det = -((‖R‖ ^ 2 : ℝ) : ℂ) := by
  rw [diracHam_def, TauCeti.det_pauli, ofLp_dotProduct_self]

private lemma diracHam_eigenvalues₀_pair (R : ParamVec) :
    (diracHam_isHermitian R).eigenvalues₀ 0 = ‖R‖ ∧
      (diracHam_isHermitian R).eigenvalues₀ 1 = -‖R‖ := by
  let hA := diracHam_isHermitian R
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  let f := finCongr (Fintype.card_fin 2)
  have hf0 : f.symm 0 = 0 := Fin.ext (by simp [f])
  have hf1 : f.symm 1 = 1 := Fin.ext (by simp [f])
  have hsum_c : (hA.eigenvalues₀ 0 : ℂ) + (hA.eigenvalues₀ 1 : ℂ) = 0 := by
    have htr := hA.trace_eq_sum_eigenvalues
    rw [diracHam_trace] at htr
    have htr' : ∑ i : Fin 2, (hA.eigenvalues₀ (e.symm i) : ℂ) = 0 := by
      simpa [Matrix.IsHermitian.eigenvalues, e] using htr.symm
    rw [Equiv.sum_comp e.symm (fun j : Fin (Fintype.card (Fin 2)) ↦ (hA.eigenvalues₀ j : ℂ))]
      at htr'
    rw [← Equiv.sum_comp f.symm (fun j : Fin (Fintype.card (Fin 2)) ↦ (hA.eigenvalues₀ j : ℂ)),
      Fin.sum_univ_two, hf0, hf1] at htr'
    exact htr'
  have hsum : hA.eigenvalues₀ 0 + hA.eigenvalues₀ 1 = 0 := by
    exact_mod_cast hsum_c
  have hprod_c : (hA.eigenvalues₀ 0 : ℂ) * (hA.eigenvalues₀ 1 : ℂ) = -((‖R‖ ^ 2 : ℝ) : ℂ) := by
    have hdet := hA.det_eq_prod_eigenvalues
    rw [diracHam_det] at hdet
    have hdet' : ∏ i : Fin 2, (hA.eigenvalues₀ (e.symm i) : ℂ) = -((‖R‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Matrix.IsHermitian.eigenvalues, e] using hdet.symm
    rw [Equiv.prod_comp e.symm (fun j : Fin (Fintype.card (Fin 2)) ↦ (hA.eigenvalues₀ j : ℂ))]
      at hdet'
    rw [← Equiv.prod_comp f.symm (fun j : Fin (Fintype.card (Fin 2)) ↦ (hA.eigenvalues₀ j : ℂ)),
      Fin.prod_univ_two, hf0, hf1] at hdet'
    exact hdet'
  have hprod : hA.eigenvalues₀ 0 * hA.eigenvalues₀ 1 = -(‖R‖ ^ 2) := by
    exact_mod_cast hprod_c
  have hle : hA.eigenvalues₀ 1 ≤ hA.eigenvalues₀ 0 :=
    hA.eigenvalues₀_antitone (by simp)
  have h0_nonneg : 0 ≤ hA.eigenvalues₀ 0 := by linarith
  have h0_sq : hA.eigenvalues₀ 0 ^ 2 = ‖R‖ ^ 2 := by
    have h1 : hA.eigenvalues₀ 1 = -hA.eigenvalues₀ 0 := by linarith
    rw [h1] at hprod
    linarith
  have h0 : hA.eigenvalues₀ 0 = ‖R‖ := by
    nlinarith [norm_nonneg R]
  exact ⟨h0, by linarith⟩

/-- The upper ordered eigenvalue `(diracHam_isHermitian R).eigenvalues₀ 0` equals
$E_+(\mathbf{R}) = \|\mathbf{R}\|$. -/
theorem diracHam_eigenvalues₀_zero (R : ParamVec) :
    (diracHam_isHermitian R).eigenvalues₀ 0 = eigenEnergyPos R := by
  rw [eigenEnergyPos_apply]
  exact (diracHam_eigenvalues₀_pair R).1

/-- The lower ordered eigenvalue `(diracHam_isHermitian R).eigenvalues₀ 1` equals
$E_-(\mathbf{R}) = -\|\mathbf{R}\|$. -/
theorem diracHam_eigenvalues₀_one (R : ParamVec) :
    (diracHam_isHermitian R).eigenvalues₀ 1 = eigenEnergyNeg R := by
  rw [eigenEnergyNeg_apply]
  exact (diracHam_eigenvalues₀_pair R).2

/-- Evaluating `(diracHam_isHermitian R).eigenvalues` at the `0`-th canonical index image under
`Fintype.equivOfCardEq` recovers $E_+(\mathbf{R})$. -/
theorem diracHam_eigenvalues_equivOfCardEq_zero (R : ParamVec) :
    (diracHam_isHermitian R).eigenvalues
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2))) 0) =
        eigenEnergyPos R := by
  rw [← diracHam_eigenvalues₀_zero R]
  change (diracHam_isHermitian R).eigenvalues₀
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))).symm
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2))) 0)) = _
  rw [Equiv.symm_apply_apply]

/-- Evaluating `(diracHam_isHermitian R).eigenvalues` at the `1`-st canonical index image under
`Fintype.equivOfCardEq` recovers $E_-(\mathbf{R})$. -/
theorem diracHam_eigenvalues_equivOfCardEq_one (R : ParamVec) :
    (diracHam_isHermitian R).eigenvalues
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2))) 1) =
        eigenEnergyNeg R := by
  rw [← diracHam_eigenvalues₀_one R]
  change (diracHam_isHermitian R).eigenvalues₀
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))).symm
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2))) 1)) = _
  rw [Equiv.symm_apply_apply]

/-- Every eigenvalue `(diracHam_isHermitian R).eigenvalues i` equals either $E_+(\mathbf{R})$ or
$E_-(\mathbf{R})$. -/
theorem diracHam_eigenvalues_mem (R : ParamVec) (i : Fin 2) :
    (diracHam_isHermitian R).eigenvalues i = eigenEnergyPos R ∨
      (diracHam_isHermitian R).eigenvalues i = eigenEnergyNeg R := by
  let k := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))).symm i
  change (diracHam_isHermitian R).eigenvalues₀ k = _ ∨
    (diracHam_isHermitian R).eigenvalues₀ k = _
  have hlt : k.val < 2 := by simpa using k.isLt
  have hk : k = 0 ∨ k = 1 := by
    rcases show k.val = 0 ∨ k.val = 1 by omega with h0 | h1
    · left; exact Fin.ext (by simpa using h0)
    · right; exact Fin.ext (by simpa using h1)
  rcases hk with h0 | h1
  · left; rw [h0]; exact diracHam_eigenvalues₀_zero R
  · right; rw [h1]; exact diracHam_eigenvalues₀_one R

/-- The unordered pair `((diracHam_isHermitian R).eigenvalues 0, eigenvalues 1)` equals
$(E_+(\mathbf{R}), E_-(\mathbf{R}))$ or $(E_-(\mathbf{R}), E_+(\mathbf{R}))$. -/
theorem diracHam_eigenvalues_pair (R : ParamVec) :
    ((diracHam_isHermitian R).eigenvalues 0 = eigenEnergyPos R ∧
        (diracHam_isHermitian R).eigenvalues 1 = eigenEnergyNeg R) ∨
      ((diracHam_isHermitian R).eigenvalues 0 = eigenEnergyNeg R ∧
        (diracHam_isHermitian R).eigenvalues 1 = eigenEnergyPos R) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  let k0 := e.symm 0
  let k1 := e.symm 1
  have hne : k0 ≠ k1 := fun h ↦ by
    have : (0 : Fin 2) = 1 := e.symm.injective h
    simp at this
  have hk0 : k0.val < 2 := by simpa using k0.isLt
  have hk1 : k1.val < 2 := by simpa using k1.isLt
  have hval_ne : k0.val ≠ k1.val := fun h ↦ hne (Fin.ext h)
  rcases show (k0.val = 0 ∧ k1.val = 1) ∨ (k0.val = 1 ∧ k1.val = 0) by omega with
    ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left
    refine ⟨?_, ?_⟩
    · change (diracHam_isHermitian R).eigenvalues₀ k0 = _
      rw [show k0 = 0 from Fin.ext (by simpa using h0)]
      exact diracHam_eigenvalues₀_zero R
    · change (diracHam_isHermitian R).eigenvalues₀ k1 = _
      rw [show k1 = 1 from Fin.ext (by simpa using h1)]
      exact diracHam_eigenvalues₀_one R
  · right
    refine ⟨?_, ?_⟩
    · change (diracHam_isHermitian R).eigenvalues₀ k0 = _
      rw [show k0 = 1 from Fin.ext (by simpa using h0)]
      exact diracHam_eigenvalues₀_one R
    · change (diracHam_isHermitian R).eigenvalues₀ k1 = _
      rw [show k1 = 0 from Fin.ext (by simpa using h1)]
      exact diracHam_eigenvalues₀_zero R

/-- The real spectrum of $H(\mathbf{R})$ is $\{E_+(\mathbf{R}), E_-(\mathbf{R})\}$. -/
theorem diracHam_spectrum_real (R : ParamVec) :
    spectrum ℝ (diracHam R) = {eigenEnergyPos R, eigenEnergyNeg R} := by
  rw [(diracHam_isHermitian R).spectrum_real_eq_range_eigenvalues]
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact diracHam_eigenvalues_mem R i
  · rintro (rfl | rfl)
    · exact ⟨_, diracHam_eigenvalues_equivOfCardEq_zero R⟩
    · exact ⟨_, diracHam_eigenvalues_equivOfCardEq_one R⟩

/-- Energy degeneracy $E_+(\mathbf{R}) = E_-(\mathbf{R})$ occurs if and only if
$\mathbf{R} = (0, 0, 0)$. -/
theorem eigenEnergy_degeneracy_iff (R : ParamVec) :
    eigenEnergyPos R = eigenEnergyNeg R ↔ R = 0 := by
  simp only [eigenEnergyPos_apply, eigenEnergyNeg_apply]
  constructor
  · intro h
    have hnorm : ‖R‖ = 0 := by linarith
    exact norm_eq_zero.mp hnorm
  · rintro rfl
    simp

/-! ### 2. Eigenstates, Norms, Orthogonality, and Dirac Strings (Eq. 2) -/

/-- $|V_+(\mathbf{R})\rangle$ satisfies $H(\mathbf{R}) |V_+(\mathbf{R})\rangle =
E_+(\mathbf{R}) |V_+(\mathbf{R})\rangle$. -/
theorem diracHam_mulVec_eigenStatePos (R : ParamVec) :
    actSpinor (diracHam R) (eigenStatePos R) =
      (eigenEnergyPos R : ℂ) • eigenStatePos R := by
  have hsq := paramRadius_sq_complex R
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, actSpinor_apply, diracHam_apply, TauCeti.pauli_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, eigenStatePos_zero,
      eigenStatePos_one, PiLp.smul_apply, eigenEnergyPos_apply, smul_eq_mul]
    push_cast
    linear_combination -hsq - (R 1 : ℂ) ^ 2 * I_sq
  · simp only [Fin.mk_one, actSpinor_apply, diracHam_apply, TauCeti.pauli_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, eigenStatePos_zero,
      eigenStatePos_one, PiLp.smul_apply, eigenEnergyPos_apply, smul_eq_mul]
    push_cast
    ring

/-- $|V_-(\mathbf{R})\rangle$ satisfies $H(\mathbf{R}) |V_-(\mathbf{R})\rangle =
E_-(\mathbf{R}) |V_-(\mathbf{R})\rangle$. -/
theorem diracHam_mulVec_eigenStateNeg (R : ParamVec) :
    actSpinor (diracHam R) (eigenStateNeg R) =
      (eigenEnergyNeg R : ℂ) • eigenStateNeg R := by
  have hsq := paramRadius_sq_complex R
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, actSpinor_apply, diracHam_apply, TauCeti.pauli_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, eigenStateNeg_zero,
      eigenStateNeg_one, PiLp.smul_apply, eigenEnergyNeg_apply, smul_eq_mul]
    push_cast
    linear_combination -hsq - (R 1 : ℂ) ^ 2 * I_sq
  · simp only [Fin.mk_one, actSpinor_apply, diracHam_apply, TauCeti.pauli_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, eigenStateNeg_zero,
      eigenStateNeg_one, PiLp.smul_apply, eigenEnergyNeg_apply, smul_eq_mul]
    push_cast
    ring

/-- Self-inner product $\langle V_+(\mathbf{R}) \mid V_+(\mathbf{R}) \rangle =
2 R (R + Z)$. -/
theorem eigenStatePos_inner_self (R : ParamVec) :
    ⟪eigenStatePos R, eigenStatePos R⟫_ℂ = ((2 * ‖R‖ * (‖R‖ + R 2) : ℝ) : ℂ) := by
  have hsq := paramRadius_sq_complex R
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, RCLike.inner_apply,
    eigenStatePos_zero, eigenStatePos_one, conj_ofReal, map_add, map_mul, conj_I]
  push_cast
  linear_combination -hsq - (R 1 : ℂ) ^ 2 * I_sq

private lemma spinor_norm_sq_eq_re_inner (ψ : Spinor) : ‖ψ‖ ^ 2 = (⟪ψ, ψ⟫_ℂ).re := by
  have h : ⟪ψ, ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, ← map_pow]
    simp
  have hre := congr_arg Complex.re h
  rw [Complex.ofReal_re] at hre
  exact hre.symm

/-- Squared norm $\|V_+(\mathbf{R})\|^2 = 2 R (R + Z)$. -/
theorem eigenStatePos_norm_sq (R : ParamVec) :
    ‖eigenStatePos R‖ ^ 2 = 2 * ‖R‖ * (‖R‖ + R 2) := by
  rw [spinor_norm_sq_eq_re_inner, eigenStatePos_inner_self, Complex.ofReal_re]

/-- Self-inner product $\langle V_-(\mathbf{R}) \mid V_-(\mathbf{R}) \rangle =
2 R (R - Z)$. -/
theorem eigenStateNeg_inner_self (R : ParamVec) :
    ⟪eigenStateNeg R, eigenStateNeg R⟫_ℂ = ((2 * ‖R‖ * (‖R‖ - R 2) : ℝ) : ℂ) := by
  have hsq := paramRadius_sq_complex R
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, RCLike.inner_apply,
    eigenStateNeg_zero, eigenStateNeg_one, conj_ofReal, map_add, map_mul, conj_I]
  push_cast
  linear_combination -hsq - (R 1 : ℂ) ^ 2 * I_sq

/-- Squared norm $\|V_-(\mathbf{R})\|^2 = 2 R (R - Z)$. -/
theorem eigenStateNeg_norm_sq (R : ParamVec) :
    ‖eigenStateNeg R‖ ^ 2 = 2 * ‖R‖ * (‖R‖ - R 2) := by
  rw [spinor_norm_sq_eq_re_inner, eigenStateNeg_inner_self, Complex.ofReal_re]

/-- Orthogonality of the two unnormalized eigenstates:
$\langle V_+(\mathbf{R}) \mid V_-(\mathbf{R}) \rangle = 0$. -/
theorem eigenStatePos_inner_eigenStateNeg (R : ParamVec) :
    ⟪eigenStatePos R, eigenStateNeg R⟫_ℂ = 0 := by
  have hsq := paramRadius_sq_complex R
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, RCLike.inner_apply,
    eigenStatePos_zero, eigenStatePos_one, eigenStateNeg_zero, eigenStateNeg_one,
    conj_ofReal, map_add, map_mul, conj_I]
  push_cast
  linear_combination -hsq - (R 1 : ℂ) ^ 2 * I_sq

/-- The positive-branch eigenstate $|V_+(\mathbf{R})\rangle$ vanishes iff $\mathbf{R}$ lies on
the negative $Z$-axis Dirac string `diracStringPos`. -/
theorem eigenStatePos_eq_zero_iff (R : ParamVec) :
    eigenStatePos R = 0 ↔ R ∈ diracStringPos := by
  rw [mem_diracStringPos_iff]
  constructor
  · intro h
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    have h1 := congr_fun (congr_arg WithLp.ofLp h) 1
    simp only [eigenStatePos_zero, eigenStatePos_one, PiLp.zero_apply] at h0 h1
    have hZ : R 2 + ‖R‖ = 0 := by exact_mod_cast h0
    have hx : R 0 = 0 := by
      have := congr_arg Complex.re h1
      simpa using this
    have hy : R 1 = 0 := by
      have := congr_arg Complex.im h1
      simpa using this
    exact ⟨hx, hy, by linarith [norm_nonneg R]⟩
  · rintro ⟨hx, hy, hz⟩
    have hnorm : ‖R‖ = -R 2 := by
      have hsq : ‖R‖ ^ 2 = (-R 2) ^ 2 := by
        calc
          ‖R‖ ^ 2 = R 0 ^ 2 + R 1 ^ 2 + R 2 ^ 2 := by
            rw [← paramRadius_apply, paramRadius_sq_eq]
          _ = (-R 2) ^ 2 := by rw [hx, hy]; ring
      nlinarith [norm_nonneg R]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, eigenStatePos_zero, PiLp.zero_apply]
      exact_mod_cast (by linarith : R 2 + ‖R‖ = 0)
    · simp [eigenStatePos_one, hx, hy]

/-- The negative-branch eigenstate $|V_-(\mathbf{R})\rangle$ vanishes iff $\mathbf{R}$ lies on
the positive $Z$-axis Dirac string `diracStringNeg`. -/
theorem eigenStateNeg_eq_zero_iff (R : ParamVec) :
    eigenStateNeg R = 0 ↔ R ∈ diracStringNeg := by
  rw [mem_diracStringNeg_iff]
  constructor
  · intro h
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    have h1 := congr_fun (congr_arg WithLp.ofLp h) 1
    simp only [eigenStateNeg_zero, eigenStateNeg_one, PiLp.zero_apply] at h0 h1
    have hZ : R 2 - ‖R‖ = 0 := by exact_mod_cast h0
    have hx : R 0 = 0 := by
      have := congr_arg Complex.re h1
      simpa using this
    have hy : R 1 = 0 := by
      have := congr_arg Complex.im h1
      simpa using this
    exact ⟨hx, hy, by linarith [norm_nonneg R]⟩
  · rintro ⟨hx, hy, hz⟩
    have hnorm : ‖R‖ = R 2 := by
      have hsq : ‖R‖ ^ 2 = R 2 ^ 2 := by
        calc
          ‖R‖ ^ 2 = R 0 ^ 2 + R 1 ^ 2 + R 2 ^ 2 := by
            rw [← paramRadius_apply, paramRadius_sq_eq]
          _ = R 2 ^ 2 := by rw [hx, hy]; ring
      nlinarith [norm_nonneg R]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, eigenStateNeg_zero, PiLp.zero_apply]
      exact_mod_cast (by linarith : R 2 - ‖R‖ = 0)
    · simp [eigenStateNeg_one, hx, hy]

private lemma unit_smul_norm {ψ : Spinor} (hψ : ψ ≠ 0) :
    ‖((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ‖ = 1 := by
  have hpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

private lemma unit_smul_ne_zero {ψ : Spinor} (hψ : ψ ≠ 0) :
    ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ ≠ 0 := by
  intro h0
  have hn := unit_smul_norm hψ
  rw [h0, norm_zero] at hn
  norm_num at hn

/-- Away from `diracStringPos`, normalizing $|V_+(\mathbf{R})\rangle$ produces a unit-norm
spinor (obscuring density zeros). -/
theorem normalized_eigenStatePos_norm {R : ParamVec} (hR : R ∉ diracStringPos) :
    ‖((‖eigenStatePos R‖⁻¹ : ℝ) : ℂ) • eigenStatePos R‖ = 1 :=
  unit_smul_norm (mt (eigenStatePos_eq_zero_iff R).mp hR)

/-- Away from `diracStringPos`, the normalized eigenstate is everywhere nonzero. -/
theorem normalized_eigenStatePos_ne_zero {R : ParamVec} (hR : R ∉ diracStringPos) :
    ((‖eigenStatePos R‖⁻¹ : ℝ) : ℂ) • eigenStatePos R ≠ 0 :=
  unit_smul_ne_zero (mt (eigenStatePos_eq_zero_iff R).mp hR)

/-- Away from `diracStringPos`, the normalized eigenstate has unit norm and satisfies the $E_+$
eigenvalue equation. -/
theorem normalized_eigenStatePos_eigenvector {R : ParamVec} (hR : R ∉ diracStringPos) :
    ‖((‖eigenStatePos R‖⁻¹ : ℝ) : ℂ) • eigenStatePos R‖ = 1 ∧
      actSpinor (diracHam R) (((‖eigenStatePos R‖⁻¹ : ℝ) : ℂ) • eigenStatePos R) =
        (eigenEnergyPos R : ℂ) • (((‖eigenStatePos R‖⁻¹ : ℝ) : ℂ) • eigenStatePos R) :=
  ⟨normalized_eigenStatePos_norm hR,
    by rw [actSpinor_smul, diracHam_mulVec_eigenStatePos, smul_comm]⟩

/-- Away from `diracStringNeg`, normalizing $|V_-(\mathbf{R})\rangle$ produces a unit-norm
spinor. -/
theorem normalized_eigenStateNeg_norm {R : ParamVec} (hR : R ∉ diracStringNeg) :
    ‖((‖eigenStateNeg R‖⁻¹ : ℝ) : ℂ) • eigenStateNeg R‖ = 1 :=
  unit_smul_norm (mt (eigenStateNeg_eq_zero_iff R).mp hR)

/-- Away from `diracStringNeg`, the normalized $E_-$ eigenstate is everywhere nonzero. -/
theorem normalized_eigenStateNeg_ne_zero {R : ParamVec} (hR : R ∉ diracStringNeg) :
    ((‖eigenStateNeg R‖⁻¹ : ℝ) : ℂ) • eigenStateNeg R ≠ 0 :=
  unit_smul_ne_zero (mt (eigenStateNeg_eq_zero_iff R).mp hR)

/-- Away from `diracStringNeg`, the normalized $E_-$ eigenstate has unit norm and satisfies the
$E_-$ eigenvalue equation. -/
theorem normalized_eigenStateNeg_eigenvector {R : ParamVec} (hR : R ∉ diracStringNeg) :
    ‖((‖eigenStateNeg R‖⁻¹ : ℝ) : ℂ) • eigenStateNeg R‖ = 1 ∧
      actSpinor (diracHam R) (((‖eigenStateNeg R‖⁻¹ : ℝ) : ℂ) • eigenStateNeg R) =
        (eigenEnergyNeg R : ℂ) • (((‖eigenStateNeg R‖⁻¹ : ℝ) : ℂ) • eigenStateNeg R) :=
  ⟨normalized_eigenStateNeg_norm hR,
    by rw [actSpinor_smul, diracHam_mulVec_eigenStateNeg, smul_comm]⟩

/-- The origin $(0, 0, 0)$ lies on `diracStringPos`. -/
theorem zero_mem_diracStringPos : (0 : ParamVec) ∈ diracStringPos := by
  rw [mem_diracStringPos_iff]
  simp

/-- The origin $(0, 0, 0)$ lies on `diracStringNeg`. -/
theorem zero_mem_diracStringNeg : (0 : ParamVec) ∈ diracStringNeg := by
  rw [mem_diracStringNeg_iff]
  simp

/-- The two Dirac strings meet exclusively at the monopole endpoint $(0, 0, 0)$. -/
theorem diracStringPos_inter_diracStringNeg :
    diracStringPos ∩ diracStringNeg = {(0 : ParamVec)} := by
  ext R
  simp only [Set.mem_inter_iff, mem_diracStringPos_iff, mem_diracStringNeg_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx, hy, hz1⟩, ⟨_, _, hz2⟩⟩
    have hz : R 2 = 0 := le_antisymm hz1 hz2
    ext i
    fin_cases i <;> simp [hx, hy, hz]
  · rintro rfl
    simp

/-- Off the endpoint $(0, 0, 0)$, points along `diracStringPos` remain nondegenerate. -/
theorem diracStringPos_nondegenerate_ne_zero {R : ParamVec} (hR : R ∈ diracStringPos)
    (hne : R ≠ 0) : eigenEnergyPos R ≠ eigenEnergyNeg R := by
  rw [mem_diracStringPos_iff] at hR
  rcases hR with ⟨hx, hy, hz⟩
  have hhz : R 2 ≠ 0 := fun hz0 ↦ hne (by ext i; fin_cases i <;> simp [hx, hy, hz0])
  have hlt : R 2 < 0 := lt_of_le_of_ne hz hhz
  have hle : |R 2| ≤ ‖R‖ := (abs_coord_le_paramRadius R 2).trans_eq (paramRadius_apply R)
  have hpos : 0 < ‖R‖ := by
    have : 0 < -R 2 := neg_pos.mpr hlt
    linarith [neg_abs_le (R 2), le_abs_self (-R 2), abs_neg (R 2)]
  intro hdeg
  rw [eigenEnergyPos_apply, eigenEnergyNeg_apply] at hdeg
  linarith

/-- Combined endpoint characterization of `diracStringPos`: $(0, 0, 0)$ lies on the string, the
positive- and negative-branch Dirac strings intersect solely at $(0, 0, 0)$, and points on the
string away from $(0, 0, 0)$ are energy-nondegenerate. -/
theorem diracStringPos_endpoint :
    (0 : ParamVec) ∈ diracStringPos ∧ diracStringPos ∩ diracStringNeg = {(0 : ParamVec)} ∧
      ∀ ⦃R : ParamVec⦄, R ∈ diracStringPos → R ≠ 0 → eigenEnergyPos R ≠ eigenEnergyNeg R :=
  ⟨zero_mem_diracStringPos, diracStringPos_inter_diracStringNeg,
    fun _ hR hne ↦ diracStringPos_nondegenerate_ne_zero hR hne⟩

/-- Off the endpoint $(0, 0, 0)$, points along `diracStringNeg` remain nondegenerate. -/
theorem diracStringNeg_nondegenerate_ne_zero {R : ParamVec} (hR : R ∈ diracStringNeg)
    (hne : R ≠ 0) : eigenEnergyPos R ≠ eigenEnergyNeg R := by
  rw [mem_diracStringNeg_iff] at hR
  rcases hR with ⟨hx, hy, hz⟩
  have hhz : R 2 ≠ 0 := fun hz0 ↦ hne (by ext i; fin_cases i <;> simp [hx, hy, hz0])
  have hlt : 0 < R 2 := lt_of_le_of_ne hz hhz.symm
  have hle : |R 2| ≤ ‖R‖ := (abs_coord_le_paramRadius R 2).trans_eq (paramRadius_apply R)
  have hpos : 0 < ‖R‖ := by linarith [le_abs_self (R 2)]
  intro hdeg
  rw [eigenEnergyPos_apply, eigenEnergyNeg_apply] at hdeg
  linarith

/-- Combined endpoint characterization of `diracStringNeg`: $(0, 0, 0)$ lies on the string, the
positive- and negative-branch Dirac strings intersect solely at $(0, 0, 0)$, and points on the
string away from $(0, 0, 0)$ are energy-nondegenerate. -/
theorem diracStringNeg_endpoint :
    (0 : ParamVec) ∈ diracStringNeg ∧ diracStringPos ∩ diracStringNeg = {(0 : ParamVec)} ∧
      ∀ ⦃R : ParamVec⦄, R ∈ diracStringNeg → R ≠ 0 → eigenEnergyPos R ≠ eigenEnergyNeg R :=
  ⟨zero_mem_diracStringNeg, diracStringPos_inter_diracStringNeg,
    fun _ hR hne ↦ diracStringNeg_nondegenerate_ne_zero hR hne⟩

/-! ### 3. Non-Integrable Phase Factor Invariance (Eq. 4) -/

/-- Multiplying $|V_+(\mathbf{R})\rangle$ by a phase factor $e^{i\gamma}$ preserves the
$E_+(\mathbf{R})$ eigenvalue equation. -/
theorem diracHam_mulVec_phase_eigenStatePos (R : ParamVec) (γ : ℝ) :
    actSpinor (diracHam R) (Complex.exp (Complex.I * (γ : ℂ)) • eigenStatePos R) =
      (eigenEnergyPos R : ℂ) • (Complex.exp (Complex.I * (γ : ℂ)) • eigenStatePos R) := by
  rw [actSpinor_smul, diracHam_mulVec_eigenStatePos, smul_comm]

/-- Multiplying $|V_-(\mathbf{R})\rangle$ by a phase factor $e^{i\gamma}$ preserves the
$E_-(\mathbf{R})$ eigenvalue equation. -/
theorem diracHam_mulVec_phase_eigenStateNeg (R : ParamVec) (γ : ℝ) :
    actSpinor (diracHam R) (Complex.exp (Complex.I * (γ : ℂ)) • eigenStateNeg R) =
      (eigenEnergyNeg R : ℂ) • (Complex.exp (Complex.I * (γ : ℂ)) • eigenStateNeg R) := by
  rw [actSpinor_smul, diracHam_mulVec_eigenStateNeg, smul_comm]

/-- The phase factor $e^{i\gamma}$ preserves the norm of $|V_+(\mathbf{R})\rangle$. -/
theorem phase_eigenStatePos_norm (R : ParamVec) (γ : ℝ) :
    ‖Complex.exp (Complex.I * (γ : ℂ)) • eigenStatePos R‖ = ‖eigenStatePos R‖ := by
  rw [norm_smul, mul_comm Complex.I (γ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The phase factor $e^{i\gamma}$ preserves the norm of $|V_-(\mathbf{R})\rangle$. -/
theorem phase_eigenStateNeg_norm (R : ParamVec) (γ : ℝ) :
    ‖Complex.exp (Complex.I * (γ : ℂ)) • eigenStateNeg R‖ = ‖eigenStateNeg R‖ := by
  rw [norm_smul, mul_comm Complex.I (γ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The phase factor $e^{i\gamma}$ preserves the Dirac string zero locus of
$|V_+(\mathbf{R})\rangle$. -/
theorem phase_eigenStatePos_eq_zero_iff (R : ParamVec) (γ : ℝ) :
    Complex.exp (Complex.I * (γ : ℂ)) • eigenStatePos R = 0 ↔ R ∈ diracStringPos := by
  rw [smul_eq_zero, or_iff_right (Complex.exp_ne_zero _), eigenStatePos_eq_zero_iff]

/-- The phase factor $e^{i\gamma}$ preserves the Dirac string zero locus of
$|V_-(\mathbf{R})\rangle$. -/
theorem phase_eigenStateNeg_eq_zero_iff (R : ParamVec) (γ : ℝ) :
    Complex.exp (Complex.I * (γ : ℂ)) • eigenStateNeg R = 0 ↔ R ∈ diracStringNeg := by
  rw [smul_eq_zero, or_iff_right (Complex.exp_ne_zero _), eigenStateNeg_eq_zero_iff]

/-! ### 4. Gauge Freedom and Alternative Eigenstate (Sec. 3) -/

/-- The alternative eigenstate $|W_+(\mathbf{R})\rangle = (X - iY, R - Z)^T$ satisfies the
$E_+(\mathbf{R})$ eigenvalue equation. -/
theorem diracHam_mulVec_altEigenStatePos (R : ParamVec) :
    actSpinor (diracHam R) (altEigenStatePos R) =
      (eigenEnergyPos R : ℂ) • altEigenStatePos R := by
  have hsq := paramRadius_sq_complex R
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, actSpinor_apply, diracHam_apply, TauCeti.pauli_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, altEigenStatePos_zero,
      altEigenStatePos_one, PiLp.smul_apply, eigenEnergyPos_apply, smul_eq_mul]
    push_cast
    ring
  · simp only [Fin.mk_one, actSpinor_apply, diracHam_apply, TauCeti.pauli_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, altEigenStatePos_zero,
      altEigenStatePos_one, PiLp.smul_apply, eigenEnergyPos_apply, smul_eq_mul]
    push_cast
    linear_combination -hsq - (R 1 : ℂ) ^ 2 * I_sq

/-- The alternative eigenstate $|W_-(\mathbf{R})\rangle = (-X + iY, R + Z)^T$ satisfies the
$E_-(\mathbf{R})$ eigenvalue equation. -/
theorem diracHam_mulVec_altEigenStateNeg (R : ParamVec) :
    actSpinor (diracHam R) (altEigenStateNeg R) =
      (eigenEnergyNeg R : ℂ) • altEigenStateNeg R := by
  have hsq := paramRadius_sq_complex R
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, actSpinor_apply, diracHam_apply, TauCeti.pauli_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, altEigenStateNeg_zero,
      altEigenStateNeg_one, PiLp.smul_apply, eigenEnergyNeg_apply, smul_eq_mul]
    push_cast
    ring
  · simp only [Fin.mk_one, actSpinor_apply, diracHam_apply, TauCeti.pauli_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, altEigenStateNeg_zero,
      altEigenStateNeg_one, PiLp.smul_apply, eigenEnergyNeg_apply, smul_eq_mul]
    push_cast
    linear_combination hsq + (R 1 : ℂ) ^ 2 * I_sq

/-- Self-inner product $\langle W_+(\mathbf{R}) \mid W_+(\mathbf{R}) \rangle =
2 R (R - Z)$. -/
theorem altEigenStatePos_inner_self (R : ParamVec) :
    ⟪altEigenStatePos R, altEigenStatePos R⟫_ℂ = ((2 * ‖R‖ * (‖R‖ - R 2) : ℝ) : ℂ) := by
  have hsq := paramRadius_sq_complex R
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, RCLike.inner_apply,
    altEigenStatePos_zero, altEigenStatePos_one, conj_ofReal, map_sub, map_mul, conj_I]
  push_cast
  linear_combination -hsq - (R 1 : ℂ) ^ 2 * I_sq

/-- Squared norm $\|W_+(\mathbf{R})\|^2 = 2 R (R - Z)$. -/
theorem altEigenStatePos_norm_sq (R : ParamVec) :
    ‖altEigenStatePos R‖ ^ 2 = 2 * ‖R‖ * (‖R‖ - R 2) := by
  rw [spinor_norm_sq_eq_re_inner, altEigenStatePos_inner_self, Complex.ofReal_re]

/-- Self-inner product $\langle W_-(\mathbf{R}) \mid W_-(\mathbf{R}) \rangle =
2 R (R + Z)$. -/
theorem altEigenStateNeg_inner_self (R : ParamVec) :
    ⟪altEigenStateNeg R, altEigenStateNeg R⟫_ℂ = ((2 * ‖R‖ * (‖R‖ + R 2) : ℝ) : ℂ) := by
  have hsq := paramRadius_sq_complex R
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, RCLike.inner_apply,
    altEigenStateNeg_zero, altEigenStateNeg_one, conj_ofReal, map_add, map_neg, map_mul, conj_I]
  push_cast
  linear_combination -hsq - (R 1 : ℂ) ^ 2 * I_sq

/-- Squared norm $\|W_-(\mathbf{R})\|^2 = 2 R (R + Z)$. -/
theorem altEigenStateNeg_norm_sq (R : ParamVec) :
    ‖altEigenStateNeg R‖ ^ 2 = 2 * ‖R‖ * (‖R‖ + R 2) := by
  rw [spinor_norm_sq_eq_re_inner, altEigenStateNeg_inner_self, Complex.ofReal_re]

/-- Orthogonality of the two alternative eigenstates:
$\langle W_+(\mathbf{R}) \mid W_-(\mathbf{R}) \rangle = 0$. -/
theorem altEigenStatePos_inner_altEigenStateNeg (R : ParamVec) :
    ⟪altEigenStatePos R, altEigenStateNeg R⟫_ℂ = 0 := by
  have hsq := paramRadius_sq_complex R
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, RCLike.inner_apply,
    altEigenStatePos_zero, altEigenStatePos_one, altEigenStateNeg_zero, altEigenStateNeg_one,
    conj_ofReal, map_sub, map_mul, conj_I]
  push_cast
  linear_combination hsq + (R 1 : ℂ) ^ 2 * I_sq

/-- Switching to $|W_+(\mathbf{R})\rangle$ moves the $E_+$ Dirac string from the negative
$Z$-axis (`diracStringPos`) to the positive $Z$-axis (`diracStringNeg`), preserving the endpoint
$(0, 0, 0)$. -/
theorem altEigenStatePos_eq_zero_iff (R : ParamVec) :
    altEigenStatePos R = 0 ↔ R ∈ diracStringNeg := by
  rw [mem_diracStringNeg_iff]
  constructor
  · intro h
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    have h1 := congr_fun (congr_arg WithLp.ofLp h) 1
    simp only [altEigenStatePos_zero, altEigenStatePos_one, PiLp.zero_apply] at h0 h1
    have hx : R 0 = 0 := by
      have := congr_arg Complex.re h0
      simpa using this
    have hy : R 1 = 0 := by
      have := congr_arg Complex.im h0
      simpa using this
    have hz : ‖R‖ - R 2 = 0 := by exact_mod_cast h1
    exact ⟨hx, hy, by linarith [norm_nonneg R]⟩
  · rintro ⟨hx, hy, hz⟩
    have hnorm : ‖R‖ = R 2 := by
      have hsq : ‖R‖ ^ 2 = R 2 ^ 2 := by
        calc
          ‖R‖ ^ 2 = R 0 ^ 2 + R 1 ^ 2 + R 2 ^ 2 := by
            rw [← paramRadius_apply, paramRadius_sq_eq]
          _ = R 2 ^ 2 := by rw [hx, hy]; ring
      nlinarith [norm_nonneg R]
    ext i
    fin_cases i
    · simp [altEigenStatePos_zero, hx, hy]
    · simp only [Fin.mk_one, altEigenStatePos_one, PiLp.zero_apply]
      exact_mod_cast (by linarith : ‖R‖ - R 2 = 0)

/-- Switching to $|W_-(\mathbf{R})\rangle$ moves the $E_-$ Dirac string from the positive
$Z$-axis (`diracStringNeg`) to the negative $Z$-axis (`diracStringPos`), preserving the endpoint
$(0, 0, 0)$. -/
theorem altEigenStateNeg_eq_zero_iff (R : ParamVec) :
    altEigenStateNeg R = 0 ↔ R ∈ diracStringPos := by
  rw [mem_diracStringPos_iff]
  constructor
  · intro h
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    have h1 := congr_fun (congr_arg WithLp.ofLp h) 1
    simp only [altEigenStateNeg_zero, altEigenStateNeg_one, PiLp.zero_apply] at h0 h1
    have hx : R 0 = 0 := by
      have hre := congr_arg Complex.re h0
      simpa using hre
    have hy : R 1 = 0 := by
      have him := congr_arg Complex.im h0
      simpa using him
    have hz : ‖R‖ + R 2 = 0 := by exact_mod_cast h1
    exact ⟨hx, hy, by linarith [norm_nonneg R]⟩
  · rintro ⟨hx, hy, hz⟩
    have hnorm : ‖R‖ = -R 2 := by
      have hsq : ‖R‖ ^ 2 = (-R 2) ^ 2 := by
        calc
          ‖R‖ ^ 2 = R 0 ^ 2 + R 1 ^ 2 + R 2 ^ 2 := by
            rw [← paramRadius_apply, paramRadius_sq_eq]
          _ = (-R 2) ^ 2 := by rw [hx, hy]; ring
      nlinarith [norm_nonneg R]
    ext i
    fin_cases i
    · simp [altEigenStateNeg_zero, hx, hy]
    · simp only [Fin.mk_one, altEigenStateNeg_one, PiLp.zero_apply]
      exact_mod_cast (by linarith : ‖R‖ + R 2 = 0)

/-- Away from `diracStringNeg`, normalizing $|W_+(\mathbf{R})\rangle$ produces a unit-norm
spinor. -/
theorem normalized_altEigenStatePos_norm {R : ParamVec} (hR : R ∉ diracStringNeg) :
    ‖((‖altEigenStatePos R‖⁻¹ : ℝ) : ℂ) • altEigenStatePos R‖ = 1 :=
  unit_smul_norm (mt (altEigenStatePos_eq_zero_iff R).mp hR)

/-- Away from `diracStringNeg`, the normalized alternative $E_+$ eigenstate is everywhere
nonzero. -/
theorem normalized_altEigenStatePos_ne_zero {R : ParamVec} (hR : R ∉ diracStringNeg) :
    ((‖altEigenStatePos R‖⁻¹ : ℝ) : ℂ) • altEigenStatePos R ≠ 0 :=
  unit_smul_ne_zero (mt (altEigenStatePos_eq_zero_iff R).mp hR)

/-- Away from `diracStringNeg`, the normalized alternative $E_+$ eigenstate has unit norm and
satisfies the $E_+$ eigenvalue equation. -/
theorem normalized_altEigenStatePos_eigenvector {R : ParamVec} (hR : R ∉ diracStringNeg) :
    ‖((‖altEigenStatePos R‖⁻¹ : ℝ) : ℂ) • altEigenStatePos R‖ = 1 ∧
      actSpinor (diracHam R) (((‖altEigenStatePos R‖⁻¹ : ℝ) : ℂ) • altEigenStatePos R) =
        (eigenEnergyPos R : ℂ) • (((‖altEigenStatePos R‖⁻¹ : ℝ) : ℂ) • altEigenStatePos R) :=
  ⟨normalized_altEigenStatePos_norm hR,
    by rw [actSpinor_smul, diracHam_mulVec_altEigenStatePos, smul_comm]⟩

/-- Away from `diracStringPos`, normalizing $|W_-(\mathbf{R})\rangle$ produces a unit-norm
spinor. -/
theorem normalized_altEigenStateNeg_norm {R : ParamVec} (hR : R ∉ diracStringPos) :
    ‖((‖altEigenStateNeg R‖⁻¹ : ℝ) : ℂ) • altEigenStateNeg R‖ = 1 :=
  unit_smul_norm (mt (altEigenStateNeg_eq_zero_iff R).mp hR)

/-- Away from `diracStringPos`, the normalized alternative $E_-$ eigenstate is everywhere
nonzero. -/
theorem normalized_altEigenStateNeg_ne_zero {R : ParamVec} (hR : R ∉ diracStringPos) :
    ((‖altEigenStateNeg R‖⁻¹ : ℝ) : ℂ) • altEigenStateNeg R ≠ 0 :=
  unit_smul_ne_zero (mt (altEigenStateNeg_eq_zero_iff R).mp hR)

/-- Away from `diracStringPos`, the normalized alternative $E_-$ eigenstate has unit norm and
satisfies the $E_-$ eigenvalue equation. -/
theorem normalized_altEigenStateNeg_eigenvector {R : ParamVec} (hR : R ∉ diracStringPos) :
    ‖((‖altEigenStateNeg R‖⁻¹ : ℝ) : ℂ) • altEigenStateNeg R‖ = 1 ∧
      actSpinor (diracHam R) (((‖altEigenStateNeg R‖⁻¹ : ℝ) : ℂ) • altEigenStateNeg R) =
        (eigenEnergyNeg R : ℂ) • (((‖altEigenStateNeg R‖⁻¹ : ℝ) : ℂ) • altEigenStateNeg R) :=
  ⟨normalized_altEigenStateNeg_norm hR,
    by rw [actSpinor_smul, diracHam_mulVec_altEigenStateNeg, smul_comm]⟩

/-- Algebraic gauge relation between $|W_+(\mathbf{R})\rangle$ and $|V_+(\mathbf{R})\rangle$:
$(X + iY)|W_+(\mathbf{R})\rangle = (R - Z)|V_+(\mathbf{R})\rangle$. -/
theorem altEigenStatePos_smul_relation (R : ParamVec) :
    ((R 0 : ℂ) + (R 1 : ℂ) * Complex.I) • altEigenStatePos R =
      ((‖R‖ - R 2 : ℝ) : ℂ) • eigenStatePos R := by
  have hsq := paramRadius_sq_complex R
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.smul_apply, altEigenStatePos_zero, eigenStatePos_zero,
      smul_eq_mul]
    push_cast
    linear_combination -hsq - (R 1 : ℂ) ^ 2 * I_sq
  · simp only [Fin.mk_one, PiLp.smul_apply, altEigenStatePos_one, eigenStatePos_one, smul_eq_mul]
    push_cast
    ring

/-- Algebraic gauge relation between $|W_-(\mathbf{R})\rangle$ and $|V_-(\mathbf{R})\rangle$:
$(X + iY)|W_-(\mathbf{R})\rangle = (R + Z)|V_-(\mathbf{R})\rangle$. -/
theorem altEigenStateNeg_smul_relation (R : ParamVec) :
    ((R 0 : ℂ) + (R 1 : ℂ) * Complex.I) • altEigenStateNeg R =
      ((‖R‖ + R 2 : ℝ) : ℂ) • eigenStateNeg R := by
  have hsq := paramRadius_sq_complex R
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.smul_apply, altEigenStateNeg_zero, eigenStateNeg_zero,
      smul_eq_mul]
    push_cast
    linear_combination hsq + (R 1 : ℂ) ^ 2 * I_sq
  · simp only [Fin.mk_one, PiLp.smul_apply, altEigenStateNeg_one, eigenStateNeg_one, smul_eq_mul]
    push_cast
    ring

private lemma add_I_mul_ne_zero_of_not_mem_zAxis {R : ParamVec} (hR : R ∉ zAxis) :
    (R 0 : ℂ) + (R 1 : ℂ) * Complex.I ≠ 0 := by
  intro h0
  apply hR
  rw [mem_zAxis_iff]
  refine ⟨?_, ?_⟩
  · have := congr_arg Complex.re h0
    simpa using this
  · have := congr_arg Complex.im h0
    simpa using this

/-- Off the $Z$-axis, $|W_+(\mathbf{R})\rangle$ equals $|V_+(\mathbf{R})\rangle$ scaled by the
explicit gauge factor $(R - Z)/(X + iY)$. -/
theorem altEigenStatePos_eq_gauge_smul {R : ParamVec} (hR : R ∉ zAxis) :
    altEigenStatePos R =
      (((‖R‖ - R 2 : ℝ) : ℂ) / ((R 0 : ℂ) + (R 1 : ℂ) * Complex.I)) • eigenStatePos R := by
  have hne : (R 0 : ℂ) + (R 1 : ℂ) * Complex.I ≠ 0 := add_I_mul_ne_zero_of_not_mem_zAxis hR
  rw [div_eq_inv_mul, mul_smul, ← altEigenStatePos_smul_relation R, inv_smul_smul₀ hne]

/-- Off the $Z$-axis, $|V_+(\mathbf{R})\rangle$ equals $|W_+(\mathbf{R})\rangle$ scaled by the
reciprocal gauge factor $(X + iY)/(R - Z)$. -/
theorem eigenStatePos_eq_gauge_smul {R : ParamVec} (hR : R ∉ zAxis) :
    eigenStatePos R =
      (((R 0 : ℂ) + (R 1 : ℂ) * Complex.I) / ((‖R‖ - R 2 : ℝ) : ℂ)) • altEigenStatePos R := by
  have hsub : 0 < paramRadius R - R 2 :=
    paramRadius_sub_z_pos (fun h ↦ hR (by rw [mem_zAxis_iff]; exact ⟨h.1, h.2.1⟩))
  have hne : ((‖R‖ - R 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by simpa [paramRadius_apply] using hsub.ne')
  rw [div_eq_inv_mul, mul_smul, altEigenStatePos_smul_relation R, inv_smul_smul₀ hne]

/-- Off the $Z$-axis, $|W_-(\mathbf{R})\rangle$ equals $|V_-(\mathbf{R})\rangle$ scaled by the
explicit gauge factor $(R + Z)/(X + iY)$. -/
theorem altEigenStateNeg_eq_gauge_smul {R : ParamVec} (hR : R ∉ zAxis) :
    altEigenStateNeg R =
      (((‖R‖ + R 2 : ℝ) : ℂ) / ((R 0 : ℂ) + (R 1 : ℂ) * Complex.I)) • eigenStateNeg R := by
  have hne : (R 0 : ℂ) + (R 1 : ℂ) * Complex.I ≠ 0 := add_I_mul_ne_zero_of_not_mem_zAxis hR
  rw [div_eq_inv_mul, mul_smul, ← altEigenStateNeg_smul_relation R, inv_smul_smul₀ hne]

/-- Off the $Z$-axis, $|V_-(\mathbf{R})\rangle$ equals $|W_-(\mathbf{R})\rangle$ scaled by the
reciprocal gauge factor $(X + iY)/(R + Z)$. -/
theorem eigenStateNeg_eq_gauge_smul {R : ParamVec} (hR : R ∉ zAxis) :
    eigenStateNeg R =
      (((R 0 : ℂ) + (R 1 : ℂ) * Complex.I) / ((‖R‖ + R 2 : ℝ) : ℂ)) • altEigenStateNeg R := by
  have hadd : 0 < paramRadius R + R 2 :=
    paramRadius_add_z_pos (fun h ↦ hR (by rw [mem_zAxis_iff]; exact ⟨h.1, h.2.1⟩))
  have hne : ((‖R‖ + R 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by simpa [paramRadius_apply] using hadd.ne')
  rw [div_eq_inv_mul, mul_smul, altEigenStateNeg_smul_relation R, inv_smul_smul₀ hne]

/-! ### 5. Modified Multi-Monopole Hamiltonians (Fig. 4, Sec. 4) -/

private lemma eigenvalues₀_congr {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (k : Fin (Fintype.card (Fin 2))) :
    hA.eigenvalues₀ k = hB.eigenvalues₀ k := by
  subst h
  rfl

/-- Any mapped Hamiltonian $H_f(\mathbf{R}) = H(f(\mathbf{R}))$ is Hermitian. -/
theorem mappedDiracHam_isHermitian (f : ParamVec → ParamVec) (R : ParamVec) :
    (mappedDiracHam f R).IsHermitian := by
  rw [mappedDiracHam_def]
  exact diracHam_isHermitian (f R)

/-- $|V_+(f(\mathbf{R}))\rangle$ is an $E_+(f(\mathbf{R}))$-eigenstate of $H_f(\mathbf{R})$. -/
theorem mappedDiracHam_mulVec_eigenStatePos (f : ParamVec → ParamVec) (R : ParamVec) :
    actSpinor (mappedDiracHam f R) (eigenStatePos (f R)) =
      (eigenEnergyPos (f R) : ℂ) • eigenStatePos (f R) := by
  rw [mappedDiracHam_def]
  exact diracHam_mulVec_eigenStatePos (f R)

/-- $|V_-(f(\mathbf{R}))\rangle$ is an $E_-(f(\mathbf{R}))$-eigenstate of $H_f(\mathbf{R})$. -/
theorem mappedDiracHam_mulVec_eigenStateNeg (f : ParamVec → ParamVec) (R : ParamVec) :
    actSpinor (mappedDiracHam f R) (eigenStateNeg (f R)) =
      (eigenEnergyNeg (f R) : ℂ) • eigenStateNeg (f R) := by
  rw [mappedDiracHam_def]
  exact diracHam_mulVec_eigenStateNeg (f R)

/-- Upper ordered eigenvalue of $H_f(\mathbf{R})$ equals $E_+(f(\mathbf{R}))$. -/
theorem mappedDiracHam_eigenvalues₀_zero (f : ParamVec → ParamVec) (R : ParamVec) :
    (mappedDiracHam_isHermitian f R).eigenvalues₀ 0 = eigenEnergyPos (f R) :=
  (eigenvalues₀_congr (mappedDiracHam_def f R) _ (diracHam_isHermitian (f R)) 0).trans
    (diracHam_eigenvalues₀_zero (f R))

/-- Lower ordered eigenvalue of $H_f(\mathbf{R})$ equals $E_-(f(\mathbf{R}))$. -/
theorem mappedDiracHam_eigenvalues₀_one (f : ParamVec → ParamVec) (R : ParamVec) :
    (mappedDiracHam_isHermitian f R).eigenvalues₀ 1 = eigenEnergyNeg (f R) :=
  (eigenvalues₀_congr (mappedDiracHam_def f R) _ (diracHam_isHermitian (f R)) 1).trans
    (diracHam_eigenvalues₀_one (f R))

/-- Energy degeneracy of $H_f(\mathbf{R})$ holds iff $f(\mathbf{R}) = 0$. -/
theorem mappedDiracHam_degeneracy_iff (f : ParamVec → ParamVec) (R : ParamVec) :
    eigenEnergyPos (f R) = eigenEnergyNeg (f R) ↔ f R = 0 :=
  eigenEnergy_degeneracy_iff (f R)

/-- For the double-monopole parameter map $(X, Y, Z) \mapsto (X, Y, Z^2 - Z_0^2)$, energy
degeneracy occurs at $(0, 0, \pm Z_0)$. -/
theorem doubleMonopole_degeneracy_iff (z₀ : ℝ) (R : ParamVec) :
    eigenEnergyPos (doubleMonopoleMap z₀ R) = eigenEnergyNeg (doubleMonopoleMap z₀ R) ↔
      R 0 = 0 ∧ R 1 = 0 ∧ (R 2 = z₀ ∨ R 2 = -z₀) := by
  rw [mappedDiracHam_degeneracy_iff]
  constructor
  · intro h
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    have h1 := congr_fun (congr_arg WithLp.ofLp h) 1
    have h2 := congr_fun (congr_arg WithLp.ofLp h) 2
    simp only [doubleMonopoleMap_zero, doubleMonopoleMap_one, doubleMonopoleMap_two,
      PiLp.zero_apply] at h0 h1 h2
    exact ⟨h0, h1, sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h2)⟩
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i
    · simp [doubleMonopoleMap_zero, h0]
    · simp [doubleMonopoleMap_one, h1]
    · simp [doubleMonopoleMap_two, sq_eq_sq_iff_eq_or_eq_neg.mpr h2]

/-- For the double-monopole Hamiltonian, the $E_+$ nodal line is the finite segment
$\{(0, 0, Z) \mid Z^2 \le Z_0^2\}$ connecting $(0, 0, -Z_0)$ and $(0, 0, Z_0)$. -/
theorem doubleMonopole_diracStringPos_iff (z₀ : ℝ) (R : ParamVec) :
    eigenStatePos (doubleMonopoleMap z₀ R) = 0 ↔ R 0 = 0 ∧ R 1 = 0 ∧ R 2 ^ 2 ≤ z₀ ^ 2 := by
  rw [eigenStatePos_eq_zero_iff, mem_diracStringPos_iff, doubleMonopoleMap_zero,
    doubleMonopoleMap_one, doubleMonopoleMap_two, sub_nonpos]

/-- For the double-monopole Hamiltonian, the $E_-$ nodal locus consists of the outer rays
$\{(0, 0, Z) \mid Z_0^2 \le Z^2\}$ along the $Z$-axis. -/
theorem doubleMonopole_diracStringNeg_iff (z₀ : ℝ) (R : ParamVec) :
    eigenStateNeg (doubleMonopoleMap z₀ R) = 0 ↔ R 0 = 0 ∧ R 1 = 0 ∧ z₀ ^ 2 ≤ R 2 ^ 2 := by
  rw [eigenStateNeg_eq_zero_iff, mem_diracStringNeg_iff, doubleMonopoleMap_zero,
    doubleMonopoleMap_one, doubleMonopoleMap_two, sub_nonneg]

/-- Double-monopole degeneracy benchmark at $Z_0 = 1/2$: monopoles sit at $(0, 0, \pm 1/2)$. -/
theorem doubleMonopole_benchmark_degeneracy_iff (R : ParamVec) :
    eigenEnergyPos (doubleMonopoleMap (1 / 2) R) =
        eigenEnergyNeg (doubleMonopoleMap (1 / 2) R) ↔
      R 0 = 0 ∧ R 1 = 0 ∧ (R 2 = 1 / 2 ∨ R 2 = -(1 / 2)) :=
  doubleMonopole_degeneracy_iff (1 / 2) R

/-- Double-monopole $E_+$ nodal segment benchmark at $Z_0 = 1/2$: $-1/2 \le Z \le 1/2$ on the
$Z$-axis. -/
theorem doubleMonopole_benchmark_diracStringPos_iff (R : ParamVec) :
    eigenStatePos (doubleMonopoleMap (1 / 2) R) = 0 ↔
      R 0 = 0 ∧ R 1 = 0 ∧ -(1 / 2 : ℝ) ≤ R 2 ∧ R 2 ≤ 1 / 2 := by
  rw [doubleMonopole_diracStringPos_iff]
  have hiff : R 2 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 ↔ -(1 / 2 : ℝ) ≤ R 2 ∧ R 2 ≤ 1 / 2 := by
    rw [← abs_le]
    constructor <;> intro h
    · exact (sq_le_sq.mp h).trans_eq (abs_of_nonneg (by norm_num))
    · exact sq_le_sq.mpr (h.trans_eq (abs_of_nonneg (by norm_num)).symm)
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ hiff

/-- Double-monopole $E_-$ Dirac strings benchmark at $Z_0 = 1/2$: outer rays $1/2 \le |Z|$ on the
$Z$-axis. -/
theorem doubleMonopole_benchmark_diracStringNeg_iff (R : ParamVec) :
    eigenStateNeg (doubleMonopoleMap (1 / 2) R) = 0 ↔
      R 0 = 0 ∧ R 1 = 0 ∧ (1 / 2 : ℝ) ≤ |R 2| := by
  rw [doubleMonopole_diracStringNeg_iff]
  have hiff : (1 / 2 : ℝ) ^ 2 ≤ R 2 ^ 2 ↔ (1 / 2 : ℝ) ≤ |R 2| := by
    constructor <;> intro h
    · exact (abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.trans_le (sq_le_sq.mp h)
    · exact sq_le_sq.mpr ((abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_le h)
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ hiff

/-- For the triple-monopole parameter map $(X, Y, Z) \mapsto ((X - X_1)(X - X_2)(X - X_3), Y, Z)$,
energy degeneracy occurs at $(X_k, 0, 0)$ for $k = 1, 2, 3$. -/
theorem tripleMonopole_degeneracy_iff (x₁ x₂ x₃ : ℝ) (R : ParamVec) :
    eigenEnergyPos (tripleMonopoleMap x₁ x₂ x₃ R) =
        eigenEnergyNeg (tripleMonopoleMap x₁ x₂ x₃ R) ↔
      (R 0 = x₁ ∨ R 0 = x₂ ∨ R 0 = x₃) ∧ R 1 = 0 ∧ R 2 = 0 := by
  rw [mappedDiracHam_degeneracy_iff]
  constructor
  · intro h
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    have h1 := congr_fun (congr_arg WithLp.ofLp h) 1
    have h2 := congr_fun (congr_arg WithLp.ofLp h) 2
    simp only [tripleMonopoleMap_zero, tripleMonopoleMap_one, tripleMonopoleMap_two,
      PiLp.zero_apply, mul_eq_zero, sub_eq_zero] at h0 h1 h2
    refine ⟨?_, h1, h2⟩
    rcases h0 with (h01 | h02) | h03
    · exact Or.inl h01
    · exact Or.inr (Or.inl h02)
    · exact Or.inr (Or.inr h03)
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i
    · simp only [PiLp.zero_apply]
      rcases h0 with rfl | rfl | rfl <;> simp
    · simp [tripleMonopoleMap_one, h1]
    · simp [tripleMonopoleMap_two, h2]

/-- For the triple-monopole Hamiltonian, the $E_+$ Dirac strings are the three downward vertical
rays $\{(X_k, 0, Z) \mid Z \le 0\}$ for $k = 1, 2, 3$. -/
theorem tripleMonopole_diracStringPos_iff (x₁ x₂ x₃ : ℝ) (R : ParamVec) :
    eigenStatePos (tripleMonopoleMap x₁ x₂ x₃ R) = 0 ↔
      (R 0 = x₁ ∨ R 0 = x₂ ∨ R 0 = x₃) ∧ R 1 = 0 ∧ R 2 ≤ 0 := by
  rw [eigenStatePos_eq_zero_iff, mem_diracStringPos_iff, tripleMonopoleMap_zero,
    tripleMonopoleMap_one, tripleMonopoleMap_two]
  simp [mul_eq_zero, sub_eq_zero, or_assoc]

/-- For the triple-monopole Hamiltonian, the $E_-$ Dirac strings are the three upward vertical
rays $\{(X_k, 0, Z) \mid 0 \le Z\}$ for $k = 1, 2, 3$. -/
theorem tripleMonopole_diracStringNeg_iff (x₁ x₂ x₃ : ℝ) (R : ParamVec) :
    eigenStateNeg (tripleMonopoleMap x₁ x₂ x₃ R) = 0 ↔
      (R 0 = x₁ ∨ R 0 = x₂ ∨ R 0 = x₃) ∧ R 1 = 0 ∧ 0 ≤ R 2 := by
  rw [eigenStateNeg_eq_zero_iff, mem_diracStringNeg_iff, tripleMonopoleMap_zero,
    tripleMonopoleMap_one, tripleMonopoleMap_two]
  simp [mul_eq_zero, sub_eq_zero, or_assoc]

/-- Triple-monopole degeneracy benchmark at $X_1 = -1/2, X_2 = 1/5, X_3 = 4/5$: monopoles sit
at $(-1/2, 0, 0)$, $(1/5, 0, 0)$, and $(4/5, 0, 0)$. -/
theorem tripleMonopole_benchmark_degeneracy_iff (R : ParamVec) :
    eigenEnergyPos (tripleMonopoleMap (-(1 / 2)) (1 / 5) (4 / 5) R) =
        eigenEnergyNeg (tripleMonopoleMap (-(1 / 2)) (1 / 5) (4 / 5) R) ↔
      (R 0 = -(1 / 2) ∨ R 0 = 1 / 5 ∨ R 0 = 4 / 5) ∧ R 1 = 0 ∧ R 2 = 0 :=
  tripleMonopole_degeneracy_iff (-(1 / 2)) (1 / 5) (4 / 5) R

/-- Triple-monopole $E_+$ Dirac strings benchmark: three downward rays at
$X \in \{-1/2, 1/5, 4/5\}$, $Y = 0$, $Z \le 0$. -/
theorem tripleMonopole_benchmark_diracStringPos_iff (R : ParamVec) :
    eigenStatePos (tripleMonopoleMap (-(1 / 2)) (1 / 5) (4 / 5) R) = 0 ↔
      (R 0 = -(1 / 2) ∨ R 0 = 1 / 5 ∨ R 0 = 4 / 5) ∧ R 1 = 0 ∧ R 2 ≤ 0 :=
  tripleMonopole_diracStringPos_iff (-(1 / 2)) (1 / 5) (4 / 5) R

/-- Triple-monopole $E_-$ Dirac strings benchmark: three upward rays at
$X \in \{-1/2, 1/5, 4/5\}$, $Y = 0$, $0 \le Z$. -/
theorem tripleMonopole_benchmark_diracStringNeg_iff (R : ParamVec) :
    eigenStateNeg (tripleMonopoleMap (-(1 / 2)) (1 / 5) (4 / 5) R) = 0 ↔
      (R 0 = -(1 / 2) ∨ R 0 = 1 / 5 ∨ R 0 = 4 / 5) ∧ R 1 = 0 ∧ 0 ≤ R 2 :=
  tripleMonopole_diracStringNeg_iff (-(1 / 2)) (1 / 5) (4 / 5) R

/-- Energy degeneracy points of $H(\mathbf{R})$ are always zeros of both eigenstates
$|V_+(\mathbf{R})\rangle$ and $|V_-(\mathbf{R})\rangle$. -/
theorem degen_implies_eigenState_zero {R : ParamVec}
    (hdeg : eigenEnergyPos R = eigenEnergyNeg R) :
    eigenStatePos R = 0 ∧ eigenStateNeg R = 0 := by
  have hR : R = 0 := (eigenEnergy_degeneracy_iff R).mp hdeg
  subst hR
  exact ⟨(eigenStatePos_eq_zero_iff 0).mpr zero_mem_diracStringPos,
    (eigenStateNeg_eq_zero_iff 0).mpr zero_mem_diracStringNeg⟩

/-- Energy degeneracy points of any mapped Hamiltonian $H_f(\mathbf{R})$ are always zeros of
both $|V_+(f(\mathbf{R}))\rangle$ and $|V_-(f(\mathbf{R}))\rangle$. -/
theorem mapped_degen_implies_eigenState_zero {f : ParamVec → ParamVec} {R : ParamVec}
    (hdeg : eigenEnergyPos (f R) = eigenEnergyNeg (f R)) :
    eigenStatePos (f R) = 0 ∧ eigenStateNeg (f R) = 0 :=
  degen_implies_eigenState_zero hdeg

/-- Zeros of $|V_+(\mathbf{R})\rangle$ need not be energy degeneracy points (witnessed along the
Dirac string at $(0, 0, -1)$). -/
theorem exists_eigenState_zero_nondegenerate :
    ∃ R : ParamVec, eigenStatePos R = 0 ∧ eigenEnergyPos R ≠ eigenEnergyNeg R := by
  refine ⟨WithLp.toLp 2 ![0, 0, -1], ?_, ?_⟩
  · rw [eigenStatePos_eq_zero_iff, mem_diracStringPos_iff]
    norm_num
  · refine diracStringPos_nondegenerate_ne_zero ?_ ?_
    · rw [mem_diracStringPos_iff]
      norm_num
    · intro h0
      have h2 := congr_fun (congr_arg WithLp.ofLp h0) 2
      norm_num at h2

/-- Zeros of $|V_-(\mathbf{R})\rangle$ need not be energy degeneracy points (witnessed along the
Dirac string at $(0, 0, 1)$). -/
theorem exists_eigenStateNeg_zero_nondegenerate :
    ∃ R : ParamVec, eigenStateNeg R = 0 ∧ eigenEnergyPos R ≠ eigenEnergyNeg R := by
  refine ⟨WithLp.toLp 2 ![0, 0, 1], ?_, ?_⟩
  · rw [eigenStateNeg_eq_zero_iff, mem_diracStringNeg_iff]
    norm_num
  · intro hdeg
    have h0 := (eigenEnergy_degeneracy_iff _).mp hdeg
    have h2 := congr_fun (congr_arg WithLp.ofLp h0) 2
    norm_num at h2

end Papers.arxiv_2409_02144
