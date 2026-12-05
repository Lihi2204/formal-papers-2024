module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kalev, Itay Hen, "A simple quantum
   simulation algorithm with near-optimal precision scaling", arXiv:2412.10667,
   https://arxiv.org/abs/2412.10667, DOI: https://doi.org/10.1088/2058-9565/ae075a. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Papers.arxiv_2412_10667.LCU

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physical Examples and Non-Degenerate Witnesses (Section 4)

This module formalizes Section 4 of Kalev–Hen (*A simple quantum simulation algorithm with
near-optimal precision scaling*, `arXiv:2412.10667`), demonstrating the PMR decomposition and
scaling advantages on two physical models, and provides unconditional non-degenerate joint
witnesses instantiating the headline PMR/LCU/OAA simulation theorems:

- **Section 4.1 (Rydberg atom Hamiltonian, Eq. `eq:ryd`)**: exact PMR decomposition with `M = N`
  off-diagonal terms `P_i = X_i`, `D_i = (Ω_i / 2) I`, off-diagonal norm `Γ = (1 / 2) ∑ |Ω_i|`
  independent of detuning `δ` and van der Waals couplings `V_{ij}`, yielding `M Γ = O(N^2)`.
  Also includes `counterexample_rydberg_factor_two` documenting the omitted `1 / 2` in
  `D_i = Ω_i I` on line 454 of `main.tex`.
- **Section 4.2 (Dipolar fermions in optical lattices, Eq. `eq:dfol`)**: Jordan–Wigner
  transformation (`c_{jσ} = (∏_{k<j} Z_{kσ}) (X_{jσ} - i Y_{jσ}) / 2`,
  `c†_{jσ} c_{jσ} = (I + Z_{jσ}) / 2`), same-spin canonical anticommutation relations, exact
  hopping PMR identity (`dipolarHoppingDiag * X_{iσ} X_{jσ}`),
  exact `M = 2 E` and `Γ = 2 E |t_h|` independent of `U` and `C_dd`, yielding `M Γ = O(E^2)`.
  Also includes `counterexample_jw_hopping_printed` documenting the missing `(I - Z_i Z_j)` factor
  on line 495 of `main.tex`.
- **Unconditional non-degenerate witnesses**: concrete `N = 2` Rydberg and `N = 2` dipolar fermion
  models satisfying all hypotheses of `pmr_lcu_oaa_simulation_accuracy` and
  `zdep_lcu_block_encoding` with non-commuting diagonal and off-diagonal parts.
-/

namespace Papers.arxiv_2412_10667

public section

open Cslib.Quantum Cslib.BitString
open scoped Matrix Matrix.Norms.L2Operator

/-! ### Bit-flip permutations and single-qubit Pauli operators -/

private theorem dotProduct_piSingle {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k : κ) (v : κ → Bool) :
    Pi.single (M := fun _ : κ ↦ Bool) k true ⬝ᵥ v = v k := by
  rw [dotProduct, Finset.sum_eq_single k]
  · rw [Pi.single_eq_same]; cases v k <;> decide
  · intro x _ hx
    rw [Pi.single_eq_of_ne hx]
    exact zero_mul _
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem dotProduct_piSingle_right {κ : Type*} [Fintype κ] [DecidableEq κ]
    (v : κ → Bool) (k : κ) :
    v ⬝ᵥ Pi.single (M := fun _ : κ ↦ Bool) k true = v k := by
  rw [dotProduct_comm, dotProduct_piSingle]

private theorem add_piSingle_apply_same {κ : Type*} [DecidableEq κ] (y : κ → Bool) (k : κ) :
    (y + Pi.single (M := fun _ : κ ↦ Bool) k true) k = !(y k) := by
  rw [Pi.add_apply, Pi.single_eq_same]
  cases y k <;> decide

private theorem add_piSingle_apply_ne {κ : Type*} [DecidableEq κ] (y : κ → Bool) {k j : κ}
    (hjk : j ≠ k) :
    (y + Pi.single (M := fun _ : κ ↦ Bool) k true) j = y j := by
  rw [Pi.add_apply, Pi.single_eq_of_ne hjk]
  cases y j <;> decide

/-- Bit-flip involution `z ↦ z + a` on bitstrings `κ → Bool` (XOR with `a`). -/
def bitFlipPerm {κ : Type*} (a : κ → Bool) : Equiv.Perm (κ → Bool) where
  toFun z := z + a
  invFun z := z + a
  left_inv z := Cslib.BitString.add_cancel_right z a
  right_inv z := Cslib.BitString.add_cancel_right z a

theorem bitFlipPerm_apply {κ : Type*} (a z : κ → Bool) :
    bitFlipPerm a z = z + a := by
  rfl

/-- `permMatrix (bitFlipPerm a)` coincides with `Cslib.Quantum.pauliXPow a`. -/
theorem permMatrix_bitFlipPerm {κ : Type*} [Fintype κ] (a : κ → Bool) :
    permMatrix (bitFlipPerm a) = pauliXPow a := by
  classical
  ext y z
  rw [permMatrix_apply, pauliXPow_apply, bitFlipPerm_apply]
  have hiff : y = z + a ↔ z = y + a := by
    constructor <;> intro h <;> subst h
    · exact (Cslib.BitString.add_cancel_right z a).symm
    · exact (Cslib.BitString.add_cancel_right y a).symm
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 (hiff.mp h1.symm)).elim
  · exact (h1 (hiff.mpr h2).symm).elim
  · rfl

/-- Single-qubit Pauli `X` on qubit `k : κ`. -/
def qubitX {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ) :
    Matrix (κ → Bool) (κ → Bool) ℂ :=
  pauliXPow (Pi.single k true)

/-- Single-qubit Pauli `Z` on qubit `k : κ`. -/
noncomputable def qubitZ {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ) :
    Matrix (κ → Bool) (κ → Bool) ℂ :=
  pauliZPow (Pi.single k true)

/-- Single-qubit Pauli `Y = -i Z X` on qubit `k : κ`. -/
noncomputable def qubitY {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ) :
    Matrix (κ → Bool) (κ → Bool) ℂ :=
  (-Complex.I) • (qubitZ k * qubitX k)

/-- Rydberg/Jordan–Wigner occupation eigenvalue `(1 + signVal b) / 2` (`1` on `false`, `0` on
`true`). -/
noncomputable def occVal (b : Bool) : ℝ :=
  (1 + signVal b) / 2

/-- Single-qubit number operator `n_k = (1 + Z_k) / 2` (Eq. `eq:ryd`, line 448; JWT line 474). -/
noncomputable def qubitNumberOp {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ) :
    Matrix (κ → Bool) (κ → Bool) ℂ :=
  ((2 : ℂ)⁻¹) • ((1 : Matrix (κ → Bool) (κ → Bool) ℂ) + qubitZ k)

theorem qubitZ_eq_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ) :
    qubitZ k = Matrix.diagonal fun z : κ → Bool ↦ (signVal (z k) : ℂ) := by
  ext y z
  rw [qubitZ, pauliZPow_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    rw [dotProduct_piSingle]
  · rfl

theorem qubitNumberOp_eq_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ) :
    qubitNumberOp k = Matrix.diagonal fun z : κ → Bool ↦ (occVal (z k) : ℂ) := by
  ext y z
  rw [qubitNumberOp, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, qubitZ_eq_diagonal,
    Matrix.diagonal_apply, Matrix.diagonal_apply, smul_eq_mul, occVal]
  split_ifs with h
  · push_cast; ring
  · ring

theorem qubitX_isHermitian {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ) :
    (qubitX k).IsHermitian :=
  pauliXPow_isHermitian (Pi.single k true)

theorem qubitZ_isHermitian {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ) :
    (qubitZ k).IsHermitian :=
  pauliZPow_isHermitian (Pi.single k true)

theorem qubitZ_mul_qubitX_self {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ) :
    qubitZ k * qubitX k = -(qubitX k * qubitZ k) := by
  rw [qubitZ, qubitX, pauliZPow_mul_pauliXPow, dotProduct_piSingle, Pi.single_eq_same, signVal_true]
  simp

theorem qubitZ_mul_qubitX_of_ne {κ : Type*} [Fintype κ] [DecidableEq κ] {j k : κ} (hjk : j ≠ k) :
    qubitZ j * qubitX k = qubitX k * qubitZ j := by
  rw [qubitZ, qubitX, pauliZPow_mul_pauliXPow, dotProduct_piSingle, Pi.single_eq_of_ne hjk.symm]
  have h0 : (0 : Bool) = false := rfl
  rw [h0, signVal_false]
  simp

theorem qubitY_isHermitian {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ) :
    (qubitY k).IsHermitian := by
  unfold Matrix.IsHermitian qubitY
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, (qubitX_isHermitian k).eq,
    (qubitZ_isHermitian k).eq]
  have hZX : qubitX k * qubitZ k = -(qubitZ k * qubitX k) := by
    rw [qubitZ_mul_qubitX_self, neg_neg]
  rw [hZX, smul_neg]
  simp

/-! ### Section 4.1: The Rydberg atom Hamiltonian (Eq. `eq:ryd`) -/

/-- Van der Waals coupling `V_{ij} = C_6 / ‖r_i - r_j‖^6` (Section 4.1, Eq. `eq:ryd`). -/
noncomputable def rydbergVdW {N : ℕ} (C6 : ℝ) (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (i j : Fin N) : ℝ :=
  C6 / ‖r i - r j‖ ^ 6

/-- The `N`-atom Rydberg Hamiltonian (Section 4.1, Eq. `eq:ryd`):
`H_Ryd = (1/2) ∑_i (Ω_i X_i - δ Z_i) + ∑_{i < j} V_{ij} n_i n_j`. -/
noncomputable def rydbergHamiltonian {N : ℕ} (Ω : Fin N → ℝ) (δ : ℝ) (V : Fin N → Fin N → ℝ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  ((2 : ℂ)⁻¹) • ∑ i : Fin N, ((Ω i : ℂ) • qubitX i - (δ : ℂ) • qubitZ i) +
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
      (V i j : ℂ) • (qubitNumberOp i * qubitNumberOp j)

/-- Exact PMR representation of the `N`-atom Rydberg Hamiltonian (Section 4.1, repaired with the
exact `1 / 2` factor in `D_i = (Ω_i / 2) I`). -/
noncomputable def rydbergPMR {N : ℕ} (Ω : Fin N → ℝ) (δ : ℝ) (V : Fin N → Fin N → ℝ) :
    PMRHamiltonian (Fin N → Bool) N where
  diag0 z :=
    -(δ / 2) * ∑ i : Fin N, signVal (z i) +
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), V i j * (occVal (z i) * occVal (z j))
  diagOff i _ := ((Ω i / 2 : ℝ) : ℂ)
  perm i := bitFlipPerm (Pi.single i true)

/-- **Exact Rydberg PMR identity** (Section 4.1, Eq. `eq:ryd`):
`(rydbergPMR Ω δ V).matrix = rydbergHamiltonian Ω δ V`. -/
theorem rydbergPMR_matrix_eq {N : ℕ} (Ω : Fin N → ℝ) (δ : ℝ) (V : Fin N → Fin N → ℝ) :
    (rydbergPMR Ω δ V).matrix = rydbergHamiltonian Ω δ V := by
  rw [PMRHamiltonian.matrix_eq_sum]
  unfold rydbergHamiltonian
  have hdiag : Matrix.diagonal (fun z : Fin N → Bool ↦ ((rydbergPMR Ω δ V).diag0 z : ℂ)) =
      ((2 : ℂ)⁻¹) • ∑ i : Fin N, -((δ : ℂ) • qubitZ i) +
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
          (V i j : ℂ) • (qubitNumberOp i * qubitNumberOp j) := by
    simp_rw [qubitZ_eq_diagonal, qubitNumberOp_eq_diagonal, Matrix.diagonal_mul_diagonal]
    ext y z
    simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.neg_apply, smul_eq_mul]
    split_ifs with h
    · subst h
      dsimp [rydbergPMR]
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
        Complex.ofReal_ofNat, Complex.ofReal_sum]
      congr 1
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    · simp
  have hoff : ∑ i : Fin N, Matrix.diagonal ((rydbergPMR Ω δ V).diagOff i) *
        permMatrix ((rydbergPMR Ω δ V).perm i) =
      ((2 : ℂ)⁻¹) • ∑ i : Fin N, (Ω i : ℂ) • qubitX i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [rydbergPMR]
    rw [permMatrix_bitFlipPerm]
    change Matrix.diagonal (fun _ ↦ ((Ω i / 2 : ℝ) : ℂ)) * qubitX i = _
    ext y z
    simp only [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  rw [hdiag, hoff]
  have hsub : ∑ i : Fin N, ((Ω i : ℂ) • qubitX i - (δ : ℂ) • qubitZ i) =
      (∑ i : Fin N, (Ω i : ℂ) • qubitX i) + ∑ i : Fin N, -((δ : ℂ) • qubitZ i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ sub_eq_add_neg _ _
  rw [hsub, smul_add]
  abel

theorem rydbergPMR_isHermitian {N : ℕ} (Ω : Fin N → ℝ) (δ : ℝ) (V : Fin N → Fin N → ℝ) :
    (rydbergPMR Ω δ V).matrix.IsHermitian := by
  rw [rydbergPMR_matrix_eq]
  unfold Matrix.IsHermitian rydbergHamiltonian
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_sum]
  have h1 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
  rw [h1]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      (qubitX_isHermitian i).eq, (qubitZ_isHermitian i).eq]
    simp [RCLike.star_def]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
    have hnum (k : Fin N) : (qubitNumberOp k)ᴴ = qubitNumberOp k := by
      rw [qubitNumberOp_eq_diagonal, Matrix.diagonal_conjTranspose]
      ext y z
      simp [Matrix.diagonal_apply]
    have hcomm : qubitNumberOp j * qubitNumberOp i = qubitNumberOp i * qubitNumberOp j := by
      simp_rw [qubitNumberOp_eq_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext z; ring
    rw [hnum j, hnum i, hcomm]
    simp [RCLike.star_def]

theorem rydbergPMR_gamma {N : ℕ} (Ω : Fin N → ℝ) (δ : ℝ) (V : Fin N → Fin N → ℝ) (i : Fin N) :
    (rydbergPMR Ω δ V).gamma i = |Ω i| / 2 := by
  rw [PMRHamiltonian.gamma_eq_norm]
  change ‖fun _ : Fin N → Bool ↦ ((Ω i / 2 : ℝ) : ℂ)‖ = |Ω i| / 2
  rw [Pi.norm_def]
  have hconst : (Finset.univ.sup fun _ : Fin N → Bool ↦ ‖((Ω i / 2 : ℝ) : ℂ)‖₊) =
      (⟨|Ω i| / 2, by positivity⟩ : NNReal) := by
    rw [Finset.sup_const Finset.univ_nonempty]
    ext
    simp only [coe_nnNorm, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rfl
  rw [hconst]
  rfl

/-- **Rydberg off-diagonal norm** (Section 4.1, exact `1 / 2` factor):
`Γ = (1 / 2) ∑_{i=1}^N |Ω_i|`, completely independent of `δ` and `V_{ij}` (`C_6, r_i`). -/
theorem rydbergPMR_offDiagNorm {N : ℕ} (Ω : Fin N → ℝ) (δ : ℝ) (V : Fin N → Fin N → ℝ) :
    (rydbergPMR Ω δ V).offDiagNorm = (1 / 2 : ℝ) * ∑ i : Fin N, |Ω i| := by
  rw [PMRHamiltonian.offDiagNorm_eq_sum]
  simp_rw [rydbergPMR_gamma]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem rydbergPMR_offDiagNorm_indep {N : ℕ} (Ω : Fin N → ℝ)
    (δ₁ δ₂ : ℝ) (V₁ V₂ : Fin N → Fin N → ℝ) :
    (rydbergPMR Ω δ₁ V₁).offDiagNorm = (rydbergPMR Ω δ₂ V₂).offDiagNorm := by
  rw [rydbergPMR_offDiagNorm, rydbergPMR_offDiagNorm]

/-- **Quadratic scaling `M Γ = (1/2) N^2 Ω_avg`** for the Rydberg PMR algorithm (Section 4.1):
for `N ≥ 1` and nonnegative Rabi frequencies `Ω_i ≥ 0` with mean `Ω_avg = (∑ Ω_i) / N`,
`M = N` and `M Γ = (1 / 2) N^2 Ω_avg`, independent of `δ` and `V`. -/
theorem rydbergPMR_quadratic_cost {N : ℕ} (hN : 0 < N) {Ω : Fin N → ℝ} (hΩ : ∀ i, 0 ≤ Ω i)
    (δ : ℝ) (V : Fin N → Fin N → ℝ) :
    let Ωavg := (∑ i : Fin N, Ω i) / (N : ℝ)
    (N : ℝ) * (rydbergPMR Ω δ V).offDiagNorm = (1 / 2 : ℝ) * (N : ℝ) ^ 2 * Ωavg := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [rydbergPMR_offDiagNorm]
  have habs : ∑ i : Fin N, |Ω i| = ∑ i : Fin N, Ω i :=
    Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hΩ i)
  rw [habs]
  dsimp only
  field_simp [hN0]

/-- **Counterexample to omitting the factor `1 / 2` in `D_i = Ω_i I` for `H_Ryd`**
(Section 4.1, `main.tex:446` vs `454`): for `N = 1`, `Ω = ![2]`, `δ = 0`, `V = 0`, the literal
Eq. `eq:ryd` Hamiltonian has `(false, true)` entry `1` and off-diagonal norm `1`, whereas
`D_i = Ω_i I` gives off-diagonal entry `2` and off-diagonal norm `2`. -/
theorem counterexample_rydberg_factor_two :
    let Ω : Fin 1 → ℝ := fun _ ↦ 2
    let V : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let Hprinted : PMRHamiltonian (Fin 1 → Bool) 1 :=
      { diag0 := (rydbergPMR Ω 0 V).diag0
        diagOff := fun i _ ↦ (Ω i : ℂ)
        perm := (rydbergPMR Ω 0 V).perm }
    Hprinted.matrix (fun _ ↦ false) (fun _ ↦ true) = 2 ∧
      rydbergHamiltonian Ω 0 V (fun _ ↦ false) (fun _ ↦ true) = 1 ∧
      Hprinted.matrix ≠ rydbergHamiltonian Ω 0 V := by
  intro Ω V Hprinted
  have h1 : Hprinted.matrix (fun _ ↦ false) (fun _ ↦ true) = 2 := by
    rw [PMRHamiltonian.matrix_eq_sum]
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Fin.sum_univ_one]
    have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
      have := congrFun h 0; simp at this
    simp only [hne, ↓reduceIte, zero_add]
    rw [Matrix.mul_apply, Finset.sum_eq_single (fun _ : Fin 1 ↦ false)]
    · simp only [Matrix.diagonal_apply, ↓reduceIte, Hprinted, rydbergPMR, permMatrix_bitFlipPerm,
        pauliXPow_apply, Ω]
      have hadd : (fun _ : Fin 1 ↦ true) = (fun _ : Fin 1 ↦ false) + Pi.single 0 true := by
        ext i; fin_cases i; decide
      simp only [hadd, ↓reduceIte]; norm_num
    · intro z _ hz; simp [Ne.symm hz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h2 : rydbergHamiltonian Ω 0 V (fun _ ↦ false) (fun _ ↦ true) = 1 := by
    rw [← rydbergPMR_matrix_eq, PMRHamiltonian.matrix_eq_sum]
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Fin.sum_univ_one]
    have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
      have := congrFun h 0; simp at this
    simp only [hne, ↓reduceIte, zero_add]
    rw [Matrix.mul_apply, Finset.sum_eq_single (fun _ : Fin 1 ↦ false)]
    · simp only [Matrix.diagonal_apply, ↓reduceIte, rydbergPMR, permMatrix_bitFlipPerm,
        pauliXPow_apply, Ω]
      have hadd : (fun _ : Fin 1 ↦ true) = (fun _ : Fin 1 ↦ false) + Pi.single 0 true := by
        ext i; fin_cases i; decide
      simp only [hadd, ↓reduceIte]; norm_num
    · intro z _ hz; simp [Ne.symm hz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  have hval := congrFun (congrFun heq (fun _ ↦ false)) (fun _ ↦ true)
  rw [h1, h2] at hval
  norm_num at hval

/-! ### Section 4.2: Dipolar fermions in optical lattices and Jordan–Wigner (Eq. `eq:dfol`) -/

/-- Jordan–Wigner `Z`-string indicator for sites `k < j` of spin `σ` (Eq. line 472). -/
def jwString {N : ℕ} (j : Fin N) (σ : Bool) : (Fin N × Bool) → Bool :=
  fun p ↦ decide (p.1 < j ∧ p.2 = σ)

/-- Jordan–Wigner interior `Z`-string indicator for sites `i < k < j` of spin `σ`. -/
def jwMidString {N : ℕ} (i j : Fin N) (σ : Bool) : (Fin N × Bool) → Bool :=
  fun p ↦ decide (i < p.1 ∧ p.1 < j ∧ p.2 = σ)

/-- Jordan–Wigner annihilation operator `c_{jσ} = (∏_{k<j} Z_{kσ}) (X_{jσ} - i Y_{jσ}) / 2`
(Section 4.2, line 472). -/
noncomputable def jwAnnihilation {N : ℕ} (j : Fin N) (σ : Bool) :
    Matrix (Fin N × Bool → Bool) (Fin N × Bool → Bool) ℂ :=
  pauliZPow (jwString j σ) *
    (((2 : ℂ)⁻¹) • (qubitX (j, σ) - Complex.I • qubitY (j, σ)))

/-- Jordan–Wigner creation operator `c†_{jσ} = (c_{jσ})ᴴ`. -/
noncomputable def jwCreation {N : ℕ} (j : Fin N) (σ : Bool) :
    Matrix (Fin N × Bool → Bool) (Fin N × Bool → Bool) ℂ :=
  (jwAnnihilation j σ)ᴴ

/-- Exact algebraic form `c_{jσ} = (∏_{k<j} Z_{kσ}) ((1 - Z_{jσ}) / 2) X_{jσ}`. -/
theorem jwAnnihilation_eq {N : ℕ} (j : Fin N) (σ : Bool) :
    jwAnnihilation j σ =
      pauliZPow (jwString j σ) *
        ((((2 : ℂ)⁻¹) • (1 - qubitZ (j, σ))) * qubitX (j, σ)) := by
  unfold jwAnnihilation qubitY
  congr 1
  rw [smul_smul, show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg],
    one_smul, Matrix.smul_mul, sub_mul, Matrix.one_mul]

/-- Exact algebraic form `c†_{jσ} = (∏_{k<j} Z_{kσ}) ((1 + Z_{jσ}) / 2) X_{jσ}`. -/
theorem jwCreation_eq {N : ℕ} (j : Fin N) (σ : Bool) :
    jwCreation j σ =
      pauliZPow (jwString j σ) *
        ((((2 : ℂ)⁻¹) • (1 + qubitZ (j, σ))) * qubitX (j, σ)) := by
  rw [jwCreation, jwAnnihilation_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (pauliZPow_isHermitian _).eq, (qubitX_isHermitian _).eq, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (qubitZ_isHermitian _).eq]
  have hstar : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
  rw [hstar]
  have hcomm1 : qubitX (j, σ) * (((2 : ℂ)⁻¹) • (1 - qubitZ (j, σ))) =
      (((2 : ℂ)⁻¹) • (1 + qubitZ (j, σ))) * qubitX (j, σ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_sub, add_mul, Matrix.mul_one, Matrix.one_mul]
    have hXZ : qubitX (j, σ) * qubitZ (j, σ) = -(qubitZ (j, σ) * qubitX (j, σ)) := by
      rw [qubitZ_mul_qubitX_self, neg_neg]
    rw [hXZ, sub_neg_eq_add]
  have hdot : Pi.single (M := fun _ : Fin N × Bool ↦ Bool) (j, σ) true ⬝ᵥ jwString j σ = false := by
    rw [dotProduct_piSingle]; simp [jwString]
  have hcommX : pauliZPow (jwString j σ) * qubitX (j, σ) =
      qubitX (j, σ) * pauliZPow (jwString j σ) := by
    rw [qubitX, pauliZPow_mul_pauliXPow, hdot, signVal_false]; simp
  have hcommZ : pauliZPow (jwString j σ) * qubitZ (j, σ) =
      qubitZ (j, σ) * pauliZPow (jwString j σ) := by
    rw [qubitZ, pauliZPow_mul, pauliZPow_mul, add_comm]
  have hcommP : (((2 : ℂ)⁻¹) • (1 + qubitZ (j, σ))) * pauliZPow (jwString j σ) =
      pauliZPow (jwString j σ) * (((2 : ℂ)⁻¹) • (1 + qubitZ (j, σ))) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, hcommZ]
  calc
    qubitX (j, σ) * ((2 : ℂ)⁻¹ • (1 - qubitZ (j, σ))) * pauliZPow (jwString j σ)
      = ((2 : ℂ)⁻¹ • (1 + qubitZ (j, σ))) * qubitX (j, σ) * pauliZPow (jwString j σ) := by
          rw [hcomm1]
    _ = ((2 : ℂ)⁻¹ • (1 + qubitZ (j, σ))) * pauliZPow (jwString j σ) * qubitX (j, σ) := by
          rw [Matrix.mul_assoc, ← hcommX, ← Matrix.mul_assoc]
    _ = pauliZPow (jwString j σ) * (((2 : ℂ)⁻¹ • (1 + qubitZ (j, σ))) * qubitX (j, σ)) := by
          rw [hcommP, Matrix.mul_assoc]

/-- Exact Jordan–Wigner number operator identity `c†_{jσ} c_{jσ} = (I + Z_{jσ}) / 2`
(Section 4.2, line 474). -/
theorem jw_number_op {N : ℕ} (j : Fin N) (σ : Bool) :
    jwCreation j σ * jwAnnihilation j σ = qubitNumberOp (j, σ) := by
  rw [jwCreation_eq, jwAnnihilation_eq]
  have hdot : Pi.single (M := fun _ : Fin N × Bool ↦ Bool) (j, σ) true ⬝ᵥ jwString j σ = false := by
    rw [dotProduct_piSingle]; simp [jwString]
  have hcommX : qubitX (j, σ) * pauliZPow (jwString j σ) =
      pauliZPow (jwString j σ) * qubitX (j, σ) := by
    rw [qubitX, pauliZPow_mul_pauliXPow, hdot, signVal_false]; simp
  have hcommZ : qubitZ (j, σ) * pauliZPow (jwString j σ) =
      pauliZPow (jwString j σ) * qubitZ (j, σ) := by
    rw [qubitZ, pauliZPow_mul, pauliZPow_mul, add_comm]
  have hcommP : (((2 : ℂ)⁻¹) • (1 + qubitZ (j, σ))) * pauliZPow (jwString j σ) =
      pauliZPow (jwString j σ) * (((2 : ℂ)⁻¹) • (1 + qubitZ (j, σ))) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, hcommZ]
  have hZ2 : pauliZPow (jwString j σ) * pauliZPow (jwString j σ) = 1 :=
    pauliZPow_mul_self _
  have hX2 : qubitX (j, σ) * qubitX (j, σ) = 1 := pauliXPow_mul_self _
  have hZ1sq : qubitZ (j, σ) * qubitZ (j, σ) = 1 := pauliZPow_mul_self _
  have hXZ : qubitX (j, σ) * (((2 : ℂ)⁻¹) • (1 - qubitZ (j, σ))) =
      (((2 : ℂ)⁻¹) • (1 + qubitZ (j, σ))) * qubitX (j, σ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_sub, add_mul, Matrix.mul_one, Matrix.one_mul]
    have h1 : qubitX (j, σ) * qubitZ (j, σ) = -(qubitZ (j, σ) * qubitX (j, σ)) := by
      rw [qubitZ_mul_qubitX_self, neg_neg]
    rw [h1, sub_neg_eq_add]
  calc
    pauliZPow (jwString j σ) * ((((2 : ℂ)⁻¹) • (1 + qubitZ (j, σ))) * qubitX (j, σ)) *
        (pauliZPow (jwString j σ) * ((((2 : ℂ)⁻¹) • (1 - qubitZ (j, σ))) * qubitX (j, σ)))
      = (pauliZPow (jwString j σ) * pauliZPow (jwString j σ)) *
          ((((2 : ℂ)⁻¹) • (1 + qubitZ (j, σ))) *
            (qubitX (j, σ) * (((2 : ℂ)⁻¹) • (1 - qubitZ (j, σ)))) * qubitX (j, σ)) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (qubitX (j, σ)) (pauliZPow (jwString j σ)), hcommX,
            Matrix.mul_assoc (pauliZPow (jwString j σ)) (qubitX (j, σ)),
            ← Matrix.mul_assoc (((2 : ℂ)⁻¹) • (1 + qubitZ (j, σ))) (pauliZPow (jwString j σ)),
            hcommP]
          simp only [Matrix.mul_assoc]
    _ = (((2 : ℂ)⁻¹) • (1 + qubitZ (j, σ))) * (((2 : ℂ)⁻¹) • (1 + qubitZ (j, σ))) *
          (qubitX (j, σ) * qubitX (j, σ)) := by
          rw [hZ2, Matrix.one_mul, hXZ]
          simp only [Matrix.mul_assoc]
    _ = qubitNumberOp (j, σ) := by
          rw [hX2, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add,
            mul_add, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hZ1sq]
          unfold qubitNumberOp
          have h2 : (1 : Matrix (Fin N × Bool → Bool) (Fin N × Bool → Bool) ℂ) +
              qubitZ (j, σ) + (qubitZ (j, σ) + 1) = (2 : ℂ) • (1 + qubitZ (j, σ)) := by
            rw [two_smul]; abel
          rw [h2, smul_smul]
          congr 1; norm_num

/-- Auxiliary helper: for `i < j`,
`jwString i σ + jwString j σ = Pi.single (i, σ) true + jwMidString i j σ`. -/
private theorem jwString_add_of_lt {N : ℕ} {i j : Fin N} (hij : i < j) (σ : Bool) :
    jwString i σ + jwString j σ = Pi.single (i, σ) true + jwMidString i j σ := by
  ext ⟨k, τ⟩
  simp only [Pi.add_apply, jwString, jwMidString, Pi.single_apply]
  by_cases hτ : τ = σ
  · subst hτ
    by_cases hki : k < i
    · have hkj : k < j := lt_trans hki hij
      have hne : (k, τ) ≠ (i, τ) := fun h ↦ (ne_of_lt hki) (congrArg Prod.fst h)
      have hnot : ¬(i < k) := not_lt.mpr hki.le
      simp only [hki, hkj, hne, hnot, and_true, decide_true, decide_false, ↓reduceIte]
      decide
    · by_cases hkeq : k = i
      · subst hkeq
        simp only [hij, lt_self_iff_false, and_true, decide_true, decide_false, ↓reduceIte]
        decide
      · have hik : i < k := lt_of_le_of_ne (not_lt.mp hki) (Ne.symm hkeq)
        have hne : (k, τ) ≠ (i, τ) := fun h ↦ hkeq (congrArg Prod.fst h)
        by_cases hkj : k < j
        · simp only [hki, hkj, hik, hne, and_true, decide_true, decide_false, ↓reduceIte]
          decide
        · simp only [hki, hkj, hik, hne, and_true, true_and, decide_false, ↓reduceIte]
          decide
  · have hne : (k, τ) ≠ (i, σ) := fun h ↦ hτ (congrArg Prod.snd h)
    simp only [hτ, hne, and_false, decide_false, ↓reduceIte]
    decide

/-- Auxiliary helper: matrix entry of `c_{jσ}` on computational basis states. -/
private theorem jwAnnihilation_apply {N : ℕ} (j : Fin N) (σ : Bool)
    (y z : Fin N × Bool → Bool) :
    jwAnnihilation j σ y z =
      if z = y + Pi.single (j, σ) true ∧ y (j, σ) = true then
        (signVal (jwString j σ ⬝ᵥ y) : ℂ)
      else 0 := by
  rw [jwAnnihilation_eq, Matrix.mul_apply]
  rw [Finset.sum_eq_single y]
  · simp only [pauliZPow_apply, ↓reduceIte]
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, qubitZ_eq_diagonal,
        Matrix.diagonal_apply, ↓reduceIte, smul_eq_mul, qubitX, pauliXPow_apply]
      by_cases hzy : z = y + Pi.single (j, σ) true
      · simp only [hzy, ↓reduceIte, mul_one]
        cases hy : y (j, σ)
        · simp [signVal_false]
        · simp [signVal_true]; ring
      · simp [hzy]
    · intro k _ hk
      simp [Matrix.smul_apply, Matrix.sub_apply, qubitZ_eq_diagonal, Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk
    simp [pauliZPow_apply, Ne.symm hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Auxiliary helper: matrix entry of `c†_{jσ}` on computational basis states. -/
private theorem jwCreation_apply {N : ℕ} (j : Fin N) (σ : Bool)
    (y z : Fin N × Bool → Bool) :
    jwCreation j σ y z =
      if z = y + Pi.single (j, σ) true ∧ y (j, σ) = false then
        (signVal (jwString j σ ⬝ᵥ y) : ℂ)
      else 0 := by
  rw [jwCreation, Matrix.conjTranspose_apply, jwAnnihilation_apply]
  have hiff : y = z + Pi.single (j, σ) true ↔ z = y + Pi.single (j, σ) true := by
    constructor <;> intro h <;> subst h
    · exact (Cslib.BitString.add_cancel_right z _).symm
    · exact (Cslib.BitString.add_cancel_right y _).symm
  by_cases hzy : z = y + Pi.single (j, σ) true
  · have hyz : y = z + Pi.single (j, σ) true := hiff.mpr hzy
    have hbit : z (j, σ) = !(y (j, σ)) := by
      rw [hzy]; exact add_piSingle_apply_same y (j, σ)
    have hdot : jwString j σ ⬝ᵥ z = jwString j σ ⬝ᵥ y := by
      rw [hzy, dotProduct_add, dotProduct_piSingle_right]
      simp only [jwString, lt_self_iff_false, false_and, decide_false]
      cases jwString j σ ⬝ᵥ y <;> decide
    cases hy : y (j, σ)
    · have hz : z (j, σ) = true := by rw [hbit, hy]; rfl
      split_ifs with h1 h2 h2
      · rw [hdot]; simp [RCLike.star_def]
      · exact (h2 ⟨hzy, rfl⟩).elim
      · exact (h1 ⟨hyz, hz⟩).elim
      · simp
    · have hz : z (j, σ) = false := by rw [hbit, hy]; rfl
      split_ifs with h1 h2 h2
      · simp [hz] at h1
      · simp [hz] at h1
      · simp at h2
      · simp
  · have hyz : y ≠ z + Pi.single (j, σ) true := fun h ↦ hzy (hiff.mp h)
    split_ifs with h1 h2 h2
    · exact (hyz h1.1).elim
    · exact (hyz h1.1).elim
    · exact (hzy h2.1).elim
    · simp

/-- Same-spin Jordan–Wigner canonical anticommutation relation `{c_{iσ}, c_{jσ}} = 0`. -/
theorem jw_anticomm_annih {N : ℕ} (i j : Fin N) (σ : Bool) :
    jwAnnihilation i σ * jwAnnihilation j σ + jwAnnihilation j σ * jwAnnihilation i σ = 0 := by
  ext y z
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply]
  rw [Finset.sum_eq_single (y + Pi.single (i, σ) true),
    Finset.sum_eq_single (y + Pi.single (j, σ) true)]
  · simp only [jwAnnihilation_apply]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬ (y (i, σ) = true ∧
          (y + Pi.single (M := fun _ : Fin N × Bool ↦ Bool) (i, σ) true) (i, σ) = true) := by
        intro ⟨h1, h2⟩
        rw [add_piSingle_apply_same, h1] at h2
        simp at h2
      split_ifs <;> simp_all
    · have hne1 : (i, σ) ≠ (j, σ) := fun h ↦ hij (congrArg Prod.fst h)
      have hne2 : (j, σ) ≠ (i, σ) := Ne.symm hne1
      have hcomm : y + Pi.single (i, σ) true + Pi.single (j, σ) true =
          y + Pi.single (j, σ) true + Pi.single (i, σ) true := by abel
      have hy1 : (y + Pi.single (M := fun _ : Fin N × Bool ↦ Bool) (i, σ) true) (j, σ) =
          y (j, σ) :=
        add_piSingle_apply_ne y hne2
      have hy2 : (y + Pi.single (M := fun _ : Fin N × Bool ↦ Bool) (j, σ) true) (i, σ) =
          y (i, σ) :=
        add_piSingle_apply_ne y hne1
      rw [hy1, hy2, ← hcomm]
      by_cases hcond : z = y + Pi.single (i, σ) true + Pi.single (j, σ) true ∧
          y (i, σ) = true ∧ y (j, σ) = true
      · rcases hcond with ⟨hz, hyi, hyj⟩
        simp only [hz, hyi, hyj, and_self, ↓reduceIte]
        have hdot1 : jwString j σ ⬝ᵥ (y + Pi.single (i, σ) true) =
            ((jwString j σ ⬝ᵥ y) ^^ decide (i < j)) := by
          rw [dotProduct_add, dotProduct_piSingle_right]; simp [jwString]; rfl
        have hdot2 : jwString i σ ⬝ᵥ (y + Pi.single (j, σ) true) =
            ((jwString i σ ⬝ᵥ y) ^^ decide (j < i)) := by
          rw [dotProduct_add, dotProduct_piSingle_right]; simp [jwString]; rfl
        rw [hdot1, hdot2, signVal_xor, signVal_xor]
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hnot : ¬(j < i) := not_lt.mpr hlt.le
          simp [hlt, hnot, signVal_true, signVal_false]; ring
        · have hnot : ¬(i < j) := not_lt.mpr hgt.le
          simp [hgt, hnot, signVal_true, signVal_false]; ring
      · split_ifs <;> simp_all
  · intro k _ hk; rw [jwAnnihilation_apply]; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk; rw [jwAnnihilation_apply]; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Same-spin Jordan–Wigner canonical anticommutation relation
`{c†_{iσ}, c_{jσ}} = δ_{ij} I`. -/
theorem jw_anticomm_cre_annih {N : ℕ} (i j : Fin N) (σ : Bool) :
    jwCreation i σ * jwAnnihilation j σ + jwAnnihilation j σ * jwCreation i σ =
      if i = j then 1 else 0 := by
  ext y z
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (y + Pi.single (i, σ) true),
    Finset.sum_eq_single (y + Pi.single (j, σ) true)]
  · simp only [jwCreation_apply, jwAnnihilation_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Matrix.one_apply, Cslib.BitString.add_cancel_right]
      have hdot : jwString i σ ⬝ᵥ (y + Pi.single (i, σ) true) = jwString i σ ⬝ᵥ y := by
        rw [dotProduct_add, dotProduct_piSingle_right]
        simp only [jwString, lt_self_iff_false, false_and, decide_false]
        cases jwString i σ ⬝ᵥ y <;> decide
      have hbit : (y + Pi.single (M := fun _ : Fin N × Bool ↦ Bool) (i, σ) true) (i, σ) =
          !(y (i, σ)) :=
        add_piSingle_apply_same y (i, σ)
      rw [hdot, hbit]
      by_cases hyz : y = z
      · subst hyz
        cases hy : y (i, σ)
        · simp only [Bool.not_false, and_self, ↓reduceIte, Bool.false_eq_true, and_false,
            add_zero, zero_mul]
          exact_mod_cast signVal_mul_self (jwString i σ ⬝ᵥ y)
        · simp only [Bool.not_true, and_self, ↓reduceIte, Bool.true_eq_false, and_false,
            zero_add, zero_mul]
          exact_mod_cast signVal_mul_self (jwString i σ ⬝ᵥ y)
      · have hzy : z ≠ y := Ne.symm hyz
        simp [hyz, hzy]
    · simp only [hij, ↓reduceIte, Matrix.zero_apply]
      have hne1 : (i, σ) ≠ (j, σ) := fun h ↦ hij (congrArg Prod.fst h)
      have hne2 : (j, σ) ≠ (i, σ) := Ne.symm hne1
      have hcomm : y + Pi.single (i, σ) true + Pi.single (j, σ) true =
          y + Pi.single (j, σ) true + Pi.single (i, σ) true := by abel
      have hy1 : (y + Pi.single (M := fun _ : Fin N × Bool ↦ Bool) (i, σ) true) (j, σ) =
          y (j, σ) :=
        add_piSingle_apply_ne y hne2
      have hy2 : (y + Pi.single (M := fun _ : Fin N × Bool ↦ Bool) (j, σ) true) (i, σ) =
          y (i, σ) :=
        add_piSingle_apply_ne y hne1
      rw [hy1, hy2, ← hcomm]
      by_cases hcond : z = y + Pi.single (i, σ) true + Pi.single (j, σ) true ∧
          y (i, σ) = false ∧ y (j, σ) = true
      · rcases hcond with ⟨hz, hyi, hyj⟩
        simp only [hz, hyi, hyj, and_self, ↓reduceIte]
        have hdot1 : jwString j σ ⬝ᵥ (y + Pi.single (i, σ) true) =
            ((jwString j σ ⬝ᵥ y) ^^ decide (i < j)) := by
          rw [dotProduct_add, dotProduct_piSingle_right]; simp [jwString]; rfl
        have hdot2 : jwString i σ ⬝ᵥ (y + Pi.single (j, σ) true) =
            ((jwString i σ ⬝ᵥ y) ^^ decide (j < i)) := by
          rw [dotProduct_add, dotProduct_piSingle_right]; simp [jwString]; rfl
        rw [hdot1, hdot2, signVal_xor, signVal_xor]
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hnot : ¬(j < i) := not_lt.mpr hlt.le
          simp [hlt, hnot, signVal_true, signVal_false]; ring
        · have hnot : ¬(i < j) := not_lt.mpr hgt.le
          simp [hgt, hnot, signVal_true, signVal_false]; ring
      · split_ifs <;> simp_all
  · intro k _ hk; rw [jwAnnihilation_apply]; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk; rw [jwCreation_apply]; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Exact diagonal hopping function `D_{ijσ}(z)` for `i < j`:
`D_{ijσ}(z) = (1/2) t_h (∏_{i < k < j} Z_{kσ}(z)) (1 - Z_{iσ}(z) Z_{jσ}(z))`. -/
noncomputable def dipolarHoppingDiag {N : ℕ} (t_h : ℝ) (i j : Fin N) (σ : Bool)
    (z : Fin N × Bool → Bool) : ℂ :=
  ((t_h / 2 : ℝ) : ℂ) * (signVal (jwMidString i j σ ⬝ᵥ z) : ℂ) *
    (1 - (signVal (z (i, σ)) : ℂ) * (signVal (z (j, σ)) : ℂ))

/-- Pair bit-flip vector `e_{(i,σ)} + e_{(j,σ)}` representing `X_{iσ} X_{jσ}`. -/
def pairFlip {N : ℕ} (i j : Fin N) (σ : Bool) : Fin N × Bool → Bool :=
  Pi.single (i, σ) true + Pi.single (j, σ) true

/-- **Exact Jordan–Wigner hopping PMR identity** (Section 4.2, repairing Eq. line 495):
for `i < j`, `-t_h (c†_{iσ} c_{jσ} + c†_{jσ} c_{iσ})` equals
`diagonal (dipolarHoppingDiag t_h i j σ) * (X_{iσ} X_{jσ})`. -/
theorem jw_hopping_pmr_eq {N : ℕ} (t_h : ℝ) {i j : Fin N} (hij : i < j) (σ : Bool) :
    (-(t_h : ℂ)) • (jwCreation i σ * jwAnnihilation j σ + jwCreation j σ * jwAnnihilation i σ) =
      Matrix.diagonal (dipolarHoppingDiag t_h i j σ) * pauliXPow (pairFlip i j σ) := by
  have hne1 : (i, σ) ≠ (j, σ) := fun h ↦ (ne_of_lt hij) (congrArg Prod.fst h)
  have hne2 : (j, σ) ≠ (i, σ) := Ne.symm hne1
  ext y z
  rw [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, smul_eq_mul,
    Matrix.diagonal_mul, pauliXPow_apply, pairFlip]
  rw [Finset.sum_eq_single (y + Pi.single (i, σ) true),
    Finset.sum_eq_single (y + Pi.single (j, σ) true)]
  · simp only [jwCreation_apply, jwAnnihilation_apply]
    have hcomm : y + Pi.single (i, σ) true + Pi.single (j, σ) true =
        y + (Pi.single (i, σ) true + Pi.single (j, σ) true) := by abel
    have hcomm' : y + Pi.single (j, σ) true + Pi.single (i, σ) true =
        y + (Pi.single (i, σ) true + Pi.single (j, σ) true) := by abel
    have hy1 : (y + Pi.single (M := fun _ : Fin N × Bool ↦ Bool) (i, σ) true) (j, σ) =
        y (j, σ) :=
      add_piSingle_apply_ne y hne2
    have hy2 : (y + Pi.single (M := fun _ : Fin N × Bool ↦ Bool) (j, σ) true) (i, σ) =
        y (i, σ) :=
      add_piSingle_apply_ne y hne1
    rw [hcomm, hcomm', hy1, hy2]
    by_cases hzy : z = y + (Pi.single (i, σ) true + Pi.single (j, σ) true)
    · simp only [hzy, ↓reduceIte, mul_one]
      have hdot1 : jwString j σ ⬝ᵥ (y + Pi.single (i, σ) true) =
          ((jwString j σ ⬝ᵥ y) ^^ true) := by
        rw [dotProduct_add, dotProduct_piSingle_right]; simp [jwString, hij]; rfl
      have hdot2 : jwString i σ ⬝ᵥ (y + Pi.single (j, σ) true) = jwString i σ ⬝ᵥ y := by
        rw [dotProduct_add, dotProduct_piSingle_right]
        simp only [jwString, not_lt.mpr hij.le, false_and, decide_false]
        cases jwString i σ ⬝ᵥ y <;> decide
      have hxor_mid : ((jwString i σ ⬝ᵥ y) ^^ (jwString j σ ⬝ᵥ y)) =
          ((y (i, σ)) ^^ (jwMidString i j σ ⬝ᵥ y)) := by
        have hadd := jwString_add_of_lt hij σ
        have h1 : (jwString i σ + jwString j σ) ⬝ᵥ y =
            (Pi.single (i, σ) true + jwMidString i j σ) ⬝ᵥ y := by rw [hadd]
        rw [add_dotProduct, add_dotProduct, dotProduct_piSingle] at h1
        exact h1
      have hprod_sign : signVal (jwString i σ ⬝ᵥ y) * signVal (jwString j σ ⬝ᵥ y) =
          signVal (y (i, σ)) * signVal (jwMidString i j σ ⬝ᵥ y) := by
        rw [← signVal_xor, hxor_mid, signVal_xor]
      rw [hdot1, hdot2, signVal_xor, signVal_true]
      dsimp only [dipolarHoppingDiag]
      cases hyi : y (i, σ) <;> cases hyj : y (j, σ)
      · simp [signVal_false]
      · simp only [and_self, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
          and_false, add_zero, mul_zero, signVal_false, signVal_true]
        have hps : (signVal (jwString i σ ⬝ᵥ y) : ℂ) * (signVal (jwString j σ ⬝ᵥ y) : ℂ) =
            (signVal (jwMidString i j σ ⬝ᵥ y) : ℂ) := by
          have := hprod_sign
          rw [hyi, signVal_false, one_mul] at this
          exact_mod_cast this
        push_cast
        calc
          -(t_h : ℂ) * ((signVal (jwString i σ ⬝ᵥ y) : ℂ) *
              ((signVal (jwString j σ ⬝ᵥ y) : ℂ) * -1))
            = (t_h : ℂ) * ((signVal (jwString i σ ⬝ᵥ y) : ℂ) *
                (signVal (jwString j σ ⬝ᵥ y) : ℂ)) := by ring
          _ = (t_h : ℂ) * (signVal (jwMidString i j σ ⬝ᵥ y) : ℂ) := by rw [hps]
          _ = (t_h : ℂ) / 2 * (signVal (jwMidString i j σ ⬝ᵥ y) : ℂ) * (1 - 1 * -1) := by ring
      · simp only [and_self, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
          and_false, zero_add, mul_zero, signVal_false, signVal_true]
        have hps : (signVal (jwString j σ ⬝ᵥ y) : ℂ) * (signVal (jwString i σ ⬝ᵥ y) : ℂ) =
            -(signVal (jwMidString i j σ ⬝ᵥ y) : ℂ) := by
          have := hprod_sign
          rw [hyi, signVal_true, neg_one_mul, mul_comm] at this
          exact_mod_cast this
        push_cast
        calc
          -(t_h : ℂ) * ((signVal (jwString j σ ⬝ᵥ y) : ℂ) * (signVal (jwString i σ ⬝ᵥ y) : ℂ))
            = (t_h : ℂ) * (signVal (jwMidString i j σ ⬝ᵥ y) : ℂ) := by rw [hps]; ring
          _ = (t_h : ℂ) / 2 * (signVal (jwMidString i j σ ⬝ᵥ y) : ℂ) * (1 - -1 * 1) := by ring
      · simp [signVal_true]
    · simp [hzy]
  · intro k _ hk; rw [jwCreation_apply]; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk; rw [jwCreation_apply]; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Exact max-norm of `dipolarHoppingDiag`: `‖dipolarHoppingDiag t_h i j σ‖ = |t_h|` for `i < j`. -/
theorem norm_dipolarHoppingDiag_eq {N : ℕ} (t_h : ℝ) {i j : Fin N} (hij : i < j) (σ : Bool) :
    ‖dipolarHoppingDiag t_h i j σ‖ = |t_h| := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (abs_nonneg t_h)]
    intro z
    dsimp only [dipolarHoppingDiag]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_signVal, mul_one, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hfactor : ‖(1 : ℂ) - (signVal (z (i, σ)) : ℂ) * (signVal (z (j, σ)) : ℂ)‖ ≤ 2 := by
      cases z (i, σ) <;> cases z (j, σ) <;>
        simp [signVal_false, signVal_true, show (1 : ℂ) + 1 = (2 : ℂ) by norm_num]
    have h1 := mul_le_mul_of_nonneg_left hfactor (by positivity : 0 ≤ |t_h| / 2)
    linarith
  · let z0 : Fin N × Bool → Bool := Pi.single (j, σ) true
    have hne : (i, σ) ≠ (j, σ) := fun h ↦ (ne_of_lt hij) (congrArg Prod.fst h)
    have hle : ‖dipolarHoppingDiag t_h i j σ z0‖ ≤ ‖dipolarHoppingDiag t_h i j σ‖ :=
      norm_le_pi_norm _ z0
    have hval : ‖dipolarHoppingDiag t_h i j σ z0‖ = |t_h| := by
      dsimp only [dipolarHoppingDiag, z0]
      have h0 : (0 : Bool) = false := rfl
      rw [Pi.single_eq_of_ne hne, h0, Pi.single_eq_same, signVal_false, signVal_true, norm_mul,
        norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_signVal, mul_one]
      have h2 : (1 : ℂ) - (1 : ℝ) * (-1 : ℝ) = (2 : ℂ) := by norm_num
      rw [h2, Complex.norm_ofNat, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    linarith

/-- Extended Fermi-Hubbard / dipolar fermion Hamiltonian (Section 4.2, Eq. `eq:dfol`) on `N`
lattice sites with `E` undirected nearest-neighbor edges, hopping `t_h`, on-site interaction `U`,
and dipolar couplings `γ_{ij}`. -/
noncomputable def dipolarHamiltonian {N E : ℕ}
    (edges : Fin E → { p : Fin N × Fin N // p.1 < p.2 })
    (t_h U : ℝ) (γ : Fin N → Fin N → ℝ) :
    Matrix (Fin N × Bool → Bool) (Fin N × Bool → Bool) ℂ :=
  (-(t_h : ℂ)) • ∑ e : Fin E, ∑ σ : Bool,
      (jwCreation (edges e).1.1 σ * jwAnnihilation (edges e).1.2 σ +
        jwCreation (edges e).1.2 σ * jwAnnihilation (edges e).1.1 σ) +
    (U : ℂ) • ∑ j : Fin N, qubitNumberOp (j, true) * qubitNumberOp (j, false) +
    ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      (γ i j : ℂ) • ((qubitNumberOp (i, true) + qubitNumberOp (i, false)) *
        (qubitNumberOp (j, true) + qubitNumberOp (j, false)))

/-- Exact PMR representation of `dipolarHamiltonian` with `M = E + E = 2 E` off-diagonal terms
(one per undirected edge and spin `σ ∈ {↑, ↓}`). -/
noncomputable def dipolarPMR {N E : ℕ} (edges : Fin E → { p : Fin N × Fin N // p.1 < p.2 })
    (t_h U : ℝ) (γ : Fin N → Fin N → ℝ) :
    PMRHamiltonian (Fin N × Bool → Bool) (E + E) where
  diag0 z :=
    U * ∑ j : Fin N, occVal (z (j, true)) * occVal (z (j, false)) +
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        γ i j * ((occVal (z (i, true)) + occVal (z (i, false))) *
          (occVal (z (j, true)) + occVal (z (j, false))))
  diagOff k z :=
    match finSumFinEquiv.symm k with
    | Sum.inl e => dipolarHoppingDiag t_h (edges e).1.1 (edges e).1.2 true z
    | Sum.inr e => dipolarHoppingDiag t_h (edges e).1.1 (edges e).1.2 false z
  perm k :=
    match finSumFinEquiv.symm k with
    | Sum.inl e => bitFlipPerm (pairFlip (edges e).1.1 (edges e).1.2 true)
    | Sum.inr e => bitFlipPerm (pairFlip (edges e).1.1 (edges e).1.2 false)

/-- **Exact dipolar fermion PMR identity** (Section 4.2, Eq. `eq:dfol`):
`(dipolarPMR edges t_h U γ).matrix = dipolarHamiltonian edges t_h U γ`. -/
theorem dipolarPMR_matrix_eq {N E : ℕ} (edges : Fin E → { p : Fin N × Fin N // p.1 < p.2 })
    (t_h U : ℝ) (γ : Fin N → Fin N → ℝ) :
    (dipolarPMR edges t_h U γ).matrix = dipolarHamiltonian edges t_h U γ := by
  rw [PMRHamiltonian.matrix_eq_sum]
  unfold dipolarHamiltonian
  have hdiag : Matrix.diagonal (fun z ↦ ((dipolarPMR edges t_h U γ).diag0 z : ℂ)) =
      (U : ℂ) • ∑ j : Fin N, qubitNumberOp (j, true) * qubitNumberOp (j, false) +
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          (γ i j : ℂ) • ((qubitNumberOp (i, true) + qubitNumberOp (i, false)) *
            (qubitNumberOp (j, true) + qubitNumberOp (j, false))) := by
    have hadd_diag (f g : (Fin N × Bool → Bool) → ℂ) :
        Matrix.diagonal f + Matrix.diagonal g = Matrix.diagonal fun z ↦ f z + g z := by
      ext y z; simp only [Matrix.add_apply, Matrix.diagonal_apply]; split_ifs <;> simp
    simp_rw [qubitNumberOp_eq_diagonal, hadd_diag, Matrix.diagonal_mul_diagonal]
    ext y z
    simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul]
    split_ifs with h
    · subst h
      dsimp [dipolarPMR]
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    · simp only [mul_zero, Finset.sum_const_zero, add_zero]
  have hoff : ∑ k : Fin (E + E),
        Matrix.diagonal ((dipolarPMR edges t_h U γ).diagOff k) *
          permMatrix ((dipolarPMR edges t_h U γ).perm k) =
      (-(t_h : ℂ)) • ∑ e : Fin E, ∑ σ : Bool,
        (jwCreation (edges e).1.1 σ * jwAnnihilation (edges e).1.2 σ +
          jwCreation (edges e).1.2 σ * jwAnnihilation (edges e).1.1 σ) := by
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [dipolarPMR, Equiv.symm_apply_apply, permMatrix_bitFlipPerm, Fintype.sum_bool]
    rw [smul_add, jw_hopping_pmr_eq t_h (edges e).2 true, jw_hopping_pmr_eq t_h (edges e).2 false]
  rw [hdiag, hoff]
  abel

theorem dipolarPMR_isHermitian {N E : ℕ} (edges : Fin E → { p : Fin N × Fin N // p.1 < p.2 })
    (t_h U : ℝ) (γ : Fin N → Fin N → ℝ) :
    (dipolarPMR edges t_h U γ).matrix.IsHermitian := by
  rw [dipolarPMR_matrix_eq]
  unfold Matrix.IsHermitian dipolarHamiltonian
  have hnum (p : Fin N × Bool) : (qubitNumberOp p)ᴴ = qubitNumberOp p := by
    rw [qubitNumberOp_eq_diagonal, Matrix.diagonal_conjTranspose]
    ext y z; simp [Matrix.diagonal_apply]
  have hnum_comm (p q : Fin N × Bool) :
      qubitNumberOp p * qubitNumberOp q = qubitNumberOp q * qubitNumberOp p := by
    simp_rw [qubitNumberOp_eq_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext z; ring
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_sum]
  congr 1
  · congr 1
    · simp only [RCLike.star_def, map_neg, Complex.conj_ofReal]
      congr 1
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        jwCreation, jwCreation, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_conjTranspose, add_comm]
    · simp only [RCLike.star_def, Complex.conj_ofReal]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.conjTranspose_mul, hnum, hnum, hnum_comm]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_add, hnum, hnum, hnum, hnum]
    simp only [RCLike.star_def, Complex.conj_ofReal]
    congr 1
    simp only [add_mul, mul_add]
    rw [hnum_comm (j, true) (i, true), hnum_comm (j, true) (i, false),
      hnum_comm (j, false) (i, true), hnum_comm (j, false) (i, false)]
    abel

/-- Exact per-term max-norm `Γ_k = |t_h|` for `dipolarPMR` (Section 4.2). -/
theorem dipolarPMR_gamma {N E : ℕ} (edges : Fin E → { p : Fin N × Fin N // p.1 < p.2 })
    (t_h U : ℝ) (γ : Fin N → Fin N → ℝ) (k : Fin (E + E)) :
    (dipolarPMR edges t_h U γ).gamma k = |t_h| := by
  rw [PMRHamiltonian.gamma_eq_norm]
  dsimp [dipolarPMR]
  cases finSumFinEquiv.symm k with
  | inl e => exact norm_dipolarHoppingDiag_eq t_h (edges e).2 true
  | inr e => exact norm_dipolarHoppingDiag_eq t_h (edges e).2 false

/-- **Dipolar fermion off-diagonal norm** (Section 4.2):
`Γ = 2 E |t_h|`, completely independent of on-site interaction `U` and dipolar couplings `γ_{ij}`
(`C_dd`), yielding `M Γ = 4 E^2 |t_h|` (`O(N^2 d^2)` for `E = N d`). -/
theorem dipolarPMR_offDiagNorm {N E : ℕ} (edges : Fin E → { p : Fin N × Fin N // p.1 < p.2 })
    (t_h U : ℝ) (γ : Fin N → Fin N → ℝ) :
    (dipolarPMR edges t_h U γ).offDiagNorm = (2 * E : ℝ) * |t_h| := by
  rw [PMRHamiltonian.offDiagNorm_eq_sum]
  simp_rw [dipolarPMR_gamma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

theorem dipolarPMR_offDiagNorm_indep {N E : ℕ} (edges : Fin E → { p : Fin N × Fin N // p.1 < p.2 })
    (t_h U₁ U₂ : ℝ) (γ₁ γ₂ : Fin N → Fin N → ℝ) :
    (dipolarPMR edges t_h U₁ γ₁).offDiagNorm = (dipolarPMR edges t_h U₂ γ₂).offDiagNorm := by
  rw [dipolarPMR_offDiagNorm, dipolarPMR_offDiagNorm]

/-- **Counterexample to the printed `D_{ijσ} = -(1/4) t_h ∏_{k=i}^{j-1} Z_{kσ}` formula**
(Section 4.2, `main.tex:495`): for `N = 2`, `i = 0 < j = 1`, `σ = true`, `t_h = 1`, the printed
operator `-(1/4) Z_{0↑} X_{0↑} X_{1↑}` has nonzero entry `-1/4` between `|00⟩` and `|11⟩`, whereas
the exact Jordan–Wigner hopping `-(c†_{0↑} c_{1↑} + c†_{1↑} c_{0↑})` annihilates `|00⟩`
(entry `0`). -/
theorem counterexample_jw_hopping_printed :
    let i : Fin 2 := 0
    let j : Fin 2 := 1
    let printed : Matrix (Fin 2 × Bool → Bool) (Fin 2 × Bool → Bool) ℂ :=
      (-(1 / 4 : ℂ)) • (qubitZ (i, true) * pauliXPow (pairFlip i j true))
    let exact : Matrix (Fin 2 × Bool → Bool) (Fin 2 × Bool → Bool) ℂ :=
      (-1 : ℂ) • (jwCreation i true * jwAnnihilation j true +
        jwCreation j true * jwAnnihilation i true)
    let z0 : Fin 2 × Bool → Bool := fun _ ↦ false
    let z1 : Fin 2 × Bool → Bool := pairFlip i j true
    printed z0 z1 = -(1 / 4 : ℂ) ∧ exact z0 z1 = 0 ∧ printed ≠ exact := by
  intro i j printed exact z0 z1
  have hij : i < j := by decide
  have hexact : exact = Matrix.diagonal (dipolarHoppingDiag 1 i j true) *
      pauliXPow (pairFlip i j true) := by
    simpa [exact] using jw_hopping_pmr_eq (N := 2) 1 hij true
  have h1 : printed z0 z1 = -(1 / 4 : ℂ) := by
    dsimp only [printed]
    rw [Matrix.smul_apply, smul_eq_mul, qubitZ_eq_diagonal, Matrix.diagonal_mul, pauliXPow_apply]
    have hz : z1 = z0 + pairFlip i j true := by
      ext p; dsimp only [z0, z1]; rw [Pi.add_apply]; cases pairFlip i j true p <;> decide
    simp only [hz, ↓reduceIte, mul_one, z0, signVal_false]
    norm_num
  have h2 : exact z0 z1 = 0 := by
    rw [hexact, Matrix.diagonal_mul, dipolarHoppingDiag]
    simp [z0, signVal_false]
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  have hval := congrFun (congrFun heq z0) z1
  rw [h1, h2] at hval
  norm_num at hval

/-! ### Unconditional non-degenerate joint-hypothesis witnesses for headline theorems -/

/-- **Unconditional non-degenerate witness for `pmr_lcu_oaa_simulation_accuracy`**:
a concrete `N = 2` Rydberg Hamiltonian (`Ω = ![2, 4]`, `δ = 1`, `V_{01} = 3`, `4 × 4` Hilbert
space) with non-commuting `D_0` and `P_0`, positive `Γ = 3`, `t = ln 2 / 3`, `r = 1`, `ε = 1 / 2`,
and `ΔE = 4`, unconditionally instantiating the end-to-end simulation accuracy theorem. -/
theorem witness_rydberg_pmr_lcu_oaa :
    let Ω : Fin 2 → ℝ := ![2, 4]
    let V : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i < j then 3 else 0
    let H := rydbergPMR Ω 1 V
    let t := Real.log 2 / 3
    -- Non-degeneracy: `D_0` and `P_0` do not commute, and `Γ = 3 > 0`
    Matrix.diagonal (fun z ↦ (H.diag0 z : ℂ)) * permMatrix (H.perm 0) ≠
        permMatrix (H.perm 0) * Matrix.diagonal (fun z ↦ (H.diag0 z : ℂ)) ∧
      H.offDiagNorm = 3 ∧
      ∃ (Q κ : ℕ) (B : Matrix (PMRLcuIndex 2 Q (2 ^ κ)) (PMRLcuIndex 2 Q (2 ^ κ)) ℂ),
        B ∈ Matrix.unitaryGroup (PMRLcuIndex 2 Q (2 ^ κ)) ℂ ∧
        let W := lcuWalk B (pmrSelectFamily H Q (2 ^ κ) (t / ((1 : ℕ) : ℝ)))
        let A := oaaOperator (pmrLcuZero 2 Q (2 ^ κ)) W
        A ∈ Matrix.unitaryGroup (PMRLcuIndex 2 Q (2 ^ κ) × (Fin 2 → Bool)) ℂ ∧
        ‖ancillaBlock (pmrLcuZero 2 Q (2 ^ κ)) A ^ 1 - H.timeEvolution t‖ ≤ 1 / 2 := by
  intro Ω V H t
  have hGamma : H.offDiagNorm = 3 := by
    dsimp only [H]
    rw [rydbergPMR_offDiagNorm, Fin.sum_univ_two]
    dsimp [Ω]; norm_num
  have hnoncomm : Matrix.diagonal (fun z ↦ (H.diag0 z : ℂ)) * permMatrix (H.perm 0) ≠
      permMatrix (H.perm 0) * Matrix.diagonal (fun z ↦ (H.diag0 z : ℂ)) := by
    intro heq
    let z0 : Fin 2 → Bool := fun _ ↦ false
    let z1 : Fin 2 → Bool := z0 + Pi.single 0 true
    have hval := congrFun (congrFun heq z1) z0
    dsimp only [H, rydbergPMR] at hval
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, permMatrix_bitFlipPerm, pauliXPow_apply] at hval
    have hcond : z0 = z1 + Pi.single 0 true := (Cslib.BitString.add_cancel_right z0 _).symm
    simp only [hcond, ↓reduceIte, mul_one, one_mul] at hval
    have hreal : H.diag0 z1 = H.diag0 z0 := Complex.ofReal_injective hval
    have hz0 : H.diag0 z0 = 2 := by
      dsimp [H, rydbergPMR, V, z0, occVal]
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      have hf0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
      have hf1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by decide
      rw [hf0, hf1]
      simp; norm_num
    have hz1 : H.diag0 z1 = 0 := by
      dsimp [H, rydbergPMR, V, z1, z0, occVal]
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      have hf0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
      have hf1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by decide
      rw [hf0, hf1]
      have hft : (false + true : Bool) = true := rfl
      simp [hft]
    linarith
  have hconst : ∀ (i : Fin 2) (z : Fin 2 → Bool), H.diagOff i z = (H.gamma i : ℂ) := by
    intro i z
    dsimp only [H]
    rw [rydbergPMR_gamma]
    fin_cases i <;> simp [rydbergPMR, Ω]
  have hΔE : ∀ (i : Fin 2) (z : Fin 2 → Bool), |H.diag0 (H.perm i z) - H.diag0 z| ≤ 4 := by
    intro i z
    have hterm (z' : Fin 2 → Bool) :
        H.diag0 z' = -(1 / 2 : ℝ) * (signVal (z' 0) + signVal (z' 1)) +
          3 * (occVal (z' 0) * occVal (z' 1)) := by
      dsimp [H, rydbergPMR, V]
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      have hf0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
      have hf1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by decide
      rw [hf0, hf1]; simp
    have hbound (z' : Fin 2 → Bool) : -1 ≤ H.diag0 z' ∧ H.diag0 z' ≤ 2 := by
      rw [hterm]
      cases hz0 : z' 0 <;> cases hz1 : z' 1 <;>
        simp [occVal, signVal_false, signVal_true] <;> norm_num
    have h1 := hbound (H.perm i z)
    have h2 := hbound z
    rw [abs_le]; constructor <;> linarith
  have hstep : H.offDiagNorm * (t / (1 : ℕ)) = Real.log 2 := by
    rw [hGamma]; dsimp only [t]; norm_num; ring
  have ht0 : 0 ≤ t := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  obtain ⟨Q, κ, B, _, _, hB_u, hA_u, herr⟩ :=
    pmr_lcu_oaa_simulation_accuracy H (rydbergPMR_isHermitian Ω 1 V) hconst
      (r := 1) (ε := 1 / 2) (by norm_num) ht0 (by norm_num) hstep hΔE (by norm_num) (by norm_num)
  exact ⟨hnoncomm, hGamma, Q, κ, B, hB_u, hA_u, herr⟩

/-- **Unconditional non-degenerate `z`-dependent witness for `zdep_lcu_block_encoding` and
`l2_opNorm_approxEvolution_sub_timeEvolution_le_ln2`**:
a concrete `N = 2`, `E = 1` dipolar fermion system (`t_h = 1`, `U = 2`, `γ = 1`, `16 × 16` Hilbert
space) with genuinely `z`-dependent hopping `d_0(z)` taking both `0` and `1`, `Γ = 2`, and exact
unitary `B` implementing the `z`-dependent LCU block encoding. -/
theorem witness_dipolar_zdep_pmr :
    let edges : Fin 1 → { p : Fin 2 × Fin 2 // p.1 < p.2 } := fun _ ↦ ⟨(0, 1), by decide⟩
    let H := dipolarPMR edges 1 2 (fun _ _ ↦ 1)
    let Δt := Real.log 2 / 2
    -- Genuine `z`-dependence of `diagOff` and positive `Γ = 2`
    H.diagOff 0 (fun _ ↦ false) = 0 ∧
      H.diagOff 0 (Pi.single (1, true) true) = 1 ∧
      H.offDiagNorm = 2 ∧
      H.matrix.IsHermitian ∧
      ∃ B : Matrix (PMRZDepIndex 2 2 4) (PMRZDepIndex 2 2 4) ℂ,
        B ∈ Matrix.unitaryGroup (PMRZDepIndex 2 2 4) ℂ ∧
        let V : PMRZDepIndex 2 2 4 → Matrix (Fin 2 × Bool → Bool) (Fin 2 × Bool → Bool) ℂ :=
          fun p ↦ selectUnitaryZDep H 4 Δt p.1.2.1 p.1.2.2
            (fun j : Fin p.1.1.1 ↦ p.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt_succ p.1.1.2)⟩)
        ancillaBlock (pmrLcuZero 2 2 4, fun _ ↦ false) (lcuWalk B V) =
          ((lcuNormalization H.offDiagNorm Δt 2 : ℂ)⁻¹) • H.truncEvolution 2 4 Δt := by
  intro edges H Δt
  have hfin0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := by decide
  have hz0 : H.diagOff 0 (fun _ ↦ false) = 0 := by
    dsimp only [H, dipolarPMR]
    rw [hfin0]
    dsimp [edges, dipolarHoppingDiag]
    simp
  have hz1 : H.diagOff 0 (Pi.single (1, true) true) = 1 := by
    dsimp only [H, dipolarPMR]
    rw [hfin0]
    dsimp [edges, dipolarHoppingDiag]
    have hmid : jwMidString (0 : Fin 2) 1 true ⬝ᵥ
        Pi.single (M := fun _ : Fin 2 × Bool ↦ Bool) (1, true) true = false := by
      rw [dotProduct_piSingle_right]; simp [jwMidString]
    have hne : ((0 : Fin 2), true) ≠ ((1 : Fin 2), true) := by decide
    have h0 : (0 : Bool) = false := rfl
    rw [hmid, Pi.single_eq_of_ne hne, h0, Pi.single_eq_same, signVal_false, signVal_true]
    norm_num
  have hGamma : H.offDiagNorm = 2 := by
    dsimp only [H]
    rw [dipolarPMR_offDiagNorm]; norm_num
  have hΔt : 0 ≤ Δt := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  obtain ⟨B, hB_u, hB_prep⟩ :=
    exists_unitary_prep_state (pmrLcuZero 2 2 4, fun _ ↦ false) (pmrZDepState H 2 4 Δt)
      (norm_pmrZDepState_eq_one H 2 (by norm_num) hΔt)
  exact ⟨hz0, hz1, hGamma, dipolarPMR_isHermitian _ _ _ _, B, hB_u,
    zdep_lcu_block_encoding H 2 (by norm_num) hΔt hB_prep⟩

end

end Papers.arxiv_2412_10667
