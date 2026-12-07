module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. S. Chung, H. Hassanabadi, L. M. Nieto,
   S. Zarrinkamar, "Parity-deformed $sl(2,R)$, $su(2)$ and $so(3)$ Algebras: a Basis for Quantum
   Optics and Quantum Communications Applications", arXiv:2407.12157 (v3),
   https://arxiv.org/abs/2407.12157. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12157.DeformedNumbers
public import Papers.arxiv_2407_12157.JordanSchwinger
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Complex.Basic

import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Low-Spin Matrix Examples for `sl_ν(2, R)`

Explicit matrix representations for `j = 1 / 2`, `j = 1`, `j = 3 / 2`, and `j = 2` (`twoJ = 1..4`)
matching `spinJ0`, `spinJp`, `spinJm`, and `spinRJ` for `-1 / 2 < ν`, together with the Pauli
identification and rescaled `sl₂` triple at `j = 1 / 2`, the Erratum 3 disproofs and sharp repairs
at `j = 1`, and the Conclusion (c) non-polynomiality proofs at `j = 3 / 2` and `j = 2`. All results
use standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2407.12157».exHalfJ0`, `exHalfJp`, `exHalfJm`, `exHalfRJ`: explicit `2 × 2`
  matrices for `j = 1 / 2`, identification with `TauCeti.pauli ![0, 0, 1]`, commutator
  `[J₊, J₋] = (1 + 4ν + 4ν²) σ_z`, and rescaled `IsSl2Triple` for `ν ≠ -1 / 2`.
* `Papers.«arxiv-2407.12157».exOneJ0`, `exOneJp`, `exOneJm`, `exOneRJ`: explicit `3 × 3` matrices
  for `j = 1`, Erratum 3 disproofs `erratum_spin1_RJ_ne_Lz` and `erratum_spin1_quad_false`, and
  sharp repairs `exOneRJ_eq` and `exOne_comm_Jp_Jm`.
* `Papers.«arxiv-2407.12157».exThreeHalvesJ0`, `exThreeHalvesJp`, `exThreeHalvesJm`,
  `exThreeHalvesRJ`, `exTwoJ0`, `exTwoJp`, `exTwoJm`, `exTwoRJ`: explicit `4 × 4` and `5 × 5`
  matrices for `j = 3 / 2` and `j = 2`, and diagonal commutators `[J₊, J₋]`.
* `Papers.«arxiv-2407.12157».spinThreeHalves_not_poly_in_J0`, `spinTwo_not_poly_in_J0`,
  `spin_not_quadratic_in_J0_of_ge`, `spin_not_poly_in_J0_of_ge`: proofs for `j = 3 / 2`, `j = 2`,
  and all `twoJ ≥ 3` that `[J₊, J₋]` is not a quadratic polynomial in `J₀` for `-1 / 2 < ν`,
  `ν ≠ 0`.

## Source correspondence

`main.tex` (`arXiv:2407.12157v3`), Section 4.1.3 (lines 469–587)
and Section 7 Conclusion (a), (c) (line 698).

## Formalization notes

* Note 3 (`main.tex:510, 514`): for `j = 1` (`twoJ = 2`), the paper asserts `R_J = L_z^ν`
  (`spinRJ 2 = spinJ0 2`) and `[L_+^ν, L_-^ν] = 2 L_z^ν (1 + 2ν L_z^ν)`. Both are false for
  `ν > -1 / 2`, `ν ≠ 0` (`erratum_spin1_RJ_ne_Lz`, `erratum_spin1_quad_false`); the sharp relations
  are `R_J = 2 J₀² - I` (`exOneRJ_eq`) and `[J₊, J₋] = 2(1 + 2ν) J₀` (`exOne_comm_Jp_Jm`).
-/

public section

namespace Papers.arxiv_2407_12157

open Polynomial
open scoped Matrix

section SpinHalf

/-- Explicit `2 × 2` Cartan matrix `J₀` for `j = 1 / 2`. -/
noncomputable def exHalfJ0 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i k ↦ match i.val, k.val with
    | 0, 0 => 1 / 2
    | 1, 1 => -(1 / 2)
    | _, _ => 0

/-- Definitional unfolding of `exHalfJ0`. -/
theorem exHalfJ0_def :
    exHalfJ0 = Matrix.of fun i k ↦ match i.val, k.val with
      | 0, 0 => (1 / 2 : ℂ)
      | 1, 1 => -(1 / 2)
      | _, _ => 0 := by rfl

/-- Entry evaluation of `exHalfJ0`. -/
theorem exHalfJ0_apply (i k : Fin 2) :
    exHalfJ0 i k = match i.val, k.val with
      | 0, 0 => (1 / 2 : ℂ)
      | 1, 1 => -(1 / 2)
      | _, _ => 0 := by rfl

/-- Explicit `2 × 2` raising matrix `J₊` for `j = 1 / 2` with `(0, 1)` entry `[1]_ν = 1 + 2ν`. -/
noncomputable def exHalfJp (ν : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i k ↦ match i.val, k.val with
    | 0, 1 => 1 + 2 * (ν : ℂ)
    | _, _ => 0

/-- Definitional unfolding of `exHalfJp`. -/
theorem exHalfJp_def (ν : ℝ) :
    exHalfJp ν = Matrix.of fun i k ↦ match i.val, k.val with
      | 0, 1 => 1 + 2 * (ν : ℂ)
      | _, _ => 0 := by rfl

/-- Entry evaluation of `exHalfJp`. -/
theorem exHalfJp_apply (ν : ℝ) (i k : Fin 2) :
    exHalfJp ν i k = match i.val, k.val with
      | 0, 1 => 1 + 2 * (ν : ℂ)
      | _, _ => 0 := by rfl

/-- Explicit `2 × 2` lowering matrix `J₋` for `j = 1 / 2` with `(1, 0)` entry `[1]_ν = 1 + 2ν`. -/
noncomputable def exHalfJm (ν : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i k ↦ match i.val, k.val with
    | 1, 0 => 1 + 2 * (ν : ℂ)
    | _, _ => 0

/-- Definitional unfolding of `exHalfJm`. -/
theorem exHalfJm_def (ν : ℝ) :
    exHalfJm ν = Matrix.of fun i k ↦ match i.val, k.val with
      | 1, 0 => 1 + 2 * (ν : ℂ)
      | _, _ => 0 := by rfl

/-- Entry evaluation of `exHalfJm`. -/
theorem exHalfJm_apply (ν : ℝ) (i k : Fin 2) :
    exHalfJm ν i k = match i.val, k.val with
      | 1, 0 => 1 + 2 * (ν : ℂ)
      | _, _ => 0 := by rfl

/-- Explicit `2 × 2` parity matrix `R_J` for `j = 1 / 2`. -/
noncomputable def exHalfRJ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i k ↦ match i.val, k.val with
    | 0, 0 => 1
    | 1, 1 => -1
    | _, _ => 0

/-- Definitional unfolding of `exHalfRJ`. -/
theorem exHalfRJ_def :
    exHalfRJ = Matrix.of fun i k ↦ match i.val, k.val with
      | 0, 0 => (1 : ℂ)
      | 1, 1 => -1
      | _, _ => 0 := by rfl

/-- Entry evaluation of `exHalfRJ`. -/
theorem exHalfRJ_apply (i k : Fin 2) :
    exHalfRJ i k = match i.val, k.val with
      | 0, 0 => (1 : ℂ)
      | 1, 1 => -1
      | _, _ => 0 := by rfl

/-- `exHalfJ0` equals `spinJ0 1`. -/
theorem exHalfJ0_eq_spinJ0 : exHalfJ0 = spinJ0 1 := by
  ext i k
  rw [exHalfJ0_apply, spinJ0_def]
  fin_cases i <;> fin_cases k <;> norm_num [Matrix.diagonal_apply]

/-- `exHalfRJ` equals `spinRJ 1`. -/
theorem exHalfRJ_eq_spinRJ : exHalfRJ = spinRJ 1 := by
  ext i k
  rw [exHalfRJ_apply, spinRJ_def]
  fin_cases i <;> fin_cases k <;> simp

/-- `exHalfJp ν` equals `spinJp 1 ν` for `-1 / 2 < ν`. -/
theorem exHalfJp_eq_spinJp {ν : ℝ} (hν : -1 / 2 < ν) : exHalfJp ν = spinJp 1 ν := by
  ext i k
  rw [exHalfJp_apply, spinJp_apply_of_lt hν]
  fin_cases i <;> fin_cases k <;>
    simp [dunklGamma_one, Real.sqrt_mul_self (by linarith : (0 : ℝ) ≤ 1 + 2 * ν)]

/-- `exHalfJm ν` equals `spinJm 1 ν` for `-1 / 2 < ν`. -/
theorem exHalfJm_eq_spinJm {ν : ℝ} (hν : -1 / 2 < ν) : exHalfJm ν = spinJm 1 ν := by
  ext i k
  rw [exHalfJm_apply, spinJm_apply_of_lt hν]
  fin_cases i <;> fin_cases k <;>
    simp [dunklGamma_one, Real.sqrt_mul_self (by linarith : (0 : ℝ) ≤ 1 + 2 * ν)]

/-- `exHalfJ0` is half the third Pauli matrix `(1 / 2) • TauCeti.pauli ![0, 0, 1]`. -/
theorem exHalfJ0_eq_pauli : exHalfJ0 = (1 / 2 : ℂ) • TauCeti.pauli ![0, 0, 1] := by
  ext i k
  rw [exHalfJ0_apply, Matrix.smul_apply, smul_eq_mul, TauCeti.pauli_apply]
  fin_cases i <;> fin_cases k <;> simp

/-- For `j = 1 / 2`, `R_J = 2 J₀`. -/
theorem exHalfRJ_eq : exHalfRJ = (2 : ℂ) • exHalfJ0 := by
  ext i k
  rw [exHalfRJ_apply, Matrix.smul_apply, smul_eq_mul, exHalfJ0_apply]
  fin_cases i <;> fin_cases k <;> norm_num

/-- For `j = 1 / 2`, `spinRJ 1 = 2 • spinJ0 1`. -/
theorem spinRJ_one_eq : spinRJ 1 = (2 : ℂ) • spinJ0 1 := by
  rw [← exHalfRJ_eq_spinRJ, ← exHalfJ0_eq_spinJ0, exHalfRJ_eq]

/-- For `j = 1 / 2`, `[J₊, J₋] = (1 + 4ν + 4ν²) σ_z`. -/
theorem exHalf_comm_Jp_Jm (ν : ℝ) :
    exHalfJp ν * exHalfJm ν - exHalfJm ν * exHalfJp ν =
      ((1 + 4 * ν + 4 * ν ^ 2 : ℝ) : ℂ) • TauCeti.pauli ![0, 0, 1] := by
  ext i k
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    TauCeti.pauli_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases k <;> simp [exHalfJp_apply, exHalfJm_apply] <;> ring

/-- Spin-`1 / 2` Pauli commutator on `spinJp 1 ν` and `spinJm 1 ν` for `-1 / 2 < ν`. -/
theorem spinHalf_comm_Jp_Jm {ν : ℝ} (hν : -1 / 2 < ν) :
    spinJp 1 ν * spinJm 1 ν - spinJm 1 ν * spinJp 1 ν =
      ((1 + 4 * ν + 4 * ν ^ 2 : ℝ) : ℂ) • TauCeti.pauli ![0, 0, 1] := by
  rw [← exHalfJp_eq_spinJp hν, ← exHalfJm_eq_spinJm hν, exHalf_comm_Jp_Jm]

section SpinHalfLieTriple

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Conclusion (a): after rescaling `J₊` and `J₋` by `(1 + 2ν)⁻¹` when `ν ≠ -1 / 2`, the
`j = 1 / 2` representation forms a Mathlib `IsSl2Triple` with `h = 2 J₀`. -/
theorem exHalf_isSl2Triple {ν : ℝ} (hν : ν ≠ -1 / 2) :
    IsSl2Triple ((2 : ℂ) • exHalfJ0)
      ((1 + 2 * (ν : ℂ))⁻¹ • exHalfJp ν)
      ((1 + 2 * (ν : ℂ))⁻¹ • exHalfJm ν) := by
  have hneR : (1 + 2 * ν : ℝ) ≠ 0 := fun h0 ↦ hν (by linarith)
  have hne : (1 + 2 * (ν : ℂ)) ≠ 0 := by
    simpa [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul] using
      Complex.ofReal_ne_zero.mpr hneR
  refine
    { h_ne_zero := ?_
      lie_e_f := ?_
      lie_h_e_nsmul := ?_
      lie_h_f_nsmul := ?_ }
  · intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h0
    simp only [Matrix.smul_apply, smul_eq_mul, exHalfJ0_apply, Fin.val_zero,
      Matrix.zero_apply] at h00
    norm_num at h00
  · rw [LieRing.of_associative_ring_bracket, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub,
      exHalf_comm_Jp_Jm, smul_smul, exHalfJ0_eq_pauli, smul_smul]
    congr 1
    have hsq : ((1 + 4 * ν + 4 * ν ^ 2 : ℝ) : ℂ) = (1 + 2 * (ν : ℂ)) * (1 + 2 * (ν : ℂ)) := by
      push_cast; ring
    rw [hsq, ← mul_assoc, mul_assoc (1 + 2 * (ν : ℂ))⁻¹, inv_mul_cancel₀ hne, mul_one,
      inv_mul_cancel₀ hne]
    norm_num
  · rw [LieRing.of_associative_ring_bracket]
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two,
        exHalfJ0_apply, exHalfJp_apply, two_smul]; ring
  · rw [LieRing.of_associative_ring_bracket]
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two,
        exHalfJ0_apply, exHalfJm_apply, two_smul]; ring

/-- Rescaled `spinJ0 1`, `spinJp 1 ν`, `spinJm 1 ν` form an `IsSl2Triple` for `-1 / 2 < ν`. -/
theorem spinHalf_isSl2Triple {ν : ℝ} (hν : -1 / 2 < ν) :
    IsSl2Triple ((2 : ℂ) • spinJ0 1)
      ((1 + 2 * (ν : ℂ))⁻¹ • spinJp 1 ν)
      ((1 + 2 * (ν : ℂ))⁻¹ • spinJm 1 ν) := by
  rw [← exHalfJ0_eq_spinJ0, ← exHalfJp_eq_spinJp hν, ← exHalfJm_eq_spinJm hν]
  exact exHalf_isSl2Triple (ne_of_gt hν)

end SpinHalfLieTriple

end SpinHalf

section SpinOne

/-- Explicit `3 × 3` Cartan matrix `J₀` for `j = 1`. -/
noncomputable def exOneJ0 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i k ↦ match i.val, k.val with
    | 0, 0 => 1
    | 1, 1 => 0
    | 2, 2 => -1
    | _, _ => 0

/-- Definitional unfolding of `exOneJ0`. -/
theorem exOneJ0_def :
    exOneJ0 = Matrix.of fun i k ↦ match i.val, k.val with
      | 0, 0 => (1 : ℂ)
      | 1, 1 => 0
      | 2, 2 => -1
      | _, _ => 0 := by rfl

/-- Entry evaluation of `exOneJ0`. -/
theorem exOneJ0_apply (i k : Fin 3) :
    exOneJ0 i k = match i.val, k.val with
      | 0, 0 => (1 : ℂ)
      | 1, 1 => 0
      | 2, 2 => -1
      | _, _ => 0 := by rfl

/-- Explicit `3 × 3` raising matrix `J₊` for `j = 1` with superdiagonal entry `√(2(1 + 2ν))`. -/
noncomputable def exOneJp (ν : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i k ↦ match i.val, k.val with
    | 0, 1 => (Real.sqrt (2 * (1 + 2 * ν)) : ℂ)
    | 1, 2 => (Real.sqrt (2 * (1 + 2 * ν)) : ℂ)
    | _, _ => 0

/-- Definitional unfolding of `exOneJp`. -/
theorem exOneJp_def (ν : ℝ) :
    exOneJp ν = Matrix.of fun i k ↦ match i.val, k.val with
      | 0, 1 => (Real.sqrt (2 * (1 + 2 * ν)) : ℂ)
      | 1, 2 => (Real.sqrt (2 * (1 + 2 * ν)) : ℂ)
      | _, _ => 0 := by rfl

/-- Entry evaluation of `exOneJp`. -/
theorem exOneJp_apply (ν : ℝ) (i k : Fin 3) :
    exOneJp ν i k = match i.val, k.val with
      | 0, 1 => (Real.sqrt (2 * (1 + 2 * ν)) : ℂ)
      | 1, 2 => (Real.sqrt (2 * (1 + 2 * ν)) : ℂ)
      | _, _ => 0 := by rfl

/-- Explicit `3 × 3` lowering matrix `J₋` for `j = 1` with subdiagonal entry `√(2(1 + 2ν))`. -/
noncomputable def exOneJm (ν : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i k ↦ match i.val, k.val with
    | 1, 0 => (Real.sqrt (2 * (1 + 2 * ν)) : ℂ)
    | 2, 1 => (Real.sqrt (2 * (1 + 2 * ν)) : ℂ)
    | _, _ => 0

/-- Definitional unfolding of `exOneJm`. -/
theorem exOneJm_def (ν : ℝ) :
    exOneJm ν = Matrix.of fun i k ↦ match i.val, k.val with
      | 1, 0 => (Real.sqrt (2 * (1 + 2 * ν)) : ℂ)
      | 2, 1 => (Real.sqrt (2 * (1 + 2 * ν)) : ℂ)
      | _, _ => 0 := by rfl

/-- Entry evaluation of `exOneJm`. -/
theorem exOneJm_apply (ν : ℝ) (i k : Fin 3) :
    exOneJm ν i k = match i.val, k.val with
      | 1, 0 => (Real.sqrt (2 * (1 + 2 * ν)) : ℂ)
      | 2, 1 => (Real.sqrt (2 * (1 + 2 * ν)) : ℂ)
      | _, _ => 0 := by rfl

/-- Explicit `3 × 3` parity matrix `R_J` for `j = 1`. -/
noncomputable def exOneRJ : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i k ↦ match i.val, k.val with
    | 0, 0 => 1
    | 1, 1 => -1
    | 2, 2 => 1
    | _, _ => 0

/-- Definitional unfolding of `exOneRJ`. -/
theorem exOneRJ_def :
    exOneRJ = Matrix.of fun i k ↦ match i.val, k.val with
      | 0, 0 => (1 : ℂ)
      | 1, 1 => -1
      | 2, 2 => 1
      | _, _ => 0 := by rfl

/-- Entry evaluation of `exOneRJ`. -/
theorem exOneRJ_apply (i k : Fin 3) :
    exOneRJ i k = match i.val, k.val with
      | 0, 0 => (1 : ℂ)
      | 1, 1 => -1
      | 2, 2 => 1
      | _, _ => 0 := by rfl

/-- `exOneJ0` equals `spinJ0 2`. -/
theorem exOneJ0_eq_spinJ0 : exOneJ0 = spinJ0 2 := by
  ext i k
  rw [exOneJ0_apply, spinJ0_def]
  fin_cases i <;> fin_cases k <;> norm_num [Matrix.diagonal_apply]

/-- `exOneRJ` equals `spinRJ 2`. -/
theorem exOneRJ_eq_spinRJ : exOneRJ = spinRJ 2 := by
  ext i k
  rw [exOneRJ_apply, spinRJ_def]
  fin_cases i <;> fin_cases k <;> simp

/-- `exOneJp ν` equals `spinJp 2 ν` for `-1 / 2 < ν`. -/
theorem exOneJp_eq_spinJp {ν : ℝ} (hν : -1 / 2 < ν) : exOneJp ν = spinJp 2 ν := by
  ext i k
  rw [exOneJp_apply, spinJp_apply_of_lt hν]
  fin_cases i <;> fin_cases k <;> simp [dunklGamma_one, dunklGamma_two, mul_comm]

/-- `exOneJm ν` equals `spinJm 2 ν` for `-1 / 2 < ν`. -/
theorem exOneJm_eq_spinJm {ν : ℝ} (hν : -1 / 2 < ν) : exOneJm ν = spinJm 2 ν := by
  ext i k
  rw [exOneJm_apply, spinJm_apply_of_lt hν]
  fin_cases i <;> fin_cases k <;> simp [dunklGamma_one, dunklGamma_two, mul_comm]

/-- Erratum 3 disproof (first part): for `j = 1`, `spinRJ 2 ≠ spinJ0 2` (the middle diagonal entry
is `-1` vs `0`). -/
theorem erratum_spin1_RJ_ne_Lz : spinRJ 2 ≠ spinJ0 2 := by
  intro heq
  have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 1 1) heq
  simp only [spinRJ_def, spinJ0_def, Matrix.diagonal_apply_eq] at h11
  norm_num at h11

/-- Sharp repair of `R_J` at `j = 1`: `spinRJ 2 = 2 • (spinJ0 2 * spinJ0 2) - 1`. -/
theorem exOneRJ_eq : spinRJ 2 = (2 : ℂ) • (spinJ0 2 * spinJ0 2) - 1 := by
  rw [← exOneRJ_eq_spinRJ, ← exOneJ0_eq_spinJ0]
  ext i k
  rw [exOneRJ_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.one_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases k <;> norm_num [exOneJ0_apply]

/-- Sharp `j = 1` commutator repair: `[J₊, J₋] = 2(1 + 2ν) J₀` for `-1 / 2 < ν`. -/
theorem exOne_comm_Jp_Jm {ν : ℝ} (hν : -1 / 2 < ν) :
    spinJp 2 ν * spinJm 2 ν - spinJm 2 ν * spinJp 2 ν = (2 * (1 + 2 * (ν : ℂ))) • spinJ0 2 := by
  rw [spin_even_comm_Jp_Jm (twoJ := 2) ⟨1, rfl⟩ hν, spinJ0_def, spinRJ_def]
  simp only [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add,
    Matrix.diagonal_mul_diagonal]
  congr 1
  ext k
  fin_cases k <;> simp only [Pi.smul_apply, smul_eq_mul] <;> norm_num; ring

/-- Erratum 3 disproof (second part): the quadratic algebra claim
`[L₊^ν, L₋^ν] = 2 L_z^ν (1 + 2ν L_z^ν)` fails at `j = 1` for every `ν > -1 / 2` with
`ν ≠ 0`. -/
theorem erratum_spin1_quad_false {ν : ℝ} (hν : -1 / 2 < ν) (hν0 : ν ≠ 0) :
    spinJp 2 ν * spinJm 2 ν - spinJm 2 ν * spinJp 2 ν ≠
      2 • spinJ0 2 * (1 + (2 * (ν : ℂ)) • spinJ0 2) := by
  intro heq
  rw [exOne_comm_Jp_Jm hν, ← Nat.cast_smul_eq_nsmul ℂ 2, smul_mul_assoc, spinJ0_def] at heq
  simp only [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add,
    Matrix.diagonal_mul_diagonal] at heq
  have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 2 2) heq
  simp only [Matrix.diagonal_apply_eq] at h22
  norm_num at h22
  have h8 : (8 : ℂ) * (ν : ℂ) = 0 := by linear_combination -h22
  simp [Complex.ofReal_ne_zero.mpr hν0] at h8

/-- Non-vacuous counterexample witness for `erratum_spin1_quad_false` at `ν = 1`. -/
theorem erratum_spin1_quad_witness :
    (-1 / 2 : ℝ) < 1 ∧ (1 : ℝ) ≠ 0 ∧
      spinJp 2 1 * spinJm 2 1 - spinJm 2 1 * spinJp 2 1 ≠
        2 • spinJ0 2 * (1 + (2 * (1 : ℂ)) • spinJ0 2) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  simpa using erratum_spin1_quad_false (ν := 1) (by norm_num) (by norm_num)

end SpinOne

section SpinThreeHalvesAndTwo

/-- Explicit `4 × 4` Cartan matrix `J₀` for `j = 3 / 2`. -/
noncomputable def exThreeHalvesJ0 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i k ↦ match i.val, k.val with
    | 0, 0 => 3 / 2
    | 1, 1 => 1 / 2
    | 2, 2 => -(1 / 2)
    | 3, 3 => -(3 / 2)
    | _, _ => 0

/-- Definitional unfolding of `exThreeHalvesJ0`. -/
theorem exThreeHalvesJ0_def :
    exThreeHalvesJ0 = Matrix.of fun i k ↦ match i.val, k.val with
      | 0, 0 => (3 / 2 : ℂ)
      | 1, 1 => 1 / 2
      | 2, 2 => -(1 / 2)
      | 3, 3 => -(3 / 2)
      | _, _ => 0 := by rfl

/-- Entry evaluation of `exThreeHalvesJ0`. -/
theorem exThreeHalvesJ0_apply (i k : Fin 4) :
    exThreeHalvesJ0 i k = match i.val, k.val with
      | 0, 0 => (3 / 2 : ℂ)
      | 1, 1 => 1 / 2
      | 2, 2 => -(1 / 2)
      | 3, 3 => -(3 / 2)
      | _, _ => 0 := by rfl

/-- Explicit `4 × 4` raising matrix `J₊` for `j = 3 / 2`. -/
noncomputable def exThreeHalvesJp (ν : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i k ↦ match i.val, k.val with
    | 0, 1 => (Real.sqrt ((3 + 2 * ν) * (1 + 2 * ν)) : ℂ)
    | 1, 2 => 2
    | 2, 3 => (Real.sqrt ((3 + 2 * ν) * (1 + 2 * ν)) : ℂ)
    | _, _ => 0

/-- Definitional unfolding of `exThreeHalvesJp`. -/
theorem exThreeHalvesJp_def (ν : ℝ) :
    exThreeHalvesJp ν = Matrix.of fun i k ↦ match i.val, k.val with
      | 0, 1 => (Real.sqrt ((3 + 2 * ν) * (1 + 2 * ν)) : ℂ)
      | 1, 2 => 2
      | 2, 3 => (Real.sqrt ((3 + 2 * ν) * (1 + 2 * ν)) : ℂ)
      | _, _ => 0 := by rfl

/-- Entry evaluation of `exThreeHalvesJp`. -/
theorem exThreeHalvesJp_apply (ν : ℝ) (i k : Fin 4) :
    exThreeHalvesJp ν i k = match i.val, k.val with
      | 0, 1 => (Real.sqrt ((3 + 2 * ν) * (1 + 2 * ν)) : ℂ)
      | 1, 2 => 2
      | 2, 3 => (Real.sqrt ((3 + 2 * ν) * (1 + 2 * ν)) : ℂ)
      | _, _ => 0 := by rfl

/-- Explicit `4 × 4` lowering matrix `J₋` for `j = 3 / 2`. -/
noncomputable def exThreeHalvesJm (ν : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i k ↦ match i.val, k.val with
    | 1, 0 => (Real.sqrt ((3 + 2 * ν) * (1 + 2 * ν)) : ℂ)
    | 2, 1 => 2
    | 3, 2 => (Real.sqrt ((3 + 2 * ν) * (1 + 2 * ν)) : ℂ)
    | _, _ => 0

/-- Definitional unfolding of `exThreeHalvesJm`. -/
theorem exThreeHalvesJm_def (ν : ℝ) :
    exThreeHalvesJm ν = Matrix.of fun i k ↦ match i.val, k.val with
      | 1, 0 => (Real.sqrt ((3 + 2 * ν) * (1 + 2 * ν)) : ℂ)
      | 2, 1 => 2
      | 3, 2 => (Real.sqrt ((3 + 2 * ν) * (1 + 2 * ν)) : ℂ)
      | _, _ => 0 := by rfl

/-- Entry evaluation of `exThreeHalvesJm`. -/
theorem exThreeHalvesJm_apply (ν : ℝ) (i k : Fin 4) :
    exThreeHalvesJm ν i k = match i.val, k.val with
      | 1, 0 => (Real.sqrt ((3 + 2 * ν) * (1 + 2 * ν)) : ℂ)
      | 2, 1 => 2
      | 3, 2 => (Real.sqrt ((3 + 2 * ν) * (1 + 2 * ν)) : ℂ)
      | _, _ => 0 := by rfl

/-- Explicit `4 × 4` parity matrix `R_J` for `j = 3 / 2`. -/
noncomputable def exThreeHalvesRJ : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i k ↦ match i.val, k.val with
    | 0, 0 => 1
    | 1, 1 => -1
    | 2, 2 => 1
    | 3, 3 => -1
    | _, _ => 0

/-- Definitional unfolding of `exThreeHalvesRJ`. -/
theorem exThreeHalvesRJ_def :
    exThreeHalvesRJ = Matrix.of fun i k ↦ match i.val, k.val with
      | 0, 0 => (1 : ℂ)
      | 1, 1 => -1
      | 2, 2 => 1
      | 3, 3 => -1
      | _, _ => 0 := by rfl

/-- Entry evaluation of `exThreeHalvesRJ`. -/
theorem exThreeHalvesRJ_apply (i k : Fin 4) :
    exThreeHalvesRJ i k = match i.val, k.val with
      | 0, 0 => (1 : ℂ)
      | 1, 1 => -1
      | 2, 2 => 1
      | 3, 3 => -1
      | _, _ => 0 := by rfl

/-- `exThreeHalvesJ0` equals `spinJ0 3`. -/
theorem exThreeHalvesJ0_eq_spinJ0 : exThreeHalvesJ0 = spinJ0 3 := by
  ext i k
  rw [exThreeHalvesJ0_apply, spinJ0_def]
  fin_cases i <;> fin_cases k <;> norm_num [Matrix.diagonal_apply]

/-- `exThreeHalvesRJ` equals `spinRJ 3`. -/
theorem exThreeHalvesRJ_eq_spinRJ : exThreeHalvesRJ = spinRJ 3 := by
  ext i k
  rw [exThreeHalvesRJ_apply, spinRJ_def]
  fin_cases i <;> fin_cases k <;> norm_num [Matrix.diagonal_apply]

/-- `exThreeHalvesJp ν` equals `spinJp 3 ν` for `-1 / 2 < ν`. -/
theorem exThreeHalvesJp_eq_spinJp {ν : ℝ} (hν : -1 / 2 < ν) :
    exThreeHalvesJp ν = spinJp 3 ν := by
  ext i k
  rw [exThreeHalvesJp_apply, spinJp_apply_of_lt hν]
  fin_cases i <;> fin_cases k <;>
    simp [dunklGamma_one, dunklGamma_two, dunklGamma_three, mul_comm]

/-- `exThreeHalvesJm ν` equals `spinJm 3 ν` for `-1 / 2 < ν`. -/
theorem exThreeHalvesJm_eq_spinJm {ν : ℝ} (hν : -1 / 2 < ν) :
    exThreeHalvesJm ν = spinJm 3 ν := by
  ext i k
  rw [exThreeHalvesJm_apply, spinJm_apply_of_lt hν]
  fin_cases i <;> fin_cases k <;>
    simp [dunklGamma_one, dunklGamma_two, dunklGamma_three, mul_comm]

/-- Explicit diagonal commutator `[J₊, J₋]` for `j = 3 / 2` matching the odd-`2j` law
`2 J₀ + 2ν(2ν + 4) R_J` for `-1 / 2 < ν`. -/
theorem exThreeHalves_comm_Jp_Jm {ν : ℝ} (hν : -1 / 2 < ν) :
    exThreeHalvesJp ν * exThreeHalvesJm ν - exThreeHalvesJm ν * exThreeHalvesJp ν =
      Matrix.diagonal fun k ↦ match k.val with
        | 0 => 3 + 8 * (ν : ℂ) + 4 * (ν : ℂ) ^ 2
        | 1 => 1 - 8 * (ν : ℂ) - 4 * (ν : ℂ) ^ 2
        | 2 => -1 + 8 * (ν : ℂ) + 4 * (ν : ℂ) ^ 2
        | _ => -3 - 8 * (ν : ℂ) - 4 * (ν : ℂ) ^ 2 := by
  rw [exThreeHalvesJp_eq_spinJp hν, exThreeHalvesJm_eq_spinJm hν,
    spin_odd_comm_Jp_Jm (twoJ := 3) ⟨1, rfl⟩ hν, spinJ0_def, spinRJ_def]
  simp only [← Matrix.diagonal_smul, Matrix.diagonal_add]
  congr 1
  ext k
  fin_cases k <;> simp <;> ring

/-- Explicit `j = 3 / 2` commutator in terms of `exThreeHalvesJ0` and `exThreeHalvesRJ` for
`-1 / 2 < ν`. -/
theorem exThreeHalves_comm_Jp_Jm_eq {ν : ℝ} (hν : -1 / 2 < ν) :
    exThreeHalvesJp ν * exThreeHalvesJm ν - exThreeHalvesJm ν * exThreeHalvesJp ν =
      (2 : ℂ) • exThreeHalvesJ0 + (2 * (ν : ℂ) * (2 * ν + 4)) • exThreeHalvesRJ := by
  have hcoeff : (2 * (ν : ℂ) * (2 * ν + ((3 : ℕ) : ℂ) + 1)) = 2 * (ν : ℂ) * (2 * ν + 4) := by
    push_cast; ring
  rw [exThreeHalvesJp_eq_spinJp hν, exThreeHalvesJm_eq_spinJm hν, exThreeHalvesJ0_eq_spinJ0,
    exThreeHalvesRJ_eq_spinRJ, spin_odd_comm_Jp_Jm (twoJ := 3) ⟨1, rfl⟩ hν, hcoeff]

/-- Explicit `5 × 5` Cartan matrix `J₀` for `j = 2`. -/
noncomputable def exTwoJ0 : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i k ↦ match i.val, k.val with
    | 0, 0 => 2
    | 1, 1 => 1
    | 2, 2 => 0
    | 3, 3 => -1
    | 4, 4 => -2
    | _, _ => 0

/-- Definitional unfolding of `exTwoJ0`. -/
theorem exTwoJ0_def :
    exTwoJ0 = Matrix.of fun i k ↦ match i.val, k.val with
      | 0, 0 => (2 : ℂ)
      | 1, 1 => 1
      | 2, 2 => 0
      | 3, 3 => -1
      | 4, 4 => -2
      | _, _ => 0 := by rfl

/-- Entry evaluation of `exTwoJ0`. -/
theorem exTwoJ0_apply (i k : Fin 5) :
    exTwoJ0 i k = match i.val, k.val with
      | 0, 0 => (2 : ℂ)
      | 1, 1 => 1
      | 2, 2 => 0
      | 3, 3 => -1
      | 4, 4 => -2
      | _, _ => 0 := by rfl

/-- Explicit `5 × 5` raising matrix `J₊` for `j = 2`. -/
noncomputable def exTwoJp (ν : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i k ↦ match i.val, k.val with
    | 0, 1 => (Real.sqrt (4 * (1 + 2 * ν)) : ℂ)
    | 1, 2 => (Real.sqrt ((3 + 2 * ν) * 2) : ℂ)
    | 2, 3 => (Real.sqrt ((3 + 2 * ν) * 2) : ℂ)
    | 3, 4 => (Real.sqrt (4 * (1 + 2 * ν)) : ℂ)
    | _, _ => 0

/-- Definitional unfolding of `exTwoJp`. -/
theorem exTwoJp_def (ν : ℝ) :
    exTwoJp ν = Matrix.of fun i k ↦ match i.val, k.val with
      | 0, 1 => (Real.sqrt (4 * (1 + 2 * ν)) : ℂ)
      | 1, 2 => (Real.sqrt ((3 + 2 * ν) * 2) : ℂ)
      | 2, 3 => (Real.sqrt ((3 + 2 * ν) * 2) : ℂ)
      | 3, 4 => (Real.sqrt (4 * (1 + 2 * ν)) : ℂ)
      | _, _ => 0 := by rfl

/-- Entry evaluation of `exTwoJp`. -/
theorem exTwoJp_apply (ν : ℝ) (i k : Fin 5) :
    exTwoJp ν i k = match i.val, k.val with
      | 0, 1 => (Real.sqrt (4 * (1 + 2 * ν)) : ℂ)
      | 1, 2 => (Real.sqrt ((3 + 2 * ν) * 2) : ℂ)
      | 2, 3 => (Real.sqrt ((3 + 2 * ν) * 2) : ℂ)
      | 3, 4 => (Real.sqrt (4 * (1 + 2 * ν)) : ℂ)
      | _, _ => 0 := by rfl

/-- Explicit `5 × 5` lowering matrix `J₋` for `j = 2`. -/
noncomputable def exTwoJm (ν : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i k ↦ match i.val, k.val with
    | 1, 0 => (Real.sqrt (4 * (1 + 2 * ν)) : ℂ)
    | 2, 1 => (Real.sqrt ((3 + 2 * ν) * 2) : ℂ)
    | 3, 2 => (Real.sqrt ((3 + 2 * ν) * 2) : ℂ)
    | 4, 3 => (Real.sqrt (4 * (1 + 2 * ν)) : ℂ)
    | _, _ => 0

/-- Definitional unfolding of `exTwoJm`. -/
theorem exTwoJm_def (ν : ℝ) :
    exTwoJm ν = Matrix.of fun i k ↦ match i.val, k.val with
      | 1, 0 => (Real.sqrt (4 * (1 + 2 * ν)) : ℂ)
      | 2, 1 => (Real.sqrt ((3 + 2 * ν) * 2) : ℂ)
      | 3, 2 => (Real.sqrt ((3 + 2 * ν) * 2) : ℂ)
      | 4, 3 => (Real.sqrt (4 * (1 + 2 * ν)) : ℂ)
      | _, _ => 0 := by rfl

/-- Entry evaluation of `exTwoJm`. -/
theorem exTwoJm_apply (ν : ℝ) (i k : Fin 5) :
    exTwoJm ν i k = match i.val, k.val with
      | 1, 0 => (Real.sqrt (4 * (1 + 2 * ν)) : ℂ)
      | 2, 1 => (Real.sqrt ((3 + 2 * ν) * 2) : ℂ)
      | 3, 2 => (Real.sqrt ((3 + 2 * ν) * 2) : ℂ)
      | 4, 3 => (Real.sqrt (4 * (1 + 2 * ν)) : ℂ)
      | _, _ => 0 := by rfl

/-- Explicit `5 × 5` parity matrix `R_J` for `j = 2`. -/
noncomputable def exTwoRJ : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i k ↦ match i.val, k.val with
    | 0, 0 => 1
    | 1, 1 => -1
    | 2, 2 => 1
    | 3, 3 => -1
    | 4, 4 => 1
    | _, _ => 0

/-- Definitional unfolding of `exTwoRJ`. -/
theorem exTwoRJ_def :
    exTwoRJ = Matrix.of fun i k ↦ match i.val, k.val with
      | 0, 0 => (1 : ℂ)
      | 1, 1 => -1
      | 2, 2 => 1
      | 3, 3 => -1
      | 4, 4 => 1
      | _, _ => 0 := by rfl

/-- Entry evaluation of `exTwoRJ`. -/
theorem exTwoRJ_apply (i k : Fin 5) :
    exTwoRJ i k = match i.val, k.val with
      | 0, 0 => (1 : ℂ)
      | 1, 1 => -1
      | 2, 2 => 1
      | 3, 3 => -1
      | 4, 4 => 1
      | _, _ => 0 := by rfl

/-- `exTwoJ0` equals `spinJ0 4`. -/
theorem exTwoJ0_eq_spinJ0 : exTwoJ0 = spinJ0 4 := by
  ext i k
  rw [exTwoJ0_apply, spinJ0_def]
  fin_cases i <;> fin_cases k <;> norm_num [Matrix.diagonal_apply]

/-- `exTwoRJ` equals `spinRJ 4`. -/
theorem exTwoRJ_eq_spinRJ : exTwoRJ = spinRJ 4 := by
  ext i k
  rw [exTwoRJ_apply, spinRJ_def]
  fin_cases i <;> fin_cases k <;> norm_num [Matrix.diagonal_apply]

/-- `exTwoJp ν` equals `spinJp 4 ν` for `-1 / 2 < ν`. -/
theorem exTwoJp_eq_spinJp {ν : ℝ} (hν : -1 / 2 < ν) : exTwoJp ν = spinJp 4 ν := by
  ext i k
  rw [exTwoJp_apply, spinJp_apply_of_lt hν]
  fin_cases i <;> fin_cases k <;>
    simp [dunklGamma_one, dunklGamma_two, dunklGamma_three, dunklGamma_four, mul_comm]

/-- `exTwoJm ν` equals `spinJm 4 ν` for `-1 / 2 < ν`. -/
theorem exTwoJm_eq_spinJm {ν : ℝ} (hν : -1 / 2 < ν) : exTwoJm ν = spinJm 4 ν := by
  ext i k
  rw [exTwoJm_apply, spinJm_apply_of_lt hν]
  fin_cases i <;> fin_cases k <;>
    simp [dunklGamma_one, dunklGamma_two, dunklGamma_three, dunklGamma_four, mul_comm]

/-- Explicit diagonal commutator `[J₊, J₋]` for `j = 2` matching the even-`2j` law
`2 J₀ (I + 2ν R_J)` for `-1 / 2 < ν`. -/
theorem exTwo_comm_Jp_Jm {ν : ℝ} (hν : -1 / 2 < ν) :
    exTwoJp ν * exTwoJm ν - exTwoJm ν * exTwoJp ν =
      Matrix.diagonal fun k ↦ match k.val with
        | 0 => 4 + 8 * (ν : ℂ)
        | 1 => 2 - 4 * (ν : ℂ)
        | 2 => 0
        | 3 => -2 + 4 * (ν : ℂ)
        | _ => -4 - 8 * (ν : ℂ) := by
  rw [exTwoJp_eq_spinJp hν, exTwoJm_eq_spinJm hν,
    spin_even_comm_Jp_Jm (twoJ := 4) ⟨2, rfl⟩ hν, spinJ0_def, spinRJ_def]
  simp only [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add,
    Matrix.diagonal_mul_diagonal]
  congr 1
  ext k
  fin_cases k <;> simp only [Pi.smul_apply, smul_eq_mul] <;> norm_num <;> ring

/-- Explicit `j = 2` commutator in terms of `exTwoJ0` and `exTwoRJ` for `-1 / 2 < ν`. -/
theorem exTwo_comm_Jp_Jm_eq {ν : ℝ} (hν : -1 / 2 < ν) :
    exTwoJp ν * exTwoJm ν - exTwoJm ν * exTwoJp ν =
      (2 : ℂ) • (exTwoJ0 * (1 + (2 * (ν : ℂ)) • exTwoRJ)) := by
  rw [exTwoJp_eq_spinJp hν, exTwoJm_eq_spinJm hν, exTwoJ0_eq_spinJ0, exTwoRJ_eq_spinRJ]
  exact spin_even_comm_Jp_Jm ⟨2, rfl⟩ hν

end SpinThreeHalvesAndTwo

section ConclusionC

/-- Conclusion (c) for `j = 3 / 2`: when `-1 / 2 < ν` and `ν ≠ 0`, `[J₊, J₋]` is not of the
form `a • J₀ + b • J₀²`, so the algebra is neither ordinary `su(2)` nor quadratic. -/
theorem spinThreeHalves_not_poly_in_J0 {ν : ℝ} (hν : -1 / 2 < ν) (hν0 : ν ≠ 0) :
    ¬ ∃ a b : ℂ, spinJp 3 ν * spinJm 3 ν - spinJm 3 ν * spinJp 3 ν =
      a • spinJ0 3 + b • (spinJ0 3 * spinJ0 3) := by
  rintro ⟨a, b, hab⟩
  rw [spin_odd_comm_Jp_Jm (twoJ := 3) ⟨1, rfl⟩ hν, spinJ0_def, spinRJ_def,
    Matrix.diagonal_mul_diagonal] at hab
  have h0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 0 0) hab
  have h1 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 1 1) hab
  have h2 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 2 2) hab
  have h3 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 3 3) hab
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_apply_eq] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  have hpoly : (32 : ℂ) * (ν : ℂ) * ((ν : ℂ) + 2) = 0 := by
    linear_combination h0 - h3 - 3 * (h1 - h2)
  have hnu2 : (ν : ℂ) + 2 ≠ 0 := by
    simpa [Complex.ofReal_add] using Complex.ofReal_ne_zero.mpr (by linarith : (ν + 2 : ℝ) ≠ 0)
  simp [Complex.ofReal_ne_zero.mpr hν0, hnu2] at hpoly

/-- Conclusion (c) for `j = 2`: when `-1 / 2 < ν` and `ν ≠ 0`, `[J₊, J₋]` is not of the form
`a • J₀ + b • J₀²`, so the algebra is neither ordinary `su(2)` nor quadratic. -/
theorem spinTwo_not_poly_in_J0 {ν : ℝ} (hν : -1 / 2 < ν) (hν0 : ν ≠ 0) :
    ¬ ∃ a b : ℂ, spinJp 4 ν * spinJm 4 ν - spinJm 4 ν * spinJp 4 ν =
      a • spinJ0 4 + b • (spinJ0 4 * spinJ0 4) := by
  rintro ⟨a, b, hab⟩
  rw [spin_even_comm_Jp_Jm (twoJ := 4) ⟨2, rfl⟩ hν, spinJ0_def, spinRJ_def] at hab
  simp only [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add,
    Matrix.diagonal_mul_diagonal] at hab
  have h0 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℂ ↦ M 0 0) hab
  have h1 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℂ ↦ M 1 1) hab
  have h3 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℂ ↦ M 3 3) hab
  have h4 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℂ ↦ M 4 4) hab
  simp only [Matrix.diagonal_apply_eq] at h0 h1 h3 h4
  norm_num at h0 h1 h3 h4
  have hzero : (32 : ℂ) * (ν : ℂ) = 0 := by linear_combination h0 - h4 - 2 * (h1 - h3)
  simp [Complex.ofReal_ne_zero.mpr hν0] at hzero

/-- Conclusion (c) in general (`j = 3 / 2, 2, 5 / 2, ...`): for every `twoJ ≥ 3`, `-1 / 2 < ν`,
and `ν ≠ 0`, `[J₊, J₋]` is not equal to any quadratic polynomial `c • 1 + a • J₀ + b • J₀²`. -/
theorem spin_not_quadratic_in_J0_of_ge {twoJ : ℕ} (hJ : 3 ≤ twoJ) {ν : ℝ}
    (hν : -1 / 2 < ν) (hν0 : ν ≠ 0) :
    ¬ ∃ c a b : ℂ, spinJp twoJ ν * spinJm twoJ ν - spinJm twoJ ν * spinJp twoJ ν =
      c • (1 : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ) +
        a • spinJ0 twoJ + b • (spinJ0 twoJ * spinJ0 twoJ) := by
  rintro ⟨c, a, b, hcab⟩
  have hcast_m1 : ((twoJ - 1 : ℕ) : ℂ) = (twoJ : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ twoJ), Nat.cast_one]
  have hpow_m1 : (-1 : ℂ) ^ (twoJ - 1) = -((-1 : ℂ) ^ twoJ) := by
    have hmul : (-1 : ℂ) ^ (twoJ - 1) * (-1 : ℂ) = (-1 : ℂ) ^ twoJ := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ twoJ)]
    linear_combination -hmul
  have hnuC : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0
  have h2J0 : (twoJ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2J2 : (twoJ : ℂ) - 2 ≠ 0 := by
    have hgt : (2 : ℝ) < twoJ := by exact_mod_cast (by omega : 2 < twoJ)
    simpa using Complex.ofReal_ne_zero.mpr (by linarith : ((twoJ : ℝ) - 2) ≠ 0)
  rcases Nat.even_or_odd twoJ with hev | hodd
  · rw [spin_even_comm_Jp_Jm hev hν, spinJ0_def, spinRJ_def] at hcab
    simp only [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add,
      Matrix.diagonal_mul_diagonal] at hcab
    have h0 := congrArg
      (fun M : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ ↦ M ⟨0, by omega⟩ ⟨0, by omega⟩) hcab
    have h1 := congrArg
      (fun M : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ ↦ M ⟨1, by omega⟩ ⟨1, by omega⟩) hcab
    have hm1 := congrArg (fun M : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ ↦
      M ⟨twoJ - 1, by omega⟩ ⟨twoJ - 1, by omega⟩) hcab
    have hlast := congrArg (fun M : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ ↦
      M ⟨twoJ, by omega⟩ ⟨twoJ, by omega⟩) hcab
    simp only [Matrix.diagonal_apply_eq, Pi.smul_apply, smul_eq_mul,
      Nat.cast_zero, sub_zero, pow_zero, Nat.cast_one, pow_one, hcast_m1, hpow_m1,
      hev.neg_one_pow] at h0 h1 hm1 hlast
    have hzero : (8 : ℂ) * (twoJ : ℂ) * ((twoJ : ℂ) - 2) * (ν : ℂ) = 0 := by
      linear_combination ((twoJ : ℂ) - 2) * (h0 - hlast) - (twoJ : ℂ) * (h1 - hm1)
    simp [h2J0, h2J2, hnuC] at hzero
  · rw [spin_odd_comm_Jp_Jm hodd hν, spinJ0_def, spinRJ_def] at hcab
    simp only [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add,
      Matrix.diagonal_mul_diagonal] at hcab
    have h0 := congrArg
      (fun M : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ ↦ M ⟨0, by omega⟩ ⟨0, by omega⟩) hcab
    have h1 := congrArg
      (fun M : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ ↦ M ⟨1, by omega⟩ ⟨1, by omega⟩) hcab
    have hm1 := congrArg (fun M : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ ↦
      M ⟨twoJ - 1, by omega⟩ ⟨twoJ - 1, by omega⟩) hcab
    have hlast := congrArg (fun M : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ ↦
      M ⟨twoJ, by omega⟩ ⟨twoJ, by omega⟩) hcab
    simp only [Matrix.diagonal_apply_eq, Pi.smul_apply, smul_eq_mul,
      Nat.cast_zero, sub_zero, pow_zero, Nat.cast_one, pow_one, hcast_m1, hpow_m1,
      hodd.neg_one_pow] at h0 h1 hm1 hlast
    have hzero :
        (8 : ℂ) * ((twoJ : ℂ) - 1) * (ν : ℂ) * (2 * (ν : ℂ) + twoJ + 1) = 0 := by
      linear_combination ((twoJ : ℂ) - 2) * (h0 - hlast) - (twoJ : ℂ) * (h1 - hm1)
    have h2J1 : (twoJ : ℂ) - 1 ≠ 0 := by
      have hgt : (1 : ℝ) < twoJ := by exact_mod_cast (by omega : 1 < twoJ)
      simpa using Complex.ofReal_ne_zero.mpr (by linarith : ((twoJ : ℝ) - 1) ≠ 0)
    have hlin : 2 * (ν : ℂ) + twoJ + 1 ≠ 0 := by
      have hpos : (0 : ℝ) < 2 * ν + twoJ + 1 := by
        have hgt : (3 : ℝ) ≤ twoJ := by exact_mod_cast hJ
        linarith
      simpa [Complex.ofReal_add, Complex.ofReal_mul] using
        Complex.ofReal_ne_zero.mpr hpos.ne'
    simp [h2J1, hnuC, hlin] at hzero

/-- Conclusion (c) in general (`j = 3 / 2, 2, 5 / 2, ...`): for every `twoJ ≥ 3`, `-1 / 2 < ν`,
and `ν ≠ 0`, `[J₊, J₋]` is not of the form `a • J₀ + b • J₀²`. -/
theorem spin_not_poly_in_J0_of_ge {twoJ : ℕ} (hJ : 3 ≤ twoJ) {ν : ℝ}
    (hν : -1 / 2 < ν) (hν0 : ν ≠ 0) :
    ¬ ∃ a b : ℂ, spinJp twoJ ν * spinJm twoJ ν - spinJm twoJ ν * spinJp twoJ ν =
      a • spinJ0 twoJ + b • (spinJ0 twoJ * spinJ0 twoJ) := by
  rintro ⟨a, b, hab⟩
  exact spin_not_quadratic_in_J0_of_ge hJ hν hν0 ⟨0, a, b, by simpa using hab⟩

end ConclusionC

end Papers.arxiv_2407_12157
