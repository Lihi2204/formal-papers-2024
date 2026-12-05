module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Goubault de Brugière, Simon
   Martiel, "Faster and shorter synthesis of Hamiltonian simulation circuits", arXiv:2404.03280,
   https://arxiv.org/abs/2404.03280. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import Papers.arxiv_2404_03280.Pauli

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Elementary Clifford Gates and Vectorized Conjugation Rules

This module formalizes the four elementary Clifford gates `CNOT`, `H`, `√X = R_X(π / 2)`, and `S`
and their vectorized Pauli conjugation laws from Section 2.1 (`main.tex:113-148`) of
Timothée Goubault de Brugière and Simon Martiel, *Faster and shorter synthesis of Hamiltonian
simulation circuits* (`arXiv:2404.03280`).

## Main definitions

* `Papers.arxiv_2404_03280.phaseSMatrix`, `gateS`: the single-qubit phase gate `S = diag(1, i)`.
* `Papers.arxiv_2404_03280.sqrtXMatrix`, `gateSqrtX`: the single-qubit `√X = R_X(π / 2)` gate.
* `Papers.arxiv_2404_03280.singleEmb`, `pairEmb`: wire embeddings into `Fin n`.
* `Papers.arxiv_2404_03280.conjCnot`, `conjH`, `conjSqrtX`, `conjS`: vectorized conjugation
  updates on `PauliVec n`.

## Main results

* `Papers.arxiv_2404_03280.sqrtXMatrix_eq_rx_pi_div_two`: `√X = cos(π / 4) I - i sin(π / 4) X`.
* `Papers.arxiv_2404_03280.hadamardMatrix_mul_sqrtXMatrix_mul_hadamardMatrix`:
  `H · √X · H = (1 - i)/√2 · S`.
* `Papers.arxiv_2404_03280.hadamard_conj_pauliPlusMatrix`, `sqrtX_conj_pauliPlusMatrix`,
  `gateS_conj_pauliPlusMatrix`, `cnot_conj_pauliPlusMatrix`: exact `2ⁿ × 2ⁿ` matrix conjugation
  soundness for `H`, `√X`, `S`, and `CNOT`.
* `Papers.arxiv_2404_03280.isClifford_cnot`, `isClifford_hadamard`, `isClifford_sqrtX`,
  `isClifford_gateS`: all four elementary gates lie in `IsClifford`.
* `Papers.arxiv_2404_03280.source_note_cnot_unchanged_indices_counterexample`,
  `source_note_gateS_unchanged_indices_counterexample`: witnesses for the untouched-index typos in
  `main.tex:117` and `main.tex:138`.
-/

public section

namespace Papers.arxiv_2404_03280

open Matrix Finset Cslib.Quantum Cslib.BitString

/-! ### Elementary single-qubit Clifford gates (`S` and `√X`) -/

/-- The single-qubit phase matrix `S = diag(1, i)`. -/
noncomputable def phaseSMatrix : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b => if b then Complex.I else 1

@[simp]
theorem phaseSMatrix_apply (b c : Bool) :
    phaseSMatrix b c = if b = c then (if b then Complex.I else 1) else 0 := by
  simp [phaseSMatrix, Matrix.diagonal_apply]

theorem phaseSMatrix_mem_unitaryGroup : phaseSMatrix ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;>
    simp [phaseSMatrix_apply, Matrix.mul_apply, star_eq_conjTranspose, Complex.conj_I]

/-- The single-qubit `S` gate on `Gate 1` (`main.tex:113, 136`). -/
noncomputable def gateS : Gate 1 :=
  ⟨phaseSMatrix.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr phaseSMatrix_mem_unitaryGroup⟩

theorem gateS_apply (y x : Fin 1 → Bool) :
    (gateS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if y 0 then Complex.I else 1) else 0 := by
  change phaseSMatrix (y 0) (x 0) = _
  rw [phaseSMatrix_apply]

/-- The single-qubit `√X = R_X(π / 2) = (1 / √2) [[1, -i], [-i, 1]]` matrix
(`main.tex:113, 128`). -/
noncomputable def sqrtXMatrix : Matrix Bool Bool ℂ :=
  fun b c => (if b = c then (1 : ℂ) else -Complex.I) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

@[simp]
theorem sqrtXMatrix_apply (b c : Bool) :
    sqrtXMatrix b c =
      (if b = c then (1 : ℂ) else -Complex.I) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by rfl

private theorem inv_sqrt_two_mul_self_complex :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem sqrtXMatrix_mem_unitaryGroup : sqrtXMatrix ∈ unitaryGroup Bool ℂ := by
  have h2 := inv_sqrt_two_mul_self_complex
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, sqrtXMatrix_apply,
      Fintype.sum_bool, Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Complex.star_def, map_mul, Complex.conj_ofReal, map_neg, Complex.conj_I, map_one, neg_neg]
  · linear_combination (2 : ℂ) * h2 - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 * hI2
  · ring
  · ring
  · linear_combination (2 : ℂ) * h2 - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 * hI2

/-- The single-qubit `√X = R_X(π / 2)` gate on `Gate 1` (`main.tex:113, 128`). -/
noncomputable def gateSqrtX : Gate 1 :=
  ⟨sqrtXMatrix.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr sqrtXMatrix_mem_unitaryGroup⟩

theorem gateSqrtX_apply (y x : Fin 1 → Bool) :
    (gateSqrtX : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      (if y 0 = x 0 then (1 : ℂ) else -Complex.I) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by rfl

/-- `sqrtXMatrix` equals the Pauli rotation `R_X(π / 2) = cos(π / 4) I - i sin(π / 4) X`. -/
theorem sqrtXMatrix_eq_rx_pi_div_two :
    sqrtXMatrix = (Real.cos (Real.pi / 4) : ℂ) • (1 : Matrix Bool Bool ℂ) -
      (Complex.I * (Real.sin (Real.pi / 4) : ℂ)) • pauliX := by
  have hsqrt : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    have hpos : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hpos]
    exact Real.sq_sqrt (by norm_num)
  have hcs : Real.cos (Real.pi / 4) = (Real.sqrt 2)⁻¹ := by
    rw [Real.cos_pi_div_four, hsqrt]
  have hsn : Real.sin (Real.pi / 4) = (Real.sqrt 2)⁻¹ := by
    rw [Real.sin_pi_div_four, hsqrt]
  ext b c
  cases b <;> cases c <;> simp [sqrtXMatrix_apply, pauliX_apply, hcs, hsn]

/-- Relation between `S`, `H`, and `√X`: `H · √X · H = (1 - i)/√2 · S`, showing that `S` is
generated by `{H, √X}` up to a global phase. -/
theorem hadamardMatrix_mul_sqrtXMatrix_mul_hadamardMatrix :
    Gate.hadamardMatrix * sqrtXMatrix * Gate.hadamardMatrix =
      ((1 - Complex.I) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • phaseSMatrix := by
  have h2 := inv_sqrt_two_mul_self_complex
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Gate.hadamardMatrix, sqrtXMatrix_apply, phaseSMatrix_apply,
      Matrix.smul_apply, smul_eq_mul, Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false,
      Bool.and_self, Bool.and_false, Bool.false_and, ↓reduceIte]
  · linear_combination (2 * (1 - Complex.I) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * h2
  · ring
  · ring
  · linear_combination (2 * (1 + Complex.I) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * h2 +
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * hI2

/-! ### Wire embeddings and vectorized Clifford conjugation rules (`main.tex:115-145`) -/

/-- Single-qubit wire embedding `Fin 1 ↪ Fin n` selecting qubit `i`. -/
@[expose] def singleEmb {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n where
  toFun _ := i
  inj' _ _ _ := Subsingleton.elim _ _

/-- Two-qubit wire embedding `Fin 2 ↪ Fin n` selecting distinct qubits `(i, j)`. -/
@[expose] def pairEmb {n : ℕ} (i j : Fin n) (hij : i ≠ j) : Fin 2 ↪ Fin n where
  toFun k := if k = 0 then i else j
  inj' a b h := by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h hij
    · exact absurd h.symm hij
    · rfl

@[simp]
theorem pairEmb_zero {n : ℕ} (i j : Fin n) (hij : i ≠ j) : pairEmb i j hij 0 = i := by rfl

@[simp]
theorem pairEmb_one {n : ℕ} (i j : Fin n) (hij : i ≠ j) : pairEmb i j hij 1 = j := by rfl

/-- Vectorized conjugation by `CNOT_{i,j}` (control `i`, target `j`, `i ≠ j`; `main.tex:115-119`):
`z'[i] = z[i] ⊕ z[j]`, `x'[j] = x[j] ⊕ x[i]`, all other bits unchanged. -/
@[expose] def conjCnot {n : ℕ} (i j : Fin n) (_hij : i ≠ j) (v : PauliVec n) : PauliVec n where
  z := Function.update v.z i (v.z i ^^ v.z j)
  x := Function.update v.x j (v.x j ^^ v.x i)

/-- Vectorized conjugation by `H_i` (`main.tex:121-126`): swaps `z[i]` and `x[i]`. -/
@[expose] def conjH {n : ℕ} (i : Fin n) (v : PauliVec n) : PauliVec n where
  z := Function.update v.z i (v.x i)
  x := Function.update v.x i (v.z i)

/-- Vectorized conjugation by `√X_i` (`main.tex:128-133`): `x'[i] = x[i] ⊕ z[i]`. -/
@[expose] def conjSqrtX {n : ℕ} (i : Fin n) (v : PauliVec n) : PauliVec n where
  z := v.z
  x := Function.update v.x i (v.x i ^^ v.z i)

/-- Vectorized conjugation by `S_i` (`main.tex:136-141`): `z'[i] = z[i] ⊕ x[i]`. -/
@[expose] def conjS {n : ℕ} (i : Fin n) (v : PauliVec n) : PauliVec n where
  z := Function.update v.z i (v.z i ^^ v.x i)
  x := v.x

@[simp]
theorem conjCnot_z {n : ℕ} (i j : Fin n) (hij : i ≠ j) (v : PauliVec n) (k : Fin n) :
    (conjCnot i j hij v).z k = if k = i then (v.z i ^^ v.z j) else v.z k := by
  simp [conjCnot, Function.update_apply]

@[simp]
theorem conjCnot_x {n : ℕ} (i j : Fin n) (hij : i ≠ j) (v : PauliVec n) (k : Fin n) :
    (conjCnot i j hij v).x k = if k = j then (v.x j ^^ v.x i) else v.x k := by
  simp [conjCnot, Function.update_apply]

@[simp]
theorem conjH_z {n : ℕ} (i : Fin n) (v : PauliVec n) (k : Fin n) :
    (conjH i v).z k = if k = i then v.x i else v.z k := by
  simp [conjH, Function.update_apply]

@[simp]
theorem conjH_x {n : ℕ} (i : Fin n) (v : PauliVec n) (k : Fin n) :
    (conjH i v).x k = if k = i then v.z i else v.x k := by
  simp [conjH, Function.update_apply]

@[simp]
theorem conjSqrtX_z {n : ℕ} (i : Fin n) (v : PauliVec n) (k : Fin n) :
    (conjSqrtX i v).z k = v.z k := by rfl

@[simp]
theorem conjSqrtX_x {n : ℕ} (i : Fin n) (v : PauliVec n) (k : Fin n) :
    (conjSqrtX i v).x k = if k = i then (v.x i ^^ v.z i) else v.x k := by
  simp [conjSqrtX, Function.update_apply]

@[simp]
theorem conjS_z {n : ℕ} (i : Fin n) (v : PauliVec n) (k : Fin n) :
    (conjS i v).z k = if k = i then (v.z i ^^ v.x i) else v.z k := by
  simp [conjS, Function.update_apply]

@[simp]
theorem conjS_x {n : ℕ} (i : Fin n) (v : PauliVec n) (k : Fin n) :
    (conjS i v).x k = v.x k := by rfl

theorem conjCnot_z_ctrl {n : ℕ} (i j : Fin n) (hij : i ≠ j) (v : PauliVec n) :
    (conjCnot i j hij v).z i = (v.z i ^^ v.z j) := by simp

theorem conjCnot_z_targ {n : ℕ} (i j : Fin n) (hij : i ≠ j) (v : PauliVec n) :
    (conjCnot i j hij v).z j = v.z j := by simp [hij.symm]

theorem conjCnot_z_ne {n : ℕ} {i j k : Fin n} {hij : i ≠ j} (hki : k ≠ i) (_hkj : k ≠ j)
    (v : PauliVec n) : (conjCnot i j hij v).z k = v.z k := by simp [hki]

theorem conjCnot_x_ctrl {n : ℕ} (i j : Fin n) (hij : i ≠ j) (v : PauliVec n) :
    (conjCnot i j hij v).x i = v.x i := by simp [hij]

theorem conjCnot_x_targ {n : ℕ} (i j : Fin n) (hij : i ≠ j) (v : PauliVec n) :
    (conjCnot i j hij v).x j = (v.x j ^^ v.x i) := by simp

theorem conjCnot_x_ne {n : ℕ} {i j k : Fin n} {hij : i ≠ j} (_hki : k ≠ i) (hkj : k ≠ j)
    (v : PauliVec n) : (conjCnot i j hij v).x k = v.x k := by simp [hkj]

theorem conjH_z_self {n : ℕ} (i : Fin n) (v : PauliVec n) : (conjH i v).z i = v.x i := by simp

theorem conjH_z_ne {n : ℕ} {i k : Fin n} (hki : k ≠ i) (v : PauliVec n) :
    (conjH i v).z k = v.z k := by simp [hki]

theorem conjH_x_self {n : ℕ} (i : Fin n) (v : PauliVec n) : (conjH i v).x i = v.z i := by simp

theorem conjH_x_ne {n : ℕ} {i k : Fin n} (hki : k ≠ i) (v : PauliVec n) :
    (conjH i v).x k = v.x k := by simp [hki]

theorem conjSqrtX_z_self {n : ℕ} (i : Fin n) (v : PauliVec n) :
    (conjSqrtX i v).z i = v.z i := by rfl

theorem conjSqrtX_z_ne {n : ℕ} {i k : Fin n} (_hki : k ≠ i) (v : PauliVec n) :
    (conjSqrtX i v).z k = v.z k := by rfl

theorem conjSqrtX_x_self {n : ℕ} (i : Fin n) (v : PauliVec n) :
    (conjSqrtX i v).x i = (v.x i ^^ v.z i) := by simp

theorem conjSqrtX_x_ne {n : ℕ} {i k : Fin n} (hki : k ≠ i) (v : PauliVec n) :
    (conjSqrtX i v).x k = v.x k := by simp [hki]

theorem conjS_z_self {n : ℕ} (i : Fin n) (v : PauliVec n) :
    (conjS i v).z i = (v.z i ^^ v.x i) := by simp

theorem conjS_z_ne {n : ℕ} {i k : Fin n} (hki : k ≠ i) (v : PauliVec n) :
    (conjS i v).z k = v.z k := by simp [hki]

theorem conjS_x_self {n : ℕ} (i : Fin n) (v : PauliVec n) : (conjS i v).x i = v.x i := by rfl

theorem conjS_x_ne {n : ℕ} {i k : Fin n} (_hki : k ≠ i) (v : PauliVec n) :
    (conjS i v).x k = v.x k := by rfl

/-! ### Exact `2ⁿ × 2ⁿ` matrix conjugation soundness of the four Clifford gates -/

private theorem place_single_conj_pauliPlusMatrix {n : ℕ} (i : Fin n)
    (U : unitaryGroup Bool ℂ) (v v' : PauliVec n) (s : ℂ)
    (hoff_z : ∀ k, k ≠ i → v'.z k = v.z k) (hoff_x : ∀ k, k ≠ i → v'.x k = v.x k)
    (hlocal : U.1 * singlePauliMatrix (v.z i) (v.x i) * U.1ᴴ =
      s • singlePauliMatrix (v'.z i) (v'.x i)) :
    let g : Gate 1 :=
      ⟨U.1.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
        Matrix.submatrix_equiv_mem_unitary.mpr U.2⟩
    (place (singleEmb i) g).1 * pauliPlusMatrix v * (place (singleEmb i) g).1ᴴ =
      s • pauliPlusMatrix v' := by
  intro g
  let M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (place (singleEmb i) g).1
  change M * pauliPlusMatrix v * Mᴴ = s • pauliPlusMatrix v'
  ext y w
  have hplace (a b : Fin n → Bool) :
      M a b = if ∀ k, k ≠ i → a k = b k then U.1 (a i) (b i) else 0 := by
    change (place (singleEmb i) g : Matrix _ _ ℂ) a b = _
    rw [place_apply]
    have hiff : (∀ k, (¬∃ r : Fin 1, singleEmb i r = k) → a k = b k) ↔ ∀ k, k ≠ i → a k = b k := by
      constructor
      · intro h k hki; exact h k (fun ⟨_, hr⟩ => hki hr.symm)
      · intro h k hk; exact h k (fun hki => hk ⟨0, hki.symm⟩)
    rw [if_congr hiff rfl rfl]
    rfl
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  have houter : (∑ z : Fin n → Bool, (M * pauliPlusMatrix v) y z * Mᴴ z w) =
      ∑ b : Bool, (M * pauliPlusMatrix v) y (Function.update w i b) * star (U.1 (w i) b) := by
    have hsum := Finset.sum_subset (s₁ := {Function.update w i false, Function.update w i true})
      (s₂ := Finset.univ) (f := fun z => (M * pauliPlusMatrix v) y z * Mᴴ z w)
      (Finset.subset_univ _) ?_
    · rw [← hsum]
      have hne : Function.update w i false ≠ Function.update w i true := by
        intro h; have := congrFun h i; simp at this
      rw [Finset.sum_pair hne, Fintype.sum_bool, add_comm]
      have hcond (b : Bool) : ∀ k, k ≠ i → w k = Function.update w i b k := fun k hk => by
        simp [Function.update_of_ne hk]
      congr 1
      · rw [conjTranspose_apply, hplace, ite_eq_left (hcond true), Function.update_self]
      · rw [conjTranspose_apply, hplace, ite_eq_left (hcond false), Function.update_self]
    · intro z _ hz
      rw [conjTranspose_apply, hplace]
      have hnot : ¬(∀ k, k ≠ i → w k = z k) := by
        intro hall
        have hzeq : z = Function.update w i (z i) := by
          funext k
          by_cases hk : k = i
          · subst hk; simp
          · simp [Function.update_of_ne hk, (hall k hk).symm]
        cases hzi : z i
        · exact hz (by rw [hzeq, hzi]; simp)
        · exact hz (by rw [hzeq, hzi]; simp)
      rw [ite_eq_right hnot, star_zero, mul_zero]
  rw [houter]
  have hinner (b : Bool) :
      (M * pauliPlusMatrix v) y (Function.update w i b) =
        ∑ a : Bool, U.1 (y i) a *
          pauliPlusMatrix v (Function.update y i a) (Function.update w i b) := by
    rw [Matrix.mul_apply]
    have hsum := Finset.sum_subset (s₁ := {Function.update y i false, Function.update y i true})
      (s₂ := Finset.univ) (f := fun z => M y z * pauliPlusMatrix v z (Function.update w i b))
      (Finset.subset_univ _) ?_
    · rw [← hsum]
      have hne : Function.update y i false ≠ Function.update y i true := by
        intro h; have := congrFun h i; simp at this
      rw [Finset.sum_pair hne, Fintype.sum_bool, add_comm]
      have hcond (a : Bool) : ∀ k, k ≠ i → y k = Function.update y i a k := fun k hk => by
        simp [Function.update_of_ne hk]
      congr 1
      · rw [hplace, ite_eq_left (hcond true), Function.update_self]
      · rw [hplace, ite_eq_left (hcond false), Function.update_self]
    · intro z _ hz
      rw [hplace]
      have hnot : ¬(∀ k, k ≠ i → y k = z k) := by
        intro hall
        have hzeq : z = Function.update y i (z i) := by
          funext k
          by_cases hk : k = i
          · subst hk; simp
          · simp [Function.update_of_ne hk, (hall k hk).symm]
        cases hzi : z i
        · exact hz (by rw [hzeq, hzi]; simp)
        · exact hz (by rw [hzeq, hzi]; simp)
      rw [ite_eq_right hnot, zero_mul]
  simp_rw [hinner]
  let P_rest : ℂ := ∏ k ∈ Finset.univ.erase i, singlePauliMatrix (v.z k) (v.x k) (y k) (w k)
  have hfac (a b : Bool) :
      pauliPlusMatrix v (Function.update y i a) (Function.update w i b) =
        singlePauliMatrix (v.z i) (v.x i) a b * P_rest := by
    rw [pauliPlusMatrix_apply_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Function.update_self, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    rw [Function.update_of_ne hki, Function.update_of_ne hki]
  simp_rw [hfac]
  have hlhs : (∑ b : Bool, (∑ a : Bool,
        U.1 (y i) a * (singlePauliMatrix (v.z i) (v.x i) a b * P_rest)) * star (U.1 (w i) b)) =
      ((U.1 * singlePauliMatrix (v.z i) (v.x i) * U.1ᴴ) (y i) (w i)) * P_rest := by
    simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hlhs, hlocal, Matrix.smul_apply, smul_eq_mul, pauliPlusMatrix_apply_eq_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun k hk => ?_
  have hki : k ≠ i := Finset.ne_of_mem_erase hk
  rw [hoff_z k hki, hoff_x k hki]

/-- Single-qubit Hadamard conjugation table (`main.tex:121-126`). -/
theorem hadamardMatrix_conj_singlePauli (z x : Bool) :
    Gate.hadamardMatrix * singlePauliMatrix z x * Gate.hadamardMatrixᴴ =
      (if z && x then (-1 : ℂ) else 1) • singlePauliMatrix x z := by
  have h2sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (2⁻¹ : ℂ) := by
    rw [sq]; exact inv_sqrt_two_mul_self_complex
  cases z <;> cases x <;> ext b c <;> cases b <;> cases c <;>
    simp only [singlePauliMatrix_false_false, singlePauliMatrix_false_true,
      singlePauliMatrix_true_false, singlePauliMatrix_true_true, Matrix.mul_apply,
      conjTranspose_apply, Gate.hadamardMatrix, pauliX_apply, pauliZ_apply, pauliY_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_bool, Bool.false_eq_true,
      Bool.true_eq_false, Bool.and_self, Bool.and_false, Bool.false_and, Bool.not_false,
      Bool.not_true, ↓reduceIte, Complex.star_def, map_mul, Complex.conj_ofReal, map_neg, map_one]
  all_goals ring_nf
  all_goals simp only [h2sq]
  all_goals ring

/-- Single-qubit `√X` conjugation table (`main.tex:128-133`). -/
theorem sqrtXMatrix_conj_singlePauli (z x : Bool) :
    sqrtXMatrix * singlePauliMatrix z x * sqrtXMatrixᴴ =
      (if z && !x then (-1 : ℂ) else 1) • singlePauliMatrix z (x ^^ z) := by
  have h2sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (2⁻¹ : ℂ) := by
    rw [sq]; exact inv_sqrt_two_mul_self_complex
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]; ring
  cases z <;> cases x <;> ext b c <;> cases b <;> cases c <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.and_self,
      Bool.and_false, Bool.false_and, singlePauliMatrix_false_false, singlePauliMatrix_false_true,
      singlePauliMatrix_true_false, singlePauliMatrix_true_true, Matrix.mul_apply,
      conjTranspose_apply, sqrtXMatrix_apply, pauliX_apply, pauliZ_apply, pauliY_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_bool, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, Complex.star_def, map_mul, Complex.conj_ofReal, map_neg,
      map_one, Complex.conj_I, neg_neg]
  all_goals ring_nf
  all_goals simp only [h2sq, Complex.I_sq, hI3]
  all_goals ring

/-- Single-qubit `S` conjugation table (`main.tex:136-141`). -/
theorem phaseSMatrix_conj_singlePauli (z x : Bool) :
    phaseSMatrix * singlePauliMatrix z x * phaseSMatrixᴴ =
      (if z && x then (-1 : ℂ) else 1) • singlePauliMatrix (z ^^ x) x := by
  cases z <;> cases x <;> ext b c <;> cases b <;> cases c <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.and_self,
      Bool.and_false, Bool.false_and, singlePauliMatrix_false_false, singlePauliMatrix_false_true,
      singlePauliMatrix_true_false, singlePauliMatrix_true_true, Matrix.mul_apply,
      conjTranspose_apply, phaseSMatrix_apply, pauliX_apply, pauliZ_apply, pauliY_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_bool, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, Complex.star_def, Complex.conj_I, map_one, map_zero]
  all_goals ring_nf
  all_goals simp only [Complex.I_sq, neg_neg]

/-- **Matrix soundness of `conjH`** (`main.tex:121-126`): conjugating `P ∈ 𝒫⁺ₙ` by `H_i` produces
`±P'` where `P'` has encoding `conjH i v`. -/
theorem hadamard_conj_pauliPlusMatrix {n : ℕ} (i : Fin n) (v : PauliVec n) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (place (singleEmb i) Gate.hadamard).1 * pauliPlusMatrix v *
        (place (singleEmb i) Gate.hadamard).1ᴴ =
        s • pauliPlusMatrix (conjH i v) := by
  refine ⟨if v.z i && v.x i then -1 else 1, by cases v.z i <;> cases v.x i <;> simp, ?_⟩
  let U : unitaryGroup Bool ℂ := ⟨Gate.hadamardMatrix, Gate.hadamardMatrix_mem_unitaryGroup⟩
  exact place_single_conj_pauliPlusMatrix i U v (conjH i v) _
    (fun k hk => by simp [hk]) (fun k hk => by simp [hk])
    (by simpa [U] using hadamardMatrix_conj_singlePauli (v.z i) (v.x i))

/-- **Matrix soundness of `conjSqrtX`** (`main.tex:128-133`): conjugating `P ∈ 𝒫⁺ₙ` by `√X_i`
produces `±P'` where `P'` has encoding `conjSqrtX i v`. -/
theorem sqrtX_conj_pauliPlusMatrix {n : ℕ} (i : Fin n) (v : PauliVec n) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (place (singleEmb i) gateSqrtX).1 * pauliPlusMatrix v *
        (place (singleEmb i) gateSqrtX).1ᴴ =
        s • pauliPlusMatrix (conjSqrtX i v) := by
  refine ⟨if v.z i && !v.x i then -1 else 1, by cases v.z i <;> cases v.x i <;> simp, ?_⟩
  let U : unitaryGroup Bool ℂ := ⟨sqrtXMatrix, sqrtXMatrix_mem_unitaryGroup⟩
  exact place_single_conj_pauliPlusMatrix i U v (conjSqrtX i v) _
    (fun k _ => rfl) (fun k hk => by simp [hk])
    (by simpa [U] using sqrtXMatrix_conj_singlePauli (v.z i) (v.x i))

/-- **Matrix soundness of `conjS`** (`main.tex:136-141`): conjugating `P ∈ 𝒫⁺ₙ` by `S_i` produces
`±P'` where `P'` has encoding `conjS i v`. -/
theorem gateS_conj_pauliPlusMatrix {n : ℕ} (i : Fin n) (v : PauliVec n) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (place (singleEmb i) gateS).1 * pauliPlusMatrix v *
        (place (singleEmb i) gateS).1ᴴ =
        s • pauliPlusMatrix (conjS i v) := by
  refine ⟨if v.z i && v.x i then -1 else 1, by cases v.z i <;> cases v.x i <;> simp, ?_⟩
  let U : unitaryGroup Bool ℂ := ⟨phaseSMatrix, phaseSMatrix_mem_unitaryGroup⟩
  exact place_single_conj_pauliPlusMatrix i U v (conjS i v) _
    (fun k hk => by simp [hk]) (fun k _ => rfl)
    (by simpa [U] using phaseSMatrix_conj_singlePauli (v.z i) (v.x i))

/-- Two-qubit CNOT conjugation table on `Bool × Bool` (`main.tex:115-119`). -/
theorem cnotMatrix_conj_twoPauli (z₀ x₀ z₁ x₁ : Bool) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      Gate.cnotMatrix *
        (Matrix.kroneckerMap (· * ·) (singlePauliMatrix z₀ x₀) (singlePauliMatrix z₁ x₁)) *
        Gate.cnotMatrixᴴ =
        s • Matrix.kroneckerMap (· * ·)
          (singlePauliMatrix (z₀ ^^ z₁) x₀) (singlePauliMatrix z₁ (x₁ ^^ x₀)) := by
  let s : ℂ := if x₀ && z₁ && (z₀ == x₁) then -1 else 1
  refine ⟨s, by cases x₀ <;> cases z₁ <;> cases z₀ <;> cases x₁ <;> simp [s], ?_⟩
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Gate.cnotMatrix_isHermitian.eq]
  simp only [Matrix.mul_apply, Gate.cnotMatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul, Fintype.sum_prod_type]
  have hsum : (∑ p : Bool, ∑ q : Bool,
      (∑ r : Bool, ∑ t : Bool,
        (if a = r ∧ b = (t ^^ r) then (1 : ℂ) else 0) *
          (singlePauliMatrix z₀ x₀ r p * singlePauliMatrix z₁ x₁ t q)) *
        (if p = c ∧ q = (d ^^ c) then (1 : ℂ) else 0)) =
      singlePauliMatrix z₀ x₀ a c * singlePauliMatrix z₁ x₁ (b ^^ a) (d ^^ c) := by
    have h1 : ∀ p q : Bool,
        (∑ r : Bool, ∑ t : Bool,
          (if a = r ∧ b = (t ^^ r) then (1 : ℂ) else 0) *
            (singlePauliMatrix z₀ x₀ r p * singlePauliMatrix z₁ x₁ t q)) =
        singlePauliMatrix z₀ x₀ a p * singlePauliMatrix z₁ x₁ (b ^^ a) q := by
      intro p q
      cases a <;> cases b <;> simp
    simp_rw [h1]
    cases c <;> cases d <;> simp
  rw [hsum]
  cases z₀ <;> cases x₀ <;> cases z₁ <;> cases x₁ <;>
    cases a <;> cases b <;> cases c <;> cases d <;>
    simp [s, pauliX_apply, pauliZ_apply, pauliY_apply, hI2]

/-- **Matrix soundness of `conjCnot`** (`main.tex:115-119`): conjugating `P ∈ 𝒫⁺ₙ` by
`CNOT_{i,j}` produces `±P'` where `P'` has encoding `conjCnot i j hij v`. -/
theorem cnot_conj_pauliPlusMatrix {n : ℕ} (i j : Fin n) (hij : i ≠ j) (v : PauliVec n) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (place (pairEmb i j hij) Gate.cnot).1 * pauliPlusMatrix v *
        (place (pairEmb i j hij) Gate.cnot).1ᴴ =
        s • pauliPlusMatrix (conjCnot i j hij v) := by
  obtain ⟨s, hs, hloc⟩ := cnotMatrix_conj_twoPauli (v.z i) (v.x i) (v.z j) (v.x j)
  refine ⟨s, hs, ?_⟩
  let C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (place (pairEmb i j hij) Gate.cnot).1
  change C * pauliPlusMatrix v * Cᴴ = s • pauliPlusMatrix (conjCnot i j hij v)
  ext y w
  have hcnot_entry (u z : Fin n → Bool) :
      C u z = if u = Function.update z j (z j ^^ z i) then 1 else 0 := by
    change (place (pairEmb i j hij) Gate.cnot : Matrix _ _ ℂ) u z = _
    rw [place_apply, Gate.cnot_apply]
    have hiff : ((∀ k, (¬∃ r : Fin 2, pairEmb i j hij r = k) → u k = z k) ∧
        u ∘ pairEmb i j hij = Function.update (z ∘ pairEmb i j hij) 1
          ((z ∘ pairEmb i j hij) 1 ^^ (z ∘ pairEmb i j hij) 0)) ↔
        u = Function.update z j (z j ^^ z i) := by
      constructor
      · rintro ⟨hoff, hon⟩
        funext k
        by_cases hkj : k = j
        · subst hkj
          have h1 := congrFun hon 1
          simpa [Function.update_apply] using h1
        · by_cases hki : k = i
          · subst hki
            have h0 := congrFun hon 0
            simpa [Function.update_apply, hij] using h0
          · rw [Function.update_of_ne hkj]
            refine hoff k ?_
            rintro ⟨r, hr⟩
            fin_cases r
            · exact hki (pairEmb_zero i j hij ▸ hr).symm
            · exact hkj (pairEmb_one i j hij ▸ hr).symm
      · rintro rfl
        refine ⟨?_, ?_⟩
        · intro k hk
          have hkj : k ≠ j := fun h => hk ⟨1, by rw [pairEmb_one, h]⟩
          rw [Function.update_of_ne hkj]
        · funext r
          fin_cases r
          · simp [Function.update_of_ne hij]
          · simp [Function.update_self]
    by_cases hcond : (∀ k, (¬∃ r : Fin 2, pairEmb i j hij r = k) → u k = z k) ∧
        u ∘ pairEmb i j hij = Function.update (z ∘ pairEmb i j hij) 1
          ((z ∘ pairEmb i j hij) 1 ^^ (z ∘ pairEmb i j hij) 0)
    · rw [ite_eq_left hcond.1, ite_eq_left hcond.2, ite_eq_left (hiff.mp hcond)]
    · rw [ite_eq_right (mt hiff.mpr hcond)]
      by_cases h1 : ∀ k, (¬∃ r : Fin 2, pairEmb i j hij r = k) → u k = z k
      · rw [ite_eq_left h1, ite_eq_right (fun h2 => hcond ⟨h1, h2⟩)]
      · rw [ite_eq_right h1]
  have hinv (u : Fin n → Bool) :
      Function.update (Function.update u j (u j ^^ u i)) j
        ((Function.update u j (u j ^^ u i)) j ^^ (Function.update u j (u j ^^ u i)) i) = u := by
    funext k
    by_cases hkj : k = j
    · subst hkj
      simp [Function.update_self, Function.update_of_ne hij]
    · simp [Function.update_of_ne hkj]
  let y' : Fin n → Bool := Function.update y j (y j ^^ y i)
  let w' : Fin n → Bool := Function.update w j (w j ^^ w i)
  have hlhs : (C * pauliPlusMatrix v * Cᴴ) y w = pauliPlusMatrix v y' w' := by
    rw [Matrix.mul_apply]
    have houter : ∀ z : Fin n → Bool, Cᴴ z w = if z = w' then 1 else 0 := by
      intro z
      rw [conjTranspose_apply, hcnot_entry]
      have hiff : (w = Function.update z j (z j ^^ z i)) ↔ z = w' := by
        constructor
        · rintro rfl; exact (hinv z).symm
        · rintro rfl; exact (hinv w).symm
      rw [if_congr hiff rfl rfl]
      split_ifs <;> simp
    simp only [houter, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Matrix.mul_apply]
    have hinner : ∀ z : Fin n → Bool, C y z = if z = y' then 1 else 0 := by
      intro z
      rw [hcnot_entry]
      have hiff : (y = Function.update z j (z j ^^ z i)) ↔ z = y' := by
        constructor
        · rintro rfl; exact (hinv z).symm
        · rintro rfl; exact (hinv y).symm
      rw [if_congr hiff rfl rfl]
    simp only [hinner, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hlhs, Matrix.smul_apply, smul_eq_mul, pauliPlusMatrix_apply_eq_prod,
    pauliPlusMatrix_apply_eq_prod]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ hj_mem,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ hj_mem]
  have hrest : (∏ k ∈ (Finset.univ.erase i).erase j,
        singlePauliMatrix (v.z k) (v.x k) (y' k) (w' k)) =
      ∏ k ∈ (Finset.univ.erase i).erase j,
        singlePauliMatrix ((conjCnot i j hij v).z k) ((conjCnot i j hij v).x k) (y k) (w k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    simp [y', w', hki, hkj]
  have hloc_entry := congrFun (congrFun hloc (y i, y j)) (w i, w j)
  rw [Gate.cnotMatrix_isHermitian.eq] at hloc_entry
  simp only [Matrix.mul_apply, Gate.cnotMatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul, Fintype.sum_prod_type] at hloc_entry
  have hsum2 : (∑ p : Bool, ∑ q : Bool,
      (∑ r : Bool, ∑ t : Bool,
        (if y i = r ∧ y j = (t ^^ r) then (1 : ℂ) else 0) *
          (singlePauliMatrix (v.z i) (v.x i) r p * singlePauliMatrix (v.z j) (v.x j) t q)) *
        (if p = w i ∧ q = (w j ^^ w i) then (1 : ℂ) else 0)) =
      singlePauliMatrix (v.z i) (v.x i) (y' i) (w' i) *
        singlePauliMatrix (v.z j) (v.x j) (y' j) (w' j) := by
    have h1 : ∀ p q : Bool,
        (∑ r : Bool, ∑ t : Bool,
          (if y i = r ∧ y j = (t ^^ r) then (1 : ℂ) else 0) *
            (singlePauliMatrix (v.z i) (v.x i) r p * singlePauliMatrix (v.z j) (v.x j) t q)) =
        singlePauliMatrix (v.z i) (v.x i) (y i) p *
          singlePauliMatrix (v.z j) (v.x j) (y j ^^ y i) q := by
      intro p q
      cases y i <;> cases y j <;> simp
    simp_rw [h1]
    have hyi : y' i = y i := Function.update_of_ne hij _ _
    have hyj : y' j = (y j ^^ y i) := Function.update_self _ _ _
    have hwi : w' i = w i := Function.update_of_ne hij _ _
    have hwj : w' j = (w j ^^ w i) := Function.update_self _ _ _
    rw [hyi, hyj, hwi, hwj]
    cases w i <;> cases w j <;> simp
  rw [hsum2] at hloc_entry
  have hcz : (conjCnot i j hij v).z i = (v.z i ^^ v.z j) := by simp
  have hcx : (conjCnot i j hij v).x i = v.x i := by simp [hij]
  have hczj : (conjCnot i j hij v).z j = v.z j := by simp [hij.symm]
  have hcxj : (conjCnot i j hij v).x j = (v.x j ^^ v.x i) := by simp
  rw [hrest, hcz, hcx, hczj, hcxj, ← mul_assoc, hloc_entry, mul_assoc, mul_assoc]

/-! ### Involutivity and Clifford membership -/

theorem conjCnot_involutive {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    Function.Involutive (conjCnot i j hij) := by
  intro v
  ext k
  · by_cases hki : k = i
    · subst hki; simp [hij.symm]
    · simp [hki]
  · by_cases hkj : k = j
    · subst hkj; simp [hij]
    · simp [hkj]

theorem conjH_involutive {n : ℕ} (i : Fin n) : Function.Involutive (conjH i) := by
  intro v
  ext k <;> by_cases hki : k = i <;> simp [hki]

theorem conjSqrtX_involutive {n : ℕ} (i : Fin n) : Function.Involutive (conjSqrtX i) := by
  intro v
  ext k
  · rfl
  · by_cases hki : k = i <;> simp [hki]

theorem conjS_involutive {n : ℕ} (i : Fin n) : Function.Involutive (conjS i) := by
  intro v
  ext k
  · by_cases hki : k = i <;> simp [hki]
  · rfl

/-- `CNOT_{i,j}` belongs to the Clifford group `𝒞ₙ`. -/
theorem isClifford_cnot {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    IsClifford (place (pairEmb i j hij) Gate.cnot) :=
  isClifford_of_fwd_bijective _ (conjCnot i j hij) (conjCnot_involutive i j hij).surjective
    (cnot_conj_pauliPlusMatrix i j hij)

/-- `H_i` belongs to the Clifford group `𝒞ₙ`. -/
theorem isClifford_hadamard {n : ℕ} (i : Fin n) :
    IsClifford (place (singleEmb i) Gate.hadamard) :=
  isClifford_of_fwd_bijective _ (conjH i) (conjH_involutive i).surjective
    (hadamard_conj_pauliPlusMatrix i)

/-- `√X_i` belongs to the Clifford group `𝒞ₙ`. -/
theorem isClifford_sqrtX {n : ℕ} (i : Fin n) :
    IsClifford (place (singleEmb i) gateSqrtX) :=
  isClifford_of_fwd_bijective _ (conjSqrtX i) (conjSqrtX_involutive i).surjective
    (sqrtX_conj_pauliPlusMatrix i)

/-- `S_i` belongs to the Clifford group `𝒞ₙ`. -/
theorem isClifford_gateS {n : ℕ} (i : Fin n) :
    IsClifford (place (singleEmb i) gateS) :=
  isClifford_of_fwd_bijective _ (conjS i) (conjS_involutive i).surjective
    (gateS_conj_pauliPlusMatrix i)

/-! ### Source-note witnesses for `main.tex:117` and `main.tex:138` -/

/-- Source note for `main.tex:117`: for `CNOT_{0,1}` on `n = 2` qubits, the modified coordinates
in `v ∈ 𝔽₂⁴` are `{0, 3} = {i, n + j}` rather than `{1, 2} = {j, n + i}`: on `I ⊗ Z`
(`v = [0, 1 | 0, 0]ᵀ`), coordinate `0 ∉ {1, 2}` changes from `0` to `1`. -/
theorem source_note_cnot_unchanged_indices_counterexample :
    let v : PauliVec 2 := ⟨![false, true], ![false, false]⟩
    let v' : PauliVec 2 := conjCnot 0 1 (by decide) v
    PauliVec.toF2Vec 2 v' 0 ≠ PauliVec.toF2Vec 2 v 0 ∧
      (0 : Fin 4) ≠ ⟨1, by omega⟩ ∧ (0 : Fin 4) ≠ ⟨2, by omega⟩ := by
  decide

/-- Source note for `main.tex:138`: for `S_0` on `n = 2` qubits, the modified coordinate in
`v ∈ 𝔽₂⁴` is `0 = i` rather than `2 = n + i`: on `X ⊗ I` (`v = [0, 0 | 1, 0]ᵀ`), coordinate
`0 ≠ 2` changes from `0` to `1`. -/
theorem source_note_gateS_unchanged_indices_counterexample :
    let v : PauliVec 2 := ⟨![false, false], ![true, false]⟩
    let v' : PauliVec 2 := conjS 0 v
    PauliVec.toF2Vec 2 v' 0 ≠ PauliVec.toF2Vec 2 v 0 ∧ (0 : Fin 4) ≠ ⟨2, by omega⟩ := by
  decide

end Papers.arxiv_2404_03280
