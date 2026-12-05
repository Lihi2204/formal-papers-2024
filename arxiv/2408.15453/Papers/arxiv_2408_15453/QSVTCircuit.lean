module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Novikau, I. Joseph, "Estimating QSVT
   angles for matrix inversion with large condition numbers", arXiv:2408.15453,
   https://arxiv.org/abs/2408.15453, DOI: https://doi.org/10.1016/j.jcp.2025.113767. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15453.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Papers.arxiv_2408_15453.QSP

/-!
# Full `N × N` QSVT Odd-Circuit Equivalence (`arXiv:2408.15453`, Sec. 2.1–2.2)

Connects the odd-degree QSVT circuit (Eq. (3) `\label{eq:qsvt-odd}`) with its block encoding
(Eq. (4b) `\label{eq:UA}`), the phase conversion (Eq. (16) `\label{eq:alpha}`), and the `SU(2)`
QSP representation (Eq. (15) `\label{eq:qsvt-comp}`).

## Main definitions

* `svdBlockEncoding`: canonical unitary SVD block encoding on `Bool × Fin N` of
  `A = U_l · diag(s) · U_rᴴ` (`|s_i| ≤ 1`).

## Main results

* `qspUnitary_neg_zero_zero`: negating QSP angles conjugates `U_{00}[α](s)`.
* `svdBlockEncoding_isBlockEncoding`: `svdBlockEncoding` is a unitary block encoding of `A`.
* `qsvtOddCircuit_eq_qsvtTransform`: for any odd degree `N_c = 2m + 1`, the QSVT circuit
  Eq. (3) with `φ = alphaToPhi α` evaluates `i^{2m+1} · U_l · diag(P[α](s_i)) · U_rᴴ`,
  establishing Eq. (2) and the exact global phase `e^{i φ_glob} = i^{N_c}` in Eq. (11).
-/

public section

namespace Papers.arxiv_2408_15453

open scoped Matrix ComplexConjugate

private lemma unitary_conjTranspose_mul' {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.2

private lemma unitary_mul_conjTranspose' {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.2

private noncomputable def reflBlock (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => (s : ℂ)
    | 0, 1 => (Real.sqrt (1 - s ^ 2) : ℂ)
    | 1, 0 => (Real.sqrt (1 - s ^ 2) : ℂ)
    | 1, 1 => -(s : ℂ)

private def pauliZFin2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(1 : ℂ), -1]

private lemma zRot_pi_div_four_refl_pos (s : ℝ) :
    zRot (Real.pi / 4) * reflBlock s * zRot (Real.pi / 4) =
      Complex.I • (pauliZFin2 * qspSignal s * pauliZFin2) := by
  have h1 : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = Complex.I := by
    rw [← Complex.exp_add]
    have harg : Complex.I * ((Real.pi / 4 : ℝ) : ℂ) + Complex.I * ((Real.pi / 4 : ℝ) : ℂ) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have h2 : Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) *
      Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) = -Complex.I := by
    rw [← Complex.exp_add]
    have harg : -(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) + -(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
        ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have h3 : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      zRot_apply_zero_zero, zRot_apply_zero_one, zRot_apply_one_zero, zRot_apply_one_one,
      reflBlock, pauliZFin2, qspSignal_apply_zero_zero, qspSignal_apply_zero_one,
      qspSignal_apply_one_zero, qspSignal_apply_one_one, Matrix.of_apply,
      Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, zero_mul, mul_zero,
      add_zero, zero_add]
  · linear_combination (s : ℂ) * h1
  · linear_combination (Real.sqrt (1 - s ^ 2) : ℂ) * (h3 + hI2)
  · linear_combination (Real.sqrt (1 - s ^ 2) : ℂ) * (h3 + hI2)
  · linear_combination -(s : ℂ) * h2

private lemma zRot_pi_div_four_refl_neg (s : ℝ) :
    zRot (-(Real.pi / 4)) * reflBlock s * zRot (-(Real.pi / 4)) =
      (-Complex.I) • qspSignal s := by
  have h1 : Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) = -Complex.I := by
    rw [← Complex.exp_add]
    have harg : Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ) +
        Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ) =
        ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have h2 : Complex.exp (-(Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ))) *
      Complex.exp (-(Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ))) = Complex.I := by
    rw [← Complex.exp_add]
    have harg : -(Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) +
        -(Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have h3 : Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Fin.zero_eta, Fin.mk_one, Fin.isValue,
      zRot_apply_zero_zero, zRot_apply_zero_one, zRot_apply_one_zero, zRot_apply_one_one,
      reflBlock, qspSignal_apply_zero_zero, qspSignal_apply_zero_one,
      qspSignal_apply_one_zero, qspSignal_apply_one_one, Matrix.of_apply,
      zero_mul, mul_zero, add_zero, zero_add]
  · linear_combination (s : ℂ) * h1
  · linear_combination (Real.sqrt (1 - s ^ 2) : ℂ) * (h3 + hI2)
  · linear_combination (Real.sqrt (1 - s ^ 2) : ℂ) * (h3 + hI2)
  · linear_combination -(s : ℂ) * h2

private lemma zRot_add (a b : ℝ) : zRot (a + b) = zRot a * zRot b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add] <;>
    congr 1 <;> ring

private lemma pauliZFin2_mul_pauliZFin2 : pauliZFin2 * pauliZFin2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliZFin2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliZFin2_comm_zRot (a : ℝ) :
    pauliZFin2 * zRot a = zRot a * pauliZFin2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliZFin2, Matrix.mul_apply, Fin.sum_univ_two]

/-- `2 × 2` reflection-convention QSVT sequence
`e^{i φ_0 Z} R(s) e^{i φ_1 Z} ⋯ R(s) e^{i φ_n Z}`. -/
private noncomputable def reflSeq : {n : ℕ} → (Fin (n + 1) → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, φ, _ => zRot (φ 0)
  | _ + 1, φ, s => reflSeq (Fin.init φ) s * (reflBlock s * zRot (φ (Fin.last _)))

private lemma castSucc_eq_zero_iff {r : ℕ} (j : Fin (r + 1)) :
    (j.castSucc = (0 : Fin (r + 2))) ↔ j = 0 := by
  constructor
  · intro h; exact Fin.ext (by simpa using congr_arg Fin.val h)
  · intro h; subst h; rfl

private lemma reflSeq_alphaToPhi_succ {k : ℕ} (α : Fin (k + 2) → ℝ) (s : ℝ) :
    reflSeq (alphaToPhi α) s =
      (Complex.I ^ (k + 1)) • (pauliZFin2 * qspUnitary α s * pauliZFin2) := by
  have hmain : ∀ (r : ℕ) (β : Fin (r + 1) → ℝ),
      reflSeq (fun j : Fin (r + 1) ↦
        if j = 0 then β 0 + Real.pi / 4 else β j + Real.pi / 2) s =
      (Complex.I ^ r) • (pauliZFin2 * qspUnitary β s * pauliZFin2 * zRot (Real.pi / 4)) := by
    intro r
    induction r with
    | zero =>
      intro β
      simp only [reflSeq, qspUnitary_zero, pow_zero, one_smul, ↓reduceIte]
      rw [zRot_add, pauliZFin2_comm_zRot (β 0), Matrix.mul_assoc (zRot (β 0)),
        pauliZFin2_mul_pauliZFin2, Matrix.mul_one]
    | succ r ih =>
      intro β
      change reflSeq (Fin.init fun j : Fin (r + 2) ↦
          if j = 0 then β 0 + Real.pi / 4 else β j + Real.pi / 2) s *
        (reflBlock s * zRot (if Fin.last (r + 1) = (0 : Fin (r + 2)) then β 0 + Real.pi / 4
          else β (Fin.last (r + 1)) + Real.pi / 2)) = _
      have hinit : (Fin.init fun j : Fin (r + 2) ↦
          if j = 0 then β 0 + Real.pi / 4 else β j + Real.pi / 2) =
          fun j : Fin (r + 1) ↦
            if j = 0 then (Fin.init β) 0 + Real.pi / 4 else (Fin.init β) j + Real.pi / 2 := by
        funext j
        simp only [Fin.init, castSucc_eq_zero_iff]
        rfl
      have hlast_ne : Fin.last (r + 1) ≠ (0 : Fin (r + 2)) := by
        intro h; have := congr_arg Fin.val h; simp at this
      rw [hinit, ih (Fin.init β), ite_eq_right_iff.mpr (fun h ↦ False.elim (hlast_ne h))]
      have hsplit : β (Fin.last (r + 1)) + Real.pi / 2 =
          Real.pi / 4 + (β (Fin.last (r + 1)) + Real.pi / 4) := by ring
      rw [hsplit, zRot_add, zRot_add, qspUnitary_succ, pow_succ]
      simp only [Matrix.smul_mul, Matrix.mul_assoc]
      have hstep : zRot (Real.pi / 4) * (reflBlock s * (zRot (Real.pi / 4) *
            (zRot (β (Fin.last (r + 1))) * zRot (Real.pi / 4)))) =
          Complex.I • (pauliZFin2 * qspSignal s * pauliZFin2 *
            (zRot (β (Fin.last (r + 1))) * zRot (Real.pi / 4))) := by
        calc zRot (Real.pi / 4) * (reflBlock s * (zRot (Real.pi / 4) *
                (zRot (β (Fin.last (r + 1))) * zRot (Real.pi / 4))))
            = (zRot (Real.pi / 4) * reflBlock s * zRot (Real.pi / 4)) *
                (zRot (β (Fin.last (r + 1))) * zRot (Real.pi / 4)) := by
              simp only [Matrix.mul_assoc]
          _ = Complex.I • (pauliZFin2 * qspSignal s * pauliZFin2) *
                (zRot (β (Fin.last (r + 1))) * zRot (Real.pi / 4)) := by
              rw [zRot_pi_div_four_refl_pos s]
          _ = _ := by rw [Matrix.smul_mul]
      rw [hstep, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, smul_smul]
      congr 1
      calc pauliZFin2 * (qspUnitary (Fin.init β) s * (pauliZFin2 *
              (pauliZFin2 * qspSignal s * pauliZFin2 *
                (zRot (β (Fin.last (r + 1))) * zRot (Real.pi / 4)))))
          = pauliZFin2 * qspUnitary (Fin.init β) s * (pauliZFin2 * pauliZFin2) *
              qspSignal s * (pauliZFin2 * zRot (β (Fin.last (r + 1)))) *
              zRot (Real.pi / 4) := by simp only [Matrix.mul_assoc]
        _ = pauliZFin2 * qspUnitary (Fin.init β) s * qspSignal s *
              zRot (β (Fin.last (r + 1))) * pauliZFin2 * zRot (Real.pi / 4) := by
            rw [pauliZFin2_mul_pauliZFin2, Matrix.mul_one, pauliZFin2_comm_zRot]
            simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
  change reflSeq (Fin.init (alphaToPhi α)) s *
    (reflBlock s * zRot (alphaToPhi α (Fin.last (k + 1)))) = _
  have hinit : Fin.init (alphaToPhi α) = fun j : Fin (k + 1) ↦
      if j = 0 then (Fin.init α) 0 + Real.pi / 4 else (Fin.init α) j + Real.pi / 2 := by
    funext j
    have hnotlast : j.castSucc ≠ Fin.last (k + 1) := by
      intro h; have := congr_arg Fin.val h; simp at this; omega
    simp only [Fin.init, alphaToPhi_eq, hnotlast, or_false, castSucc_eq_zero_iff]
    split_ifs with hj
    · subst hj; rfl
    · rfl
  have hlast : alphaToPhi α (Fin.last (k + 1)) = Real.pi / 4 + α (Fin.last (k + 1)) := by
    rw [alphaToPhi_eq]
    simp only [or_true, ↓reduceIte]
    ring
  rw [hinit, hmain k (Fin.init α), hlast, zRot_add, qspUnitary_succ, pow_succ]
  simp only [Matrix.smul_mul, Matrix.mul_assoc]
  have hstep : zRot (Real.pi / 4) * (reflBlock s * (zRot (Real.pi / 4) *
        zRot (α (Fin.last (k + 1))))) =
      Complex.I • (pauliZFin2 * qspSignal s * pauliZFin2 * zRot (α (Fin.last (k + 1)))) := by
    calc zRot (Real.pi / 4) * (reflBlock s * (zRot (Real.pi / 4) *
            zRot (α (Fin.last (k + 1)))))
        = (zRot (Real.pi / 4) * reflBlock s * zRot (Real.pi / 4)) *
            zRot (α (Fin.last (k + 1))) := by simp only [Matrix.mul_assoc]
      _ = Complex.I • (pauliZFin2 * qspSignal s * pauliZFin2) *
            zRot (α (Fin.last (k + 1))) := by rw [zRot_pi_div_four_refl_pos s]
      _ = _ := by rw [Matrix.smul_mul]
  rw [hstep, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, smul_smul]
  congr 1
  calc pauliZFin2 * (qspUnitary (Fin.init α) s * (pauliZFin2 *
          (pauliZFin2 * qspSignal s * pauliZFin2 * zRot (α (Fin.last (k + 1))))))
      = pauliZFin2 * qspUnitary (Fin.init α) s * (pauliZFin2 * pauliZFin2) *
          qspSignal s * (pauliZFin2 * zRot (α (Fin.last (k + 1)))) := by
        simp only [Matrix.mul_assoc]
    _ = pauliZFin2 * qspUnitary (Fin.init α) s * qspSignal s *
          zRot (α (Fin.last (k + 1))) * pauliZFin2 := by
        rw [pauliZFin2_mul_pauliZFin2, Matrix.mul_one, pauliZFin2_comm_zRot]
        simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

private lemma reflSeq_neg_alphaToPhi_succ {k : ℕ} (α : Fin (k + 2) → ℝ) (s : ℝ) :
    reflSeq (fun j ↦ -alphaToPhi α j) s =
      ((-Complex.I) ^ (k + 1)) • qspUnitary (fun j ↦ -α j) s := by
  have hmain : ∀ (r : ℕ) (β : Fin (r + 1) → ℝ),
      reflSeq (fun j : Fin (r + 1) ↦
        if j = 0 then -β 0 - Real.pi / 4 else -β j - Real.pi / 2) s =
      ((-Complex.I) ^ r) • (qspUnitary (fun j ↦ -β j) s * zRot (-(Real.pi / 4))) := by
    intro r
    induction r with
    | zero =>
      intro β
      simp only [reflSeq, qspUnitary_zero, pow_zero, one_smul, ↓reduceIte]
      rw [sub_eq_add_neg, zRot_add]
    | succ r ih =>
      intro β
      change reflSeq (Fin.init fun j : Fin (r + 2) ↦
          if j = 0 then -β 0 - Real.pi / 4 else -β j - Real.pi / 2) s *
        (reflBlock s * zRot (if Fin.last (r + 1) = (0 : Fin (r + 2)) then -β 0 - Real.pi / 4
          else -β (Fin.last (r + 1)) - Real.pi / 2)) = _
      have hinit : (Fin.init fun j : Fin (r + 2) ↦
          if j = 0 then -β 0 - Real.pi / 4 else -β j - Real.pi / 2) =
          fun j : Fin (r + 1) ↦
            if j = 0 then -(Fin.init β) 0 - Real.pi / 4 else -(Fin.init β) j - Real.pi / 2 := by
        funext j
        simp only [Fin.init, castSucc_eq_zero_iff]
        rfl
      have hlast_ne : Fin.last (r + 1) ≠ (0 : Fin (r + 2)) := by
        intro h; have := congr_arg Fin.val h; simp at this
      rw [hinit, ih (Fin.init β), ite_eq_right_iff.mpr (fun h ↦ False.elim (hlast_ne h))]
      have hsplit : -β (Fin.last (r + 1)) - Real.pi / 2 =
          -(Real.pi / 4) + (-β (Fin.last (r + 1)) + -(Real.pi / 4)) := by ring
      rw [hsplit, zRot_add, zRot_add, qspUnitary_succ, pow_succ]
      have hinit_neg : Fin.init (fun j : Fin (r + 2) ↦ -β j) = fun j ↦ -(Fin.init β) j := by
        funext j; rfl
      rw [hinit_neg]
      simp only [Matrix.smul_mul, Matrix.mul_assoc]
      have hstep : zRot (-(Real.pi / 4)) * (reflBlock s * (zRot (-(Real.pi / 4)) *
            (zRot (-β (Fin.last (r + 1))) * zRot (-(Real.pi / 4))))) =
          (-Complex.I) • (qspSignal s *
            (zRot (-β (Fin.last (r + 1))) * zRot (-(Real.pi / 4)))) := by
        calc zRot (-(Real.pi / 4)) * (reflBlock s * (zRot (-(Real.pi / 4)) *
                (zRot (-β (Fin.last (r + 1))) * zRot (-(Real.pi / 4)))))
            = (zRot (-(Real.pi / 4)) * reflBlock s * zRot (-(Real.pi / 4))) *
                (zRot (-β (Fin.last (r + 1))) * zRot (-(Real.pi / 4))) := by
              simp only [Matrix.mul_assoc]
          _ = (-Complex.I) • qspSignal s *
                (zRot (-β (Fin.last (r + 1))) * zRot (-(Real.pi / 4))) := by
              rw [zRot_pi_div_four_refl_neg s]
          _ = _ := by rw [Matrix.smul_mul]
      rw [hstep, Matrix.mul_smul, smul_smul]
  change reflSeq (Fin.init fun j ↦ -alphaToPhi α j) s *
    (reflBlock s * zRot (-alphaToPhi α (Fin.last (k + 1)))) = _
  have hinit : (Fin.init fun j ↦ -alphaToPhi α j) = fun j : Fin (k + 1) ↦
      if j = 0 then -(Fin.init α) 0 - Real.pi / 4 else -(Fin.init α) j - Real.pi / 2 := by
    funext j
    have hnotlast : j.castSucc ≠ Fin.last (k + 1) := by
      intro h; have := congr_arg Fin.val h; simp at this; omega
    simp only [Fin.init, alphaToPhi_eq, hnotlast, or_false, castSucc_eq_zero_iff]
    split_ifs with hj
    · subst hj; change -(α 0 + Real.pi / 4) = -α 0 - Real.pi / 4; ring
    · ring
  have hlast : -alphaToPhi α (Fin.last (k + 1)) = -(Real.pi / 4) + -α (Fin.last (k + 1)) := by
    rw [alphaToPhi_eq]
    simp only [or_true, ↓reduceIte]
    ring
  rw [hinit, hmain k (Fin.init α), hlast, zRot_add, qspUnitary_succ, pow_succ]
  have hinit_neg : Fin.init (fun j : Fin (k + 2) ↦ -α j) = fun j ↦ -(Fin.init α) j := by
    funext j; rfl
  rw [hinit_neg]
  simp only [Matrix.smul_mul, Matrix.mul_assoc]
  have hstep : zRot (-(Real.pi / 4)) * (reflBlock s * (zRot (-(Real.pi / 4)) *
        zRot (-α (Fin.last (k + 1))))) =
      (-Complex.I) • (qspSignal s * zRot (-α (Fin.last (k + 1)))) := by
    calc zRot (-(Real.pi / 4)) * (reflBlock s * (zRot (-(Real.pi / 4)) *
            zRot (-α (Fin.last (k + 1)))))
        = (zRot (-(Real.pi / 4)) * reflBlock s * zRot (-(Real.pi / 4))) *
            zRot (-α (Fin.last (k + 1))) := by simp only [Matrix.mul_assoc]
      _ = (-Complex.I) • qspSignal s * zRot (-α (Fin.last (k + 1))) := by
          rw [zRot_pi_div_four_refl_neg s]
      _ = _ := by rw [Matrix.smul_mul]
  rw [hstep, Matrix.mul_smul, smul_smul]

/-- Negating QSP angles conjugates the `(0, 0)` entry of `U[α](s)`. -/
theorem qspUnitary_neg_zero_zero {n : ℕ} (α : Fin (n + 1) → ℝ) (s : ℝ) :
    qspUnitary (fun j ↦ -α j) s 0 0 = star (qspUnitary α s 0 0) := by
  have hconj : ∀ (r : ℕ) (β : Fin (r + 1) → ℝ),
      (qspUnitary β s).map (starRingEnd ℂ) =
        pauliZFin2 * qspUnitary (fun j ↦ -β j) s * pauliZFin2 := by
    intro r
    induction r with
    | zero =>
      intro β
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pauliZFin2, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_conj]
    | succ r ih =>
      intro β
      rw [qspUnitary_succ, qspUnitary_succ, Matrix.map_mul, Matrix.map_mul, ih (Fin.init β)]
      have hWconj : (qspSignal s).map (starRingEnd ℂ) = pauliZFin2 * qspSignal s * pauliZFin2 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [pauliZFin2, Matrix.mul_apply, Fin.sum_univ_two]
      have hZconj : (zRot (β (Fin.last (r + 1)))).map (starRingEnd ℂ) =
          zRot (-β (Fin.last (r + 1))) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [← Complex.exp_conj]
      have hinit_neg : Fin.init (fun j : Fin (r + 2) ↦ -β j) = fun j ↦ -(Fin.init β) j := by
        funext j; rfl
      rw [hWconj, hZconj, hinit_neg]
      calc pauliZFin2 * qspUnitary (fun j ↦ -(Fin.init β) j) s * pauliZFin2 *
            (pauliZFin2 * qspSignal s * pauliZFin2 * zRot (-β (Fin.last (r + 1))))
          = pauliZFin2 * qspUnitary (fun j ↦ -(Fin.init β) j) s * (pauliZFin2 * pauliZFin2) *
              qspSignal s * (pauliZFin2 * zRot (-β (Fin.last (r + 1)))) := by
            simp only [Matrix.mul_assoc]
        _ = pauliZFin2 * (qspUnitary (fun j ↦ -(Fin.init β) j) s *
              (qspSignal s * zRot (-β (Fin.last (r + 1))))) * pauliZFin2 := by
            rw [pauliZFin2_mul_pauliZFin2, Matrix.mul_one, pauliZFin2_comm_zRot]
            simp only [Matrix.mul_assoc]
  have h := congr_fun (congr_fun (hconj n α) 0) 0
  simpa [pauliZFin2, Matrix.mul_apply, Fin.sum_univ_two] using h.symm

/-- Canonical unitary SVD block-encoding `U_A` on `Bool × Fin N` of
`A = U_l · diag(s) · U_rᴴ` (Sec. 2.1, Eq. (4b)). -/
noncomputable def svdBlockEncoding {N : ℕ}
    (U_l U_r : Matrix.unitaryGroup (Fin N) ℂ) (s : Fin N → ℝ) :
    Matrix (Bool × Fin N) (Bool × Fin N) ℂ :=
  Matrix.of fun p q : Bool × Fin N ↦
    match p.1, q.1 with
    | false, false => qsvtTransform U_l U_r s (fun x ↦ (x : ℂ)) p.2 q.2
    | false, true => qsvtTransform U_l U_r s (fun x ↦ (Real.sqrt (1 - x ^ 2) : ℂ)) p.2 q.2
    | true, false => qsvtTransform U_l U_r s (fun x ↦ (Real.sqrt (1 - x ^ 2) : ℂ)) p.2 q.2
    | true, true => qsvtTransform U_l U_r s (fun x ↦ -(x : ℂ)) p.2 q.2

private noncomputable def svdLift {N : ℕ}
    (U_l U_r : Matrix.unitaryGroup (Fin N) ℂ)
    (M : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Bool × Fin N) (Bool × Fin N) ℂ :=
  Matrix.of fun p q : Bool × Fin N ↦
    let a : Fin 2 := if p.1 then 1 else 0
    let b : Fin 2 := if q.1 then 1 else 0
    ((U_l : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun k ↦ M k a b) *
      (U_r : Matrix (Fin N) (Fin N) ℂ)ᴴ) p.2 q.2

private lemma svdLift_mul {N : ℕ}
    (U_l U_m U_r : Matrix.unitaryGroup (Fin N) ℂ)
    (M₁ M₂ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    svdLift U_l U_m M₁ * svdLift U_m U_r M₂ = svdLift U_l U_r (fun k ↦ M₁ k * M₂ k) := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [svdLift, Matrix.of_apply, ↓reduceIte, Bool.false_eq_true]
  set a₁ : Fin 2 := if b₁ = true then 1 else 0
  set a₂ : Fin 2 := if b₂ = true then 1 else 0
  have hterm : ∀ (c : Fin 2),
      ∑ k : Fin N,
        ((U_l : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun r ↦ M₁ r a₁ c) *
            (U_m : Matrix (Fin N) (Fin N) ℂ)ᴴ) i k *
        ((U_m : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun r ↦ M₂ r c a₂) *
            (U_r : Matrix (Fin N) (Fin N) ℂ)ᴴ) k j =
      ((U_l : Matrix (Fin N) (Fin N) ℂ) *
        Matrix.diagonal (fun r ↦ M₁ r a₁ c * M₂ r c a₂) *
        (U_r : Matrix (Fin N) (Fin N) ℂ)ᴴ) i j := by
    intro c
    have hmat :
        ((U_l : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun r ↦ M₁ r a₁ c) *
            (U_m : Matrix (Fin N) (Fin N) ℂ)ᴴ) *
        ((U_m : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun r ↦ M₂ r c a₂) *
            (U_r : Matrix (Fin N) (Fin N) ℂ)ᴴ) =
        (U_l : Matrix (Fin N) (Fin N) ℂ) *
          Matrix.diagonal (fun r ↦ M₁ r a₁ c * M₂ r c a₂) *
          (U_r : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
      calc (U_l : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun r ↦ M₁ r a₁ c) *
              (U_m : Matrix (Fin N) (Fin N) ℂ)ᴴ *
            ((U_m : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun r ↦ M₂ r c a₂) *
              (U_r : Matrix (Fin N) (Fin N) ℂ)ᴴ)
          = (U_l : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun r ↦ M₁ r a₁ c) *
              ((U_m : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U_m : Matrix (Fin N) (Fin N) ℂ)) *
              Matrix.diagonal (fun r ↦ M₂ r c a₂) *
              (U_r : Matrix (Fin N) (Fin N) ℂ)ᴴ := by simp only [Matrix.mul_assoc]
        _ = (U_l : Matrix (Fin N) (Fin N) ℂ) *
              (Matrix.diagonal (fun r ↦ M₁ r a₁ c) * Matrix.diagonal (fun r ↦ M₂ r c a₂)) *
              (U_r : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
            rw [unitary_conjTranspose_mul' U_m, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.diagonal_mul_diagonal]
    simpa [Matrix.mul_apply] using congr_fun (congr_fun hmat i) j
  rw [hterm 1, hterm 0]
  have hadd :
      ((U_l : Matrix (Fin N) (Fin N) ℂ) *
          Matrix.diagonal (fun r ↦ M₁ r a₁ 1 * M₂ r 1 a₂) *
          (U_r : Matrix (Fin N) (Fin N) ℂ)ᴴ) +
      ((U_l : Matrix (Fin N) (Fin N) ℂ) *
          Matrix.diagonal (fun r ↦ M₁ r a₁ 0 * M₂ r 0 a₂) *
          (U_r : Matrix (Fin N) (Fin N) ℂ)ᴴ) =
      (U_l : Matrix (Fin N) (Fin N) ℂ) *
        Matrix.diagonal (fun r ↦ (M₁ r * M₂ r) a₁ a₂) *
        (U_r : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext x y
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two]
    split_ifs <;> ring
  exact congr_fun (congr_fun hadd i) j

private lemma svdBlockEncoding_eq_svdLift {N : ℕ}
    (U_l U_r : Matrix.unitaryGroup (Fin N) ℂ) (s : Fin N → ℝ) :
    svdBlockEncoding U_l U_r s = svdLift U_l U_r (fun k ↦ reflBlock (s k)) := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> simp [svdBlockEncoding, svdLift, reflBlock, qsvtTransform_eq]

private lemma svdBlockEncoding_conjTranspose {N : ℕ}
    (U_l U_r : Matrix.unitaryGroup (Fin N) ℂ) (s : Fin N → ℝ) :
    (svdBlockEncoding U_l U_r s)ᴴ = svdLift U_r U_l (fun k ↦ reflBlock (s k)) := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  rw [Matrix.conjTranspose_apply, svdBlockEncoding_eq_svdLift]
  simp only [svdLift, Matrix.of_apply]
  have hH : ∀ (a b : Fin 2),
      ((U_l : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun k ↦ reflBlock (s k) b a) *
        (U_r : Matrix (Fin N) (Fin N) ℂ)ᴴ)ᴴ =
      (U_r : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun k ↦ reflBlock (s k) a b) *
        (U_l : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
    intro a b
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    have hstar : star (fun k ↦ reflBlock (s k) b a) = fun k ↦ reflBlock (s k) a b := by
      funext k
      fin_cases a <;> fin_cases b <;> simp [reflBlock]
    rw [hstar]
  have hpt := congr_fun (congr_fun (hH (if b₁ then 1 else 0) (if b₂ then 1 else 0)) i) j
  simpa [Matrix.conjTranspose_apply] using hpt

private lemma qsvtReflectorRot_eq_svdLift {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N) ℂ) (φ : ℝ) :
    qsvtReflectorRot (N := N) false φ = svdLift U U (fun _ ↦ zRot φ) := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  rw [qsvtReflectorRot_eq, svdLift]
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  cases b₁ <;> cases b₂
  · have hconst : Matrix.diagonal (fun _ : Fin N ↦ zRot φ 0 0) =
        Complex.exp (Complex.I * φ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      ext r c; simp [Matrix.diagonal_apply, Matrix.one_apply]
    simp only [Bool.false_eq_true, ↓reduceIte, hconst, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, unitary_mul_conjTranspose' U, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Prod.mk.injEq, true_and]
    split_ifs <;> simp
  · simp [Matrix.diagonal_zero]
  · simp [Matrix.diagonal_zero]
  · have hconst : Matrix.diagonal (fun _ : Fin N ↦ zRot φ 1 1) =
        Complex.exp (-(Complex.I * φ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      ext r c; simp [Matrix.diagonal_apply, Matrix.one_apply]
    simp only [↓reduceIte, Bool.true_eq_false, hconst, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, unitary_mul_conjTranspose' U, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Prod.mk.injEq, true_and]
    split_ifs <;> simp

/-- `svdBlockEncoding U_l U_r s` is a genuine unitary block-encoding of `A = U_l · diag(s) · U_rᴴ`
whenever `|s_i| ≤ 1` for all `i` (Sec. 2.1, Eq. (4b) `\label{eq:UA}`). -/
theorem svdBlockEncoding_isBlockEncoding {N : ℕ}
    (U_l U_r : Matrix.unitaryGroup (Fin N) ℂ) (s : Fin N → ℝ)
    (hs : ∀ i, |s i| ≤ 1) :
    IsBlockEncoding false (svdBlockEncoding U_l U_r s)
      (qsvtTransform U_l U_r s (fun x ↦ (x : ℂ))) := by
  rw [isBlockEncoding_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      svdBlockEncoding_conjTranspose, svdBlockEncoding_eq_svdLift, svdLift_mul]
    have hR2 : ∀ k : Fin N, reflBlock (s k) * reflBlock (s k) = 1 := by
      intro k
      have h1s : 0 ≤ 1 - (s k) ^ 2 := by
        have : (s k) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hs k)]
        linarith
      have hsq : (Real.sqrt (1 - (s k) ^ 2) : ℂ) ^ 2 = (1 - (s k : ℂ) ^ 2) := by
        norm_cast; exact Real.sq_sqrt h1s
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, reflBlock, Matrix.of_apply,
          Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
          ↓reduceIte]
      · linear_combination hsq
      · ring
      · ring
      · linear_combination hsq
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    simp only [svdLift, Matrix.of_apply, hR2, Matrix.one_apply]
    cases b₁ <;> cases b₂ <;>
      simp [Matrix.diagonal_one, Matrix.diagonal_zero, unitary_mul_conjTranspose' U_l,
        Matrix.one_apply]
  · intro i j
    simp [svdBlockEncoding]

private lemma qsvtBranchProd_svdBlockEncoding {N m : ℕ}
    (U_l U_r : Matrix.unitaryGroup (Fin N) ℂ) (s : Fin N → ℝ)
    (φ : Fin (2 * m + 2) → ℝ) :
    qsvtBranchProd false (svdBlockEncoding U_l U_r s) φ =
      svdLift U_l U_r (fun k ↦ reflSeq φ (s k)) := by
  induction m with
  | zero =>
    rw [qsvtBranchProd_zero, svdBlockEncoding_eq_svdLift,
      qsvtReflectorRot_eq_svdLift U_l (φ 0), qsvtReflectorRot_eq_svdLift U_r (φ 1),
      svdLift_mul, svdLift_mul]
    congr 1
    funext k
    change zRot (φ 0) * reflBlock (s k) * zRot (φ 1) =
      zRot (Fin.init φ 0) * (reflBlock (s k) * zRot (φ (Fin.last 1)))
    have h0 : Fin.init φ 0 = φ 0 := rfl
    have h1 : Fin.last 1 = (1 : Fin (2 * 0 + 2)) := rfl
    rw [h0, h1, Matrix.mul_assoc]
  | succ r ih =>
    rw [qsvtBranchProd_succ, ih, svdBlockEncoding_conjTranspose, svdBlockEncoding_eq_svdLift,
      qsvtReflectorRot_eq_svdLift U_l (φ ⟨2 * r + 2, by omega⟩),
      qsvtReflectorRot_eq_svdLift U_r (φ ⟨2 * r + 3, by omega⟩),
      svdLift_mul, svdLift_mul, svdLift_mul, svdLift_mul]
    congr 1
    funext k
    have hstep : reflSeq φ (s k) =
        reflSeq (Fin.init (Fin.init φ)) (s k) *
          (reflBlock (s k) * zRot (Fin.init φ (Fin.last (2 * r + 2)))) *
          (reflBlock (s k) * zRot (φ (Fin.last (2 * r + 3)))) := rfl
    rw [hstep]
    have hinit2 : Fin.init (Fin.init φ) = fun j : Fin (2 * r + 2) ↦ φ ⟨j.1, by omega⟩ := by
      funext j; rfl
    have hinitlast : Fin.init φ (Fin.last (2 * r + 2)) = φ ⟨2 * r + 2, by omega⟩ := rfl
    have hlast : φ (Fin.last (2 * r + 3)) = φ ⟨2 * r + 3, by omega⟩ := rfl
    rw [hinit2, hinitlast, hlast]
    simp only [Matrix.mul_assoc]

/-- **Full `N × N` QSVT Odd-Circuit Equivalence Theorem (Sec. 2.1, Eqs. (2)–(3), (11), (15)–(16)):**
For any odd degree `N_c = 2m + 1` (`N_a = 2m + 2`), QSP angles `α : Fin (2m + 2) → ℝ`,
unitary singular bases `U_l, U_r`, and singular values `s`, the QSVT circuit
`qsvtOddCircuit` (Eq. (3)) with `φ = alphaToPhi α` (Eq. (16)) computes
`i^{2m + 1} · U_l · diag(P[α](s_i)) · U_rᴴ`, matching Eq. (2) up to the exact global phase
`e^{i φ_glob} = i^{2m + 1}` of Eq. (11). -/
theorem qsvtOddCircuit_eq_qsvtTransform {N m : ℕ}
    (U_l U_r : Matrix.unitaryGroup (Fin N) ℂ) (s : Fin N → ℝ)
    (α : Fin (2 * m + 2) → ℝ) :
    qsvtOddCircuit false (svdBlockEncoding U_l U_r s) (alphaToPhi α) =
      (Complex.I ^ (2 * m + 1)) •
        qsvtTransform U_l U_r s (fun x ↦ (qspPoly α x : ℂ)) := by
  ext i j
  rw [qsvtOddCircuit_apply, qsvtBranchProd_svdBlockEncoding, qsvtBranchProd_svdBlockEncoding]
  simp only [svdLift, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte, Matrix.smul_apply,
    smul_eq_mul, qsvtTransform_eq]
  have hpos : (fun k : Fin N ↦ reflSeq (alphaToPhi α) (s k) 0 0) =
      fun k : Fin N ↦ Complex.I ^ (2 * m + 1) * qspUnitary α (s k) 0 0 := by
    funext k
    rw [reflSeq_alphaToPhi_succ]
    simp only [Matrix.smul_apply, smul_eq_mul]
    congr 1
    simp [pauliZFin2, Matrix.mul_apply, Fin.sum_univ_two]
  have hneg : (fun k : Fin N ↦ reflSeq (fun r ↦ -alphaToPhi α r) (s k) 0 0) =
      fun k : Fin N ↦ (-Complex.I) ^ (2 * m + 1) * star (qspUnitary α (s k) 0 0) := by
    funext k
    rw [reflSeq_neg_alphaToPhi_succ, Matrix.smul_apply, smul_eq_mul, qspUnitary_neg_zero_zero]
  have hpow_neg : (-Complex.I) ^ (2 * m + 1) = -(Complex.I ^ (2 * m + 1)) := by
    rw [neg_pow, Odd.neg_one_pow ⟨m, rfl⟩, neg_one_mul]
  rw [hpos, hneg]
  have hdiag_sub :
      Matrix.diagonal (fun k : Fin N ↦ Complex.I ^ (2 * m + 1) * qspUnitary α (s k) 0 0) -
      Matrix.diagonal (fun k : Fin N ↦ (-Complex.I) ^ (2 * m + 1) * star (qspUnitary α (s k) 0 0)) =
      Matrix.diagonal (fun k : Fin N ↦
        Complex.I ^ (2 * m + 1) * qspUnitary α (s k) 0 0 -
        (-Complex.I) ^ (2 * m + 1) * star (qspUnitary α (s k) 0 0)) := by
    rw [← Matrix.diagonal_sub]
  have hcomb :
      (1 / 2 : ℂ) •
        ((U_l : Matrix (Fin N) (Fin N) ℂ) *
            Matrix.diagonal (fun k ↦ Complex.I ^ (2 * m + 1) * qspUnitary α (s k) 0 0) *
            (U_r : Matrix (Fin N) (Fin N) ℂ)ᴴ -
         (U_l : Matrix (Fin N) (Fin N) ℂ) *
            Matrix.diagonal (fun k ↦ (-Complex.I) ^ (2 * m + 1) * star (qspUnitary α (s k) 0 0)) *
            (U_r : Matrix (Fin N) (Fin N) ℂ)ᴴ) =
      (Complex.I ^ (2 * m + 1)) •
        ((U_l : Matrix (Fin N) (Fin N) ℂ) *
          Matrix.diagonal (fun k ↦ (qspPoly α (s k) : ℂ)) *
          (U_r : Matrix (Fin N) (Fin N) ℂ)ᴴ) := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hdiag_sub]
    have hsmul_conj : ∀ (c : ℂ) (D : Matrix (Fin N) (Fin N) ℂ),
        c • ((U_l : Matrix (Fin N) (Fin N) ℂ) * D * (U_r : Matrix (Fin N) (Fin N) ℂ)ᴴ) =
        (U_l : Matrix (Fin N) (Fin N) ℂ) * (c • D) * (U_r : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
      intro c D
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    rw [hsmul_conj, hsmul_conj]
    congr 2
    ext a b
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with hab
    · subst hab
      rw [hpow_neg, qspPoly_eq_re]
      have hre : (qspUnitary α (s a) 0 0 + star (qspUnitary α (s a) 0 0)) =
          2 * ((qspUnitary α (s a) 0 0).re : ℂ) := by
        simpa [Complex.star_def] using Complex.add_conj (qspUnitary α (s a) 0 0)
      calc (1 / 2 : ℂ) * (Complex.I ^ (2 * m + 1) * qspUnitary α (s a) 0 0 -
            -(Complex.I ^ (2 * m + 1)) * star (qspUnitary α (s a) 0 0))
          = (1 / 2 : ℂ) * Complex.I ^ (2 * m + 1) *
              (qspUnitary α (s a) 0 0 + star (qspUnitary α (s a) 0 0)) := by ring
        _ = (1 / 2 : ℂ) * Complex.I ^ (2 * m + 1) *
              (2 * ((qspUnitary α (s a) 0 0).re : ℂ)) := by rw [hre]
        _ = Complex.I ^ (2 * m + 1) * ((qspUnitary α (s a) 0 0).re : ℂ) := by ring
    · simp
  have hpt := congr_fun (congr_fun hcomb i) j
  simpa using hpt

end Papers.arxiv_2408_15453
