module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cunningham, Jérémie Roland,
   "Eigenpath traversal by Poisson-distributed phase randomisation", arXiv:2406.03972,
   https://arxiv.org/abs/2406.03972, DOI: https://doi.org/10.4230/LIPIcs.TQC.2024.7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03972.MarkovLukacs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots

/-!
# Quantum Signal Processing (QSP) and Quantum Singular Value Transformation (QSVT)

This module proves the complex and real QSP phase-factor theorems and the Hermitian QSVT lifting
theorem needed for Proposition 11 (`\label{optimalHamiltonianSimulation}`, `main.tex:489-493`)
unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2406_03972.qspZRot`, `qspW`, `qspEval`: Single-qubit QSP unitary sequence.
* `Papers.arxiv_2406_03972.ancillaPhaseRot`, `qsvtUnitary`: Alternating phase-modulation QSVT
  unitary for a block-encoding `U`.

## Main results

* `Papers.arxiv_2406_03972.exists_qsp_phases`
* `Papers.arxiv_2406_03972.exists_real_qsp_phases`
* `Papers.arxiv_2406_03972.qsvtUnitary_topLeftBlock`
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder BigOperators
open Polynomial

namespace Papers.arxiv_2406_03972

/-! ### Part 3: Complex Quantum Signal Processing (GSLW Theorem 3) -/

section ComplexQSP

/-- Polynomial coefficientwise complex conjugation `P*(x) = ∑ conj(p_k) x^k`. -/
@[expose] public noncomputable def polyConj (P : Polynomial ℂ) : Polynomial ℂ :=
  P.map (starRingEnd ℂ)

private lemma polyConj_eval_real (P : Polynomial ℂ) (x : ℝ) :
    (polyConj P).eval (x : ℂ) = star (P.eval (x : ℂ)) := by
  unfold polyConj
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k c => simp

private lemma polyConj_C (c : ℂ) : polyConj (Polynomial.C c) = Polynomial.C (star c) := by
  simp [polyConj]

private lemma polyConj_X : polyConj (Polynomial.X : Polynomial ℂ) = Polynomial.X := by
  simp [polyConj]

private lemma polyConj_coeff (P : Polynomial ℂ) (k : ℕ) :
    (polyConj P).coeff k = star (P.coeff k) := by
  simp [polyConj]

/-- Single-qubit Z-rotation `e^{i φ Z} = diag(e^{i φ}, e^{-i φ})`. -/
@[expose] public noncomputable def qspZRot (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (Complex.I * (φ : ℂ)), 0; 0, Complex.exp (-Complex.I * (φ : ℂ))]

/-- Single-qubit QSP signal operator `W(x) = [[x, i√(1-x²)], [i√(1-x²), x]]`. -/
@[expose] public noncomputable def qspW (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(x : ℂ), Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ);
     Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ), (x : ℂ)]

/-- Alternating QSP product `e^{i φ_0 Z} W(x) e^{i φ_1 Z} ⋯ W(x) e^{i φ_d Z}`. -/
@[expose] public noncomputable def qspEval :
    (d : ℕ) → (Fin (d + 1) → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, Φ, _ => qspZRot (Φ 0)
  | d + 1, Φ, x => qspEval d (fun k => Φ k.castSucc) x * qspW x * qspZRot (Φ (Fin.last (d + 1)))

/-- Negating all QSP angles conjugates the `(0, 0)` entry of `qspEval d Φ x`. -/
public theorem qspEval_neg_zero_zero (d : ℕ) (Φ : Fin (d + 1) → ℝ) (x : ℝ) :
    qspEval d (fun k => -Φ k) x 0 0 = star (qspEval d Φ x 0 0) := by
  let Z : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, -1]
  have hZZ : Z * Z = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Z, Matrix.mul_apply, Fin.sum_univ_two]
  have hZ_rot : ∀ φ : ℝ, qspZRot (-φ) = Z * (qspZRot φ).map (starRingEnd ℂ) * Z := fun φ => by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [qspZRot, Z, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        ← Complex.exp_conj, Complex.ofReal_neg, mul_neg, neg_mul]
  have hZ_W : qspW x = Z * (qspW x).map (starRingEnd ℂ) * Z := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [qspW, Z, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hmat : ∀ (k : ℕ) (Ψ : Fin (k + 1) → ℝ),
      qspEval k (fun j => -Ψ j) x = Z * (qspEval k Ψ x).map (starRingEnd ℂ) * Z := by
    intro k
    induction k with
    | zero => intro Ψ; exact hZ_rot (Ψ 0)
    | succ k ih =>
      intro Ψ
      have hmap_mul : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
          (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
        intro A B; ext a b; simp [Matrix.mul_apply, map_mul]
      calc
        qspEval (k + 1) (fun j => -Ψ j) x
            = qspEval k (fun j => -Ψ j.castSucc) x * qspW x * qspZRot (-Ψ (Fin.last (k + 1))) :=
              rfl
        _ = (Z * (qspEval k (fun j => Ψ j.castSucc) x).map (starRingEnd ℂ) * Z) *
            (Z * (qspW x).map (starRingEnd ℂ) * Z) *
            (Z * (qspZRot (Ψ (Fin.last (k + 1)))).map (starRingEnd ℂ) * Z) := by
              conv_lhs => rw [ih (fun j => Ψ j.castSucc), hZ_W, hZ_rot]
        _ = Z * (qspEval k (fun j => Ψ j.castSucc) x).map (starRingEnd ℂ) * (Z * Z) *
              (qspW x).map (starRingEnd ℂ) * (Z * Z) *
              (qspZRot (Ψ (Fin.last (k + 1)))).map (starRingEnd ℂ) * Z := by
                simp [Matrix.mul_assoc]
        _ = Z * ((qspEval k (fun j => Ψ j.castSucc) x).map (starRingEnd ℂ) *
              (qspW x).map (starRingEnd ℂ) *
              (qspZRot (Ψ (Fin.last (k + 1)))).map (starRingEnd ℂ)) * Z := by
                rw [hZZ]; simp [Matrix.mul_assoc]
        _ = Z * (qspEval (k + 1) Ψ x).map (starRingEnd ℂ) * Z := by
              simp only [qspEval, hmap_mul]
  rw [hmat d Φ]
  simp [Z, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Helper: `qspW x * qspZRot (π / 2) * qspW x * qspZRot (-π / 2) = 1` for `x ∈ [-1, 1]`. -/
private lemma qspW_cancel_two {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    qspW x * qspZRot (Real.pi / 2) * qspW x * qspZRot (-(Real.pi / 2)) = 1 := by
  have h1 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have h2 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by ring,
      Complex.exp_neg,
      show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by ring,
      h1, Complex.inv_I]
  have h3 : Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
    rw [Complex.ofReal_neg, mul_neg, ← neg_mul]; exact h2
  have h4 : Complex.exp (-Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = Complex.I := by
    rw [Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]; exact h1
  have hsq : ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) =
      1 - (x : ℂ) ^ 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by nlinarith [hx.1, hx.2])]
    push_cast; ring
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [qspW, qspZRot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
      h1, h2, h3, h4, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  · linear_combination hsq +
      (-(x : ℂ) ^ 2 + ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) ^ 2 * (Complex.I ^ 2 - 1)) * Complex.I_sq
  · ring
  · ring
  · linear_combination hsq +
      (-(x : ℂ) ^ 2 + ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) ^ 2 * (Complex.I ^ 2 - 1)) * Complex.I_sq

/-- **Complex QSP Theorem** (GSLW Theorem 3):
Every `(P, Q)` of degrees `≤ d, d - 1`, parities `d, d - 1 mod 2`, satisfying
`P P* + (1 - X²) Q Q* = 1`, is realized by `d + 1` real angles `Φ : Fin (d + 1) → ℝ`. -/
public theorem exists_qsp_phases (d : ℕ) (P Q : Polynomial ℂ)
    (hPd : ∀ k, d < k → P.coeff k = 0)
    (hQd : ∀ k, d ≤ k → Q.coeff k = 0)
    (hPp : HasParity P d)
    (hQp : d = 0 ∨ HasParity Q (d - 1))
    (hunit : P * polyConj P + (1 - Polynomial.X ^ 2) * (Q * polyConj Q) = 1) :
    ∃ Φ : Fin (d + 1) → ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      qspEval d Φ x =
        !![P.eval (x : ℂ), Complex.I * Q.eval (x : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ);
           Complex.I * (polyConj Q).eval (x : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ),
           (polyConj P).eval (x : ℂ)] := by
  induction d using Nat.strong_induction_on generalizing P Q with
  | ind d ih =>
    match d with
    | 0 =>
      have hQ0 : Q = 0 := by ext k; exact hQd k (Nat.zero_le k)
      have hPconst : P = Polynomial.C (P.coeff 0) := by
        ext k; cases k with
        | zero => simp
        | succ k => simp [hPd _ (Nat.succ_pos k)]
      have hnorm : ‖P.coeff 0‖ = 1 := by
        have h0 := congrArg (fun R : Polynomial ℂ => R.coeff 0) hunit
        rw [hQ0, zero_mul, mul_zero, add_zero, hPconst, polyConj_C, ← Polynomial.C_mul,
          Polynomial.coeff_C_zero, Polynomial.coeff_one, Complex.star_def,
          Complex.mul_conj, Complex.normSq_eq_norm_sq] at h0
        simp only [↓reduceIte] at h0
        have hsq : ‖P.coeff 0‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using h0)
        nlinarith [norm_nonneg (P.coeff 0)]
      let φ : ℝ := Complex.arg (P.coeff 0)
      have hexp : Complex.exp (Complex.I * (φ : ℂ)) = P.coeff 0 := by
        have h := Complex.norm_mul_exp_arg_mul_I (P.coeff 0)
        rw [hnorm, Complex.ofReal_one, one_mul, mul_comm] at h
        exact h
      have hexp' : Complex.exp (-Complex.I * (φ : ℂ)) = star (P.coeff 0) := by
        rw [← hexp, Complex.star_def, ← Complex.exp_conj]
        simp
      refine ⟨fun _ => φ, fun x _ => ?_⟩
      rw [hQ0, hPconst, polyConj_C]
      ext a b
      fin_cases a <;> fin_cases b
      · simp [qspEval, qspZRot, hexp]
      · simp [qspEval, qspZRot]
      · simp [qspEval, qspZRot, polyConj]
      · simp only [qspEval, qspZRot, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
          Fin.mk_one, Fin.isValue, Polynomial.eval_C, hexp']
    | m + 1 =>
      -- Leading coefficient equality `‖p_{m+1}‖ = ‖q_m‖` from degree `2(m+1)` of `hunit`
      have hlead : P.coeff (m + 1) * star (P.coeff (m + 1)) = Q.coeff m * star (Q.coeff m) := by
        have h2 := congrArg (fun R : Polynomial ℂ => R.coeff (2 * m + 2)) hunit
        rw [Polynomial.coeff_add, Polynomial.coeff_one] at h2
        simp only [show 2 * m + 2 ≠ 0 by omega, ↓reduceIte] at h2
        have hPP : (P * polyConj P).coeff (2 * m + 2) =
            P.coeff (m + 1) * star (P.coeff (m + 1)) := by
          rw [Polynomial.coeff_mul, Finset.sum_eq_single (m + 1, m + 1)]
          · rw [polyConj_coeff]
          · intro x hx hne
            rw [Finset.mem_antidiagonal] at hx
            by_cases h1 : m + 1 < x.1
            · rw [hPd x.1 h1, zero_mul]
            · have h2' : m + 1 < x.2 := by
                rcases x with ⟨a, b⟩
                simp only [ne_eq, Prod.mk.injEq, not_and] at hne
                dsimp only at *; omega
              rw [polyConj_coeff, hPd x.2 h2', star_zero, mul_zero]
          · intro h; exact (h (Finset.mem_antidiagonal.mpr (by omega))).elim
        have hQQ_top : (Q * polyConj Q).coeff (2 * m + 2) = 0 := by
          rw [Polynomial.coeff_mul]
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [Finset.mem_antidiagonal] at hx
          by_cases h1 : m + 1 ≤ x.1
          · rw [hQd x.1 h1, zero_mul]
          · rw [polyConj_coeff, hQd x.2 (by omega), star_zero, mul_zero]
        have hQQ_mid : (Q * polyConj Q).coeff (2 * m) = Q.coeff m * star (Q.coeff m) := by
          rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, m)]
          · rw [polyConj_coeff]
          · intro x hx hne
            rw [Finset.mem_antidiagonal] at hx
            by_cases h1 : m + 1 ≤ x.1
            · rw [hQd x.1 h1, zero_mul]
            · have h2' : m + 1 ≤ x.2 := by
                rcases x with ⟨a, b⟩
                simp only [ne_eq, Prod.mk.injEq, not_and] at hne
                dsimp only at *; omega
              rw [polyConj_coeff, hQd x.2 h2', star_zero, mul_zero]
          · intro h; exact (h (Finset.mem_antidiagonal.mpr (by omega))).elim
        have h1X2 : ((1 - Polynomial.X ^ 2) * (Q * polyConj Q)).coeff (2 * m + 2) =
            -(Q.coeff m * star (Q.coeff m)) := by
          rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
          simp only [show 2 ≤ 2 * m + 2 by omega, ↓reduceIte, show 2 * m + 2 - 2 = 2 * m by omega,
            hQQ_top, hQQ_mid, zero_sub]
        rw [hPP, h1X2] at h2
        linear_combination h2
      by_cases hp0 : P.coeff (m + 1) = 0
      · have hq0 : Q.coeff m = 0 := by
          rw [hp0, zero_mul] at hlead
          have hns : Complex.normSq (Q.coeff m) = 0 := by
            have := hlead.symm
            rw [Complex.star_def, Complex.mul_conj] at this
            exact Complex.ofReal_injective (by simpa using this)
          exact Complex.normSq_eq_zero.mp hns
        match m with
        | 0 =>
          exfalso
          have hP0 : P = 0 := by
            ext k
            match k with
            | 0 => exact hPp 0 (by omega)
            | 1 => exact hp0
            | j + 2 => exact hPd (j + 2) (by omega)
          have hQ0 : Q = 0 := by
            ext k
            match k with
            | 0 => exact hq0
            | j + 1 => exact hQd (j + 1) (by omega)
          rw [hP0, hQ0] at hunit
          simp at hunit
        | k + 1 =>
          -- Drop degree by 2 and pad with `W(x) Z(π/2) W(x) Z(-π/2) = 1`
          have hPd' : ∀ j, k < j → P.coeff j = 0 := fun j hj => by
            by_cases h1 : j = k + 1
            · subst h1; exact hPp (k + 1) (by omega)
            · by_cases h2 : j = k + 2
              · subst h2; exact hp0
              · exact hPd j (by omega)
          have hQd' : ∀ j, k ≤ j → Q.coeff j = 0 := fun j hj => by
            by_cases h1 : j = k
            · rw [h1]
              rcases hQp with h0 | hQp
              · omega
              · exact hQp k (by omega)
            · by_cases h2 : j = k + 1
              · rw [h2]; exact hq0
              · exact hQd j (by omega)
          have hPp' : HasParity P k := fun j hj => hPp j (by omega)
          have hQp' : k = 0 ∨ HasParity Q (k - 1) := by
            by_cases hk0 : k = 0
            · exact Or.inl hk0
            · refine Or.inr fun j hj => ?_
              rcases hQp with h0 | hQp
              · omega
              · exact hQp j (by omega)
          obtain ⟨Φ₀, hΦ₀⟩ := ih k (by omega) P Q hPd' hQd' hPp' hQp' hunit
          let Φ : Fin (k + 3) → ℝ := fun i =>
            if h1 : i.1 < k + 1 then Φ₀ ⟨i.1, h1⟩
            else if i.1 = k + 1 then Real.pi / 2 else -(Real.pi / 2)
          refine ⟨Φ, fun x hx => ?_⟩
          have hprefix : (fun j : Fin (k + 1) => Φ j.castSucc.castSucc) = Φ₀ := by
            ext j; simp only [Φ, Fin.val_castSucc, j.isLt, ↓reduceDIte]
          have hlast1 : Φ (Fin.last (k + 1)).castSucc = Real.pi / 2 := by
            simp [Φ, Fin.val_castSucc]
          have hlast2 : Φ (Fin.last (k + 2)) = -(Real.pi / 2) := by
            simp [Φ]
          change qspEval (k + 1) (fun j => Φ j.castSucc) x * qspW x * qspZRot (Φ (Fin.last (k + 2)))
            = _
          change qspEval k (fun j => Φ j.castSucc.castSucc) x * qspW x *
            qspZRot (Φ (Fin.last (k + 1)).castSucc) * qspW x * qspZRot (Φ (Fin.last (k + 2))) = _
          rw [hprefix, hlast1, hlast2, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
            ← Matrix.mul_assoc (qspW x) (qspZRot (Real.pi / 2)),
            ← Matrix.mul_assoc (qspW x * qspZRot (Real.pi / 2)), qspW_cancel_two hx, Matrix.mul_one]
          exact hΦ₀ x hx
      · -- Generic case `P.coeff (m + 1) ≠ 0`, `Q.coeff m ≠ 0`
        have hq_ne : Q.coeff m ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at hlead
          have hns : Complex.normSq (P.coeff (m + 1)) = 0 := by
            rw [Complex.star_def, Complex.mul_conj] at hlead
            exact Complex.ofReal_injective (by simpa using hlead)
          exact hp0 (Complex.normSq_eq_zero.mp hns)
        have hnorm_eq : ‖P.coeff (m + 1)‖ = ‖Q.coeff m‖ := by
          simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hlead
          have hsq : ‖P.coeff (m + 1)‖ ^ 2 = ‖Q.coeff m‖ ^ 2 := Complex.ofReal_injective hlead
          nlinarith [norm_nonneg (P.coeff (m + 1)), norm_nonneg (Q.coeff m)]
        let w : ℂ := P.coeff (m + 1) / Q.coeff m
        have hw_norm : ‖w‖ = 1 := by
          dsimp only [w]; rw [norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hq_ne)]
        let φ : ℝ := Complex.arg w / 2
        have h2φ : Complex.exp (Complex.I * ((2 * φ : ℝ) : ℂ)) = w := by
          have h := Complex.norm_mul_exp_arg_mul_I w
          rw [hw_norm, Complex.ofReal_one, one_mul] at h
          have harg : Complex.I * ((2 * φ : ℝ) : ℂ) = (Complex.arg w : ℂ) * Complex.I := by
            dsimp only [φ]; push_cast; ring
          rw [harg]; exact h
        let ePos : ℂ := Complex.exp (Complex.I * (φ : ℂ))
        let eNeg : ℂ := Complex.exp (-Complex.I * (φ : ℂ))
        have he_mul : ePos * eNeg = 1 := by
          dsimp only [ePos, eNeg]; rw [← Complex.exp_add]; simp
        have he_star : star ePos = eNeg := by
          dsimp only [ePos, eNeg]; rw [Complex.star_def, ← Complex.exp_conj]; simp
        have he_star' : star eNeg = ePos := by
          rw [← he_star, star_star]
        have hcancel : eNeg * P.coeff (m + 1) = ePos * Q.coeff m := by
          have he2 : ePos * ePos = w := by
            dsimp only [ePos]
            rw [← Complex.exp_add, show Complex.I * (φ : ℂ) + Complex.I * (φ : ℂ) =
              Complex.I * ((2 * φ : ℝ) : ℂ) by push_cast; ring, h2φ]
          have h1 : P.coeff (m + 1) = ePos * ePos * Q.coeff m := by
            rw [he2]; dsimp only [w]; exact (div_mul_cancel₀ _ hq_ne).symm
          rw [h1]
          calc
            eNeg * (ePos * ePos * Q.coeff m) = (ePos * eNeg) * (ePos * Q.coeff m) := by ring
            _ = ePos * Q.coeff m := by rw [he_mul, one_mul]
        -- Degree-reduced polynomials `P', Q'`
        have hcoeff_X_mul : ∀ (R : Polynomial ℂ) (k : ℕ),
            (Polynomial.X * R).coeff k = if k = 0 then 0 else R.coeff (k - 1) := fun R k => by
          cases k with
          | zero => simp
          | succ k' => simp [Polynomial.coeff_X_mul]
        let P' : Polynomial ℂ :=
          Polynomial.C eNeg * Polynomial.X * P + Polynomial.C ePos * (1 - Polynomial.X ^ 2) * Q
        let Q' : Polynomial ℂ :=
          Polynomial.C ePos * Polynomial.X * Q - Polynomial.C eNeg * P
        have hP'_p : HasParity P' m := fun k hk => by
          dsimp only [P']
          rw [Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, hcoeff_X_mul,
            mul_assoc, Polynomial.coeff_C_mul, sub_mul, one_mul, Polynomial.coeff_sub,
            Polynomial.coeff_X_pow_mul']
          have h1 : (if k = 0 then (0 : ℂ) else P.coeff (k - 1)) = 0 := by
            split_ifs with hk0
            · rfl
            · exact hPp (k - 1) (by omega)
          have h2 : Q.coeff k = 0 := by
            rcases hQp with h0 | hQp
            · omega
            · exact hQp k (by omega)
          have h3 : (if 2 ≤ k then Q.coeff (k - 2) else 0) = 0 := by
            split_ifs with h2k
            · rcases hQp with h0 | hQp
              · omega
              · exact hQp (k - 2) (by omega)
            · rfl
          rw [h1, h2, h3]; ring
        have hQ'_p : m = 0 ∨ HasParity Q' (m - 1) := by
          by_cases hm0 : m = 0
          · exact Or.inl hm0
          · refine Or.inr fun k hk => ?_
            dsimp only [Q']
            rw [Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, hcoeff_X_mul,
              Polynomial.coeff_C_mul]
            have h1 : (if k = 0 then (0 : ℂ) else Q.coeff (k - 1)) = 0 := by
              split_ifs with hk0
              · rfl
              · rcases hQp with h0 | hQp
                · omega
                · exact hQp (k - 1) (by omega)
            have h2 : P.coeff k = 0 := hPp k (by omega)
            rw [h1, h2]; ring
        have hP'_d : ∀ k, m < k → P'.coeff k = 0 := fun k hk => by
          by_cases hk1 : k = m + 1
          · rw [hk1]; exact hP'_p (m + 1) (by omega)
          · by_cases hk2 : k = m + 2
            · rw [hk2]
              dsimp only [P']
              rw [Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, hcoeff_X_mul,
                mul_assoc, Polynomial.coeff_C_mul, sub_mul, one_mul, Polynomial.coeff_sub,
                Polynomial.coeff_X_pow_mul']
              simp only [show m + 2 ≠ 0 by omega, show 2 ≤ m + 2 by omega, ↓reduceIte,
                show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
                hQd (m + 2) (by omega), zero_sub, mul_neg]
              linear_combination hcancel
            · dsimp only [P']
              rw [Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, hcoeff_X_mul,
                mul_assoc, Polynomial.coeff_C_mul, sub_mul, one_mul, Polynomial.coeff_sub,
                Polynomial.coeff_X_pow_mul']
              simp only [show k ≠ 0 by omega, ↓reduceIte, hPd (k - 1) (by omega), mul_zero,
                zero_add, hQd k (by omega), zero_sub]
              split_ifs with h2k
              · rw [hQd (k - 2) (by omega), neg_zero, mul_zero]
              · simp
        have hQ'_d : ∀ k, m ≤ k → Q'.coeff k = 0 := fun k hk => by
          by_cases hk0 : k = m
          · rw [hk0]
            by_cases hm0 : m = 0
            · rw [hm0]
              dsimp only [Q']
              rw [Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, hcoeff_X_mul,
                Polynomial.coeff_C_mul]
              simp only [↓reduceIte, mul_zero, zero_sub, hPp 0 (by omega), neg_zero]
            · rcases hQ'_p with h0 | hQp'
              · exact (hm0 h0).elim
              · exact hQp' m (by omega)
          · by_cases hk1 : k = m + 1
            · rw [hk1]
              dsimp only [Q']
              rw [Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, hcoeff_X_mul,
                Polynomial.coeff_C_mul]
              simp only [show m + 1 ≠ 0 by omega, ↓reduceIte, show m + 1 - 1 = m by omega]
              linear_combination -hcancel
            · dsimp only [Q']
              rw [Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, hcoeff_X_mul,
                Polynomial.coeff_C_mul]
              simp only [show k ≠ 0 by omega, ↓reduceIte, hQd (k - 1) (by omega), mul_zero,
                zero_sub, hPd k (by omega), neg_zero]
        have hunit' : P' * polyConj P' + (1 - Polynomial.X ^ 2) * (Q' * polyConj Q') = 1 := by
          have hP'c : polyConj P' =
              Polynomial.C ePos * Polynomial.X * polyConj P +
              Polynomial.C eNeg * (1 - Polynomial.X ^ 2) * polyConj Q := by
            dsimp only [P', polyConj]
            simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
              Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
            rw [show starRingEnd ℂ eNeg = ePos from he_star',
              show starRingEnd ℂ ePos = eNeg from he_star]
          have hQ'c : polyConj Q' =
              Polynomial.C eNeg * Polynomial.X * polyConj Q -
              Polynomial.C ePos * polyConj P := by
            dsimp only [Q', polyConj]
            simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C]
            rw [show starRingEnd ℂ eNeg = ePos from he_star',
              show starRingEnd ℂ ePos = eNeg from he_star]
          have hCmul : Polynomial.C ePos * Polynomial.C eNeg = (1 : Polynomial ℂ) := by
            rw [← Polynomial.C_mul, he_mul, map_one]
          rw [hP'c, hQ'c]
          dsimp only [P', Q']
          linear_combination hunit +
            (Polynomial.X ^ 2 * P * polyConj P + (1 - Polynomial.X ^ 2) * (P * polyConj P) +
              (1 - Polynomial.X ^ 2) ^ 2 * (Q * polyConj Q) +
              (1 - Polynomial.X ^ 2) * Polynomial.X ^ 2 * (Q * polyConj Q)) * hCmul
        obtain ⟨Φ', hΦ'⟩ := ih m (by omega) P' Q' hP'_d hQ'_d hP'_p hQ'_p hunit'
        let Φ : Fin (m + 2) → ℝ := Fin.snoc Φ' φ
        refine ⟨Φ, fun x hx => ?_⟩
        have hpref : (fun k : Fin (m + 1) => Φ k.castSucc) = Φ' := by
          ext k; simp [Φ]
        have hlast : Φ (Fin.last (m + 1)) = φ := by simp [Φ]
        change qspEval m (fun k => Φ k.castSucc) x * qspW x * qspZRot (Φ (Fin.last (m + 1))) = _
        rw [hpref, hlast, hΦ' x hx]
        have hsq : ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) * ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) =
            1 - (x : ℂ) ^ 2 := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by nlinarith [hx.1, hx.2])]
          push_cast; ring
        have hP'e : P'.eval (x : ℂ) =
            eNeg * (x : ℂ) * P.eval (x : ℂ) + ePos * (1 - (x : ℂ) ^ 2) * Q.eval (x : ℂ) := by
          simp [P']
        have hQ'e : Q'.eval (x : ℂ) =
            ePos * (x : ℂ) * Q.eval (x : ℂ) - eNeg * P.eval (x : ℂ) := by
          simp [Q']
        have hP'ce : (polyConj P').eval (x : ℂ) =
            ePos * (x : ℂ) * (polyConj P).eval (x : ℂ) +
            eNeg * (1 - (x : ℂ) ^ 2) * (polyConj Q).eval (x : ℂ) := by
          rw [polyConj_eval_real, hP'e, polyConj_eval_real, polyConj_eval_real]
          simp only [map_add, map_mul, map_sub, map_one, map_pow, Complex.star_def,
            Complex.conj_ofReal]
          rw [show starRingEnd ℂ eNeg = ePos from he_star',
            show starRingEnd ℂ ePos = eNeg from he_star]
        have hQ'ce : (polyConj Q').eval (x : ℂ) =
            eNeg * (x : ℂ) * (polyConj Q).eval (x : ℂ) - ePos * (polyConj P).eval (x : ℂ) := by
          rw [polyConj_eval_real, hQ'e, polyConj_eval_real, polyConj_eval_real]
          simp only [map_sub, map_mul, Complex.star_def, Complex.conj_ofReal]
          rw [show starRingEnd ℂ eNeg = ePos from he_star',
            show starRingEnd ℂ ePos = eNeg from he_star]
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp only [qspW, qspZRot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
            Fin.mk_one, Fin.isValue, mul_zero, add_zero, zero_add, hP'e, hQ'e, hP'ce, hQ'ce]
        · rw [show Complex.exp (Complex.I * (φ : ℂ)) = ePos from rfl]
          linear_combination P.eval ↑x * he_mul -
            (ePos * ↑x * Q.eval ↑x - eNeg * P.eval ↑x) * ePos * hsq +
            (ePos * ↑x * Q.eval ↑x - eNeg * P.eval ↑x) * ePos *
              ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq
        · rw [show Complex.exp (-Complex.I * (φ : ℂ)) = eNeg from rfl]
          linear_combination Complex.I * Q.eval ↑x * ↑√(1 - x ^ 2) * he_mul
        · rw [show Complex.exp (Complex.I * (φ : ℂ)) = ePos from rfl]
          linear_combination Complex.I * (polyConj Q).eval ↑x * ↑√(1 - x ^ 2) * he_mul
        · rw [show Complex.exp (-Complex.I * (φ : ℂ)) = eNeg from rfl]
          linear_combination (polyConj P).eval ↑x * he_mul -
            (eNeg * ↑x * (polyConj Q).eval ↑x - ePos * (polyConj P).eval ↑x) * eNeg * hsq +
            (eNeg * ↑x * (polyConj Q).eval ↑x - ePos * (polyConj P).eval ↑x) * eNeg *
              ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq

/-- **Real QSP Theorem**: Every real polynomial `A` of degree `≤ d` and parity `d mod 2` with
`|A(x)| ≤ 1` on `[-1, 1]` admits phases `Φ : Fin (d + 1) → ℝ` such that
`(1/2) * ((qspEval d Φ x) 0 0 + (qspEval d (-Φ) x) 0 0) = A(x)` for all `x ∈ [-1, 1]`. -/
public theorem exists_real_qsp_phases {d : ℕ} {A : Polynomial ℝ}
    (hAd : ∀ k, d < k → A.coeff k = 0)
    (hAp : HasParity A d)
    (hAbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |A.eval x| ≤ 1) :
    ∃ Φ : Fin (d + 1) → ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      (1 / 2 : ℂ) * (qspEval d Φ x 0 0 + qspEval d (fun k => -Φ k) x 0 0) =
        ((A.eval x : ℝ) : ℂ) := by
  obtain ⟨B, Q, hBd, hQd, hBp, hQp, hML⟩ := exists_complementary_real_poly hAd hAp hAbnd
  let P_C : Polynomial ℂ := A.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * B.map (algebraMap ℝ ℂ)
  let Q_C : Polynomial ℂ := Q.map (algebraMap ℝ ℂ)
  have hP_d : ∀ k, d < k → P_C.coeff k = 0 := fun k hk => by
    simp [P_C, hAd k hk, hBd k hk]
  have hQ_d : ∀ k, d ≤ k → Q_C.coeff k = 0 := fun k hk => by
    simp [Q_C, hQd k hk]
  have hP_p : HasParity P_C d := fun k hk => by
    simp [P_C, hAp k hk, hBp k hk]
  have hQ_p : d = 0 ∨ HasParity Q_C (d - 1) := by
    rcases hQp with rfl | hQp
    · exact Or.inl rfl
    · exact Or.inr fun k hk => by simp [Q_C, hQp k hk]
  have hP_conj : polyConj P_C =
      A.map (algebraMap ℝ ℂ) - Polynomial.C Complex.I * B.map (algebraMap ℝ ℂ) := by
    dsimp only [P_C, polyConj]
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map,
      Polynomial.map_map]
    have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
      ext r; simp
    rw [hcomp]
    simp [sub_eq_add_neg]
  have hQ_conj : polyConj Q_C = Q_C := by
    dsimp only [Q_C, polyConj]
    rw [Polynomial.map_map]
    have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
      ext r; simp
    rw [hcomp]
  have hunit : P_C * polyConj P_C + (1 - Polynomial.X ^ 2) * (Q_C * polyConj Q_C) = 1 := by
    rw [hP_conj, hQ_conj]
    have hmap := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hML
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_X] at hmap
    dsimp only [P_C, Q_C]
    have hI2 : Polynomial.C Complex.I * Polynomial.C Complex.I = (-1 : Polynomial ℂ) := by
      rw [← Polynomial.C_mul, Complex.I_mul_I, map_neg, map_one]
    linear_combination hmap - (B.map (algebraMap ℝ ℂ)) ^ 2 * hI2
  obtain ⟨Φ, hΦ⟩ := exists_qsp_phases d P_C Q_C hP_d hQ_d hP_p hQ_p hunit
  refine ⟨Φ, fun x hx => ?_⟩
  rw [qspEval_neg_zero_zero, hΦ x hx]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Fin.isValue, P_C,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map]
  have heval_C : ∀ (R : Polynomial ℝ), Polynomial.aeval (x : ℂ) R = ((R.eval x : ℝ) : ℂ) := by
    intro R
    induction R using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial k c => simp
  have hAe : Polynomial.aeval (x : ℂ) A = ((A.eval x : ℝ) : ℂ) := heval_C A
  have hBe : Polynomial.aeval (x : ℂ) B = ((B.eval x : ℝ) : ℂ) := heval_C B
  change (1 / 2 : ℂ) * ((Polynomial.aeval (x : ℂ) A + Complex.I * Polynomial.aeval (x : ℂ) B) +
    star (Polynomial.aeval (x : ℂ) A + Complex.I * Polynomial.aeval (x : ℂ) B)) = _
  rw [hAe, hBe]
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  ring

end ComplexQSP

/-! ### Part 4: Hermitian QSVT Lifting -/

section HermitianQSVT

/-- Projector-controlled phase rotation `Π_φ = e^{i φ} Π + e^{-i φ} (I - Π)` on the ancilla
register `Fin m → Bool`, lifted as `I_ι ⊗ Π̃_φ` on `ι × (Fin m → Bool)`. -/
@[expose] public noncomputable def ancillaPhaseRot (ι : Type*) [DecidableEq ι] (m : ℕ) (φ : ℝ) :
    Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ :=
  Matrix.diagonal fun p : ι × (Fin m → Bool) =>
    if p.2 = (fun _ => false) then Complex.exp (Complex.I * (φ : ℂ))
    else Complex.exp (-Complex.I * (φ : ℂ))

/-- Diagonal representation of `ancillaPhaseRot`. -/
public lemma ancillaPhaseRot_eq_diagonal (ι : Type*) [DecidableEq ι] (m : ℕ) (φ : ℝ) :
    ancillaPhaseRot ι m φ =
      Matrix.diagonal fun p : ι × (Fin m → Bool) =>
        if p.2 = (fun _ => false) then Complex.exp (Complex.I * (φ : ℂ))
        else Complex.exp (-Complex.I * (φ : ℂ)) := rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `ancillaPhaseRot` is unitary. -/
public theorem ancillaPhaseRot_mem_unitaryGroup (m : ℕ) (φ : ℝ) :
    ancillaPhaseRot ι m φ ∈ Matrix.unitaryGroup (ι × (Fin m → Bool)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  unfold ancillaPhaseRot
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext p q
  by_cases hpq : p = q
  · subst hpq
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
    split_ifs
    · rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; simp
    · rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; simp
  · simp [hpq]

/-- Helper: alternating QSVT operator step (`U` at odd steps, `Uᴴ` at even steps), adjusted by
`π / 4` phase shifts so the 2D Jordan block equals `qspW x` up to the global phase `i^d`. -/
@[expose] public noncomputable def qsvtUnitary (m : ℕ)
    (U : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ) :
    (d : ℕ) → (Fin (d + 1) → ℝ) → Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ
  | 0, Φ => ancillaPhaseRot ι m (Φ 0)
  | d + 1, Φ =>
      let Ustep := if d % 2 = 0 then U else Uᴴ
      qsvtUnitary m U d (fun k => Φ k.castSucc) *
        (Complex.I • (ancillaPhaseRot ι m (-(Real.pi / 4)) * Ustep *
          ancillaPhaseRot ι m (-(Real.pi / 4)))) *
        ancillaPhaseRot ι m (Φ (Fin.last (d + 1)))

/-- Base case (`d = 0`) of `qsvtUnitary`. -/
public lemma qsvtUnitary_zero (m : ℕ)
    (U : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ) (Φ : Fin 1 → ℝ) :
    qsvtUnitary m U 0 Φ = ancillaPhaseRot ι m (Φ 0) := rfl

/-- Inductive step (`d + 1`) of `qsvtUnitary`. -/
public lemma qsvtUnitary_succ (m : ℕ)
    (U : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ) (d : ℕ) (Φ : Fin (d + 2) → ℝ) :
    qsvtUnitary m U (d + 1) Φ =
      qsvtUnitary m U d (fun k => Φ k.castSucc) *
        (Complex.I • (ancillaPhaseRot ι m (-(Real.pi / 4)) *
          (if d % 2 = 0 then U else Uᴴ) *
          ancillaPhaseRot ι m (-(Real.pi / 4)))) *
        ancillaPhaseRot ι m (Φ (Fin.last (d + 1))) := rfl

/-- `qsvtUnitary m U d Φ` is unitary whenever `U` is unitary. -/
public theorem qsvtUnitary_mem_unitaryGroup {m : ℕ}
    {U : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι × (Fin m → Bool)) ℂ)
    (d : ℕ) (Φ : Fin (d + 1) → ℝ) :
    qsvtUnitary m U d Φ ∈ Matrix.unitaryGroup (ι × (Fin m → Bool)) ℂ := by
  induction d with
  | zero => exact ancillaPhaseRot_mem_unitaryGroup m (Φ 0)
  | succ d ih =>
    simp only [qsvtUnitary]
    have hUstep : (if d % 2 = 0 then U else Uᴴ) ∈ Matrix.unitaryGroup _ ℂ := by
      split_ifs
      · exact hU
      · exact Matrix.mem_unitaryGroup_iff.mpr (by
          rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
          exact Matrix.mem_unitaryGroup_iff'.mp hU)
    have hI_unit : (Complex.I • (1 : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ)) ∈
        Matrix.unitaryGroup _ ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
      simp
    have hmid : Complex.I • (ancillaPhaseRot ι m (-(Real.pi / 4)) *
        (if d % 2 = 0 then U else Uᴴ) * ancillaPhaseRot ι m (-(Real.pi / 4))) =
        (Complex.I • (1 : Matrix _ _ ℂ)) * (ancillaPhaseRot ι m (-(Real.pi / 4)) *
        (if d % 2 = 0 then U else Uᴴ) * ancillaPhaseRot ι m (-(Real.pi / 4))) := by
      rw [Matrix.smul_mul, Matrix.one_mul]
    rw [hmid]
    refine Submonoid.mul_mem _ (Submonoid.mul_mem _ (ih _) ?_)
      (ancillaPhaseRot_mem_unitaryGroup _ _)
    refine Submonoid.mul_mem _ hI_unit (Submonoid.mul_mem _
      (Submonoid.mul_mem _ (ancillaPhaseRot_mem_unitaryGroup _ _) hUstep)
      (ancillaPhaseRot_mem_unitaryGroup _ _))

/-- **Hermitian QSVT Theorem**:
If `U` is an `(α, m, 0)`-block-encoding of a Hermitian matrix `H` (`H = α • topLeftBlock m U`),
then for every `d : ℕ` and `Φ : Fin (d + 1) → ℝ`, the top-left block of `qsvtUnitary m U d Φ`
is `V * diag(k ↦ qspEval d Φ (ω_k / α) 0 0) * Vᴴ`, where `H = V diag(ω_k) Vᴴ` is the spectral
decomposition of `H`. -/
public theorem qsvtUnitary_topLeftBlock {m : ℕ} {α : ℝ}
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {U : Matrix (ι × (Fin m → Bool)) (ι × (Fin m → Bool)) ℂ}
    (hBE : IsBlockEncoding α m 0 H U)
    (d : ℕ) (Φ : Fin (d + 1) → ℝ) :
    topLeftBlock m (qsvtUnitary m U d Φ) =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i : ι => qspEval d Φ (hH.eigenvalues i / α) 0 0) *
      (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rcases hBE with ⟨hα, hU_unit, hdiff0⟩
  have htop_eq : (α : ℂ) • topLeftBlock m U = H := by
    have h0 : H - (α : ℂ) • topLeftBlock m U = 0 :=
      norm_le_zero_iff.mp hdiff0
    exact (sub_eq_zero.mp h0).symm
  have hA_eq : topLeftBlock m U = ((α⁻¹ : ℝ) : ℂ) • H := by
    rw [← htop_eq, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hα),
      Complex.ofReal_one, one_smul]
  have hA_conj : topLeftBlock m Uᴴ = ((α⁻¹ : ℝ) : ℂ) • H := by
    rw [topLeftBlock_conjTranspose, hA_eq, Matrix.conjTranspose_smul, hH.eq, Complex.star_def,
      Complex.conj_ofReal]
  let zeroAnc : Fin m → Bool := fun _ => false
  -- Prove the identity by applying both sides to every eigenvector `e_i` of `H`!
  have hvec_eq : ∀ i : ι,
      (topLeftBlock m (qsvtUnitary m U d Φ)).mulVec (fun r => hH.eigenvectorBasis i r) =
      qspEval d Φ (hH.eigenvalues i / α) 0 0 • (fun r => hH.eigenvectorBasis i r) := by
    intro i
    let e : ι → ℂ := fun r => hH.eigenvectorBasis i r
    let x : ℝ := hH.eigenvalues i / α
    let v0 : ι × (Fin m → Bool) → ℂ := fun p => if p.2 = zeroAnc then e p.1 else 0
    have he_eig : H.mulVec e = (hH.eigenvalues i : ℂ) • e := by
      ext r; simpa [e, RCLike.real_smul_eq_coe_mul] using congrFun (hH.mulVec_eigenvectorBasis i) r
    have hAe : (topLeftBlock m U).mulVec e = (x : ℂ) • e := by
      rw [hA_eq, Matrix.smul_mulVec, he_eig, smul_smul]
      congr 1; dsimp only [x]; rw [div_eq_inv_mul]; push_cast; rfl
    have hA'e : (topLeftBlock m Uᴴ).mulVec e = (x : ℂ) • e := by
      rw [hA_conj, Matrix.smul_mulVec, he_eig, smul_smul]
      congr 1; dsimp only [x]; rw [div_eq_inv_mul]; push_cast; rfl
    -- `‖v0‖² = 1` and `|x| ≤ 1`
    have hv0_norm_sq : dotProduct (star v0) v0 = 1 := by
      have he_norm := hH.eigenvectorBasis.orthonormal.1 i
      have hsq : ∑ r : ι, ‖e r‖ ^ 2 = 1 := by
        have h1 : ‖(hH.eigenvectorBasis i : EuclideanSpace ℂ ι)‖ ^ 2 = 1 := by
          rw [he_norm, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at h1
        exact h1
      simp only [dotProduct, Pi.star_apply, v0, Fintype.sum_prod_type]
      have hterm : ∀ r : ι, ∑ a : Fin m → Bool,
          star (if a = zeroAnc then e r else 0) * (if a = zeroAnc then e r else 0) =
          ((‖e r‖ ^ 2 : ℝ) : ℂ) := fun r => by
        rw [Finset.sum_eq_single zeroAnc]
        · simp only [↓reduceIte, Complex.star_def, mul_comm (starRingEnd ℂ (e r)),
            Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · intro a _ ha; simp [ha]
        · intro h; exact (h (Finset.mem_univ zeroAnc)).elim
      simp_rw [hterm, ← Complex.ofReal_sum, hsq, Complex.ofReal_one]
    have hx_le1 : x ^ 2 ≤ 1 := by
      have htop_le := l2_opNorm_topLeftBlock_le_one hU_unit
      have he_norm : ‖(hH.eigenvectorBasis i : EuclideanSpace ℂ ι)‖ = 1 :=
        hH.eigenvectorBasis.orthonormal.1 i
      have h1 :
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (topLeftBlock m U) (hH.eigenvectorBasis i)‖ ≤ 1 := by
        calc
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (topLeftBlock m U) (hH.eigenvectorBasis i)‖
              ≤ ‖topLeftBlock m U‖ * ‖(hH.eigenvectorBasis i : EuclideanSpace ℂ ι)‖ := by
                rw [Matrix.cstar_norm_def]; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * 1 := by rw [he_norm]; linarith
          _ = 1 := one_mul 1
      have h2 : Matrix.toEuclideanCLM (𝕜 := ℂ) (topLeftBlock m U) (hH.eigenvectorBasis i) =
          (x : ℂ) • (hH.eigenvectorBasis i : EuclideanSpace ℂ ι) := by
        ext r; simpa [Matrix.ofLp_toEuclideanCLM, e] using congrFun hAe r
      rw [h2, norm_smul, Complex.norm_real, Real.norm_eq_abs, he_norm, mul_one] at h1
      nlinarith [sq_abs x, abs_nonneg x]
    -- Orthogonal complements `r1 = (I - Π) U v0` and `r2 = (I - Π) Uᴴ v0`
    let r1 : ι × (Fin m → Bool) → ℂ := fun p => if p.2 = zeroAnc then 0 else (U.mulVec v0) p
    let r2 : ι × (Fin m → Bool) → ℂ := fun p => if p.2 = zeroAnc then 0 else (Uᴴ.mulVec v0) p
    have hUv0 : U.mulVec v0 = (x : ℂ) • v0 + r1 := by
      ext ⟨r, a⟩
      by_cases ha : a = zeroAnc
      · subst ha
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v0, r1, ↓reduceIte, add_zero]
        have hcomp : (U.mulVec v0) (r, zeroAnc) = ((topLeftBlock m U).mulVec e) r := by
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, topLeftBlock_apply, v0]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single zeroAnc]
          · simp [zeroAnc]
          · intro b _ hb; simp [hb]
          · intro h; exact (h (Finset.mem_univ zeroAnc)).elim
        rw [hcomp, hAe]; simp
      · simp [v0, r1, ha]
    have hU'v0 : Uᴴ.mulVec v0 = (x : ℂ) • v0 + r2 := by
      ext ⟨r, a⟩
      by_cases ha : a = zeroAnc
      · subst ha
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v0, r2, ↓reduceIte, add_zero]
        have hcomp : (Uᴴ.mulVec v0) (r, zeroAnc) = ((topLeftBlock m Uᴴ).mulVec e) r := by
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, topLeftBlock_apply, v0]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single zeroAnc]
          · simp [zeroAnc]
          · intro b _ hb; simp [hb]
          · intro h; exact (h (Finset.mem_univ zeroAnc)).elim
        rw [hcomp, hA'e]; simp
      · simp [v0, r2, ha]
    have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_unit
    have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_unit
    have hU'r1 : Uᴴ.mulVec r1 = ((1 - x ^ 2 : ℝ) : ℂ) • v0 - (x : ℂ) • r2 := by
      have h1 : Uᴴ.mulVec (U.mulVec v0) = v0 := by
        rw [Matrix.mulVec_mulVec, hU'U, Matrix.one_mulVec]
      rw [hUv0, Matrix.mulVec_add, Matrix.mulVec_smul, hU'v0, smul_add, smul_smul] at h1
      ext p
      have hp := congrFun h1 p
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
      push_cast; linear_combination hp
    have hUr2 : U.mulVec r2 = ((1 - x ^ 2 : ℝ) : ℂ) • v0 - (x : ℂ) • r1 := by
      have h1 : U.mulVec (Uᴴ.mulVec v0) = v0 := by
        rw [Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]
      rw [hU'v0, Matrix.mulVec_add, Matrix.mulVec_smul, hUv0, smul_add, smul_smul] at h1
      ext p
      have hp := congrFun h1 p
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
      push_cast; linear_combination hp
    -- Normalized basis vectors `w1`, `w2` in `ker Π` (0 if `1 - x² = 0`, else `r / √(1 - x²)`)
    let s : ℝ := Real.sqrt (1 - x ^ 2)
    have hs_sq : (s : ℂ) * (s : ℂ) = ((1 - x ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    let w1 : ι × (Fin m → Bool) → ℂ := if s = 0 then 0 else ((s⁻¹ : ℝ) : ℂ) • r1
    let w2 : ι × (Fin m → Bool) → ℂ := if s = 0 then 0 else ((s⁻¹ : ℝ) : ℂ) • r2
    have hr1_zero_of_s0 : s = 0 → r1 = 0 := fun hs0 => by
      have hx2_1 : x ^ 2 = 1 := by
        have : 1 - x ^ 2 = 0 := by
          have := Real.sq_sqrt (by linarith : 0 ≤ 1 - x ^ 2)
          rw [show Real.sqrt (1 - x ^ 2) = s from rfl, hs0] at this; linarith
        linarith
      have hU'r1_norm : dotProduct (star (U.mulVec v0)) (U.mulVec v0) = 1 := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU'U,
          Matrix.vecMul_one, hv0_norm_sq]
      rw [hUv0, star_add, star_smul, dotProduct_add, add_dotProduct, add_dotProduct,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul] at hU'r1_norm
      have horth1 : dotProduct (star v0) r1 = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hp : p.2 = zeroAnc <;> simp [v0, r1, hp]
      have horth2 : dotProduct (star r1) v0 = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hp : p.2 = zeroAnc <;> simp [v0, r1, hp]
      rw [horth1, horth2, hv0_norm_sq] at hU'r1_norm
      have hxx : star (x : ℂ) * (x : ℂ) = 1 := by
        rw [Complex.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow, hx2_1,
          Complex.ofReal_one]
      have hr1_sq : dotProduct (star r1) r1 = 0 := by
        simp only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_one] at hU'r1_norm
        linear_combination hU'r1_norm - hxx
      have hr1_sum : ∑ p : ι × (Fin m → Bool), ‖r1 p‖ ^ 2 = 0 := by
        have hre := congrArg Complex.re hr1_sq
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum,
          Complex.zero_re] at hre
        have hterm : ∀ p, (starRingEnd ℂ (r1 p) * r1 p).re = ‖r1 p‖ ^ 2 := fun p => by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        simpa [hterm] using hre
      ext p
      have h0 := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _) |>.mp hr1_sum p
        (Finset.mem_univ p)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have hr2_zero_of_s0 : s = 0 → r2 = 0 := fun hs0 => by
      have hx2_1 : x ^ 2 = 1 := by
        have : 1 - x ^ 2 = 0 := by
          have := Real.sq_sqrt (by linarith : 0 ≤ 1 - x ^ 2)
          rw [show Real.sqrt (1 - x ^ 2) = s from rfl, hs0] at this; linarith
        linarith
      have hU'v0_norm : dotProduct (star (Uᴴ.mulVec v0)) (Uᴴ.mulVec v0) = 1 := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
          Matrix.vecMul_vecMul, hUU', Matrix.vecMul_one, hv0_norm_sq]
      rw [hU'v0, star_add, star_smul, dotProduct_add, add_dotProduct, add_dotProduct,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul] at hU'v0_norm
      have horth1 : dotProduct (star v0) r2 = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hp : p.2 = zeroAnc <;> simp [v0, r2, hp]
      have horth2 : dotProduct (star r2) v0 = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hp : p.2 = zeroAnc <;> simp [v0, r2, hp]
      rw [horth1, horth2, hv0_norm_sq] at hU'v0_norm
      have hxx : star (x : ℂ) * (x : ℂ) = 1 := by
        rw [Complex.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow, hx2_1,
          Complex.ofReal_one]
      have hr2_sq : dotProduct (star r2) r2 = 0 := by
        simp only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_one] at hU'v0_norm
        linear_combination hU'v0_norm - hxx
      have hr2_sum : ∑ p : ι × (Fin m → Bool), ‖r2 p‖ ^ 2 = 0 := by
        have hre := congrArg Complex.re hr2_sq
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum,
          Complex.zero_re] at hre
        have hterm : ∀ p, (starRingEnd ℂ (r2 p) * r2 p).re = ‖r2 p‖ ^ 2 := fun p => by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        simpa [hterm] using hre
      ext p
      have h0 := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _) |>.mp hr2_sum p
        (Finset.mem_univ p)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have hw1_anc : ∀ r, w1 (r, zeroAnc) = 0 := fun r => by
      dsimp only [w1]; split_ifs <;> simp [r1]
    have hw2_anc : ∀ r, w2 (r, zeroAnc) = 0 := fun r => by
      dsimp only [w2]; split_ifs <;> simp [r2]
    -- Action of `ancillaPhaseRot` on `v0, w1, w2`
    have hrot_v0 : ∀ φ : ℝ, (ancillaPhaseRot ι m φ).mulVec v0 =
        Complex.exp (Complex.I * (φ : ℂ)) • v0 := fun φ => by
      ext ⟨r, a⟩; by_cases ha : a = zeroAnc <;>
        simp [ancillaPhaseRot, Matrix.mulVec_diagonal, v0, zeroAnc, ha]
    have hrot_w1 : ∀ φ : ℝ, (ancillaPhaseRot ι m φ).mulVec w1 =
        Complex.exp (-Complex.I * (φ : ℂ)) • w1 := fun φ => by
      ext ⟨r, a⟩
      by_cases ha : a = zeroAnc
      · subst ha; simp [ancillaPhaseRot, Matrix.mulVec_diagonal, hw1_anc r]
      · simp only [ancillaPhaseRot, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
        have ha' : a ≠ fun _ => false := ha
        simp [ha']
    have hrot_w2 : ∀ φ : ℝ, (ancillaPhaseRot ι m φ).mulVec w2 =
        Complex.exp (-Complex.I * (φ : ℂ)) • w2 := fun φ => by
      ext ⟨r, a⟩
      by_cases ha : a = zeroAnc
      · subst ha; simp [ancillaPhaseRot, Matrix.mulVec_diagonal, hw2_anc r]
      · simp only [ancillaPhaseRot, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
        have ha' : a ≠ fun _ => false := ha
        simp [ha']
    -- Action of `U` and `Uᴴ` between `{v0, w2}` and `{v0, w1}`
    have hU_v0 : U.mulVec v0 = (x : ℂ) • v0 + (s : ℂ) • w1 := by
      dsimp only [w1]; by_cases hs0 : s = 0
      · simp [hs0, hUv0, hr1_zero_of_s0 hs0]
      · simp only [hs0, ↓reduceIte, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs0,
          Complex.ofReal_one, one_smul]; exact hUv0
    have hU'_v0 : Uᴴ.mulVec v0 = (x : ℂ) • v0 + (s : ℂ) • w2 := by
      dsimp only [w2]; by_cases hs0 : s = 0
      · simp [hs0, hU'v0, hr2_zero_of_s0 hs0]
      · simp only [hs0, ↓reduceIte, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs0,
          Complex.ofReal_one, one_smul]; exact hU'v0
    have hU_w2 : U.mulVec w2 = (s : ℂ) • v0 - (x : ℂ) • w1 := by
      dsimp only [w1, w2]; by_cases hs0 : s = 0
      · simp [hs0]
      · simp only [hs0, ↓reduceIte, Matrix.mulVec_smul, hUr2, smul_sub, smul_smul, ← hs_sq]
        have h1 : ((s⁻¹ : ℝ) : ℂ) * ((s : ℂ) * (s : ℂ)) = (s : ℂ) := by
          rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hs0, Complex.ofReal_one, one_mul]
        rw [h1, mul_comm ((s⁻¹ : ℝ) : ℂ) (x : ℂ)]
    have hU'_w1 : Uᴴ.mulVec w1 = (s : ℂ) • v0 - (x : ℂ) • w2 := by
      dsimp only [w1, w2]; by_cases hs0 : s = 0
      · simp [hs0]
      · simp only [hs0, ↓reduceIte, Matrix.mulVec_smul, hU'r1, smul_sub, smul_smul, ← hs_sq]
        have h1 : ((s⁻¹ : ℝ) : ℂ) * ((s : ℂ) * (s : ℂ)) = (s : ℂ) := by
          rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hs0, Complex.ofReal_one, one_mul]
        rw [h1, mul_comm ((s⁻¹ : ℝ) : ℂ) (x : ℂ)]
    -- Action of the shifted step `Sstep := I • (R(-π/4) * Ustep * R(-π/4))` matches `qspW x`!
    have hpi4_neg : Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) = -Complex.I := by
      rw [← Complex.exp_add, show Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ) +
        Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ) = -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by
          push_cast; ring,
        Complex.exp_neg, Complex.exp_mul_I]
      simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    have hpi4_pos : Complex.exp (-Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) = Complex.I := by
      rw [← Complex.exp_add, show -Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ) +
        -Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I]
      simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    have hpi4_mix : Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    -- Inductive invariant: `qsvtUnitary m U k Ψ` maps `{v0, wSrc k}` to `{v0, w1}` via `qspEval`.
    let wSrc : ℕ → (ι × (Fin m → Bool) → ℂ) := fun k => if k % 2 = 0 then w1 else w2
    have hrot_wSrc : ∀ (k : ℕ) (φ : ℝ), (ancillaPhaseRot ι m φ).mulVec (wSrc k) =
        Complex.exp (-Complex.I * (φ : ℂ)) • wSrc k := fun k φ => by
      dsimp only [wSrc]; split_ifs
      · exact hrot_w1 φ
      · exact hrot_w2 φ
    have hstep_v0 : ∀ k : ℕ,
        (Complex.I • (ancillaPhaseRot ι m (-(Real.pi / 4)) *
          (if k % 2 = 0 then U else Uᴴ) *
          ancillaPhaseRot ι m (-(Real.pi / 4)))).mulVec v0 =
        (x : ℂ) • v0 + (Complex.I * (s : ℂ)) • wSrc k := fun k => by
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hrot_v0,
        Matrix.mulVec_smul, Matrix.mulVec_smul]
      dsimp only [wSrc]
      split_ifs with hk
      · rw [hU_v0, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hrot_v0, hrot_w1,
          smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
        ext p
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination Complex.I * (x : ℂ) * v0 p * hpi4_neg -
          (x : ℂ) * v0 p * Complex.I_sq + Complex.I * (s : ℂ) * w1 p * hpi4_mix
      · rw [hU'_v0, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hrot_v0, hrot_w2,
          smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
        ext p
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination Complex.I * (x : ℂ) * v0 p * hpi4_neg -
          (x : ℂ) * v0 p * Complex.I_sq + Complex.I * (s : ℂ) * w2 p * hpi4_mix
    have hstep_w : ∀ k : ℕ,
        (Complex.I • (ancillaPhaseRot ι m (-(Real.pi / 4)) *
          (if k % 2 = 0 then U else Uᴴ) *
          ancillaPhaseRot ι m (-(Real.pi / 4)))).mulVec (wSrc (k + 1)) =
        (Complex.I * (s : ℂ)) • v0 + (x : ℂ) • wSrc k := fun k => by
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hrot_wSrc,
        Matrix.mulVec_smul, Matrix.mulVec_smul]
      dsimp only [wSrc]
      by_cases hk : k % 2 = 0
      · have hk1 : ¬ ((k + 1) % 2 = 0) := by omega
        simp only [hk, hk1, ↓reduceIte]
        rw [hU_w2, Matrix.mulVec_sub, Matrix.mulVec_smul,
          Matrix.mulVec_smul, hrot_v0, hrot_w1, smul_sub, smul_sub, smul_smul, smul_smul,
          smul_smul, smul_smul, smul_smul, smul_smul]
        ext p
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination Complex.I * (s : ℂ) * v0 p * hpi4_mix -
          Complex.I * (x : ℂ) * w1 p * hpi4_pos - (x : ℂ) * w1 p * Complex.I_sq
      · have hk1 : (k + 1) % 2 = 0 := by omega
        simp only [hk, hk1, ↓reduceIte]
        rw [hU'_w1, Matrix.mulVec_sub, Matrix.mulVec_smul,
          Matrix.mulVec_smul, hrot_v0, hrot_w2, smul_sub, smul_sub, smul_smul, smul_smul,
          smul_smul, smul_smul, smul_smul, smul_smul]
        ext p
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination Complex.I * (s : ℂ) * v0 p * hpi4_mix -
          Complex.I * (x : ℂ) * w2 p * hpi4_pos - (x : ℂ) * w2 p * Complex.I_sq
    have hmain : ∀ (k : ℕ) (Ψ : Fin (k + 1) → ℝ),
        (qsvtUnitary m U k Ψ).mulVec v0 =
          qspEval k Ψ x 0 0 • v0 + qspEval k Ψ x 1 0 • w1 ∧
        (qsvtUnitary m U k Ψ).mulVec (wSrc k) =
          qspEval k Ψ x 0 1 • v0 + qspEval k Ψ x 1 1 • w1 := by
      intro k
      induction k with
      | zero =>
        intro Ψ
        constructor
        · simp [qsvtUnitary, qspEval, qspZRot, hrot_v0]
        · simp [qsvtUnitary, qspEval, qspZRot, wSrc, hrot_w1]
      | succ k ih =>
        intro Ψ
        obtain ⟨ih0, ih1⟩ := ih (fun j => Ψ j.castSucc)
        set M := qspEval k (fun j => Ψ j.castSucc) x
        set a := Ψ (Fin.last (k + 1))
        constructor
        · simp only [qsvtUnitary, qspEval]
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hrot_v0, Matrix.mulVec_smul,
            hstep_v0 k, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
            Matrix.mulVec_smul, ih0, ih1]
          ext p
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
            qspW, qspZRot, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Fin.isValue, s]
          ring
        · simp only [qsvtUnitary, qspEval]
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hrot_wSrc, Matrix.mulVec_smul,
            hstep_w k, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
            Matrix.mulVec_smul, ih0, ih1]
          ext p
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
            qspW, qspZRot, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Fin.isValue, s]
          ring
    -- Extract the `(r, zeroAnc)` entry of `(hmain d Φ).1`
    ext r
    have hcomp : ((topLeftBlock m (qsvtUnitary m U d Φ)).mulVec e) r =
        ((qsvtUnitary m U d Φ).mulVec v0) (r, zeroAnc) := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, topLeftBlock_apply, v0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single zeroAnc]
      · simp [zeroAnc]
      · intro b _ hb; simp [hb]
      · intro h; exact (h (Finset.mem_univ zeroAnc)).elim
    rw [show (fun r => (hH.eigenvectorBasis i : ι → ℂ) r) = e from rfl, hcomp,
      congrFun (hmain d Φ).1 (r, zeroAnc)]
    simp [v0, hw1_anc r, e, x]
  -- Recover matrix equality `A = V * D * Vᴴ` from `A * V = V * D`
  set A := topLeftBlock m (qsvtUnitary m U d Φ)
  set V := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  set D := Matrix.diagonal (fun i : ι => qspEval d Φ (hH.eigenvalues i / α) 0 0)
  have hAV : A * V = V * D := by
    ext r i
    have hcol : (A * V) r i = (A.mulVec (fun k => hH.eigenvectorBasis i k)) r := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, V,
        Matrix.IsHermitian.eigenvectorUnitary_apply]
    rw [hcol, hvec_eq i]
    simp [V, D, Matrix.mul_diagonal, Matrix.IsHermitian.eigenvectorUnitary_apply, mul_comm]
  have hVV' : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop
  calc
    A = A * (V * Vᴴ) := by rw [hVV', Matrix.mul_one]
    _ = (A * V) * Vᴴ := (Matrix.mul_assoc A V Vᴴ).symm
    _ = V * D * Vᴴ := by rw [hAV]

end HermitianQSVT

end Papers.arxiv_2406_03972
