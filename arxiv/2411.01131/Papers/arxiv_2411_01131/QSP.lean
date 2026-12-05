module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Guseynov, Nana Liu, "Efficient
   explicit circuit for quantum state preparation of piecewise continuous functions",
   arXiv:2411.01131, https://arxiv.org/abs/2411.01131, DOI: https://doi.org/10.1103/plc3-2jyx.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01131.AmplitudeOracle
public import Papers.arxiv_2411_01131.FejerRiesz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Signal Processing and Singular Value Transformation by Real Polynomials

Unconditional formalization (under standard Lean axioms) of Quantum Signal Processing (QSP) phase
synthesis and Quantum Singular Value Transformation (QSVT) for real polynomials of definite parity:

- `qspAB`, `qspA`, `qspB`: exact polynomial representation of the alternating phase modulation
  sequence `U_Φ` on the 2D invariant subspace of any self-inverse `(1, 1, 0)` block-encoding.
- `qsp_real_poly_phases`: given `q ≥ 1` and `IsValidPolyComponent q q P`, produces exact QSP
  phases `Φ : Fin q → ℝ` such that `((qspA Φ)(x) + (qspA (-Φ))(x)) / 2 = P(x)` for all `x ∈ ℝ`.
- `qsvtRealPolyCircuit`: explicit elementary circuit over `{1-qubit, CNOT}` implementing the Eq. (4)
  LCU `(H_W ⊗ I)(|0⟩⟨0| ⊗ U_Φ + |1⟩⟨1| ⊗ U_{-Φ})(H_W ⊗ I)` using `q` uncontrolled calls to the
  amplitude oracle and `q` single-control `R_z` multiplexers.
- `singularValueTransformation_realPoly`: Lemma 1 (`main.tex:403-418`) / Theorem 7
  (`main.tex:638-655`), with exact Eq. (4) LCU realization, `IsCoordPolyOracle 2`, and the exact
  gate and pure-ancilla bounds.
- `singularValueTransformation_realPoly_rescaled` (Remark 1, `main.tex:657-661`) and
  `not_rescaled_poly_bounded` (Formalization Note #2 counterexample showing why naive `P(√2 x)`
  rescaling violates `|P̃(x)| < 1` on `[-1, 1]`).
-/

public section

namespace Papers.arxiv_2411_01131

open Cslib.Quantum Polynomial Complex Finset Matrix

/-! ### Part 1: QSP Polynomial Recurrence and Phase Synthesis -/

/-- Coefficientwise complex conjugation of a polynomial in `ℂ[X]`. -/
noncomputable def conjPoly (p : Polynomial ℂ) : Polynomial ℂ :=
  p.map (starRingEnd ℂ)

private theorem coeff_conjPoly (p : Polynomial ℂ) (k : ℕ) :
    (conjPoly p).coeff k = (starRingEnd ℂ) (p.coeff k) :=
  Polynomial.coeff_map (starRingEnd ℂ) k

private theorem natDegree_conjPoly (p : Polynomial ℂ) :
    (conjPoly p).natDegree = p.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective p

private theorem conjPoly_add (p q : Polynomial ℂ) :
    conjPoly (p + q) = conjPoly p + conjPoly q :=
  Polynomial.map_add (starRingEnd ℂ)

private theorem conjPoly_sub (p q : Polynomial ℂ) :
    conjPoly (p - q) = conjPoly p - conjPoly q :=
  Polynomial.map_sub (starRingEnd ℂ)

private theorem conjPoly_mul (p q : Polynomial ℂ) :
    conjPoly (p * q) = conjPoly p * conjPoly q :=
  Polynomial.map_mul (starRingEnd ℂ)

private theorem conjPoly_C (c : ℂ) :
    conjPoly (C c) = C ((starRingEnd ℂ) c) :=
  Polynomial.map_C (starRingEnd ℂ)

private theorem conjPoly_X : conjPoly (X : Polynomial ℂ) = X :=
  Polynomial.map_X (starRingEnd ℂ)

private theorem conjPoly_one : conjPoly (1 : Polynomial ℂ) = 1 :=
  Polynomial.map_one (starRingEnd ℂ)

private theorem conjPoly_zero : conjPoly (0 : Polynomial ℂ) = 0 :=
  Polynomial.map_zero (starRingEnd ℂ)

private theorem conjPoly_map_real (p : Polynomial ℝ) :
    conjPoly (p.map (algebraMap ℝ ℂ)) = p.map (algebraMap ℝ ℂ) := by
  ext k
  simp [coeff_conjPoly, Polynomial.coeff_map]

private theorem eval_conjPoly_real (p : Polynomial ℂ) (x : ℝ) :
    (conjPoly p).eval (x : ℂ) = (starRingEnd ℂ) (p.eval (x : ℂ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [conjPoly_add, hp, hq]
  | monomial n a => simp [conjPoly, Polynomial.map_monomial]

private theorem eval_map_real_eq (p : Polynomial ℝ) (x : ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

private theorem exp_I_conj (φ : ℝ) :
    (starRingEnd ℂ) (Complex.exp (Complex.I * (φ : ℂ))) =
      Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

private theorem exp_I_mul_neg (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) = 1 := by
  rw [← Complex.exp_add]
  have h0 : Complex.I * (φ : ℂ) + Complex.I * ((-φ : ℝ) : ℂ) = 0 := by
    simp only [Complex.ofReal_neg]; ring
  rw [h0, Complex.exp_zero]

/-- The pair `(A_Φ, B_Φ) ∈ ℂ[X] × ℂ[X]` generated by the `q`-phase alternating sequence `U_Φ` on
the 2D invariant subspace `span{|e₀⟩, |r⟩}` of any self-inverse `(1, 1, 0)` block-encoding. -/
noncomputable def qspAB : ∀ {q : ℕ}, (Fin q → ℝ) → Polynomial ℂ × Polynomial ℂ
  | 0, _ => (1, 0)
  | _ + 1, Φ =>
      let prev := qspAB (fun i ↦ Φ i.succ)
      (C (Complex.exp (Complex.I * (Φ 0 : ℂ))) * (X * prev.1 + (1 - X ^ 2) * prev.2),
       C (Complex.exp (Complex.I * ((-(Φ 0) : ℝ) : ℂ))) * (prev.1 - X * prev.2))

/-- Top-left QSP response polynomial `A_Φ ∈ ℂ[X]`. -/
noncomputable def qspA {q : ℕ} (Φ : Fin q → ℝ) : Polynomial ℂ := (qspAB Φ).1

/-- Off-diagonal QSP response polynomial `B_Φ ∈ ℂ[X]`. -/
noncomputable def qspB {q : ℕ} (Φ : Fin q → ℝ) : Polynomial ℂ := (qspAB Φ).2

theorem qspA_zero (Φ : Fin 0 → ℝ) : qspA Φ = 1 := by rfl

theorem qspB_zero (Φ : Fin 0 → ℝ) : qspB Φ = 0 := by rfl

theorem qspA_succ {q : ℕ} (Φ : Fin (q + 1) → ℝ) :
    qspA Φ = C (Complex.exp (Complex.I * (Φ 0 : ℂ))) *
      (X * qspA (fun i ↦ Φ i.succ) + (1 - X ^ 2) * qspB (fun i ↦ Φ i.succ)) := by rfl

theorem qspB_succ {q : ℕ} (Φ : Fin (q + 1) → ℝ) :
    qspB Φ = C (Complex.exp (Complex.I * ((-(Φ 0) : ℝ) : ℂ))) *
      (qspA (fun i ↦ Φ i.succ) - X * qspB (fun i ↦ Φ i.succ)) := by rfl

theorem qspAB_neg {q : ℕ} (Φ : Fin q → ℝ) :
    qspA (-Φ) = conjPoly (qspA Φ) ∧ qspB (-Φ) = conjPoly (qspB Φ) := by
  induction q with
  | zero => simp [qspA_zero, qspB_zero, conjPoly_one, conjPoly_zero]
  | succ q ih =>
    have htail := ih (fun i : Fin q ↦ Φ i.succ)
    have hneg_tail : (fun i : Fin q ↦ (-Φ) i.succ) = -(fun i : Fin q ↦ Φ i.succ) := rfl
    constructor
    · simp only [qspA_succ, hneg_tail, htail.1, htail.2, conjPoly, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_one,
        Polynomial.map_pow, Polynomial.map_X, exp_I_conj]
      rfl
    · rw [qspB_succ, qspB_succ, hneg_tail, htail.1, htail.2, conjPoly_mul, conjPoly_C,
        conjPoly_sub, conjPoly_mul, conjPoly_X, exp_I_conj]
      simp only [Pi.neg_apply, neg_neg]

theorem qspA_update_zero {q : ℕ} (Φ : Fin (q + 1) → ℝ) (ψ : ℝ) :
    qspA (Function.update Φ 0 (Φ 0 + ψ)) =
      C (Complex.exp (Complex.I * (ψ : ℂ))) * qspA Φ := by
  rw [qspA_succ, qspA_succ, Function.update_self]
  have htail : (fun i : Fin q ↦ Function.update Φ 0 (Φ 0 + ψ) i.succ) = fun i ↦ Φ i.succ := by
    funext i; exact Function.update_of_ne (Fin.succ_ne_zero i) _ _
  rw [htail, ← mul_assoc, ← map_mul, ← Complex.exp_add]
  congr 1; congr 1; congr 1; push_cast; ring

private theorem coeff_mul_top {p q : Polynomial ℂ} {m n : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (m, n)]
  · intro ab hab hne
    have hsum : ab.1 + ab.2 = m + n := Finset.mem_antidiagonal.mp hab
    have hlt : m < ab.1 ∨ n < ab.2 := by
      by_contra hnot
      push Not at hnot
      apply hne
      exact Prod.ext (by omega) (by omega)
    rcases hlt with h1 | h2
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
  · intro hmem
    exact absurd (Finset.mem_antidiagonal (a := (m, n)).mpr rfl) hmem

private theorem qsp_poly_factorization (q : ℕ) :
    ∀ (A B : Polynomial ℂ),
      A.natDegree ≤ q →
      (∀ k : ℕ, k % 2 ≠ q % 2 → A.coeff k = 0) →
      (q = 0 → B = 0) →
      (1 ≤ q → B.natDegree ≤ q - 1 ∧ ∀ k : ℕ, k % 2 ≠ (q - 1) % 2 → B.coeff k = 0) →
      A * conjPoly A + (1 - X ^ 2) * B * conjPoly B = 1 →
      ∃ (ψ : ℝ) (Φ : Fin q → ℝ),
        A = C (Complex.exp (Complex.I * (ψ : ℂ))) * qspA Φ ∧
        B = C (Complex.exp (Complex.I * (ψ : ℂ))) * qspB Φ := by
  induction q with
  | zero =>
    intro A B hA_deg _ hB0 _ hid
    have hB : B = 0 := hB0 rfl
    subst hB
    have hA_eq : A = C (A.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hA_deg
    set c : ℂ := A.coeff 0
    have hc1 : c * (starRingEnd ℂ) c = 1 := by
      have h0 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) hid
      rw [hA_eq, conjPoly_C, mul_zero, zero_mul, add_zero, ← map_mul, Polynomial.coeff_C_zero,
        Polynomial.coeff_one] at h0
      simpa using h0
    have hnorm : ‖c‖ = 1 := by
      have hsq : ((‖c‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hc1]
      have hsqR : ‖c‖ ^ 2 = 1 := Complex.ofReal_injective hsq
      nlinarith [norm_nonneg c]
    refine ⟨c.arg, Fin.elim0, ?_, by simp [qspB_zero]⟩
    rw [qspA_zero, mul_one, hA_eq]
    congr 1
    have hpol := Complex.norm_mul_exp_arg_mul_I c
    rw [hnorm, Complex.ofReal_one, one_mul, mul_comm] at hpol
    exact hpol.symm
  | succ q ih =>
    intro A B hA_deg hA_par _ hB_props hid
    obtain ⟨hB_deg, hB_par⟩ := hB_props (by omega)
    simp only [Nat.add_sub_cancel] at hB_deg hB_par
    set a : ℂ := A.coeff (q + 1)
    set b : ℂ := B.coeff q
    -- Leading-coefficient norm equality `‖a‖ = ‖b‖`.
    have hnorm_eq : ‖a‖ = ‖b‖ := by
      have htop := congrArg (fun p : Polynomial ℂ ↦ p.coeff (2 * q + 2)) hid
      have hR : (1 : Polynomial ℂ).coeff (2 * q + 2) = 0 := by
        rw [Polynomial.coeff_one, ite_eq_right (by omega)]
      have hA_top : (A * conjPoly A).coeff (2 * q + 2) = a * (starRingEnd ℂ) a := by
        rw [show 2 * q + 2 = (q + 1) + (q + 1) by omega,
          coeff_mul_top hA_deg (by rw [natDegree_conjPoly]; exact hA_deg), coeff_conjPoly]
      have hB_top :
          ((1 - X ^ 2) * B * conjPoly B).coeff (2 * q + 2) = -(b * (starRingEnd ℂ) b) := by
        have hrew : (1 - X ^ 2) * B * conjPoly B = B * conjPoly B - X ^ 2 * (B * conjPoly B) := by
          ring
        rw [hrew, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
        have hdegBB : (B * conjPoly B).natDegree ≤ 2 * q := by
          refine Polynomial.natDegree_mul_le.trans ?_
          rw [natDegree_conjPoly]; omega
        have h0 : (B * conjPoly B).coeff (2 * q + 2) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hsub : 2 * q + 2 - 2 = q + q := by omega
        rw [h0, zero_sub, ite_eq_left (by omega), hsub,
          coeff_mul_top hB_deg (by rw [natDegree_conjPoly]; exact hB_deg), coeff_conjPoly]
      rw [Polynomial.coeff_add, hA_top, hB_top, hR] at htop
      have hsqC : ((‖a‖ ^ 2 : ℝ) : ℂ) = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          ← Complex.mul_conj, ← Complex.mul_conj]
        exact sub_eq_zero.mp (by linear_combination htop)
      have hsqR : ‖a‖ ^ 2 = ‖b‖ ^ 2 := Complex.ofReal_injective hsqC
      nlinarith [norm_nonneg a, norm_nonneg b]
    -- Choose real angle `φ` with `e^{-i φ} a = e^{i φ} b`.
    obtain ⟨φ, hφ⟩ : ∃ φ : ℝ,
        Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) * a =
          Complex.exp (Complex.I * (φ : ℂ)) * b := by
      by_cases hb0 : b = 0
      · have ha0 : a = 0 := norm_eq_zero.mp (by rw [hnorm_eq, hb0, norm_zero])
        exact ⟨0, by simp [ha0, hb0]⟩
      · set w : ℂ := a / b
        have hw_norm : ‖w‖ = 1 := by
          dsimp only [w]; rw [norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hb0)]
        refine ⟨w.arg / 2, ?_⟩
        have hw_exp : Complex.exp (Complex.I * (w.arg : ℂ)) = a / b := by
          have hpol := Complex.norm_mul_exp_arg_mul_I w
          rw [hw_norm, Complex.ofReal_one, one_mul, mul_comm] at hpol
          exact hpol
        have h2 : Complex.exp (Complex.I * ((w.arg / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((w.arg / 2 : ℝ) : ℂ)) = a / b := by
          rw [← Complex.exp_add, ← hw_exp]; congr 1; push_cast; ring
        have hmul : Complex.exp (Complex.I * ((-(w.arg / 2) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((w.arg / 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((w.arg / 2 : ℝ) : ℂ)) * b) =
            Complex.exp (Complex.I * ((-(w.arg / 2) : ℝ) : ℂ)) * a := by
          rw [h2, div_mul_cancel₀ _ hb0]
        rw [← hmul]
        have hcan := exp_I_mul_neg (w.arg / 2)
        linear_combination (Complex.exp (Complex.I * ((w.arg / 2 : ℝ) : ℂ)) * b) * hcan
    set eP : ℂ := Complex.exp (Complex.I * (φ : ℂ))
    set eM : ℂ := Complex.exp (Complex.I * ((-φ : ℝ) : ℂ))
    have hePM : eP * eM = 1 := exp_I_mul_neg φ
    have heP_conj : (starRingEnd ℂ) eP = eM := exp_I_conj φ
    have heM_conj : (starRingEnd ℂ) eM = eP := by
      dsimp only [eM, eP]; rw [exp_I_conj, neg_neg]
    set u : Polynomial ℂ := C eM * A
    set v : Polynomial ℂ := C eP * B
    set A' : Polynomial ℂ := X * u + (1 - X ^ 2) * v
    set B' : Polynomial ℂ := u - X * v
    have hA'_coeff (k : ℕ) :
        A'.coeff k = (if 1 ≤ k then u.coeff (k - 1) else 0) + v.coeff k -
          (if 2 ≤ k then v.coeff (k - 2) else 0) := by
      have hrew : A' = X ^ 1 * u + v - X ^ 2 * v := by dsimp only [A']; ring
      rw [hrew, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
        Polynomial.coeff_X_pow_mul']
    have hB'_coeff (k : ℕ) :
        B'.coeff k = u.coeff k - (if 1 ≤ k then v.coeff (k - 1) else 0) := by
      have hrew : B' = u - X ^ 1 * v := by dsimp only [B']; ring
      rw [hrew, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
    have hA'_par : ∀ k : ℕ, k % 2 ≠ q % 2 → A'.coeff k = 0 := by
      intro k hk
      rw [hA'_coeff]
      have h1 : (if 1 ≤ k then u.coeff (k - 1) else 0) = 0 := by
        split_ifs with hge
        · rw [Polynomial.coeff_C_mul, hA_par (k - 1) (by omega), mul_zero]
        · rfl
      have h2 : v.coeff k = 0 := by rw [Polynomial.coeff_C_mul, hB_par k hk, mul_zero]
      have h3 : (if 2 ≤ k then v.coeff (k - 2) else 0) = 0 := by
        split_ifs with hge
        · rw [Polynomial.coeff_C_mul, hB_par (k - 2) (by omega), mul_zero]
        · rfl
      rw [h1, h2, h3]; ring
    have hA'_deg : A'.natDegree ≤ q := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      by_cases hk1 : k = q + 1
      · exact hA'_par k (by omega)
      · by_cases hk2 : k = q + 2
        · subst hk2
          rw [hA'_coeff, ite_eq_left (by omega), ite_eq_left (by omega),
            show q + 2 - 1 = q + 1 by omega, show q + 2 - 2 = q by omega]
          have hv0 : v.coeff (q + 2) = 0 := by
            rw [Polynomial.coeff_C_mul,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < q + 2), mul_zero]
          rw [hv0, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
          linear_combination hφ
        · have hk3 : q + 3 ≤ k := by omega
          rw [hA'_coeff, ite_eq_left (by omega), ite_eq_left (by omega)]
          have hu0 : u.coeff (k - 1) = 0 := by
            rw [Polynomial.coeff_C_mul,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < k - 1), mul_zero]
          have hv1 : v.coeff k = 0 := by
            rw [Polynomial.coeff_C_mul,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < k), mul_zero]
          have hv2 : v.coeff (k - 2) = 0 := by
            rw [Polynomial.coeff_C_mul,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < k - 2), mul_zero]
          rw [hu0, hv1, hv2]; ring
    have hB'_zero : q = 0 → B' = 0 := by
      intro hq0; subst hq0
      ext k
      rw [hB'_coeff, Polynomial.coeff_zero]
      rcases k with _ | _ | k
      · rw [ite_eq_right (by omega), sub_zero, Polynomial.coeff_C_mul, hA_par 0 (by omega),
          mul_zero]
      · rw [ite_eq_left (by omega), Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
        exact sub_eq_zero.mpr hφ
      · rw [ite_eq_left (by omega), show k + 1 + 1 - 1 = k + 1 by omega,
          Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < k + 2),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < k + 1)]
        simp
    have hB'_props :
        1 ≤ q → B'.natDegree ≤ q - 1 ∧ ∀ k : ℕ, k % 2 ≠ (q - 1) % 2 → B'.coeff k = 0 := by
      intro hq1
      have hpar : ∀ k : ℕ, k % 2 ≠ (q - 1) % 2 → B'.coeff k = 0 := by
        intro k hk
        rw [hB'_coeff]
        have h1 : u.coeff k = 0 := by
          rw [Polynomial.coeff_C_mul, hA_par k (by omega), mul_zero]
        have h2 : (if 1 ≤ k then v.coeff (k - 1) else 0) = 0 := by
          split_ifs with hge
          · rw [Polynomial.coeff_C_mul, hB_par (k - 1) (by omega), mul_zero]
          · rfl
        rw [h1, h2, sub_zero]
      refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_, hpar⟩
      by_cases hkq : k = q
      · exact hpar k (by omega)
      · by_cases hkq1 : k = q + 1
        · subst hkq1
          rw [hB'_coeff, ite_eq_left (by omega), Nat.add_sub_cancel, Polynomial.coeff_C_mul,
            Polynomial.coeff_C_mul]
          exact sub_eq_zero.mpr hφ
        · have hk2 : q + 2 ≤ k := by omega
          rw [hB'_coeff, ite_eq_left (by omega), Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < k),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < k - 1)]
          simp
    have hid' : A' * conjPoly A' + (1 - X ^ 2) * B' * conjPoly B' = 1 := by
      have hcu : conjPoly u = C eP * conjPoly A := by
        dsimp only [u]; rw [conjPoly_mul, conjPoly_C, heM_conj]
      have hcv : conjPoly v = C eM * conjPoly B := by
        dsimp only [v]; rw [conjPoly_mul, conjPoly_C, heP_conj]
      have huu : u * conjPoly u = A * conjPoly A := by
        rw [hcu]; dsimp only [u]
        have h1 : C eM * C eP = (1 : Polynomial ℂ) := by
          rw [← map_mul, mul_comm, hePM, map_one]
        linear_combination A * conjPoly A * h1
      have hvv : v * conjPoly v = B * conjPoly B := by
        rw [hcv]; dsimp only [v]
        have h1 : C eP * C eM = (1 : Polynomial ℂ) := by rw [← map_mul, hePM, map_one]
        linear_combination B * conjPoly B * h1
      have hcA' : conjPoly A' = X * conjPoly u + (1 - X ^ 2) * conjPoly v := by
        dsimp only [A']
        simp only [conjPoly, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
          Polynomial.map_one, Polynomial.map_X, Polynomial.map_pow]
      have hcB' : conjPoly B' = conjPoly u - X * conjPoly v := by
        dsimp only [B']
        simp only [conjPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X]
      rw [hcA', hcB']
      dsimp only [A', B']
      linear_combination huu + (1 - X ^ 2) * hvv + hid
    obtain ⟨ψ, Φ_tail, hA'_eq, hB'_eq⟩ := ih A' B' hA'_deg hA'_par hB'_zero hB'_props hid'
    refine ⟨ψ, Fin.cons φ Φ_tail, ?_, ?_⟩
    · rw [qspA_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hinvA : X * A' + (1 - X ^ 2) * B' = u := by dsimp only [A', B']; ring
      have hC1 : C eP * C eM = (1 : Polynomial ℂ) := by rw [← map_mul, hePM, map_one]
      have hA_rec : A = C eP * (X * A' + (1 - X ^ 2) * B') := by
        rw [hinvA]; dsimp only [u]; linear_combination -A * hC1
      rw [hA_rec, hA'_eq, hB'_eq]
      dsimp only [eP]; ring
    · rw [qspB_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hinvB : A' - X * B' = v := by dsimp only [A', B']; ring
      have hC1 : C eM * C eP = (1 : Polynomial ℂ) := by rw [← map_mul, mul_comm, hePM, map_one]
      have hB_rec : B = C eM * (A' - X * B') := by
        rw [hinvB]; dsimp only [v]; linear_combination -B * hC1
      rw [hB_rec, hA'_eq, hB'_eq]
      dsimp only [eM]; ring

/-- Unconditional QSP phase synthesis for real polynomials of definite parity (`q ≥ 1`):
given `IsValidPolyComponent q q P`, produces exact phases `Φ : Fin q → ℝ` such that
`((qspA Φ)(x) + (qspA (-Φ))(x)) / 2 = P(x)` for all `x ∈ ℝ`. -/
theorem qsp_real_poly_phases {q : ℕ} (hq : 1 ≤ q) (P : Polynomial ℝ)
    (hP : IsValidPolyComponent q q P) :
    ∃ Φ : Fin q → ℝ, ∀ x : ℝ,
      ((qspA Φ).eval (x : ℂ) + (qspA (-Φ)).eval (x : ℂ)) / 2 = ((P.eval x : ℝ) : ℂ) := by
  obtain ⟨P_im, Q, hPim_deg, hPim_par, hQ_deg, hQ_par, hcomp⟩ := qsp_poly_completion hq P hP
  rw [isValidPolyComponent_iff] at hP
  obtain ⟨hP_deg, hP_par, _⟩ := hP
  let A : Polynomial ℂ := P.map (algebraMap ℝ ℂ) + C Complex.I * P_im.map (algebraMap ℝ ℂ)
  let B : Polynomial ℂ := Q.map (algebraMap ℝ ℂ)
  have hA_deg : A.natDegree ≤ q := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_map_le.trans hP_deg
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_map_le.trans hPim_deg)
  have hA_par : ∀ k : ℕ, k % 2 ≠ q % 2 → A.coeff k = 0 := by
    intro k hk
    simp only [A, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    rw [hP_par k hk, hPim_par k hk]; simp
  have hB_deg : B.natDegree ≤ q - 1 := Polynomial.natDegree_map_le.trans hQ_deg
  have hB_par : ∀ k : ℕ, k % 2 ≠ (q - 1) % 2 → B.coeff k = 0 := by
    intro k hk
    simp only [B, Polynomial.coeff_map]
    rw [hQ_par k hk]; simp
  have hid : A * conjPoly A + (1 - X ^ 2) * B * conjPoly B = 1 := by
    have hmap := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hcomp
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_one, Polynomial.map_X] at hmap
    have hcA : conjPoly A = P.map (algebraMap ℝ ℂ) - C Complex.I * P_im.map (algebraMap ℝ ℂ) := by
      dsimp only [A]
      rw [conjPoly_add, conjPoly_mul, conjPoly_C, conjPoly_map_real, conjPoly_map_real,
        Complex.conj_I, map_neg]
      ring
    have hcB : conjPoly B = B := conjPoly_map_real Q
    rw [hcA, hcB]
    have hI2 : (C Complex.I : Polynomial ℂ) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    dsimp only [A, B]
    linear_combination hmap - P_im.map (algebraMap ℝ ℂ) ^ 2 * hI2
  obtain ⟨ψ, Φ', hA_eq, _⟩ :=
    qsp_poly_factorization q A B hA_deg hA_par (by omega) (fun _ ↦ ⟨hB_deg, hB_par⟩) hid
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  let Φ : Fin (m + 1) → ℝ := Function.update Φ' 0 (Φ' 0 + ψ)
  refine ⟨Φ, fun x ↦ ?_⟩
  have hqA : qspA Φ = A := by
    dsimp only [Φ]
    rw [qspA_update_zero, ← hA_eq]
  rw [(qspAB_neg Φ).1, hqA, eval_conjPoly_real]
  simp only [A, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_map_real_eq,
    map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- Constant (`q = 0`) phase encoding: for any `IsValidPolyComponent 0 0 P`, `φ = arccos (P 0)`
satisfies `(e^{i φ} + e^{-i φ}) / 2 = P(x)` for all `x ∈ ℝ`. -/
theorem qsp_const_phase (P : Polynomial ℝ) (hP : IsValidPolyComponent 0 0 P) :
    ∃ φ : ℝ, ∀ x : ℝ,
      (Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (Complex.I * ((-φ : ℝ) : ℂ))) / 2 =
        ((P.eval x : ℝ) : ℂ) := by
  rw [isValidPolyComponent_iff] at hP
  obtain ⟨hdeg, _, hbnd⟩ := hP
  have hP_eq : P = C (P.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hdeg
  have hlt : |P.coeff 0| < 1 := by
    have h0 := hbnd 0 ⟨by norm_num, by norm_num⟩
    rwa [hP_eq, Polynomial.eval_C] at h0
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hlt
  refine ⟨Real.arccos (P.coeff 0), fun x ↦ ?_⟩
  conv_rhs => rw [hP_eq, Polynomial.eval_C]
  have hcos : (Complex.exp (Complex.I * ((Real.arccos (P.coeff 0) : ℝ) : ℂ)) +
      Complex.exp (Complex.I * ((-(Real.arccos (P.coeff 0)) : ℝ) : ℂ))) / 2 =
      ((Real.cos (Real.arccos (P.coeff 0)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    congr 2
    · congr 1; ring
    · congr 1; simp; ring
  rw [hcos, Real.cos_arccos hlo.le hhi.le]

/-! ### Part 2: QSVT Invariant-Subspace Lifting of `alternatingPhaseSeq` -/

theorem matrix_placeOne_rotZ_eq_phaseReflection (m : ℕ) (φ : ℝ) :
    (placeOne (rotZ (-2 * φ)) (⟨0, by omega⟩ : Fin (1 + m))).matrix = phaseReflection 1 m φ := by
  apply Subtype.ext
  ext y x
  rw [← unitaryEquiv_ket_apply, ← PlacedGate.eval, eval_placeRotZ_ket, phaseReflection_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have h0 : (splitBits y).1 = zeroBits 1 ↔ y ⟨0, by omega⟩ = false := by
      have hcast0 : Fin.castAdd m (0 : Fin 1) = ⟨0, by omega⟩ := rfl
      constructor
      · intro h; simpa [zeroBits_apply, hcast0] using congrFun h 0
      · intro h; funext i; rw [Fin.eq_zero i]; simpa [zeroBits_apply, hcast0] using h
    rw [if_congr h0 rfl rfl]
    cases hy0 : y ⟨0, by omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1; push_cast; ring
    · simp only [↓reduceIte, Bool.true_eq_false]
      congr 1; push_cast; ring
  · rw [ite_eq_right hyx, ite_eq_right hyx]

private theorem postSelectZero_eq_zero_iff_support_true {m : ℕ} (v : Qubits (1 + m)) :
    postSelectZero 1 m v = 0 ↔
      ∀ z : Fin (1 + m) → Bool, (splitBits z).1 = zeroBits 1 → v.ofLp z = 0 := by
  constructor
  · intro h0 z hz
    have h1 := congrArg (fun φ : Qubits m ↦ φ.ofLp (splitBits z).2) h0
    simp only [postSelectZero_apply, WithLp.ofLp_zero, Pi.zero_apply] at h1
    rw [← hz, joinBits_splitBits] at h1
    exact h1
  · intro h
    ext w
    simp only [postSelectZero_apply, WithLp.ofLp_zero, Pi.zero_apply]
    exact h (joinBits (zeroBits 1) w) (by simp)

theorem unitaryEquiv_phaseReflection_of_zero {m : ℕ} (φ : ℝ) (ψ : Qubits m) :
    unitaryEquiv (phaseReflection 1 m φ) (tensorState (ketZero 1) ψ) =
      Complex.exp (Complex.I * (φ : ℂ)) • tensorState (ketZero 1) ψ := by
  ext z
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, phaseReflection_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, tensorState_apply]
  rw [Finset.sum_eq_single z]
  · simp only [↓reduceIte]
    by_cases hz : (splitBits z).1 = zeroBits 1
    · rw [ite_eq_left hz]
    · rw [ite_eq_right hz, ketZero_eq, ket_apply, ite_eq_right hz, zero_mul, mul_zero, mul_zero]
  · intro w _ hw; simp [Ne.symm hw]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem unitaryEquiv_phaseReflection_of_postSelect_zero {m : ℕ} (φ : ℝ) {r : Qubits (1 + m)}
    (hr : postSelectZero 1 m r = 0) :
    unitaryEquiv (phaseReflection 1 m φ) r =
      Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) • r := by
  have hsupp := (postSelectZero_eq_zero_iff_support_true r).mp hr
  ext z
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, phaseReflection_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single z]
  · simp only [↓reduceIte]
    by_cases hz : (splitBits z).1 = zeroBits 1
    · rw [hsupp z hz, mul_zero, mul_zero]
    · rw [ite_eq_right hz]
  · intro w _ hw; simp [Ne.symm hw]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact invariant-subspace action of `alternatingPhaseSeq U Φ` for any self-inverse
`(1, 1, 0)` post-selected block-encoding `U` of `diag(d_k)` (`d_k ∈ ℝ`):
no square-root normalization or `|d_k| = 1` case split is needed in the basis `{|e₀⟩, |r⟩}`
with `|r⟩ = U |e₀⟩ - d_k |e₀⟩`. -/
theorem unitaryEquiv_alternatingPhaseSeq_diag {a n : ℕ} {U : Gate (1 + (a + n))}
    (hU_inv : U⁻¹ = U) {d : (Fin n → Bool) → ℝ}
    (hU_be : IsPostSelectedBlockEncoding 1 a n 1 0 (Matrix.diagonal fun k ↦ (d k : ℂ)) U)
    {q : ℕ} (Φ : Fin q → ℝ) (k : Fin n → Bool) :
    let e₀ : Qubits (1 + (a + n)) := tensorState (ketZero 1) (tensorState (ketZero a) (ket k))
    let r : Qubits (1 + (a + n)) := unitaryEquiv U e₀ - (d k : ℂ) • e₀
    unitaryEquiv (alternatingPhaseSeq U Φ) e₀ =
      (qspA Φ).eval (d k : ℂ) • e₀ + (qspB Φ).eval (d k : ℂ) • r := by
  intro e₀ r
  obtain ⟨A_tilde, hact, hA_eq⟩ :=
    (isPostSelectedBlockEncoding_exact_iff 1 a n 1 (by norm_num) _ _).mp hU_be
  have hAt : A_tilde = Matrix.diagonal fun j ↦ (d j : ℂ) := by simpa using hA_eq.symm
  have hpost_Ue0 : postSelectZero 1 (a + n) (unitaryEquiv U e₀) =
      (d k : ℂ) • tensorState (ketZero a) (ket k) := by
    have h1 := hact (ket k)
    rw [hAt] at h1
    have hmul : toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun j ↦ (d j : ℂ)) (ket k) =
        (d k : ℂ) • ket k := by
      ext j
      change ((Matrix.diagonal fun i ↦ (d i : ℂ)) *ᵥ (ket k).ofLp) j = _
      simp only [Matrix.mulVec_diagonal, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
      by_cases hjk : j = k <;> simp [hjk]
    rw [hmul, tensorState_smul_right] at h1
    exact h1
  have hr_post : postSelectZero 1 (a + n) r = 0 := by
    dsimp only [r]
    rw [sub_eq_add_neg, postSelectZero_add, ← neg_one_smul ℂ, postSelectZero_smul,
      postSelectZero_smul, hpost_Ue0]
    dsimp only [e₀]
    rw [postSelectZero_ketZero_tensor]
    simp
  have hUe0 : unitaryEquiv U e₀ = (d k : ℂ) • e₀ + r := by
    dsimp only [r]; abel
  have hUr : unitaryEquiv U r = (1 - (d k : ℂ) ^ 2) • e₀ - (d k : ℂ) • r := by
    have hUU : unitaryEquiv U (unitaryEquiv U e₀) = e₀ := by
      have hU2 : U * U = 1 := by
        conv_lhs => arg 1; rw [← hU_inv]
        exact inv_mul_cancel U
      rw [← unitaryEquiv_mul, hU2, unitaryEquiv_one]
    dsimp only [r]
    rw [map_sub, map_smul, hUU]
    have hsub : e₀ - (d k : ℂ) • unitaryEquiv U e₀ =
        (1 - (d k : ℂ) ^ 2) • e₀ - (d k : ℂ) • (unitaryEquiv U e₀ - (d k : ℂ) • e₀) := by
      rw [smul_sub, smul_smul, sub_smul, one_smul, sq]
      abel
    exact hsub
  induction q with
  | zero =>
    rw [alternatingPhaseSeq_zero, unitaryEquiv_one, qspA_zero, qspB_zero, Polynomial.eval_one,
      Polynomial.eval_zero, one_smul, zero_smul, add_zero]
  | succ q ih =>
    rw [alternatingPhaseSeq_succ_of_selfInv hU_inv, unitaryEquiv_mul, unitaryEquiv_mul,
      ih (fun i ↦ Φ i.succ), map_add, map_smul, map_smul, hUe0, hUr]
    rw [map_add, map_smul, map_smul, map_add, map_smul, unitaryEquiv_phaseReflection_of_zero,
      unitaryEquiv_phaseReflection_of_postSelect_zero _ hr_post, map_sub, map_smul, map_smul,
      unitaryEquiv_phaseReflection_of_zero,
      unitaryEquiv_phaseReflection_of_postSelect_zero _ hr_post, qspA_succ, qspB_succ]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
    set A := (qspA (fun i ↦ Φ i.succ)).eval (d k : ℂ)
    set B := (qspB (fun i ↦ Φ i.succ)).eval (d k : ℂ)
    set eP := Complex.exp (Complex.I * (Φ 0 : ℂ))
    set eM := Complex.exp (Complex.I * ((-(Φ 0) : ℝ) : ℂ))
    ext z
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring

/-- Post-selected action of `alternatingPhaseSeq U Φ` on `|0⟩^1 |0⟩^a |k⟩^n`: yields exactly
`(qspA Φ)(d_k) |0⟩^a |k⟩^n`. -/
theorem postSelectZero_alternatingPhaseSeq_diag {a n : ℕ} {U : Gate (1 + (a + n))}
    (hU_inv : U⁻¹ = U) {d : (Fin n → Bool) → ℝ}
    (hU_be : IsPostSelectedBlockEncoding 1 a n 1 0 (Matrix.diagonal fun k ↦ (d k : ℂ)) U)
    {q : ℕ} (Φ : Fin q → ℝ) (k : Fin n → Bool) :
    postSelectZero 1 (a + n)
        (unitaryEquiv (alternatingPhaseSeq U Φ)
          (tensorState (ketZero 1) (tensorState (ketZero a) (ket k)))) =
      (qspA Φ).eval (d k : ℂ) • tensorState (ketZero a) (ket k) := by
  have hact := unitaryEquiv_alternatingPhaseSeq_diag hU_inv hU_be Φ k
  dsimp only at hact
  rw [hact, postSelectZero_add, postSelectZero_smul, postSelectZero_smul,
    postSelectZero_ketZero_tensor]
  obtain ⟨A_tilde, hUact, hA_eq⟩ :=
    (isPostSelectedBlockEncoding_exact_iff 1 a n 1 (by norm_num) _ _).mp hU_be
  have hAt : A_tilde = Matrix.diagonal fun j ↦ (d j : ℂ) := by simpa using hA_eq.symm
  have hr0 : postSelectZero 1 (a + n)
      (unitaryEquiv U (tensorState (ketZero 1) (tensorState (ketZero a) (ket k))) -
        (d k : ℂ) • tensorState (ketZero 1) (tensorState (ketZero a) (ket k))) = 0 := by
    rw [sub_eq_add_neg, postSelectZero_add, ← neg_one_smul ℂ, postSelectZero_smul,
      postSelectZero_smul, postSelectZero_ketZero_tensor, hUact (ket k), hAt]
    have hmul : toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun j ↦ (d j : ℂ)) (ket k) =
        (d k : ℂ) • ket k := by
      ext j
      change ((Matrix.diagonal fun i ↦ (d i : ℂ)) *ᵥ (ket k).ofLp) j = _
      simp only [Matrix.mulVec_diagonal, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
      by_cases hjk : j = k <;> simp [hjk]
    rw [hmul, tensorState_smul_right]; simp
  rw [hr0, smul_zero, add_zero]

/-! ### Part 3: Elementary Circuit Realization of Eq. (4) LCU and Lemma 1 / Theorem 7 -/

private def qspShift1Emb (m : ℕ) : Fin (1 + m) ↪ Fin (2 + m) where
  toFun i := ⟨i.1 + 1, by omega⟩
  inj' _ _ h := Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega)

@[simp]
private theorem qspShift1Emb_apply (m : ℕ) (i : Fin (1 + m)) :
    qspShift1Emb m i = ⟨i.1 + 1, by omega⟩ := rfl

private def qspCtrl0Emb (m : ℕ) : Fin 1 ↪ Fin (2 + m) where
  toFun _ := ⟨0, by omega⟩
  inj' i j _ := Subsingleton.elim i j

@[simp]
private theorem qspCtrl0Emb_apply (m : ℕ) (i : Fin 1) :
    qspCtrl0Emb m i = ⟨0, by omega⟩ := rfl

private theorem qspCtrl0Emb_ne_one (m : ℕ) (i : Fin 1) :
    qspCtrl0Emb m i ≠ ⟨1, by omega⟩ := by
  intro h; have hv := congrArg Fin.val h; simp at hv

/-- Eq. (4) LCU operator `(H_W ⊗ I)(|0⟩⟨0| ⊗ U_Φ + |1⟩⟨1| ⊗ U_{-Φ})(H_W ⊗ I)`
(`main.tex:407, 641`) on `1 + (1 + m)` qubits. -/
noncomputable def lcuPhaseSeqGate {m q : ℕ} (U : Gate (1 + m)) (Φ : Fin q → ℝ) :
    Gate (1 + (1 + m)) :=
  (placeOne Gate.hadamard ⟨0, by omega⟩).matrix *
    ctrlLGate (alternatingPhaseSeq U Φ) (alternatingPhaseSeq U (-Φ)) *
    (placeOne Gate.hadamard ⟨0, by omega⟩).matrix

/-- Wire-index cast `Fin (1 + (1 + m)) ≃ Fin (2 + m)` identifying the Eq. (4) LCU wire layout
with the `2 + m` circuit layout. -/
def qspFinCastEquiv (m : ℕ) : Fin (1 + (1 + m)) ≃ Fin (2 + m) :=
  finCongr (by omega)

/-- Core controlled alternating-phase circuit implementing
`|0⟩⟨0| ⊗ U_Φ + |1⟩⟨1| ⊗ U_{-Φ}` on `2 + m` qubits with ZERO controlled calls to `C_U`
(only `q` uncontrolled calls to `C_U` and `q` 1-control `R_z` multiplexers). -/
noncomputable def qsvtRealPolyBody {m : ℕ} (C_U : Circuit (1 + m)) :
    ∀ {q : ℕ}, (Fin q → ℝ) → Circuit (2 + m)
  | 0, _ => []
  | _ + 1, Φ =>
      qsvtRealPolyBody C_U (fun i ↦ Φ i.succ) ++
        Circuit.mapWires (qspShift1Emb m) C_U ++
        multiplexedRzCircuit (qspCtrl0Emb m) ⟨1, by omega⟩ (qspCtrl0Emb_ne_one m)
          (fun b ↦ if b 0 then 2 * Φ 0 else -(2 * Φ 0))

/-- Explicit elementary circuit implementing the Eq. (4) real-polynomial QSVT oracle
`(H_W ⊗ I)(|0⟩⟨0| ⊗ U_Φ + |1⟩⟨1| ⊗ U_{-Φ})(H_W ⊗ I)` on `2 + m` qubits. -/
noncomputable def qsvtRealPolyCircuit {m q : ℕ} (C_U : Circuit (1 + m)) (Φ : Fin q → ℝ) :
    Circuit (2 + m) :=
  [placeOne Gate.hadamard ⟨0, by omega⟩] ++
    qsvtRealPolyBody C_U Φ ++
    [placeOne Gate.hadamard ⟨0, by omega⟩]

theorem isOver_elementary_qsvtRealPolyBody {m q : ℕ} {C_U : Circuit (1 + m)}
    (hC : C_U.IsOver elementaryGateSet) (Φ : Fin q → ℝ) :
    (qsvtRealPolyBody C_U Φ).IsOver elementaryGateSet := by
  induction q with
  | zero => intro g hg; cases hg
  | succ q ih =>
    unfold qsvtRealPolyBody
    exact isOver_append (isOver_append (ih _) (isOver_mapWires _ hC))
      (isOver_elementary_multiplexedRz _ _ _ _)

theorem isOver_elementary_qsvtRealPolyCircuit {m q : ℕ} {C_U : Circuit (1 + m)}
    (hC : C_U.IsOver elementaryGateSet) (Φ : Fin q → ℝ) :
    (qsvtRealPolyCircuit C_U Φ).IsOver elementaryGateSet :=
  isOver_append (isOver_append (fun g hg ↦ by
      simp only [List.mem_singleton] at hg; subst hg; exact placeOne_mem_elementary _ _)
    (isOver_elementary_qsvtRealPolyBody hC Φ))
    (fun g hg ↦ by
      simp only [List.mem_singleton] at hg; subst hg; exact placeOne_mem_elementary _ _)

theorem oneQubitCount_qsvtRealPolyBody {m q : ℕ} (C_U : Circuit (1 + m)) (Φ : Fin q → ℝ) :
    oneQubitCount (qsvtRealPolyBody C_U Φ) = q * (oneQubitCount C_U + 2) := by
  induction q with
  | zero => simp [qsvtRealPolyBody]
  | succ q ih =>
    unfold qsvtRealPolyBody
    rw [oneQubitCount_append, oneQubitCount_append, ih, oneQubitCount_mapWires,
      oneQubitCount_multiplexedRz]
    ring

theorem cnotCount_qsvtRealPolyBody {m q : ℕ} (C_U : Circuit (1 + m)) (Φ : Fin q → ℝ) :
    cnotCount (qsvtRealPolyBody C_U Φ) = q * (cnotCount C_U + 2) := by
  induction q with
  | zero => simp [qsvtRealPolyBody]
  | succ q ih =>
    unfold qsvtRealPolyBody
    rw [cnotCount_append, cnotCount_append, ih, cnotCount_mapWires, cnotCount_multiplexedRz]
    ring

theorem oneQubitCount_qsvtRealPolyCircuit {m q : ℕ} (C_U : Circuit (1 + m)) (Φ : Fin q → ℝ) :
    oneQubitCount (qsvtRealPolyCircuit C_U Φ) = q * (oneQubitCount C_U + 2) + 2 := by
  unfold qsvtRealPolyCircuit
  rw [oneQubitCount_append, oneQubitCount_append, oneQubitCount_qsvtRealPolyBody,
    oneQubitCount_placeOne]
  omega

theorem cnotCount_qsvtRealPolyCircuit {m q : ℕ} (C_U : Circuit (1 + m)) (Φ : Fin q → ℝ) :
    cnotCount (qsvtRealPolyCircuit C_U Φ) = q * (cnotCount C_U + 2) := by
  unfold qsvtRealPolyCircuit
  rw [cnotCount_append, cnotCount_append, cnotCount_qsvtRealPolyBody, cnotCount_placeOne]
  omega

private theorem mapWires_qspShift1_matrix_eq {m : ℕ} (C : Circuit (1 + m)) :
    (Circuit.mapWires (qspShift1Emb m) C).matrix =
      place (qspShift1Emb m) C.matrix := by
  induction C with
  | nil =>
    simp [Circuit.mapWires, Circuit.matrix, map_one]
  | cons g rest ih =>
    rw [Circuit.mapWires_cons, Circuit.matrix_cons, Circuit.matrix_cons, ih, map_mul]
    congr 1
    apply Subtype.ext
    ext y x
    simp only [PlacedGate.mapWires, PlacedGate.matrix_apply, place_apply]
    by_cases h0 : y ⟨0, by omega⟩ = x ⟨0, by omega⟩
    · have houter :
          ∀ j : Fin (2 + m), (¬∃ i : Fin (1 + m), qspShift1Emb m i = j) → y j = x j := by
        intro j hj
        by_cases hj0 : j = ⟨0, by omega⟩
        · rw [hj0]; exact h0
        · exfalso; apply hj
          have hne0 : j.1 ≠ 0 := fun hz ↦ hj0 (Fin.ext hz)
          exact ⟨⟨j.1 - 1, by have := j.2; omega⟩, Fin.ext (by simp; omega)⟩
      have hiff :
          (∀ j : Fin (2 + m),
            (¬∃ i : Fin g.arity, (g.wires.trans (qspShift1Emb m)) i = j) → y j = x j) ↔
          (∀ j : Fin (1 + m), (¬∃ i : Fin g.arity, g.wires i = j) →
            (y ∘ qspShift1Emb m) j = (x ∘ qspShift1Emb m) j) := by
        constructor
        · intro hall j hj
          exact hall (qspShift1Emb m j) fun ⟨i, hi⟩ ↦ hj ⟨i, (qspShift1Emb m).injective hi⟩
        · intro hall j hj
          by_cases hj0 : j = ⟨0, by omega⟩
          · rw [hj0]; exact h0
          · have hne0 : j.1 ≠ 0 := fun hz ↦ hj0 (Fin.ext hz)
            have hj_eq : j = qspShift1Emb m ⟨j.1 - 1, by have := j.2; omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hj_eq]
            exact hall ⟨j.1 - 1, by have := j.2; omega⟩ fun ⟨i, hi⟩ ↦
              hj ⟨i, by simp only [Function.Embedding.trans_apply]; rw [hj_eq, hi]⟩
      rw [ite_eq_left houter, if_congr hiff rfl rfl]
      rfl
    · have h1 : ¬∀ j : Fin (2 + m),
          (¬∃ i : Fin g.arity, (g.wires.trans (qspShift1Emb m)) i = j) → y j = x j := by
        intro hall; apply h0
        refine hall ⟨0, by omega⟩ fun ⟨i, hi⟩ ↦ ?_
        have hv := congrArg Fin.val hi; simp at hv
      have h2 : ¬∀ j : Fin (2 + m),
          (¬∃ i : Fin (1 + m), qspShift1Emb m i = j) → y j = x j := by
        intro hall; apply h0
        refine hall ⟨0, by omega⟩ fun ⟨i, hi⟩ ↦ ?_
        have hv := congrArg Fin.val hi; simp at hv
      rw [ite_eq_right h1, ite_eq_right h2]

private def qspSplitEquiv (m : ℕ) :
    (Fin 1 → Bool) × (Fin (1 + m) → Bool) ≃ (Fin (2 + m) → Bool) where
  toFun p i := if h : i.1 = 0 then p.1 0 else p.2 ⟨i.1 - 1, by have := i.2; omega⟩
  invFun z := (fun _ ↦ z ⟨0, by omega⟩, fun i ↦ z ⟨i.1 + 1, by omega⟩)
  left_inv := fun ⟨_, _⟩ ↦ by
    ext i
    · rw [Fin.eq_zero i]; rfl
    · dsimp only
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
  right_inv z := by
    funext i
    by_cases h0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi]; rfl
    · dsimp only; rw [dite_eq_right h0]
      congr 1; exact Fin.ext (by dsimp only; omega)

private noncomputable def qspLiftState {m : ℕ} (b₀ : Bool) (φ : Qubits (1 + m)) :
    Qubits (2 + m) :=
  WithLp.toLp 2 fun z ↦ if z ⟨0, by omega⟩ = b₀ then φ.ofLp (z ∘ qspShift1Emb m) else 0

private theorem qspLiftState_smul {m : ℕ} (b₀ : Bool) (c : ℂ) (φ : Qubits (1 + m)) :
    qspLiftState b₀ (c • φ) = c • qspLiftState b₀ φ := by
  ext z; dsimp only [qspLiftState]; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem qspLiftState_sum {m : ℕ} {ι : Type*} (b₀ : Bool) (s : Finset ι)
    (f : ι → Qubits (1 + m)) :
    qspLiftState b₀ (∑ i ∈ s, f i) = ∑ i ∈ s, qspLiftState b₀ (f i) := by
  ext z; dsimp only [qspLiftState]
  simp only [WithLp.ofLp_sum, Finset.sum_apply]; split_ifs <;> simp

private theorem qspLiftState_ket {m : ℕ} (b₀ : Bool) (x : Fin (1 + m) → Bool) :
    qspLiftState b₀ (ket x) = ket (qspSplitEquiv m (fun _ ↦ b₀, x)) := by
  ext z; dsimp only [qspLiftState]; rw [ket_apply, ket_apply]
  by_cases hz0 : z ⟨0, by omega⟩ = b₀
  · rw [ite_eq_left hz0]
    refine if_congr ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩ rfl rfl
    · by_cases hi0 : i.1 = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi]
        simpa [qspSplitEquiv] using hz0
      · have hi' : qspShift1Emb m ⟨i.1 - 1, by have := i.2; omega⟩ = i :=
          Fin.ext (by simp; omega)
        simp only [qspSplitEquiv, Equiv.coe_fn_mk, hi0, ↓reduceDIte]
        rw [← hi']; exact congrFun h ⟨i.1 - 1, by have := i.2; omega⟩
    · have hi := congrFun h (qspShift1Emb m i)
      simp only [qspSplitEquiv, Equiv.coe_fn_mk, qspShift1Emb_apply, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] at hi
      exact hi
  · rw [ite_eq_right hz0, ite_eq_right]
    intro h; apply hz0; simpa [qspSplitEquiv] using congrFun h ⟨0, by omega⟩

private theorem eval_qsvtRealPolyBody_tensor {m q : ℕ} {C_U : Circuit (1 + m)}
    (hU_inv : C_U.matrix⁻¹ = C_U.matrix) (Φ : Fin q → ℝ) (b : Bool) (ψ : Qubits (1 + m)) :
    Circuit.eval (qsvtRealPolyBody C_U Φ) (qspLiftState b ψ) =
      qspLiftState b (unitaryEquiv (alternatingPhaseSeq C_U.matrix (if b then -Φ else Φ)) ψ) := by
  have heval_shift (b₀ : Bool) (φ : Qubits (1 + m)) :
      Circuit.eval (Circuit.mapWires (qspShift1Emb m) C_U) (qspLiftState b₀ φ) =
        qspLiftState b₀ (unitaryEquiv C_U.matrix φ) := by
    rw [Circuit.eval, mapWires_qspShift1_matrix_eq]
    ext z
    simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, place_apply, qspLiftState]
    rw [← (qspSplitEquiv m).sum_comp, Fintype.sum_prod_type]
    have houter : ∀ a : Fin 1 → Bool, ∀ x : Fin (1 + m) → Bool,
        (∀ j : Fin (2 + m), (¬∃ i : Fin (1 + m), qspShift1Emb m i = j) →
          z j = qspSplitEquiv m (a, x) j) ↔ z ⟨0, by omega⟩ = a 0 := by
      intro a x
      constructor
      · intro h
        have h0 := h ⟨0, by omega⟩ fun ⟨i, hi⟩ ↦ by
          have hv := congrArg Fin.val hi; simp at hv
        simpa [qspSplitEquiv] using h0
      · intro h j hj
        have hj0 : j = ⟨0, by omega⟩ := by
          by_contra hne; apply hj
          have hne0 : j.1 ≠ 0 := fun hz ↦ hne (Fin.ext hz)
          exact ⟨⟨j.1 - 1, by have := j.2; omega⟩, Fin.ext (by simp; omega)⟩
        rw [hj0]; simpa [qspSplitEquiv] using h
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ b₀)]
    · by_cases hz0 : z ⟨0, by omega⟩ = b₀
      · rw [ite_eq_left hz0]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have h1 : qspSplitEquiv m (fun _ ↦ b₀, x) ⟨0, by omega⟩ = b₀ := by simp [qspSplitEquiv]
        have h2 : qspSplitEquiv m (fun _ ↦ b₀, x) ∘ qspShift1Emb m = x := by
          funext i
          simp only [Function.comp_apply, qspSplitEquiv, Equiv.coe_fn_mk, qspShift1Emb_apply,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
        rw [ite_eq_left ((houter _ _).mpr hz0), h1, ite_eq_left rfl, h2]
      · rw [ite_eq_right hz0]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [ite_eq_right (fun h ↦ hz0 ((houter _ _).mp h)), zero_mul]
    · intro a _ ha
      have ha0 : a 0 ≠ b₀ := fun h ↦ ha (funext fun i ↦ by rw [Fin.eq_zero i, h])
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have h1 : qspSplitEquiv m (a, x) ⟨0, by omega⟩ = a 0 := by simp [qspSplitEquiv]
      rw [h1, ite_eq_right ha0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have heval_mrz (b₀ : Bool) (φ0 : ℝ) (φ : Qubits (1 + m)) :
      Circuit.eval (multiplexedRzCircuit (qspCtrl0Emb m) ⟨1, by omega⟩ (qspCtrl0Emb_ne_one m)
        (fun u ↦ if u 0 then 2 * φ0 else -(2 * φ0))) (qspLiftState b₀ φ) =
      qspLiftState b₀ (unitaryEquiv (phaseReflection 1 m (if b₀ then -φ0 else φ0)) φ) := by
    rw [← sum_smul_ket φ, qspLiftState_sum, map_sum, map_sum, qspLiftState_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [qspLiftState_smul, map_smul, map_smul, qspLiftState_smul, qspLiftState_ket,
      eval_multiplexedRz_ket]
    have hcomp : qspSplitEquiv m (fun _ ↦ b₀, x) ∘ qspCtrl0Emb m = fun _ ↦ b₀ := by
      funext i; simp [qspSplitEquiv]
    rw [hcomp]
    have hangle : (if b₀ then 2 * φ0 else -(2 * φ0)) = -2 * (if b₀ then -φ0 else φ0) := by
      cases b₀ <;> simp
    rw [hangle, eval_placeRotZ_ket, ← matrix_placeOne_rotZ_eq_phaseReflection,
      ← PlacedGate.eval, eval_placeRotZ_ket, qspLiftState_smul, qspLiftState_ket]
    have hbit : qspSplitEquiv m (fun _ ↦ b₀, x) ⟨1, by omega⟩ = x ⟨0, by omega⟩ := by
      simp [qspSplitEquiv]
    rw [hbit]
  induction q generalizing ψ with
  | zero =>
    simp [qsvtRealPolyBody, alternatingPhaseSeq_zero, unitaryEquiv_one]
  | succ q ih =>
    unfold qsvtRealPolyBody
    rw [Circuit.eval_append, Circuit.eval_append, ih (fun i ↦ Φ i.succ) ψ, heval_shift,
      heval_mrz, alternatingPhaseSeq_succ_of_selfInv hU_inv, unitaryEquiv_mul, unitaryEquiv_mul]
    have h0 : (if b then -Φ else Φ) 0 = if b then -(Φ 0) else Φ 0 := by cases b <;> rfl
    have htail : (fun i : Fin q ↦ (if b then -Φ else Φ) i.succ) =
        if b then -(fun i : Fin q ↦ Φ i.succ) else (fun i : Fin q ↦ Φ i.succ) := by
      cases b <;> rfl
    rw [h0, htail]

/-- Exact Eq. (4) LCU matrix identity: `qsvtRealPolyCircuit C_U Φ` equals
`(H_W ⊗ I)(|0⟩⟨0| ⊗ U_Φ + |1⟩⟨1| ⊗ U_{-Φ})(H_W ⊗ I)` up to the definitional wire-arity
cast `1 + (1 + m) = 2 + m`. -/
theorem matrix_qsvtRealPolyCircuit_eq_lcu {m q : ℕ} {C_U : Circuit (1 + m)}
    (hU_inv : C_U.matrix⁻¹ = C_U.matrix) (Φ : Fin q → ℝ) :
    ∀ y x : Fin (1 + (1 + m)) → Bool,
      ((qsvtRealPolyCircuit C_U Φ).matrix : Matrix _ _ ℂ)
        (y ∘ (qspFinCastEquiv m).symm) (x ∘ (qspFinCastEquiv m).symm) =
      (lcuPhaseSeqGate C_U.matrix Φ : Matrix _ _ ℂ) y x := by
  intro y x
  set e := qspFinCastEquiv m
  set s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hL : ((qsvtRealPolyCircuit C_U Φ).matrix : Matrix _ _ ℂ) (y ∘ e.symm) (x ∘ e.symm) =
      (Circuit.eval (qsvtRealPolyCircuit C_U Φ) (ket (x ∘ e.symm))).ofLp (y ∘ e.symm) :=
    (unitaryEquiv_ket_apply (qsvtRealPolyCircuit C_U Φ).matrix (x ∘ e.symm) (y ∘ e.symm)).symm
  have hR : (lcuPhaseSeqGate C_U.matrix Φ : Matrix _ _ ℂ) y x =
      (unitaryEquiv (lcuPhaseSeqGate C_U.matrix Φ) (ket x)).ofLp y :=
    (unitaryEquiv_ket_apply (lcuPhaseSeqGate C_U.matrix Φ) x y).symm
  rw [hL, hR]
  unfold qsvtRealPolyCircuit
  rw [Circuit.eval_append, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
    Circuit.eval_cons, Circuit.eval_nil, eval_placeHadamard_ket, map_add, map_smul, map_smul]
  have hupd_eq (b : Bool) :
      ket (Function.update (x ∘ e.symm) ⟨0, by omega⟩ b) =
        qspLiftState b (ket (splitBits x).2) := by
    rw [qspLiftState_ket]; congr 1; funext i
    by_cases h0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi]; simp [qspSplitEquiv]
    · have hi : i ≠ ⟨0, by omega⟩ := fun h ↦ h0 (congrArg Fin.val h)
      rw [Function.update_of_ne hi]; simp only [qspSplitEquiv, Equiv.coe_fn_mk, h0, ↓reduceDIte]
      simp only [Function.comp_apply, splitBits_snd, e, qspFinCastEquiv]
      congr 1; exact Fin.ext (by simp; omega)
  rw [hupd_eq false, hupd_eq true, eval_qsvtRealPolyBody_tensor hU_inv Φ false,
    eval_qsvtRealPolyBody_tensor hU_inv Φ true]
  unfold lcuPhaseSeqGate
  have hH_eval (φ : Qubits (1 + (1 + m))) :
      unitaryEquiv (placeOne Gate.hadamard (⟨0, by omega⟩ : Fin (1 + (1 + m)))).matrix φ =
        (placeOne Gate.hadamard ⟨0, by omega⟩).eval φ := rfl
  have hket_split (b : Bool) :
      ket (Function.update x ⟨0, by omega⟩ b) =
        tensorState (ket (fun _ : Fin 1 ↦ b)) (ket (splitBits x).2) := by
    rw [tensorState_ket]; congr 1; funext i
    refine Fin.addCases (fun i0 ↦ ?_) (fun j ↦ ?_) i
    · have hcast0 : Fin.castAdd (1 + m) (0 : Fin 1) = ⟨0, by omega⟩ := rfl
      rw [Fin.eq_zero i0, joinBits_castAdd, hcast0]; simp
    · have hne : Fin.natAdd 1 j ≠ ⟨0, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      rw [Function.update_of_ne hne]; simp
  conv_rhs =>
    rw [unitaryEquiv_mul, unitaryEquiv_mul, hH_eval, hH_eval, eval_placeHadamard_ket,
      hket_split false, hket_split true, map_add, map_smul, map_smul,
      eval_ctrlLGate_tensor, eval_ctrlLGate_tensor]
  have hH_apply {N : ℕ} (hN : 0 < N) (φ : Qubits N) (z : Fin N → Bool) :
      ((placeOne Gate.hadamard ⟨0, hN⟩).eval φ).ofLp z =
        s2 * (φ.ofLp (Function.update z ⟨0, hN⟩ false) +
          (if z ⟨0, hN⟩ then -1 else 1) * φ.ofLp (Function.update z ⟨0, hN⟩ true)) := by
    rw [← sum_smul_ket φ, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    have hterm (w : Fin N → Bool) :
        ((placeOne Gate.hadamard ⟨0, hN⟩).eval (φ.ofLp w • ket w)).ofLp z =
          φ.ofLp w * (s2 * (if z = Function.update w ⟨0, hN⟩ false then 1 else 0) +
            (if w ⟨0, hN⟩ then -s2 else s2) *
              (if z = Function.update w ⟨0, hN⟩ true then 1 else 0)) := by
      rw [map_smul, eval_placeHadamard_ket]
      simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        ket_apply, s2]
      cases w ⟨0, hN⟩ <;> simp
    simp_rw [hterm]
    set z0 := Function.update z ⟨0, hN⟩ false
    set z1 := Function.update z ⟨0, hN⟩ true
    have hne : z0 ≠ z1 := fun h ↦ by have := congrFun h ⟨0, hN⟩; simp [z0, z1] at this
    have heq_u (a b : Bool) :
        (z = Function.update (Function.update z ⟨0, hN⟩ a) ⟨0, hN⟩ b) ↔ z ⟨0, hN⟩ = b := by
      rw [Function.update_idem]
      exact ⟨fun h ↦ by simpa using congrFun h ⟨0, hN⟩,
        fun h ↦ (Function.update_eq_self_iff.mpr h.symm).symm⟩
    rw [Finset.sum_eq_add z0 z1 hne]
    · dsimp only [z0, z1]
      rw [if_congr (heq_u false false) rfl rfl, if_congr (heq_u false true) rfl rfl,
        if_congr (heq_u true false) rfl rfl, if_congr (heq_u true true) rfl rfl]
      simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte]
      cases z ⟨0, hN⟩ <;> simp <;> ring
    · rintro w _ ⟨hw0, hw1⟩
      have hnot (b : Bool) : z ≠ Function.update w ⟨0, hN⟩ b := fun h ↦ by
        cases hwb : w ⟨0, hN⟩
        · apply hw0; funext i; by_cases hi : i = ⟨0, hN⟩
          · subst hi; simp [z0, hwb]
          · have := congrFun h i; simpa [z0, Function.update_of_ne hi] using this.symm
        · apply hw1; funext i; by_cases hi : i = ⟨0, hN⟩
          · subst hi; simp [z1, hwb]
          · have := congrFun h i; simpa [z1, Function.update_of_ne hi] using this.symm
      rw [ite_eq_right (hnot false), ite_eq_right (hnot true)]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hH_apply (by omega), hH_apply (by omega)]
  have h12 (b : Bool) : (Function.update (y ∘ e.symm) ⟨0, by omega⟩ b) ∘ qspShift1Emb m =
      (splitBits (Function.update y ⟨0, by omega⟩ b)).2 := by
    funext i
    have hne1 : qspShift1Emb m i ≠ ⟨0, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv
    have hne2 : Fin.natAdd 1 i ≠ ⟨0, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv
    simp only [Function.comp_apply, Function.update_of_ne hne1, splitBits_snd,
      Function.update_of_ne hne2]
    congr 1; exact Fin.ext (by simp [e, qspFinCastEquiv]; omega)
  have h0y : (y ∘ e.symm) ⟨0, by omega⟩ = y ⟨0, by omega⟩ := rfl
  have h0x : (x ∘ e.symm) ⟨0, by omega⟩ = x ⟨0, by omega⟩ := rfl
  have hsb (b : Bool) : (splitBits (Function.update y ⟨0, by omega⟩ b)).1 = fun _ : Fin 1 ↦ b := by
    funext i
    have hcast0 : Fin.castAdd (1 + m) (0 : Fin 1) = ⟨0, by omega⟩ := rfl
    rw [Fin.eq_zero i]; rw [splitBits_fst]; rw [hcast0]; simp
  simp only [qspLiftState, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, tensorState_apply, ket_apply, Function.update_self, h12, h0y, h0x, hsb,
    Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, one_mul]
  have hneq1 : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) :=
    fun h ↦ Bool.false_ne_true (congrFun h 0)
  have hneq2 : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := hneq1.symm
  simp only [hneq1, hneq2, ↓reduceIte, zero_mul]

/-- Post-selected block-encoding theorem for `qsvtRealPolyCircuit`:
given a self-inverse `(1, 1, 0)` block-encoding `C_U` of `diag(d_k)` (`d_k ∈ ℝ`) and phases
`Φ : Fin q → ℝ`, `qsvtRealPolyCircuit C_U Φ` is an exact `(1, 2, 0)` post-selected block-encoding
of `diag(((qspA Φ)(d_k) + (qspA (-Φ))(d_k)) / 2)`. -/
theorem isPostSelectedBlockEncoding_qsvtRealPolyCircuit {a n q : ℕ}
    {C_U : Circuit (1 + (a + n))} (hU_inv : C_U.matrix⁻¹ = C_U.matrix)
    {d : (Fin n → Bool) → ℝ}
    (hU_be : IsPostSelectedBlockEncoding 1 a n 1 0 (Matrix.diagonal fun k ↦ (d k : ℂ)) C_U.matrix)
    (Φ : Fin q → ℝ) :
    IsPostSelectedBlockEncoding 2 a n 1 0
      (Matrix.diagonal fun k ↦ ((qspA Φ).eval (d k : ℂ) + (qspA (-Φ)).eval (d k : ℂ)) / 2)
      (qsvtRealPolyCircuit C_U Φ).matrix := by
  rw [isPostSelectedBlockEncoding_exact_iff 2 a n 1 (by norm_num)]
  refine ⟨Matrix.diagonal fun k ↦ ((qspA Φ).eval (d k : ℂ) + (qspA (-Φ)).eval (d k : ℂ)) / 2,
    fun ψ ↦ ?_, by simp⟩
  have hket (k : Fin n → Bool) :
      postSelectZero 2 (a + n)
        (Circuit.eval (qsvtRealPolyCircuit C_U Φ)
          (tensorState (ketZero 2) (tensorState (ketZero a) (ket k)))) =
      (((qspA Φ).eval (d k : ℂ) + (qspA (-Φ)).eval (d k : ℂ)) / 2) •
        tensorState (ketZero a) (ket k) := by
    set e₀ : Qubits (1 + (a + n)) := tensorState (ketZero 1) (tensorState (ketZero a) (ket k))
    have hinit : tensorState (ketZero 2) (tensorState (ketZero a) (ket k)) =
        qspLiftState false e₀ := by
      ext z
      simp only [qspLiftState, e₀, tensorState_apply, ketZero_eq, ket_apply]
      have htail : (splitBits z).2 = (splitBits (z ∘ qspShift1Emb (a + n))).2 := by
        funext i; simp only [splitBits_snd, Function.comp_apply]
        congr 1; exact Fin.ext (by simp; omega)
      rw [htail]
      have h0_eq : Fin.castAdd (a + n) (⟨0, by omega⟩ : Fin 2) = ⟨0, by omega⟩ := Fin.ext rfl
      have h1_eq : Fin.castAdd (a + n) (⟨1, by omega⟩ : Fin 2) =
          qspShift1Emb (a + n) (Fin.castAdd (a + n) 0) := Fin.ext rfl
      by_cases hz0 : z ⟨0, by omega⟩ = false
      · rw [ite_eq_left hz0]
        have hiff : ((splitBits z).1 = zeroBits 2) ↔
            (splitBits (z ∘ qspShift1Emb (a + n))).1 = zeroBits 1 := by
          constructor
          · intro h2; funext i; rw [Fin.eq_zero i]
            have := congrFun h2 ⟨1, by omega⟩
            simp only [splitBits_fst, zeroBits_apply, Function.comp_apply,
              h1_eq] at this ⊢; exact this
          · intro h1; funext i; fin_cases i
            · simp only [splitBits_fst, zeroBits_apply, h0_eq]; exact hz0
            · have := congrFun h1 0
              simp only [splitBits_fst, zeroBits_apply, Function.comp_apply,
                h1_eq] at this ⊢; exact this
        rw [if_congr hiff rfl rfl]
      · rw [ite_eq_right hz0]
        have hne : (splitBits z).1 ≠ zeroBits 2 := fun h2 ↦ hz0 (by
          have := congrFun h2 ⟨0, by omega⟩
          simp only [splitBits_fst, zeroBits_apply, h0_eq] at this; exact this)
        rw [ite_eq_right hne, zero_mul]
    have hH_lift (b₀ : Bool) (φ : Qubits (1 + (a + n))) :
        (placeOne Gate.hadamard ⟨0, by omega⟩).eval (qspLiftState b₀ φ) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • qspLiftState false φ +
            (if b₀ then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
              qspLiftState true φ := by
      rw [← sum_smul_ket φ, qspLiftState_sum, map_sum, qspLiftState_sum, qspLiftState_sum,
        Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [qspLiftState_smul, qspLiftState_smul, qspLiftState_smul, map_smul, qspLiftState_ket,
        eval_placeHadamard_ket, qspLiftState_ket, qspLiftState_ket]
      have h0 : qspSplitEquiv (a + n) (fun _ ↦ b₀, u) ⟨0, by omega⟩ = b₀ := by simp [qspSplitEquiv]
      have hupd (b : Bool) :
          Function.update (qspSplitEquiv (a + n) (fun _ ↦ b₀, u)) ⟨0, by omega⟩ b =
            qspSplitEquiv (a + n) (fun _ ↦ b, u) := by
        funext i
        by_cases h0' : i.1 = 0
        · have hi : i = ⟨0, by omega⟩ := Fin.ext h0'; rw [hi]; simp [qspSplitEquiv]
        · have hi : i ≠ ⟨0, by omega⟩ := fun h ↦ h0' (congrArg Fin.val h)
          rw [Function.update_of_ne hi]
          simp only [qspSplitEquiv, Equiv.coe_fn_mk, h0', ↓reduceDIte]
      rw [h0, hupd false, hupd true]
      ext z
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, ket_apply]
      cases b₀ <;>
        simp only [Bool.false_eq_true, ↓reduceIte, mul_ite, mul_zero] <;> split_ifs <;> ring
    unfold qsvtRealPolyCircuit
    rw [hinit, Circuit.eval_append, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
      Circuit.eval_cons, Circuit.eval_nil, hH_lift false e₀]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [map_add, map_smul, map_smul, eval_qsvtRealPolyBody_tensor hU_inv Φ false e₀,
      eval_qsvtRealPolyBody_tensor hU_inv Φ true e₀]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [map_add, map_smul, map_smul, hH_lift false, hH_lift true]
    have hps_lift (b₀ : Bool) (φ : Qubits (1 + (a + n))) :
        postSelectZero 2 (a + n) (qspLiftState b₀ φ) =
          if b₀ then 0 else postSelectZero 1 (a + n) φ := by
      ext w
      simp only [postSelectZero_apply, qspLiftState]
      have h0 : joinBits (zeroBits 2) w ⟨0, by omega⟩ = false := by
        have : (⟨0, by omega⟩ : Fin (2 + (a + n))) = Fin.castAdd (a + n) 0 := rfl
        rw [this, joinBits_castAdd]; rfl
      cases b₀
      · simp only [Bool.false_eq_true, ↓reduceIte, h0, postSelectZero_apply]
        refine congrArg φ.ofLp (funext fun i ↦ ?_)
        refine Fin.addCases (fun i0 ↦ ?_) (fun j ↦ ?_) i
        · rw [Fin.eq_zero i0]
          have h1 : qspShift1Emb (a + n) (Fin.castAdd (a + n) 0) = Fin.castAdd (a + n) 1 :=
            Fin.ext (by simp)
          rw [Function.comp_apply, h1, joinBits_castAdd, joinBits_castAdd]; rfl
        · have h1 : qspShift1Emb (a + n) (Fin.natAdd 1 j) = Fin.natAdd 2 j :=
            Fin.ext (by simp; omega)
          rw [Function.comp_apply, h1, joinBits_natAdd, joinBits_natAdd]
      · simp only [↓reduceIte, h0, Bool.false_eq_true, WithLp.ofLp_zero, Pi.zero_apply]
    rw [postSelectZero_add, postSelectZero_smul, postSelectZero_smul, postSelectZero_add,
      postSelectZero_add, postSelectZero_smul, postSelectZero_smul, postSelectZero_smul,
      postSelectZero_smul, hps_lift false, hps_lift true, hps_lift false, hps_lift true]
    simp only [Bool.false_eq_true, ↓reduceIte, smul_zero, add_zero]
    rw [postSelectZero_alternatingPhaseSeq_diag hU_inv hU_be Φ k,
      postSelectZero_alternatingPhaseSeq_diag hU_inv hU_be (-Φ) k]
    have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
    ext w
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_eq_mul_inv]
    linear_combination
      ((qspA Φ).eval (d k : ℂ) + (qspA (-Φ)).eval (d k : ℂ)) *
        (tensorState (ketZero a) (ket k)).ofLp w * hsq2
  -- Extend from basis states `ket k` to arbitrary `ψ : Qubits n` by linearity.
  have hps_sum : ∀ f : (Fin n → Bool) → Qubits (2 + (a + n)),
      postSelectZero 2 (a + n) (∑ k, f k) = ∑ k, postSelectZero 2 (a + n) (f k) := by
    intro f; ext w; simp [postSelectZero_apply, WithLp.ofLp_sum]
  have hket' (k : Fin n → Bool) :
      postSelectZero 2 (a + n)
        (unitaryEquiv (qsvtRealPolyCircuit C_U Φ).matrix
          (tensorState (ketZero 2) (tensorState (ketZero a) (ket k)))) =
      (((qspA Φ).eval (d k : ℂ) + (qspA (-Φ)).eval (d k : ℂ)) / 2) •
        tensorState (ketZero a) (ket k) := hket k
  conv_lhs => rw [← sum_smul_ket ψ]
  rw [tensorState_sum_right, tensorState_sum_right, map_sum, hps_sum]
  ext w
  simp only [tensorState_smul_right, map_smul, postSelectZero_smul, hket',
    smul_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    tensorState_apply, ket_apply]
  change (∑ k : Fin n → Bool,
      ψ.ofLp k * (((qspA Φ).eval (d k : ℂ) + (qspA (-Φ)).eval (d k : ℂ)) / 2) *
        ((ketZero a).ofLp (splitBits w).1 * if (splitBits w).2 = k then 1 else 0)) =
    (ketZero a).ofLp (splitBits w).1 *
      ((Matrix.diagonal fun k ↦ ((qspA Φ).eval (d k : ℂ) + (qspA (-Φ)).eval (d k : ℂ)) / 2) *ᵥ
        ψ.ofLp) (splitBits w).2
  rw [Finset.sum_eq_single (splitBits w).2]
  · simp only [↓reduceIte, mul_one, Matrix.mulVec_diagonal]; ring
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem qsp_gate_bound_1q {n q c : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hc : c ≤ 64 * n ^ 2 + 114 - 100 * n) :
    q * (c + 2) + 2 ≤ 2304 * q * n ^ 2 - 1064 * q * n - 108 * q := by
  have h100 : 100 * n ≤ 64 * n ^ 2 + 114 := by
    rcases eq_or_ne n 1 with rfl | hn1
    · norm_num
    · rcases eq_or_ne n 2 with rfl | hn2
      · norm_num
      · have hn3 : 3 ≤ n := by omega
        nlinarith
  have hstep : c + 2 ≤ 64 * n ^ 2 + 116 - 100 * n := by omega
  have hmul : q * (c + 2) ≤ q * (64 * n ^ 2 + 116 - 100 * n) := Nat.mul_le_mul_left q hstep
  have hq100 : q * (64 * n ^ 2 + 116 - 100 * n) + q * (100 * n) = q * (64 * n ^ 2 + 116) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have hbase : 64 * n ^ 2 + 116 + 1064 * n + 108 + 2 ≤ 2304 * n ^ 2 + 100 * n := by nlinarith
  have hqbase : q * (64 * n ^ 2 + 116) + 1064 * q * n + 108 * q + 2 * q ≤
      2304 * q * n ^ 2 + q * (100 * n) := by
    have h := Nat.mul_le_mul_left q hbase
    convert h using 1 <;> ring
  have h1 : 1064 * n + 108 ≤ 2304 * n ^ 2 := by nlinarith
  have hq1 : 1064 * q * n + 108 * q ≤ 2304 * q * n ^ 2 := by
    have h := Nat.mul_le_mul_left q h1
    convert h using 1 <;> ring
  omega

private theorem qsp_gate_bound_cn {n q c : ℕ} (hn : 1 ≤ n)
    (hc : c ≤ 48 * n ^ 2 + 80 - 80 * n) :
    q * (c + 2) ≤ 1864 * q * n ^ 2 - 860 * q * n - 92 * q := by
  have h80 : 80 * n ≤ 48 * n ^ 2 + 80 := by
    rcases eq_or_ne n 1 with rfl | hn1
    · norm_num
    · rcases eq_or_ne n 2 with rfl | hn2
      · norm_num
      · have hn3 : 3 ≤ n := by omega
        nlinarith
  have hstep : c + 2 ≤ 48 * n ^ 2 + 82 - 80 * n := by omega
  have hmul : q * (c + 2) ≤ q * (48 * n ^ 2 + 82 - 80 * n) := Nat.mul_le_mul_left q hstep
  have hq80 : q * (48 * n ^ 2 + 82 - 80 * n) + q * (80 * n) = q * (48 * n ^ 2 + 82) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have hbase : 48 * n ^ 2 + 82 + 860 * n + 92 ≤ 1864 * n ^ 2 + 80 * n := by nlinarith
  have hqbase : q * (48 * n ^ 2 + 82) + 860 * q * n + 92 * q ≤
      1864 * q * n ^ 2 + q * (80 * n) := by
    have h := Nat.mul_le_mul_left q hbase
    convert h using 1 <;> ring
  have h1 : 860 * n + 92 ≤ 1864 * n ^ 2 := by nlinarith
  have hq1 : 860 * q * n + 92 * q ≤ 1864 * q * n ^ 2 := by
    have h := Nat.mul_le_mul_left q h1
    convert h using 1 <;> ring
  omega

/-- Lemma 1 (`theorem: Singular value transformation by real polynomials`, `main.tex:403-418`) /
Theorem 7 (`main.tex:638-655`):
for every `n ≥ 1`, `q ≥ 1`, normalized coordinate grid `x_k = a + k Δx` (`∑_k x_k^2 = 1`), and
real polynomial `P_s` satisfying `IsValidPolyComponent q q P_s`, there exist phases `Φ : Fin q → ℝ`
and an explicit elementary circuit `C` over `{1-qubit, CNOT}` using `ancCount ≤ 2n - 1` ancillas
such that:
1. `C.matrix` implements the Eq. (4) LCU `(H_W ⊗ I)(|0⟩⟨0| ⊗ U_Φ + |1⟩⟨1| ⊗ U_{-Φ})(H_W ⊗ I)`
   built from the self-inverse amplitude oracle `C_x` for `x`,
2. `C.matrix` is an exact `IsCoordPolyOracle 2 ancCount n xgrid P_s`,
3. `oneQubitCount C ≤ 2304 * q * n ^ 2 - 1064 * q * n - 108 * q`,
4. `cnotCount C ≤ 1864 * q * n ^ 2 - 860 * q * n - 92 * q`. -/
theorem singularValueTransformation_realPoly {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (a Δx : ℝ)
    (hnorm : ∑ k : Fin n → Bool, (a + (bitsToNat k : ℝ) * Δx) ^ 2 = 1)
    (P_s : Polynomial ℝ) (hP : IsValidPolyComponent q q P_s) :
    let xgrid : (Fin n → Bool) → ℝ := fun k ↦ a + (bitsToNat k : ℝ) * Δx
    let ancCount : ℕ := if n ≤ 2 then 0 else n + 1
    ∃ (Φ : Fin q → ℝ) (C_x : Circuit (1 + (ancCount + n))) (C : Circuit (2 + (ancCount + n))),
      ancCount ≤ 2 * n - 1 ∧
      C_x.IsOver elementaryGateSet ∧
      C_x.matrix⁻¹ = C_x.matrix ∧
      IsPostSelectedBlockEncoding 1 ancCount n 1 0
        (Matrix.diagonal fun k ↦ (xgrid k : ℂ)) C_x.matrix ∧
      C = qsvtRealPolyCircuit C_x Φ ∧
      C.IsOver elementaryGateSet ∧
      (∀ y x : Fin (1 + (1 + (ancCount + n))) → Bool,
        (C.matrix : Matrix _ _ ℂ)
          (y ∘ (qspFinCastEquiv (ancCount + n)).symm)
          (x ∘ (qspFinCastEquiv (ancCount + n)).symm) =
        (lcuPhaseSeqGate C_x.matrix Φ : Matrix _ _ ℂ) y x) ∧
      IsCoordPolyOracle 2 ancCount n xgrid P_s C.matrix ∧
      oneQubitCount C ≤ 2304 * q * n ^ 2 - 1064 * q * n - 108 * q ∧
      cnotCount C ≤ 1864 * q * n ^ 2 - 860 * q * n - 92 * q := by
  intro xgrid ancCount
  obtain ⟨⟨C_x, hanc, hCx_over, hCx_1q, _, hCx_cn, _, hCx_inv, hCx_be, _⟩, _⟩ :=
    amplitudeOracle_x hn a Δx hnorm
  obtain ⟨Φ, hΦ⟩ := qsp_real_poly_phases hq P_s hP
  refine ⟨Φ, C_x, qsvtRealPolyCircuit C_x Φ, hanc, hCx_over, hCx_inv, hCx_be, rfl,
    isOver_elementary_qsvtRealPolyCircuit hCx_over Φ,
    matrix_qsvtRealPolyCircuit_eq_lcu hCx_inv Φ, ?_, ?_, ?_⟩
  · rw [isCoordPolyOracle_iff]
    have hbe := isPostSelectedBlockEncoding_qsvtRealPolyCircuit hCx_inv hCx_be Φ
    have hdiag :
        (Matrix.diagonal fun k ↦
          ((qspA Φ).eval (xgrid k : ℂ) + (qspA (-Φ)).eval (xgrid k : ℂ)) / 2) =
        (Matrix.diagonal fun k ↦ ((P_s.eval (xgrid k) : ℝ) : ℂ)) := by
      ext i j
      simp only [Matrix.diagonal_apply]
      split_ifs
      · exact hΦ (xgrid i)
      · rfl
    rwa [hdiag] at hbe
  · rw [oneQubitCount_qsvtRealPolyCircuit]
    exact qsp_gate_bound_1q hn hq hCx_1q
  · rw [cnotCount_qsvtRealPolyCircuit]
    exact qsp_gate_bound_cn hn hCx_cn

/-- Remark 1 (`main.tex:657-661`): applying QSVT to the `α = √2` amplitude oracle from Part (b) of
Corollary 1 yields an exact `(1, 2, 0)` coordinate-polynomial oracle evaluating `P_s(x_k / √2)`. -/
theorem singularValueTransformation_realPoly_rescaled {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (a Δx : ℝ)
    (hnorm : ∑ k : Fin n → Bool, (a + (bitsToNat k : ℝ) * Δx) ^ 2 = 1)
    (P_s : Polynomial ℝ) (hP : IsValidPolyComponent q q P_s) :
    let xgrid : (Fin n → Bool) → ℝ := fun k ↦ a + (bitsToNat k : ℝ) * Δx
    let ancCount : ℕ := if n ≤ 2 then 0 else n + 1
    ∃ C : Circuit (2 + (ancCount + n)),
      ancCount ≤ 2 * n - 1 ∧
      C.IsOver elementaryGateSet ∧
      IsCoordPolyOracle 2 ancCount n (fun k ↦ xgrid k / Real.sqrt 2) P_s C.matrix := by
  intro xgrid ancCount
  obtain ⟨_, ⟨C_x, hanc, hCx_over, _, _, hCx_inv, hCx_be⟩⟩ := amplitudeOracle_x hn a Δx hnorm
  obtain ⟨Φ, hΦ⟩ := qsp_real_poly_phases hq P_s hP
  have hCx_be1 : IsPostSelectedBlockEncoding 1 ancCount n 1 0
      (Matrix.diagonal fun k ↦ ((xgrid k / Real.sqrt 2 : ℝ) : ℂ)) C_x.matrix := by
    obtain ⟨A_tilde, hact, hAeq⟩ :=
      (isPostSelectedBlockEncoding_exact_iff 1 ancCount n (Real.sqrt 2)
        (Real.sqrt_nonneg 2) _ _).mp hCx_be
    rw [isPostSelectedBlockEncoding_exact_iff 1 ancCount n 1 (by norm_num)]
    refine ⟨A_tilde, hact, ?_⟩
    rw [Complex.ofReal_one, one_smul]
    ext i j
    have hij := congrFun (congrFun hAeq i) j
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    split_ifs with hij'
    · subst hij'
      dsimp only [xgrid]
      simp only [↓reduceIte] at hij
      have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
      rw [Complex.ofReal_div]
      exact (div_eq_iff hs2).mpr (by linear_combination hij)
    · simp only [hij', ↓reduceIte] at hij
      have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
      exact (mul_eq_zero.mp hij.symm).resolve_left hs2 |>.symm
  refine ⟨qsvtRealPolyCircuit C_x Φ, hanc,
    isOver_elementary_qsvtRealPolyCircuit hCx_over Φ, ?_⟩
  rw [isCoordPolyOracle_iff]
  have hbe := isPostSelectedBlockEncoding_qsvtRealPolyCircuit hCx_inv hCx_be1 Φ
  have hdiag :
      (Matrix.diagonal fun k ↦
        ((qspA Φ).eval ((xgrid k / Real.sqrt 2 : ℝ) : ℂ) +
          (qspA (-Φ)).eval ((xgrid k / Real.sqrt 2 : ℝ) : ℂ)) / 2) =
      (Matrix.diagonal fun k ↦ ((P_s.eval (xgrid k / Real.sqrt 2) : ℝ) : ℂ)) := by
    ext i j
    simp only [Matrix.diagonal_apply]
    split_ifs
    · exact hΦ (xgrid i / Real.sqrt 2)
    · rfl
  rwa [hdiag] at hbe

/-- Formalization Note #2 counterexample (`main.tex:657-661`):
redefining `P̃(x) := P(√2 · x)` to undo the `1/√2` scaling of Remark 1 does NOT preserve
`IsValidPolyComponent` (`|P̃(x)| < 1` on `[-1, 1]`): for `P(x) = (3/4) x`,
`IsValidPolyComponent 1 1 P` holds, yet `|P(√2 · 1)| = (3/4) √2 > 1`. -/
theorem not_rescaled_poly_bounded :
    let P : Polynomial ℝ := C (3 / 4 : ℝ) * X
    IsValidPolyComponent 1 1 P ∧
      ¬IsValidPolyComponent 1 1 (P.comp (C (Real.sqrt 2) * X)) := by
  intro P
  constructor
  · rw [isValidPolyComponent_iff]
    refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans (by simp),
      fun k hk ↦ ?_, fun x hx ↦ ?_⟩
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]
      have hk1 : 1 ≠ k := by omega
      simp [hk1]
    · simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, abs_mul]
      have hx1 : |x| ≤ 1 := abs_le.mpr hx
      have h34 : |(3 / 4 : ℝ)| = 3 / 4 := abs_of_pos (by norm_num)
      rw [h34]; linarith
  · rw [isValidPolyComponent_iff]
    rintro ⟨_, _, hbnd⟩
    have h1 := hbnd 1 ⟨by norm_num, by norm_num⟩
    simp only [P, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_one] at h1
    have hpos : 0 < (3 / 4 : ℝ) * Real.sqrt 2 := by positivity
    rw [abs_of_pos hpos] at h1
    have hsq : ((3 / 4 : ℝ) * Real.sqrt 2) ^ 2 < 1 ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

end Papers.arxiv_2411_01131
