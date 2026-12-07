module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Lazar, Svante Linusson,
   "Set-Valued Catalan Combinatorics", arXiv:2410.04860, https://arxiv.org/abs/2410.04860, DOI:
   https://doi.org/10.1137/24m1700533. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2410_04860.GeneratingFunctions
public import Papers.arxiv_2410_04860.PermAvoidance

/-!
# Expected Number of Columns and Step Statistics

This module formalizes the generating-function derivative computation and uniform expectation
results at the end of Section 5 of `arXiv:2410.04860`:
1. Coefficientwise differentiation `coeffPolyDeriv` with respect to the polynomial up-step weight
   `U` and specialization `evalOnePS` at `U = 1`, proving the closed algebraic identity for
   $2(1 - 4t)\,\partial\mathbf{F}/\partial U|_{U = 1}$ from `motz12PosGF_posSqrt_eq`.
2. Exact coefficient formula for the total number of up steps across `Motz12Path n`
   ($1$ at $n = 2$, and $\frac{(n^2 + n - 6)(2n - 4)!}{n!(n - 2)!}$ for $n \ge 3$).
3. Uniform expected up steps of `Motz12Path n` and Theorem 17: the uniform expected number of
   columns of a two-row rectangular set-valued standard Young tableau in
   $\bigsqcup_{1 \le b,\, 2b + k = n} \mathrm{SYT}^{+k}(2 \times b)$ is $1$ for $n = 2$ and
   $\frac{n^2 + n - 6}{4n - 6}$ for $n \ge 3$.
4. Full step expectation table for `Motz12Path n` ($n \ge 3$):
   $\mathbb{E}[\mathrm{upCount}] = \mathbb{E}[\mathrm{downCount}] = \frac{n^2 + n - 6}{4n - 6}$
   and $\mathbb{E}[\mathrm{umberCount}] = \mathbb{E}[\mathrm{denimCount}] =
   \frac{n^2 - 4n + 6}{4n - 6}$.

All declarations are proved under standard Lean axioms.

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860v1`,
Section 5, lines 733–765).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_04860

open PowerSeries

section GeneratingFunctionDerivative

/-- Generating power series over `ℚ` whose degree-`n` coefficient is the total number of up
steps across all birestricted bicolored Motzkin paths of length `n`. -/
noncomputable def motz12UpStepDerivGF : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ P : Motz12Path n, (upCount P.toList : ℚ)

/-- Definitional expansion of `motz12UpStepDerivGF`. -/
theorem motz12UpStepDerivGF_def :
    motz12UpStepDerivGF = PowerSeries.mk fun n ↦ ∑ P : Motz12Path n, (upCount P.toList : ℚ) := by
  rfl

/-- Degree-`n` coefficient of `motz12UpStepDerivGF`. -/
@[simp] theorem coeff_motz12UpStepDerivGF (n : ℕ) :
    coeff n motz12UpStepDerivGF = ∑ P : Motz12Path n, (upCount P.toList : ℚ) := by
  exact coeff_mk n _

/-- Coefficientwise formal derivative on `(Polynomial ℚ)⟦X⟧` with respect to the polynomial
parameter. -/
noncomputable def coeffPolyDeriv (f : (Polynomial ℚ)⟦X⟧) : (Polynomial ℚ)⟦X⟧ :=
  PowerSeries.mk fun n ↦ (coeff n f).derivative

/-- Definitional expansion of `coeffPolyDeriv`. -/
theorem coeffPolyDeriv_def (f : (Polynomial ℚ)⟦X⟧) :
    coeffPolyDeriv f = PowerSeries.mk fun n ↦ (coeff n f).derivative := by
  rfl

/-- Degree-`n` coefficient of `coeffPolyDeriv f`. -/
@[simp] theorem coeff_coeffPolyDeriv (f : (Polynomial ℚ)⟦X⟧) (n : ℕ) :
    coeff n (coeffPolyDeriv f) = (coeff n f).derivative := by
  exact coeff_mk n _

/-- Evaluation of the polynomial parameter at `1`, applied coefficientwise. -/
noncomputable def evalOnePS : (Polynomial ℚ)⟦X⟧ →+* ℚ⟦X⟧ :=
  PowerSeries.map (Polynomial.evalRingHom 1)

/-- Definitional expansion of `evalOnePS`. -/
theorem evalOnePS_def : evalOnePS = PowerSeries.map (Polynomial.evalRingHom 1) := by
  rfl

@[simp] theorem evalOnePS_C (p : Polynomial ℚ) : evalOnePS (C p) = C (p.eval 1) := by
  rw [evalOnePS_def, PowerSeries.map_C, Polynomial.coe_evalRingHom]

@[simp] theorem evalOnePS_X : evalOnePS (X : (Polynomial ℚ)⟦X⟧) = X := by
  rw [evalOnePS_def, PowerSeries.map_X]

private lemma coeffPolyDeriv_add (f g : (Polynomial ℚ)⟦X⟧) :
    coeffPolyDeriv (f + g) = coeffPolyDeriv f + coeffPolyDeriv g := by
  ext n; simp

private lemma coeffPolyDeriv_sub (f g : (Polynomial ℚ)⟦X⟧) :
    coeffPolyDeriv (f - g) = coeffPolyDeriv f - coeffPolyDeriv g := by
  ext n; simp

private lemma coeffPolyDeriv_C (p : Polynomial ℚ) :
    coeffPolyDeriv (C p) = C p.derivative := by
  ext n; cases n <;> simp

private lemma coeffPolyDeriv_one : coeffPolyDeriv 1 = 0 := by
  rw [← map_one C, coeffPolyDeriv_C, Polynomial.derivative_one, map_zero]

private lemma coeffPolyDeriv_ofNat (k : ℕ) [k.AtLeastTwo] :
    coeffPolyDeriv (ofNat(k) : (Polynomial ℚ)⟦X⟧) = 0 := by
  rw [← map_ofNat C k, coeffPolyDeriv_C, Polynomial.derivative_ofNat, map_zero]

private lemma coeffPolyDeriv_X_pow (k : ℕ) : coeffPolyDeriv (X ^ k) = 0 := by
  ext n
  simp only [coeff_coeffPolyDeriv, coeff_X_pow, map_zero]
  split_ifs <;> simp

private lemma coeffPolyDeriv_X : coeffPolyDeriv X = 0 := by
  simpa using coeffPolyDeriv_X_pow 1

private lemma coeffPolyDeriv_mul (f g : (Polynomial ℚ)⟦X⟧) :
    coeffPolyDeriv (f * g) = coeffPolyDeriv f * g + f * coeffPolyDeriv g := by
  ext n
  simp only [coeff_coeffPolyDeriv, map_add, coeff_mul, Polynomial.derivative_sum,
    Polynomial.derivative_mul, Finset.sum_add_distrib]

private lemma coeffPolyDeriv_sq (f : (Polynomial ℚ)⟦X⟧) :
    coeffPolyDeriv (f ^ 2) = 2 * f * coeffPolyDeriv f := by
  rw [sq, coeffPolyDeriv_mul]; ring

/-- Specializing `d/dU (motz12PosGF U 1 1 1)` at `U = 1` recovers `motz12UpStepDerivGF`. -/
theorem evalOnePS_coeffPolyDeriv_motz12PosGF :
    evalOnePS (coeffPolyDeriv (motz12PosGF Polynomial.X 1 1 1)) = motz12UpStepDerivGF := by
  ext n
  rw [evalOnePS_def, coeff_map, coeff_coeffPolyDeriv, coeff_motz12UpStepDerivGF]
  rcases n with _ | m
  · have hup0 : ∀ P : Motz12Path 0, upCount P.toList = 0 := fun P ↦ by
      rw [List.eq_nil_of_length_eq_zero P.length_eq, upCount_nil]
    simp [hup0]
  · simp only [coeff_motz12PosGF_succ, motz12GenPoly_def, stepWordWeight_def, one_pow, mul_one]
    rw [Polynomial.derivative_sum, map_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Polynomial.derivative_X_pow, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X, one_pow, mul_one]

private lemma algebra_elim_upStepDeriv (S F1 dS dF : ℚ⟦X⟧)
    (hS2 : S ^ 2 = 1 - 4 * X) (hSdS : S * dS = -2 * X ^ 2) (hF1 : 2 * F1 = 1 - 2 * X - S)
    (hdiff : (-2 * X ^ 2 + dS) * F1 + (1 - 2 * X + S) * dF = 2 * X ^ 2) :
    2 * (1 - 4 * X) * dF =
      1 - S - 2 * X * (4 - 3 * S + X * (-9 + 3 * S + 4 * X)) := by
  have hstep1 : S * (1 - 2 * X + S) * dF = X ^ 2 * (2 * S * (1 - X) + 2 * X) := by
    have h4 : 4 * (S * (1 - 2 * X + S) * dF) = 4 * (X ^ 2 * (2 * S * (1 - X) + 2 * X)) := by
      calc
        4 * (S * (1 - 2 * X + S) * dF)
            = 4 * S * ((1 - 2 * X + S) * dF) := by ring
        _ = 4 * S * (2 * X ^ 2 - (-2 * X ^ 2 + dS) * F1) := by linear_combination 4 * S * hdiff
        _ = 8 * X ^ 2 * S + (4 * X ^ 2 * S - 2 * (S * dS)) * (2 * F1) := by ring
        _ = 8 * X ^ 2 * S + (4 * X ^ 2 * S - 2 * (-2 * X ^ 2)) * (1 - 2 * X - S) := by
              rw [hSdS, hF1]
        _ = 4 * X ^ 2 * (2 * S + (S + 1) * (1 - 2 * X - S)) := by ring
        _ = 4 * (X ^ 2 * (2 * S * (1 - X) + 2 * X)) := by linear_combination -4 * X ^ 2 * hS2
    have hinv : (C (1 / 4 : ℚ) : ℚ⟦X⟧) * 4 = 1 := by
      rw [← map_ofNat C 4, ← map_mul]; norm_num
    have h' := congrArg (C (1 / 4 : ℚ) * ·) h4
    simpa only [← mul_assoc, hinv, one_mul] using h'
  have hstep2 : 2 * X ^ 2 * (2 * (1 - 4 * X) * dF) =
      2 * X ^ 2 * (1 - S - 2 * X * (4 - 3 * S + X * (-9 + 3 * S + 4 * X))) := by
    have hmul := congrArg (S * (1 - 2 * X - S) * ·) hstep1
    have hprod : (1 - 2 * X - S) * (1 - 2 * X + S) = 4 * X ^ 2 := by
      linear_combination -hS2
    have hrhs : S * (1 - 2 * X - S) * (X ^ 2 * (2 * S * (1 - X) + 2 * X)) =
        2 * X ^ 2 * (1 - S - 2 * X * (4 - 3 * S + X * (-9 + 3 * S + 4 * X))) := by
      calc
        S * (1 - 2 * X - S) * (X ^ 2 * (2 * S * (1 - X) + 2 * X))
            = X ^ 2 * (2 * (1 - X) * (1 - 2 * X - S) * S ^ 2 +
                2 * X * S * (1 - 2 * X) - 2 * X * S ^ 2) := by ring
        _ = X ^ 2 * (2 * (1 - X) * (1 - 2 * X - S) * (1 - 4 * X) +
                2 * X * S * (1 - 2 * X) - 2 * X * (1 - 4 * X)) := by rw [hS2]
        _ = 2 * X ^ 2 * (1 - S - 2 * X * (4 - 3 * S + X * (-9 + 3 * S + 4 * X))) := by ring
    calc
      2 * X ^ 2 * (2 * (1 - 4 * X) * dF)
          = (1 - 4 * X) * (4 * X ^ 2) * dF := by ring
      _ = S ^ 2 * ((1 - 2 * X - S) * (1 - 2 * X + S)) * dF := by rw [hS2, hprod]
      _ = S * (1 - 2 * X - S) * (S * (1 - 2 * X + S) * dF) := by ring
      _ = S * (1 - 2 * X - S) * (X ^ 2 * (2 * S * (1 - X) + 2 * X)) := hmul
      _ = 2 * X ^ 2 * (1 - S - 2 * X * (4 - 3 * S + X * (-9 + 3 * S + 4 * X))) := hrhs
  ext n
  have hcoeff := congrArg (coeff (n + 2)) hstep2
  have hcancel : ∀ g : ℚ⟦X⟧, coeff (n + 2) (2 * X ^ 2 * g) = 2 * coeff n g := fun g ↦ by
    rw [← map_ofNat C 2, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
      ite_eq_left_iff.mpr (by omega), Nat.add_sub_cancel]
  rw [hcancel, hcancel] at hcoeff
  exact mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) hcoeff

/-- Identity for `2 * (1 - 4 * X) * motz12UpStepDerivGF` in terms of `posSqrt (1 - 4 * X)`. -/
theorem two_mul_one_sub_four_mul_X_mul_motz12UpStepDerivGF :
    2 * (1 - 4 * X) * motz12UpStepDerivGF =
      1 - posSqrt (1 - 4 * X) -
        2 * X * (4 - 3 * posSqrt (1 - 4 * X) + X * (-9 + 3 * posSqrt (1 - 4 * X) + 4 * X)) := by
  let _ : Invertible (2 : Polynomial ℚ) :=
    ⟨Polynomial.C (1 / 2),
      by rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num,
      by rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num⟩
  let U : Polynomial ℚ := Polynomial.X
  let ΔU : (Polynomial ℚ)⟦X⟧ := motzDiscriminant U 1 1 1
  let SU : (Polynomial ℚ)⟦X⟧ := posSqrt ΔU
  let FU : (Polynomial ℚ)⟦X⟧ := motz12PosGF U 1 1 1
  let AU : (Polynomial ℚ)⟦X⟧ := 1 - 2 * X + 2 * C (1 - U) * X ^ 2 + SU
  have hAF : AU * FU = 2 * C U * X ^ 2 := by
    have h0 := motz12PosGF_posSqrt_eq U 1 1 1
    rw [show (1 + 1 : Polynomial ℚ) = 2 by norm_num, map_ofNat, mul_one, mul_one] at h0
    exact h0
  have hSUsq : SU ^ 2 = ΔU := posSqrt_sq (constantCoeff_motzDiscriminant U 1 1 1)
  have hdΔU : coeffPolyDeriv ΔU = -4 * X ^ 2 := by
    dsimp only [ΔU]
    rw [motzDiscriminant_def, show (1 + 1 : Polynomial ℚ) = 2 by norm_num, mul_one, map_ofNat]
    rw [coeffPolyDeriv_sub, coeffPolyDeriv_sq, coeffPolyDeriv_sub, coeffPolyDeriv_mul,
      coeffPolyDeriv_ofNat 2, zero_mul, zero_add, coeffPolyDeriv_X, mul_zero, coeffPolyDeriv_one,
      sub_zero, mul_zero, zero_sub, coeffPolyDeriv_mul, coeffPolyDeriv_mul,
      coeffPolyDeriv_ofNat 4, zero_mul, zero_add, coeffPolyDeriv_C]
    simp only [U, Polynomial.derivative_X, map_one, mul_one, coeffPolyDeriv_X_pow, mul_zero,
      add_zero]
    ring
  have hdSU : 2 * SU * coeffPolyDeriv SU = -4 * X ^ 2 := by
    rw [← coeffPolyDeriv_sq, hSUsq, hdΔU]
  have hdAU : coeffPolyDeriv AU = -2 * X ^ 2 + coeffPolyDeriv SU := by
    dsimp only [AU]
    rw [coeffPolyDeriv_add, coeffPolyDeriv_add, coeffPolyDeriv_sub, coeffPolyDeriv_one,
      coeffPolyDeriv_mul, coeffPolyDeriv_ofNat 2, zero_mul, zero_add, coeffPolyDeriv_X, mul_zero,
      sub_self, zero_add, coeffPolyDeriv_mul, coeffPolyDeriv_mul, coeffPolyDeriv_ofNat 2,
      zero_mul, zero_add, coeffPolyDeriv_C,
      show (1 - U).derivative = -1 by simp [U, Polynomial.derivative_sub],
      map_neg, map_one, coeffPolyDeriv_X_pow, mul_zero, add_zero]
    ring
  have hdAF : coeffPolyDeriv AU * FU + AU * coeffPolyDeriv FU = 2 * X ^ 2 := by
    have h := congrArg coeffPolyDeriv hAF
    rw [coeffPolyDeriv_mul, coeffPolyDeriv_mul, coeffPolyDeriv_mul, coeffPolyDeriv_ofNat 2,
      zero_mul, zero_add, coeffPolyDeriv_C] at h
    simpa [U, Polynomial.derivative_X, coeffPolyDeriv_X_pow] using h
  have hevΔ : evalOnePS ΔU = 1 - 4 * X := by
    dsimp only [ΔU]
    rw [motzDiscriminant_def, map_sub, map_pow, map_sub, map_mul, evalOnePS_C, evalOnePS_X,
      map_one, map_mul, map_mul, map_ofNat, evalOnePS_C, map_pow, evalOnePS_X]
    simp only [U, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, mul_one]
    rw [map_add, map_one]
    ring
  have hevSU : evalOnePS SU = posSqrt (1 - 4 * X) := by
    rw [evalOnePS_def, PowerSeries.map_posSqrt, ← evalOnePS_def, hevΔ]
  have hevFU : evalOnePS FU = motz12PosGF 1 1 1 1 := by
    rw [evalOnePS_def, map_motz12PosGF, Polynomial.coe_evalRingHom]
    simp [U]
  have hevAU : evalOnePS AU = 1 - 2 * X + posSqrt (1 - 4 * X) := by
    dsimp only [AU]
    rw [map_add, map_add, map_sub, map_one, map_mul, map_ofNat, evalOnePS_X, map_mul,
      map_mul, map_ofNat, evalOnePS_C, map_pow, evalOnePS_X, hevSU]
    simp [U]
  have hS2 : (posSqrt (1 - 4 * X : ℚ⟦X⟧)) ^ 2 = 1 - 4 * X := posSqrt_sq (by simp)
  have hSdS : posSqrt (1 - 4 * X : ℚ⟦X⟧) * evalOnePS (coeffPolyDeriv SU) = -2 * X ^ 2 := by
    have h := congrArg evalOnePS hdSU
    rw [map_mul, map_mul, map_ofNat, hevSU, map_mul, map_neg, map_ofNat, map_pow, evalOnePS_X]
      at h
    have hhalf : (C (1 / 2 : ℚ) : ℚ⟦X⟧) * 2 = 1 := by
      rw [← map_ofNat C 2, ← map_mul]; norm_num
    have h' := congrArg (C (1 / 2 : ℚ) * ·) h
    calc
      posSqrt (1 - 4 * X : ℚ⟦X⟧) * evalOnePS (coeffPolyDeriv SU)
          = (C (1 / 2 : ℚ) * 2) * (posSqrt (1 - 4 * X) * evalOnePS (coeffPolyDeriv SU)) := by
              rw [hhalf, one_mul]
      _ = C (1 / 2 : ℚ) * (2 * posSqrt (1 - 4 * X) * evalOnePS (coeffPolyDeriv SU)) := by ring
      _ = C (1 / 2 : ℚ) * (-4 * X ^ 2) := h'
      _ = C ((1 / 2 : ℚ) * (-4)) * X ^ 2 := by
            rw [map_mul, map_neg, map_ofNat]; ring
      _ = -2 * X ^ 2 := by
            rw [show (1 / 2 : ℚ) * (-4) = -2 by norm_num, map_neg, map_ofNat]
  have hdiff : (-2 * X ^ 2 + evalOnePS (coeffPolyDeriv SU)) * motz12PosGF 1 1 1 1 +
      (1 - 2 * X + posSqrt (1 - 4 * X)) * motz12UpStepDerivGF = 2 * X ^ 2 := by
    have h := congrArg evalOnePS hdAF
    rw [map_add, map_mul, map_mul, hdAU, map_add, map_mul, map_neg, map_ofNat, map_pow,
      evalOnePS_X, hevFU, hevAU, evalOnePS_coeffPolyDeriv_motz12PosGF, map_mul, map_ofNat,
      map_pow, evalOnePS_X] at h
    exact h
  have hF1 : 2 * motz12PosGF (1 : ℚ) 1 1 1 = 1 - 2 * X - posSqrt (1 - 4 * X) := by
    have h1 := motz12PosGF_one_add_X (R := ℚ)
    have h2 := posSqrt_one_sub_four_mul_X (R := ℚ)
    linear_combination 2 * h1 + h2
  exact algebra_elim_upStepDeriv (posSqrt (1 - 4 * X)) (motz12PosGF 1 1 1 1)
    (evalOnePS (coeffPolyDeriv SU)) motz12UpStepDerivGF hS2 hSdS hF1 hdiff

end GeneratingFunctionDerivative

section CoefficientExtraction

private noncomputable def upDerivTargetCoeff (n : ℕ) : ℚ :=
  if n < 2 then 0
  else if n = 2 then 1
  else (((n : ℚ) ^ 2 + (n : ℚ) - 6) * ((2 * n - 4).factorial : ℚ)) /
    ((n.factorial : ℚ) * ((n - 2).factorial : ℚ))

private lemma mul_catalan_eq_factorial (m : ℕ) :
    (m + 1) * m.factorial * m.factorial * catalan m = (2 * m).factorial := by
  calc
    (m + 1) * m.factorial * m.factorial * catalan m
        = ((m + 1) * catalan m) * (m.factorial * m.factorial) := by ring
    _ = Nat.centralBinom m * (m.factorial * m.factorial) := by
          rw [succ_mul_catalan_eq_centralBinom]
    _ = (2 * m).choose m * m.factorial * (2 * m - m).factorial := by
          rw [Nat.centralBinom_eq_two_mul_choose, show 2 * m - m = m by omega, mul_assoc]
    _ = (2 * m).factorial := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)

private lemma cast_catalan_eq (m : ℕ) :
    (catalan m : ℚ) = ((2 * m).factorial : ℚ) / (((m : ℚ) + 1) * (m.factorial : ℚ) ^ 2) := by
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnat := congrArg (Nat.cast : ℕ → ℚ) (mul_catalan_eq_factorial m)
  push_cast at hnat
  field_simp
  linarith

private lemma coeff_X_mul_succ (f : ℚ⟦X⟧) (n : ℕ) : coeff (n + 1) (X * f) = coeff n f := by
  rw [← pow_one (X : ℚ⟦X⟧), coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega),
    Nat.add_sub_cancel]

private lemma coeff_X_sq_mul_add_two (f : ℚ⟦X⟧) (n : ℕ) :
    coeff (n + 2) (X ^ 2 * f) = coeff n f := by
  rw [coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega), Nat.add_sub_cancel]

private lemma coeff_ofNat_mul (k : ℕ) [k.AtLeastTwo] (f : ℚ⟦X⟧) (n : ℕ) :
    coeff n (ofNat(k) * f) = ofNat(k) * coeff n f := by
  rw [← map_ofNat C k, coeff_C_mul]

private lemma upDerivTarget_eq_rhs :
    2 * (1 - 4 * X) * PowerSeries.mk upDerivTargetCoeff =
      1 - posSqrt (1 - 4 * X) -
        2 * X * (4 - 3 * posSqrt (1 - 4 * X) + X * (-9 + 3 * posSqrt (1 - 4 * X) + 4 * X)) := by
  let S : ℚ⟦X⟧ := posSqrt (1 - 4 * X)
  let T : ℚ⟦X⟧ := PowerSeries.mk upDerivTargetCoeff
  have hlhs_eq : 2 * (1 - 4 * X) * T = 2 * T - 8 * (X * T) := by ring
  have hrhs_eq :
      1 - S - 2 * X * (4 - 3 * S + X * (-9 + 3 * S + 4 * X)) =
        (1 - 8 * X + 18 * X ^ 2 - 8 * X ^ 3) - (S - 6 * (X * S) + 6 * (X ^ 2 * S)) := by
    ring
  rw [hlhs_eq, hrhs_eq]
  have hS0 : coeff 0 S = 1 := coeff_zero_posSqrt _
  have hS1 : coeff 1 S = -2 := by
    simpa [catalan_zero] using coeff_succ_posSqrt_one_sub_four_mul_X (R := ℚ) 0
  have hS2 : coeff 2 S = -2 := by
    simpa [catalan_one] using coeff_succ_posSqrt_one_sub_four_mul_X (R := ℚ) 1
  have hS3 : coeff 3 S = -4 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, coeff_succ_posSqrt_one_sub_four_mul_X, catalan_two]
    norm_num
  have hXS0 : coeff 0 (X * S) = 0 := by
    rw [← pow_one (X : ℚ⟦X⟧), coeff_X_pow_mul']; simp
  have hX2S0 : coeff 0 (X ^ 2 * S) = 0 := by rw [coeff_X_pow_mul']; simp
  have hX2S1 : coeff 1 (X ^ 2 * S) = 0 := by rw [coeff_X_pow_mul']; simp
  have hXT0 : coeff 0 (X * T) = 0 := by
    rw [← pow_one (X : ℚ⟦X⟧), coeff_X_pow_mul']; simp
  have hT0 : upDerivTargetCoeff 0 = 0 := by simp [upDerivTargetCoeff]
  have hT1 : upDerivTargetCoeff 1 = 0 := by simp [upDerivTargetCoeff]
  have hT2 : upDerivTargetCoeff 2 = 1 := by simp [upDerivTargetCoeff]
  have hT3 : upDerivTargetCoeff 3 = 2 := by
    simp only [upDerivTargetCoeff, show ¬ (3 : ℕ) < 2 by omega, ↓reduceIte,
      show (3 : ℕ) ≠ 2 by omega]
    norm_num [Nat.factorial_succ]
  have hT0c : coeff 0 T = 0 := by rw [coeff_mk]; exact hT0
  have hT1c : coeff 1 T = 0 := by rw [coeff_mk]; exact hT1
  have hT2c : coeff 2 T = 1 := by rw [coeff_mk]; exact hT2
  have hT3c : coeff 3 T = 2 := by rw [coeff_mk]; exact hT3
  ext n
  rcases n with _ | _ | _ | _ | k
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, constantCoeff_X, zero_mul, mul_zero,
      zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), sub_zero, add_zero,
      show constantCoeff (T : ℚ⟦X⟧) = 0 from by rw [← coeff_zero_eq_constantCoeff_apply, hT0c],
      show constantCoeff (S : ℚ⟦X⟧) = 1 from by rw [← coeff_zero_eq_constantCoeff_apply, hS0]]
    norm_num
  · simp only [map_sub, map_add, coeff_ofNat_mul, coeff_X_mul_succ, hT1c, hT0c, coeff_one,
      coeff_X, coeff_X_pow, hS1, hS0, hX2S1]
    norm_num
  · simp only [map_sub, map_add, coeff_ofNat_mul, coeff_X_mul_succ, coeff_X_sq_mul_add_two,
      hT2c, hT1c, coeff_one, coeff_X, coeff_X_pow, hS2, hS1, hS0]
    norm_num
  · simp only [map_sub, map_add, coeff_ofNat_mul, coeff_X_mul_succ, coeff_X_sq_mul_add_two,
      hT3c, hT2c, coeff_one, coeff_X, coeff_X_pow, hS3, hS2, hS1]
    norm_num
  · have hpoly : coeff (k + 4) (1 - 8 * X + 18 * X ^ 2 - 8 * X ^ 3 : ℚ⟦X⟧) = 0 := by
      simp [coeff_one, coeff_X, coeff_X_pow]
    rw [map_sub, map_sub, map_add, hpoly, zero_sub, map_sub, coeff_ofNat_mul, coeff_ofNat_mul,
      coeff_mk, coeff_X_mul_succ, coeff_mk, coeff_ofNat_mul, coeff_ofNat_mul,
      coeff_X_mul_succ, coeff_X_sq_mul_add_two]
    rw [show k + 4 = (k + 3) + 1 from rfl, coeff_succ_posSqrt_one_sub_four_mul_X,
      show k + 3 = (k + 2) + 1 from rfl, coeff_succ_posSqrt_one_sub_four_mul_X,
      show k + 2 = (k + 1) + 1 from rfl, coeff_succ_posSqrt_one_sub_four_mul_X]
    have hT4 : upDerivTargetCoeff (k + 4) =
        ((((k + 4 : ℕ) : ℚ) ^ 2 + ((k + 4 : ℕ) : ℚ) - 6) * ((2 * k + 4).factorial : ℚ)) /
          (((k + 4).factorial : ℚ) * ((k + 2).factorial : ℚ)) := by
      simp [upDerivTargetCoeff, show ¬ k + 4 < 2 by omega, show k + 4 ≠ 2 by omega,
        show 2 * (k + 4) - 4 = 2 * k + 4 by omega, show k + 4 - 2 = k + 2 by omega]
    have hT3' : upDerivTargetCoeff (k + 3) =
        ((((k + 3 : ℕ) : ℚ) ^ 2 + ((k + 3 : ℕ) : ℚ) - 6) * ((2 * k + 2).factorial : ℚ)) /
          (((k + 3).factorial : ℚ) * ((k + 1).factorial : ℚ)) := by
      simp [upDerivTargetCoeff, show ¬ k + 3 < 2 by omega, show k + 3 ≠ 2 by omega,
        show 2 * (k + 3) - 4 = 2 * k + 2 by omega, show k + 3 - 2 = k + 1 by omega]
    rw [hT4, hT3', cast_catalan_eq (k + 3), cast_catalan_eq (k + 2), cast_catalan_eq (k + 1)]
    rw [show 2 * (k + 3) = 2 * k + 6 by omega, show 2 * (k + 2) = 2 * k + 4 by omega,
      show 2 * (k + 1) = 2 * k + 2 by omega]
    have hf24 : ((2 * k + 4).factorial : ℚ) =
        ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 3)) * ((2 * k + 2).factorial : ℚ) := by
      rw [show 2 * k + 4 = (2 * k + 2 + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hf26 : ((2 * k + 6).factorial : ℚ) =
        ((2 * (k : ℚ) + 6) * (2 * (k : ℚ) + 5) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 3)) *
          ((2 * k + 2).factorial : ℚ) := by
      rw [show 2 * k + 6 = (2 * k + 4 + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; rw [hf24]; ring
    have hfk2 : ((k + 2).factorial : ℚ) = ((k : ℚ) + 2) * ((k + 1).factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfk3 : ((k + 3).factorial : ℚ) =
        ((k : ℚ) + 3) * ((k : ℚ) + 2) * ((k + 1).factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; rw [hfk2]; ring
    have hfk4 : ((k + 4).factorial : ℚ) =
        ((k : ℚ) + 4) * ((k : ℚ) + 3) * ((k : ℚ) + 2) * ((k + 1).factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; rw [hfk3]; ring
    have hnz1 : ((k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnz2 : ((2 * k + 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    have hk2 : ((k : ℚ) + 2) ≠ 0 := by positivity
    have hk3 : ((k : ℚ) + 3) ≠ 0 := by positivity
    have hk4 : ((k : ℚ) + 4) ≠ 0 := by positivity
    rw [hf26, hf24, hfk4, hfk3, hfk2]
    push_cast
    field_simp
    ring

private lemma motz12UpStepDerivGF_eq :
    motz12UpStepDerivGF = PowerSeries.mk upDerivTargetCoeff := by
  have hdiff : 2 * (1 - 4 * X) * (motz12UpStepDerivGF - PowerSeries.mk upDerivTargetCoeff) = 0 := by
    linear_combination two_mul_one_sub_four_mul_X_mul_motz12UpStepDerivGF - upDerivTarget_eq_rhs
  have hu : IsUnit (2 * (1 - 4 * X) : ℚ⟦X⟧) := isUnit_iff_constantCoeff.mpr (by
    rw [map_mul, map_sub, map_one, map_mul, constantCoeff_X, mul_zero, sub_zero, mul_one,
      map_ofNat]
    norm_num)
  exact sub_eq_zero.mp (hu.mul_right_eq_zero.mp hdiff)

/-- Total number of up steps across all paths in `Motz12Path 2` equals `1`. -/
theorem sum_upCount_motz12Path_two :
    ∑ P : Motz12Path 2, (upCount P.toList : ℚ) = 1 := by
  rw [← coeff_motz12UpStepDerivGF, motz12UpStepDerivGF_eq, coeff_mk]
  simp only [upDerivTargetCoeff, show ¬ (2 : ℕ) < 2 by omega, ↓reduceIte]

/-- Exact closed form for the total number of up steps across `Motz12Path n` for `3 ≤ n`. -/
theorem sum_upCount_motz12Path {n : ℕ} (hn : 3 ≤ n) :
    ∑ P : Motz12Path n, (upCount P.toList : ℚ) =
      (((n : ℚ) ^ 2 + (n : ℚ) - 6) * ((2 * n - 4).factorial : ℚ)) /
        ((n.factorial : ℚ) * ((n - 2).factorial : ℚ)) := by
  rw [← coeff_motz12UpStepDerivGF, motz12UpStepDerivGF_eq, coeff_mk]
  simp only [upDerivTargetCoeff, show ¬ n < 2 by omega, show n ≠ 2 by omega, ↓reduceIte]

end CoefficientExtraction

section ExpectedColumnsAndTable

/-- Uniform expected number of up steps of a path in `Motz12Path n`. -/
noncomputable def expectedUpSteps (n : ℕ) : ℚ :=
  (∑ P : Motz12Path n, (upCount P.toList : ℚ)) / (Fintype.card (Motz12Path n) : ℚ)

/-- Definitional expansion of `expectedUpSteps`. -/
theorem expectedUpSteps_def (n : ℕ) :
    expectedUpSteps n =
      (∑ P : Motz12Path n, (upCount P.toList : ℚ)) / (Fintype.card (Motz12Path n) : ℚ) := by
  rfl

/-- Uniform expected number of down steps of a path in `Motz12Path n`. -/
noncomputable def expectedDownSteps (n : ℕ) : ℚ :=
  (∑ P : Motz12Path n, (downCount P.toList : ℚ)) / (Fintype.card (Motz12Path n) : ℚ)

/-- Definitional expansion of `expectedDownSteps`. -/
theorem expectedDownSteps_def (n : ℕ) :
    expectedDownSteps n =
      (∑ P : Motz12Path n, (downCount P.toList : ℚ)) / (Fintype.card (Motz12Path n) : ℚ) := by
  rfl

/-- Uniform expected number of umber horizontal steps of a path in `Motz12Path n`. -/
noncomputable def expectedUmberSteps (n : ℕ) : ℚ :=
  (∑ P : Motz12Path n, (umberCount P.toList : ℚ)) / (Fintype.card (Motz12Path n) : ℚ)

/-- Definitional expansion of `expectedUmberSteps`. -/
theorem expectedUmberSteps_def (n : ℕ) :
    expectedUmberSteps n =
      (∑ P : Motz12Path n, (umberCount P.toList : ℚ)) / (Fintype.card (Motz12Path n) : ℚ) := by
  rfl

/-- Uniform expected number of denim horizontal steps of a path in `Motz12Path n`. -/
noncomputable def expectedDenimSteps (n : ℕ) : ℚ :=
  (∑ P : Motz12Path n, (denimCount P.toList : ℚ)) / (Fintype.card (Motz12Path n) : ℚ)

/-- Definitional expansion of `expectedDenimSteps`. -/
theorem expectedDenimSteps_def (n : ℕ) :
    expectedDenimSteps n =
      (∑ P : Motz12Path n, (denimCount P.toList : ℚ)) / (Fintype.card (Motz12Path n) : ℚ) := by
  rfl

/-- Uniform expected number of columns of a two-row rectangular set-valued standard Young tableau
in `TwoRowRectFixedTotal n`. -/
noncomputable def expectedColumns (n : ℕ) : ℚ :=
  (∑ T : TwoRowRectFixedTotal n, (T.numCols : ℚ)) / (Fintype.card (TwoRowRectFixedTotal n) : ℚ)

/-- Definitional expansion of `expectedColumns`. -/
theorem expectedColumns_def (n : ℕ) :
    expectedColumns n =
      (∑ T : TwoRowRectFixedTotal n, (T.numCols : ℚ)) /
        (Fintype.card (TwoRowRectFixedTotal n) : ℚ) := by
  rfl

/-- For `n = 2`, the uniform expected number of up steps in `Motz12Path 2` is `1`. -/
theorem expectedUpSteps_two : expectedUpSteps 2 = 1 := by
  rw [expectedUpSteps_def, sum_upCount_motz12Path_two, card_motz12Path 2 le_rfl]
  simp [catalan_one]

/-- For `3 ≤ n`, the uniform expected number of up steps in `Motz12Path n` is
`(n ^ 2 + n - 6) / (4 * n - 6)`. -/
theorem expectedUpSteps_eq {n : ℕ} (hn : 3 ≤ n) :
    expectedUpSteps n = ((n : ℚ) ^ 2 + (n : ℚ) - 6) / (4 * (n : ℚ) - 6) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [expectedUpSteps_def, sum_upCount_motz12Path hn, card_motz12Path (m + 3) (by omega),
    show m + 3 - 1 = m + 2 by omega, cast_catalan_eq (m + 2)]
  rw [show 2 * (m + 3) - 4 = 2 * m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    show 2 * (m + 2) = 2 * m + 4 by omega]
  have hf24 : ((2 * m + 4).factorial : ℚ) =
      ((2 * (m : ℚ) + 4) * (2 * (m : ℚ) + 3)) * ((2 * m + 2).factorial : ℚ) := by
    rw [show 2 * m + 4 = (2 * m + 2 + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hfm2 : ((m + 2).factorial : ℚ) = ((m : ℚ) + 2) * ((m + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfm3 : ((m + 3).factorial : ℚ) =
      ((m : ℚ) + 3) * ((m : ℚ) + 2) * ((m + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; rw [hfm2]; ring
  have hnz1 : ((m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnz2 : ((2 * m + 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm2 : ((m : ℚ) + 2) ≠ 0 := by positivity
  have hm3 : ((m : ℚ) + 3) ≠ 0 := by positivity
  have hm4 : (2 * (m : ℚ) + 3) ≠ 0 := by positivity
  have h46 : (4 * (((m + 3 : ℕ) : ℚ)) - 6) = 2 * (2 * (m : ℚ) + 3) := by push_cast; ring
  rw [hf24, hfm3, hfm2, h46]
  push_cast
  field_simp
  ring

private lemma motz12_two_mul_up_add_horiz {n : ℕ} (P : Motz12Path n) :
    2 * upCount P.toList + horizCount P.toList = n := by
  have h1 := P.upCount_eq_downCount
  have h2 := upCount_add_downCount_add_horizCount P.toList
  rw [P.length_eq] at h2
  omega

private noncomputable def twoRowRectFixedTotalEquivMotz12 {n : ℕ} (hn : 1 ≤ n) :
    TwoRowRectFixedTotal n ≃ Motz12Path n where
  toFun T := (betaEquiv T.1.b T.1.k T.2).1.castLen T.1.two_mul_add
  invFun P :=
    have hb : 1 ≤ upCount P.toList := by
      by_contra h0
      have hu0 : upCount P.toList = 0 := by omega
      have htot := motz12_two_mul_up_add_horiz P
      rw [hu0, mul_zero, zero_add] at htot
      have hk : 0 < horizCount P.toList := by omega
      have S := (betaEquiv 0 (horizCount P.toList)).symm
        ⟨P.castLen (by rw [mul_zero, zero_add]; exact htot.symm),
          by rw [Motz12Path.toList_castLen]⟩
      exact (SetValuedSYT.isEmpty_twoRowRect_zero hk).false S
    ⟨⟨upCount P.toList, horizCount P.toList, hb, motz12_two_mul_up_add_horiz P⟩,
      (betaEquiv (upCount P.toList) (horizCount P.toList)).symm
        ⟨P.castLen (motz12_two_mul_up_add_horiz P).symm, by rw [Motz12Path.toList_castLen]⟩⟩
  left_inv := by
    rintro ⟨⟨b, k, hb, hbk⟩, S⟩
    let P : Motz12Path n := (betaEquiv b k S).1.castLen hbk
    have hgen : ∀ (b' k' : ℕ) (hb' : 1 ≤ b') (hbk' : 2 * b' + k' = n) (hbb : b' = b)
        (hkk : k' = k) (hkP : horizCount (P.castLen hbk'.symm).toList = k'),
        (⟨⟨b', k', hb', hbk'⟩, (betaEquiv b' k').symm ⟨P.castLen hbk'.symm, hkP⟩⟩ :
          TwoRowRectFixedTotal n) = ⟨⟨b, k, hb, hbk⟩, S⟩ := by
      intro b' k' hb' hbk' hbb hkk hkP
      subst b'; subst k'
      cases Subsingleton.elim hb' hb
      cases Subsingleton.elim hbk' hbk
      congr 1
      have hQ : (⟨P.castLen hbk.symm, hkP⟩ : {Q : Motz12Path (2 * b + k) // horizCount Q.1 = k}) =
          betaEquiv b k S := Subtype.ext (Motz12Path.ext (by simp [P]))
      rw [hQ, Equiv.symm_apply_apply]
    exact hgen (upCount P.toList) (horizCount P.toList)
      (by simp only [P, Motz12Path.toList_castLen, upCount_betaEquiv]; exact hb)
      (motz12_two_mul_up_add_horiz P)
      (by simp [P]) (by simp [P]) (by rw [Motz12Path.toList_castLen])
  right_inv P := Motz12Path.ext (by
    let b := upCount P.toList; let k := horizCount P.toList
    let Q : {Q : Motz12Path (2 * b + k) // horizCount Q.1 = k} :=
      ⟨P.castLen (motz12_two_mul_up_add_horiz P).symm, by rw [Motz12Path.toList_castLen]⟩
    change ((betaEquiv b k ((betaEquiv b k).symm Q)).1.castLen _).toList = P.toList
    rw [Motz12Path.toList_castLen, (betaEquiv b k).apply_symm_apply, Motz12Path.toList_castLen])

private lemma upCount_twoRowRectFixedTotalEquivMotz12 {n : ℕ} (hn : 1 ≤ n)
    (T : TwoRowRectFixedTotal n) :
    upCount (twoRowRectFixedTotalEquivMotz12 hn T).toList = T.numCols := by
  dsimp only [twoRowRectFixedTotalEquivMotz12, Equiv.coe_fn_mk]
  rw [Motz12Path.toList_castLen, upCount_betaEquiv]

/-- For every `1 ≤ n`, the uniform expected number of columns of `TwoRowRectFixedTotal n` equals
the uniform expected number of up steps of `Motz12Path n`. -/
theorem expectedColumns_eq_expectedUpSteps {n : ℕ} (hn : 1 ≤ n) :
    expectedColumns n = expectedUpSteps n := by
  let e := twoRowRectFixedTotalEquivMotz12 hn
  rw [expectedColumns_def, expectedUpSteps_def, Fintype.card_congr e]
  congr 1
  rw [← Fintype.sum_equiv e (fun T ↦ (T.numCols : ℚ)) (fun P ↦ (upCount P.toList : ℚ))]
  intro T
  rw [upCount_twoRowRectFixedTotalEquivMotz12 hn T]

/-- For `n = 2`, the uniform expected number of columns in `TwoRowRectFixedTotal 2` is `1`. -/
theorem expectedColumns_two : expectedColumns 2 = 1 := by
  rw [expectedColumns_eq_expectedUpSteps (by omega), expectedUpSteps_two]

/-- For `3 ≤ n`, the uniform expected number of columns of a two-row rectangular set-valued
standard Young tableau in `TwoRowRectFixedTotal n` is `(n ^ 2 + n - 6) / (4 * n - 6)`. -/
theorem expectedColumns_eq {n : ℕ} (hn : 3 ≤ n) :
    expectedColumns n = ((n : ℚ) ^ 2 + (n : ℚ) - 6) / (4 * (n : ℚ) - 6) := by
  rw [expectedColumns_eq_expectedUpSteps (by omega), expectedUpSteps_eq hn]

/-- Total down steps equal total up steps across `Motz12Path n`. -/
theorem sum_downCount_motz12Path_eq_sum_upCount (n : ℕ) :
    ∑ P : Motz12Path n, (downCount P.toList : ℚ) = ∑ P : Motz12Path n, (upCount P.toList : ℚ) := by
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [P.upCount_eq_downCount]

/-- Total umber horizontal steps equal total denim horizontal steps across `Motz12Path n`. -/
theorem sum_umberCount_motz12Path_eq_sum_denimCount (n : ℕ) :
    ∑ P : Motz12Path n, (umberCount P.toList : ℚ) =
      ∑ P : Motz12Path n, (denimCount P.toList : ℚ) := by
  have hsym := congrArg (fun g ↦ Polynomial.evalRingHom (1 : ℚ) (coeff n g).derivative)
    (motz12GF_swap_ud (1 : Polynomial ℚ) 1 1 Polynomial.X)
  simp only [coeff_motz12GF, motz12GenPoly_def, stepWordWeight_def, one_pow, one_mul, mul_one,
    Polynomial.derivative_X_pow, map_sum, map_mul, map_pow,
    Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X, mul_one] at hsym
  exact hsym

private lemma card_motz12Path_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    (Fintype.card (Motz12Path n) : ℚ) ≠ 0 := by
  rw [card_motz12Path n hn]
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pos_of_ne_zero fun h0 ↦ by
    have hm := mul_catalan_eq_factorial (n - 1)
    rw [h0, mul_zero] at hm
    exact Nat.factorial_ne_zero _ hm.symm))

/-- For `n = 2`, the uniform expected number of down steps in `Motz12Path 2` is `1`. -/
theorem expectedDownSteps_two : expectedDownSteps 2 = 1 := by
  rw [expectedDownSteps_def, sum_downCount_motz12Path_eq_sum_upCount, ← expectedUpSteps_def,
    expectedUpSteps_two]

/-- For `3 ≤ n`, the uniform expected number of down steps in `Motz12Path n` is
`(n ^ 2 + n - 6) / (4 * n - 6)`. -/
theorem expectedDownSteps_eq {n : ℕ} (hn : 3 ≤ n) :
    expectedDownSteps n = ((n : ℚ) ^ 2 + (n : ℚ) - 6) / (4 * (n : ℚ) - 6) := by
  rw [expectedDownSteps_def, sum_downCount_motz12Path_eq_sum_upCount, ← expectedUpSteps_def,
    expectedUpSteps_eq hn]

private lemma two_mul_expectedUp_add_two_mul_expectedUmber {n : ℕ} (hn : 2 ≤ n) :
    2 * expectedUpSteps n + 2 * expectedUmberSteps n = (n : ℚ) := by
  have hsum : ∀ P : Motz12Path n,
      2 * (upCount P.toList : ℚ) + 2 * (umberCount P.toList : ℚ) =
        (n : ℚ) + ((umberCount P.toList : ℚ) - (denimCount P.toList : ℚ)) := fun P ↦ by
    have hlen := stepCounts_sum_eq_length P.toList
    rw [P.length_eq] at hlen
    have hud : (upCount P.toList : ℚ) = downCount P.toList :=
      congrArg Nat.cast P.upCount_eq_downCount
    have hlen' : (upCount P.toList : ℚ) + downCount P.toList + umberCount P.toList +
        denimCount P.toList = n := by exact_mod_cast hlen
    linarith
  have htot :
      2 * (∑ P : Motz12Path n, (upCount P.toList : ℚ)) +
          2 * (∑ P : Motz12Path n, (umberCount P.toList : ℚ)) =
        (Fintype.card (Motz12Path n) : ℚ) * (n : ℚ) := by
    calc
      2 * (∑ P : Motz12Path n, (upCount P.toList : ℚ)) +
            2 * (∑ P : Motz12Path n, (umberCount P.toList : ℚ))
          = ∑ P : Motz12Path n, (2 * (upCount P.toList : ℚ) + 2 * (umberCount P.toList : ℚ)) := by
            simp only [Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ P : Motz12Path n,
            ((n : ℚ) + ((umberCount P.toList : ℚ) - (denimCount P.toList : ℚ))) :=
          Finset.sum_congr rfl fun P _ ↦ hsum P
      _ = (Fintype.card (Motz12Path n) : ℚ) * (n : ℚ) +
            ((∑ P : Motz12Path n, (umberCount P.toList : ℚ)) -
              ∑ P : Motz12Path n, (denimCount P.toList : ℚ)) := by
            simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (Fintype.card (Motz12Path n) : ℚ) * (n : ℚ) := by
            rw [sum_umberCount_motz12Path_eq_sum_denimCount, sub_self, add_zero]
  have hne := card_motz12Path_ne_zero hn
  rw [expectedUpSteps_def, expectedUmberSteps_def]
  field_simp
  rw [← mul_add] at htot
  exact htot

/-- For `n = 2`, the uniform expected number of umber horizontal steps in `Motz12Path 2` is
`0`. -/
theorem expectedUmberSteps_two : expectedUmberSteps 2 = 0 := by
  have h := two_mul_expectedUp_add_two_mul_expectedUmber (n := 2) le_rfl
  rw [expectedUpSteps_two] at h
  norm_num at h
  linarith

/-- For `n = 2`, the uniform expected number of denim horizontal steps in `Motz12Path 2` is
`0`. -/
theorem expectedDenimSteps_two : expectedDenimSteps 2 = 0 := by
  rw [expectedDenimSteps_def, ← sum_umberCount_motz12Path_eq_sum_denimCount,
    ← expectedUmberSteps_def, expectedUmberSteps_two]

/-- For `3 ≤ n`, the uniform expected number of umber horizontal steps in `Motz12Path n` is
`(n ^ 2 - 4 * n + 6) / (4 * n - 6)`. -/
theorem expectedUmberSteps_eq {n : ℕ} (hn : 3 ≤ n) :
    expectedUmberSteps n = ((n : ℚ) ^ 2 - 4 * (n : ℚ) + 6) / (4 * (n : ℚ) - 6) := by
  have h := two_mul_expectedUp_add_two_mul_expectedUmber (n := n) (by omega)
  have hsub : expectedUmberSteps n = (n : ℚ) / 2 - expectedUpSteps n := by linarith
  rw [hsub, expectedUpSteps_eq hn]
  have hden : (4 * (n : ℚ) - 6) ≠ 0 := by
    have hn3 : (3 : ℚ) ≤ n := Nat.cast_le.mpr hn
    linarith
  rw [div_sub_div _ _ (by norm_num) hden, div_eq_div_iff (mul_ne_zero (by norm_num) hden) hden]
  ring

/-- For `3 ≤ n`, the uniform expected number of denim horizontal steps in `Motz12Path n` is
`(n ^ 2 - 4 * n + 6) / (4 * n - 6)`. -/
theorem expectedDenimSteps_eq {n : ℕ} (hn : 3 ≤ n) :
    expectedDenimSteps n = ((n : ℚ) ^ 2 - 4 * (n : ℚ) + 6) / (4 * (n : ℚ) - 6) := by
  rw [expectedDenimSteps_def, ← sum_umberCount_motz12Path_eq_sum_denimCount,
    ← expectedUmberSteps_def, expectedUmberSteps_eq hn]

/-- Combined step expectation table for `Motz12Path n` when `3 ≤ n`. -/
theorem stepExpectations_eq {n : ℕ} (hn : 3 ≤ n) :
    expectedUpSteps n = ((n : ℚ) ^ 2 + (n : ℚ) - 6) / (4 * (n : ℚ) - 6) ∧
      expectedDownSteps n = ((n : ℚ) ^ 2 + (n : ℚ) - 6) / (4 * (n : ℚ) - 6) ∧
      expectedUmberSteps n = ((n : ℚ) ^ 2 - 4 * (n : ℚ) + 6) / (4 * (n : ℚ) - 6) ∧
      expectedDenimSteps n = ((n : ℚ) ^ 2 - 4 * (n : ℚ) + 6) / (4 * (n : ℚ) - 6) :=
  ⟨expectedUpSteps_eq hn, expectedDownSteps_eq hn, expectedUmberSteps_eq hn,
    expectedDenimSteps_eq hn⟩

end ExpectedColumnsAndTable

end Papers.arxiv_2410_04860
