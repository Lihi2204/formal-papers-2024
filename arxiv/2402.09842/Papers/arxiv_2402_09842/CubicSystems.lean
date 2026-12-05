module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kiprono, János Tóth, "Symbolic
   Solution of Systems of Polynomial Differential Equations Via The Cauchy-Riemann Equations.
   Applications to Kinetic Differential Equations", arXiv:2402.09842 (v1),
   https://arxiv.org/abs/2402.09842. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09842.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Order.Interval.Set.UnorderedInterval

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Third-Degree Two-Variable Cauchy--Riemann Systems (Section 3.3 and Appendix Section 6.4)

Formalization of Section 3.3 and Appendix Section 6.4 (`subsec:thirddegreecase`) of Kiprono and
Tóth, *Symbolic Solution of Systems of Polynomial Differential Equations Via The Cauchy-Riemann
Equations. Applications to Kinetic Differential Equations* (`arXiv:2402.09842v1`):

1. **Section 3.3 (Third-degree systems)**: Cauchy--Riemann coefficient characterization
   (`cubicPolyU`, `cubicPolyV`, `satisfiesCauchyRiemann2_cubic_iff`), complex ODE reduction
   (`cubicComplexPoly`, `hasDerivAt_cubicComplex_iff`), repaired partial-fraction first integral
   and implicit exponential solutions (`cubic_partial_fraction_identity`,
   `cubic_implicit_deriv_eq`, `cubic_implicit_zpow_hasDerivAt`, `cubic_implicit_exp_of_int`,
   `cubic_implicit_log_hasDerivAt`, `cubic_implicit_cpow_exp`), and kinetic characterization
   (`hasNoNegativeCrossEffect_cubicCR_iff`).
2. **Appendix Section 6.4**: Example 1 (`\dot{z} = (z - 2)³`, `thirdEx1_complex_eq`), Example 2
   (`\dot{z} = (z - i)³`, `thirdEx2_complex_eq`, explicit solution for `(2, 1)`, and global
   implicit relation `(z(t) - i)² (4 t + i) = -2` for `z(0) = 1 + 2 i`), the triple-root
   non-kinetic proposition (`not_hasNoNegativeCrossEffect_tripleRoot`), and the distinct-root
   cubic remark (`remark_cubic_factorization`, `hasDerivAt_remark_cubic_iff`).

## Source correspondence & errata (`arXiv:2402.09842v1`)

- Section 3.3 (`\label{eq:thirdCR}`--`\label{eq:thirdCRkinetic}`): L511 swaps `g, h` in
  `(h - i g / 3) z³` (repaired to `(g - i h / 3) z³`); L516--518 omits the partial-fraction
  exponents `z₂ - z₃, z₃ - z₁, z₁ - z₂` and prints `(a - i b / 3)` instead of `c₃ = g - i h / 3`.
- Appendix Section 6.4 (`\label{eq:third01}`, Proposition, Remark):
  L1134--1148 states `x(0) = 1, y(0) = 2` while giving the explicit solution for `(2, 1)`;
  both the repaired IVP and the exact implicit relation for `z(0) = 1 + 2 i` are proved.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_09842

open Complex

/-! ### Private Algebraic and Analytic Helpers -/

private lemma coeff_add_apply (p q : MvPolynomial (Fin 2) ℝ) (m : Fin 2 →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m := by
  simpa only [MvPolynomial.lcoeff_apply] using map_add (MvPolynomial.lcoeff ℝ m) p q

private lemma finsupp2_eq_iff (s m : Fin 2 →₀ ℕ) : s = m ↔ m 0 = s 0 ∧ m 1 = s 1 := by
  rw [Finsupp.ext_iff, Fin.forall_fin_two]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0.symm, h1.symm⟩, fun ⟨h0, h1⟩ ↦ ⟨h0.symm, h1.symm⟩⟩

private lemma coeff_C_mul_X_pow (r : ℝ) (k : Fin 2) (n : ℕ) (m : Fin 2 →₀ ℕ) :
    (MvPolynomial.C r * MvPolynomial.X k ^ n : MvPolynomial (Fin 2) ℝ).coeff m =
      if Finsupp.single k n = m then r else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial]

private lemma coeff_C_mul_X (r : ℝ) (k : Fin 2) (m : Fin 2 →₀ ℕ) :
    (MvPolynomial.C r * MvPolynomial.X k : MvPolynomial (Fin 2) ℝ).coeff m =
      if Finsupp.single k 1 = m then r else 0 := by
  simpa only [pow_one] using coeff_C_mul_X_pow r k 1 m

private lemma coeff_C_mul_X0_pow_mul_X1_pow (r : ℝ) (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    (MvPolynomial.C r * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b :
        MvPolynomial (Fin 2) ℝ).coeff m =
      if Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b = m then r else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial]

private lemma is_const_uIcc_of_hasDerivAt_zero {g : ℝ → ℂ} {t : ℝ}
    (hg : ∀ u ∈ Set.uIcc (0 : ℝ) t, HasDerivAt g 0 u) : g t = g 0 := by
  have hnorm : ‖g t - g 0‖ ≤ 0 * ‖t - 0‖ :=
    (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hg u hu).hasDerivWithinAt) (fun _ _ ↦ by simp)
      Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [zero_mul] at hnorm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

private lemma hasDerivAt_complex_exp_mul (μ : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (μ * (s : ℂ))) (μ * Complex.exp (μ * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := (hasDerivAt_id t).ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ ↦ μ * (s : ℂ)) μ t := by
    simpa only [mul_one] using h1.const_mul μ
  simpa only [Function.comp_def, mul_comm] using
    (Complex.hasDerivAt_exp (μ * (t : ℂ))).comp t h2

/-! ## Section 3.3: Third-Degree Two-Variable Cauchy--Riemann Systems -/

/-- General two-variable third-degree polynomial
`a + b x + c y + d x² + e x y + f y² + g x³ + h x² y + j x y² + k y³`
for `\dot{x}` in Section 3.3 (`X 0` represents `x`, `X 1` represents `y`). -/
noncomputable def cubicPolyU (a b c d e f g h j k : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1 +
    MvPolynomial.C d * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.C e * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C f * MvPolynomial.X 1 ^ 2 + MvPolynomial.C g * MvPolynomial.X 0 ^ 3 +
    MvPolynomial.C h * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
    MvPolynomial.C j * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
    MvPolynomial.C k * MvPolynomial.X 1 ^ 3

/-- Definitional unfolding of `cubicPolyU`. -/
theorem cubicPolyU_def (a b c d e f g h j k : ℝ) :
    cubicPolyU a b c d e f g h j k =
      MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0 +
        MvPolynomial.C c * MvPolynomial.X 1 + MvPolynomial.C d * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C e * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C f * MvPolynomial.X 1 ^ 2 + MvPolynomial.C g * MvPolynomial.X 0 ^ 3 +
        MvPolynomial.C h * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
        MvPolynomial.C j * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C k * MvPolynomial.X 1 ^ 3 := by rfl

/-- Evaluation of `cubicPolyU` at `v : Fin 2 → ℝ`. -/
@[simp]
theorem eval_cubicPolyU (a b c d e f g h j k : ℝ) (v : Fin 2 → ℝ) :
    MvPolynomial.eval v (cubicPolyU a b c d e f g h j k) =
      a + b * v 0 + c * v 1 + d * v 0 ^ 2 + e * v 0 * v 1 + f * v 1 ^ 2 +
        g * v 0 ^ 3 + h * v 0 ^ 2 * v 1 + j * v 0 * v 1 ^ 2 + k * v 1 ^ 3 := by
  simp [cubicPolyU_def]

/-- General two-variable third-degree polynomial
`A + B x + C y + D x² + E x y + F y² + G x³ + H x² y + J x y² + K y³`
for `\dot{y}` in Section 3.3. -/
noncomputable def cubicPolyV (A B C D E F G H J K : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C A + MvPolynomial.C B * MvPolynomial.X 0 + MvPolynomial.C C * MvPolynomial.X 1 +
    MvPolynomial.C D * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.C E * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C F * MvPolynomial.X 1 ^ 2 + MvPolynomial.C G * MvPolynomial.X 0 ^ 3 +
    MvPolynomial.C H * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
    MvPolynomial.C J * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
    MvPolynomial.C K * MvPolynomial.X 1 ^ 3

/-- Definitional unfolding of `cubicPolyV`. -/
theorem cubicPolyV_def (A B C D E F G H J K : ℝ) :
    cubicPolyV A B C D E F G H J K =
      MvPolynomial.C A + MvPolynomial.C B * MvPolynomial.X 0 +
        MvPolynomial.C C * MvPolynomial.X 1 + MvPolynomial.C D * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C E * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C F * MvPolynomial.X 1 ^ 2 + MvPolynomial.C G * MvPolynomial.X 0 ^ 3 +
        MvPolynomial.C H * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
        MvPolynomial.C J * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C K * MvPolynomial.X 1 ^ 3 := by rfl

/-- Evaluation of `cubicPolyV` at `v : Fin 2 → ℝ`. -/
@[simp]
theorem eval_cubicPolyV (A B C D E F G H J K : ℝ) (v : Fin 2 → ℝ) :
    MvPolynomial.eval v (cubicPolyV A B C D E F G H J K) =
      A + B * v 0 + C * v 1 + D * v 0 ^ 2 + E * v 0 * v 1 + F * v 1 ^ 2 +
        G * v 0 ^ 3 + H * v 0 ^ 2 * v 1 + J * v 0 * v 1 ^ 2 + K * v 1 ^ 3 := by
  simp [cubicPolyV_def]

private lemma coeff_cubicPolyU (a b c d e f g h j k : ℝ) (m : Fin 2 →₀ ℕ) :
    (cubicPolyU a b c d e f g h j k).coeff m =
      (if m 0 = 0 ∧ m 1 = 0 then a else 0) + (if m 0 = 1 ∧ m 1 = 0 then b else 0) +
      (if m 0 = 0 ∧ m 1 = 1 then c else 0) + (if m 0 = 2 ∧ m 1 = 0 then d else 0) +
      (if m 0 = 1 ∧ m 1 = 1 then e else 0) + (if m 0 = 0 ∧ m 1 = 2 then f else 0) +
      (if m 0 = 3 ∧ m 1 = 0 then g else 0) + (if m 0 = 2 ∧ m 1 = 1 then h else 0) +
      (if m 0 = 1 ∧ m 1 = 2 then j else 0) + (if m 0 = 0 ∧ m 1 = 3 then k else 0) := by
  rw [cubicPolyU_def]
  simp only [coeff_add_apply, MvPolynomial.coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
  have he := coeff_C_mul_X0_pow_mul_X1_pow e 1 1 m
  have hh := coeff_C_mul_X0_pow_mul_X1_pow h 2 1 m
  have hj := coeff_C_mul_X0_pow_mul_X1_pow j 1 2 m
  simp only [pow_one] at he hh hj
  rw [he, hh, hj]
  simp only [finsupp2_eq_iff, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]

private lemma pderiv0_cubicPolyU (a b c d e f g h j k : ℝ) :
    MvPolynomial.pderiv (0 : Fin 2) (cubicPolyU a b c d e f g h j k) =
      cubicPolyU b (2 * d) e (3 * g) (2 * h) j 0 0 0 0 := by
  rw [cubicPolyU_def, cubicPolyU_def]
  simp only [pow_two, pow_three, map_add, map_zero, zero_mul, add_zero, MvPolynomial.pderiv_C,
    MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), map_mul, map_ofNat]
  ring

private lemma pderiv1_cubicPolyU (a b c d e f g h j k : ℝ) :
    MvPolynomial.pderiv (1 : Fin 2) (cubicPolyU a b c d e f g h j k) =
      cubicPolyU c e (2 * f) h (2 * j) (3 * k) 0 0 0 0 := by
  rw [cubicPolyU_def, cubicPolyU_def]
  simp only [pow_two, pow_three, map_add, map_zero, zero_mul, add_zero, MvPolynomial.pderiv_C,
    MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), map_mul, map_ofNat]
  ring

/-- **Section 3.3 (Cauchy--Riemann condition for third-degree systems)**:
`(cubicPolyU a b c d e f g h j k, cubicPolyV A B C D E F G H J K)` satisfies
`SatisfiesCauchyRiemann2` if and only if the twelve coefficient relations of Section 3.3
hold. -/
theorem satisfiesCauchyRiemann2_cubic_iff
    (a b c d e f g h j k A B C D E F G H J K : ℝ) :
    SatisfiesCauchyRiemann2 (cubicPolyU a b c d e f g h j k)
        (cubicPolyV A B C D E F G H J K) ↔
      B = -c ∧ C = b ∧ D = -e / 2 ∧ E = 2 * d ∧ F = e / 2 ∧ f = -d ∧
        G = -h / 3 ∧ H = 3 * g ∧ J = h ∧ K = -g ∧ j = -3 * g ∧ k = -h / 3 := by
  have hV : cubicPolyV A B C D E F G H J K = cubicPolyU A B C D E F G H J K := rfl
  rw [satisfiesCauchyRiemann2_iff, hV, pderiv0_cubicPolyU, pderiv1_cubicPolyU,
    pderiv1_cubicPolyU, pderiv0_cubicPolyU]
  constructor
  · rintro ⟨h1, h2⟩
    have c100 : b = C := by simpa [coeff_cubicPolyU] using congrArg (·.coeff 0) h1
    have c110 : 2 * d = E := by
      simpa [coeff_cubicPolyU] using congrArg (·.coeff (Finsupp.single 0 1)) h1
    have c101 : e = 2 * F := by
      simpa [coeff_cubicPolyU] using congrArg (·.coeff (Finsupp.single 1 1)) h1
    have c120 : 3 * g = H := by
      simpa [coeff_cubicPolyU] using congrArg (·.coeff (Finsupp.single 0 2)) h1
    have c111 : h = J := by
      have h' := congrArg (fun p : MvPolynomial (Fin 2) ℝ ↦
        p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) h1
      simpa [coeff_cubicPolyU, Finsupp.coe_add, Pi.add_apply] using h'
    have c102 : j = 3 * K := by
      simpa [coeff_cubicPolyU] using congrArg (·.coeff (Finsupp.single 1 2)) h1
    have c200 : c = -B := by simpa [coeff_cubicPolyU] using congrArg (·.coeff 0) h2
    have c210 : e = -(2 * D) := by
      simpa [coeff_cubicPolyU] using congrArg (·.coeff (Finsupp.single 0 1)) h2
    have c201 : 2 * f = -E := by
      simpa [coeff_cubicPolyU] using congrArg (·.coeff (Finsupp.single 1 1)) h2
    have c220 : h = -(3 * G) := by
      simpa [coeff_cubicPolyU] using congrArg (·.coeff (Finsupp.single 0 2)) h2
    have c211 : 2 * j = -(2 * H) := by
      have h' := congrArg (fun p : MvPolynomial (Fin 2) ℝ ↦
        p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) h2
      simpa [coeff_cubicPolyU, Finsupp.coe_add, Pi.add_apply] using h'
    have c202 : 3 * k = -J := by
      simpa [coeff_cubicPolyU] using congrArg (·.coeff (Finsupp.single 1 2)) h2
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    constructor
    · congr 1 <;> ring
    · simp only [cubicPolyU_def, map_zero, zero_mul, add_zero,
        show (2 * (-d) : ℝ) = -(2 * d) by ring, show (2 * (-e / 2) : ℝ) = -e by ring,
        show (3 * (-J / 3) : ℝ) = -J by ring, show (2 * (-3 * g) : ℝ) = -(2 * (3 * g)) by ring,
        map_neg]
      ring

/-- Complex cubic polynomial
`z ↦ (g - i h / 3) z³ + (d - i e / 2) z² + (b - i c) z + (a + i A)`
corresponding to the third-degree Cauchy--Riemann system of Section 3.3 (repaired leading
coefficient `g - i h / 3`). -/
noncomputable def cubicComplexPoly (a A b c d e g h : ℝ) (z : ℂ) : ℂ :=
  ((g : ℂ) - ((h / 3 : ℝ) : ℂ) * I) * z ^ 3 +
    ((d : ℂ) - ((e / 2 : ℝ) : ℂ) * I) * z ^ 2 +
    ((b : ℂ) - (c : ℂ) * I) * z + ((a : ℂ) + (A : ℂ) * I)

/-- Definitional unfolding of `cubicComplexPoly`. -/
theorem cubicComplexPoly_def (a A b c d e g h : ℝ) (z : ℂ) :
    cubicComplexPoly a A b c d e g h z =
      ((g : ℂ) - ((h / 3 : ℝ) : ℂ) * I) * z ^ 3 +
        ((d : ℂ) - ((e / 2 : ℝ) : ℂ) * I) * z ^ 2 +
        ((b : ℂ) - (c : ℂ) * I) * z + ((a : ℂ) + (A : ℂ) * I) := by rfl

/-- Real and imaginary parts of `cubicComplexPoly` at `z = x + i y` coincide with the
Cauchy--Riemann cubic polynomial pair `(cubicPolyU, cubicPolyV)`. -/
theorem cubicComplexPoly_eq_eval (a A b c d e g h x y : ℝ) :
    cubicComplexPoly a A b c d e g h ((x : ℂ) + (y : ℂ) * I) =
      (MvPolynomial.eval ![x, y] (cubicPolyU a b c d e (-d) g h (-3 * g) (-h / 3)) : ℂ) +
        (MvPolynomial.eval ![x, y]
          (cubicPolyV A (-c) b (-e / 2) (2 * d) (e / 2) (-h / 3) (3 * g) h (-g)) : ℂ) * I := by
  apply Complex.ext <;> (simp [cubicComplexPoly_def, pow_succ]; ring)

/-- **Section 3.3 (repaired complex ODE reduction)**: `(x, y)` solves the third-degree
Cauchy--Riemann system `(eq:thirdCR)` at `t` if and only if `z = x + i y` solves the
repaired complex cubic ODE `\dot{z} = (g - i h/3) z³ + (d - i e/2) z² + (b - i c) z + (a + i A)`
at `t`. -/
theorem hasDerivAt_cubicComplex_iff (a A b c d e g h : ℝ) {x y : ℝ → ℝ} {t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ (x s : ℂ) + (y s : ℂ) * I)
        (((g : ℂ) - ((h / 3 : ℝ) : ℂ) * I) * ((x t : ℂ) + (y t : ℂ) * I) ^ 3 +
          ((d : ℂ) - ((e / 2 : ℝ) : ℂ) * I) * ((x t : ℂ) + (y t : ℂ) * I) ^ 2 +
          ((b : ℂ) - (c : ℂ) * I) * ((x t : ℂ) + (y t : ℂ) * I) +
          ((a : ℂ) + (A : ℂ) * I)) t ↔
      HasDerivAt x
          (a + b * x t + c * y t + d * x t ^ 2 + e * x t * y t - d * y t ^ 2 +
            g * x t ^ 3 + h * x t ^ 2 * y t - 3 * g * x t * y t ^ 2 - h / 3 * y t ^ 3) t ∧
        HasDerivAt y
          (A - c * x t + b * y t - e / 2 * x t ^ 2 + 2 * d * x t * y t + e / 2 * y t ^ 2 -
            h / 3 * x t ^ 3 + 3 * g * x t ^ 2 * y t + h * x t * y t ^ 2 - g * y t ^ 3) t := by
  have hrhs := cubicComplexPoly_eq_eval a A b c d e g h (x t) (y t)
  simp only [cubicComplexPoly_def, eval_cubicPolyU, eval_cubicPolyV, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hrhs
  have hrhs' :
      (((g : ℂ) - ((h / 3 : ℝ) : ℂ) * I) * ((x t : ℂ) + (y t : ℂ) * I) ^ 3 +
          ((d : ℂ) - ((e / 2 : ℝ) : ℂ) * I) * ((x t : ℂ) + (y t : ℂ) * I) ^ 2 +
          ((b : ℂ) - (c : ℂ) * I) * ((x t : ℂ) + (y t : ℂ) * I) + ((a : ℂ) + (A : ℂ) * I)) =
        ((a + b * x t + c * y t + d * x t ^ 2 + e * x t * y t - d * y t ^ 2 +
            g * x t ^ 3 + h * x t ^ 2 * y t - 3 * g * x t * y t ^ 2 -
            h / 3 * y t ^ 3 : ℝ) : ℂ) +
          ((A - c * x t + b * y t - e / 2 * x t ^ 2 + 2 * d * x t * y t + e / 2 * y t ^ 2 -
            h / 3 * x t ^ 3 + 3 * g * x t ^ 2 * y t + h * x t * y t ^ 2 -
            g * y t ^ 3 : ℝ) : ℂ) * I := by
    rw [hrhs]; congr 1 <;> [congr 1; congr 2] <;> ring
  rw [hrhs', hasDerivAt_complex_of_real_pair]

/-- **Section 3.3 (partial-fraction identity)**: for any `z, z₁, z₂, z₃ ∈ ℂ` with
`z ≠ z₁`, `z ≠ z₂`, `z ≠ z₃`,
`(z₂ - z₃)/(z - z₁) + (z₃ - z₁)/(z - z₂) + (z₁ - z₂)/(z - z₃) =
  (z₁ - z₂)(z₁ - z₃)(z₂ - z₃) / ((z - z₁)(z - z₂)(z - z₃))`. -/
theorem cubic_partial_fraction_identity {z z₁ z₂ z₃ : ℂ}
    (h₁ : z ≠ z₁) (h₂ : z ≠ z₂) (h₃ : z ≠ z₃) :
    (z₂ - z₃) / (z - z₁) + (z₃ - z₁) / (z - z₂) + (z₁ - z₂) / (z - z₃) =
      (z₁ - z₂) * (z₁ - z₃) * (z₂ - z₃) / ((z - z₁) * (z - z₂) * (z - z₃)) := by
  have hd₁ : z - z₁ ≠ 0 := sub_ne_zero.mpr h₁
  have hd₂ : z - z₂ ≠ 0 := sub_ne_zero.mpr h₂
  have hd₃ : z - z₃ ≠ 0 := sub_ne_zero.mpr h₃
  field_simp [hd₁, hd₂, hd₃]; ring

/-- **Section 3.3 (differential first integral)**: along any solution of
`\dot{z} = c₃ (z - z₁)(z - z₂)(z - z₃)` avoiding the roots `z₁, z₂, z₃`, the weighted
logarithmic-derivative combination equals the constant `(z₁ - z₂)(z₁ - z₃)(z₂ - z₃) c₃`. -/
theorem cubic_implicit_deriv_eq {z : ℝ → ℂ} {c₃ z₁ z₂ z₃ : ℂ} {t : ℝ}
    (hz : HasDerivAt z (c₃ * (z t - z₁) * (z t - z₂) * (z t - z₃)) t)
    (h₁ : z t ≠ z₁) (h₂ : z t ≠ z₂) (h₃ : z t ≠ z₃) :
    (z₂ - z₃) * deriv z t / (z t - z₁) + (z₃ - z₁) * deriv z t / (z t - z₂) +
        (z₁ - z₂) * deriv z t / (z t - z₃) =
      (z₁ - z₂) * (z₁ - z₃) * (z₂ - z₃) * c₃ := by
  have hd₁ : z t - z₁ ≠ 0 := sub_ne_zero.mpr h₁
  have hd₂ : z t - z₂ ≠ 0 := sub_ne_zero.mpr h₂
  have hd₃ : z t - z₃ ≠ 0 := sub_ne_zero.mpr h₃
  rw [hz.deriv]; field_simp [hd₁, hd₂, hd₃]; ring

/-- **Section 3.3 (integer-exponent differential identity)**: when `z₂ - z₃ = m₁`,
`z₃ - z₁ = m₂`, `z₁ - z₂ = m₃` (`mᵢ : ℤ`), the product
`Φ(s) = (z(s) - z₁)^{m₁} (z(s) - z₂)^{m₂} (z(s) - z₃)^{m₃}` satisfies
`\dot{Φ} = (z₁ - z₂)(z₁ - z₃)(z₂ - z₃) c₃ Φ` along `\dot{z} = c₃ (z - z₁)(z - z₂)(z - z₃)`. -/
theorem cubic_implicit_zpow_hasDerivAt {z : ℝ → ℂ} {c₃ z₁ z₂ z₃ : ℂ} {m₁ m₂ m₃ : ℤ} {t : ℝ}
    (hm₁ : z₂ - z₃ = (m₁ : ℂ)) (hm₂ : z₃ - z₁ = (m₂ : ℂ)) (hm₃ : z₁ - z₂ = (m₃ : ℂ))
    (hz : HasDerivAt z (c₃ * (z t - z₁) * (z t - z₂) * (z t - z₃)) t)
    (h₁ : z t ≠ z₁) (h₂ : z t ≠ z₂) (h₃ : z t ≠ z₃) :
    HasDerivAt
      (fun s ↦ (z s - z₁) ^ m₁ * (z s - z₂) ^ m₂ * (z s - z₃) ^ m₃)
      (((z₁ - z₂) * (z₁ - z₃) * (z₂ - z₃) * c₃) *
        ((z t - z₁) ^ m₁ * (z t - z₂) ^ m₂ * (z t - z₃) ^ m₃)) t := by
  have hd₁ : z t - z₁ ≠ 0 := sub_ne_zero.mpr h₁
  have hd₂ : z t - z₂ ≠ 0 := sub_ne_zero.mpr h₂
  have hd₃ : z t - z₃ ≠ 0 := sub_ne_zero.mpr h₃
  have hdz₁ : HasDerivAt (fun s ↦ (z s - z₁) ^ m₁)
      ((m₁ : ℂ) * (z t - z₁) ^ (m₁ - 1) * (c₃ * (z t - z₁) * (z t - z₂) * (z t - z₃))) t := by
    simpa only [Function.comp_def] using
      (hasDerivAt_zpow m₁ (z t - z₁) (Or.inl hd₁)).comp t (hz.sub_const z₁)
  have hdz₂ : HasDerivAt (fun s ↦ (z s - z₂) ^ m₂)
      ((m₂ : ℂ) * (z t - z₂) ^ (m₂ - 1) * (c₃ * (z t - z₁) * (z t - z₂) * (z t - z₃))) t := by
    simpa only [Function.comp_def] using
      (hasDerivAt_zpow m₂ (z t - z₂) (Or.inl hd₂)).comp t (hz.sub_const z₂)
  have hdz₃ : HasDerivAt (fun s ↦ (z s - z₃) ^ m₃)
      ((m₃ : ℂ) * (z t - z₃) ^ (m₃ - 1) * (c₃ * (z t - z₁) * (z t - z₂) * (z t - z₃))) t := by
    simpa only [Function.comp_def] using
      (hasDerivAt_zpow m₃ (z t - z₃) (Or.inl hd₃)).comp t (hz.sub_const z₃)
  have hzpow₁ : (z t - z₁) ^ (m₁ - 1) * (z t - z₁) = (z t - z₁) ^ m₁ := by
    rw [zpow_sub_one₀ hd₁, mul_assoc, inv_mul_cancel₀ hd₁, mul_one]
  have hzpow₂ : (z t - z₂) ^ (m₂ - 1) * (z t - z₂) = (z t - z₂) ^ m₂ := by
    rw [zpow_sub_one₀ hd₂, mul_assoc, inv_mul_cancel₀ hd₂, mul_one]
  have hzpow₃ : (z t - z₃) ^ (m₃ - 1) * (z t - z₃) = (z t - z₃) ^ m₃ := by
    rw [zpow_sub_one₀ hd₃, mul_assoc, inv_mul_cancel₀ hd₃, mul_one]
  convert (hdz₁.mul hdz₂).mul hdz₃ using 1
  dsimp only [Pi.mul_apply]
  have hnum : (z₁ - z₂) * (z₁ - z₃) * (z₂ - z₃) =
      (m₁ : ℂ) * (z t - z₂) * (z t - z₃) + (m₂ : ℂ) * (z t - z₁) * (z t - z₃) +
        (m₃ : ℂ) * (z t - z₁) * (z t - z₂) := by
    rw [← hm₁, ← hm₂, ← hm₃]; ring
  rw [hnum, ← hzpow₁, ← hzpow₂, ← hzpow₃]
  ring

/-- **Section 3.3 (repaired implicit exponential solution, integer root differences)**:
when `z₂ - z₃ = m₁`, `z₃ - z₁ = m₂`, `z₁ - z₂ = m₃` (`mᵢ : ℤ`) and `z` solves
`\dot{z} = c₃ (z - z₁)(z - z₂)(z - z₃)` avoiding `z₁, z₂, z₃` on `uIcc 0 t`, then
`(z(t) - z₁)^{m₁} (z(t) - z₂)^{m₂} (z(t) - z₃)^{m₃} =
  (z(0) - z₁)^{m₁} (z(0) - z₂)^{m₂} (z(0) - z₃)^{m₃} exp((z₁ - z₂)(z₁ - z₃)(z₂ - z₃) c₃ t)`. -/
theorem cubic_implicit_exp_of_int {z : ℝ → ℂ} {c₃ z₁ z₂ z₃ : ℂ} {m₁ m₂ m₃ : ℤ} {t : ℝ}
    (hm₁ : z₂ - z₃ = (m₁ : ℂ)) (hm₂ : z₃ - z₁ = (m₂ : ℂ)) (hm₃ : z₁ - z₂ = (m₃ : ℂ))
    (hz : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt z (c₃ * (z s - z₁) * (z s - z₂) * (z s - z₃)) s)
    (h₁ : ∀ s ∈ Set.uIcc (0 : ℝ) t, z s ≠ z₁)
    (h₂ : ∀ s ∈ Set.uIcc (0 : ℝ) t, z s ≠ z₂)
    (h₃ : ∀ s ∈ Set.uIcc (0 : ℝ) t, z s ≠ z₃) :
    (z t - z₁) ^ m₁ * (z t - z₂) ^ m₂ * (z t - z₃) ^ m₃ =
      (z 0 - z₁) ^ m₁ * (z 0 - z₂) ^ m₂ * (z 0 - z₃) ^ m₃ *
        Complex.exp ((z₁ - z₂) * (z₁ - z₃) * (z₂ - z₃) * c₃ * (t : ℂ)) := by
  set μ : ℂ := (z₁ - z₂) * (z₁ - z₃) * (z₂ - z₃) * c₃
  set Φ : ℝ → ℂ := fun s ↦ (z s - z₁) ^ m₁ * (z s - z₂) ^ m₂ * (z s - z₃) ^ m₃
  have hconst : Φ t * Complex.exp (-μ * (t : ℂ)) = Φ 0 * Complex.exp (-μ * (0 : ℝ)) := by
    refine is_const_uIcc_of_hasDerivAt_zero (g := fun s ↦ Φ s * Complex.exp (-μ * (s : ℂ)))
      (fun u hu ↦ ?_)
    have hΦ := cubic_implicit_zpow_hasDerivAt hm₁ hm₂ hm₃ (hz u hu) (h₁ u hu) (h₂ u hu) (h₃ u hu)
    convert hΦ.mul (hasDerivAt_complex_exp_mul (-μ) u) using 1; ring
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hconst
  calc
    Φ t = (Φ t * Complex.exp (-μ * (t : ℂ))) * Complex.exp (μ * (t : ℂ)) := by
      rw [mul_assoc, ← Complex.exp_add]; simp [neg_mul]
    _ = Φ 0 * Complex.exp (μ * (t : ℂ)) := by rw [hconst]

/-- **Section 3.3 (logarithmic first integral on the slit plane)**: when `z(t) - zᵢ` lie in
`Complex.slitPlane`, the weighted complex logarithm has derivative
`(z₁ - z₂)(z₁ - z₃)(z₂ - z₃) c₃` along `\dot{z} = c₃ (z - z₁)(z - z₂)(z - z₃)`. -/
theorem cubic_implicit_log_hasDerivAt {z : ℝ → ℂ} {c₃ z₁ z₂ z₃ : ℂ} {t : ℝ}
    (hz : HasDerivAt z (c₃ * (z t - z₁) * (z t - z₂) * (z t - z₃)) t)
    (h₁ : z t - z₁ ∈ Complex.slitPlane) (h₂ : z t - z₂ ∈ Complex.slitPlane)
    (h₃ : z t - z₃ ∈ Complex.slitPlane) :
    HasDerivAt
      (fun s ↦ (z₂ - z₃) * Complex.log (z s - z₁) + (z₃ - z₁) * Complex.log (z s - z₂) +
        (z₁ - z₂) * Complex.log (z s - z₃))
      ((z₁ - z₂) * (z₁ - z₃) * (z₂ - z₃) * c₃) t := by
  have hl₁ := ((hz.sub_const z₁).clog_real h₁).const_mul (z₂ - z₃)
  have hl₂ := ((hz.sub_const z₂).clog_real h₂).const_mul (z₃ - z₁)
  have hl₃ := ((hz.sub_const z₃).clog_real h₃).const_mul (z₁ - z₂)
  have hd₁ : z t - z₁ ≠ 0 := Complex.slitPlane_ne_zero h₁
  have hd₂ : z t - z₂ ≠ 0 := Complex.slitPlane_ne_zero h₂
  have hd₃ : z t - z₃ ≠ 0 := Complex.slitPlane_ne_zero h₃
  convert (hl₁.add hl₂).add hl₃ using 1
  field_simp [hd₁, hd₂, hd₃]; ring

/-- **Section 3.3 (repaired implicit exponential solution, general complex roots)**:
along any solution of `\dot{z} = c₃ (z - z₁)(z - z₂)(z - z₃)` with `z(s) - zᵢ ∈ slitPlane`
on `uIcc 0 t`, the complex-power product satisfies
`(z(t) - z₁)^{z₂ - z₃} (z(t) - z₂)^{z₃ - z₁} (z(t) - z₃)^{z₁ - z₂} =
  (z(0) - z₁)^{z₂ - z₃} (z(0) - z₂)^{z₃ - z₁} (z(0) - z₃)^{z₁ - z₂}
    exp((z₁ - z₂)(z₁ - z₃)(z₂ - z₃) c₃ t)`. -/
theorem cubic_implicit_cpow_exp {z : ℝ → ℂ} {c₃ z₁ z₂ z₃ : ℂ} {t : ℝ}
    (hz : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt z (c₃ * (z s - z₁) * (z s - z₂) * (z s - z₃)) s)
    (h₁ : ∀ s ∈ Set.uIcc (0 : ℝ) t, z s - z₁ ∈ Complex.slitPlane)
    (h₂ : ∀ s ∈ Set.uIcc (0 : ℝ) t, z s - z₂ ∈ Complex.slitPlane)
    (h₃ : ∀ s ∈ Set.uIcc (0 : ℝ) t, z s - z₃ ∈ Complex.slitPlane) :
    (z t - z₁) ^ (z₂ - z₃) * (z t - z₂) ^ (z₃ - z₁) * (z t - z₃) ^ (z₁ - z₂) =
      (z 0 - z₁) ^ (z₂ - z₃) * (z 0 - z₂) ^ (z₃ - z₁) * (z 0 - z₃) ^ (z₁ - z₂) *
        Complex.exp ((z₁ - z₂) * (z₁ - z₃) * (z₂ - z₃) * c₃ * (t : ℂ)) := by
  set μ : ℂ := (z₁ - z₂) * (z₁ - z₃) * (z₂ - z₃) * c₃
  set L : ℝ → ℂ := fun s ↦
    (z₂ - z₃) * Complex.log (z s - z₁) + (z₃ - z₁) * Complex.log (z s - z₂) +
      (z₁ - z₂) * Complex.log (z s - z₃)
  have hconst : L t - μ * (t : ℂ) = L 0 - μ * (0 : ℝ) := by
    refine is_const_uIcc_of_hasDerivAt_zero (g := fun s ↦ L s - μ * (s : ℂ)) (fun u hu ↦ ?_)
    have hL := cubic_implicit_log_hasDerivAt (hz u hu) (h₁ u hu) (h₂ u hu) (h₃ u hu)
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
    have hlin : HasDerivAt (fun s : ℝ ↦ μ * (s : ℂ)) μ u := by
      simpa only [mul_one] using h1.const_mul μ
    convert hL.sub hlin using 1; ring
  simp only [Complex.ofReal_zero, mul_zero, sub_zero] at hconst
  have hLt : L t = L 0 + μ * (t : ℂ) := by linear_combination hconst
  have hexp := congrArg Complex.exp hLt
  have hne : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      Complex.exp (L s) =
        (z s - z₁) ^ (z₂ - z₃) * (z s - z₂) ^ (z₃ - z₁) * (z s - z₃) ^ (z₁ - z₂) := by
    intro s hs
    simp only [L, Complex.exp_add,
      Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (h₁ s hs)),
      Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (h₂ s hs)),
      Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (h₃ s hs)), mul_comm]
  rw [hne t Set.right_mem_uIcc, Complex.exp_add, hne 0 Set.left_mem_uIcc] at hexp
  exact hexp

/-- **Section 3.3 (kinetic characterization)**: the third-degree two-variable Cauchy--Riemann
polynomial system has no negative cross-effects if and only if
`0 ≤ a`, `0 ≤ A`, `c = 0`, `d ≤ 0`, `e ≤ 0`, and `h ≤ 0` (leaving `b` and `g` unconstrained). -/
theorem hasNoNegativeCrossEffect_cubicCR_iff (a A b c d e g h : ℝ) :
    HasNoNegativeCrossEffect
        ![cubicPolyU a b c d e (-d) g h (-3 * g) (-h / 3),
          cubicPolyV A (-c) b (-e / 2) (2 * d) (e / 2) (-h / 3) (3 * g) h (-g)] ↔
      0 ≤ a ∧ 0 ≤ A ∧ c = 0 ∧ d ≤ 0 ∧ e ≤ 0 ∧ h ≤ 0 := by
  rw [hasNoNegativeCrossEffect_iff]
  have hV : cubicPolyV A (-c) b (-e / 2) (2 * d) (e / 2) (-h / 3) (3 * g) h (-g) =
      cubicPolyU A (-c) b (-e / 2) (2 * d) (e / 2) (-h / 3) (3 * g) h (-g) := rfl
  constructor
  · intro hcr
    have ha : 0 ≤ a := by simpa [coeff_cubicPolyU] using hcr 0 0 rfl
    have hA : 0 ≤ A := by simpa [hV, coeff_cubicPolyU] using hcr 1 0 rfl
    have hc1 : 0 ≤ c := by simpa [coeff_cubicPolyU] using hcr 0 (Finsupp.single 1 1) (by simp)
    have hc2 : c ≤ 0 := by
      simpa [hV, coeff_cubicPolyU] using hcr 1 (Finsupp.single 0 1) (by simp)
    have hd : d ≤ 0 := by simpa [coeff_cubicPolyU] using hcr 0 (Finsupp.single 1 2) (by simp)
    have he : 0 ≤ -e / 2 := by
      simpa [hV, coeff_cubicPolyU] using hcr 1 (Finsupp.single 0 2) (by simp)
    have hh : 0 ≤ -h / 3 := by
      simpa [coeff_cubicPolyU] using hcr 0 (Finsupp.single 1 3) (by simp)
    exact ⟨ha, hA, le_antisymm hc2 hc1, hd, by linarith, by linarith⟩
  · rintro ⟨ha, hA, rfl, hd, he, hh⟩ i m hm
    fin_cases i
    · change 0 ≤ (cubicPolyU a b 0 d e (-d) g h (-3 * g) (-h / 3)).coeff m
      have hm0 : m 0 = 0 := hm
      simp only [coeff_cubicPolyU, hm0, zero_ne_one, (by norm_num : (0 : ℕ) ≠ 2),
        (by norm_num : (0 : ℕ) ≠ 3), false_and, ↓reduceIte]
      split_ifs <;> linarith
    · change 0 ≤ (cubicPolyV A (-0) b (-e / 2) (2 * d) (e / 2) (-h / 3) (3 * g) h (-g)).coeff m
      have hm1 : m 1 = 0 := hm
      rw [hV]
      simp only [coeff_cubicPolyU, hm1, zero_ne_one, (by norm_num : (0 : ℕ) ≠ 2),
        (by norm_num : (0 : ℕ) ≠ 3), and_false, ↓reduceIte]
      split_ifs <;> linarith

/-! ## Appendix Section 6.4: Third-Degree Examples, Triple-Root Proposition, and Remark -/

/-- **Appendix Section 6.4, Example 1 (algebraic identity)**: real and imaginary parts of
`(z - 2)³` for `z = x + i y` match Eq. `(eq:third01)`. -/
theorem thirdEx1_complex_eq (x y : ℝ) :
    (((x : ℂ) + (y : ℂ) * I) - 2) ^ 3 =
      ((-8 + 12 * x - 6 * x ^ 2 + 6 * y ^ 2 + x ^ 3 - 3 * x * y ^ 2 : ℝ) : ℂ) +
        ((12 * y - 12 * x * y + 3 * x ^ 2 * y - y ^ 3 : ℝ) : ℂ) * I := by
  apply Complex.ext <;> (simp [pow_succ]; ring)

/-- Explicit `x`-component `x(t) = 2` for Appendix Section 6.4, Example 1 (`eq:third01`). -/
def thirdEx1X (_t : ℝ) : ℝ := 2

/-- Definitional unfolding of `thirdEx1X`. -/
theorem thirdEx1X_def : thirdEx1X = fun _ ↦ 2 := by rfl

/-- Evaluation of `thirdEx1X`. -/
@[simp]
theorem thirdEx1X_apply (t : ℝ) : thirdEx1X t = 2 := by rfl

/-- Initial value `thirdEx1X 0 = 2`. -/
theorem thirdEx1X_zero : thirdEx1X 0 = 2 := by rfl

/-- Explicit `y`-component `y(t) = 1 / √(1 + 2 t)` for Appendix Section 6.4, Example 1
(`eq:third01`). -/
noncomputable def thirdEx1Y (t : ℝ) : ℝ := 1 / Real.sqrt (1 + 2 * t)

/-- Definitional unfolding of `thirdEx1Y`. -/
theorem thirdEx1Y_def : thirdEx1Y = fun t ↦ 1 / Real.sqrt (1 + 2 * t) := by rfl

/-- Evaluation of `thirdEx1Y`. -/
@[simp]
theorem thirdEx1Y_apply (t : ℝ) : thirdEx1Y t = 1 / Real.sqrt (1 + 2 * t) := by rfl

/-- Initial value `thirdEx1Y 0 = 1`. -/
theorem thirdEx1Y_zero : thirdEx1Y 0 = 1 := by simp

/-- **Appendix Section 6.4, Example 1 (real ODE verification)**: `(thirdEx1X, thirdEx1Y)`
solves Eq. `(eq:third01)` for every `t > -1 / 2`. -/
theorem hasDerivAt_thirdEx1 {t : ℝ} (ht : -1 / 2 < t) :
    HasDerivAt thirdEx1X
        (-8 + 12 * thirdEx1X t - 6 * thirdEx1X t ^ 2 + 6 * thirdEx1Y t ^ 2 +
          thirdEx1X t ^ 3 - 3 * thirdEx1X t * thirdEx1Y t ^ 2) t ∧
      HasDerivAt thirdEx1Y
        (12 * thirdEx1Y t - 12 * thirdEx1X t * thirdEx1Y t +
          3 * thirdEx1X t ^ 2 * thirdEx1Y t - thirdEx1Y t ^ 3) t := by
  have hu : 0 < 1 + 2 * t := by linarith
  have hs : Real.sqrt (1 + 2 * t) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  constructor
  · have hzero : (-8 + 12 * thirdEx1X t - 6 * thirdEx1X t ^ 2 + 6 * thirdEx1Y t ^ 2 +
        thirdEx1X t ^ 3 - 3 * thirdEx1X t * thirdEx1Y t ^ 2) = 0 := by simp; ring
    rw [hzero]
    exact hasDerivAt_const t (2 : ℝ)
  · have hlin : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s) 2 t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (2 : ℝ)).const_add (1 : ℝ)
    have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + 2 * s))
        (1 / (2 * Real.sqrt (1 + 2 * t)) * 2) t :=
      (Real.hasDerivAt_sqrt hu.ne').comp t hlin
    have hinv : HasDerivAt thirdEx1Y
        (-(1 / (2 * Real.sqrt (1 + 2 * t)) * 2) / Real.sqrt (1 + 2 * t) ^ 2) t := by
      convert hsqrt.inv hs using 1
      ext s; simp [one_div]
    convert hinv using 1
    simp only [thirdEx1X_apply, thirdEx1Y_apply]
    field_simp [hs]; ring

/-- **Appendix Section 6.4, Example 1 (complex ODE verification)**:
`z(t) = thirdEx1X t + i thirdEx1Y t` solves `\dot{z} = (z - 2)³` for every `t > -1 / 2`. -/
theorem hasDerivAt_thirdEx1_complex {t : ℝ} (ht : -1 / 2 < t) :
    HasDerivAt (fun s : ℝ ↦ (thirdEx1X s : ℂ) + (thirdEx1Y s : ℂ) * I)
      ((((thirdEx1X t : ℂ) + (thirdEx1Y t : ℂ) * I) - 2) ^ 3) t := by
  rw [thirdEx1_complex_eq, hasDerivAt_complex_of_real_pair]
  exact hasDerivAt_thirdEx1 ht

/-- **Appendix Section 6.4, Example 2 (algebraic identity)**: real and imaginary parts of
`(z - i)³` for `z = x + i y` match Eq. `(eq:third02)`. -/
theorem thirdEx2_complex_eq (x y : ℝ) :
    (((x : ℂ) + (y : ℂ) * I) - I) ^ 3 =
      ((-3 * x + 6 * x * y + x ^ 3 - 3 * x * y ^ 2 : ℝ) : ℂ) +
        ((1 - 3 * y - 3 * x ^ 2 + 3 * y ^ 2 + 3 * x ^ 2 * y - y ^ 3 : ℝ) : ℂ) * I := by
  apply Complex.ext <;> (simp [pow_succ]; ring)

/-- Explicit `x`-component `x(t) = 2 / √(1 - 8 t)` for the repaired Example 2 IVP
(`x(0) = 2, y(0) = 1`). -/
noncomputable def thirdEx2X (t : ℝ) : ℝ := 2 / Real.sqrt (1 - 8 * t)

/-- Definitional unfolding of `thirdEx2X`. -/
theorem thirdEx2X_def : thirdEx2X = fun t ↦ 2 / Real.sqrt (1 - 8 * t) := by rfl

/-- Evaluation of `thirdEx2X`. -/
@[simp]
theorem thirdEx2X_apply (t : ℝ) : thirdEx2X t = 2 / Real.sqrt (1 - 8 * t) := by rfl

/-- Initial value `thirdEx2X 0 = 2`. -/
theorem thirdEx2X_zero : thirdEx2X 0 = 2 := by simp

/-- Explicit `y`-component `y(t) = 1` for the repaired Example 2 IVP (`x(0) = 2, y(0) = 1`). -/
def thirdEx2Y (_t : ℝ) : ℝ := 1

/-- Definitional unfolding of `thirdEx2Y`. -/
theorem thirdEx2Y_def : thirdEx2Y = fun _ ↦ 1 := by rfl

/-- Evaluation of `thirdEx2Y`. -/
@[simp]
theorem thirdEx2Y_apply (t : ℝ) : thirdEx2Y t = 1 := by rfl

/-- Initial value `thirdEx2Y 0 = 1`. -/
theorem thirdEx2Y_zero : thirdEx2Y 0 = 1 := by rfl

/-- **Appendix Section 6.4, Example 2 (repaired real ODE verification)**:
`(thirdEx2X, thirdEx2Y)` solves Eq. `(eq:third02)` with `x(0) = 2, y(0) = 1` for all
`t < 1 / 8`. -/
theorem hasDerivAt_thirdEx2 {t : ℝ} (ht : t < 1 / 8) :
    HasDerivAt thirdEx2X
        (-3 * thirdEx2X t + 6 * thirdEx2X t * thirdEx2Y t +
          thirdEx2X t ^ 3 - 3 * thirdEx2X t * thirdEx2Y t ^ 2) t ∧
      HasDerivAt thirdEx2Y
        (1 - 3 * thirdEx2Y t - 3 * thirdEx2X t ^ 2 + 3 * thirdEx2Y t ^ 2 +
          3 * thirdEx2X t ^ 2 * thirdEx2Y t - thirdEx2Y t ^ 3) t := by
  have hu : 0 < 1 - 8 * t := by linarith
  have hs : Real.sqrt (1 - 8 * t) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  constructor
  · have hlin : HasDerivAt (fun s : ℝ ↦ 1 - 8 * s) (-8) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (8 : ℝ)).const_sub (1 : ℝ)
    have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - 8 * s))
        (1 / (2 * Real.sqrt (1 - 8 * t)) * (-8)) t :=
      (Real.hasDerivAt_sqrt hu.ne').comp t hlin
    have hinv : HasDerivAt thirdEx2X
        (2 * (-(1 / (2 * Real.sqrt (1 - 8 * t)) * (-8)) / Real.sqrt (1 - 8 * t) ^ 2)) t := by
      convert (hsqrt.inv hs).const_mul (2 : ℝ) using 1
      ext s; simp [div_eq_mul_inv]
    convert hinv using 1
    simp only [thirdEx2X_apply, thirdEx2Y_apply]
    field_simp [hs]; ring
  · have hzero : (1 - 3 * thirdEx2Y t - 3 * thirdEx2X t ^ 2 + 3 * thirdEx2Y t ^ 2 +
        3 * thirdEx2X t ^ 2 * thirdEx2Y t - thirdEx2Y t ^ 3) = 0 := by simp; ring
    rw [hzero]
    exact hasDerivAt_const t (1 : ℝ)

/-- **Appendix Section 6.4, Example 2 (repaired complex ODE verification)**:
`z(t) = thirdEx2X t + i thirdEx2Y t` solves `\dot{z} = (z - i)³` for every `t < 1 / 8`. -/
theorem hasDerivAt_thirdEx2_complex {t : ℝ} (ht : t < 1 / 8) :
    HasDerivAt (fun s : ℝ ↦ (thirdEx2X s : ℂ) + (thirdEx2Y s : ℂ) * I)
      ((((thirdEx2X t : ℂ) + (thirdEx2Y t : ℂ) * I) - I) ^ 3) t := by
  rw [thirdEx2_complex_eq, hasDerivAt_complex_of_real_pair]
  exact hasDerivAt_thirdEx2 ht

/-- **Appendix Section 6.4, Example 2 (global implicit relation for the stated IVP)**:
any global solution `z : ℝ → ℂ` of `\dot{z} = (z - i)³` with `z(0) = 1 + 2 i` and
`∀ t, z(t) ≠ i` satisfies `(z(t) - i)² (4 t + i) = -2` for all `t ∈ ℝ`. -/
theorem thirdEx2_stated_ivp_implicit {z : ℝ → ℂ} (hz0 : z 0 = 1 + 2 * I)
    (hne : ∀ t : ℝ, z t ≠ I) (hd : ∀ t : ℝ, HasDerivAt z ((z t - I) ^ 3) t) (t : ℝ) :
    (z t - I) ^ 2 * (4 * (t : ℂ) + I) = -2 := by
  set g : ℝ → ℂ := fun s ↦ ((z s - I) ^ 2)⁻¹ + 2 * (s : ℂ)
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hw : z s - I ≠ 0 := sub_ne_zero.mpr (hne s)
    have hsq : HasDerivAt (fun u ↦ (z u - I) ^ 2) (2 * (z s - I) ^ 4) s := by
      convert ((hd s).sub_const I).pow 2 using 1; ring
    have hinv : HasDerivAt (fun u ↦ ((z u - I) ^ 2)⁻¹) (-2) s := by
      convert hsq.inv (pow_ne_zero 2 hw) using 1; field_simp [hw]
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 s := (hasDerivAt_id s).ofReal_comp
    have hlin : HasDerivAt (fun u : ℝ ↦ 2 * (u : ℂ)) 2 s := by
      simpa only [mul_one] using h1.const_mul (2 : ℂ)
    convert hinv.add hlin using 1; ring
  have hconst : g t = g 0 := is_const_uIcc_of_hasDerivAt_zero (fun u _ ↦ hg u)
  have hg0 : g 0 = (2 * I)⁻¹ := by
    have hinit : (z 0 - I) ^ 2 = 2 * I := by
      rw [hz0]; apply Complex.ext <;> (simp [sq]; ring)
    simp [g, hinit]
  have hwt : (z t - I) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (hne t))
  have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [hg0] at hconst
  have hmul : (1 + 2 * (t : ℂ) * (z t - I) ^ 2) * (2 * I) = (z t - I) ^ 2 := by
    have h := congrArg (fun w ↦ w * (z t - I) ^ 2 * (2 * I)) hconst
    dsimp only [g] at h
    rw [add_mul, inv_mul_cancel₀ hwt, mul_assoc ((2 * I)⁻¹), mul_comm ((z t - I) ^ 2),
      ← mul_assoc ((2 * I)⁻¹), inv_mul_cancel₀ h2I, one_mul] at h
    linear_combination h
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  linear_combination -I * hmul + (2 + 4 * (t : ℂ) * (z t - I) ^ 2) * hI2

/-- Real part polynomial of `(z - (a + i b))³` in `MvPolynomial (Fin 2) ℝ`
(Appendix Section 6.4 Proposition). -/
noncomputable def tripleRootPolyU (a b : ℝ) : MvPolynomial (Fin 2) ℝ :=
  cubicPolyU (-a ^ 3 + 3 * a * b ^ 2) (3 * (a ^ 2 - b ^ 2)) (-6 * a * b)
    (-3 * a) (6 * b) (3 * a) 1 0 (-3) 0

/-- Definitional unfolding of `tripleRootPolyU`. -/
theorem tripleRootPolyU_def (a b : ℝ) :
    tripleRootPolyU a b =
      cubicPolyU (-a ^ 3 + 3 * a * b ^ 2) (3 * (a ^ 2 - b ^ 2)) (-6 * a * b)
        (-3 * a) (6 * b) (3 * a) 1 0 (-3) 0 := by rfl

/-- Evaluation of `tripleRootPolyU`. -/
@[simp]
theorem eval_tripleRootPolyU (a b : ℝ) (v : Fin 2 → ℝ) :
    MvPolynomial.eval v (tripleRootPolyU a b) =
      -a ^ 3 + 3 * a * b ^ 2 + 3 * (a ^ 2 - b ^ 2) * v 0 - 6 * a * b * v 1 -
        3 * a * v 0 ^ 2 + 6 * b * v 0 * v 1 + 3 * a * v 1 ^ 2 +
        v 0 ^ 3 - 3 * v 0 * v 1 ^ 2 := by
  simp only [tripleRootPolyU_def, eval_cubicPolyU]; ring

/-- Imaginary part polynomial of `(z - (a + i b))³` in `MvPolynomial (Fin 2) ℝ`
(Appendix Section 6.4 Proposition). -/
noncomputable def tripleRootPolyV (a b : ℝ) : MvPolynomial (Fin 2) ℝ :=
  cubicPolyV (-3 * a ^ 2 * b + b ^ 3) (6 * a * b) (3 * (a ^ 2 - b ^ 2))
    (-3 * b) (-6 * a) (3 * b) 0 3 0 (-1)

/-- Definitional unfolding of `tripleRootPolyV`. -/
theorem tripleRootPolyV_def (a b : ℝ) :
    tripleRootPolyV a b =
      cubicPolyV (-3 * a ^ 2 * b + b ^ 3) (6 * a * b) (3 * (a ^ 2 - b ^ 2))
        (-3 * b) (-6 * a) (3 * b) 0 3 0 (-1) := by rfl

/-- Evaluation of `tripleRootPolyV`. -/
@[simp]
theorem eval_tripleRootPolyV (a b : ℝ) (v : Fin 2 → ℝ) :
    MvPolynomial.eval v (tripleRootPolyV a b) =
      -3 * a ^ 2 * b + b ^ 3 + 6 * a * b * v 0 + 3 * (a ^ 2 - b ^ 2) * v 1 -
        3 * b * v 0 ^ 2 - 6 * a * v 0 * v 1 + 3 * b * v 1 ^ 2 +
        3 * v 0 ^ 2 * v 1 - v 1 ^ 3 := by
  simp only [tripleRootPolyV_def, eval_cubicPolyV]; ring

/-- **Appendix Section 6.4 Proposition (complex expansion)**: `(z - (a + i b))³` at
`z = x + i y` has real part `tripleRootPolyU a b` and imaginary part `tripleRootPolyV a b`. -/
theorem tripleRoot_complex_eq (a b x y : ℝ) :
    (((x : ℂ) + (y : ℂ) * I) - ((a : ℂ) + (b : ℂ) * I)) ^ 3 =
      (MvPolynomial.eval ![x, y] (tripleRootPolyU a b) : ℂ) +
        (MvPolynomial.eval ![x, y] (tripleRootPolyV a b) : ℂ) * I := by
  apply Complex.ext <;> (simp [pow_succ]; ring)

/-- **Appendix Section 6.4 Proposition**: for every `a, b ∈ ℝ` with `a² + b² ≠ 0`, the real
system associated with `\dot{z} = (z - a - i b)³` necessarily has negative cross-effects. -/
theorem not_hasNoNegativeCrossEffect_tripleRoot {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) :
    ¬ HasNoNegativeCrossEffect ![tripleRootPolyU a b, tripleRootPolyV a b] := by
  intro hkin
  have hU : tripleRootPolyU a b =
      cubicPolyU (-a ^ 3 + 3 * a * b ^ 2) (3 * (a ^ 2 - b ^ 2)) (-6 * a * b)
        (-3 * a) (6 * b) (-(-3 * a)) 1 0 (-3 * 1) (-0 / 3) := by
    rw [tripleRootPolyU_def]
    have h1 : -(-3 * a) = 3 * a := by ring
    rw [h1]; norm_num
  have hV : tripleRootPolyV a b =
      cubicPolyV (-3 * a ^ 2 * b + b ^ 3) (-(-6 * a * b)) (3 * (a ^ 2 - b ^ 2))
        (-(6 * b) / 2) (2 * (-3 * a)) (6 * b / 2) (-0 / 3) (3 * 1) 0 (-1) := by
    rw [tripleRootPolyV_def]
    have h1 : -(-6 * a * b) = 6 * a * b := by ring
    have h2 : -(6 * b) / 2 = -3 * b := by ring
    have h3 : 2 * (-3 * a) = -6 * a := by ring
    have h4 : 6 * b / 2 = 3 * b := by ring
    rw [h1, h2, h3, h4]; norm_num
  rw [hU, hV] at hkin
  rcases (hasNoNegativeCrossEffect_cubicCR_iff _ _ _ _ _ _ _ _).mp hkin with
    ⟨ha0, hA0, h6ab, ha_nonneg, hb_nonpos, _⟩
  rcases mul_eq_zero.mp (by linarith : a * b = 0) with rfl | rfl
  · have hb0 : b = 0 := by
      by_contra hb
      have hlt : b < 0 := lt_of_le_of_ne (by linarith) hb
      have hsq : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      have h3 : b ^ 3 = b * b ^ 2 := by ring
      nlinarith
    exact hab (by simp [hb0])
  · have ha0' : a = 0 := by
      by_contra ha
      have hlt : 0 < a := lt_of_le_of_ne (by linarith) (Ne.symm ha)
      have hsq : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      have h3 : a ^ 3 = a * a ^ 2 := by ring
      nlinarith
    exact hab (by simp [ha0'])

/-- **Appendix Section 6.4 Remark (factorization identity)**: for `z = x + i y`,
`(z - 1)(z - i)(z - i - 1)` has real part `1 - 3 y - 2 x² + 4 x y + 2 y² + x³ - 3 x y²`
and imaginary part `-1 + 3 x - 2 x² - 4 x y + 2 y² + 3 x² y - y³`. -/
theorem remark_cubic_factorization (x y : ℝ) :
    (((x : ℂ) + (y : ℂ) * I) - 1) * (((x : ℂ) + (y : ℂ) * I) - I) *
        (((x : ℂ) + (y : ℂ) * I) - I - 1) =
      ((1 - 3 * y - 2 * x ^ 2 + 4 * x * y + 2 * y ^ 2 + x ^ 3 - 3 * x * y ^ 2 : ℝ) : ℂ) +
        ((-1 + 3 * x - 2 * x ^ 2 - 4 * x * y + 2 * y ^ 2 +
          3 * x ^ 2 * y - y ^ 3 : ℝ) : ℂ) * I := by
  apply Complex.ext <;> (simp [pow_succ]; ring)

/-- **Appendix Section 6.4 Remark (ODE equivalence)**: `(x, y)` solves the cubic real system
of the Appendix Remark at `t` if and only if `z = x + i y` solves
`\dot{z} = (z - 1)(z - i)(z - i - 1)` at `t`. -/
theorem hasDerivAt_remark_cubic_iff {x y : ℝ → ℝ} {t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ (x s : ℂ) + (y s : ℂ) * I)
        ((((x t : ℂ) + (y t : ℂ) * I) - 1) * (((x t : ℂ) + (y t : ℂ) * I) - I) *
          (((x t : ℂ) + (y t : ℂ) * I) - I - 1)) t ↔
      HasDerivAt x
          (1 - 3 * y t - 2 * x t ^ 2 + 4 * x t * y t + 2 * y t ^ 2 +
            x t ^ 3 - 3 * x t * y t ^ 2) t ∧
        HasDerivAt y
          (-1 + 3 * x t - 2 * x t ^ 2 - 4 * x t * y t + 2 * y t ^ 2 +
            3 * x t ^ 2 * y t - y t ^ 3) t := by
  rw [remark_cubic_factorization, hasDerivAt_complex_of_real_pair]

end Papers.arxiv_2402_09842
