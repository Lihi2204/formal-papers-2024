module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim and Dae San Kim, "Some identities
   on degenerate trigonometric functions", arXiv:2410.01199, https://arxiv.org/abs/2410.01199v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Papers.arxiv_2410_01199.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Topology.Algebra.Polynomial

/-!
# Multiple-Angle Identities for Degenerate Trigonometric Functions

This module formalizes under standard Lean axioms the multiple-angle product and logarithmic
derivative identities for the degenerate cosine, sine, tangent, and cotangent functions, together
with their Chebyshev polynomial recurrences, the odd-multiple polynomial $K_m$, and their
classical $\lambda \to 0$ limits and trigonometric specializations on the principal-branch domain
$1 + \lambda a > 0$.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2410_01199`:

- `prod_add_exp_two_pi_I_div_two_mul`, `prod_ofReal_degenerateCos_shift_eq_complex`,
  `prod_degenerateCos_shift`, `degenerateSin_two_mul_ne_zero_iff_forall_degenerateCos_ne_zero`,
  `norm_neg_I_div_pow_mul_exp_sin`, `log_abs_degenerateSin_two_mul_eq_sum_log_abs_degenerateCos`,
  `log_mul_degenerateCos_div_degenerateSin_eq_neg_sum`,
  `neg_two_mul_degenerateCot_eq_sum_degenerateTan`,
  `two_mul_degenerateCot_eq_neg_sum_degenerateTan`, `degenerateTan_shift_eq_tan`,
  `neg_two_mul_cot_mul_eq_sum_tan`, `two_mul_cot_eq_neg_sum_tan`,
  `tendsto_sum_degenerateTan_zero`: cyclotomic polynomial factorization, shifted degenerate cosine
  product formula, logarithmic derivative identity, multiple-angle tangent sum for
  $\cot_\lambda(2mt : a)$, angle-scaled tangent representation, and $\lambda \to 0$ classical
  tangent-cotangent specializations.
- `prod_ofReal_degenerateSin_shift_eq_complex`, `prod_degenerateSin_shift`,
  `degenerateSin_two_mul_ne_zero_iff_forall_degenerateSin_ne_zero`,
  `log_abs_degenerateSin_two_mul_eq_sum_log_abs_degenerateSin`,
  `log_mul_degenerateCos_div_degenerateSin_eq_sum`,
  `two_mul_degenerateCot_eq_sum_degenerateCot`, `degenerateCot_shift_eq_cot`,
  `two_mul_cot_mul_eq_sum_cot`, `two_mul_cot_eq_sum_cot`, `tendsto_sum_degenerateCot_zero`:
  shifted degenerate sine product formula, logarithmic derivative identity, multiple-angle
  cotangent sum for $\cot_\lambda(2mt : a)$, angle-scaled cotangent representation, and
  $\lambda \to 0$ classical cotangent specializations.
- `degenerateCos_add_one_add_sub_one`, `degenerateCos_add_one_eq`, `natDegree_chebyshevT_real`,
  `degenerateCos_nat_mul_eq_eval_chebyshevT`, `degenerateSin_two_mul_add_one_sub`,
  `degenerateCos_two_mul_nat_eq_eval_chebyshevT_cos_two_mul`,
  `degenerateCos_two_mul_nat_eq_eval_chebyshevT`, `degenerateSin_odd_mul_eq_sum_chebyshevT`,
  `oddSinPoly`, `oddSinPoly_def`, `oddSinPoly_zero`, `degree_oddSinPoly`, `natDegree_oddSinPoly`,
  `degenerateSin_odd_mul_eq_mul_eval_oddSinPoly`, `sin_pi_div_odd_pos`,
  `eval_oddSinPoly_sin_sq_eq_zero`, `eval_zero_oddSinPoly`,
  `tendsto_degenerateSin_odd_div_degenerateSin`, `oddSinPoly_eq_prod`, `eval_oddSinPoly_eq_prod`,
  `degenerateSin_odd_mul_eq_prod`, `sin_odd_mul_mul_eq_prod`, `sin_odd_mul_eq_prod`,
  `tendsto_degenerateSin_odd_prod_zero`, `exists_multipleAngle_intended_domain_witness`: Chebyshev
  recurrences for $\cos_\lambda$, telescoping Chebyshev representation of
  $\sin_\lambda((2m+1)x : a)$, the polynomial $K_m$ (`oddSinPoly`) and its root factorization,
  odd-multiple degenerate and classical sine product formulas, $\lambda \to 0$ limit, and joint
  non-degenerate intended-domain witness.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.01199v1`, Section 1 summary
lines 124–128, second half of Section 2 lines 190–322, and Section 3 lines 323–331):

- Cyclotomic factorization and Eq. `\label{8}` (lines 190–199):
  `prod_add_exp_two_pi_I_div_two_mul`, `prod_ofReal_degenerateCos_shift_eq_complex`,
  `prod_degenerateCos_shift`, `degenerateSin_two_mul_ne_zero_iff_forall_degenerateCos_ne_zero`.
- Modulus identity, Eq. `\label{9}`, Eq. `\label{10}`, Theorem 2.3 Eq. `\label{11}`, Section 1
  summary line 125, remark line 221, classical limit line 225, and Section 3 line 327
  (lines 200–226, 327): `norm_neg_I_div_pow_mul_exp_sin`,
  `log_abs_degenerateSin_two_mul_eq_sum_log_abs_degenerateCos`,
  `log_mul_degenerateCos_div_degenerateSin_eq_neg_sum`,
  `neg_two_mul_degenerateCot_eq_sum_degenerateTan`,
  `two_mul_degenerateCot_eq_neg_sum_degenerateTan`, `degenerateTan_shift_eq_tan`,
  `neg_two_mul_cot_mul_eq_sum_tan`, `two_mul_cot_eq_neg_sum_tan`,
  `tendsto_sum_degenerateTan_zero`.
- Eq. `\label{12}`, Eq. `\label{13}`, Eq. `\label{14}`, Theorem 2.4 Eq. `\label{15}`, Section 1
  summary line 126, classical limit line 249, and Section 3 line 328 (lines 227–250, 328):
  `prod_ofReal_degenerateSin_shift_eq_complex`, `prod_degenerateSin_shift`,
  `degenerateSin_two_mul_ne_zero_iff_forall_degenerateSin_ne_zero`,
  `log_abs_degenerateSin_two_mul_eq_sum_log_abs_degenerateSin`,
  `log_mul_degenerateCos_div_degenerateSin_eq_sum`,
  `two_mul_degenerateCot_eq_sum_degenerateCot`, `degenerateCot_shift_eq_cot`,
  `two_mul_cot_mul_eq_sum_cot`, `two_mul_cot_eq_sum_cot`, `tendsto_sum_degenerateCot_zero`.
- Eq. `\label{16}`, Eq. `\label{17}`, Eq. `\label{18}`, Eq. `\label{19}`, Eq. `\label{21}`, and
  Eq. `\label{22}` (lines 252–283): `degenerateCos_add_one_add_sub_one`,
  `degenerateCos_add_one_eq`, `natDegree_chebyshevT_real`,
  `degenerateCos_nat_mul_eq_eval_chebyshevT`, `degenerateSin_two_mul_add_one_sub`,
  `degenerateCos_two_mul_nat_eq_eval_chebyshevT_cos_two_mul`,
  `degenerateCos_two_mul_nat_eq_eval_chebyshevT`, `degenerateSin_odd_mul_eq_sum_chebyshevT`,
  `oddSinPoly`, `oddSinPoly_def`, `oddSinPoly_zero`, `degree_oddSinPoly`, `natDegree_oddSinPoly`,
  `degenerateSin_odd_mul_eq_mul_eval_oddSinPoly`.
- Eq. `\label{23}`–`\label{27}`, Theorem 2.5 Eq. `\label{28}`, Section 1 summary line 127,
  classical limit line 320, and Section 3 line 329 (lines 284–330): `sin_pi_div_odd_pos`,
  `eval_oddSinPoly_sin_sq_eq_zero`, `eval_zero_oddSinPoly`,
  `tendsto_degenerateSin_odd_div_degenerateSin`, `oddSinPoly_eq_prod`, `eval_oddSinPoly_eq_prod`,
  `degenerateSin_odd_mul_eq_prod`, `sin_odd_mul_mul_eq_prod`, `sin_odd_mul_eq_prod`,
  `tendsto_degenerateSin_odd_prod_zero`, `exists_multipleAngle_intended_domain_witness`.

## Formalization Notes

None.
-/

public section

open Filter Polynomial
open scoped Topology

namespace Papers.arxiv_2410_01199

/-! ### Cyclotomic factorization, degenerate cosine product, and tangent sum formula -/

private lemma eventually_pos_one_add_mul (a : ℝ) :
    ∀ᶠ lam in 𝓝 (0 : ℝ), 0 < 1 + lam * a := by
  have hc : Continuous (fun lam : ℝ ↦ (1 : ℝ) + lam * a) := by fun_prop
  have ht : Filter.Tendsto (fun lam : ℝ ↦ (1 : ℝ) + lam * a) (𝓝 0) (𝓝 1) := by
    simpa using hc.tendsto 0
  exact ht.eventually (Ioi_mem_nhds zero_lt_one)

private lemma continuous_degenerateSin_mid {lam : ℝ} (a : ℝ) (hpos : 0 < 1 + lam * a) :
    Continuous (fun x : ℝ ↦ degenerateSin lam x a) := by
  have hfun : (fun x : ℝ ↦ degenerateSin lam x a) =
      fun x : ℝ ↦ Real.sin (x * Real.log (Real.degenerateExp lam 1 a)) :=
    funext fun x ↦ degenerateSin_eq_sin x a hpos
  rw [hfun]
  fun_prop

private lemma exp_neg_nat_mul_pi_I (m : ℕ) :
    Complex.exp (-(m : ℂ) * Real.pi * Complex.I) = (-1 : ℂ) ^ m := by
  have hexp : -(m : ℂ) * Real.pi * Complex.I = (m : ℂ) * (-(Real.pi * Complex.I)) := by ring
  rw [hexp, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

private lemma complex_prefactor_cos_eq (m : ℕ) :
    -Complex.I / (2 : ℂ) ^ (2 * m - 1) * Complex.exp (-(m : ℂ) * Real.pi * Complex.I) *
        Complex.exp (Real.pi / 2 * Complex.I) =
      ((-1 : ℝ) ^ m / (2 : ℝ) ^ (2 * m - 1) : ℝ) := by
  rw [exp_neg_nat_mul_pi_I, Complex.exp_pi_div_two_mul_I]
  push_cast
  calc
    -Complex.I / (2 : ℂ) ^ (2 * m - 1) * (-1 : ℂ) ^ m * Complex.I =
        -(Complex.I * Complex.I) * (-1 : ℂ) ^ m / (2 : ℂ) ^ (2 * m - 1) := by ring
    _ = (-1 : ℂ) ^ m / (2 : ℂ) ^ (2 * m - 1) := by
      rw [Complex.I_mul_I]
      ring

/-- Cyclotomic product identity
$\prod_{j=0}^{2m-1} \bigl(z + e^{2\pi i j / (2m)}\bigr) = z^{2m} - 1$ for every positive integer
$m$ and $z \in \mathbb{C}$. -/
theorem prod_add_exp_two_pi_I_div_two_mul {m : ℕ} (hm : 0 < m) (z : ℂ) :
    (∏ j ∈ Finset.range (2 * m),
      (z + Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (2 * (m : ℂ))))) =
      z ^ (2 * m) - 1 := by
  have hm2 : 2 * m ≠ 0 := by positivity
  have hm2_pos : 0 < 2 * m := by positivity
  have hprim := Complex.isPrimitiveRoot_exp (2 * m) hm2
  have hpoly := X_pow_sub_C_eq_prod hprim hm2_pos (one_pow (2 * m))
  have heval := congrArg (Polynomial.eval (-z)) hpoly
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod, mul_one] at heval
  have hpow : (-z) ^ (2 * m) = z ^ (2 * m) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  have hprod :
      (∏ j ∈ Finset.range (2 * m), (-z - Complex.exp (2 * Real.pi * Complex.I / ↑(2 * m)) ^ j)) =
        ∏ j ∈ Finset.range (2 * m),
          (z + Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (2 * (m : ℂ)))) := by
    have hfactor : ∀ j : ℕ,
        -z - Complex.exp (2 * Real.pi * Complex.I / ↑(2 * m)) ^ j =
          (-1 : ℂ) * (z + Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (2 * (m : ℂ)))) := by
      intro j
      rw [← Complex.exp_nat_mul]
      have hexp : (j : ℂ) * (2 * Real.pi * Complex.I / ↑(2 * m)) =
          2 * Real.pi * Complex.I * (j : ℂ) / (2 * (m : ℂ)) := by
        push_cast
        ring
      rw [hexp]
      ring
    simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, pow_mul,
      neg_one_sq, one_pow, one_mul]
  rw [hpow, hprod] at heval
  exact heval.symm

/-- Complex product formula for uniformly shifted degenerate cosines: for $1 + \lambda a > 0$,
$a \neq 0$, and $m > 0$,
$\prod_{j=0}^{2m-1} \cos_\lambda\bigl(t + \frac{j\pi}{2m \log e_\lambda(a)} : a\bigr)
= -\frac{i}{2^{2m-1}} e^{-m\pi i} e^{\frac{\pi}{2}i} \sin_\lambda(2mt : a)$. -/
theorem prod_ofReal_degenerateCos_shift_eq_complex {lam : ℝ} {m : ℕ} (t a : ℝ)
    (hpos : 0 < 1 + lam * a) (ha : a ≠ 0) (hm : 0 < m) :
    (∏ j ∈ Finset.range (2 * m),
      (degenerateCos lam
        (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a)))
        a : ℂ)) =
      -Complex.I / (2 : ℂ) ^ (2 * m - 1) * Complex.exp (-(m : ℂ) * Real.pi * Complex.I) *
        Complex.exp (Real.pi / 2 * Complex.I) * (degenerateSin lam ((2 * (m : ℝ)) * t) a : ℂ) := by
  set c := Real.log (Real.degenerateExp lam 1 a)
  have hc : c ≠ 0 := log_degenerateExp_one_ne_zero hpos ha
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set α : ℂ := Complex.I * (t : ℂ) * (c : ℂ)
  set β : ℕ → ℂ := fun j ↦ Complex.I * (j : ℂ) * (Real.pi : ℂ) / (2 * (m : ℂ))
  have hterm : ∀ j : ℕ,
      (degenerateCos lam (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * c)) a : ℂ) =
        (1 / 2 : ℂ) * Complex.exp α * Complex.exp (-β j) *
          (Complex.exp (-2 * α) +
            Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (2 * (m : ℂ)))) := by
    intro j
    rw [degenerateCos_eq_cos _ a hpos, cos_eq_exp_I]
    have harg :
        (((t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * c)) * c : ℝ) : ℂ) =
          (t : ℂ) * (c : ℂ) + (j : ℂ) * (Real.pi : ℂ) / (2 * (m : ℂ)) := by
      have hreal : (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * c)) * c =
          t * c + (j : ℝ) * Real.pi / (2 * (m : ℝ)) := by
        field_simp
      rw [hreal]
      push_cast
      rfl
    have hexp1 : Complex.I * (((t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * c)) * c : ℝ) : ℂ) =
        α + β j := by
      rw [harg]
      simp only [α, β]
      ring
    have hexp2 : -Complex.I * (((t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * c)) * c : ℝ) : ℂ) =
        -(α + β j) := by
      rw [harg]
      simp only [α, β]
      ring
    have h2β : 2 * β j = 2 * Real.pi * Complex.I * (j : ℂ) / (2 * (m : ℂ)) := by
      simp only [β]
      ring
    have hexp1' : Complex.I * (((t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * c)) * c : ℝ) : ℂ) =
        α + (-β j) + 2 * β j := by
      rw [hexp1]
      ring
    have hexp2' : -Complex.I * (((t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * c)) * c : ℝ) : ℂ) =
        α + (-β j) + (-2 * α) := by
      rw [hexp2]
      ring
    rw [hexp1', hexp2', ← h2β]
    simp only [Complex.exp_add]
    ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hprod_α : Complex.exp α ^ (2 * m) = Complex.exp ((2 * (m : ℂ)) * α) := by
    rw [← Complex.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hprod_β :
      (∏ j ∈ Finset.range (2 * m), Complex.exp (-β j)) =
        Complex.exp (-(m : ℂ) * Real.pi * Complex.I) * Complex.exp (Real.pi / 2 * Complex.I) := by
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    have hsum_nat := Finset.sum_range_id_mul_two (2 * m)
    have hsum_C :
        (∑ j ∈ Finset.range (2 * m), (j : ℂ)) * 2 = (2 * (m : ℂ)) * (2 * (m : ℂ) - 1) := by
      have hcast : (((∑ j ∈ Finset.range (2 * m), j) * 2 : ℕ) : ℂ) =
          (((2 * m) * (2 * m - 1) : ℕ) : ℂ) := congrArg Nat.cast hsum_nat
      have hle : 1 ≤ 2 * m := by omega
      simpa [Nat.cast_sub hle] using hcast
    have hpull :
        (∑ j ∈ Finset.range (2 * m), -β j) =
          -(Complex.I * Real.pi / (2 * (m : ℂ))) * ∑ j ∈ Finset.range (2 * m), (j : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [β]
      ring
    rw [hpull]
    apply mul_right_cancel₀ (two_ne_zero' ℂ)
    calc
      -(Complex.I * Real.pi / (2 * (m : ℂ))) * (∑ j ∈ Finset.range (2 * m), (j : ℂ)) * 2 =
          -(Complex.I * Real.pi / (2 * (m : ℂ))) *
            ((∑ j ∈ Finset.range (2 * m), (j : ℂ)) * 2) := by ring
      _ = -(Complex.I * Real.pi / (2 * (m : ℂ))) * ((2 * (m : ℂ)) * (2 * (m : ℂ) - 1)) := by
        rw [hsum_C]
      _ = (-(m : ℂ) * Real.pi * Complex.I + Real.pi / 2 * Complex.I) * 2 := by
        field_simp
        ring
  have hcyc := prod_add_exp_two_pi_I_div_two_mul hm (Complex.exp (-2 * α))
  have hpow_neg : Complex.exp (-2 * α) ^ (2 * m) = Complex.exp (-(4 * (m : ℂ)) * α) := by
    rw [← Complex.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    ring
  have hsin_eq :
      Complex.exp ((2 * (m : ℂ)) * α) * (Complex.exp (-(4 * (m : ℂ)) * α) - 1) =
        -(2 * Complex.I) * (degenerateSin lam ((2 * (m : ℝ)) * t) a : ℂ) := by
    rw [degenerateSin_eq_sin _ a hpos, sin_eq_exp_I]
    have h1 : Complex.I * ((((2 * (m : ℝ)) * t) * c : ℝ) : ℂ) = (2 * (m : ℂ)) * α := by
      push_cast
      simp only [α]
      ring
    have h2 : -Complex.I * ((((2 * (m : ℝ)) * t) * c : ℝ) : ℂ) = -(2 * (m : ℂ)) * α := by
      push_cast
      simp only [α]
      ring
    rw [h1, h2]
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hmul :
        Complex.exp ((2 * (m : ℂ)) * α) * Complex.exp (-(4 * (m : ℂ)) * α) =
          Complex.exp (-(2 * (m : ℂ)) * α) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [mul_sub, hmul, mul_one]
    field_simp
    ring
  have htwo_pow : (1 / 2 : ℂ) ^ (2 * m) * (-(2 * Complex.I)) =
      -Complex.I / (2 : ℂ) ^ (2 * m - 1) := by
    have hm_sub : 2 * m = (2 * m - 1) + 1 := by omega
    rw [one_div_pow, one_div, hm_sub, pow_succ]
    calc
      ((2 : ℂ) ^ (2 * m - 1) * 2)⁻¹ * -(2 * Complex.I) =
          (2 : ℂ)⁻¹ * 2 * (-Complex.I) * ((2 : ℂ) ^ (2 * m - 1))⁻¹ := by
        rw [mul_inv]
        ring
      _ = -Complex.I / (2 : ℂ) ^ (2 * m - 1) := by
        rw [inv_mul_cancel₀ two_ne_zero, one_mul, div_eq_mul_inv]
  rw [hprod_α, hprod_β, hcyc, hpow_neg]
  calc
    (1 / 2 : ℂ) ^ (2 * m) * Complex.exp ((2 * (m : ℂ)) * α) *
        (Complex.exp (-(m : ℂ) * Real.pi * Complex.I) * Complex.exp (Real.pi / 2 * Complex.I)) *
        (Complex.exp (-(4 * (m : ℂ)) * α) - 1) =
        (1 / 2 : ℂ) ^ (2 * m) *
          (Complex.exp ((2 * (m : ℂ)) * α) * (Complex.exp (-(4 * (m : ℂ)) * α) - 1)) *
          Complex.exp (-(m : ℂ) * Real.pi * Complex.I) *
          Complex.exp (Real.pi / 2 * Complex.I) := by ring
    _ = ((1 / 2 : ℂ) ^ (2 * m) * (-(2 * Complex.I))) *
          Complex.exp (-(m : ℂ) * Real.pi * Complex.I) *
          Complex.exp (Real.pi / 2 * Complex.I) *
          (degenerateSin lam ((2 * (m : ℝ)) * t) a : ℂ) := by
      rw [hsin_eq]
      ring
    _ = -Complex.I / (2 : ℂ) ^ (2 * m - 1) * Complex.exp (-(m : ℂ) * Real.pi * Complex.I) *
          Complex.exp (Real.pi / 2 * Complex.I) *
          (degenerateSin lam ((2 * (m : ℝ)) * t) a : ℂ) := by
      rw [htwo_pow]

/-- Real product formula for uniformly shifted degenerate cosines: for $1 + \lambda a > 0$,
$a \neq 0$, and $m > 0$,
$\prod_{j=0}^{2m-1} \cos_\lambda\bigl(t + \frac{j\pi}{2m \log e_\lambda(a)} : a\bigr)
= \frac{(-1)^m}{2^{2m-1}} \sin_\lambda(2mt : a)$. -/
theorem prod_degenerateCos_shift {lam : ℝ} {m : ℕ} (t a : ℝ)
    (hpos : 0 < 1 + lam * a) (ha : a ≠ 0) (hm : 0 < m) :
    (∏ j ∈ Finset.range (2 * m),
      degenerateCos lam
        (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a))) a) =
      (-1 : ℝ) ^ m / (2 : ℝ) ^ (2 * m - 1) * degenerateSin lam ((2 * (m : ℝ)) * t) a := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod, prod_ofReal_degenerateCos_shift_eq_complex t a hpos ha hm,
    complex_prefactor_cos_eq, Complex.ofReal_mul]

/-- On $1 + \lambda a > 0$ with $a \neq 0$ and $m > 0$, $\sin_\lambda(2mt : a) \neq 0$ if and only
if none of the $2m$ shifted factors
$\cos_\lambda\bigl(t + \frac{j\pi}{2m \log e_\lambda(a)} : a\bigr)$ vanishes. -/
theorem degenerateSin_two_mul_ne_zero_iff_forall_degenerateCos_ne_zero {lam : ℝ} {m : ℕ}
    (t a : ℝ) (hpos : 0 < 1 + lam * a) (ha : a ≠ 0) (hm : 0 < m) :
    degenerateSin lam ((2 * (m : ℝ)) * t) a ≠ 0 ↔
      ∀ j ∈ Finset.range (2 * m),
        degenerateCos lam
          (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a)))
          a ≠ 0 := by
  rw [← Finset.prod_ne_zero_iff, prod_degenerateCos_shift t a hpos ha hm, mul_ne_zero_iff]
  have hcoef : (-1 : ℝ) ^ m / (2 : ℝ) ^ (2 * m - 1) ≠ 0 :=
    div_ne_zero (pow_ne_zero m (by norm_num)) (by positivity)
  exact ⟨fun h ↦ ⟨hcoef, h⟩, fun h ↦ h.2⟩

/-- Modulus identity
$\bigl|-\frac{i}{2^{2m-1}} e^{-m\pi i} e^{\frac{\pi}{2}i} \sin_\lambda(2mt : a)\bigr|
= \bigl|\frac{1}{2^{2m-1}} \sin_\lambda(2mt : a)\bigr|$ for all $\lambda, t, a \in \mathbb{R}$ and
$m \in \mathbb{N}$. -/
theorem norm_neg_I_div_pow_mul_exp_sin (lam t a : ℝ) (m : ℕ) :
    ‖-Complex.I / (2 : ℂ) ^ (2 * m - 1) * Complex.exp (-(m : ℂ) * Real.pi * Complex.I) *
        Complex.exp (Real.pi / 2 * Complex.I) *
        (degenerateSin lam ((2 * (m : ℝ)) * t) a : ℂ)‖ =
      |1 / (2 : ℝ) ^ (2 * m - 1) * degenerateSin lam ((2 * (m : ℝ)) * t) a| := by
  rw [complex_prefactor_cos_eq, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_mul, abs_div, abs_div, abs_pow, abs_neg, abs_one, one_pow]

/-- Logarithmic cosine-product identity: for $1 + \lambda a > 0$, $a \neq 0$, $m > 0$, and
$\sin_\lambda(2mt : a) \neq 0$,
$\log\bigl|\frac{1}{2^{2m-1}} \sin_\lambda(2mt : a)\bigr|
= \sum_{j=0}^{2m-1} \log\bigl|\cos_\lambda\bigl(t + \frac{j\pi}{2m \log e_\lambda(a)} :
a\bigr)\bigr|$. -/
theorem log_abs_degenerateSin_two_mul_eq_sum_log_abs_degenerateCos {lam t a : ℝ} {m : ℕ}
    (hpos : 0 < 1 + lam * a) (ha : a ≠ 0) (hm : 0 < m)
    (hsin : degenerateSin lam ((2 * (m : ℝ)) * t) a ≠ 0) :
    Real.log |1 / (2 : ℝ) ^ (2 * m - 1) * degenerateSin lam ((2 * (m : ℝ)) * t) a| =
      ∑ j ∈ Finset.range (2 * m),
        Real.log
          |degenerateCos lam
            (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a)))
            a| := by
  have hcos_ne :=
    (degenerateSin_two_mul_ne_zero_iff_forall_degenerateCos_ne_zero t a hpos ha hm).mp hsin
  have habs_eq :
      |∏ j ∈ Finset.range (2 * m),
        degenerateCos lam
          (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a))) a| =
        |1 / (2 : ℝ) ^ (2 * m - 1) * degenerateSin lam ((2 * (m : ℝ)) * t) a| := by
    rw [prod_degenerateCos_shift t a hpos ha hm, abs_mul, abs_mul, abs_div, abs_div, abs_pow,
      abs_neg, abs_one, one_pow]
  rw [← habs_eq, Finset.abs_prod, Real.log_prod fun j hj ↦ abs_ne_zero.mpr (hcos_ne j hj)]

/-- Logarithmic derivative identity obtained by differentiating the shifted degenerate cosine
product with respect to $t$: for $1 + \lambda a > 0$, $a \neq 0$, $m > 0$, and
$\sin_\lambda(2mt : a) \neq 0$,
$\frac{2m \log e_\lambda(a)\, \cos_\lambda(2mt : a)}{\sin_\lambda(2mt : a)}
= -\sum_{j=0}^{2m-1} \log e_\lambda(a)
\frac{\sin_\lambda(t + \frac{j\pi}{2m \log e_\lambda(a)} : a)}
{\cos_\lambda(t + \frac{j\pi}{2m \log e_\lambda(a)} : a)}$. -/
theorem log_mul_degenerateCos_div_degenerateSin_eq_neg_sum {lam t a : ℝ} {m : ℕ}
    (hpos : 0 < 1 + lam * a) (ha : a ≠ 0) (hm : 0 < m)
    (hsin : degenerateSin lam ((2 * (m : ℝ)) * t) a ≠ 0) :
    (2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a) *
        degenerateCos lam ((2 * (m : ℝ)) * t) a /
        degenerateSin lam ((2 * (m : ℝ)) * t) a =
      -∑ j ∈ Finset.range (2 * m),
        Real.log (Real.degenerateExp lam 1 a) *
          (degenerateSin lam
              (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a)))
              a /
            degenerateCos lam
              (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a)))
              a) := by
  set c := Real.log (Real.degenerateExp lam 1 a)
  set shift : ℕ → ℝ := fun j ↦ (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * c)
  have hcos_ne :=
    (degenerateSin_two_mul_ne_zero_iff_forall_degenerateCos_ne_zero t a hpos ha hm).mp hsin
  have hcont : Continuous (fun s : ℝ ↦ degenerateSin lam ((2 * (m : ℝ)) * s) a) :=
    (continuous_degenerateSin_mid a hpos).comp (continuous_const.mul continuous_id)
  have hev_ne : ∀ᶠ s in 𝓝 t, degenerateSin lam ((2 * (m : ℝ)) * s) a ≠ 0 :=
    hcont.continuousAt.eventually_ne hsin
  have hev_eq :
      (fun s ↦ Real.log |1 / (2 : ℝ) ^ (2 * m - 1) * degenerateSin lam ((2 * (m : ℝ)) * s) a|)
        =ᶠ[𝓝 t]
      fun s ↦ ∑ j ∈ Finset.range (2 * m), Real.log |degenerateCos lam (s + shift j) a| := by
    filter_upwards [hev_ne] with s hs
    exact log_abs_degenerateSin_two_mul_eq_sum_log_abs_degenerateCos hpos ha hm hs
  have hpow_ne : (1 / (2 : ℝ) ^ (2 * m - 1) : ℝ) ≠ 0 := by positivity
  have hderiv_lhs :
      HasDerivAt
        (fun s ↦ Real.log |1 / (2 : ℝ) ^ (2 * m - 1) * degenerateSin lam ((2 * (m : ℝ)) * s) a|)
        ((2 * (m : ℝ)) * c * degenerateCos lam ((2 * (m : ℝ)) * t) a /
          degenerateSin lam ((2 * (m : ℝ)) * t) a) t := by
    have hfun :
        (fun s ↦ Real.log |1 / (2 : ℝ) ^ (2 * m - 1) * degenerateSin lam ((2 * (m : ℝ)) * s) a|) =
          fun s ↦
            Real.log (1 / (2 : ℝ) ^ (2 * m - 1) * degenerateSin lam ((2 * (m : ℝ)) * s) a) :=
      funext fun _ ↦ Real.log_abs _
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ ↦ (2 * (m : ℝ)) * s) (2 * (m : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * (m : ℝ))
    have hsin_d :
        HasDerivAt
          (fun s ↦ 1 / (2 : ℝ) ^ (2 * m - 1) * degenerateSin lam ((2 * (m : ℝ)) * s) a)
          (1 / (2 : ℝ) ^ (2 * m - 1) *
            (c * degenerateCos lam ((2 * (m : ℝ)) * t) a * (2 * (m : ℝ)))) t :=
      ((hasDerivAt_degenerateSin ((2 * (m : ℝ)) * t) a hpos).comp t hlin).const_mul
        (1 / (2 : ℝ) ^ (2 * m - 1))
    refine (hsin_d.log (mul_ne_zero hpow_ne hsin)).congr_deriv ?_
    field_simp
  have hderiv_rhs :
      HasDerivAt
        (fun s ↦ ∑ j ∈ Finset.range (2 * m), Real.log |degenerateCos lam (s + shift j) a|)
        (-∑ j ∈ Finset.range (2 * m),
          c * (degenerateSin lam (t + shift j) a / degenerateCos lam (t + shift j) a)) t := by
    have hterm : ∀ j ∈ Finset.range (2 * m),
        HasDerivAt (fun s ↦ Real.log |degenerateCos lam (s + shift j) a|)
          (-(c * (degenerateSin lam (t + shift j) a / degenerateCos lam (t + shift j) a))) t := by
      intro j hj
      have hfun : (fun s ↦ Real.log |degenerateCos lam (s + shift j) a|) =
          fun s ↦ Real.log (degenerateCos lam (s + shift j) a) :=
        funext fun _ ↦ Real.log_abs _
      rw [hfun]
      have hsh : HasDerivAt (fun s : ℝ ↦ s + shift j) 1 t :=
        (hasDerivAt_id t).add_const (shift j)
      have hcos_d :
          HasDerivAt (fun s ↦ degenerateCos lam (s + shift j) a)
            (-c * degenerateSin lam (t + shift j) a * 1) t :=
        HasDerivAt.comp (h₂ := fun y ↦ degenerateCos lam y a) t
          (hasDerivAt_degenerateCos (t + shift j) a hpos) hsh
      exact (hcos_d.log (hcos_ne j hj)).congr_deriv (by ring)
    simpa [Finset.sum_neg_distrib] using HasDerivAt.fun_sum hterm
  exact (hderiv_lhs.congr_of_eventuallyEq hev_eq.symm).unique hderiv_rhs

/-- Multiple-angle tangent sum formula for degenerate cotangent: for $1 + \lambda a > 0$,
$a \neq 0$, $m > 0$, and $\sin_\lambda(2mt : a) \neq 0$,
$-2m \cot_\lambda(2mt : a) = \sum_{j=0}^{2m-1}
\tan_\lambda\bigl(t + \frac{j\pi}{2m \log e_\lambda(a)} : a\bigr)$. -/
theorem neg_two_mul_degenerateCot_eq_sum_degenerateTan {lam t a : ℝ} {m : ℕ}
    (hpos : 0 < 1 + lam * a) (ha : a ≠ 0) (hm : 0 < m)
    (hsin : degenerateSin lam ((2 * (m : ℝ)) * t) a ≠ 0) :
    -(2 * (m : ℝ)) * degenerateCot lam ((2 * (m : ℝ)) * t) a =
      ∑ j ∈ Finset.range (2 * m),
        degenerateTan lam
          (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a))) a := by
  have hc : Real.log (Real.degenerateExp lam 1 a) ≠ 0 := log_degenerateExp_one_ne_zero hpos ha
  have hlog_eq := log_mul_degenerateCos_div_degenerateSin_eq_neg_sum hpos ha hm hsin
  simp_rw [← degenerateTan_def, ← Finset.mul_sum] at hlog_eq
  rw [degenerateCot_def]
  apply mul_left_cancel₀ hc
  calc
    Real.log (Real.degenerateExp lam 1 a) *
        (-(2 * (m : ℝ)) * (degenerateCos lam ((2 * (m : ℝ)) * t) a /
          degenerateSin lam ((2 * (m : ℝ)) * t) a)) =
        -((2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a) *
          degenerateCos lam ((2 * (m : ℝ)) * t) a /
          degenerateSin lam ((2 * (m : ℝ)) * t) a) := by ring
    _ = Real.log (Real.degenerateExp lam 1 a) *
          ∑ j ∈ Finset.range (2 * m),
            degenerateTan lam
              (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a)))
              a := by
      rw [hlog_eq, neg_neg]

/-- Sign-switched multiple-angle tangent sum formula: for $1 + \lambda a > 0$, $a \neq 0$,
$m > 0$, and $\sin_\lambda(2mt : a) \neq 0$,
$2m \cot_\lambda(2mt : a) = -\sum_{j=0}^{2m-1}
\tan_\lambda\bigl(t + \frac{j\pi}{2m \log e_\lambda(a)} : a\bigr)$. -/
theorem two_mul_degenerateCot_eq_neg_sum_degenerateTan {lam t a : ℝ} {m : ℕ}
    (hpos : 0 < 1 + lam * a) (ha : a ≠ 0) (hm : 0 < m)
    (hsin : degenerateSin lam ((2 * (m : ℝ)) * t) a ≠ 0) :
    (2 * (m : ℝ)) * degenerateCot lam ((2 * (m : ℝ)) * t) a =
      -∑ j ∈ Finset.range (2 * m),
        degenerateTan lam
          (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a))) a := by
  have h := neg_two_mul_degenerateCot_eq_sum_degenerateTan hpos ha hm hsin
  linarith

/-- Angle-scaled representation of the shifted degenerate tangent: for $1 + \lambda a > 0$,
$a \neq 0$, and $m > 0$,
$\tan_\lambda\bigl(t + \frac{j\pi}{2m \log e_\lambda(a)} : a\bigr)
= \tan\bigl(t \log e_\lambda(a) + \frac{j\pi}{2m}\bigr)$. -/
theorem degenerateTan_shift_eq_tan {lam : ℝ} {m : ℕ} (t a : ℝ) (j : ℕ)
    (hpos : 0 < 1 + lam * a) (ha : a ≠ 0) (hm : 0 < m) :
    degenerateTan lam
        (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a))) a =
      Real.tan (t * Real.log (Real.degenerateExp lam 1 a) + (j : ℝ) * Real.pi / (2 * (m : ℝ))) := by
  have hc : Real.log (Real.degenerateExp lam 1 a) ≠ 0 := log_degenerateExp_one_ne_zero hpos ha
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [degenerateTan_eq_tan _ a hpos]
  congr 1
  field_simp

/-- Classical scaled multiple-angle tangent sum formula: for $m > 0$ and $\sin(2mat) \neq 0$,
$-2m \cot(2mat) = \sum_{j=0}^{2m-1} \tan\bigl(at + \frac{j\pi}{2m}\bigr)$. -/
theorem neg_two_mul_cot_mul_eq_sum_tan {t a : ℝ} {m : ℕ} (hm : 0 < m)
    (hsin : Real.sin ((2 * (m : ℝ)) * a * t) ≠ 0) :
    -(2 * (m : ℝ)) * Real.cot ((2 * (m : ℝ)) * a * t) =
      ∑ j ∈ Finset.range (2 * m), Real.tan (a * t + (j : ℝ) * Real.pi / (2 * (m : ℝ))) := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hsin
  have hpos : 0 < 1 + (0 : ℝ) * a := by norm_num
  have hsin0 : degenerateSin 0 ((2 * (m : ℝ)) * t) a ≠ 0 := by
    rw [degenerateSin_zero_left]
    simpa [mul_assoc, mul_comm, mul_left_comm] using hsin
  have h := neg_two_mul_degenerateCot_eq_sum_degenerateTan hpos ha hm hsin0
  rw [degenerateCot_zero_left, show (2 * (m : ℝ)) * t * a = (2 * (m : ℝ)) * a * t by ring] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [degenerateTan_shift_eq_tan t a j hpos ha hm, log_degenerateExp_one_zero_left, mul_comm t a]

/-- Classical unscaled multiple-angle tangent sum formula: for $m > 0$ and $\sin(2mt) \neq 0$,
$2m \cot(2mt) = -\sum_{j=0}^{2m-1} \tan\bigl(t + \frac{j\pi}{2m}\bigr)$. -/
theorem two_mul_cot_eq_neg_sum_tan {t : ℝ} {m : ℕ} (hm : 0 < m)
    (hsin : Real.sin ((2 * (m : ℝ)) * t) ≠ 0) :
    (2 * (m : ℝ)) * Real.cot ((2 * (m : ℝ)) * t) =
      -∑ j ∈ Finset.range (2 * m), Real.tan (t + (j : ℝ) * Real.pi / (2 * (m : ℝ))) := by
  have hsin1 : Real.sin ((2 * (m : ℝ)) * 1 * t) ≠ 0 := by simpa using hsin
  have h := neg_two_mul_cot_mul_eq_sum_tan hm hsin1
  simp only [mul_one, one_mul] at h
  linarith

/-- Classical $\lambda \to 0$ limit of the shifted degenerate tangent sum: for $a \neq 0$,
$m > 0$, and $\sin(2mat) \neq 0$,
$\lim_{\lambda \to 0} \sum_{j=0}^{2m-1}
\tan_\lambda\bigl(t + \frac{j\pi}{2m \log e_\lambda(a)} : a\bigr) = -2m \cot(2mat)$. -/
theorem tendsto_sum_degenerateTan_zero {t a : ℝ} {m : ℕ} (ha : a ≠ 0) (hm : 0 < m)
    (hsin : Real.sin ((2 * (m : ℝ)) * a * t) ≠ 0) :
    Filter.Tendsto
      (fun lam ↦
        ∑ j ∈ Finset.range (2 * m),
          degenerateTan lam
            (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a))) a)
      (𝓝 0) (𝓝 (-(2 * (m : ℝ)) * Real.cot ((2 * (m : ℝ)) * a * t))) := by
  have hsin' : Real.sin (a * ((2 * (m : ℝ)) * t)) ≠ 0 := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hsin
  have hcot := (tendsto_degenerateCot_zero hsin').const_mul (-(2 * (m : ℝ)))
  rw [show a * ((2 * (m : ℝ)) * t) = (2 * (m : ℝ)) * a * t by ring] at hcot
  have hev_sin : ∀ᶠ lam in 𝓝 (0 : ℝ), degenerateSin lam ((2 * (m : ℝ)) * t) a ≠ 0 :=
    (tendsto_degenerateSin_zero ((2 * (m : ℝ)) * t) a).eventually_ne hsin'
  refine hcot.congr' ?_
  filter_upwards [eventually_pos_one_add_mul a, hev_sin] with lam hpos hs
  exact neg_two_mul_degenerateCot_eq_sum_degenerateTan hpos ha hm hs

/-! ### Degenerate sine product and multiple-angle cotangent sum formula -/

private lemma complex_prefactor_sin_eq (m : ℕ) :
    -Complex.I / (2 : ℂ) ^ (2 * m - 1) * (-1 : ℂ) ^ m *
        Complex.exp (-(m : ℂ) * Real.pi * Complex.I) * Complex.exp (Real.pi / 2 * Complex.I) =
      (1 / (2 : ℝ) ^ (2 * m - 1) : ℝ) := by
  rw [exp_neg_nat_mul_pi_I, Complex.exp_pi_div_two_mul_I]
  push_cast
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    -Complex.I / (2 : ℂ) ^ (2 * m - 1) * (-1 : ℂ) ^ m * (-1 : ℂ) ^ m * Complex.I =
        -(Complex.I * Complex.I) * ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) / (2 : ℂ) ^ (2 * m - 1) := by
      ring
    _ = 1 / (2 : ℂ) ^ (2 * m - 1) := by
      rw [Complex.I_mul_I, hsign]
      ring

/-- Real product formula for uniformly shifted degenerate sines: for $1 + \lambda a > 0$,
$a \neq 0$, and $m > 0$,
$\prod_{j=0}^{2m-1} \sin_\lambda\bigl(t + \frac{j\pi}{2m \log e_\lambda(a)} : a\bigr)
= \frac{1}{2^{2m-1}} \sin_\lambda(2mt : a)$. -/
theorem prod_degenerateSin_shift {lam : ℝ} {m : ℕ} (t a : ℝ)
    (hpos : 0 < 1 + lam * a) (ha : a ≠ 0) (hm : 0 < m) :
    (∏ j ∈ Finset.range (2 * m),
      degenerateSin lam
        (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a))) a) =
      1 / (2 : ℝ) ^ (2 * m - 1) * degenerateSin lam ((2 * (m : ℝ)) * t) a := by
  set c := Real.log (Real.degenerateExp lam 1 a)
  have hc : c ≠ 0 := log_degenerateExp_one_ne_zero hpos ha
  set t' := t - Real.pi / (2 * c)
  have hshift : ∀ j : ℕ,
      degenerateSin lam (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * c)) a =
        degenerateCos lam (t' + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * c)) a := by
    intro j
    rw [degenerateSin_eq_sin _ a hpos, degenerateCos_eq_cos _ a hpos]
    have harg : (t' + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * c)) * c =
        (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * c)) * c - Real.pi / 2 := by
      simp only [t']
      field_simp
      ring
    rw [harg, Real.cos_sub_pi_div_two]
  have hsin_shift :
      degenerateSin lam ((2 * (m : ℝ)) * t') a =
        (-1 : ℝ) ^ m * degenerateSin lam ((2 * (m : ℝ)) * t) a := by
    rw [degenerateSin_eq_sin _ a hpos, degenerateSin_eq_sin _ a hpos]
    have harg : (2 * (m : ℝ)) * t' * c = (2 * (m : ℝ)) * t * c - ((m : ℤ) : ℝ) * Real.pi := by
      simp only [t', Int.cast_natCast]
      field_simp
    rw [harg, Real.sin_sub_int_mul_pi, zpow_natCast]
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  simp_rw [hshift]
  rw [prod_degenerateCos_shift t' a hpos ha hm, hsin_shift]
  calc
    (-1 : ℝ) ^ m / (2 : ℝ) ^ (2 * m - 1) *
          ((-1 : ℝ) ^ m * degenerateSin lam ((2 * (m : ℝ)) * t) a) =
        ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) / (2 : ℝ) ^ (2 * m - 1) *
          degenerateSin lam ((2 * (m : ℝ)) * t) a := by ring
    _ = 1 / (2 : ℝ) ^ (2 * m - 1) * degenerateSin lam ((2 * (m : ℝ)) * t) a := by rw [hsign]

/-- Complex product formula for uniformly shifted degenerate sines: for $1 + \lambda a > 0$,
$a \neq 0$, and $m > 0$,
$\prod_{j=0}^{2m-1} \sin_\lambda\bigl(t + \frac{j\pi}{2m \log e_\lambda(a)} : a\bigr)
= -\frac{i}{2^{2m-1}} (-1)^m e^{-m\pi i} e^{\frac{\pi}{2}i} \sin_\lambda(2mt : a)$. -/
theorem prod_ofReal_degenerateSin_shift_eq_complex {lam : ℝ} {m : ℕ} (t a : ℝ)
    (hpos : 0 < 1 + lam * a) (ha : a ≠ 0) (hm : 0 < m) :
    (∏ j ∈ Finset.range (2 * m),
      (degenerateSin lam
        (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a)))
        a : ℂ)) =
      -Complex.I / (2 : ℂ) ^ (2 * m - 1) * (-1 : ℂ) ^ m *
        Complex.exp (-(m : ℂ) * Real.pi * Complex.I) * Complex.exp (Real.pi / 2 * Complex.I) *
        (degenerateSin lam ((2 * (m : ℝ)) * t) a : ℂ) := by
  rw [← Complex.ofReal_prod, prod_degenerateSin_shift t a hpos ha hm, Complex.ofReal_mul,
    complex_prefactor_sin_eq]

/-- On $1 + \lambda a > 0$ with $a \neq 0$ and $m > 0$, $\sin_\lambda(2mt : a) \neq 0$ if and only
if none of the $2m$ shifted factors
$\sin_\lambda\bigl(t + \frac{j\pi}{2m \log e_\lambda(a)} : a\bigr)$ vanishes. -/
theorem degenerateSin_two_mul_ne_zero_iff_forall_degenerateSin_ne_zero {lam : ℝ} {m : ℕ}
    (t a : ℝ) (hpos : 0 < 1 + lam * a) (ha : a ≠ 0) (hm : 0 < m) :
    degenerateSin lam ((2 * (m : ℝ)) * t) a ≠ 0 ↔
      ∀ j ∈ Finset.range (2 * m),
        degenerateSin lam
          (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a)))
          a ≠ 0 := by
  rw [← Finset.prod_ne_zero_iff, prod_degenerateSin_shift t a hpos ha hm, mul_ne_zero_iff]
  have hcoef : (1 : ℝ) / (2 : ℝ) ^ (2 * m - 1) ≠ 0 := by positivity
  exact ⟨fun h ↦ ⟨hcoef, h⟩, fun h ↦ h.2⟩

/-- Logarithmic sine-product identity: for $1 + \lambda a > 0$, $a \neq 0$, $m > 0$, and
$\sin_\lambda(2mt : a) \neq 0$,
$\log\bigl|\frac{1}{2^{2m-1}} \sin_\lambda(2mt : a)\bigr|
= \sum_{j=0}^{2m-1} \log\bigl|\sin_\lambda\bigl(t + \frac{j\pi}{2m \log e_\lambda(a)} :
a\bigr)\bigr|$. -/
theorem log_abs_degenerateSin_two_mul_eq_sum_log_abs_degenerateSin {lam t a : ℝ} {m : ℕ}
    (hpos : 0 < 1 + lam * a) (ha : a ≠ 0) (hm : 0 < m)
    (hsin : degenerateSin lam ((2 * (m : ℝ)) * t) a ≠ 0) :
    Real.log |1 / (2 : ℝ) ^ (2 * m - 1) * degenerateSin lam ((2 * (m : ℝ)) * t) a| =
      ∑ j ∈ Finset.range (2 * m),
        Real.log
          |degenerateSin lam
            (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a)))
            a| := by
  have hsin_ne :=
    (degenerateSin_two_mul_ne_zero_iff_forall_degenerateSin_ne_zero t a hpos ha hm).mp hsin
  rw [← prod_degenerateSin_shift t a hpos ha hm, Finset.abs_prod,
    Real.log_prod fun j hj ↦ abs_ne_zero.mpr (hsin_ne j hj)]

/-- Logarithmic derivative identity obtained by differentiating the shifted degenerate sine product
with respect to $t$: for $1 + \lambda a > 0$, $a \neq 0$, $m > 0$, and
$\sin_\lambda(2mt : a) \neq 0$,
$\frac{2m \log e_\lambda(a)\, \cos_\lambda(2mt : a)}{\sin_\lambda(2mt : a)}
= \sum_{j=0}^{2m-1} \log e_\lambda(a)
\frac{\cos_\lambda(t + \frac{j\pi}{2m \log e_\lambda(a)} : a)}
{\sin_\lambda(t + \frac{j\pi}{2m \log e_\lambda(a)} : a)}$. -/
theorem log_mul_degenerateCos_div_degenerateSin_eq_sum {lam t a : ℝ} {m : ℕ}
    (hpos : 0 < 1 + lam * a) (ha : a ≠ 0) (hm : 0 < m)
    (hsin : degenerateSin lam ((2 * (m : ℝ)) * t) a ≠ 0) :
    (2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a) *
        degenerateCos lam ((2 * (m : ℝ)) * t) a /
        degenerateSin lam ((2 * (m : ℝ)) * t) a =
      ∑ j ∈ Finset.range (2 * m),
        Real.log (Real.degenerateExp lam 1 a) *
          (degenerateCos lam
              (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a)))
              a /
            degenerateSin lam
              (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a)))
              a) := by
  set c := Real.log (Real.degenerateExp lam 1 a)
  set shift : ℕ → ℝ := fun j ↦ (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * c)
  have hsin_ne :=
    (degenerateSin_two_mul_ne_zero_iff_forall_degenerateSin_ne_zero t a hpos ha hm).mp hsin
  have hcont : Continuous (fun s : ℝ ↦ degenerateSin lam ((2 * (m : ℝ)) * s) a) :=
    (continuous_degenerateSin_mid a hpos).comp (continuous_const.mul continuous_id)
  have hev_ne : ∀ᶠ s in 𝓝 t, degenerateSin lam ((2 * (m : ℝ)) * s) a ≠ 0 :=
    hcont.continuousAt.eventually_ne hsin
  have hev_eq :
      (fun s ↦ Real.log |1 / (2 : ℝ) ^ (2 * m - 1) * degenerateSin lam ((2 * (m : ℝ)) * s) a|)
        =ᶠ[𝓝 t]
      fun s ↦ ∑ j ∈ Finset.range (2 * m), Real.log |degenerateSin lam (s + shift j) a| := by
    filter_upwards [hev_ne] with s hs
    exact log_abs_degenerateSin_two_mul_eq_sum_log_abs_degenerateSin hpos ha hm hs
  have hpow_ne : (1 / (2 : ℝ) ^ (2 * m - 1) : ℝ) ≠ 0 := by positivity
  have hderiv_lhs :
      HasDerivAt
        (fun s ↦ Real.log |1 / (2 : ℝ) ^ (2 * m - 1) * degenerateSin lam ((2 * (m : ℝ)) * s) a|)
        ((2 * (m : ℝ)) * c * degenerateCos lam ((2 * (m : ℝ)) * t) a /
          degenerateSin lam ((2 * (m : ℝ)) * t) a) t := by
    have hfun :
        (fun s ↦ Real.log |1 / (2 : ℝ) ^ (2 * m - 1) * degenerateSin lam ((2 * (m : ℝ)) * s) a|) =
          fun s ↦
            Real.log (1 / (2 : ℝ) ^ (2 * m - 1) * degenerateSin lam ((2 * (m : ℝ)) * s) a) :=
      funext fun _ ↦ Real.log_abs _
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ ↦ (2 * (m : ℝ)) * s) (2 * (m : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * (m : ℝ))
    have hsin_d :
        HasDerivAt
          (fun s ↦ 1 / (2 : ℝ) ^ (2 * m - 1) * degenerateSin lam ((2 * (m : ℝ)) * s) a)
          (1 / (2 : ℝ) ^ (2 * m - 1) *
            (c * degenerateCos lam ((2 * (m : ℝ)) * t) a * (2 * (m : ℝ)))) t :=
      ((hasDerivAt_degenerateSin ((2 * (m : ℝ)) * t) a hpos).comp t hlin).const_mul
        (1 / (2 : ℝ) ^ (2 * m - 1))
    refine (hsin_d.log (mul_ne_zero hpow_ne hsin)).congr_deriv ?_
    field_simp
  have hderiv_rhs :
      HasDerivAt
        (fun s ↦ ∑ j ∈ Finset.range (2 * m), Real.log |degenerateSin lam (s + shift j) a|)
        (∑ j ∈ Finset.range (2 * m),
          c * (degenerateCos lam (t + shift j) a / degenerateSin lam (t + shift j) a)) t := by
    refine HasDerivAt.fun_sum fun j hj ↦ ?_
    have hfun : (fun s ↦ Real.log |degenerateSin lam (s + shift j) a|) =
        fun s ↦ Real.log (degenerateSin lam (s + shift j) a) :=
      funext fun _ ↦ Real.log_abs _
    rw [hfun]
    have hsh : HasDerivAt (fun s : ℝ ↦ s + shift j) 1 t :=
      (hasDerivAt_id t).add_const (shift j)
    have hsin_d :
        HasDerivAt (fun s ↦ degenerateSin lam (s + shift j) a)
          (c * degenerateCos lam (t + shift j) a * 1) t :=
      HasDerivAt.comp (h₂ := fun y ↦ degenerateSin lam y a) t
        (hasDerivAt_degenerateSin (t + shift j) a hpos) hsh
    exact (hsin_d.log (hsin_ne j hj)).congr_deriv (by ring)
  exact (hderiv_lhs.congr_of_eventuallyEq hev_eq.symm).unique hderiv_rhs

/-- Multiple-angle cotangent sum formula for degenerate cotangent: for $1 + \lambda a > 0$,
$a \neq 0$, $m > 0$, and $\sin_\lambda(2mt : a) \neq 0$,
$2m \cot_\lambda(2mt : a) = \sum_{j=0}^{2m-1}
\cot_\lambda\bigl(t + \frac{j\pi}{2m \log e_\lambda(a)} : a\bigr)$. -/
theorem two_mul_degenerateCot_eq_sum_degenerateCot {lam t a : ℝ} {m : ℕ}
    (hpos : 0 < 1 + lam * a) (ha : a ≠ 0) (hm : 0 < m)
    (hsin : degenerateSin lam ((2 * (m : ℝ)) * t) a ≠ 0) :
    (2 * (m : ℝ)) * degenerateCot lam ((2 * (m : ℝ)) * t) a =
      ∑ j ∈ Finset.range (2 * m),
        degenerateCot lam
          (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a))) a := by
  have hc : Real.log (Real.degenerateExp lam 1 a) ≠ 0 := log_degenerateExp_one_ne_zero hpos ha
  have hlog_eq := log_mul_degenerateCos_div_degenerateSin_eq_sum hpos ha hm hsin
  simp_rw [← degenerateCot_def, ← Finset.mul_sum] at hlog_eq
  rw [degenerateCot_def]
  apply mul_left_cancel₀ hc
  calc
    Real.log (Real.degenerateExp lam 1 a) *
        ((2 * (m : ℝ)) * (degenerateCos lam ((2 * (m : ℝ)) * t) a /
          degenerateSin lam ((2 * (m : ℝ)) * t) a)) =
        (2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a) *
          degenerateCos lam ((2 * (m : ℝ)) * t) a /
          degenerateSin lam ((2 * (m : ℝ)) * t) a := by ring
    _ = Real.log (Real.degenerateExp lam 1 a) *
          ∑ j ∈ Finset.range (2 * m),
            degenerateCot lam
              (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a)))
              a := hlog_eq

/-- Angle-scaled representation of the shifted degenerate cotangent: for $1 + \lambda a > 0$,
$a \neq 0$, and $m > 0$,
$\cot_\lambda\bigl(t + \frac{j\pi}{2m \log e_\lambda(a)} : a\bigr)
= \cot\bigl(t \log e_\lambda(a) + \frac{j\pi}{2m}\bigr)$. -/
theorem degenerateCot_shift_eq_cot {lam : ℝ} {m : ℕ} (t a : ℝ) (j : ℕ)
    (hpos : 0 < 1 + lam * a) (ha : a ≠ 0) (hm : 0 < m) :
    degenerateCot lam
        (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a))) a =
      Real.cot (t * Real.log (Real.degenerateExp lam 1 a) + (j : ℝ) * Real.pi / (2 * (m : ℝ))) := by
  have hc : Real.log (Real.degenerateExp lam 1 a) ≠ 0 := log_degenerateExp_one_ne_zero hpos ha
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [degenerateCot_eq_cot _ a hpos]
  congr 1
  field_simp

/-- Classical scaled multiple-angle cotangent sum formula: for $m > 0$ and $\sin(2mat) \neq 0$,
$2m \cot(2mat) = \sum_{j=0}^{2m-1} \cot\bigl(at + \frac{j\pi}{2m}\bigr)$. -/
theorem two_mul_cot_mul_eq_sum_cot {t a : ℝ} {m : ℕ} (hm : 0 < m)
    (hsin : Real.sin ((2 * (m : ℝ)) * a * t) ≠ 0) :
    (2 * (m : ℝ)) * Real.cot ((2 * (m : ℝ)) * a * t) =
      ∑ j ∈ Finset.range (2 * m), Real.cot (a * t + (j : ℝ) * Real.pi / (2 * (m : ℝ))) := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hsin
  have hpos : 0 < 1 + (0 : ℝ) * a := by norm_num
  have hsin0 : degenerateSin 0 ((2 * (m : ℝ)) * t) a ≠ 0 := by
    rw [degenerateSin_zero_left]
    simpa [mul_assoc, mul_comm, mul_left_comm] using hsin
  have h := two_mul_degenerateCot_eq_sum_degenerateCot hpos ha hm hsin0
  rw [degenerateCot_zero_left, show (2 * (m : ℝ)) * t * a = (2 * (m : ℝ)) * a * t by ring] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [degenerateCot_shift_eq_cot t a j hpos ha hm, log_degenerateExp_one_zero_left, mul_comm t a]

/-- Classical unscaled multiple-angle cotangent sum formula: for $m > 0$ and $\sin(2mt) \neq 0$,
$2m \cot(2mt) = \sum_{j=0}^{2m-1} \cot\bigl(t + \frac{j\pi}{2m}\bigr)$. -/
theorem two_mul_cot_eq_sum_cot {t : ℝ} {m : ℕ} (hm : 0 < m)
    (hsin : Real.sin ((2 * (m : ℝ)) * t) ≠ 0) :
    (2 * (m : ℝ)) * Real.cot ((2 * (m : ℝ)) * t) =
      ∑ j ∈ Finset.range (2 * m), Real.cot (t + (j : ℝ) * Real.pi / (2 * (m : ℝ))) := by
  have hsin1 : Real.sin ((2 * (m : ℝ)) * 1 * t) ≠ 0 := by simpa using hsin
  simpa [mul_one, one_mul] using two_mul_cot_mul_eq_sum_cot hm hsin1

/-- Classical $\lambda \to 0$ limit of the shifted degenerate cotangent sum: for $a \neq 0$,
$m > 0$, and $\sin(2mat) \neq 0$,
$\lim_{\lambda \to 0} \sum_{j=0}^{2m-1}
\cot_\lambda\bigl(t + \frac{j\pi}{2m \log e_\lambda(a)} : a\bigr) = 2m \cot(2mat)$. -/
theorem tendsto_sum_degenerateCot_zero {t a : ℝ} {m : ℕ} (ha : a ≠ 0) (hm : 0 < m)
    (hsin : Real.sin ((2 * (m : ℝ)) * a * t) ≠ 0) :
    Filter.Tendsto
      (fun lam ↦
        ∑ j ∈ Finset.range (2 * m),
          degenerateCot lam
            (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * Real.log (Real.degenerateExp lam 1 a))) a)
      (𝓝 0) (𝓝 ((2 * (m : ℝ)) * Real.cot ((2 * (m : ℝ)) * a * t))) := by
  have hsin' : Real.sin (a * ((2 * (m : ℝ)) * t)) ≠ 0 := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hsin
  have hcot := (tendsto_degenerateCot_zero hsin').const_mul (2 * (m : ℝ))
  rw [show a * ((2 * (m : ℝ)) * t) = (2 * (m : ℝ)) * a * t by ring] at hcot
  have hev_sin : ∀ᶠ lam in 𝓝 (0 : ℝ), degenerateSin lam ((2 * (m : ℝ)) * t) a ≠ 0 :=
    (tendsto_degenerateSin_zero ((2 * (m : ℝ)) * t) a).eventually_ne hsin'
  refine hcot.congr' ?_
  filter_upwards [eventually_pos_one_add_mul a, hev_sin] with lam hpos hs
  exact two_mul_degenerateCot_eq_sum_degenerateCot hpos ha hm hs

/-! ### Chebyshev recurrences, odd-multiple polynomial, and degenerate sine product formula -/

/-- Three-term symmetric recurrence for degenerate cosine: for all $k \in \mathbb{Z}$ on
$1 + \lambda a > 0$,
$\cos_\lambda((k+1)x : a) + \cos_\lambda((k-1)x : a) = 2\cos_\lambda(kx : a)\cos_\lambda(x : a)$. -/
theorem degenerateCos_add_one_add_sub_one {lam : ℝ} (k : ℤ) (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    degenerateCos lam (((k : ℝ) + 1) * x) a + degenerateCos lam (((k : ℝ) - 1) * x) a =
      2 * degenerateCos lam ((k : ℝ) * x) a * degenerateCos lam x a := by
  rw [show ((k : ℝ) + 1) * x = (k : ℝ) * x + x by ring,
    show ((k : ℝ) - 1) * x = (k : ℝ) * x - x by ring,
    degenerateCos_add _ x a hpos, degenerateCos_sub _ x a hpos]
  ring

/-- Three-term Chebyshev recurrence for degenerate cosine: for all $k \in \mathbb{Z}$ on
$1 + \lambda a > 0$,
$\cos_\lambda((k+1)x : a) = 2\cos_\lambda(kx : a)\cos_\lambda(x : a) - \cos_\lambda((k-1)x : a)$. -/
theorem degenerateCos_add_one_eq {lam : ℝ} (k : ℤ) (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    degenerateCos lam (((k : ℝ) + 1) * x) a =
      2 * degenerateCos lam ((k : ℝ) * x) a * degenerateCos lam x a -
        degenerateCos lam (((k : ℝ) - 1) * x) a := by
  have h := degenerateCos_add_one_add_sub_one k x a hpos
  linarith

/-- The $n$-th real Chebyshev polynomial of the first kind $T_n \in \mathbb{R}[X]$ has degree
$n$. -/
theorem natDegree_chebyshevT_real (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ n).natDegree = n := by
  simp

/-- Chebyshev polynomial representation of multiple-angle degenerate cosine: for every
$n \in \mathbb{N}$ on $1 + \lambda a > 0$,
$\cos_\lambda(nx : a) = T_n\bigl(\cos_\lambda(x : a)\bigr)$. -/
theorem degenerateCos_nat_mul_eq_eval_chebyshevT {lam : ℝ} (n : ℕ) (x a : ℝ)
    (hpos : 0 < 1 + lam * a) :
    degenerateCos lam ((n : ℝ) * x) a =
      (Polynomial.Chebyshev.T ℝ n).eval (degenerateCos lam x a) := by
  rw [degenerateCos_eq_cos _ a hpos, degenerateCos_eq_cos x a hpos]
  have h := Polynomial.Chebyshev.T_real_cos (x * Real.log (Real.degenerateExp lam 1 a)) n
  rw [Int.cast_natCast, ← mul_assoc] at h
  exact h.symm

/-- Odd-multiple difference identity for degenerate sine: for all $k \in \mathbb{Z}$ on
$1 + \lambda a > 0$,
$\sin_\lambda((2k+1)x : a) - \sin_\lambda((2k-1)x : a)
= 2\cos_\lambda(2kx : a)\sin_\lambda(x : a)$. -/
theorem degenerateSin_two_mul_add_one_sub {lam : ℝ} (k : ℤ) (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    degenerateSin lam ((2 * (k : ℝ) + 1) * x) a - degenerateSin lam ((2 * (k : ℝ) - 1) * x) a =
      2 * degenerateCos lam (2 * (k : ℝ) * x) a * degenerateSin lam x a := by
  rw [show (2 * (k : ℝ) + 1) * x = 2 * (k : ℝ) * x + x by ring,
    show (2 * (k : ℝ) - 1) * x = 2 * (k : ℝ) * x - x by ring,
    degenerateSin_add _ x a hpos, degenerateSin_sub _ x a hpos]
  ring

/-- Even-multiple Chebyshev representation of degenerate cosine in terms of $\cos_\lambda(2x : a)$:
for all $k \in \mathbb{N}$ on $1 + \lambda a > 0$,
$\cos_\lambda(2kx : a) = T_k\bigl(\cos_\lambda(2x : a)\bigr)$. -/
theorem degenerateCos_two_mul_nat_eq_eval_chebyshevT_cos_two_mul {lam : ℝ} (k : ℕ) (x a : ℝ)
    (hpos : 0 < 1 + lam * a) :
    degenerateCos lam (2 * (k : ℝ) * x) a =
      (Polynomial.Chebyshev.T ℝ k).eval (degenerateCos lam (2 * x) a) := by
  rw [show 2 * (k : ℝ) * x = (k : ℝ) * (2 * x) by ring,
    degenerateCos_nat_mul_eq_eval_chebyshevT k (2 * x) a hpos]

/-- Even-multiple Chebyshev representation of degenerate cosine in terms of
$1 - 2\sin_\lambda^2(x : a)$: for all $k \in \mathbb{N}$ on $1 + \lambda a > 0$,
$\cos_\lambda(2kx : a) = T_k\bigl(1 - 2\sin_\lambda^2(x : a)\bigr)$. -/
theorem degenerateCos_two_mul_nat_eq_eval_chebyshevT {lam : ℝ} (k : ℕ) (x a : ℝ)
    (hpos : 0 < 1 + lam * a) :
    degenerateCos lam (2 * (k : ℝ) * x) a =
      (Polynomial.Chebyshev.T ℝ k).eval (1 - 2 * degenerateSin lam x a ^ 2) := by
  rw [degenerateCos_two_mul_nat_eq_eval_chebyshevT_cos_two_mul k x a hpos,
    degenerateCos_two_mul_eq_one_sub_two_sin_sq x a hpos]

/-- Telescoping Chebyshev sum representation of odd-multiple degenerate sine: for all
$m \in \mathbb{N}$ on $1 + \lambda a > 0$,
$\sin_\lambda((2m+1)x : a) = \sin_\lambda(x : a)\Bigl(1 + 2\sum_{k=1}^m
T_k\bigl(1 - 2\sin_\lambda^2(x : a)\bigr)\Bigr)$. -/
theorem degenerateSin_odd_mul_eq_sum_chebyshevT {lam : ℝ} (m : ℕ) (x a : ℝ)
    (hpos : 0 < 1 + lam * a) :
    degenerateSin lam ((2 * (m : ℝ) + 1) * x) a =
      degenerateSin lam x a *
        (1 + 2 * ∑ k ∈ Finset.Icc 1 m,
          (Polynomial.Chebyshev.T ℝ k).eval (1 - 2 * degenerateSin lam x a ^ 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := degenerateSin_two_mul_add_one_sub ((m + 1 : ℕ) : ℤ) x a hpos
    rw [Int.cast_natCast] at hstep
    have hprev : (2 * ((m + 1 : ℕ) : ℝ) - 1) * x = (2 * (m : ℝ) + 1) * x := by
      push_cast
      ring
    have hcos := degenerateCos_two_mul_nat_eq_eval_chebyshevT (m + 1) x a hpos
    rw [hprev, ih, hcos] at hstep
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    linarith

/-- The degree-$m$ odd-multiple sine polynomial
$K_m(X) = 1 + 2\sum_{k=1}^m T_k(1 - 2X) \in \mathbb{R}[X]$ satisfying
$\sin_\lambda((2m+1)x : a) = \sin_\lambda(x : a)\, K_m\bigl(\sin_\lambda^2(x : a)\bigr)$. -/
noncomputable def oddSinPoly (m : ℕ) : ℝ[X] :=
  1 + 2 * ∑ k ∈ Finset.Icc 1 m, (Polynomial.Chebyshev.T ℝ k).comp (1 - 2 * Polynomial.X)

/-- Unfolding identity for `oddSinPoly`. -/
theorem oddSinPoly_def (m : ℕ) :
    oddSinPoly m =
      1 + 2 * ∑ k ∈ Finset.Icc 1 m, (Polynomial.Chebyshev.T ℝ k).comp (1 - 2 * Polynomial.X) := by
  rfl

/-- Base polynomial $K_0(X) = 1$. -/
@[simp, grind =]
theorem oddSinPoly_zero : oddSinPoly 0 = 1 := by
  simp [oddSinPoly_def]

private lemma degree_chebyshevT_comp_one_sub_two_X (k : ℕ) :
    ((Polynomial.Chebyshev.T ℝ k).comp (1 - 2 * Polynomial.X)).degree = k := by
  have hlin : (1 - 2 * (Polynomial.X : ℝ[X])).degree = 1 := by
    rw [sub_eq_add_neg, add_comm, ← Polynomial.C_ofNat, ← neg_mul, ← Polynomial.C_neg]
    have hne : (-2 : ℝ) ≠ 0 := by norm_num
    rw [Polynomial.degree_add_eq_left_of_degree_lt]
    · exact Polynomial.degree_C_mul_X hne
    · rw [Polynomial.degree_one, Polynomial.degree_C_mul_X hne]
      exact zero_lt_one
  have hpos : (0 : WithBot ℕ) < (1 - 2 * (Polynomial.X : ℝ[X])).degree := by
    rw [hlin]
    exact zero_lt_one
  rw [Polynomial.degree_comp hpos, hlin, mul_one, Polynomial.Chebyshev.degree_T, Int.natAbs_natCast]

/-- For every $m \in \mathbb{N}$, the polynomial $K_m \in \mathbb{R}[X]$ has degree $m$. -/
theorem degree_oddSinPoly (m : ℕ) : (oddSinPoly m).degree = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec : oddSinPoly (m + 1) =
        oddSinPoly m +
          Polynomial.C 2 *
            ((Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).comp (1 - 2 * Polynomial.X)) := by
      rw [oddSinPoly_def, oddSinPoly_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add,
        ← add_assoc, Polynomial.C_ofNat]
    have hdeg_top :
        (Polynomial.C (2 : ℝ) *
          ((Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).comp (1 - 2 * Polynomial.X))).degree =
          ((m + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_C_mul two_ne_zero, degree_chebyshevT_comp_one_sub_two_X]
    rw [hrec, Polynomial.degree_add_eq_right_of_degree_lt]
    · exact hdeg_top
    · rw [ih, hdeg_top]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)

/-- For every $m \in \mathbb{N}$, the polynomial $K_m \in \mathbb{R}[X]$ has natural degree $m$. -/
theorem natDegree_oddSinPoly (m : ℕ) : (oddSinPoly m).natDegree = m :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_oddSinPoly m)

/-- Polynomial representation of odd-multiple degenerate sine: for all $m \in \mathbb{N}$ on
$1 + \lambda a > 0$,
$\sin_\lambda((2m+1)x : a) = \sin_\lambda(x : a)\, K_m\bigl(\sin_\lambda^2(x : a)\bigr)$. -/
theorem degenerateSin_odd_mul_eq_mul_eval_oddSinPoly {lam : ℝ} (m : ℕ) (x a : ℝ)
    (hpos : 0 < 1 + lam * a) :
    degenerateSin lam ((2 * (m : ℝ) + 1) * x) a =
      degenerateSin lam x a * (oddSinPoly m).eval (degenerateSin lam x a ^ 2) := by
  rw [degenerateSin_odd_mul_eq_sum_chebyshevT m x a hpos, oddSinPoly_def]
  simp [Polynomial.eval_finsetSum]

/-- Strict positivity $\sin\bigl(\frac{k\pi}{2m+1}\bigr) > 0$ for every integer $1 \le k \le m$. -/
theorem sin_pi_div_odd_pos {m k : ℕ} (hk : k ∈ Finset.Icc 1 m) :
    0 < Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) := by
  rw [Finset.mem_Icc] at hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
  have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk.2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < 2 * (m : ℝ) + 1 := by positivity
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ hden]
    nlinarith

/-- Root property of $K_m$: for every $1 \le k \le m$,
$K_m\bigl(\sin^2\bigl(\frac{k\pi}{2m+1}\bigr)\bigr) = 0$. -/
theorem eval_oddSinPoly_sin_sq_eq_zero {m k : ℕ} (hk : k ∈ Finset.Icc 1 m) :
    (oddSinPoly m).eval (Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2) = 0 := by
  have hden : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have hpos : 0 < 1 + (0 : ℝ) * 1 := by norm_num
  have hpoly :=
    degenerateSin_odd_mul_eq_mul_eval_oddSinPoly m ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) 1 hpos
  simp only [degenerateSin_zero_left, mul_one] at hpoly
  have hlhs : Real.sin ((2 * (m : ℝ) + 1) * ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1))) = 0 := by
    have hcancel :
        (2 * (m : ℝ) + 1) * ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) = (k : ℝ) * Real.pi := by
      field_simp
    rw [hcancel, Real.sin_nat_mul_pi]
  rw [hlhs] at hpoly
  exact (mul_eq_zero.mp hpoly.symm).resolve_left (sin_pi_div_odd_pos hk).ne'

/-- Constant-term evaluation $K_m(0) = 2m + 1$ for every $m \in \mathbb{N}$. -/
@[simp, grind =]
theorem eval_zero_oddSinPoly (m : ℕ) : (oddSinPoly m).eval 0 = 2 * (m : ℝ) + 1 := by
  rw [oddSinPoly_def]
  simp [Polynomial.eval_finsetSum]
  ring

/-- Small-angle limit $\lim_{x \to 0,\; x \neq 0}
\frac{\sin_\lambda((2m+1)x : a)}{\sin_\lambda(x : a)} = 2m + 1$ for all $m \in \mathbb{N}$ on
$1 + \lambda a > 0$ with $a \neq 0$. -/
theorem tendsto_degenerateSin_odd_div_degenerateSin {lam a : ℝ} (m : ℕ)
    (hpos : 0 < 1 + lam * a) (ha : a ≠ 0) :
    Filter.Tendsto
      (fun x ↦ degenerateSin lam ((2 * (m : ℝ) + 1) * x) a / degenerateSin lam x a)
      (𝓝[≠] 0) (𝓝 (2 * (m : ℝ) + 1)) := by
  set c := Real.log (Real.degenerateExp lam 1 a)
  have hc : c ≠ 0 := log_degenerateExp_one_ne_zero hpos ha
  have hpi : 0 < Real.pi / |c| := div_pos Real.pi_pos (abs_pos.mpr hc)
  have hcont : Continuous (fun x : ℝ ↦ (oddSinPoly m).eval (degenerateSin lam x a ^ 2)) :=
    (oddSinPoly m).continuous.comp ((continuous_degenerateSin_mid a hpos).pow 2)
  have htend :
      Filter.Tendsto (fun x : ℝ ↦ (oddSinPoly m).eval (degenerateSin lam x a ^ 2))
        (𝓝[≠] 0) (𝓝 (2 * (m : ℝ) + 1)) := by
    have h0 := hcont.tendsto 0
    rw [degenerateSin_zero_mid, sq, zero_mul, eval_zero_oddSinPoly] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  have hball : Metric.ball (0 : ℝ) (Real.pi / |c|) ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hpi)
  have hne_mem : ({(0 : ℝ)}ᶜ : Set ℝ) ∈ 𝓝[≠] (0 : ℝ) := self_mem_nhdsWithin
  filter_upwards [hball, hne_mem] with x hx_ball hx_ne
  have hx_lt : |x| < Real.pi / |c| := by simpa [Real.dist_eq] using hx_ball
  have hxc_lt : |x * c| < Real.pi := by
    rw [abs_mul]
    exact (lt_div_iff₀ (abs_pos.mpr hc)).mp hx_lt
  have hsin_ne : degenerateSin lam x a ≠ 0 := by
    rw [degenerateSin_eq_sin x a hpos]
    have hxc_ne : x * c ≠ 0 := mul_ne_zero (Set.mem_compl_singleton_iff.mp hx_ne) hc
    rcases lt_or_gt_of_ne hxc_ne with hneg | hgt
    · have h1 : -Real.pi < x * c := (abs_lt.mp hxc_lt).1
      have hpos_sin : 0 < Real.sin (-(x * c)) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_neg] at hpos_sin
      linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi hgt (abs_lt.mp hxc_lt).2).ne'
  rw [degenerateSin_odd_mul_eq_mul_eval_oddSinPoly m x a hpos, mul_div_cancel_left₀ _ hsin_ne]

/-- Product factorization of the polynomial $K_m \in \mathbb{R}[X]$: for every $m \in \mathbb{N}$,
$K_m(X) = (2m + 1) \prod_{k=1}^m \Bigl(1 - \frac{X}{\sin^2(k\pi / (2m+1))}\Bigr)$. -/
theorem oddSinPoly_eq_prod (m : ℕ) :
    oddSinPoly m =
      Polynomial.C (2 * (m : ℝ) + 1) *
        ∏ k ∈ Finset.Icc 1 m,
          (1 - Polynomial.C ((Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2)⁻¹) *
            Polynomial.X) := by
  set Q : ℝ[X] :=
    Polynomial.C (2 * (m : ℝ) + 1) *
      ∏ k ∈ Finset.Icc 1 m,
        (1 - Polynomial.C ((Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2)⁻¹) *
          Polynomial.X)
  have hdeg_Q : Q.natDegree ≤ m := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le (Finset.Icc 1 m) _).trans ?_
    have hfac : ∀ k ∈ Finset.Icc 1 m,
        (1 - Polynomial.C ((Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2)⁻¹) *
          Polynomial.X).natDegree ≤ 1 := by
      intro k _
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp only [Polynomial.natDegree_one, zero_le, sup_of_le_right]
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    refine (Finset.sum_le_sum hfac).trans ?_
    simp
  let f : Fin (m + 1) → ℝ := fun i ↦
    if i.val = 0 then 0 else Real.sin ((i.val : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2
  have hf_inj : Function.Injective f := by
    intro i j hij
    ext
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 0
      · omega
      · exfalso
        have hmem_j : j.val ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hpos_j : 0 < f j := by
          simp only [f, hj, ↓reduceIte]
          exact sq_pos_of_pos (sin_pi_div_odd_pos hmem_j)
        simp only [f, hi, ↓reduceIte] at hij
        linarith
    · by_cases hj : j.val = 0
      · exfalso
        have hmem_i : i.val ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hpos_i : 0 < f i := by
          simp only [f, hi, ↓reduceIte]
          exact sq_pos_of_pos (sin_pi_div_odd_pos hmem_i)
        simp only [f, hj, ↓reduceIte] at hij
        linarith
      · have hmem_i : i.val ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hmem_j : j.val ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        simp only [f, hi, hj, ↓reduceIte] at hij
        have hsin_eq :
            Real.sin ((i.val : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) =
              Real.sin ((j.val : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) := by
          have h1 := (sin_pi_div_odd_pos hmem_i).le
          have h2 := (sin_pi_div_odd_pos hmem_j).le
          nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hij]
        have hIcc : ∀ {k : ℕ}, k ∈ Finset.Icc 1 m →
            (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
          intro k hk
          rw [Finset.mem_Icc] at hk
          have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk.2
          have hpi : 0 < Real.pi := Real.pi_pos
          have hden : 0 < 2 * (m : ℝ) + 1 := by positivity
          refine ⟨?_, ?_⟩
          · have hnn : 0 ≤ (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1) := by positivity
            linarith
          · rw [div_le_div_iff₀ hden two_pos]
            nlinarith
        have harg_eq := Real.strictMonoOn_sin.injOn (hIcc hmem_i) (hIcc hmem_j) hsin_eq
        have hden_ne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        have hcast_eq : (i.val : ℝ) = (j.val : ℝ) := by
          apply mul_right_cancel₀ hpi_ne
          exact (div_left_inj₀ hden_ne).mp harg_eq
        exact_mod_cast hcast_eq
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq (oddSinPoly m) Q hf_inj (fun i ↦ ?_) ?_
  · by_cases hi : i.val = 0
    · simp [f, hi, Q, Polynomial.eval_prod]
    · have hmem : i.val ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hne : Real.sin ((i.val : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (sin_pi_div_odd_pos hmem).ne'
      simp only [f, hi, ↓reduceIte]
      rw [eval_oddSinPoly_sin_sq_eq_zero hmem]
      symm
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hmem ?_)
      simp [hne]
  · rw [Fintype.card_fin, natDegree_oddSinPoly]
    omega

/-- Pointwise evaluation of the product factorization of $K_m$: for all $m \in \mathbb{N}$ and
$x \in \mathbb{R}$,
$K_m(x) = (2m + 1) \prod_{k=1}^m \Bigl(1 - \frac{x}{\sin^2(k\pi / (2m+1))}\Bigr)$. -/
theorem eval_oddSinPoly_eq_prod (m : ℕ) (x : ℝ) :
    (oddSinPoly m).eval x =
      (2 * (m : ℝ) + 1) *
        ∏ k ∈ Finset.Icc 1 m, (1 - x / Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2) := by
  rw [oddSinPoly_eq_prod m, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp [div_eq_inv_mul]

/-- Odd-multiple product formula for the degenerate sine function: for all $m \in \mathbb{N}$ and
$x, a \in \mathbb{R}$ satisfying $1 + \lambda a > 0$,
$\sin_\lambda((2m+1)x : a) = (2m + 1)\sin_\lambda(x : a)
\prod_{k=1}^m \Bigl(1 - \frac{\sin_\lambda^2(x : a)}{\sin^2(k\pi / (2m+1))}\Bigr)$. -/
theorem degenerateSin_odd_mul_eq_prod {lam : ℝ} (m : ℕ) (x a : ℝ) (hpos : 0 < 1 + lam * a) :
    degenerateSin lam ((2 * (m : ℝ) + 1) * x) a =
      (2 * (m : ℝ) + 1) * degenerateSin lam x a *
        ∏ k ∈ Finset.Icc 1 m,
          (1 - degenerateSin lam x a ^ 2 /
            Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2) := by
  rw [degenerateSin_odd_mul_eq_mul_eval_oddSinPoly m x a hpos, eval_oddSinPoly_eq_prod]
  ring

/-- Classical scaled odd-multiple sine product formula: for all $m \in \mathbb{N}$ and
$a, x \in \mathbb{R}$,
$\sin((2m+1)ax) = (2m + 1)\sin(ax)
\prod_{k=1}^m \Bigl(1 - \frac{\sin^2(ax)}{\sin^2(k\pi / (2m+1))}\Bigr)$. -/
theorem sin_odd_mul_mul_eq_prod (m : ℕ) (a x : ℝ) :
    Real.sin ((2 * (m : ℝ) + 1) * a * x) =
      (2 * (m : ℝ) + 1) * Real.sin (a * x) *
        ∏ k ∈ Finset.Icc 1 m,
          (1 - Real.sin (a * x) ^ 2 / Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2) := by
  have h := degenerateSin_odd_mul_eq_prod (lam := 0) m x a (by norm_num)
  simp only [degenerateSin_zero_left] at h
  simpa [mul_assoc, mul_comm, mul_left_comm] using h

/-- Classical unscaled odd-multiple sine product formula: for all $m \in \mathbb{N}$ and
$x \in \mathbb{R}$,
$\sin((2m+1)x) = (2m + 1)\sin(x)
\prod_{k=1}^m \Bigl(1 - \frac{\sin^2(x)}{\sin^2(k\pi / (2m+1))}\Bigr)$. -/
theorem sin_odd_mul_eq_prod (m : ℕ) (x : ℝ) :
    Real.sin ((2 * (m : ℝ) + 1) * x) =
      (2 * (m : ℝ) + 1) * Real.sin x *
        ∏ k ∈ Finset.Icc 1 m,
          (1 - Real.sin x ^ 2 / Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2) := by
  simpa using sin_odd_mul_mul_eq_prod m 1 x

/-- Classical $\lambda \to 0$ limit of the odd-multiple degenerate sine product: for all
$m \in \mathbb{N}$ and $x, a \in \mathbb{R}$,
$\lim_{\lambda \to 0} (2m + 1)\sin_\lambda(x : a)
\prod_{k=1}^m \Bigl(1 - \frac{\sin_\lambda^2(x : a)}{\sin^2(k\pi / (2m+1))}\Bigr)
= \sin((2m+1)ax)$. -/
theorem tendsto_degenerateSin_odd_prod_zero (m : ℕ) (x a : ℝ) :
    Filter.Tendsto
      (fun lam ↦
        (2 * (m : ℝ) + 1) * degenerateSin lam x a *
          ∏ k ∈ Finset.Icc 1 m,
            (1 - degenerateSin lam x a ^ 2 /
              Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2))
      (𝓝 0) (𝓝 (Real.sin ((2 * (m : ℝ) + 1) * a * x))) := by
  have hsin := tendsto_degenerateSin_zero ((2 * (m : ℝ) + 1) * x) a
  rw [show a * ((2 * (m : ℝ) + 1) * x) = (2 * (m : ℝ) + 1) * a * x by ring] at hsin
  refine hsin.congr' ?_
  filter_upwards [eventually_pos_one_add_mul a] with lam hpos
  exact degenerateSin_odd_mul_eq_prod m x a hpos

/-! ### Joint intended-domain non-vacuity witness -/

/-- Joint intended-domain non-vacuity witness: exhibits the concrete non-degenerate parameters
$(\lambda, a, m, t) = \bigl(\frac{1}{2}, 1, 2, \frac{\pi}{16 \log e_{1/2}(1)}\bigr)$ inside the
analytic convergence disk $|\lambda a| < 1$ with $\lambda \neq 0$, $a \neq 0$, $1 + \lambda a > 0$,
$m \ge 2$, and $t \neq 0$, verifying simultaneously the nonvanishing hypothesis
$\sin_{1/2}(4t : 1) = \frac{\sqrt{2}}{2} \neq 0$, the multiple-angle tangent sum evaluation $-4$,
the multiple-angle cotangent sum evaluation $4$, the $m = 2$ odd-multiple degenerate sine
evaluation $\sin_{1/2}\bigl(5 \cdot \frac{\pi}{30 \log e_{1/2}(1)} : 1\bigr) = \frac{1}{2}$, and
genuine $\lambda \neq 0$ deformation $\cos_{1/2}(1 : 1) \neq \cos 1$. -/
theorem exists_multipleAngle_intended_domain_witness :
    let lam : ℝ := 1 / 2
    let a : ℝ := 1
    let m : ℕ := 2
    let c : ℝ := Real.log (Real.degenerateExp lam 1 a)
    let t : ℝ := Real.pi / (16 * c)
    lam ≠ 0 ∧
      a ≠ 0 ∧
      |lam * a| < 1 ∧
      0 < 1 + lam * a ∧
      2 ≤ m ∧
      t ≠ 0 ∧
      degenerateSin lam ((2 * (m : ℝ)) * t) a = √2 / 2 ∧
      degenerateSin lam ((2 * (m : ℝ)) * t) a ≠ 0 ∧
      (∑ j ∈ Finset.range (2 * m),
        degenerateTan lam (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * c)) a) = -4 ∧
      (∑ j ∈ Finset.range (2 * m),
        degenerateCot lam (t + (j : ℝ) * Real.pi / ((2 * (m : ℝ)) * c)) a) = 4 ∧
      (2 * (m : ℝ) + 1) * degenerateSin lam (Real.pi / (30 * c)) a *
          (∏ k ∈ Finset.Icc 1 m,
            (1 - degenerateSin lam (Real.pi / (30 * c)) a ^ 2 /
              Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2)) = 1 / 2 ∧
      degenerateCos lam 1 a ≠ Real.cos 1 := by
  dsimp only
  have hlam : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have ha : (1 : ℝ) ≠ 0 := one_ne_zero
  have hdisk : |(1 / 2 : ℝ) * 1| < 1 := by norm_num
  have hpos : 0 < 1 + (1 / 2 : ℝ) * 1 := by norm_num
  have hm : 0 < (2 : ℕ) := by decide
  set c := Real.log (Real.degenerateExp (1 / 2) 1 1)
  have hc_eq : c = 2 * Real.log (3 / 2) := by
    change Real.log (Real.degenerateExp (1 / 2) 1 1) = 2 * Real.log (3 / 2)
    rw [log_degenerateExp_one_of_ne_zero hlam hpos]
    norm_num
    ring
  have hc_pos : 0 < c := by
    rw [hc_eq]
    exact mul_pos two_pos (Real.log_pos (by norm_num))
  have hc_ne : c ≠ 0 := hc_pos.ne'
  set t := Real.pi / (16 * c)
  have ht_ne : t ≠ 0 := div_ne_zero Real.pi_ne_zero (mul_ne_zero (by norm_num) hc_ne)
  have h4tc : (2 * ((2 : ℕ) : ℝ)) * t * c = Real.pi / 4 := by
    simp only [t, Nat.cast_ofNat]
    field_simp
    ring
  have hsin_val : degenerateSin (1 / 2) ((2 * ((2 : ℕ) : ℝ)) * t) 1 = √2 / 2 := by
    rw [degenerateSin_eq_sin _ 1 hpos, h4tc, Real.sin_pi_div_four]
  have hsin_ne : degenerateSin (1 / 2) ((2 * ((2 : ℕ) : ℝ)) * t) 1 ≠ 0 := by
    rw [hsin_val]
    positivity
  have hcot_val : degenerateCot (1 / 2) ((2 * ((2 : ℕ) : ℝ)) * t) 1 = 1 := by
    rw [degenerateCot_eq_cos_div_sin _ 1 hpos, h4tc, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity)]
  have hsum_tan :
      (∑ j ∈ Finset.range (2 * 2),
        degenerateTan (1 / 2) (t + (j : ℝ) * Real.pi / ((2 * ((2 : ℕ) : ℝ)) * c)) 1) = -4 := by
    rw [← neg_two_mul_degenerateCot_eq_sum_degenerateTan hpos ha hm hsin_ne, hcot_val]
    norm_num
  have hsum_cot :
      (∑ j ∈ Finset.range (2 * 2),
        degenerateCot (1 / 2) (t + (j : ℝ) * Real.pi / ((2 * ((2 : ℕ) : ℝ)) * c)) 1) = 4 := by
    rw [← two_mul_degenerateCot_eq_sum_degenerateCot hpos ha hm hsin_ne, hcot_val]
    norm_num
  have hprod_sin :
      (2 * ((2 : ℕ) : ℝ) + 1) * degenerateSin (1 / 2) (Real.pi / (30 * c)) 1 *
        (∏ k ∈ Finset.Icc (1 : ℕ) 2,
          (1 - degenerateSin (1 / 2) (Real.pi / (30 * c)) 1 ^ 2 /
            Real.sin ((k : ℝ) * Real.pi / (2 * ((2 : ℕ) : ℝ) + 1)) ^ 2)) = 1 / 2 := by
    rw [← degenerateSin_odd_mul_eq_prod 2 (Real.pi / (30 * c)) 1 hpos,
      degenerateSin_eq_sin _ 1 hpos]
    have harg : (2 * ((2 : ℕ) : ℝ) + 1) * (Real.pi / (30 * c)) * c = Real.pi / 6 := by
      simp only [Nat.cast_ofNat]
      field_simp
      ring
    rw [harg, Real.sin_pi_div_six]
  have hdeform : degenerateCos (1 / 2) 1 1 ≠ Real.cos 1 := by
    rw [degenerateCos_eq_cos 1 1 hpos, one_mul]
    have hc_lt_one : c < 1 := by
      have hlt_half : (1 / 2 : ℝ) + 1 < Real.exp (1 / 2) :=
        Real.add_one_lt_exp (by norm_num)
      have hlog_lt : Real.log (3 / 2) < 1 / 2 := by
        have h1 : (3 / 2 : ℝ) < Real.exp (1 / 2) := by linarith
        exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h1
      linarith [hc_eq]
    have hpi : 1 ≤ Real.pi := le_trans (by norm_num : (1 : ℝ) ≤ 2) Real.two_le_pi
    exact (Real.strictAntiOn_cos ⟨hc_pos.le, hc_lt_one.le.trans hpi⟩ ⟨by norm_num, hpi⟩
      hc_lt_one).ne'
  exact ⟨hlam, ha, hdisk, hpos, le_rfl, ht_ne, hsin_val, hsin_ne, hsum_tan, hsum_cot, hprod_sin,
    hdeform⟩

end Papers.arxiv_2410_01199
