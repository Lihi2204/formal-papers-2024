module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tayebeh Taheri, Alireza Afzal Aghaei,
   Kourosh Parand, "Accelerating Fractional PINNs using Operational Matrices of Derivative",
   arXiv:2401.14081 (v1), https://arxiv.org/abs/2401.14081. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Caputo Fractional Derivatives and Non-Uniform L1 Discretization

Formalizes Section 2 of Taheri, Afzal Aghaei, and Parand (`arXiv:2401.14081v1`):
1. Integral representations of the Euler Gamma function, left-sided Riemann–Liouville fractional
   derivatives, and Caputo fractional derivatives on canonical Mathlib and PaperLib operators
   (`Real.Gamma`, `MeasureTheory.riemannLiouvilleDerivOrder`, `MeasureTheory.caputoDerivOrder`,
   `MeasureTheory.caputoDeriv`).
2. Higher-order fractional derivative decompositions for $q = n + \alpha$ ($0 < \alpha < 1$),
   together with concrete counterexamples to the literal identity $D^q[f] = D^n[D^{1-\alpha}[f]]$.
3. Non-uniform L1 discretization of the Caputo fractional derivative of order $0 < \alpha < 1$ on
   $0 = t_0 < t_1 < \dots < t_n$: exact integral/telescoping identity, zero weight sum, exactness
   on affine functions, weight positivity and monotonicity, quantitative $C^2$ truncation error
   bound, equidistant grid specialization $t_k = k h$, and a sign counterexample for the literal
   proof weights.

## Main declarations

- `Papers.arxiv_2401_14081.gammaIntegral_eq_Gamma`,
  `Papers.arxiv_2401_14081.riemannLiouvilleDerivOrder_eq_iteratedDeriv_integral`,
  `Papers.arxiv_2401_14081.caputoDerivOrder_eq_integral`,
  `Papers.arxiv_2401_14081.caputoDeriv_eq_integral`: integral bridges for Section 2,
  Definitions 1 and 2.
- `Papers.arxiv_2401_14081.riemannLiouvilleDerivOrder_nat_add_eq_iteratedDeriv`,
  `Papers.arxiv_2401_14081.riemannLiouvilleDerivOrder_nat_add_eq_iteratedDeriv_deriv`,
  `Papers.arxiv_2401_14081.caputoDerivOrder_nat_add_eq_riemannLiouvilleIntegral`,
  `Papers.arxiv_2401_14081.caputoDerivOrder_nat_add_eq_caputoDeriv_iteratedDeriv`,
  `Papers.arxiv_2401_14081.exists_counterexample_literalProperty1_rl`,
  `Papers.arxiv_2401_14081.exists_counterexample_literalProperty1_caputo`: higher-order
  fractional derivative decompositions and literal-statement counterexamples.
- `Papers.arxiv_2401_14081.l1Mu`, `Papers.arxiv_2401_14081.l1Weight`,
  `Papers.arxiv_2401_14081.literalL1Weight`, `Papers.arxiv_2401_14081.l1Approx`,
  `Papers.arxiv_2401_14081.literalL1Approx`,
  `Papers.arxiv_2401_14081.exists_counterexample_literalL1Weight_sign`,
  `Papers.arxiv_2401_14081.l1Approx_eq_integral_piecewise`,
  `Papers.arxiv_2401_14081.sum_l1Weight_eq_zero`,
  `Papers.arxiv_2401_14081.l1Approx_affine_eq_caputoDeriv`,
  `Papers.arxiv_2401_14081.l1Mu_pos`, `Papers.arxiv_2401_14081.l1Mu_strictMono`,
  `Papers.arxiv_2401_14081.l1Weight_neg_of_lt`, `Papers.arxiv_2401_14081.l1Weight_last_pos`,
  `Papers.arxiv_2401_14081.abs_caputoDeriv_sub_l1Approx_le`,
  `Papers.arxiv_2401_14081.l1Mu_equidistant`: L1 discretization theory and equidistant
  specialization.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.14081v1`, Section 2):
- Definition 1 (lines 134–144, eqs. (1)–(2)): `gammaIntegral_eq_Gamma`,
  `riemannLiouvilleDerivOrder_eq_iteratedDeriv_integral`.
- Definition 2 (lines 149–154, eq. (3)): `caputoDerivOrder_eq_integral`, `caputoDeriv_eq_integral`.
- Property 1 (lines 157–162) & Corollary 2 (lines 219–221):
  `riemannLiouvilleDerivOrder_nat_add_eq_iteratedDeriv`,
  `riemannLiouvilleDerivOrder_nat_add_eq_iteratedDeriv_deriv`,
  `caputoDerivOrder_nat_add_eq_riemannLiouvilleIntegral`,
  `caputoDerivOrder_nat_add_eq_caputoDeriv_iteratedDeriv`,
  `exists_counterexample_literalProperty1_rl`, `exists_counterexample_literalProperty1_caputo`.
- Theorem 1 (lines 163–209, eq. (4)): `l1Mu`, `l1Weight`, `literalL1Weight`,
  `l1Approx`, `literalL1Approx`, `exists_counterexample_literalL1Weight_sign`,
  `l1Approx_eq_integral_piecewise`, `sum_l1Weight_eq_zero`, `l1Approx_affine_eq_caputoDeriv`,
  `l1Mu_pos`, `l1Mu_strictMono`, `l1Weight_neg_of_lt`, `l1Weight_last_pos`,
  `abs_caputoDeriv_sub_l1Approx_le`.
- Corollary 1 (lines 210–218): `l1Mu_equidistant`.

## Formalization notes

1. Property 1 and Corollary 2 state $D^q[f] = D^n[D^{1-\alpha}[f]]$ for $q = n + \alpha$, which has
   total order $n + 1 - \alpha \ne n + \alpha$ when $\alpha \ne 1/2$ (and fails for Caputo
   derivatives even at $\alpha = 1/2$ when $f'(a) \ne 0$). Counterexamples are proved in
   `exists_counterexample_literalProperty1_rl` and `exists_counterexample_literalProperty1_caputo`.
2. In the proof of Theorem 1 (lines 192–208), $f(t_{k+1}) - f(t_k)$ is flipped to
   $f(t_k) - f(t_{k+1})$ without a minus sign, negating $\omega_k$. Disproved on affine
   functions in `exists_counterexample_literalL1Weight_sign` and repaired in `l1Weight`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2401_14081

/-! ### Definitions 1 & 2: Gamma Function, Riemann–Liouville, and Caputo Derivatives -/

section FractionalDefinitions

/-- Euler Gamma integral representation $\Gamma(z) = \int_0^\infty e^{-t} t^{z-1}\,\mathrm{d}t$
for $z > 0$. -/
theorem gammaIntegral_eq_Gamma {z : ℝ} (hz : 0 < z) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (z - 1) = Real.Gamma z :=
  (Real.Gamma_eq_integral hz).symm

/-- Integral representation of the $k$-th ceiling left-sided Riemann–Liouville fractional
derivative of order $\alpha$ anchored at $a$. -/
theorem riemannLiouvilleDerivOrder_eq_iteratedDeriv_integral (k : ℕ) (α a : ℝ) (f : ℝ → ℝ)
    (x : ℝ) :
    riemannLiouvilleDerivOrder k α a f x =
      iteratedDeriv k
        (fun y ↦ (1 / Real.Gamma ((k : ℝ) - α)) * ∫ t in Ioo a y, (y - t) ^ ((k : ℝ) - α - 1) * f t)
        x := by
  rw [riemannLiouvilleDerivOrder_def]
  congr 1
  ext y
  rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [smul_eq_mul]
  ring

/-- Integral representation of the $n$-th ceiling left-sided Caputo fractional derivative of
order $\alpha$ anchored at $a$. -/
theorem caputoDerivOrder_eq_integral (n : ℕ) (α a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    caputoDerivOrder n α a f x =
      (1 / Real.Gamma ((n : ℝ) - α)) *
        ∫ t in Ioo a x, iteratedDeriv n f t / (x - t) ^ (α + 1 - (n : ℝ)) := by
  rw [caputoDerivOrder_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hxt : 0 < x - t := sub_pos.mpr ht.2
  rw [smul_eq_mul, show (n : ℝ) - α - 1 = -(α + 1 - (n : ℝ)) by ring, Real.rpow_neg hxt.le]
  ring

/-- First-order ($0 < \alpha < 1$, ceiling $n = 1$) Caputo fractional derivative integral
formula. -/
theorem caputoDeriv_eq_integral (α a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    caputoDeriv α a f x =
      (1 / Real.Gamma (1 - α)) * ∫ t in Ioo a x, deriv f t / (x - t) ^ α := by
  rw [← caputoDerivOrder_one, caputoDerivOrder_eq_integral]
  simp only [Nat.cast_one, add_sub_cancel_right, iteratedDeriv_one]

end FractionalDefinitions

/-! ### Property 1 & Corollary 2: Higher-Order Fractional Derivative Decompositions -/

section HigherOrderDecomposition

/-- True Riemann–Liouville decomposition for $q = n + \alpha$ (ceiling $n + 1$):
$D_{a^+}^{n+1, n+\alpha} f = \frac{\mathrm{d}^{n+1}}{\mathrm{d}x^{n+1}} (I_{a^+}^{1-\alpha} f)$. -/
theorem riemannLiouvilleDerivOrder_nat_add_eq_iteratedDeriv (n : ℕ) (α a : ℝ) (f : ℝ → ℝ)
    (x : ℝ) :
    riemannLiouvilleDerivOrder (n + 1) ((n : ℝ) + α) a f x =
      iteratedDeriv (n + 1) (riemannLiouvilleIntegral (1 - α) a f) x := by
  rw [riemannLiouvilleDerivOrder_def,
    show ((n + 1 : ℕ) : ℝ) - ((n : ℝ) + α) = 1 - α by push_cast; ring]

/-- Iterated integer derivative of an order-$\alpha$ Riemann–Liouville derivative:
$D_{a^+}^{n+1, n+\alpha} f = \frac{\mathrm{d}^n}{\mathrm{d}x^n} (D_{a^+}^\alpha f)$. -/
theorem riemannLiouvilleDerivOrder_nat_add_eq_iteratedDeriv_deriv (n : ℕ) (α a : ℝ) (f : ℝ → ℝ)
    (x : ℝ) :
    riemannLiouvilleDerivOrder (n + 1) ((n : ℝ) + α) a f x =
      iteratedDeriv n (riemannLiouvilleDeriv α a f) x := by
  have hfn : deriv (riemannLiouvilleIntegral (1 - α) a f) = riemannLiouvilleDeriv α a f :=
    funext fun y ↦ (riemannLiouvilleDeriv_def α a f y).symm
  rw [riemannLiouvilleDerivOrder_nat_add_eq_iteratedDeriv, iteratedDeriv_succ', hfn]

/-- True Caputo decomposition for $q = n + \alpha$ (ceiling $n + 1$):
${}^C D_{a^+}^{n+1, n+\alpha} f = I_{a^+}^{1-\alpha}(f^{(n+1)})$. -/
theorem caputoDerivOrder_nat_add_eq_riemannLiouvilleIntegral (n : ℕ) (α a : ℝ) (f : ℝ → ℝ)
    (x : ℝ) :
    caputoDerivOrder (n + 1) ((n : ℝ) + α) a f x =
      riemannLiouvilleIntegral (1 - α) a (iteratedDeriv (n + 1) f) x := by
  rw [caputoDerivOrder_def,
    show ((n + 1 : ℕ) : ℝ) - ((n : ℝ) + α) = 1 - α by push_cast; ring]

/-- Reduction of higher-order Caputo derivative to order-$\alpha$ Caputo derivative of $f^{(n)}$:
${}^C D_{a^+}^{n+1, n+\alpha} f = {}^C D_{a^+}^\alpha (f^{(n)})$. -/
theorem caputoDerivOrder_nat_add_eq_caputoDeriv_iteratedDeriv (n : ℕ) (α a : ℝ) (f : ℝ → ℝ)
    (x : ℝ) :
    caputoDerivOrder (n + 1) ((n : ℝ) + α) a f x =
      caputoDeriv α a (iteratedDeriv n f) x := by
  rw [caputoDerivOrder_nat_add_eq_riemannLiouvilleIntegral, caputoDeriv_def, iteratedDeriv_succ]

private lemma riemannLiouvilleDeriv_three_quarters_id {y : ℝ} (hy : 0 < y) :
    riemannLiouvilleDeriv (3 / 4) 0 (fun t : ℝ ↦ t) y =
      (1 / Real.Gamma (5 / 4)) * y ^ (1 / 4 : ℝ) := by
  rw [← riemannLiouvilleDerivOrder_one]
  have h := riemannLiouvilleDerivOrder_sub_pow (n := 1) 1 (ν := 3 / 4) (a := 0) (x := y)
    hy (by norm_num) (by norm_num)
  simpa only [pow_one, sub_zero, Nat.factorial_one, Nat.cast_one,
    show (1 : ℝ) + 1 - 3 / 4 = 5 / 4 by norm_num,
    show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] using h

/-- Counterexample to the literal Riemann–Liouville identity $D^q[f] = D^n[D^{1-\alpha}[f]]$ of
Property 1 for $q = 5/4$ ($n = 1$, $\alpha = 1/4$) on $f(t) = t$: the two sides scale as $x^{-1/4}$
and $x^{-3/4}$ respectively, so they cannot agree at both $x = 1$ and $x = 16$. -/
theorem exists_counterexample_literalProperty1_rl :
    ∃ x : ℝ, 0 < x ∧
      riemannLiouvilleDerivOrder 2 (1 + 1 / 4) 0 (fun t : ℝ ↦ t) x ≠
        iteratedDeriv 1 (riemannLiouvilleDeriv (1 - 1 / 4) 0 (fun t : ℝ ↦ t)) x := by
  by_contra h
  push Not at h
  have heval : ∀ x : ℝ, 0 < x →
      (1 / Real.Gamma (3 / 4)) * x ^ (-1 / 4 : ℝ) =
        (1 / Real.Gamma (1 / 4)) * x ^ (-3 / 4 : ℝ) := by
    intro x hx
    have hx_eq := h x hx
    have hL := riemannLiouvilleDerivOrder_sub_pow (n := 2) 1 (ν := 1 + 1 / 4) (a := 0) (x := x)
      hx (by norm_num) (by norm_num)
    simp only [pow_one, sub_zero, Nat.factorial_one, Nat.cast_one,
      show (1 : ℝ) + 1 - (1 + 1 / 4) = 3 / 4 by norm_num,
      show (1 : ℝ) - (1 + 1 / 4) = -1 / 4 by norm_num] at hL
    have hev : riemannLiouvilleDeriv (1 - 1 / 4) 0 (fun t : ℝ ↦ t) =ᶠ[𝓝 x]
        fun y ↦ (1 / Real.Gamma (5 / 4)) * y ^ (1 / 4 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
      exact riemannLiouvilleDeriv_three_quarters_id (mem_Ioi.mp hy)
    have hR : iteratedDeriv 1 (riemannLiouvilleDeriv (1 - 1 / 4) 0 (fun t : ℝ ↦ t)) x =
        (1 / Real.Gamma (1 / 4)) * x ^ (-3 / 4 : ℝ) := by
      rw [hev.iteratedDeriv_eq 1, iteratedDeriv_one]
      have hd0 : HasDerivAt (fun y : ℝ ↦ y ^ (1 / 4 : ℝ))
          (1 * (1 / 4 : ℝ) * x ^ (1 / 4 - 1 : ℝ)) x :=
        (hasDerivAt_id' x).rpow_const (Or.inl hx.ne')
      have hd : HasDerivAt (fun y : ℝ ↦ (1 / Real.Gamma (5 / 4)) * y ^ (1 / 4 : ℝ))
          ((1 / Real.Gamma (5 / 4)) * (1 * (1 / 4 : ℝ) * x ^ (1 / 4 - 1 : ℝ))) x :=
        hd0.const_mul (1 / Real.Gamma (5 / 4))
      rw [hd.deriv, show (5 : ℝ) / 4 = 1 / 4 + 1 by norm_num,
        Real.Gamma_add_one (by norm_num : (1 : ℝ) / 4 ≠ 0),
        show (1 : ℝ) / 4 - 1 = -3 / 4 by norm_num]
      have hG : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      field_simp [hG]
    rw [hL, hR] at hx_eq
    exact hx_eq
  have h1 := heval 1 zero_lt_one
  simp only [Real.one_rpow, mul_one] at h1
  have h16 := heval 16 (by norm_num)
  rw [h1] at h16
  have hG : (1 / Real.Gamma (1 / 4)) ≠ 0 :=
    one_div_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hpow := mul_left_cancel₀ hG h16
  have hp1 : (16 : ℝ) ^ (-1 / 4 : ℝ) = 1 / 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hp2 : (16 : ℝ) ^ (-3 / 4 : ℝ) = 1 / 8 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  linarith

/-- Counterexample to the literal Caputo statement in Property 1 and Corollary 2 for $q = 5/4$
($n = 1$, $\alpha = 1/4$) on $f(t) = t^2$: ${}^C D_{0^+}^{2, 5/4}(t^2)(x)$ scales as $x^{3/4}$
whereas ${}^C D_{0^+}^{1 - 1/4}(f')(x)$ scales as $x^{1/4}$. -/
theorem exists_counterexample_literalProperty1_caputo :
    ∃ x : ℝ, 0 < x ∧
      caputoDerivOrder 2 (1 + 1 / 4) 0 (fun t : ℝ ↦ t ^ 2) x ≠
        caputoDeriv (1 - 1 / 4) 0 (iteratedDeriv 1 (fun t : ℝ ↦ t ^ 2)) x := by
  by_contra h
  push Not at h
  have heval : ∀ x : ℝ, 0 < x →
      (2 / Real.Gamma (7 / 4)) * x ^ (3 / 4 : ℝ) =
        (2 / Real.Gamma (5 / 4)) * x ^ (1 / 4 : ℝ) := by
    intro x hx
    have hx_eq := h x hx
    have hL : caputoDerivOrder 2 (1 + 1 / 4) 0 (fun t : ℝ ↦ t ^ 2) x =
        (2 / Real.Gamma (7 / 4)) * x ^ (3 / 4 : ℝ) := by
      rw [caputoDerivOrder_def, show ((2 : ℕ) : ℝ) - (1 + 1 / 4) = 3 / 4 by norm_num]
      have hcongr : riemannLiouvilleIntegral (3 / 4) 0
          (iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2)) x =
          riemannLiouvilleIntegral (3 / 4) 0 (fun _ : ℝ ↦ (2 : ℝ)) x := by
        refine riemannLiouvilleIntegral_congr fun t _ ↦ ?_
        have hd1 : iteratedDeriv 1 (fun s : ℝ ↦ s ^ 2) = fun s : ℝ ↦ 2 * s := by
          ext s; rw [iteratedDeriv_one]; exact (hasDerivAt_pow 2 s).deriv.trans (by ring)
        rw [iteratedDeriv_succ, hd1]
        exact ((hasDerivAt_id' t).const_mul (2 : ℝ)).deriv.trans (mul_one 2)
      rw [hcongr, riemannLiouvilleIntegral_const (by norm_num) hx.le (2 : ℝ), smul_eq_mul,
        sub_zero, show (3 : ℝ) / 4 + 1 = 7 / 4 by norm_num]
      ring
    have hR : caputoDeriv (1 - 1 / 4) 0 (iteratedDeriv 1 (fun t : ℝ ↦ t ^ 2)) x =
        (2 / Real.Gamma (5 / 4)) * x ^ (1 / 4 : ℝ) := by
      rw [caputoDeriv_def, show 1 - (1 - 1 / 4 : ℝ) = 1 / 4 by norm_num]
      have hcongr : riemannLiouvilleIntegral (1 / 4) 0
          (deriv (iteratedDeriv 1 (fun t : ℝ ↦ t ^ 2))) x =
          riemannLiouvilleIntegral (1 / 4) 0 (fun _ : ℝ ↦ (2 : ℝ)) x := by
        refine riemannLiouvilleIntegral_congr fun t _ ↦ ?_
        have hd1 : iteratedDeriv 1 (fun s : ℝ ↦ s ^ 2) = fun s : ℝ ↦ 2 * s := by
          ext s; rw [iteratedDeriv_one]; exact (hasDerivAt_pow 2 s).deriv.trans (by ring)
        rw [hd1]
        exact ((hasDerivAt_id' t).const_mul (2 : ℝ)).deriv.trans (mul_one 2)
      rw [hcongr, riemannLiouvilleIntegral_const (by norm_num) hx.le (2 : ℝ), smul_eq_mul,
        sub_zero, show (1 : ℝ) / 4 + 1 = 5 / 4 by norm_num]
      ring
    rw [hL, hR] at hx_eq
    exact hx_eq
  have h1 := heval 1 zero_lt_one
  simp only [Real.one_rpow, mul_one] at h1
  have h16 := heval 16 (by norm_num)
  rw [h1] at h16
  have hG : (2 / Real.Gamma (5 / 4)) ≠ 0 :=
    div_ne_zero two_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hpow := mul_left_cancel₀ hG h16
  have hp1 : (16 : ℝ) ^ (3 / 4 : ℝ) = 8 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hp2 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  linarith

end HigherOrderDecomposition

/-! ### Theorem 1 & Corollary 1: Non-Uniform and Equidistant L1 Discretization -/

section L1Discretization

/-- Divided-difference L1 kernel weight $\mu_k$ on a grid $t_0 < t_1 < \dots < t_n$:
$\mu_k = ((t_n - t_k)^{1-\alpha} - (t_n - t_{k+1})^{1-\alpha}) / (t_{k+1} - t_k)$ for $0 \le k < n$,
and $0$ otherwise. -/
noncomputable def l1Mu (α : ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ) (k : ℕ) : ℝ :=
  if hk : k < n then
    ((t (Fin.last n) - t ⟨k, by omega⟩) ^ (1 - α) -
      (t (Fin.last n) - t ⟨k + 1, by omega⟩) ^ (1 - α)) /
      (t ⟨k + 1, by omega⟩ - t ⟨k, by omega⟩)
  else 0

/-- Definitional unfolding of `l1Mu` for $k < n$. -/
theorem l1Mu_of_lt (α : ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ) {k : ℕ} (hk : k < n) :
    l1Mu α t k =
      ((t (Fin.last n) - t ⟨k, by omega⟩) ^ (1 - α) -
        (t (Fin.last n) - t ⟨k + 1, by omega⟩) ^ (1 - α)) /
        (t ⟨k + 1, by omega⟩ - t ⟨k, by omega⟩) := by
  simp [l1Mu, hk]

/-- Definitional unfolding of `l1Mu` for $n \le k$. -/
theorem l1Mu_of_ge (α : ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ) {k : ℕ} (hk : n ≤ k) :
    l1Mu α t k = 0 := by
  simp [l1Mu, not_lt.mpr hk]

/-- Literal L1 combination weight $\omega_k^{\mathrm{lit}} = (\mu_k - \mu_{k-1}) / \Gamma(2-\alpha)$
printed in the proof of Theorem 1 (`arXiv:2401.14081v1`, lines 205–208). -/
noncomputable def literalL1Weight (α : ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) : ℝ :=
  (l1Mu α t k.1 - (if 0 < k.1 then l1Mu α t (k.1 - 1) else 0)) / Real.Gamma (2 - α)

/-- Repaired L1 quadrature weight $\omega_k = (\mu_{k-1} - \mu_k) / \Gamma(2 - \alpha)$ for
$0 \le k \le n$ (with $\mu_{-1} = \mu_n = 0$). -/
noncomputable def l1Weight (α : ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) : ℝ :=
  ((if 0 < k.1 then l1Mu α t (k.1 - 1) else 0) - l1Mu α t k.1) / Real.Gamma (2 - α)

/-- Literal L1 linear combination $\sum_{k=0}^n \omega_k^{\mathrm{lit}} f(t_k)$. -/
noncomputable def literalL1Approx (α : ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ)
    (f : ℝ → ℝ) : ℝ :=
  ∑ k : Fin (n + 1), literalL1Weight α t k * f (t k)

/-- Repaired L1 linear combination $\sum_{k=0}^n \omega_k f(t_k)$ approximating
$({}_0^C D_{t_0^+}^\alpha f)(t_n)$. -/
noncomputable def l1Approx (α : ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ)
    (f : ℝ → ℝ) : ℝ :=
  ∑ k : Fin (n + 1), l1Weight α t k * f (t k)

/-- Definitional unfolding of `literalL1Weight`. -/
theorem literalL1Weight_def (α : ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) :
    literalL1Weight α t k =
      (l1Mu α t k.1 - (if 0 < k.1 then l1Mu α t (k.1 - 1) else 0)) / Real.Gamma (2 - α) := rfl

/-- Definitional unfolding of `l1Weight`. -/
theorem l1Weight_def (α : ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) :
    l1Weight α t k =
      ((if 0 < k.1 then l1Mu α t (k.1 - 1) else 0) - l1Mu α t k.1) / Real.Gamma (2 - α) := rfl

/-- Definitional unfolding of `literalL1Approx`. -/
theorem literalL1Approx_def (α : ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ)
    (f : ℝ → ℝ) :
    literalL1Approx α t f = ∑ k : Fin (n + 1), literalL1Weight α t k * f (t k) := rfl

/-- Definitional unfolding of `l1Approx`. -/
theorem l1Approx_def (α : ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ)
    (f : ℝ → ℝ) :
    l1Approx α t f = ∑ k : Fin (n + 1), l1Weight α t k * f (t k) := rfl

/-- `literalL1Weight` is the exact negation of `l1Weight`. -/
theorem literalL1Weight_eq_neg (α : ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    literalL1Weight α t k = -l1Weight α t k := by
  simp only [literalL1Weight, l1Weight]
  ring

/-- `literalL1Approx` is the exact negation of `l1Approx`. -/
theorem literalL1Approx_eq_neg (α : ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ) (f : ℝ → ℝ) :
    literalL1Approx α t f = -l1Approx α t f := by
  simp only [literalL1Approx, l1Approx, literalL1Weight_eq_neg, neg_mul, Finset.sum_neg_distrib]

/-- Telescoping summation-by-parts identity for `l1Approx`:
$\sum_{k=0}^n \omega_k f(t_k) =
\frac{1}{\Gamma(2 - \alpha)} \sum_{k=0}^{n-1} \mu_k (f(t_{k+1}) - f(t_k))$. -/
theorem l1Approx_eq_sum_l1Mu (α : ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ) (f : ℝ → ℝ) :
    l1Approx α t f =
      (1 / Real.Gamma (2 - α)) *
        ∑ k : Fin n, l1Mu α t k.1 * (f (t k.succ) - f (t k.castSucc)) := by
  unfold l1Approx l1Weight
  have h1 : (∑ k : Fin (n + 1),
      ((if 0 < k.1 then l1Mu α t (k.1 - 1) else 0) - l1Mu α t k.1) / Real.Gamma (2 - α) * f (t k)) =
      (1 / Real.Gamma (2 - α)) *
        ((∑ k : Fin (n + 1), (if 0 < k.1 then l1Mu α t (k.1 - 1) else 0) * f (t k)) -
          (∑ k : Fin (n + 1), l1Mu α t k.1 * f (t k))) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [h1]
  congr 1
  have hprev : (∑ k : Fin (n + 1), (if 0 < k.1 then l1Mu α t (k.1 - 1) else 0) * f (t k)) =
      ∑ k : Fin n, l1Mu α t k.1 * f (t k.succ) := by
    rw [Fin.sum_univ_succ]
    simp
  have hcurr : (∑ k : Fin (n + 1), l1Mu α t k.1 * f (t k)) =
      ∑ k : Fin n, l1Mu α t k.1 * f (t k.castSucc) := by
    rw [Fin.sum_univ_castSucc]
    simp [l1Mu_of_ge α t le_rfl]
  rw [hprev, hcurr, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma integral_sub_rpow_neg_Icc {α tn a b : ℝ} (hα1 : α < 1) :
    (∫ x in a..b, (tn - x) ^ (-α)) =
      ((tn - a) ^ (1 - α) - (tn - b) ^ (1 - α)) / (1 - α) := by
  have h1α : (0 : ℝ) < 1 - α := sub_pos.mpr hα1
  have hcomp := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-α)) tn (a := a) (b := b)
  rw [hcomp, integral_rpow (Or.inl (by linarith)), show -α + 1 = 1 - α by ring]

private lemma sum_fin_sub_succ {n : ℕ} (g : Fin (n + 1) → ℝ) :
    (∑ k : Fin n, (g k.castSucc - g k.succ)) = g 0 - g (Fin.last n) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcs : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc := fun _ ↦ Fin.ext rfl
    simp_rw [hcs]
    rw [ih (fun i ↦ g i.castSucc)]
    have h0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [h0, hlast]
    ring

private lemma sum_fin_eq_sum_range_nat {n : ℕ} (f : ℕ → ℝ) :
    (∑ k : Fin n, f k.1) = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Finset.sum_range_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]

/-- **Exact piecewise-constant-derivative integral identity (Theorem 1 derivation)**:
for $0 < \alpha < 1$ and $t_0 < t_1 < \dots < t_n$,
$\frac{1}{\Gamma(1 - \alpha)} \sum_{k=0}^{n-1} \frac{f(t_{k+1}) - f(t_k)}{t_{k+1} - t_k}
\int_{t_k}^{t_{k+1}} (t_n - x)^{-\alpha}\,\mathrm{d}x = \sum_{k=0}^n \omega_k f(t_k)$. -/
theorem l1Approx_eq_integral_piecewise {α : ℝ} (hα1 : α < 1) {n : ℕ}
    {t : Fin (n + 1) → ℝ} (ht : StrictMono t) (f : ℝ → ℝ) :
    (1 / Real.Gamma (1 - α)) *
      ∑ k : Fin n,
        ((f (t k.succ) - f (t k.castSucc)) / (t k.succ - t k.castSucc)) *
          (∫ x in t k.castSucc..t k.succ, (t (Fin.last n) - x) ^ (-α)) =
      l1Approx α t f := by
  have h1α : (0 : ℝ) < 1 - α := sub_pos.mpr hα1
  have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos h1α).ne'
  rw [l1Approx_eq_sum_l1Mu, show 2 - α = (1 - α) + 1 by ring,
    Real.Gamma_add_one h1α.ne', Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlt : t k.castSucc < t k.succ := ht Fin.castSucc_lt_succ
  have hne : t k.succ - t k.castSucc ≠ 0 := sub_ne_zero.mpr hlt.ne'
  rw [integral_sub_rpow_neg_Icc hα1, l1Mu_of_lt α t k.2]
  have hk_cast : (⟨k.1, by omega⟩ : Fin (n + 1)) = k.castSucc := rfl
  have hk_succ : (⟨k.1 + 1, by omega⟩ : Fin (n + 1)) = k.succ := rfl
  rw [hk_cast, hk_succ]
  field_simp [hG, h1α.ne', hne]

/-- The L1 quadrature weights sum to zero: $\sum_{k=0}^n \omega_k = 0$. -/
theorem sum_l1Weight_eq_zero (α : ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ) :
    ∑ k : Fin (n + 1), l1Weight α t k = 0 := by
  have h := l1Approx_eq_sum_l1Mu α t (fun _ ↦ 1)
  unfold l1Approx at h
  simp only [mul_one, sub_self, mul_zero, Finset.sum_const_zero] at h
  exact h

/-- L1 quadrature annihilates every constant function. -/
theorem l1Approx_const (α : ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ) (c : ℝ) :
    l1Approx α t (fun _ ↦ c) = 0 := by
  unfold l1Approx
  simp_rw [mul_comm _ c, ← Finset.mul_sum, sum_l1Weight_eq_zero, mul_zero]

/-- **Exactness of L1 discretization on affine functions**: for $0 < \alpha < 1$,
$t_0 < t_1 < \dots < t_n$ with $t_0 = 0$, and $f(x) = c_0 + c_1 x$,
$\sum_{k=0}^n \omega_k f(t_k) = \frac{c_1 t_n^{1-\alpha}}{\Gamma(2 - \alpha)} =
({}_0^C D_{0^+}^\alpha f)(t_n)$. -/
theorem l1Approx_affine_eq_caputoDeriv {α : ℝ} (hα1 : α < 1) {n : ℕ}
    {t : Fin (n + 1) → ℝ} (ht : StrictMono t) (ht0 : t 0 = 0) (c₀ c₁ : ℝ) :
    l1Approx α t (fun x ↦ c₀ + c₁ * x) =
      caputoDeriv α 0 (fun x ↦ c₀ + c₁ * x) (t (Fin.last n)) := by
  have h1α : (0 : ℝ) < 1 - α := sub_pos.mpr hα1
  have hL1 : l1Approx α t (fun x ↦ c₀ + c₁ * x) =
      c₁ * (t (Fin.last n)) ^ (1 - α) / Real.Gamma (2 - α) := by
    rw [l1Approx_eq_sum_l1Mu]
    have hterm : ∀ k : Fin n,
        l1Mu α t k.1 * ((c₀ + c₁ * t k.succ) - (c₀ + c₁ * t k.castSucc)) =
          c₁ * ((t (Fin.last n) - t k.castSucc) ^ (1 - α) -
            (t (Fin.last n) - t k.succ) ^ (1 - α)) := by
      intro k
      have hne : t k.succ - t k.castSucc ≠ 0 :=
        sub_ne_zero.mpr (ht Fin.castSucc_lt_succ).ne'
      rw [l1Mu_of_lt α t k.2]
      have hk_cast : (⟨k.1, by omega⟩ : Fin (n + 1)) = k.castSucc := rfl
      have hk_succ : (⟨k.1 + 1, by omega⟩ : Fin (n + 1)) = k.succ := rfl
      rw [hk_cast, hk_succ]
      have hdiff : (c₀ + c₁ * t k.succ) - (c₀ + c₁ * t k.castSucc) =
          c₁ * (t k.succ - t k.castSucc) := by ring
      rw [hdiff]
      field_simp [hne]
    simp_rw [hterm, ← Finset.mul_sum]
    have htele := sum_fin_sub_succ (fun j : Fin (n + 1) ↦ (t (Fin.last n) - t j) ^ (1 - α))
    rw [htele, ht0, sub_zero, sub_self, Real.zero_rpow h1α.ne', sub_zero]
    ring
  rw [hL1, caputoDeriv_def]
  have hd : deriv (fun x : ℝ ↦ c₀ + c₁ * x) = fun _ : ℝ ↦ c₁ := by
    ext x
    exact (((hasDerivAt_id' x).const_mul c₁).const_add c₀).deriv.trans (by ring)
  rw [hd, riemannLiouvilleIntegral_const h1α (ht0 ▸ ht.monotone (Fin.zero_le _)) c₁,
    smul_eq_mul, sub_zero, show 1 - α + 1 = 2 - α by ring]
  ring

/-- **Sign counterexample to the literal weights of Theorem 1**: for any $0 < \alpha < 1$, on
$t_0 = 0 < t_1 = 1$ with $f(t) = t$, the literal sum $\sum_{k=0}^1 \omega_k^{\mathrm{lit}} f(t_k)$
equals $-\frac{1}{\Gamma(2 - \alpha)} < 0$, which is strictly negative whereas
$({}_0^C D_{0^+}^\alpha f)(1) = \frac{1}{\Gamma(2 - \alpha)} > 0$. -/
theorem exists_counterexample_literalL1Weight_sign {α : ℝ} (hα1 : α < 1) :
    let t : Fin 2 → ℝ := ![0, 1]
    literalL1Approx α t id < 0 ∧ 0 < caputoDeriv α 0 id (t (Fin.last 1)) ∧
      literalL1Approx α t id = -caputoDeriv α 0 id (t (Fin.last 1)) := by
  intro t
  have ht : StrictMono t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [t]
  have ht0 : t 0 = 0 := rfl
  have hid : (id : ℝ → ℝ) = fun x : ℝ ↦ 0 + 1 * x := by ext x; simp
  have hex := l1Approx_affine_eq_caputoDeriv hα1 ht ht0 0 1
  rw [← hid] at hex
  have hcap : caputoDeriv α 0 id (t (Fin.last 1)) = 1 / Real.Gamma (2 - α) := by
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    rw [← hex, l1Approx_eq_sum_l1Mu]
    simp only [Fin.sum_univ_one, Fin.val_zero, l1Mu_of_lt α t zero_lt_one, id_eq]
    have hl : t (Fin.last 1) = 1 := rfl
    have h0' : t (Fin.castSucc 0) = 0 := rfl
    have h1' : t (Fin.succ 0) = 1 := rfl
    have h0'' : t ⟨0, by omega⟩ = 0 := rfl
    have h1'' : t ⟨0 + 1, by omega⟩ = 1 := rfl
    rw [hl, h0', h1', h0'', h1'', sub_zero, sub_self, Real.one_rpow, Real.zero_rpow h1α.ne']
    ring
  have hpos : 0 < caputoDeriv α 0 id (t (Fin.last 1)) := by
    rw [hcap]
    exact one_div_pos.mpr (Real.Gamma_pos_of_pos (by linarith))
  rw [literalL1Approx_eq_neg, hex]
  exact ⟨neg_lt_zero.mpr hpos, hpos, rfl⟩

/-- Positivity of $\mu_k$ for $0 \le k < n$ when $0 < \alpha < 1$ and $t$ is strictly increasing. -/
theorem l1Mu_pos {α : ℝ} (hα1 : α < 1) {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : StrictMono t)
    {k : ℕ} (hk : k < n) : 0 < l1Mu α t k := by
  rw [l1Mu_of_lt α t hk]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hlt1 : t ⟨k, by omega⟩ < t ⟨k + 1, by omega⟩ := ht (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
  have hle2 : t ⟨k + 1, by omega⟩ ≤ t (Fin.last n) := ht.monotone (Fin.le_last _)
  refine div_pos (sub_pos.mpr ?_) (sub_pos.mpr hlt1)
  exact Real.rpow_lt_rpow (sub_nonneg.mpr hle2) (by linarith) h1α

/-- Strict monotonicity $\mu_k < \mu_{k+1}$ for $0 \le k < n - 1$ when $0 < \alpha < 1$, by
strict concavity of $u \mapsto u^{1-\alpha}$ on $[0, \infty)$. -/
theorem l1Mu_strictMono {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} {t : Fin (n + 1) → ℝ}
    (ht : StrictMono t) {k : ℕ} (hk : k + 1 < n) :
    l1Mu α t k < l1Mu α t (k + 1) := by
  rw [l1Mu_of_lt α t (by omega), l1Mu_of_lt α t hk]
  set u₀ : ℝ := t (Fin.last n) - t ⟨k, by omega⟩
  set u₁ : ℝ := t (Fin.last n) - t ⟨k + 1, by omega⟩
  set u₂ : ℝ := t (Fin.last n) - t ⟨k + 2, by omega⟩
  have hk01 : t ⟨k, by omega⟩ < t ⟨k + 1, by omega⟩ := ht (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
  have hk12 : t ⟨k + 1, by omega⟩ < t ⟨k + 2, by omega⟩ :=
    ht (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (k + 1)))
  have hk2n : t ⟨k + 2, by omega⟩ ≤ t (Fin.last n) := ht.monotone (Fin.le_last _)
  have hu₂_nn : 0 ≤ u₂ := sub_nonneg.mpr hk2n
  have hu₂₁ : u₂ < u₁ := sub_lt_sub_left hk12 _
  have hu₁₀ : u₁ < u₀ := sub_lt_sub_left hk01 _
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let g : ℝ → ℝ := fun u ↦ u ^ (1 - α)
  let g' : ℝ → ℝ := fun u ↦ (1 - α) * u ^ (-α)
  have hg_cont : ∀ a b : ℝ, ContinuousOn g (Icc a b) := fun _ _ ↦
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr h1α.le
  have hg_deriv : ∀ {a b : ℝ}, 0 ≤ a → ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x := by
    intro a b ha x hx
    have hx_pos : 0 < x := lt_of_le_of_lt ha hx.1
    refine ((hasDerivAt_id' x).rpow_const (Or.inl hx_pos.ne')).congr_deriv ?_
    dsimp [g']
    rw [show 1 - α - 1 = -α by ring]
    ring
  obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_hasDerivAt_eq_slope g g' hu₁₀ (hg_cont u₁ u₀)
    (hg_deriv (hu₂_nn.trans hu₂₁.le))
  obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_hasDerivAt_eq_slope g g' hu₂₁ (hg_cont u₂ u₁)
    (hg_deriv hu₂_nn)
  have heq₁ :
      (u₀ ^ (1 - α) - u₁ ^ (1 - α)) / (t ⟨k + 1, by omega⟩ - t ⟨k, by omega⟩) = g' ξ₁ := by
    rw [show t ⟨k + 1, by omega⟩ - t ⟨k, by omega⟩ = u₀ - u₁ by dsimp [u₀, u₁]; ring]
    exact hslope₁.symm
  have heq₂ :
      (u₁ ^ (1 - α) - u₂ ^ (1 - α)) / (t ⟨k + 2, by omega⟩ - t ⟨k + 1, by omega⟩) = g' ξ₂ := by
    rw [show t ⟨k + 2, by omega⟩ - t ⟨k + 1, by omega⟩ = u₁ - u₂ by dsimp [u₁, u₂]; ring]
    exact hslope₂.symm
  rw [heq₁, heq₂]
  have hξ₂_pos : 0 < ξ₂ := lt_of_le_of_lt hu₂_nn hξ₂.1
  have hξ_lt : ξ₂ < ξ₁ := hξ₂.2.trans hξ₁.1
  refine mul_lt_mul_of_pos_left ?_ h1α
  rw [Real.rpow_neg hξ₂_pos.le, Real.rpow_neg (hξ₂_pos.trans hξ_lt).le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hξ₂_pos α) (Real.rpow_lt_rpow hξ₂_pos.le hξ_lt hα0)

/-- Sign property of L1 weights: $\omega_k < 0$ for all $0 \le k < n$. -/
theorem l1Weight_neg_of_lt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} {t : Fin (n + 1) → ℝ}
    (ht : StrictMono t) {k : Fin (n + 1)} (hk : k.1 < n) :
    l1Weight α t k < 0 := by
  unfold l1Weight
  refine div_neg_of_neg_of_pos ?_ (Real.Gamma_pos_of_pos (by linarith))
  split_ifs with h0
  · have hlt := l1Mu_strictMono hα0 hα1 ht (k := k.1 - 1) (by omega)
    rw [Nat.sub_add_cancel h0] at hlt
    linarith
  · linarith [l1Mu_pos hα1 ht hk]

/-- Sign property of the final L1 weight: $\omega_n > 0$ when $n \ge 1$. -/
theorem l1Weight_last_pos {α : ℝ} (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) {t : Fin (n + 1) → ℝ}
    (ht : StrictMono t) :
    0 < l1Weight α t (Fin.last n) := by
  unfold l1Weight
  simp only [Fin.val_last, show 0 < n by omega, ↓reduceIte, l1Mu_of_ge α t le_rfl, sub_zero]
  exact div_pos (l1Mu_pos hα1 ht (by omega)) (Real.Gamma_pos_of_pos (by linarith))

/-- **Quantitative $C^2$ truncation error bound for non-uniform L1 discretization (Theorem 1)**:
for $0 < \alpha < 1$, $n \ge 1$, $0 = t_0 < t_1 < \dots < t_n$, and $f \in C^2([0, t_n])$ with
$|f''(x)| \le M_2$ on $(0, t_n)$,
$\left| ({}_0^C D_{0^+}^\alpha f)(t_n) - \sum_{k=0}^n \omega_k f(t_k) \right| \le
(M_2 t_n^{1-\alpha} / \Gamma(2 - \alpha)) \max_k (t_{k+1} - t_k)$. -/
theorem abs_caputoDeriv_sub_l1Approx_le {α M₂ : ℝ} (hα1 : α < 1) (hM₂_nn : 0 ≤ M₂)
    {n : ℕ} (hn : 1 ≤ n) {t : Fin (n + 1) → ℝ} (ht : StrictMono t) (ht0 : t 0 = 0)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 (t (Fin.last n))))
    (hM₂ : ∀ x ∈ Ioo 0 (t (Fin.last n)), |iteratedDeriv 2 f x| ≤ M₂) :
    |caputoDeriv α 0 f (t (Fin.last n)) - l1Approx α t f| ≤
      M₂ * (t (Fin.last n)) ^ (1 - α) / Real.Gamma (2 - α) *
        Finset.sup' Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun k : Fin n ↦ t k.succ - t k.castSucc) := by
  set tn : ℝ := t (Fin.last n)
  set hmax : ℝ := Finset.sup' Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun k : Fin n ↦ t k.succ - t k.castSucc)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have htn_pos : 0 < tn := ht0 ▸ ht (Fin.pos_iff_ne_zero.mpr (by simp [Fin.ext_iff]; omega))
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hf1 : ContDiffOn ℝ 1 f (Icc 0 tn) := hf.of_le one_le_two
  let g : ℝ → ℝ := derivWithin f (Icc 0 tn)
  have hg_cont : ContinuousOn g (Icc 0 tn) :=
    hf1.continuousOn_derivWithin (uniqueDiffOn_Icc htn_pos) le_rfl
  have hg_eq : ∀ x ∈ Ioo 0 tn, g x = deriv f x := fun x hx ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  have hf_hasDeriv : ∀ x ∈ Ioo 0 tn, HasDerivAt f (g x) x := by
    intro x hx
    rw [hg_eq x hx]
    exact ((hf1.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).differentiableAt
      (Icc_mem_nhds hx.1 hx.2)).hasDerivAt
  have hg_diff : ∀ x ∈ Ioo 0 tn, DifferentiableAt ℝ g x := by
    intro x hx
    have hd2 : DifferentiableAt ℝ (deriv f) x := by
      have h1 : ContDiffOn ℝ 1 (deriv f) (Ioo 0 tn) := by
        have hcont_oo : ContDiffOn ℝ 2 f (Ioo 0 tn) := hf.mono Ioo_subset_Icc_self
        exact ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hcont_oo).2.2
      exact (h1.differentiableOn one_ne_zero x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)
    exact hd2.congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hg_eq y hy)
  have hg_deriv_bound : ∀ x ∈ Ioo 0 tn, ‖deriv g x‖ ≤ M₂ := by
    intro x hx
    have hev : g =ᶠ[𝓝 x] deriv f := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hg_eq y hy
    rw [hev.deriv_eq, ← iteratedDeriv_one (f := f), ← iteratedDeriv_succ, Real.norm_eq_abs]
    exact hM₂ x hx
  have hcap_int : caputoDeriv α 0 f tn =
      (1 / Real.Gamma (1 - α)) * ∫ x in (0 : ℝ)..tn, (tn - x) ^ (-α) * g x := by
    rw [caputoDeriv_eq_integral, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le htn_pos.le]
    congr 1
    rw [intervalIntegral.integral_of_le htn_pos.le, intervalIntegral.integral_of_le htn_pos.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hxt : 0 < tn - x := sub_pos.mpr hx.2
    rw [div_eq_mul_inv, ← Real.rpow_neg hxt.le, ← hg_eq x hx, mul_comm]
  have hint_sub : ∀ k : Fin n,
      IntervalIntegrable (fun x : ℝ ↦ (tn - x) ^ (-α) * g x) volume
        (t k.castSucc) (t k.succ) := by
    intro k
    have h0_le : 0 ≤ t k.castSucc := ht0 ▸ ht.monotone (Fin.zero_le _)
    have hn_le : t k.succ ≤ tn := ht.monotone (Fin.le_last _)
    have hpow : IntervalIntegrable (fun x : ℝ ↦ (tn - x) ^ (-α)) volume
        (t k.castSucc) (t k.succ) := by
      have h' : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume
          (tn - t k.succ) (tn - t k.castSucc) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      simpa using (h'.comp_sub_left tn).symm
    have hsub_uIcc : uIcc (t k.castSucc) (t k.succ) ⊆ Icc 0 tn := by
      rw [uIcc_of_le (ht Fin.castSucc_lt_succ).le]
      exact Icc_subset_Icc h0_le hn_le
    simpa only [mul_comm (g _)] using hpow.continuousOn_mul (hg_cont.mono hsub_uIcc)
  let node : ℕ → ℝ := fun m ↦ if hm : m ≤ n then t ⟨m, by omega⟩ else tn
  have hsum_int : (∫ x in (0 : ℝ)..tn, (tn - x) ^ (-α) * g x) =
      ∑ k : Fin n, ∫ x in t k.castSucc..t k.succ, (tn - x) ^ (-α) * g x := by
    have hnat : (∫ x in node 0..node n, (tn - x) ^ (-α) * g x) =
        ∑ k ∈ Finset.range n, ∫ x in node k..node (k + 1), (tn - x) ^ (-α) * g x := by
      rw [← intervalIntegral.sum_integral_adjacent_intervals]
      intro k hk
      simp only [node, hk.le, ↓reduceDIte, Nat.succ_le_of_lt hk]
      exact hint_sub ⟨k, hk⟩
    have h0 : node 0 = 0 := by simp [node, ht0]
    have hn' : node n = tn := by simp [node, tn, Fin.last]
    rw [h0, hn'] at hnat
    rw [hnat, ← sum_fin_eq_sum_range_nat]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk0 : node k.1 = t k.castSucc := by simp [node, k.2.le]; rfl
    have hk1 : node (k.1 + 1) = t k.succ := by simp [node, Nat.succ_le_of_lt k.2]; rfl
    rw [hk0, hk1]
  have hpiece : l1Approx α t f =
      (1 / Real.Gamma (1 - α)) *
        ∑ k : Fin n, ∫ x in t k.castSucc..t k.succ,
          (tn - x) ^ (-α) * ((f (t k.succ) - f (t k.castSucc)) / (t k.succ - t k.castSucc)) := by
    rw [← l1Approx_eq_integral_piecewise hα1 ht f]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  rw [hcap_int, hsum_int, hpiece, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hG1),
    ← Finset.sum_sub_distrib]
  have hterm_bound : ∀ k : Fin n,
      |(∫ x in t k.castSucc..t k.succ, (tn - x) ^ (-α) * g x) -
        (∫ x in t k.castSucc..t k.succ,
          (tn - x) ^ (-α) * ((f (t k.succ) - f (t k.castSucc)) / (t k.succ - t k.castSucc)))| ≤
        (M₂ * hmax) * ∫ x in t k.castSucc..t k.succ, (tn - x) ^ (-α) := by
    intro k
    have hk_lt : t k.castSucc < t k.succ := ht Fin.castSucc_lt_succ
    have h0_le : 0 ≤ t k.castSucc := ht0 ▸ ht.monotone (Fin.zero_le _)
    have hn_le : t k.succ ≤ tn := ht.monotone (Fin.le_last _)
    have hsub_oo : Ioo (t k.castSucc) (t k.succ) ⊆ Ioo 0 tn :=
      Ioo_subset_Ioo h0_le hn_le
    obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope f g hk_lt
      (hf.continuousOn.mono (Icc_subset_Icc h0_le hn_le))
      (fun x hx ↦ hf_hasDeriv x (hsub_oo hx))
    have hpow_int : IntervalIntegrable (fun x : ℝ ↦ (tn - x) ^ (-α)) volume
        (t k.castSucc) (t k.succ) := by
      have h' : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume
          (tn - t k.succ) (tn - t k.castSucc) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      simpa using (h'.comp_sub_left tn).symm
    have hconst_int : IntervalIntegrable
        (fun x : ℝ ↦ (tn - x) ^ (-α) *
          ((f (t k.succ) - f (t k.castSucc)) / (t k.succ - t k.castSucc)))
        volume (t k.castSucc) (t k.succ) :=
      hpow_int.mul_const _
    rw [← intervalIntegral.integral_sub (hint_sub k) hconst_int, ← Real.norm_eq_abs]
    have hae : ∀ᵐ x : ℝ ∂volume, x ≠ tn := by
      rw [ae_iff]
      simp
    refine (intervalIntegral.norm_integral_le_of_norm_le hk_lt.le
      (hae.mono fun x hxeq hx ↦ ?_) (hpow_int.const_mul (M₂ * hmax))).trans_eq
      (intervalIntegral.integral_const_mul (M₂ * hmax) _)
    · have hxt_lt : x < tn := lt_of_le_of_ne (hx.2.trans hn_le) hxeq
      have hx_oo : x ∈ Ioo 0 tn := ⟨lt_of_le_of_lt h0_le hx.1, hxt_lt⟩
      have hξ_oo : ξ ∈ Ioo 0 tn := hsub_oo hξ_mem
      have hmvt : ‖g x - g ξ‖ ≤ M₂ * ‖x - ξ‖ :=
        (convex_Ioo 0 tn).norm_image_sub_le_of_norm_deriv_le hg_diff hg_deriv_bound hξ_oo hx_oo
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      have hdist : |x - ξ| ≤ t k.succ - t k.castSucc :=
        abs_le.mpr ⟨by linarith [hx.1, hξ_mem.2], by linarith [hx.2, hξ_mem.1]⟩
      have hstep_le : t k.succ - t k.castSucc ≤ hmax :=
        Finset.le_sup' (fun j : Fin n ↦ t j.succ - t j.castSucc) (Finset.mem_univ k)
      have hdiff_le : |g x - (f (t k.succ) - f (t k.castSucc)) / (t k.succ - t k.castSucc)| ≤
          M₂ * hmax := by
        rw [← hξ_slope]
        calc |g x - g ξ| ≤ M₂ * |x - ξ| := hmvt
          _ ≤ M₂ * (t k.succ - t k.castSucc) := mul_le_mul_of_nonneg_left hdist hM₂_nn
          _ ≤ M₂ * hmax := mul_le_mul_of_nonneg_left hstep_le hM₂_nn
      have hpow_nn : 0 ≤ (tn - x) ^ (-α) := Real.rpow_nonneg (sub_nonneg.mpr (hx.2.trans hn_le)) _
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hpow_nn]
      calc (tn - x) ^ (-α) * |g x - (f (t k.succ) - f (t k.castSucc)) / (t k.succ - t k.castSucc)|
          ≤ (tn - x) ^ (-α) * (M₂ * hmax) := mul_le_mul_of_nonneg_left hdiff_le hpow_nn
        _ = M₂ * hmax * (tn - x) ^ (-α) := by ring
  have hsum_bound :
      |∑ k : Fin n, ((∫ x in t k.castSucc..t k.succ, (tn - x) ^ (-α) * g x) -
        (∫ x in t k.castSucc..t k.succ,
          (tn - x) ^ (-α) * ((f (t k.succ) - f (t k.castSucc)) / (t k.succ - t k.castSucc))))| ≤
        (M₂ * hmax) * ∑ k : Fin n, ∫ x in t k.castSucc..t k.succ, (tn - x) ^ (-α) := by
    calc |∑ k : Fin n, _|
        ≤ ∑ k : Fin n, |(∫ x in t k.castSucc..t k.succ, (tn - x) ^ (-α) * g x) -
            (∫ x in t k.castSucc..t k.succ,
              (tn - x) ^ (-α) * ((f (t k.succ) - f (t k.castSucc)) / (t k.succ - t k.castSucc)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin n, (M₂ * hmax) * ∫ x in t k.castSucc..t k.succ, (tn - x) ^ (-α) :=
          Finset.sum_le_sum fun k _ ↦ hterm_bound k
      _ = (M₂ * hmax) * ∑ k : Fin n, ∫ x in t k.castSucc..t k.succ, (tn - x) ^ (-α) :=
          (Finset.mul_sum _ _ _).symm
  have hpow_total : (∑ k : Fin n, ∫ x in t k.castSucc..t k.succ, (tn - x) ^ (-α)) =
      tn ^ (1 - α) / (1 - α) := by
    have hnat : (∫ x in node 0..node n, (tn - x) ^ (-α)) =
        ∑ k ∈ Finset.range n, ∫ x in node k..node (k + 1), (tn - x) ^ (-α) := by
      rw [← intervalIntegral.sum_integral_adjacent_intervals]
      intro k hk
      simp only [node, hk.le, ↓reduceDIte, Nat.succ_le_of_lt hk]
      have h' : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume
          (tn - t ⟨k + 1, by omega⟩) (tn - t ⟨k, by omega⟩) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      simpa using (h'.comp_sub_left tn).symm
    have h0 : node 0 = 0 := by simp [node, ht0]
    have hn' : node n = tn := by simp [node, tn, Fin.last]
    rw [h0, hn'] at hnat
    have heq_sum : (∑ k : Fin n, ∫ x in t k.castSucc..t k.succ, (tn - x) ^ (-α)) =
        ∫ x in (0 : ℝ)..tn, (tn - x) ^ (-α) := by
      rw [hnat, ← sum_fin_eq_sum_range_nat]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk0 : node k.1 = t k.castSucc := by simp [node, k.2.le]; rfl
      have hk1 : node (k.1 + 1) = t k.succ := by simp [node, Nat.succ_le_of_lt k.2]; rfl
      rw [hk0, hk1]
    rw [heq_sum, integral_sub_rpow_neg_Icc hα1, sub_zero, sub_self,
      Real.zero_rpow h1α.ne', sub_zero]
  rw [hpow_total] at hsum_bound
  calc (1 / Real.Gamma (1 - α)) * |∑ k : Fin n, _|
      ≤ (1 / Real.Gamma (1 - α)) * ((M₂ * hmax) * (tn ^ (1 - α) / (1 - α))) :=
        mul_le_mul_of_nonneg_left hsum_bound (one_div_nonneg.mpr hG1.le)
    _ = M₂ * tn ^ (1 - α) / Real.Gamma (2 - α) * hmax := by
        rw [show 2 - α = (1 - α) + 1 by ring, Real.Gamma_add_one (by linarith : 1 - α ≠ 0)]
        field_simp [hG1.ne', h1α.ne']

/-- **Corollary 1 (Equidistant grid specialization)**: for equidistant nodes $t_k = k h$ with
step size $h$ and $0 \le k < n$,
$\mu_k = \frac{((n - k) h)^{1 - \alpha} - ((n - k - 1) h)^{1 - \alpha}}{h}$. -/
theorem l1Mu_equidistant (α : ℝ) {n : ℕ} (h : ℝ) {k : ℕ} (hk : k < n) :
    l1Mu α (fun i : Fin (n + 1) ↦ (i.1 : ℝ) * h) k =
      ((((n - k : ℕ) : ℝ) * h) ^ (1 - α) - (((n - k - 1 : ℕ) : ℝ) * h) ^ (1 - α)) / h := by
  rw [l1Mu_of_lt α _ hk]
  simp only [Fin.val_last]
  have h1 : (n : ℝ) * h - (k : ℝ) * h = ((n - k : ℕ) : ℝ) * h := by
    rw [Nat.cast_sub hk.le]; ring
  have h2 : (n : ℝ) * h - ((k + 1 : ℕ) : ℝ) * h = ((n - k - 1 : ℕ) : ℝ) * h := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega : k + 1 ≤ n)]; push_cast; ring
  have h3 : ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h := by push_cast; ring
  rw [h1, h2, h3]

end L1Discretization

end Papers.arxiv_2401_14081
