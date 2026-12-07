module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, "Spectral
   Representation and Simulation of Fractional Brownian Motion", arXiv:2412.12207 (v2),
   https://arxiv.org/abs/2412.12207, DOI: https://doi.org/10.3390/computation13010019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12207.OperatorSpectral

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Computationally Stable Algorithms for Calculating Spectral Characteristics

Formalizes Section 7 (`\label{secSpComp}`) of Konstantin A. Rybakov, *Spectral Representation and
Simulation of Fractional Brownian Motion* (`arXiv:2412.12207v2`, *Computation* 2025, 13(1), 19):
the intermediate product-over-factorial form of shifted Legendre coefficients (completing
`legendreCoeffL_eq_factorial` and `legendreCoeffL_eq_prod` from `LegendreBasis.lean`), the
term-wise product identities and guarded computationally stable algorithms for $A_{ij}^\alpha$
and $P_{ij}^{-\beta}$ (with automatic non-integer corollaries and counterexamples to the unguarded
printed formulas), the explicit tridiagonal formulas for $P_{ij}^{-1}$, $D_{ij}^{-1}$, and
$A_{ij}^1$, and the four-term recurrence with initial conditions for $A_{ij}^\alpha$. All results
are proved under standard Lean axioms.

## Main declarations

* Shifted Legendre coefficient factorization (`\label{eqDefLegCoefSafe}`):
  `legendreCoeffL_eq_prod_div_factorial_sq` (complementing `legendreCoeffL_eq_factorial` and
  `legendreCoeffL_eq_prod` in `LegendreBasis.lean`).
* Stable algorithm for $A_{ij}^\alpha$ (`\label{eqSpAOperAlphaExplicitSafe}`):
  `mulPowerSpectralChar_term_eq_prod`, `mulPowerSpectralChar_eq_safe_sum`,
  `mulPowerSpectralChar_safe_piecewise`, `mulPowerSpectralChar_eq_safe_sum_of_not_int`,
  `mulPowerSpectralChar_safe_piecewise_of_not_int`, `mulPowerSpectralChar_safe_printed_false`.
* Stable algorithm for $P_{ij}^{-\beta}$ (`\label{eqSpOperIFracLExplicitSafe}`):
  `fracIntLeftSpectralChar_term_eq_prod`, `fracIntLeftSpectralChar_eq_safe_sum`,
  `fracIntLeftSpectralChar_safe_piecewise`, `fracIntLeftSpectralChar_eq_safe_sum_of_not_int`,
  `fracIntLeftSpectralChar_safe_piecewise_of_not_int`, `fracIntRightSpectralChar_eq_safe_sum`,
  `fracIntLeftSpectralChar_safe_printed_false`.
* Explicit tridiagonal formulas (`\label{eqSpOperIExplicit}`): `fracIntLeftSpectralChar_one`,
  `fracIntRightSpectralChar_one`, `mulPowerSpectralChar_one`.
* Four-term recurrence and initial conditions for $A_{ij}^\alpha$:
  `scaledLegendre_mul_four_term_recurrence`, `mulPowerSpectralChar_four_term_recurrence`,
  `mulPowerSpectralChar_col_zero`, `mulPowerSpectralChar_row_zero`.

## Source correspondence

`Rybakov_arXiv_v2.tex` (`arXiv:2412.12207v2`):
Section 7 (`\label{secSpComp}`): Eq. `\label{eqDefLegCoefSafe}`, Eq.
`\label{eqSpAOperAlphaExplicitSafe}` and its term-wise ratio, Eq.
`\label{eqSpOperIFracLExplicitSafe}` and its term-wise ratio, Eq. `\label{eqSpOperIExplicit}`
(together with the $A^1$ tridiagonal relation), and the four-term recurrence with initial
conditions $A_{*0}^\alpha = \frac{1}{\sqrt{T}} F^\alpha$ and
$A_{0*}^\alpha = \frac{1}{\sqrt{T}} [F^\alpha]^\top$.

## Formalization notes

* **Section 7, Eq. `\label{eqSpAOperAlphaExplicitSafe}`**: inherits the unguarded exponent-shift
  division by $(\alpha - i + 1)^{\overline{k}} = \prod_{m=1}^k (\alpha - i + m)$ from Section 5,
  Remark 2 (`\label{eqSpFAlphaImplicitAlpha}`). For non-negative integer $\alpha \in \mathbb{N}$
  with $i - j \le \alpha < i$, the denominator vanishes ($0/0$ pole) and $F_i^\alpha = 0$ makes the
  printed right-hand side vanish while $A_{ij}^\alpha \ne 0$. At $T = 1$, $\alpha = 0$, $i = 1$,
  $j = 1$ ($i \ge j$, $\alpha > -1/2$), the true value is $A_{1,1}^0 = 1$ whereas $F_1^0 = 0$ makes
  the printed right-hand side $0$ (`mulPowerSpectralChar_safe_printed_false`).
* **Section 7, Eq. `\label{eqSpOperIFracLExplicitSafe}`**: likewise omits the pole exclusion
  $\prod_{m=1}^k (\beta - i + m) \ne 0$. At $T = 1$, $\beta = 1$, $i = 2$, $j = 1$ ($i \ge j$,
  $\beta > 0$), the true value is $P_{2,1}^{-1} = 1 / (2\sqrt{15}) \ne 0$ whereas $F_2^1 = 0$ makes
  the printed right-hand side $0$ (`fracIntLeftSpectralChar_safe_printed_false`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace Papers.arxiv_2412_12207

/-! ### Private algebraic and integrability helpers -/

section Helpers

private lemma ascPochhammer_eval_add_one_eq_prod (x : ℝ) (k : ℕ) :
    (ascPochhammer ℝ k).eval (x + 1) = ∏ m ∈ Finset.Icc 1 k, (x + (m : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Finset.prod_Icc_succ_top (Nat.succ_pos k)]
    push_cast
    ring

private lemma factorial_cast_eq_prod (k : ℕ) :
    (k.factorial : ℝ) = ∏ m ∈ Finset.Icc 1 k, (m : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, ih, Finset.prod_Icc_succ_top (Nat.succ_pos k)]
    ring

private lemma ascPochhammer_eval_add_one_ne_zero_iff (x : ℝ) (k : ℕ) :
    (ascPochhammer ℝ k).eval (x + 1) ≠ 0 ↔ ∀ m ∈ Finset.Icc 1 k, x + (m : ℝ) ≠ 0 := by
  rw [ascPochhammer_eval_add_one_eq_prod, Finset.prod_ne_zero_iff]

private lemma sub_nat_add_nat_ne_zero_of_not_nat {α : ℝ} (hα : -1 < α)
    (hα_nat : ∀ n : ℕ, α ≠ (n : ℝ)) (i m : ℕ) :
    α - (i : ℝ) + (m : ℝ) ≠ 0 := by
  intro hzero
  have hmi : m ≤ i := by
    by_contra hlt
    have hge : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show i + 1 ≤ m by omega)
    linarith
  have hα_eq : α = ((i - m : ℕ) : ℝ) := by
    rw [Nat.cast_sub hmi]
    linarith
  exact hα_nat (i - m) hα_eq

private lemma integrableOn_Ioo_scaledLegendre_mul_rpow_mul {T α : ℝ} (hT : 0 < T) (hα : -1 < α)
    (a b : ℕ) :
    IntegrableOn (fun t : ℝ ↦ scaledLegendre T a t * (t ^ α * scaledLegendre T b t)) (Ioo 0 T) := by
  have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ α) (Ioo 0 T) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hT).mpr hα
  refine (hrpow.const_mul
    (Real.sqrt ((2 * (a : ℝ) + 1) / T) * Real.sqrt ((2 * (b : ℝ) + 1) / T))).mono' ?_ ?_
  · exact ((continuous_scaledLegendre T a).measurable.mul
      ((measurable_id.pow_const α).mul
        (continuous_scaledLegendre T b).measurable)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 ≤ t ^ α := Real.rpow_nonneg ht.1.le α
    have ha := abs_scaledLegendre_le hT a (Ioo_subset_Icc_self ht)
    have hb := abs_scaledLegendre_le hT b (Ioo_subset_Icc_self ht)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ht0]
    have hprod :
        |scaledLegendre T a t| * |scaledLegendre T b t| ≤
          Real.sqrt ((2 * (a : ℝ) + 1) / T) * Real.sqrt ((2 * (b : ℝ) + 1) / T) :=
      mul_le_mul ha hb (abs_nonneg _) (Real.sqrt_nonneg _)
    calc
      |scaledLegendre T a t| * (t ^ α * |scaledLegendre T b t|)
        = (|scaledLegendre T a t| * |scaledLegendre T b t|) * t ^ α := by ring
      _ ≤ (Real.sqrt ((2 * (a : ℝ) + 1) / T) * Real.sqrt ((2 * (b : ℝ) + 1) / T)) * t ^ α :=
          mul_le_mul_of_nonneg_right hprod ht0

private lemma scaledLegendre_three_term_div_sqrt_of_pos {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k)
    (t : ℝ) :
    (2 * t / T - 1) * scaledLegendre T k t =
      (((k : ℝ) + 1) / Real.sqrt ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3))) *
          scaledLegendre T (k + 1) t +
        ((k : ℝ) / Real.sqrt ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 1))) *
          scaledLegendre T (k - 1) t := by
  have hrec := scaledLegendre_three_term_recurrence hT hk t
  have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have h2k3_pos : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
  have h2km_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hs1 : Real.sqrt (2 * (k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr h2k1_pos).ne'
  have hs3 : Real.sqrt (2 * (k : ℝ) + 3) ≠ 0 := (Real.sqrt_pos.mpr h2k3_pos).ne'
  have hsm : Real.sqrt (2 * (k : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr h2km_pos).ne'
  rw [Real.sqrt_mul h2k1_pos.le, Real.sqrt_mul h2km_pos.le]
  apply mul_left_cancel₀ hs1
  calc
    Real.sqrt (2 * (k : ℝ) + 1) * ((2 * t / T - 1) * scaledLegendre T k t)
      = Real.sqrt (2 * (k : ℝ) + 1) * (2 * t / T - 1) * scaledLegendre T k t := by ring
    _ = ((k : ℝ) + 1) / Real.sqrt (2 * (k : ℝ) + 3) * scaledLegendre T (k + 1) t +
          (k : ℝ) / Real.sqrt (2 * (k : ℝ) - 1) * scaledLegendre T (k - 1) t := hrec
    _ = Real.sqrt (2 * (k : ℝ) + 1) *
          ((((k : ℝ) + 1) / (Real.sqrt (2 * (k : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 3))) *
              scaledLegendre T (k + 1) t +
            ((k : ℝ) / (Real.sqrt (2 * (k : ℝ) - 1) * Real.sqrt (2 * (k : ℝ) + 1))) *
              scaledLegendre T (k - 1) t) := by
        field_simp [hs1, hs3, hsm]

private lemma scaledLegendre_three_term_div_sqrt {T : ℝ} (hT : 0 < T) (k : ℕ) (t : ℝ) :
    (2 * t / T - 1) * scaledLegendre T k t =
      (((k : ℝ) + 1) / Real.sqrt ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3))) *
          scaledLegendre T (k + 1) t +
        ((k : ℝ) / Real.sqrt ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 1))) *
          scaledLegendre T (k - 1) t := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, zero_add, mul_zero, one_mul, zero_div, zero_mul, add_zero]
    exact scaledLegendre_three_term_recurrence_zero hT t
  · exact scaledLegendre_three_term_div_sqrt_of_pos hT hk t

end Helpers

/-! ### Shifted Legendre coefficient factorization (`\label{eqDefLegCoefSafe}`) -/

section LegendreCoeffProduct

/-- Intermediate product-over-factorial form of shifted Legendre coefficients
(`\label{eqDefLegCoefSafe}`, L782): for $k \le i$,
$$l_{ik} = (-1)^{i-k} \frac{\prod_{m=1}^k (i - m + 1)(i + m)}{(k!)^2}.$$
The factorial form (`legendreCoeffL_eq_factorial`) and full product form (`legendreCoeffL_eq_prod`)
are proved in `LegendreBasis.lean`. -/
theorem legendreCoeffL_eq_prod_div_factorial_sq {i k : ℕ} (hki : k ≤ i) :
    legendreCoeffL i k =
      (-1 : ℝ) ^ (i - k) *
        ((∏ m ∈ Finset.Icc 1 k, ((i : ℝ) - (m : ℝ) + 1) * ((i : ℝ) + (m : ℝ))) /
          (k.factorial : ℝ) ^ 2) := by
  rw [legendreCoeffL_eq_prod hki, factorial_cast_eq_prod k, ← Finset.prod_pow,
    ← Finset.prod_div_distrib]

end LegendreCoeffProduct

/-! ### Stable algorithm for $A_{ij}^\alpha$ (`\label{eqSpAOperAlphaExplicitSafe}`) -/

section StableMulPower

/-- Term-wise product representation for the column expansion of $A_{ij}^\alpha$ (Section 7,
L792–795): for $T > 0$, $\alpha > -1$, $k \le j$, and $\alpha - i + m \ne 0$ for all
$1 \le m \le k$,
$$\frac{l_{jk}}{T^k} F_i^{\alpha + k} = (-1)^{j - k} F_i^\alpha \prod_{m=1}^k
\left(\frac{\alpha + m}{m}\right)^2 \frac{j - m + 1}{\alpha - i + m}\,
\frac{j + m}{\alpha + i + m + 1}.$$ -/
theorem mulPowerSpectralChar_term_eq_prod {T α : ℝ} (hT : 0 < T) (hα : -1 < α)
    {i j k : ℕ} (hkj : k ≤ j)
    (hpole : ∀ m ∈ Finset.Icc 1 k, α - (i : ℝ) + (m : ℝ) ≠ 0) :
    (legendreCoeffL j k / T ^ k) * powerSpectralChar T (α + (k : ℝ)) i =
      (-1 : ℝ) ^ (j - k) * powerSpectralChar T α i *
        ∏ m ∈ Finset.Icc 1 k,
          ((α + (m : ℝ)) / (m : ℝ)) ^ 2 *
            (((j : ℝ) - (m : ℝ) + 1) / (α - (i : ℝ) + (m : ℝ))) *
            (((j : ℝ) + (m : ℝ)) / (α + (i : ℝ) + (m : ℝ) + 1)) := by
  have hpoch_ne : (ascPochhammer ℝ k).eval (α - (i : ℝ) + 1) ≠ 0 :=
    (ascPochhammer_eval_add_one_ne_zero_iff (α - (i : ℝ)) k).mpr hpole
  rw [powerSpectralChar_add_nat hT hα hpoch_ne, legendreCoeffL_eq_prod hkj]
  have hTk : T ^ k ≠ 0 := pow_ne_zero k hT.ne'
  have hnum : ((ascPochhammer ℝ k).eval (α + 1)) ^ 2 =
      ∏ m ∈ Finset.Icc 1 k, (α + (m : ℝ)) ^ 2 := by
    rw [ascPochhammer_eval_add_one_eq_prod, Finset.prod_pow]
  have hden1 : (ascPochhammer ℝ k).eval (α - (i : ℝ) + 1) =
      ∏ m ∈ Finset.Icc 1 k, (α - (i : ℝ) + (m : ℝ)) :=
    ascPochhammer_eval_add_one_eq_prod (α - (i : ℝ)) k
  have hden2 : (ascPochhammer ℝ k).eval (α + (i : ℝ) + 2) =
      ∏ m ∈ Finset.Icc 1 k, (α + (i : ℝ) + (m : ℝ) + 1) := by
    simpa only [show α + (i : ℝ) + 1 + 1 = α + (i : ℝ) + 2 by ring,
      show ∀ m : ℕ, α + (i : ℝ) + 1 + (m : ℝ) = α + (i : ℝ) + (m : ℝ) + 1 by intro; ring] using
      ascPochhammer_eval_add_one_eq_prod (α + (i : ℝ) + 1) k
  have hprod :
      (∏ m ∈ Finset.Icc 1 k, (((j : ℝ) - (m : ℝ) + 1) * ((j : ℝ) + (m : ℝ)) / (m : ℝ) ^ 2)) *
          ((∏ m ∈ Finset.Icc 1 k, (α + (m : ℝ)) ^ 2) /
            ((∏ m ∈ Finset.Icc 1 k, (α - (i : ℝ) + (m : ℝ))) *
              (∏ m ∈ Finset.Icc 1 k, (α + (i : ℝ) + (m : ℝ) + 1)))) =
        ∏ m ∈ Finset.Icc 1 k,
          ((α + (m : ℝ)) / (m : ℝ)) ^ 2 *
            (((j : ℝ) - (m : ℝ) + 1) / (α - (i : ℝ) + (m : ℝ))) *
            (((j : ℝ) + (m : ℝ)) / (α + (i : ℝ) + (m : ℝ) + 1)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hm_ne : (m : ℝ) ≠ 0 := by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      positivity
    have hp1 : α - (i : ℝ) + (m : ℝ) ≠ 0 := hpole m hm
    have hp2 : α + (i : ℝ) + (m : ℝ) + 1 ≠ 0 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      linarith [Nat.cast_nonneg (α := ℝ) i]
    field_simp [hm_ne, hp1, hp2]
  rw [hnum, hden1, hden2]
  calc
    (((-1 : ℝ) ^ (j - k) *
        ∏ m ∈ Finset.Icc 1 k, (((j : ℝ) - (m : ℝ) + 1) * ((j : ℝ) + (m : ℝ)) / (m : ℝ) ^ 2)) /
        T ^ k) *
        (T ^ k * (∏ m ∈ Finset.Icc 1 k, (α + (m : ℝ)) ^ 2) /
          ((∏ m ∈ Finset.Icc 1 k, (α - (i : ℝ) + (m : ℝ))) *
            (∏ m ∈ Finset.Icc 1 k, (α + (i : ℝ) + (m : ℝ) + 1))) *
          powerSpectralChar T α i)
      = (-1 : ℝ) ^ (j - k) * powerSpectralChar T α i *
          ((T ^ k / T ^ k) *
            ((∏ m ∈ Finset.Icc 1 k,
                (((j : ℝ) - (m : ℝ) + 1) * ((j : ℝ) + (m : ℝ)) / (m : ℝ) ^ 2)) *
              ((∏ m ∈ Finset.Icc 1 k, (α + (m : ℝ)) ^ 2) /
                ((∏ m ∈ Finset.Icc 1 k, (α - (i : ℝ) + (m : ℝ))) *
                  (∏ m ∈ Finset.Icc 1 k, (α + (i : ℝ) + (m : ℝ) + 1)))))) := by ring
    _ = (-1 : ℝ) ^ (j - k) * powerSpectralChar T α i *
          ∏ m ∈ Finset.Icc 1 k,
            ((α + (m : ℝ)) / (m : ℝ)) ^ 2 *
              (((j : ℝ) - (m : ℝ) + 1) / (α - (i : ℝ) + (m : ℝ))) *
              (((j : ℝ) + (m : ℝ)) / (α + (i : ℝ) + (m : ℝ) + 1)) := by
        rw [div_self hTk, one_mul, hprod]

/-- Guarded computationally stable sum formula for $A_{ij}^\alpha$
(`\label{eqSpAOperAlphaExplicitSafe}`): for $T > 0$, $\alpha > -1$, and $\alpha - i + m \ne 0$
for all $1 \le m \le j$,
$$A_{ij}^\alpha = \sqrt{\frac{2j + 1}{T}} F_i^\alpha \sum_{k=0}^j (-1)^{j - k}
\prod_{m=1}^k \left(\frac{\alpha + m}{m}\right)^2 \frac{j - m + 1}{\alpha - i + m}\,
\frac{j + m}{\alpha + i + m + 1}.$$ -/
theorem mulPowerSpectralChar_eq_safe_sum {T α : ℝ} (hT : 0 < T) (hα : -1 < α) {i j : ℕ}
    (hpole : ∀ m ∈ Finset.Icc 1 j, α - (i : ℝ) + (m : ℝ) ≠ 0) :
    mulPowerSpectralChar T α i j =
      Real.sqrt ((2 * (j : ℝ) + 1) / T) * powerSpectralChar T α i *
        ∑ k ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ (j - k) *
            ∏ m ∈ Finset.Icc 1 k,
              ((α + (m : ℝ)) / (m : ℝ)) ^ 2 *
                (((j : ℝ) - (m : ℝ) + 1) / (α - (i : ℝ) + (m : ℝ))) *
                (((j : ℝ) + (m : ℝ)) / (α + (i : ℝ) + (m : ℝ) + 1)) := by
  rw [mulPowerSpectralChar_eq_sum hT hα i j, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpk : ∀ m ∈ Finset.Icc 1 k, α - (i : ℝ) + (m : ℝ) ≠ 0 := fun m hm ↦
    hpole m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans hkj⟩)
  rw [mulPowerSpectralChar_term_eq_prod hT hα hkj hpk]
  ring

/-- Full guarded piecewise formula for $A_{ij}^\alpha$ (`\label{eqSpAOperAlphaExplicitSafe}`),
combining the stable sum for $i \ge j$ with symmetry $A_{ij}^\alpha = A_{ji}^\alpha$ for $i < j$.
-/
theorem mulPowerSpectralChar_safe_piecewise {T α : ℝ} (hT : 0 < T) (hα : -1 < α) {i j : ℕ}
    (hpole : j ≤ i → ∀ m ∈ Finset.Icc 1 j, α - (i : ℝ) + (m : ℝ) ≠ 0) :
    mulPowerSpectralChar T α i j =
      if j ≤ i then
        Real.sqrt ((2 * (j : ℝ) + 1) / T) * powerSpectralChar T α i *
          ∑ k ∈ Finset.range (j + 1),
            (-1 : ℝ) ^ (j - k) *
              ∏ m ∈ Finset.Icc 1 k,
                ((α + (m : ℝ)) / (m : ℝ)) ^ 2 *
                  (((j : ℝ) - (m : ℝ) + 1) / (α - (i : ℝ) + (m : ℝ))) *
                  (((j : ℝ) + (m : ℝ)) / (α + (i : ℝ) + (m : ℝ) + 1))
      else
        mulPowerSpectralChar T α j i := by
  split_ifs with hji
  · exact mulPowerSpectralChar_eq_safe_sum hT hα (hpole hji)
  · exact mulPowerSpectralChar_symm T α i j

/-- Non-integer corollary for $A_{ij}^\alpha$: when $\alpha > -1$ is not a non-negative integer
(in particular for $\alpha = \pm(H - 1/2)$ with $H \in (0, 1) \setminus \{1/2\}$), the pole guard
holds automatically for all $i, j \in \mathbb{N}$. -/
theorem mulPowerSpectralChar_eq_safe_sum_of_not_int {T α : ℝ} (hT : 0 < T) (hα : -1 < α)
    (hα_nat : ∀ n : ℕ, α ≠ (n : ℝ)) (i j : ℕ) :
    mulPowerSpectralChar T α i j =
      Real.sqrt ((2 * (j : ℝ) + 1) / T) * powerSpectralChar T α i *
        ∑ k ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ (j - k) *
            ∏ m ∈ Finset.Icc 1 k,
              ((α + (m : ℝ)) / (m : ℝ)) ^ 2 *
                (((j : ℝ) - (m : ℝ) + 1) / (α - (i : ℝ) + (m : ℝ))) *
                (((j : ℝ) + (m : ℝ)) / (α + (i : ℝ) + (m : ℝ) + 1)) :=
  mulPowerSpectralChar_eq_safe_sum hT hα fun m _ ↦
    sub_nat_add_nat_ne_zero_of_not_nat hα hα_nat i m

/-- Piecewise non-integer corollary for $A_{ij}^\alpha$ (`\label{eqSpAOperAlphaExplicitSafe}`). -/
theorem mulPowerSpectralChar_safe_piecewise_of_not_int {T α : ℝ} (hT : 0 < T) (hα : -1 < α)
    (hα_nat : ∀ n : ℕ, α ≠ (n : ℝ)) (i j : ℕ) :
    mulPowerSpectralChar T α i j =
      if j ≤ i then
        Real.sqrt ((2 * (j : ℝ) + 1) / T) * powerSpectralChar T α i *
          ∑ k ∈ Finset.range (j + 1),
            (-1 : ℝ) ^ (j - k) *
              ∏ m ∈ Finset.Icc 1 k,
                ((α + (m : ℝ)) / (m : ℝ)) ^ 2 *
                  (((j : ℝ) - (m : ℝ) + 1) / (α - (i : ℝ) + (m : ℝ))) *
                  (((j : ℝ) + (m : ℝ)) / (α + (i : ℝ) + (m : ℝ) + 1))
      else
        mulPowerSpectralChar T α j i :=
  mulPowerSpectralChar_safe_piecewise hT hα fun _ m _ ↦
    sub_nat_add_nat_ne_zero_of_not_nat hα hα_nat i m

/-- **Source erratum witness for Section 7, Eq. `\label{eqSpAOperAlphaExplicitSafe}`**: the
unguarded printed formula fails for $T = 1$, $\alpha = 0$ (which satisfies $T > 0$ and
$\alpha > -1/2$), $i = 1$, $j = 1$ ($i \ge j$), where $A_{1,1}^0 = 1$ whereas $F_1^0 = 0$ makes the
printed right-hand side equal $0$ (corresponding to a $0/0$ pole at $m = 1$:
$\alpha - i + m = 0$). -/
theorem mulPowerSpectralChar_safe_printed_false :
    ¬ ∀ (T α : ℝ), 0 < T → -1 / 2 < α → ∀ (i j : ℕ), j ≤ i →
      mulPowerSpectralChar T α i j =
        Real.sqrt ((2 * (j : ℝ) + 1) / T) * powerSpectralChar T α i *
          ∑ k ∈ Finset.range (j + 1),
            (-1 : ℝ) ^ (j - k) *
              ∏ m ∈ Finset.Icc 1 k,
                ((α + (m : ℝ)) / (m : ℝ)) ^ 2 *
                  (((j : ℝ) - (m : ℝ) + 1) / (α - (i : ℝ) + (m : ℝ))) *
                  (((j : ℝ) + (m : ℝ)) / (α + (i : ℝ) + (m : ℝ) + 1)) := by
  intro h
  have hbad := h 1 0 one_pos (by norm_num) 1 1 le_rfl
  have hlhs : mulPowerSpectralChar 1 0 1 1 = 1 := by
    rw [mulPowerSpectralChar_def]
    have hcongr :
        ∫ t in Ioo (0 : ℝ) 1, scaledLegendre 1 1 t * (t ^ (0 : ℝ) * scaledLegendre 1 1 t) =
          ∫ t in Ioo (0 : ℝ) 1, scaledLegendre 1 1 t * scaledLegendre 1 1 t := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [Real.rpow_zero, one_mul]
    rw [hcongr, integral_scaledLegendre_mul one_pos 1 1]
    simp
  have hF : powerSpectralChar 1 0 1 = 0 := by
    rw [powerSpectralChar_zero_exp one_pos 1]
    norm_num
  rw [hlhs, hF, mul_zero, zero_mul] at hbad
  norm_num at hbad

end StableMulPower

/-! ### Stable algorithm for $P_{ij}^{-\beta}$ (`\label{eqSpOperIFracLExplicitSafe}`) -/

section StableFracInt

/-- Term-wise product representation for the column expansion of $P_{ij}^{-\beta}$ (Section 7,
L813–816): for $T > 0$, $\beta > 0$, $k \le j$, and $\beta - i + m \ne 0$ for all $1 \le m \le k$,
$$\frac{l_{jk}\,k!}{T^k (\beta + 1)^{\overline{k}}} F_i^{\beta + k} =
(-1)^{j - k} F_i^\beta \prod_{m=1}^k \frac{\beta + m}{m}\,\frac{j - m + 1}{\beta - i + m}\,
\frac{j + m}{\beta + i + m + 1}.$$ -/
theorem fracIntLeftSpectralChar_term_eq_prod {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {i j k : ℕ} (hkj : k ≤ j)
    (hpole : ∀ m ∈ Finset.Icc 1 k, β - (i : ℝ) + (m : ℝ) ≠ 0) :
    (legendreCoeffL j k * (k.factorial : ℝ) /
        (T ^ k * (ascPochhammer ℝ k).eval (β + 1))) *
        powerSpectralChar T (β + (k : ℝ)) i =
      (-1 : ℝ) ^ (j - k) * powerSpectralChar T β i *
        ∏ m ∈ Finset.Icc 1 k,
          ((β + (m : ℝ)) / (m : ℝ)) *
            (((j : ℝ) - (m : ℝ) + 1) / (β - (i : ℝ) + (m : ℝ))) *
            (((j : ℝ) + (m : ℝ)) / (β + (i : ℝ) + (m : ℝ) + 1)) := by
  have hβ1 : -1 < β := by linarith
  have hpoch_ne : (ascPochhammer ℝ k).eval (β - (i : ℝ) + 1) ≠ 0 :=
    (ascPochhammer_eval_add_one_ne_zero_iff (β - (i : ℝ)) k).mpr hpole
  have hβpoch_ne : (ascPochhammer ℝ k).eval (β + 1) ≠ 0 :=
    (ascPochhammer_pos k (β + 1) (by linarith)).ne'
  have hTk : T ^ k ≠ 0 := pow_ne_zero k hT.ne'
  rw [powerSpectralChar_add_nat hT hβ1 hpoch_ne, legendreCoeffL_eq_prod hkj]
  have hcancel :
      ((-1 : ℝ) ^ (j - k) *
          (∏ m ∈ Finset.Icc 1 k,
            (((j : ℝ) - (m : ℝ) + 1) * ((j : ℝ) + (m : ℝ)) / (m : ℝ) ^ 2)) *
          (k.factorial : ℝ) / (T ^ k * (ascPochhammer ℝ k).eval (β + 1))) *
        (T ^ k * ((ascPochhammer ℝ k).eval (β + 1)) ^ 2 /
          ((ascPochhammer ℝ k).eval (β - (i : ℝ) + 1) *
            (ascPochhammer ℝ k).eval (β + (i : ℝ) + 2)) *
          powerSpectralChar T β i) =
        (-1 : ℝ) ^ (j - k) * powerSpectralChar T β i *
          (((∏ m ∈ Finset.Icc 1 k,
              (((j : ℝ) - (m : ℝ) + 1) * ((j : ℝ) + (m : ℝ)) / (m : ℝ) ^ 2)) *
              (k.factorial : ℝ) * (ascPochhammer ℝ k).eval (β + 1)) /
            ((ascPochhammer ℝ k).eval (β - (i : ℝ) + 1) *
              (ascPochhammer ℝ k).eval (β + (i : ℝ) + 2))) := by
    field_simp [hTk, hβpoch_ne]
  rw [hcancel]
  congr 1
  rw [factorial_cast_eq_prod k, ascPochhammer_eval_add_one_eq_prod β k,
    ascPochhammer_eval_add_one_eq_prod (β - (i : ℝ)) k,
    show (ascPochhammer ℝ k).eval (β + (i : ℝ) + 2) =
        ∏ m ∈ Finset.Icc 1 k, (β + (i : ℝ) + (m : ℝ) + 1) by
      simpa only [show β + (i : ℝ) + 1 + 1 = β + (i : ℝ) + 2 by ring,
        show ∀ m : ℕ, β + (i : ℝ) + 1 + (m : ℝ) = β + (i : ℝ) + (m : ℝ) + 1 by intro; ring] using
        ascPochhammer_eval_add_one_eq_prod (β + (i : ℝ) + 1) k,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  have hm_ne : (m : ℝ) ≠ 0 := by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    positivity
  field_simp [hm_ne]

/-- Guarded computationally stable sum formula for $P_{ij}^{-\beta}$
(`\label{eqSpOperIFracLExplicitSafe}`): for $T > 0$, $\beta > 0$, and $\beta - i + m \ne 0$ for
all $1 \le m \le j$,
$$P_{ij}^{-\beta} = \frac{1}{\Gamma(\beta + 1)} \sqrt{\frac{2j + 1}{T}} F_i^\beta
\sum_{k=0}^j (-1)^{j - k} \prod_{m=1}^k \frac{\beta + m}{m}\,\frac{j - m + 1}{\beta - i + m}\,
\frac{j + m}{\beta + i + m + 1}.$$ -/
theorem fracIntLeftSpectralChar_eq_safe_sum {T β : ℝ} (hT : 0 < T) (hβ : 0 < β) {i j : ℕ}
    (hpole : ∀ m ∈ Finset.Icc 1 j, β - (i : ℝ) + (m : ℝ) ≠ 0) :
    fracIntLeftSpectralChar T β i j =
      (1 / Real.Gamma (β + 1)) * Real.sqrt ((2 * (j : ℝ) + 1) / T) * powerSpectralChar T β i *
        ∑ k ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ (j - k) *
            ∏ m ∈ Finset.Icc 1 k,
              ((β + (m : ℝ)) / (m : ℝ)) *
                (((j : ℝ) - (m : ℝ) + 1) / (β - (i : ℝ) + (m : ℝ))) *
                (((j : ℝ) + (m : ℝ)) / (β + (i : ℝ) + (m : ℝ) + 1)) := by
  rw [fracIntLeftSpectralChar_eq_sum hT hβ i j, mul_assoc ((1 / Real.Gamma (β + 1)) * _)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpk : ∀ m ∈ Finset.Icc 1 k, β - (i : ℝ) + (m : ℝ) ≠ 0 := fun m hm ↦
    hpole m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans hkj⟩)
  rw [fracIntLeftSpectralChar_term_eq_prod hT hβ hkj hpk]
  ring

/-- Full guarded piecewise formula for $P_{ij}^{-\beta}$ (`\label{eqSpOperIFracLExplicitSafe}`),
combining the stable sum for $i \ge j$ with parity symmetry
$P_{ij}^{-\beta} = (-1)^{i + j} P_{ji}^{-\beta}$ for $i < j$. -/
theorem fracIntLeftSpectralChar_safe_piecewise {T β : ℝ} (hT : 0 < T) (hβ : 0 < β) {i j : ℕ}
    (hpole : j ≤ i → ∀ m ∈ Finset.Icc 1 j, β - (i : ℝ) + (m : ℝ) ≠ 0) :
    fracIntLeftSpectralChar T β i j =
      if j ≤ i then
        (1 / Real.Gamma (β + 1)) * Real.sqrt ((2 * (j : ℝ) + 1) / T) * powerSpectralChar T β i *
          ∑ k ∈ Finset.range (j + 1),
            (-1 : ℝ) ^ (j - k) *
              ∏ m ∈ Finset.Icc 1 k,
                ((β + (m : ℝ)) / (m : ℝ)) *
                  (((j : ℝ) - (m : ℝ) + 1) / (β - (i : ℝ) + (m : ℝ))) *
                  (((j : ℝ) + (m : ℝ)) / (β + (i : ℝ) + (m : ℝ) + 1))
      else
        (-1 : ℝ) ^ (i + j) * fracIntLeftSpectralChar T β j i := by
  split_ifs with hji
  · exact fracIntLeftSpectralChar_eq_safe_sum hT hβ (hpole hji)
  · exact fracIntLeftSpectralChar_swap hT hβ i j

/-- Non-integer corollary for $P_{ij}^{-\beta}$: when $\beta > 0$ is not a natural number, the
pole guard holds automatically for all $i, j \in \mathbb{N}$. -/
theorem fracIntLeftSpectralChar_eq_safe_sum_of_not_int {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    (hβ_nat : ∀ n : ℕ, β ≠ (n : ℝ)) (i j : ℕ) :
    fracIntLeftSpectralChar T β i j =
      (1 / Real.Gamma (β + 1)) * Real.sqrt ((2 * (j : ℝ) + 1) / T) * powerSpectralChar T β i *
        ∑ k ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ (j - k) *
            ∏ m ∈ Finset.Icc 1 k,
              ((β + (m : ℝ)) / (m : ℝ)) *
                (((j : ℝ) - (m : ℝ) + 1) / (β - (i : ℝ) + (m : ℝ))) *
                (((j : ℝ) + (m : ℝ)) / (β + (i : ℝ) + (m : ℝ) + 1)) :=
  fracIntLeftSpectralChar_eq_safe_sum hT hβ fun m _ ↦
    sub_nat_add_nat_ne_zero_of_not_nat (by linarith) hβ_nat i m

/-- Piecewise non-integer corollary for $P_{ij}^{-\beta}$ (`\label{eqSpOperIFracLExplicitSafe}`).
-/
theorem fracIntLeftSpectralChar_safe_piecewise_of_not_int {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    (hβ_nat : ∀ n : ℕ, β ≠ (n : ℝ)) (i j : ℕ) :
    fracIntLeftSpectralChar T β i j =
      if j ≤ i then
        (1 / Real.Gamma (β + 1)) * Real.sqrt ((2 * (j : ℝ) + 1) / T) * powerSpectralChar T β i *
          ∑ k ∈ Finset.range (j + 1),
            (-1 : ℝ) ^ (j - k) *
              ∏ m ∈ Finset.Icc 1 k,
                ((β + (m : ℝ)) / (m : ℝ)) *
                  (((j : ℝ) - (m : ℝ) + 1) / (β - (i : ℝ) + (m : ℝ))) *
                  (((j : ℝ) + (m : ℝ)) / (β + (i : ℝ) + (m : ℝ) + 1))
      else
        (-1 : ℝ) ^ (i + j) * fracIntLeftSpectralChar T β j i :=
  fracIntLeftSpectralChar_safe_piecewise hT hβ fun _ m _ ↦
    sub_nat_add_nat_ne_zero_of_not_nat (by linarith) hβ_nat i m

/-- Guarded computationally stable formula for the right-sided operator $D_{ij}^{-\beta}$
(Section 7, L830), obtained from `fracIntRightSpectralChar_eq_transpose` and
`fracIntLeftSpectralChar_eq_safe_sum`. -/
theorem fracIntRightSpectralChar_eq_safe_sum {T β : ℝ} (hT : 0 < T) (hβ : 0 < β) {i j : ℕ}
    (hpole : ∀ m ∈ Finset.Icc 1 i, β - (j : ℝ) + (m : ℝ) ≠ 0) :
    fracIntRightSpectralChar T β i j =
      (1 / Real.Gamma (β + 1)) * Real.sqrt ((2 * (i : ℝ) + 1) / T) * powerSpectralChar T β j *
        ∑ k ∈ Finset.range (i + 1),
          (-1 : ℝ) ^ (i - k) *
            ∏ m ∈ Finset.Icc 1 k,
              ((β + (m : ℝ)) / (m : ℝ)) *
                (((i : ℝ) - (m : ℝ) + 1) / (β - (j : ℝ) + (m : ℝ))) *
                (((i : ℝ) + (m : ℝ)) / (β + (j : ℝ) + (m : ℝ) + 1)) := by
  rw [fracIntRightSpectralChar_eq_transpose hT hβ i j,
    fracIntLeftSpectralChar_eq_safe_sum hT hβ hpole]

/-- **Source erratum witness for Section 7, Eq. `\label{eqSpOperIFracLExplicitSafe}`**: the
unguarded printed formula fails for $T = 1$, $\beta = 1$ (which satisfies $T > 0$ and $\beta > 0$),
$i = 2$, $j = 1$ ($i \ge j$), where $P_{2,1}^{-1} = \sqrt{15}/30 = 1/(2\sqrt{15}) \ne 0$ whereas
$F_2^1 = 0$ makes the printed right-hand side equal $0$ (corresponding to a $0/0$ pole at $m = 1$:
$\beta - i + m = 0$). -/
theorem fracIntLeftSpectralChar_safe_printed_false :
    ¬ ∀ (T β : ℝ), 0 < T → 0 < β → ∀ (i j : ℕ), j ≤ i →
      fracIntLeftSpectralChar T β i j =
        (1 / Real.Gamma (β + 1)) * Real.sqrt ((2 * (j : ℝ) + 1) / T) * powerSpectralChar T β i *
          ∑ k ∈ Finset.range (j + 1),
            (-1 : ℝ) ^ (j - k) *
              ∏ m ∈ Finset.Icc 1 k,
                ((β + (m : ℝ)) / (m : ℝ)) *
                  (((j : ℝ) - (m : ℝ) + 1) / (β - (i : ℝ) + (m : ℝ))) *
                  (((j : ℝ) + (m : ℝ)) / (β + (i : ℝ) + (m : ℝ) + 1)) := by
  intro h
  have hbad := h 1 1 one_pos one_pos 2 1 (by norm_num)
  have hF21 : powerSpectralChar 1 1 2 = 0 := by
    rw [powerSpectralChar_one_exp one_pos 2]
    norm_num
  have hF22 : powerSpectralChar 1 2 2 = Real.sqrt 5 / 30 := by
    rw [powerSpectralChar_two_exp one_pos 2]
    norm_num
  have hl11 : legendreCoeffL 1 1 = 2 := by
    rw [legendreCoeffL_def]
    norm_num [Nat.choose]
  have hlhs : fracIntLeftSpectralChar 1 1 2 1 = Real.sqrt 3 * (Real.sqrt 5 / 30) := by
    rw [fracIntLeftSpectralChar_eq_sum one_pos one_pos 2 1, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, add_zero, one_add_one_eq_two, hF21, hF22, hl11,
      mul_zero, zero_add, div_one, one_mul, pow_one, Nat.factorial_one, ascPochhammer_one,
      Polynomial.eval_X]
    norm_num
  rw [hlhs, hF21, mul_zero, zero_mul] at hbad
  have hpos : (0 : ℝ) < Real.sqrt 3 * (Real.sqrt 5 / 30) :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (div_pos (Real.sqrt_pos.mpr (by norm_num))
      (by norm_num))
  linarith

end StableFracInt

/-! ### Explicit tridiagonal formulas for $P^{-1}$, $D^{-1}$, and $A^1$ -/

section ExplicitTridiagonal

/-- Explicit tridiagonal formula for $P_{ij}^{-1}$ (`\label{eqSpOperIExplicit}`, Section 7,
L835–844): for $T > 0$ and $i, j \in \mathbb{N}$,
$$P_{ij}^{-1} = \begin{cases}
  T / 2 & i = j = 0, \\
  T / (2\sqrt{4i^2 - 1}) & i = j + 1, \\
  -T / (2\sqrt{4j^2 - 1}) & j = i + 1, \\
  0 & \text{otherwise.}
\end{cases}$$ -/
theorem fracIntLeftSpectralChar_one {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    fracIntLeftSpectralChar T 1 i j =
      if i = 0 ∧ j = 0 then T / 2
      else if i = j + 1 then T / (2 * Real.sqrt (4 * (i : ℝ) ^ 2 - 1))
      else if j = i + 1 then -(T / (2 * Real.sqrt (4 * (j : ℝ) ^ 2 - 1)))
      else 0 := by
  rw [fracIntLeftSpectralChar_def]
  have hRL : ∀ t ∈ Ioo (0 : ℝ) T,
      riemannLiouvilleIntegral 1 0 (scaledLegendre T j) t =
        ∫ τ in (0 : ℝ)..t, scaledLegendre T j τ := fun t ht ↦ by
    rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.1.le]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hcongr :
        ∫ t in Ioo 0 T,
            scaledLegendre T i t * riemannLiouvilleIntegral 1 0 (scaledLegendre T 0) t =
          ∫ t in Ioo 0 T,
            ((T / 2) * (scaledLegendre T i t * scaledLegendre T 0 t) +
              (T / (2 * Real.sqrt 3)) * (scaledLegendre T i t * scaledLegendre T 1 t)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [hRL t ht]
      have hint0 : ∫ τ in (0 : ℝ)..t, scaledLegendre T 0 τ = t / Real.sqrt T := by
        simp only [scaledLegendre_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
          mul_one_div]
      rw [hint0, scaledLegendre_zero, scaledLegendre_one,
        Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
      have hsT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
      have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hT.ne', hsT, hs3]
      ring
    have hi0 : IntegrableOn (fun t : ℝ ↦ scaledLegendre T i t * scaledLegendre T 0 t) (Ioo 0 T) :=
      ((continuous_scaledLegendre T i).mul
        (continuous_scaledLegendre T 0)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi1 : IntegrableOn (fun t : ℝ ↦ scaledLegendre T i t * scaledLegendre T 1 t) (Ioo 0 T) :=
      ((continuous_scaledLegendre T i).mul
        (continuous_scaledLegendre T 1)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [hcongr, integral_add (hi0.const_mul _) (hi1.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_scaledLegendre_mul hT i 0, integral_scaledLegendre_mul hT i 1]
    rcases i with _ | _ | k
    · simp
    · norm_num
    · simp
  · have h2j1_pos : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
    have h2j3_pos : (0 : ℝ) < 2 * (j : ℝ) + 3 := by positivity
    have h2jm_pos : (0 : ℝ) < 2 * (j : ℝ) - 1 := by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
    have hs1 : Real.sqrt (2 * (j : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr h2j1_pos).ne'
    have hs3 : Real.sqrt (2 * (j : ℝ) + 3) ≠ 0 := (Real.sqrt_pos.mpr h2j3_pos).ne'
    have hsm : Real.sqrt (2 * (j : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr h2jm_pos).ne'
    have hc_ne : 2 * Real.sqrt (2 * (j : ℝ) + 1) / T ≠ 0 := by positivity
    have hrad_hi : 4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1 = (2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 3) := by
      push_cast
      ring
    have hrad_lo : 4 * (j : ℝ) ^ 2 - 1 = (2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 1) := by ring
    have hcongr :
        ∫ t in Ioo 0 T,
            scaledLegendre T i t * riemannLiouvilleIntegral 1 0 (scaledLegendre T j) t =
          ∫ t in Ioo 0 T,
            ((T / (2 * Real.sqrt (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1))) *
                (scaledLegendre T i t * scaledLegendre T (j + 1) t) -
              (T / (2 * Real.sqrt (4 * (j : ℝ) ^ 2 - 1))) *
                (scaledLegendre T i t * scaledLegendre T (j - 1) t)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [hRL t ht]
      have hint_eq :
          ∫ τ in (0 : ℝ)..t, scaledLegendre T j τ =
            (T / (2 * Real.sqrt (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1))) *
                scaledLegendre T (j + 1) t -
              (T / (2 * Real.sqrt (4 * (j : ℝ) ^ 2 - 1))) * scaledLegendre T (j - 1) t := by
        apply mul_left_cancel₀ hc_ne
        rw [scaledLegendre_integral_recurrence hT hj t, hrad_hi, hrad_lo,
          Real.sqrt_mul h2j1_pos.le, Real.sqrt_mul h2jm_pos.le]
        field_simp [hT.ne', hs1, hs3, hsm]
      rw [hint_eq]
      ring
    have hip :
        IntegrableOn (fun t : ℝ ↦ scaledLegendre T i t * scaledLegendre T (j + 1) t) (Ioo 0 T) :=
      ((continuous_scaledLegendre T i).mul
        (continuous_scaledLegendre T (j + 1))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have him :
        IntegrableOn (fun t : ℝ ↦ scaledLegendre T i t * scaledLegendre T (j - 1) t) (Ioo 0 T) :=
      ((continuous_scaledLegendre T i).mul
        (continuous_scaledLegendre T (j - 1))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [hcongr, integral_sub (hip.const_mul _) (him.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_scaledLegendre_mul hT i (j + 1), integral_scaledLegendre_mul hT i (j - 1)]
    have hj0 : ¬ (i = 0 ∧ j = 0) := fun h ↦ absurd h.2 (Nat.pos_iff_ne_zero.mp hj)
    by_cases h1 : i = j + 1
    · subst h1
      have hne : j + 1 ≠ j - 1 := by omega
      simp [hne]
    · by_cases h2 : j = i + 1
      · subst h2
        simp [h1]
      · have hne : i ≠ j - 1 := by omega
        simp [hj0, h1, h2, hne]

/-- Explicit tridiagonal formula for the right-sided integration operator $D_{ij}^{-1}$, obtained
by transposing `fracIntLeftSpectralChar_one`. -/
theorem fracIntRightSpectralChar_one {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    fracIntRightSpectralChar T 1 i j =
      if i = 0 ∧ j = 0 then T / 2
      else if j = i + 1 then T / (2 * Real.sqrt (4 * (j : ℝ) ^ 2 - 1))
      else if i = j + 1 then -(T / (2 * Real.sqrt (4 * (i : ℝ) ^ 2 - 1)))
      else 0 := by
  rw [fracIntRightSpectralChar_eq_transpose hT one_pos i j, fracIntLeftSpectralChar_one hT j i]
  simp only [and_comm]

/-- Explicit tridiagonal formula for the multiplication operator $A_{ij}^1$ (Section 7, L834):
for $T > 0$ and $i, j \in \mathbb{N}$,
$$A_{ij}^1 = \begin{cases}
  T / 2 & i = j, \\
  T i / (2\sqrt{4i^2 - 1}) & i = j + 1, \\
  T j / (2\sqrt{4j^2 - 1}) & j = i + 1, \\
  0 & \text{otherwise.}
\end{cases}$$ -/
theorem mulPowerSpectralChar_one {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    mulPowerSpectralChar T 1 i j =
      if i = j then T / 2
      else if i = j + 1 then T * (i : ℝ) / (2 * Real.sqrt (4 * (i : ℝ) ^ 2 - 1))
      else if j = i + 1 then T * (j : ℝ) / (2 * Real.sqrt (4 * (j : ℝ) ^ 2 - 1))
      else 0 := by
  rw [mulPowerSpectralChar_def]
  have hcongr :
      ∫ t in Ioo 0 T, scaledLegendre T i t * (t ^ (1 : ℝ) * scaledLegendre T j t) =
        ∫ t in Ioo 0 T,
          ((T / 2) * (scaledLegendre T i t * scaledLegendre T j t) +
            (T * ((j : ℝ) + 1) / (2 * Real.sqrt ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 3)))) *
              (scaledLegendre T i t * scaledLegendre T (j + 1) t) +
            (T * (j : ℝ) / (2 * Real.sqrt ((2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 1)))) *
              (scaledLegendre T i t * scaledLegendre T (j - 1) t)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [Real.rpow_one]
    have hrec := scaledLegendre_three_term_div_sqrt hT j t
    have ht_eq : t * scaledLegendre T j t =
        (T / 2) * scaledLegendre T j t +
          (T / 2) * ((2 * t / T - 1) * scaledLegendre T j t) := by
      field_simp [hT.ne']
      ring
    rw [ht_eq, hrec]
    ring
  have hi0 :
      IntegrableOn (fun t : ℝ ↦ scaledLegendre T i t * scaledLegendre T j t) (Ioo 0 T) :=
    ((continuous_scaledLegendre T i).mul
      (continuous_scaledLegendre T j)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hip :
      IntegrableOn (fun t : ℝ ↦ scaledLegendre T i t * scaledLegendre T (j + 1) t) (Ioo 0 T) :=
    ((continuous_scaledLegendre T i).mul
      (continuous_scaledLegendre T (j + 1))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have him :
      IntegrableOn (fun t : ℝ ↦ scaledLegendre T i t * scaledLegendre T (j - 1) t) (Ioo 0 T) :=
    ((continuous_scaledLegendre T i).mul
      (continuous_scaledLegendre T (j - 1))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h01 :
      IntegrableOn
        (fun t : ℝ ↦
          (T / 2) * (scaledLegendre T i t * scaledLegendre T j t) +
            (T * ((j : ℝ) + 1) / (2 * Real.sqrt ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 3)))) *
              (scaledLegendre T i t * scaledLegendre T (j + 1) t))
        (Ioo 0 T) :=
    (hi0.const_mul _).add (hip.const_mul _)
  rw [hcongr, integral_add h01 (him.const_mul _),
    integral_add (hi0.const_mul _) (hip.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_scaledLegendre_mul hT i j, integral_scaledLegendre_mul hT i (j + 1),
    integral_scaledLegendre_mul hT i (j - 1)]
  by_cases h0 : i = j
  · subst h0
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · have hne2 : i ≠ i - 1 := by omega
      simp [hne2]
  · by_cases h1 : i = j + 1
    · subst h1
      have hne2 : j + 1 ≠ j - 1 := by omega
      have hrad : (2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 3) = 4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1 := by
        push_cast
        ring
      simp [hne2, hrad]
    · by_cases h2 : j = i + 1
      · subst h2
        have hne1 : i ≠ i + 1 + 1 := by omega
        have hrad : (2 * ((i : ℝ) + 1) - 1) * (2 * ((i : ℝ) + 1) + 1) =
            4 * ((i : ℝ) + 1) ^ 2 - 1 := by ring
        simp [hne1, hrad]
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp [h0, h1]
        · have hne2 : i ≠ j - 1 := by omega
          simp [h0, h1, h2, hne2]

end ExplicitTridiagonal

/-! ### Four-term recurrence and initial conditions for $A_{ij}^\alpha$ (Section 7, L846–869) -/

section FourTermRecurrence

/-- Pointwise four-term product recurrence for scaled Legendre polynomials (Section 7, L855–858)
for `1 ≤ i` and `1 ≤ j`. -/
theorem scaledLegendre_mul_four_term_recurrence {T : ℝ} (hT : 0 < T) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (t : ℝ) :
    (((i : ℝ) + 1) / Real.sqrt ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3))) *
        (scaledLegendre T (i + 1) t * scaledLegendre T j t) +
      ((i : ℝ) / Real.sqrt ((2 * (i : ℝ) - 1) * (2 * (i : ℝ) + 1))) *
        (scaledLegendre T (i - 1) t * scaledLegendre T j t) =
      (((j : ℝ) + 1) / Real.sqrt ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 3))) *
        (scaledLegendre T i t * scaledLegendre T (j + 1) t) +
      ((j : ℝ) / Real.sqrt ((2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 1))) *
        (scaledLegendre T i t * scaledLegendre T (j - 1) t) := by
  have hri := scaledLegendre_three_term_div_sqrt_of_pos hT hi t
  have hrj := scaledLegendre_three_term_div_sqrt_of_pos hT hj t
  linear_combination scaledLegendre T j t * (-hri) + scaledLegendre T i t * hrj

/-- Boundary case `i = 0`, `1 ≤ j` of the pointwise four-term scaled Legendre recurrence
(Section 7, L855–858). -/
theorem scaledLegendre_mul_four_term_recurrence_zero_left {T : ℝ} (hT : 0 < T) {j : ℕ}
    (hj : 1 ≤ j) (t : ℝ) :
    (1 / Real.sqrt 3) * (scaledLegendre T 1 t * scaledLegendre T j t) =
      (((j : ℝ) + 1) / Real.sqrt ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 3))) *
        (scaledLegendre T 0 t * scaledLegendre T (j + 1) t) +
      ((j : ℝ) / Real.sqrt ((2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 1))) *
        (scaledLegendre T 0 t * scaledLegendre T (j - 1) t) := by
  have hr0 := scaledLegendre_three_term_recurrence_zero hT t
  have hrj := scaledLegendre_three_term_div_sqrt_of_pos hT hj t
  linear_combination scaledLegendre T j t * (-hr0) + scaledLegendre T 0 t * hrj

/-- Boundary case `1 ≤ i`, `j = 0` of the pointwise four-term scaled Legendre recurrence
(Section 7, L855–858). -/
theorem scaledLegendre_mul_four_term_recurrence_zero_right {T : ℝ} (hT : 0 < T) {i : ℕ}
    (hi : 1 ≤ i) (t : ℝ) :
    (((i : ℝ) + 1) / Real.sqrt ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3))) *
        (scaledLegendre T (i + 1) t * scaledLegendre T 0 t) +
      ((i : ℝ) / Real.sqrt ((2 * (i : ℝ) - 1) * (2 * (i : ℝ) + 1))) *
        (scaledLegendre T (i - 1) t * scaledLegendre T 0 t) =
      (1 / Real.sqrt 3) * (scaledLegendre T i t * scaledLegendre T 1 t) := by
  have h := scaledLegendre_mul_four_term_recurrence_zero_left hT hi t
  linear_combination -h

/-- Four-term recurrence relation for the multiplication operator spectral characteristic
$A_{ij}^\alpha$ (Section 7, L861–864): for $T > 0$, $\alpha > -1$, and $i, j \ge 1$,
$$\frac{i + 1}{\sqrt{(2i + 1)(2i + 3)}} A_{i + 1, j}^\alpha +
\frac{i}{\sqrt{(2i - 1)(2i + 1)}} A_{i - 1, j}^\alpha =
\frac{j + 1}{\sqrt{(2j + 1)(2j + 3)}} A_{i, j + 1}^\alpha +
\frac{j}{\sqrt{(2j - 1)(2j + 1)}} A_{i, j - 1}^\alpha.$$ -/
theorem mulPowerSpectralChar_four_term_recurrence {T α : ℝ} (hT : 0 < T) (hα : -1 < α)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (((i : ℝ) + 1) / Real.sqrt ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3))) *
        mulPowerSpectralChar T α (i + 1) j +
      ((i : ℝ) / Real.sqrt ((2 * (i : ℝ) - 1) * (2 * (i : ℝ) + 1))) *
        mulPowerSpectralChar T α (i - 1) j =
      (((j : ℝ) + 1) / Real.sqrt ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 3))) *
        mulPowerSpectralChar T α i (j + 1) +
      ((j : ℝ) / Real.sqrt ((2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 1))) *
        mulPowerSpectralChar T α i (j - 1) := by
  rw [mulPowerSpectralChar_def, mulPowerSpectralChar_def, mulPowerSpectralChar_def,
    mulPowerSpectralChar_def]
  have h1 := integrableOn_Ioo_scaledLegendre_mul_rpow_mul hT hα (i + 1) j
  have h2 := integrableOn_Ioo_scaledLegendre_mul_rpow_mul hT hα (i - 1) j
  have h3 := integrableOn_Ioo_scaledLegendre_mul_rpow_mul hT hα i (j + 1)
  have h4 := integrableOn_Ioo_scaledLegendre_mul_rpow_mul hT hα i (j - 1)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h1.const_mul _) (h2.const_mul _),
    ← integral_add (h3.const_mul _) (h4.const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  have hpt := scaledLegendre_mul_four_term_recurrence hT hi hj t
  linear_combination t ^ α * hpt

/-- Boundary case `i = 0`, `1 ≤ j` of the four-term recurrence for $A_{ij}^\alpha$
(Section 7, L861–864). -/
theorem mulPowerSpectralChar_four_term_recurrence_zero_left {T α : ℝ} (hT : 0 < T) (hα : -1 < α)
    {j : ℕ} (hj : 1 ≤ j) :
    (1 / Real.sqrt 3) * mulPowerSpectralChar T α 1 j =
      (((j : ℝ) + 1) / Real.sqrt ((2 * (j : ℝ) + 1) * (2 * (j : ℝ) + 3))) *
        mulPowerSpectralChar T α 0 (j + 1) +
      ((j : ℝ) / Real.sqrt ((2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 1))) *
        mulPowerSpectralChar T α 0 (j - 1) := by
  rw [mulPowerSpectralChar_def, mulPowerSpectralChar_def, mulPowerSpectralChar_def]
  have h3 := integrableOn_Ioo_scaledLegendre_mul_rpow_mul hT hα 0 (j + 1)
  have h4 := integrableOn_Ioo_scaledLegendre_mul_rpow_mul hT hα 0 (j - 1)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h3.const_mul _) (h4.const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  have hpt := scaledLegendre_mul_four_term_recurrence_zero_left hT hj t
  linear_combination t ^ α * hpt

/-- Boundary case `1 ≤ i`, `j = 0` of the four-term recurrence for $A_{ij}^\alpha$
(Section 7, L861–864). -/
theorem mulPowerSpectralChar_four_term_recurrence_zero_right {T α : ℝ} (hT : 0 < T) (hα : -1 < α)
    {i : ℕ} (hi : 1 ≤ i) :
    (((i : ℝ) + 1) / Real.sqrt ((2 * (i : ℝ) + 1) * (2 * (i : ℝ) + 3))) *
        mulPowerSpectralChar T α (i + 1) 0 +
      ((i : ℝ) / Real.sqrt ((2 * (i : ℝ) - 1) * (2 * (i : ℝ) + 1))) *
        mulPowerSpectralChar T α (i - 1) 0 =
      (1 / Real.sqrt 3) * mulPowerSpectralChar T α i 1 := by
  rw [mulPowerSpectralChar_symm T α (i + 1) 0, mulPowerSpectralChar_symm T α (i - 1) 0,
    mulPowerSpectralChar_symm T α i 1]
  exact (mulPowerSpectralChar_four_term_recurrence_zero_left hT hα hi).symm

/-- Column-$0$ initial condition for the four-term recurrence (Section 7, L867):
$A_{i, 0}^\alpha = \frac{1}{\sqrt{T}} F_i^\alpha$. -/
theorem mulPowerSpectralChar_col_zero (T α : ℝ) (i : ℕ) :
    mulPowerSpectralChar T α i 0 = (1 / Real.sqrt T) * powerSpectralChar T α i := by
  rw [mulPowerSpectralChar_def, powerSpectralChar_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [scaledLegendre_zero]
  ring

/-- Row-$0$ initial condition for the four-term recurrence (Section 7, L867):
$A_{0, j}^\alpha = \frac{1}{\sqrt{T}} F_j^\alpha$. -/
theorem mulPowerSpectralChar_row_zero (T α : ℝ) (j : ℕ) :
    mulPowerSpectralChar T α 0 j = (1 / Real.sqrt T) * powerSpectralChar T α j := by
  rw [mulPowerSpectralChar_symm, mulPowerSpectralChar_col_zero]

end FourTermRecurrence

end Papers.arxiv_2412_12207
