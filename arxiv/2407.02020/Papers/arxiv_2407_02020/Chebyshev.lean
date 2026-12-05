module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demyan Yarmoshik, Alexander Rogozin,
   Nikita Kiselev, Daniil Dorin, Alexander Gasnikov, Dmitry Kovalev,
   "Decentralized Optimization with Coupled Constraints", arXiv:2407.02020,
   https://arxiv.org/abs/2407.02020. Original paper copyright (c) 2024-2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/
public import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
public import PaperLib.NumericalAnalysis.LinearAlgebra.ChebyshevSmoother

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
/-!
# Chebyshev Spectral Acceleration and Two-Term Chebyshev Iteration

Formalizes the Chebyshev polynomial acceleration and two-term Chebyshev iteration of Yarmoshik,
Rogozin, Kiselev, Dorin, Gasnikov, and Kovalev, *Decentralized Optimization with Coupled
Constraints* (`arXiv:2407.02020`, Section 4.2 and Appendix B.3).

## Main declarations
* `chebyshevFilterPoly`, `chebyshevFilterPoly_of_lt`,
  `chebyshev_T_eval_eq_radical`, `chebyshevFilterPoly_eval_zero`,
  `natDegree_chebyshevFilterPoly_eq`, `natDegree_chebyshevFilterPoly_le`,
  `sq_add_one_div_sq_sub_one_le_ratio`,
  `exp_two_le_pow_add_one_div_sub_one`, `chebyshev_T_eval_sq_ratio_eq`,
  `fifteen_div_four_lt_chebyshev_T_eval_sq_ratio`,
  `fifteen_div_four_lt_chebyshev_T_eval_ratio`,
  `eval_chebyshevFilterPoly_mem_Icc`,
  `eleven_div_fifteen_le_sInf_chebyshevFilterPoly`,
  `sSup_chebyshevFilterPoly_le_nineteen_div_fifteen`.
* `clmPolyApply`, `posSemidefSqrt`,
  `posSemidefSqrt_comp_self`, `ker_posSemidefSqrt`,
  `range_posSemidefSqrt`, `opNorm_sq_posSemidefSqrt`,
  `smallestNonzeroSingularValue_sq_posSemidefSqrt`,
  `affine_constraint_equiv_chain`, `chebyshevFilterPoly_gram_bounds`,
  `posSemidefSqrt_chebyshevFilterPoly_gram_bounds`.
* `chebyshevDelta`, `chebyshevBeta`, `chebyshevIterOp`,
  `chebyshevIter`, `chebyshevDelta_lt_zero`,
  `clmPolyApply_chebyshevFilterPoly_eq_sub_chebyshevIterOp`,
  `clmPolyApply_chebyshevFilterPoly_eq_sub_chebyshevIter`,
  `exists_chebyshev_fin_two_witness`.

## Source correspondence
* Section 4.2: `affine_constraint_equiv_chain`,
  `apply_eq_iff_posSemidefSqrt_clmPolyApply_sub_eq_zero`,
  `apply_eq_iff_posSemidefSqrt_chebyshevFilterPoly_sub_eq_zero`.
* `\label{lem:poly}`: `chebyshevFilterPoly`, `chebyshevFilterPoly_of_lt`,
  `chebyshev_T_eval_eq_radical`, `chebyshevFilterPoly_eval_zero`,
  `natDegree_chebyshevFilterPoly_eq`, `eval_chebyshevFilterPoly_mem_Icc`,
  `eleven_div_fifteen_le_sInf_chebyshevFilterPoly`,
  `sSup_chebyshevFilterPoly_le_nineteen_div_fifteen`,
  `chebyshevFilterPoly_gram_bounds`,
  `posSemidefSqrt_chebyshevFilterPoly_gram_bounds`.
* `\label{alg:cheb}`: `chebyshevDelta`, `chebyshevBeta`,
  `chebyshevIterOp`, `chebyshevIter`.
* `\label{lem:cheb_iter}`: `chebyshevDelta_lt_zero`,
  `clmPolyApply_chebyshevFilterPoly_eq_sub_chebyshevIterOp`,
  `clmPolyApply_chebyshevFilterPoly_eq_sub_chebyshevIter`.

## Formalization Notes
* In `\label{lem:poly}`, for $L_{\mathbf{M}} = \mu_{\mathbf{M}} > 0$, $(L_{\mathbf{M}} +
  \mu_{\mathbf{M}} - 2 t) / (L_{\mathbf{M}} - \mu_{\mathbf{M}})$ has a removable $0 / 0$
  singularity; `chebyshevFilterPoly` assigns its $\ell = 1$ limit $t / \mu_{\mathbf{M}}$, matching
  `\label{alg:cheb}`. The radical formula for $T_\ell(t)$ holds over $\mathbb{R}$ for $t \ge 1$
  (`chebyshev_T_eval_eq_radical`), whereas evaluation on $[-1, 1]$ uses the algebraic polynomial
  $T_\ell$ of degree $\ell$ (written as degree $n$ in the source).
* In Section 4.2, forming $\sqrt{\mathcal{P}_{\mathbf{M}}(\mathbf{M}^\top \mathbf{M})}$ over
  $\mathbb{R}$ requires $\mathcal{P}_{\mathbf{M}}(\lambda) > 0$ on all positive eigenvalues
  $\lambda$ of $\mathbf{M}^\top \mathbf{M}$, which holds for `chebyshevFilterPoly` ($\ge 11 / 15$).
-/
@[expose] public section
open Module InnerProductSpace Polynomial
open scoped InnerProductSpace

namespace Papers.arxiv_2407_02020

section ChebyshevFilterPoly

/-- Chebyshev filter polynomial compressing $[\mu, L]$ into $[11 / 15, 19 / 15]$. -/
noncomputable def chebyshevFilterPoly (μ L : ℝ) : Polynomial ℝ :=
  if L = μ then Polynomial.C (1 / μ) * Polynomial.X
  else 1 - Polynomial.chebyshevResidualPoly ⌈Real.sqrt (L / μ)⌉₊ μ L
theorem chebyshevFilterPoly_def (μ L : ℝ) :
    chebyshevFilterPoly μ L = if L = μ then Polynomial.C (1 / μ) * Polynomial.X
      else 1 - Polynomial.chebyshevResidualPoly ⌈Real.sqrt (L / μ)⌉₊ μ L := rfl
@[simp, grind =] theorem chebyshevFilterPoly_self (μ : ℝ) :
    chebyshevFilterPoly μ μ = Polynomial.C (1 / μ) * Polynomial.X := by
  simp [chebyshevFilterPoly_def]
theorem chebyshevFilterPoly_of_ne {μ L : ℝ} (h : L ≠ μ) :
    chebyshevFilterPoly μ L = 1 - Polynomial.chebyshevResidualPoly ⌈Real.sqrt (L / μ)⌉₊ μ L := by
  rw [chebyshevFilterPoly_def, ite_eq_right h]
/-- Pointwise evaluation formula for `chebyshevFilterPoly` when $\mu < L$. -/
theorem chebyshevFilterPoly_of_lt {μ L : ℝ} (h : μ < L) (t : ℝ) :
    (chebyshevFilterPoly μ L).eval t =
      1 - (Polynomial.Chebyshev.T ℝ ⌈Real.sqrt (L / μ)⌉₊).eval ((L + μ - 2 * t) / (L - μ)) /
        (Polynomial.Chebyshev.T ℝ ⌈Real.sqrt (L / μ)⌉₊).eval ((L + μ) / (L - μ)) := by
  rw [chebyshevFilterPoly_of_ne h.ne', eval_sub, eval_one,
    Polynomial.chebyshevResidualPoly_eval _ h.ne t, inv_mul_eq_div]
/-- Radical formula $T_\ell(t) = ((t + \sqrt{t^2 - 1})^\ell + (t - \sqrt{t^2 - 1})^\ell) / 2$
for $t \ge 1$. -/
theorem chebyshev_T_eval_eq_radical (ℓ : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    (Polynomial.Chebyshev.T ℝ ℓ).eval t =
      ((t + Real.sqrt (t ^ 2 - 1)) ^ ℓ + (t - Real.sqrt (t ^ 2 - 1)) ^ ℓ) / 2 := by
  conv_lhs => rw [← Real.cosh_arcosh ht]
  rw [Polynomial.Chebyshev.T_real_cosh, Int.cast_natCast, Real.cosh_eq, Real.exp_neg,
    Real.exp_nat_mul, ← inv_pow, Real.exp_arcosh ht, Real.add_sqrt_self_sq_sub_one_inv ht]
/-- For $0 < \mu < L$, $\ell = \lceil \sqrt{L / \mu} \rceil$ satisfies $2 \le \ell$. -/
theorem two_le_ceil_sqrt_div {μ L : ℝ} (hμ : 0 < μ) (hL : μ < L) : 2 ≤ ⌈Real.sqrt (L / μ)⌉₊ := by
  have hsqrt : 1 < Real.sqrt (L / μ) := by
    simpa using Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hμ).mpr hL)
  exact_mod_cast hsqrt.trans_le (Nat.le_ceil _)
/-- The Chebyshev filter polynomial vanishes at $0$ whenever $0 < \mu \le L$. -/
@[simp, grind =] theorem chebyshevFilterPoly_eval_zero {μ L : ℝ} (hμ : 0 < μ) (hL : μ ≤ L) :
    (chebyshevFilterPoly μ L).eval 0 = 0 := by
  rcases hL.eq_or_lt with rfl | hlt
  · simp
  · rw [chebyshevFilterPoly_of_ne hlt.ne', eval_sub, eval_one,
      Polynomial.chebyshevResidualPoly_eval_zero
        (le_trans (by decide) (two_le_ceil_sqrt_div hμ hlt)) hμ hlt, sub_self]
/-- Exact natural degree of `chebyshevFilterPoly μ L` for $0 < \mu < L$. -/
theorem natDegree_chebyshevFilterPoly_of_lt {μ L : ℝ} (hμ : 0 < μ) (hL : μ < L) :
    (chebyshevFilterPoly μ L).natDegree = ⌈Real.sqrt (L / μ)⌉₊ := by
  have h2 := two_le_ceil_sqrt_div hμ hL
  have hdeg := Polynomial.natDegree_chebyshevResidualPoly (le_trans (by decide) h2) hμ hL
  rw [chebyshevFilterPoly_of_ne hL.ne', sub_eq_add_neg,
    Polynomial.natDegree_add_eq_right_of_natDegree_lt, Polynomial.natDegree_neg, hdeg]
  rw [Polynomial.natDegree_neg, hdeg, Polynomial.natDegree_one]; omega
/-- Exact natural degree $\deg(\mathcal{P}_{\mu, L}) = \lceil \sqrt{L / \mu} \rceil$ for
$0 < \mu \le L$. -/
theorem natDegree_chebyshevFilterPoly_eq {μ L : ℝ} (hμ : 0 < μ) (hL : μ ≤ L) :
    (chebyshevFilterPoly μ L).natDegree = ⌈Real.sqrt (L / μ)⌉₊ := by
  rcases hL.eq_or_lt with rfl | hlt
  · rw [chebyshevFilterPoly_self, div_self hμ.ne', Real.sqrt_one, Nat.ceil_one]
    exact Polynomial.natDegree_C_mul_X _ (one_div_ne_zero hμ.ne')
  · exact natDegree_chebyshevFilterPoly_of_lt hμ hlt
/-- Degree upper bound $\deg(\mathcal{P}_{\mu, L}) \le \lceil \sqrt{L / \mu} \rceil$. -/
theorem natDegree_chebyshevFilterPoly_le {μ L : ℝ} (hμ : 0 < μ) (hL : μ ≤ L) :
    (chebyshevFilterPoly μ L).natDegree ≤ ⌈Real.sqrt (L / μ)⌉₊ :=
  (natDegree_chebyshevFilterPoly_eq hμ hL).le
private lemma mono_chebyshev_T_eval_Ici (ℓ : ℕ) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (Polynomial.Chebyshev.T ℝ ℓ).eval x ≤ (Polynomial.Chebyshev.T ℝ ℓ).eval y := by
  have hy := hx.trans hxy; have ha := mul_nonneg (Nat.cast_nonneg ℓ) (Real.arcosh_nonneg hx)
  have hmul := mul_le_mul_of_nonneg_left
    ((Real.arcosh_le_arcosh (zero_lt_one.trans_le hx) (zero_lt_one.trans_le hy)).mpr hxy)
    (Nat.cast_nonneg ℓ)
  conv_lhs => rw [← Real.cosh_arcosh hx]
  conv_rhs => rw [← Real.cosh_arcosh hy]
  rw [Polynomial.Chebyshev.T_real_cosh, Polynomial.Chebyshev.T_real_cosh, Int.cast_natCast]
  exact Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg ha, abs_of_nonneg (ha.trans hmul)])
/-- Spectral ratio lower bound $(\ell^2 + 1) / (\ell^2 - 1) \le (L + \mu) / (L - \mu)$ for
$0 < \mu < L$ and $\ell = \lceil \sqrt{L / \mu} \rceil$. -/
theorem sq_add_one_div_sq_sub_one_le_ratio {μ L : ℝ} (hμ : 0 < μ) (hL : μ < L) :
    let ℓ := ⌈Real.sqrt (L / μ)⌉₊
    ((ℓ : ℝ) ^ 2 + 1) / ((ℓ : ℝ) ^ 2 - 1) ≤ (L + μ) / (L - μ) := by
  dsimp only; set ℓ := ⌈Real.sqrt (L / μ)⌉₊
  have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast two_le_ceil_sqrt_div hμ hL
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil (Real.sqrt (L / μ))) 2
  rw [Real.sq_sqrt (div_nonneg (hμ.trans hL).le hμ.le), div_le_iff₀ hμ] at hsq
  rw [div_le_div_iff₀ (by nlinarith) (sub_pos.mpr hL)]; nlinarith
/-- Exponential lower bound $((\ell + 1) / (\ell - 1))^\ell \ge e^2$ for all $\ell \ge 2$. -/
theorem exp_two_le_pow_add_one_div_sub_one {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Real.exp 2 ≤ (((ℓ : ℝ) + 1) / ((ℓ : ℝ) - 1)) ^ ℓ := by
  have hℓ_cast : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  set u : ℝ := 1 / (ℓ : ℝ); have hu1 : u < 1 := (div_lt_one hℓ_pos).mpr (by linarith)
  have hlog := Real.sum_range_le_log_div (by positivity : 0 ≤ u) hu1 1
  simp only [Finset.sum_range_one, mul_zero, zero_add, pow_one, Nat.cast_zero, div_one] at hlog
  have hexp_u : Real.exp (2 * u) ≤ (1 + u) / (1 - u) := by
    rw [← Real.exp_log (div_pos (by positivity : 0 < 1 + u) (sub_pos.mpr hu1))]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [← (show (1 + u) / (1 - u) = ((ℓ : ℝ) + 1) / ((ℓ : ℝ) - 1) by
    simp only [u]; field_simp [hℓ_pos.ne', (sub_pos.mpr hu1).ne', (by linarith : (ℓ : ℝ) - 1 ≠ 0)])]
  have hpow := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_u ℓ
  rwa [← Real.exp_nat_mul, show (ℓ : ℝ) * (2 * u) = 2 by simp only [u]; field_simp [hℓ_pos.ne']]
    at hpow
/-- Exact evaluation $T_\ell((\ell^2 + 1) / (\ell^2 - 1))$ for $\ell \ge 2$. -/
theorem chebyshev_T_eval_sq_ratio_eq {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (Polynomial.Chebyshev.T ℝ ℓ).eval (((ℓ : ℝ) ^ 2 + 1) / ((ℓ : ℝ) ^ 2 - 1)) =
      ((((ℓ : ℝ) + 1) / ((ℓ : ℝ) - 1)) ^ ℓ + (((ℓ : ℝ) - 1) / ((ℓ : ℝ) + 1)) ^ ℓ) / 2 := by
  have hℓ_cast : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hsub : 0 < (ℓ : ℝ) ^ 2 - 1 := by nlinarith
  set t : ℝ := ((ℓ : ℝ) ^ 2 + 1) / ((ℓ : ℝ) ^ 2 - 1)
  rw [chebyshev_T_eval_eq_radical ℓ ((le_div_iff₀ hsub).mpr (by linarith))]
  have hsqrt : Real.sqrt (t ^ 2 - 1) = 2 * (ℓ : ℝ) / ((ℓ : ℝ) ^ 2 - 1) := by
    rw [show t ^ 2 - 1 = (2 * (ℓ : ℝ) / ((ℓ : ℝ) ^ 2 - 1)) ^ 2 by
      simp only [t]; field_simp [hsub.ne']; ring, Real.sqrt_sq (by positivity)]
  rw [show t + Real.sqrt (t ^ 2 - 1) = ((ℓ : ℝ) + 1) / ((ℓ : ℝ) - 1) by
      rw [hsqrt]; simp only [t]; field_simp [hsub.ne', (by linarith : (ℓ : ℝ) - 1 ≠ 0)]; ring,
    show t - Real.sqrt (t ^ 2 - 1) = ((ℓ : ℝ) - 1) / ((ℓ : ℝ) + 1) by
      rw [hsqrt]; simp only [t]; field_simp [hsub.ne', (by linarith : (ℓ : ℝ) + 1 ≠ 0)]; ring]
private lemma half_add_inv_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (a + a⁻¹) / 2 ≤ (b + b⁻¹) / 2 := by
  have ha_pos := zero_lt_one.trans_le ha; have hb_pos := ha_pos.trans_le hab
  have hdiff : (b + b⁻¹) / 2 - (a + a⁻¹) / 2 = (b - a) * (a * b - 1) / (2 * a * b) := by
    field_simp [ha_pos.ne', hb_pos.ne']; ring
  linarith [div_nonneg (mul_nonneg (sub_nonneg.mpr hab) (by nlinarith : 0 ≤ a * b - 1))
    (by positivity : 0 ≤ 2 * a * b)]
/-- Sharp lower bound $T_\ell((\ell^2 + 1) / (\ell^2 - 1)) > 15 / 4$ for all $\ell \ge 2$. -/
theorem fifteen_div_four_lt_chebyshev_T_eval_sq_ratio {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (15 : ℝ) / 4 < (Polynomial.Chebyshev.T ℝ ℓ).eval (((ℓ : ℝ) ^ 2 + 1) / ((ℓ : ℝ) ^ 2 - 1)) := by
  rw [chebyshev_T_eval_sq_ratio_eq hℓ]; set v : ℝ := (((ℓ : ℝ) + 1) / ((ℓ : ℝ) - 1)) ^ ℓ
  rw [show (((ℓ : ℝ) - 1) / ((ℓ : ℝ) + 1)) ^ ℓ = v⁻¹ by simp only [v, ← inv_pow, inv_div]]
  have hexp2 : (7.38 : ℝ) ≤ Real.exp 2 := by
    have hsq := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2.718 : ℝ) < Real.exp 1)
      (by norm_num) two_ne_zero
    have h2 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [sq, ← Real.exp_add]; norm_num
    linarith [show (7.38 : ℝ) < (2.718 : ℝ) ^ 2 by norm_num]
  linarith [half_add_inv_mono (by norm_num) hexp2,
    half_add_inv_mono (by linarith) (exp_two_le_pow_add_one_div_sub_one hℓ),
    show (15 : ℝ) / 4 < ((7.38 : ℝ) + (7.38 : ℝ)⁻¹) / 2 by norm_num]
/-- Normalization lower bound $T_\ell((L + \mu) / (L - \mu)) > 15 / 4$ for $0 < \mu < L$. -/
theorem fifteen_div_four_lt_chebyshev_T_eval_ratio {μ L : ℝ} (hμ : 0 < μ) (hL : μ < L) :
    (15 : ℝ) / 4 <
      (Polynomial.Chebyshev.T ℝ ⌈Real.sqrt (L / μ)⌉₊).eval ((L + μ) / (L - μ)) := by
  have hℓ := two_le_ceil_sqrt_div hμ hL
  have hℓ_cast : (2 : ℝ) ≤ (⌈Real.sqrt (L / μ)⌉₊ : ℝ) := by exact_mod_cast hℓ
  exact (fifteen_div_four_lt_chebyshev_T_eval_sq_ratio hℓ).trans_le
    (mono_chebyshev_T_eval_Ici _ ((le_div_iff₀ (by nlinarith)).mpr (by linarith))
      (sq_add_one_div_sq_sub_one_le_ratio hμ hL))
/-- Uniform spectral compression $11 / 15 \le \mathcal{P}_{\mu, L}(t) \le 19 / 15$ on $[\mu, L]$. -/
theorem eval_chebyshevFilterPoly_mem_Icc {μ L t : ℝ} (hμ : 0 < μ) (hL : μ ≤ L)
    (ht : t ∈ Set.Icc μ L) :
    (11 : ℝ) / 15 ≤ (chebyshevFilterPoly μ L).eval t ∧
      (chebyshevFilterPoly μ L).eval t ≤ (19 : ℝ) / 15 := by
  rcases hL.eq_or_lt with rfl | hlt
  · obtain rfl : t = μ := le_antisymm ht.2 ht.1
    rw [chebyshevFilterPoly_self, eval_mul, eval_C, eval_X, one_div_mul_cancel hμ.ne']; norm_num
  · have hℓ1 : 1 ≤ ⌈Real.sqrt (L / μ)⌉₊ := le_trans (by decide) (two_le_ceil_sqrt_div hμ hlt)
    have hinv_le : ((Polynomial.Chebyshev.T ℝ ⌈Real.sqrt (L / μ)⌉₊).eval
        ((L + μ) / (L - μ)))⁻¹ ≤ 4 / 15 := by
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 15 / 4)
        (fifteen_div_four_lt_chebyshev_T_eval_ratio hμ hlt).le
    have hbounds := abs_le.mp
      ((Polynomial.abs_eval_chebyshevResidualPoly_le hℓ1 hμ hlt ht).trans hinv_le)
    rw [chebyshevFilterPoly_of_ne hlt.ne', eval_sub, eval_one]; constructor <;> linarith
/-- Infimum lower bound $\inf_{t \in [\mu, L]} \mathcal{P}_{\mu, L}(t) \ge 11 / 15$. -/
theorem eleven_div_fifteen_le_sInf_chebyshevFilterPoly {μ L : ℝ} (hμ : 0 < μ) (hL : μ ≤ L) :
    (11 : ℝ) / 15 ≤ sInf ((chebyshevFilterPoly μ L).eval '' Set.Icc μ L) :=
  le_csInf ((Set.nonempty_Icc.mpr hL).image _) <| by
    rintro _ ⟨t, ht, rfl⟩; exact (eval_chebyshevFilterPoly_mem_Icc hμ hL ht).1
/-- Supremum upper bound $\sup_{t \in [\mu, L]} \mathcal{P}_{\mu, L}(t) \le 19 / 15$. -/
theorem sSup_chebyshevFilterPoly_le_nineteen_div_fifteen {μ L : ℝ} (hμ : 0 < μ) (hL : μ ≤ L) :
    sSup ((chebyshevFilterPoly μ L).eval '' Set.Icc μ L) ≤ (19 : ℝ) / 15 :=
  csSup_le ((Set.nonempty_Icc.mpr hL).image _) <| by
    rintro _ ⟨t, ht, rfl⟩; exact (eval_chebyshevFilterPoly_mem_Icc hμ hL ht).2
private lemma sInf_chebyshevFilterPoly_le_eval {μ L t : ℝ} (hμ : 0 < μ) (hL : μ ≤ L)
    (ht : t ∈ Set.Icc μ L) :
    sInf ((chebyshevFilterPoly μ L).eval '' Set.Icc μ L) ≤ (chebyshevFilterPoly μ L).eval t :=
  csInf_le ⟨11 / 15, by rintro _ ⟨s, hs, rfl⟩; exact (eval_chebyshevFilterPoly_mem_Icc hμ hL hs).1⟩
    (Set.mem_image_of_mem _ ht)
private lemma eval_le_sSup_chebyshevFilterPoly {μ L t : ℝ} (hμ : 0 < μ) (hL : μ ≤ L)
    (ht : t ∈ Set.Icc μ L) :
    (chebyshevFilterPoly μ L).eval t ≤ sSup ((chebyshevFilterPoly μ L).eval '' Set.Icc μ L) :=
  le_csSup ⟨19 / 15, by rintro _ ⟨s, hs, rfl⟩; exact (eval_chebyshevFilterPoly_mem_Icc hμ hL hs).2⟩
    (Set.mem_image_of_mem _ ht)
end ChebyshevFilterPoly
section OperatorPolyCalculus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Polynomial functional calculus $P(T)$ for $T : E \to_L E$ on a real inner product space. -/
noncomputable def clmPolyApply (P : Polynomial ℝ) (T : E →L[ℝ] E) : E →L[ℝ] E :=
  Polynomial.aeval T P
theorem clmPolyApply_def (P : Polynomial ℝ) (T : E →L[ℝ] E) :
    clmPolyApply P T = Polynomial.aeval T P := rfl
@[simp, grind =] theorem clmPolyApply_zero (T : E →L[ℝ] E) : clmPolyApply 0 T = 0 := by
  simp [clmPolyApply_def]
@[simp, grind =] theorem clmPolyApply_one (T : E →L[ℝ] E) : clmPolyApply 1 T = 1 := by
  simp [clmPolyApply_def]
@[simp, grind =] theorem clmPolyApply_C (c : ℝ) (T : E →L[ℝ] E) :
    clmPolyApply (Polynomial.C c) T = c • (1 : E →L[ℝ] E) := by
  simp [clmPolyApply_def, Algebra.algebraMap_eq_smul_one]
@[simp, grind =] theorem clmPolyApply_X (T : E →L[ℝ] E) : clmPolyApply Polynomial.X T = T := by
  simp [clmPolyApply_def]
@[simp] theorem clmPolyApply_add (P Q : Polynomial ℝ) (T : E →L[ℝ] E) :
    clmPolyApply (P + Q) T = clmPolyApply P T + clmPolyApply Q T := by simp [clmPolyApply_def]
@[simp] theorem clmPolyApply_sub (P Q : Polynomial ℝ) (T : E →L[ℝ] E) :
    clmPolyApply (P - Q) T = clmPolyApply P T - clmPolyApply Q T := by simp [clmPolyApply_def]
@[simp] theorem clmPolyApply_mul (P Q : Polynomial ℝ) (T : E →L[ℝ] E) :
    clmPolyApply (P * Q) T = (clmPolyApply P T).comp (clmPolyApply Q T) := by
  rw [clmPolyApply_def, clmPolyApply_def, clmPolyApply_def, map_mul]; rfl
@[simp] theorem clmPolyApply_smul (c : ℝ) (P : Polynomial ℝ) (T : E →L[ℝ] E) :
    clmPolyApply (c • P) T = c • clmPolyApply P T := by simp [clmPolyApply_def]
/-- Action of `clmPolyApply P T` on an eigenvector $T x = \lambda x$. -/
theorem clmPolyApply_apply_of_eq_smul (P : Polynomial ℝ) {T : E →L[ℝ] E} {x : E} {lam : ℝ}
    (hx : T x = lam • x) : clmPolyApply P T x = P.eval lam • x := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => rw [clmPolyApply_add, add_apply, ihp, ihq, eval_add, add_smul]
  | monomial n c =>
    have hpow : ∀ k : ℕ, (T ^ k) x = (lam ^ k) • x := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hx, smul_smul, ← pow_succ]
    rw [clmPolyApply_def, aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_apply, hpow n, smul_smul, eval_monomial]
/-- Any real polynomial of a symmetric continuous linear operator is symmetric. -/
theorem isSymmetric_clmPolyApply {T : E →L[ℝ] E} (hT : T.toLinearMap.IsSymmetric)
    (P : Polynomial ℝ) : (clmPolyApply P T).toLinearMap.IsSymmetric := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => rw [clmPolyApply_add]; exact ihp.add ihq
  | monomial n c =>
    have hpow : ∀ k : ℕ, ((T ^ k : E →L[ℝ] E).toLinearMap).IsSymmetric := fun k ↦ by
      induction k with
      | zero => intro u v; simp
      | succ k ih =>
        intro u v; rw [pow_succ']
        have hcomm := congrArg (fun S : E →L[ℝ] E ↦ S v) ((Commute.refl T).pow_right k).eq
        exact (hT ((T ^ k) u) v).trans ((ih u (T v)).trans (congrArg (⟪u, ·⟫_ℝ) hcomm.symm))
    intro u v
    rw [clmPolyApply_def, aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    change ⟪c • (T ^ n) u, v⟫_ℝ = ⟪u, c • (T ^ n) v⟫_ℝ
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    exact congrArg (c * ·) (hpow n u v)
end OperatorPolyCalculus
section HilbertGram
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
/-- Operator-norm C*-identity $\|\mathbf{M}^\top \mathbf{M}\| = \|\mathbf{M}\|^2$. -/
theorem opNorm_adjoint_comp_self (M : E →L[ℝ] F) : ‖M.adjoint.comp M‖ = ‖M‖ ^ 2 := by
  refine le_antisymm
    (by simpa [ContinuousLinearMap.adjoint.norm_map, sq] using M.adjoint.opNorm_comp_le M) ?_
  have hM_le : ‖M‖ ≤ Real.sqrt ‖M.adjoint.comp M‖ := M.opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| calc
      ‖M x‖ ^ 2 = ⟪x, (M.adjoint.comp M) x⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.adjoint_inner_right]
      _ ≤ ‖x‖ * (‖M.adjoint.comp M‖ * ‖x‖) :=
        (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((M.adjoint.comp M).le_opNorm x) (norm_nonneg x))
      _ = (Real.sqrt ‖M.adjoint.comp M‖ * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]; ring
  simpa [Real.sq_sqrt (norm_nonneg _)] using pow_le_pow_left₀ (norm_nonneg M) hM_le 2
/-- Normal-equation kernel identity $(\mathbf{M}^\top \mathbf{M}) w = 0 \iff \mathbf{M} w = 0$. -/
theorem adjoint_comp_self_apply_eq_zero_iff (M : E →L[ℝ] F) (w : E) :
    (M.adjoint.comp M) w = 0 ↔ M w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [ContinuousLinearMap.comp_apply, h, map_zero]⟩
  have hnorm : ‖M w‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.comp_apply, h, inner_zero_right]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
end HilbertGram
section FiniteDimGramSV
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
private lemma toLinearMap_adjoint_comp_self (M : E →L[ℝ] F) :
    (M.adjoint.comp M).toLinearMap = LinearMap.adjoint M.toLinearMap ∘ₗ M.toLinearMap := by
  ext x; refine ext_inner_right ℝ fun y ↦ ?_
  simpa [LinearMap.adjoint_inner_left] using (ContinuousLinearMap.adjoint_inner_left M y (M x))
/-- Smallest nonzero singular value identity
$\sigma_{\min^+}(\mathbf{M}^\top \mathbf{M}) = \sigma_{\min^+}(\mathbf{M})^2$. -/
theorem smallestNonzeroSingularValue_adjoint_comp_self (M : E →L[ℝ] F) :
    (M.adjoint.comp M).smallestNonzeroSingularValue = M.smallestNonzeroSingularValue ^ 2 := by
  set T := M.toLinearMap; set G := (M.adjoint.comp M).toLinearMap
  have hG : G = T.adjoint ∘ₗ T := toLinearMap_adjoint_comp_self M
  have hrank : Module.finrank ℝ (LinearMap.range G) = Module.finrank ℝ (LinearMap.range T) := by
    rw [hG, LinearMap.range_adjoint_comp_self, LinearMap.finrank_range_adjoint]
  rw [ContinuousLinearMap.smallestNonzeroSingularValue_def,
    ContinuousLinearMap.smallestNonzeroSingularValue_def, hrank]
  split_ifs with hr
  · simp
  · have hle := T.finrank_range_le
    let k : Fin (Module.finrank ℝ E) := ⟨Module.finrank ℝ (LinearMap.range T) - 1, by omega⟩
    have hk : (k : ℕ) = Module.finrank ℝ (LinearMap.range T) - 1 := rfl; rw [← hk]
    have hG_symm : G.IsSymmetric := hG ▸ T.isSymmetric_adjoint_comp_self
    have heig : ∀ i : Fin (Module.finrank ℝ E), (G.adjoint ∘ₗ G) (T.rightSingularBasis i) =
        ((T.singularValues i ^ 2) ^ 2 : ℝ) • T.rightSingularBasis i := fun i ↦ by
      rw [hG_symm.adjoint_eq, LinearMap.comp_apply, hG, T.adjoint_comp_self_rightSingularBasis i,
        map_smul, T.adjoint_comp_self_rightSingularBasis i, smul_smul]; simp [sq]
    have hanti : Antitone fun i : Fin (Module.finrank ℝ E) ↦ (T.singularValues i ^ 2) ^ 2 :=
      fun _ _ hij ↦ pow_le_pow_left₀ (sq_nonneg _) (T.sq_singularValues_antitone hij) 2
    exact (sq_eq_sq₀ (G.singularValues_nonneg k) (sq_nonneg _)).mp
      (G.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis T.rightSingularBasis hanti heig k)
end FiniteDimGramSV
section PosSemidefSqrt
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
/-- Spectral square root $\sqrt{T}$ of symmetric $T : E \to_L E$ (`0` otherwise). -/
noncomputable def posSemidefSqrt (T : E →L[ℝ] E) : E →L[ℝ] E :=
  @dite _ T.toLinearMap.IsSymmetric (Classical.propDecidable _)
    (fun hT ↦ (hT.cfc Real.sqrt).toContinuousLinearMap) (fun _ ↦ 0)
theorem posSemidefSqrt_def (T : E →L[ℝ] E) :
    posSemidefSqrt T = @dite _ T.toLinearMap.IsSymmetric (Classical.propDecidable _)
      (fun hT ↦ (hT.cfc Real.sqrt).toContinuousLinearMap) (fun _ ↦ 0) := rfl
theorem posSemidefSqrt_of_isSymmetric {T : E →L[ℝ] E} (hT : T.toLinearMap.IsSymmetric) :
    posSemidefSqrt T = (hT.cfc Real.sqrt).toContinuousLinearMap := by simp [posSemidefSqrt_def, hT]
theorem posSemidefSqrt_of_not_isSymmetric {T : E →L[ℝ] E} (hT : ¬ T.toLinearMap.IsSymmetric) :
    posSemidefSqrt T = 0 := by simp [posSemidefSqrt_def, hT]
@[simp, grind =] theorem posSemidefSqrt_zero : posSemidefSqrt (0 : E →L[ℝ] E) = 0 := by
  have h0 : (0 : E →L[ℝ] E).toLinearMap.IsSymmetric := fun _ _ ↦ by simp
  rw [posSemidefSqrt_of_isSymmetric h0]; ext x
  have h := h0.cfc_apply_of_apply_eq_smul Real.sqrt
    (show (0 : E →L[ℝ] E).toLinearMap x = (0 : ℝ) • x by simp)
  simpa [show (Zero.zero : ℝ) = 0 from rfl] using h
/-- Action of `posSemidefSqrt T` on `hT.eigenvectorBasis`. -/
@[simp] theorem posSemidefSqrt_apply_eigenvectorBasis {T : E →L[ℝ] E}
    (hT : T.toLinearMap.IsSymmetric) {n : ℕ} (hn : Module.finrank ℝ E = n) (i : Fin n) :
    posSemidefSqrt T (hT.eigenvectorBasis hn i) =
      Real.sqrt (hT.eigenvalues hn i) • hT.eigenvectorBasis hn i := by
  rw [posSemidefSqrt_of_isSymmetric hT]; exact hT.cfc_apply_eigenvectorBasis hn Real.sqrt i
/-- Action of `posSemidefSqrt T` on any eigenvector $T x = \lambda x$ of symmetric $T$. -/
theorem posSemidefSqrt_apply_of_eq_smul {T : E →L[ℝ] E} (hT : T.toLinearMap.IsSymmetric)
    {x : E} {lam : ℝ} (hx : T x = lam • x) : posSemidefSqrt T x = Real.sqrt lam • x := by
  rw [posSemidefSqrt_of_isSymmetric hT]; exact hT.cfc_apply_of_apply_eq_smul Real.sqrt hx
/-- For symmetric `T`, `posSemidefSqrt T` is symmetric. -/
theorem isSymmetric_posSemidefSqrt {T : E →L[ℝ] E} (hSymm : T.toLinearMap.IsSymmetric) :
    (posSemidefSqrt T).toLinearMap.IsSymmetric := by
  rw [posSemidefSqrt_of_isSymmetric hSymm]; exact hSymm.isSymmetric_cfc Real.sqrt
/-- For symmetric `T`, `posSemidefSqrt T` has nonnegative quadratic form. -/
theorem inner_posSemidefSqrt_nonneg {T : E →L[ℝ] E} (hSymm : T.toLinearMap.IsSymmetric) (x : E) :
    0 ≤ ⟪x, posSemidefSqrt T x⟫_ℝ := by
  rw [real_inner_comm, posSemidefSqrt_of_isSymmetric hSymm]
  exact (hSymm.isPositive_cfc fun _ _ ↦ Real.sqrt_nonneg _).re_inner_nonneg_left x
/-- For symmetric positive semidefinite `T`, `(posSemidefSqrt T).comp (posSemidefSqrt T) = T`. -/
@[simp] theorem posSemidefSqrt_comp_self {T : E →L[ℝ] E} (hSymm : T.toLinearMap.IsSymmetric)
    (hPSD : ∀ x : E, 0 ≤ ⟪x, T x⟫_ℝ) : (posSemidefSqrt T).comp (posSemidefSqrt T) = T := by
  have hPos : T.toLinearMap.IsPositive :=
    ⟨hSymm, fun x ↦ by change 0 ≤ ⟪T x, x⟫_ℝ; rw [real_inner_comm]; exact hPSD x⟩
  have hlin : (posSemidefSqrt T).toLinearMap ∘ₗ (posSemidefSqrt T).toLinearMap = T.toLinearMap :=
    (hSymm.eigenvectorBasis rfl).toBasis.ext fun i ↦ by
      rw [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply]
      change posSemidefSqrt T (posSemidefSqrt T (hSymm.eigenvectorBasis rfl i)) =
        T.toLinearMap (hSymm.eigenvectorBasis rfl i)
      rw [posSemidefSqrt_apply_eigenvectorBasis hSymm rfl i, map_smul,
        posSemidefSqrt_apply_eigenvectorBasis hSymm rfl i, smul_smul,
        Real.mul_self_sqrt (hPos.nonneg_eigenvalues rfl i), hSymm.apply_eigenvectorBasis rfl i]; rfl
  ext x; exact congrArg (fun L : E →ₗ[ℝ] E ↦ L x) hlin
private lemma adjoint_eq_self_of_isSymmetric {S : E →L[ℝ] E} (hS : S.toLinearMap.IsSymmetric) :
    S.adjoint = S := by
  ext x; refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]; exact (hS x y).symm
/-- Kernel preservation for `posSemidefSqrt T` on symmetric positive semidefinite operators. -/
theorem ker_posSemidefSqrt {T : E →L[ℝ] E} (hSymm : T.toLinearMap.IsSymmetric)
    (hPSD : ∀ x : E, 0 ≤ ⟪x, T x⟫_ℝ) :
    LinearMap.ker (posSemidefSqrt T).toLinearMap = LinearMap.ker T.toLinearMap := by
  ext x; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  rw [← adjoint_comp_self_apply_eq_zero_iff (posSemidefSqrt T) x,
    adjoint_eq_self_of_isSymmetric (isSymmetric_posSemidefSqrt hSymm),
    posSemidefSqrt_comp_self hSymm hPSD]
/-- Range preservation for `posSemidefSqrt T` on symmetric positive semidefinite operators. -/
theorem range_posSemidefSqrt {T : E →L[ℝ] E} (hSymm : T.toLinearMap.IsSymmetric)
    (hPSD : ∀ x : E, 0 ≤ ⟪x, T x⟫_ℝ) :
    LinearMap.range (posSemidefSqrt T).toLinearMap = LinearMap.range T.toLinearMap := by
  have hS := isSymmetric_posSemidefSqrt hSymm
  rw [← hS.adjoint_eq, ← (posSemidefSqrt T).toLinearMap.orthogonal_ker,
    ker_posSemidefSqrt hSymm hPSD, T.toLinearMap.orthogonal_ker, hSymm.adjoint_eq]
/-- Operator-norm identity $\|\sqrt{T}\|^2 = \|T\|$ for symmetric positive semidefinite `T`. -/
theorem opNorm_sq_posSemidefSqrt {T : E →L[ℝ] E} (hSymm : T.toLinearMap.IsSymmetric)
    (hPSD : ∀ x : E, 0 ≤ ⟪x, T x⟫_ℝ) : ‖posSemidefSqrt T‖ ^ 2 = ‖T‖ := by
  rw [← opNorm_adjoint_comp_self (posSemidefSqrt T),
    adjoint_eq_self_of_isSymmetric (isSymmetric_posSemidefSqrt hSymm),
    posSemidefSqrt_comp_self hSymm hPSD]
/-- Smallest nonzero singular value identity $\sigma_{\min^+}(\sqrt{T})^2 = \sigma_{\min^+}(T)$. -/
theorem smallestNonzeroSingularValue_sq_posSemidefSqrt {T : E →L[ℝ] E}
    (hSymm : T.toLinearMap.IsSymmetric) (hPSD : ∀ x : E, 0 ≤ ⟪x, T x⟫_ℝ) :
    (posSemidefSqrt T).smallestNonzeroSingularValue ^ 2 = T.smallestNonzeroSingularValue := by
  rw [← smallestNonzeroSingularValue_adjoint_comp_self (posSemidefSqrt T),
    adjoint_eq_self_of_isSymmetric (isSymmetric_posSemidefSqrt hSymm),
    posSemidefSqrt_comp_self hSymm hPSD]
end PosSemidefSqrt
section FiniteDimSpectralCompression
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
private lemma toLinearMap_clmPolyApply_eq_cfc {T : E →L[ℝ] E} (hT : T.toLinearMap.IsSymmetric)
    (P : Polynomial ℝ) : (clmPolyApply P T).toLinearMap = hT.cfc P.eval :=
  (hT.eq_cfc_iff P.eval).mpr fun _ _ hx ↦ clmPolyApply_apply_of_eq_smul P hx
private lemma exists_gram_eigenvector_and_nonneg (M : E →L[ℝ] F) {lam : ℝ}
    (hlam : Module.End.HasEigenvalue (M.adjoint.comp M).toLinearMap lam) :
    0 ≤ lam ∧ ∃ v : E, v ≠ 0 ∧ (M.adjoint.comp M) v = lam • v := by
  obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
  have hv_eq : (M.adjoint.comp M) v = lam • v := hv.apply_eq_smul
  have hinner : 0 ≤ ⟪v, (M.adjoint.comp M) v⟫_ℝ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]; exact sq_nonneg _
  rw [hv_eq, real_inner_smul_right, real_inner_self_eq_norm_sq] at hinner
  exact ⟨nonneg_of_mul_nonneg_left hinner (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv.2)),
    v, hv.2, hv_eq⟩
private lemma inner_clmPolyApply_adjoint_comp_self_nonneg (M : E →L[ℝ] F) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) (hPpos : ∀ lam : ℝ, 0 < lam →
      Module.End.HasEigenvalue (M.adjoint.comp M).toLinearMap lam → 0 < P.eval lam) :
    ∀ x : E, 0 ≤ ⟪x, clmPolyApply P (M.adjoint.comp M) x⟫_ℝ := by
  have hG_symm : (M.adjoint.comp M).toLinearMap.IsSymmetric :=
    toLinearMap_adjoint_comp_self M ▸ M.toLinearMap.isSymmetric_adjoint_comp_self
  have hcfc : ((clmPolyApply P (M.adjoint.comp M)).toLinearMap).IsPositive := by
    rw [toLinearMap_clmPolyApply_eq_cfc hG_symm P]
    refine hG_symm.isPositive_cfc fun lam hlam ↦ ?_
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hlam
    rcases (exists_gram_eigenvector_and_nonneg M hlam).1.eq_or_lt with rfl | hlt
    · simp [hP0]
    · exact (hPpos lam hlt hlam).le
  intro x; rw [real_inner_comm]; exact hcfc.re_inner_nonneg_left x
/-- Polynomial kernel equivalence for $P(\mathbf{M}^\top \mathbf{M})$ when $P(0) = 0$ and
$P(\lambda) > 0$ on all positive eigenvalues $\lambda$ of $\mathbf{M}^\top \mathbf{M}$. -/
theorem clmPolyApply_adjoint_comp_self_eq_zero_iff (M : E →L[ℝ] F) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) (hPpos : ∀ lam : ℝ, 0 < lam →
      Module.End.HasEigenvalue (M.adjoint.comp M).toLinearMap lam → 0 < P.eval lam) (w : E) :
    clmPolyApply P (M.adjoint.comp M) w = 0 ↔ (M.adjoint.comp M) w = 0 := by
  have hG_pos : (M.adjoint.comp M).toLinearMap.IsPositive :=
    toLinearMap_adjoint_comp_self M ▸ M.toLinearMap.isPositive_adjoint_comp_self
  have hG_symm := hG_pos.isSymmetric; let b := hG_symm.eigenvectorBasis rfl
  have heig_P : ∀ i, (clmPolyApply P (M.adjoint.comp M)).toLinearMap (b i) =
      P.eval (hG_symm.eigenvalues rfl i) • b i :=
    fun i ↦ clmPolyApply_apply_of_eq_smul P (hG_symm.apply_eigenvectorBasis rfl i)
  have hzero_iff : ∀ i, P.eval (hG_symm.eigenvalues rfl i) = 0 ↔ hG_symm.eigenvalues rfl i = 0 :=
    fun i ↦ ⟨fun h0 ↦ (hG_pos.nonneg_eigenvalues rfl i).eq_or_lt.elim Eq.symm fun hlt ↦ by
      have hev := hG_symm.hasEigenvalue_eigenvalues rfl i
      simp only [RCLike.ofReal_real_eq_id, id_eq] at hev
      exact absurd h0 (hPpos _ hlt hev).ne', fun h0 ↦ by rw [h0, hP0]⟩
  change (clmPolyApply P (M.adjoint.comp M)).toLinearMap w = 0 ↔
    (M.adjoint.comp M).toLinearMap w = 0
  rw [← b.repr.map_eq_zero_iff, ← b.repr.map_eq_zero_iff, PiLp.ext_iff, PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [b.repr_apply_of_eigenbasis _ heig_P,
    b.repr_apply_of_eigenbasis _ (hG_symm.apply_eigenvectorBasis rfl), PiLp.zero_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq, mul_eq_zero, hzero_iff i]
/-- Affine constraint equivalence chain for $\mathbf{M} u_0 = d$ and any polynomial $P$
with $P(0) = 0$ and $P(\lambda) > 0$ on all positive eigenvalues $\lambda$ of
$\mathbf{M}^\top \mathbf{M}$. -/
theorem affine_constraint_equiv_chain {M : E →L[ℝ] F} {u u₀ : E} {d : F} (hu₀ : M u₀ = d)
    {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) (hPpos : ∀ lam : ℝ, 0 < lam →
      Module.End.HasEigenvalue (M.adjoint.comp M).toLinearMap lam → 0 < P.eval lam) :
    (M u = d ↔ M (u - u₀) = 0) ∧ (M (u - u₀) = 0 ↔ (M.adjoint.comp M) (u - u₀) = 0) ∧
    ((M.adjoint.comp M) (u - u₀) = 0 ↔ clmPolyApply P (M.adjoint.comp M) (u - u₀) = 0) ∧
    (clmPolyApply P (M.adjoint.comp M) (u - u₀) = 0 ↔
      posSemidefSqrt (clmPolyApply P (M.adjoint.comp M)) (u - u₀) = 0) := by
  have hG_symm : (M.adjoint.comp M).toLinearMap.IsSymmetric :=
    toLinearMap_adjoint_comp_self M ▸ M.toLinearMap.isSymmetric_adjoint_comp_self
  have hker := ker_posSemidefSqrt (isSymmetric_clmPolyApply hG_symm P)
    (inner_clmPolyApply_adjoint_comp_self_nonneg M hP0 hPpos)
  refine ⟨by rw [map_sub, hu₀, sub_eq_zero], (adjoint_comp_self_apply_eq_zero_iff M (u - u₀)).symm,
    (clmPolyApply_adjoint_comp_self_eq_zero_iff M hP0 hPpos (u - u₀)).symm, ?_⟩
  simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using
    (SetLike.ext_iff.mp hker (u - u₀)).symm
/-- Direct equivalence $\mathbf{M} u = d \iff \sqrt{P(\mathbf{M}^\top \mathbf{M})}(u - u_0) = 0$. -/
theorem apply_eq_iff_posSemidefSqrt_clmPolyApply_sub_eq_zero {M : E →L[ℝ] F} {u u₀ : E} {d : F}
    (hu₀ : M u₀ = d) {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) (hPpos : ∀ lam : ℝ, 0 < lam →
      Module.End.HasEigenvalue (M.adjoint.comp M).toLinearMap lam → 0 < P.eval lam) :
    M u = d ↔ posSemidefSqrt (clmPolyApply P (M.adjoint.comp M)) (u - u₀) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := affine_constraint_equiv_chain (u := u) hu₀ hP0 hPpos
  exact h1.trans (h2.trans (h3.trans h4))
private lemma mu_le_L_of_gram_bounds {M : E →L[ℝ] F} {μ L : ℝ}
    (hμM : μ ≤ M.smallestNonzeroSingularValue ^ 2) (hML : ‖M‖ ^ 2 ≤ L) : μ ≤ L :=
  hμM.trans ((pow_le_pow_left₀ M.smallestNonzeroSingularValue_nonneg
    M.smallestNonzeroSingularValue_le_opNorm 2).trans hML)
private lemma pos_eigenvalue_mem_Icc_of_gram_bounds {M : E →L[ℝ] F} {μ L : ℝ}
    (hμM : μ ≤ M.smallestNonzeroSingularValue ^ 2) (hML : ‖M‖ ^ 2 ≤ L) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam : Module.End.HasEigenvalue (M.adjoint.comp M).toLinearMap lam) :
    lam ∈ Set.Icc μ L := by
  obtain ⟨_, v, hv_ne, hv_eq⟩ := exists_gram_eigenvector_and_nonneg M hlam
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hMv_sq : ‖M v‖ ^ 2 = lam * ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.comp_apply, hv_eq, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hupper : lam ≤ L := (le_of_mul_le_mul_right (by
    rw [← hMv_sq, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (M.le_opNorm v) 2)
    hv_pos).trans hML
  have hv_orth : v ∈ (LinearMap.ker M.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    have hinner : ⟪u, (M.adjoint.comp M) v⟫_ℝ = 0 := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        show M u = 0 from hu, inner_zero_left]
    rw [hv_eq, real_inner_smul_right] at hinner
    exact (mul_eq_zero.mp hinner).resolve_left hlam_pos.ne'
  have hsq := pow_le_pow_left₀ (mul_nonneg M.smallestNonzeroSingularValue_nonneg (norm_nonneg v))
    (M.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal hv_orth) 2
  rw [mul_pow, hMv_sq] at hsq
  exact ⟨hμM.trans (le_of_mul_le_mul_right hsq hv_pos), hupper⟩
private lemma eval_chebyshevFilterPoly_pos_of_gram_eigenvalue {M : E →L[ℝ] F} {μ L : ℝ}
    (hμ : 0 < μ) (hμM : μ ≤ M.smallestNonzeroSingularValue ^ 2) (hML : ‖M‖ ^ 2 ≤ L) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam : Module.End.HasEigenvalue (M.adjoint.comp M).toLinearMap lam) :
    0 < (chebyshevFilterPoly μ L).eval lam := by
  linarith [(eval_chebyshevFilterPoly_mem_Icc hμ (mu_le_L_of_gram_bounds hμM hML)
    (pos_eigenvalue_mem_Icc_of_gram_bounds hμM hML hlam_pos hlam)).1]
/-- Specialization of the affine constraint equivalence to `chebyshevFilterPoly μ L`. -/
theorem apply_eq_iff_posSemidefSqrt_chebyshevFilterPoly_sub_eq_zero {M : E →L[ℝ] F} {u u₀ : E}
    {d : F} (hu₀ : M u₀ = d) {μ L : ℝ} (hμ : 0 < μ)
    (hμM : μ ≤ M.smallestNonzeroSingularValue ^ 2) (hML : ‖M‖ ^ 2 ≤ L) :
    M u = d ↔
      posSemidefSqrt (clmPolyApply (chebyshevFilterPoly μ L) (M.adjoint.comp M)) (u - u₀) = 0 :=
  apply_eq_iff_posSemidefSqrt_clmPolyApply_sub_eq_zero hu₀
    (chebyshevFilterPoly_eval_zero hμ (mu_le_L_of_gram_bounds hμM hML))
    fun _ ↦ eval_chebyshevFilterPoly_pos_of_gram_eigenvalue hμ hμM hML
/-- Complete spectral compression statement for $\mathcal{P}_{\mu, L}(\mathbf{M}^\top \mathbf{M})$
under $0 < \mu \le \sigma_{\min^+}(\mathbf{M})^2$ and $\|\mathbf{M}\|^2 \le L$. -/
theorem chebyshevFilterPoly_gram_bounds {M : E →L[ℝ] F} {μ L : ℝ} (hμ : 0 < μ)
    (hμM : μ ≤ M.smallestNonzeroSingularValue ^ 2) (hML : ‖M‖ ^ 2 ≤ L) :
    let B := clmPolyApply (chebyshevFilterPoly μ L) (M.adjoint.comp M)
    B.toLinearMap.IsSymmetric ∧ (∀ x : E, 0 ≤ ⟪x, B x⟫_ℝ) ∧
    LinearMap.ker B.toLinearMap = LinearMap.ker M.toLinearMap ∧
    LinearMap.range B.toLinearMap = (LinearMap.ker M.toLinearMap)ᗮ ∧
    ‖B‖ ≤ sSup ((chebyshevFilterPoly μ L).eval '' Set.Icc μ L) ∧
    sSup ((chebyshevFilterPoly μ L).eval '' Set.Icc μ L) ≤ (19 : ℝ) / 15 ∧
    (11 : ℝ) / 15 ≤ sInf ((chebyshevFilterPoly μ L).eval '' Set.Icc μ L) ∧
    sInf ((chebyshevFilterPoly μ L).eval '' Set.Icc μ L) ≤ B.smallestNonzeroSingularValue := by
  have hμL := mu_le_L_of_gram_bounds hμM hML
  set P := chebyshevFilterPoly μ L; set B := clmPolyApply P (M.adjoint.comp M)
  have hG_symm : (M.adjoint.comp M).toLinearMap.IsSymmetric :=
    toLinearMap_adjoint_comp_self M ▸ M.toLinearMap.isSymmetric_adjoint_comp_self
  have hB_symm : B.toLinearMap.IsSymmetric := isSymmetric_clmPolyApply hG_symm P
  have hB_psd := inner_clmPolyApply_adjoint_comp_self_nonneg M
    (chebyshevFilterPoly_eval_zero hμ hμL)
    (fun _ ↦ eval_chebyshevFilterPoly_pos_of_gram_eigenvalue hμ hμM hML)
  have hker_B : LinearMap.ker B.toLinearMap = LinearMap.ker M.toLinearMap := by
    ext w; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    rw [clmPolyApply_adjoint_comp_self_eq_zero_iff M (chebyshevFilterPoly_eval_zero hμ hμL)
        (fun _ ↦ eval_chebyshevFilterPoly_pos_of_gram_eigenvalue hμ hμM hML),
      adjoint_comp_self_apply_eq_zero_iff]
  have hrange_B : LinearMap.range B.toLinearMap = (LinearMap.ker M.toLinearMap)ᗮ := by
    rw [← hB_symm.adjoint_eq, ← B.toLinearMap.orthogonal_ker, hker_B]
  set S_sup := sSup (P.eval '' Set.Icc μ L); set S_inf := sInf (P.eval '' Set.Icc μ L)
  have hnorm_B : ‖B‖ ≤ S_sup := by
    have hS_pos : 0 ≤ S_sup := by
      linarith [(eval_chebyshevFilterPoly_mem_Icc hμ hμL ⟨le_rfl, hμL⟩).1,
        eval_le_sSup_chebyshevFilterPoly hμ hμL ⟨le_rfl, hμL⟩]
    refine B.opNorm_le_bound hS_pos fun x ↦ ?_
    change ‖B.toLinearMap x‖ ≤ S_sup * ‖x‖
    rw [toLinearMap_clmPolyApply_eq_cfc hG_symm P]
    refine hG_symm.norm_cfc_apply_le P.eval (fun lam hlam ↦ ?_) x
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hlam
    rcases (exists_gram_eigenvector_and_nonneg M hlam).1.eq_or_lt with rfl | hlt
    · rw [chebyshevFilterPoly_eval_zero hμ hμL, abs_zero]; exact hS_pos
    · have hmem := pos_eigenvalue_mem_Icc_of_gram_bounds hμM hML hlt hlam
      rw [abs_of_nonneg (by linarith [(eval_chebyshevFilterPoly_mem_Icc hμ hμL hmem).1])]
      exact eval_le_sSup_chebyshevFilterPoly hμ hμL hmem
  have hsmin_B : S_inf ≤ B.smallestNonzeroSingularValue := by
    have hS_nonneg : 0 ≤ S_inf := by
      linarith [eleven_div_fifteen_le_sInf_chebyshevFilterPoly hμ hμL]
    have hM_ne : M ≠ 0 := fun h0 ↦ by
      rw [h0, ContinuousLinearMap.smallestNonzeroSingularValue_zero] at hμM; norm_num at hμM
      linarith
    have hB_ne : B ≠ 0 := fun h0 ↦ hM_ne <| ContinuousLinearMap.ext fun x ↦
      LinearMap.mem_ker.mp (by rw [← hker_B, h0]; simp)
    obtain ⟨v, hv_orth, hv_norm, hv_eq⟩ :=
      B.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hB_ne
    rw [hker_B] at hv_orth; let e := M.toLinearMap.rightSingularBasis
    have hG_eig : ∀ i : Fin (Module.finrank ℝ E),
        (M.adjoint.comp M).toLinearMap (e i) = (M.toLinearMap.singularValues i ^ 2) • e i :=
      fun i ↦ by
        rw [toLinearMap_adjoint_comp_self M]
        exact M.toLinearMap.adjoint_comp_self_rightSingularBasis i
    have hB_eig : ∀ i, B (e i) = P.eval (M.toLinearMap.singularValues i ^ 2) • e i :=
      fun i ↦ clmPolyApply_apply_of_eq_smul P (hG_eig i)
    have hnormB : ‖B v‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ E),
        ‖P.eval (M.toLinearMap.singularValues i ^ 2)‖ ^ 2 * ‖e.repr v i‖ ^ 2 :=
      LinearMap.sq_norm_apply_eq_sum_of_eigenbasis B.toLinearMap e hB_eig v
    have hparseval : ∑ i : Fin (Module.finrank ℝ E), ‖e.repr v i‖ ^ 2 = ‖v‖ ^ 2 := by
      simp_rw [e.repr_apply_apply]; exact e.sum_sq_norm_inner_right v
    have hsq : S_inf ^ 2 ≤ ‖B v‖ ^ 2 := by
      rw [hnormB, ← mul_one (S_inf ^ 2), ← one_pow 2, ← hv_norm, ← hparseval, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hσ : M.toLinearMap.singularValues i = 0
      · have hei : e i ∈ LinearMap.ker M.toLinearMap :=
          LinearMap.mem_ker.mpr (M.toLinearMap.apply_rightSingularBasis_eq_zero_iff.mpr hσ)
        simp [e.repr_apply_apply, (Submodule.mem_orthogonal _ _).mp hv_orth (e i) hei]
      · have hev : Module.End.HasEigenvalue (M.adjoint.comp M).toLinearMap
            (M.toLinearMap.singularValues i ^ 2) :=
          Module.End.hasEigenvalue_of_hasEigenvector
            ⟨Module.End.mem_eigenspace_iff.mpr (hG_eig i), e.orthonormal.ne_zero i⟩
        have hmem := pos_eigenvalue_mem_Icc_of_gram_bounds hμM hML (sq_pos_of_ne_zero hσ) hev
        have hle : S_inf ≤ ‖P.eval (M.toLinearMap.singularValues i ^ 2)‖ :=
          (sInf_chebyshevFilterPoly_le_eval hμ hμL hmem).trans
            (by rw [Real.norm_eq_abs]; exact le_abs_self _)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS_nonneg hle 2) (sq_nonneg _)
    rw [← hv_eq]; exact (sq_le_sq₀ hS_nonneg (norm_nonneg _)).mp hsq
  exact ⟨hB_symm, hB_psd, hker_B, hrange_B, hnorm_B,
    sSup_chebyshevFilterPoly_le_nineteen_div_fifteen hμ hμL,
    eleven_div_fifteen_le_sInf_chebyshevFilterPoly hμ hμL, hsmin_B⟩
/-- Spectral compression bounds for $\mathbf{K} = \sqrt{\mathcal{P}_{\mu, L}(\mathbf{M}^\top
\mathbf{M})}$. -/
theorem posSemidefSqrt_chebyshevFilterPoly_gram_bounds {M : E →L[ℝ] F} {μ L : ℝ} (hμ : 0 < μ)
    (hμM : μ ≤ M.smallestNonzeroSingularValue ^ 2) (hML : ‖M‖ ^ 2 ≤ L) :
    let K := posSemidefSqrt (clmPolyApply (chebyshevFilterPoly μ L) (M.adjoint.comp M))
    K.toLinearMap.IsSymmetric ∧ (∀ x : E, 0 ≤ ⟪x, K x⟫_ℝ) ∧
    LinearMap.ker K.toLinearMap = LinearMap.ker M.toLinearMap ∧
    LinearMap.range K.toLinearMap = (LinearMap.ker M.toLinearMap)ᗮ ∧
    ‖K‖ ^ 2 ≤ (19 : ℝ) / 15 ∧ (11 : ℝ) / 15 ≤ K.smallestNonzeroSingularValue ^ 2 := by
  obtain ⟨hSymm, hPSD, hKer, hRange, hNorm, hSup, hInf, hSmin⟩ :=
    chebyshevFilterPoly_gram_bounds hμ hμM hML
  refine ⟨isSymmetric_posSemidefSqrt hSymm, inner_posSemidefSqrt_nonneg hSymm,
    (ker_posSemidefSqrt hSymm hPSD).trans hKer, (range_posSemidefSqrt hSymm hPSD).trans hRange,
    ?_, ?_⟩
  · rw [opNorm_sq_posSemidefSqrt hSymm hPSD]; exact hNorm.trans hSup
  · rw [smallestNonzeroSingularValue_sq_posSemidefSqrt hSymm hPSD]; exact hInf.trans hSmin
end FiniteDimSpectralCompression

section ChebyshevIterationScalars

/-- Denominator sequence $\delta^i$ in the coupled two-term Chebyshev recurrence. -/
noncomputable def chebyshevDelta (μ L : ℝ) : ℕ → ℝ
  | 0 => -((L + μ) / 2) / 2
  | i + 1 => -((L + μ) / 2 + ((L - μ) ^ 2 / 16) / chebyshevDelta μ L i)
@[simp, grind =] theorem chebyshevDelta_zero (μ L : ℝ) :
    chebyshevDelta μ L 0 = -((L + μ) / 2) / 2 := rfl
@[simp, grind =] theorem chebyshevDelta_succ (μ L : ℝ) (i : ℕ) :
    chebyshevDelta μ L (i + 1) = -((L + μ) / 2 + ((L - μ) ^ 2 / 16) / chebyshevDelta μ L i) := rfl
/-- Momentum ratio $\beta^i = \rho / \delta^i = ((L - \mu)^2 / 16) / \delta^i$. -/
noncomputable def chebyshevBeta (μ L : ℝ) (i : ℕ) : ℝ := ((L - μ) ^ 2 / 16) / chebyshevDelta μ L i
theorem chebyshevBeta_def (μ L : ℝ) (i : ℕ) :
    chebyshevBeta μ L i = ((L - μ) ^ 2 / 16) / chebyshevDelta μ L i := rfl
private lemma chebyshev_T_eval_ratio_pos {μ L : ℝ} (hμ : 0 < μ) (hL : μ < L) (k : ℕ) :
    0 < (Polynomial.Chebyshev.T ℝ k).eval ((L + μ) / (L - μ)) :=
  zero_lt_one.trans_le <| Polynomial.Chebyshev.one_le_eval_T_real k <|
    (le_div_iff₀ (sub_pos.mpr hL)).mpr (by linarith)
/-- Ratio formula $\delta^i = -((L - \mu) / 4) T_{i+1}(\sigma) / T_i(\sigma)$ ($0 < \mu < L$). -/
theorem chebyshevDelta_eq_neg_ratio {μ L : ℝ} (hμ : 0 < μ) (hL : μ < L) (i : ℕ) :
    chebyshevDelta μ L i = -((L - μ) / 4) *
      (Polynomial.Chebyshev.T ℝ (i + 1)).eval ((L + μ) / (L - μ)) /
      (Polynomial.Chebyshev.T ℝ i).eval ((L + μ) / (L - μ)) := by
  set σ : ℝ := (L + μ) / (L - μ); have hsub : L - μ ≠ 0 := (sub_pos.mpr hL).ne'
  induction i with
  | zero =>
    simp only [chebyshevDelta_zero, zero_add, Nat.cast_zero, Polynomial.Chebyshev.T_zero,
      Polynomial.Chebyshev.T_one, eval_one, eval_X, σ]; field_simp [hsub]; ring
  | succ i ih =>
    have hTi := chebyshev_T_eval_ratio_pos hμ hL i
    have hTi1 := chebyshev_T_eval_ratio_pos hμ hL (i + 1)
    have hcast1 : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := Nat.cast_add_one i
    have hcast2 : ((i + 1 : ℕ) : ℤ) + 1 = (i : ℤ) + 2 := by push_cast; ring
    have hrec : (Polynomial.Chebyshev.T ℝ ((i : ℤ) + 2)).eval σ =
        2 * σ * (Polynomial.Chebyshev.T ℝ ((i : ℤ) + 1)).eval σ -
          (Polynomial.Chebyshev.T ℝ i).eval σ := by simp [Polynomial.Chebyshev.T_add_two]
    rw [chebyshevDelta_succ, ih, hcast2, hrec, hcast1]; rw [hcast1] at hTi1
    simp only [σ] at hTi hTi1 ⊢; field_simp [hsub, hTi.ne', hTi1.ne']; ring
/-- Strict negativity $\delta^i < 0$ for all $i$ when $0 < \mu \le L$. -/
theorem chebyshevDelta_lt_zero {μ L : ℝ} (hμ : 0 < μ) (hL : μ ≤ L) (i : ℕ) :
    chebyshevDelta μ L i < 0 := by
  rcases hL.eq_or_lt with rfl | hlt
  · cases i <;> simp [chebyshevDelta] <;> linarith
  · rw [chebyshevDelta_eq_neg_ratio hμ hlt i]
    have hsub : 0 < L - μ := sub_pos.mpr hlt; have hTi := chebyshev_T_eval_ratio_pos hμ hlt i
    have hTi1 : 0 < (Polynomial.Chebyshev.T ℝ ((i : ℤ) + 1)).eval ((L + μ) / (L - μ)) := by
      simpa [Nat.cast_add_one] using chebyshev_T_eval_ratio_pos hμ hlt (i + 1)
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hTi1) hTi
end ChebyshevIterationScalars

section ChebyshevIterationOp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- General operator two-term Chebyshev iteration returning $v^n$ after $n$ steps. -/
noncomputable def chebyshevIterOp (v : E) (A : E →L[ℝ] E) (rhs : E) (μ L : ℝ) : ℕ → E
  | 0 => v | 1 => v + -(((L + μ) / 2)⁻¹ • (A v - rhs))
  | k + 2 =>
    let vk1 := chebyshevIterOp v A rhs μ L (k + 1)
    vk1 + (chebyshevDelta μ L (k + 1))⁻¹ •
      (A vk1 - rhs + chebyshevBeta μ L k • (vk1 - chebyshevIterOp v A rhs μ L k))
theorem chebyshevIterOp_def (v : E) (A : E →L[ℝ] E) (rhs : E) (μ L : ℝ) (n : ℕ) :
    chebyshevIterOp v A rhs μ L n = match n with
      | 0 => v | 1 => v + -(((L + μ) / 2)⁻¹ • (A v - rhs))
      | k + 2 => chebyshevIterOp v A rhs μ L (k + 1) + (chebyshevDelta μ L (k + 1))⁻¹ •
          (A (chebyshevIterOp v A rhs μ L (k + 1)) - rhs + chebyshevBeta μ L k •
            (chebyshevIterOp v A rhs μ L (k + 1) - chebyshevIterOp v A rhs μ L k)) := by
  cases n with | zero => rfl | succ m => cases m <;> rfl
@[simp, grind =] theorem chebyshevIterOp_zero (v : E) (A : E →L[ℝ] E) (rhs : E) (μ L : ℝ) :
    chebyshevIterOp v A rhs μ L 0 = v := rfl
@[simp, grind =] theorem chebyshevIterOp_one (v : E) (A : E →L[ℝ] E) (rhs : E) (μ L : ℝ) :
    chebyshevIterOp v A rhs μ L 1 = v + -(((L + μ) / 2)⁻¹ • (A v - rhs)) := rfl
@[simp, grind =] theorem chebyshevIterOp_succ_succ (v : E) (A : E →L[ℝ] E) (rhs : E) (μ L : ℝ)
    (k : ℕ) : chebyshevIterOp v A rhs μ L (k + 2) =
      chebyshevIterOp v A rhs μ L (k + 1) + (chebyshevDelta μ L (k + 1))⁻¹ •
        (A (chebyshevIterOp v A rhs μ L (k + 1)) - rhs + chebyshevBeta μ L k •
          (chebyshevIterOp v A rhs μ L (k + 1) - chebyshevIterOp v A rhs μ L k)) := rfl
private lemma chebyshevResidualPoly_recurrence {μ L : ℝ} (hμ : 0 < μ) (hL : μ < L) (k : ℕ) :
    Polynomial.chebyshevResidualPoly (k + 1) μ L + Polynomial.C ((chebyshevDelta μ L (k + 1))⁻¹) *
      (Polynomial.X * Polynomial.chebyshevResidualPoly (k + 1) μ L +
        Polynomial.C (chebyshevBeta μ L k) * (Polynomial.chebyshevResidualPoly (k + 1) μ L -
          Polynomial.chebyshevResidualPoly k μ L)) =
      Polynomial.chebyshevResidualPoly (k + 2) μ L := by
  refine Polynomial.funext fun x ↦ ?_
  have hsub : L - μ ≠ 0 := (sub_pos.mpr hL).ne'
  have hTk := (chebyshev_T_eval_ratio_pos hμ hL k).ne'
  have hTk1 := (chebyshev_T_eval_ratio_pos hμ hL (k + 1)).ne'
  have hTk2 := (chebyshev_T_eval_ratio_pos hμ hL (k + 2)).ne'
  have hδ : chebyshevDelta μ L (k + 1) =
      -((L - μ) / 4) * (Polynomial.Chebyshev.T ℝ (k + 2 : ℕ)).eval ((L + μ) / (L - μ)) /
        (Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)).eval ((L + μ) / (L - μ)) := by
    have h := chebyshevDelta_eq_neg_ratio hμ hL (k + 1)
    rwa [show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by push_cast; ring] at h
  have hβ : chebyshevBeta μ L k =
      -((L - μ) / 4) * (Polynomial.Chebyshev.T ℝ k).eval ((L + μ) / (L - μ)) /
        (Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)).eval ((L + μ) / (L - μ)) := by
    rw [chebyshevBeta_def, chebyshevDelta_eq_neg_ratio hμ hL k, ← Nat.cast_add_one k]
    field_simp [hsub, hTk, hTk1]; ring
  have hrec : ∀ y : ℝ, (Polynomial.Chebyshev.T ℝ (k + 2 : ℕ)).eval y =
      2 * y * (Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)).eval y -
        (Polynomial.Chebyshev.T ℝ k).eval y := fun y ↦ by
    rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring, Polynomial.Chebyshev.T_add_two,
      ← Nat.cast_add_one k]; simp
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X,
    Polynomial.chebyshevResidualPoly_eval _ hL.ne, hδ, hβ]
  rw [hrec ((L + μ - 2 * x) / (L - μ))]; field_simp [hsub, hTk, hTk1, hTk2]
  rw [hrec ((L + μ) / (L - μ))]; field_simp [hsub]; ring
/-- Exact $k$-step residual error identity $v^k - v_0 = r_k(A)(v - v_0)$ for $0 < \mu < L$. -/
theorem chebyshevIterOp_sub_eq_clmPolyApply_residual {v v₀ rhs : E} {A : E →L[ℝ] E} {μ L : ℝ}
    (hμ : 0 < μ) (hL : μ < L) (hv₀ : A v₀ = rhs) (k : ℕ) :
    chebyshevIterOp v A rhs μ L k - v₀ =
      clmPolyApply (Polynomial.chebyshevResidualPoly k μ L) A (v - v₀) := by
  suffices hpair : ∀ m : ℕ,
      (chebyshevIterOp v A rhs μ L m - v₀ =
        clmPolyApply (Polynomial.chebyshevResidualPoly m μ L) A (v - v₀)) ∧
      (chebyshevIterOp v A rhs μ L (m + 1) - v₀ =
        clmPolyApply (Polynomial.chebyshevResidualPoly (m + 1) μ L) A (v - v₀)) from (hpair k).1
  intro m; induction m with
  | zero =>
    refine ⟨by rw [chebyshevIterOp_zero, show Polynomial.chebyshevResidualPoly 0 μ L = 1 by
      rw [Polynomial.chebyshevResidualPoly_def]; simp, clmPolyApply_one, one_apply_eq_self], ?_⟩
    have hr1 : Polynomial.chebyshevResidualPoly 1 μ L =
        1 - Polynomial.C (((L + μ) / 2)⁻¹) * Polynomial.X := Polynomial.funext fun x ↦ by
      simp only [Polynomial.chebyshevResidualPoly_eval _ hL.ne, Nat.cast_one,
        Polynomial.Chebyshev.T_one, eval_X, eval_sub, eval_one, eval_mul, eval_C]
      field_simp [(sub_pos.mpr hL).ne', (by linarith : L + μ ≠ 0)]
    rw [chebyshevIterOp_one, show A v - rhs = A (v - v₀) by rw [map_sub, hv₀], hr1,
      clmPolyApply_sub, clmPolyApply_one, clmPolyApply_mul, clmPolyApply_C, clmPolyApply_X,
      sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self]
    abel
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [chebyshevIterOp_succ_succ, show A (chebyshevIterOp v A rhs μ L (m + 1)) - rhs =
        A (chebyshevIterOp v A rhs μ L (m + 1) - v₀) by rw [map_sub, hv₀],
      show chebyshevIterOp v A rhs μ L (m + 1) - chebyshevIterOp v A rhs μ L m =
        (chebyshevIterOp v A rhs μ L (m + 1) - v₀) - (chebyshevIterOp v A rhs μ L m - v₀) by abel,
      add_sub_right_comm, ih.1, ih.2, ← chebyshevResidualPoly_recurrence hμ hL m]
    simp only [clmPolyApply_add, clmPolyApply_sub, clmPolyApply_mul, clmPolyApply_C, clmPolyApply_X,
      add_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self]
/-- General operator Chebyshev iteration identity for $0 < \mu \le L$ and $A v_0 = \mathrm{rhs}$. -/
theorem clmPolyApply_chebyshevFilterPoly_eq_sub_chebyshevIterOp {v v₀ rhs : E} {A : E →L[ℝ] E}
    {μ L : ℝ} (hμ : 0 < μ) (hL : μ ≤ L) (hv₀ : A v₀ = rhs) :
    clmPolyApply (chebyshevFilterPoly μ L) A (v - v₀) =
      v - chebyshevIterOp v A rhs μ L ⌈Real.sqrt (L / μ)⌉₊ := by
  rcases hL.eq_or_lt with rfl | hlt
  · rw [chebyshevFilterPoly_self, div_self hμ.ne', Real.sqrt_one, Nat.ceil_one,
      chebyshevIterOp_one, show A v - rhs = A (v - v₀) by rw [map_sub, hv₀], add_self_div_two,
      clmPolyApply_mul, clmPolyApply_C, clmPolyApply_X, ContinuousLinearMap.comp_apply, smul_apply,
      one_apply_eq_self, one_div]; abel
  · rw [chebyshevFilterPoly_of_ne hlt.ne', clmPolyApply_sub, clmPolyApply_one, sub_apply,
      one_apply_eq_self, ← chebyshevIterOp_sub_eq_clmPolyApply_residual hμ hlt hv₀]; abel
end ChebyshevIterationOp

section ChebyshevIterationGram
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
/-- Two-term Chebyshev iteration $\mathrm{Chebyshev}(v, \mathbf{M}, \mathbf{r})$ on
$\mathbf{M}^\top \mathbf{M}$, $\mathbf{M}^\top \mathbf{r}$, and $\lceil \sqrt{L / \mu} \rceil$. -/
noncomputable def chebyshevIter (v : E) (M : E →L[ℝ] F) (r : F) (μ L : ℝ) : E :=
  chebyshevIterOp v (M.adjoint.comp M) (M.adjoint r) μ L ⌈Real.sqrt (L / μ)⌉₊
theorem chebyshevIter_def (v : E) (M : E →L[ℝ] F) (r : F) (μ L : ℝ) :
    chebyshevIter v M r μ L =
      chebyshevIterOp v (M.adjoint.comp M) (M.adjoint r) μ L ⌈Real.sqrt (L / μ)⌉₊ := rfl
/-- Exact polynomial-evaluation identity for `chebyshevIter` when $0 < \mu \le L$ and
$\mathbf{M} v_0 = \mathbf{r}$. -/
theorem clmPolyApply_chebyshevFilterPoly_eq_sub_chebyshevIter {v v₀ : E} {M : E →L[ℝ] F} {r : F}
    {μ L : ℝ} (hμ : 0 < μ) (hL : μ ≤ L) (hv₀ : M v₀ = r) :
    clmPolyApply (chebyshevFilterPoly μ L) (M.adjoint.comp M) (v - v₀) =
      v - chebyshevIter v M r μ L := by
  rw [chebyshevIter_def]; exact clmPolyApply_chebyshevFilterPoly_eq_sub_chebyshevIterOp hμ hL
    (by rw [ContinuousLinearMap.comp_apply, hv₀])
end ChebyshevIterationGram
section Witness
/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness for Chebyshev compression and iteration. -/
theorem exists_chebyshev_fin_two_witness :
    ∃ (M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (v v₀ r : EuclideanSpace ℝ (Fin 2)),
      M ≠ 0 ∧ (1 : ℝ) ≤ M.smallestNonzeroSingularValue ^ 2 ∧ ‖M‖ ^ 2 ≤ (9 : ℝ) ∧ M v₀ = r ∧
      ‖clmPolyApply (chebyshevFilterPoly 1 9) (M.adjoint.comp M)‖ ≤ (19 : ℝ) / 15 ∧
      (11 : ℝ) / 15 ≤
        (clmPolyApply (chebyshevFilterPoly 1 9) (M.adjoint.comp M)).smallestNonzeroSingularValue ∧
      clmPolyApply (chebyshevFilterPoly 1 9) (M.adjoint.comp M) (v - v₀) =
        v - chebyshevIter v M r 1 9 := by
  let e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.basisFun (Fin 2) ℝ
  let d : Fin 2 → ℝ := ![2, 0]
  let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal d)).toContinuousLinearMap
  have hM0 : M (e 0) = (2 : ℝ) • e 0 := by simp [M, d]
  have hM_ne : M ≠ 0 := fun h0 ↦ by
    have hnorm := congrArg norm (show (2 : ℝ) • e 0 = 0 by simpa [h0] using hM0.symm)
    simp [norm_smul, e.norm_eq_one 0] at hnorm
  have hanti : Antitone fun k : Fin 2 ↦ ‖d (Equiv.refl (Fin 2) k)‖ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢
  have hσ0 : M.toLinearMap.singularValues 0 = 2 := by
    simpa [M, d] using Matrix.singularValues_toLin_diagonal e d (Equiv.refl (Fin 2)) hanti 0
  have hσ1 : M.toLinearMap.singularValues 1 = 0 := by
    simpa [M, d] using Matrix.singularValues_toLin_diagonal e d (Equiv.refl (Fin 2)) hanti 1
  have hrank : Module.finrank ℝ (LinearMap.range M.toLinearMap) = 1 := by
    have hgt := M.toLinearMap.singularValues_pos_iff_lt_finrank_range.mp (by rw [hσ0]; norm_num)
    have hle := M.toLinearMap.singularValues_eq_zero_iff_le_finrank_range.mp hσ1; omega
  have hsv : M.smallestNonzeroSingularValue = 2 := by
    rw [ContinuousLinearMap.smallestNonzeroSingularValue_def, hrank]; simpa using hσ0
  have hnorm_le : ‖M‖ ≤ 2 := M.opNorm_le_bound (by norm_num) fun x ↦ by
    simpa [hσ0] using M.toLinearMap.norm_apply_le_singularValues_mul_norm (n := 0) (x := x)
      ((M.toLinearMap.rightSingularBasis.mem_spanIndices_iff).mpr (by simp))
  have hμM : (1 : ℝ) ≤ M.smallestNonzeroSingularValue ^ 2 := by rw [hsv]; norm_num
  have hML : ‖M‖ ^ 2 ≤ 9 := (pow_le_pow_left₀ (norm_nonneg M) hnorm_le 2).trans (by norm_num)
  obtain ⟨_, _, _, _, hB_norm, hSup, hInf, hB_smin⟩ :=
    chebyshevFilterPoly_gram_bounds (μ := 1) (L := 9) (by norm_num) hμM hML
  exact ⟨M, e 0 + e 1, e 0, (2 : ℝ) • e 0, hM_ne, hμM, hML, hM0, hB_norm.trans hSup,
    hInf.trans hB_smin,
    clmPolyApply_chebyshevFilterPoly_eq_sub_chebyshevIter (by norm_num) (by norm_num) hM0⟩
end Witness
end Papers.arxiv_2407_02020
