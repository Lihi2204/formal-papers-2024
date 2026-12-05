module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Archit Agarwal, Subhash Chand Bhoria, Pramod Eyyunni, and Bibekananda Maji, "A divisor generating
q-series identity and its applications to probability theory and random graphs", arXiv:2405.01877v1,
https://arxiv.org/abs/2405.01877v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2405_01877.GenAcsRecurrence
public import Papers.arxiv_2405_01877.GuptaKumarPolynomial

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Polynomial Limit Theorems for Generalized Andrews--Crippa--Simon Recurrences

This module formalizes the rational coefficients $h_j$, the Gupta--Kumar series $P_k(a, q)$ and
its evaluation via the universal rational polynomials $P_k$, and the generalized and classical
Andrews--Crippa--Simon polynomial limit theorems from Section 3.2 of `arXiv:2405.01877`.

## Main declarations

- `acsPolyCoeff`, `acsPolyCoeff_zero`, `acsPolyCoeff_one`, `acsPolyCoeff_add_two`,
  `acsPolyCoeff_eq_zero_of_gt`: rational coefficients $h_j$ expressed via Stirling numbers of the
  second kind.
- `guptaKumarSeries`, `guptaKumarSeries_def`, `guptaKumarSeries_eq_tsum`,
  `guptaKumarSeries_zero_left`, `guptaKumarSeries_eq_aeval_guptaKumarPoly`,
  `guptaKumarSeries_one_eq_divisorFrakS`, `divisorFrakS_zero_one_eq`: the Gupta--Kumar series
  $P_k(a, q)$ and its polynomial and divisor-series evaluations.
- `tendsto_genAcsSeq_polynomial`, `tendsto_genAcsSeq_polynomial_aeval`,
  `tendsto_acsSeq_polynomial`, `tendsto_acsSeq_polynomial_aeval`: generalized and classical
  Andrews--Crippa--Simon polynomial limit theorems in both series and multivariate-polynomial forms.

## Source correspondence

Source paper: Agarwal--Bhoria--Eyyunni--Maji, `arXiv:2405.01877` (`main.tex`):
- `\label{definition h_j}` (`main.tex:643`): `acsPolyCoeff`, `acsPolyCoeff_zero`,
  `acsPolyCoeff_one`, `acsPolyCoeff_add_two`, `acsPolyCoeff_eq_zero_of_gt`.
- `\label{guptakumar polynomial}` (`main.tex:274`) and `\label{dilcher 2}` (`main.tex:233`):
  `guptaKumarSeries`, `guptaKumarSeries_def`, `guptaKumarSeries_eq_tsum`,
  `guptaKumarSeries_zero_left`, `guptaKumarSeries_eq_aeval_guptaKumarPoly`,
  `guptaKumarSeries_one_eq_divisorFrakS`, `divisorFrakS_zero_one_eq`.
- Theorem `\label{limit in polynomial form}` (`main.tex:673-687`, proof `1208-1264`) and Remark
  (`main.tex:688-689`, `\label{andrews crippa simmos's result with limit}` `main.tex:639`):
  `tendsto_genAcsSeq_polynomial`, `tendsto_genAcsSeq_polynomial_aeval`,
  `tendsto_acsSeq_polynomial`, `tendsto_acsSeq_polynomial_aeval`.

## Formalization notes

The polynomial limit theorems (`tendsto_genAcsSeq_polynomial`, `tendsto_genAcsSeq_polynomial_aeval`)
require the convergence hypothesis $\lVert a \rVert < 1$ (omitted in `main.tex:673-687`) and hold
without the auxiliary side condition $a f(1) = 0$ assumed in `main.tex:672`, as the
$a f(1) / (1 - a)$ shifts from telescoping and the generating function cancel identically.
-/

public section

namespace Papers.arxiv_2405_01877

open Finset Filter Topology
open scoped Nat

/-! ### Private analytic helpers -/

section Helpers

private lemma norm_qPochhammerInf_pow_succ_le {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    ‖TauCeti.qPochhammerInf (q ^ (n + 1)) q‖ ≤
      (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) := by
  have h1 : ‖1 - q ^ (n + 1)‖ ≤ 1 + ‖q‖ := by
    have hpow : ‖q ^ (n + 1)‖ ≤ ‖q‖ := by
      rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero n)
    exact (norm_sub_le (1 : ℂ) _).trans (by rw [norm_one]; linarith)
  have h2 : ‖q‖ * ‖q ^ (n + 1)‖ / (1 - ‖q‖) ≤ ‖q‖ / (1 - ‖q‖) :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg q)
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le)) (sub_pos.mpr hq).le
  exact (TauCeti.norm_qPochhammerInf_le hq (q ^ (n + 1))).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by positivity))

private lemma norm_inv_qPochhammer_self_le {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖(TauCeti.qPochhammer q q k)⁻¹‖ ≤
      2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖ := by
  have hqinf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q k
  have hinv : (TauCeti.qPochhammer q q k)⁻¹ =
      TauCeti.qPochhammerInf (q ^ (k + 1)) q / TauCeti.qPochhammerInf q q := by
    rw [← pow_succ' q k] at hfac
    have h1 : TauCeti.qPochhammer q q k ≠ 0 := left_ne_zero_of_mul (hfac ▸ hqinf)
    have h2 : TauCeti.qPochhammerInf (q ^ (k + 1)) q ≠ 0 := right_ne_zero_of_mul (hfac ▸ hqinf)
    rw [hfac]; field_simp [h1, h2]
  rw [hinv, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  exact (norm_qPochhammerInf_pow_succ_le hq k).trans (by gcongr; linarith)

private lemma summable_succ_pow_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ k) * r ^ n := by
  rcases eq_or_ne r 0 with rfl | hr_ne
  · exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      rw [Finset.mem_singleton] at hn; simp [zero_pow hn]
  · have hrn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
    have h := (summable_pow_mul_geometric_of_norm_lt_one k hrn).comp_injective Nat.succ_injective
    have h1 : Summable fun n : ℕ ↦ r * (((n + 1 : ℝ) ^ k) * r ^ n) :=
      h.congr fun n ↦ by simp only [Function.comp_apply, Nat.cast_succ, pow_succ']; ring
    exact (h1.mul_left r⁻¹).congr fun n ↦ by rw [← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]

private lemma norm_one_sub_ge {w : ℂ} {r : ℝ} (hw : ‖w‖ ≤ r) : 1 - r ≤ ‖1 - w‖ := by
  have h := norm_sub_norm_le (1 : ℂ) w
  rw [norm_one] at h; linarith

private lemma divisorFrakS_zero_param (m : ℕ) (c q : ℂ) :
    divisorFrakS m 0 c q = divisorS m c q := by
  have h0 : divisorS m 0 q = 0 := by rw [divisorS_def]; simp [pow_succ]
  rw [divisorFrakS_def, zero_mul, divisorR_def, Complex.polylog_zero, h0, add_zero, sub_zero]

end Helpers

/-! ### Rational coefficients $h_j$ and Gupta--Kumar series $P_k(a, q)$ -/

section PolynomialLimit

/-- Rational coefficients $h_j$ for the Andrews--Crippa--Simon polynomial limit theorem,
defined for $p \in \mathbb{Q}[X]$ by $h_0 = 0$, $h_1 = p(0)$, and for $j \ge 2$,
$$h_j = \sum_{i = j - 1}^{\deg p} (-1)^{i - j + 1} \binom{i - 1}{j - 2} i!
  \sum_{k = i}^{\deg p} c_k \tilde{s}(k, i),$$
where $\tilde{s}(k, i)$ is the Stirling number of the second kind. -/
def acsPolyCoeff (p : Polynomial ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => p.coeff 0
  | j + 2 =>
    ∑ i ∈ Finset.Icc (j + 1) p.natDegree,
      (-1 : ℚ) ^ (i - (j + 1)) * ((i - 1).choose j : ℚ) * (i.factorial : ℚ) *
        ∑ k ∈ Finset.Icc i p.natDegree, p.coeff k * (Nat.stirlingSecond k i : ℚ)

/-- Base value `acsPolyCoeff p 0 = 0`. -/
@[simp, grind =]
theorem acsPolyCoeff_zero (p : Polynomial ℚ) : acsPolyCoeff p 0 = 0 := by
  rw [acsPolyCoeff]

/-- Constant-term value `acsPolyCoeff p 1 = p.coeff 0`. -/
@[simp, grind =]
theorem acsPolyCoeff_one (p : Polynomial ℚ) : acsPolyCoeff p 1 = p.coeff 0 := by
  rw [acsPolyCoeff]

/-- Formula for `acsPolyCoeff p (j + 2)`. -/
theorem acsPolyCoeff_add_two (p : Polynomial ℚ) (j : ℕ) :
    acsPolyCoeff p (j + 2) =
      ∑ i ∈ Finset.Icc (j + 1) p.natDegree,
        (-1 : ℚ) ^ (i - (j + 1)) * ((i - 1).choose j : ℚ) * (i.factorial : ℚ) *
          ∑ k ∈ Finset.Icc i p.natDegree, p.coeff k * (Nat.stirlingSecond k i : ℚ) := by
  rw [acsPolyCoeff]

/-- Vanishing of `acsPolyCoeff p j` for all $j > \deg p + 1$. -/
theorem acsPolyCoeff_eq_zero_of_gt (p : Polynomial ℚ) {j : ℕ} (hj : p.natDegree + 1 < j) :
    acsPolyCoeff p j = 0 := by
  rcases j with _ | _ | j
  · exact acsPolyCoeff_zero p
  · omega
  · simp [acsPolyCoeff_add_two, Finset.Icc_eq_empty (by omega : ¬ j + 1 ≤ p.natDegree)]

/-- Gupta--Kumar series
$$P_k(a, q) = -\sum_{n = 1}^\infty \frac{\prod_{m = 0}^{n - 1} (a - q^{m + 1})}
  {(1 - q^n)^k (q; q)_n},$$
extending $-\sum_{n = 1}^\infty \frac{(q / a; q)_n a^n}{(1 - q^n)^k (q; q)_n}$ across $a = 0$. -/
noncomputable def guptaKumarSeries (k : ℕ) (a q : ℂ) : ℂ :=
  -∑' n : ℕ, prodSubPow a q (n + 1) /
    ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1))

/-- Definitional expansion of `guptaKumarSeries`. -/
theorem guptaKumarSeries_def (k : ℕ) (a q : ℂ) :
    guptaKumarSeries k a q =
      -∑' n : ℕ, prodSubPow a q (n + 1) /
        ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1)) := by
  rw [guptaKumarSeries]

/-- For $a \ne 0$, `guptaKumarSeries k a q` agrees with the $(q / a; q)_{n + 1} a^{n + 1}$ sum. -/
theorem guptaKumarSeries_eq_tsum (k : ℕ) {a : ℂ} (ha0 : a ≠ 0) (q : ℂ) :
    guptaKumarSeries k a q =
      -∑' n : ℕ, TauCeti.qPochhammer (q / a) q (n + 1) * a ^ (n + 1) /
        ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1)) := by
  rw [guptaKumarSeries_def]; congr 1
  exact tsum_congr fun n ↦ by rw [prodSubPow_eq_qPochhammer ha0 q (n + 1)]

/-- At $a = 0$, `guptaKumarSeries k 0 q` specializes to the Andrews--Crippa--Simon series
$\sum_{n = 1}^\infty \frac{(-1)^{n - 1} q^{\binom{n + 1}{2}}}{(1 - q^n)^k (q; q)_n}$. -/
theorem guptaKumarSeries_zero_left (k : ℕ) (q : ℂ) :
    guptaKumarSeries k 0 q =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
        ((1 - q ^ (n + 1)) ^ k * TauCeti.qPochhammer q q (n + 1)) := by
  rw [guptaKumarSeries_def, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  rw [prodSubPow_zero_left, pow_succ (-1 : ℂ) n]; ring

/-- Polynomial evaluation identity for `guptaKumarSeries`: for $k \ge 1$, $\lVert a \rVert < 1$,
and $\lVert q \rVert < 1$,
$$P_k(a, q) = P_k\bigl(\mathfrak{S}_{0, a, 1}(q), \dots, \mathfrak{S}_{k - 1, a, 1}(q)\bigr).$$ -/
theorem guptaKumarSeries_eq_aeval_guptaKumarPoly {k : ℕ} (hk : 1 ≤ k) {a q : ℂ}
    (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) :
    guptaKumarSeries k a q =
      MvPolynomial.aeval (fun j : Fin k ↦ divisorFrakS j.1 a 1 q) (guptaKumarPoly k) := by
  rw [guptaKumarSeries_def, ← tsum_gupta_kumar_poly_prod hk hq ha]
  exact congrArg Neg.neg (tsum_congr fun n ↦ by rw [prodSubPow_def])

/-- First-order specialization: for $\lVert a \rVert < 1$ and $\lVert q \rVert < 1$,
$P_1(a, q) = \mathfrak{S}_{0, a, 1}(q)$. -/
theorem guptaKumarSeries_one_eq_divisorFrakS {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) :
    guptaKumarSeries 1 a q = divisorFrakS 0 a 1 q := by
  simp [guptaKumarSeries_eq_aeval_guptaKumarPoly le_rfl ha hq, guptaKumarPoly_one]

/-- Explicit expansion of $\mathfrak{S}_{0, a, 1}(q)$ for $\lVert a \rVert < 1$:
$$\mathfrak{S}_{0, a, 1}(q) = \sum_{n = 1}^\infty \frac{q^n}{1 - q^n} -
  \left(\frac{a}{1 - a} + \sum_{n = 1}^\infty \frac{a^n q^n}{1 - q^n}\right).$$ -/
theorem divisorFrakS_zero_one_eq {a : ℂ} (ha : ‖a‖ < 1) (q : ℂ) :
    divisorFrakS 0 a 1 q =
      (∑' n : ℕ, q ^ (n + 1) / (1 - q ^ (n + 1))) -
        (a / (1 - a) + ∑' n : ℕ, a ^ (n + 1) * q ^ (n + 1) / (1 - q ^ (n + 1))) := by
  rw [divisorFrakS_def, divisorR_def, divisorS_def, divisorS_def, mul_one, Nat.cast_zero, neg_zero,
    Complex.polylog_zero_weight_eq ha]
  congr 1
  · exact tsum_congr fun n ↦ by simp
  · congr 1; exact tsum_congr fun n ↦ by simp

private lemma descFactorial_gf_eq (i : ℕ) (hi : 1 ≤ i) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' m : ℕ, ((m + 1).descFactorial i : ℂ) * z ^ m) =
      (i.factorial : ℂ) * z ^ (i - 1) / (1 - z) ^ (i + 1) := by
  let g : ℕ → ℕ := fun r ↦ r + (i - 1)
  have hg_inj : Function.Injective g := fun a b h ↦ by dsimp only [g] at h; omega
  have hg_out : Function.support (fun m ↦ ((m + 1).descFactorial i : ℂ) * z ^ m) ⊆ Set.range g := by
    intro m hm; rw [Function.mem_support] at hm
    have hle : i ≤ m + 1 := by
      by_contra hlt; apply hm
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hlt), Nat.cast_zero, zero_mul]
    exact ⟨m - (i - 1), by dsimp only [g]; omega⟩
  rw [← Function.Injective.tsum_eq hg_inj hg_out]
  have hsum := (hasSum_ringChoose_mul_pow ((i + 1 : ℕ) : ℂ) hz).mul_left
    ((i.factorial : ℂ) * z ^ (i - 1))
  rw [Complex.cpow_natCast] at hsum
  refine (hsum.congr_fun fun r ↦ ?_).tsum_eq.trans (by ring)
  dsimp only [g]
  have hri : r + (i - 1) + 1 = r + i := by omega
  rw [hri, Nat.descFactorial_eq_factorial_mul_choose, add_comm r i, Nat.choose_symm_add,
    show (i + 1 : ℕ) + (r : ℂ) - 1 = ((i + r : ℕ) : ℂ) by push_cast; ring, Ring.choose_natCast,
    Nat.cast_mul, pow_add z r (i - 1)]
  ring

private lemma poly_gf_eq (p : Polynomial ℚ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' m : ℕ, ((p.eval ((m + 1 : ℕ) : ℚ) : ℚ) : ℂ) * z ^ m) =
      ∑ j ∈ Finset.range (p.natDegree + 1), (acsPolyCoeff p (j + 1) : ℂ) / (1 - z) ^ (j + 1) := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hz; exact lt_irrefl 1 hz
  have hs_desc : ∀ i : ℕ, Summable fun m : ℕ ↦ ((m + 1).descFactorial i : ℂ) * z ^ m := fun i ↦
    Summable.of_norm <| (summable_succ_pow_mul_geom (norm_nonneg z) hz i).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun m ↦ by
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        have hle : ((m + 1).descFactorial i : ℝ) ≤ (m + 1 : ℝ) ^ i := by
          exact_mod_cast Nat.descFactorial_le_pow (m + 1) i
        exact mul_le_mul_of_nonneg_right hle (pow_nonneg (norm_nonneg z) m)
  have heval : ∀ m : ℕ, ((p.eval ((m + 1 : ℕ) : ℚ) : ℚ) : ℂ) * z ^ m =
      (p.coeff 0 : ℂ) * z ^ m +
        ∑ k ∈ Finset.Icc 1 p.natDegree, ∑ i ∈ Finset.Icc 1 k,
          (p.coeff k : ℂ) * (Nat.stirlingSecond k i : ℂ) *
            (((m + 1).descFactorial i : ℂ) * z ^ m) := fun m ↦ by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ']
    push_cast
    rw [add_comm, add_mul, pow_zero, mul_one, Finset.sum_mul]
    congr 1
    rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel]
    simp_rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial (m + 1) (k + 1)
    rw [Finset.sum_range_succ', Nat.stirlingSecond_succ_zero, zero_mul, add_zero] at hpow
    have hpowC : (((m + 1 : ℕ) : ℂ) ^ (k + 1)) = ∑ i ∈ Finset.range (k + 1),
        (Nat.stirlingSecond (k + 1) (i + 1) : ℂ) * ((m + 1).descFactorial (i + 1) : ℂ) := by
      exact_mod_cast hpow
    rw [show 1 + k = k + 1 by omega, Order.succ_eq_add_one, Nat.add_sub_cancel,
      ← Nat.cast_add_one, hpowC, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [show 1 + i = i + 1 by omega]; ring
  simp_rw [heval]
  have hs0 : Summable fun m : ℕ ↦ (p.coeff 0 : ℂ) * z ^ m :=
    (summable_geometric_of_norm_lt_one hz).mul_left _
  have hs_sum : ∀ k ∈ Finset.Icc 1 p.natDegree, ∀ i ∈ Finset.Icc 1 k,
      Summable fun m : ℕ ↦ (p.coeff k : ℂ) * (Nat.stirlingSecond k i : ℂ) *
        (((m + 1).descFactorial i : ℂ) * z ^ m) := fun k _ i _ ↦ (hs_desc i).mul_left _
  rw [hs0.tsum_add (summable_sum fun k hk ↦ summable_sum fun i hi ↦ hs_sum k hk i hi),
    tsum_mul_left, tsum_geometric_of_norm_lt_one hz,
    Summable.tsum_finsetSum fun k hk ↦ summable_sum fun i hi ↦ hs_sum k hk i hi]
  let F : ℕ → ℕ → ℕ → ℂ := fun k i j ↦
    (p.coeff k : ℂ) * (Nat.stirlingSecond k i : ℂ) *
      ((i.factorial : ℂ) * ((-1 : ℂ) ^ (i - 1 - j) * ((i - 1).choose j : ℂ) / (1 - z) ^ (j + 2)))
  have h1 : ∀ k ∈ Finset.Icc 1 p.natDegree,
      (∑' m : ℕ, ∑ i ∈ Finset.Icc 1 k, (p.coeff k : ℂ) * (Nat.stirlingSecond k i : ℂ) *
        (((m + 1).descFactorial i : ℂ) * z ^ m)) =
      ∑ i ∈ Finset.Icc 1 p.natDegree, ∑ j ∈ Finset.range p.natDegree,
        if i ≤ k ∧ j < i then F k i j else 0 := by
    intro k hk
    rw [Summable.tsum_finsetSum fun i hi ↦ hs_sum k hk i hi]
    have hstep1 : ∀ i ∈ Finset.Icc 1 k,
        (∑' m : ℕ, (p.coeff k : ℂ) * (Nat.stirlingSecond k i : ℂ) *
          (((m + 1).descFactorial i : ℂ) * z ^ m)) =
        ∑ j ∈ Finset.range p.natDegree, if j < i then F k i j else 0 := by
      intro i hi
      rw [tsum_mul_left, descFactorial_gf_eq i (Finset.mem_Icc.mp hi).1 hz]
      have hpow : z ^ (i - 1) = ∑ j ∈ Finset.range i,
          (-1 : ℂ) ^ (i - 1 - j) * ((i - 1).choose j : ℂ) * (1 - z) ^ (i - 1 - j) := by
        have hb := add_pow (1 : ℂ) (-(1 - z)) (i - 1)
        rw [show 1 + -(1 - z) = z by ring, Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1] at hb
        rw [hb]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [one_pow, one_mul, neg_pow]; ring
      have hsum_i : (p.coeff k : ℂ) * (Nat.stirlingSecond k i : ℂ) *
            ((i.factorial : ℂ) * z ^ (i - 1) / (1 - z) ^ (i + 1)) =
          ∑ j ∈ Finset.range i, F k i j := by
        rw [hpow, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hji : j ≤ i - 1 := by have := Finset.mem_range.mp hj; omega
        have hexp : i + 1 = (i - 1 - j) + (j + 2) := by omega
        dsimp only [F]; rw [hexp, pow_add (1 - z)]; field_simp [h1z]
      rw [hsum_i, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [Finset.mem_range, Finset.mem_filter]
      have hip : i ≤ p.natDegree := (Finset.mem_Icc.mp hi).2.trans (Finset.mem_Icc.mp hk).2
      omega
    rw [Finset.sum_congr rfl hstep1]
    have hfilter_i : (∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.range p.natDegree,
          if j < i then F k i j else 0) =
        ∑ i ∈ Finset.Icc 1 p.natDegree, if i ≤ k then
          ∑ j ∈ Finset.range p.natDegree, if j < i then F k i j else 0 else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i; simp only [Finset.mem_Icc, Finset.mem_filter]
      have hkp : k ≤ p.natDegree := (Finset.mem_Icc.mp hk).2
      omega
    rw [hfilter_i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hik : i ≤ k <;> simp [hik]
  have hinner : (∑ k ∈ Finset.Icc 1 p.natDegree, ∑' m : ℕ, ∑ i ∈ Finset.Icc 1 k,
        (p.coeff k : ℂ) * (Nat.stirlingSecond k i : ℂ) *
          (((m + 1).descFactorial i : ℂ) * z ^ m)) =
      ∑ j ∈ Finset.range p.natDegree, (acsPolyCoeff p (j + 2) : ℂ) / (1 - z) ^ (j + 2) := by
    have hswap3 : (∑ k ∈ Finset.Icc 1 p.natDegree, ∑' m : ℕ, ∑ i ∈ Finset.Icc 1 k,
          (p.coeff k : ℂ) * (Nat.stirlingSecond k i : ℂ) *
            (((m + 1).descFactorial i : ℂ) * z ^ m)) =
        ∑ j ∈ Finset.range p.natDegree, ∑ i ∈ Finset.Icc 1 p.natDegree,
          ∑ k ∈ Finset.Icc 1 p.natDegree, if i ≤ k ∧ j < i then F k i j else 0 :=
      calc _ = ∑ k ∈ Finset.Icc 1 p.natDegree, ∑ i ∈ Finset.Icc 1 p.natDegree,
            ∑ j ∈ Finset.range p.natDegree, if i ≤ k ∧ j < i then F k i j else 0 :=
          Finset.sum_congr rfl h1
        _ = ∑ k ∈ Finset.Icc 1 p.natDegree, ∑ j ∈ Finset.range p.natDegree,
            ∑ i ∈ Finset.Icc 1 p.natDegree, if i ≤ k ∧ j < i then F k i j else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ j ∈ Finset.range p.natDegree, ∑ k ∈ Finset.Icc 1 p.natDegree,
            ∑ i ∈ Finset.Icc 1 p.natDegree, if i ≤ k ∧ j < i then F k i j else 0 :=
          Finset.sum_comm
        _ = ∑ j ∈ Finset.range p.natDegree, ∑ i ∈ Finset.Icc 1 p.natDegree,
            ∑ k ∈ Finset.Icc 1 p.natDegree, if i ≤ k ∧ j < i then F k i j else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap3]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < p.natDegree := Finset.mem_range.mp hj
    rw [acsPolyCoeff_add_two]
    push_cast
    rw [Finset.sum_div]
    have hsplit : (∑ i ∈ Finset.Icc 1 p.natDegree, ∑ k ∈ Finset.Icc 1 p.natDegree,
          if i ≤ k ∧ j < i then F k i j else 0) =
        ∑ i ∈ Finset.Icc (j + 1) p.natDegree, ∑ k ∈ Finset.Icc i p.natDegree, F k i j := by
      have hi_split : ∀ i ∈ Finset.Icc 1 p.natDegree,
          (∑ k ∈ Finset.Icc 1 p.natDegree, if i ≤ k ∧ j < i then F k i j else 0) =
          if j < i then ∑ k ∈ Finset.Icc i p.natDegree, F k i j else 0 := fun i hi ↦ by
        by_cases hji : j < i
        · simp only [hji, and_true, ↓reduceIte, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext k; simp only [Finset.mem_Icc, Finset.mem_filter]
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1; omega
        · simp [hji]
      rw [Finset.sum_congr rfl hi_split, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    rw [hsplit]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [F]
    have hsub : i - (j + 1) = i - 1 - j := by omega
    rw [hsub]; ring
  rw [Finset.sum_range_succ', acsPolyCoeff_one, hinner, pow_one]
  ring

/-- Generalized Andrews--Crippa--Simon polynomial limit theorem (series form): for
$p \in \mathbb{Q}[X]$ and $a, q \in \mathbb{C}$ with $\lVert a \rVert < 1$, $\lVert q \rVert < 1$,
$$\lim_{\ell \to \infty} \left(\sum_{n = 1}^\ell p(n) - \frac{a}{1 - a} p(\ell + 1) -
  \frac{1 - a q^\ell}{1 - a} t_\ell(a, q)\right) = \sum_{j = 1}^\infty h_j P_j(a, q).$$ -/
theorem tendsto_genAcsSeq_polynomial (p : Polynomial ℚ) {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) :
    Tendsto
      (fun l : ℕ ↦
        (∑ n ∈ Finset.Icc 1 l, ((p.eval (n : ℚ) : ℚ) : ℂ)) -
          a / (1 - a) * ((p.eval ((l + 1 : ℕ) : ℚ) : ℚ) : ℂ) -
          (1 - a * q ^ l) / (1 - a) *
            genAcsSeq (fun n ↦ ((p.eval (n : ℚ) : ℚ) : ℂ)) a q l)
      atTop
      (𝓝 (∑' j : ℕ, (acsPolyCoeff p (j + 1) : ℂ) * guptaKumarSeries (j + 1) a q)) := by
  let C : ℝ := ∑ k ∈ Finset.range (p.natDegree + 1), ‖(p.coeff k : ℂ)‖
  have hf_bd : ∃ C₀ d, 0 ≤ C₀ ∧ ∀ n : ℕ, 1 ≤ n →
      ‖((p.eval (n : ℚ) : ℚ) : ℂ)‖ ≤ C₀ * (n : ℝ) ^ d := by
    refine ⟨C, p.natDegree, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun n hn ↦ ?_⟩
    rw [Polynomial.eval_eq_sum_range, Rat.cast_sum]
    push_cast
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hkn : k ≤ p.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hn) hkn) (norm_nonneg _)
  have hmain := tendsto_genAcsSeq_sub ha hq hf_bd
  have hqk : ∀ k : ℕ, ‖q ^ (k + 1)‖ < 1 := fun k ↦ by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  have hrw : (-∑' n : ℕ, prodSubPow a q (n + 1) / TauCeti.qPochhammer q q (n + 1) *
        ∑' m : ℕ, ((p.eval ((m + 1 : ℕ) : ℚ) : ℚ) : ℂ) * (q ^ (n + 1)) ^ m) =
      ∑' j : ℕ, (acsPolyCoeff p (j + 1) : ℂ) * guptaKumarSeries (j + 1) a q := by
    have hgf : ∀ n : ℕ, (∑' m : ℕ, ((p.eval ((m + 1 : ℕ) : ℚ) : ℚ) : ℂ) * (q ^ (n + 1)) ^ m) =
        ∑ j ∈ Finset.range (p.natDegree + 1),
          (acsPolyCoeff p (j + 1) : ℂ) / (1 - q ^ (n + 1)) ^ (j + 1) :=
      fun n ↦ poly_gf_eq p (hqk n)
    simp_rw [hgf, Finset.mul_sum]
    obtain ⟨CA, ρ, hCA, hρ0, hρ1, hA⟩ := prodSubPow_norm_bound ha hq
    let Cq : ℝ := 2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
    have hs_j : ∀ j : ℕ, Summable fun n : ℕ ↦
        prodSubPow a q (n + 1) / TauCeti.qPochhammer q q (n + 1) *
          ((acsPolyCoeff p (j + 1) : ℂ) / (1 - q ^ (n + 1)) ^ (j + 1)) := fun j ↦
      Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ0 hρ1).mul_left
        (CA * ρ * Cq * ‖(acsPolyCoeff p (j + 1) : ℂ)‖ / (1 - ‖q‖) ^ (j + 1))) fun n ↦ by
          have hden : 1 - ‖q‖ ≤ ‖1 - q ^ (n + 1)‖ := norm_one_sub_ge
            (by rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero n))
          rw [norm_mul, div_eq_mul_inv, norm_mul, norm_div, norm_pow]
          have h1 := mul_le_mul (hA (n + 1)) (norm_inv_qPochhammer_self_le hq (n + 1))
            (norm_nonneg _) (by positivity)
          have h2 : ‖(acsPolyCoeff p (j + 1) : ℂ)‖ / ‖1 - q ^ (n + 1)‖ ^ (j + 1) ≤
              ‖(acsPolyCoeff p (j + 1) : ℂ)‖ / (1 - ‖q‖) ^ (j + 1) :=
            div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos (sub_pos.mpr hq) _)
              (pow_le_pow_left₀ (sub_pos.mpr hq).le hden _)
          calc ‖prodSubPow a q (n + 1)‖ * ‖(TauCeti.qPochhammer q q (n + 1))⁻¹‖ *
                  (‖(acsPolyCoeff p (j + 1) : ℂ)‖ / ‖1 - q ^ (n + 1)‖ ^ (j + 1))
              ≤ (CA * ρ ^ (n + 1) * Cq) *
                  (‖(acsPolyCoeff p (j + 1) : ℂ)‖ / (1 - ‖q‖) ^ (j + 1)) :=
                mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = CA * ρ * Cq * ‖(acsPolyCoeff p (j + 1) : ℂ)‖ / (1 - ‖q‖) ^ (j + 1) * ρ ^ n := by
                rw [pow_succ]; ring
    rw [Summable.tsum_finsetSum fun j _ ↦ hs_j j, ← Finset.sum_neg_distrib,
      tsum_eq_sum (s := Finset.range (p.natDegree + 1)) fun j hj ↦ by
        rw [Finset.mem_range, not_lt] at hj
        rw [acsPolyCoeff_eq_zero_of_gt p (by omega), Rat.cast_zero, zero_mul]]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [guptaKumarSeries_def, mul_neg, neg_inj, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  rwa [hrw] at hmain

/-- Generalized Andrews--Crippa--Simon polynomial limit theorem (multivariate-polynomial form):
for $p \in \mathbb{Q}[X]$ and $a, q \in \mathbb{C}$ with $\lVert a \rVert < 1$ and
$\lVert q \rVert < 1$,
$$\lim_{\ell \to \infty} \left(\sum_{n = 1}^\ell p(n) - \frac{a}{1 - a} p(\ell + 1) -
  \frac{1 - a q^\ell}{1 - a} t_\ell(a, q)\right) =
  \sum_{j = 1}^\infty h_j P_j\bigl(\mathfrak{S}_{0, a, 1}(q), \dots,
    \mathfrak{S}_{j - 1, a, 1}(q)\bigr).$$ -/
theorem tendsto_genAcsSeq_polynomial_aeval (p : Polynomial ℚ) {a q : ℂ}
    (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) :
    Tendsto
      (fun l : ℕ ↦
        (∑ n ∈ Finset.Icc 1 l, ((p.eval (n : ℚ) : ℚ) : ℂ)) -
          a / (1 - a) * ((p.eval ((l + 1 : ℕ) : ℚ) : ℚ) : ℂ) -
          (1 - a * q ^ l) / (1 - a) *
            genAcsSeq (fun n ↦ ((p.eval (n : ℚ) : ℚ) : ℂ)) a q l)
      atTop
      (𝓝 (∑' j : ℕ, (acsPolyCoeff p (j + 1) : ℂ) *
        MvPolynomial.aeval (fun i : Fin (j + 1) ↦ divisorFrakS i.1 a 1 q)
          (guptaKumarPoly (j + 1)))) := by
  have h := tendsto_genAcsSeq_polynomial p ha hq
  have hrw : (∑' j : ℕ, (acsPolyCoeff p (j + 1) : ℂ) * guptaKumarSeries (j + 1) a q) =
      ∑' j : ℕ, (acsPolyCoeff p (j + 1) : ℂ) *
        MvPolynomial.aeval (fun i : Fin (j + 1) ↦ divisorFrakS i.1 a 1 q)
          (guptaKumarPoly (j + 1)) :=
    tsum_congr fun j ↦ by rw [guptaKumarSeries_eq_aeval_guptaKumarPoly (Nat.succ_pos j) ha hq]
  rwa [hrw] at h

/-- Andrews--Crippa--Simon polynomial limit theorem ($a = 0$ specialization, series form): for
$p \in \mathbb{Q}[X]$ and $\lVert q \rVert < 1$,
$$\lim_{n \to \infty} \left(\sum_{i = 1}^n p(i) - t_n(q)\right) =
  \sum_{j = 1}^\infty h_j P_j(0, q).$$ -/
theorem tendsto_acsSeq_polynomial (p : Polynomial ℚ) {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto
      (fun n : ℕ ↦
        (∑ i ∈ Finset.Icc 1 n, ((p.eval (i : ℚ) : ℚ) : ℂ)) -
          acsSeq (fun i ↦ ((p.eval (i : ℚ) : ℚ) : ℂ)) q n)
      atTop
      (𝓝 (∑' j : ℕ, (acsPolyCoeff p (j + 1) : ℂ) * guptaKumarSeries (j + 1) 0 q)) := by
  simpa [genAcsSeq_zero_left] using tendsto_genAcsSeq_polynomial p (a := 0) (by simp) hq

/-- Andrews--Crippa--Simon polynomial limit theorem ($a = 0$ specialization, polynomial form): for
$p \in \mathbb{Q}[X]$ and $\lVert q \rVert < 1$,
$$\lim_{n \to \infty} \left(\sum_{i = 1}^n p(i) - t_n(q)\right) =
  \sum_{j = 1}^\infty h_j P_j\bigl(S_{0, 1}(q), \dots, S_{j - 1, 1}(q)\bigr).$$ -/
theorem tendsto_acsSeq_polynomial_aeval (p : Polynomial ℚ) {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto
      (fun n : ℕ ↦
        (∑ i ∈ Finset.Icc 1 n, ((p.eval (i : ℚ) : ℚ) : ℂ)) -
          acsSeq (fun i ↦ ((p.eval (i : ℚ) : ℚ) : ℂ)) q n)
      atTop
      (𝓝 (∑' j : ℕ, (acsPolyCoeff p (j + 1) : ℂ) *
        MvPolynomial.aeval (fun i : Fin (j + 1) ↦ divisorS i.1 1 q)
          (guptaKumarPoly (j + 1)))) := by
  have h := tendsto_genAcsSeq_polynomial_aeval p (a := 0) (by simp) hq
  simpa [genAcsSeq_zero_left, divisorFrakS_zero_param] using h

end PolynomialLimit

end Papers.arxiv_2405_01877
