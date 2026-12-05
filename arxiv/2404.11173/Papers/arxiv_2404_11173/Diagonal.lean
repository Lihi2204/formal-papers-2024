module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmutzhard-Höfler, "A simple
   derivation of the integrals of products of Legendre polynomials with logarithmic weight",
   arXiv:2404.11173, https://arxiv.org/abs/2404.11173. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11173.OffDiagonal

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Diagonal Logarithmic-Weighted Shifted Legendre Product Integrals

Formalizes the diagonal closed-form evaluations and recurrence derivations for integrals of
squared shifted Legendre polynomials against the logarithmic weight $\log x$ on $[0, 1]$,
following Sebastian Schmutzhard-Höfler, *A simple derivation of the integrals of products of
Legendre polynomials with logarithmic weight*, `arXiv:2404.11173`:

$$N_{n,n} := \int_0^1 \bigl(P_n(2x - 1)\bigr)^2 \log(x)\, dx.$$

In Lean under standard Lean axioms, we establish:
1. **Degree-one base evaluation**: `3 N_{1,1} = -4 / 3` and `N_{1,1} = -4 / 9` from
   `P_1(2x - 1) = 2x - 1` and monomial logarithmic moments on `[0, 1]` (complementing
   `N_{0,0} = -1`).
2. **Shifted Bonnet reduction and three-term diagonal identity**: the divided shifted recurrence for
   `P_n(2x - 1)` when `1 < n`, the single-step integral reduction for `N_{n,n}` in terms of
   `N_{n,n-2}`, and the three-term identity expressing `(2n + 1) N_{n,n}` in terms of
   `(2n - 1) N_{n-1,n-1}`, `N_{n+1,n-1}`, and `N_{n,n-2}`.
3. **Diagonal recurrence and closed-form sum**: substitution of the off-diagonal closed forms for
   `N_{n+1,n-1}` and `N_{n,n-2}` to obtain
   `(2n + 1) N_{n,n} = (2n - 1) N_{n-1,n-1} - 2 / ((2n - 1) * 2n * (2n + 1))`
   and telescoping induction to obtain
   `(2n + 1) N_{n,n} = -1 - 2 ∑ j ∈ Finset.Icc 1 n, 1 / ((2j - 1) * 2j * (2j + 1))`
   both for `1 < n` and unconditionally for every `n : ℕ`.
4. **Concrete diagonal evaluations and sharpness**: exact rational values at `n = 2`
   (`N_{2,2} = -41 / 150`) and `n = 3` (`N_{3,3} = -289 / 1470`), and a sharpness witness at
   `n = 1` confirming that the off-diagonal closed form does not apply on the diagonal.

## Main declarations

* **Degree-one base evaluations**:
  `Papers.arxiv_2404_11173.three_mul_legendreLogProductIntegral_one_one`,
  `Papers.arxiv_2404_11173.legendreLogProductIntegral_one_one`.
* **Shifted recurrence and diagonal reduction**:
  `Papers.arxiv_2404_11173.aeval_shifted_legendre_eq_sub_of_one_lt`,
  `Papers.arxiv_2404_11173.legendreLogProductIntegral_self_eq_integral_sub`,
  `Papers.arxiv_2404_11173.two_mul_add_one_mul_legendreLogProductIntegral_self_eq_three_term`.
* **Diagonal recurrence and closed-form sum**:
  `Papers.arxiv_2404_11173.mul_legendreLogProductIntegral_self_recurrence`,
  `Papers.arxiv_2404_11173.mul_legendreLogProductIntegral_self_recurrence_of_one_le`,
  `Papers.arxiv_2404_11173.mul_legendreLogProductIntegral_self_eq_sum`,
  `Papers.arxiv_2404_11173.mul_legendreLogProductIntegral_self_eq_sum_of_one_lt`,
  `Papers.arxiv_2404_11173.legendreLogProductIntegral_self_eq`.
* **Concrete evaluations and sharpness**:
  `Papers.arxiv_2404_11173.five_mul_legendreLogProductIntegral_two_two`,
  `Papers.arxiv_2404_11173.legendreLogProductIntegral_two_two`,
  `Papers.arxiv_2404_11173.seven_mul_legendreLogProductIntegral_three_three`,
  `Papers.arxiv_2404_11173.legendreLogProductIntegral_three_three`,
  `Papers.arxiv_2404_11173.legendreLogProductIntegral_one_one_ne_offDiagonal_formula`.

## Source correspondence

Anchored to `intloglegleg.tex` (`arXiv:2404.11173`):
* Section 2, Theorem 2 (`\label{thm_neqm}`, lines 307–317):
  - `\label{eq_N00}` (line 309): `legendreLogProductIntegral_zero_zero` (in `OffDiagonal`).
  - `\label{eq_N11}` (line 310): `three_mul_legendreLogProductIntegral_one_one`,
    `legendreLogProductIntegral_one_one`.
  - Recurrence step for $n > 1$ (line 314): `mul_legendreLogProductIntegral_self_recurrence`
    (and `mul_legendreLogProductIntegral_self_recurrence_of_one_le` for $n \ge 1$).
  - Closed-form sum for $n > 1$ (line 315) and general $n \in \mathbb{N}$
    (Section 1, lines 139–140): `mul_legendreLogProductIntegral_self_eq_sum_of_one_lt`,
    `mul_legendreLogProductIntegral_self_eq_sum`, `legendreLogProductIntegral_self_eq`.
* Section 2, proof of Theorem 2:
  - `\label{eq_legrecurrence1a}` (line 324): `aeval_shifted_legendre_eq_sub_of_one_lt`.
  - `\label{eq_Nnn}` (lines 329–334): `legendreLogProductIntegral_self_eq_integral_sub`.
  - `\label{eq_legrecurrence2b}` (line 337) & intermediate expansion (lines 341–344):
    `two_mul_add_one_mul_legendreLogProductIntegral_self_eq_three_term`.
-/

public section

namespace Papers.arxiv_2404_11173

open Filter MeasureTheory PaperLib.Polynomial Polynomial Set
open scoped Topology

private lemma diag_intervalIntegrable_mul_log {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (uIcc a b)) :
    IntervalIntegrable (fun x ↦ f x * Real.log x) volume a b := by
  simpa only [mul_comm] using (intervalIntegral.intervalIntegrable_log' (a := a) (b := b))
    |>.mul_continuousOn hf

private lemma diag_integral_pow_mul_log_zero_one (k : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ k * Real.log x = -1 / ((k : ℝ) + 1) ^ 2 := by
  set c : ℝ := (k : ℝ) + 1
  have hc_pos : 0 < c := by positivity
  have hc_ne : c ≠ 0 := hc_pos.ne'
  let F : ℝ → ℝ := fun x ↦ x ^ (k + 1) * Real.log x / c - x ^ (k + 1) / c ^ 2
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (x ^ k * Real.log x) x := by
    intro x hx
    have hx_ne : x ≠ 0 := hx.1.ne'
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (k + 1) * Real.log t)
        (c * x ^ k * Real.log x + x ^ (k + 1) * x⁻¹) x := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ (k + 1)) (c * x ^ k) x := by
        simpa [c, Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (k + 1) x
      exact hp.mul (Real.hasDerivAt_log hx_ne)
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ (k + 1)) (c * x ^ k) x := by
      simpa [c, Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (k + 1) x
    have hdF := (hd1.div_const c).sub (hd2.div_const (c ^ 2))
    refine hdF.congr_deriv ?_
    have hpow : x ^ (k + 1) * x⁻¹ = x ^ k := by
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hx_ne, mul_one]
    rw [hpow]
    field_simp [hc_ne]
    ring
  have hint : IntervalIntegrable (fun x ↦ x ^ k * Real.log x) volume 0 1 :=
    diag_intervalIntegrable_mul_log (continuous_pow k).continuousOn
  have hlim0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlogpow : Tendsto (fun x : ℝ ↦ x ^ (k + 1) * Real.log x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hrpow := tendsto_log_mul_rpow_nhdsGT_zero (r := ((k + 1 : ℕ) : ℝ)) (by positivity)
      refine hrpow.congr' (eventually_mem_nhdsWithin.mono fun x hx ↦ ?_)
      rw [Real.rpow_natCast, mul_comm]
    have hpow0 : Tendsto (fun x : ℝ ↦ x ^ (k + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds ((continuous_pow (k + 1)).tendsto (0 : ℝ))
    have hF0 := (hlogpow.div_const c).sub (hpow0.div_const (c ^ 2))
    simpa [F] using hF0
  have hlim1 : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (F 1)) := by
    have hcont : ContinuousAt F 1 :=
      (((continuousAt_id.pow (k + 1)).mul (Real.continuousAt_log one_ne_zero)).div_const c).sub
        ((continuousAt_id.pow (k + 1)).div_const (c ^ 2))
    exact tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hint
    hlim0 hlim1
  simpa [F, c, Real.log_one, neg_div] using hftc

/-! ### 1. Degree-One Base Evaluation -/

/-- At degree `1`, `3 * N_{1,1} = -4 / 3`, obtained by expanding `P_1(2x - 1)^2 = (2x - 1)^2` and
integrating monomial logarithmic moments on `[0, 1]`. -/
theorem three_mul_legendreLogProductIntegral_one_one :
    (3 : ℝ) * legendreLogProductIntegral 1 1 = -4 / 3 := by
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ (4 : ℝ) * (x ^ 2 * Real.log x)) volume 0 1 :=
    (diag_intervalIntegrable_mul_log (continuous_pow 2).continuousOn).const_mul 4
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ (4 : ℝ) * (x ^ 1 * Real.log x)) volume 0 1 :=
    (diag_intervalIntegrable_mul_log (continuous_pow 1).continuousOn).const_mul 4
  have hint0 : IntervalIntegrable (fun x : ℝ ↦ x ^ 0 * Real.log x) volume 0 1 :=
    diag_intervalIntegrable_mul_log (continuous_pow 0).continuousOn
  have hrew :
      (fun x : ℝ ↦
        aeval (2 * x - 1) (legendre 1) * aeval (2 * x - 1) (legendre 1) * Real.log x) =
      fun x : ℝ ↦
        ((4 : ℝ) * (x ^ 2 * Real.log x) - (4 : ℝ) * (x ^ 1 * Real.log x)) + x ^ 0 * Real.log x := by
    ext x
    rw [aeval_shifted_legendre_one]
    ring
  have h11 : legendreLogProductIntegral 1 1 = -4 / 9 := by
    rw [legendreLogProductIntegral_def, hrew,
      intervalIntegral.integral_add (hint2.sub hint1) hint0,
      intervalIntegral.integral_sub hint2 hint1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      diag_integral_pow_mul_log_zero_one 2, diag_integral_pow_mul_log_zero_one 1,
      diag_integral_pow_mul_log_zero_one 0]
    norm_num
  rw [h11]
  norm_num

/-- Exact diagonal evaluation at degree `1`: `N_{1,1} = -4 / 9`. -/
theorem legendreLogProductIntegral_one_one :
    legendreLogProductIntegral 1 1 = -4 / 9 := by
  have h := three_mul_legendreLogProductIntegral_one_one
  linarith

/-! ### 2. Shifted Bonnet Recurrence and Diagonal Three-Term Reduction -/

/-- Divided shifted Bonnet three-term recurrence when `1 < n`:
`P_n(2x - 1) = ((2n - 1) / n) (2x - 1) P_{n-1}(2x - 1) - ((n - 1) / n) P_{n-2}(2x - 1)`. -/
theorem aeval_shifted_legendre_eq_sub_of_one_lt {n : ℕ} (hn : 1 < n) (x : ℝ) :
    aeval (2 * x - 1) (legendre n) =
      (2 * (n : ℝ) - 1) / (n : ℝ) * (2 * x - 1) * aeval (2 * x - 1) (legendre (n - 1)) -
        ((n : ℝ) - 1) / (n : ℝ) * aeval (2 * x - 1) (legendre (n - 2)) := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hrec := mul_aeval_shifted_legendre_of_one_lt hn x
  field_simp [hn_ne]
  linear_combination hrec

/-- Single-step diagonal integral reduction for `N_{n,n}` when `1 < n`:
`N_{n,n} = ((2n - 1) / n) ∫_0^1 P_n(2x - 1) (2x - 1) P_{n-1}(2x - 1) log x dx`
`- ((n - 1) / n) N_{n,n-2}`. -/
theorem legendreLogProductIntegral_self_eq_integral_sub {n : ℕ} (hn : 1 < n) :
    legendreLogProductIntegral n n =
      (2 * (n : ℝ) - 1) / (n : ℝ) *
          (∫ x in (0 : ℝ)..1,
            aeval (2 * x - 1) (legendre n) * (2 * x - 1) *
              aeval (2 * x - 1) (legendre (n - 1)) * Real.log x) -
        ((n : ℝ) - 1) / (n : ℝ) * legendreLogProductIntegral n (n - 2) := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hstep := mul_legendreLogProductIntegral_eq_integral_sub hn n
  have hcongr :
      (∫ x in (0 : ℝ)..1,
        (2 * x - 1) * aeval (2 * x - 1) (legendre n) *
          aeval (2 * x - 1) (legendre (n - 1)) * Real.log x) =
      ∫ x in (0 : ℝ)..1,
        aeval (2 * x - 1) (legendre n) * (2 * x - 1) *
          aeval (2 * x - 1) (legendre (n - 1)) * Real.log x := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  rw [hcongr] at hstep
  have hdiv := congrArg (fun t : ℝ ↦ t / (n : ℝ)) hstep
  simp only [mul_div_cancel_left₀ _ hn_ne] at hdiv
  rw [hdiv]
  ring

/-- Three-term diagonal identity for `(2n + 1) N_{n,n}` when `1 < n`:
`(2n + 1) N_{n,n} = (2n - 1) N_{n-1,n-1} + ((2n - 1) / n) (n + 1) N_{n+1,n-1}`
`- (2n + 1) ((n - 1) / n) N_{n,n-2}`. -/
theorem two_mul_add_one_mul_legendreLogProductIntegral_self_eq_three_term
    {n : ℕ} (hn : 1 < n) :
    (2 * (n : ℝ) + 1) * legendreLogProductIntegral n n =
      (2 * (n : ℝ) - 1) * legendreLogProductIntegral (n - 1) (n - 1) +
        (2 * (n : ℝ) - 1) / (n : ℝ) * ((n : ℝ) + 1) *
          legendreLogProductIntegral (n + 1) (n - 1) -
        (2 * (n : ℝ) + 1) * (((n : ℝ) - 1) / (n : ℝ)) *
          legendreLogProductIntegral n (n - 2) := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn1 : 1 ≤ n := by omega
  have hrec := mul_legendreLogProductIntegral_recurrence hn1 hn
  field_simp [hn_ne]
  linear_combination hrec

/-! ### 3. Main Diagonal Recurrence and Closed-Form Sum -/

private lemma diagonal_rational_step {n : ℕ} (hn : 1 < n) :
    (2 * (n : ℝ) - 1) / (n : ℝ) * ((n : ℝ) + 1) *
        ((-1 : ℝ) ^ ((n + 1) + (n - 1) + 1) /
          ((((n + 1 : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ)) *
            (((n + 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) + 1))) -
      (2 * (n : ℝ) + 1) * (((n : ℝ) - 1) / (n : ℝ)) *
        ((-1 : ℝ) ^ (n + (n - 2) + 1) /
          (((n : ℝ) - ((n - 2 : ℕ) : ℝ)) * ((n : ℝ) + ((n - 2 : ℕ) : ℝ) + 1))) =
      -(2 / ((2 * (n : ℝ) - 1) * (2 * (n : ℝ)) * (2 * (n : ℝ) + 1))) := by
  have hn_r : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have h2nm1 : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have h2np1 : 2 * (n : ℝ) + 1 ≠ 0 := by linarith
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hn2_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hpow1 : (-1 : ℝ) ^ ((n + 1) + (n - 1) + 1) = -1 := by
    have hexp : (n + 1) + (n - 1) + 1 = 2 * n + 1 := by omega
    rw [hexp, pow_add, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, pow_one, one_mul]
  have hpow2 : (-1 : ℝ) ^ (n + (n - 2) + 1) = -1 := by
    have hexp : n + (n - 2) + 1 = 2 * (n - 1) + 1 := by omega
    rw [hexp, pow_add, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, pow_one, one_mul]
  rw [hpow1, hpow2, Nat.cast_add, Nat.cast_one, hn1_cast, hn2_cast,
    show (n : ℝ) + 1 - ((n : ℝ) - 1) = 2 by ring,
    show (n : ℝ) + 1 + ((n : ℝ) - 1) + 1 = 2 * (n : ℝ) + 1 by ring,
    show (n : ℝ) - ((n : ℝ) - 2) = 2 by ring,
    show (n : ℝ) + ((n : ℝ) - 2) + 1 = 2 * (n : ℝ) - 1 by ring]
  field_simp [hn0, h2nm1, h2np1]
  ring

/-- **Diagonal recurrence step** for `1 < n`:
`(2n + 1) N_{n,n} = (2n - 1) N_{n-1,n-1} - 2 / ((2n - 1) * 2n * (2n + 1))`. -/
theorem mul_legendreLogProductIntegral_self_recurrence {n : ℕ} (hn : 1 < n) :
    (2 * (n : ℝ) + 1) * legendreLogProductIntegral n n =
      (2 * (n : ℝ) - 1) * legendreLogProductIntegral (n - 1) (n - 1) -
        2 / ((2 * (n : ℝ) - 1) * (2 * (n : ℝ)) * (2 * (n : ℝ) + 1)) := by
  have hthree := two_mul_add_one_mul_legendreLogProductIntegral_self_eq_three_term hn
  have h1 := legendreLogProductIntegral_of_gt (show n - 1 < n + 1 by omega)
  have h2 := legendreLogProductIntegral_of_gt (show n - 2 < n by omega)
  rw [hthree, h1, h2]
  have hrat := diagonal_rational_step hn
  linear_combination hrat

/-- Diagonal recurrence step extended to all `1 ≤ n` (including `n = 1`):
`(2n + 1) N_{n,n} = (2n - 1) N_{n-1,n-1} - 2 / ((2n - 1) * 2n * (2n + 1))`. -/
theorem mul_legendreLogProductIntegral_self_recurrence_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    (2 * (n : ℝ) + 1) * legendreLogProductIntegral n n =
      (2 * (n : ℝ) - 1) * legendreLogProductIntegral (n - 1) (n - 1) -
        2 / ((2 * (n : ℝ) - 1) * (2 * (n : ℝ)) * (2 * (n : ℝ) + 1)) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp only [Nat.cast_one, Nat.sub_self, legendreLogProductIntegral_zero_zero]
    rw [show (2 * (1 : ℝ) + 1) = 3 by norm_num, three_mul_legendreLogProductIntegral_one_one]
    norm_num
  · exact mul_legendreLogProductIntegral_self_recurrence hgt

/-- **Diagonal closed-form sum** for all `n : ℕ`:
`(2n + 1) N_{n,n} = -1 - 2 * ∑ j ∈ Finset.Icc 1 n, 1 / ((2j - 1) * 2j * (2j + 1))`. -/
theorem mul_legendreLogProductIntegral_self_eq_sum (n : ℕ) :
    (2 * (n : ℝ) + 1) * legendreLogProductIntegral n n =
      -1 - 2 * ∑ j ∈ Finset.Icc 1 n,
        (1 : ℝ) / ((2 * (j : ℝ) - 1) * (2 * (j : ℝ)) * (2 * (j : ℝ) + 1)) := by
  induction n with
  | zero =>
    simp [legendreLogProductIntegral_zero_zero]
  | succ k ih =>
    have hrec := mul_legendreLogProductIntegral_self_recurrence_of_one_le (Nat.succ_pos k)
    rw [Nat.succ_sub_one, Nat.succ_eq_add_one,
      show 2 * ((k + 1 : ℕ) : ℝ) - 1 = 2 * (k : ℝ) + 1 by push_cast; ring] at hrec
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hrec, ih, hIcc, Finset.sum_insert hnotmem]
    push_cast
    ring

/-- **Diagonal closed-form sum** for `1 < n`:
`(2n + 1) N_{n,n} = -1 - 2 * ∑ j ∈ Finset.Icc 1 n, 1 / ((2j - 1) * 2j * (2j + 1))`. -/
theorem mul_legendreLogProductIntegral_self_eq_sum_of_one_lt {n : ℕ} (_hn : 1 < n) :
    (2 * (n : ℝ) + 1) * legendreLogProductIntegral n n =
      -1 - 2 * ∑ j ∈ Finset.Icc 1 n,
        (1 : ℝ) / ((2 * (j : ℝ) - 1) * (2 * (j : ℝ)) * (2 * (j : ℝ) + 1)) :=
  mul_legendreLogProductIntegral_self_eq_sum n

/-- Divided closed-form diagonal evaluation for every `n : ℕ`:
`N_{n,n} = (-1 - 2 * ∑ j ∈ Finset.Icc 1 n, 1 / ((2j - 1) * 2j * (2j + 1))) / (2n + 1)`. -/
theorem legendreLogProductIntegral_self_eq (n : ℕ) :
    legendreLogProductIntegral n n =
      (-1 - 2 * ∑ j ∈ Finset.Icc 1 n,
        (1 : ℝ) / ((2 * (j : ℝ) - 1) * (2 * (j : ℝ)) * (2 * (j : ℝ) + 1))) /
        (2 * (n : ℝ) + 1) := by
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  rw [eq_div_iff h2n1, mul_comm]
  exact mul_legendreLogProductIntegral_self_eq_sum n

/-! ### 4. Concrete Diagonal Evaluations and Sharpness -/

/-- Concrete diagonal evaluation at `n = 2`: `5 * N_{2,2} = -41 / 30`. -/
theorem five_mul_legendreLogProductIntegral_two_two :
    (5 : ℝ) * legendreLogProductIntegral 2 2 = -41 / 30 := by
  have h := mul_legendreLogProductIntegral_self_recurrence (by decide : 1 < 2)
  norm_num at h
  rw [three_mul_legendreLogProductIntegral_one_one] at h
  linarith

/-- Concrete diagonal evaluation at `n = 2`: `N_{2,2} = -41 / 150`. -/
theorem legendreLogProductIntegral_two_two :
    legendreLogProductIntegral 2 2 = -41 / 150 := by
  have h := five_mul_legendreLogProductIntegral_two_two
  linarith

/-- Concrete diagonal evaluation at `n = 3`: `7 * N_{3,3} = -289 / 210`. -/
theorem seven_mul_legendreLogProductIntegral_three_three :
    (7 : ℝ) * legendreLogProductIntegral 3 3 = -289 / 210 := by
  have h := mul_legendreLogProductIntegral_self_recurrence (by decide : 1 < 3)
  norm_num at h
  rw [five_mul_legendreLogProductIntegral_two_two] at h
  linarith

/-- Concrete diagonal evaluation at `n = 3`: `N_{3,3} = -289 / 1470`. -/
theorem legendreLogProductIntegral_three_three :
    legendreLogProductIntegral 3 3 = -289 / 1470 := by
  have h := seven_mul_legendreLogProductIntegral_three_three
  linarith

/-- Diagonal sharpness witness at `n = m = 1`: `legendreLogProductIntegral 1 1` equals `-4 / 9` and
therefore differs from the totalized value `0` of the off-diagonal formula when `n = m`. -/
theorem legendreLogProductIntegral_one_one_ne_offDiagonal_formula :
    legendreLogProductIntegral 1 1 ≠
      (-1 : ℝ) ^ (1 + 1 + 1) / (|(1 : ℝ) - (1 : ℝ)| * ((1 : ℝ) + (1 : ℝ) + 1)) := by
  rw [legendreLogProductIntegral_one_one]
  norm_num

end Papers.arxiv_2404_11173
