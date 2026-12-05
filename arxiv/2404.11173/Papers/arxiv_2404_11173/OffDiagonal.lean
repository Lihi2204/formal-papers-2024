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

public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Topology.Algebra.Polynomial

/-!
# Off-Diagonal Logarithmic-Weighted Shifted Legendre Product Integrals

Formalizes the off-diagonal closed-form evaluations and recurrence derivations for integrals of
products of shifted Legendre polynomials against the logarithmic weight $\log x$ on $[0, 1]$,
following Sebastian Schmutzhard-Höfler, *A simple derivation of the integrals of products of
Legendre polynomials with logarithmic weight*, `arXiv:2404.11173`:

$$N_{n,m} := \int_0^1 P_n(2x - 1) P_m(2x - 1) \log(x)\, dx.$$

In Lean under standard Lean axioms, we establish:
1. **Definition, Lebesgue domain bridges, and symmetry**: `legendreLogProductIntegral`, interval
   and set integrability over `0..1`, `Set.Ioo 0 1`, and `Set.Icc 0 1`, equality of the interval
   integral with the Lebesgue integrals over `Set.Ioo 0 1` (where `0 < x`, so `Real.log x` is
   evaluated strictly on its positive domain) and `Set.Icc 0 1`, and index symmetry
   `N_{n,m} = N_{m,n}`.
2. **Initial values and shifted Bonnet three-term recurrences**: pointwise real evaluations at
   degrees `0` and `1` and the four shifted three-term recurrence identities used in the
   derivation.
3. **Base cases and intermediate off-diagonal recurrences**: the `m = 0` evaluation (`n > 0`), the
   `m = 1` recurrence (`n ≥ 1`) and closed form (`n > 1`), the single-step integral reduction for
   `m N_{n,m}` (`m > 1`), the repaired five-point recurrence for `(2n + 1) m N_{n,m}` (`n ≥ 1`,
   `m > 1`), and its rational substitution identity (`n > m`, `m > 1`).
4. **Off-diagonal main theorem and corollary**: exact closed forms for `m < n` and for arbitrary
   `n ≠ m` using real absolute difference `|(n : ℝ) - (m : ℝ)|`, together with concrete off-diagonal
   evaluations, a counterexample to the printed `(m + 1)` coefficient in the intermediate recurrence
   at `(n, m) = (3, 2)`, and a diagonal sharpness witness at `n = m = 0`.

## Main declarations

* **Core definition, integrability, and symmetry**:
  `Papers.arxiv_2404_11173.legendreLogProductIntegral`,
  `Papers.arxiv_2404_11173.legendreLogProductIntegral_def`,
  `Papers.arxiv_2404_11173.intervalIntegrable_shifted_legendre_mul_log`,
  `Papers.arxiv_2404_11173.integrableOn_Ioo_shifted_legendre_mul_log`,
  `Papers.arxiv_2404_11173.integrableOn_Icc_shifted_legendre_mul_log`,
  `Papers.arxiv_2404_11173.legendreLogProductIntegral_eq_setIntegral_Ioo`,
  `Papers.arxiv_2404_11173.legendreLogProductIntegral_eq_setIntegral_Icc`,
  `Papers.arxiv_2404_11173.legendreLogProductIntegral_comm`.
* **Initial values and shifted Bonnet recurrences**:
  `Papers.arxiv_2404_11173.aeval_shifted_legendre_zero`,
  `Papers.arxiv_2404_11173.aeval_shifted_legendre_one`,
  `Papers.arxiv_2404_11173.mul_aeval_legendre_succ_of_one_le`,
  `Papers.arxiv_2404_11173.aeval_shifted_legendre_mul_two_mul_sub_one`,
  `Papers.arxiv_2404_11173.mul_aeval_shifted_legendre_of_one_lt`,
  `Papers.arxiv_2404_11173.two_mul_add_one_mul_aeval_shifted_legendre`.
* **Base cases and off-diagonal recurrences**:
  `Papers.arxiv_2404_11173.legendreLogProductIntegral_zero_right`,
  `Papers.arxiv_2404_11173.legendreLogProductIntegral_zero_left`,
  `Papers.arxiv_2404_11173.legendreLogProductIntegral_one_right_eq`,
  `Papers.arxiv_2404_11173.legendreLogProductIntegral_one_right`,
  `Papers.arxiv_2404_11173.mul_legendreLogProductIntegral_eq_integral_sub`,
  `Papers.arxiv_2404_11173.mul_legendreLogProductIntegral_recurrence`,
  `Papers.arxiv_2404_11173.mul_legendreLogProductIntegral_eq_three_term_sum`.
* **Main off-diagonal closed forms**:
  `Papers.arxiv_2404_11173.legendreLogProductIntegral_of_gt`,
  `Papers.arxiv_2404_11173.legendreLogProductIntegral_of_ne`.
* **Concrete evaluations, discrepancy witness, and sharpness**:
  `Papers.arxiv_2404_11173.legendreLogProductIntegral_three_one`,
  `Papers.arxiv_2404_11173.legendreLogProductIntegral_three_two`,
  `Papers.arxiv_2404_11173.legendreLogProductIntegral_two_three`,
  `Papers.arxiv_2404_11173.mul_legendreLogProductIntegral_three_two_eq`,
  `Papers.arxiv_2404_11173.printed_recurrence_rhs_three_two_eq`,
  `Papers.arxiv_2404_11173.mul_legendreLogProductIntegral_three_two_ne_printed_rhs`,
  `Papers.arxiv_2404_11173.legendreLogProductIntegral_zero_zero`,
  `Papers.arxiv_2404_11173.legendreLogProductIntegral_zero_zero_ne_offDiagonal_formula`.

## Source correspondence

Anchored to `intloglegleg.tex` (`arXiv:2404.11173`):
* Section 1 (line 119) & Section 2 (line 166), definition of $N_{n,m}$:
  `legendreLogProductIntegral`, `legendreLogProductIntegral_def`,
  `legendreLogProductIntegral_eq_setIntegral_Ioo`,
  `legendreLogProductIntegral_eq_setIntegral_Icc`, `legendreLogProductIntegral_comm`.
* Section 1 (lines 124–126) & `\label{eq_legrecurrence}` (line 130):
  `aeval_shifted_legendre_zero`, `aeval_shifted_legendre_one`,
  `mul_aeval_legendre_succ_of_one_le`.
* Section 2, `\label{eq_Nn0}` (lines 146, 183):
  `legendreLogProductIntegral_zero_right`, `legendreLogProductIntegral_zero_left`.
* Section 2, `\label{eq_legrecurrence2c}` (line 191) and $m = 1$ derivation (lines 197–215):
  `aeval_shifted_legendre_mul_two_mul_sub_one`, `legendreLogProductIntegral_one_right_eq`,
  `legendreLogProductIntegral_one_right`.
* Section 2, `\label{eq_legrecurrence1b}` (line 235), `\label{eq_mPm}` (lines 246–252),
  `\label{eq_legrecurrence2a}` / `\label{eq_legrecurrence2b}` (lines 255, 337), repaired
  `\label{eq_2np1mNnm}` (lines 268–274), and `\label{eq_2np1mNnma}` (lines 283–289):
  `mul_aeval_shifted_legendre_of_one_lt`, `mul_legendreLogProductIntegral_eq_integral_sub`,
  `two_mul_add_one_mul_aeval_shifted_legendre`, `mul_legendreLogProductIntegral_recurrence`,
  `mul_legendreLogProductIntegral_eq_three_term_sum`.
* Section 2, Theorem 1 (`\label{thm_ngtm}`, lines 169–174):
  `legendreLogProductIntegral_of_gt`.
* Section 1 (`\label{eq_Nnneqm}`, line 134) & Section 2, Corollary 1 (lines 296–306):
  `legendreLogProductIntegral_of_ne`.
-/

public section

namespace Papers.arxiv_2404_11173

open Filter MeasureTheory PaperLib.Polynomial Polynomial Set
open scoped Topology

private lemma intervalIntegrable_mul_log {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (uIcc a b)) :
    IntervalIntegrable (fun x ↦ f x * Real.log x) volume a b := by
  simpa only [mul_comm] using (intervalIntegral.intervalIntegrable_log' (a := a) (b := b))
    |>.mul_continuousOn hf

/-! ### 1. Core Definition, Integrability, Lebesgue Domain Bridges, and Symmetry -/

/-- The logarithmic-weighted shifted Legendre product integral on `[0, 1]`,
`N_{n,m} = ∫ x in (0 : ℝ)..1, Pₙ(2x - 1) Pₘ(2x - 1) log x`. -/
@[expose] noncomputable def legendreLogProductIntegral (n m : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, aeval (2 * x - 1) (legendre n) * aeval (2 * x - 1) (legendre m) * Real.log x

/-- Definitional unfolding of `legendreLogProductIntegral`. -/
theorem legendreLogProductIntegral_def (n m : ℕ) :
    legendreLogProductIntegral n m =
      ∫ x in (0 : ℝ)..1,
        aeval (2 * x - 1) (legendre n) * aeval (2 * x - 1) (legendre m) * Real.log x :=
  rfl

private lemma continuous_aeval_shifted_legendre_real (n : ℕ) :
    Continuous (fun x : ℝ ↦ aeval (2 * x - 1) (legendre n)) :=
  (legendre n).continuous_aeval.comp
    ((continuous_const.mul continuous_id).sub continuous_const)

/-- For all degrees `n m : ℕ`, the integrand `x ↦ Pₙ(2x - 1) Pₘ(2x - 1) log x` is Lebesgue
interval integrable on `0..1`. -/
theorem intervalIntegrable_shifted_legendre_mul_log (n m : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ aeval (2 * x - 1) (legendre n) * aeval (2 * x - 1) (legendre m) * Real.log x)
      volume 0 1 :=
  intervalIntegrable_mul_log
    ((continuous_aeval_shifted_legendre_real n).mul
      (continuous_aeval_shifted_legendre_real m)).continuousOn

/-- For all degrees `n m : ℕ`, the integrand `x ↦ Pₙ(2x - 1) Pₘ(2x - 1) log x` is Lebesgue
integrable on the open unit interval `Set.Ioo (0 : ℝ) 1`. -/
theorem integrableOn_Ioo_shifted_legendre_mul_log (n m : ℕ) :
    IntegrableOn
      (fun x : ℝ ↦ aeval (2 * x - 1) (legendre n) * aeval (2 * x - 1) (legendre m) * Real.log x)
      (Set.Ioo 0 1) volume :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (intervalIntegrable_shifted_legendre_mul_log n m)

/-- For all degrees `n m : ℕ`, the integrand `x ↦ Pₙ(2x - 1) Pₘ(2x - 1) log x` is Lebesgue
integrable on the closed unit interval `Set.Icc (0 : ℝ) 1`. -/
theorem integrableOn_Icc_shifted_legendre_mul_log (n m : ℕ) :
    IntegrableOn
      (fun x : ℝ ↦ aeval (2 * x - 1) (legendre n) * aeval (2 * x - 1) (legendre m) * Real.log x)
      (Set.Icc 0 1) volume :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
    (intervalIntegrable_shifted_legendre_mul_log n m)

/-- `legendreLogProductIntegral n m` coincides with the Lebesgue set integral over the open unit
interval `Set.Ioo (0 : ℝ) 1`, on which `0 < x` holds everywhere and `Real.log` takes its genuine
positive-real values. -/
theorem legendreLogProductIntegral_eq_setIntegral_Ioo (n m : ℕ) :
    legendreLogProductIntegral n m =
      ∫ x in Set.Ioo (0 : ℝ) 1,
        aeval (2 * x - 1) (legendre n) * aeval (2 * x - 1) (legendre m) * Real.log x := by
  rw [legendreLogProductIntegral_def, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioo]

/-- `legendreLogProductIntegral n m` coincides with the Lebesgue set integral over the closed unit
interval `Set.Icc (0 : ℝ) 1`. -/
theorem legendreLogProductIntegral_eq_setIntegral_Icc (n m : ℕ) :
    legendreLogProductIntegral n m =
      ∫ x in Set.Icc (0 : ℝ) 1,
        aeval (2 * x - 1) (legendre n) * aeval (2 * x - 1) (legendre m) * Real.log x := by
  rw [legendreLogProductIntegral_def, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]

/-- Index symmetry of the logarithmic-weighted shifted Legendre product integral:
`N_{n,m} = N_{m,n}`. -/
theorem legendreLogProductIntegral_comm (n m : ℕ) :
    legendreLogProductIntegral n m = legendreLogProductIntegral m n := by
  simp only [legendreLogProductIntegral_def]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  ring

/-! ### 2. Legendre Polynomial Initial Values and Shifted Bonnet Recurrences -/

/-- At degree `0`, `aeval (2 * x - 1) (legendre 0) = 1` for every `x : ℝ`. -/
theorem aeval_shifted_legendre_zero (x : ℝ) :
    aeval (2 * x - 1) (legendre 0) = 1 := by
  simp [legendre_zero]

/-- At degree `1`, `aeval (2 * x - 1) (legendre 1) = 2 * x - 1` for every `x : ℝ`. -/
theorem aeval_shifted_legendre_one (x : ℝ) :
    aeval (2 * x - 1) (legendre 1) = 2 * x - 1 := by
  simp [legendre_one]

/-- Denominator-cleared Bonnet three-term recurrence for real evaluation when `1 ≤ n`:
`(n + 1) P_{n+1}(x) = (2n + 1) x P_n(x) - n P_{n-1}(x)`. -/
theorem mul_aeval_legendre_succ_of_one_le {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ((n : ℝ) + 1) * aeval x (legendre (n + 1)) =
      (2 * (n : ℝ) + 1) * x * aeval x (legendre n) - (n : ℝ) * aeval x (legendre (n - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := aeval_legendre_mul_add_two k x
  rw [Nat.add_sub_cancel]
  push_cast at h ⊢
  linear_combination h

/-- Shifted Bonnet three-term recurrence solved for `P_n(2x - 1) (2x - 1)` when `1 ≤ n`:
`P_n(2x - 1) (2x - 1) = ((n + 1) / (2n + 1)) P_{n+1}(2x - 1) + (n / (2n + 1)) P_{n-1}(2x - 1)`. -/
theorem aeval_shifted_legendre_mul_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    aeval (2 * x - 1) (legendre n) * (2 * x - 1) =
      ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) * aeval (2 * x - 1) (legendre (n + 1)) +
        (n : ℝ) / (2 * (n : ℝ) + 1) * aeval (2 * x - 1) (legendre (n - 1)) := by
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hrec := mul_aeval_legendre_succ_of_one_le hn (2 * x - 1)
  field_simp [h2n1]
  linear_combination -hrec

/-- Index-shifted Bonnet recurrence at argument `2x - 1` when `1 < m`:
`m P_m(2x - 1) = (2m - 1) (2x - 1) P_{m-1}(2x - 1) - (m - 1) P_{m-2}(2x - 1)`. -/
theorem mul_aeval_shifted_legendre_of_one_lt {m : ℕ} (hm : 1 < m) (x : ℝ) :
    (m : ℝ) * aeval (2 * x - 1) (legendre m) =
      (2 * (m : ℝ) - 1) * (2 * x - 1) * aeval (2 * x - 1) (legendre (m - 1)) -
        ((m : ℝ) - 1) * aeval (2 * x - 1) (legendre (m - 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have h := aeval_legendre_mul_add_two k (2 * x - 1)
  have hk1 : k + 2 - 1 = k + 1 := rfl
  have hk2 : k + 2 - 2 = k := rfl
  rw [hk1, hk2]
  push_cast at h ⊢
  linear_combination h

/-- Denominator-cleared shifted Bonnet multiplication identity when `1 ≤ n`:
`(2n + 1) (2x - 1) P_n(2x - 1) = (n + 1) P_{n+1}(2x - 1) + n P_{n-1}(2x - 1)`. -/
theorem two_mul_add_one_mul_aeval_shifted_legendre {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (2 * (n : ℝ) + 1) * (2 * x - 1) * aeval (2 * x - 1) (legendre n) =
      ((n : ℝ) + 1) * aeval (2 * x - 1) (legendre (n + 1)) +
        (n : ℝ) * aeval (2 * x - 1) (legendre (n - 1)) := by
  have hrec := mul_aeval_legendre_succ_of_one_le hn (2 * x - 1)
  linear_combination -hrec

/-! ### 3. Base Cases `m = 0`, `m = 1`, and Intermediate Off-Diagonal Recurrences -/

private lemma continuous_aeval_rat_poly (Q : ℚ[X]) :
    Continuous (fun x : ℝ ↦ aeval x Q) := by
  have heq : (fun x : ℝ ↦ aeval x Q) = fun x : ℝ ↦ (Q.map (algebraMap ℚ ℝ)).eval x := by
    ext x; rw [eval_map, aeval_def]
  rw [heq]
  exact (Q.map (algebraMap ℚ ℝ)).continuous

private lemma hasDerivAt_aeval_rat_poly (P : ℚ[X]) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ aeval t P) (aeval x P.derivative) x := by
  have heq : (fun t : ℝ ↦ aeval t P) = fun t : ℝ ↦ (P.map (algebraMap ℚ ℝ)).eval t := by
    ext t; rw [eval_map, aeval_def]
  have hd : aeval x P.derivative = (P.map (algebraMap ℚ ℝ)).derivative.eval x := by
    rw [derivative_map, eval_map, aeval_def]
  rw [heq, hd]
  exact (P.map (algebraMap ℚ ℝ)).hasDerivAt x

private lemma X_sub_one_ne_zero : (X - 1 : ℚ[X]) ≠ 0 := by
  intro h
  have hev := congrArg (eval (0 : ℚ)) h
  simp at hev

private lemma mul_legendre_succ_add_legendre (n : ℕ) :
    C ((n : ℚ) + 1) * (legendre (n + 1) + legendre n) =
      (X + 1) * (derivative (legendre (n + 1)) - derivative (legendre n)) := by
  have h1 := sub_one_mul_derivative_legendre n
  have h2 := sub_one_mul_derivative_legendre_succ n
  refine mul_left_cancel₀ X_sub_one_ne_zero ?_
  linear_combination h1 - h2

private lemma X_dvd_legendre_comp_two_mul_X_sub_one_sub (n : ℕ) :
    X ∣ (legendre n).comp (2 * X - 1) - C ((-1 : ℚ) ^ n) := by
  have hdvd : X - C (0 : ℚ) ∣ (legendre n).comp (2 * X - 1) - C ((-1 : ℚ) ^ n) := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_comp, eval_sub, eval_mul, eval_ofNat, eval_X,
      eval_one, eval_C, mul_zero, zero_sub, legendre_eval_neg_one, sub_self]
  simpa using hdvd

private lemma ae_zero_one_ne_zero : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 → x ≠ 0 := by
  have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp [Set.ofPred_eq_eq_singleton]
  exact h0.mono fun x hx _ ↦ hx

private lemma intervalIntegrable_aeval_shifted_legendre_sub_div_zero_one (n : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ (aeval (2 * x - 1) (legendre n) - (-1 : ℝ) ^ n) / x)
      volume 0 1 := by
  rcases X_dvd_legendre_comp_two_mul_X_sub_one_sub n with ⟨Q, hQ⟩
  have hcont : IntervalIntegrable (fun x : ℝ ↦ aeval x Q) volume 0 1 :=
    (continuous_aeval_rat_poly Q).intervalIntegrable 0 1
  refine hcont.congr_ae ?_
  change ∀ᵐ x ∂volume.restrict (uIoc 0 1),
    aeval x Q = (aeval (2 * x - 1) (legendre n) - (-1 : ℝ) ^ n) / x
  rw [ae_restrict_iff' measurableSet_uIoc]
  refine ae_zero_one_ne_zero.mono fun x hx hmem ↦ ?_
  have hx0 := hx hmem
  have heval := congrArg (aeval x) hQ
  simp only [map_sub, aeval_comp, map_mul, map_ofNat, aeval_X, map_one, map_pow, map_neg] at heval
  rw [heval, mul_div_cancel_left₀ _ hx0]

private lemma intervalIntegrable_aeval_shifted_legendre_succ_add_div_zero_one (n : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ (aeval (2 * x - 1) (legendre (n + 1)) + aeval (2 * x - 1) (legendre n)) / x)
      volume 0 1 := by
  have h1 := intervalIntegrable_aeval_shifted_legendre_sub_div_zero_one (n + 1)
  have h2 := intervalIntegrable_aeval_shifted_legendre_sub_div_zero_one n
  refine (h1.add h2).congr fun x _ ↦ ?_
  rw [← add_div]
  congr 1
  rw [pow_succ]
  ring

private lemma integral_aeval_shifted_legendre_succ_add_div_zero_one (n : ℕ) :
    ∫ x in (0 : ℝ)..1,
      (aeval (2 * x - 1) (legendre (n + 1)) + aeval (2 * x - 1) (legendre n)) / x =
      2 * (-1 : ℝ) ^ n / ((n : ℝ) + 1) := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  let D : ℚ[X] := legendre (n + 1) - legendre n
  let G : ℝ → ℝ := fun x ↦ aeval (2 * x - 1) D / ((n : ℝ) + 1)
  let g : ℝ → ℝ := fun x ↦ 2 * aeval (2 * x - 1) D.derivative / ((n : ℝ) + 1)
  have hcongr : ∫ x in (0 : ℝ)..1,
      (aeval (2 * x - 1) (legendre (n + 1)) + aeval (2 * x - 1) (legendre n)) / x =
      ∫ x in (0 : ℝ)..1, g x := by
    refine intervalIntegral.integral_congr_ae (ae_zero_one_ne_zero.mono fun x hx hmem ↦ ?_)
    have hx0 := hx hmem
    have hid := congrArg (aeval (2 * x - 1)) (mul_legendre_succ_add_legendre n)
    simp only [map_mul, map_add, map_natCast, map_one, aeval_X, map_sub] at hid
    have hid' : ((n : ℝ) + 1) *
        (aeval (2 * x - 1) (legendre (n + 1)) + aeval (2 * x - 1) (legendre n)) =
        2 * x * aeval (2 * x - 1) D.derivative := by
      dsimp only [D]
      rw [derivative_sub, map_sub]
      rw [show 2 * x - 1 + 1 = 2 * x by ring] at hid
      exact hid
    dsimp only [g]
    rw [div_eq_div_iff hx0 hn1]
    linear_combination hid'
  rw [hcongr]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt G (g x) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const (1 : ℝ)
    have hcomp := (hasDerivAt_aeval_rat_poly D (2 * x - 1)).comp x hlin
    simpa [G, g, mul_comm] using hcomp.div_const ((n : ℝ) + 1)
  have hint_g : IntervalIntegrable g volume 0 1 := by
    dsimp only [g]
    exact (((continuous_aeval_rat_poly D.derivative).comp
      ((continuous_const.mul continuous_id).sub continuous_const)).const_mul 2
      |>.div_const ((n : ℝ) + 1)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g]
  dsimp only [G, D]
  simp only [map_sub, show (2 : ℝ) * 1 - 1 = 1 by norm_num,
    show (2 : ℝ) * 0 - 1 = -1 by norm_num, aeval_one_legendre, aeval_neg_one_legendre, sub_self,
    zero_div, zero_sub, pow_succ]
  ring

private lemma integral_aeval_shifted_legendre_sub_div_zero_one (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (aeval (2 * x - 1) (legendre n) - (-1 : ℝ) ^ n) / x =
      (-1 : ℝ) ^ (n + 1) * 2 * (harmonic n : ℝ) := by
  induction n with
  | zero =>
    simp [legendre_zero, harmonic_zero]
  | succ n ih =>
    have hdecomp : (fun x : ℝ ↦ (aeval (2 * x - 1) (legendre (n + 1)) - (-1 : ℝ) ^ (n + 1)) / x) =
        fun x : ℝ ↦
          (aeval (2 * x - 1) (legendre (n + 1)) + aeval (2 * x - 1) (legendre n)) / x -
            (aeval (2 * x - 1) (legendre n) - (-1 : ℝ) ^ n) / x := by
      ext x
      rw [← sub_div]
      congr 1
      rw [pow_succ]
      ring
    rw [hdecomp, intervalIntegral.integral_sub
        (intervalIntegrable_aeval_shifted_legendre_succ_add_div_zero_one n)
        (intervalIntegrable_aeval_shifted_legendre_sub_div_zero_one n),
      integral_aeval_shifted_legendre_succ_add_div_zero_one n, ih, harmonic_succ]
    push_cast
    rw [pow_succ (-1 : ℝ) (n + 1), pow_succ (-1 : ℝ) n]
    ring

private lemma integral_aeval_shifted_legendre_mul_log_of_pos {n : ℕ} (hn : 0 < n) :
    ∫ x in (0 : ℝ)..1, aeval (2 * x - 1) (legendre n) * Real.log x =
      (-1 : ℝ) ^ (n + 1) / ((n : ℝ) * ((n : ℝ) + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h2m3_q : (2 * (m : ℚ) + 3) ≠ 0 := by positivity
  have h2m3_r : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
  have hm1_r : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hm2_r : ((m : ℝ) + 2) ≠ 0 := by positivity
  let S : ℚ[X] := (legendre (m + 2)).comp (2 * X - 1) - (legendre m).comp (2 * X - 1)
  let A : ℚ[X] := C ((2 * (2 * (m : ℚ) + 3))⁻¹) * S
  have hA0 : A.eval 0 = 0 := by
    dsimp only [A, S]
    simp only [eval_mul, eval_C, eval_sub, eval_comp, eval_ofNat, eval_X, eval_one, mul_zero,
      zero_sub, legendre_eval_neg_one, pow_add, show (-1 : ℚ) ^ 2 = 1 by norm_num, mul_one,
      sub_self, mul_zero]
  have hdvd : X ∣ A := by
    rwa [← sub_zero X, ← C_0, dvd_iff_isRoot, IsRoot.def]
  rcases hdvd with ⟨B, hAB⟩
  have hA_deriv : A.derivative = (legendre (m + 1)).comp (2 * X - 1) := by
    dsimp only [A, S]
    have hd1 : ((legendre (m + 2)).comp (2 * X - 1)).derivative =
        C 2 * (legendre (m + 2)).derivative.comp (2 * X - 1) := by
      rw [derivative_comp, derivative_sub, derivative_mul, derivative_ofNat, derivative_X,
        derivative_one, zero_mul, zero_add, mul_one, sub_zero, C_ofNat, mul_comm]
    have hd0 : ((legendre m).comp (2 * X - 1)).derivative =
        C 2 * (legendre m).derivative.comp (2 * X - 1) := by
      rw [derivative_comp, derivative_sub, derivative_mul, derivative_ofNat, derivative_X,
        derivative_one, zero_mul, zero_add, mul_one, sub_zero, C_ofNat, mul_comm]
    rw [derivative_C_mul, derivative_sub, hd1, hd0, ← mul_sub, ← sub_comp,
      derivative_legendre_add_two_sub_derivative_legendre m, mul_comp, C_comp, ← mul_assoc,
      ← mul_assoc, ← C_mul, ← C_mul]
    have hcancel : (2 * (2 * (m : ℚ) + 3))⁻¹ * 2 * (2 * (m : ℚ) + 3) = 1 := by
      field_simp [h2m3_q]
    rw [hcancel, C_1, one_mul]
  let F : ℝ → ℝ := fun x ↦ aeval x A * Real.log x
  let f' : ℝ → ℝ := fun x ↦ aeval (2 * x - 1) (legendre (m + 1)) * Real.log x + aeval x B
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (f' x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hdA := hasDerivAt_aeval_rat_poly A x
    rw [hA_deriv, aeval_comp] at hdA
    simp only [map_sub, map_mul, map_ofNat, aeval_X, map_one] at hdA
    have hdF := hdA.mul (Real.hasDerivAt_log hx0)
    refine hdF.congr_deriv ?_
    have hevAB := congrArg (aeval x) hAB
    simp only [map_mul, aeval_X] at hevAB
    dsimp only [f']
    rw [hevAB]
    field_simp [hx0]
  have hint_log : IntervalIntegrable
      (fun x ↦ aeval (2 * x - 1) (legendre (m + 1)) * Real.log x) volume 0 1 :=
    intervalIntegrable_mul_log (continuous_aeval_shifted_legendre_real (m + 1)).continuousOn
  have hint_B : IntervalIntegrable (fun x : ℝ ↦ aeval x B) volume 0 1 :=
    (continuous_aeval_rat_poly B).intervalIntegrable 0 1
  have hint : IntervalIntegrable f' volume 0 1 := hint_log.add hint_B
  have hlim0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hFx : F = fun x : ℝ ↦ aeval x B * (Real.log x * x) := by
      ext x
      have hevAB := congrArg (aeval x) hAB
      simp only [map_mul, aeval_X] at hevAB
      dsimp only [F]
      rw [hevAB]
      ring
    rw [hFx]
    have hB0 : Tendsto (fun x : ℝ ↦ aeval x B) (𝓝[>] (0 : ℝ)) (𝓝 (aeval (0 : ℝ) B)) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((continuous_aeval_rat_poly B).tendsto 0)
    have hlog0 : Tendsto (fun x : ℝ ↦ Real.log x * x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    simpa only [mul_zero] using hB0.mul hlog0
  have hlim1 : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hcont1 : ContinuousAt F 1 :=
      (continuous_aeval_rat_poly A).continuousAt.mul (Real.continuousAt_log one_ne_zero)
    have hF1 : F 1 = 0 := by
      dsimp only [F]
      rw [Real.log_one, mul_zero]
    rw [← hF1]
    exact tendsto_nhdsWithin_of_tendsto_nhds hcont1.tendsto
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hint
    hlim0 hlim1
  rw [sub_self] at hftc
  have hsum : (∫ x in (0 : ℝ)..1, aeval (2 * x - 1) (legendre (m + 1)) * Real.log x) +
      ∫ x in (0 : ℝ)..1, aeval x B = 0 := by
    rw [← intervalIntegral.integral_add hint_log hint_B]
    exact hftc
  have hB_int : ∫ x in (0 : ℝ)..1, aeval x B =
      (-1 : ℝ) ^ (m + 1) / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
    have hB_ae : ∫ x in (0 : ℝ)..1, aeval x B =
        ∫ x in (0 : ℝ)..1, (2 * (2 * (m : ℝ) + 3))⁻¹ *
          ((aeval (2 * x - 1) (legendre (m + 2)) - (-1 : ℝ) ^ (m + 2)) / x -
            (aeval (2 * x - 1) (legendre m) - (-1 : ℝ) ^ m) / x) := by
      refine intervalIntegral.integral_congr_ae (ae_zero_one_ne_zero.mono fun x hx hmem ↦ ?_)
      have hx0 := hx hmem
      have hevAB := congrArg (aeval x) hAB
      simp only [map_mul, aeval_X] at hevAB
      have hevA : aeval x A = (2 * (2 * (m : ℝ) + 3))⁻¹ *
          (aeval (2 * x - 1) (legendre (m + 2)) - aeval (2 * x - 1) (legendre m)) := by
        dsimp only [A, S]
        simp only [map_mul, aeval_C, map_inv₀, map_add, map_natCast, map_ofNat, map_sub,
          aeval_comp, aeval_X, map_one]
      have hB_eq : aeval x B = aeval x A / x := by
        rw [hevAB, mul_div_cancel_left₀ _ hx0]
      rw [hB_eq, hevA, mul_div_assoc]
      congr 1
      rw [← sub_div, pow_add (-1 : ℝ) m 2, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
      congr 1
      ring
    rw [hB_ae, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        (intervalIntegrable_aeval_shifted_legendre_sub_div_zero_one (m + 2))
        (intervalIntegrable_aeval_shifted_legendre_sub_div_zero_one m),
      integral_aeval_shifted_legendre_sub_div_zero_one (m + 2),
      integral_aeval_shifted_legendre_sub_div_zero_one m,
      harmonic_succ (m + 1), harmonic_succ m]
    push_cast
    rw [show m + 2 + 1 = (m + 1) + 2 by omega, pow_add (-1 : ℝ) (m + 1) 2,
      show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
    field_simp [h2m3_r, hm1_r, hm2_r]
    ring
  have heq_neg : ∫ x in (0 : ℝ)..1, aeval (2 * x - 1) (legendre (m + 1)) * Real.log x =
      -(∫ x in (0 : ℝ)..1, aeval x B) := eq_neg_of_add_eq_zero_left hsum
  rw [heq_neg, hB_int]
  push_cast
  rw [show m + 1 + 1 = (m + 1) + 1 by rfl, pow_succ (-1 : ℝ) (m + 1)]
  ring

/-- Right degree-zero base case for `0 < n`:
`N_{n,0} = (-1) ^ (n + 1) / (n * (n + 1))`. -/
theorem legendreLogProductIntegral_zero_right {n : ℕ} (hn : 0 < n) :
    legendreLogProductIntegral n 0 = (-1 : ℝ) ^ (n + 1) / ((n : ℝ) * ((n : ℝ) + 1)) := by
  simpa [legendreLogProductIntegral_def, legendre_zero] using
    integral_aeval_shifted_legendre_mul_log_of_pos hn

/-- Left degree-zero base case for `0 < m`:
`N_{0,m} = (-1) ^ (m + 1) / (m * (m + 1))`. -/
theorem legendreLogProductIntegral_zero_left {m : ℕ} (hm : 0 < m) :
    legendreLogProductIntegral 0 m = (-1 : ℝ) ^ (m + 1) / ((m : ℝ) * ((m : ℝ) + 1)) := by
  rw [legendreLogProductIntegral_comm, legendreLogProductIntegral_zero_right hm]

/-- Degree-one recurrence expressing `N_{n,1}` in terms of `N_{n+1,0}` and `N_{n-1,0}` for
`1 ≤ n`. -/
theorem legendreLogProductIntegral_one_right_eq {n : ℕ} (hn : 1 ≤ n) :
    legendreLogProductIntegral n 1 =
      ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) * legendreLogProductIntegral (n + 1) 0 +
        (n : ℝ) / (2 * (n : ℝ) + 1) * legendreLogProductIntegral (n - 1) 0 := by
  have hrew :
      (fun x : ℝ ↦
        aeval (2 * x - 1) (legendre n) * aeval (2 * x - 1) (legendre 1) * Real.log x) =
      fun x : ℝ ↦
        ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) *
            (aeval (2 * x - 1) (legendre (n + 1)) *
              aeval (2 * x - 1) (legendre 0) * Real.log x) +
          (n : ℝ) / (2 * (n : ℝ) + 1) *
            (aeval (2 * x - 1) (legendre (n - 1)) *
              aeval (2 * x - 1) (legendre 0) * Real.log x) := by
    ext x
    rw [aeval_shifted_legendre_one, aeval_shifted_legendre_zero,
      aeval_shifted_legendre_mul_two_mul_sub_one hn x]
    ring
  rw [legendreLogProductIntegral_def, hrew,
    intervalIntegral.integral_add
      ((intervalIntegrable_shifted_legendre_mul_log (n + 1) 0).const_mul _)
      ((intervalIntegrable_shifted_legendre_mul_log (n - 1) 0).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← legendreLogProductIntegral_def, ← legendreLogProductIntegral_def]

/-- Right degree-one closed form for `1 < n`:
`N_{n,1} = (-1) ^ (n + 2) / ((n + 2) * (n - 1))`. -/
theorem legendreLogProductIntegral_one_right {n : ℕ} (hn : 1 < n) :
    legendreLogProductIntegral n 1 = (-1 : ℝ) ^ (n + 2) / (((n : ℝ) + 2) * ((n : ℝ) - 1)) := by
  have hn1 : 1 ≤ n := by omega
  have hnpos : 0 < n - 1 := by omega
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
  have hpow : (-1 : ℝ) ^ (n + 2) = (-1 : ℝ) ^ n := by
    rw [pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
  have hnm1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [legendreLogProductIntegral_one_right_eq hn1,
    legendreLogProductIntegral_zero_right (Nat.succ_pos n),
    legendreLogProductIntegral_zero_right hnpos]
  rw [show n - 1 + 1 = n by omega, hn_cast]
  push_cast
  rw [show ((n : ℝ) + 1 + 1) = (n : ℝ) + 2 by ring, ← hpow]
  field_simp [h2n1, hn_ne, hn1_ne, hn2_ne, hnm1_ne]
  ring

/-- Single-step integral reduction for `m * N_{n,m}` when `1 < m`:
`m N_{n,m} = (2m - 1) ∫_0^1 (2x - 1) P_n(2x - 1) P_{m-1}(2x - 1) log x dx - (m - 1) N_{n,m-2}`. -/
theorem mul_legendreLogProductIntegral_eq_integral_sub {m : ℕ} (hm : 1 < m) (n : ℕ) :
    (m : ℝ) * legendreLogProductIntegral n m =
      (2 * (m : ℝ) - 1) *
          (∫ x in (0 : ℝ)..1,
            (2 * x - 1) * aeval (2 * x - 1) (legendre n) *
              aeval (2 * x - 1) (legendre (m - 1)) * Real.log x) -
        ((m : ℝ) - 1) * legendreLogProductIntegral n (m - 2) := by
  have hint_mid :
      IntervalIntegrable
        (fun x : ℝ ↦
          (2 * x - 1) * aeval (2 * x - 1) (legendre n) *
            aeval (2 * x - 1) (legendre (m - 1)) * Real.log x)
        volume 0 1 := by
    refine intervalIntegrable_mul_log ?_
    exact (((continuous_const.mul continuous_id).sub continuous_const).mul
      (continuous_aeval_shifted_legendre_real n) |>.mul
      (continuous_aeval_shifted_legendre_real (m - 1))).continuousOn
  rw [legendreLogProductIntegral_def n m, ← intervalIntegral.integral_const_mul]
  have hrew :
      (fun x : ℝ ↦
        (m : ℝ) * (aeval (2 * x - 1) (legendre n) * aeval (2 * x - 1) (legendre m) * Real.log x)) =
      fun x : ℝ ↦
        (2 * (m : ℝ) - 1) *
            ((2 * x - 1) * aeval (2 * x - 1) (legendre n) *
              aeval (2 * x - 1) (legendre (m - 1)) * Real.log x) -
          ((m : ℝ) - 1) *
            (aeval (2 * x - 1) (legendre n) *
              aeval (2 * x - 1) (legendre (m - 2)) * Real.log x) := by
    ext x
    have hrec := mul_aeval_shifted_legendre_of_one_lt hm x
    linear_combination aeval (2 * x - 1) (legendre n) * Real.log x * hrec
  rw [hrew,
    intervalIntegral.integral_sub (hint_mid.const_mul _)
      ((intervalIntegrable_shifted_legendre_mul_log n (m - 2)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← legendreLogProductIntegral_def]

/-- Five-point off-diagonal recurrence for `(2n + 1) m N_{n,m}` when `1 ≤ n` and `1 < m`:
`(2n + 1) m N_{n,m} = (2m - 1)(n + 1) N_{n+1,m-1} + (2m - 1) n N_{n-1,m-1}`
`- (2n + 1)(m - 1) N_{n,m-2}`. -/
theorem mul_legendreLogProductIntegral_recurrence {n m : ℕ} (hn : 1 ≤ n) (hm : 1 < m) :
    (2 * (n : ℝ) + 1) * (m : ℝ) * legendreLogProductIntegral n m =
      (2 * (m : ℝ) - 1) * ((n : ℝ) + 1) * legendreLogProductIntegral (n + 1) (m - 1) +
        (2 * (m : ℝ) - 1) * (n : ℝ) * legendreLogProductIntegral (n - 1) (m - 1) -
        (2 * (n : ℝ) + 1) * ((m : ℝ) - 1) * legendreLogProductIntegral n (m - 2) := by
  have hm_step := mul_legendreLogProductIntegral_eq_integral_sub hm n
  have hmid :
      (2 * (n : ℝ) + 1) *
          (∫ x in (0 : ℝ)..1,
            (2 * x - 1) * aeval (2 * x - 1) (legendre n) *
              aeval (2 * x - 1) (legendre (m - 1)) * Real.log x) =
        ((n : ℝ) + 1) * legendreLogProductIntegral (n + 1) (m - 1) +
          (n : ℝ) * legendreLogProductIntegral (n - 1) (m - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    have hrew :
        (fun x : ℝ ↦
          (2 * (n : ℝ) + 1) *
            ((2 * x - 1) * aeval (2 * x - 1) (legendre n) *
              aeval (2 * x - 1) (legendre (m - 1)) * Real.log x)) =
        fun x : ℝ ↦
          ((n : ℝ) + 1) *
              (aeval (2 * x - 1) (legendre (n + 1)) *
                aeval (2 * x - 1) (legendre (m - 1)) * Real.log x) +
            (n : ℝ) *
              (aeval (2 * x - 1) (legendre (n - 1)) *
                aeval (2 * x - 1) (legendre (m - 1)) * Real.log x) := by
      ext x
      have hrec := two_mul_add_one_mul_aeval_shifted_legendre hn x
      linear_combination aeval (2 * x - 1) (legendre (m - 1)) * Real.log x * hrec
    rw [hrew,
      intervalIntegral.integral_add
        ((intervalIntegrable_shifted_legendre_mul_log (n + 1) (m - 1)).const_mul _)
        ((intervalIntegrable_shifted_legendre_mul_log (n - 1) (m - 1)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← legendreLogProductIntegral_def, ← legendreLogProductIntegral_def]
  linear_combination (2 * (n : ℝ) + 1) * hm_step + (2 * (m : ℝ) - 1) * hmid

/-! ### 4. Off-Diagonal Main Theorem and Corollary -/

private lemma off_diagonal_rational_step {n m : ℕ} (hnm : m < n) (hm : 1 < m) :
    (2 * (m : ℝ) - 1) * ((n : ℝ) + 1) *
        ((-1 : ℝ) ^ (n + m + 1) / (((n : ℝ) - (m : ℝ) + 2) * ((n : ℝ) + (m : ℝ) + 1))) +
      (2 * (m : ℝ) - 1) * (n : ℝ) *
        ((-1 : ℝ) ^ (n + m - 1) / (((n : ℝ) - (m : ℝ)) * ((n : ℝ) + (m : ℝ) - 1))) -
      (2 * (n : ℝ) + 1) * ((m : ℝ) - 1) *
        ((-1 : ℝ) ^ (n + m - 1) / (((n : ℝ) - (m : ℝ) + 2) * ((n : ℝ) + (m : ℝ) - 1))) =
      (2 * (n : ℝ) + 1) * (m : ℝ) *
        ((-1 : ℝ) ^ (n + m + 1) / (((n : ℝ) - (m : ℝ)) * ((n : ℝ) + (m : ℝ) + 1))) := by
  have hlt_r : (m : ℝ) < (n : ℝ) := by exact_mod_cast hnm
  have hm_r : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hd1 : (n : ℝ) - (m : ℝ) ≠ 0 := by linarith
  have hd2 : (n : ℝ) - (m : ℝ) + 2 ≠ 0 := by linarith
  have hd3 : (n : ℝ) + (m : ℝ) - 1 ≠ 0 := by linarith
  have hd4 : (n : ℝ) + (m : ℝ) + 1 ≠ 0 := by linarith
  have hpow : (-1 : ℝ) ^ (n + m + 1) = (-1 : ℝ) ^ (n + m - 1) := by
    have hexp : n + m + 1 = (n + m - 1) + 2 := by omega
    rw [hexp, pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
  rw [hpow]
  field_simp [hd1, hd2, hd3, hd4]
  ring

/-- Closed-form evaluation of `legendreLogProductIntegral n m` for `m < n`:
`N_{n,m} = (-1) ^ (n + m + 1) / ((n - m) * (n + m + 1))`. -/
theorem legendreLogProductIntegral_of_gt {n m : ℕ} (hnm : m < n) :
    legendreLogProductIntegral n m =
      (-1 : ℝ) ^ (n + m + 1) / (((n : ℝ) - (m : ℝ)) * ((n : ℝ) + (m : ℝ) + 1)) := by
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    rcases m with _ | _ | k
    · simpa using legendreLogProductIntegral_zero_right hnm
    · rw [legendreLogProductIntegral_one_right hnm]
      push_cast
      congr 1
      ring
    · set m' := k + 2
      have hm1 : 1 < m' := by omega
      have hn1 : 1 ≤ n := by omega
      have hrec := mul_legendreLogProductIntegral_recurrence hn1 hm1
      have h1_lt : m' - 1 < m' := by omega
      have h2_lt : m' - 2 < m' := by omega
      have ih1 := ih (m' - 1) h1_lt (n := n + 1) (by omega)
      have ih2 := ih (m' - 1) h1_lt (n := n - 1) (by omega)
      have ih3 := ih (m' - 2) h2_lt (n := n) (by omega)
      have hm1_cast : ((m' - 1 : ℕ) : ℝ) = (m' : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hm2_cast : ((m' - 2 : ℕ) : ℝ) = (m' : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
      have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn1, Nat.cast_one]
      have hexp1 : (n + 1) + (m' - 1) + 1 = n + m' + 1 := by omega
      have hexp2 : (n - 1) + (m' - 1) + 1 = n + m' - 1 := by omega
      have hexp3 : n + (m' - 2) + 1 = n + m' - 1 := by omega
      rw [hexp1, Nat.cast_add, Nat.cast_one, hm1_cast,
        show (n : ℝ) + 1 - ((m' : ℝ) - 1) = (n : ℝ) - (m' : ℝ) + 2 by ring,
        show (n : ℝ) + 1 + ((m' : ℝ) - 1) + 1 = (n : ℝ) + (m' : ℝ) + 1 by ring] at ih1
      rw [hexp2, hn1_cast, hm1_cast,
        show (n : ℝ) - 1 - ((m' : ℝ) - 1) = (n : ℝ) - (m' : ℝ) by ring,
        show (n : ℝ) - 1 + ((m' : ℝ) - 1) + 1 = (n : ℝ) + (m' : ℝ) - 1 by ring] at ih2
      rw [hexp3, hm2_cast,
        show (n : ℝ) - ((m' : ℝ) - 2) = (n : ℝ) - (m' : ℝ) + 2 by ring,
        show (n : ℝ) + ((m' : ℝ) - 2) + 1 = (n : ℝ) + (m' : ℝ) - 1 by ring] at ih3
      rw [ih1, ih2, ih3, off_diagonal_rational_step hnm hm1] at hrec
      have hfactor : (2 * (n : ℝ) + 1) * (m' : ℝ) ≠ 0 := by
        have hm_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (show 0 < m' by omega)
        positivity
      exact mul_left_cancel₀ hfactor hrec

/-- Rational three-term sum decomposition of `(2n + 1) m N_{n,m}` for `1 < m` and `m < n`. -/
theorem mul_legendreLogProductIntegral_eq_three_term_sum {n m : ℕ} (hm : 1 < m) (hnm : m < n) :
    (2 * (n : ℝ) + 1) * (m : ℝ) * legendreLogProductIntegral n m =
      (2 * (m : ℝ) - 1) * ((n : ℝ) + 1) *
          ((-1 : ℝ) ^ (n + m + 1) / (((n : ℝ) - (m : ℝ) + 2) * ((n : ℝ) + (m : ℝ) + 1))) +
        (2 * (m : ℝ) - 1) * (n : ℝ) *
          ((-1 : ℝ) ^ (n + m - 1) / (((n : ℝ) - (m : ℝ)) * ((n : ℝ) + (m : ℝ) - 1))) -
        (2 * (n : ℝ) + 1) * ((m : ℝ) - 1) *
          ((-1 : ℝ) ^ (n + m - 1) / (((n : ℝ) - (m : ℝ) + 2) * ((n : ℝ) + (m : ℝ) - 1))) := by
  rw [off_diagonal_rational_step hnm hm, legendreLogProductIntegral_of_gt hnm]

/-- Symmetric off-diagonal closed-form evaluation of `legendreLogProductIntegral n m` for `n ≠ m`:
`N_{n,m} = (-1) ^ (n + m + 1) / (|n - m| * (n + m + 1))`. -/
theorem legendreLogProductIntegral_of_ne {n m : ℕ} (hnm : n ≠ m) :
    legendreLogProductIntegral n m =
      (-1 : ℝ) ^ (n + m + 1) / (|(n : ℝ) - (m : ℝ)| * ((n : ℝ) + (m : ℝ) + 1)) := by
  rcases lt_or_gt_of_ne hnm with hlt | hgt
  · rw [legendreLogProductIntegral_comm, legendreLogProductIntegral_of_gt hlt]
    have hlt_r : (n : ℝ) < (m : ℝ) := by exact_mod_cast hlt
    rw [abs_of_neg (sub_neg.mpr hlt_r), neg_sub, add_comm m n, add_comm (m : ℝ) (n : ℝ)]
  · rw [legendreLogProductIntegral_of_gt hgt]
    have hgt_r : (m : ℝ) < (n : ℝ) := by exact_mod_cast hgt
    rw [abs_of_pos (sub_pos.mpr hgt_r)]

/-! ### 5. Concrete Evaluations, Intermediate Recurrence Discrepancy, and Diagonal Sharpness -/

/-- Concrete off-diagonal evaluation at `(n, m) = (3, 1)`: `N_{3,1} = -1 / 10`. -/
theorem legendreLogProductIntegral_three_one :
    legendreLogProductIntegral 3 1 = -1 / 10 := by
  rw [legendreLogProductIntegral_of_gt (by decide : 1 < 3)]
  norm_num

/-- Concrete off-diagonal evaluation at `(n, m) = (3, 2)`: `N_{3,2} = 1 / 6`. -/
theorem legendreLogProductIntegral_three_two :
    legendreLogProductIntegral 3 2 = 1 / 6 := by
  rw [legendreLogProductIntegral_of_gt (by decide : 2 < 3)]
  norm_num

/-- Concrete symmetric off-diagonal evaluation at `(n, m) = (2, 3)`: `N_{2,3} = 1 / 6`. -/
theorem legendreLogProductIntegral_two_three :
    legendreLogProductIntegral 2 3 = 1 / 6 := by
  rw [legendreLogProductIntegral_of_ne (by decide : 2 ≠ 3)]
  norm_num

/-- At `(n, m) = (3, 2)` (satisfying `1 ≤ n`, `1 < m`, and `m < n`), the left-hand side
`(2 * 3 + 1) * 2 * N_{3,2}` of the intermediate five-point recurrence equals `7 / 3`. -/
theorem mul_legendreLogProductIntegral_three_two_eq :
    (2 * (3 : ℝ) + 1) * (2 : ℝ) * legendreLogProductIntegral 3 2 = 7 / 3 := by
  rw [legendreLogProductIntegral_three_two]
  norm_num

/-- At `(n, m) = (3, 2)`, the right-hand side of the five-point recurrence with the printed
`(m + 1)` coefficient on `N_{n,m-2}` evaluates to `7 / 6`. -/
theorem printed_recurrence_rhs_three_two_eq :
    (2 * (2 : ℝ) - 1) * ((3 : ℝ) + 1) * legendreLogProductIntegral (3 + 1) (2 - 1) +
        (2 * (2 : ℝ) - 1) * (3 : ℝ) * legendreLogProductIntegral (3 - 1) (2 - 1) -
        (2 * (3 : ℝ) + 1) * ((2 : ℝ) + 1) * legendreLogProductIntegral 3 (2 - 2) = 7 / 6 := by
  rw [legendreLogProductIntegral_of_gt (by decide : 2 - 1 < 3 + 1),
    legendreLogProductIntegral_of_gt (by decide : 2 - 1 < 3 - 1),
    legendreLogProductIntegral_of_gt (by decide : 2 - 2 < 3)]
  norm_num

/-- Intended-domain counterexample (`n = 3`, `m = 2`, satisfying `n > m > 1` and `n ≥ 1`) showing
that the printed `(m + 1)` coefficient in the trailing term of `(2n + 1) m N_{n,m}` yields `7 / 6`
rather than `7 / 3`. -/
theorem mul_legendreLogProductIntegral_three_two_ne_printed_rhs :
    (2 * (3 : ℝ) + 1) * (2 : ℝ) * legendreLogProductIntegral 3 2 ≠
      (2 * (2 : ℝ) - 1) * ((3 : ℝ) + 1) * legendreLogProductIntegral (3 + 1) (2 - 1) +
        (2 * (2 : ℝ) - 1) * (3 : ℝ) * legendreLogProductIntegral (3 - 1) (2 - 1) -
        (2 * (3 : ℝ) + 1) * ((2 : ℝ) + 1) * legendreLogProductIntegral 3 (2 - 2) := by
  rw [mul_legendreLogProductIntegral_three_two_eq, printed_recurrence_rhs_three_two_eq]
  norm_num

/-- Diagonal base evaluation at `(n, m) = (0, 0)`: `N_{0,0} = -1`. -/
theorem legendreLogProductIntegral_zero_zero :
    legendreLogProductIntegral 0 0 = -1 := by
  simp [legendreLogProductIntegral_def, legendre_zero, integral_log]

/-- Diagonal sharpness witness at `n = m = 0`: `legendreLogProductIntegral 0 0` equals `-1` and
therefore differs from the totalized value `0` of the off-diagonal formula when `n = m`,
confirming that the hypothesis `n ≠ m` cannot be omitted. -/
theorem legendreLogProductIntegral_zero_zero_ne_offDiagonal_formula :
    legendreLogProductIntegral 0 0 ≠
      (-1 : ℝ) ^ (0 + 0 + 1) / (|(0 : ℝ) - (0 : ℝ)| * ((0 : ℝ) + (0 : ℝ) + 1)) := by
  rw [legendreLogProductIntegral_zero_zero]
  norm_num

end Papers.arxiv_2404_11173
