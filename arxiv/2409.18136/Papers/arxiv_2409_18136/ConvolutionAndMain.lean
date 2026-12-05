module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ognyan Kounchev, Hermann Render, and Tsvetomir Tsachev, "Inequalities for exponential polynomials
with applications to moment sequences", arXiv:2409.18136 (arXiv:2409.18136v1),
https://arxiv.org/abs/2409.18136v1 (DOI: https://doi.org/10.4310/arkiv.2026.v64.n2.a5).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2409_18136.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_2409_18136.Basis

/-!
# Convolution Identity and Main Inequalities for Exponential Polynomials

The fundamental convolution representation (`ThmMain0`, `\eqref{eqnew0}`, `\eqref{eqNew}`),
nonnegativity and strict positivity comparison inequalities (`ThmMain1`), Hankel matrix
positive (semi)definiteness (`ThmMain2`), two-sided extension to $[A, B]$ (`ThmMain12plus`),
and the sign-change counterexample `Example0`.

## Main declarations

- `Papers.arxiv_2409_18136.integral_pow_mul_iteratedDeriv_fundamentalFun`:
  integration-by-parts identity `\eqref{eqNew}`.
- `Papers.arxiv_2409_18136.factorial_mul_iteratedDeriv_fundamentalFun_eq`:
  monomial convolution identity `\eqref{eqnew0}`.
- `Papers.arxiv_2409_18136.convolutionIdentity`:
  polynomial convolution identity `ThmMain0`.
- `Papers.arxiv_2409_18136.polynomial_ineq_of_nonneg`,
  `Papers.arxiv_2409_18136.polynomial_strict_ineq_of_nonneg`, and
  `Papers.arxiv_2409_18136.polynomial_strict_ineq_iff`:
  repaired `ThmMain1` (`≥` on $[0, B]$; `>` iff $\Lambda_n \ne 0$ and $x \ne 0$).
- `Papers.arxiv_2409_18136.hankelMatrix`, `Papers.arxiv_2409_18136.hankelMatrix_posSemidef`,
  `Papers.arxiv_2409_18136.hankelMatrix_posDef`,
  `Papers.arxiv_2409_18136.hankelMatrix_posDef_iff`:
  Hankel matrix $H_{n,k}(x)$ and sharp `ThmMain2` characterizations.
- `Papers.arxiv_2409_18136.example0_fundamentalFun`,
  `Papers.arxiv_2409_18136.example0_matrix_det_eq`,
  `Papers.arxiv_2409_18136.example0_matrix_det_neg`,
  `Papers.arxiv_2409_18136.example0_matrix_det_zero`,
  `Papers.arxiv_2409_18136.example0_matrix_det_pos`,
  `Papers.arxiv_2409_18136.example0_hankel_zero_neg`,
  `Papers.arxiv_2409_18136.example0_secondDeriv_eq`,
  `Papers.arxiv_2409_18136.example0_secondDeriv_neg`,
  `Papers.arxiv_2409_18136.example0_secondDeriv_zero`,
  `Papers.arxiv_2409_18136.example0_secondDeriv_pos`,
  `Papers.arxiv_2409_18136.example0_log_sqrt5_add_3_approx`,
  `Papers.arxiv_2409_18136.example0_two_log_two_approx`:
  explicit formulas, sign-change intervals, and numerical root bounds for `Example0`
  ($\Lambda_1 = (-1, -2)$).
- `Papers.arxiv_2409_18136.polynomial_ineq_twoSided`,
  `Papers.arxiv_2409_18136.polynomial_strict_ineq_twoSided`,
  `Papers.arxiv_2409_18136.hankelMatrix_posSemidef_twoSided`,
  `Papers.arxiv_2409_18136.hankelMatrix_posDef_twoSided`,
  `Papers.arxiv_2409_18136.hankelMatrix_posDef_twoSided_iff`:
  repaired and sharp `ThmMain12plus` on $[A, B]$ for $A < 0 < B$.

## Source correspondence

- `main.tex` (`arXiv:2409.18136v1`):
  - Section 1: `ThmMain1`, `ThmMain2`.
  - Section 2: `ThmMain0`, `\eqref{eqnew0}`, `\eqref{eqNew}`, `Example0`, `ThmMain12plus`.

## Formalization Notes

- `ThmMain1` (`main.tex` lines 217–238): strict inequality `>` fails at $x = 0$ and when
  $\Lambda_n = 0$; formalized as `≥` on $[0, B]$ unconditionally and `>` on $(0, B]$ when
  $R \ne 0$ and $\Lambda_n \ne 0$.
- `ThmMain2` (`main.tex` lines 242–267) and `ThmMain12plus` (`main.tex` lines 541–568):
  positive definiteness of $H_{n,k}(x)$ fails at $x = 0$ and when $\Lambda_n = 0$ for $k \ge 1$;
  formalized as `Matrix.PosSemidef` on $[0, B]$ (resp. $[A, B]$) and `Matrix.PosDef` off $0$
  when $\Lambda_n \ne 0$.
- `Example0` (`main.tex` lines 516–536): $\det H_{1,1}(x)$ vanishes at the right endpoint
  $\ln(\sqrt{5} + 3)$ and $\Phi_{\Lambda_1}''(x)$ vanishes at $2\ln 2$; strict negativity holds
  on the half-open intervals $[0, \ln(\sqrt{5} + 3))$ and $[0, 2\ln 2)$.
-/

public section

namespace Papers.arxiv_2409_18136

open scoped BigOperators Interval
open Matrix MeasureTheory intervalIntegral

private theorem contDiff_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f) (k : ℕ) :
    ContDiff ℝ ⊤ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv'

private theorem hasDerivAt_ofReal (u : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 u :=
  Complex.ofRealCLM.hasDerivAt (x := u)

private theorem hasDerivAt_neg_iteratedDeriv_sub {f : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f)
    (m : ℕ) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -iteratedDeriv m f (x - s))
      (iteratedDeriv (m + 1) f (x - t)) t := by
  have hd : HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f (x - t)) (x - t) := by
    rw [iteratedDeriv_succ]
    exact (((contDiff_iteratedDeriv hf m).differentiable (by simp)).differentiableAt).hasDerivAt
  have hsub : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t :=
    (hasDerivAt_id t).const_sub x
  have hcomp := (hd.scomp t hsub).fun_neg
  simpa using hcomp

private theorem intervalIntegral_finset_sum_fun {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hi_int : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hs_int : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b := by
      convert IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj) using 1
      ext t
      simp
    rw [intervalIntegral.integral_add hi_int hs_int,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-! ### Convolution identities (`\eqref{eqNew}`, `\eqref{eqnew0}`, `ThmMain0`) -/

section Convolution

private theorem integral_pow_mul_iteratedDeriv_fundamentalFun_aux {n : ℕ}
    (Λ : Fin (n + 1) → ℂ) (x : ℝ) :
    ∀ k m : ℕ, k < m → m ≤ n →
      ∫ t in (0 : ℝ)..x, (t : ℂ) ^ k * iteratedDeriv m (fundamentalFun Λ) (x - t) =
        (Nat.factorial k : ℂ) * iteratedDeriv (m - k - 1) (fundamentalFun Λ) x := by
  intro k
  induction k with
  | zero =>
    intro m hm hmn
    have hm1 : 1 ≤ m := hm
    let v : ℝ → ℂ := fun t ↦ -iteratedDeriv (m - 1) (fundamentalFun Λ) (x - t)
    have hv : ∀ t ∈ [[(0 : ℝ), x]],
        HasDerivAt v (iteratedDeriv m (fundamentalFun Λ) (x - t)) t := by
      intro t _
      have h := hasDerivAt_neg_iteratedDeriv_sub (contDiff_fundamentalFun Λ) (m - 1) x t
      rwa [Nat.sub_add_cancel hm1] at h
    have hint : IntervalIntegrable
        (fun t ↦ iteratedDeriv m (fundamentalFun Λ) (x - t)) volume 0 x :=
      ((contDiff_iteratedDeriv (contDiff_fundamentalFun Λ) m).continuous.comp
        (continuous_const.sub continuous_id)).intervalIntegrable 0 x
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hv hint
    have h0 : iteratedDeriv (m - 1) (fundamentalFun Λ) 0 = 0 :=
      iteratedDeriv_fundamentalFun_zero_lt Λ (by omega)
    simpa [v, h0, show m - 0 - 1 = m - 1 from rfl] using hftc
  | succ k ih =>
    intro m hm hmn
    have hm1 : 1 ≤ m := by omega
    let u : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (k + 1)
    let u' : ℝ → ℂ := fun t ↦ ((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k
    let v : ℝ → ℂ := fun t ↦ -iteratedDeriv (m - 1) (fundamentalFun Λ) (x - t)
    let v' : ℝ → ℂ := fun t ↦ iteratedDeriv m (fundamentalFun Λ) (x - t)
    have hu : ∀ t ∈ [[(0 : ℝ), x]], HasDerivAt u (u' t) t := fun t _ ↦ by
      simpa [u, u'] using (hasDerivAt_ofReal t).fun_pow (k + 1)
    have hv : ∀ t ∈ [[(0 : ℝ), x]], HasDerivAt v (v' t) t := fun t _ ↦ by
      have h := hasDerivAt_neg_iteratedDeriv_sub (contDiff_fundamentalFun Λ) (m - 1) x t
      rwa [Nat.sub_add_cancel hm1] at h
    have hu' : IntervalIntegrable u' volume 0 x :=
      (continuous_const.mul (Complex.continuous_ofReal.pow k)).intervalIntegrable 0 x
    have hv' : IntervalIntegrable v' volume 0 x :=
      ((contDiff_iteratedDeriv (contDiff_fundamentalFun Λ) m).continuous.comp
        (continuous_const.sub continuous_id)).intervalIntegrable 0 x
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have h0 : iteratedDeriv (m - 1) (fundamentalFun Λ) 0 = 0 :=
      iteratedDeriv_fundamentalFun_zero_lt Λ (by omega)
    have ih' := ih (m - 1) (by omega) (by omega)
    have hcongr : ∫ t in (0 : ℝ)..x, u' t * v t =
        -((k + 1 : ℕ) : ℂ) *
          ∫ t in (0 : ℝ)..x, (t : ℂ) ^ k * iteratedDeriv (m - 1) (fundamentalFun Λ) (x - t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [u', v]
      ring
    change ∫ t in (0 : ℝ)..x, u t * v' t =
      (Nat.factorial (k + 1) : ℂ) * iteratedDeriv (m - (k + 1) - 1) (fundamentalFun Λ) x
    rw [hibp, hcongr, ih']
    have hux : u x * v x = 0 := by simp [u, v, h0]
    have hu0 : u 0 * v 0 = 0 := by simp [u]
    rw [hux, hu0, sub_zero, zero_sub, neg_mul, neg_neg, Nat.factorial_succ]
    have hidx : m - 1 - k - 1 = m - (k + 1) - 1 := by omega
    rw [hidx]
    push_cast
    ring

/-- Integration-by-parts identity `\eqref{eqNew}`: for $k < n$ and any $x \in \mathbb{R}$,
$\int_0^x t^k \Phi_{\Lambda_n}^{(n)}(x - t)\, dt = k!\, \Phi_{\Lambda_n}^{(n - k - 1)}(x)$. -/
theorem integral_pow_mul_iteratedDeriv_fundamentalFun {n : ℕ} (Λ : Fin (n + 1) → ℂ)
    {k : ℕ} (hk : k < n) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, (t : ℂ) ^ k * iteratedDeriv n (fundamentalFun Λ) (x - t) =
      (Nat.factorial k : ℂ) * iteratedDeriv (n - k - 1) (fundamentalFun Λ) x :=
  integral_pow_mul_iteratedDeriv_fundamentalFun_aux Λ x k n hk le_rfl

/-- Monomial convolution identity `\eqref{eqnew0}`: for $k \le n$ and any $x \in \mathbb{R}$,
$k!\, \Phi_{\Lambda_n}^{(n-k)}(x) =
x^k + \int_0^x t^k \Phi_{\Lambda_n}^{(n+1)}(x - t)\, dt$. -/
theorem factorial_mul_iteratedDeriv_fundamentalFun_eq {n : ℕ} (Λ : Fin (n + 1) → ℂ)
    {k : ℕ} (hk : k ≤ n) (x : ℝ) :
    (Nat.factorial k : ℂ) * iteratedDeriv (n - k) (fundamentalFun Λ) x =
      (x : ℂ) ^ k +
        ∫ t in (0 : ℝ)..x, (t : ℂ) ^ k * iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t) := by
  rcases k with _ | k
  · let v : ℝ → ℂ := fun t ↦ -iteratedDeriv n (fundamentalFun Λ) (x - t)
    have hv : ∀ t ∈ [[(0 : ℝ), x]],
        HasDerivAt v (iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t)) t := fun t _ ↦
      hasDerivAt_neg_iteratedDeriv_sub (contDiff_fundamentalFun Λ) n x t
    have hint : IntervalIntegrable
        (fun t ↦ iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t)) volume 0 x :=
      ((contDiff_iteratedDeriv (contDiff_fundamentalFun Λ) (n + 1)).continuous.comp
        (continuous_const.sub continuous_id)).intervalIntegrable 0 x
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hv hint
    have hn1 : iteratedDeriv n (fundamentalFun Λ) 0 = 1 :=
      iteratedDeriv_fundamentalFun_zero_self Λ
    have hint' :
        ∫ t in (0 : ℝ)..x, (t : ℂ) ^ 0 * iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t) =
          iteratedDeriv n (fundamentalFun Λ) x - 1 := by
      simp only [pow_zero, one_mul]
      rw [hftc]
      simp only [v, sub_self, hn1, sub_zero]
      ring
    rw [hint']
    simp
  · have hkn : k < n := Nat.lt_of_succ_le hk
    let u : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (k + 1)
    let u' : ℝ → ℂ := fun t ↦ ((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k
    let v : ℝ → ℂ := fun t ↦ -iteratedDeriv n (fundamentalFun Λ) (x - t)
    let v' : ℝ → ℂ := fun t ↦ iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t)
    have hu : ∀ t ∈ [[(0 : ℝ), x]], HasDerivAt u (u' t) t := fun t _ ↦ by
      simpa [u, u'] using (hasDerivAt_ofReal t).fun_pow (k + 1)
    have hv : ∀ t ∈ [[(0 : ℝ), x]], HasDerivAt v (v' t) t := fun t _ ↦
      hasDerivAt_neg_iteratedDeriv_sub (contDiff_fundamentalFun Λ) n x t
    have hu' : IntervalIntegrable u' volume 0 x :=
      (continuous_const.mul (Complex.continuous_ofReal.pow k)).intervalIntegrable 0 x
    have hv' : IntervalIntegrable v' volume 0 x :=
      ((contDiff_iteratedDeriv (contDiff_fundamentalFun Λ) (n + 1)).continuous.comp
        (continuous_const.sub continuous_id)).intervalIntegrable 0 x
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hcongr : ∫ t in (0 : ℝ)..x, u' t * v t =
        -((k + 1 : ℕ) : ℂ) *
          ∫ t in (0 : ℝ)..x, (t : ℂ) ^ k * iteratedDeriv n (fundamentalFun Λ) (x - t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [u', v]
      ring
    have heqNew := integral_pow_mul_iteratedDeriv_fundamentalFun Λ hkn x
    have hn1 : iteratedDeriv n (fundamentalFun Λ) 0 = 1 :=
      iteratedDeriv_fundamentalFun_zero_self Λ
    have hint_eq :
        ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (k + 1) *
          iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t) =
          -(x : ℂ) ^ (k + 1) +
            (Nat.factorial (k + 1) : ℂ) *
              iteratedDeriv (n - (k + 1)) (fundamentalFun Λ) x := by
      change ∫ t in (0 : ℝ)..x, u t * v' t = _
      rw [hibp, hcongr, heqNew]
      have hux : u x * v x = -(x : ℂ) ^ (k + 1) := by simp [u, v, hn1]
      have hu0 : u 0 * v 0 = 0 := by simp [u]
      rw [hux, hu0, sub_zero, Nat.factorial_succ]
      have hidx : n - k - 1 = n - (k + 1) := by omega
      rw [hidx]
      push_cast
      ring
    rw [hint_eq]
    ring

/-- Polynomial convolution identity (`ThmMain0`): for any polynomial $R \in \mathbb{C}[X]$ of
degree $\le n$ and any $x \in \mathbb{R}$,
$\sum_{k=0}^n a_k k!\, \Phi_{\Lambda_n}^{(n-k)}(x) =
R(x) + \int_0^x R(t)\, \Phi_{\Lambda_n}^{(n+1)}(x - t)\, dt$. -/
theorem convolutionIdentity {n : ℕ} (Λ : Fin (n + 1) → ℂ)
    {R : Polynomial ℂ} (hR : R.natDegree ≤ n) (x : ℝ) :
    ∑ k : Fin (n + 1),
        R.coeff k.val * ((Nat.factorial k.val : ℂ) *
          iteratedDeriv (n - k.val) (fundamentalFun Λ) x) =
      R.eval (x : ℂ) +
        ∫ t in (0 : ℝ)..x, R.eval (t : ℂ) *
          iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t) := by
  have hsum_R : ∀ z : ℂ, R.eval z = ∑ k : Fin (n + 1), R.coeff k.val * z ^ k.val := fun z ↦ by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hR), Finset.sum_range]
  have hint_sum :
      ∫ t in (0 : ℝ)..x, R.eval (t : ℂ) * iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t) =
        ∑ k : Fin (n + 1), R.coeff k.val *
          ∫ t in (0 : ℝ)..x, (t : ℂ) ^ k.val *
            iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t) := by
    have hfun : (fun t : ℝ ↦ R.eval (t : ℂ) *
          iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t)) =
        fun t : ℝ ↦ ∑ k : Fin (n + 1), R.coeff k.val *
          ((t : ℂ) ^ k.val * iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t)) := by
      ext t
      rw [hsum_R (t : ℂ), Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))),
        IntervalIntegrable (fun t : ℝ ↦ R.coeff k.val *
          ((t : ℂ) ^ k.val * iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t))) volume 0 x :=
      fun k _ ↦ (continuous_const.mul ((Complex.continuous_ofReal.pow k.val).mul
        ((contDiff_iteratedDeriv (contDiff_fundamentalFun Λ) (n + 1)).continuous.comp
          (continuous_const.sub continuous_id)))).intervalIntegrable 0 x
    rw [hfun, intervalIntegral_finset_sum_fun Finset.univ _ 0 x hint_k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
  rw [hint_sum, hsum_R (x : ℂ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [factorial_mul_iteratedDeriv_fundamentalFun_eq Λ (Nat.lt_succ_iff.mp k.isLt) x]
  ring

/-- Real-valued polynomial convolution identity: specialization of `convolutionIdentity` to a
real polynomial $R \in \mathbb{R}[X]$ when $\Phi_{\Lambda_n}$ is real-valued on $\mathbb{R}$. -/
theorem convolutionIdentity_re {n : ℕ} (Λ : Fin (n + 1) → ℂ)
    (hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0)
    {R : Polynomial ℝ} (hR : R.natDegree ≤ n) (x : ℝ) :
    ∑ k : Fin (n + 1),
        R.coeff k.val * ((Nat.factorial k.val : ℝ) *
          (iteratedDeriv (n - k.val) (fundamentalFun Λ) x).re) =
      R.eval x +
        ∫ t in (0 : ℝ)..x, R.eval t *
          (iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t)).re := by
  let RC : Polynomial ℂ := R.map Complex.ofRealHom
  have hRC_deg : RC.natDegree ≤ n := (Polynomial.natDegree_map_le).trans hR
  have hconv := congrArg Complex.re (convolutionIdentity Λ hRC_deg x)
  have hcoeff : ∀ k : ℕ, RC.coeff k = ((R.coeff k : ℝ) : ℂ) := fun k ↦ by
    simp [RC, Polynomial.coeff_map]
  have heval : ∀ t : ℝ, RC.eval (t : ℂ) = ((R.eval t : ℝ) : ℂ) := fun t ↦ by
    simpa [RC] using Polynomial.eval_map_apply Complex.ofRealHom t
  have hLHS : (∑ k : Fin (n + 1), RC.coeff k.val * ((Nat.factorial k.val : ℂ) *
      iteratedDeriv (n - k.val) (fundamentalFun Λ) x)).re =
      ∑ k : Fin (n + 1), R.coeff k.val * ((Nat.factorial k.val : ℝ) *
        (iteratedDeriv (n - k.val) (fundamentalFun Λ) x).re) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcoeff k.val,
      show (Nat.factorial k.val : ℂ) = ((Nat.factorial k.val : ℝ) : ℂ) by norm_cast]
    simp [Complex.mul_re]
  have hint : (∫ t in (0 : ℝ)..x, RC.eval (t : ℂ) *
        iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t)).re =
      ∫ t in (0 : ℝ)..x, R.eval t *
        (iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t)).re := by
    have hfun : (fun t : ℝ ↦ RC.eval (t : ℂ) *
          iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t)) =
        fun t : ℝ ↦ ((R.eval t *
          (iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t)).re : ℝ) : ℂ) := by
      ext t
      have him := iteratedDeriv_fundamentalFun_im_eq_zero hreal (n + 1) (x - t)
      rw [heval t]
      apply Complex.ext
      · simp [Complex.mul_re, him]
      · simp [Complex.mul_im, him]
    rw [hfun, intervalIntegral.integral_ofReal]
    simp
  rw [hLHS, Complex.add_re, heval x, Complex.ofReal_re, hint] at hconv
  exact hconv

end Convolution

/-! ### Main inequality `ThmMain1` and Hankel positivity `ThmMain2` -/

section MainInequalities

private theorem exists_ne_zero_on_Icc {n : ℕ} {Λ : Fin (n + 1) → ℂ} (hΛ : Λ ≠ 0)
    (hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0)
    {R : Polynomial ℝ} (hRne : R ≠ 0) {a b x₀ : ℝ} (hab : a < b) :
    ∃ c ∈ Set.Icc a b,
      R.eval c * (iteratedDeriv (n + 1) (fundamentalFun Λ) (x₀ - c)).re ≠ 0 := by
  classical
  by_contra hnone
  push Not at hnone
  have hzero_C : ∀ t ∈ Set.Icc a b,
      ((R.eval t : ℝ) : ℂ) * iteratedDeriv (n + 1) (fundamentalFun Λ) (x₀ - t) = 0 := by
    intro t ht
    have hre := hnone t ht
    have him := iteratedDeriv_fundamentalFun_im_eq_zero hreal (n + 1) (x₀ - t)
    apply Complex.ext
    · simp [Complex.mul_re, him, hre]
    · simp [Complex.mul_im, him]
  have han_phi : AnalyticOnNhd ℝ
      (fun t : ℝ ↦ iteratedDeriv (n + 1) (fundamentalFun Λ) (x₀ - t)) Set.univ := by
    have han_der : ∀ k : ℕ, AnalyticOnNhd ℝ (iteratedDeriv k (fundamentalFun Λ)) Set.univ := by
      intro k
      induction k with
      | zero => simpa using analyticOnNhd_fundamentalFun Λ
      | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
    have hsub : AnalyticOnNhd ℝ (fun t : ℝ ↦ x₀ - t) Set.univ :=
      fun t _ ↦ analyticAt_const.sub analyticAt_id
    exact fun t _ ↦ (han_der (n + 1) (x₀ - t) (Set.mem_univ _)).comp (hsub t (Set.mem_univ _))
  have han_R : AnalyticOnNhd ℝ (fun t : ℝ ↦ ((R.eval t : ℝ) : ℂ)) Set.univ := by
    have hsum : (fun t : ℝ ↦ ((R.eval t : ℝ) : ℂ)) =
        fun t : ℝ ↦ ∑ k ∈ Finset.range (R.natDegree + 1),
          ((R.coeff k : ℝ) : ℂ) * (t : ℂ) ^ k := by
      ext t
      have hev : R.eval t = ∑ k ∈ Finset.range (R.natDegree + 1), R.coeff k * t ^ k :=
        Polynomial.eval_eq_sum_range (p := R) t
      rw [hev, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by simp
    rw [hsum]
    exact Finset.analyticOnNhd_fun_sum _ fun k _ t _ ↦
      analyticAt_const.mul ((Complex.ofRealCLM.analyticAt t).pow k)
  have han_prod : AnalyticOnNhd ℝ
      (fun t : ℝ ↦ ((R.eval t : ℝ) : ℂ) *
        iteratedDeriv (n + 1) (fundamentalFun Λ) (x₀ - t)) Set.univ :=
    han_R.mul han_phi
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hev : (fun t : ℝ ↦ ((R.eval t : ℝ) : ℂ) *
      iteratedDeriv (n + 1) (fundamentalFun Λ) (x₀ - t)) =ᶠ[nhds ((a + b) / 2)] 0 := by
    filter_upwards [Icc_mem_nhds hmid.1 hmid.2] with t ht
    exact hzero_C t ht
  have hall0 : ∀ t : ℝ,
      ((R.eval t : ℝ) : ℂ) * iteratedDeriv (n + 1) (fundamentalFun Λ) (x₀ - t) = 0 := fun t ↦
    han_prod.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ ((a + b) / 2)) hev (Set.mem_univ t)
  have hinf_R : ∃ t₀ : ℝ, R.eval t₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    have hsub : Set.range (id : ℝ → ℝ) ⊆ (R.roots.toFinset : Set ℝ) := by
      rintro t ⟨t', rfl⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hRne).mpr (h0 t'))
    exact (Set.infinite_range_of_injective Function.injective_id)
      (R.roots.toFinset.finite_toSet.subset hsub)
  obtain ⟨t₀, ht₀⟩ := hinf_R
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.continuousAt_iff.mp R.continuous.continuousAt |R.eval t₀| (abs_pos.mpr ht₀)
  have hev_phi :
      (fun t : ℝ ↦ iteratedDeriv (n + 1) (fundamentalFun Λ) (x₀ - t)) =ᶠ[nhds t₀] 0 := by
    filter_upwards [Metric.ball_mem_nhds t₀ hδpos] with t ht
    have hne : R.eval t ≠ 0 := by
      have hdist : |R.eval t - R.eval t₀| < |R.eval t₀| := by
        simpa [Real.dist_eq] using hδ ht
      intro hRt
      rw [hRt, zero_sub, abs_neg] at hdist
      exact lt_irrefl _ hdist
    exact (mul_eq_zero.mp (hall0 t)).resolve_left (Complex.ofReal_ne_zero.mpr hne)
  have hphi0 : ∀ t : ℝ, iteratedDeriv (n + 1) (fundamentalFun Λ) (x₀ - t) = 0 := fun t ↦
    han_phi.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ t₀) hev_phi (Set.mem_univ t)
  have hΛ0 : ∀ y : ℝ, iteratedDeriv (n + 1) (fundamentalFun Λ) y = 0 := fun y ↦ by
    have := hphi0 (x₀ - y)
    rwa [sub_sub_cancel] at this
  exact hΛ ((iteratedDeriv_succ_fundamentalFun_eq_zero_iff Λ).mp hΛ0)

/-- Non-strict comparison inequality (`ThmMain1`, repaired on $[0, B]$): if $\Phi_{\Lambda_n}$
is real-valued and $\Phi_{\Lambda_n}^{(n+1)}(x) \ge 0$ on $[0, B]$, then for any polynomial
$R \in \mathbb{R}[X]$ of degree $\le n$ with $R \ge 0$ on $[0, B]$,
$R(x) \le \sum_{k=0}^n a_k k!\, \Phi_{\Lambda_n}^{(n-k)}(x)$ for all $x \in [0, B]$. -/
theorem polynomial_ineq_of_nonneg {n : ℕ} (Λ : Fin (n + 1) → ℂ) {B : ℝ}
    (hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0)
    (hderiv : ∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re)
    {R : Polynomial ℝ} (hRdeg : R.natDegree ≤ n)
    (hRnonneg : ∀ t ∈ Set.Icc 0 B, 0 ≤ R.eval t)
    {x : ℝ} (hx : x ∈ Set.Icc 0 B) :
    R.eval x ≤ ∑ k : Fin (n + 1),
      R.coeff k.val * ((Nat.factorial k.val : ℝ) *
        (iteratedDeriv (n - k.val) (fundamentalFun Λ) x).re) := by
  rw [convolutionIdentity_re Λ hreal hRdeg x]
  have hint : 0 ≤ ∫ t in (0 : ℝ)..x,
      R.eval t * (iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t)).re := by
    refine intervalIntegral.integral_nonneg hx.1 fun t ht ↦ ?_
    have htB : t ∈ Set.Icc 0 B := ⟨ht.1, ht.2.trans hx.2⟩
    have hxtB : x - t ∈ Set.Icc 0 B := ⟨by linarith [ht.2], by linarith [ht.1, hx.2]⟩
    exact mul_nonneg (hRnonneg t htB) (hderiv (x - t) hxtB)
  linarith

/-- Strict comparison inequality (`ThmMain1`, repaired on $(0, B]$): under the assumptions of
`polynomial_ineq_of_nonneg`, if in addition $R \ne 0$ and $\Lambda_n \ne 0$, then
$R(x) < \sum_{k=0}^n a_k k!\, \Phi_{\Lambda_n}^{(n-k)}(x)$ for all $x \in (0, B]$. -/
theorem polynomial_strict_ineq_of_nonneg {n : ℕ} {Λ : Fin (n + 1) → ℂ} (hΛ : Λ ≠ 0) {B : ℝ}
    (hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0)
    (hderiv : ∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re)
    {R : Polynomial ℝ} (hRne : R ≠ 0) (hRdeg : R.natDegree ≤ n)
    (hRnonneg : ∀ t ∈ Set.Icc 0 B, 0 ≤ R.eval t)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 B) :
    R.eval x < ∑ k : Fin (n + 1),
      R.coeff k.val * ((Nat.factorial k.val : ℝ) *
        (iteratedDeriv (n - k.val) (fundamentalFun Λ) x).re) := by
  rw [convolutionIdentity_re Λ hreal hRdeg x]
  have hcont : ContinuousOn
      (fun t : ℝ ↦ R.eval t * (iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t)).re)
      (Set.Icc 0 x) :=
    (R.continuous.mul (Complex.continuous_re.comp
      ((contDiff_iteratedDeriv (contDiff_fundamentalFun Λ) (n + 1)).continuous.comp
        (continuous_const.sub continuous_id)))).continuousOn
  have hnonneg_Icc : ∀ t ∈ Set.Icc 0 x,
      0 ≤ R.eval t * (iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t)).re := fun t ht ↦ by
    have htB : t ∈ Set.Icc 0 B := ⟨ht.1, ht.2.trans hx.2⟩
    have hxtB : x - t ∈ Set.Icc 0 B := ⟨by linarith [ht.2], by linarith [ht.1, hx.2]⟩
    exact mul_nonneg (hRnonneg t htB) (hderiv (x - t) hxtB)
  have hpos_ex : ∃ c ∈ Set.Icc 0 x,
      0 < R.eval c * (iteratedDeriv (n + 1) (fundamentalFun Λ) (x - c)).re := by
    obtain ⟨c, hc, hne⟩ := exists_ne_zero_on_Icc hΛ hreal hRne hx.1 (x₀ := x)
    exact ⟨c, hc, lt_of_le_of_ne (hnonneg_Icc c hc) hne.symm⟩
  have hpos : 0 < ∫ t in (0 : ℝ)..x,
      R.eval t * (iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t)).re :=
    intervalIntegral.integral_pos hx.1 hcont (fun t ht ↦ hnonneg_Icc t ⟨ht.1.le, ht.2⟩) hpos_ex
  linarith

/-- Sharp necessary and sufficient characterization of strict inequality in `ThmMain1` on $[0, B]$:
under the hypotheses of `ThmMain1`, strict inequality holds at $x \in [0, B]$ iff
$\Lambda_n \ne 0$ and $x \ne 0$. -/
theorem polynomial_strict_ineq_iff {n : ℕ} (Λ : Fin (n + 1) → ℂ) {B : ℝ}
    (hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0)
    (hderiv : ∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re)
    {R : Polynomial ℝ} (hRne : R ≠ 0) (hRdeg : R.natDegree ≤ n)
    (hRnonneg : ∀ t ∈ Set.Icc 0 B, 0 ≤ R.eval t)
    {x : ℝ} (hx : x ∈ Set.Icc 0 B) :
    (R.eval x < ∑ k : Fin (n + 1),
      R.coeff k.val * ((Nat.factorial k.val : ℝ) *
        (iteratedDeriv (n - k.val) (fundamentalFun Λ) x).re)) ↔
      Λ ≠ 0 ∧ x ≠ 0 := by
  constructor
  · intro hlt
    refine ⟨?_, ?_⟩
    · rintro rfl
      rw [convolutionIdentity_re 0 hreal hRdeg x] at hlt
      have h0 : ∀ y : ℝ, iteratedDeriv (n + 1) (fundamentalFun (0 : Fin (n + 1) → ℂ)) y = 0 :=
        (iteratedDeriv_succ_fundamentalFun_eq_zero_iff 0).mpr rfl
      have hint0 : ∫ t in (0 : ℝ)..x,
          R.eval t * (iteratedDeriv (n + 1) (fundamentalFun (0 : Fin (n + 1) → ℂ)) (x - t)).re =
            0 := by
        simp [h0]
      linarith
    · rintro rfl
      rw [convolutionIdentity_re Λ hreal hRdeg 0, intervalIntegral.integral_same, add_zero] at hlt
      exact lt_irrefl _ hlt
  · rintro ⟨hΛ, hx0⟩
    exact polynomial_strict_ineq_of_nonneg hΛ hreal hderiv hRne hRdeg hRnonneg
      ⟨lt_of_le_of_ne hx.1 hx0.symm, hx.2⟩

/-- The $(k+1) \times (k+1)$ Hankel matrix $H_{n,k}(x)$ with $(r, s)$-entry
$(r + s)!\, \mathrm{Re}\,\Phi_{\Lambda_n}^{(n - (r + s))}(x)$. -/
@[expose] noncomputable def hankelMatrix {n : ℕ} (Λ : Fin (n + 1) → ℂ) (k : ℕ) (x : ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun r s ↦
    (Nat.factorial (r.val + s.val) : ℝ) *
      (iteratedDeriv (n - (r.val + s.val)) (fundamentalFun Λ) x).re

/-- Unfolding identity for entries of `hankelMatrix`. -/
theorem hankelMatrix_apply {n : ℕ} (Λ : Fin (n + 1) → ℂ) (k : ℕ) (x : ℝ)
    (r s : Fin (k + 1)) :
    hankelMatrix Λ k x r s =
      (Nat.factorial (r.val + s.val) : ℝ) *
        (iteratedDeriv (n - (r.val + s.val)) (fundamentalFun Λ) x).re :=
  rfl

/-- `hankelMatrix Λ k x` is symmetric (`IsHermitian` over `ℝ`). -/
theorem hankelMatrix_isHermitian {n : ℕ} (Λ : Fin (n + 1) → ℂ) (k : ℕ) (x : ℝ) :
    (hankelMatrix Λ k x).IsHermitian := by
  ext r s
  simp [hankelMatrix_apply, add_comm]

private noncomputable def evalPolyOfVec {k : ℕ} (p : Fin (k + 1) → ℝ) : Polynomial ℝ :=
  ∑ r : Fin (k + 1), Polynomial.C (p r) * Polynomial.X ^ r.val

private theorem evalPolyOfVec_sq_natDegree_le {n k : ℕ} (hk : 2 * k ≤ n)
    (p : Fin (k + 1) → ℝ) : (evalPolyOfVec p ^ 2).natDegree ≤ n := by
  have hP_deg : (evalPolyOfVec p).natDegree ≤ k := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun r _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le (p r) r.val).trans (Nat.lt_succ_iff.mp r.isLt)
  calc (evalPolyOfVec p ^ 2).natDegree ≤ 2 * (evalPolyOfVec p).natDegree :=
        Polynomial.natDegree_pow_le
    _ ≤ 2 * k := Nat.mul_le_mul_left 2 hP_deg
    _ ≤ n := hk

private theorem evalPolyOfVec_sq_ne_zero {k : ℕ} {p : Fin (k + 1) → ℝ} (hp : p ≠ 0) :
    evalPolyOfVec p ^ 2 ≠ 0 := by
  refine pow_ne_zero 2 fun hP0 ↦ hp ?_
  funext r
  have hcr : (evalPolyOfVec p).coeff r.val = p r := by
    simp only [evalPolyOfVec, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs
      have hne : r.val ≠ s.val := fun h ↦ hs (Fin.ext h.symm)
      simp [hne]
    · simp
  rw [← hcr, hP0, Polynomial.coeff_zero, Pi.zero_apply]

private theorem hankel_quadratic_eq_poly_sum {n k : ℕ} (Λ : Fin (n + 1) → ℂ)
    (hk : 2 * k ≤ n) (x : ℝ) (p : Fin (k + 1) → ℝ) :
    star p ⬝ᵥ (hankelMatrix Λ k x *ᵥ p) =
      ∑ j : Fin (n + 1),
        (evalPolyOfVec p ^ 2).coeff j.val * ((Nat.factorial j.val : ℝ) *
          (iteratedDeriv (n - j.val) (fundamentalFun Λ) x).re) := by
  have hP2_eq : evalPolyOfVec p ^ 2 = ∑ r : Fin (k + 1), ∑ s : Fin (k + 1),
      Polynomial.C (p r * p s) * Polynomial.X ^ (r.val + s.val) := by
    rw [sq]
    simp only [evalPolyOfVec, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    calc
      Polynomial.C (p s) * Polynomial.X ^ s.val * (Polynomial.C (p r) * Polynomial.X ^ r.val) =
          (Polynomial.C (p r) * Polynomial.C (p s)) *
            (Polynomial.X ^ r.val * Polynomial.X ^ s.val) := by ring
      _ = Polynomial.C (p r * p s) * Polynomial.X ^ (r.val + s.val) := by
          rw [← Polynomial.C_mul, ← pow_add]
  have hcoeff : ∀ j : ℕ, (evalPolyOfVec p ^ 2).coeff j =
      ∑ r : Fin (k + 1), ∑ s : Fin (k + 1), if r.val + s.val = j then p r * p s else 0 := by
    intro j
    rw [hP2_eq, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    simp only [eq_comm (a := r.val + s.val)]
  have hLHS : star p ⬝ᵥ (hankelMatrix Λ k x *ᵥ p) =
      ∑ r : Fin (k + 1), ∑ s : Fin (k + 1), p r * (hankelMatrix Λ k x r s * p s) := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
  rw [hLHS]
  have hRHS : ∑ j : Fin (n + 1), (evalPolyOfVec p ^ 2).coeff j.val * ((Nat.factorial j.val : ℝ) *
        (iteratedDeriv (n - j.val) (fundamentalFun Λ) x).re) =
      ∑ r : Fin (k + 1), ∑ s : Fin (k + 1), ∑ j : Fin (n + 1),
        if r.val + s.val = j.val then
          p r * ((Nat.factorial j.val : ℝ) *
            (iteratedDeriv (n - j.val) (fundamentalFun Λ) x).re * p s)
        else 0 := by
    have h1 : ∑ j : Fin (n + 1), (evalPolyOfVec p ^ 2).coeff j.val * ((Nat.factorial j.val : ℝ) *
          (iteratedDeriv (n - j.val) (fundamentalFun Λ) x).re) =
        ∑ j : Fin (n + 1), ∑ r : Fin (k + 1), ∑ s : Fin (k + 1),
          if r.val + s.val = j.val then
            p r * ((Nat.factorial j.val : ℝ) *
              (iteratedDeriv (n - j.val) (fundamentalFun Λ) x).re * p s)
          else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcoeff j.val, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
  rw [hRHS]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hrs : r.val + s.val < n + 1 := by omega
  rw [Finset.sum_eq_single ⟨r.val + s.val, hrs⟩]
  · simp [hankelMatrix_apply]
  · intro j _ hj
    have hne : r.val + s.val ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
    simp [hne]
  · simp

/-- Hankel matrix positive semidefiniteness (`ThmMain2`, repaired on $[0, B]$): if
$\Phi_{\Lambda_n}$ is real-valued and $\Phi_{\Lambda_n}^{(n+1)}(x) \ge 0$ on $[0, B]$, then for
every $k \le n / 2$ and every $x \in [0, B]$, `hankelMatrix Λ k x` is positive semidefinite. -/
theorem hankelMatrix_posSemidef {n k : ℕ} (Λ : Fin (n + 1) → ℂ) (hk : 2 * k ≤ n) {B : ℝ}
    (hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0)
    (hderiv : ∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re)
    {x : ℝ} (hx : x ∈ Set.Icc 0 B) :
    (hankelMatrix Λ k x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hankelMatrix_isHermitian Λ k x) fun p ↦ ?_
  rw [hankel_quadratic_eq_poly_sum Λ hk x p]
  have hineq := polynomial_ineq_of_nonneg Λ hreal hderiv (evalPolyOfVec_sq_natDegree_le hk p)
    (fun t _ ↦ by rw [Polynomial.eval_pow]; exact sq_nonneg _) hx
  have hsq : 0 ≤ (evalPolyOfVec p ^ 2).eval x := by rw [Polynomial.eval_pow]; exact sq_nonneg _
  exact hsq.trans hineq

/-- Hankel matrix positive definiteness (`ThmMain2`, repaired on $(0, B]$): under the assumptions
of `hankelMatrix_posSemidef`, if $\Lambda_n \ne 0$, then `hankelMatrix Λ k x` is positive
definite for every $x \in (0, B]$. -/
theorem hankelMatrix_posDef {n k : ℕ} {Λ : Fin (n + 1) → ℂ} (hΛ : Λ ≠ 0) (hk : 2 * k ≤ n)
    {B : ℝ} (hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0)
    (hderiv : ∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 B) :
    (hankelMatrix Λ k x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hankelMatrix_isHermitian Λ k x) fun p hp ↦ ?_
  rw [hankel_quadratic_eq_poly_sum Λ hk x p]
  have hineq := polynomial_strict_ineq_of_nonneg hΛ hreal hderiv
    (evalPolyOfVec_sq_ne_zero hp) (evalPolyOfVec_sq_natDegree_le hk p)
    (fun t _ ↦ by rw [Polynomial.eval_pow]; exact sq_nonneg _) hx
  have hsq : 0 ≤ (evalPolyOfVec p ^ 2).eval x := by rw [Polynomial.eval_pow]; exact sq_nonneg _
  exact lt_of_le_of_lt hsq hineq

private theorem hankelMatrix_not_posDef_of_zero_or_origin {n k : ℕ} (Λ : Fin (n + 1) → ℂ)
    (hk : 2 * k ≤ n) (hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0) {x : ℝ}
    (hkpos : 1 ≤ k) (hdeg : Λ = 0 ∨ x = 0) :
    ¬ (hankelMatrix Λ k x).PosDef := by
  intro hpd
  let i0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
  let i1 : Fin (k + 1) := ⟨1, Nat.succ_lt_succ hkpos⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by have hv := congrArg Fin.val h; simp [i0, i1] at hv
  let p : Fin (k + 1) → ℝ := fun r ↦ if r = i0 then -x else if r = i1 then 1 else 0
  have hp : p ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 i1
    simp [p, hi01.symm] at h1
  have heval0 : (evalPolyOfVec p).eval x = 0 := by
    have hsum : (evalPolyOfVec p).eval x = ∑ r : Fin (k + 1), p r * x ^ r.val := by
      change Polynomial.evalRingHom x (evalPolyOfVec p) = _
      simp only [evalPolyOfVec, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change (Polynomial.C (p r) * Polynomial.X ^ r.val).eval x = _
      simp
    rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ r ∈ (Finset.univ.erase i0).erase i1, p r * x ^ r.val = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr1 : r ≠ i1 := (Finset.mem_erase.mp hr).1
      have hr0 : r ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [p, hr0, hr1]
    rw [hrest, add_zero]
    simp [p, i0, i1]
  have hquad0 : star p ⬝ᵥ (hankelMatrix Λ k x *ᵥ p) = 0 := by
    rw [hankel_quadratic_eq_poly_sum Λ hk x p,
      convolutionIdentity_re Λ hreal (evalPolyOfVec_sq_natDegree_le hk p) x,
      Polynomial.eval_pow, heval0, zero_pow two_ne_zero, zero_add]
    rcases hdeg with rfl | rfl
    · have h0 : ∀ y : ℝ, iteratedDeriv (n + 1) (fundamentalFun (0 : Fin (n + 1) → ℂ)) y = 0 :=
        (iteratedDeriv_succ_fundamentalFun_eq_zero_iff 0).mpr rfl
      simp [h0]
    · simp
  linarith [hpd.dotProduct_mulVec_pos hp, hquad0]

/-- Sharp necessary and sufficient characterization of positive definiteness in `ThmMain2` on
$[0, B]$: under the hypotheses of `hankelMatrix_posSemidef`, `hankelMatrix Λ k x` is positive
definite iff $k = 0$ or ($\Lambda_n \ne 0$ and $x \ne 0$). -/
theorem hankelMatrix_posDef_iff {n k : ℕ} (Λ : Fin (n + 1) → ℂ) (hk : 2 * k ≤ n) {B : ℝ}
    (hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0)
    (hderiv : ∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re)
    {x : ℝ} (hx : x ∈ Set.Icc 0 B) :
    (hankelMatrix Λ k x).PosDef ↔ k = 0 ∨ (Λ ≠ 0 ∧ x ≠ 0) := by
  constructor
  · intro hpd
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact Or.inl rfl
    · refine Or.inr ⟨?_, ?_⟩
      · intro hΛ0
        exact hankelMatrix_not_posDef_of_zero_or_origin Λ hk hreal hkpos (Or.inl hΛ0) hpd
      · intro hx0
        exact hankelMatrix_not_posDef_of_zero_or_origin Λ hk hreal hkpos (Or.inr hx0) hpd
  · rintro (rfl | ⟨hΛ, hx0⟩)
    · refine Matrix.PosDef.of_dotProduct_mulVec_pos (hankelMatrix_isHermitian Λ 0 x) fun p hp ↦ ?_
      rw [hankel_quadratic_eq_poly_sum Λ hk x p]
      have hineq := polynomial_ineq_of_nonneg Λ hreal hderiv
        (evalPolyOfVec_sq_natDegree_le hk p)
        (fun t _ ↦ by rw [Polynomial.eval_pow]; exact sq_nonneg _) hx
      have hp0 : p 0 ≠ 0 := fun h0 ↦ hp (funext fun r ↦ by fin_cases r; exact h0)
      have hev : (evalPolyOfVec p ^ 2).eval x = (p 0) ^ 2 := by
        simp [evalPolyOfVec, Polynomial.eval_pow]
      have hpos : 0 < (evalPolyOfVec p ^ 2).eval x := by rw [hev]; exact sq_pos_of_ne_zero hp0
      exact lt_of_lt_of_le hpos hineq
    · exact hankelMatrix_posDef hΛ hk hreal hderiv ⟨lt_of_le_of_ne hx.1 hx0.symm, hx.2⟩

end MainInequalities

/-! ### `Example0` ($\Lambda_1 = (-1, -2)$) -/

section Example0

/-- Explicit exponent vector $\Lambda_1 = (-1, -2)$ of `Example0`. -/
@[expose] noncomputable def example0Λ : Fin 2 → ℂ := ![(-1 : ℂ), -2]

private theorem hasDerivAt_cexp_mul (μ : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (μ * (u : ℂ))) (μ * Complex.exp (μ * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun u : ℝ ↦ μ * (u : ℂ)) μ t := by
    simpa using (hasDerivAt_ofReal t).const_mul μ
  simpa [mul_comm] using hlin.cexp

/-- Closed-form formula $\Phi_{(-1, -2)}(x) = e^{-x} - e^{-2x}$ (`Example0`). -/
theorem example0_fundamentalFun (x : ℝ) :
    fundamentalFun example0Λ x = Complex.exp (-(x : ℂ)) - Complex.exp (-2 * (x : ℂ)) := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-1 * (t : ℂ)) - Complex.exp (-2 * (t : ℂ))
  have hce : ∀ μ : ℂ, ContDiff ℝ ⊤ (fun t : ℝ ↦ Complex.exp (μ * (t : ℂ))) := fun μ ↦
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hgc : ContDiff ℝ ⊤ g := (hce (-1)).sub (hce (-2))
  have hd1 := hasDerivAt_cexp_mul (-1)
  have hd2 := hasDerivAt_cexp_mul (-2)
  have hg_der : ∀ t : ℝ, deriv g t =
      -1 * Complex.exp (-1 * (t : ℂ)) - (-2 * Complex.exp (-2 * (t : ℂ))) := fun t ↦ by
    have h := (hd1 t).sub (hd2 t)
    exact h.deriv
  have hstep1 : expDiffStep (-2) g = fun t : ℝ ↦ Complex.exp (-1 * (t : ℂ)) := by
    ext t
    rw [expDiffStep_def, hg_der t]
    simp only [g]
    ring
  have hstep2 : expDiffStep (-1) (fun t : ℝ ↦ Complex.exp (-1 * (t : ℂ))) = 0 := by
    ext t
    rw [expDiffStep_def, (hd1 t).deriv, Pi.zero_apply]
    ring
  have hLop : expDiffOp example0Λ g = 0 := by
    rw [expDiffOp_succ]
    have hinit : Fin.init example0Λ = ![(-1 : ℂ)] := by
      ext i; fin_cases i; rfl
    have hlast : example0Λ (Fin.last 1) = -2 := rfl
    rw [hinit, hlast, hstep1, expDiffOp_succ, expDiffOp_zero]
    exact hstep2
  have hg0 : g 0 = 0 := by simp [g]
  have hdg0 : deriv g 0 = 1 := by
    rw [hg_der 0]
    norm_num
  have heq : g = fundamentalFun example0Λ := by
    refine fundamentalFun_unique (mem_expPolySpace_iff.mpr ⟨hgc, hLop⟩) ?_ ?_
    · intro j hj
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      simpa using hg0
    · simpa [iteratedDeriv_one] using hdg0
  have hx := (congrFun heq x).symm
  simpa [g, neg_one_mul] using hx

/-- Explicit formula for the real part of $\Phi_{(-1, -2)}$ and its first two derivatives. -/
theorem example0_derivs (x : ℝ) :
    (fundamentalFun example0Λ x).re = Real.exp (-x) - Real.exp (-2 * x) ∧
    (iteratedDeriv 1 (fundamentalFun example0Λ) x).re = -Real.exp (-x) + 2 * Real.exp (-2 * x) ∧
    (iteratedDeriv 2 (fundamentalFun example0Λ) x).re = Real.exp (-x) - 4 * Real.exp (-2 * x) := by
  have hfun : fundamentalFun example0Λ =
      fun t : ℝ ↦ Complex.exp (-1 * (t : ℂ)) - Complex.exp (-2 * (t : ℂ)) := by
    ext t
    simpa [neg_one_mul] using example0_fundamentalFun t
  have h1 : iteratedDeriv 1 (fundamentalFun example0Λ) =
      fun t : ℝ ↦ -Complex.exp (-1 * (t : ℂ)) + 2 * Complex.exp (-2 * (t : ℂ)) := by
    ext t
    rw [iteratedDeriv_one, hfun]
    have hd := (hasDerivAt_cexp_mul (-1) t).fun_sub (hasDerivAt_cexp_mul (-2) t)
    rw [hd.deriv]
    ring
  have h2 : iteratedDeriv 2 (fundamentalFun example0Λ) =
      fun t : ℝ ↦ Complex.exp (-1 * (t : ℂ)) - 4 * Complex.exp (-2 * (t : ℂ)) := by
    ext t
    rw [iteratedDeriv_succ, h1]
    have hd := (hasDerivAt_cexp_mul (-1) t).fun_neg.fun_add
      ((hasDerivAt_cexp_mul (-2) t).const_mul (2 : ℂ))
    rw [hd.deriv]
    ring
  have hexp_re : ∀ r : ℝ, (Complex.exp (r : ℂ)).re = Real.exp r := fun r ↦ by
    rw [← Complex.ofReal_exp, Complex.ofReal_re]
  have hre1 : (Complex.exp (-1 * (x : ℂ))).re = Real.exp (-x) := by
    rw [show -1 * (x : ℂ) = ((-x : ℝ) : ℂ) by push_cast; ring, hexp_re]
  have hre2 : (Complex.exp (-2 * (x : ℂ))).re = Real.exp (-2 * x) := by
    rw [show -2 * (x : ℂ) = ((-2 * x : ℝ) : ℂ) by push_cast; ring, hexp_re]
  refine ⟨?_, ?_, ?_⟩
  · rw [example0_fundamentalFun, Complex.sub_re, show -(x : ℂ) = -1 * (x : ℂ) by ring, hre1, hre2]
  · rw [h1]
    dsimp only
    rw [Complex.add_re, Complex.neg_re, hre1,
      show (2 : ℂ) * Complex.exp (-2 * (x : ℂ)) = ((2 : ℝ) : ℂ) * Complex.exp (-2 * (x : ℂ))
        by rfl,
      Complex.re_ofReal_mul, hre2]
  · rw [h2]
    dsimp only
    rw [Complex.sub_re, hre1,
      show (4 : ℂ) * Complex.exp (-2 * (x : ℂ)) = ((4 : ℝ) : ℂ) * Complex.exp (-2 * (x : ℂ))
        by rfl,
      Complex.re_ofReal_mul, hre2]

/-- The $2 \times 2$ matrix
$\begin{pmatrix} \Phi_{\Lambda_1}''(x) & \Phi_{\Lambda_1}'(x) \\
\Phi_{\Lambda_1}'(x) & 2\Phi_{\Lambda_1}(x) \end{pmatrix}$
displayed in `Example0`. -/
@[expose] noncomputable def example0Matrix (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r s ↦
    (Nat.factorial (r.val + s.val) : ℝ) *
      (iteratedDeriv (2 - (r.val + s.val)) (fundamentalFun example0Λ) x).re

/-- Determinant formula for the $2 \times 2$ matrix in `Example0` (`main.tex` lines 520–528). -/
theorem example0_matrix_det_eq (x : ℝ) :
    (example0Matrix x).det =
      Real.exp (-2 * x) * (4 * Real.exp (-2 * x) - 6 * Real.exp (-x) + 1) := by
  obtain ⟨h0, h1, h2⟩ := example0_derivs x
  rw [Matrix.det_fin_two]
  simp only [example0Matrix, Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.zero_add,
    Nat.add_zero, Nat.reduceAdd, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat, one_mul, Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl,
    iteratedDeriv_zero]
  rw [h0, h1, h2]
  have hsq : Real.exp (-x) * Real.exp (-x) = Real.exp (-2 * x) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (-2 * x) * Real.exp (-2 * x) =
      Real.exp (-2 * x) * (Real.exp (-x) * Real.exp (-x)) := by
    rw [hsq]
  have h3 : Real.exp (-x) * Real.exp (-2 * x) = Real.exp (-2 * x) * Real.exp (-x) := mul_comm _ _
  linarith

private theorem example0_matrix_det_factored (x : ℝ) :
    (example0Matrix x).det =
      Real.exp (-2 * x) *
        (4 * (Real.exp (-x) - (3 - Real.sqrt 5) / 4) *
          (Real.exp (-x) - (3 + Real.sqrt 5) / 4)) ∧
      (Real.sqrt 5 + 3)⁻¹ = (3 - Real.sqrt 5) / 4 ∧
      2 < Real.sqrt 5 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos_r : 0 < Real.sqrt 5 + 3 := by positivity
  have hexp2 : Real.exp (-2 * x) = Real.exp (-x) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  refine ⟨?_, ?_, by nlinarith [hsq5, Real.sqrt_nonneg 5]⟩
  · rw [example0_matrix_det_eq]
    congr 1
    rw [hexp2]
    linarith [hsq5]
  · field_simp [hpos_r.ne']
    nlinarith [hsq5]

/-- Strict negativity of $\det H_{1,1}(x)$ on $[0, \ln(\sqrt{5} + 3))$ in `Example0`
(`main.tex` line 530). -/
theorem example0_matrix_det_neg {x : ℝ} (hx0 : 0 ≤ x)
    (hxlt : x < Real.log (Real.sqrt 5 + 3)) :
    (example0Matrix x).det < 0 := by
  obtain ⟨hdet, hinv, hs5⟩ := example0_matrix_det_factored x
  have hpos_r : 0 < Real.sqrt 5 + 3 := by positivity
  have hu_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hu_gt : (3 - Real.sqrt 5) / 4 < Real.exp (-x) := by
    rw [← hinv, Real.exp_neg]
    exact (inv_lt_inv₀ hpos_r (Real.exp_pos x)).mpr ((Real.lt_log_iff_exp_lt hpos_r).mp hxlt)
  have hq_neg : 4 * (Real.exp (-x) - (3 - Real.sqrt 5) / 4) *
      (Real.exp (-x) - (3 + Real.sqrt 5) / 4) < 0 := by
    have h1_pos : 0 < Real.exp (-x) - (3 - Real.sqrt 5) / 4 := by linarith
    have h2_neg : Real.exp (-x) - (3 + Real.sqrt 5) / 4 < 0 := by linarith
    nlinarith
  rw [hdet]
  exact mul_neg_of_pos_of_neg (Real.exp_pos (-2 * x)) hq_neg

/-- Vanishing of $\det H_{1,1}(x)$ at $x = \ln(\sqrt{5} + 3)$ in `Example0`
(`main.tex` line 531). -/
theorem example0_matrix_det_zero :
    (example0Matrix (Real.log (Real.sqrt 5 + 3))).det = 0 := by
  obtain ⟨hdet, hinv, _⟩ := example0_matrix_det_factored (Real.log (Real.sqrt 5 + 3))
  have hpos_r : 0 < Real.sqrt 5 + 3 := by positivity
  have hexp : Real.exp (-Real.log (Real.sqrt 5 + 3)) = (3 - Real.sqrt 5) / 4 := by
    rw [Real.exp_neg, Real.exp_log hpos_r, hinv]
  rw [hdet, hexp]
  simp

/-- Strict positivity of $\det H_{1,1}(x)$ for $x > \ln(\sqrt{5} + 3)$ in `Example0`
(`main.tex` line 531). -/
theorem example0_matrix_det_pos {x : ℝ} (hxgt : Real.log (Real.sqrt 5 + 3) < x) :
    0 < (example0Matrix x).det := by
  obtain ⟨hdet, hinv, hs5⟩ := example0_matrix_det_factored x
  have hpos_r : 0 < Real.sqrt 5 + 3 := by positivity
  have hu_lt : Real.exp (-x) < (3 - Real.sqrt 5) / 4 := by
    rw [← hinv, Real.exp_neg]
    exact (inv_lt_inv₀ (Real.exp_pos x) hpos_r).mpr ((Real.log_lt_iff_lt_exp hpos_r).mp hxgt)
  have hq_pos : 0 < 4 * (Real.exp (-x) - (3 - Real.sqrt 5) / 4) *
      (Real.exp (-x) - (3 + Real.sqrt 5) / 4) := by
    have h1_neg : Real.exp (-x) - (3 - Real.sqrt 5) / 4 < 0 := by linarith
    have h2_neg : Real.exp (-x) - (3 + Real.sqrt 5) / 4 < 0 := by linarith
    nlinarith
  rw [hdet]
  exact mul_pos (Real.exp_pos (-2 * x)) hq_pos

/-- Failure of positivity of the $1 \times 1$ Hankel matrix `hankelMatrix example0Λ 0 x`
for $x > \ln 2$ (`main.tex` lines 511–514). -/
theorem example0_hankel_zero_neg {x : ℝ} (hx : Real.log 2 < x) :
    hankelMatrix example0Λ 0 x 0 0 < 0 := by
  have h1 := (example0_derivs x).2.1
  simp only [hankelMatrix_apply, Fin.val_zero, add_zero, Nat.factorial_zero, Nat.cast_one,
    one_mul, Nat.sub_zero]
  rw [h1]
  have hexp : 2 < Real.exp x := (Real.log_lt_iff_lt_exp (by norm_num)).mp hx
  have hexp_inv : Real.exp (-x) < 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (Real.exp_pos x) (by norm_num)).mpr hexp
  have hmul : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hmul]
  nlinarith [Real.exp_pos (-x)]

/-- Explicit second-derivative formula $\Phi_{\Lambda_1}''(x) = e^{-x} - 4e^{-2x}$ in `Example0`
(`main.tex` lines 532–533). -/
theorem example0_secondDeriv_eq (x : ℝ) :
    (iteratedDeriv 2 (fundamentalFun example0Λ) x).re = Real.exp (-x) - 4 * Real.exp (-2 * x) :=
  (example0_derivs x).2.2

/-- Strict negativity of $\Phi_{\Lambda_1}''(x)$ for $x < 2\ln 2$ in `Example0`
(`main.tex` lines 533–534). -/
theorem example0_secondDeriv_neg {x : ℝ} (hx : x < 2 * Real.log 2) :
    (iteratedDeriv 2 (fundamentalFun example0Λ) x).re < 0 := by
  rw [example0_secondDeriv_eq]
  have hfac : Real.exp (-x) - 4 * Real.exp (-2 * x) = Real.exp (-2 * x) * (Real.exp x - 4) := by
    have hmul : Real.exp (-2 * x) * Real.exp x = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have h4 : Real.exp (2 * Real.log 2) = 4 := by
    rw [show (2 : ℝ) * Real.log 2 = Real.log 2 + Real.log 2 by ring, Real.exp_add,
      Real.exp_log (by norm_num)]
    norm_num
  rw [hfac]
  exact mul_neg_of_pos_of_neg (Real.exp_pos (-2 * x))
    (sub_neg.mpr (h4 ▸ Real.exp_lt_exp.mpr hx))

/-- Vanishing of $\Phi_{\Lambda_1}''(x)$ at $x = 2\ln 2$ in `Example0` (`main.tex` line 534). -/
theorem example0_secondDeriv_zero :
    (iteratedDeriv 2 (fundamentalFun example0Λ) (2 * Real.log 2)).re = 0 := by
  rw [example0_secondDeriv_eq]
  have h1 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
    rw [show -(2 * Real.log 2) = -(Real.log 2 + Real.log 2) by ring, Real.exp_neg, Real.exp_add,
      Real.exp_log (by norm_num)]
    norm_num
  have h2 : Real.exp (-2 * (2 * Real.log 2)) = 1 / 16 := by
    rw [show -2 * (2 * Real.log 2) = (-(2 * Real.log 2)) + (-(2 * Real.log 2)) by ring,
      Real.exp_add, h1]
    norm_num
  rw [h1, h2]
  norm_num

/-- Strict positivity of $\Phi_{\Lambda_1}''(x)$ for $x > 2\ln 2$ in `Example0`
(`main.tex` line 534). -/
theorem example0_secondDeriv_pos {x : ℝ} (hx : 2 * Real.log 2 < x) :
    0 < (iteratedDeriv 2 (fundamentalFun example0Λ) x).re := by
  rw [example0_secondDeriv_eq]
  have hfac : Real.exp (-x) - 4 * Real.exp (-2 * x) = Real.exp (-2 * x) * (Real.exp x - 4) := by
    have hmul : Real.exp (-2 * x) * Real.exp x = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have h4 : Real.exp (2 * Real.log 2) = 4 := by
    rw [show (2 : ℝ) * Real.log 2 = Real.log 2 + Real.log 2 by ring, Real.exp_add,
      Real.exp_log (by norm_num)]
    norm_num
  rw [hfac]
  exact mul_pos (Real.exp_pos (-2 * x)) (sub_pos.mpr (h4 ▸ Real.exp_lt_exp.mpr hx))

/-- Numerical approximation $|\ln(\sqrt{5} + 3) - 1.6556| < 10^{-4}$ in `Example0`
(`main.tex` lines 531–532). -/
theorem example0_log_sqrt5_add_3_approx :
    |Real.log (Real.sqrt 5 + 3) - 1.6556| < 1 / 10000 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs_lo : (2.236067 : ℝ) < Real.sqrt 5 := by
    nlinarith [hsq5, Real.sqrt_nonneg 5]
  have hs_hi : Real.sqrt 5 < (2.236068 : ℝ) := by
    nlinarith [hsq5, Real.sqrt_nonneg 5]
  let u : ℝ := (2 - Real.sqrt 5) / 5
  have hu_neg : u < 0 := by dsimp only [u]; linarith
  have hu_abs : |u| = -u := abs_of_neg hu_neg
  have hu_lt1 : |u| < 1 := by rw [hu_abs]; dsimp only [u]; linarith
  have h1mu_pos : 0 < 1 - u := by dsimp only [u]; linarith
  have hlog_split : Real.log (Real.sqrt 5 + 3) = Real.log 5 + Real.log (1 - u) := by
    have heq : Real.sqrt 5 + 3 = 5 * (1 - u) := by dsimp only [u]; ring
    rw [heq, Real.log_mul (by norm_num) h1mu_pos.ne']
  have hser := Real.abs_log_sub_add_sum_range_le hu_lt1 3
  have hsum3 : (∑ i ∈ Finset.range 3, u ^ (i + 1) / ((i : ℝ) + 1)) =
      u + u ^ 2 / 2 + u ^ 3 / 3 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
  rw [hsum3] at hser
  have herr : |u| ^ 4 / (1 - |u|) < (0.000006 : ℝ) := by
    have habs_hi : |u| < (0.048 : ℝ) := by rw [hu_abs]; dsimp only [u]; linarith
    have habs_nn : 0 ≤ |u| := abs_nonneg u
    have hpow4 : |u| ^ 4 < (0.048 : ℝ) ^ 4 := pow_lt_pow_left₀ habs_hi habs_nn (by norm_num)
    have hden : (0.952 : ℝ) < 1 - |u| := by linarith
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hser' : |(u + u ^ 2 / 2 + u ^ 3 / 3) + Real.log (1 - u)| < 0.000006 :=
    lt_of_le_of_lt hser herr
  have hu2 : u ^ 2 = (9 - 4 * Real.sqrt 5) / 25 := by dsimp only [u]; nlinarith [hsq5]
  have hu3 : u ^ 3 = (38 - 17 * Real.sqrt 5) / 125 := by
    calc u ^ 3 = u * u ^ 2 := by ring
      _ = ((2 - Real.sqrt 5) / 5) * ((9 - 4 * Real.sqrt 5) / 25) := by rw [hu2]
      _ = (38 - 17 * Real.sqrt 5) / 125 := by nlinarith [hsq5]
  have hl5_lo := Real.log_five_gt_d9
  have hl5_hi := Real.log_five_lt_d9
  rw [hlog_split, abs_lt]
  obtain ⟨h1, h2⟩ := abs_lt.mp hser'
  have hudef : u = (2 - Real.sqrt 5) / 5 := rfl
  constructor <;> linarith

/-- Numerical approximation $|2\ln 2 - 1.3863| < 10^{-4}$ in `Example0`
(`main.tex` lines 534–535). -/
theorem example0_two_log_two_approx :
    |2 * Real.log 2 - 1.3863| < 1 / 10000 := by
  rw [abs_lt]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

end Example0

/-! ### Two-sided extension `ThmMain12plus` on $[A, B]$ -/

section TwoSided

/-- Two-sided polynomial comparison inequality (`ThmMain12plus` part 1, on $[A, B]$): if
$A < 0 < B$, $\Phi_{\Lambda_n}$ is real-valued, $\Phi_{\Lambda_n}^{(n+1)} \le 0$ on $[A, 0]$,
and $\Phi_{\Lambda_n}^{(n+1)} \ge 0$ on $[0, B]$, then for any $R \in \mathbb{R}[X]$ of degree
$\le n$ with $R \ge 0$ on $[A, B]$,
$R(x) \le \sum_{k=0}^n a_k k!\, \Phi_{\Lambda_n}^{(n-k)}(x)$ for all $x \in [A, B]$. -/
theorem polynomial_ineq_twoSided {n : ℕ} (Λ : Fin (n + 1) → ℂ) {A B : ℝ}
    (hA : A < 0) (hB : 0 < B)
    (hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0)
    (hderiv_neg : ∀ t ∈ Set.Icc A 0, (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re ≤ 0)
    (hderiv_pos : ∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re)
    {R : Polynomial ℝ} (hRdeg : R.natDegree ≤ n)
    (hRnonneg : ∀ t ∈ Set.Icc A B, 0 ≤ R.eval t)
    {x : ℝ} (hx : x ∈ Set.Icc A B) :
    R.eval x ≤ ∑ k : Fin (n + 1),
      R.coeff k.val * ((Nat.factorial k.val : ℝ) *
        (iteratedDeriv (n - k.val) (fundamentalFun Λ) x).re) := by
  by_cases hx0 : 0 ≤ x
  · exact polynomial_ineq_of_nonneg Λ hreal hderiv_pos hRdeg
      (fun t ht ↦ hRnonneg t ⟨hA.le.trans ht.1, ht.2⟩) ⟨hx0, hx.2⟩
  · have hxn : x < 0 := lt_of_not_ge hx0
    rw [convolutionIdentity_re Λ hreal hRdeg x]
    have hint_eq : ∫ t in (0 : ℝ)..x,
          R.eval t * (iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t)).re =
        ∫ t in x..(0 : ℝ),
          -(R.eval t * (iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t)).re) := by
      rw [intervalIntegral.integral_symm x 0, intervalIntegral.integral_neg]
    have hint : 0 ≤ ∫ t in x..(0 : ℝ),
        -(R.eval t * (iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t)).re) := by
      refine intervalIntegral.integral_nonneg hxn.le fun t ht ↦ ?_
      have htAB : t ∈ Set.Icc A B := ⟨hx.1.trans ht.1, ht.2.trans hB.le⟩
      have hxtA : x - t ∈ Set.Icc A 0 := ⟨by linarith [hx.1, ht.2], by linarith [ht.1]⟩
      have hmul : R.eval t * (iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t)).re ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hRnonneg t htAB) (hderiv_neg (x - t) hxtA)
      linarith
    rw [hint_eq]
    linarith

/-- Strict two-sided polynomial comparison inequality (`ThmMain12plus` part 1 on
$[A, 0) \cup (0, B]$): under the hypotheses of `polynomial_ineq_twoSided`, if $R \ne 0$,
$\Lambda_n \ne 0$, and $x \ne 0$, the strict inequality holds. -/
theorem polynomial_strict_ineq_twoSided {n : ℕ} {Λ : Fin (n + 1) → ℂ} (hΛ : Λ ≠ 0) {A B : ℝ}
    (hA : A < 0) (hB : 0 < B)
    (hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0)
    (hderiv_neg : ∀ t ∈ Set.Icc A 0, (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re ≤ 0)
    (hderiv_pos : ∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re)
    {R : Polynomial ℝ} (hRne : R ≠ 0) (hRdeg : R.natDegree ≤ n)
    (hRnonneg : ∀ t ∈ Set.Icc A B, 0 ≤ R.eval t)
    {x : ℝ} (hx : x ∈ Set.Icc A B) (hx0 : x ≠ 0) :
    R.eval x < ∑ k : Fin (n + 1),
      R.coeff k.val * ((Nat.factorial k.val : ℝ) *
        (iteratedDeriv (n - k.val) (fundamentalFun Λ) x).re) := by
  rcases lt_trichotomy x 0 with hxn | rfl | hxp
  · rw [convolutionIdentity_re Λ hreal hRdeg x]
    have hint_eq : ∫ t in (0 : ℝ)..x,
          R.eval t * (iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t)).re =
        ∫ t in x..(0 : ℝ),
          -(R.eval t * (iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t)).re) := by
      rw [intervalIntegral.integral_symm x 0, intervalIntegral.integral_neg]
    have hcont : ContinuousOn
        (fun t : ℝ ↦ -(R.eval t * (iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t)).re))
        (Set.Icc x 0) :=
      (R.continuous.mul (Complex.continuous_re.comp
        ((contDiff_iteratedDeriv (contDiff_fundamentalFun Λ) (n + 1)).continuous.comp
          (continuous_const.sub continuous_id)))).neg.continuousOn
    have hnonneg_Icc : ∀ t ∈ Set.Icc x 0,
        0 ≤ -(R.eval t * (iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t)).re) := fun t ht ↦ by
      have htAB : t ∈ Set.Icc A B := ⟨hx.1.trans ht.1, ht.2.trans hB.le⟩
      have hxtA : x - t ∈ Set.Icc A 0 := ⟨by linarith [hx.1, ht.2], by linarith [ht.1]⟩
      have hmul : R.eval t * (iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t)).re ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hRnonneg t htAB) (hderiv_neg (x - t) hxtA)
      linarith
    have hpos_ex : ∃ c ∈ Set.Icc x 0,
        0 < -(R.eval c * (iteratedDeriv (n + 1) (fundamentalFun Λ) (x - c)).re) := by
      obtain ⟨c, hc, hne⟩ := exists_ne_zero_on_Icc hΛ hreal hRne hxn (x₀ := x)
      exact ⟨c, hc, lt_of_le_of_ne (hnonneg_Icc c hc) (neg_ne_zero.mpr hne).symm⟩
    have hpos : 0 < ∫ t in x..(0 : ℝ),
        -(R.eval t * (iteratedDeriv (n + 1) (fundamentalFun Λ) (x - t)).re) :=
      intervalIntegral.integral_pos hxn hcont (fun t ht ↦ hnonneg_Icc t ⟨ht.1.le, ht.2⟩) hpos_ex
    rw [hint_eq]
    linarith
  · exact (hx0 rfl).elim
  · exact polynomial_strict_ineq_of_nonneg hΛ hreal hderiv_pos hRne hRdeg
      (fun t ht ↦ hRnonneg t ⟨hA.le.trans ht.1, ht.2⟩) ⟨hxp, hx.2⟩

/-- Two-sided Hankel matrix positive semidefiniteness (`ThmMain12plus` part 2, repaired on
$[A, B]$): under the assumptions of `polynomial_ineq_twoSided`, `hankelMatrix Λ k x` is
positive semidefinite for every $k \le n / 2$ and every $x \in [A, B]$. -/
theorem hankelMatrix_posSemidef_twoSided {n k : ℕ} (Λ : Fin (n + 1) → ℂ) (hk : 2 * k ≤ n)
    {A B : ℝ} (hA : A < 0) (hB : 0 < B)
    (hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0)
    (hderiv_neg : ∀ t ∈ Set.Icc A 0, (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re ≤ 0)
    (hderiv_pos : ∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re)
    {x : ℝ} (hx : x ∈ Set.Icc A B) :
    (hankelMatrix Λ k x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hankelMatrix_isHermitian Λ k x) fun p ↦ ?_
  rw [hankel_quadratic_eq_poly_sum Λ hk x p]
  have hineq := polynomial_ineq_twoSided Λ hA hB hreal hderiv_neg hderiv_pos
    (evalPolyOfVec_sq_natDegree_le hk p)
    (fun t _ ↦ by rw [Polynomial.eval_pow]; exact sq_nonneg _) hx
  have hsq : 0 ≤ (evalPolyOfVec p ^ 2).eval x := by rw [Polynomial.eval_pow]; exact sq_nonneg _
  exact hsq.trans hineq

/-- Two-sided Hankel matrix positive definiteness (`ThmMain12plus` part 2, repaired on
$[A, 0) \cup (0, B]$): under the assumptions of `hankelMatrix_posSemidef_twoSided`, if
$\Lambda_n \ne 0$, then `hankelMatrix Λ k x` is positive definite for every $x \in [A, B]$ with
$x \ne 0$. -/
theorem hankelMatrix_posDef_twoSided {n k : ℕ} {Λ : Fin (n + 1) → ℂ} (hΛ : Λ ≠ 0)
    (hk : 2 * k ≤ n) {A B : ℝ} (hA : A < 0) (hB : 0 < B)
    (hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0)
    (hderiv_neg : ∀ t ∈ Set.Icc A 0, (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re ≤ 0)
    (hderiv_pos : ∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re)
    {x : ℝ} (hx : x ∈ Set.Icc A B) (hx0 : x ≠ 0) :
    (hankelMatrix Λ k x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hankelMatrix_isHermitian Λ k x) fun p hp ↦ ?_
  rw [hankel_quadratic_eq_poly_sum Λ hk x p]
  have hineq := polynomial_strict_ineq_twoSided hΛ hA hB hreal hderiv_neg hderiv_pos
    (evalPolyOfVec_sq_ne_zero hp) (evalPolyOfVec_sq_natDegree_le hk p)
    (fun t _ ↦ by rw [Polynomial.eval_pow]; exact sq_nonneg _) hx hx0
  have hsq : 0 ≤ (evalPolyOfVec p ^ 2).eval x := by rw [Polynomial.eval_pow]; exact sq_nonneg _
  exact lt_of_le_of_lt hsq hineq

/-- Sharp necessary and sufficient characterization of positive definiteness in `ThmMain12plus`
on $[A, B]$: under the hypotheses of `hankelMatrix_posSemidef_twoSided`, `hankelMatrix Λ k x` is
positive definite iff $k = 0$ or ($\Lambda_n \ne 0$ and $x \ne 0$). -/
theorem hankelMatrix_posDef_twoSided_iff {n k : ℕ} (Λ : Fin (n + 1) → ℂ) (hk : 2 * k ≤ n)
    {A B : ℝ} (hA : A < 0) (hB : 0 < B)
    (hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0)
    (hderiv_neg : ∀ t ∈ Set.Icc A 0, (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re ≤ 0)
    (hderiv_pos : ∀ t ∈ Set.Icc 0 B, 0 ≤ (iteratedDeriv (n + 1) (fundamentalFun Λ) t).re)
    {x : ℝ} (hx : x ∈ Set.Icc A B) :
    (hankelMatrix Λ k x).PosDef ↔ k = 0 ∨ (Λ ≠ 0 ∧ x ≠ 0) := by
  constructor
  · intro hpd
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact Or.inl rfl
    · refine Or.inr ⟨?_, ?_⟩
      · intro hΛ0
        exact hankelMatrix_not_posDef_of_zero_or_origin Λ hk hreal hkpos (Or.inl hΛ0) hpd
      · intro hx0
        exact hankelMatrix_not_posDef_of_zero_or_origin Λ hk hreal hkpos (Or.inr hx0) hpd
  · rintro (rfl | ⟨hΛ, hx0⟩)
    · refine Matrix.PosDef.of_dotProduct_mulVec_pos (hankelMatrix_isHermitian Λ 0 x) fun p hp ↦ ?_
      rw [hankel_quadratic_eq_poly_sum Λ hk x p]
      have hineq := polynomial_ineq_twoSided Λ hA hB hreal hderiv_neg hderiv_pos
        (evalPolyOfVec_sq_natDegree_le hk p)
        (fun t _ ↦ by rw [Polynomial.eval_pow]; exact sq_nonneg _) hx
      have hp0 : p 0 ≠ 0 := fun h0 ↦ hp (funext fun r ↦ by fin_cases r; exact h0)
      have hev : (evalPolyOfVec p ^ 2).eval x = (p 0) ^ 2 := by
        simp [evalPolyOfVec, Polynomial.eval_pow]
      have hpos : 0 < (evalPolyOfVec p ^ 2).eval x := by rw [hev]; exact sq_pos_of_ne_zero hp0
      exact lt_of_lt_of_le hpos hineq
    · exact hankelMatrix_posDef_twoSided hΛ hk hA hB hreal hderiv_neg hderiv_pos hx hx0

end TwoSided

end Papers.arxiv_2409_18136
