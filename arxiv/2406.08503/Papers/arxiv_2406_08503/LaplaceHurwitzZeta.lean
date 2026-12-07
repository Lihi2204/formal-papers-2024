module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ezgi Polat, Yilmaz Simsek, "Formulas of
   special polynomials involving Bernoulli polynomials derived from matrix equations and Laplace
   transform", arXiv:2406.08503 (v1), https://arxiv.org/abs/2406.08503. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
public import PaperLib.NumberTheory.LSeries.HurwitzEulerMaclaurin
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Laplace Transform Identities and Hurwitz Zeta Series

This module formalizes the Laplace transform and Hurwitz zeta results of Section 6
(`main.tex:802–918`) of Ezgi Polat and Yilmaz Simsek, *Formulas of special polynomials involving
Bernoulli polynomials derived from matrix equations and Laplace transform* (`arXiv:2406.08503v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_08503.laplaceTruncTerm`, `Papers.arxiv_2406_08503.laplaceTruncTerm_eq`,
  `Papers.arxiv_2406_08503.integral_Ioi_pow_mul_exp_neg`,
  `Papers.arxiv_2406_08503.integral_Ioi_ofReal_pow_mul_exp_neg`: finite-interval $[0, T]$ and
  improper $(0, \infty)$ Laplace transforms of monomials $t^n$.
- `Papers.arxiv_2406_08503.errata_theorem5_series_not_summable`,
  `Papers.arxiv_2406_08503.errata_theorem5_partial_sums_not_tendsto`,
  `Papers.arxiv_2406_08503.errata_corollary3_series_not_summable`,
  `Papers.arxiv_2406_08503.errata_corollary3_partial_sums_not_tendsto`,
  `Papers.arxiv_2406_08503.integral_Ioi_mul_exp_div_one_sub_exp_eq_hurwitzZeta`,
  `Papers.arxiv_2406_08503.integral_Ioi_mul_exp_div_one_sub_exp_eq_hurwitzZeta_of_pos`,
  `Papers.arxiv_2406_08503.corollary3_riemannZeta_two`,
  `Papers.arxiv_2406_08503.theorem5_truncated_laplace_hasSum`: divergence of the formal
  infinite series in Theorem 5 (Eq. `(6.9)`) and Corollary 3, exact Hurwitz and Riemann zeta
  Laplace integrals at $s = 2$, and convergent truncated-interval Laplace series on $0 < T < 2\pi$.
- `Papers.arxiv_2406_08503.theorem6Summand`,
  `Papers.arxiv_2406_08503.errata_theorem6_series_not_summable`,
  `Papers.arxiv_2406_08503.errata_theorem6_partial_sums_not_tendsto`,
  `Papers.arxiv_2406_08503.integral_Ioi_mul_exp_neg_eq_inv_sq`,
  `Papers.arxiv_2406_08503.theorem6_truncated_laplace_hasSum`: algebraic decomposition and
  divergence of the series in Theorem 6 (Eq. `(6.10)`), exact Laplace transform of $u e^{-au}$,
  and convergent truncated-interval Laplace series on $0 < T < 2\pi$.
- `Papers.arxiv_2406_08503.iteratedDeriv_bernoulli_aeval_sub`,
  `Papers.arxiv_2406_08503.errata_theorem7_series_not_summable`,
  `Papers.arxiv_2406_08503.errata_theorem7_partial_sums_not_tendsto`,
  `Papers.arxiv_2406_08503.theorem7_integral_Ioi_eq_hurwitzZeta`,
  `Papers.arxiv_2406_08503.theorem7_integral_Ioi_eq_hurwitzZeta_of_pos`,
  `Papers.arxiv_2406_08503.theorem7_truncated_laplace_hasSum`: $k$-th partial derivative of
  $B_n(y - x)$, divergence of the formal series in Theorem 7 (Eq. `(6.11)`), exact Laplace
  integral for $\zeta(k + 2, y)$, and convergent truncated-interval Laplace series on
  $0 < T < 2\pi$.

## Source correspondence

- `main.tex` (Section 6, lines 802–918, `arXiv:2406.08503v1`):
  - Monomial Laplace transform (`main.tex:815–819`): `laplaceTruncTerm`, `laplaceTruncTerm_eq`,
    `integral_Ioi_pow_mul_exp_neg`, `integral_Ioi_ofReal_pow_mul_exp_neg`
  - Theorem 5 / Eq. `(6.9)` (`main.tex:822–828`): `errata_theorem5_series_not_summable`,
    `errata_theorem5_partial_sums_not_tendsto`, `hasSum_one_div_nat_add_sq`,
    `integral_Ioi_mul_exp_div_one_sub_exp_eq_tsum`,
    `integral_Ioi_mul_exp_div_one_sub_exp_eq_hurwitzZeta`,
    `integral_Ioi_mul_exp_div_one_sub_exp_eq_hurwitzZeta_of_pos`,
    `theorem5_truncated_laplace_hasSum`
  - Theorem 6 / Eq. `(6.10)` (`main.tex:845–852`): `theorem6Summand`, `theorem6Summand_eq`,
    `errata_theorem6_series_not_summable`, `errata_theorem6_partial_sums_not_tendsto`,
    `integral_Ioi_mul_exp_neg_eq_inv_sq`, `theorem6_truncated_laplace_hasSum`
  - Corollary 3 (`main.tex:867–872`): `errata_corollary3_series_not_summable`,
    `errata_corollary3_partial_sums_not_tendsto`, `corollary3_riemannZeta_two`
  - Theorem 7 / Eq. `(6.11)` (`main.tex:906–913`): `iteratedDeriv_bernoulli_aeval`,
    `iteratedDeriv_bernoulli_aeval_sub`, `errata_theorem7_series_not_summable`,
    `errata_theorem7_partial_sums_not_tendsto`, `theorem7_integral_Ioi_eq_tsum`,
    `theorem7_integral_Ioi_eq_hurwitzZeta`, `theorem7_integral_Ioi_eq_hurwitzZeta_of_pos`,
    `theorem7_truncated_laplace_hasSum`

## Formalization notes

- **Divergent series in Theorems 5–7 and Corollary 3 (`main.tex:822–913`)**: in `main.tex`,
  integrating the Bernoulli exponential generating function term-by-term over $(0, \infty)$
  exchanges $\sum_{n=0}^\infty$ with $\int_0^\infty$ outside the disk of convergence
  $\|u\| < 2\pi$ and assigns improper Laplace values at purely imaginary parameters $i b$ and
  $1 + i b$. Because $|B_n(z)/n!|$ decays with exact radius $2\pi$, the terms are unbounded in
  norm and the resulting infinite series neither are summable nor converge via partial sums
  (`errata_theorem5_series_not_summable`, `errata_theorem5_partial_sums_not_tendsto`,
  `errata_corollary3_series_not_summable`, `errata_corollary3_partial_sums_not_tendsto`,
  `errata_theorem6_series_not_summable`, `errata_theorem6_partial_sums_not_tendsto`,
  `errata_theorem7_series_not_summable`, `errata_theorem7_partial_sums_not_tendsto`).
  In Corollary 3, the text also omits specializing $a = 1$. In Theorem 7 (`main.tex:900, 909`),
  the factor $\frac{(-1)^{k+1}}{(k+1)!}$ carries an extra minus sign relative to
  $\frac{(-1)^k}{(k+1)!}$ because $e^{-t} - 1 = -(1 - e^{-t})$, and the statement omits $x \ne 0$.
  Valid identities hold both on $(0, \infty)$ for the unexpanded Laplace integrals
  (`integral_Ioi_mul_exp_div_one_sub_exp_eq_tsum`,
  `integral_Ioi_mul_exp_div_one_sub_exp_eq_hurwitzZeta`,
  `integral_Ioi_mul_exp_div_one_sub_exp_eq_hurwitzZeta_of_pos`, `corollary3_riemannZeta_two`,
  `integral_Ioi_mul_exp_neg_eq_inv_sq`, `theorem7_integral_Ioi_eq_tsum`,
  `theorem7_integral_Ioi_eq_hurwitzZeta`, `theorem7_integral_Ioi_eq_hurwitzZeta_of_pos`) and on
  finite intervals $[0, T]$ with $0 < T < 2\pi$ (`theorem5_truncated_laplace_hasSum`,
  `theorem6_truncated_laplace_hasSum`, `theorem7_truncated_laplace_hasSum`).
-/

public section

namespace Papers.arxiv_2406_08503

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators

section MonomialLaplace

/-- Finite-interval Laplace integral $\int_0^T t^n e^{-c t}\,dt$ for $n \in \mathbb{N}$,
$c \in \mathbb{C}$, and $T \in \mathbb{R}$. -/
noncomputable def laplaceTruncTerm (n : ℕ) (c : ℂ) (T : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..T, (t : ℂ) ^ n * Complex.exp (-c * (t : ℂ))

/-- Definitional formula for `laplaceTruncTerm`. -/
theorem laplaceTruncTerm_def (n : ℕ) (c : ℂ) (T : ℝ) :
    laplaceTruncTerm n c T = ∫ t in (0 : ℝ)..T, (t : ℂ) ^ n * Complex.exp (-c * (t : ℂ)) := by
  rfl

/-- At $c = 0$, the finite-interval Laplace integral evaluates to $T^{n+1} / (n + 1)$. -/
theorem laplaceTruncTerm_zero_param (n : ℕ) (T : ℝ) :
    laplaceTruncTerm n 0 T = (T : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) := by
  simp only [laplaceTruncTerm_def, neg_zero, zero_mul, Complex.exp_zero, mul_one]
  have hcast : (fun t : ℝ ↦ (t : ℂ) ^ n) = fun t : ℝ ↦ ((t ^ n : ℝ) : ℂ) := by
    ext t; push_cast; rfl
  rw [hcast, intervalIntegral.integral_ofReal, integral_pow, zero_pow (Nat.succ_ne_zero n),
    sub_zero]
  push_cast; rfl

private noncomputable def laplaceTruncAntideriv (n : ℕ) (c : ℂ) (t : ℝ) : ℂ :=
  -((n.factorial : ℂ) / c ^ (n + 1)) * Complex.exp (-c * (t : ℂ)) *
    ∑ k ∈ Finset.range (n + 1), (c * (t : ℂ)) ^ k / (k.factorial : ℂ)

private lemma laplaceTruncAntideriv_zero (n : ℕ) (c : ℂ) :
    laplaceTruncAntideriv n c 0 = -((n.factorial : ℂ) / c ^ (n + 1)) := by
  simp only [laplaceTruncAntideriv, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [Finset.sum_range_succ']
  simp

private lemma hasDerivAt_laplaceTruncAntideriv (n : ℕ) {c : ℂ} (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (laplaceTruncAntideriv n c) ((t : ℂ) ^ n * Complex.exp (-c * (t : ℂ))) t := by
  let S : ℝ → ℂ := fun u ↦ ∑ k ∈ Finset.range (n + 1), (c * (u : ℂ)) ^ k / (k.factorial : ℂ)
  let S' : ℝ → ℂ := fun u ↦
    ∑ k ∈ Finset.range (n + 1),
      if k = 0 then 0 else c * (c * (u : ℂ)) ^ (k - 1) / ((k - 1).factorial : ℂ)
  have hS : HasDerivAt S (S' t) t := by
    refine HasDerivAt.fun_sum (𝕜 := ℝ) (F := ℂ) fun k _ ↦ ?_
    cases k with
    | zero =>
      have h1 : HasDerivAt (fun _ : ℝ ↦ (1 : ℂ)) 0 t := hasDerivAt_const t (1 : ℂ)
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_deriv
        (by simp)
    | succ m =>
      have hbase : HasDerivAt (fun u : ℝ ↦ c * (u : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have hpow : HasDerivAt (fun u : ℝ ↦ (c * (u : ℂ)) ^ (m + 1))
          (((m + 1 : ℕ) : ℂ) * (c * (t : ℂ)) ^ m * c) t :=
        hbase.pow (m + 1)
      refine (hpow.div_const (((m + 1).factorial : ℂ))).congr_deriv ?_
      have hm1 : (((m + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ,
        Nat.cast_mul]
      field_simp [hm1]
  have hS'_eq : S' t = c * (S t - (c * (t : ℂ)) ^ n / (n.factorial : ℂ)) := by
    have h1 : S' t = c * ∑ k ∈ Finset.range n, (c * (t : ℂ)) ^ k / (k.factorial : ℂ) := by
      dsimp only [S']
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp [mul_div_assoc]
    have h2 : S t = (∑ k ∈ Finset.range n, (c * (t : ℂ)) ^ k / (k.factorial : ℂ)) +
        (c * (t : ℂ)) ^ n / (n.factorial : ℂ) := Finset.sum_range_succ _ n
    rw [h1, h2]; ring
  have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (-c * (u : ℂ)))
      (-c * Complex.exp (-c * (t : ℂ))) t := by
    have hlin : HasDerivAt (fun u : ℝ ↦ -c * (u : ℂ)) (-c) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-c)
    simpa [mul_comm] using hlin.cexp
  have hprod := (hexp.mul hS).const_mul (-((n.factorial : ℂ) / c ^ (n + 1)))
  have hfun : (fun u : ℝ ↦ -((n.factorial : ℂ) / c ^ (n + 1)) *
      ((fun v : ℝ ↦ Complex.exp (-c * (v : ℂ))) * S) u) = laplaceTruncAntideriv n c := by
    ext u; dsimp only [laplaceTruncAntideriv, S, Pi.mul_apply]; ring
  rw [hfun] at hprod
  refine hprod.congr_deriv ?_
  rw [hS'_eq]
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [pow_succ]
  field_simp [hc, hfn]
  ring

/-- Closed-form evaluation of `laplaceTruncTerm` for every $c \ne 0$ and $T \in \mathbb{R}$. -/
theorem laplaceTruncTerm_eq (n : ℕ) {c : ℂ} (hc : c ≠ 0) (T : ℝ) :
    laplaceTruncTerm n c T =
      (n.factorial : ℂ) / c ^ (n + 1) *
        (1 - Complex.exp (-c * (T : ℂ)) *
          ∑ k ∈ Finset.range (n + 1), (c * (T : ℂ)) ^ k / (k.factorial : ℂ)) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ n * Complex.exp (-c * (t : ℂ)))
      volume 0 T :=
    ((Complex.continuous_ofReal.pow n).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 T
  rw [laplaceTruncTerm_def,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_laplaceTruncAntideriv n hc t) hint, laplaceTruncAntideriv_zero]
  dsimp only [laplaceTruncAntideriv]
  ring

private noncomputable def realLaplaceAntideriv (n : ℕ) (y t : ℝ) : ℝ :=
  -((n.factorial : ℝ) / y ^ (n + 1)) * Real.exp (-y * t) *
    ∑ k ∈ Finset.range (n + 1), (y * t) ^ k / (k.factorial : ℝ)

private lemma realLaplaceAntideriv_eq_re (n : ℕ) (y t : ℝ) :
    realLaplaceAntideriv n y t = (laplaceTruncAntideriv n (y : ℂ) t).re := by
  have hcast : ((realLaplaceAntideriv n y t : ℝ) : ℂ) = laplaceTruncAntideriv n (y : ℂ) t := by
    dsimp only [realLaplaceAntideriv, laplaceTruncAntideriv]
    push_cast; rfl
  rw [← hcast, Complex.ofReal_re]

private lemma hasDerivAt_realLaplaceAntideriv (n : ℕ) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    HasDerivAt (realLaplaceAntideriv n y) (t ^ n * Real.exp (-y * t)) t := by
  have hc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hd := (Complex.reCLM.hasFDerivAt (x := laplaceTruncAntideriv n (y : ℂ) t)).comp_hasDerivAt
    t (hasDerivAt_laplaceTruncAntideriv n hc t)
  have hfun : (Complex.reCLM ∘ laplaceTruncAntideriv n (y : ℂ)) = realLaplaceAntideriv n y := by
    ext u; exact (realLaplaceAntideriv_eq_re n y u).symm
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  have hval : (((t ^ n * Real.exp (-y * t) : ℝ) : ℂ)) =
      (t : ℂ) ^ n * Complex.exp (-(y : ℂ) * (t : ℂ)) := by push_cast; rfl
  simp only [Complex.reCLM_apply, ← hval, Complex.ofReal_re]

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ∑ i ∈ s, f i t) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [zero_add] at h1
    refine h1.congr fun t ↦ ?_
    rw [Finset.sum_insert ha]

private lemma tendsto_realLaplaceAntideriv_atTop (n : ℕ) {y : ℝ} (hy : 0 < y) :
    Tendsto (realLaplaceAntideriv n y) atTop (𝓝 0) := by
  have hsum : Tendsto (fun t : ℝ ↦
      Real.exp (-y * t) * ∑ k ∈ Finset.range (n + 1), (y * t) ^ k / (k.factorial : ℝ))
      atTop (𝓝 0) := by
    have hrew : (fun t : ℝ ↦
        Real.exp (-y * t) * ∑ k ∈ Finset.range (n + 1), (y * t) ^ k / (k.factorial : ℝ)) =
        fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
          (1 / (k.factorial : ℝ)) * ((y * t) ^ k * Real.exp (-(y * t))) := by
      ext t; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring_nf
    rw [hrew]
    refine tendsto_finset_sum_zero (Finset.range (n + 1)) _ fun k _ ↦ ?_
    have hk := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_id.const_mul_atTop hy)
    simpa [Function.comp_def] using hk.const_mul (1 / (k.factorial : ℝ))
  have hmul : Tendsto (fun t : ℝ ↦
      -((n.factorial : ℝ) / y ^ (n + 1)) *
        (Real.exp (-y * t) * ∑ k ∈ Finset.range (n + 1), (y * t) ^ k / (k.factorial : ℝ)))
      atTop (𝓝 0) := by
    simpa using hsum.const_mul (-((n.factorial : ℝ) / y ^ (n + 1)))
  refine hmul.congr fun t ↦ ?_
  dsimp only [realLaplaceAntideriv]; ring

/-- Integrability of $t \mapsto t^n e^{-y t}$ on $(0, \infty)$ for every $n \in \mathbb{N}$ and
$y > 0$. -/
theorem integrableOn_Ioi_pow_mul_exp_neg (n : ℕ) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-y * t)) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun t _ ↦ hasDerivAt_realLaplaceAntideriv n hy t)
    (fun _ ht ↦ mul_nonneg (pow_nonneg ht.out.le n) (Real.exp_pos _).le)
    (tendsto_realLaplaceAntideriv_atTop n hy)

/-- Improper Laplace transform of monomials (`main.tex:815–819`): for all $n \in \mathbb{N}$ and
$y > 0$, $\int_0^\infty t^n e^{-y t}\,dt = n! / y^{n+1}$. -/
theorem integral_Ioi_pow_mul_exp_neg (n : ℕ) {y : ℝ} (hy : 0 < y) :
    ∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-y * t) = (n.factorial : ℝ) / y ^ (n + 1) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ ↦ hasDerivAt_realLaplaceAntideriv n hy t)
    (fun _ ht ↦ mul_nonneg (pow_nonneg ht.out.le n) (Real.exp_pos _).le)
    (tendsto_realLaplaceAntideriv_atTop n hy)]
  dsimp only [realLaplaceAntideriv]
  rw [Finset.sum_range_succ']
  simp

/-- Complex-valued improper Laplace transform of monomials for $n \in \mathbb{N}$ and $y > 0$. -/
theorem integral_Ioi_ofReal_pow_mul_exp_neg (n : ℕ) {y : ℝ} (hy : 0 < y) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * Complex.exp (-(y : ℂ) * (t : ℂ)) =
      (n.factorial : ℂ) / (y : ℂ) ^ (n + 1) := by
  have hcast : (fun t : ℝ ↦ (t : ℂ) ^ n * Complex.exp (-(y : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ RCLike.ofReal (t ^ n * Real.exp (-y * t)) := by
    ext t; simp
  rw [hcast, integral_ofReal, integral_Ioi_pow_mul_exp_neg n hy]
  simp

end MonomialLaplace

section AnalyticHelpers

private lemma continuous_finset_sum_cpx {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun z : ℂ ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    refine h1.congr fun z ↦ ?_
    rw [Pi.add_apply, Finset.sum_insert ha]

private lemma not_bddAbove_aeval_bernoulli_div_pow (x : ℂ) {r : ℝ} (hr : 0 < r) :
    ¬ BddAbove (Set.range fun n : ℕ ↦ ‖Polynomial.aeval x (Polynomial.bernoulli n)‖ / r ^ n) := by
  rintro ⟨B, hB⟩
  let M : ℝ := max B 1
  have hM0 : 0 < M := by dsimp only [M]; positivity
  have hM : ∀ n : ℕ, ‖Polynomial.aeval x (Polynomial.bernoulli n)‖ ≤ M * r ^ n := fun n ↦ by
    have hn : ‖Polynomial.aeval x (Polynomial.bernoulli n)‖ / r ^ n ≤ M :=
      (hB ⟨n, rfl⟩).trans (le_max_left B 1)
    exact (div_le_iff₀ (pow_pos hr n)).mp hn
  let term : ℕ → ℂ → ℂ := fun n z ↦
    Polynomial.aeval x (Polynomial.bernoulli n) * z ^ n / (n.factorial : ℂ)
  let f : ℂ → ℂ := fun z ↦ ∑' n : ℕ, term n z
  have hmaj : Summable (fun n : ℕ ↦ M * ((8 * r) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (8 * r)).mul_left M
  have hunif : TendstoUniformlyOn (fun N z ↦ ∑ n ∈ Finset.range N, term n z) f atTop
      (Metric.closedBall (0 : ℂ) 8) := by
    refine tendstoUniformlyOn_tsum_nat hmaj fun n z hz ↦ ?_
    have hz8 : ‖z‖ ≤ 8 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    dsimp only [term]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    calc ‖Polynomial.aeval x (Polynomial.bernoulli n)‖ * ‖z‖ ^ n / (n.factorial : ℝ)
      _ ≤ (M * r ^ n) * 8 ^ n / (n.factorial : ℝ) := by gcongr; exact hM n
      _ = M * ((8 * r) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring
  have hcont_N : ∀ N : ℕ, ContinuousOn (fun z : ℂ ↦ ∑ n ∈ Finset.range N, term n z)
      (Metric.closedBall (0 : ℂ) 8) := fun N ↦
    (continuous_finset_sum_cpx (Finset.range N) (fun n z ↦ term n z) fun n _ ↦
      (continuous_const.mul (continuous_pow n)).div_const _).continuousOn
  have hev : ∀ᶠ N : ℕ in atTop, ContinuousOn (fun z : ℂ ↦ ∑ n ∈ Finset.range N, term n z)
      (Metric.closedBall (0 : ℂ) 8) := Filter.Eventually.of_forall hcont_N
  have hf_cont : ContinuousOn f (Metric.closedBall (0 : ℂ) 8) :=
    hunif.continuousOn hev.frequently
  let zseq : ℕ → ℂ := fun m ↦ ((2 * Real.pi - 1 / ((m : ℝ) + 2) : ℝ) : ℂ) * Complex.I
  let z₀ : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < (4 : ℝ) := Real.pi_lt_four
  have hzseq_pos : ∀ m : ℕ, 0 < 2 * Real.pi - 1 / ((m : ℝ) + 2) := fun m ↦ by
    have hm : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
    linarith
  have hzseq_norm : ∀ m : ℕ, ‖zseq m‖ = 2 * Real.pi - 1 / ((m : ℝ) + 2) := fun m ↦ by
    dsimp only [zseq]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hzseq_pos m),
      Complex.norm_I, mul_one]
  have hzseq_mem : ∀ m : ℕ, zseq m ∈ Metric.closedBall (0 : ℂ) 8 := fun m ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, hzseq_norm]
    have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    linarith
  have hz₀_mem : z₀ ∈ Metric.closedBall (0 : ℂ) 8 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [z₀]
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    linarith
  have hzseq_tendsto : Tendsto zseq atTop (𝓝 z₀) := by
    have hshift : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have hshift' : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
      refine hshift.congr fun m ↦ ?_
      push_cast; ring
    have hreal : Tendsto (fun m : ℕ ↦ 2 * Real.pi - 1 / ((m : ℝ) + 2)) atTop (𝓝 (2 * Real.pi)) := by
      simpa using tendsto_const_nhds.sub hshift'
    have hcpx : Tendsto (fun m : ℕ ↦ ((2 * Real.pi - 1 / ((m : ℝ) + 2) : ℝ) : ℂ) * Complex.I)
        atTop (𝓝 (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.tendsto _ |>.comp hreal).mul_const Complex.I
    have hlim : (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = z₀ := by
      dsimp only [z₀]; push_cast; rfl
    rwa [hlim] at hcpx
  have hzseq_nhdsWithin : Tendsto zseq atTop (𝓝[Metric.closedBall (0 : ℂ) 8] z₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzseq_tendsto, Filter.Eventually.of_forall hzseq_mem⟩
  have hlhs_tendsto : Tendsto (fun m : ℕ ↦ f (zseq m) * (Complex.exp (zseq m) - 1))
      atTop (𝓝 (f z₀ * (Complex.exp z₀ - 1))) :=
    ((hf_cont.continuousWithinAt hz₀_mem).tendsto.comp hzseq_nhdsWithin).mul
      ((Complex.continuous_exp.tendsto z₀ |>.comp hzseq_tendsto).sub tendsto_const_nhds)
  have hrhs_tendsto : Tendsto (fun m : ℕ ↦ zseq m * Complex.exp (x * zseq m))
      atTop (𝓝 (z₀ * Complex.exp (x * z₀))) :=
    hzseq_tendsto.mul
      (Complex.continuous_exp.tendsto (x * z₀) |>.comp (hzseq_tendsto.const_mul x))
  have heq_eventually : (fun m : ℕ ↦ f (zseq m) * (Complex.exp (zseq m) - 1)) =
      fun m : ℕ ↦ zseq m * Complex.exp (x * zseq m) := by
    ext m
    have hlt : ‖zseq m‖ < 2 * Real.pi := by
      rw [hzseq_norm]
      have hpos1 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      linarith
    have hne : zseq m ≠ 0 := norm_pos_iff.mp (by rw [hzseq_norm]; exact hzseq_pos m)
    have hfg : f (zseq m) = Bernoulli.bernoulliGenKernel x (zseq m) :=
      Bernoulli.tsum_aeval_bernoulli_mul_pow_div_factorial x hlt
    rw [hfg, Bernoulli.bernoulliGenKernel_of_ne_zero x hne]
    exact div_mul_cancel₀ _ (Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi hne hlt)
  rw [heq_eventually] at hlhs_tendsto
  have hlim_eq : z₀ * Complex.exp (x * z₀) = f z₀ * (Complex.exp z₀ - 1) :=
    tendsto_nhds_unique hrhs_tendsto hlhs_tendsto
  have hexp_z₀ : Complex.exp z₀ = 1 := by
    dsimp only [z₀]; exact Complex.exp_two_pi_mul_I
  rw [hexp_z₀, sub_self, mul_zero] at hlim_eq
  have hz₀_ne : z₀ ≠ 0 := by
    dsimp only [z₀]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact mul_ne_zero hz₀_ne (Complex.exp_ne_zero _) hlim_eq

private lemma summable_one_div_nat_add_pow {y : ℝ} (hy : 0 < y) {p : ℕ} (hp : 2 ≤ p) :
    Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + y) ^ p) := by
  rw [← summable_nat_add_iff 1]
  have hp0 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).congr fun n ↦ by
      rw [Real.rpow_two, one_div]
  have hp1 : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr hp0
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hp1
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc ((n + 1 : ℕ) : ℝ) ^ 2
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ p := pow_le_pow_right₀ hn1 hp
    _ ≤ (((n + 1 : ℕ) : ℝ) + y) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p

private lemma hasSum_intervalIntegral_of_summable_Ioc {T : ℝ} (hT0 : 0 < T) (F : ℕ → ℝ → ℂ)
    (g : ℝ → ℂ) (hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioc 0 T)))
    (hsum_maj : Summable (fun n : ℕ ↦ ∫ u in Ioc (0 : ℝ) T, ‖F n u‖))
    (htsum_pt : ∀ u ∈ Ioc (0 : ℝ) T, (∑' n : ℕ, F n u) = g u) :
    HasSum (fun n : ℕ ↦ ∫ u in (0 : ℝ)..T, F n u) (∫ u in (0 : ℝ)..T, g u) := by
  have hres := hasSum_integral_of_summable_integral_norm hF_int hsum_maj
  rw [setIntegral_congr_fun measurableSet_Ioc htsum_pt,
    ← intervalIntegral.integral_of_le hT0.le] at hres
  refine hres.congr_fun fun n ↦ ?_
  rw [intervalIntegral.integral_of_le hT0.le]

private lemma not_tendsto_partial_sums_of_not_bddAbove_norm {f : ℕ → ℂ}
    (hf : ¬ BddAbove (Set.range fun n : ℕ ↦ ‖f n‖)) (L : ℂ) :
    ¬ Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, f n) atTop (𝓝 L) := by
  intro hL
  have hshift : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), f n) atTop (𝓝 L) :=
    hL.comp (tendsto_add_atTop_nat 1)
  have hdiff : Tendsto (fun N : ℕ ↦ f N) atTop (𝓝 0) := by
    have h := hshift.sub hL
    simp only [sub_self] at h
    refine h.congr fun N ↦ ?_
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  exact hf hdiff.norm.bddAbove_range

end AnalyticHelpers

section Theorem5AndCorollary3

private lemma not_bddAbove_norm_theorem5 (a b : ℝ) (hb : b ≠ 0) :
    ¬ BddAbove (Set.range fun n : ℕ ↦
      ‖Complex.I ^ (n - 1 : ℤ) *
        Polynomial.aeval ((a : ℂ) - Complex.I * (b : ℂ)) (Polynomial.bernoulli n) /
        (b : ℂ) ^ (n + 1)‖) := by
  rintro ⟨B, hB⟩
  refine not_bddAbove_aeval_bernoulli_div_pow ((a : ℂ) - Complex.I * (b : ℂ)) (abs_pos.mpr hb)
    ⟨|b| * B, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hle : ‖Complex.I ^ (n - 1 : ℤ) *
      Polynomial.aeval ((a : ℂ) - Complex.I * (b : ℂ)) (Polynomial.bernoulli n) /
      (b : ℂ) ^ (n + 1)‖ ≤ B := hB ⟨n, rfl⟩
  have hb_abs : |b| ≠ 0 := abs_ne_zero.mpr hb
  have hnorm : ‖Complex.I ^ (n - 1 : ℤ) *
      Polynomial.aeval ((a : ℂ) - Complex.I * (b : ℂ)) (Polynomial.bernoulli n) /
      (b : ℂ) ^ (n + 1)‖ =
      ‖Polynomial.aeval ((a : ℂ) - Complex.I * (b : ℂ)) (Polynomial.bernoulli n)‖ /
        (|b| ^ n * |b|) := by
    rw [norm_div, norm_mul, norm_zpow, Complex.norm_I, one_zpow, one_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, pow_succ]
  rw [hnorm] at hle
  calc ‖Polynomial.aeval ((a : ℂ) - Complex.I * (b : ℂ)) (Polynomial.bernoulli n)‖ / |b| ^ n
    _ = |b| * (‖Polynomial.aeval ((a : ℂ) - Complex.I * (b : ℂ)) (Polynomial.bernoulli n)‖ /
          (|b| ^ n * |b|)) := by field_simp [hb_abs]
    _ ≤ |b| * B := mul_le_mul_of_nonneg_left hle (abs_nonneg b)

/-- Disproof of convergence of the formal infinite series in Theorem 5 (Eq. `(6.9)`,
`main.tex:822–828`) and Corollary 3 (`main.tex:867–872`): for every $a, b \in \mathbb{R}$ with
$b \ne 0$, the series $\sum_{n=0}^\infty \frac{i^{n-1} B_n(a - i b)}{b^{n+1}}$ is not summable. -/
theorem errata_theorem5_series_not_summable (a b : ℝ) (hb : b ≠ 0) :
    ¬ Summable (fun n : ℕ ↦
      Complex.I ^ (n - 1 : ℤ) *
        Polynomial.aeval ((a : ℂ) - Complex.I * (b : ℂ)) (Polynomial.bernoulli n) /
        (b : ℂ) ^ (n + 1)) := by
  intro hs
  have ht := hs.norm.tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop] at ht
  exact not_bddAbove_norm_theorem5 a b hb ht.bddAbove_range

/-- Disproof of classical partial-sum convergence for Theorem 5 (Eq. `(6.9)`,
`main.tex:822–828`): for every $a, b \in \mathbb{R}$ with $b \ne 0$, the sequence of partial sums
does not converge to any limit $L \in \mathbb{C}$. -/
theorem errata_theorem5_partial_sums_not_tendsto (a b : ℝ) (hb : b ≠ 0) (L : ℂ) :
    ¬ Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      Complex.I ^ (n - 1 : ℤ) *
        Polynomial.aeval ((a : ℂ) - Complex.I * (b : ℂ)) (Polynomial.bernoulli n) /
        (b : ℂ) ^ (n + 1)) atTop (𝓝 L) :=
  not_tendsto_partial_sums_of_not_bddAbove_norm (not_bddAbove_norm_theorem5 a b hb) L

/-- Disproof of convergence of the formal infinite series in Corollary 3 (`main.tex:867–872`):
for every $a \in \mathbb{R}$ and $b > 1$, the series
$\sum_{n=0}^\infty \frac{i^{n-1} B_n(a - i b)}{b^{n+1}}$ is not summable. -/
theorem errata_corollary3_series_not_summable (a : ℝ) {b : ℝ} (hb : 1 < b) :
    ¬ Summable (fun n : ℕ ↦
      Complex.I ^ (n - 1 : ℤ) *
        Polynomial.aeval ((a : ℂ) - Complex.I * (b : ℂ)) (Polynomial.bernoulli n) /
        (b : ℂ) ^ (n + 1)) :=
  errata_theorem5_series_not_summable a b (by linarith)

/-- Disproof of classical partial-sum convergence for Corollary 3 (`main.tex:867–872`):
for every $a \in \mathbb{R}$ and $b > 1$, the sequence of partial sums does not converge to any
limit $L \in \mathbb{C}$. -/
theorem errata_corollary3_partial_sums_not_tendsto (a : ℝ) {b : ℝ} (hb : 1 < b) (L : ℂ) :
    ¬ Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      Complex.I ^ (n - 1 : ℤ) *
        Polynomial.aeval ((a : ℂ) - Complex.I * (b : ℂ)) (Polynomial.bernoulli n) /
        (b : ℂ) ^ (n + 1)) atTop (𝓝 L) :=
  errata_theorem5_partial_sums_not_tendsto a b (by linarith) L

/-- Series-integral identity for the Laplace transform of $t / (1 - e^{-t})$ at $a > 0$:
$\sum_{n=0}^\infty \frac{1}{(n + a)^2} = \int_0^\infty \frac{t e^{-a t}}{1 - e^{-t}}\,dt$. -/
theorem hasSum_one_div_nat_add_sq {a : ℝ} (ha : 0 < a) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + a) ^ 2)
      (∫ t in Ioi (0 : ℝ), t * Real.exp (-a * t) / (1 - Real.exp (-t))) := by
  let F : ℕ → ℝ → ℝ := fun n t ↦ t * Real.exp (-(a + (n : ℝ)) * t)
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioi 0)) := fun n ↦ by
    have h1 : Integrable (fun t : ℝ ↦ t ^ 1 * Real.exp (-(a + (n : ℝ)) * t))
        (volume.restrict (Ioi 0)) :=
      integrableOn_Ioi_pow_mul_exp_neg 1 (by positivity : 0 < a + (n : ℝ))
    dsimp only [F]
    simpa only [pow_one] using h1
  have hF_eval : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), ‖F n t‖ = 1 / ((n : ℝ) + a) ^ 2 := fun n ↦ by
    have hnonneg : ∀ t ∈ Ioi (0 : ℝ), ‖F n t‖ = F n t := fun t ht ↦
      Real.norm_of_nonneg (mul_nonneg ht.out.le (Real.exp_pos _).le)
    rw [setIntegral_congr_fun measurableSet_Ioi hnonneg]
    have h1 := integral_Ioi_pow_mul_exp_neg 1 (by positivity : 0 < a + (n : ℝ))
    simpa only [F, pow_one, Nat.factorial_one, Nat.cast_one, add_comm] using h1
  have hsum_maj : Summable (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖F n t‖) := by
    simp_rw [hF_eval]; exact summable_one_div_nat_add_pow ha le_rfl
  have htsum_pt : ∀ t ∈ Ioi (0 : ℝ),
      (∑' n : ℕ, F n t) = t * Real.exp (-a * t) / (1 - Real.exp (-t)) := fun t ht ↦ by
    have hfac : ∀ n : ℕ, F n t = (t * Real.exp (-a * t)) * (Real.exp (-t)) ^ n := fun n ↦ by
      dsimp only [F]
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 1; ring_nf
    simp_rw [hfac, tsum_mul_left]
    rw [tsum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith [ht.out])), div_eq_mul_inv]
  have hres := hasSum_integral_of_summable_integral_norm hF_int hsum_maj
  rw [setIntegral_congr_fun measurableSet_Ioi htsum_pt] at hres
  refine hres.congr_fun fun n ↦ ?_
  have hnonneg : ∀ t ∈ Ioi (0 : ℝ), ‖F n t‖ = F n t := fun t ht ↦
    Real.norm_of_nonneg (mul_nonneg ht.out.le (Real.exp_pos _).le)
  have heq : ∫ t in Ioi (0 : ℝ), F n t = ∫ t in Ioi (0 : ℝ), ‖F n t‖ :=
    (setIntegral_congr_fun measurableSet_Ioi hnonneg).symm
  rw [heq, hF_eval]

/-- Evaluation of $\int_0^\infty \frac{t e^{-a t}}{1 - e^{-t}}\,dt$ as
$\sum_{n=0}^\infty (n + a)^{-2}$ for every $a > 0$. -/
theorem integral_Ioi_mul_exp_div_one_sub_exp_eq_tsum {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-a * t) / (1 - Real.exp (-t)) =
      ∑' n : ℕ, 1 / ((n : ℝ) + a) ^ 2 :=
  (hasSum_one_div_nat_add_sq ha).tsum_eq.symm

/-- Exact Hurwitz zeta Laplace integral at $s = 2$: for every $a \in (0, 1]$,
$\int_0^\infty \frac{t e^{-a t}}{1 - e^{-t}}\,dt = \zeta(2, a)$. -/
theorem integral_Ioi_mul_exp_div_one_sub_exp_eq_hurwitzZeta {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    ((∫ t in Ioi (0 : ℝ), t * Real.exp (-a * t) / (1 - Real.exp (-t)) : ℝ) : ℂ) =
      HurwitzZeta.hurwitzZeta a 2 := by
  have hcpx : HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + (a : ℂ)) ^ (2 : ℂ))
      ((∫ t in Ioi (0 : ℝ), t * Real.exp (-a * t) / (1 - Real.exp (-t)) : ℝ) : ℂ) := by
    have h1 := Complex.ofRealCLM.hasSum (hasSum_one_div_nat_add_sq ha.1)
    refine h1.congr_fun fun n ↦ ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.cpow_two]
  have hzeta := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨ha.1.le, ha.2⟩
    (by norm_num : (1 : ℝ) < (2 : ℂ).re)
  exact hcpx.unique hzeta

/-- Exact Hurwitz zeta Laplace integral at $s = 2$ on the full domain $a > 0$ of Theorem 5
(`main.tex:822–828`): $\int_0^\infty \frac{t e^{-a t}}{1 - e^{-t}}\,dt = \zeta(2, a)$. -/
theorem integral_Ioi_mul_exp_div_one_sub_exp_eq_hurwitzZeta_of_pos {a : ℝ} (ha : 0 < a) :
    ((∫ t in Ioi (0 : ℝ), t * Real.exp (-a * t) / (1 - Real.exp (-t)) : ℝ) : ℂ) =
      HurwitzZeta.hurwitzZetaPos a 2 := by
  have hcpx : HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + (a : ℂ)) ^ (2 : ℂ))
      ((∫ t in Ioi (0 : ℝ), t * Real.exp (-a * t) / (1 - Real.exp (-t)) : ℝ) : ℂ) := by
    have h1 := Complex.ofRealCLM.hasSum (hasSum_one_div_nat_add_sq ha)
    refine h1.congr_fun fun n ↦ ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.cpow_two]
  exact hcpx.unique (HurwitzZeta.hasSum_hurwitzZetaPos_of_one_lt_re ha (by norm_num))

/-- Corollary 3 (`main.tex:867–872`, specializing $a = 1$):
$\int_0^\infty \frac{t e^{-t}}{1 - e^{-t}}\,dt = \zeta(2) = \frac{\pi^2}{6}$. -/
theorem corollary3_riemannZeta_two :
    ((∫ t in Ioi (0 : ℝ), t * Real.exp (-t) / (1 - Real.exp (-t)) : ℝ) : ℂ) = riemannZeta 2 ∧
      ((∫ t in Ioi (0 : ℝ), t * Real.exp (-t) / (1 - Real.exp (-t)) : ℝ) : ℂ) =
        (Real.pi : ℂ) ^ 2 / 6 := by
  have h1 : ((∫ t in Ioi (0 : ℝ), t * Real.exp (-t) / (1 - Real.exp (-t)) : ℝ) : ℂ) =
      HurwitzZeta.hurwitzZeta ((1 : ℝ) : UnitAddCircle) 2 := by
    have h := integral_Ioi_mul_exp_div_one_sub_exp_eq_hurwitzZeta ⟨zero_lt_one, le_rfl⟩
    simpa only [neg_one_mul] using h
  have hunit : ((1 : ℝ) : UnitAddCircle) = 0 := by simp
  rw [hunit, HurwitzZeta.hurwitzZeta_zero] at h1
  have hzeta2 : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := by
    have h0 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := 0) ⟨le_rfl, zero_le_one⟩
      (s := 2) (by norm_num)
    simp only [AddCircle.coe_zero, HurwitzZeta.hurwitzZeta_zero] at h0
    have h0' : HasSum (fun n : ℕ ↦ 1 / (n : ℂ) ^ (2 : ℂ)) (riemannZeta 2) :=
      h0.congr_fun fun n ↦ by simp
    have hcpx := Complex.ofRealCLM.hasSum hasSum_zeta_two
    have hcpx' : HasSum (fun n : ℕ ↦ 1 / (n : ℂ) ^ (2 : ℂ))
        (Complex.ofRealCLM (Real.pi ^ 2 / 6)) := by
      refine hcpx.congr_fun fun n ↦ ?_
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_pow, Complex.ofReal_natCast, Complex.cpow_two]
    have heq := h0'.unique hcpx'
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat] using heq
  exact ⟨h1, h1.trans hzeta2⟩

/-- Convergent finite-interval Laplace expansion for Theorem 5 (Eq. `(6.9)`, `main.tex:822–828`):
for all $a, b \in \mathbb{R}$ and $0 < T < 2\pi$,
$\sum_{n=0}^\infty \frac{(-1)^n B_n(a - i b)}{n!} \int_0^T u^n e^{-i b u}\,du =
\int_0^T \frac{u e^{-a u}}{1 - e^{-u}}\,du$. -/
theorem theorem5_truncated_laplace_hasSum (a b : ℝ) {T : ℝ} (hT0 : 0 < T) (hT : T < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦
      ((-1 : ℂ) ^ n *
        Polynomial.aeval ((a : ℂ) - Complex.I * (b : ℂ)) (Polynomial.bernoulli n) /
        (n.factorial : ℂ)) * laplaceTruncTerm n (Complex.I * (b : ℂ)) T)
      (∫ u in (0 : ℝ)..T, (u : ℂ) * Complex.exp (-(u : ℂ) * (a : ℂ)) /
        (1 - Complex.exp (-(u : ℂ)))) := by
  let x : ℂ := (a : ℂ) - Complex.I * (b : ℂ)
  let c : ℂ := Complex.I * (b : ℂ)
  let F : ℕ → ℝ → ℂ := fun n u ↦
    ((-1 : ℂ) ^ n * Polynomial.aeval x (Polynomial.bernoulli n) / (n.factorial : ℂ)) *
      ((u : ℂ) ^ n * Complex.exp (-c * (u : ℂ)))
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioc 0 T)) := fun n ↦
    (continuous_const.mul ((Complex.continuous_ofReal.pow n).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)))).integrableOn_Ioc
  have hF_norm_le : ∀ n : ℕ, ∀ u ∈ Ioc (0 : ℝ) T,
      ‖F n u‖ ≤ ‖Polynomial.aeval x (Polynomial.bernoulli n) * (T : ℂ) ^ n /
        (n.factorial : ℂ)‖ := fun n u hu ↦ by
    have hexp_norm : ‖Complex.exp (-c * (u : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; have hre : (-c * (u : ℂ)).re = 0 := by dsimp only [c]; simp
      rw [hre, Real.exp_zero]
    have hu_norm : ‖(u : ℂ)‖ = u := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu.1]
    have hT_norm : ‖(T : ℂ)‖ = T := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, hu_norm, hexp_norm, mul_one, norm_div, norm_mul, norm_pow, hT_norm,
      Complex.norm_natCast, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1.le hu.2 n)
        (norm_nonneg (Polynomial.aeval x (Polynomial.bernoulli n))))
      (Nat.cast_nonneg (α := ℝ) n.factorial)
  have hsum_maj : Summable (fun n : ℕ ↦ ∫ u in Ioc (0 : ℝ) T, ‖F n u‖) := by
    have hT_lt : ‖(T : ℂ)‖ < 2 * Real.pi := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]; exact hT
    have hbase := (Bernoulli.summable_norm_aeval_bernoulli_mul_pow_div_factorial x hT_lt).mul_left T
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hbase
    calc ∫ u in Ioc (0 : ℝ) T, ‖F n u‖
      _ ≤ ∫ _ in Ioc (0 : ℝ) T,
            ‖Polynomial.aeval x (Polynomial.bernoulli n) * (T : ℂ) ^ n / (n.factorial : ℂ)‖ :=
          setIntegral_mono_on (hF_int n).norm
            (continuous_const.integrableOn_Ioc) measurableSet_Ioc (hF_norm_le n)
      _ = T *
            ‖Polynomial.aeval x (Polynomial.bernoulli n) * (T : ℂ) ^ n /
              (n.factorial : ℂ)‖ := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hT0.le, smul_eq_mul]
  have htsum_pt : ∀ u ∈ Ioc (0 : ℝ) T,
      (∑' n : ℕ, F n u) =
        (u : ℂ) * Complex.exp (-(u : ℂ) * (a : ℂ)) / (1 - Complex.exp (-(u : ℂ))) := fun u hu ↦ by
    have hlt : ‖-(u : ℂ)‖ < 2 * Real.pi := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu.1]
      exact lt_of_le_of_lt hu.2 hT
    have hgen := (Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial x hlt).mul_left
      (Complex.exp (-c * (u : ℂ)))
    have hterm : ∀ n : ℕ,
        Complex.exp (-c * (u : ℂ)) *
          (Polynomial.aeval x (Polynomial.bernoulli n) * (-(u : ℂ)) ^ n / (n.factorial : ℂ)) =
          F n u := fun n ↦ by dsimp only [F]; rw [neg_pow]; ring
    simp_rw [hterm] at hgen
    rw [hgen.tsum_eq]
    have hne : -(u : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hu.1.ne')
    rw [Bernoulli.bernoulliGenKernel_of_ne_zero x hne]
    have hden : Complex.exp (-(u : ℂ)) - 1 ≠ 0 :=
      Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi hne hlt
    have hden' : 1 - Complex.exp (-(u : ℂ)) ≠ 0 := fun h ↦ hden (by linear_combination -h)
    field_simp [hden, hden']
    have hexp_merge : Complex.exp (-(c * (u : ℂ))) * Complex.exp (-(u : ℂ) * x) =
        Complex.exp (-(u : ℂ) * (a : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [x, c]; ring
    calc -(↑u * Complex.exp (-(c * ↑u)) * Complex.exp (-(↑u * x)) * (1 - Complex.exp (-↑u)))
      _ = -(↑u * (Complex.exp (-(c * ↑u)) * Complex.exp (-↑u * x)) * (1 - Complex.exp (-↑u))) := by
          rw [neg_mul]; ring
      _ = -(↑u * Complex.exp (-↑u * ↑a) * (1 - Complex.exp (-↑u))) := by rw [hexp_merge]
      _ = ↑u * (Complex.exp (-↑u) - 1) * Complex.exp (-(↑u * ↑a)) := by rw [neg_mul]; ring_nf
  refine (hasSum_intervalIntegral_of_summable_Ioc hT0 F _ hF_int hsum_maj htsum_pt).congr_fun
    fun n ↦ ?_
  dsimp only [F]
  rw [intervalIntegral.integral_const_mul, laplaceTruncTerm_def]

end Theorem5AndCorollary3

section Theorem6

/-- The $n$-th summand appearing on the left-hand side of Theorem 6 (Eq. `(6.10)`,
`main.tex:845–852`). -/
noncomputable def theorem6Summand (a b : ℝ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1),
    (-1 : ℂ) ^ n * (n.choose j : ℂ) *
      (((1 + Complex.I * (b : ℂ)) ^ (n + 1) - (Complex.I * (b : ℂ)) ^ (n + 1)) *
        ((a : ℂ) - Complex.I * (b : ℂ)) ^ (n - j) * algebraMap ℚ ℂ (_root_.bernoulli j) /
        (Complex.I * (b : ℂ) - (b : ℂ) ^ 2) ^ (n + 1))

/-- Definitional formula for `theorem6Summand`. -/
theorem theorem6Summand_def (a b : ℝ) (n : ℕ) :
    theorem6Summand a b n =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ n * (n.choose j : ℂ) *
          (((1 + Complex.I * (b : ℂ)) ^ (n + 1) - (Complex.I * (b : ℂ)) ^ (n + 1)) *
            ((a : ℂ) - Complex.I * (b : ℂ)) ^ (n - j) * algebraMap ℚ ℂ (_root_.bernoulli j) /
            (Complex.I * (b : ℂ) - (b : ℂ) ^ 2) ^ (n + 1)) := by
  rfl

/-- Algebraic simplification of `theorem6Summand` for $b \ne 0$: summing over $j$ reconstructs
$B_n(a - i b)$ and partial-fractioning $(i b - b^2)^{-(n+1)}$ yields
$(-1)^n B_n(a - i b) \left((i b)^{-(n+1)} - (1 + i b)^{-(n+1)}\right)$. -/
theorem theorem6Summand_eq (a : ℝ) {b : ℝ} (hb : b ≠ 0) (n : ℕ) :
    theorem6Summand a b n =
      (-1 : ℂ) ^ n * Polynomial.aeval ((a : ℂ) - Complex.I * (b : ℂ)) (Polynomial.bernoulli n) *
        (1 / (Complex.I * (b : ℂ)) ^ (n + 1) - 1 / (1 + Complex.I * (b : ℂ)) ^ (n + 1)) := by
  let x : ℂ := (a : ℂ) - Complex.I * (b : ℂ)
  let c₁ : ℂ := Complex.I * (b : ℂ)
  let c₂ : ℂ := 1 + Complex.I * (b : ℂ)
  have hc₁ : c₁ ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hb)
  have hc₂ : c₂ ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    dsimp only [c₂] at hre
    simp at hre
  have hprod : c₁ * c₂ = Complex.I * (b : ℂ) - (b : ℂ) ^ 2 := by
    dsimp only [c₁, c₂]
    calc Complex.I * (b : ℂ) * (1 + Complex.I * (b : ℂ))
      _ = Complex.I * (b : ℂ) + (Complex.I ^ 2) * (b : ℂ) ^ 2 := by ring
      _ = Complex.I * (b : ℂ) - (b : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  have hpf : (c₂ ^ (n + 1) - c₁ ^ (n + 1)) / (Complex.I * (b : ℂ) - (b : ℂ) ^ 2) ^ (n + 1) =
      1 / c₁ ^ (n + 1) - 1 / c₂ ^ (n + 1) := by
    rw [← hprod, mul_pow c₁ c₂ (n + 1),
      div_sub_div _ _ (pow_ne_zero (n + 1) hc₁) (pow_ne_zero (n + 1) hc₂)]
    ring
  have hbern : Polynomial.aeval x (Polynomial.bernoulli n) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) * x ^ (n - j) * algebraMap ℚ ℂ (_root_.bernoulli j) := by
    rw [Polynomial.bernoulli, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.aeval_monomial, map_mul, map_natCast]
    ring
  change (∑ j ∈ Finset.range (n + 1),
    (-1 : ℂ) ^ n * (n.choose j : ℂ) *
      ((c₂ ^ (n + 1) - c₁ ^ (n + 1)) * x ^ (n - j) * algebraMap ℚ ℂ (_root_.bernoulli j) /
        (Complex.I * (b : ℂ) - (b : ℂ) ^ 2) ^ (n + 1))) =
    (-1 : ℂ) ^ n * Polynomial.aeval x (Polynomial.bernoulli n) *
      (1 / c₁ ^ (n + 1) - 1 / c₂ ^ (n + 1))
  rw [← hpf, hbern, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma not_bddAbove_norm_theorem6 (a : ℝ) {b : ℝ} (hb : 1 < b) :
    ¬ BddAbove (Set.range fun n : ℕ ↦ ‖theorem6Summand a b n‖) := by
  rintro ⟨B, hB⟩
  have hb0 : b ≠ 0 := by linarith
  have hb_pos : 0 < b := by linarith
  let M : ℝ := max B 1
  have hM0 : 0 < M := by dsimp only [M]; positivity
  let c₁ : ℂ := Complex.I * (b : ℂ)
  let c₂ : ℂ := 1 + Complex.I * (b : ℂ)
  have hc₁_norm : ‖c₁‖ = b := by
    dsimp only [c₁]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb_pos]
  have hc₂_gt : b < ‖c₂‖ := by
    have hsq : b ^ 2 < ‖c₂‖ ^ 2 := by
      rw [Complex.sq_norm]; dsimp only [c₂]; simp [Complex.normSq_apply]; nlinarith
    nlinarith [norm_nonneg c₂]
  have hc₂_pos : 0 < ‖c₂‖ := lt_trans hb_pos hc₂_gt
  have hratio_lt : b / ‖c₂‖ < 1 := (div_lt_one hc₂_pos).mpr hc₂_gt
  have htendsto : Tendsto (fun n : ℕ ↦ (b / ‖c₂‖) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb_pos.le hc₂_pos.le) hratio_lt).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htendsto (1 / 2) (by norm_num)
  have hcoeff_bound : ∀ n : ℕ, N ≤ n →
      ‖Polynomial.aeval ((a : ℂ) - Complex.I * (b : ℂ)) (Polynomial.bernoulli n)‖ / b ^ n ≤
        2 * b * M := fun n hn ↦ by
    have hratio_le : (b / ‖c₂‖) ^ (n + 1) ≤ 1 / 2 := by
      have hd := hN n hn
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (pow_nonneg (div_nonneg hb_pos.le hc₂_pos.le) _)] at hd
      exact hd.le
    have hdiff_lower : 1 / (2 * b ^ (n + 1)) ≤ ‖1 / c₁ ^ (n + 1) - 1 / c₂ ^ (n + 1)‖ := by
      have htri : ‖1 / c₁ ^ (n + 1)‖ - ‖1 / c₂ ^ (n + 1)‖ ≤
          ‖1 / c₁ ^ (n + 1) - 1 / c₂ ^ (n + 1)‖ := norm_sub_norm_le _ _
      rw [norm_div, norm_one, norm_pow, hc₁_norm, norm_div, norm_one, norm_pow] at htri
      have h2 : 1 / ‖c₂‖ ^ (n + 1) ≤ 1 / (2 * b ^ (n + 1)) := by
        rw [div_pow] at hratio_le
        have hratio_le' : b ^ (n + 1) * 2 ≤ 1 * ‖c₂‖ ^ (n + 1) :=
          (div_le_div_iff₀ (pow_pos hc₂_pos _) two_pos).mp hratio_le
        rw [div_le_div_iff₀ (pow_pos hc₂_pos _) (mul_pos two_pos (pow_pos hb_pos _))]
        linarith
      have h1 : 1 / b ^ (n + 1) - 1 / (2 * b ^ (n + 1)) = 1 / (2 * b ^ (n + 1)) := by ring
      linarith
    have hterm_le : ‖(-1 : ℂ) ^ n *
        Polynomial.aeval ((a : ℂ) - Complex.I * (b : ℂ)) (Polynomial.bernoulli n) *
        (1 / c₁ ^ (n + 1) - 1 / c₂ ^ (n + 1))‖ ≤ M := by
      rw [← theorem6Summand_eq a hb0 n]
      exact (hB ⟨n, rfl⟩).trans (le_max_left B 1)
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hterm_le
    have hprod_le : ‖Polynomial.aeval ((a : ℂ) - Complex.I * (b : ℂ)) (Polynomial.bernoulli n)‖ *
        (1 / (2 * b ^ (n + 1))) ≤ M :=
      (mul_le_mul_of_nonneg_left hdiff_lower (norm_nonneg _)).trans hterm_le
    rw [pow_succ] at hprod_le
    rw [div_le_iff₀ (pow_pos hb_pos n)]
    calc ‖Polynomial.aeval ((a : ℂ) - Complex.I * (b : ℂ)) (Polynomial.bernoulli n)‖
      _ = (‖Polynomial.aeval ((a : ℂ) - Complex.I * (b : ℂ)) (Polynomial.bernoulli n)‖ *
            (1 / (2 * (b ^ n * b)))) * (2 * b * b ^ n) := by field_simp [hb0]
      _ ≤ M * (2 * b * b ^ n) :=
          mul_le_mul_of_nonneg_right hprod_le (mul_nonneg (mul_nonneg two_pos.le hb_pos.le)
            (pow_nonneg hb_pos.le n))
      _ = 2 * b * M * b ^ n := by ring
  have hN_pos : 0 < N := by
    by_contra hN0
    have hN_eq : N = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp hN0)
    subst hN_eq
    have hd := hN 0 le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (pow_nonneg (div_nonneg hb_pos.le hc₂_pos.le) _), zero_add, pow_one] at hd
    have hlt1 : (1 : ℝ) / 2 < b / ‖c₂‖ := by
      have hsq : ‖c₂‖ ^ 2 < (2 * b) ^ 2 := by
        rw [Complex.sq_norm]; dsimp only [c₂]; simp [Complex.normSq_apply]; nlinarith
      have hlt2b : ‖c₂‖ < 2 * b := by nlinarith [norm_nonneg c₂]
      rw [div_lt_div_iff₀ two_pos hc₂_pos]
      linarith
    linarith
  let finMax : ℝ := (Finset.range N).sup' ⟨0, Finset.mem_range.mpr hN_pos⟩
    fun n ↦ ‖Polynomial.aeval ((a : ℂ) - Complex.I * (b : ℂ)) (Polynomial.bernoulli n)‖ / b ^ n
  refine not_bddAbove_aeval_bernoulli_div_pow ((a : ℂ) - Complex.I * (b : ℂ)) hb_pos
    ⟨max finMax (2 * b * M), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < N
  · exact (Finset.le_sup' (fun m ↦
      ‖Polynomial.aeval ((a : ℂ) - Complex.I * (b : ℂ)) (Polynomial.bernoulli m)‖ / b ^ m)
      (Finset.mem_range.mpr hn)).trans (le_max_left _ _)
  · exact (hcoeff_bound n (Nat.not_lt.mp hn)).trans (le_max_right _ _)

/-- Disproof of convergence of the series in Theorem 6 (Eq. `(6.10)`, `main.tex:845–852`): for all
$a, b \in \mathbb{R}$ with $1 < b$, the infinite series is not summable. -/
theorem errata_theorem6_series_not_summable (a : ℝ) {b : ℝ} (hb : 1 < b) :
    ¬ Summable (fun n : ℕ ↦ theorem6Summand a b n) := by
  intro hs
  have ht := hs.norm.tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop] at ht
  exact not_bddAbove_norm_theorem6 a hb ht.bddAbove_range

/-- Disproof of classical partial-sum convergence for Theorem 6 (Eq. `(6.10)`,
`main.tex:845–852`): for all $a, b \in \mathbb{R}$ with $1 < b$, the sequence of partial sums does
not converge to any limit $L \in \mathbb{C}$. -/
theorem errata_theorem6_partial_sums_not_tendsto (a : ℝ) {b : ℝ} (hb : 1 < b) (L : ℂ) :
    ¬ Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, theorem6Summand a b n) atTop (𝓝 L) :=
  not_tendsto_partial_sums_of_not_bddAbove_norm (not_bddAbove_norm_theorem6 a hb) L

/-- Exact Laplace transform of $u \mapsto u e^{-a u}$ on $(0, \infty)$ for $a > 0$:
$\int_0^\infty u e^{-a u}\,du = 1 / a^2$. -/
theorem integral_Ioi_mul_exp_neg_eq_inv_sq {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), u * Real.exp (-a * u) = 1 / a ^ 2 := by
  simpa [pow_one] using integral_Ioi_pow_mul_exp_neg 1 ha

/-- Convergent finite-interval Laplace expansion for Theorem 6 (Eq. `(6.10)`, `main.tex:845–852`):
for all $a, b \in \mathbb{R}$ and $0 < T < 2\pi$,
$\sum_{n=0}^\infty \frac{(-1)^n B_n(a - i b)}{n!}
\left(\int_0^T u^n e^{-i b u}\,du - \int_0^T u^n e^{-(1 + i b) u}\,du\right) =
\int_0^T u e^{-a u}\,du$. -/
theorem theorem6_truncated_laplace_hasSum (a b : ℝ) {T : ℝ} (hT0 : 0 < T) (hT : T < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦
      ((-1 : ℂ) ^ n *
        Polynomial.aeval ((a : ℂ) - Complex.I * (b : ℂ)) (Polynomial.bernoulli n) /
        (n.factorial : ℂ)) *
        (laplaceTruncTerm n (Complex.I * (b : ℂ)) T -
          laplaceTruncTerm n (1 + Complex.I * (b : ℂ)) T))
      (∫ u in (0 : ℝ)..T, (u : ℂ) * Complex.exp (-(a : ℂ) * (u : ℂ))) := by
  let x : ℂ := (a : ℂ) - Complex.I * (b : ℂ)
  let c₁ : ℂ := Complex.I * (b : ℂ)
  let c₂ : ℂ := 1 + Complex.I * (b : ℂ)
  let F : ℕ → ℝ → ℂ := fun n u ↦
    ((-1 : ℂ) ^ n * Polynomial.aeval x (Polynomial.bernoulli n) / (n.factorial : ℂ)) *
      ((u : ℂ) ^ n * (Complex.exp (-c₁ * (u : ℂ)) - Complex.exp (-c₂ * (u : ℂ))))
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioc 0 T)) := fun n ↦
    (continuous_const.mul ((Complex.continuous_ofReal.pow n).mul
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))))).integrableOn_Ioc
  have hF_norm_le : ∀ n : ℕ, ∀ u ∈ Ioc (0 : ℝ) T,
      ‖F n u‖ ≤ 2 * ‖Polynomial.aeval x (Polynomial.bernoulli n) * (T : ℂ) ^ n /
        (n.factorial : ℂ)‖ := fun n u hu ↦ by
    have hc₁_norm : ‖Complex.exp (-c₁ * (u : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; have hre : (-c₁ * (u : ℂ)).re = 0 := by dsimp only [c₁]; simp
      rw [hre, Real.exp_zero]
    have hc₂_norm : ‖Complex.exp (-c₂ * (u : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hre : (-c₂ * (u : ℂ)).re = -u := by dsimp only [c₂]; simp
      rw [hre]; linarith [hu.1]
    have hdiff_le : ‖Complex.exp (-c₁ * (u : ℂ)) - Complex.exp (-c₂ * (u : ℂ))‖ ≤ 2 := by
      calc ‖Complex.exp (-c₁ * (u : ℂ)) - Complex.exp (-c₂ * (u : ℂ))‖
        _ ≤ ‖Complex.exp (-c₁ * (u : ℂ))‖ + ‖Complex.exp (-c₂ * (u : ℂ))‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hc₁_norm.le hc₂_norm
        _ = 2 := by norm_num
    have hu_norm : ‖(u : ℂ)‖ = u := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu.1]
    have hT_norm : ‖(T : ℂ)‖ = T := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, hu_norm, norm_div, norm_mul, norm_pow, hT_norm, Complex.norm_natCast]
    have hpow_le : u ^ n ≤ T ^ n := pow_le_pow_left₀ hu.1.le hu.2 n
    calc ‖Polynomial.aeval x (Polynomial.bernoulli n)‖ / (n.factorial : ℝ) *
          (u ^ n * ‖Complex.exp (-c₁ * (u : ℂ)) - Complex.exp (-c₂ * (u : ℂ))‖)
      _ ≤ ‖Polynomial.aeval x (Polynomial.bernoulli n)‖ / (n.factorial : ℝ) * (T ^ n * 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hpow_le hdiff_le (norm_nonneg _) (pow_nonneg hT0.le n)) (by positivity)
      _ = 2 * (‖Polynomial.aeval x (Polynomial.bernoulli n)‖ * T ^ n / (n.factorial : ℝ)) := by ring
  have hsum_maj : Summable (fun n : ℕ ↦ ∫ u in Ioc (0 : ℝ) T, ‖F n u‖) := by
    have hT_lt : ‖(T : ℂ)‖ < 2 * Real.pi := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]; exact hT
    have hbase :=
      (Bernoulli.summable_norm_aeval_bernoulli_mul_pow_div_factorial x hT_lt).mul_left (2 * T)
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hbase
    calc ∫ u in Ioc (0 : ℝ) T, ‖F n u‖
      _ ≤ ∫ _ in Ioc (0 : ℝ) T,
            2 * ‖Polynomial.aeval x (Polynomial.bernoulli n) * (T : ℂ) ^ n /
              (n.factorial : ℂ)‖ :=
          setIntegral_mono_on (hF_int n).norm
            (continuous_const.integrableOn_Ioc) measurableSet_Ioc (hF_norm_le n)
      _ = 2 * T * ‖Polynomial.aeval x (Polynomial.bernoulli n) * (T : ℂ) ^ n /
            (n.factorial : ℂ)‖ := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hT0.le, smul_eq_mul]
          ring
  have htsum_pt : ∀ u ∈ Ioc (0 : ℝ) T,
      (∑' n : ℕ, F n u) = (u : ℂ) * Complex.exp (-(a : ℂ) * (u : ℂ)) := fun u hu ↦ by
    have hlt : ‖-(u : ℂ)‖ < 2 * Real.pi := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu.1]
      exact lt_of_le_of_lt hu.2 hT
    have hgen := (Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial x hlt).mul_left
      (Complex.exp (-c₁ * (u : ℂ)) - Complex.exp (-c₂ * (u : ℂ)))
    have hterm : ∀ n : ℕ,
        (Complex.exp (-c₁ * (u : ℂ)) - Complex.exp (-c₂ * (u : ℂ))) *
          (Polynomial.aeval x (Polynomial.bernoulli n) * (-(u : ℂ)) ^ n / (n.factorial : ℂ)) =
          F n u := fun n ↦ by dsimp only [F]; rw [neg_pow]; ring
    simp_rw [hterm] at hgen
    rw [hgen.tsum_eq]
    have hne : -(u : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hu.1.ne')
    rw [Bernoulli.bernoulliGenKernel_of_ne_zero x hne]
    have hden : Complex.exp (-(u : ℂ)) - 1 ≠ 0 :=
      Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi hne hlt
    have hfactor : Complex.exp (-c₁ * (u : ℂ)) - Complex.exp (-c₂ * (u : ℂ)) =
        Complex.exp (-c₁ * (u : ℂ)) * (1 - Complex.exp (-(u : ℂ))) := by
      have hexp_eq : Complex.exp (-c₂ * (u : ℂ)) =
          Complex.exp (-c₁ * (u : ℂ)) * Complex.exp (-(u : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; dsimp only [c₁, c₂]; ring
      rw [hexp_eq]; ring
    rw [hfactor]
    field_simp [hden]
    have hexp_merge : Complex.exp (-(c₁ * (u : ℂ))) * Complex.exp (-(u : ℂ) * x) =
        Complex.exp (-(a : ℂ) * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [x, c₁]; ring
    calc -(↑u * Complex.exp (-(c₁ * ↑u)) * (1 - Complex.exp (-↑u)) * Complex.exp (-(↑u * x)))
      _ = -(↑u * (Complex.exp (-(c₁ * ↑u)) * Complex.exp (-↑u * x)) * (1 - Complex.exp (-↑u))) := by
          rw [neg_mul]; ring
      _ = -(↑u * Complex.exp (-↑a * ↑u) * (1 - Complex.exp (-↑u))) := by rw [hexp_merge]
      _ = ↑u * (Complex.exp (-↑u) - 1) * Complex.exp (-(↑u * ↑a)) := by
          rw [neg_mul, mul_comm (a : ℂ) (u : ℂ)]; ring
  refine (hasSum_intervalIntegral_of_summable_Ioc hT0 F _ hF_int hsum_maj htsum_pt).congr_fun
    fun n ↦ ?_
  dsimp only [F]
  have hint_sub : (∫ u in (0 : ℝ)..T,
      (u : ℂ) ^ n * (Complex.exp (-c₁ * (u : ℂ)) - Complex.exp (-c₂ * (u : ℂ)))) =
      laplaceTruncTerm n c₁ T - laplaceTruncTerm n c₂ T := by
    have h1 : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ n * Complex.exp (-c₁ * (u : ℂ)))
        volume 0 T :=
      ((Complex.continuous_ofReal.pow n).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 T
    have h2 : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ n * Complex.exp (-c₂ * (u : ℂ)))
        volume 0 T :=
      ((Complex.continuous_ofReal.pow n).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 T
    have hrew : (fun u : ℝ ↦
        (u : ℂ) ^ n * (Complex.exp (-c₁ * (u : ℂ)) - Complex.exp (-c₂ * (u : ℂ)))) =
        fun u : ℝ ↦ (u : ℂ) ^ n * Complex.exp (-c₁ * (u : ℂ)) -
          (u : ℂ) ^ n * Complex.exp (-c₂ * (u : ℂ)) := by ext u; ring
    rw [hrew, intervalIntegral.integral_sub h1 h2, laplaceTruncTerm_def, laplaceTruncTerm_def]
  rw [intervalIntegral.integral_const_mul, hint_sub]

end Theorem6

section Theorem7

/-- Iterated complex derivative of $z \mapsto B_n(z)$:
$\frac{d^k}{dz^k} B_n(z) = \frac{n!}{(n - k)!} B_{n - k}(z)$ for $k \le n$ and $0$ otherwise. -/
theorem iteratedDeriv_bernoulli_aeval (k n : ℕ) (z : ℂ) :
    iteratedDeriv k (fun w : ℂ ↦ Polynomial.aeval w (Polynomial.bernoulli n)) z =
      if k ≤ n then (Nat.descFactorial n k : ℂ) * Polynomial.aeval z (Polynomial.bernoulli (n - k))
      else 0 := by
  induction k generalizing n z with
  | zero =>
    simp only [iteratedDeriv_zero, Nat.zero_le, ite_true, Nat.descFactorial_zero, Nat.cast_one,
      one_mul, Nat.sub_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun w : ℂ ↦ Polynomial.aeval w (Polynomial.bernoulli n)) =
        fun w : ℂ ↦ (n : ℂ) * Polynomial.aeval w (Polynomial.bernoulli (n - 1)) := by
      ext w
      rw [((Polynomial.bernoulli n).hasDerivAt_aeval w).deriv,
        Polynomial.derivative_bernoulli, map_mul, map_natCast]
    rw [hderiv, iteratedDeriv_const_mul_field, ih (n - 1) z]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.succ_le_succ_iff, Nat.succ_descFactorial_succ,
        Nat.cast_mul, mul_ite, mul_zero]
      split_ifs with hkm
      · have hsub : m + 1 - (k + 1) = m - k := by omega
        rw [hsub]; ring
      · rfl

/-- $k$-th partial derivative with respect to $y$ of $B_n(y - x)$ (Theorem 7, `main.tex:906–913`):
$\frac{\partial^k}{\partial y^k}\{B_n(y - x)\} = \frac{n!}{(n - k)!} B_{n - k}(y - x)$ for $k \le n$
and $0$ otherwise. -/
theorem iteratedDeriv_bernoulli_aeval_sub (k n : ℕ) (x y : ℂ) :
    iteratedDeriv k (fun z : ℂ ↦ Polynomial.aeval (z - x) (Polynomial.bernoulli n)) y =
      if k ≤ n then
        (Nat.descFactorial n k : ℂ) * Polynomial.aeval (y - x) (Polynomial.bernoulli (n - k))
      else 0 := by
  have hshift : ∀ m : ℕ, ∀ w : ℂ,
      iteratedDeriv m (fun z : ℂ ↦ Polynomial.aeval (z - x) (Polynomial.bernoulli n)) w =
        iteratedDeriv m (fun z : ℂ ↦ Polynomial.aeval z (Polynomial.bernoulli n)) (w - x) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ihm =>
      intro w
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hfun : iteratedDeriv m
          (fun z : ℂ ↦ Polynomial.aeval (z - x) (Polynomial.bernoulli n)) =
          (iteratedDeriv m (fun u : ℂ ↦ Polynomial.aeval u (Polynomial.bernoulli n))) ∘
            fun z : ℂ ↦ z - x := by
        ext z; exact ihm z
      rw [hfun]
      have hdiff : DifferentiableAt ℂ
          (iteratedDeriv m (fun u : ℂ ↦ Polynomial.aeval u (Polynomial.bernoulli n))) (w - x) :=
        (((Polynomial.bernoulli n).differentiable_aeval.contDiff
          (n := ⊤)).differentiable_iteratedDeriv m (by simp)).differentiableAt
      have hsub : HasDerivAt (fun z : ℂ ↦ z - x) 1 w := (hasDerivAt_id' w).sub_const x
      have hcomp := (hdiff.hasDerivAt.comp w hsub).deriv
      rw [mul_one] at hcomp
      exact hcomp
  rw [hshift k y, iteratedDeriv_bernoulli_aeval]

private lemma not_bddAbove_norm_theorem7 (k : ℕ) {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    ¬ BddAbove (Set.range fun n : ℕ ↦
      ‖((-1 : ℂ) ^ n / (x : ℂ) ^ (n + 1)) *
        iteratedDeriv k (fun z : ℂ ↦ Polynomial.aeval (z - (x : ℂ)) (Polynomial.bernoulli n))
          (y : ℂ)‖) := by
  rintro ⟨B, hB⟩
  let M : ℝ := max B 1
  have hM0 : 0 < M := by dsimp only [M]; positivity
  refine not_bddAbove_aeval_bernoulli_div_pow ((y : ℂ) - (x : ℂ)) (abs_pos.mpr hx)
    ⟨M * |x| ^ (k + 1), ?_⟩
  rintro _ ⟨m, rfl⟩
  have hle : ‖((-1 : ℂ) ^ (m + k) / (x : ℂ) ^ (m + k + 1)) *
      iteratedDeriv k (fun z : ℂ ↦ Polynomial.aeval (z - (x : ℂ)) (Polynomial.bernoulli (m + k)))
        (y : ℂ)‖ ≤ M :=
    (hB ⟨m + k, rfl⟩).trans (le_max_left B 1)
  rw [iteratedDeriv_bernoulli_aeval_sub, ite_eq_left (Nat.le_add_left k m),
    Nat.add_sub_cancel] at hle
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, norm_mul, Complex.norm_natCast] at hle
  have hdesc_ge : (1 : ℝ) ≤ (Nat.descFactorial (m + k) k : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (Nat.le_add_left k m)
  have hx_abs : |x| ≠ 0 := abs_ne_zero.mpr hx
  have hpow : |x| ^ (m + k + 1) = |x| ^ m * |x| ^ (k + 1) := by ring
  rw [hpow] at hle
  rw [div_le_iff₀ (pow_pos (abs_pos.mpr hx) m)]
  calc ‖Polynomial.aeval ((y : ℂ) - (x : ℂ)) (Polynomial.bernoulli m)‖
    _ ≤ (Nat.descFactorial (m + k) k : ℝ) *
          ‖Polynomial.aeval ((y : ℂ) - (x : ℂ)) (Polynomial.bernoulli m)‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hdesc_ge
    _ = (1 / (|x| ^ m * |x| ^ (k + 1)) *
          ((Nat.descFactorial (m + k) k : ℝ) *
            ‖Polynomial.aeval ((y : ℂ) - (x : ℂ)) (Polynomial.bernoulli m)‖)) *
          (|x| ^ (k + 1) * |x| ^ m) := by field_simp [hx_abs]
    _ ≤ M * (|x| ^ (k + 1) * |x| ^ m) := mul_le_mul_of_nonneg_right hle (by positivity)
    _ = M * |x| ^ (k + 1) * |x| ^ m := by ring

/-- Disproof of convergence of the formal infinite series in Theorem 7 (Eq. `(6.11)`,
`main.tex:906–913`): for all $k \in \mathbb{N}$ and $x, y \in \mathbb{R}$ with $x \ne 0$, the
series $\sum_{n=0}^\infty \frac{(-1)^n}{x^{n+1}} \frac{\partial^k}{\partial y^k}\{B_n(y - x)\}$
is not summable. -/
theorem errata_theorem7_series_not_summable (k : ℕ) {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    ¬ Summable (fun n : ℕ ↦
      ((-1 : ℂ) ^ n / (x : ℂ) ^ (n + 1)) *
        iteratedDeriv k (fun z : ℂ ↦ Polynomial.aeval (z - (x : ℂ)) (Polynomial.bernoulli n))
          (y : ℂ)) := by
  intro hs
  have ht := hs.norm.tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop] at ht
  exact not_bddAbove_norm_theorem7 k hx y ht.bddAbove_range

/-- Disproof of classical partial-sum convergence for Theorem 7 (Eq. `(6.11)`,
`main.tex:906–913`): for all $k \in \mathbb{N}$ and $x, y \in \mathbb{R}$ with $x \ne 0$, the
sequence of partial sums does not converge to any limit $L \in \mathbb{C}$. -/
theorem errata_theorem7_partial_sums_not_tendsto (k : ℕ) {x : ℝ} (hx : x ≠ 0) (y : ℝ) (L : ℂ) :
    ¬ Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      ((-1 : ℂ) ^ n / (x : ℂ) ^ (n + 1)) *
        iteratedDeriv k (fun z : ℂ ↦ Polynomial.aeval (z - (x : ℂ)) (Polynomial.bernoulli n))
          (y : ℂ)) atTop (𝓝 L) :=
  not_tendsto_partial_sums_of_not_bddAbove_norm (not_bddAbove_norm_theorem7 k hx y) L

/-- Higher-order Laplace-series identity for $y > 0$ and $k \in \mathbb{N}$:
$\int_0^\infty \frac{t^{k+1} e^{-y t}}{1 - e^{-t}}\,dt =
(k + 1)! \sum_{n=0}^\infty \frac{1}{(n + y)^{k + 2}}$. -/
theorem theorem7_integral_Ioi_eq_tsum (k : ℕ) {y : ℝ} (hy : 0 < y) :
    ∫ t in Ioi (0 : ℝ), t ^ (k + 1) * Real.exp (-y * t) / (1 - Real.exp (-t)) =
      ((k + 1).factorial : ℝ) * ∑' n : ℕ, 1 / ((n : ℝ) + y) ^ (k + 2) := by
  let F : ℕ → ℝ → ℝ := fun n t ↦ t ^ (k + 1) * Real.exp (-(y + (n : ℝ)) * t)
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioi 0)) := fun n ↦
    integrableOn_Ioi_pow_mul_exp_neg (k + 1) (by positivity : 0 < y + (n : ℝ))
  have hF_eval : ∀ n : ℕ,
      ∫ t in Ioi (0 : ℝ), ‖F n t‖ = ((k + 1).factorial : ℝ) / ((n : ℝ) + y) ^ (k + 2) := fun n ↦ by
    have hnonneg : ∀ t ∈ Ioi (0 : ℝ), ‖F n t‖ = F n t := fun t ht ↦
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.out.le _) (Real.exp_pos _).le)
    rw [setIntegral_congr_fun measurableSet_Ioi hnonneg]
    have h1 := integral_Ioi_pow_mul_exp_neg (k + 1) (by positivity : 0 < y + (n : ℝ))
    dsimp only [F]
    rw [h1]; congr 1; rw [add_comm]
  have hsum_maj : Summable (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖F n t‖) := by
    simp_rw [hF_eval, div_eq_mul_inv, ← one_div]
    exact (summable_one_div_nat_add_pow hy (by omega)).mul_left _
  have htsum_pt : ∀ t ∈ Ioi (0 : ℝ),
      (∑' n : ℕ, F n t) = t ^ (k + 1) * Real.exp (-y * t) / (1 - Real.exp (-t)) := fun t ht ↦ by
    have hfac : ∀ n : ℕ, F n t = (t ^ (k + 1) * Real.exp (-y * t)) * (Real.exp (-t)) ^ n :=
      fun n ↦ by
        dsimp only [F]
        rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
        congr 1; ring_nf
    simp_rw [hfac, tsum_mul_left]
    rw [tsum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith [ht.out])), div_eq_mul_inv]
  have hres := hasSum_integral_of_summable_integral_norm hF_int hsum_maj
  rw [setIntegral_congr_fun measurableSet_Ioi htsum_pt] at hres
  have htsum_eq : (∫ t in Ioi (0 : ℝ), t ^ (k + 1) * Real.exp (-y * t) / (1 - Real.exp (-t))) =
      ∑' n : ℕ, ∫ t in Ioi (0 : ℝ), F n t := hres.tsum_eq.symm
  rw [htsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hnonneg : ∀ t ∈ Ioi (0 : ℝ), ‖F n t‖ = F n t := fun t ht ↦
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.out.le _) (Real.exp_pos _).le)
  have heq : ∫ t in Ioi (0 : ℝ), F n t = ∫ t in Ioi (0 : ℝ), ‖F n t‖ :=
    (setIntegral_congr_fun measurableSet_Ioi hnonneg).symm
  rw [heq, hF_eval, div_eq_mul_inv, one_div]

/-- Exact higher-order Laplace-Hurwitz zeta identity (Theorem 7, Eq. `(6.11)`, `main.tex:906–913`):
for all $k \in \mathbb{N}$ and $y \in (0, 1]$,
$\int_0^\infty \frac{t^{k+1} e^{-y t}}{1 - e^{-t}}\,dt = (k + 1)! \, \zeta(k + 2, y)$. -/
theorem theorem7_integral_Ioi_eq_hurwitzZeta (k : ℕ) {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    ((∫ t in Ioi (0 : ℝ), t ^ (k + 1) * Real.exp (-y * t) / (1 - Real.exp (-t)) : ℝ) : ℂ) =
      ((k + 1).factorial : ℂ) * HurwitzZeta.hurwitzZeta y (k + 2) := by
  have hre : (1 : ℝ) < (((k + 2 : ℕ) : ℂ)).re := by
    rw [Complex.natCast_re]; exact_mod_cast (by omega : 1 < k + 2)
  have hzeta := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := y) ⟨hy.1.le, hy.2⟩ hre
  have hcpx : HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + (y : ℂ)) ^ (((k + 2 : ℕ) : ℂ)))
      ((∑' n : ℕ, 1 / ((n : ℝ) + y) ^ (k + 2) : ℝ) : ℂ) := by
    have h1 :=
      Complex.ofRealCLM.hasSum (summable_one_div_nat_add_pow hy.1 (p := k + 2) (by omega)).hasSum
    refine h1.congr_fun fun n ↦ ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.cpow_natCast]
  rw [theorem7_integral_Ioi_eq_tsum k hy.1, Complex.ofReal_mul, Complex.ofReal_natCast,
    hcpx.unique hzeta]
  congr 2; push_cast; rfl

/-- Exact higher-order Laplace-Hurwitz zeta identity on the full domain $y > 0$ of Theorem 7
(Eq. `(6.11)`, `main.tex:906–913`):
$\int_0^\infty \frac{t^{k+1} e^{-y t}}{1 - e^{-t}}\,dt = (k + 1)! \, \zeta(k + 2, y)$. -/
theorem theorem7_integral_Ioi_eq_hurwitzZeta_of_pos (k : ℕ) {y : ℝ} (hy : 0 < y) :
    ((∫ t in Ioi (0 : ℝ), t ^ (k + 1) * Real.exp (-y * t) / (1 - Real.exp (-t)) : ℝ) : ℂ) =
      ((k + 1).factorial : ℂ) * HurwitzZeta.hurwitzZetaPos y (k + 2) := by
  have hre : (1 : ℝ) < (((k + 2 : ℕ) : ℂ)).re := by
    rw [Complex.natCast_re]; exact_mod_cast (by omega : 1 < k + 2)
  have hzeta := HurwitzZeta.hasSum_hurwitzZetaPos_of_one_lt_re hy hre
  have hcpx : HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + (y : ℂ)) ^ (((k + 2 : ℕ) : ℂ)))
      ((∑' n : ℕ, 1 / ((n : ℝ) + y) ^ (k + 2) : ℝ) : ℂ) := by
    have h1 :=
      Complex.ofRealCLM.hasSum (summable_one_div_nat_add_pow hy (p := k + 2) (by omega)).hasSum
    refine h1.congr_fun fun n ↦ ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.cpow_natCast]
  rw [theorem7_integral_Ioi_eq_tsum k hy, Complex.ofReal_mul, Complex.ofReal_natCast,
    hcpx.unique hzeta]
  congr 2; push_cast; rfl

/-- Convergent finite-interval Laplace expansion for Theorem 7 (Eq. `(6.11)`, `main.tex:906–913`):
for all $k \in \mathbb{N}$, $x, y \in \mathbb{R}$, and $0 < T < 2\pi$,
$\sum_{n=0}^\infty \frac{(-1)^n \frac{\partial^k}{\partial y^k}\{B_n(y - x)\}}{n!}
\int_0^T t^n e^{-x t}\,dt =
\int_0^T \frac{(-1)^{k+1} t^{k+1} e^{-y t}}{e^{-t} - 1}\,dt$. -/
theorem theorem7_truncated_laplace_hasSum (k : ℕ) (x y : ℝ) {T : ℝ} (hT0 : 0 < T)
    (hT : T < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦
      ((-1 : ℂ) ^ n *
        iteratedDeriv k (fun z : ℂ ↦ Polynomial.aeval (z - (x : ℂ)) (Polynomial.bernoulli n))
          (y : ℂ) / (n.factorial : ℂ)) * laplaceTruncTerm n (x : ℂ) T)
      (∫ t in (0 : ℝ)..T,
        (-1 : ℂ) ^ (k + 1) * (t : ℂ) ^ (k + 1) * Complex.exp (-(y : ℂ) * (t : ℂ)) /
          (Complex.exp (-(t : ℂ)) - 1)) := by
  let w : ℂ := (y : ℂ) - (x : ℂ)
  let F : ℕ → ℝ → ℂ := fun n t ↦
    ((-1 : ℂ) ^ n *
      iteratedDeriv k (fun z : ℂ ↦ Polynomial.aeval (z - (x : ℂ)) (Polynomial.bernoulli n))
        (y : ℂ) / (n.factorial : ℂ)) *
      ((t : ℂ) ^ n * Complex.exp (-(x : ℂ) * (t : ℂ)))
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioc 0 T)) := fun n ↦
    (continuous_const.mul ((Complex.continuous_ofReal.pow n).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)))).integrableOn_Ioc
  have hF_shift : ∀ m : ℕ, ∀ t : ℝ,
      F (m + k) t =
        ((-1 : ℂ) ^ k * (t : ℂ) ^ k * Complex.exp (-(x : ℂ) * (t : ℂ))) *
          (Polynomial.aeval w (Polynomial.bernoulli m) * (-(t : ℂ)) ^ m / (m.factorial : ℂ)) := by
    intro m t
    dsimp only [F, w]
    rw [iteratedDeriv_bernoulli_aeval_sub, ite_eq_left (Nat.le_add_left k m), Nat.add_sub_cancel]
    have hdesc : (m.factorial : ℂ) * (Nat.descFactorial (m + k) k : ℂ) =
        ((m + k).factorial : ℂ) := by
      have hnat := Nat.factorial_mul_descFactorial (Nat.le_add_left k m)
      rw [Nat.add_sub_cancel] at hnat
      exact_mod_cast hnat
    have hfm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfmk : ((m + k).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + k))
    rw [pow_add, neg_pow]
    field_simp [hfm, hfmk]
    rw [← hdesc]
    ring
  have hF_zero : ∀ n : ℕ, n < k → F n = 0 := fun n hn ↦ by
    ext t
    dsimp only [F]
    rw [iteratedDeriv_bernoulli_aeval_sub, ite_eq_right (Nat.not_le.mpr hn)]
    simp
  have hsum_maj : Summable (fun n : ℕ ↦ ∫ t in Ioc (0 : ℝ) T, ‖F n t‖) := by
    rw [← summable_nat_add_iff k]
    have hT_lt : ‖(T : ℂ)‖ < 2 * Real.pi := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]; exact hT
    let C : ℝ := T * (T ^ k * Real.exp (|x| * T))
    have hbase := (Bernoulli.summable_norm_aeval_bernoulli_mul_pow_div_factorial w hT_lt).mul_left C
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) hbase
    have hpt_le : ∀ t ∈ Ioc (0 : ℝ) T,
        ‖F (m + k) t‖ ≤
          (T ^ k * Real.exp (|x| * T)) *
            ‖Polynomial.aeval w (Polynomial.bernoulli m) * (T : ℂ) ^ m /
              (m.factorial : ℂ)‖ := fun t hu ↦ by
      rw [hF_shift m t]
      have ht_norm : ‖(t : ℂ)‖ = t := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu.1]
      have hT_norm : ‖(T : ℂ)‖ = T := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]
      have hexp_le : ‖Complex.exp (-(x : ℂ) * (t : ℂ))‖ ≤ Real.exp (|x| * T) := by
        rw [Complex.norm_exp, Real.exp_le_exp]
        have hre : (-(x : ℂ) * (t : ℂ)).re = -x * t := by simp
        rw [hre]
        calc -x * t
          _ ≤ |x| * t := mul_le_mul_of_nonneg_right (neg_le_abs x) hu.1.le
          _ ≤ |x| * T := mul_le_mul_of_nonneg_left hu.2 (abs_nonneg x)
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
        ht_norm, norm_div, norm_mul, norm_pow, norm_neg, ht_norm, Complex.norm_natCast, norm_div,
        norm_mul, norm_pow, hT_norm, Complex.norm_natCast]
      have h1 : t ^ k * ‖Complex.exp (-(x : ℂ) * (t : ℂ))‖ ≤ T ^ k * Real.exp (|x| * T) :=
        mul_le_mul (pow_le_pow_left₀ hu.1.le hu.2 k) hexp_le (norm_nonneg _)
          (pow_nonneg hT0.le k)
      have h2 : ‖Polynomial.aeval w (Polynomial.bernoulli m)‖ * t ^ m / (m.factorial : ℝ) ≤
          ‖Polynomial.aeval w (Polynomial.bernoulli m)‖ * T ^ m / (m.factorial : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1.le hu.2 m) (norm_nonneg _))
          (Nat.cast_nonneg _)
      have h2_nonneg : 0 ≤ ‖Polynomial.aeval w (Polynomial.bernoulli m)‖ * t ^ m /
          (m.factorial : ℝ) :=
        div_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hu.1.le m)) (Nat.cast_nonneg _)
      exact mul_le_mul h1 h2 h2_nonneg
        (mul_nonneg (pow_nonneg hT0.le k) (Real.exp_pos _).le)
    calc ∫ t in Ioc (0 : ℝ) T, ‖F (m + k) t‖
      _ ≤ ∫ _ in Ioc (0 : ℝ) T,
            (T ^ k * Real.exp (|x| * T)) *
              ‖Polynomial.aeval w (Polynomial.bernoulli m) * (T : ℂ) ^ m /
                (m.factorial : ℂ)‖ :=
          setIntegral_mono_on (hF_int (m + k)).norm
            (continuous_const.integrableOn_Ioc) measurableSet_Ioc hpt_le
      _ = C * ‖Polynomial.aeval w (Polynomial.bernoulli m) * (T : ℂ) ^ m /
            (m.factorial : ℂ)‖ := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hT0.le, smul_eq_mul]
          dsimp only [C]; ring
  have htsum_pt : ∀ t ∈ Ioc (0 : ℝ) T,
      (∑' n : ℕ, F n t) =
        (-1 : ℂ) ^ (k + 1) * (t : ℂ) ^ (k + 1) * Complex.exp (-(y : ℂ) * (t : ℂ)) /
          (Complex.exp (-(t : ℂ)) - 1) := fun t hu ↦ by
    have hlt : ‖-(t : ℂ)‖ < 2 * Real.pi := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu.1]
      exact lt_of_le_of_lt hu.2 hT
    have hsum_shift : Summable (fun m : ℕ ↦ F (m + k) t) := by
      have hgen := ((Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial w hlt).mul_left
        ((-1 : ℂ) ^ k * (t : ℂ) ^ k * Complex.exp (-(x : ℂ) * (t : ℂ)))).summable
      refine hgen.congr fun m ↦ (hF_shift m t).symm
    have hsum_F : Summable (fun n : ℕ ↦ F n t) := (summable_nat_add_iff k).mp hsum_shift
    have hsplit := hsum_F.sum_add_tsum_nat_add k
    have hzero_sum : ∑ i ∈ Finset.range k, F i t = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hF_zero i (Finset.mem_range.mp hi)]; rfl
    rw [← hsplit, hzero_sum, zero_add]
    have hgen := (Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial w hlt).mul_left
      ((-1 : ℂ) ^ k * (t : ℂ) ^ k * Complex.exp (-(x : ℂ) * (t : ℂ)))
    have hrew : (fun m : ℕ ↦
        ((-1 : ℂ) ^ k * (t : ℂ) ^ k * Complex.exp (-(x : ℂ) * (t : ℂ))) *
          (Polynomial.aeval w (Polynomial.bernoulli m) * (-(t : ℂ)) ^ m / (m.factorial : ℂ))) =
        fun m : ℕ ↦ F (m + k) t := by
      ext m; exact (hF_shift m t).symm
    rw [hrew] at hgen
    rw [hgen.tsum_eq]
    have hne : -(t : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hu.1.ne')
    rw [Bernoulli.bernoulliGenKernel_of_ne_zero w hne]
    have hden : Complex.exp (-(t : ℂ)) - 1 ≠ 0 :=
      Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi hne hlt
    field_simp [hden]
    have hexp_merge : Complex.exp (-((x : ℂ) * (t : ℂ))) * Complex.exp (-((t : ℂ) * w)) =
        Complex.exp (-(y : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [w]; ring
    calc -((-1 : ℂ) ^ k * ↑t ^ k * ↑t * Complex.exp (-(↑x * ↑t)) * Complex.exp (-(↑t * w)))
      _ = -((-1 : ℂ) ^ k * ↑t ^ k * ↑t *
            (Complex.exp (-(↑x * ↑t)) * Complex.exp (-(↑t * w)))) := by ring
      _ = -((-1 : ℂ) ^ k * ↑t ^ k * ↑t * Complex.exp (-↑y * ↑t)) := by rw [hexp_merge]
      _ = (-1 : ℂ) ^ (k + 1) * ↑t ^ (k + 1) * Complex.exp (-(↑t * ↑y)) := by
          rw [neg_mul, mul_comm (y : ℂ) (t : ℂ), pow_succ (-1 : ℂ), pow_succ (t : ℂ)]; ring
  refine (hasSum_intervalIntegral_of_summable_Ioc hT0 F _ hF_int hsum_maj htsum_pt).congr_fun
    fun n ↦ ?_
  dsimp only [F]
  rw [intervalIntegral.integral_const_mul, laplaceTruncTerm_def]

end Theorem7

end Papers.arxiv_2406_08503
