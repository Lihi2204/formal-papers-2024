module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Generalized Hermite Polynomials and Partial Matchings

Formalizes the generalized probabilist's Hermite polynomials $h_k(x; \sigma^2)$, their Gaussian
orthogonality, and partial/perfect matching counts from Section 2 (`prelims.tex`) of Jones and
Pesenti, *"Fourier Analysis of Iterative Algorithms"* (`arXiv:2404.07881v2`).

## Main definitions

- `genHermitePoly`, `mvGenHermite`
- `PartialMatching`, `PerfectMatching`

## Main results

- `integral_eval_genHermitePoly_mul`, `integral_prod_genHermitePoly_mul`, `mem_span_mvGenHermite`
- `integral_pow_gaussianReal_eq_card_perfectMatching` (Lemma `lem:gaussian-moments`)
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial Finset Set
open scoped ENNReal NNReal Nat Topology BigOperators Matrix

namespace Papers.arxiv_2404_07881

/-! ### Section 1: Generalized Probabilist's Hermite Polynomials -/

section GenHermite

/-- The generalized (probabilist's) Hermite polynomial $h_k(x; v)$ of degree $k$ with variance
parameter $v \in \mathbb{R}$, defined recursively by $h_0(x; v) = 1$ and
$h_{k+1}(x; v) = x h_k(x; v) - v h_k'(x; v)$ (`prelims.tex`, Section 2). -/
noncomputable def genHermitePoly : ℕ → ℝ → ℝ[X]
  | 0, _ => 1
  | k + 1, v => X * genHermitePoly k v - C v * derivative (genHermitePoly k v)

@[simp]
theorem genHermitePoly_zero (v : ℝ) : genHermitePoly 0 v = 1 := by rfl

@[simp]
theorem genHermitePoly_succ (k : ℕ) (v : ℝ) :
    genHermitePoly (k + 1) v = X * genHermitePoly k v - C v * derivative (genHermitePoly k v) := by
  rfl

theorem genHermitePoly_one (v : ℝ) : genHermitePoly 1 v = X := by
  simp [genHermitePoly]

theorem genHermitePoly_two (v : ℝ) : genHermitePoly 2 v = X ^ 2 - C v := by
  simp [genHermitePoly, sq]

/-- Lowering (derivative) identity: $\frac{d}{dx} h_{k+1}(x; v) = (k + 1) h_k(x; v)$. -/
theorem derivative_genHermitePoly_succ (k : ℕ) (v : ℝ) :
    derivative (genHermitePoly (k + 1) v) = ((k + 1 : ℕ) : ℝ) • genHermitePoly k v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [genHermitePoly_succ (k + 1) v, derivative_sub, derivative_mul, derivative_X, one_mul,
      derivative_C_mul, ih, derivative_smul, mul_smul_comm ((k + 1 : ℕ) : ℝ) X,
      mul_smul_comm ((k + 1 : ℕ) : ℝ) (C v), add_sub_assoc, ← smul_sub,
      ← genHermitePoly_succ k v]
    have h1 : genHermitePoly (k + 1) v + ((k + 1 : ℕ) : ℝ) • genHermitePoly (k + 1) v =
        (1 + ((k + 1 : ℕ) : ℝ)) • genHermitePoly (k + 1) v := by
      rw [add_smul, one_smul]
    rw [h1]
    congr 1
    push_cast
    ring

@[simp]
theorem derivative_genHermitePoly (k : ℕ) (v : ℝ) :
    derivative (genHermitePoly k v) = (k : ℝ) • genHermitePoly (k - 1) v := by
  cases k with
  | zero => simp
  | succ k => simpa using derivative_genHermitePoly_succ k v

/-- Three-term recurrence: $h_{k+2}(x; v) = x h_{k+1}(x; v) - (k + 1) v h_k(x; v)$. -/
theorem genHermitePoly_add_two (k : ℕ) (v : ℝ) :
    genHermitePoly (k + 2) v =
      X * genHermitePoly (k + 1) v - ((k + 1 : ℕ) : ℝ) • (C v * genHermitePoly k v) := by
  rw [genHermitePoly_succ (k + 1) v, derivative_genHermitePoly_succ]
  ext n
  simp [smul_eq_mul, mul_left_comm, mul_comm]

theorem genHermitePoly_monic (k : ℕ) (v : ℝ) : (genHermitePoly k v).Monic := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hv : v = 0
    · subst hv
      rw [genHermitePoly_succ]
      simpa using monic_X.mul ih
    · rw [genHermitePoly_succ]
      have hdeg_lt : (C v * derivative (genHermitePoly k v)).degree <
          (X * genHermitePoly k v).degree := by
        rw [degree_C_mul hv, degree_mul, degree_X, add_comm]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · rw [genHermitePoly_zero, derivative_one, degree_zero, degree_one]
          exact WithBot.bot_lt_coe 1
        · exact (degree_derivative_lt ih.ne_zero).trans
            (by rw [degree_eq_natDegree ih.ne_zero]
                exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
      exact (monic_X.mul ih).sub_of_left hdeg_lt

@[simp]
theorem natDegree_genHermitePoly (k : ℕ) (v : ℝ) : (genHermitePoly k v).natDegree = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hv : v = 0
    · subst hv
      rw [genHermitePoly_succ]
      simp [natDegree_mul X_ne_zero (genHermitePoly_monic k 0).ne_zero, ih, add_comm]
    · rw [genHermitePoly_succ]
      have hdeg_lt : (C v * derivative (genHermitePoly k v)).degree <
          (X * genHermitePoly k v).degree := by
        rw [degree_C_mul hv, degree_mul, degree_X,
          degree_eq_natDegree (genHermitePoly_monic k v).ne_zero, ih, add_comm]
        exact (degree_derivative_lt (genHermitePoly_monic k v).ne_zero).trans
          (by rw [degree_eq_natDegree (genHermitePoly_monic k v).ne_zero, ih]
              exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k))
      rw [natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hdeg_lt),
        natDegree_mul X_ne_zero (genHermitePoly_monic k v).ne_zero, natDegree_X, ih, add_comm]

/-- Scaling relation with the standard probabilist's Hermite polynomial:
$h_k(x; \sigma^2) = \sigma^k H_k(x / \sigma)$ for $\sigma > 0$. -/
theorem eval_genHermitePoly_sq (k : ℕ) (σ x : ℝ) (hσ : 0 < σ) :
    (genHermitePoly k (σ ^ 2)).eval x = σ ^ k * aeval (x / σ) (Polynomial.hermite k) := by
  induction k using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · simp only [zero_add, genHermitePoly_succ, genHermitePoly_zero, mul_one, map_pow,
        derivative_one, mul_zero, sub_zero, eval_X, pow_one, hermite_succ, hermite_zero,
        eq_intCast, Int.cast_one, aeval_X]
      exact (mul_div_cancel₀ x hσ.ne').symm
    · simp only [genHermitePoly_succ (k + 1) (σ ^ 2), eval_sub, eval_mul, eval_X, eval_C,
        derivative_genHermitePoly_succ, eval_smul, smul_eq_mul, ih (k + 1) (by omega) x,
        ih k (by omega) x]
      rw [Polynomial.hermite_add_two, map_sub, map_mul, aeval_X, map_nsmul, nsmul_eq_mul]
      have hdiv : x / σ * σ = x := div_mul_cancel₀ x hσ.ne'
      calc x * (σ ^ (k + 1) * aeval (x / σ) (hermite (k + 1))) -
            σ ^ 2 * (((k + 1 : ℕ) : ℝ) * (σ ^ k * aeval (x / σ) (hermite k)))
        _ = (x / σ * σ) * (σ ^ (k + 1) * aeval (x / σ) (hermite (k + 1))) -
              σ ^ (k + 2) * (((k + 1 : ℕ) : ℝ) * aeval (x / σ) (hermite k)) := by
            rw [hdiv]; ring
        _ = σ ^ (k + 2) * (x / σ * aeval (x / σ) (hermite (k + 1)) -
              ((k + 1 : ℕ) : ℝ) * aeval (x / σ) (hermite k)) := by ring

/-- At variance $v = 1$, `genHermitePoly k 1` agrees with `TauCeti.hermiteℝ k`. -/
theorem genHermitePoly_one_eq_hermiteℝ (k : ℕ) : genHermitePoly k 1 = TauCeti.hermiteℝ k := by
  apply Polynomial.funext
  intro x
  rw [TauCeti.eval_hermiteℝ]
  have h1 : (genHermitePoly k ((1 : ℝ) ^ 2)).eval x =
      (1 : ℝ) ^ k * aeval (x / 1) (Polynomial.hermite k) :=
    eval_genHermitePoly_sq k 1 x zero_lt_one
  simpa using h1

theorem integrable_pow_gaussianReal_var (n : ℕ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ n) (gaussianReal 0 v) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hm := memLp_id_gaussianReal' (μ := 0) (v := v) n (ENNReal.coe_ne_top)
    have hnorm : Integrable (fun x : ℝ ↦ ‖x‖ ^ n) (gaussianReal 0 v) := by
      simpa using hm.integrable_norm_rpow (Nat.cast_ne_zero.mpr hn) ENNReal.coe_ne_top
    refine hnorm.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    simp

private lemma integrable_eval_polynomial_gaussianReal (p : ℝ[X]) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ p.eval x) (gaussianReal 0 v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    exact (hp.add hq).congr (ae_of_all _ fun x ↦ (eval_add).symm)
  | monomial n c =>
    simpa [eval_monomial] using (integrable_pow_gaussianReal_var n v).const_mul c

/-- Gaussian integration-by-parts recursion for $h_{k+1}(\cdot; v)$ against any polynomial
under $\mathcal{N}(0, v)$ (including the degenerate case $v = 0$). -/
theorem integral_eval_genHermitePoly_succ_mul (k : ℕ) (v : ℝ≥0) (p : ℝ[X]) :
    ∫ x, (genHermitePoly (k + 1) v).eval x * p.eval x ∂(gaussianReal 0 v) =
      (v : ℝ) * ∫ x, (genHermitePoly k v).eval x * (derivative p).eval x ∂(gaussianReal 0 v) := by
  let f : ℝ → ℝ := fun x ↦ (genHermitePoly k v).eval x * p.eval x
  have hf_diff : Differentiable ℝ f :=
    (genHermitePoly k v).differentiable.mul p.differentiable
  have hf_deriv : deriv f = fun x ↦
      (derivative (genHermitePoly k v)).eval x * p.eval x +
        (genHermitePoly k v).eval x * (derivative p).eval x := by
    ext x
    exact (((genHermitePoly k v).hasDerivAt x).mul (p.hasDerivAt x)).deriv
  have hxf_int : Integrable (fun x ↦ (x - 0) * f x) (gaussianReal 0 v) := by
    have heq : (fun x : ℝ ↦ (x - 0) * f x) =
        fun x ↦ (X * genHermitePoly k v * p).eval x := by
      ext x; simp [f, mul_assoc]
    rw [heq]
    exact integrable_eval_polynomial_gaussianReal _ v
  have ht1 : Integrable (fun x ↦ (derivative (genHermitePoly k v)).eval x * p.eval x)
      (gaussianReal 0 v) :=
    (integrable_eval_polynomial_gaussianReal (derivative (genHermitePoly k v) * p) v).congr
      (ae_of_all _ fun x ↦ eval_mul)
  have ht2 : Integrable (fun x ↦ (genHermitePoly k v).eval x * (derivative p).eval x)
      (gaussianReal 0 v) :=
    (integrable_eval_polynomial_gaussianReal (genHermitePoly k v * derivative p) v).congr
      (ae_of_all _ fun x ↦ eval_mul)
  have hdf_int : Integrable (deriv f) (gaussianReal 0 v) := by
    rw [hf_deriv]
    exact ht1.add ht2
  have hstein := TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal
    0 v f hf_diff hxf_int hdf_int
  simp only [sub_zero, hf_deriv] at hstein
  rw [integral_add ht1 ht2, mul_add] at hstein
  have hsub : (fun x ↦ (genHermitePoly (k + 1) v).eval x * p.eval x) =
      fun x ↦ x * f x - (v : ℝ) * ((derivative (genHermitePoly k v)).eval x * p.eval x) := by
    ext x
    simp only [genHermitePoly_succ, eval_sub, eval_mul, eval_X, eval_C, f]
    ring
  have hxf_int' : Integrable (fun x ↦ x * f x) (gaussianReal 0 v) := by
    simpa using hxf_int
  rw [hsub, integral_sub hxf_int' (ht1.const_mul (v : ℝ)), integral_const_mul, hstein]
  ring

/-- $h_k(X; v)$ is orthogonal to all polynomials of degree strictly less than $k$ under
$X \sim \mathcal{N}(0, v)$. -/
theorem integral_eval_genHermitePoly_mul_of_natDegree_lt (k : ℕ) (v : ℝ≥0) (p : ℝ[X])
    (hp : p.natDegree < k) :
    ∫ x, (genHermitePoly k v).eval x * p.eval x ∂(gaussianReal 0 v) = 0 := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    rw [integral_eval_genHermitePoly_succ_mul]
    rcases eq_or_ne (derivative p) 0 with hdp | hdp
    · simp [hdp]
    · have hp_deg : p.natDegree ≠ 0 := by
        intro h0
        exact hdp (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, derivative_C])
      have hdeg : (derivative p).natDegree < k :=
        lt_of_lt_of_le (natDegree_derivative_lt hp_deg) (Nat.lt_succ_iff.mp hp)
      rw [ih (derivative p) hdeg, mul_zero]

/-- $L^2(\mathcal{N}(0, v))$ squared norm: $\mathbb{E}[h_k(Z; v)^2] = k! \, v^k$. -/
theorem integral_eval_genHermitePoly_mul_self (k : ℕ) (v : ℝ≥0) :
    ∫ x, (genHermitePoly k v).eval x * (genHermitePoly k v).eval x ∂(gaussianReal 0 v) =
      (k.factorial : ℝ) * (v : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [integral_eval_genHermitePoly_succ_mul, derivative_genHermitePoly_succ]
    simp only [eval_smul, smul_eq_mul]
    have hmul : (fun x ↦ (genHermitePoly k v).eval x *
        (((k + 1 : ℕ) : ℝ) * (genHermitePoly k v).eval x)) =
        fun x ↦ ((k + 1 : ℕ) : ℝ) *
          ((genHermitePoly k v).eval x * (genHermitePoly k v).eval x) := by
      ext x; ring
    rw [hmul, integral_const_mul, ih, Nat.factorial_succ]
    push_cast
    ring

/-- Full orthogonality relation for $h_m(\cdot; v)$ and $h_n(\cdot; v)$ under
$\mathcal{N}(0, v)$: $\mathbb{E}[h_m(Z; v) h_n(Z; v)] = \delta_{mn} \, n! \, v^n$. -/
theorem integral_eval_genHermitePoly_mul (m n : ℕ) (v : ℝ≥0) :
    ∫ x, (genHermitePoly m v).eval x * (genHermitePoly n v).eval x ∂(gaussianReal 0 v) =
      if m = n then (n.factorial : ℝ) * (v : ℝ) ^ n else 0 := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · simp only [hlt.ne, ite_false]
    have heq : (fun x ↦ (genHermitePoly m v).eval x * (genHermitePoly n v).eval x) =
        fun x ↦ (genHermitePoly n v).eval x * (genHermitePoly m v).eval x := by
      ext x; ring
    rw [heq]
    exact integral_eval_genHermitePoly_mul_of_natDegree_lt n v (genHermitePoly m v)
      (by simpa using hlt)
  · simp only [ite_true, integral_eval_genHermitePoly_mul_self]
  · simp only [hgt.ne', ite_false]
    exact integral_eval_genHermitePoly_mul_of_natDegree_lt m v (genHermitePoly n v)
      (by simpa using hgt)

/-- Multivariate orthogonality of product Hermite polynomials under independent centered Gaussians
$Z_i \sim \mathcal{N}(0, v_i)$ (`prelims.tex`, Section 2). -/
theorem integral_prod_genHermitePoly_mul {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (a b : ι → ℕ) :
    ∫ x : ι → ℝ,
      (∏ i : ι, (genHermitePoly (a i) (v i)).eval (x i)) *
        (∏ i : ι, (genHermitePoly (b i) (v i)).eval (x i))
      ∂(Measure.pi fun i ↦ gaussianReal 0 (v i)) =
      if a = b then ∏ i : ι, ((a i).factorial : ℝ) * (v i : ℝ) ^ (a i) else 0 := by
  have hprod : (fun x : ι → ℝ ↦
      (∏ i : ι, (genHermitePoly (a i) (v i)).eval (x i)) *
        (∏ i : ι, (genHermitePoly (b i) (v i)).eval (x i))) =
      fun x : ι → ℝ ↦
        ∏ i : ι, ((genHermitePoly (a i) (v i)).eval (x i) *
          (genHermitePoly (b i) (v i)).eval (x i)) := by
    ext x; rw [← Finset.prod_mul_distrib]
  classical
  rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun i t ↦ (genHermitePoly (a i) (v i)).eval t * (genHermitePoly (b i) (v i)).eval t)]
  simp_rw [integral_eval_genHermitePoly_mul]
  split_ifs with hab
  · subst hab
    simp
  · have hex : ∃ i : ι, a i ≠ b i := by
      by_contra hall
      push Not at hall
      exact hab (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    split_ifs with h0
    · exact False.elim (hi₀ h0)
    · rfl

/-- Multivariate generalized Hermite polynomial $\prod_{i \in \iota} h_{a_i}(X_i; v_i)$ in
`MvPolynomial ι ℝ`. -/
noncomputable def mvGenHermite {ι : Type*} [Fintype ι] (v : ι → ℝ) (a : ι → ℕ) :
    MvPolynomial ι ℝ :=
  ∏ i : ι, Polynomial.aeval (MvPolynomial.X i) (genHermitePoly (a i) (v i))

@[simp]
theorem eval_mvGenHermite {ι : Type*} [Fintype ι] (v : ι → ℝ) (a : ι → ℕ) (x : ι → ℝ) :
    MvPolynomial.eval x (mvGenHermite v a) =
      ∏ i : ι, (genHermitePoly (a i) (v i)).eval (x i) := by
  simp only [mvGenHermite, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
  simp [MvPolynomial.eval_X]

private lemma mem_span_genHermitePoly (v : ℝ) (p : ℝ[X]) :
    p ∈ Submodule.span ℝ (Set.range (fun k : ℕ ↦ genHermitePoly k v)) := by
  suffices h : ∀ d : ℕ, ∀ q : ℝ[X], q.natDegree ≤ d →
      q ∈ Submodule.span ℝ (Set.range (fun k : ℕ ↦ genHermitePoly k v)) from
    h p.natDegree p le_rfl
  intro d
  induction d with
  | zero =>
    intro q hq
    rw [Nat.le_zero] at hq
    have hq_const : q = q.coeff 0 • genHermitePoly 0 v := by
      rw [genHermitePoly_zero, Algebra.smul_def, mul_one, Polynomial.eq_C_of_natDegree_eq_zero hq]
      simp
    rw [hq_const]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  | succ d ih =>
    intro q hq
    rcases lt_or_eq_of_le hq with hlt | heq
    · exact ih q (Nat.lt_succ_iff.mp hlt)
    · let p₁ : ℝ[X] := q.leadingCoeff • genHermitePoly (d + 1) v
      let r : ℝ[X] := q - p₁
      have hr_deg : r.natDegree ≤ d := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro m hm
        simp only [r, p₁, coeff_sub, Polynomial.smul_eq_C_mul, coeff_C_mul]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with heqm | hgt
        · rw [← heqm, Nat.succ_eq_add_one]
          have hlc_h : (genHermitePoly (d + 1) v).coeff (d + 1) = 1 := by
            have := (genHermitePoly_monic (d + 1) v).leadingCoeff
            rwa [Polynomial.leadingCoeff, natDegree_genHermitePoly] at this
          rw [hlc_h, mul_one, ← heq, ← Polynomial.leadingCoeff, sub_self]
        · have hq0 : q.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hh0 : (genHermitePoly (d + 1) v).coeff m = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_genHermitePoly]; exact hgt)
          rw [hq0, hh0, mul_zero, sub_zero]
      have hq_eq : q = r + q.leadingCoeff • genHermitePoly (d + 1) v :=
        (sub_add_cancel q p₁).symm
      rw [hq_eq]
      exact Submodule.add_mem _ (ih r hr_deg)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨d + 1, rfl⟩))

/-- The multivariate generalized Hermite polynomials span all polynomials in `MvPolynomial ι ℝ`
(`prelims.tex`, Section 2). -/
theorem mem_span_mvGenHermite {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (P : MvPolynomial ι ℝ) :
    P ∈ Submodule.span ℝ (Set.range (mvGenHermite v)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hc : MvPolynomial.C c = c • mvGenHermite v 0 := by
      simp [mvGenHermite, Algebra.smul_def]
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  | add P Q hP hQ => exact Submodule.add_mem _ hP hQ
  | mul_X P i hP =>
    suffices hmul : ∀ a : ι → ℕ, mvGenHermite v a * MvPolynomial.X i ∈
        Submodule.span ℝ (Set.range (mvGenHermite v)) by
      have hlin : P * MvPolynomial.X i ∈ Submodule.span ℝ (Set.range (mvGenHermite v)) := by
        refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
          (fun x y _ _ hx hy ↦ by rw [add_mul]; exact Submodule.add_mem _ hx hy)
          (fun c x _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx) hP
        obtain ⟨a, rfl⟩ := hy
        exact hmul a
      exact hlin
    intro a
    let Xi : MvPolynomial ι ℝ := MvPolynomial.X i
    have hX_poly : Polynomial.X * genHermitePoly (a i) (v i) ∈
        Submodule.span ℝ (Set.range (fun k : ℕ ↦ genHermitePoly k (v i))) :=
      mem_span_genHermitePoly (v i) _
    have hX_mv : Polynomial.aeval Xi (Polynomial.X * genHermitePoly (a i) (v i)) ∈
        Submodule.span ℝ (Set.range (fun k : ℕ ↦
          Polynomial.aeval Xi (genHermitePoly k (v i)))) := by
      have hmap := Submodule.mem_map_of_mem
        (f := (Polynomial.aeval Xi).toLinearMap) hX_poly
      rwa [Submodule.map_span, ← Set.range_comp] at hmap
    let rest : MvPolynomial ι ℝ :=
      ∏ j ∈ Finset.univ.erase i, Polynomial.aeval (MvPolynomial.X j) (genHermitePoly (a j) (v j))
    have hsplit : mvGenHermite v a * MvPolynomial.X i =
        rest * Polynomial.aeval (MvPolynomial.X i) (Polynomial.X * genHermitePoly (a i) (v i)) := by
      simp only [mvGenHermite, map_mul, Polynomial.aeval_X]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      ring
    rw [hsplit]
    have hmul_rest : (rest : MvPolynomial ι ℝ) •
        Polynomial.aeval Xi (Polynomial.X * genHermitePoly (a i) (v i)) ∈
        Submodule.span ℝ (Set.range (mvGenHermite v)) := by
      refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [smul_add]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx ↦ by rw [smul_comm]; exact Submodule.smul_mem _ c hx) hX_mv
      obtain ⟨k, rfl⟩ := hy
      have heq : rest * Polynomial.aeval Xi (genHermitePoly k (v i)) =
          mvGenHermite v (Function.update a i k) := by
        simp only [mvGenHermite, Xi]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [Function.update_self, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      change rest * Polynomial.aeval Xi (genHermitePoly k (v i)) ∈
        Submodule.span ℝ (Set.range (mvGenHermite v))
      rw [heq]
      exact Submodule.subset_span ⟨Function.update a i k, rfl⟩
    exact hmul_rest

end GenHermite

/-! ### Section 2: Partial, Perfect, and Block Matchings -/

section Matchings

/-- A partial matching on a finite ground set $S$, represented as a set of pairwise disjoint
2-element subsets of $S$ (`prelims.tex`, Section 2, $\mathcal{M}(k)$). -/
@[ext]
structure PartialMatching {α : Type*} [DecidableEq α] (S : Finset α) where
  /-- The set of 2-element matching edges. -/
  edges : Finset (Finset α)
  subset_ground : ∀ e ∈ edges, e ⊆ S
  card_eq_two : ∀ e ∈ edges, e.card = 2
  disjoint_edges : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁ ≠ e₂ → Disjoint e₁ e₂

instance {α : Type*} [DecidableEq α] (S : Finset α) : DecidableEq (PartialMatching S) :=
  fun M₁ M₂ ↦ decidable_of_iff (M₁.edges = M₂.edges) PartialMatching.ext_iff.symm

instance {α : Type*} [DecidableEq α] (S : Finset α) : Fintype (PartialMatching S) :=
  Fintype.ofInjective
    (fun M : PartialMatching S ↦
      (⟨M.edges, Finset.mem_powerset.mpr fun e he ↦
        Finset.mem_powerset.mpr (M.subset_ground e he)⟩ : ↥(S.powerset.powerset)))
    fun _ _ h ↦ PartialMatching.ext (Subtype.ext_iff.mp h)

/-- The empty partial matching on $S$. -/
def PartialMatching.empty {α : Type*} [DecidableEq α] (S : Finset α) : PartialMatching S where
  edges := ∅
  subset_ground := by simp
  card_eq_two := by simp
  disjoint_edges := by simp

@[simp]
theorem PartialMatching.edges_empty {α : Type*} [DecidableEq α] (S : Finset α) :
    (PartialMatching.empty S).edges = ∅ := by rfl

/-- The set of vertices covered by a partial matching $M$. -/
@[expose] def PartialMatching.covered {α : Type*} [DecidableEq α] {S : Finset α}
    (M : PartialMatching S) : Finset α :=
  M.edges.biUnion id

theorem PartialMatching.covered_eq {α : Type*} [DecidableEq α] {S : Finset α}
    (M : PartialMatching S) : M.covered = M.edges.biUnion id := rfl

theorem PartialMatching.covered_subset {α : Type*} [DecidableEq α] {S : Finset α}
    (M : PartialMatching S) : M.covered ⊆ S :=
  Finset.biUnion_subset.mpr M.subset_ground

theorem PartialMatching.card_covered {α : Type*} [DecidableEq α] {S : Finset α}
    (M : PartialMatching S) : M.covered.card = 2 * M.edges.card := by
  change (M.edges.biUnion fun e ↦ e).card = 2 * M.edges.card
  rw [Finset.card_biUnion (fun e₁ he₁ e₂ he₂ hne ↦ M.disjoint_edges e₁ he₁ e₂ he₂ hne)]
  rw [Finset.sum_congr rfl fun e he ↦ M.card_eq_two e he, Finset.sum_const, smul_eq_mul, mul_comm]

theorem PartialMatching.two_mul_card_le {α : Type*} [DecidableEq α] {S : Finset α}
    (M : PartialMatching S) : 2 * M.edges.card ≤ S.card := by
  rw [← M.card_covered]
  exact Finset.card_le_card M.covered_subset

theorem PartialMatching.covered_eq_of_card {α : Type*} [DecidableEq α] {S : Finset α}
    (M : PartialMatching S) (h : S.card ≤ 2 * M.edges.card) : M.covered = S :=
  Finset.eq_of_subset_of_card_le M.covered_subset (by rw [M.card_covered]; exact h)

/-- Lifting an embedding `α ↪ β` to an embedding `Finset α ↪ Finset β`. -/
@[expose] def finsetMapEmb {α β : Type*} (f : α ↪ β) : Finset α ↪ Finset β where
  toFun e := e.map f
  inj' e₁ e₂ h := Finset.ext fun x ↦ by
    simpa using Finset.ext_iff.mp h (f x)

@[simp]
theorem finsetMapEmb_apply {α β : Type*} (f : α ↪ β) (e : Finset α) :
    finsetMapEmb f e = e.map f := rfl

/-- Transporting a partial matching along an embedding into a target ground set. -/
@[expose] def PartialMatching.mapEmb {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} (f : α ↪ β) (hf : S.map f ⊆ T)
    (M : PartialMatching S) : PartialMatching T where
  edges := M.edges.map (finsetMapEmb f)
  subset_ground := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp he'
    rw [finsetMapEmb_apply]
    exact (Finset.map_subset_map.mpr (M.subset_ground e he)).trans hf
  card_eq_two := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp he'
    rw [finsetMapEmb_apply, Finset.card_map, M.card_eq_two e he]
  disjoint_edges := by
    intro e₁' he₁' e₂' he₂' hne
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_map.mp he₁'
    obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_map.mp he₂'
    have hne12 : e₁ ≠ e₂ := fun h ↦ hne (by subst h; rfl)
    rw [finsetMapEmb_apply, finsetMapEmb_apply, Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨y₂, hy₂, h_eq⟩ := Finset.mem_map.mp hx₂
    have hy : y₂ = y₁ := f.injective h_eq
    subst hy
    exact Finset.disjoint_left.mp (M.disjoint_edges e₁ he₁ e₂ he₂ hne12) hy₁ hy₂

theorem PartialMatching.mapEmb_edges {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} (f : α ↪ β) (hf : S.map f ⊆ T)
    (M : PartialMatching S) : (M.mapEmb f hf).edges = M.edges.map (finsetMapEmb f) := rfl

@[simp]
theorem PartialMatching.card_mapEmb {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} (f : α ↪ β) (hf : S.map f ⊆ T) (M : PartialMatching S) :
    (M.mapEmb f hf).edges.card = M.edges.card := by
  rw [M.mapEmb_edges, Finset.card_map]

@[simp]
theorem PartialMatching.mem_mapEmb {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} (f : α ↪ β) (hf : S.map f ⊆ T)
    (M : PartialMatching S) (e : Finset β) :
    e ∈ (M.mapEmb f hf).edges ↔ ∃ e₀ ∈ M.edges, e₀.map f = e := by
  rw [M.mapEmb_edges, Finset.mem_map]
  simp [finsetMapEmb_apply]

/-- Pulling back a partial matching along an embedding $f : \alpha \hookrightarrow \beta$
mapping $S$ onto $T$. -/
def partialMatchingPullEmb {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} (f : α ↪ β) (hf : S.map f = T)
    (M : PartialMatching T) : PartialMatching S where
  edges := M.edges.image (fun e ↦ S.filter (fun x ↦ f x ∈ e))
  subset_ground := by
    intro e' he'
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp he'
    exact Finset.filter_subset _ _
  card_eq_two := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
    have himg : (S.filter (fun x ↦ f x ∈ e)).map f = e := by
      ext y
      simp only [Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hfx⟩, rfl⟩; exact hfx
      · intro hy
        have hyT : y ∈ S.map f := by rw [hf]; exact M.subset_ground e he hy
        obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp hyT
        exact ⟨x, ⟨hxS, hy⟩, rfl⟩
    rw [← Finset.card_map f, himg, M.card_eq_two e he]
  disjoint_edges := by
    intro e₁' he₁' e₂' he₂' hne'
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp he₁'
    obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp he₂'
    have hne12 : e₁ ≠ e₂ := fun h ↦ hne' (by subst h; rfl)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact Finset.disjoint_left.mp (M.disjoint_edges e₁ he₁ e₂ he₂ hne12)
      (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2

/-- Equivalence of partial matchings induced by an embedding $f : \alpha \hookrightarrow \beta$
mapping $S$ onto $T$. -/
def partialMatchingEquivOfEmb {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} (f : α ↪ β) (hf : S.map f = T) :
    PartialMatching S ≃ PartialMatching T where
  toFun M := M.mapEmb f hf.subset
  invFun M := partialMatchingPullEmb f hf M
  left_inv M := by
    dsimp only [partialMatchingPullEmb]
    ext e'
    simp only [Finset.mem_image, PartialMatching.mem_mapEmb]
    constructor
    · rintro ⟨e₁, ⟨e₂, he₂, rfl⟩, rfl⟩
      have hsub : S.filter (fun x ↦ f x ∈ e₂.map f) = e₂ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_map, f.injective.eq_iff, exists_eq_right,
          and_iff_right_iff_imp]
        exact fun hx ↦ M.subset_ground e₂ he₂ hx
      rwa [hsub]
    · intro he'
      refine ⟨e'.map f, ⟨e', he', rfl⟩, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_map, f.injective.eq_iff, exists_eq_right,
        and_iff_right_iff_imp]
      exact fun hx ↦ M.subset_ground e' he' hx
  right_inv M := by
    dsimp only [partialMatchingPullEmb]
    ext e'
    simp only [PartialMatching.mem_mapEmb, Finset.mem_image]
    constructor
    · rintro ⟨e₁, ⟨e₂, he₂, rfl⟩, rfl⟩
      have himg : (S.filter (fun x ↦ f x ∈ e₂)).map f = e₂ := by
        ext y
        simp only [Finset.mem_map, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨_, hfx⟩, rfl⟩; exact hfx
        · intro hy
          have hyT : y ∈ S.map f := by rw [hf]; exact M.subset_ground e₂ he₂ hy
          obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp hyT
          exact ⟨x, ⟨hxS, hy⟩, rfl⟩
      rwa [himg]
    · intro he'
      have himg : (S.filter (fun x ↦ f x ∈ e')).map f = e' := by
        ext y
        simp only [Finset.mem_map, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨_, hfx⟩, rfl⟩; exact hfx
        · intro hy
          have hyT : y ∈ S.map f := by rw [hf]; exact M.subset_ground e' he' hy
          obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp hyT
          exact ⟨x, ⟨hxS, hy⟩, rfl⟩
      exact ⟨S.filter (fun x ↦ f x ∈ e'), ⟨e', he', rfl⟩, himg⟩

@[simp]
theorem partialMatchingEquivOfEmb_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} (f : α ↪ β) (hf : S.map f = T) (M : PartialMatching S) :
    (partialMatchingEquivOfEmb f hf M).edges.card = M.edges.card := by
  dsimp only [partialMatchingEquivOfEmb]
  exact M.card_mapEmb f hf.subset

private lemma sigma_pm_eq {k : ℕ} {i j : Fin k} (hij : i = j)
    (M₁ : PartialMatching ((Finset.univ : Finset (Fin k)).erase i))
    (M₂ : PartialMatching ((Finset.univ : Finset (Fin k)).erase j))
    (h : M₁.edges = M₂.edges) :
    (⟨i, M₁⟩ : Σ r : Fin k, PartialMatching ((Finset.univ : Finset (Fin k)).erase r)) =
      ⟨j, M₂⟩ := by
  subst hij
  exact congrArg (Sigma.mk i) (PartialMatching.ext h)

/-- The candidate edge `{i.castSucc, Fin.last k}` pairing `i` with `Fin.last k`. -/
def pmCand (k : ℕ) (i : Fin k) : Finset (Fin (k + 1)) :=
  {i.castSucc, Fin.last k}

private lemma pmCand_inj (k : ℕ) : Function.Injective (pmCand k) := by
  intro i j hij
  have hmem : i.castSucc ∈ pmCand k j := by
    rw [← hij]; exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hmem with h | h
  · exact Fin.castSucc_inj.mp h
  · exact False.elim (Fin.castSucc_ne_last i (Finset.mem_singleton.mp h))

/-- Restriction of an edge in `Fin (k + 1)` to `Fin k` via `Fin.castSucc`. -/
def pmPull (k : ℕ) (e : Finset (Fin (k + 1))) : Finset (Fin k) :=
  Finset.univ.filter (fun j : Fin k ↦ j.castSucc ∈ e)

private lemma pmPull_map {k : ℕ} {e : Finset (Fin (k + 1))} (hnot : Fin.last k ∉ e) :
    (pmPull k e).map Fin.castSuccEmb = e := by
  ext x
  simp only [pmPull, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.coe_castSuccEmb]
  refine Fin.lastCases ?_ (fun j ↦ ?_) x
  · simp [hnot]
  · constructor
    · rintro ⟨j', hj', h⟩; rwa [← Fin.castSucc_inj.mp h]
    · intro hj; exact ⟨j, hj, rfl⟩

private lemma not_mem_last_of_mem_map_castSucc {k : ℕ} {S : Finset (Fin k)}
    (M : PartialMatching S) {e : Finset (Fin (k + 1))}
    (he : e ∈ (M.mapEmb Fin.castSuccEmb (Finset.subset_univ _)).edges) :
    Fin.last k ∉ e := by
  obtain ⟨e', _, rfl⟩ := (PartialMatching.mem_mapEmb _ _ _ _).mp he
  intro hlast
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hlast
  exact Fin.castSucc_ne_last j hj

/-- Forward map of `partialMatchingFinSuccEquiv`. -/
def pmSuccToFun (k : ℕ) (M : PartialMatching (Finset.univ : Finset (Fin (k + 1)))) :
    PartialMatching (Finset.univ : Finset (Fin k)) ⊕
      (Σ i : Fin k, PartialMatching ((Finset.univ : Finset (Fin k)).erase i)) :=
  let s := Finset.univ.filter (fun i : Fin k ↦ pmCand k i ∈ M.edges)
  if hs : s.Nonempty then
    let i := hs.choose
    Sum.inr ⟨i,
      { edges := (M.edges.erase (pmCand k i)).image (pmPull k)
        subset_ground := by
          intro e' he'
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
          have hne : e ≠ pmCand k i := (Finset.mem_erase.mp he).1
          have heM : e ∈ M.edges := (Finset.mem_erase.mp he).2
          have hiM : pmCand k i ∈ M.edges := (Finset.mem_filter.mp hs.choose_spec).2
          have hdisj := M.disjoint_edges e heM (pmCand k i) hiM hne
          intro j hj
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ j⟩
          intro hji
          subst hji
          have hi_mem : i.castSucc ∈ e := (Finset.mem_filter.mp hj).2
          exact Finset.disjoint_left.mp hdisj hi_mem (Finset.mem_insert_self _ _)
        card_eq_two := by
          intro e' he'
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
          have hne : e ≠ pmCand k i := (Finset.mem_erase.mp he).1
          have heM : e ∈ M.edges := (Finset.mem_erase.mp he).2
          have hiM : pmCand k i ∈ M.edges := (Finset.mem_filter.mp hs.choose_spec).2
          have hdisj := M.disjoint_edges e heM (pmCand k i) hiM hne
          have hnot : Fin.last k ∉ e := fun hlast ↦
            Finset.disjoint_left.mp hdisj hlast
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          rw [← Finset.card_map Fin.castSuccEmb, pmPull_map hnot, M.card_eq_two e heM]
        disjoint_edges := by
          intro e₁' he₁' e₂' he₂' hne'
          obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp he₁'
          obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp he₂'
          have hne12 : e₁ ≠ e₂ := fun h ↦ hne' (by subst h; rfl)
          have hdisj12 := M.disjoint_edges e₁ (Finset.mem_erase.mp he₁).2 e₂
            (Finset.mem_erase.mp he₂).2 hne12
          rw [Finset.disjoint_left] at hdisj12 ⊢
          intro j hj₁ hj₂
          exact hdisj12 (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2 }⟩
  else
    Sum.inl
      { edges := M.edges.image (pmPull k)
        subset_ground := fun _ _ ↦ Finset.subset_univ _
        card_eq_two := by
          intro e' he'
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
          have hnot : Fin.last k ∉ e := by
            intro hlast
            obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (M.card_eq_two e he)
            rcases Finset.mem_insert.mp hlast with rfl | hlast'
            · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hxy.symm
              have hmem : pmCand k j ∈ M.edges := by
                simpa [pmCand, Finset.pair_comm] using he
              exact hs ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩⟩
            · have hy : y = Fin.last k := (Finset.mem_singleton.mp hlast').symm
              subst hy
              obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hxy
              exact hs ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, he⟩⟩
          rw [← Finset.card_map Fin.castSuccEmb, pmPull_map hnot, M.card_eq_two e he]
        disjoint_edges := by
          intro e₁' he₁' e₂' he₂' hne'
          obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp he₁'
          obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp he₂'
          have hne12 : e₁ ≠ e₂ := fun h ↦ hne' (by subst h; rfl)
          have hdisj12 := M.disjoint_edges e₁ he₁ e₂ he₂ hne12
          rw [Finset.disjoint_left] at hdisj12 ⊢
          intro j hj₁ hj₂
          exact hdisj12 (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2 }

/-- Inverse map of `partialMatchingFinSuccEquiv`. -/
def pmSuccInvFun (k : ℕ) :
    PartialMatching (Finset.univ : Finset (Fin k)) ⊕
      (Σ i : Fin k, PartialMatching ((Finset.univ : Finset (Fin k)).erase i)) →
    PartialMatching (Finset.univ : Finset (Fin (k + 1)))
  | Sum.inl M' => M'.mapEmb Fin.castSuccEmb (Finset.subset_univ _)
  | Sum.inr ⟨i, M'⟩ =>
    let M₀ := M'.mapEmb Fin.castSuccEmb (Finset.subset_univ _)
    { edges := insert (pmCand k i) M₀.edges
      subset_ground := fun _ _ ↦ Finset.subset_univ _
      card_eq_two := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he₀
        · exact Finset.card_pair (Fin.castSucc_ne_last i)
        · exact M₀.card_eq_two e he₀
      disjoint_edges := by
        intro e₁ he₁ e₂ he₂ hne
        have hdisj_cand : ∀ e ∈ M₀.edges, Disjoint (pmCand k i) e := by
          intro e he
          obtain ⟨e', he', rfl⟩ := (PartialMatching.mem_mapEmb _ _ _ _).mp he
          rw [Finset.disjoint_left]
          intro x hx hx'
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx'
          have hj_ne : j ≠ i := (Finset.mem_erase.mp (M'.subset_ground e' he' hj)).1
          rcases Finset.mem_insert.mp hx with hx1 | hx2
          · exact hj_ne (Fin.castSucc_inj.mp hx1)
          · exact Fin.castSucc_ne_last j (Finset.mem_singleton.mp hx2)
        rcases Finset.mem_insert.mp he₁ with rfl | he₁₀ <;>
          rcases Finset.mem_insert.mp he₂ with rfl | he₂₀
        · exact False.elim (hne rfl)
        · exact hdisj_cand e₂ he₂₀
        · exact (hdisj_cand e₁ he₁₀).symm
        · exact M₀.disjoint_edges e₁ he₁₀ e₂ he₂₀ hne }

/-- Decomposition of partial matchings on `Fin (k + 1)` according to whether `Fin.last k` is
unmatched or matched to `i.castSucc` for some `i : Fin k`. -/
def partialMatchingFinSuccEquiv (k : ℕ) :
    PartialMatching (Finset.univ : Finset (Fin (k + 1))) ≃
      PartialMatching (Finset.univ : Finset (Fin k)) ⊕
        (Σ i : Fin k, PartialMatching ((Finset.univ : Finset (Fin k)).erase i)) where
  toFun := pmSuccToFun k
  invFun := pmSuccInvFun k
  left_inv M := by
    dsimp only [pmSuccToFun]
    split_ifs with hs
    · have hiM : pmCand k hs.choose ∈ M.edges := (Finset.mem_filter.mp hs.choose_spec).2
      dsimp only [pmSuccInvFun]
      ext e
      simp only [Finset.mem_insert, PartialMatching.mem_mapEmb, Finset.mem_image,
        Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨e', ⟨e₁, ⟨hne, he₁⟩, rfl⟩, rfl⟩)
        · exact hiM
        · have hnot : Fin.last k ∉ e₁ := fun hlast ↦
            Finset.disjoint_left.mp (M.disjoint_edges e₁ he₁ (pmCand k hs.choose) hiM hne)
              hlast (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          have hmap : (pmPull k e₁).map Fin.castSuccEmb = e₁ := pmPull_map hnot
          rwa [hmap]
      · intro he
        rcases eq_or_ne e (pmCand k hs.choose) with rfl | hne
        · exact Or.inl rfl
        · right
          have hnot : Fin.last k ∉ e := fun hlast ↦
            Finset.disjoint_left.mp (M.disjoint_edges e he (pmCand k hs.choose) hiM hne)
              hlast (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          exact ⟨pmPull k e, ⟨e, ⟨hne, he⟩, rfl⟩, pmPull_map hnot⟩
    · dsimp only [pmSuccInvFun]
      ext e
      simp only [PartialMatching.mem_mapEmb, Finset.mem_image]
      constructor
      · rintro ⟨e', ⟨e₁, he₁, rfl⟩, rfl⟩
        have hnot : Fin.last k ∉ e₁ := by
          intro hlast
          obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (M.card_eq_two e₁ he₁)
          rcases Finset.mem_insert.mp hlast with rfl | hlast'
          · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hxy.symm
            exact hs ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
              simpa [pmCand, Finset.pair_comm] using he₁⟩⟩
          · have hy : y = Fin.last k := (Finset.mem_singleton.mp hlast').symm
            subst hy
            obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hxy
            exact hs ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, he₁⟩⟩
        have hmap : (pmPull k e₁).map Fin.castSuccEmb = e₁ := pmPull_map hnot
        rwa [hmap]
      · intro he
        have hnot : Fin.last k ∉ e := by
          intro hlast
          obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (M.card_eq_two e he)
          rcases Finset.mem_insert.mp hlast with rfl | hlast'
          · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hxy.symm
            exact hs ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
              simpa [pmCand, Finset.pair_comm] using he⟩⟩
          · have hy : y = Fin.last k := (Finset.mem_singleton.mp hlast').symm
            subst hy
            obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hxy
            exact hs ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, he⟩⟩
        exact ⟨pmPull k e, ⟨e, he, rfl⟩, pmPull_map hnot⟩
  right_inv
    | Sum.inl M' => by
      dsimp only [pmSuccToFun, pmSuccInvFun]
      have hno : ¬ (Finset.univ.filter (fun i : Fin k ↦
          pmCand k i ∈ (M'.mapEmb Fin.castSuccEmb (Finset.subset_univ _)).edges)).Nonempty := by
        rintro ⟨i, hi⟩
        exact not_mem_last_of_mem_map_castSucc M' (Finset.mem_filter.mp hi).2
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rw [dite_eq_right hno]
      congr 1
      ext e'
      simp only [Finset.mem_image, PartialMatching.mem_mapEmb]
      constructor
      · rintro ⟨e₁, ⟨e₂, he₂, rfl⟩, rfl⟩
        have hsub : pmPull k (e₂.map Fin.castSuccEmb) = e₂ := by
          ext j; simp [pmPull]
        rwa [hsub]
      · intro he'
        refine ⟨e'.map Fin.castSuccEmb, ⟨e', he', rfl⟩, ?_⟩
        ext j; simp [pmPull]
    | Sum.inr ⟨i, M'⟩ => by
      dsimp only [pmSuccToFun, pmSuccInvFun]
      set M₀ := M'.mapEmb Fin.castSuccEmb (Finset.subset_univ _)
      have hs : (Finset.univ.filter (fun j : Fin k ↦
          pmCand k j ∈ insert (pmCand k i) M₀.edges)).Nonempty :=
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.mem_insert_self _ _⟩⟩
      rw [dite_eq_left hs]
      have hchoose : ∀ h : (Finset.univ.filter (fun j : Fin k ↦
          pmCand k j ∈ insert (pmCand k i) M₀.edges)).Nonempty, h.choose = i := by
        intro h
        have hmem := (Finset.mem_filter.mp h.choose_spec).2
        rcases Finset.mem_insert.mp hmem with heq | hmem'
        · exact pmCand_inj k heq
        · exact False.elim (not_mem_last_of_mem_map_castSucc M' hmem'
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hi_eq := hchoose hs
      dsimp only [M₀] at hi_eq
      refine congrArg Sum.inr (sigma_pm_eq (hchoose hs) _ M' ?_)
      ext e'
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_insert,
        PartialMatching.mem_mapEmb] at hi_eq ⊢
      constructor
      · rintro ⟨e₁, ⟨hne, rfl | ⟨e₂, he₂, rfl⟩⟩, rfl⟩
        · exfalso
          apply hne
          apply congrArg (pmCand k)
          symm
          exact hi_eq
        · have hsub : pmPull k (e₂.map Fin.castSuccEmb) = e₂ := by
            ext j; simp [pmPull]
          rwa [hsub]
      · intro he'
        refine ⟨e'.map Fin.castSuccEmb, ⟨?_, Or.inr ⟨e', he', rfl⟩⟩, ?_⟩
        · intro heq
          exact not_mem_last_of_mem_map_castSucc M'
            ((PartialMatching.mem_mapEmb _ _ _ _).mpr ⟨e', he', rfl⟩)
            (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · ext j; simp [pmPull]

theorem partialMatchingFinSuccEquiv_symm_card_inl (k : ℕ)
    (M' : PartialMatching (Finset.univ : Finset (Fin k))) :
    ((partialMatchingFinSuccEquiv k).symm (Sum.inl M')).edges.card = M'.edges.card := by
  change (pmSuccInvFun k (Sum.inl M')).edges.card = M'.edges.card
  exact M'.card_mapEmb Fin.castSuccEmb (Finset.subset_univ _)

theorem partialMatchingFinSuccEquiv_symm_card_inr (k : ℕ) (i : Fin k)
    (M' : PartialMatching ((Finset.univ : Finset (Fin k)).erase i)) :
    ((partialMatchingFinSuccEquiv k).symm (Sum.inr ⟨i, M'⟩)).edges.card = M'.edges.card + 1 := by
  change (pmSuccInvFun k (Sum.inr ⟨i, M'⟩)).edges.card = M'.edges.card + 1
  dsimp only [pmSuccInvFun]
  rw [Finset.card_insert_of_notMem, PartialMatching.card_mapEmb]
  intro hmem
  exact not_mem_last_of_mem_map_castSucc M' hmem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- A perfect matching on $S$ is a partial matching covering every vertex of $S$
(`prelims.tex`, Lemma `lem:gaussian-moments`, $\mathcal{P}\mathcal{M}(q)$). -/
@[ext]
structure PerfectMatching {α : Type*} [DecidableEq α] (S : Finset α) extends PartialMatching S where
  covered_eq : toPartialMatching.covered = S

instance {α : Type*} [DecidableEq α] (S : Finset α) : DecidableEq (PerfectMatching S) :=
  fun _ _ ↦ decidable_of_iff _ PerfectMatching.ext_iff.symm

instance {α : Type*} [DecidableEq α] (S : Finset α) : Fintype (PerfectMatching S) :=
  Fintype.ofInjective (fun M : PerfectMatching S ↦ M.toPartialMatching)
    fun _ _ h ↦ PerfectMatching.ext (congrArg PartialMatching.edges h)

theorem PerfectMatching.two_mul_card {α : Type*} [DecidableEq α] {S : Finset α}
    (M : PerfectMatching S) : 2 * M.edges.card = S.card := by
  rw [← M.toPartialMatching.card_covered, M.covered_eq]

/-- Equivalence of perfect matchings induced by an embedding $f : \alpha \hookrightarrow \beta$
mapping $S$ onto $T$. -/
def perfectMatchingEquivOfEmb {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} (f : α ↪ β) (hf : S.map f = T) :
    PerfectMatching S ≃ PerfectMatching T where
  toFun M :=
    { toPartialMatching := partialMatchingEquivOfEmb f hf M.toPartialMatching
      covered_eq := by
        apply PartialMatching.covered_eq_of_card
        rw [partialMatchingEquivOfEmb_card, M.two_mul_card, ← hf, Finset.card_map] }
  invFun M :=
    { toPartialMatching := (partialMatchingEquivOfEmb f hf).symm M.toPartialMatching
      covered_eq := by
        apply PartialMatching.covered_eq_of_card
        have hcard : ((partialMatchingEquivOfEmb f hf).symm M.toPartialMatching).edges.card =
            M.edges.card := by
          have := partialMatchingEquivOfEmb_card f hf
            ((partialMatchingEquivOfEmb f hf).symm M.toPartialMatching)
          simpa using this.symm
        rw [hcard, M.two_mul_card, ← hf, Finset.card_map] }
  left_inv M := PerfectMatching.ext
    (congrArg PartialMatching.edges ((partialMatchingEquivOfEmb f hf).left_inv M.toPartialMatching))
  right_inv M := PerfectMatching.ext (congrArg PartialMatching.edges
    ((partialMatchingEquivOfEmb f hf).right_inv M.toPartialMatching))

theorem card_perfectMatching_odd {α : Type*} [DecidableEq α] {S : Finset α}
    (hodd : Odd S.card) : Fintype.card (PerfectMatching S) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun M ↦ ?_⟩
  have h := M.two_mul_card
  obtain ⟨k, hk⟩ := hodd
  omega

/-- The number of perfect matchings on $2m$ elements is $(2m - 1)!!$
(`prelims.tex`, Lemma `lem:gaussian-moments`). -/
theorem card_perfectMatching_two_mul (m : ℕ) :
    Fintype.card (PerfectMatching (Finset.univ : Finset (Fin (2 * m)))) = (2 * m - 1)‼ := by
  induction m with
  | zero =>
    have h0 : (2 * 0 - 1)‼ = 1 := rfl
    rw [h0, Fintype.card_eq_one_iff]
    refine ⟨⟨PartialMatching.empty _, by ext x; exact Fin.elim0 x⟩, fun M ↦ ?_⟩
    ext e
    simp only [PartialMatching.edges_empty, Finset.notMem_empty, iff_false]
    intro he
    have hle := M.two_mul_card
    rw [Finset.card_univ, Fintype.card_fin] at hle
    have hpos : 0 < M.edges.card := Finset.card_pos.mpr ⟨e, he⟩
    omega
  | succ m ih =>
    have hcard_eq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    have hcong : (Finset.univ : Finset (Fin (2 * (m + 1)))).map
        (finCongr hcard_eq).toEmbedding = Finset.univ := by
      ext x; simp
    let eq0 := perfectMatchingEquivOfEmb (finCongr hcard_eq).toEmbedding hcong
    have hsucc_emb : ∀ i : Fin (2 * m + 1),
        (Finset.univ : Finset (Fin (2 * m))).map (Fin.succAboveEmb i) =
          (Finset.univ : Finset (Fin (2 * m + 1))).erase i := by
      intro i
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ Fin.succAbove_ne i j,
        fun hx ↦ Fin.exists_succAbove_eq hx⟩
    let eq_step : PerfectMatching (Finset.univ : Finset (Fin ((2 * m + 1) + 1))) ≃
        Σ i : Fin (2 * m + 1), PerfectMatching (Finset.univ : Finset (Fin (2 * m))) :=
      { toFun := fun M ↦
          match h : partialMatchingFinSuccEquiv (2 * m + 1) M.toPartialMatching with
          | Sum.inl M' => False.elim (by
              have hsym : M.toPartialMatching = (partialMatchingFinSuccEquiv (2 * m + 1)).symm
                  (Sum.inl M') := (Equiv.eq_symm_apply _).mpr h
              have hcard : M.edges.card = M'.edges.card := by
                rw [hsym, partialMatchingFinSuccEquiv_symm_card_inl]
              have h1 := M.two_mul_card
              have h2 := M'.two_mul_card_le
              simp at h1 h2
              omega)
          | Sum.inr ⟨i, M'⟩ =>
            have hsym : M.toPartialMatching = (partialMatchingFinSuccEquiv (2 * m + 1)).symm
                (Sum.inr ⟨i, M'⟩) := (Equiv.eq_symm_apply _).mpr h
            have hcard : M'.edges.card + 1 = M.edges.card := by
              rw [hsym, partialMatchingFinSuccEquiv_symm_card_inr]
            have hcov : M'.covered = (Finset.univ : Finset (Fin (2 * m + 1))).erase i := by
              apply PartialMatching.covered_eq_of_card
              have h1 := M.two_mul_card
              rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
              simp at h1 ⊢
              omega
            ⟨i, (perfectMatchingEquivOfEmb (Fin.succAboveEmb i)
              (hsucc_emb i)).symm ⟨M', hcov⟩⟩
        invFun := fun ⟨i, M''⟩ ↦
          let M' := perfectMatchingEquivOfEmb (Fin.succAboveEmb i) (hsucc_emb i) M''
          let P :=
            (partialMatchingFinSuccEquiv (2 * m + 1)).symm (Sum.inr ⟨i, M'.toPartialMatching⟩)
          have hcov : P.covered = Finset.univ := by
            apply PartialMatching.covered_eq_of_card
            have hcard : P.edges.card = M'.edges.card + 1 :=
              partialMatchingFinSuccEquiv_symm_card_inr (2 * m + 1) i M'.toPartialMatching
            have h1 := M'.two_mul_card
            rw [Finset.card_erase_of_mem (Finset.mem_univ i)] at h1
            simp at h1 ⊢
            omega
          { toPartialMatching := P, covered_eq := hcov }
        left_inv := fun M ↦ by
          dsimp only
          split
          · rename_i M' h
            exfalso
            have hsym : M.toPartialMatching = (partialMatchingFinSuccEquiv (2 * m + 1)).symm
                (Sum.inl M') := (Equiv.eq_symm_apply _).mpr h
            have hcard : M.edges.card = M'.edges.card := by
              rw [hsym, partialMatchingFinSuccEquiv_symm_card_inl]
            have h1 := M.two_mul_card
            have h2 := M'.two_mul_card_le
            simp at h1 h2
            omega
          · rename_i i M' h
            ext : 1
            dsimp only
            rw [(perfectMatchingEquivOfEmb (Fin.succAboveEmb i) (hsucc_emb i)).apply_symm_apply]
            exact congrArg PartialMatching.edges ((Equiv.eq_symm_apply _).mpr h).symm
        right_inv := fun ⟨i, M''⟩ ↦ by
          dsimp only
          have hsym := (partialMatchingFinSuccEquiv (2 * m + 1)).apply_symm_apply
            (Sum.inr ⟨i, (perfectMatchingEquivOfEmb (Fin.succAboveEmb i)
              (hsucc_emb i) M'').toPartialMatching⟩)
          split
          · rename_i M' h
            rw [hsym] at h; cases h
          · rename_i j M' h
            rw [hsym] at h
            cases h
            refine Sigma.ext rfl (heq_of_eq ?_)
            dsimp only
            exact (Equiv.symm_apply_eq _).mpr (PerfectMatching.ext rfl) }
    rw [Fintype.card_congr (eq0.trans eq_step), Fintype.card_sigma, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, ih]
    rcases m with _ | m
    · rfl
    · have hstep : 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 2 := by omega
      rw [hstep, Nat.doubleFactorial_add_two]
      have hodd : 2 * (m + 1) - 1 + 2 = 2 * (m + 1) + 1 := by omega
      rw [hodd, mul_comm]

/-- **Gaussian moments via perfect matchings** (`prelims.tex`, Lemma `lem:gaussian-moments`):
for $Z \sim \mathcal{N}(0, v)$ with $v = \sigma^2 \ge 0$,
$\mathbb{E}[Z^q] = |\mathcal{P}\mathcal{M}(q)| \, v^{q / 2}$
(interpreting $v^{q/2} = (\sqrt{v})^q$). -/
theorem integral_pow_gaussianReal_eq_card_perfectMatching (v : ℝ≥0) (q : ℕ) :
    ∫ z : ℝ, z ^ q ∂(gaussianReal 0 v) =
      (Fintype.card (PerfectMatching (Finset.univ : Finset (Fin q))) : ℝ) *
        (Real.sqrt (v : ℝ)) ^ q := by
  rcases Nat.even_or_odd' q with ⟨m, rfl | rfl⟩
  · have hmom := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v m
    simp only [sub_zero] at hmom
    rw [hmom, card_perfectMatching_two_mul m, mul_comm, pow_mul,
      Real.sq_sqrt (NNReal.coe_nonneg v)]
  · have hodd := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v m
    simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
      sub_zero] at hodd
    rw [hodd, card_perfectMatching_odd (by simp)]
    simp

/-- Even Gaussian moments (`prelims.tex`, Lemma `lem:gaussian-moments`). -/
theorem integral_pow_gaussianReal_even (v : ℝ≥0) (m : ℕ) :
    ∫ z : ℝ, z ^ (2 * m) ∂(gaussianReal 0 v) = ((2 * m - 1)‼ : ℝ) * (v : ℝ) ^ m := by
  have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v m
  simp only [sub_zero] at h
  rw [h, mul_comm]

/-- Odd Gaussian moments vanish (`prelims.tex`, Lemma `lem:gaussian-moments`). -/
theorem integral_pow_gaussianReal_odd (v : ℝ≥0) (m : ℕ) :
    ∫ z : ℝ, z ^ (2 * m + 1) ∂(gaussianReal 0 v) = 0 := by
  simpa [centralMoment, integral_id_gaussianReal] using
    TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v m

end Matchings

end Papers.arxiv_2404_07881
