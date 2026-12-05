module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Ankit Singh Rawat, Samet
   Oymak, "Fine-grained Analysis of In-context Linear Estimation: Data, Architecture, and
   Beyond", arXiv:2407.10005 (v1), https://arxiv.org/abs/2407.10005. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Gaussian Moments and Sample Covariance Fourth Moments

This module formalizes under standard Lean axioms the univariate and multivariate Gaussian
moment identities from Appendix B.1 (`app/proof_moment.tex`) and the sample-covariance
fourth-moment matrix identity from Appendix B.2 (`app/proof_iid.tex`) of Li, Rawat, and Oymak,
*Fine-grained Analysis of In-context Linear Estimation: Data, Architecture, and Beyond*
(`arXiv:2407.10005v1`).

## Main declarations

* `Papers.arxiv_2407_10005.integral_pow_two_mul_gaussianReal_zero` and
  `Papers.arxiv_2407_10005.integral_pow_two_mul_gaussianReal_sq`: univariate centered
  even Gaussian moments $\mathbb{E}[u^{2n}] = \sigma^{2n}(2n-1)!!$.
* `Papers.arxiv_2407_10005.integral_pow_two_mul_add_one_gaussianReal_zero` and
  `Papers.arxiv_2407_10005.integral_pow_add_two_gaussianReal_std`: odd-moment vanishing and
  the two-step standard normal recurrence $\mathbb{E}[u^{k+2}] = (k+1)\mathbb{E}[u^k]$.
* `Papers.arxiv_2407_10005.quadTracePair`, `Papers.arxiv_2407_10005.traceN1`,
  `Papers.arxiv_2407_10005.traceN2`, `Papers.arxiv_2407_10005.traceN3`: the matrix trace
  invariants appearing across the general-covariance, RAG, and task-feature alignment analyses.
* `Papers.arxiv_2407_10005.integral_quad_stdGaussian` and
  `Papers.arxiv_2407_10005.integral_quad_mul_quad_stdGaussian`: second and fourth moments
  of Gaussian quadratic forms.
* `Papers.arxiv_2407_10005.integral_cross_moment_four_stdGaussian`,
  `Papers.arxiv_2407_10005.paperCrossMomentFour`,
  `Papers.arxiv_2407_10005.integral_cross_moment_four_sub_paper`, and
  `Papers.arxiv_2407_10005.integral_cross_moment_four_ne_paper_fin2`: exact fourth
  cross-moment $\mathbb{E}[(\mathbf{u}^\top \mathbf{W}\mathbf{v}\mathbf{v}^\top\mathbf{u})^2]$,
  comparison with the paper's literal formula, coincidence for $d = 1$, and explicit
  counterexample at $d = 2, \mathbf{W} = \mathbf{I}_2$.
* `Papers.arxiv_2407_10005.integral_norm_sq_mul_prod_pow_stdGaussian` and
  `Papers.arxiv_2407_10005.integral_norm_pow_four_mul_prod_pow_stdGaussian`: radial-monomial
  shift identities multiplying any coordinate monomial by $\|\mathbf{u}\|^2$ or $\|\mathbf{u}\|^4$.
* `Papers.arxiv_2407_10005.integral_quad_mul_quad_norm_sq_stdGaussian` and
  `Papers.arxiv_2407_10005.integral_quad_mul_quad_norm_pow_four_stdGaussian`: sixth and
  eighth Gaussian quadratic-form moments.
* `Papers.arxiv_2407_10005.sampleMatrix`,
  `Papers.arxiv_2407_10005.integral_gram_mul_cov_mul_gram_apply`, and
  `Papers.arxiv_2407_10005.integral_trace_mul_gram_mul_cov_mul_gram`: fourth-moment matrix
  identity $\mathbb{E}[\bar{\mathbf{X}}^\top \bar{\mathbf{X}} \mathbf{\Sigma}
  \bar{\mathbf{X}}^\top \bar{\mathbf{X}}] = n(n+1)\mathbf{\Sigma} +
  n\,\mathrm{tr}(\mathbf{\Sigma})\mathbf{I}_d$ for $n$ independent standard Gaussian rows.

## Source correspondence

* Appendix B.1, `\label{moment 2n}` (`app/proof_moment.tex:6-9`) ->
  `integral_pow_two_mul_gaussianReal_zero`, `integral_pow_two_mul_gaussianReal_sq`.
* Appendix B.1, `\label{moment 4}` (`app/proof_moment.tex:21-30`) ->
  `integral_quad_mul_quad_stdGaussian`, `integral_quad_sq_stdGaussian`.
* Appendix B.1, `\label{cross moment 4}` (`app/proof_moment.tex:32-43`) ->
  `integral_cross_moment_four_stdGaussian`, `paperCrossMomentFour`,
  `integral_cross_moment_four_sub_paper`, `integral_cross_moment_four_eq_paper_fin1`,
  `integral_cross_moment_four_ne_paper_fin2`.
* Appendix B.1, `\label{moment 6 eq 1}` (`app/proof_moment.tex:45-60`) ->
  `integral_pow_four_mul_norm_sq_stdGaussian`, `integral_sq_mul_sq_mul_norm_sq_stdGaussian`,
  `integral_quad_mul_quad_norm_sq_stdGaussian`, `integral_quad_sq_norm_sq_stdGaussian`,
  `integral_quad_norm_pow_four_stdGaussian`.
* Appendix B.1, `\label{moment 8 eq 1}` (`app/proof_moment.tex:78-99`) ->
  `integral_pow_four_mul_norm_pow_four_stdGaussian`,
  `integral_sq_mul_sq_mul_norm_pow_four_stdGaussian`,
  `integral_quad_mul_quad_norm_pow_four_stdGaussian`,
  `integral_quad_sq_norm_pow_four_stdGaussian`.
* Appendix B.2 (`app/proof_iid.tex:49-65`) ->
  `sampleMatrix`, `integral_gram_mul_cov_mul_gram_apply_general`,
  `integral_gram_mul_cov_mul_gram_apply`, `integral_trace_mul_gram_mul_cov_mul_gram`.

## Formalization Notes

* `app/proof_moment.tex:32-43` (`\eqref{cross moment 4}`): the literal expression
  `3 tr(Λ_W^2) + (d + 4) tr(W Wᵀ) + tr(W^2)` omits off-diagonal trace and `tr(W)^2` cross
  terms when $d \ge 2$; `integral_cross_moment_four_stdGaussian` proves the exact identity
  $2\mathrm{tr}(W)^2 + (d+4)\mathrm{tr}(W W^\top) + 2\mathrm{tr}(W^2)$
  and `integral_cross_moment_four_ne_paper_fin2` proves disagreement at $d = 2, W = I_2$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped Nat NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2407_10005

/-! ### Section 1: Univariate Gaussian moments -/

/-- The `2n`-th moment of a centered real Gaussian distribution `N(0, v)` is `v^n (2n - 1)‼`. -/
@[scoped simp]
theorem integral_pow_two_mul_gaussianReal_zero (v : ℝ≥0) (n : ℕ) :
    (∫ u : ℝ, u ^ (2 * n) ∂gaussianReal 0 v) = (v : ℝ) ^ n * (2 * n - 1 : ℕ)‼ := by
  simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v n

/-- The `2n`-th moment of a centered real Gaussian distribution with variance `σ^2` is
`σ^(2n) (2n - 1)‼`. -/
theorem integral_pow_two_mul_gaussianReal_sq (σ : ℝ) (n : ℕ) :
    (∫ u : ℝ, u ^ (2 * n) ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) =
      σ ^ (2 * n) * (2 * n - 1 : ℕ)‼ := by
  have h := integral_pow_two_mul_gaussianReal_zero ⟨σ ^ 2, sq_nonneg σ⟩ n
  rw [h]
  change (σ ^ 2) ^ n * (2 * n - 1 : ℕ)‼ = σ ^ (2 * n) * (2 * n - 1 : ℕ)‼
  rw [← pow_mul]

/-- Every odd moment of a centered real Gaussian distribution `N(0, v)` vanishes. -/
@[scoped simp]
theorem integral_pow_two_mul_add_one_gaussianReal_zero (v : ℝ≥0) (n : ℕ) :
    (∫ u : ℝ, u ^ (2 * n + 1) ∂gaussianReal 0 v) = 0 := by
  have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v n
  simpa [centralMoment, integral_id_gaussianReal] using h

private lemma nat_doubleFactorial_two_mul_add_one (m : ℕ) :
    (2 * (m + 1) - 1 : ℕ)‼ = (2 * m + 1) * (2 * m - 1 : ℕ)‼ := by
  cases m with
  | zero => rfl
  | succ m =>
    have h1 : 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 2 := by omega
    have h2 : 2 * (m + 1) + 1 = (2 * (m + 1) - 1) + 2 := by omega
    rw [h1, h2, Nat.doubleFactorial_add_two]

/-- Two-step moment recurrence for the standard normal law `N(0, 1)`:
`E[u^(k + 2)] = (k + 1) E[u^k]` for all `k : ℕ`. -/
theorem integral_pow_add_two_gaussianReal_std (k : ℕ) :
    (∫ u : ℝ, u ^ (k + 2) ∂gaussianReal 0 1) =
      (k + 1 : ℝ) * (∫ u : ℝ, u ^ k ∂gaussianReal 0 1) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hstep : 2 * m + 2 = 2 * (m + 1) := by ring
    rw [hstep, integral_pow_two_mul_gaussianReal_zero, integral_pow_two_mul_gaussianReal_zero,
      nat_doubleFactorial_two_mul_add_one]
    push_cast
    ring
  · have hstep : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by ring
    rw [hstep, integral_pow_two_mul_add_one_gaussianReal_zero,
      integral_pow_two_mul_add_one_gaussianReal_zero, mul_zero]

/-- Every polynomial power `u ↦ u ^ k` is integrable under the standard real Gaussian law. -/
theorem integrable_pow_gaussianReal_std (k : ℕ) :
    Integrable (fun u : ℝ ↦ u ^ k) (gaussianReal 0 1) := by
  simpa using IsGaussian.integrable_prod_clm (gaussianReal 0 1)
    (Finset.univ : Finset (Fin k)) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) 0

/-! ### Section 2: Quadratic form trace invariants and fourth moment -/

variable {d : ℕ}

/-- The paired quadratic-form trace invariant
`tr(W) tr(W') + tr(W' Wᵀ) + tr(W W')` for `d × d` real matrices `W, W'`. -/
def quadTracePair (W W' : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  W.trace * W'.trace + (W' * Wᵀ).trace + (W * W').trace

theorem quadTracePair_def (W W' : Matrix (Fin d) (Fin d) ℝ) :
    quadTracePair W W' = W.trace * W'.trace + (W' * Wᵀ).trace + (W * W').trace := by rfl

/-- The quadratic-form fourth-moment trace invariant
`N₁(W) = tr(W)^2 + tr(W Wᵀ) + tr(W^2)`. -/
def traceN1 (W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  W.trace ^ 2 + (W * Wᵀ).trace + (W * W).trace

theorem traceN1_def (W : Matrix (Fin d) (Fin d) ℝ) :
    traceN1 W = W.trace ^ 2 + (W * Wᵀ).trace + (W * W).trace := by rfl

/-- The Frobenius-norm trace invariant `N₂(W) = tr(W Wᵀ)`. -/
def traceN2 (W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (W * Wᵀ).trace

theorem traceN2_def (W : Matrix (Fin d) (Fin d) ℝ) :
    traceN2 W = (W * Wᵀ).trace := by rfl

/-- The linear trace invariant `N₃(W) = tr(W)`. -/
def traceN3 (W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  W.trace

theorem traceN3_def (W : Matrix (Fin d) (Fin d) ℝ) :
    traceN3 W = W.trace := by rfl

@[simp]
theorem quadTracePair_self (W : Matrix (Fin d) (Fin d) ℝ) :
    quadTracePair W W = traceN1 W := by
  simp [quadTracePair, traceN1, sq]

@[simp]
theorem quadTracePair_one_right (W : Matrix (Fin d) (Fin d) ℝ) :
    quadTracePair W 1 = (d + 2 : ℝ) * W.trace := by
  simp only [quadTracePair, trace_one, Fintype.card_fin, one_mul, mul_one, trace_transpose]
  ring

@[simp]
theorem quadTracePair_one_left (W : Matrix (Fin d) (Fin d) ℝ) :
    quadTracePair 1 W = (d + 2 : ℝ) * W.trace := by
  simp only [quadTracePair, trace_one, Fintype.card_fin, transpose_one, mul_one, one_mul]
  ring

theorem quadTracePair_comm (W W' : Matrix (Fin d) (Fin d) ℝ) :
    quadTracePair W W' = quadTracePair W' W := by
  have h1 : (W' * Wᵀ).trace = (W * W'ᵀ).trace := by
    rw [← trace_transpose (W' * Wᵀ), transpose_mul, transpose_transpose]
  have h2 : (W * W').trace = (W' * W).trace := trace_mul_comm W W'
  simp only [quadTracePair, h1, h2]
  ring

/-- Every coordinate monomial `∏ i, (u i) ^ (m i)` is integrable under the standard Gaussian
measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_prod_pow_stdGaussian (m : Fin d → ℕ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, (u i) ^ (m i))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have h := TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) 0 (1 : Matrix (Fin d) (Fin d) ℝ) m
  simpa using h

/-- A product of two coordinates `u i * u j` is integrable under `stdGaussian`. -/
theorem integrable_mul_stdGaussian (i j : Fin d) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ u i * u j)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have h := IsGaussian.integrable_prod_clm (stdGaussian (EuclideanSpace ℝ (Fin d)))
    (Finset.univ : Finset (Fin 2)) ![EuclideanSpace.proj i, EuclideanSpace.proj j] 0
  simpa [Fin.prod_univ_two] using h

/-- A product of four coordinates `u i * u j * u k * u l` is integrable under `stdGaussian`. -/
theorem integrable_mul_mul_mul_stdGaussian (i j k l : Fin d) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ u i * u j * u k * u l)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have h := IsGaussian.integrable_prod_clm (stdGaussian (EuclideanSpace ℝ (Fin d)))
    (Finset.univ : Finset (Fin 4))
    ![EuclideanSpace.proj i, EuclideanSpace.proj j,
      EuclideanSpace.proj k, EuclideanSpace.proj l] 0
  simpa [Fin.prod_univ_four, mul_assoc] using h

/-- Second coordinate moment under the standard Gaussian law on `EuclideanSpace ℝ (Fin d)`. -/
@[scoped simp]
theorem integral_mul_stdGaussian (i j : Fin d) :
    (∫ u : EuclideanSpace ℝ (Fin d), u i * u j ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  have hcov := covariance_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin d))) (S := (1 : Matrix (Fin d) (Fin d) ℝ))
    Matrix.PosSemidef.one i j
  have h0 (k : Fin d) :
      (∫ x : EuclideanSpace ℝ (Fin d), x k ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = 0 := by
    simpa using TauCeti.Probability.integral_eval_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ) k
  simpa [covariance, h0] using hcov

/-- Fourth coordinate moment (Isserlis' theorem) under the standard Gaussian law on
`EuclideanSpace ℝ (Fin d)`. -/
@[scoped simp]
theorem integral_mul_mul_mul_stdGaussian (i j k l : Fin d) :
    (∫ u : EuclideanSpace ℝ (Fin d), u i * u j * u k * u l
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (1 : Matrix (Fin d) (Fin d) ℝ) i j * (1 : Matrix (Fin d) (Fin d) ℝ) k l +
      (1 : Matrix (Fin d) (Fin d) ℝ) i k * (1 : Matrix (Fin d) (Fin d) ℝ) j l +
      (1 : Matrix (Fin d) (Fin d) ℝ) i l * (1 : Matrix (Fin d) (Fin d) ℝ) j k := by
  simpa using TauCeti.Probability.integral_mul_mul_mul_multivariateGaussian
    (S := (1 : Matrix (Fin d) (Fin d) ℝ)) Matrix.PosSemidef.one i j k l

private lemma quad_eq_sum (W : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    u.ofLp ⬝ᵥ W.mulVec u.ofLp = ∑ i : Fin d, ∑ j : Fin d, W i j * (u i * u j) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma quad_mul_quad_eq_sum (W W' : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    (u.ofLp ⬝ᵥ W.mulVec u.ofLp) * (u.ofLp ⬝ᵥ W'.mulVec u.ofLp) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        (W i j * W' k l) * (u i * u j * u k * u l) := by
  rw [quad_eq_sum W u, quad_eq_sum W' u, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Any quadratic form `u ↦ uᵀ W u` is integrable under `stdGaussian`. -/
theorem integrable_quad_stdGaussian (W : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp ⬝ᵥ W.mulVec u.ofLp)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  simp_rw [quad_eq_sum W]
  exact integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (integrable_mul_stdGaussian i j).const_mul (W i j)

/-- Any product of two quadratic forms `u ↦ (uᵀ W u)(uᵀ W' u)` is integrable under
`stdGaussian`. -/
theorem integrable_quad_mul_quad_stdGaussian (W W' : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (u.ofLp ⬝ᵥ W.mulVec u.ofLp) * (u.ofLp ⬝ᵥ W'.mulVec u.ofLp))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  simp_rw [quad_mul_quad_eq_sum W W']
  exact integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun l _ ↦
          (integrable_mul_mul_mul_stdGaussian i j k l).const_mul (W i j * W' k l)

/-- The expectation of a quadratic form `uᵀ W u` under the standard Gaussian measure on
`EuclideanSpace ℝ (Fin d)` is `tr(W)`. -/
@[scoped simp]
theorem integral_quad_stdGaussian (W : Matrix (Fin d) (Fin d) ℝ) :
    (∫ u : EuclideanSpace ℝ (Fin d), u.ofLp ⬝ᵥ W.mulVec u.ofLp
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = W.trace := by
  simp_rw [quad_eq_sum W]
  rw [integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (integrable_mul_stdGaussian i j).const_mul (W i j)]
  have hrow (i : Fin d) :
      (∫ u : EuclideanSpace ℝ (Fin d), ∑ j : Fin d, W i j * (u i * u j)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = W i i := by
    rw [integral_finsetSum _ fun j _ ↦ (integrable_mul_stdGaussian i j).const_mul (W i j)]
    simp [integral_const_mul, Matrix.one_apply]
  simp_rw [hrow]
  rfl

private lemma sum_quad_mul_quad_isserlis (W W' : Matrix (Fin d) (Fin d) ℝ) :
    (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      (W i j * W' k l) *
        ((1 : Matrix (Fin d) (Fin d) ℝ) i j * (1 : Matrix (Fin d) (Fin d) ℝ) k l +
         (1 : Matrix (Fin d) (Fin d) ℝ) i k * (1 : Matrix (Fin d) (Fin d) ℝ) j l +
         (1 : Matrix (Fin d) (Fin d) ℝ) i l * (1 : Matrix (Fin d) (Fin d) ℝ) j k)) =
      quadTracePair W W' := by
  have dinner (i j k : Fin d) :
      (∑ l : Fin d, (W i j * W' k l) *
        ((1 : Matrix (Fin d) (Fin d) ℝ) i j * (1 : Matrix (Fin d) (Fin d) ℝ) k l +
         (1 : Matrix (Fin d) (Fin d) ℝ) i k * (1 : Matrix (Fin d) (Fin d) ℝ) j l +
         (1 : Matrix (Fin d) (Fin d) ℝ) i l * (1 : Matrix (Fin d) (Fin d) ℝ) j k)) =
      W i j * W' k k * (1 : Matrix (Fin d) (Fin d) ℝ) i j +
      W i j * W' k j * (1 : Matrix (Fin d) (Fin d) ℝ) i k +
      W i j * W' k i * (1 : Matrix (Fin d) (Fin d) ℝ) j k := by
    simp only [mul_add, Finset.sum_add_distrib, Matrix.one_apply]
    congr 1
    · congr 1
      · simp
      · simp
    · simp
  simp_rw [dinner]
  have dmid (i j : Fin d) :
      (∑ k : Fin d, (W i j * W' k k * (1 : Matrix (Fin d) (Fin d) ℝ) i j +
        W i j * W' k j * (1 : Matrix (Fin d) (Fin d) ℝ) i k +
        W i j * W' k i * (1 : Matrix (Fin d) (Fin d) ℝ) j k)) =
      W i j * W'.trace * (1 : Matrix (Fin d) (Fin d) ℝ) i j +
      W i j * W' i j + W i j * W' j i := by
    simp only [Finset.sum_add_distrib, Matrix.one_apply, Matrix.trace, Matrix.diag_apply]
    congr 1
    · congr 1
      · simp [← Finset.mul_sum]
      · simp
    · simp
  simp_rw [dmid]
  have douter (i : Fin d) :
      (∑ j : Fin d, (W i j * W'.trace * (1 : Matrix (Fin d) (Fin d) ℝ) i j +
        W i j * W' i j + W i j * W' j i)) =
      W i i * W'.trace + (W' * Wᵀ) i i + (W * W') i i := by
    simp only [Finset.sum_add_distrib, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply]
    congr 2
    · simp
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [douter]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, quadTracePair, Matrix.trace,
    Matrix.diag_apply]

/-- Fourth moment of two quadratic forms under the standard Gaussian distribution on
`EuclideanSpace ℝ (Fin d)`:
`E[(uᵀ W u)(uᵀ W' u)] = tr(W) tr(W') + tr(W' Wᵀ) + tr(W W')`. -/
theorem integral_quad_mul_quad_stdGaussian (W W' : Matrix (Fin d) (Fin d) ℝ) :
    (∫ u : EuclideanSpace ℝ (Fin d),
      (u.ofLp ⬝ᵥ W.mulVec u.ofLp) * (u.ofLp ⬝ᵥ W'.mulVec u.ofLp)
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = quadTracePair W W' := by
  simp_rw [quad_mul_quad_eq_sum W W']
  rw [integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun l _ ↦
          (integrable_mul_mul_mul_stdGaussian i j k l).const_mul (W i j * W' k l)]
  have h1 (i : Fin d) :
      (∫ u : EuclideanSpace ℝ (Fin d),
        ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, (W i j * W' k l) * (u i * u j * u k * u l)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        (W i j * W' k l) *
          ((1 : Matrix (Fin d) (Fin d) ℝ) i j * (1 : Matrix (Fin d) (Fin d) ℝ) k l +
           (1 : Matrix (Fin d) (Fin d) ℝ) i k * (1 : Matrix (Fin d) (Fin d) ℝ) j l +
           (1 : Matrix (Fin d) (Fin d) ℝ) i l * (1 : Matrix (Fin d) (Fin d) ℝ) j k) := by
    rw [integral_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun l _ ↦
          (integrable_mul_mul_mul_stdGaussian i j k l).const_mul (W i j * W' k l)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l _ ↦
        (integrable_mul_mul_mul_stdGaussian i j k l).const_mul (W i j * W' k l)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦
      (integrable_mul_mul_mul_stdGaussian i j k l).const_mul (W i j * W' k l)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul, integral_mul_mul_mul_stdGaussian]
  simp_rw [h1]
  exact sum_quad_mul_quad_isserlis W W'

/-- Fourth moment of a single quadratic form under `stdGaussian`:
`E[(uᵀ W u)^2] = tr(W)^2 + tr(W Wᵀ) + tr(W^2)`. -/
@[scoped simp]
theorem integral_quad_sq_stdGaussian (W : Matrix (Fin d) (Fin d) ℝ) :
    (∫ u : EuclideanSpace ℝ (Fin d), (u.ofLp ⬝ᵥ W.mulVec u.ofLp) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = traceN1 W := by
  simp_rw [sq]
  rw [integral_quad_mul_quad_stdGaussian, quadTracePair_self]

/-! ### Section 3: Fourth cross-moment and comparison with paper formula -/

private def crossRankOneMatrix (W : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec (Wᵀ.mulVec u.ofLp) u.ofLp

private lemma dotProduct_vecMulVec_mulVec (a b v : Fin d → ℝ) :
    v ⬝ᵥ (Matrix.vecMulVec a b).mulVec v = (v ⬝ᵥ a) * (b ⬝ᵥ v) := by
  simp only [dotProduct, mulVec, vecMulVec_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma cross_factor_eq_quad (W : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    (u.ofLp ⬝ᵥ W.mulVec v.ofLp) * (v.ofLp ⬝ᵥ u.ofLp) =
      v.ofLp ⬝ᵥ (crossRankOneMatrix W u).mulVec v.ofLp := by
  rw [crossRankOneMatrix, dotProduct_vecMulVec_mulVec]
  have h1 : v.ofLp ⬝ᵥ Wᵀ.mulVec u.ofLp = u.ofLp ⬝ᵥ W.mulVec v.ofLp := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have h2 : u.ofLp ⬝ᵥ v.ofLp = v.ofLp ⬝ᵥ u.ofLp := dotProduct_comm _ _
  rw [h1, h2]

private lemma trace_crossRankOneMatrix (W : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    (crossRankOneMatrix W u).trace = u.ofLp ⬝ᵥ W.mulVec u.ofLp := by
  simp only [crossRankOneMatrix, Matrix.trace, Matrix.diag_apply, vecMulVec_apply,
    dotProduct, mulVec, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma trace_sq_crossRankOneMatrix (W : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    (crossRankOneMatrix W u * crossRankOneMatrix W u).trace =
      (u.ofLp ⬝ᵥ W.mulVec u.ofLp) ^ 2 := by
  rw [← trace_crossRankOneMatrix W u, sq]
  simp only [crossRankOneMatrix, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    vecMulVec_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma trace_mul_transpose_crossRankOneMatrix (W : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    (crossRankOneMatrix W u * (crossRankOneMatrix W u)ᵀ).trace =
      (u.ofLp ⬝ᵥ (W * Wᵀ).mulVec u.ofLp) *
        (u.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec u.ofLp) := by
  have h1 : (crossRankOneMatrix W u * (crossRankOneMatrix W u)ᵀ).trace =
      (∑ i : Fin d, ((Wᵀ.mulVec u.ofLp) i) ^ 2) * (∑ j : Fin d, (u j) ^ 2) := by
    simp only [crossRankOneMatrix, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, vecMulVec_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ i : Fin d, ((Wᵀ.mulVec u.ofLp) i) ^ 2) =
      u.ofLp ⬝ᵥ (W * Wᵀ).mulVec u.ofLp := by
    calc
      (∑ i : Fin d, ((Wᵀ.mulVec u.ofLp) i) ^ 2)
        = (Wᵀ.mulVec u.ofLp) ⬝ᵥ (Wᵀ.mulVec u.ofLp) := by
            simp [dotProduct, sq]
      _ = u.ofLp ⬝ᵥ (W * Wᵀ).mulVec u.ofLp := by
            rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, dotProduct_comm]
  have h3 : (∑ j : Fin d, (u j) ^ 2) =
      u.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec u.ofLp := by
    simp [dotProduct, sq]
  rw [h1, h2, h3]

private lemma traceN1_crossRankOneMatrix (W : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    traceN1 (crossRankOneMatrix W u) =
      2 * (u.ofLp ⬝ᵥ W.mulVec u.ofLp) ^ 2 +
        (u.ofLp ⬝ᵥ (W * Wᵀ).mulVec u.ofLp) *
          (u.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec u.ofLp) := by
  rw [traceN1, trace_crossRankOneMatrix, trace_mul_transpose_crossRankOneMatrix,
    trace_sq_crossRankOneMatrix]
  ring

private lemma integrable_crossRankOneMatrix_entry_mul (W : Matrix (Fin d) (Fin d) ℝ)
    (i j k l : Fin d) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      crossRankOneMatrix W u i j * crossRankOneMatrix W u k l)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hexp (u : EuclideanSpace ℝ (Fin d)) :
      crossRankOneMatrix W u i j * crossRankOneMatrix W u k l =
        ∑ r : Fin d, ∑ s : Fin d, (W r i * W s k) * (u r * u j * u s * u l) := by
    simp only [crossRankOneMatrix, vecMulVec_apply, mulVec, dotProduct, transpose_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  simp_rw [hexp]
  exact integrable_finsetSum _ fun r _ ↦
    integrable_finsetSum _ fun s _ ↦
      (integrable_mul_mul_mul_stdGaussian r j s l).const_mul (W r i * W s k)

/-- The fourth cross-moment integrand `((uᵀ W v)(vᵀ u))^2` is integrable on the product of two
independent standard Gaussian measures. -/
theorem integrable_cross_moment_four_stdGaussian (W : Matrix (Fin d) (Fin d) ℝ) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ((p.1.ofLp ⬝ᵥ W.mulVec p.2.ofLp) * (p.2.ofLp ⬝ᵥ p.1.ofLp)) ^ 2)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  have hexp (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
      ((p.1.ofLp ⬝ᵥ W.mulVec p.2.ofLp) * (p.2.ofLp ⬝ᵥ p.1.ofLp)) ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (crossRankOneMatrix W p.1 i j * crossRankOneMatrix W p.1 k l) *
            (p.2 i * p.2 j * p.2 k * p.2 l) := by
    rw [cross_factor_eq_quad W p.1 p.2, sq, quad_mul_quad_eq_sum]
  simp_rw [hexp]
  exact integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun l _ ↦
          (integrable_crossRankOneMatrix_entry_mul W i j k l).mul_prod
            (integrable_mul_mul_mul_stdGaussian i j k l)

/-- Iterated-integral form of the fourth cross-moment for two independent standard Gaussian
vectors `u, v ∼ N(0, I_d)`:
`E_u[E_v[((uᵀ W v)(vᵀ u))^2]] = 2 tr(W)^2 + (d + 4) tr(W Wᵀ) + 2 tr(W^2)`. -/
theorem integral_iterated_cross_moment_four_stdGaussian (W : Matrix (Fin d) (Fin d) ℝ) :
    (∫ u : EuclideanSpace ℝ (Fin d),
      (∫ v : EuclideanSpace ℝ (Fin d),
        ((u.ofLp ⬝ᵥ W.mulVec v.ofLp) * (v.ofLp ⬝ᵥ u.ofLp)) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)))
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      2 * W.trace ^ 2 + (d + 4 : ℝ) * (W * Wᵀ).trace + 2 * (W * W).trace := by
  have hinner (u : EuclideanSpace ℝ (Fin d)) :
      (∫ v : EuclideanSpace ℝ (Fin d),
        ((u.ofLp ⬝ᵥ W.mulVec v.ofLp) * (v.ofLp ⬝ᵥ u.ofLp)) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      2 * (u.ofLp ⬝ᵥ W.mulVec u.ofLp) ^ 2 +
        (u.ofLp ⬝ᵥ (W * Wᵀ).mulVec u.ofLp) *
          (u.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec u.ofLp) := by
    simp_rw [cross_factor_eq_quad W u]
    rw [integral_quad_sq_stdGaussian, traceN1_crossRankOneMatrix]
  simp_rw [hinner]
  have hint1 :
      Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ 2 * (u.ofLp ⬝ᵥ W.mulVec u.ofLp) ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    simpa [sq] using (integrable_quad_mul_quad_stdGaussian W W).const_mul 2
  have hint2 :
      Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
        (u.ofLp ⬝ᵥ (W * Wᵀ).mulVec u.ofLp) *
          (u.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec u.ofLp))
        (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    integrable_quad_mul_quad_stdGaussian (W * Wᵀ) 1
  rw [integral_add hint1 hint2, integral_const_mul, integral_quad_sq_stdGaussian,
    integral_quad_mul_quad_stdGaussian, quadTracePair_one_right, traceN1]
  ring

/-- Product-measure form of the fourth cross-moment for two independent standard Gaussian
vectors `(u, v)` distributed according to `(stdGaussian _).prod (stdGaussian _)`:
`E[((uᵀ W v)(vᵀ u))^2] = 2 tr(W)^2 + (d + 4) tr(W Wᵀ) + 2 tr(W^2)`. -/
theorem integral_cross_moment_four_stdGaussian (W : Matrix (Fin d) (Fin d) ℝ) :
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ((p.1.ofLp ⬝ᵥ W.mulVec p.2.ofLp) * (p.2.ofLp ⬝ᵥ p.1.ofLp)) ^ 2
      ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d))))) =
      2 * W.trace ^ 2 + (d + 4 : ℝ) * (W * Wᵀ).trace + 2 * (W * W).trace := by
  rw [integral_prod _ (integrable_cross_moment_four_stdGaussian W),
    integral_iterated_cross_moment_four_stdGaussian]

/-- Expression of the fourth cross-moment in terms of `traceN1` and `traceN2`:
`E[((uᵀ W v)(vᵀ u))^2] = 2 N₁(W) + (d + 2) N₂(W)`. -/
theorem integral_cross_moment_four_eq_traceN1_add_traceN2 (W : Matrix (Fin d) (Fin d) ℝ) :
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ((p.1.ofLp ⬝ᵥ W.mulVec p.2.ofLp) * (p.2.ofLp ⬝ᵥ p.1.ofLp)) ^ 2
      ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d))))) =
      2 * traceN1 W + (d + 2 : ℝ) * traceN2 W := by
  rw [integral_cross_moment_four_stdGaussian, traceN1, traceN2]
  ring

/-- The diagonal-heavy trace combination `3 tr(Λ_W^2) + (d + 4) tr(W Wᵀ) + tr(W^2)`, where
`Λ_W = W ⊙ I_d` is the diagonal matrix sharing the diagonal of `W`. -/
def paperCrossMomentFour (W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  3 * (∑ i : Fin d, (W i i) ^ 2) + (d + 4 : ℝ) * (W * Wᵀ).trace + (W * W).trace

theorem paperCrossMomentFour_def (W : Matrix (Fin d) (Fin d) ℝ) :
    paperCrossMomentFour W =
      3 * (∑ i : Fin d, (W i i) ^ 2) + (d + 4 : ℝ) * (W * Wᵀ).trace + (W * W).trace := by
  rfl

/-- Exact discrepancy between the true fourth cross-moment and `paperCrossMomentFour W`:
`E[((uᵀ W v)(vᵀ u))^2] - paperCrossMomentFour W = 2 tr(W)^2 + tr(W^2) - 3 ∑_i W_{ii}^2`. -/
theorem integral_cross_moment_four_sub_paper (W : Matrix (Fin d) (Fin d) ℝ) :
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ((p.1.ofLp ⬝ᵥ W.mulVec p.2.ofLp) * (p.2.ofLp ⬝ᵥ p.1.ofLp)) ^ 2
      ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin d))))) - paperCrossMomentFour W =
      2 * W.trace ^ 2 + (W * W).trace - 3 * (∑ i : Fin d, (W i i) ^ 2) := by
  rw [integral_cross_moment_four_stdGaussian, paperCrossMomentFour]
  ring

/-- For `d = 1`, the true fourth cross-moment coincides with `paperCrossMomentFour W`. -/
theorem integral_cross_moment_four_eq_paper_fin1 (W : Matrix (Fin 1) (Fin 1) ℝ) :
    (∫ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      ((p.1.ofLp ⬝ᵥ W.mulVec p.2.ofLp) * (p.2.ofLp ⬝ᵥ p.1.ofLp)) ^ 2
      ∂((stdGaussian (EuclideanSpace ℝ (Fin 1))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin 1))))) = paperCrossMomentFour W := by
  rw [← sub_eq_zero, integral_cross_moment_four_sub_paper]
  simp [Matrix.trace, Matrix.mul_apply, sq]
  ring

/-- Explicit evaluation at `d = 2` and `W = I_2`: the true fourth cross-moment is `24`. -/
theorem integral_cross_moment_four_one_fin2 :
    (∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ((p.1.ofLp ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec p.2.ofLp) *
        (p.2.ofLp ⬝ᵥ p.1.ofLp)) ^ 2
      ∂((stdGaussian (EuclideanSpace ℝ (Fin 2))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin 2))))) = 24 := by
  rw [integral_cross_moment_four_stdGaussian]
  simp [Matrix.trace_one]
  norm_num

/-- Explicit evaluation at `d = 2` and `W = I_2`: `paperCrossMomentFour I_2 = 20`. -/
theorem paperCrossMomentFour_one_fin2 :
    paperCrossMomentFour (1 : Matrix (Fin 2) (Fin 2) ℝ) = 20 := by
  simp [paperCrossMomentFour, Matrix.trace_one]
  norm_num

/-- Two-dimensional evaluation at `W = I_2` showing that the fourth standard-Gaussian
cross-moment (`24`) differs from `paperCrossMomentFour I_2` (`20`). -/
theorem integral_cross_moment_four_ne_paper_fin2 :
    (∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ((p.1.ofLp ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec p.2.ofLp) *
        (p.2.ofLp ⬝ᵥ p.1.ofLp)) ^ 2
      ∂((stdGaussian (EuclideanSpace ℝ (Fin 2))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin 2))))) ≠
      paperCrossMomentFour (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [integral_cross_moment_four_one_fin2, paperCrossMomentFour_one_fin2]
  norm_num

/-! ### Section 4: Master radial-monomial shift, sixth moment, and eighth moment -/

private lemma integral_prod_pow_stdGaussian (m : Fin d → ℕ) :
    (∫ u : EuclideanSpace ℝ (Fin d), (∏ i : Fin d, (u i) ^ (m i))
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∏ i : Fin d, (∫ t : ℝ, t ^ (m i) ∂gaussianReal 0 1) := by
  rw [← map_pi_eq_stdGaussian (ι := Fin d)]
  rw [integral_map (by fun_prop) (by fun_prop)]
  exact integral_fintype_prod_eq_prod (f := fun i (t : ℝ) ↦ t ^ (m i))

private def shiftMonomialExp (m : Fin d → ℕ) (k i : Fin d) : ℕ :=
  m i + if i = k then 2 else 0

private lemma prod_pow_shiftMonomialExp (m : Fin d → ℕ) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin d)) :
    (∏ i : Fin d, (u i) ^ (shiftMonomialExp m k i)) =
      (u k) ^ 2 * (∏ i : Fin d, (u i) ^ (m i)) := by
  have hfactor (i : Fin d) :
      (u i) ^ (shiftMonomialExp m k i) =
        (if i = k then (u k) ^ 2 else 1) * (u i) ^ (m i) := by
    dsimp [shiftMonomialExp]
    split_ifs with h
    · subst h
      rw [pow_add, mul_comm]
    · simp
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib]
  simp

private lemma integral_sq_coord_mul_prod_pow_stdGaussian (m : Fin d → ℕ) (k : Fin d) :
    (∫ u : EuclideanSpace ℝ (Fin d), (u k) ^ 2 * (∏ i : Fin d, (u i) ^ (m i))
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (m k + 1 : ℝ) *
        (∫ u : EuclideanSpace ℝ (Fin d), (∏ i : Fin d, (u i) ^ (m i))
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  simp_rw [← prod_pow_shiftMonomialExp m k]
  rw [integral_prod_pow_stdGaussian, integral_prod_pow_stdGaussian]
  have hterm (i : Fin d) :
      (∫ t : ℝ, t ^ (shiftMonomialExp m k i) ∂gaussianReal 0 1) =
        (if i = k then (m k + 1 : ℝ) else 1) *
          (∫ t : ℝ, t ^ (m i) ∂gaussianReal 0 1) := by
    dsimp [shiftMonomialExp]
    split_ifs with h
    · subst h
      exact integral_pow_add_two_gaussianReal_std (m i)
    · simp
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib]
  simp

private lemma integrable_sq_coord_mul_prod_pow_stdGaussian (m : Fin d → ℕ) (k : Fin d) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ (u k) ^ 2 * (∏ i : Fin d, (u i) ^ (m i)))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  simp_rw [← prod_pow_shiftMonomialExp m k]
  exact integrable_prod_pow_stdGaussian (shiftMonomialExp m k)

/-- Any coordinate monomial multiplied by `‖u‖^2 = u ⬝ᵥ u` is integrable under `stdGaussian`. -/
theorem integrable_norm_sq_mul_prod_pow_stdGaussian (m : Fin d → ℕ) :
    Integrable
      (fun u : EuclideanSpace ℝ (Fin d) ↦ (u.ofLp ⬝ᵥ u.ofLp) * (∏ i : Fin d, (u i) ^ (m i)))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hexp (u : EuclideanSpace ℝ (Fin d)) :
      (u.ofLp ⬝ᵥ u.ofLp) * (∏ i : Fin d, (u i) ^ (m i)) =
        ∑ k : Fin d, (u k) ^ 2 * (∏ i : Fin d, (u i) ^ (m i)) := by
    simp [dotProduct, sq, Finset.sum_mul]
  simp_rw [hexp]
  exact integrable_finsetSum _ fun k _ ↦ integrable_sq_coord_mul_prod_pow_stdGaussian m k

/-- **Master radial-monomial shift identity (first order)**:
For any exponent multi-index `m : Fin d → ℕ`, multiplying the coordinate monomial
`∏ i, (u i)^(m i)` by `u ⬝ᵥ u` multiplies its expectation under `stdGaussian` by
`d + ∑ i, m i`. -/
theorem integral_norm_sq_mul_prod_pow_stdGaussian (m : Fin d → ℕ) :
    (∫ u : EuclideanSpace ℝ (Fin d),
      (u.ofLp ⬝ᵥ u.ofLp) * (∏ i : Fin d, (u i) ^ (m i))
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (d + ∑ i : Fin d, m i : ℝ) *
        (∫ u : EuclideanSpace ℝ (Fin d), (∏ i : Fin d, (u i) ^ (m i))
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hexp (u : EuclideanSpace ℝ (Fin d)) :
      (u.ofLp ⬝ᵥ u.ofLp) * (∏ i : Fin d, (u i) ^ (m i)) =
        ∑ k : Fin d, (u k) ^ 2 * (∏ i : Fin d, (u i) ^ (m i)) := by
    simp [dotProduct, sq, Finset.sum_mul]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun k _ ↦ integrable_sq_coord_mul_prod_pow_stdGaussian m k]
  simp_rw [integral_sq_coord_mul_prod_pow_stdGaussian m]
  rw [← Finset.sum_mul]
  congr 1
  simp [Finset.sum_add_distrib, add_comm]

/-- Any coordinate monomial multiplied by `(u ⬝ᵥ u)^2` is integrable under `stdGaussian`. -/
theorem integrable_norm_pow_four_mul_prod_pow_stdGaussian (m : Fin d → ℕ) :
    Integrable
      (fun u : EuclideanSpace ℝ (Fin d) ↦
        (u.ofLp ⬝ᵥ u.ofLp) ^ 2 * (∏ i : Fin d, (u i) ^ (m i)))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hexp (u : EuclideanSpace ℝ (Fin d)) :
      (u.ofLp ⬝ᵥ u.ofLp) ^ 2 * (∏ i : Fin d, (u i) ^ (m i)) =
        ∑ k : Fin d, (u.ofLp ⬝ᵥ u.ofLp) * (∏ i : Fin d, (u i) ^ (shiftMonomialExp m k i)) := by
    simp_rw [prod_pow_shiftMonomialExp]
    rw [← Finset.mul_sum]
    have hnorm : (∑ k : Fin d, (u k) ^ 2 * ∏ i : Fin d, (u i) ^ (m i)) =
        (u.ofLp ⬝ᵥ u.ofLp) * (∏ i : Fin d, (u i) ^ (m i)) := by
      simp [dotProduct, sq, Finset.sum_mul]
    rw [hnorm]
    ring
  simp_rw [hexp]
  exact integrable_finsetSum _ fun k _ ↦
    integrable_norm_sq_mul_prod_pow_stdGaussian (shiftMonomialExp m k)

/-- **Master radial-monomial shift identity (second order)**:
For any exponent multi-index `m : Fin d → ℕ`, multiplying the coordinate monomial
`∏ i, (u i)^(m i)` by `(u ⬝ᵥ u)^2` multiplies its expectation under `stdGaussian` by
`(d + ∑ i, m i)(d + 2 + ∑ i, m i)`. -/
theorem integral_norm_pow_four_mul_prod_pow_stdGaussian (m : Fin d → ℕ) :
    (∫ u : EuclideanSpace ℝ (Fin d),
      (u.ofLp ⬝ᵥ u.ofLp) ^ 2 * (∏ i : Fin d, (u i) ^ (m i))
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (d + ∑ i : Fin d, m i : ℝ) * (d + 2 + ∑ i : Fin d, m i : ℝ) *
        (∫ u : EuclideanSpace ℝ (Fin d), (∏ i : Fin d, (u i) ^ (m i))
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hexp (u : EuclideanSpace ℝ (Fin d)) :
      (u.ofLp ⬝ᵥ u.ofLp) ^ 2 * (∏ i : Fin d, (u i) ^ (m i)) =
        ∑ k : Fin d, (u.ofLp ⬝ᵥ u.ofLp) * (∏ i : Fin d, (u i) ^ (shiftMonomialExp m k i)) := by
    simp_rw [prod_pow_shiftMonomialExp]
    rw [← Finset.mul_sum]
    have hnorm : (∑ k : Fin d, (u k) ^ 2 * ∏ i : Fin d, (u i) ^ (m i)) =
        (u.ofLp ⬝ᵥ u.ofLp) * (∏ i : Fin d, (u i) ^ (m i)) := by
      simp [dotProduct, sq, Finset.sum_mul]
    rw [hnorm]
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun k _ ↦
    integrable_norm_sq_mul_prod_pow_stdGaussian (shiftMonomialExp m k)]
  have hsum_shift (k : Fin d) :
      (∑ i : Fin d, shiftMonomialExp m k i) = (∑ i : Fin d, m i) + 2 := by
    simp [shiftMonomialExp, Finset.sum_add_distrib]
  simp_rw [integral_norm_sq_mul_prod_pow_stdGaussian, hsum_shift, prod_pow_shiftMonomialExp,
    integral_sq_coord_mul_prod_pow_stdGaussian]
  push_cast
  have hfactor :
      (∑ x : Fin d,
        (d + ((∑ i : Fin d, (m i : ℝ)) + 2)) *
          ((m x + 1 : ℝ) *
            ∫ u : EuclideanSpace ℝ (Fin d), (∏ i : Fin d, (u i) ^ (m i))
              ∂stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      (d + 2 + ∑ i : Fin d, (m i : ℝ)) *
        (∑ x : Fin d, (m x + 1 : ℝ)) *
        (∫ u : EuclideanSpace ℝ (Fin d), (∏ i : Fin d, (u i) ^ (m i))
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have h1 (x : Fin d) :
        (d + ((∑ i : Fin d, (m i : ℝ)) + 2)) *
          ((m x + 1 : ℝ) *
            ∫ u : EuclideanSpace ℝ (Fin d), (∏ i : Fin d, (u i) ^ (m i))
              ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
        (d + 2 + ∑ i : Fin d, (m i : ℝ)) * (m x + 1 : ℝ) *
          (∫ u : EuclideanSpace ℝ (Fin d), (∏ i : Fin d, (u i) ^ (m i))
            ∂stdGaussian (EuclideanSpace ℝ (Fin d))) := by ring
    simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hfactor]
  have hsum_m : (∑ x : Fin d, (m x + 1 : ℝ)) = (d + ∑ i : Fin d, (m i : ℝ)) := by
    simp [Finset.sum_add_distrib, add_comm]
  rw [hsum_m]
  ring

private def quadMonomialExp (i j k l r : Fin d) : ℕ :=
  (if r = i then 1 else 0) + (if r = j then 1 else 0) +
    (if r = k then 1 else 0) + (if r = l then 1 else 0)

private lemma prod_pow_quadMonomialExp (i j k l : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    (∏ r : Fin d, (u r) ^ (quadMonomialExp i j k l r)) = u i * u j * u k * u l := by
  have hsplit (r : Fin d) :
      (u r) ^ (quadMonomialExp i j k l r) =
        (if r = i then u i else 1) * (if r = j then u j else 1) *
          (if r = k then u k else 1) * (if r = l then u l else 1) := by
    dsimp [quadMonomialExp]
    rw [pow_add, pow_add, pow_add]
    congr 1
    · congr 1
      · congr 1
        · split_ifs with h <;> simp [h]
        · split_ifs with h <;> simp [h]
      · split_ifs with h <;> simp [h]
    · split_ifs with h <;> simp [h]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  simp

private lemma sum_quadMonomialExp (i j k l : Fin d) :
    (∑ r : Fin d, quadMonomialExp i j k l r) = 4 := by
  simp [quadMonomialExp, Finset.sum_add_distrib]

private lemma integrable_mul_mul_mul_norm_sq_stdGaussian (i j k l : Fin d) :
    Integrable
      (fun u : EuclideanSpace ℝ (Fin d) ↦ (u i * u j * u k * u l) * (u.ofLp ⬝ᵥ u.ofLp))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hexp (u : EuclideanSpace ℝ (Fin d)) :
      (u i * u j * u k * u l) * (u.ofLp ⬝ᵥ u.ofLp) =
        (u.ofLp ⬝ᵥ u.ofLp) * (∏ r : Fin d, (u r) ^ (quadMonomialExp i j k l r)) := by
    rw [prod_pow_quadMonomialExp, mul_comm]
  simp_rw [hexp]
  exact integrable_norm_sq_mul_prod_pow_stdGaussian (quadMonomialExp i j k l)

private lemma integral_mul_mul_mul_norm_sq_stdGaussian (i j k l : Fin d) :
    (∫ u : EuclideanSpace ℝ (Fin d),
      (u i * u j * u k * u l) * (u.ofLp ⬝ᵥ u.ofLp)
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (d + 4 : ℝ) *
        (∫ u : EuclideanSpace ℝ (Fin d), u i * u j * u k * u l
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hexp (u : EuclideanSpace ℝ (Fin d)) :
      (u i * u j * u k * u l) * (u.ofLp ⬝ᵥ u.ofLp) =
        (u.ofLp ⬝ᵥ u.ofLp) * (∏ r : Fin d, (u r) ^ (quadMonomialExp i j k l r)) := by
    rw [prod_pow_quadMonomialExp, mul_comm]
  simp_rw [hexp]
  rw [integral_norm_sq_mul_prod_pow_stdGaussian, sum_quadMonomialExp]
  simp_rw [prod_pow_quadMonomialExp]
  norm_num

private lemma integrable_mul_mul_mul_norm_pow_four_stdGaussian (i j k l : Fin d) :
    Integrable
      (fun u : EuclideanSpace ℝ (Fin d) ↦ (u i * u j * u k * u l) * (u.ofLp ⬝ᵥ u.ofLp) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hexp (u : EuclideanSpace ℝ (Fin d)) :
      (u i * u j * u k * u l) * (u.ofLp ⬝ᵥ u.ofLp) ^ 2 =
        (u.ofLp ⬝ᵥ u.ofLp) ^ 2 * (∏ r : Fin d, (u r) ^ (quadMonomialExp i j k l r)) := by
    rw [prod_pow_quadMonomialExp, mul_comm]
  simp_rw [hexp]
  exact integrable_norm_pow_four_mul_prod_pow_stdGaussian (quadMonomialExp i j k l)

private lemma integral_mul_mul_mul_norm_pow_four_stdGaussian (i j k l : Fin d) :
    (∫ u : EuclideanSpace ℝ (Fin d),
      (u i * u j * u k * u l) * (u.ofLp ⬝ᵥ u.ofLp) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (d + 4 : ℝ) * (d + 6 : ℝ) *
        (∫ u : EuclideanSpace ℝ (Fin d), u i * u j * u k * u l
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hexp (u : EuclideanSpace ℝ (Fin d)) :
      (u i * u j * u k * u l) * (u.ofLp ⬝ᵥ u.ofLp) ^ 2 =
        (u.ofLp ⬝ᵥ u.ofLp) ^ 2 * (∏ r : Fin d, (u r) ^ (quadMonomialExp i j k l r)) := by
    rw [prod_pow_quadMonomialExp, mul_comm]
  simp_rw [hexp]
  rw [integral_norm_pow_four_mul_prod_pow_stdGaussian, sum_quadMonomialExp]
  simp_rw [prod_pow_quadMonomialExp]
  push_cast
  ring

/-- Sixth-moment coordinate identity `E[u_i^4 ‖u‖^2] = 3(d + 4)` under `stdGaussian`. -/
@[scoped simp]
theorem integral_pow_four_mul_norm_sq_stdGaussian (i : Fin d) :
    (∫ u : EuclideanSpace ℝ (Fin d), (u i) ^ 4 * (u.ofLp ⬝ᵥ u.ofLp)
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = 3 * (d + 4 : ℝ) := by
  have hp (u : EuclideanSpace ℝ (Fin d)) : (u i) ^ 4 = u i * u i * u i * u i := by ring
  simp_rw [hp]
  rw [integral_mul_mul_mul_norm_sq_stdGaussian, integral_mul_mul_mul_stdGaussian]
  simp
  ring

/-- Sixth-moment off-diagonal coordinate identity `E[u_i^2 u_j^2 ‖u‖^2] = d + 4` for `i ≠ j`
under `stdGaussian`. -/
theorem integral_sq_mul_sq_mul_norm_sq_stdGaussian {i j : Fin d} (hij : i ≠ j) :
    (∫ u : EuclideanSpace ℝ (Fin d), (u i) ^ 2 * (u j) ^ 2 * (u.ofLp ⬝ᵥ u.ofLp)
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = (d + 4 : ℝ) := by
  have hp (u : EuclideanSpace ℝ (Fin d)) :
      (u i) ^ 2 * (u j) ^ 2 = u i * u i * u j * u j := by ring
  simp_rw [hp]
  rw [integral_mul_mul_mul_norm_sq_stdGaussian, integral_mul_mul_mul_stdGaussian]
  simp [hij]

/-- Eighth-moment coordinate identity `E[u_i^4 ‖u‖^4] = 3(d + 4)(d + 6)` under `stdGaussian`. -/
@[scoped simp]
theorem integral_pow_four_mul_norm_pow_four_stdGaussian (i : Fin d) :
    (∫ u : EuclideanSpace ℝ (Fin d), (u i) ^ 4 * (u.ofLp ⬝ᵥ u.ofLp) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = 3 * (d + 4 : ℝ) * (d + 6 : ℝ) := by
  have hp (u : EuclideanSpace ℝ (Fin d)) : (u i) ^ 4 = u i * u i * u i * u i := by ring
  simp_rw [hp]
  rw [integral_mul_mul_mul_norm_pow_four_stdGaussian, integral_mul_mul_mul_stdGaussian]
  simp
  ring

/-- Eighth-moment off-diagonal coordinate identity `E[u_i^2 u_j^2 ‖u‖^4] = (d + 4)(d + 6)`
for `i ≠ j` under `stdGaussian`. -/
theorem integral_sq_mul_sq_mul_norm_pow_four_stdGaussian {i j : Fin d} (hij : i ≠ j) :
    (∫ u : EuclideanSpace ℝ (Fin d), (u i) ^ 2 * (u j) ^ 2 * (u.ofLp ⬝ᵥ u.ofLp) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = (d + 4 : ℝ) * (d + 6 : ℝ) := by
  have hp (u : EuclideanSpace ℝ (Fin d)) :
      (u i) ^ 2 * (u j) ^ 2 = u i * u i * u j * u j := by ring
  simp_rw [hp]
  rw [integral_mul_mul_mul_norm_pow_four_stdGaussian, integral_mul_mul_mul_stdGaussian]
  simp [hij]

private lemma integral_quad_mul_quad_mul_weight_stdGaussian
    (W W' : Matrix (Fin d) (Fin d) ℝ) (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (hint : ∀ i j k l : Fin d,
      Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ (u i * u j * u k * u l) * ϕ u)
        (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hval : ∀ i j k l : Fin d,
      (∫ u : EuclideanSpace ℝ (Fin d), (u i * u j * u k * u l) * ϕ u
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
        c * (∫ u : EuclideanSpace ℝ (Fin d), u i * u j * u k * u l
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    (∫ u : EuclideanSpace ℝ (Fin d),
      (u.ofLp ⬝ᵥ W.mulVec u.ofLp) * (u.ofLp ⬝ᵥ W'.mulVec u.ofLp) * ϕ u
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      c * quadTracePair W W' := by
  have hexp (u : EuclideanSpace ℝ (Fin d)) :
      (u.ofLp ⬝ᵥ W.mulVec u.ofLp) * (u.ofLp ⬝ᵥ W'.mulVec u.ofLp) * ϕ u =
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (W i j * W' k l) * ((u i * u j * u k * u l) * ϕ u) := by
    rw [quad_mul_quad_eq_sum W W' u]
    simp only [Finset.sum_mul, mul_assoc]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun l _ ↦
          (hint i j k l).const_mul (W i j * W' k l)]
  have h1 (i : Fin d) :
      (∫ u : EuclideanSpace ℝ (Fin d),
        ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (W i j * W' k l) * ((u i * u j * u k * u l) * ϕ u)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      c *
        ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (W i j * W' k l) *
            ((1 : Matrix (Fin d) (Fin d) ℝ) i j * (1 : Matrix (Fin d) (Fin d) ℝ) k l +
             (1 : Matrix (Fin d) (Fin d) ℝ) i k * (1 : Matrix (Fin d) (Fin d) ℝ) j l +
             (1 : Matrix (Fin d) (Fin d) ℝ) i l * (1 : Matrix (Fin d) (Fin d) ℝ) j k) := by
    rw [integral_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun l _ ↦
          (hint i j k l).const_mul (W i j * W' k l)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l _ ↦
        (hint i j k l).const_mul (W i j * W' k l)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦
      (hint i j k l).const_mul (W i j * W' k l)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul, hval, integral_mul_mul_mul_stdGaussian]
    ring
  simp_rw [h1, ← Finset.mul_sum]
  rw [sum_quad_mul_quad_isserlis]

/-- Sixth moment of two quadratic forms weighted by `‖u‖^2 = u ⬝ᵥ u` under `stdGaussian`:
`E[(uᵀ W u)(uᵀ W' u) ‖u‖^2] = (d + 4)(tr(W) tr(W') + tr(W' Wᵀ) + tr(W W'))`. -/
theorem integral_quad_mul_quad_norm_sq_stdGaussian (W W' : Matrix (Fin d) (Fin d) ℝ) :
    (∫ u : EuclideanSpace ℝ (Fin d),
      (u.ofLp ⬝ᵥ W.mulVec u.ofLp) * (u.ofLp ⬝ᵥ W'.mulVec u.ofLp) * (u.ofLp ⬝ᵥ u.ofLp)
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (d + 4 : ℝ) * quadTracePair W W' :=
  integral_quad_mul_quad_mul_weight_stdGaussian W W' (fun u ↦ u.ofLp ⬝ᵥ u.ofLp) (d + 4 : ℝ)
    integrable_mul_mul_mul_norm_sq_stdGaussian integral_mul_mul_mul_norm_sq_stdGaussian

/-- Sixth moment of a squared quadratic form weighted by `‖u‖^2`:
`E[(uᵀ W u)^2 ‖u‖^2] = (d + 4) N₁(W)`. -/
@[scoped simp]
theorem integral_quad_sq_norm_sq_stdGaussian (W : Matrix (Fin d) (Fin d) ℝ) :
    (∫ u : EuclideanSpace ℝ (Fin d),
      (u.ofLp ⬝ᵥ W.mulVec u.ofLp) ^ 2 * (u.ofLp ⬝ᵥ u.ofLp)
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (d + 4 : ℝ) * traceN1 W := by
  simp_rw [sq]
  rw [integral_quad_mul_quad_norm_sq_stdGaussian, quadTracePair_self]

/-- Sixth moment of a single quadratic form weighted by `‖u‖^4`:
`E[(uᵀ W u) ‖u‖^4] = (d + 2)(d + 4) tr(W)`. -/
@[scoped simp]
theorem integral_quad_norm_pow_four_stdGaussian (W : Matrix (Fin d) (Fin d) ℝ) :
    (∫ u : EuclideanSpace ℝ (Fin d),
      (u.ofLp ⬝ᵥ W.mulVec u.ofLp) * (u.ofLp ⬝ᵥ u.ofLp) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (d + 2 : ℝ) * (d + 4 : ℝ) * W.trace := by
  have h1 := integral_quad_mul_quad_norm_sq_stdGaussian W 1
  simp only [one_mulVec, sq, ← mul_assoc, quadTracePair_one_right] at h1 ⊢
  linarith

/-- Eighth moment of two quadratic forms weighted by `‖u‖^4 = (u ⬝ᵥ u)^2` under `stdGaussian`:
`E[(uᵀ W u)(uᵀ W' u) ‖u‖^4] = (d + 4)(d + 6)(tr(W) tr(W') + tr(W' Wᵀ) + tr(W W'))`. -/
theorem integral_quad_mul_quad_norm_pow_four_stdGaussian (W W' : Matrix (Fin d) (Fin d) ℝ) :
    (∫ u : EuclideanSpace ℝ (Fin d),
      (u.ofLp ⬝ᵥ W.mulVec u.ofLp) * (u.ofLp ⬝ᵥ W'.mulVec u.ofLp) * (u.ofLp ⬝ᵥ u.ofLp) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (d + 4 : ℝ) * (d + 6 : ℝ) * quadTracePair W W' :=
  integral_quad_mul_quad_mul_weight_stdGaussian W W' (fun u ↦ (u.ofLp ⬝ᵥ u.ofLp) ^ 2)
    ((d + 4 : ℝ) * (d + 6 : ℝ))
    integrable_mul_mul_mul_norm_pow_four_stdGaussian
    integral_mul_mul_mul_norm_pow_four_stdGaussian

/-- Eighth moment of a squared quadratic form weighted by `‖u‖^4`:
`E[(uᵀ W u)^2 ‖u‖^4] = (d + 4)(d + 6) N₁(W)`. -/
@[scoped simp]
theorem integral_quad_sq_norm_pow_four_stdGaussian (W : Matrix (Fin d) (Fin d) ℝ) :
    (∫ u : EuclideanSpace ℝ (Fin d),
      (u.ofLp ⬝ᵥ W.mulVec u.ofLp) ^ 2 * (u.ofLp ⬝ᵥ u.ofLp) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (d + 4 : ℝ) * (d + 6 : ℝ) * traceN1 W := by
  calc
    (∫ u : EuclideanSpace ℝ (Fin d),
      (u.ofLp ⬝ᵥ W.mulVec u.ofLp) ^ 2 * (u.ofLp ⬝ᵥ u.ofLp) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)))
      = (∫ u : EuclideanSpace ℝ (Fin d),
          (u.ofLp ⬝ᵥ W.mulVec u.ofLp) * (u.ofLp ⬝ᵥ W.mulVec u.ofLp) *
            (u.ofLp ⬝ᵥ u.ofLp) ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) := by
          congr 1 with u
          ring
    _ = (d + 4 : ℝ) * (d + 6 : ℝ) * traceN1 W := by
          rw [integral_quad_mul_quad_norm_pow_four_stdGaussian, quadTracePair_self]

/-! ### Section 5: Sample-matrix fourth-moment identity -/

variable {n : ℕ}

/-- The `n × d` sample matrix whose rows are `n` vectors in `EuclideanSpace ℝ (Fin d)`. -/
def sampleMatrix (X_bar : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun l i ↦ (X_bar l) i

@[simp]
theorem sampleMatrix_apply (X_bar : Fin n → EuclideanSpace ℝ (Fin d)) (l : Fin n) (i : Fin d) :
    sampleMatrix X_bar l i = (X_bar l) i := by rfl

private lemma gram_mul_cov_mul_gram_apply (X_bar : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    ((sampleMatrix X_bar)ᵀ * (sampleMatrix X_bar) * S *
      (sampleMatrix X_bar)ᵀ * (sampleMatrix X_bar)) i j =
      ∑ p : Fin d, ∑ k : Fin d, ∑ l₁ : Fin n, ∑ l₂ : Fin n,
        S k p * (X_bar l₁ i * X_bar l₁ k * X_bar l₂ p * X_bar l₂ j) := by
  have hassoc :
      (sampleMatrix X_bar)ᵀ * (sampleMatrix X_bar) * S *
        (sampleMatrix X_bar)ᵀ * (sampleMatrix X_bar) =
      ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar) * S *
        ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc]
  have hgram (a b : Fin d) :
      ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar) a b =
        ∑ l : Fin n, X_bar l a * X_bar l b := by
    simp [Matrix.mul_apply]
  have hstep1 :
      (((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar) * S *
        ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar)) i j =
        ∑ p : Fin d, ∑ k : Fin d,
          ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar) i k * S k p *
            ((sampleMatrix X_bar)ᵀ * sampleMatrix X_bar) p j := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [hstep1]
  simp_rw [hgram]
  have hstep2 (p k : Fin d) :
      (∑ l₁ : Fin n, X_bar l₁ i * X_bar l₁ k) * S k p *
        (∑ l₂ : Fin n, X_bar l₂ p * X_bar l₂ j) =
      ∑ l₁ : Fin n, ∑ l₂ : Fin n,
        S k p * (X_bar l₁ i * X_bar l₁ k * X_bar l₂ p * X_bar l₂ j) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₂ _ ↦ by ring
  simp_rw [hstep2]

private def sampleTwoRowFactor (l₁ l₂ : Fin n) (i k p j : Fin d) (l : Fin n)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if l = l₁ then u i * u k else if l = l₂ then u p * u j else 1

private lemma prod_sampleTwoRowFactor {l₁ l₂ : Fin n} (hne : l₁ ≠ l₂) (i k p j : Fin d)
    (X_bar : Fin n → EuclideanSpace ℝ (Fin d)) :
    (∏ l : Fin n, sampleTwoRowFactor l₁ l₂ i k p j l (X_bar l)) =
      X_bar l₁ i * X_bar l₁ k * X_bar l₂ p * X_bar l₂ j := by
  have hsplit (l : Fin n) :
      sampleTwoRowFactor l₁ l₂ i k p j l (X_bar l) =
        (if l = l₁ then X_bar l₁ i * X_bar l₁ k else 1) *
          (if l = l₂ then X_bar l₂ p * X_bar l₂ j else 1) := by
    dsimp [sampleTwoRowFactor]
    by_cases h1 : l = l₁
    · subst h1
      simp [hne]
    · by_cases h2 : l = l₂
      · subst h2
        simp [h1]
      · simp [h1, h2]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  simp [mul_assoc]

private lemma integrable_sampleTwoRowFactor (l₁ l₂ : Fin n) (i k p j : Fin d) (l : Fin n) :
    Integrable (sampleTwoRowFactor l₁ l₂ i k p j l)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  unfold sampleTwoRowFactor
  split_ifs
  · exact integrable_mul_stdGaussian i k
  · exact integrable_mul_stdGaussian p j
  · exact integrable_const 1

private lemma integrable_four_entry_pi_stdGaussian (l₁ l₂ : Fin n) (i k p j : Fin d) :
    Integrable
      (fun X_bar : Fin n → EuclideanSpace ℝ (Fin d) ↦
        X_bar l₁ i * X_bar l₁ k * X_bar l₂ p * X_bar l₂ j)
      (Measure.pi (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  by_cases h : l₁ = l₂
  · subst h
    have hmp := measurePreserving_eval
      (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) l₁
    exact hmp.integrable_comp_of_integrable (integrable_mul_mul_mul_stdGaussian i k p j)
  · simp_rw [← prod_sampleTwoRowFactor h i k p j]
    exact Integrable.fintype_prod (f := sampleTwoRowFactor l₁ l₂ i k p j)
      (integrable_sampleTwoRowFactor l₁ l₂ i k p j)

private lemma integral_four_entry_pi_stdGaussian (l₁ l₂ : Fin n) (i k p j : Fin d) :
    (∫ X_bar : Fin n → EuclideanSpace ℝ (Fin d),
      X_bar l₁ i * X_bar l₁ k * X_bar l₂ p * X_bar l₂ j
      ∂Measure.pi (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      (1 : Matrix (Fin d) (Fin d) ℝ) i k * (1 : Matrix (Fin d) (Fin d) ℝ) p j +
        (if l₁ = l₂ then
          (1 : Matrix (Fin d) (Fin d) ℝ) i p * (1 : Matrix (Fin d) (Fin d) ℝ) k j +
            (1 : Matrix (Fin d) (Fin d) ℝ) i j * (1 : Matrix (Fin d) (Fin d) ℝ) k p
        else 0) := by
  by_cases h : l₁ = l₂
  · subst h
    have hmp := measurePreserving_eval
      (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) l₁
    have hg : AEStronglyMeasurable
        (fun u : EuclideanSpace ℝ (Fin d) ↦ u i * u k * u p * u j)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      (integrable_mul_mul_mul_stdGaussian i k p j).aestronglyMeasurable
    have hcomp :
        (∫ X_bar : Fin n → EuclideanSpace ℝ (Fin d),
          X_bar l₁ i * X_bar l₁ k * X_bar l₁ p * X_bar l₁ j
          ∂Measure.pi (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))) =
        (∫ u : EuclideanSpace ℝ (Fin d), u i * u k * u p * u j
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      symm
      conv_lhs => rw [← hmp.map_eq]
      exact integral_map (measurable_pi_apply l₁).aemeasurable (by rw [hmp.map_eq]; exact hg)
    rw [hcomp, integral_mul_mul_mul_stdGaussian]
    simp [add_assoc]
  · have hite :
        (if l₁ = l₂ then
          (1 : Matrix (Fin d) (Fin d) ℝ) i p * (1 : Matrix (Fin d) (Fin d) ℝ) k j +
            (1 : Matrix (Fin d) (Fin d) ℝ) i j * (1 : Matrix (Fin d) (Fin d) ℝ) k p
        else 0) = 0 := by
      simp [h]
    rw [hite, add_zero]
    simp_rw [← prod_sampleTwoRowFactor h i k p j]
    rw [integral_fintype_prod_eq_prod (f := sampleTwoRowFactor l₁ l₂ i k p j)]
    have hterm (l : Fin n) :
        (∫ u : EuclideanSpace ℝ (Fin d), sampleTwoRowFactor l₁ l₂ i k p j l u
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
        (if l = l₁ then (1 : Matrix (Fin d) (Fin d) ℝ) i k else 1) *
          (if l = l₂ then (1 : Matrix (Fin d) (Fin d) ℝ) p j else 1) := by
      dsimp [sampleTwoRowFactor]
      by_cases h1 : l = l₁
      · subst h1
        simp [h, integral_mul_stdGaussian]
      · by_cases h2 : l = l₂
        · subst h2
          simp [h1, integral_mul_stdGaussian]
        · simp [h1, h2]
    simp_rw [hterm, Finset.prod_mul_distrib]
    simp

/-- Each entry of `X_barᵀ X_bar S X_barᵀ X_bar` is integrable under the product of `n`
independent standard Gaussian row distributions. -/
theorem integrable_gram_mul_cov_mul_gram_apply (S : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    Integrable
      (fun X_bar : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ((sampleMatrix X_bar)ᵀ * (sampleMatrix X_bar) * S *
          (sampleMatrix X_bar)ᵀ * (sampleMatrix X_bar)) i j)
      (Measure.pi (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  simp_rw [gram_mul_cov_mul_gram_apply]
  exact integrable_finsetSum _ fun p _ ↦
    integrable_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l₁ _ ↦
        integrable_finsetSum _ fun l₂ _ ↦
          (integrable_four_entry_pi_stdGaussian l₁ l₂ i k p j).const_mul (S k p)

/-- General (not necessarily symmetric `S`) entrywise expectation of
`X_barᵀ X_bar S X_barᵀ X_bar` for `n` independent standard Gaussian rows:
`E[(X_barᵀ X_bar S X_barᵀ X_bar)_{ij}] = n^2 S_{ij} + n S_{ji} + n tr(S) I_{ij}`. -/
theorem integral_gram_mul_cov_mul_gram_apply_general (S : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) :
    (∫ X_bar : Fin n → EuclideanSpace ℝ (Fin d),
      ((sampleMatrix X_bar)ᵀ * (sampleMatrix X_bar) * S *
        (sampleMatrix X_bar)ᵀ * (sampleMatrix X_bar)) i j
      ∂Measure.pi (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      (n : ℝ) ^ 2 * S i j + (n : ℝ) * S j i +
        (n : ℝ) * S.trace * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  simp_rw [gram_mul_cov_mul_gram_apply]
  rw [integral_finsetSum _ fun p _ ↦
    integrable_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l₁ _ ↦
        integrable_finsetSum _ fun l₂ _ ↦
          (integrable_four_entry_pi_stdGaussian l₁ l₂ i k p j).const_mul (S k p)]
  have hpk (p k : Fin d) :
      (∫ X_bar : Fin n → EuclideanSpace ℝ (Fin d),
        ∑ l₁ : Fin n, ∑ l₂ : Fin n,
          S k p * (X_bar l₁ i * X_bar l₁ k * X_bar l₂ p * X_bar l₂ j)
        ∂Measure.pi (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      (n : ℝ) ^ 2 * (S k p * ((1 : Matrix (Fin d) (Fin d) ℝ) i k *
        (1 : Matrix (Fin d) (Fin d) ℝ) p j)) +
      (n : ℝ) * (S k p * ((1 : Matrix (Fin d) (Fin d) ℝ) i p *
        (1 : Matrix (Fin d) (Fin d) ℝ) k j)) +
      (n : ℝ) * (S k p * ((1 : Matrix (Fin d) (Fin d) ℝ) i j *
        (1 : Matrix (Fin d) (Fin d) ℝ) k p)) := by
    rw [integral_finsetSum _ fun l₁ _ ↦
      integrable_finsetSum _ fun l₂ _ ↦
        (integrable_four_entry_pi_stdGaussian l₁ l₂ i k p j).const_mul (S k p)]
    have hl1 (l₁ : Fin n) :
        (∫ X_bar : Fin n → EuclideanSpace ℝ (Fin d),
          ∑ l₂ : Fin n, S k p * (X_bar l₁ i * X_bar l₁ k * X_bar l₂ p * X_bar l₂ j)
          ∂Measure.pi (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))) =
        S k p * ((n : ℝ) * ((1 : Matrix (Fin d) (Fin d) ℝ) i k *
          (1 : Matrix (Fin d) (Fin d) ℝ) p j) +
          ((1 : Matrix (Fin d) (Fin d) ℝ) i p * (1 : Matrix (Fin d) (Fin d) ℝ) k j +
            (1 : Matrix (Fin d) (Fin d) ℝ) i j * (1 : Matrix (Fin d) (Fin d) ℝ) k p)) := by
      rw [integral_finsetSum _ fun l₂ _ ↦
        (integrable_four_entry_pi_stdGaussian l₁ l₂ i k p j).const_mul (S k p)]
      simp_rw [integral_const_mul, integral_four_entry_pi_stdGaussian, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_add_distrib]
      simp
    simp_rw [hl1]
    simp
    ring
  have hp (p : Fin d) :
      (∫ X_bar : Fin n → EuclideanSpace ℝ (Fin d),
        ∑ k : Fin d, ∑ l₁ : Fin n, ∑ l₂ : Fin n,
          S k p * (X_bar l₁ i * X_bar l₁ k * X_bar l₂ p * X_bar l₂ j)
        ∂Measure.pi (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      (n : ℝ) ^ 2 * (S i p * (1 : Matrix (Fin d) (Fin d) ℝ) p j) +
      (n : ℝ) * (S j p * (1 : Matrix (Fin d) (Fin d) ℝ) i p) +
      (n : ℝ) * (S p p * (1 : Matrix (Fin d) (Fin d) ℝ) i j) := by
    rw [integral_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l₁ _ ↦
        integrable_finsetSum _ fun l₂ _ ↦
          (integrable_four_entry_pi_stdGaussian l₁ l₂ i k p j).const_mul (S k p)]
    simp_rw [hpk p]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    simp [Matrix.one_apply]
  simp_rw [hp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have htr : (∑ p : Fin d, S p p * (1 : Matrix (Fin d) (Fin d) ℝ) i j) =
      S.trace * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    rw [← Finset.sum_mul]
    rfl
  rw [htr]
  simp [Matrix.one_apply]

/-- Sample-covariance fourth-moment matrix identity for symmetric `S`:
`E[(X_barᵀ X_bar S X_barᵀ X_bar)_{ij}] = n(n + 1) S_{ij} + n tr(S) I_{ij}`. -/
theorem integral_gram_mul_cov_mul_gram_apply {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsSymm) (i j : Fin d) :
    (∫ X_bar : Fin n → EuclideanSpace ℝ (Fin d),
      ((sampleMatrix X_bar)ᵀ * (sampleMatrix X_bar) * S *
        (sampleMatrix X_bar)ᵀ * (sampleMatrix X_bar)) i j
      ∂Measure.pi (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      (n : ℝ) * (n + 1 : ℝ) * S i j +
        (n : ℝ) * S.trace * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  rw [integral_gram_mul_cov_mul_gram_apply_general]
  have hji : S j i = S i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hS i) j
  rw [hji]
  ring

/-- Isotropic specialization `S = I_d` of the sample-covariance fourth-moment identity:
`E[(X_barᵀ X_bar X_barᵀ X_bar)_{ij}] = n(n + d + 1) I_{ij}`. -/
theorem integral_gram_sq_apply (i j : Fin d) :
    (∫ X_bar : Fin n → EuclideanSpace ℝ (Fin d),
      ((sampleMatrix X_bar)ᵀ * (sampleMatrix X_bar) *
        (sampleMatrix X_bar)ᵀ * (sampleMatrix X_bar)) i j
      ∂Measure.pi (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      (n : ℝ) * (n + d + 1 : ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  have h1 := integral_gram_mul_cov_mul_gram_apply (n := n)
    (Matrix.isSymm_one : (1 : Matrix (Fin d) (Fin d) ℝ).IsSymm) i j
  simp only [Matrix.mul_one, Matrix.trace_one, Fintype.card_fin] at h1
  rw [h1]
  ring

/-- Trace expectation identity used in the independent-data loss expansion:
`E[tr(W_barᵀ W_bar X_barᵀ X_bar S X_barᵀ X_bar)] =
  n(n + 1) tr(S W_barᵀ W_bar) + n tr(S) tr(W_bar W_barᵀ)`. -/
theorem integral_trace_mul_gram_mul_cov_mul_gram {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsSymm) (W_bar : Matrix (Fin d) (Fin d) ℝ) :
    (∫ X_bar : Fin n → EuclideanSpace ℝ (Fin d),
      (W_barᵀ * W_bar *
        ((sampleMatrix X_bar)ᵀ * (sampleMatrix X_bar) * S *
          (sampleMatrix X_bar)ᵀ * (sampleMatrix X_bar))).trace
      ∂Measure.pi (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      (n : ℝ) * (n + 1 : ℝ) * (S * (W_barᵀ * W_bar)).trace +
        (n : ℝ) * S.trace * (W_bar * W_barᵀ).trace := by
  have hexp (X_bar : Fin n → EuclideanSpace ℝ (Fin d)) :
      (W_barᵀ * W_bar *
        ((sampleMatrix X_bar)ᵀ * (sampleMatrix X_bar) * S *
          (sampleMatrix X_bar)ᵀ * (sampleMatrix X_bar))).trace =
        ∑ i : Fin d, ∑ j : Fin d,
          (W_barᵀ * W_bar) i j *
            ((sampleMatrix X_bar)ᵀ * (sampleMatrix X_bar) * S *
              (sampleMatrix X_bar)ᵀ * (sampleMatrix X_bar)) j i := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦
      (integrable_gram_mul_cov_mul_gram_apply S j i).const_mul ((W_barᵀ * W_bar) i j)]
  have hrow (i : Fin d) :
      (∫ X_bar : Fin n → EuclideanSpace ℝ (Fin d),
        ∑ j : Fin d,
          (W_barᵀ * W_bar) i j *
            ((sampleMatrix X_bar)ᵀ * (sampleMatrix X_bar) * S *
              (sampleMatrix X_bar)ᵀ * (sampleMatrix X_bar)) j i
        ∂Measure.pi (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      (n : ℝ) * (n + 1 : ℝ) * (W_barᵀ * W_bar * S) i i +
        (n : ℝ) * S.trace * (W_barᵀ * W_bar) i i := by
    rw [integral_finsetSum _ fun j _ ↦
      (integrable_gram_mul_cov_mul_gram_apply S j i).const_mul ((W_barᵀ * W_bar) i j)]
    simp_rw [integral_const_mul, integral_gram_mul_cov_mul_gram_apply hS]
    have hsplit (j : Fin d) :
        (W_barᵀ * W_bar) i j *
          ((n : ℝ) * (n + 1 : ℝ) * S j i +
            (n : ℝ) * S.trace * (1 : Matrix (Fin d) (Fin d) ℝ) j i) =
        (n : ℝ) * (n + 1 : ℝ) * ((W_barᵀ * W_bar) i j * S j i) +
          (n : ℝ) * S.trace * ((W_barᵀ * W_bar) i j * (1 : Matrix (Fin d) (Fin d) ℝ) j i) := by
      ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have htr1 : (∑ i : Fin d, (W_barᵀ * W_bar * S) i i) = (S * (W_barᵀ * W_bar)).trace := by
    change (W_barᵀ * W_bar * S).trace = (S * (W_barᵀ * W_bar)).trace
    exact trace_mul_comm (W_barᵀ * W_bar) S
  have htr2 : (∑ i : Fin d, (W_barᵀ * W_bar) i i) = (W_bar * W_barᵀ).trace := by
    change (W_barᵀ * W_bar).trace = (W_bar * W_barᵀ).trace
    exact trace_mul_comm W_barᵀ W_bar
  rw [htr1, htr2]

end Papers.arxiv_2407_10005
