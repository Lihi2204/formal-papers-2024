module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takeru Matsuda, Yuji Nakatsukasa,
   "Polynomial approximation of noisy functions", arXiv:2410.02317,
   https://arxiv.org/abs/2410.02317v2, DOI: https://doi.org/10.1007/s00211-025-01485-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02317.WeightedLeastSquares
public import PaperLib.Probability.Concentration.SubexponentialParam
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Pointwise and Uniform Concentration for `NoisyChebtrunc`

This module formalizes Section 4 of Matsuda and Nakatsukasa, *"Polynomial approximation of noisy
functions"* (`arXiv:2410.02317v2`), establishing non-asymptotic pointwise and uniform ($L^\infty$)
high-probability error bounds for truncated Chebyshev–Lobatto polynomial approximation
(`NoisyChebtrunc`) under independent sub-Gaussian and two-parameter sub-exponential noise.

## Main declarations

* `chebyshevSmootherVec_sum_sq_le` and `chebyshevSmootherVec_sup_abs_pos`: Euclidean norm bound
  $\|s(x)\|_2^2 \le 4(n + 1)/N$ (`norm_s`) and positivity of $\max_i |s_i(x)|$ for $x \in [-1, 1]$.
* `noisyChebtruncPoly_eval_sub_eq_dotProduct`, `abs_noisyChebtruncPoly_eval_sub_poly_le`, and
  `abs_noisyChebtruncPoly_eval_sub_le`: deterministic bias-noise decomposition (`eq:bias`, eq. 615,
  622, 609).
* `measureReal_abs_sub_gt_le_sub_poly`, `measureReal_abs_sub_poly_gt_le_dotProduct`, and
  `measureReal_abs_sub_gt_le_dotProduct`: probabilistic tail reductions (`pointwise_1`,
  `pointwise_2`, `pointwise_3`).
* `abs_eval_le_lebesgue_sup_clenshawCurtisNode`: uniform polynomial bound via the Chebyshev–Lobatto
  Lebesgue constant (`ineq2`, eq. 750).
* `pointwise_concentration_subgaussian` and `pointwise_concentration_subgaussian_centered`:
  Theorem 4.1 (`thm:point`, eq. 647–652) pointwise sub-Gaussian tail bound.
* `subexpThreshold` and `pointwise_concentration_subexponential_of_le` /
  `pointwise_concentration_subexponential_of_gt`: Theorem 4.2 (`thm:point2`, eq. 669–681) pointwise
  two-regime sub-exponential tail bound.
* `uniform_nodal_concentration_subgaussian` and `uniform_concentration_subgaussian`: nodal union
  bound (`ineq1`, eq. 727) and Theorem 4.3 (`thm:infnorm`, eq. 713–719) uniform sub-Gaussian
  concentration.
* `subexpThresholdMin`, `subexpThresholdMax`, `uniform_concentration_subexponential_of_le`,
  `uniform_concentration_subexponential_of_gt`, and `uniform_concentration_subexponential`:
  Theorem 4.4 (`thm:infnorm2`, eq. 762–776) uniform sub-exponential concentration.
* `exists_subgaussian_concentration_witness` and `exists_subexponential_concentration_witness`:
  intended-domain non-vacuity witnesses for Gaussian and Laplace noise on `Fin 3 → ℝ`.

All results are proved under standard Lean axioms.
-/

public section

open MeasureTheory
open scoped Matrix Polynomial Real NNReal ProbabilityTheory

namespace Papers.arxiv_2410_02317

/-! ### Section 4.0: Smoother Norm Bounds, Deterministic Bias-Noise Split, and `ineq2` -/

private lemma abs_eval_T_le_one (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.T ℝ k).eval x| ≤ 1 := by
  have hxcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
  rw [← hxcos, Polynomial.Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

/-- **Smoother vector $\ell_2$ bound (`norm_s`, eq. 549)**: for $1 \le N$, $n < N$, and
$x \in [-1, 1]$,
$$\|s(x)\|_2^2 = \sum_{i=0}^N s_i(x)^2 \le \frac{4(n + 1)}{N}.$$ -/
theorem chebyshevSmootherVec_sum_sq_le {N n : ℕ} (hN : 1 ≤ N) (hn : n < N)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ i : Fin (N + 1), (chebyshevSmootherVec N n x i) ^ 2 ≤ 4 * ((n : ℝ) + 1) / (N : ℝ) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let V := Polynomial.Chebyshev.chebyshevLobattoVandermonde N n
  let W := Matrix.diagonal (Polynomial.Chebyshev.chebyshevLobattoWeight N)
  let u : Fin (n + 1) → ℝ := fun j ↦
    (1 / Polynomial.Chebyshev.chebyshevLobattoNormFactor N ⟨j.1, by omega⟩) *
      (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval x
  have hs_eq : ∀ i : Fin (N + 1),
      chebyshevSmootherVec N n x i =
        Polynomial.Chebyshev.chebyshevLobattoWeight N i * (V *ᵥ u) i := by
    intro i
    simp only [chebyshevSmootherVec_apply, Matrix.mulVec, dotProduct, V,
      Polynomial.Chebyshev.chebyshevLobattoVandermonde_apply, u]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dite_eq_left (by omega)]
    ring
  have hw_le_one : ∀ i : Fin (N + 1), Polynomial.Chebyshev.chebyshevLobattoWeight N i ≤ 1 := by
    intro i
    rw [Polynomial.Chebyshev.chebyshevLobattoWeight_def]
    split_ifs <;> norm_num
  have hsum_w :
      ∑ i : Fin (N + 1), (chebyshevSmootherVec N n x i) ^ 2 ≤
        ∑ i : Fin (N + 1),
          Polynomial.Chebyshev.chebyshevLobattoWeight N i * ((V *ᵥ u) i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hs_eq i, mul_pow, sq]
    have hw0 : 0 ≤ Polynomial.Chebyshev.chebyshevLobattoWeight N i :=
      (Polynomial.Chebyshev.chebyshevLobattoWeight_pos N i).le
    have hsq0 : 0 ≤ ((V *ᵥ u) i) ^ 2 := sq_nonneg _
    nlinarith [mul_nonneg hw0 (sub_nonneg.mpr (hw_le_one i))]
  have hgram :
      ∑ i : Fin (N + 1), Polynomial.Chebyshev.chebyshevLobattoWeight N i * ((V *ᵥ u) i) ^ 2 =
        ∑ j : Fin (n + 1), (if j = 0 then (N : ℝ) else (N : ℝ) / 2) * (u j) ^ 2 := by
    have hlhs : u ⬝ᵥ ((Vᵀ * W * V) *ᵥ u) =
        ∑ i : Fin (N + 1), Polynomial.Chebyshev.chebyshevLobattoWeight N i * ((V *ᵥ u) i) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec u Vᵀ (W *ᵥ (V *ᵥ u)), Matrix.vecMul_transpose]
      simp only [W, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrhs : u ⬝ᵥ
        (Matrix.diagonal (fun j : Fin (n + 1) ↦ if j = 0 then (N : ℝ) else (N : ℝ) / 2) *ᵥ u) =
        ∑ j : Fin (n + 1), (if j = 0 then (N : ℝ) else (N : ℝ) / 2) * (u j) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hlhs, ← hrhs,
      Polynomial.Chebyshev.chebyshevLobattoVandermonde_trunc_transpose_mul_diagonal_mul_self
        hN hn]
  have hterm_le : ∀ j : Fin (n + 1),
      (if j = 0 then (N : ℝ) else (N : ℝ) / 2) * (u j) ^ 2 ≤ 2 / (N : ℝ) := by
    intro j
    have hj_last : (⟨j.1, by omega⟩ : Fin (N + 1)) ≠ Fin.last N := fun h ↦ by
      have := congrArg (fun z : Fin (N + 1) ↦ z.1) h
      simp [Fin.last] at this
      omega
    have hj0_iff : j = 0 ↔ (⟨j.1, by omega⟩ : Fin (N + 1)) = 0 :=
      ⟨fun h ↦ by subst h; rfl, fun h ↦ Fin.ext (congrArg (fun z : Fin (N + 1) ↦ z.1) h)⟩
    have hT_sq : ((Polynomial.Chebyshev.T ℝ (j : ℕ)).eval x) ^ 2 ≤ 1 := by
      have h1 := abs_eval_T_le_one (j : ℕ) hx
      nlinarith [abs_nonneg ((Polynomial.Chebyshev.T ℝ (j : ℕ)).eval x), sq_abs
        ((Polynomial.Chebyshev.T ℝ (j : ℕ)).eval x)]
    dsimp [u]
    rw [Polynomial.Chebyshev.chebyshevLobattoNormFactor_def]
    by_cases hj0 : j = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj0 h,
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl (hj0_iff.mp hj0)) h]
      have h1 : (N : ℝ) * ((1 / (N : ℝ) * (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval x) ^ 2) =
          (1 / (N : ℝ)) * ((Polynomial.Chebyshev.T ℝ (j : ℕ)).eval x) ^ 2 := by
        field_simp [hNR.ne']
      rw [h1]
      have h2 : (1 / (N : ℝ)) * ((Polynomial.Chebyshev.T ℝ (j : ℕ)).eval x) ^ 2 ≤
          1 / (N : ℝ) * 1 := by gcongr
      linarith [show 1 / (N : ℝ) * 1 ≤ 2 / (N : ℝ) by
        rw [mul_one, div_le_div_iff₀ hNR hNR]; linarith]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨fun h0 ↦ hj0 (hj0_iff.mpr h0), hj_last⟩)]
      have h1 : ((N : ℝ) / 2) *
          ((1 / ((N : ℝ) / 2) * (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval x) ^ 2) =
          (2 / (N : ℝ)) * ((Polynomial.Chebyshev.T ℝ (j : ℕ)).eval x) ^ 2 := by
        field_simp [hNR.ne']
      rw [h1]
      exact (mul_le_mul_of_nonneg_left hT_sq (by positivity)).trans_eq (mul_one _)
  calc ∑ i : Fin (N + 1), (chebyshevSmootherVec N n x i) ^ 2
      ≤ ∑ i : Fin (N + 1),
          Polynomial.Chebyshev.chebyshevLobattoWeight N i * ((V *ᵥ u) i) ^ 2 := hsum_w
    _ = ∑ j : Fin (n + 1), (if j = 0 then (N : ℝ) else (N : ℝ) / 2) * (u j) ^ 2 := hgram
    _ ≤ ∑ _j : Fin (n + 1), 2 / (N : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm_le j
    _ = ((n : ℝ) + 1) * (2 / (N : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
    _ ≤ 4 * ((n : ℝ) + 1) / (N : ℝ) := by
          rw [mul_div_assoc', div_le_div_iff₀ hNR hNR]
          nlinarith

/-- Square-root form of `chebyshevSmootherVec_sum_sq_le` (`norm_s`, eq. 549):
$\|s(x)\|_2 \le 2\sqrt{(n + 1)/N}$. -/
theorem chebyshevSmootherVec_norm_le {N n : ℕ} (hN : 1 ≤ N) (hn : n < N)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Real.sqrt (∑ i : Fin (N + 1), (chebyshevSmootherVec N n x i) ^ 2) ≤
      2 * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) := by
  have hsqrt :
      Real.sqrt (4 * ((n : ℝ) + 1) / (N : ℝ)) = 2 * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) := by
    rw [show 4 * ((n : ℝ) + 1) / (N : ℝ) = (2 : ℝ) ^ 2 * (((n : ℝ) + 1) / (N : ℝ)) by ring,
      Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
  exact (Real.sqrt_le_sqrt (chebyshevSmootherVec_sum_sq_le hN hn hx)).trans_eq hsqrt

/-- For $1 \le N$ and $n \le N$, the smoother vector `chebyshevSmootherVec N n x` is nonzero at
every point $x \in \mathbb{R}$, so $\max_i |s_i(x)| > 0$. -/
theorem chebyshevSmootherVec_sup_abs_pos {N n : ℕ} (hN : 1 ≤ N) (hn : n ≤ N) (x : ℝ) :
    0 < Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (N + 1) ↦ |chebyshevSmootherVec N n x i|) := by
  set M := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin (N + 1) ↦ |chebyshevSmootherVec N n x i|)
  have hM0 : 0 ≤ M :=
    (abs_nonneg _).trans
      (Finset.le_sup' (fun i ↦ |chebyshevSmootherVec N n x i|) (Finset.mem_univ 0))
  rcases hM0.eq_or_lt with h0 | hpos
  · exfalso
    have hs0 : ∀ i : Fin (N + 1), chebyshevSmootherVec N n x i = 0 := fun i ↦
      abs_eq_zero.mp (le_antisymm
        ((Finset.le_sup' (fun j ↦ |chebyshevSmootherVec N n x j|) (Finset.mem_univ i)).trans_eq
          h0.symm)
        (abs_nonneg _))
    have h1mem : (1 : ℝ[X]) ∈ Polynomial.degreeLE ℝ n :=
      Polynomial.mem_degreeLE.mpr
        (le_trans Polynomial.degree_one_le (WithBot.coe_le_coe.mpr (Nat.zero_le n)))
    have hpoly := chebyshevSmootherVec_dotProduct_poly hN hn h1mem x
    have h00 :
        dotProduct (chebyshevSmootherVec N n x)
          (fun i ↦ (1 : ℝ[X]).eval (Polynomial.Chebyshev.clenshawCurtisNode N i)) = 0 := by
      simp only [dotProduct]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hs0 i, zero_mul]
    rw [h00, Polynomial.eval_one] at hpoly
    norm_num at hpoly
  · exact hpos

/-- **Deterministic residual decomposition (`eq:bias`, eq. 615)**: for $1 \le N$, $n \le N$,
$f = p_n^* + r_n$ with $\deg p_n^* \le n$, and noise vector $\epsilon \in \mathbb{R}^{N+1}$,
$$p_n(x) - p_n^*(x) = s(x)^{\mathsf{T}}(\vct{r}_n + \vct{\epsilon}).$$ -/
theorem noisyChebtruncPoly_eval_sub_eq_dotProduct {N n : ℕ} (hN : 1 ≤ N) (hn : n ≤ N)
    {f r : ℝ → ℝ} {pStar : ℝ[X]} (hpStar : pStar ∈ Polynomial.degreeLE ℝ n)
    (hf : ∀ z, f z = pStar.eval z + r z) (ε : Fin (N + 1) → ℝ) (x : ℝ) :
    (noisyChebtruncPoly N n (noisySamples N f ε)).eval x - pStar.eval x =
      dotProduct (chebyshevSmootherVec N n x)
        (fun i ↦ r (Polynomial.Chebyshev.clenshawCurtisNode N i) + ε i) := by
  rw [noisyChebtruncPoly_eval_eq_dotProduct hn,
    ← chebyshevSmootherVec_dotProduct_poly hN hn hpStar x]
  simp only [dotProduct, noisySamples_apply, hf]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Deterministic bias-noise split against $p_n^*$ (eq. 622)**: for $1 \le N$, $n < N$,
$x \in [-1, 1]$, and $|r_n(z)| \le R_\infty$ on $[-1, 1]$ ($R_\infty \ge 0$),
$$|p_n(x) - p_n^*(x)| \le \sqrt{8(n + 1)}\, R_\infty + |s(x)^{\mathsf{T}}\vct{\epsilon}|.$$ -/
theorem abs_noisyChebtruncPoly_eval_sub_poly_le {N n : ℕ} (hN : 1 ≤ N) (hn : n < N)
    {f r : ℝ → ℝ} {pStar : ℝ[X]} (hpStar : pStar ∈ Polynomial.degreeLE ℝ n)
    (hf : ∀ z, f z = pStar.eval z + r z) {R_inf : ℝ} (hR0 : 0 ≤ R_inf)
    (hR : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |r z| ≤ R_inf) (ε : Fin (N + 1) → ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(noisyChebtruncPoly N n (noisySamples N f ε)).eval x - pStar.eval x| ≤
      Real.sqrt (8 * ((n : ℝ) + 1)) * R_inf +
        |dotProduct (chebyshevSmootherVec N n x) ε| := by
  rw [noisyChebtruncPoly_eval_sub_eq_dotProduct hN (le_of_lt hn) hpStar hf ε x]
  have hsplit :
      dotProduct (chebyshevSmootherVec N n x)
          (fun i ↦ r (Polynomial.Chebyshev.clenshawCurtisNode N i) + ε i) =
        dotProduct (chebyshevSmootherVec N n x)
          (fun i ↦ r (Polynomial.Chebyshev.clenshawCurtisNode N i)) +
        dotProduct (chebyshevSmootherVec N n x) ε := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  have habs_sum :
      |dotProduct (chebyshevSmootherVec N n x)
          (fun i ↦ r (Polynomial.Chebyshev.clenshawCurtisNode N i))| ≤
        (∑ i : Fin (N + 1), |chebyshevSmootherVec N n x i|) * R_inf := by
    calc |∑ i : Fin (N + 1),
            chebyshevSmootherVec N n x i * r (Polynomial.Chebyshev.clenshawCurtisNode N i)|
        ≤ ∑ i : Fin (N + 1),
            |chebyshevSmootherVec N n x i * r (Polynomial.Chebyshev.clenshawCurtisNode N i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin (N + 1),
            |chebyshevSmootherVec N n x i| * |r (Polynomial.Chebyshev.clenshawCurtisNode N i)| := by
          simp_rw [abs_mul]
      _ ≤ ∑ i : Fin (N + 1), |chebyshevSmootherVec N n x i| * R_inf := by
          gcongr with i
          exact hR _ (Polynomial.Chebyshev.clenshawCurtisNode_mem_Icc N i)
      _ = (∑ i : Fin (N + 1), |chebyshevSmootherVec N n x i|) * R_inf := by
          rw [Finset.sum_mul]
  have hcs :
      ∑ i : Fin (N + 1), |chebyshevSmootherVec N n x i| ≤
        Real.sqrt (∑ i : Fin (N + 1), (chebyshevSmootherVec N n x i) ^ 2) *
          Real.sqrt ((N : ℝ) + 1) := by
    have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (N + 1)))
      (fun i ↦ |chebyshevSmootherVec N n x i|) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hcs_sq
    have hnonneg : 0 ≤ ∑ i : Fin (N + 1), |chebyshevSmootherVec N n x i| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    calc ∑ i : Fin (N + 1), |chebyshevSmootherVec N n x i|
        = Real.sqrt ((∑ i : Fin (N + 1), |chebyshevSmootherVec N n x i|) ^ 2) :=
          (Real.sqrt_sq hnonneg).symm
      _ ≤ Real.sqrt ((∑ i : Fin (N + 1), (chebyshevSmootherVec N n x i) ^ 2) * ((N : ℝ) + 1)) :=
          Real.sqrt_le_sqrt hcs_sq
      _ = Real.sqrt (∑ i : Fin (N + 1), (chebyshevSmootherVec N n x i) ^ 2) *
            Real.sqrt ((N : ℝ) + 1) :=
          Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
  have hconst :
      2 * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) * Real.sqrt ((N : ℝ) + 1) ≤
        Real.sqrt (8 * ((n : ℝ) + 1)) := by
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hprod_le : (((n : ℝ) + 1) / (N : ℝ)) * ((N : ℝ) + 1) ≤ 2 * ((n : ℝ) + 1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hNR]
      have hN1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
        linarith
      nlinarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity]
    calc 2 * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) * Real.sqrt ((N : ℝ) + 1)
        = 2 * (Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) * Real.sqrt ((N : ℝ) + 1)) := by ring
      _ = 2 * Real.sqrt ((((n : ℝ) + 1) / (N : ℝ)) * ((N : ℝ) + 1)) := by
          rw [← Real.sqrt_mul (by positivity)]
      _ ≤ 2 * Real.sqrt (2 * ((n : ℝ) + 1)) := by gcongr
      _ = Real.sqrt (8 * ((n : ℝ) + 1)) := by
          rw [show 8 * ((n : ℝ) + 1) = (2 : ℝ) ^ 2 * (2 * ((n : ℝ) + 1)) by ring,
            Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
  calc |dotProduct (chebyshevSmootherVec N n x)
          (fun i ↦ r (Polynomial.Chebyshev.clenshawCurtisNode N i))|
      ≤ (∑ i : Fin (N + 1), |chebyshevSmootherVec N n x i|) * R_inf := habs_sum
    _ ≤ (Real.sqrt (∑ i : Fin (N + 1), (chebyshevSmootherVec N n x i) ^ 2) *
          Real.sqrt ((N : ℝ) + 1)) * R_inf := by gcongr
    _ ≤ (2 * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) * Real.sqrt ((N : ℝ) + 1)) * R_inf := by
          gcongr
          exact chebyshevSmootherVec_norm_le hN hn hx
    _ ≤ Real.sqrt (8 * ((n : ℝ) + 1)) * R_inf := by gcongr

/-- **Deterministic bias-noise split against $f$ (eq. 609 & eq. 622)**: for $1 \le N$, $n < N$,
$x \in [-1, 1]$, and $|r_n(z)| \le R_\infty$ on $[-1, 1]$ ($R_\infty \ge 0$),
$$|p_n(x) - f(x)| \le (\sqrt{8(n + 1)} + 1)\, R_\infty + |s(x)^{\mathsf{T}}\vct{\epsilon}|.$$ -/
theorem abs_noisyChebtruncPoly_eval_sub_le {N n : ℕ} (hN : 1 ≤ N) (hn : n < N)
    {f r : ℝ → ℝ} {pStar : ℝ[X]} (hpStar : pStar ∈ Polynomial.degreeLE ℝ n)
    (hf : ∀ z, f z = pStar.eval z + r z) {R_inf : ℝ} (hR0 : 0 ≤ R_inf)
    (hR : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |r z| ≤ R_inf) (ε : Fin (N + 1) → ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(noisyChebtruncPoly N n (noisySamples N f ε)).eval x - f x| ≤
      (Real.sqrt (8 * ((n : ℝ) + 1)) + 1) * R_inf +
        |dotProduct (chebyshevSmootherVec N n x) ε| := by
  have hdiff :
      (noisyChebtruncPoly N n (noisySamples N f ε)).eval x - f x =
        ((noisyChebtruncPoly N n (noisySamples N f ε)).eval x - pStar.eval x) + (-r x) := by
    rw [hf x]; ring
  calc |(noisyChebtruncPoly N n (noisySamples N f ε)).eval x - f x|
      ≤ |(noisyChebtruncPoly N n (noisySamples N f ε)).eval x - pStar.eval x| + |-r x| := by
        rw [hdiff]; exact abs_add_le _ _
    _ = |(noisyChebtruncPoly N n (noisySamples N f ε)).eval x - pStar.eval x| + |r x| := by
        rw [abs_neg]
    _ ≤ (Real.sqrt (8 * ((n : ℝ) + 1)) * R_inf +
          |dotProduct (chebyshevSmootherVec N n x) ε|) + R_inf :=
        add_le_add (abs_noisyChebtruncPoly_eval_sub_poly_le hN hn hpStar hf hR0 hR ε hx) (hR x hx)
    _ = (Real.sqrt (8 * ((n : ℝ) + 1)) + 1) * R_inf +
          |dotProduct (chebyshevSmootherVec N n x) ε| := by ring

/-- **Probabilistic reduction (`pointwise_1`, eq. 611)**:
$\mathbb{P}[|p_n(x) - f(x)| > t + R_\infty] \le \mathbb{P}[|p_n(x) - p_n^*(x)| > t]$. -/
theorem measureReal_abs_sub_gt_le_sub_poly {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {N n : ℕ} {f r : ℝ → ℝ} {pStar : ℝ[X]}
    (hf : ∀ z, f z = pStar.eval z + r z)
    {R_inf : ℝ} (hR : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |r z| ≤ R_inf)
    (ε : Fin (N + 1) → Ω → ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) :
    P.real {ω | t + R_inf <
        |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval x - f x|} ≤
      P.real {ω | t <
        |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval x - pStar.eval x|} := by
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have htri :
      |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval x - f x| ≤
        |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval x - pStar.eval x| +
          R_inf := by
    have hdiff :
        (noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval x - f x =
          ((noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval x - pStar.eval x) +
            (-r x) := by rw [hf x]; ring
    calc |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval x - f x|
        ≤ |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval x - pStar.eval x| +
            |-r x| := by rw [hdiff]; exact abs_add_le _ _
      _ = |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval x - pStar.eval x| +
            |r x| := by rw [abs_neg]
      _ ≤ _ := add_le_add le_rfl (hR x hx)
  linarith

/-- **Probabilistic reduction (`pointwise_2`, eq. 626)**:
$\mathbb{P}[|p_n(x) - p_n^*(x)| > t + \sqrt{8(n + 1)}\, R_\infty]
  \le \mathbb{P}[|s(x)^{\mathsf{T}}\vct{\epsilon}| > t]$. -/
theorem measureReal_abs_sub_poly_gt_le_dotProduct {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {N n : ℕ} (hN : 1 ≤ N) (hn : n < N) {f r : ℝ → ℝ} {pStar : ℝ[X]}
    (hpStar : pStar ∈ Polynomial.degreeLE ℝ n) (hf : ∀ z, f z = pStar.eval z + r z)
    {R_inf : ℝ} (hR0 : 0 ≤ R_inf) (hR : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |r z| ≤ R_inf)
    (ε : Fin (N + 1) → Ω → ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) :
    P.real {ω | t + Real.sqrt (8 * ((n : ℝ) + 1)) * R_inf <
        |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval x - pStar.eval x|} ≤
      P.real {ω | t < |dotProduct (chebyshevSmootherVec N n x) (fun i ↦ ε i ω)|} := by
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith [abs_noisyChebtruncPoly_eval_sub_poly_le hN hn hpStar hf hR0 hR (fun i ↦ ε i ω) hx]

/-- **Probabilistic reduction (`pointwise_3`, eq. 630)**:
$\mathbb{P}[|p_n(x) - f(x)| > t + (\sqrt{8(n + 1)} + 1)\, R_\infty]
  \le \mathbb{P}[|s(x)^{\mathsf{T}}\vct{\epsilon}| > t]$. -/
theorem measureReal_abs_sub_gt_le_dotProduct {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {N n : ℕ} (hN : 1 ≤ N) (hn : n < N) {f r : ℝ → ℝ} {pStar : ℝ[X]}
    (hpStar : pStar ∈ Polynomial.degreeLE ℝ n) (hf : ∀ z, f z = pStar.eval z + r z)
    {R_inf : ℝ} (hR0 : 0 ≤ R_inf) (hR : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |r z| ≤ R_inf)
    (ε : Fin (N + 1) → Ω → ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) :
    P.real {ω | t + (Real.sqrt (8 * ((n : ℝ) + 1)) + 1) * R_inf <
        |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval x - f x|} ≤
      P.real {ω | t < |dotProduct (chebyshevSmootherVec N n x) (fun i ↦ ε i ω)|} := by
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith [abs_noisyChebtruncPoly_eval_sub_le hN hn hpStar hf hR0 hR (fun i ↦ ε i ω) hx]

/-- **Chebyshev–Lobatto Lebesgue constant polynomial inequality (`ineq2`, eq. 750)**: for any
polynomial $q \in \mathcal{P}_n$ and any $x \in [-1, 1]$,
$$|q(x)| \le \left(\frac{2}{\pi}\log(n + 1) + 1\right) \max_{0 \le k \le n} |q(y_k)|,$$
where $y_k = \cos(k\pi / n)$ are the $(n + 1)$ Chebyshev–Lobatto nodes. -/
theorem abs_eval_le_lebesgue_sup_clenshawCurtisNode {n : ℕ} {q : ℝ[X]}
    (hq : q ∈ Polynomial.degreeLE ℝ n) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |q.eval x| ≤ ((2 / Real.pi) * Real.log ((n : ℝ) + 1) + 1) *
      Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin (n + 1) ↦ |q.eval (Polynomial.Chebyshev.clenshawCurtisNode n k)|) := by
  let nodes := Polynomial.Chebyshev.clenshawCurtisNode n
  have hnodes : ∀ k : Fin (n + 1), nodes k ∈ Set.Icc (-1 : ℝ) 1 :=
    Polynomial.Chebyshev.clenshawCurtisNode_mem_Icc n
  have hinj : Function.Injective nodes := Polynomial.Chebyshev.injective_clenshawCurtisNode n
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (n + 1) ↦ |q.eval (nodes k)|)
  have hM0 : 0 ≤ M :=
    (abs_nonneg _).trans (Finset.le_sup' (fun k ↦ |q.eval (nodes k)|) (Finset.mem_univ 0))
  let g : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun z ↦ max (-M) (min M (q.eval z.1)), by fun_prop⟩
  have hg_norm : ‖g‖ ≤ M := by
    refine (ContinuousMap.norm_le g hM0).mpr fun z ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    dsimp [g]
    refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hg_nodes : ∀ k : Fin (n + 1),
      g ⟨nodes k, hnodes k⟩ = (q.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨nodes k, hnodes k⟩ := by
    intro k
    have hk_le : |q.eval (nodes k)| ≤ M :=
      Finset.le_sup' (fun j ↦ |q.eval (nodes j)|) (Finset.mem_univ k)
    have hk_abs := abs_le.mp hk_le
    simp only [g, ContinuousMap.coe_mk, Polynomial.toContinuousMapOn_apply,
      Polynomial.toContinuousMap_apply]
    rw [min_eq_right hk_abs.2, max_eq_right hk_abs.1]
  let L := Lagrange.nodalProjector (-1) 1 nodes hnodes
  have hLg : L g = q.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
    have hL_eq : L g = L (q.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) := by
      rw [Lagrange.nodalProjector_def, Lagrange.nodalProjector_def]
      congr 2
      funext k
      exact hg_nodes k
    rw [hL_eq, Lagrange.nodalProjector_toContinuousMapOn hnodes hinj hq]
  have hleb_nonneg : 0 ≤ (2 / Real.pi) * Real.log ((n : ℝ) + 1) + 1 := by
    have : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have : 0 < Real.pi := Real.pi_pos
    positivity
  calc |q.eval x|
      = ‖(q.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨x, hx⟩‖ := by
        simp [Real.norm_eq_abs]
    _ = ‖L g ⟨x, hx⟩‖ := by rw [hLg]
    _ ≤ ‖L g‖ := ContinuousMap.norm_coe_le_norm (L g) ⟨x, hx⟩
    _ ≤ ‖L‖ * ‖g‖ := L.le_opNorm g
    _ = Lagrange.lebesgueConstant (-1) 1 nodes * ‖g‖ := by
        rw [Lagrange.norm_nodalProjector_eq_lebesgueConstant hnodes hinj]
    _ ≤ ((2 / Real.pi) * Real.log ((n : ℝ) + 1) + 1) * M := by
        gcongr
        exact Polynomial.Chebyshev.lebesgueConstant_clenshawCurtisNode_le_add_one n

/-! ### Section 4.1: Pointwise Concentration (`thm:point`, `thm:point2`) -/

private lemma measureReal_abs_dotProduct_gt_le_subgaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N n : ℕ} (hN : 1 ≤ N) (hn : n < N)
    {ε : Fin (N + 1) → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun ε P)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (h_sg : ∀ i : Fin (N + 1),
      ProbabilityTheory.HasSubgaussianMGF (ε i) (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) P)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 2 * t * σ * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) <
        |dotProduct (chebyshevSmootherVec N n x) (fun i ↦ ε i ω)|} ≤
      2 * Real.exp (-t ^ 2 / 2) := by
  let s : Fin (N + 1) → ℝ := chebyshevSmootherVec N n x
  let u : ℝ := 2 * t * σ * Real.sqrt (((n : ℝ) + 1) / (N : ℝ))
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  let S : Ω → ℝ := fun ω ↦ ∑ i : Fin (N + 1), s i * ε i ω
  have hS_eq : ∀ ω, dotProduct (chebyshevSmootherVec N n x) (fun i ↦ ε i ω) = S ω := fun _ ↦ rfl
  simp_rw [hS_eq]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
    exact (measureReal_mono (Set.subset_univ _)).trans (by rw [probReal_univ]; norm_num)
  · rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · have hu_zero : u = 0 := by simp [u]
      have h_indep_s : ProbabilityTheory.iIndepFun (fun i ω ↦ s i * ε i ω) P :=
        h_indep.comp (fun i z ↦ s i * z) fun _ ↦ measurable_const.mul measurable_id
      have hS_sg : ProbabilityTheory.HasSubgaussianMGF S 0 P := by
        have hsum := ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun h_indep_s
          (c := fun _ ↦ (0 : ℝ≥0)) (s := Finset.univ) fun i _ ↦ by
            convert (h_sg i).const_mul (s i)
            apply Subtype.ext
            change (0 : ℝ) = s i ^ 2 * 0 ^ 2
            ring
        simpa using hsum
      have hS_ae : S =ᵐ[P] 0 := hS_sg.ae_eq_zero_of_hasSubgaussianMGF_zero
      have hmeas0 : P.real {ω | u < |S ω|} = 0 := by
        rw [hu_zero, measureReal_eq_zero_iff]
        refine measure_mono_null (fun ω (hω : 0 < |S ω|) ↦ ?_) hS_ae
        exact fun h0 ↦ by change S ω = 0 at h0; rw [h0, abs_zero] at hω; exact lt_irrefl 0 hω
      rw [hmeas0]
      positivity
    · have h_indep_s : ProbabilityTheory.iIndepFun (fun i ω ↦ s i * ε i ω) P :=
        h_indep.comp (fun i z ↦ s i * z) fun _ ↦ measurable_const.mul measurable_id
      let c : Fin (N + 1) → ℝ≥0 := fun i ↦
        (⟨(s i) ^ 2, sq_nonneg (s i)⟩ : ℝ≥0) * (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)
      have hS_sg : ProbabilityTheory.HasSubgaussianMGF S (∑ i : Fin (N + 1), c i) P :=
        ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun h_indep_s fun i _ ↦
          (h_sg i).const_mul (s i)
      let C : ℝ := ((∑ i : Fin (N + 1), c i : ℝ≥0) : ℝ)
      have hC_eq : C = σ ^ 2 * ∑ i : Fin (N + 1), (s i) ^ 2 := by
        calc C = ∑ i : Fin (N + 1), ((c i : ℝ≥0) : ℝ) := NNReal.coe_sum Finset.univ c
          _ = ∑ i : Fin (N + 1), (s i) ^ 2 * σ ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp [c]
              rfl
          _ = σ ^ 2 * ∑ i : Fin (N + 1), (s i) ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hsum_pos : 0 < ∑ i : Fin (N + 1), (s i) ^ 2 := by
        have hsup_pos := chebyshevSmootherVec_sup_abs_pos hN (le_of_lt hn) x
        change 0 < Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (N + 1) ↦ |s i|) at hsup_pos
        obtain ⟨i₀, _, hi₀⟩ := (Finset.lt_sup'_iff Finset.univ_nonempty).mp hsup_pos
        have hsq_pos : 0 < (s i₀) ^ 2 := sq_pos_iff.mpr (abs_pos.mp hi₀)
        exact lt_of_lt_of_le hsq_pos
          (Finset.single_le_sum (fun i _ ↦ sq_nonneg (s i)) (Finset.mem_univ i₀))
      have hC_pos : 0 < C := by rw [hC_eq]; positivity
      have hC_le : C ≤ σ ^ 2 * (4 * ((n : ℝ) + 1) / (N : ℝ)) := by
        rw [hC_eq]
        exact mul_le_mul_of_nonneg_left (chebyshevSmootherVec_sum_sq_le hN hn hx) (sq_nonneg σ)
      have hpos_tail : P.real {ω | u ≤ S ω} ≤ Real.exp (-u ^ 2 / (2 * C)) :=
        hS_sg.measure_ge_le hu0
      have hneg_tail : P.real {ω | u ≤ -S ω} ≤ Real.exp (-u ^ 2 / (2 * C)) :=
        hS_sg.neg.measure_ge_le hu0
      have habs_tail : P.real {ω | u < |S ω|} ≤ 2 * Real.exp (-u ^ 2 / (2 * C)) := by
        calc P.real {ω | u < |S ω|}
            ≤ P.real {ω | u ≤ |S ω|} :=
              measureReal_mono fun _ (hω : u < |S _|) ↦ hω.le
          _ ≤ P.real {ω | u ≤ S ω} + P.real {ω | u ≤ -S ω} :=
              TauCeti.measureReal_le_abs_le_add
          _ ≤ Real.exp (-u ^ 2 / (2 * C)) + Real.exp (-u ^ 2 / (2 * C)) :=
              add_le_add hpos_tail hneg_tail
          _ = 2 * Real.exp (-u ^ 2 / (2 * C)) := by ring
      have hexp_le : -u ^ 2 / (2 * C) ≤ -t ^ 2 / 2 := by
        have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hu_sq : u ^ 2 = t ^ 2 * (σ ^ 2 * (4 * ((n : ℝ) + 1) / (N : ℝ))) := by
          dsimp [u]
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          ring
        have hquot :
            t ^ 2 / 2 ≤ u ^ 2 / (2 * C) := by
          have h1 :
              u ^ 2 / (2 * (σ ^ 2 * (4 * ((n : ℝ) + 1) / (N : ℝ)))) = t ^ 2 / 2 := by
            rw [hu_sq]
            have hden_ne : σ ^ 2 * (4 * ((n : ℝ) + 1) / (N : ℝ)) ≠ 0 := by positivity
            field_simp [hden_ne]
          rw [← h1]
          exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity)
            (mul_le_mul_of_nonneg_left hC_le zero_le_two)
        linarith [show -u ^ 2 / (2 * C) = -(u ^ 2 / (2 * C)) by ring,
          show -t ^ 2 / 2 = -(t ^ 2 / 2) by ring]
      exact habs_tail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two)

/-- **Theorem 4.1 (`thm:point`, eq. 647–652)**: pointwise sub-Gaussian concentration of
`noisyChebtruncPoly`. For $1 \le N$, $n < N$, independent zero-mean $\sigma$-sub-Gaussian noise
$\{\epsilon_i\}_{i=0}^N$, $f = p_n^* + r_n$ with $\deg p_n^* \le n$ and
$\sup_{z \in [-1,1]} |r_n(z)| \le R_\infty$, every $x \in [-1, 1]$, and every $t \ge 0$,
$$\mathbb{P}\!\left[|p_n(x) - f(x)| >
    2t\sigma\sqrt{\frac{n+1}{N}} + (\sqrt{8(n+1)} + 1)R_\infty\right]
  \le 2\exp(-t^2 / 2).$$ -/
theorem pointwise_concentration_subgaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N n : ℕ} (hN : 1 ≤ N) (hn : n < N)
    {ε : Fin (N + 1) → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun ε P)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (h_sg : ∀ i : Fin (N + 1),
      ProbabilityTheory.HasSubgaussianMGF (ε i) (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) P)
    {f r : ℝ → ℝ} {pStar : ℝ[X]} (hpStar : pStar ∈ Polynomial.degreeLE ℝ n)
    (hf : ∀ z, f z = pStar.eval z + r z) {R_inf : ℝ} (hR0 : 0 ≤ R_inf)
    (hR : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |r z| ≤ R_inf)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 2 * t * σ * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) +
        (Real.sqrt (8 * ((n : ℝ) + 1)) + 1) * R_inf <
      |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval x - f x|} ≤
      2 * Real.exp (-t ^ 2 / 2) :=
  (measureReal_abs_sub_gt_le_dotProduct P hN hn hpStar hf hR0 hR ε hx
    (2 * t * σ * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)))).trans
    (measureReal_abs_dotProduct_gt_le_subgaussian hN hn h_indep hσ h_sg hx ht)

/-- Centered variant of Theorem 4.1 (`thm:point`) when each $\epsilon_i - \mathbb{E}[\epsilon_i]$ is
$\sigma$-sub-Gaussian. -/
theorem pointwise_concentration_subgaussian_centered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N n : ℕ} (hN : 1 ≤ N) (hn : n < N)
    {ε : Fin (N + 1) → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun ε P)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (h_sg : ∀ i : Fin (N + 1),
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ε i ω - P[ε i])
        (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) P)
    {f r : ℝ → ℝ} {pStar : ℝ[X]} (hpStar : pStar ∈ Polynomial.degreeLE ℝ n)
    (hf : ∀ z, f z = pStar.eval z + r z) {R_inf : ℝ} (hR0 : 0 ≤ R_inf)
    (hR : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |r z| ≤ R_inf)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 2 * t * σ * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) +
        (Real.sqrt (8 * ((n : ℝ) + 1)) + 1) * R_inf <
      |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω - P[ε i]))).eval x - f x|} ≤
      2 * Real.exp (-t ^ 2 / 2) := by
  have h_indep_c : ProbabilityTheory.iIndepFun (fun i ω ↦ ε i ω - P[ε i]) P := by
    simpa [Function.comp_def] using
      h_indep.comp (fun (i : Fin (N + 1)) (z : ℝ) ↦ z - P[ε i]) fun _ ↦
        measurable_id.sub_const _
  exact pointwise_concentration_subgaussian hN hn h_indep_c hσ h_sg hpStar hf hR0 hR hx ht

/-- The regime-switching threshold
$t_*(x) = \frac{\|s(x)\|_2^2}{2 \max_i |s_i(x)|}\sqrt{\frac{N}{n+1}}$ separating the
sub-Gaussian and sub-exponential tail regimes in Theorem 4.2 (`thm:point2`, eq. 679). -/
noncomputable def subexpThreshold (N n : ℕ) (x : ℝ) : ℝ :=
  ((∑ i : Fin (N + 1), (chebyshevSmootherVec N n x i) ^ 2) /
    (2 * Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (N + 1) ↦ |chebyshevSmootherVec N n x i|))) *
    Real.sqrt ((N : ℝ) / ((n : ℝ) + 1))

/-- Definitional formula for `subexpThreshold`. -/
theorem subexpThreshold_def (N n : ℕ) (x : ℝ) :
    subexpThreshold N n x =
      ((∑ i : Fin (N + 1), (chebyshevSmootherVec N n x i) ^ 2) /
        (2 * Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin (N + 1) ↦ |chebyshevSmootherVec N n x i|))) *
        Real.sqrt ((N : ℝ) / ((n : ℝ) + 1)) := by
  rfl

/-- For $1 \le N$ and $n \le N$, `subexpThreshold N n x` is strictly positive for all
$x \in \mathbb{R}$. -/
theorem subexpThreshold_pos {N n : ℕ} (hN : 1 ≤ N) (hn : n ≤ N) (x : ℝ) :
    0 < subexpThreshold N n x := by
  have hsup_pos := chebyshevSmootherVec_sup_abs_pos hN hn x
  obtain ⟨i₀, _, hi₀⟩ := (Finset.lt_sup'_iff Finset.univ_nonempty).mp hsup_pos
  have hsum_pos : 0 < ∑ i : Fin (N + 1), (chebyshevSmootherVec N n x i) ^ 2 :=
    lt_of_lt_of_le (sq_pos_iff.mpr (abs_pos.mp hi₀))
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [subexpThreshold_def]
  positivity

private lemma measureReal_abs_dotProduct_gt_le_subexponential_of_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N n : ℕ} (hN : 1 ≤ N) (hn : n < N)
    {ε : Fin (N + 1) → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun ε P)
    {ν α : ℝ} (h_se : ∀ i : Fin (N + 1), ProbabilityTheory.HasSubexponentialParamMGF (ε i) ν α P)
    (hmean : ∀ i : Fin (N + 1), P[ε i] = 0)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ subexpThreshold N n x) :
    P.real {ω | 2 * t * (ν ^ 2 / α) * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) <
        |dotProduct (chebyshevSmootherVec N n x) (fun i ↦ ε i ω)|} ≤
      2 * Real.exp (-(ν ^ 2 / (2 * α ^ 2)) * t ^ 2) := by
  have hν0 : 0 ≤ ν := (h_se 0).ν_nonneg
  have hα0 : 0 < α := (h_se 0).α_pos
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let s : Fin (N + 1) → ℝ := chebyshevSmootherVec N n x
  let L2 : ℝ := Real.sqrt (∑ i : Fin (N + 1), (s i) ^ 2)
  let Linf : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (N + 1) ↦ |s i|)
  have hLinf_pos : 0 < Linf := chebyshevSmootherVec_sup_abs_pos hN (le_of_lt hn) x
  have hL2_sq : L2 ^ 2 = ∑ i : Fin (N + 1), (s i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hL2_pos : 0 < L2 := by
    obtain ⟨i₀, _, hi₀⟩ := (Finset.lt_sup'_iff Finset.univ_nonempty).mp hLinf_pos
    exact Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_iff.mpr (abs_pos.mp hi₀))
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (s i)) (Finset.mem_univ i₀)))
  have hL2_ub : L2 ^ 2 ≤ 4 * ((n : ℝ) + 1) / (N : ℝ) := by
    rw [hL2_sq]; exact chebyshevSmootherVec_sum_sq_le hN hn hx
  let u : ℝ := 2 * t * (ν ^ 2 / α) * Real.sqrt (((n : ℝ) + 1) / (N : ℝ))
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu_le : u * (α * Linf) ≤ ν ^ 2 * L2 ^ 2 := by
    have hsqrt_prod :
        Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) * Real.sqrt ((N : ℝ) / ((n : ℝ) + 1)) = 1 := by
      rw [← Real.sqrt_mul (by positivity),
        show (((n : ℝ) + 1) / (N : ℝ)) * ((N : ℝ) / ((n : ℝ) + 1)) = 1 by field_simp [hNR.ne'],
        Real.sqrt_one]
    have ht_mul :
        t * (2 * Linf * Real.sqrt (((n : ℝ) + 1) / (N : ℝ))) ≤ L2 ^ 2 := by
      have h1 :
          subexpThreshold N n x * (2 * Linf * Real.sqrt (((n : ℝ) + 1) / (N : ℝ))) = L2 ^ 2 := by
        rw [subexpThreshold_def, hL2_sq]
        change ((∑ i : Fin (N + 1), (s i) ^ 2) / (2 * Linf)) *
            Real.sqrt ((N : ℝ) / ((n : ℝ) + 1)) *
            (2 * Linf * Real.sqrt (((n : ℝ) + 1) / (N : ℝ))) =
          ∑ i : Fin (N + 1), (s i) ^ 2
        calc ((∑ i : Fin (N + 1), (s i) ^ 2) / (2 * Linf)) *
              Real.sqrt ((N : ℝ) / ((n : ℝ) + 1)) *
              (2 * Linf * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)))
            = (((∑ i : Fin (N + 1), (s i) ^ 2) / (2 * Linf)) * (2 * Linf)) *
                (Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) * Real.sqrt ((N : ℝ) / ((n : ℝ) + 1))) := by
              ring
          _ = (∑ i : Fin (N + 1), (s i) ^ 2) * 1 := by
              rw [div_mul_cancel₀ _ (by positivity), hsqrt_prod]
          _ = ∑ i : Fin (N + 1), (s i) ^ 2 := mul_one _
      exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq h1
    have hu_eq :
        u * (α * Linf) = ν ^ 2 * (t * (2 * Linf * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)))) := by
      dsimp [u]; field_simp [hα0.ne']
    rw [hu_eq]
    exact mul_le_mul_of_nonneg_left ht_mul (sq_nonneg ν)
  have hbern := h_indep.measureReal_abs_sum_mul_gt_le_of_le h_se hmean s hu0 hu_le
  change P.real {ω | u < |∑ i : Fin (N + 1), s i * ε i ω|} ≤
    2 * Real.exp (-(ν ^ 2 / (2 * α ^ 2)) * t ^ 2)
  refine hbern.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  rcases eq_or_lt_of_le hν0 with rfl | hν_pos
  · simp
  · have hden_pos : 0 < 2 * ν ^ 2 * L2 ^ 2 := by positivity
    have hden_le : 2 * ν ^ 2 * L2 ^ 2 ≤ 2 * ν ^ 2 * (4 * ((n : ℝ) + 1) / (N : ℝ)) := by gcongr
    have hquot_eq :
        u ^ 2 / (2 * ν ^ 2 * (4 * ((n : ℝ) + 1) / (N : ℝ))) = (ν ^ 2 / (2 * α ^ 2)) * t ^ 2 := by
      dsimp [u]
      rw [mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity)]
      have hne : ν ^ 2 * (((n : ℝ) + 1) / (N : ℝ)) * α ^ 2 ≠ 0 := by positivity
      field_simp [hne]
      ring
    have hquot_le :
        (ν ^ 2 / (2 * α ^ 2)) * t ^ 2 ≤ u ^ 2 / (2 * ν ^ 2 * L2 ^ 2) := by
      rw [← hquot_eq]
      exact div_le_div_of_nonneg_left (sq_nonneg u) hden_pos hden_le
    linarith [show -u ^ 2 / (2 * ν ^ 2 * L2 ^ 2) = -(u ^ 2 / (2 * ν ^ 2 * L2 ^ 2)) by ring]

private lemma measureReal_abs_dotProduct_gt_le_subexponential_of_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N n : ℕ} (hN : 1 ≤ N) (hn : n < N)
    {ε : Fin (N + 1) → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun ε P)
    {ν α : ℝ} (h_se : ∀ i : Fin (N + 1), ProbabilityTheory.HasSubexponentialParamMGF (ε i) ν α P)
    (hmean : ∀ i : Fin (N + 1), P[ε i] = 0)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht : subexpThreshold N n x < t) :
    P.real {ω | 2 * t * (ν ^ 2 / α) * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) <
        |dotProduct (chebyshevSmootherVec N n x) (fun i ↦ ε i ω)|} ≤
      2 * Real.exp (-(ν ^ 2 / (2 * α ^ 2)) * t) := by
  have hν0 : 0 ≤ ν := (h_se 0).ν_nonneg
  have hα0 : 0 < α := (h_se 0).α_pos
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : 0 < t := (subexpThreshold_pos hN (le_of_lt hn) x).trans ht
  let s : Fin (N + 1) → ℝ := chebyshevSmootherVec N n x
  let L2 : ℝ := Real.sqrt (∑ i : Fin (N + 1), (s i) ^ 2)
  let Linf : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (N + 1) ↦ |s i|)
  have hLinf_pos : 0 < Linf := chebyshevSmootherVec_sup_abs_pos hN (le_of_lt hn) x
  have hL2_sq : L2 ^ 2 = ∑ i : Fin (N + 1), (s i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hLinf_le_L2 : Linf ≤ L2 := by
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hsq : |s i| ^ 2 ≤ L2 ^ 2 := by
      rw [hL2_sq, sq_abs]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (s j)) (Finset.mem_univ i)
    nlinarith [abs_nonneg (s i), Real.sqrt_nonneg (∑ j : Fin (N + 1), (s j) ^ 2)]
  have hLinf_ub : Linf ≤ 2 * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) :=
    hLinf_le_L2.trans (chebyshevSmootherVec_norm_le hN hn hx)
  let u : ℝ := 2 * t * (ν ^ 2 / α) * Real.sqrt (((n : ℝ) + 1) / (N : ℝ))
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu_ge : ν ^ 2 * L2 ^ 2 ≤ u * (α * Linf) := by
    have hsqrt_prod :
        Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) * Real.sqrt ((N : ℝ) / ((n : ℝ) + 1)) = 1 := by
      rw [← Real.sqrt_mul (by positivity),
        show (((n : ℝ) + 1) / (N : ℝ)) * ((N : ℝ) / ((n : ℝ) + 1)) = 1 by field_simp [hNR.ne'],
        Real.sqrt_one]
    have ht_mul :
        L2 ^ 2 ≤ t * (2 * Linf * Real.sqrt (((n : ℝ) + 1) / (N : ℝ))) := by
      have h1 :
          subexpThreshold N n x * (2 * Linf * Real.sqrt (((n : ℝ) + 1) / (N : ℝ))) = L2 ^ 2 := by
        rw [subexpThreshold_def, hL2_sq]
        change ((∑ i : Fin (N + 1), (s i) ^ 2) / (2 * Linf)) *
            Real.sqrt ((N : ℝ) / ((n : ℝ) + 1)) *
            (2 * Linf * Real.sqrt (((n : ℝ) + 1) / (N : ℝ))) =
          ∑ i : Fin (N + 1), (s i) ^ 2
        calc ((∑ i : Fin (N + 1), (s i) ^ 2) / (2 * Linf)) *
              Real.sqrt ((N : ℝ) / ((n : ℝ) + 1)) *
              (2 * Linf * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)))
            = (((∑ i : Fin (N + 1), (s i) ^ 2) / (2 * Linf)) * (2 * Linf)) *
                (Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) * Real.sqrt ((N : ℝ) / ((n : ℝ) + 1))) := by
              ring
          _ = (∑ i : Fin (N + 1), (s i) ^ 2) * 1 := by
              rw [div_mul_cancel₀ _ (by positivity), hsqrt_prod]
          _ = ∑ i : Fin (N + 1), (s i) ^ 2 := mul_one _
      exact h1.symm.trans_le (mul_le_mul_of_nonneg_right ht.le (by positivity))
    have hu_eq :
        u * (α * Linf) = ν ^ 2 * (t * (2 * Linf * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)))) := by
      dsimp [u]; field_simp [hα0.ne']
    rw [hu_eq]
    exact mul_le_mul_of_nonneg_left ht_mul (sq_nonneg ν)
  have hbern := h_indep.measureReal_abs_sum_mul_gt_le_of_ge h_se hmean s hu_ge (Or.inr hLinf_pos)
  change P.real {ω | u < |∑ i : Fin (N + 1), s i * ε i ω|} ≤
    2 * Real.exp (-(ν ^ 2 / (2 * α ^ 2)) * t)
  refine hbern.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  have hden_pos : 0 < 2 * α * Linf := by positivity
  have hden_le : 2 * α * Linf ≤ 4 * α * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) := by
    calc 2 * α * Linf ≤ 2 * α * (2 * Real.sqrt (((n : ℝ) + 1) / (N : ℝ))) := by gcongr
      _ = 4 * α * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) := by ring
  have hquot_eq :
      u / (4 * α * Real.sqrt (((n : ℝ) + 1) / (N : ℝ))) = (ν ^ 2 / (2 * α ^ 2)) * t := by
    dsimp [u]
    have hsqrt_ne : Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) ≠ 0 := by positivity
    field_simp [hα0.ne', hsqrt_ne]
    ring
  have hquot_le :
      (ν ^ 2 / (2 * α ^ 2)) * t ≤ u / (2 * α * Linf) := by
    rw [← hquot_eq]
    exact div_le_div_of_nonneg_left hu0 hden_pos hden_le
  linarith [show -u / (2 * α * Linf) = -(u / (2 * α * Linf)) by ring]

/-- **Theorem 4.2, sub-Gaussian regime (`thm:point2`, eq. 672)**: for $1 \le N$, $n < N$,
independent zero-mean $(\nu, \alpha)$-sub-exponential noise $\{\epsilon_i\}_{i=0}^N$,
$x \in [-1, 1]$, and $0 \le t \le t_*(x)$,
$$\mathbb{P}\!\left[|p_n(x) - f(x)| > 2t\frac{\nu^2}{\alpha}\sqrt{\frac{n+1}{N}} +
    (\sqrt{8(n+1)} + 1)R_\infty\right]
  \le 2\exp\!\left(-\frac{\nu^2}{2\alpha^2}t^2\right).$$ -/
theorem pointwise_concentration_subexponential_of_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N n : ℕ} (hN : 1 ≤ N) (hn : n < N)
    {ε : Fin (N + 1) → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun ε P)
    {ν α : ℝ} (h_se : ∀ i : Fin (N + 1), ProbabilityTheory.HasSubexponentialParamMGF (ε i) ν α P)
    (hmean : ∀ i : Fin (N + 1), P[ε i] = 0)
    {f r : ℝ → ℝ} {pStar : ℝ[X]} (hpStar : pStar ∈ Polynomial.degreeLE ℝ n)
    (hf : ∀ z, f z = pStar.eval z + r z) {R_inf : ℝ} (hR0 : 0 ≤ R_inf)
    (hR : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |r z| ≤ R_inf)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ subexpThreshold N n x) :
    P.real {ω | 2 * t * (ν ^ 2 / α) * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) +
        (Real.sqrt (8 * ((n : ℝ) + 1)) + 1) * R_inf <
      |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval x - f x|} ≤
      2 * Real.exp (-(ν ^ 2 / (2 * α ^ 2)) * t ^ 2) :=
  (measureReal_abs_sub_gt_le_dotProduct P hN hn hpStar hf hR0 hR ε hx
    (2 * t * (ν ^ 2 / α) * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)))).trans
    (measureReal_abs_dotProduct_gt_le_subexponential_of_le hN hn h_indep h_se hmean hx ht0 ht)

/-- **Theorem 4.2, exponential regime (`thm:point2`, eq. 675)**: for $1 \le N$, $n < N$,
independent zero-mean $(\nu, \alpha)$-sub-exponential noise $\{\epsilon_i\}_{i=0}^N$,
$x \in [-1, 1]$, and $t > t_*(x)$,
$$\mathbb{P}\!\left[|p_n(x) - f(x)| > 2t\frac{\nu^2}{\alpha}\sqrt{\frac{n+1}{N}} +
    (\sqrt{8(n+1)} + 1)R_\infty\right]
  \le 2\exp\!\left(-\frac{\nu^2}{2\alpha^2}t\right).$$ -/
theorem pointwise_concentration_subexponential_of_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N n : ℕ} (hN : 1 ≤ N) (hn : n < N)
    {ε : Fin (N + 1) → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun ε P)
    {ν α : ℝ} (h_se : ∀ i : Fin (N + 1), ProbabilityTheory.HasSubexponentialParamMGF (ε i) ν α P)
    (hmean : ∀ i : Fin (N + 1), P[ε i] = 0)
    {f r : ℝ → ℝ} {pStar : ℝ[X]} (hpStar : pStar ∈ Polynomial.degreeLE ℝ n)
    (hf : ∀ z, f z = pStar.eval z + r z) {R_inf : ℝ} (hR0 : 0 ≤ R_inf)
    (hR : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |r z| ≤ R_inf)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht : subexpThreshold N n x < t) :
    P.real {ω | 2 * t * (ν ^ 2 / α) * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) +
        (Real.sqrt (8 * ((n : ℝ) + 1)) + 1) * R_inf <
      |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval x - f x|} ≤
      2 * Real.exp (-(ν ^ 2 / (2 * α ^ 2)) * t) :=
  (measureReal_abs_sub_gt_le_dotProduct P hN hn hpStar hf hR0 hR ε hx
    (2 * t * (ν ^ 2 / α) * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)))).trans
    (measureReal_abs_dotProduct_gt_le_subexponential_of_gt hN hn h_indep h_se hmean hx ht)

/-! ### Section 4.2: Uniform Concentration (`ineq1`, `thm:infnorm`, `thm:infnorm2`) -/

private lemma uniform_event_subset_nodal_event {N n : ℕ} {f r : ℝ → ℝ} {pStar : ℝ[X]}
    (hpStar : pStar ∈ Polynomial.degreeLE ℝ n) (hf : ∀ z, f z = pStar.eval z + r z)
    {R_inf : ℝ} (hR0 : 0 ≤ R_inf) (hR : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |r z| ≤ R_inf)
    {A : ℝ} (hA0 : 0 ≤ A) (ε : Fin (N + 1) → ℝ) :
    (∃ x ∈ Set.Icc (-1 : ℝ) 1,
      ((2 / Real.pi) * Real.log ((n : ℝ) + 1) + 1) * Real.sqrt ((n : ℝ) + 1) *
        (A + Real.sqrt 8 * R_inf) + R_inf <
      |(noisyChebtruncPoly N n (noisySamples N f ε)).eval x - f x|) →
    ∃ k : Fin (n + 1),
      Real.sqrt ((n : ℝ) + 1) * A + Real.sqrt (8 * ((n : ℝ) + 1)) * R_inf <
        |(noisyChebtruncPoly N n (noisySamples N f ε)).eval
            (Polynomial.Chebyshev.clenshawCurtisNode n k) -
          pStar.eval (Polynomial.Chebyshev.clenshawCurtisNode n k)| := by
  rintro ⟨x, hx, hx_gt⟩
  by_contra hno
  push Not at hno
  let q : ℝ[X] := noisyChebtruncPoly N n (noisySamples N f ε) - pStar
  have hq_mem : q ∈ Polynomial.degreeLE ℝ n :=
    sub_mem (noisyChebtruncPoly_mem_degreeLE N n _) hpStar
  have hB_eq :
      Real.sqrt ((n : ℝ) + 1) * A + Real.sqrt (8 * ((n : ℝ) + 1)) * R_inf =
        Real.sqrt ((n : ℝ) + 1) * (A + Real.sqrt 8 * R_inf) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    ring
  have hB0 : 0 ≤ Real.sqrt ((n : ℝ) + 1) * (A + Real.sqrt 8 * R_inf) := by positivity
  have hsup_le :
      Finset.univ.sup' Finset.univ_nonempty
          (fun k : Fin (n + 1) ↦ |q.eval (Polynomial.Chebyshev.clenshawCurtisNode n k)|) ≤
        Real.sqrt ((n : ℝ) + 1) * (A + Real.sqrt 8 * R_inf) := by
    refine Finset.sup'_le _ _ fun k _ ↦ ?_
    have hk := hno k
    simp only [q, Polynomial.eval_sub]
    linarith [hB_eq]
  have hleb_nonneg : 0 ≤ (2 / Real.pi) * Real.log ((n : ℝ) + 1) + 1 := by
    have : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have : 0 < Real.pi := Real.pi_pos
    positivity
  have hqx_le :
      |(noisyChebtruncPoly N n (noisySamples N f ε)).eval x - pStar.eval x| ≤
        ((2 / Real.pi) * Real.log ((n : ℝ) + 1) + 1) * Real.sqrt ((n : ℝ) + 1) *
          (A + Real.sqrt 8 * R_inf) := by
    have h1 := abs_eval_le_lebesgue_sup_clenshawCurtisNode hq_mem hx
    simp only [q, Polynomial.eval_sub] at h1 hsup_le
    calc |(noisyChebtruncPoly N n (noisySamples N f ε)).eval x - pStar.eval x|
        ≤ ((2 / Real.pi) * Real.log ((n : ℝ) + 1) + 1) *
            Finset.univ.sup' Finset.univ_nonempty
              (fun k : Fin (n + 1) ↦
                |(noisyChebtruncPoly N n (noisySamples N f ε)).eval
                    (Polynomial.Chebyshev.clenshawCurtisNode n k) -
                  pStar.eval (Polynomial.Chebyshev.clenshawCurtisNode n k)|) := h1
      _ ≤ ((2 / Real.pi) * Real.log ((n : ℝ) + 1) + 1) *
            (Real.sqrt ((n : ℝ) + 1) * (A + Real.sqrt 8 * R_inf)) :=
          mul_le_mul_of_nonneg_left hsup_le hleb_nonneg
      _ = ((2 / Real.pi) * Real.log ((n : ℝ) + 1) + 1) * Real.sqrt ((n : ℝ) + 1) *
            (A + Real.sqrt 8 * R_inf) := by ring
  have hfx_le :
      |(noisyChebtruncPoly N n (noisySamples N f ε)).eval x - f x| ≤
        ((2 / Real.pi) * Real.log ((n : ℝ) + 1) + 1) * Real.sqrt ((n : ℝ) + 1) *
          (A + Real.sqrt 8 * R_inf) + R_inf := by
    have hdiff :
        (noisyChebtruncPoly N n (noisySamples N f ε)).eval x - f x =
          ((noisyChebtruncPoly N n (noisySamples N f ε)).eval x - pStar.eval x) + (-r x) := by
      rw [hf x]; ring
    calc |(noisyChebtruncPoly N n (noisySamples N f ε)).eval x - f x|
        ≤ |(noisyChebtruncPoly N n (noisySamples N f ε)).eval x - pStar.eval x| + |-r x| := by
          rw [hdiff]; exact abs_add_le _ _
      _ = |(noisyChebtruncPoly N n (noisySamples N f ε)).eval x - pStar.eval x| + |r x| := by
          rw [abs_neg]
      _ ≤ _ := add_le_add hqx_le (hR x hx)
  linarith [hB0]

/-- **Nodal union bound (`ineq1`, eq. 727)**: under the sub-Gaussian noise hypotheses of
Theorem 4.1, across all $(n + 1)$ Chebyshev–Lobatto nodes $y_k = \cos(k\pi/n)$,
$$\mathbb{P}\!\left[\exists k,\ |p_n(y_k) - p_n^*(y_k)| > 2t\sigma\sqrt{\frac{n+1}{N}} +
    \sqrt{8(n+1)}R_\infty\right]
  \le 2(n + 1)\exp(-t^2 / 2).$$ -/
theorem uniform_nodal_concentration_subgaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N n : ℕ} (hN : 1 ≤ N) (hn : n < N)
    {ε : Fin (N + 1) → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun ε P)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (h_sg : ∀ i : Fin (N + 1), ProbabilityTheory.HasSubgaussianMGF (ε i) ⟨σ ^ 2, sq_nonneg σ⟩ P)
    {f r : ℝ → ℝ} {pStar : ℝ[X]} (hpStar : pStar ∈ Polynomial.degreeLE ℝ n)
    (hf : ∀ z, f z = pStar.eval z + r z) {R_inf : ℝ} (hR0 : 0 ≤ R_inf)
    (hR : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |r z| ≤ R_inf)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∃ k : Fin (n + 1),
      2 * t * σ * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) +
        Real.sqrt (8 * ((n : ℝ) + 1)) * R_inf <
      |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval
          (Polynomial.Chebyshev.clenshawCurtisNode n k) -
        pStar.eval (Polynomial.Chebyshev.clenshawCurtisNode n k)|} ≤
      2 * ((n : ℝ) + 1) * Real.exp (-t ^ 2 / 2) := by
  let E : Fin (n + 1) → Set Ω := fun k ↦
    {ω | 2 * t * σ * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) +
        Real.sqrt (8 * ((n : ℝ) + 1)) * R_inf <
      |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval
          (Polynomial.Chebyshev.clenshawCurtisNode n k) -
        pStar.eval (Polynomial.Chebyshev.clenshawCurtisNode n k)|}
  have hunion :
      {ω | ∃ k : Fin (n + 1),
        2 * t * σ * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) +
          Real.sqrt (8 * ((n : ℝ) + 1)) * R_inf <
        |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval
            (Polynomial.Chebyshev.clenshawCurtisNode n k) -
          pStar.eval (Polynomial.Chebyshev.clenshawCurtisNode n k)|} =
        ⋃ k : Fin (n + 1), E k := by
    ext ω; simp [E]
  rw [hunion]
  calc P.real (⋃ k : Fin (n + 1), E k)
      ≤ ∑ k : Fin (n + 1), P.real (E k) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _k : Fin (n + 1), 2 * Real.exp (-t ^ 2 / 2) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk_mem := Polynomial.Chebyshev.clenshawCurtisNode_mem_Icc n k
        exact (measureReal_abs_sub_poly_gt_le_dotProduct P hN hn hpStar hf hR0 hR ε hk_mem
          (2 * t * σ * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)))).trans
          (measureReal_abs_dotProduct_gt_le_subgaussian hN hn h_indep hσ h_sg hk_mem ht)
    _ = ((n : ℝ) + 1) * (2 * Real.exp (-t ^ 2 / 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
    _ = 2 * ((n : ℝ) + 1) * Real.exp (-t ^ 2 / 2) := by ring

/-- **Theorem 4.3 (`thm:infnorm`, eq. 713–719)**: uniform ($L^\infty$ on $[-1, 1]$) concentration
of `noisyChebtruncPoly` under independent $\sigma$-sub-Gaussian noise for every $t \ge 0$:
$$\mathbb{P}\!\left[\sup_{x \in [-1, 1]} |p_n(x) - f(x)| >
    \left(\frac{2}{\pi}\log(n + 1) + 1\right)\sqrt{n + 1}\left(2t\frac{\sigma}{\sqrt{N}} +
      \sqrt{8}R_\infty\right) + R_\infty\right]
  \le 2(n + 1)\exp(-t^2 / 2).$$ -/
theorem uniform_concentration_subgaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N n : ℕ} (hN : 1 ≤ N) (hn : n < N)
    {ε : Fin (N + 1) → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun ε P)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (h_sg : ∀ i : Fin (N + 1), ProbabilityTheory.HasSubgaussianMGF (ε i) ⟨σ ^ 2, sq_nonneg σ⟩ P)
    {f r : ℝ → ℝ} {pStar : ℝ[X]} (hpStar : pStar ∈ Polynomial.degreeLE ℝ n)
    (hf : ∀ z, f z = pStar.eval z + r z) {R_inf : ℝ} (hR0 : 0 ≤ R_inf)
    (hR : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |r z| ≤ R_inf)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∃ x ∈ Set.Icc (-1 : ℝ) 1,
      ((2 / Real.pi) * Real.log ((n : ℝ) + 1) + 1) * Real.sqrt ((n : ℝ) + 1) *
        (2 * t * (σ / Real.sqrt (N : ℝ)) + Real.sqrt 8 * R_inf) + R_inf <
      |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval x - f x|} ≤
      2 * ((n : ℝ) + 1) * Real.exp (-t ^ 2 / 2) := by
  have hA0 : 0 ≤ 2 * t * (σ / Real.sqrt (N : ℝ)) := by positivity
  have hmono :
      P.real {ω | ∃ x ∈ Set.Icc (-1 : ℝ) 1,
        ((2 / Real.pi) * Real.log ((n : ℝ) + 1) + 1) * Real.sqrt ((n : ℝ) + 1) *
          (2 * t * (σ / Real.sqrt (N : ℝ)) + Real.sqrt 8 * R_inf) + R_inf <
        |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval x - f x|} ≤
      P.real {ω | ∃ k : Fin (n + 1),
        2 * t * σ * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) +
          Real.sqrt (8 * ((n : ℝ) + 1)) * R_inf <
        |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval
            (Polynomial.Chebyshev.clenshawCurtisNode n k) -
          pStar.eval (Polynomial.Chebyshev.clenshawCurtisNode n k)|} := by
    refine measureReal_mono fun ω hω ↦ ?_
    obtain ⟨k, hk⟩ := uniform_event_subset_nodal_event hpStar hf hR0 hR hA0 (fun i ↦ ε i ω) hω
    refine ⟨k, ?_⟩
    have hsqrt_eq :
        Real.sqrt ((n : ℝ) + 1) * (2 * t * (σ / Real.sqrt (N : ℝ))) =
          2 * t * σ * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) := by
      rw [Real.sqrt_div (by positivity)]
      ring
    linarith [hsqrt_eq]
  exact hmono.trans
    (uniform_nodal_concentration_subgaussian hN hn h_indep hσ h_sg hpStar hf hR0 hR ht)

/-- Minimum of the sub-exponential regime threshold $t_*(y_k)$ across the $(n + 1)$
Chebyshev–Lobatto nodes $y_k = \cos(k\pi / n)$. -/
noncomputable def subexpThresholdMin (N n : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun k : Fin (n + 1) ↦ subexpThreshold N n (Polynomial.Chebyshev.clenshawCurtisNode n k))

/-- Definitional formula for `subexpThresholdMin`. -/
theorem subexpThresholdMin_def (N n : ℕ) :
    subexpThresholdMin N n =
      Finset.univ.inf' Finset.univ_nonempty
        (fun k : Fin (n + 1) ↦
          subexpThreshold N n (Polynomial.Chebyshev.clenshawCurtisNode n k)) := by
  rfl

/-- Maximum of the sub-exponential regime threshold $t_*(y_k)$ across the $(n + 1)$
Chebyshev–Lobatto nodes $y_k = \cos(k\pi / n)$. -/
noncomputable def subexpThresholdMax (N n : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun k : Fin (n + 1) ↦ subexpThreshold N n (Polynomial.Chebyshev.clenshawCurtisNode n k))

/-- Definitional formula for `subexpThresholdMax`. -/
theorem subexpThresholdMax_def (N n : ℕ) :
    subexpThresholdMax N n =
      Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin (n + 1) ↦
          subexpThreshold N n (Polynomial.Chebyshev.clenshawCurtisNode n k)) := by
  rfl

private lemma uniform_concentration_subexponential_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N n : ℕ} (hN : 1 ≤ N) (hn : n < N)
    {ε : Fin (N + 1) → Ω → ℝ} {ν α : ℝ} (hα0 : 0 < α)
    {f r : ℝ → ℝ} {pStar : ℝ[X]} (hpStar : pStar ∈ Polynomial.degreeLE ℝ n)
    (hf : ∀ z, f z = pStar.eval z + r z) {R_inf : ℝ} (hR0 : 0 ≤ R_inf)
    (hR : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |r z| ≤ R_inf)
    {t bound : ℝ} (ht0 : 0 ≤ t)
    (hnode : ∀ k : Fin (n + 1),
      P.real {ω | 2 * t * (ν ^ 2 / α) * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) <
          |dotProduct (chebyshevSmootherVec N n (Polynomial.Chebyshev.clenshawCurtisNode n k))
            (fun i ↦ ε i ω)|} ≤ bound) :
    P.real {ω | ∃ x ∈ Set.Icc (-1 : ℝ) 1,
      ((2 / Real.pi) * Real.log ((n : ℝ) + 1) + 1) * Real.sqrt ((n : ℝ) + 1) *
        (2 * t * (ν ^ 2 / α) * (1 / Real.sqrt (N : ℝ)) + Real.sqrt 8 * R_inf) + R_inf <
      |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval x - f x|} ≤
      ((n : ℝ) + 1) * bound := by
  have hA0 : 0 ≤ 2 * t * (ν ^ 2 / α) * (1 / Real.sqrt (N : ℝ)) := by positivity
  let E : Fin (n + 1) → Set Ω := fun k ↦
    {ω | 2 * t * (ν ^ 2 / α) * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) +
        Real.sqrt (8 * ((n : ℝ) + 1)) * R_inf <
      |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval
          (Polynomial.Chebyshev.clenshawCurtisNode n k) -
        pStar.eval (Polynomial.Chebyshev.clenshawCurtisNode n k)|}
  have hmono :
      P.real {ω | ∃ x ∈ Set.Icc (-1 : ℝ) 1,
        ((2 / Real.pi) * Real.log ((n : ℝ) + 1) + 1) * Real.sqrt ((n : ℝ) + 1) *
          (2 * t * (ν ^ 2 / α) * (1 / Real.sqrt (N : ℝ)) + Real.sqrt 8 * R_inf) + R_inf <
        |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval x - f x|} ≤
      P.real (⋃ k : Fin (n + 1), E k) := by
    refine measureReal_mono fun ω hω ↦ ?_
    obtain ⟨k, hk⟩ := uniform_event_subset_nodal_event hpStar hf hR0 hR hA0 (fun i ↦ ε i ω) hω
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    have hsqrt_eq :
        Real.sqrt ((n : ℝ) + 1) * (2 * t * (ν ^ 2 / α) * (1 / Real.sqrt (N : ℝ))) =
          2 * t * (ν ^ 2 / α) * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)) := by
      rw [Real.sqrt_div (by positivity)]
      ring
    simp only [E, Set.mem_ofPred_eq]
    linarith [hsqrt_eq]
  calc P.real {ω | ∃ x ∈ Set.Icc (-1 : ℝ) 1,
        ((2 / Real.pi) * Real.log ((n : ℝ) + 1) + 1) * Real.sqrt ((n : ℝ) + 1) *
          (2 * t * (ν ^ 2 / α) * (1 / Real.sqrt (N : ℝ)) + Real.sqrt 8 * R_inf) + R_inf <
        |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval x - f x|}
      ≤ P.real (⋃ k : Fin (n + 1), E k) := hmono
    _ ≤ ∑ k : Fin (n + 1), P.real (E k) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _k : Fin (n + 1), bound := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk_mem := Polynomial.Chebyshev.clenshawCurtisNode_mem_Icc n k
        exact (measureReal_abs_sub_poly_gt_le_dotProduct P hN hn hpStar hf hR0 hR ε hk_mem
          (2 * t * (ν ^ 2 / α) * Real.sqrt (((n : ℝ) + 1) / (N : ℝ)))).trans (hnode k)
    _ = ((n : ℝ) + 1) * bound := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]

/-- **Theorem 4.4, sub-Gaussian regime (`thm:infnorm2`, eq. 765)**: for $1 \le N$, $n < N$,
independent zero-mean $(\nu, \alpha)$-sub-exponential noise $\{\epsilon_i\}_{i=0}^N$, and
$0 \le t \le \min_{0 \le k \le n} t_*(y_k)$,
$$\mathbb{P}\!\left[\sup_{x \in [-1, 1]} |p_n(x) - f(x)| >
    \left(\frac{2}{\pi}\log(n + 1) + 1\right)\sqrt{n + 1}
      \left(2t\frac{\nu^2}{\alpha}\frac{1}{\sqrt{N}} +
      \sqrt{8}R_\infty\right) + R_\infty\right]
  \le 2(n + 1)\exp\!\left(-\frac{\nu^2}{2\alpha^2}t^2\right).$$ -/
theorem uniform_concentration_subexponential_of_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N n : ℕ} (hN : 1 ≤ N) (hn : n < N)
    {ε : Fin (N + 1) → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun ε P)
    {ν α : ℝ} (h_se : ∀ i : Fin (N + 1), ProbabilityTheory.HasSubexponentialParamMGF (ε i) ν α P)
    (hmean : ∀ i : Fin (N + 1), P[ε i] = 0)
    {f r : ℝ → ℝ} {pStar : ℝ[X]} (hpStar : pStar ∈ Polynomial.degreeLE ℝ n)
    (hf : ∀ z, f z = pStar.eval z + r z) {R_inf : ℝ} (hR0 : 0 ≤ R_inf)
    (hR : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |r z| ≤ R_inf)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ subexpThresholdMin N n) :
    P.real {ω | ∃ x ∈ Set.Icc (-1 : ℝ) 1,
      ((2 / Real.pi) * Real.log ((n : ℝ) + 1) + 1) * Real.sqrt ((n : ℝ) + 1) *
        (2 * t * (ν ^ 2 / α) * (1 / Real.sqrt (N : ℝ)) + Real.sqrt 8 * R_inf) + R_inf <
      |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval x - f x|} ≤
      2 * ((n : ℝ) + 1) * Real.exp (-(ν ^ 2 / (2 * α ^ 2)) * t ^ 2) := by
  have hmain := uniform_concentration_subexponential_aux hN hn (h_se 0).α_pos
    hpStar hf hR0 hR ht0 (bound := 2 * Real.exp (-(ν ^ 2 / (2 * α ^ 2)) * t ^ 2)) fun k ↦
      measureReal_abs_dotProduct_gt_le_subexponential_of_le hN hn h_indep h_se hmean
        (Polynomial.Chebyshev.clenshawCurtisNode_mem_Icc n k) ht0
        (ht.trans (Finset.inf'_le _ (Finset.mem_univ k)))
  exact hmain.trans_eq (by ring)

/-- **Theorem 4.4, sub-Gaussian regime under interval-wide threshold bound**: immediate corollary
of `uniform_concentration_subexponential_of_le` when $t \le t_*(x)$ for all $x \in [-1, 1]$. -/
theorem uniform_concentration_subexponential_of_forall_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N n : ℕ} (hN : 1 ≤ N) (hn : n < N)
    {ε : Fin (N + 1) → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun ε P)
    {ν α : ℝ} (h_se : ∀ i : Fin (N + 1), ProbabilityTheory.HasSubexponentialParamMGF (ε i) ν α P)
    (hmean : ∀ i : Fin (N + 1), P[ε i] = 0)
    {f r : ℝ → ℝ} {pStar : ℝ[X]} (hpStar : pStar ∈ Polynomial.degreeLE ℝ n)
    (hf : ∀ z, f z = pStar.eval z + r z) {R_inf : ℝ} (hR0 : 0 ≤ R_inf)
    (hR : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |r z| ≤ R_inf)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : ∀ x ∈ Set.Icc (-1 : ℝ) 1, t ≤ subexpThreshold N n x) :
    P.real {ω | ∃ x ∈ Set.Icc (-1 : ℝ) 1,
      ((2 / Real.pi) * Real.log ((n : ℝ) + 1) + 1) * Real.sqrt ((n : ℝ) + 1) *
        (2 * t * (ν ^ 2 / α) * (1 / Real.sqrt (N : ℝ)) + Real.sqrt 8 * R_inf) + R_inf <
      |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval x - f x|} ≤
      2 * ((n : ℝ) + 1) * Real.exp (-(ν ^ 2 / (2 * α ^ 2)) * t ^ 2) :=
  uniform_concentration_subexponential_of_le hN hn h_indep h_se hmean hpStar hf hR0 hR ht0
    (Finset.le_inf' _ _ fun k _ ↦ ht _ (Polynomial.Chebyshev.clenshawCurtisNode_mem_Icc n k))

/-- **Theorem 4.4, exponential regime (`thm:infnorm2`, eq. 770)**: for $1 \le N$, $n < N$,
independent zero-mean $(\nu, \alpha)$-sub-exponential noise $\{\epsilon_i\}_{i=0}^N$, and
$t > \max_{0 \le k \le n} t_*(y_k)$,
$$\mathbb{P}\!\left[\sup_{x \in [-1, 1]} |p_n(x) - f(x)| >
    \left(\frac{2}{\pi}\log(n + 1) + 1\right)\sqrt{n + 1}
      \left(2t\frac{\nu^2}{\alpha}\frac{1}{\sqrt{N}} +
      \sqrt{8}R_\infty\right) + R_\infty\right]
  \le 2(n + 1)\exp\!\left(-\frac{\nu^2}{2\alpha^2}t\right).$$ -/
theorem uniform_concentration_subexponential_of_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N n : ℕ} (hN : 1 ≤ N) (hn : n < N)
    {ε : Fin (N + 1) → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun ε P)
    {ν α : ℝ} (h_se : ∀ i : Fin (N + 1), ProbabilityTheory.HasSubexponentialParamMGF (ε i) ν α P)
    (hmean : ∀ i : Fin (N + 1), P[ε i] = 0)
    {f r : ℝ → ℝ} {pStar : ℝ[X]} (hpStar : pStar ∈ Polynomial.degreeLE ℝ n)
    (hf : ∀ z, f z = pStar.eval z + r z) {R_inf : ℝ} (hR0 : 0 ≤ R_inf)
    (hR : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |r z| ≤ R_inf)
    {t : ℝ} (ht : subexpThresholdMax N n < t) :
    P.real {ω | ∃ x ∈ Set.Icc (-1 : ℝ) 1,
      ((2 / Real.pi) * Real.log ((n : ℝ) + 1) + 1) * Real.sqrt ((n : ℝ) + 1) *
        (2 * t * (ν ^ 2 / α) * (1 / Real.sqrt (N : ℝ)) + Real.sqrt 8 * R_inf) + R_inf <
      |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval x - f x|} ≤
      2 * ((n : ℝ) + 1) * Real.exp (-(ν ^ 2 / (2 * α ^ 2)) * t) := by
  have ht0 : 0 ≤ t :=
    ((subexpThreshold_pos hN (le_of_lt hn) (Polynomial.Chebyshev.clenshawCurtisNode n 0)).trans
      ((Finset.le_sup' (fun k ↦ subexpThreshold N n (Polynomial.Chebyshev.clenshawCurtisNode n k))
        (Finset.mem_univ 0)).trans_lt ht)).le
  have hmain := uniform_concentration_subexponential_aux hN hn (h_se 0).α_pos
    hpStar hf hR0 hR ht0 (bound := 2 * Real.exp (-(ν ^ 2 / (2 * α ^ 2)) * t)) fun k ↦
      measureReal_abs_dotProduct_gt_le_subexponential_of_gt hN hn h_indep h_se hmean
        (Polynomial.Chebyshev.clenshawCurtisNode_mem_Icc n k)
        ((Finset.le_sup'
          (fun j ↦ subexpThreshold N n (Polynomial.Chebyshev.clenshawCurtisNode n j))
          (Finset.mem_univ k)).trans_lt ht)
  exact hmain.trans_eq (by ring)

/-- **Theorem 4.4, exponential regime under interval-wide threshold bound**: immediate corollary
of `uniform_concentration_subexponential_of_gt` when $t_*(x) < t$ for all $x \in [-1, 1]$. -/
theorem uniform_concentration_subexponential_of_forall_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N n : ℕ} (hN : 1 ≤ N) (hn : n < N)
    {ε : Fin (N + 1) → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun ε P)
    {ν α : ℝ} (h_se : ∀ i : Fin (N + 1), ProbabilityTheory.HasSubexponentialParamMGF (ε i) ν α P)
    (hmean : ∀ i : Fin (N + 1), P[ε i] = 0)
    {f r : ℝ → ℝ} {pStar : ℝ[X]} (hpStar : pStar ∈ Polynomial.degreeLE ℝ n)
    (hf : ∀ z, f z = pStar.eval z + r z) {R_inf : ℝ} (hR0 : 0 ≤ R_inf)
    (hR : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |r z| ≤ R_inf)
    {t : ℝ} (ht : ∀ x ∈ Set.Icc (-1 : ℝ) 1, subexpThreshold N n x < t) :
    P.real {ω | ∃ x ∈ Set.Icc (-1 : ℝ) 1,
      ((2 / Real.pi) * Real.log ((n : ℝ) + 1) + 1) * Real.sqrt ((n : ℝ) + 1) *
        (2 * t * (ν ^ 2 / α) * (1 / Real.sqrt (N : ℝ)) + Real.sqrt 8 * R_inf) + R_inf <
      |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval x - f x|} ≤
      2 * ((n : ℝ) + 1) * Real.exp (-(ν ^ 2 / (2 * α ^ 2)) * t) :=
  uniform_concentration_subexponential_of_gt hN hn h_indep h_se hmean hpStar hf hR0 hR
    ((Finset.sup'_lt_iff _).mpr fun k _ ↦
      ht _ (Polynomial.Chebyshev.clenshawCurtisNode_mem_Icc n k))

/-- **Theorem 4.4, unified all-$t \ge 0$ uniform sub-exponential tail bound (`thm:infnorm2`)**:
for every $t \ge 0$ (including the transition region $t_*^{\min} < t \le t_*^{\max}$),
$$\mathbb{P}\!\left[\sup_{x \in [-1, 1]} |p_n(x) - f(x)| >
    \left(\frac{2}{\pi}\log(n + 1) + 1\right)\sqrt{n + 1}
      \left(2t\frac{\nu^2}{\alpha}\frac{1}{\sqrt{N}} +
      \sqrt{8}R_\infty\right) + R_\infty\right]
  \le 2(n + 1)\exp\!\left(-\frac{\nu^2}{2\alpha^2}\min(t^2, t)\right).$$ -/
theorem uniform_concentration_subexponential {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N n : ℕ} (hN : 1 ≤ N) (hn : n < N)
    {ε : Fin (N + 1) → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun ε P)
    {ν α : ℝ} (h_se : ∀ i : Fin (N + 1), ProbabilityTheory.HasSubexponentialParamMGF (ε i) ν α P)
    (hmean : ∀ i : Fin (N + 1), P[ε i] = 0)
    {f r : ℝ → ℝ} {pStar : ℝ[X]} (hpStar : pStar ∈ Polynomial.degreeLE ℝ n)
    (hf : ∀ z, f z = pStar.eval z + r z) {R_inf : ℝ} (hR0 : 0 ≤ R_inf)
    (hR : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |r z| ≤ R_inf)
    {t : ℝ} (ht0 : 0 ≤ t) :
    P.real {ω | ∃ x ∈ Set.Icc (-1 : ℝ) 1,
      ((2 / Real.pi) * Real.log ((n : ℝ) + 1) + 1) * Real.sqrt ((n : ℝ) + 1) *
        (2 * t * (ν ^ 2 / α) * (1 / Real.sqrt (N : ℝ)) + Real.sqrt 8 * R_inf) + R_inf <
      |(noisyChebtruncPoly N n (noisySamples N f (fun i ↦ ε i ω))).eval x - f x|} ≤
      2 * ((n : ℝ) + 1) * Real.exp (-(ν ^ 2 / (2 * α ^ 2)) * min (t ^ 2) t) := by
  have hrate : 0 ≤ ν ^ 2 / (2 * α ^ 2) := by positivity
  have hmain := uniform_concentration_subexponential_aux hN hn (h_se 0).α_pos
    hpStar hf hR0 hR ht0 (bound := 2 * Real.exp (-(ν ^ 2 / (2 * α ^ 2)) * min (t ^ 2) t))
    fun k ↦ by
      have hk_mem := Polynomial.Chebyshev.clenshawCurtisNode_mem_Icc n k
      rcases le_or_gt t (subexpThreshold N n (Polynomial.Chebyshev.clenshawCurtisNode n k)) with
        hle | hgt
      · refine (measureReal_abs_dotProduct_gt_le_subexponential_of_le hN hn h_indep h_se hmean
          hk_mem ht0 hle).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
        rw [neg_mul, neg_mul, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) hrate
      · refine (measureReal_abs_dotProduct_gt_le_subexponential_of_gt hN hn h_indep h_se hmean
          hk_mem hgt).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
        rw [neg_mul, neg_mul, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) hrate
  exact hmain.trans_eq (by ring)

/-! ### Section 4.3: Intended-Domain Non-Vacuity Witnesses -/

/-- **Intended-domain non-vacuity witness for Theorems 4.1 and 4.3 (Gaussian noise)**:
on `Fin 3 → ℝ` equipped with the product standard normal measure
`Measure.pi (fun _ ↦ gaussianReal 0 1)` with $N = 2$, $n = 1$, $f = \mathrm{id}$, $p_1^* = X$, and
$R_\infty = 0$, the coordinate noise variables $\epsilon_i(\omega) = \omega_i$ satisfy every
hypothesis of Theorems 4.1 and 4.3 and yield explicit nontrivial pointwise and uniform
concentration bounds. -/
theorem exists_subgaussian_concentration_witness :
    ∃ (P : Measure (Fin 3 → ℝ)) (ε : Fin 3 → (Fin 3 → ℝ) → ℝ),
      IsProbabilityMeasure P ∧
      ProbabilityTheory.iIndepFun ε P ∧
      (∀ i : Fin 3,
        ProbabilityTheory.HasSubgaussianMGF (ε i) (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) P) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ, 0 ≤ t →
        P.real {ω | 2 * t * 1 * Real.sqrt (((1 : ℝ) + 1) / (2 : ℝ)) +
            (Real.sqrt (8 * ((1 : ℝ) + 1)) + 1) * 0 <
          |(noisyChebtruncPoly 2 1 (noisySamples 2 id (fun i ↦ ε i ω))).eval x - id x|} ≤
          2 * Real.exp (-t ^ 2 / 2)) ∧
      (∀ t : ℝ, 0 ≤ t →
        P.real {ω | ∃ x ∈ Set.Icc (-1 : ℝ) 1,
          ((2 / Real.pi) * Real.log ((1 : ℝ) + 1) + 1) * Real.sqrt ((1 : ℝ) + 1) *
            (2 * t * (1 / Real.sqrt (2 : ℝ)) + Real.sqrt 8 * 0) + 0 <
          |(noisyChebtruncPoly 2 1 (noisySamples 2 id (fun i ↦ ε i ω))).eval x - id x|} ≤
          2 * ((1 : ℝ) + 1) * Real.exp (-t ^ 2 / 2)) := by
  let μG : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let P : Measure (Fin 3 → ℝ) := Measure.pi (fun _ : Fin 3 ↦ μG)
  let ε : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i ω ↦ ω i
  have h_indep : ProbabilityTheory.iIndepFun ε P :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have h_id_sg : ProbabilityTheory.HasSubgaussianMGF id (1 : ℝ≥0) μG :=
    { integrable_exp_mul := fun t ↦ ProbabilityTheory.integrable_exp_mul_gaussianReal t
      mgf_le := fun t ↦ by
        rw [ProbabilityTheory.mgf_id_gaussianReal]
        simp }
  have h_sg : ∀ i : Fin 3,
      ProbabilityTheory.HasSubgaussianMGF (ε i) (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) P := by
    intro i
    have hmp : P.map (ε i) = μG :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 3 ↦ μG) i).map_eq
    have hmeas : AEMeasurable (ε i) P := (measurable_pi_apply i).aemeasurable
    rw [show (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = (1 : ℝ≥0) by ext; simp,
      ← ProbabilityTheory.HasSubgaussianMGF.id_map_iff hmeas, hmp]
    exact h_id_sg
  have hpX : Polynomial.X ∈ Polynomial.degreeLE ℝ 1 := by
    rw [Polynomial.mem_degreeLE, Polynomial.degree_X]
  have hid : ∀ z : ℝ, id z = Polynomial.X.eval z + 0 := fun z ↦ by simp
  have hR : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |(0 : ℝ)| ≤ 0 := fun _ _ ↦ by simp
  refine ⟨P, ε, inferInstance, h_indep, h_sg, ?_, ?_⟩
  · intro x hx t ht
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      pointwise_concentration_subgaussian (by decide : 1 ≤ 2) (by decide : 1 < 2)
        h_indep zero_le_one h_sg hpX hid le_rfl hR hx ht
  · intro t ht
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      uniform_concentration_subgaussian (by decide : 1 ≤ 2) (by decide : 1 < 2)
        h_indep zero_le_one h_sg hpX hid le_rfl hR ht

/-- **Intended-domain non-vacuity witness for Theorems 4.2 and 4.4 (Laplace noise)**:
on `Fin 3 → ℝ` equipped with the product standard Laplace measure
`Measure.pi (fun _ ↦ TauCeti.Probability.laplaceMeasure 0 1)` with $N = 2$, $n = 1$,
$f = \mathrm{id}$, $p_1^* = X$, and $R_\infty = 0$, the coordinate noise variables
$\epsilon_i(\omega) = \omega_i$ have mean zero and satisfy `HasSubexponentialParamMGF (ε i) 2 2 P`,
yielding explicit nontrivial pointwise and uniform concentration bounds. -/
theorem exists_subexponential_concentration_witness :
    ∃ (P : Measure (Fin 3 → ℝ)) (ε : Fin 3 → (Fin 3 → ℝ) → ℝ),
      IsProbabilityMeasure P ∧
      ProbabilityTheory.iIndepFun ε P ∧
      (∀ i : Fin 3, ProbabilityTheory.HasSubexponentialParamMGF (ε i) 2 2 P) ∧
      (∀ i : Fin 3, P[ε i] = 0) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ, 0 ≤ t → t ≤ subexpThreshold 2 1 x →
        P.real {ω | 2 * t * (2 ^ 2 / 2) * Real.sqrt (((1 : ℝ) + 1) / (2 : ℝ)) +
            (Real.sqrt (8 * ((1 : ℝ) + 1)) + 1) * 0 <
          |(noisyChebtruncPoly 2 1 (noisySamples 2 id (fun i ↦ ε i ω))).eval x - id x|} ≤
          2 * Real.exp (-(2 ^ 2 / (2 * 2 ^ 2)) * t ^ 2)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t : ℝ, subexpThreshold 2 1 x < t →
        P.real {ω | 2 * t * (2 ^ 2 / 2) * Real.sqrt (((1 : ℝ) + 1) / (2 : ℝ)) +
            (Real.sqrt (8 * ((1 : ℝ) + 1)) + 1) * 0 <
          |(noisyChebtruncPoly 2 1 (noisySamples 2 id (fun i ↦ ε i ω))).eval x - id x|} ≤
          2 * Real.exp (-(2 ^ 2 / (2 * 2 ^ 2)) * t)) ∧
      (∀ t : ℝ, 0 ≤ t →
        P.real {ω | ∃ x ∈ Set.Icc (-1 : ℝ) 1,
          ((2 / Real.pi) * Real.log ((1 : ℝ) + 1) + 1) * Real.sqrt ((1 : ℝ) + 1) *
            (2 * t * (2 ^ 2 / 2) * (1 / Real.sqrt (2 : ℝ)) + Real.sqrt 8 * 0) + 0 <
          |(noisyChebtruncPoly 2 1 (noisySamples 2 id (fun i ↦ ε i ω))).eval x - id x|} ≤
          2 * ((1 : ℝ) + 1) * Real.exp (-(2 ^ 2 / (2 * 2 ^ 2)) * min (t ^ 2) t)) := by
  let μL : Measure ℝ := TauCeti.Probability.laplaceMeasure 0 1
  have : IsProbabilityMeasure μL :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  let P : Measure (Fin 3 → ℝ) := Measure.pi (fun _ : Fin 3 ↦ μL)
  let ε : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i ω ↦ ω i
  have h_indep : ProbabilityTheory.iIndepFun ε P :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have h_id_se : ProbabilityTheory.HasSubexponentialParamMGF (fun x : ℝ ↦ x) 2 2 μL := by
    simpa using ProbabilityTheory.hasSubexponentialParamMGF_laplaceMeasure 0 (b := 1) zero_lt_one
  have h_id_mean : μL[(fun x : ℝ ↦ x)] = 0 :=
    TauCeti.Probability.integral_id_laplaceMeasure zero_lt_one 0
  have hmean : ∀ i : Fin 3, P[ε i] = 0 := by
    intro i
    have hmp : P.map (ε i) = μL :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 3 ↦ μL) i).map_eq
    have hmeas : AEMeasurable (ε i) P := (measurable_pi_apply i).aemeasurable
    calc P[ε i] = ∫ y, (fun x : ℝ ↦ x) y ∂(P.map (ε i)) :=
          (integral_map hmeas aestronglyMeasurable_id).symm
      _ = μL[(fun x : ℝ ↦ x)] := by rw [hmp]
      _ = 0 := h_id_mean
  have h_se : ∀ i : Fin 3, ProbabilityTheory.HasSubexponentialParamMGF (ε i) 2 2 P := by
    intro i
    have hmp : P.map (ε i) = μL :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 3 ↦ μL) i).map_eq
    have hmeas : AEMeasurable (ε i) P := (measurable_pi_apply i).aemeasurable
    refine ProbabilityTheory.hasSubexponentialParamMGF_of_integral_eq_zero
      (by norm_num) (by norm_num) ?_ (hmean i) ?_ ?_
    · change Integrable (id ∘ ε i) P
      rw [← integrable_map_measure aestronglyMeasurable_id hmeas, hmp]
      exact h_id_se.integrable
    · intro t ht
      change Integrable ((fun x : ℝ ↦ Real.exp (t * x)) ∘ ε i) P
      rw [← integrable_map_measure (by fun_prop) hmeas, hmp]
      exact h_id_se.integrable_exp_mul_of_integral_eq_zero h_id_mean ht
    · intro t ht
      have hmgf := congrFun (ProbabilityTheory.mgf_id_map hmeas).symm t
      change ProbabilityTheory.mgf (ε i) P t = ProbabilityTheory.mgf id (P.map (ε i)) t at hmgf
      rw [hmgf, hmp]
      exact h_id_se.mgf_le_of_integral_eq_zero h_id_mean ht
  have hpX : Polynomial.X ∈ Polynomial.degreeLE ℝ 1 := by
    rw [Polynomial.mem_degreeLE, Polynomial.degree_X]
  have hid : ∀ z : ℝ, id z = Polynomial.X.eval z + 0 := fun z ↦ by simp
  have hR : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |(0 : ℝ)| ≤ 0 := fun _ _ ↦ by simp
  refine ⟨P, ε, inferInstance, h_indep, h_se, hmean, ?_, ?_, ?_⟩
  · intro x hx t ht0 ht
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      pointwise_concentration_subexponential_of_le (by decide : 1 ≤ 2) (by decide : 1 < 2)
        h_indep h_se hmean hpX hid le_rfl hR hx ht0 ht
  · intro x hx t ht
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      pointwise_concentration_subexponential_of_gt (by decide : 1 ≤ 2) (by decide : 1 < 2)
        h_indep h_se hmean hpX hid le_rfl hR hx ht
  · intro t ht0
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      uniform_concentration_subexponential (by decide : 1 ≤ 2) (by decide : 1 < 2)
        h_indep h_se hmean hpX hid le_rfl hR ht0

end Papers.arxiv_2410_02317
