module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Kalai, Yosef Rinott, Tomer Shoham,
   "Random Circuit Sampling: Fourier Expansion and Statistics", arXiv:2404.00935 (v1),
   https://arxiv.org/abs/2404.00935. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00935.NoiseModels
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Multinomial.Moments
public import TauCeti.Probability.Distributions.Dirichlet.Moments

/-!
# Fidelity Estimators and Porter–Thomas Moment Identities

Formalizes Section 2.3, Section 3.1, and Appendix B of Kalai, Rinott, and
Shoham (`arXiv:2404.00935v1`): power sums $w^{(k)}$, the linear cross-entropy estimator $U$ and
its circuit-wise unbiased normalization $V$, the maximum-likelihood log-likelihood and score
equation (with concavity/uniqueness on $(0, 1)$ and zero-mean population Fisher score), the
collision estimators $T^2$, $T$, and $S^2$, and exact expectations under the Porter–Thomas
Dirichlet distribution `dirichletMeasure (fun _ ↦ 1)`.

## Main declarations

- `Papers.arxiv_2404_00935.probPowerSum`,
  `Papers.arxiv_2404_00935.probPowerSum_sub_inv_eq_sum_sq`,
  `Papers.arxiv_2404_00935.probPowerSum_sub_inv_eq_two_pow_sum_fourierWeight`:
  power sums $w^{(k)} = \sum_x w(x)^k$, strict non-uniformity lower bound $w^{(2)} > 2^{-n}$,
  and Parseval identity $w^{(2)} - 2^{-n} = 2^n \sum_{k=1}^n W^k[w]$.
- `Papers.arxiv_2404_00935.estimatorU`, `Papers.arxiv_2404_00935.estimatorV`,
  `Papers.arxiv_2404_00935.integral_estimatorU_googleNoise`,
  `Papers.arxiv_2404_00935.integral_estimatorV_googleNoise`:
  estimators $U$ and $V$ and their exact multinomial expectations under Google's noise model.
- `Papers.arxiv_2404_00935.googleLogLikelihood`, `Papers.arxiv_2404_00935.mleScore`,
  `Papers.arxiv_2404_00935.hasDerivAt_googleLogLikelihood`,
  `Papers.arxiv_2404_00935.mleScore_strictAntiOn`,
  `Papers.arxiv_2404_00935.mleScore_eq_zero_unique`,
  `Papers.arxiv_2404_00935.integral_mleScore_term_categorical`:
  MLE score equation, derivative identity, strict monotonicity, root uniqueness, and zero-mean
  population score.
- `Papers.arxiv_2404_00935.estimatorTSq`, `Papers.arxiv_2404_00935.estimatorT`,
  `Papers.arxiv_2404_00935.estimatorSSq`,
  `Papers.arxiv_2404_00935.integral_estimatorSSq_googleNoise`,
  `Papers.arxiv_2404_00935.integral_estimatorTSq_googleNoise`:
  collision-based estimators $T^2$, $T$, and $S^2$, and exact single-circuit expectations.
- `Papers.arxiv_2404_00935.porterThomasMeasure`, `Papers.arxiv_2404_00935.ptCircuitSimplex`,
  `Papers.arxiv_2404_00935.integral_fourierCoeff_porterThomasMeasure_of_nonempty`,
  `Papers.arxiv_2404_00935.integral_fourierCoeff_sq_porterThomasMeasure_of_nonempty`,
  `Papers.arxiv_2404_00935.integral_fourierWeight_porterThomasMeasure`,
  `Papers.arxiv_2404_00935.integral_porterThomas_integral_estimatorTSq`,
  `Papers.arxiv_2404_00935.integral_porterThomas_integral_estimatorU`:
  Porter–Thomas law, Fourier–Walsh second moments, random-circuit unbiasedness of $T^2$, and
  finite-$n$ bias factor $(2^n - 1)/(2^n + 1)$ of $U$.

## Source correspondence

- `main.tex` (`arXiv:2404.00935v1`):
  - Section 2.2 `\label{e:fxeb}`, Section 2.3 (lines 452–477), and Appendix B `\label{app:est}`
    `\label{eq:U}`, `\label{eq:S_squared}`
    (lines 2667–2714): `probPowerSum`, `estimatorU`, `estimatorV`, `googleLogLikelihood`,
    `mleScore`, `estimatorTSq`, `estimatorT`, `estimatorSSq`.
  - Section 3.1 (lines 501–511): `porterThomasMeasure`,
    `integral_fourierCoeff_porterThomasMeasure_of_nonempty`,
    `integral_fourierCoeff_sq_porterThomasMeasure_of_nonempty`,
    `integral_fourierWeight_porterThomasMeasure`.

## Formalization Notes

In Appendix B (`main.tex:2703`), the text asserts that $U$ is unbiased over all random circuits.
Under Google's noise model $\phi\,w(x) + (1 - \phi) 2^{-n}$ and the Porter–Thomas simplex law
$\mathrm{Dir}(1, \dots, 1)$ on $\Omega_n$, exact evaluation gives
$\mathbb{E}[U] = \frac{2^n - 1}{2^n + 1}\,\phi$, which has a finite-qubit bias factor
$(2^n - 1)/(2^n + 1) < 1$ (vanishing exponentially as $n \to \infty$, while $T^2$ is strictly
unbiased for $\phi^2$ at every $n \ge 1$). See `README.md#formalization-notes` and
`ErrataCounterexamples.lean`.
-/

public section
noncomputable section

namespace Papers.arxiv_2404_00935

open scoped BigOperators NNReal
open BooleanFunction Convexity MeasureTheory ProbabilityTheory TauCeti.Probability

private lemma card_boolCube_fin_est (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp

private lemma univ_boolCube_eq_est (n : ℕ) :
    (@Finset.univ (Fin n → Bool) BooleanFunction.instFintypeBoolCube) =
      (@Finset.univ (Fin n → Bool) Pi.instFintype) := by
  ext x; simp [@Finset.mem_univ _ Pi.instFintype]

private lemma two_pow_pos_real (n : ℕ) : (0 : ℝ) < (2 : ℝ) ^ n := by
  positivity

private lemma two_pow_sub_one_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ n := by
        exact_mod_cast Nat.pow_le_pow_right (by omega) hn
  linarith

/-! ### Power Sums $w^{(k)}$ and Cauchy–Schwarz Non-Degeneracy -/

section PowerSums

/-- Power sum $w^{(k)} = \sum_{x \in \Omega_n} w(x)^k$ of a weight function $w : \Omega_n \to
\mathbb{R}$. -/
def probPowerSum {n : ℕ} (w : (Fin n → Bool) → ℝ) (k : ℕ) : ℝ :=
  ∑ x : Fin n → Bool, w x ^ k

lemma probPowerSum_def {n : ℕ} (w : (Fin n → Bool) → ℝ) (k : ℕ) :
    probPowerSum w k = ∑ x : Fin n → Bool, w x ^ k := by rfl

@[simp, grind =]
lemma probPowerSum_apply {n : ℕ} (w : (Fin n → Bool) → ℝ) (k : ℕ) :
    probPowerSum w k = ∑ x : Fin n → Bool, w x ^ k := by rfl

/-- Centered $L^2$-variance identity on the Boolean cube: for any $w : \Omega_n \to \mathbb{R}$
summing to $1$, $w^{(2)} - 2^{-n} = \sum_{x \in \Omega_n} (w(x) - 2^{-n})^2$. -/
theorem probPowerSum_sub_inv_eq_sum_sq {n : ℕ} {w : (Fin n → Bool) → ℝ}
    (hw : ∑ x : Fin n → Bool, w x = 1) :
    probPowerSum w 2 - ((2 : ℝ) ^ n)⁻¹ =
      ∑ x : Fin n → Bool, (w x - ((2 : ℝ) ^ n)⁻¹) ^ 2 := by
  rw [probPowerSum_apply]
  have h2 : (2 : ℝ) ^ n ≠ 0 := (two_pow_pos_real n).ne'
  have hexp : ∀ x : Fin n → Bool,
      (w x - ((2 : ℝ) ^ n)⁻¹) ^ 2 =
        w x ^ 2 - 2 * ((2 : ℝ) ^ n)⁻¹ * w x + (((2 : ℝ) ^ n)⁻¹) ^ 2 := fun x ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw,
    Finset.sum_const, Finset.card_univ, card_boolCube_fin_est, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  field_simp [h2]
  ring

/-- Cauchy–Schwarz / $L^2$ lower bound $w^{(2)} \ge 2^{-n}$ for any weight function summing to $1$.
-/
theorem probPowerSum_two_ge_inv {n : ℕ} {w : (Fin n → Bool) → ℝ}
    (hw : ∑ x : Fin n → Bool, w x = 1) :
    ((2 : ℝ) ^ n)⁻¹ ≤ probPowerSum w 2 := by
  have hdiff : 0 ≤ probPowerSum w 2 - ((2 : ℝ) ^ n)⁻¹ := by
    rw [probPowerSum_sub_inv_eq_sum_sq hw]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Strict collision-probability gap: for $\sum_x w(x) = 1$, $w^{(2)} > 2^{-n}$ if and only if
$w$ is not identically $2^{-n}$. -/
theorem probPowerSum_two_gt_inv_iff {n : ℕ} {w : (Fin n → Bool) → ℝ}
    (hw : ∑ x : Fin n → Bool, w x = 1) :
    ((2 : ℝ) ^ n)⁻¹ < probPowerSum w 2 ↔ ∃ x : Fin n → Bool, w x ≠ ((2 : ℝ) ^ n)⁻¹ := by
  rw [← sub_pos, probPowerSum_sub_inv_eq_sum_sq hw,
    Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · rintro ⟨x, _, hx⟩
    exact ⟨x, fun h ↦ by simp [h] at hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, Finset.mem_univ x, sq_pos_of_ne_zero (sub_ne_zero.mpr hx)⟩

/-- Normalized denominator positivity: $2^n w^{(2)} - 1 > 0$ if and only if $w$ is non-uniform.
-/
theorem two_pow_mul_probPowerSum_two_sub_one_pos_iff {n : ℕ} {w : (Fin n → Bool) → ℝ}
    (hw : ∑ x : Fin n → Bool, w x = 1) :
    0 < (2 : ℝ) ^ n * probPowerSum w 2 - 1 ↔ ∃ x : Fin n → Bool, w x ≠ ((2 : ℝ) ^ n)⁻¹ := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := two_pow_pos_real n
  have hmul : (2 : ℝ) ^ n * probPowerSum w 2 - 1 =
      (2 : ℝ) ^ n * (probPowerSum w 2 - ((2 : ℝ) ^ n)⁻¹) := by
    field_simp [h2pos.ne']
  rw [hmul, mul_pos_iff_of_pos_left h2pos, sub_pos, probPowerSum_two_gt_inv_iff hw]

/-- Parseval identity linking $w^{(2)} - 2^{-n}$ to positive-degree Walsh–Fourier weights:
$w^{(2)} - 2^{-n} = 2^n \sum_{k=1}^n W^k[w]$. -/
theorem probPowerSum_sub_inv_eq_two_pow_sum_fourierWeight {n : ℕ} {w : (Fin n → Bool) → ℝ}
    (hw : ∑ x : Fin n → Bool, w x = 1) :
    probPowerSum w 2 - ((2 : ℝ) ^ n)⁻¹ =
      (2 : ℝ) ^ n * ∑ k ∈ Finset.Icc 1 n, fourierWeight k w := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := (two_pow_pos_real n).ne'
  have hvar := cubeVar_eq_sum_fourierWeight w
  rw [Fintype.card_fin] at hvar
  rw [← hvar, cubeVar_eq_sub, cubeExpect_def, cubeExpect_def, Fintype.card_fin,
    univ_boolCube_eq_est, hw, ← probPowerSum_apply]
  field_simp [h2]

/-- Attenuation of the second power sum under Google's basic noise model:
$(\phi w + (1 - \phi) 2^{-n})^{(2)} - 2^{-n} = \phi^2 (w^{(2)} - 2^{-n})$. -/
theorem probPowerSum_googleNoiseDist_sub_inv {n : ℕ} (φ : ℝ) {w : (Fin n → Bool) → ℝ}
    (hw : ∑ x : Fin n → Bool, w x = 1) :
    probPowerSum (googleNoiseDist φ w) 2 - ((2 : ℝ) ^ n)⁻¹ =
      φ ^ 2 * (probPowerSum w 2 - ((2 : ℝ) ^ n)⁻¹) := by
  rw [probPowerSum_sub_inv_eq_sum_sq (sum_googleNoiseDist φ hw),
    probPowerSum_sub_inv_eq_sum_sq hw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [googleNoiseDist_apply]
  ring

end PowerSums

/-! ### Linear Cross-Entropy Estimators $U$ and $V$ -/

section LinearCrossEntropy

/-- Linear cross-entropy fidelity estimator $U = 2^n N^{-1} \sum_x n_x w(x) - 1$. -/
def estimatorU {n : ℕ} (w : (Fin n → Bool) → ℝ) (N : ℕ)
    (counts : (Fin n → Bool) → ℕ) : ℝ :=
  (2 : ℝ) ^ n * (N : ℝ)⁻¹ * (∑ x : Fin n → Bool, (counts x : ℝ) * w x) - 1

lemma estimatorU_def {n : ℕ} (w : (Fin n → Bool) → ℝ) (N : ℕ)
    (counts : (Fin n → Bool) → ℕ) :
    estimatorU w N counts =
      (2 : ℝ) ^ n * (N : ℝ)⁻¹ * (∑ x : Fin n → Bool, (counts x : ℝ) * w x) - 1 := by rfl

@[simp, grind =]
lemma estimatorU_apply {n : ℕ} (w : (Fin n → Bool) → ℝ) (N : ℕ)
    (counts : (Fin n → Bool) → ℕ) :
    estimatorU w N counts =
      (2 : ℝ) ^ n * (N : ℝ)⁻¹ * (∑ x : Fin n → Bool, (counts x : ℝ) * w x) - 1 := by rfl

/-- Sample-sequence form of `estimatorU`: when `counts x` counts occurrences of `x` in
$z : \mathrm{Fin}\,N \to \Omega_n$, $\sum_x n_x w(x) = \sum_{j=0}^{N-1} w(z_j)$. -/
theorem estimatorU_sample_eq_counts {n N : ℕ} (w : (Fin n → Bool) → ℝ)
    (z : Fin N → (Fin n → Bool)) :
    (2 : ℝ) ^ n * (N : ℝ)⁻¹ * (∑ j : Fin N, w (z j)) - 1 =
      estimatorU w N (fun x ↦ (Finset.univ.filter fun j ↦ z j = x).card) := by
  rw [estimatorU_apply]
  congr 2
  have hpart : (∑ j : Fin N, w (z j)) =
      ∑ x : Fin n → Bool, ∑ _j ∈ Finset.univ.filter (fun j : Fin N ↦ z j = x), w x := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N)))
      (t := (Finset.univ : Finset (Fin n → Bool))) (g := z) (fun j _ ↦ Finset.mem_univ _)
      (fun j ↦ w (z j))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(Finset.mem_filter.mp hj).2]
  rw [hpart]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [Finset.sum_const, nsmul_eq_mul]

/-- Normalized linear cross-entropy estimator $V = U / (2^n w^{(2)} - 1)$. -/
def estimatorV {n : ℕ} (w : (Fin n → Bool) → ℝ) (N : ℕ)
    (counts : (Fin n → Bool) → ℕ) : ℝ :=
  estimatorU w N counts / ((2 : ℝ) ^ n * probPowerSum w 2 - 1)

lemma estimatorV_def {n : ℕ} (w : (Fin n → Bool) → ℝ) (N : ℕ)
    (counts : (Fin n → Bool) → ℕ) :
    estimatorV w N counts =
      estimatorU w N counts / ((2 : ℝ) ^ n * probPowerSum w 2 - 1) := by rfl

@[simp, grind =]
lemma estimatorV_apply {n : ℕ} (w : (Fin n → Bool) → ℝ) (N : ℕ)
    (counts : (Fin n → Bool) → ℕ) :
    estimatorV w N counts =
      estimatorU w N counts / ((2 : ℝ) ^ n * probPowerSum w 2 - 1) := by rfl

/-- Single-circuit expectation of `estimatorU` under Google's basic noise model
$\mathrm{Multinomial}(N, \phi w + (1 - \phi) 2^{-n})$:
$\mathbb{E}[U] = \phi (2^n w^{(2)} - 1)$ for every $N \ne 0$. -/
theorem integral_estimatorU_googleNoise {n N : ℕ} (hN : N ≠ 0) {φ : ℝ} (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ 1) (w : StdSimplex ℝ≥0 (Fin n → Bool)) :
    ∫ counts, estimatorU (fun x ↦ (w.weights x : ℝ)) N counts
        ∂multinomialMeasure N (googleNoiseSimplex φ hφ0 hφ1 w) =
      φ * ((2 : ℝ) ^ n * probPowerSum (fun x ↦ (w.weights x : ℝ)) 2 - 1) := by
  let μ := multinomialMeasure N (googleNoiseSimplex φ hφ0 hφ1 w)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_multinomialMeasure N _
  have hsum : ∫ counts, (∑ x : Fin n → Bool, (counts x : ℝ) * (w.weights x : ℝ)) ∂μ =
      ∑ x : Fin n → Bool, ∫ counts, (counts x : ℝ) * (w.weights x : ℝ) ∂μ :=
    integral_finsetSum Finset.univ fun x _ ↦ integrable_multinomialMeasure _ N _
  simp_rw [estimatorU_apply]
  rw [integral_sub (integrable_multinomialMeasure _ N _) (integrable_const _),
    integral_const_mul, hsum, integral_const, probReal_univ, one_smul]
  have hterm : ∀ x : Fin n → Bool,
      ∫ counts, (counts x : ℝ) * (w.weights x : ℝ) ∂μ =
        ((N : ℝ) * (φ * (w.weights x : ℝ) + (1 - φ) * ((2 : ℝ) ^ n)⁻¹)) *
          (w.weights x : ℝ) := fun x ↦ by
    rw [integral_mul_const, integral_cast_apply_multinomialMeasure,
      googleNoiseSimplex_weights_coe]
  simp_rw [hterm]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h2 : (2 : ℝ) ^ n ≠ 0 := (two_pow_pos_real n).ne'
  have hw1 : ∑ x : Fin n → Bool, (w.weights x : ℝ) = 1 := w.sum_coe_weights
  have hw2 : ∑ x : Fin n → Bool, (w.weights x : ℝ) * (w.weights x : ℝ) =
      probPowerSum (fun x ↦ (w.weights x : ℝ)) 2 := by
    rw [probPowerSum_apply]
    refine Finset.sum_congr rfl fun x _ ↦ (pow_two _).symm
  have hexp : ∑ x : Fin n → Bool,
      ((N : ℝ) * (φ * (w.weights x : ℝ) + (1 - φ) * ((2 : ℝ) ^ n)⁻¹)) * (w.weights x : ℝ) =
      (N : ℝ) * (φ * probPowerSum (fun x ↦ (w.weights x : ℝ)) 2 +
        (1 - φ) * ((2 : ℝ) ^ n)⁻¹) := by
    calc
      _ = ∑ x : Fin n → Bool,
            ((N : ℝ) * φ * ((w.weights x : ℝ) * (w.weights x : ℝ)) +
              (N : ℝ) * ((1 - φ) * ((2 : ℝ) ^ n)⁻¹) * (w.weights x : ℝ)) := by
          refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (N : ℝ) * φ * (∑ x : Fin n → Bool, (w.weights x : ℝ) * (w.weights x : ℝ)) +
            (N : ℝ) * ((1 - φ) * ((2 : ℝ) ^ n)⁻¹) *
              (∑ x : Fin n → Bool, (w.weights x : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by rw [hw1, hw2]; ring
  rw [hexp]
  field_simp [hN0, h2]
  ring

/-- Single-circuit unbiasedness of `estimatorV`: for $N \ne 0$ and any non-uniform circuit
distribution $w$, $\mathbb{E}[V] = \phi$. -/
theorem integral_estimatorV_googleNoise {n N : ℕ} (hN : N ≠ 0) {φ : ℝ} (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ 1) (w : StdSimplex ℝ≥0 (Fin n → Bool))
    (hw : ∃ x : Fin n → Bool, (w.weights x : ℝ) ≠ ((2 : ℝ) ^ n)⁻¹) :
    ∫ counts, estimatorV (fun x ↦ (w.weights x : ℝ)) N counts
        ∂multinomialMeasure N (googleNoiseSimplex φ hφ0 hφ1 w) = φ := by
  have hden_pos :
      0 < (2 : ℝ) ^ n * probPowerSum (fun x ↦ (w.weights x : ℝ)) 2 - 1 :=
    (two_pow_mul_probPowerSum_two_sub_one_pos_iff w.sum_coe_weights).mpr hw
  simp_rw [estimatorV_apply]
  rw [integral_div, integral_estimatorU_googleNoise hN hφ0 hφ1 w,
    mul_div_cancel_right₀ φ hden_pos.ne']

end LinearCrossEntropy

/-! ### Maximum Likelihood Estimator -/

section MaximumLikelihood

/-- Log-likelihood $\ell(\phi) = \sum_{j=1}^N \log(\phi\,w(z_j) + (1 - \phi)\,2^{-n})$ under
Google's basic noise model. -/
def googleLogLikelihood {n N : ℕ} (w : (Fin n → Bool) → ℝ)
    (z : Fin N → (Fin n → Bool)) (φ : ℝ) : ℝ :=
  ∑ j : Fin N, Real.log (googleNoiseDist φ w (z j))

lemma googleLogLikelihood_def {n N : ℕ} (w : (Fin n → Bool) → ℝ)
    (z : Fin N → (Fin n → Bool)) (φ : ℝ) :
    googleLogLikelihood w z φ = ∑ j : Fin N, Real.log (googleNoiseDist φ w (z j)) := by rfl

@[simp, grind =]
lemma googleLogLikelihood_apply {n N : ℕ} (w : (Fin n → Bool) → ℝ)
    (z : Fin N → (Fin n → Bool)) (φ : ℝ) :
    googleLogLikelihood w z φ = ∑ j : Fin N, Real.log (googleNoiseDist φ w (z j)) := by rfl

/-- Score function
$\ell'(\phi) = \sum_{j=1}^N \frac{w(z_j) - 2^{-n}}{\phi\,w(z_j) + (1 - \phi)\,2^{-n}}$
of `googleLogLikelihood`. -/
def mleScore {n N : ℕ} (w : (Fin n → Bool) → ℝ)
    (z : Fin N → (Fin n → Bool)) (φ : ℝ) : ℝ :=
  ∑ j : Fin N, (w (z j) - ((2 : ℝ) ^ n)⁻¹) / googleNoiseDist φ w (z j)

lemma mleScore_def {n N : ℕ} (w : (Fin n → Bool) → ℝ)
    (z : Fin N → (Fin n → Bool)) (φ : ℝ) :
    mleScore w z φ =
      ∑ j : Fin N, (w (z j) - ((2 : ℝ) ^ n)⁻¹) / googleNoiseDist φ w (z j) := by rfl

@[simp, grind =]
lemma mleScore_apply {n N : ℕ} (w : (Fin n → Bool) → ℝ)
    (z : Fin N → (Fin n → Bool)) (φ : ℝ) :
    mleScore w z φ =
      ∑ j : Fin N, (w (z j) - ((2 : ℝ) ^ n)⁻¹) / googleNoiseDist φ w (z j) := by rfl

/-- Strict positivity of $\mathbf{N}_C(x)$ for $\phi \in (0, 1)$ and $w(x) \ge 0$. -/
lemma googleNoiseDist_pos_of_mem_Ioo {n : ℕ} {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 1)
    {w : (Fin n → Bool) → ℝ} (hw : ∀ x, 0 ≤ w x) (x : Fin n → Bool) :
    0 < googleNoiseDist φ w x := by
  rw [googleNoiseDist_apply]
  have h1 : 0 ≤ φ * w x := mul_nonneg hφ.1.le (hw x)
  have h2 : 0 < (1 - φ) * ((2 : ℝ) ^ n)⁻¹ :=
    mul_pos (sub_pos.mpr hφ.2) (inv_pos.mpr (two_pow_pos_real n))
  linarith

private lemma hasDerivAt_googleNoiseDist {n : ℕ} (w : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) (φ : ℝ) :
    HasDerivAt (fun t ↦ googleNoiseDist t w x) (w x - ((2 : ℝ) ^ n)⁻¹) φ := by
  have heq : (fun t ↦ googleNoiseDist t w x) =
      fun t ↦ ((w x - ((2 : ℝ) ^ n)⁻¹) * t + ((2 : ℝ) ^ n)⁻¹) := by
    ext t
    rw [googleNoiseDist_apply]
    ring
  rw [heq]
  simpa using ((hasDerivAt_id φ).const_mul (w x - ((2 : ℝ) ^ n)⁻¹)).add_const (((2 : ℝ) ^ n)⁻¹)

/-- Derivative of `googleLogLikelihood` equals `mleScore`:
$\frac{d}{d\phi} \ell(\phi) = \sum_{j=1}^N \frac{w(z_j) - 2^{-n}}
{\phi\,w(z_j) + (1 - \phi)\,2^{-n}}$. -/
theorem hasDerivAt_googleLogLikelihood {n N : ℕ} (w : (Fin n → Bool) → ℝ)
    (z : Fin N → (Fin n → Bool)) {φ : ℝ}
    (hpos : ∀ j : Fin N, 0 < googleNoiseDist φ w (z j)) :
    HasDerivAt (googleLogLikelihood w z) (mleScore w z φ) φ := by
  have heq : googleLogLikelihood w z =
      fun t ↦ ∑ j : Fin N, Real.log (googleNoiseDist t w (z j)) :=
    funext (googleLogLikelihood_apply w z)
  rw [heq, mleScore_apply]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  exact (hasDerivAt_googleNoiseDist w (z j) φ).log (hpos j).ne'

/-- Derivative of the MLE score function:
$\ell''(\phi) = -\sum_{j=1}^N \left(\frac{w(z_j) - 2^{-n}}{\phi\,w(z_j) +
(1 - \phi)\,2^{-n}}\right)^2$. -/
theorem hasDerivAt_mleScore {n N : ℕ} (w : (Fin n → Bool) → ℝ)
    (z : Fin N → (Fin n → Bool)) {φ : ℝ}
    (hpos : ∀ j : Fin N, 0 < googleNoiseDist φ w (z j)) :
    HasDerivAt (mleScore w z)
      (-∑ j : Fin N, ((w (z j) - ((2 : ℝ) ^ n)⁻¹) / googleNoiseDist φ w (z j)) ^ 2) φ := by
  have heq : mleScore w z =
      fun t ↦ ∑ j : Fin N, (w (z j) - ((2 : ℝ) ^ n)⁻¹) / googleNoiseDist t w (z j) :=
    funext (mleScore_apply w z)
  rw [heq, ← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have hterm := (hasDerivAt_const φ (w (z j) - ((2 : ℝ) ^ n)⁻¹)).div
    (hasDerivAt_googleNoiseDist w (z j) φ) (hpos j).ne'
  convert hterm using 1
  ring

/-- Strict concavity of $\ell$ on $(0, 1)$: whenever at least one sampled weight differs from
$2^{-n}$, the MLE score is strictly decreasing on $(0, 1)$. -/
theorem mleScore_strictAntiOn {n N : ℕ} {w : (Fin n → Bool) → ℝ} (hw : ∀ x, 0 ≤ w x)
    {z : Fin N → (Fin n → Bool)} (hne : ∃ j : Fin N, w (z j) ≠ ((2 : ℝ) ^ n)⁻¹) :
    StrictAntiOn (mleScore w z) (Set.Ioo 0 1) := by
  let g : ℝ → ℝ := fun φ ↦
    -∑ j : Fin N, ((w (z j) - ((2 : ℝ) ^ n)⁻¹) / googleNoiseDist φ w (z j)) ^ 2
  have hderiv : ∀ φ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (mleScore w z) (g φ) φ :=
    fun φ hφ ↦ hasDerivAt_mleScore w z (fun j ↦ googleNoiseDist_pos_of_mem_Ioo hφ hw (z j))
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := g) (convex_Ioo 0 1) ?_ ?_ ?_
  · exact fun φ hφ ↦ (hderiv φ hφ).continuousAt.continuousWithinAt
  · intro φ hφ
    rw [isOpen_Ioo.interior_eq] at hφ
    exact (hderiv φ hφ).hasDerivWithinAt
  · intro φ hφ
    rw [isOpen_Ioo.interior_eq] at hφ
    dsimp only [g]
    rw [neg_lt_zero, Finset.sum_pos_iff_of_nonneg (fun j _ ↦ sq_nonneg _)]
    obtain ⟨j₀, hj₀⟩ := hne
    have hpos₀ : 0 < googleNoiseDist φ w (z j₀) := googleNoiseDist_pos_of_mem_Ioo hφ hw (z j₀)
    exact ⟨j₀, Finset.mem_univ j₀,
      sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hj₀) hpos₀.ne')⟩

/-- Uniqueness of the MLE root in $(0, 1)$ when the sampled weights are not all $2^{-n}$. -/
theorem mleScore_eq_zero_unique {n N : ℕ} {w : (Fin n → Bool) → ℝ} (hw : ∀ x, 0 ≤ w x)
    {z : Fin N → (Fin n → Bool)} (hne : ∃ j : Fin N, w (z j) ≠ ((2 : ℝ) ^ n)⁻¹)
    {φ₁ φ₂ : ℝ} (hφ₁ : φ₁ ∈ Set.Ioo 0 1) (hφ₂ : φ₂ ∈ Set.Ioo 0 1)
    (hz₁ : mleScore w z φ₁ = 0) (hz₂ : mleScore w z φ₂ = 0) : φ₁ = φ₂ := by
  have hanti := mleScore_strictAntiOn hw hne
  rcases lt_trichotomy φ₁ φ₂ with hlt | heq | hgt
  · exact absurd (hz₁.trans hz₂.symm) (hanti hφ₁ hφ₂ hlt).ne'
  · exact heq
  · exact absurd (hz₂.trans hz₁.symm) (hanti hφ₂ hφ₁ hgt).ne'

/-- Population zero-mean property of the MLE score: under the true Google noise model at
$\phi \in (0, 1)$, $\mathbb{E}_{X \sim \mathbf{N}_C}[(w(X) - 2^{-n}) / \mathbf{N}_C(X)] = 0$. -/
theorem integral_mleScore_term_categorical {n : ℕ} {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 1)
    (w : StdSimplex ℝ≥0 (Fin n → Bool)) :
    ∫ x, ((w.weights x : ℝ) - ((2 : ℝ) ^ n)⁻¹) /
        googleNoiseDist φ (fun y ↦ (w.weights y : ℝ)) x
        ∂categoricalMeasure (googleNoiseSimplex φ hφ.1.le hφ.2.le w) = 0 := by
  rw [integral_categoricalMeasure]
  have hcancel : ∀ x : Fin n → Bool,
      ((googleNoiseSimplex φ hφ.1.le hφ.2.le w).weights x : ℝ) •
        (((w.weights x : ℝ) - ((2 : ℝ) ^ n)⁻¹) /
          googleNoiseDist φ (fun y ↦ (w.weights y : ℝ)) x) =
        (w.weights x : ℝ) - ((2 : ℝ) ^ n)⁻¹ := fun x ↦ by
    have hpos : 0 < googleNoiseDist φ (fun y ↦ (w.weights y : ℝ)) x :=
      googleNoiseDist_pos_of_mem_Ioo hφ (fun y ↦ NNReal.coe_nonneg _) x
    rw [smul_eq_mul, googleNoiseSimplex_weights_coe]
    have hgn : φ * (w.weights x : ℝ) + (1 - φ) * ((2 : ℝ) ^ n)⁻¹ =
        googleNoiseDist φ (fun y ↦ (w.weights y : ℝ)) x := by
      rw [googleNoiseDist_apply]
    rw [hgn]
    exact mul_div_cancel₀ _ hpos.ne'
  simp_rw [hcancel, Finset.sum_sub_distrib, w.sum_coe_weights, Finset.sum_const,
    Finset.card_univ, card_boolCube_fin_est, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_inv_cancel₀ (two_pow_pos_real n).ne', sub_self]

end MaximumLikelihood

/-! ### Collision Estimators $T^2$, $T$, and $S^2$ -/

section CollisionEstimators

/-- Second-moment collision estimator
$T^2 = \frac{2^n (2^n + 1)}{(N^2 - N)(2^n - 1)} \left(\sum_x n_x^2 - N -
\frac{N^2 - N}{2^n}\right)$. -/
def estimatorTSq (n N : ℕ) (counts : (Fin n → Bool) → ℕ) : ℝ :=
  ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) / (((N : ℝ) ^ 2 - (N : ℝ)) * ((2 : ℝ) ^ n - 1)) *
    ((∑ x : Fin n → Bool, (counts x : ℝ) ^ 2) - (N : ℝ) - ((N : ℝ) ^ 2 - (N : ℝ)) / (2 : ℝ) ^ n)

lemma estimatorTSq_def (n N : ℕ) (counts : (Fin n → Bool) → ℕ) :
    estimatorTSq n N counts =
      ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) /
          (((N : ℝ) ^ 2 - (N : ℝ)) * ((2 : ℝ) ^ n - 1)) *
        ((∑ x : Fin n → Bool, (counts x : ℝ) ^ 2) - (N : ℝ) -
          ((N : ℝ) ^ 2 - (N : ℝ)) / (2 : ℝ) ^ n) := by rfl

@[simp, grind =]
lemma estimatorTSq_apply (n N : ℕ) (counts : (Fin n → Bool) → ℕ) :
    estimatorTSq n N counts =
      ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) /
          (((N : ℝ) ^ 2 - (N : ℝ)) * ((2 : ℝ) ^ n - 1)) *
        ((∑ x : Fin n → Bool, (counts x : ℝ) ^ 2) - (N : ℝ) -
          ((N : ℝ) ^ 2 - (N : ℝ)) / (2 : ℝ) ^ n) := by rfl

/-- Nonnegative square-root collision fidelity estimator $\max(0, \sqrt{T^2})$. -/
def estimatorT (n N : ℕ) (counts : (Fin n → Bool) → ℕ) : ℝ :=
  max 0 (Real.sqrt (estimatorTSq n N counts))

lemma estimatorT_def (n N : ℕ) (counts : (Fin n → Bool) → ℕ) :
    estimatorT n N counts = max 0 (Real.sqrt (estimatorTSq n N counts)) := by rfl

@[simp, grind =]
lemma estimatorT_apply (n N : ℕ) (counts : (Fin n → Bool) → ℕ) :
    estimatorT n N counts = max 0 (Real.sqrt (estimatorTSq n N counts)) := by rfl

/-- Circuit-normalized collision estimator
$S^2 = \frac{\sum_x n_x^2 - N - (N^2 - N)/2^n}{(N^2 - N)(w^{(2)} - 2^{-n})}$. -/
def estimatorSSq {n : ℕ} (w : (Fin n → Bool) → ℝ) (N : ℕ)
    (counts : (Fin n → Bool) → ℕ) : ℝ :=
  ((∑ x : Fin n → Bool, (counts x : ℝ) ^ 2) - (N : ℝ) - ((N : ℝ) ^ 2 - (N : ℝ)) / (2 : ℝ) ^ n) /
    (((N : ℝ) ^ 2 - (N : ℝ)) * (probPowerSum w 2 - ((2 : ℝ) ^ n)⁻¹))

lemma estimatorSSq_def {n : ℕ} (w : (Fin n → Bool) → ℝ) (N : ℕ)
    (counts : (Fin n → Bool) → ℕ) :
    estimatorSSq w N counts =
      ((∑ x : Fin n → Bool, (counts x : ℝ) ^ 2) - (N : ℝ) -
          ((N : ℝ) ^ 2 - (N : ℝ)) / (2 : ℝ) ^ n) /
        (((N : ℝ) ^ 2 - (N : ℝ)) * (probPowerSum w 2 - ((2 : ℝ) ^ n)⁻¹)) := by rfl

@[simp, grind =]
lemma estimatorSSq_apply {n : ℕ} (w : (Fin n → Bool) → ℝ) (N : ℕ)
    (counts : (Fin n → Bool) → ℕ) :
    estimatorSSq w N counts =
      ((∑ x : Fin n → Bool, (counts x : ℝ) ^ 2) - (N : ℝ) -
          ((N : ℝ) ^ 2 - (N : ℝ)) / (2 : ℝ) ^ n) /
        (((N : ℝ) ^ 2 - (N : ℝ)) * (probPowerSum w 2 - ((2 : ℝ) ^ n)⁻¹)) := by rfl

private lemma n_sq_sub_n_pos {N : ℕ} (hN : 2 ≤ N) : (0 : ℝ) < (N : ℝ) ^ 2 - (N : ℝ) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  nlinarith

/-- Proportionality relating $T^2$ and $S^2$: for $n \ge 1$ and non-uniform $w$,
$T^2 = \frac{2^n + 1}{2^n - 1} (2^n w^{(2)} - 1) S^2$. -/
theorem estimatorTSq_eq_mul_estimatorSSq {n N : ℕ} (hn : 1 ≤ n)
    {w : (Fin n → Bool) → ℝ} (hw1 : ∑ x : Fin n → Bool, w x = 1)
    (hw : ∃ x : Fin n → Bool, w x ≠ ((2 : ℝ) ^ n)⁻¹) (counts : (Fin n → Bool) → ℕ) :
    estimatorTSq n N counts =
      (((2 : ℝ) ^ n + 1) / ((2 : ℝ) ^ n - 1)) * ((2 : ℝ) ^ n * probPowerSum w 2 - 1) *
        estimatorSSq w N counts := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := two_pow_pos_real n
  have h2sub : (2 : ℝ) ^ n - 1 ≠ 0 := (two_pow_sub_one_pos hn).ne'
  have hgap : probPowerSum w 2 - ((2 : ℝ) ^ n)⁻¹ ≠ 0 :=
    (sub_pos.mpr ((probPowerSum_two_gt_inv_iff hw1).mpr hw)).ne'
  by_cases hN : (N : ℝ) ^ 2 - (N : ℝ) = 0
  · simp [estimatorTSq_apply, estimatorSSq_apply, hN]
  · rw [estimatorTSq_apply, estimatorSSq_apply]
    have hmul : (2 : ℝ) ^ n * probPowerSum w 2 - 1 =
        (2 : ℝ) ^ n * (probPowerSum w 2 - ((2 : ℝ) ^ n)⁻¹) := by
      field_simp [h2pos.ne']
    rw [hmul]
    set S : ℝ := (∑ x : Fin n → Bool, (counts x : ℝ) ^ 2) - (N : ℝ) -
      ((N : ℝ) ^ 2 - (N : ℝ)) / (2 : ℝ) ^ n
    set D : ℝ := (N : ℝ) ^ 2 - (N : ℝ)
    set G : ℝ := probPowerSum w 2 - ((2 : ℝ) ^ n)⁻¹
    field_simp [h2pos.ne', h2sub, hgap, hN]

/-- Exact second moment of multinomial counts: for any probability vector $p$,
$\mathbb{E}[\sum_x n_x^2] = N + (N^2 - N) p^{(2)}$. -/
theorem integral_sum_sq_multinomialMeasure {n : ℕ} (N : ℕ)
    (p : StdSimplex ℝ≥0 (Fin n → Bool)) :
    ∫ counts, (∑ x : Fin n → Bool, (counts x : ℝ) ^ 2) ∂multinomialMeasure N p =
      (N : ℝ) + ((N : ℝ) ^ 2 - (N : ℝ)) * probPowerSum (fun x ↦ (p.weights x : ℝ)) 2 := by
  let μ := multinomialMeasure N p
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_multinomialMeasure N p
  have hsum : ∫ counts, (∑ x : Fin n → Bool, (counts x : ℝ) ^ 2) ∂μ =
      ∑ x : Fin n → Bool, ∫ counts, (counts x : ℝ) ^ 2 ∂μ :=
    integral_finsetSum Finset.univ fun x _ ↦ integrable_multinomialMeasure _ N p
  have hterm : ∀ x : Fin n → Bool,
      ∫ counts, (counts x : ℝ) ^ 2 ∂μ =
        (N : ℝ) * (p.weights x : ℝ) * (1 - (p.weights x : ℝ)) +
          ((N : ℝ) * (p.weights x : ℝ)) ^ 2 := fun x ↦ by
    have hmeas : AEStronglyMeasurable (fun counts : (Fin n → Bool) → ℕ ↦ (counts x : ℝ)) μ :=
      (measurable_from_top.comp (measurable_pi_apply x)).aestronglyMeasurable
    have hmem : MemLp (fun counts : (Fin n → Bool) → ℕ ↦ (counts x : ℝ)) 2 μ :=
      (memLp_two_iff_integrable_sq_norm hmeas).mpr (integrable_multinomialMeasure _ N p)
    have hvar := variance_eq_sub hmem
    have hcov := covariance_cast_apply_multinomialMeasure N p x x
    rw [covariance_self hmem.aemeasurable] at hcov
    simp only [↓reduceIte] at hcov
    have hex : ∫ counts, (counts x : ℝ) ∂μ = (N : ℝ) * (p.weights x : ℝ) :=
      integral_cast_apply_multinomialMeasure N p x
    have hpi : (fun counts : (Fin n → Bool) → ℕ ↦ (counts x : ℝ)) ^ 2 =
        fun counts ↦ (counts x : ℝ) ^ 2 := rfl
    rw [hvar, hpi] at hcov
    rw [hex] at hcov
    linarith
  rw [hsum]
  simp_rw [hterm]
  have hp1 : ∑ x : Fin n → Bool, (p.weights x : ℝ) = 1 := p.sum_coe_weights
  have hp2 : ∑ x : Fin n → Bool, (p.weights x : ℝ) ^ 2 =
      probPowerSum (fun x ↦ (p.weights x : ℝ)) 2 := (probPowerSum_apply _ 2).symm
  calc
    _ = ∑ x : Fin n → Bool,
          ((N : ℝ) * (p.weights x : ℝ) +
            ((N : ℝ) ^ 2 - (N : ℝ)) * (p.weights x : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl fun x _ ↦ by ring
    _ = (N : ℝ) * (∑ x : Fin n → Bool, (p.weights x : ℝ)) +
          ((N : ℝ) ^ 2 - (N : ℝ)) * (∑ x : Fin n → Bool, (p.weights x : ℝ) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = _ := by rw [hp1, hp2, mul_one]

/-- Exact single-circuit unbiasedness of $S^2$: for $N \ge 2$ and non-uniform $w$,
$\mathbb{E}[S^2] = \phi^2$. -/
theorem integral_estimatorSSq_googleNoise {n N : ℕ} (hN : 2 ≤ N) {φ : ℝ} (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ 1) (w : StdSimplex ℝ≥0 (Fin n → Bool))
    (hw : ∃ x : Fin n → Bool, (w.weights x : ℝ) ≠ ((2 : ℝ) ^ n)⁻¹) :
    ∫ counts, estimatorSSq (fun x ↦ (w.weights x : ℝ)) N counts
        ∂multinomialMeasure N (googleNoiseSimplex φ hφ0 hφ1 w) = φ ^ 2 := by
  let μ := multinomialMeasure N (googleNoiseSimplex φ hφ0 hφ1 w)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_multinomialMeasure N _
  have hNpos : 0 < (N : ℝ) ^ 2 - (N : ℝ) := n_sq_sub_n_pos hN
  have hgap : 0 < probPowerSum (fun x ↦ (w.weights x : ℝ)) 2 - ((2 : ℝ) ^ n)⁻¹ :=
    sub_pos.mpr ((probPowerSum_two_gt_inv_iff w.sum_coe_weights).mpr hw)
  have hden : ((N : ℝ) ^ 2 - (N : ℝ)) *
      (probPowerSum (fun x ↦ (w.weights x : ℝ)) 2 - ((2 : ℝ) ^ n)⁻¹) ≠ 0 :=
    (mul_pos hNpos hgap).ne'
  simp_rw [estimatorSSq_apply]
  rw [integral_div,
    integral_sub (integrable_multinomialMeasure _ N _) (integrable_const _),
    integral_sub (integrable_multinomialMeasure _ N _) (integrable_const _),
    integral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul,
    one_mul, one_mul, integral_sum_sq_multinomialMeasure]
  have hgn_p : probPowerSum (fun x ↦ ((googleNoiseSimplex φ hφ0 hφ1 w).weights x : ℝ)) 2 -
      ((2 : ℝ) ^ n)⁻¹ =
      φ ^ 2 * (probPowerSum (fun x ↦ (w.weights x : ℝ)) 2 - ((2 : ℝ) ^ n)⁻¹) := by
    have hfun : (fun x ↦ ((googleNoiseSimplex φ hφ0 hφ1 w).weights x : ℝ)) =
        googleNoiseDist φ (fun x ↦ (w.weights x : ℝ)) := by
      ext x; rw [googleNoiseSimplex_weights_coe, googleNoiseDist_apply]
    rw [hfun, probPowerSum_googleNoiseDist_sub_inv φ w.sum_coe_weights]
  have h2 : (2 : ℝ) ^ n ≠ 0 := (two_pow_pos_real n).ne'
  have hnum : (N : ℝ) + ((N : ℝ) ^ 2 - (N : ℝ)) *
        probPowerSum (fun x ↦ ((googleNoiseSimplex φ hφ0 hφ1 w).weights x : ℝ)) 2 -
      (N : ℝ) - ((N : ℝ) ^ 2 - (N : ℝ)) / (2 : ℝ) ^ n =
      ((N : ℝ) ^ 2 - (N : ℝ)) *
        (probPowerSum (fun x ↦ ((googleNoiseSimplex φ hφ0 hφ1 w).weights x : ℝ)) 2 -
          ((2 : ℝ) ^ n)⁻¹) := by
    field_simp [h2]
    ring
  rw [hnum, hgn_p, mul_left_comm, mul_div_cancel_right₀ (φ ^ 2) hden]

/-- Single-circuit expectation of $T^2$: for $n \ge 1$ and $N \ge 2$,
$\mathbb{E}[T^2] = \phi^2 \frac{2^n + 1}{2^n - 1} (2^n w^{(2)} - 1)$. -/
theorem integral_estimatorTSq_googleNoise {n N : ℕ} (hn : 1 ≤ n) (hN : 2 ≤ N)
    {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (w : StdSimplex ℝ≥0 (Fin n → Bool)) :
    ∫ counts, estimatorTSq n N counts
        ∂multinomialMeasure N (googleNoiseSimplex φ hφ0 hφ1 w) =
      φ ^ 2 * (((2 : ℝ) ^ n + 1) / ((2 : ℝ) ^ n - 1)) *
        ((2 : ℝ) ^ n * probPowerSum (fun x ↦ (w.weights x : ℝ)) 2 - 1) := by
  let μ := multinomialMeasure N (googleNoiseSimplex φ hφ0 hφ1 w)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_multinomialMeasure N _
  have hNpos : 0 < (N : ℝ) ^ 2 - (N : ℝ) := n_sq_sub_n_pos hN
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := two_pow_pos_real n
  have h2sub : (2 : ℝ) ^ n - 1 ≠ 0 := (two_pow_sub_one_pos hn).ne'
  simp_rw [estimatorTSq_apply]
  rw [integral_const_mul,
    integral_sub (integrable_multinomialMeasure _ N _) (integrable_const _),
    integral_sub (integrable_multinomialMeasure _ N _) (integrable_const _),
    integral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul,
    one_mul, one_mul, integral_sum_sq_multinomialMeasure]
  have hgn_p : probPowerSum (fun x ↦ ((googleNoiseSimplex φ hφ0 hφ1 w).weights x : ℝ)) 2 -
      ((2 : ℝ) ^ n)⁻¹ =
      φ ^ 2 * (probPowerSum (fun x ↦ (w.weights x : ℝ)) 2 - ((2 : ℝ) ^ n)⁻¹) := by
    have hfun : (fun x ↦ ((googleNoiseSimplex φ hφ0 hφ1 w).weights x : ℝ)) =
        googleNoiseDist φ (fun x ↦ (w.weights x : ℝ)) := by
      ext x; rw [googleNoiseSimplex_weights_coe, googleNoiseDist_apply]
    rw [hfun, probPowerSum_googleNoiseDist_sub_inv φ w.sum_coe_weights]
  have hnum : (N : ℝ) + ((N : ℝ) ^ 2 - (N : ℝ)) *
        probPowerSum (fun x ↦ ((googleNoiseSimplex φ hφ0 hφ1 w).weights x : ℝ)) 2 -
      (N : ℝ) - ((N : ℝ) ^ 2 - (N : ℝ)) / (2 : ℝ) ^ n =
      ((N : ℝ) ^ 2 - (N : ℝ)) *
        (probPowerSum (fun x ↦ ((googleNoiseSimplex φ hφ0 hφ1 w).weights x : ℝ)) 2 -
          ((2 : ℝ) ^ n)⁻¹) := by
    field_simp [h2pos.ne']
    ring
  rw [hnum, hgn_p]
  have hmul : (2 : ℝ) ^ n * probPowerSum (fun x ↦ (w.weights x : ℝ)) 2 - 1 =
      (2 : ℝ) ^ n * (probPowerSum (fun x ↦ (w.weights x : ℝ)) 2 - ((2 : ℝ) ^ n)⁻¹) := by
    field_simp [h2pos.ne']
  rw [hmul]
  set D : ℝ := (N : ℝ) ^ 2 - (N : ℝ)
  set G : ℝ := probPowerSum (fun x ↦ (w.weights x : ℝ)) 2 - ((2 : ℝ) ^ n)⁻¹
  field_simp [hNpos.ne', h2pos.ne', h2sub]

end CollisionEstimators

/-! ### Porter–Thomas Distribution, Fourier Moments, and Random-Circuit Expectations -/

section PorterThomas

/-- The Porter–Thomas distribution on $\Omega_n$, modeled as the symmetric unit-concentration
Dirichlet law $\mathrm{Dir}(1, \dots, 1)$ on `EuclideanSpace ℝ (Fin n → Bool)`. -/
def porterThomasMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n → Bool)) :=
  dirichletMeasure (fun _ ↦ 1)

lemma porterThomasMeasure_def (n : ℕ) :
    porterThomasMeasure n = dirichletMeasure (fun _ ↦ 1) := by rfl

@[simp, grind =]
lemma porterThomasMeasure_apply (n : ℕ) :
    porterThomasMeasure n = dirichletMeasure (fun _ ↦ 1) := by rfl

/-- Representation of the Porter–Thomas distribution as the coordinate-normalized pushforward of
$2^n$ i.i.d. unit-rate exponential random variables ($\mathrm{Gamma}(1, 1)$). -/
theorem porterThomasMeasure_eq_map_gamma (n : ℕ) :
    porterThomasMeasure n =
      (Measure.pi fun _ : Fin n → Bool ↦ gammaMeasure 1 1).map dirichletNormalize := by
  rw [porterThomasMeasure_apply]
  exact dirichletMeasure_of_pos fun _ ↦ one_pos

private lemma porterThomas_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (porterThomasMeasure n) := by
  rw [porterThomasMeasure_apply]
  exact isProbabilityMeasure_dirichletMeasure fun _ ↦ one_pos

/-- Mean Porter–Thomas probability at any bitstring $x \in \Omega_n$: $\mathbb{E}[w(x)] = 2^{-n}$.
-/
theorem integral_eval_porterThomasMeasure (n : ℕ) (x : Fin n → Bool) :
    ∫ w, w x ∂porterThomasMeasure n = ((2 : ℝ) ^ n)⁻¹ := by
  rw [porterThomasMeasure_apply, integral_eval_dirichletMeasure (fun _ ↦ one_pos) x,
    Finset.sum_const, Finset.card_univ, card_boolCube_fin_est, nsmul_eq_mul, mul_one,
    Nat.cast_pow, Nat.cast_ofNat, one_div]

/-- Porter–Thomas expected second power sum: $\mathbb{E}[w^{(2)}] = \frac{2}{2^n + 1}$. -/
theorem integral_probPowerSum_two_porterThomasMeasure (n : ℕ) :
    ∫ w, probPowerSum (fun x ↦ w x) 2 ∂porterThomasMeasure n = 2 / ((2 : ℝ) ^ n + 1) := by
  have hnorm : (fun w : EuclideanSpace ℝ (Fin n → Bool) ↦ probPowerSum (fun x ↦ w x) 2) =
      fun w ↦ ‖w‖ ^ 2 := by
    ext w
    rw [probPowerSum_apply, EuclideanSpace.real_norm_sq_eq]
  rw [hnorm, porterThomasMeasure_apply]
  have hc : (0 : ℝ) < (2 : ℝ) ^ n := two_pow_pos_real n
  have ha : (fun _ : Fin n → Bool ↦ (1 : ℝ)) =
      fun x ↦ (2 : ℝ) ^ n * ((uniformCubeSimplex n).weights x : ℝ) := by
    ext x
    rw [uniformCubeSimplex_weights_coe, mul_inv_cancel₀ hc.ne']
  have hp : ∀ x : Fin n → Bool, 0 < (uniformCubeSimplex n).weights x := fun x ↦ by
    rw [← NNReal.coe_pos, uniformCubeSimplex_weights_coe]
    positivity
  have hnorm_int := integral_norm_sq_dirichletMeasure_smul (uniformCubeSimplex n) hp hc
  rw [← ha] at hnorm_int
  have hsum_unif : ∑ x : Fin n → Bool, ((uniformCubeSimplex n).weights x : ℝ) ^ 2 =
      ((2 : ℝ) ^ n)⁻¹ := by
    simp_rw [uniformCubeSimplex_weights_coe]
    rw [Finset.sum_const, Finset.card_univ, card_boolCube_fin_est, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, sq, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [hnorm_int, hsum_unif, mul_inv_cancel₀ hc.ne']
  ring

private lemma integral_mul_eval_porterThomasMeasure (n : ℕ) (x y : Fin n → Bool) :
    ∫ w, w x * w y ∂porterThomasMeasure n =
      if x = y then 2 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1))
      else 1 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) := by
  classical
  have ha1 : ∀ _ : Fin n → Bool, (0 : ℝ) < 1 := fun _ ↦ one_pos
  have hsum : ∑ _ : Fin n → Bool, (1 : ℝ) = (2 : ℝ) ^ n := by
    rw [Finset.sum_const, Finset.card_univ, card_boolCube_fin_est, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ) ^ n ≠ 0 := (two_pow_pos_real n).ne'
  rw [porterThomasMeasure_apply, integral_mul_eval_dirichletMeasure ha1 x y]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, covariance_self (memLp_eval_dirichletMeasure x 2).aemeasurable,
      variance_eval_dirichletMeasure ha1 x, hsum]
    field_simp [h2]
    ring
  · simp only [hxy, ↓reduceIte, covariance_eval_dirichletMeasure_of_ne ha1 hxy, hsum]
    field_simp [h2]
    ring

private lemma fourierCoeff_porterThomas_expansion {n : ℕ} (S : Finset (Fin n))
    (w : EuclideanSpace ℝ (Fin n → Bool)) :
    fourierCoeff (fun x ↦ w x) S =
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, walshChar S x * w x := by
  rw [fourierCoeff_def, cubeInner_def, cubeExpect_def, Fintype.card_fin, univ_boolCube_eq_est,
    div_eq_inv_mul, Finset.mul_sum]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

private lemma fourierCoeff_sq_porterThomas_expansion {n : ℕ} (S : Finset (Fin n))
    (w : EuclideanSpace ℝ (Fin n → Bool)) :
    fourierCoeff (fun x ↦ w x) S ^ 2 =
      ((2 : ℝ) ^ n)⁻¹ ^ 2 *
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          (walshChar S x * walshChar S y) * (w x * w y) := by
  rw [fourierCoeff_porterThomas_expansion, mul_pow]
  congr 1
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

private lemma integrable_fourierCoeff_sq_porterThomas {n : ℕ} (S : Finset (Fin n)) :
    Integrable (fun w : EuclideanSpace ℝ (Fin n → Bool) ↦ fourierCoeff (fun x ↦ w x) S ^ 2)
      (porterThomasMeasure n) := by
  simp_rw [fourierCoeff_sq_porterThomas_expansion]
  rw [porterThomasMeasure_apply]
  refine Integrable.const_mul ?_ _
  refine integrable_finsetSum Finset.univ fun x _ ↦ ?_
  refine integrable_finsetSum Finset.univ fun y _ ↦ ?_
  have _ : IsProbabilityMeasure (dirichletMeasure (fun _ : Fin n → Bool ↦ (1 : ℝ))) :=
    isProbabilityMeasure_dirichletMeasure fun _ ↦ one_pos
  exact ((memLp_eval_dirichletMeasure x 2).integrable_mul
    (memLp_eval_dirichletMeasure y 2)).const_mul _

/-- Mean zero of nonempty Walsh–Fourier coefficients under the Porter–Thomas distribution. -/
theorem integral_fourierCoeff_porterThomasMeasure_of_nonempty {n : ℕ} {S : Finset (Fin n)}
    (hS : S.Nonempty) :
    ∫ w, fourierCoeff (fun x ↦ w x) S ∂porterThomasMeasure n = 0 := by
  have _ : IsProbabilityMeasure (porterThomasMeasure n) := porterThomas_isProbabilityMeasure n
  simp_rw [fourierCoeff_porterThomas_expansion]
  rw [integral_const_mul, integral_finsetSum Finset.univ]
  · simp_rw [integral_const_mul, integral_eval_porterThomasMeasure]
    have hce := cubeExpect_walshChar S
    rw [ite_eq_left hS, cubeExpect_def, Fintype.card_fin,
      univ_boolCube_eq_est, div_eq_zero_iff] at hce
    have hsum0 : ∑ x : Fin n → Bool, walshChar S x = 0 :=
      hce.resolve_right (two_pow_pos_real n).ne'
    have hsum_w : ∑ x : Fin n → Bool, walshChar S x * ((2 : ℝ) ^ n)⁻¹ = 0 := by
      rw [← Finset.sum_mul, hsum0, zero_mul]
    rw [hsum_w, mul_zero]
  · intro x _
    rw [porterThomasMeasure_apply]
    have _ : IsProbabilityMeasure (dirichletMeasure (fun _ : Fin n → Bool ↦ (1 : ℝ))) :=
      isProbabilityMeasure_dirichletMeasure fun _ ↦ one_pos
    exact ((memLp_eval_dirichletMeasure x 1).integrable le_rfl).const_mul _

/-- Exact Porter–Thomas second moment of each nonempty Walsh–Fourier coefficient:
$\mathbb{E}[\widehat{w}(S)^2] = \frac{1}{2^{2n} (2^n + 1)}$ for $S \ne \emptyset$. -/
theorem integral_fourierCoeff_sq_porterThomasMeasure_of_nonempty {n : ℕ}
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    ∫ w, fourierCoeff (fun x ↦ w x) S ^ 2 ∂porterThomasMeasure n =
      1 / ((2 : ℝ) ^ (2 * n) * ((2 : ℝ) ^ n + 1)) := by
  classical
  have _ : IsProbabilityMeasure (porterThomasMeasure n) := porterThomas_isProbabilityMeasure n
  have _ : IsProbabilityMeasure (dirichletMeasure (fun _ : Fin n → Bool ↦ (1 : ℝ))) :=
    isProbabilityMeasure_dirichletMeasure fun _ ↦ one_pos
  have h2 : (2 : ℝ) ^ n ≠ 0 := (two_pow_pos_real n).ne'
  simp_rw [fourierCoeff_sq_porterThomas_expansion]
  rw [integral_const_mul, integral_finsetSum Finset.univ]
  · have hinner : ∀ x : Fin n → Bool,
        ∫ w, (∑ y : Fin n → Bool, (walshChar S x * walshChar S y) * (w x * w y))
            ∂porterThomasMeasure n =
          ∑ y : Fin n → Bool,
            (walshChar S x * walshChar S y) * ∫ w, w x * w y ∂porterThomasMeasure n := by
      intro x
      rw [integral_finsetSum Finset.univ]
      · refine Finset.sum_congr rfl fun y _ ↦ integral_const_mul _ _
      · intro y _
        rw [porterThomasMeasure_apply]
        exact ((memLp_eval_dirichletMeasure x 2).integrable_mul
          (memLp_eval_dirichletMeasure y 2)).const_mul _
    simp_rw [hinner, integral_mul_eval_porterThomasMeasure]
    have hsplit : ∀ x y : Fin n → Bool,
        (walshChar S x * walshChar S y) *
          (if x = y then 2 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1))
            else 1 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1))) =
          (walshChar S x * walshChar S y) * (1 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1))) +
            (if x = y then 1 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) else 0) := by
      intro x y
      split_ifs with hxy
      · subst hxy
        rw [walshChar_mul_self]
        ring
      · ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hce := cubeExpect_walshChar S
    rw [ite_eq_left hS, cubeExpect_def, Fintype.card_fin,
      univ_boolCube_eq_est, div_eq_zero_iff] at hce
    have hsum0 : ∑ x : Fin n → Bool, walshChar S x = 0 := hce.resolve_right h2
    have hsum_xy : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        (walshChar S x * walshChar S y) * (1 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1))) = 0 := by
      have hterm0 : ∀ x : Fin n → Bool, ∑ y : Fin n → Bool,
          (walshChar S x * walshChar S y) * (1 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1))) =
          walshChar S x * (1 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1))) *
            (∑ y : Fin n → Bool, walshChar S y) := fun x ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ by ring
      simp_rw [hterm0, hsum0, mul_zero, Finset.sum_const_zero]
    have hsum_diag : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        (if x = y then 1 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) else (0 : ℝ)) =
        1 / ((2 : ℝ) ^ n + 1) := by
      have hrow : ∀ x : Fin n → Bool,
          (∑ y : Fin n → Bool,
            if x = y then 1 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) else (0 : ℝ)) =
            1 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) := fun x ↦ by
        rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [hyx.symm])
          (fun hx ↦ absurd (Finset.mem_univ x) hx)]
        simp
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, card_boolCube_fin_est, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      field_simp [h2]
    rw [hsum_xy, zero_add, hsum_diag, two_mul, pow_add]
    field_simp [h2]
  · intro x _
    rw [porterThomasMeasure_apply]
    refine integrable_finsetSum Finset.univ fun y _ ↦ ?_
    exact ((memLp_eval_dirichletMeasure x 2).integrable_mul
      (memLp_eval_dirichletMeasure y 2)).const_mul _

/-- Porter–Thomas expected degree-$k$ Fourier weight: for $k \ge 1$,
$\mathbb{E}[W^k[w]] = \frac{\binom{n}{k}}{2^{2n} (2^n + 1)}$. -/
theorem integral_fourierWeight_porterThomasMeasure {n k : ℕ} (hk : 1 ≤ k) :
    ∫ w, fourierWeight k (fun x ↦ w x) ∂porterThomasMeasure n =
      (Nat.choose n k : ℝ) / ((2 : ℝ) ^ (2 * n) * ((2 : ℝ) ^ n + 1)) := by
  have _ : IsProbabilityMeasure (porterThomasMeasure n) := porterThomas_isProbabilityMeasure n
  simp_rw [fourierWeight_def]
  rw [integral_finsetSum]
  · have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∫ w, fourierCoeff (fun x ↦ w x) S ^ 2 ∂porterThomasMeasure n =
          1 / ((2 : ℝ) ^ (2 * n) * ((2 : ℝ) ^ n + 1)) := fun S hS ↦ by
      have hne : S.Nonempty := Finset.card_pos.mp ((Finset.mem_powersetCard.mp hS).2 ▸ hk)
      exact integral_fourierCoeff_sq_porterThomasMeasure_of_nonempty hne
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · intro S _
    exact integrable_fourierCoeff_sq_porterThomas S

/-- Polynomial Porter–Thomas expectation of the single-circuit expected $T^2$: for $n \ge 1$,
$\mathbb{E}_{w \sim \mathrm{PT}}\!\left[\phi^2 \frac{2^n + 1}{2^n - 1}
(2^n w^{(2)} - 1)\right] = \phi^2$. -/
theorem porterThomas_expect_estimatorTSq {n : ℕ} (hn : 1 ≤ n) (φ : ℝ) :
    ∫ w, φ ^ 2 * (((2 : ℝ) ^ n + 1) / ((2 : ℝ) ^ n - 1)) *
        ((2 : ℝ) ^ n * probPowerSum (fun x ↦ w x) 2 - 1) ∂porterThomasMeasure n = φ ^ 2 := by
  have _ : IsProbabilityMeasure (porterThomasMeasure n) := porterThomas_isProbabilityMeasure n
  have hint : Integrable (fun w : EuclideanSpace ℝ (Fin n → Bool) ↦
      probPowerSum (fun x ↦ w x) 2) (porterThomasMeasure n) := by
    have hnorm : (fun w : EuclideanSpace ℝ (Fin n → Bool) ↦ probPowerSum (fun x ↦ w x) 2) =
        fun w ↦ ‖w‖ ^ 2 := by
      ext w
      rw [probPowerSum_apply, EuclideanSpace.real_norm_sq_eq]
    rw [hnorm, porterThomasMeasure_apply]
    exact (memLp_id_dirichletMeasure 2).norm.integrable_sq
  have h2sub : (2 : ℝ) ^ n - 1 ≠ 0 := (two_pow_sub_one_pos hn).ne'
  rw [integral_const_mul, integral_sub (hint.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_probPowerSum_two_porterThomasMeasure]
  field_simp [h2sub]
  ring

/-- Polynomial Porter–Thomas expectation of the single-circuit expected $U$:
$\mathbb{E}_{w \sim \mathrm{PT}}[\phi (2^n w^{(2)} - 1)] = \frac{2^n - 1}{2^n + 1} \phi$. -/
theorem porterThomas_expect_estimatorU (n : ℕ) (φ : ℝ) :
    ∫ w, φ * ((2 : ℝ) ^ n * probPowerSum (fun x ↦ w x) 2 - 1) ∂porterThomasMeasure n =
      (((2 : ℝ) ^ n - 1) / ((2 : ℝ) ^ n + 1)) * φ := by
  have _ : IsProbabilityMeasure (porterThomasMeasure n) := porterThomas_isProbabilityMeasure n
  have hint : Integrable (fun w : EuclideanSpace ℝ (Fin n → Bool) ↦
      probPowerSum (fun x ↦ w x) 2) (porterThomasMeasure n) := by
    have hnorm : (fun w : EuclideanSpace ℝ (Fin n → Bool) ↦ probPowerSum (fun x ↦ w x) 2) =
        fun w ↦ ‖w‖ ^ 2 := by
      ext w
      rw [probPowerSum_apply, EuclideanSpace.real_norm_sq_eq]
    rw [hnorm, porterThomasMeasure_apply]
    exact (memLp_id_dirichletMeasure 2).norm.integrable_sq
  have h2add : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
  rw [integral_const_mul, integral_sub (hint.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_probPowerSum_two_porterThomasMeasure]
  field_simp [h2add]
  ring

/-- Coercion from a point of `EuclideanSpace ℝ (Fin n → Bool)` to a `StdSimplex ℝ≥0 (Fin n → Bool)`
when its entries are nonnegative and sum to $1$, defaulting to `uniformCubeSimplex n` outside
the full-measure simplex event. -/
def ptCircuitSimplex (n : ℕ) (w : EuclideanSpace ℝ (Fin n → Bool)) :
    StdSimplex ℝ≥0 (Fin n → Bool) :=
  by
    classical
    exact if hw : (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1 then
      mkSimplexOfReal (fun x ↦ w x) hw.1 hw.2
    else
      uniformCubeSimplex n

lemma ptCircuitSimplex_def (n : ℕ) (w : EuclideanSpace ℝ (Fin n → Bool)) :
    ptCircuitSimplex n w =
      by
        classical
        exact if hw : (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1 then
          mkSimplexOfReal (fun x ↦ w x) hw.1 hw.2
        else
          uniformCubeSimplex n := by rfl

@[simp, grind =]
lemma ptCircuitSimplex_apply (n : ℕ) (w : EuclideanSpace ℝ (Fin n → Bool)) :
    ptCircuitSimplex n w =
      by
        classical
        exact if hw : (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1 then
          mkSimplexOfReal (fun x ↦ w x) hw.1 hw.2
        else
          uniformCubeSimplex n := by rfl

private lemma ae_ptCircuitSimplex_weights_eq (n : ℕ) :
    ∀ᵐ w ∂porterThomasMeasure n,
      (fun x : Fin n → Bool ↦ ((ptCircuitSimplex n w).weights x : ℝ)) = fun x ↦ w x := by
  rw [porterThomasMeasure_apply]
  filter_upwards [ae_pos_dirichletMeasure (a := fun _ : Fin n → Bool ↦ (1 : ℝ)),
    ae_sum_eq_one_dirichletMeasure (a := fun _ : Fin n → Bool ↦ (1 : ℝ))] with w hpos hsum
  have hw : (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1 := ⟨fun x ↦ (hpos x).le, hsum⟩
  ext x
  rw [ptCircuitSimplex_apply, dite_eq_left hw, mkSimplexOfReal_weights_coe]

/-- Iterated random-circuit expectation of $T^2$: for $n \ge 1$, $N \ge 2$, and $\phi \in [0, 1]$,
$\mathbb{E}_{w \sim \mathrm{PT}}\bigl[\mathbb{E}_{n \sim \mathrm{Mult}(N, \mathbf{N}_w)}
[T^2(n)]\bigr] = \phi^2$. -/
theorem integral_porterThomas_integral_estimatorTSq {n N : ℕ} (hn : 1 ≤ n) (hN : 2 ≤ N)
    {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    ∫ w, (∫ counts, estimatorTSq n N counts
        ∂multinomialMeasure N (googleNoiseSimplex φ hφ0 hφ1 (ptCircuitSimplex n w)))
        ∂porterThomasMeasure n = φ ^ 2 := by
  have hcongr :
      (fun w : EuclideanSpace ℝ (Fin n → Bool) ↦
        ∫ counts, estimatorTSq n N counts
          ∂multinomialMeasure N (googleNoiseSimplex φ hφ0 hφ1 (ptCircuitSimplex n w)))
        =ᵐ[porterThomasMeasure n]
      (fun w : EuclideanSpace ℝ (Fin n → Bool) ↦
        φ ^ 2 * (((2 : ℝ) ^ n + 1) / ((2 : ℝ) ^ n - 1)) *
          ((2 : ℝ) ^ n * probPowerSum (fun x ↦ w x) 2 - 1)) := by
    filter_upwards [ae_ptCircuitSimplex_weights_eq n] with w hw
    rw [integral_estimatorTSq_googleNoise hn hN hφ0 hφ1 (ptCircuitSimplex n w), hw]
  rw [integral_congr_ae hcongr]
  exact porterThomas_expect_estimatorTSq hn φ

/-- Iterated random-circuit expectation of $U$: for $N \ne 0$ and $\phi \in [0, 1]$,
$\mathbb{E}_{w \sim \mathrm{PT}}\bigl[\mathbb{E}_{n \sim \mathrm{Mult}(N, \mathbf{N}_w)}
[U(w, n)]\bigr] = \frac{2^n - 1}{2^n + 1} \phi$. -/
theorem integral_porterThomas_integral_estimatorU {n N : ℕ} (hN : N ≠ 0)
    {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    ∫ w, (∫ counts, estimatorU (fun x ↦ ((ptCircuitSimplex n w).weights x : ℝ)) N counts
        ∂multinomialMeasure N (googleNoiseSimplex φ hφ0 hφ1 (ptCircuitSimplex n w)))
        ∂porterThomasMeasure n =
      (((2 : ℝ) ^ n - 1) / ((2 : ℝ) ^ n + 1)) * φ := by
  have hcongr :
      (fun w : EuclideanSpace ℝ (Fin n → Bool) ↦
        ∫ counts, estimatorU (fun x ↦ ((ptCircuitSimplex n w).weights x : ℝ)) N counts
          ∂multinomialMeasure N (googleNoiseSimplex φ hφ0 hφ1 (ptCircuitSimplex n w)))
        =ᵐ[porterThomasMeasure n]
      (fun w : EuclideanSpace ℝ (Fin n → Bool) ↦
        φ * ((2 : ℝ) ^ n * probPowerSum (fun x ↦ w x) 2 - 1)) := by
    filter_upwards [ae_ptCircuitSimplex_weights_eq n] with w hw
    rw [integral_estimatorU_googleNoise hN hφ0 hφ1 (ptCircuitSimplex n w), hw]
  rw [integral_congr_ae hcongr]
  exact porterThomas_expect_estimatorU n φ

/-- Rescaled Porter–Thomas unbiasedness of $U$: for $n \ge 1$, $N \ne 0$, and $\phi \in [0, 1]$,
$\mathbb{E}_{w \sim \mathrm{PT}}\bigl[\mathbb{E}_{n \sim \mathrm{Mult}(N, \mathbf{N}_w)}
[\frac{2^n + 1}{2^n - 1} U(w, n)]\bigr] = \phi$. -/
theorem integral_porterThomas_integral_rescaled_estimatorU {n N : ℕ} (hn : 1 ≤ n)
    (hN : N ≠ 0) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    ∫ w, (∫ counts, (((2 : ℝ) ^ n + 1) / ((2 : ℝ) ^ n - 1)) *
        estimatorU (fun x ↦ ((ptCircuitSimplex n w).weights x : ℝ)) N counts
        ∂multinomialMeasure N (googleNoiseSimplex φ hφ0 hφ1 (ptCircuitSimplex n w)))
        ∂porterThomasMeasure n = φ := by
  have h2add : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
  have h2sub : (2 : ℝ) ^ n - 1 ≠ 0 := (two_pow_sub_one_pos hn).ne'
  have hinner : ∀ w : EuclideanSpace ℝ (Fin n → Bool),
      (∫ counts, (((2 : ℝ) ^ n + 1) / ((2 : ℝ) ^ n - 1)) *
          estimatorU (fun x ↦ ((ptCircuitSimplex n w).weights x : ℝ)) N counts
          ∂multinomialMeasure N (googleNoiseSimplex φ hφ0 hφ1 (ptCircuitSimplex n w))) =
        (((2 : ℝ) ^ n + 1) / ((2 : ℝ) ^ n - 1)) *
          ∫ counts, estimatorU (fun x ↦ ((ptCircuitSimplex n w).weights x : ℝ)) N counts
            ∂multinomialMeasure N (googleNoiseSimplex φ hφ0 hφ1 (ptCircuitSimplex n w)) :=
    fun _ ↦ integral_const_mul _ _
  simp_rw [hinner]
  rw [integral_const_mul, integral_porterThomas_integral_estimatorU hN hφ0 hφ1]
  field_simp [h2add, h2sub]

end PorterThomas

end Papers.arxiv_2404_00935
