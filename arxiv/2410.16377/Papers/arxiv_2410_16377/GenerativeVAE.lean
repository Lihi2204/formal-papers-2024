module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Levi, "A Simple Model of Inference
   Scaling Laws", arXiv:2410.16377 (v1), https://arxiv.org/abs/2410.16377. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16377.MemorizingPassAtK
public import Papers.arxiv_2410_16377.CorrelatedTrials
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Variational Autoencoder Reconstruction Task and Empirical Error Correlations

This module formalizes the generative Variational Autoencoder (VAE) reconstruction experiment,
thresholded empirical `pass@k` coverage, trial-error correlation matrix, temperature-scaled
reparameterization, ELBO objective, and Fashion-MNIST architectural instantiation from Section 4
and Appendix A of Noam Levi, *A Simple Model of Inference Scaling Laws* (`arXiv:2410.16377v1`),
proved under standard Lean axioms.

## Main declarations

- Relative reconstruction error and thresholded empirical `pass@k`: `relReconError`,
  `relReconError_self`, `relReconError_zero_target`, `relReconError_nonneg`,
  `relReconError_eq_zero_iff`, `abs_relReconError_sub_le`, `relReconError_smul`, `reconPassAtK`,
  `reconPassAtK_zero_trials`, `reconPassAtK_nonneg`, `reconPassAtK_le_one`,
  `reconPassAtK_monotone_in_k`, `reconPassAtK_monotone_in_eps`, `reconPassAtK_eq_empPassAtK`,
  `reconPassAtK_const_eq_empPassAtK`.
- Empirical trial error correlation matrix and spectrum: `reconErrorMatrix`, `errorCorrMatrix`,
  `errorCorrMatrix_apply`, `errorCorrMatrix_isSymm`, `errorCorrMatrix_isHermitian`,
  `errorCorrMatrix_quadratic_form`, `errorCorrMatrix_posSemidef`,
  `errorCorrMatrix_eigenvalues_nonneg`, `errorCorrMatrix_trace`,
  `errorCorrMatrix_trace_eq_sum_eigenvalues`, `errorCorrMatrix_sq_entry_le`,
  `errorCorrMatrix_rank_le`, `errorCorrMatrix_card_nonzero_eigs_le`,
  `effectiveRank_of_zipf_spectrum`, `truncatedZipf_effectiveRank`.
- VAE decoder architecture, temperature reparameterization, and ELBO loss: `sigmoid`,
  `sigmoid_zero`, `sigmoid_pos`, `sigmoid_lt_one`, `sigmoid_mem_Ioo`, `hasDerivAt_sigmoid`,
  `strictMono_sigmoid`, `TwoLayerDecoder`, `TwoLayerDecoder.eval`, `TwoLayerDecoder.eval_mem_Ioo`,
  `reparamLatent`, `reparamLatent_zero_temp`, `reparamLatent_apply`, `bceReconLoss`,
  `bceReconLoss_nonneg`, `diagGaussianKL`, `diagGaussianKL_nonneg`, `diagGaussianKL_eq_zero_iff`,
  `vaeObjective`, `vaeObjective_nonneg`, `vaeObjective_decoder_nonneg`.
- Fashion-MNIST VAE benchmark witness: `fashionMnistDim`, `fashionMnistHidden`,
  `fashionMnistLatent`, `fashionMnistSamples`, `fashionMnistTrials`, `fashionMnistTemp`,
  `fashionMnistDecoder`, `fashionMnist_samples_lt_trials`, `fashionMnist_errorCorrMatrix_rank_lt`,
  `fashionMnist_vae_witness`.

## Source correspondence

- `main.tex` Section 4 (lines 494–550) and Figures 4–6:
  `relReconError`, `reconPassAtK`, `reconPassAtK_eq_empPassAtK`, `reconErrorMatrix`,
  `errorCorrMatrix`, `errorCorrMatrix_posSemidef`, `errorCorrMatrix_rank_le`, and
  `effectiveRank_of_zipf_spectrum`.
- `main.tex` Appendix A (lines 593–647) and Figure 7:
  `sigmoid`, `TwoLayerDecoder`, `reparamLatent`, `bceReconLoss`, `diagGaussianKL`,
  `vaeObjective`, and the Fashion-MNIST VAE architecture (`fashionMnistDim`, `fashionMnistHidden`,
  `fashionMnistLatent`, `fashionMnistSamples`, `fashionMnistTrials`, `fashionMnistTemp`,
  `fashionMnistDecoder`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2410_16377

/-! ### Relative Reconstruction Error and Thresholded Empirical `pass@k` -/

/-- Relative Euclidean reconstruction error `‖yHat - y‖ / ‖y‖` between an original vector `y`
and its reconstruction `yHat` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def relReconError {d : ℕ} (y yHat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖yHat - y‖ / ‖y‖

/-- Unfolding lemma for `relReconError`. -/
theorem relReconError_def {d : ℕ} (y yHat : EuclideanSpace ℝ (Fin d)) :
    relReconError y yHat = ‖yHat - y‖ / ‖y‖ := rfl

/-- Exact reconstruction yields zero relative reconstruction error. -/
@[simp] theorem relReconError_self {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    relReconError y y = 0 := by
  simp [relReconError_def]

/-- When the reference vector `y` is zero, `relReconError 0 yHat` evaluates to `0`. -/
@[simp] theorem relReconError_zero_target {d : ℕ} (yHat : EuclideanSpace ℝ (Fin d)) :
    relReconError 0 yHat = 0 := by
  simp [relReconError_def]

/-- Non-negativity of `relReconError y yHat` for all `y` and `yHat`. -/
theorem relReconError_nonneg {d : ℕ} (y yHat : EuclideanSpace ℝ (Fin d)) :
    0 ≤ relReconError y yHat := by
  rw [relReconError_def]
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- For a nonzero reference vector `y`, `relReconError y yHat = 0` if and only if `yHat = y`. -/
theorem relReconError_eq_zero_iff {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0)
    (yHat : EuclideanSpace ℝ (Fin d)) :
    relReconError y yHat = 0 ↔ yHat = y := by
  rw [relReconError_def, div_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero]
  simp [hy]

/-- Lipschitz bound `|relReconError y yHat₁ - relReconError y yHat₂| ≤ ‖yHat₁ - yHat₂‖ / ‖y‖`. -/
theorem abs_relReconError_sub_le {d : ℕ} (y yHat₁ yHat₂ : EuclideanSpace ℝ (Fin d)) :
    |relReconError y yHat₁ - relReconError y yHat₂| ≤ ‖yHat₁ - yHat₂‖ / ‖y‖ := by
  rw [relReconError_def, relReconError_def, ← sub_div, abs_div,
    abs_of_nonneg (norm_nonneg y)]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg y)
  simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (yHat₁ - y) (yHat₂ - y)

/-- Scale invariance of `relReconError` under simultaneous nonzero scalar multiplication. -/
theorem relReconError_smul {d : ℕ} {c : ℝ} (hc : c ≠ 0)
    (y yHat : EuclideanSpace ℝ (Fin d)) :
    relReconError (c • y) (c • yHat) = relReconError y yHat := by
  rw [relReconError_def, relReconError_def, ← smul_sub, norm_smul, norm_smul,
    Real.norm_eq_abs, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

/-- Empirical thresholded `pass@k` coverage across `n` reference samples and `K` reconstruction
trials: fraction of samples `i : Fin n` having at least one trial `t < min k K` with
`relReconError (y i) (yHat t i) < ε`. -/
noncomputable def reconPassAtK {d n K : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin d))
    (yHat : Fin K → Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (k : ℕ) : ℝ :=
  ((Finset.univ.filter fun i : Fin n ↦
    ∃ t : Fin k, ∃ ht : t.1 < K, relReconError (y i) (yHat ⟨t.1, ht⟩ i) < ε).card : ℝ) /
    (n : ℝ)

/-- Unfolding lemma for `reconPassAtK`. -/
theorem reconPassAtK_def {d n K : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin d))
    (yHat : Fin K → Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (k : ℕ) :
    reconPassAtK y yHat ε k =
      ((Finset.univ.filter fun i : Fin n ↦
        ∃ t : Fin k, ∃ ht : t.1 < K, relReconError (y i) (yHat ⟨t.1, ht⟩ i) < ε).card : ℝ) /
        (n : ℝ) := rfl

/-- With zero reconstruction trials (`k = 0`), `reconPassAtK` equals `0`. -/
@[simp] theorem reconPassAtK_zero_trials {d n K : ℕ}
    (y : Fin n → EuclideanSpace ℝ (Fin d))
    (yHat : Fin K → Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    reconPassAtK y yHat ε 0 = 0 := by
  simp [reconPassAtK_def]

/-- Non-negativity of `reconPassAtK`. -/
theorem reconPassAtK_nonneg {d n K : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin d))
    (yHat : Fin K → Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (k : ℕ) :
    0 ≤ reconPassAtK y yHat ε k := by
  rw [reconPassAtK_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound `reconPassAtK y yHat ε k ≤ 1`. -/
theorem reconPassAtK_le_one {d n K : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin d))
    (yHat : Fin K → Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ) (k : ℕ) :
    reconPassAtK y yHat ε k ≤ 1 := by
  rw [reconPassAtK_def]
  by_cases hn : n = 0
  · subst hn
    simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [div_le_one hn_pos]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- Monotonicity of `reconPassAtK y yHat ε` in the trial count `k`. -/
theorem reconPassAtK_monotone_in_k {d n K : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin d))
    (yHat : Fin K → Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    Monotone (reconPassAtK y yHat ε) := by
  intro k₁ k₂ hk
  rw [reconPassAtK_def, reconPassAtK_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  exact_mod_cast Finset.card_le_card fun i hi ↦ by
    rw [Finset.mem_filter] at hi ⊢
    rcases hi with ⟨hi_univ, t, ht, herr⟩
    exact ⟨hi_univ, Fin.castLE hk t, ht, herr⟩

/-- Monotonicity of `reconPassAtK y yHat ε k` in the relative error threshold `ε`. -/
theorem reconPassAtK_monotone_in_eps {d n K : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin d))
    (yHat : Fin K → Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Monotone (fun ε ↦ reconPassAtK y yHat ε k) := by
  intro ε₁ ε₂ hε
  dsimp only
  rw [reconPassAtK_def, reconPassAtK_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  exact_mod_cast Finset.card_le_card fun i hi ↦ by
    rw [Finset.mem_filter] at hi ⊢
    rcases hi with ⟨hi_univ, t, ht, herr⟩
    exact ⟨hi_univ, t, ht, herr.trans_le hε⟩

/-- When `ε ≤ 0`, no reconstruction can have strictly smaller relative error, so
`reconPassAtK y yHat ε k = 0`. -/
theorem reconPassAtK_of_nonpos {d n K : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin d))
    (yHat : Fin K → Fin n → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : ε ≤ 0) (k : ℕ) :
    reconPassAtK y yHat ε k = 0 := by
  rw [reconPassAtK_def]
  have hempty : (Finset.univ.filter fun i : Fin n ↦
      ∃ t : Fin k, ∃ ht : t.1 < K, relReconError (y i) (yHat ⟨t.1, ht⟩ i) < ε) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _ ⟨t, ht, herr⟩
    linarith [relReconError_nonneg (y i) (yHat ⟨t.1, ht⟩ i)]
  simp [hempty]

/-- Exact equivalence between the filtered-cardinality definition of `reconPassAtK` and the
empirical indicator-product formula `1 - (∑ i, ∏ t, (1 - 1_{error_{i,t} < ε})) / n` for `n > 0`
and `k ≤ K`. -/
theorem reconPassAtK_eq_empPassAtK {d n K : ℕ} (hn : 0 < n)
    (y : Fin n → EuclideanSpace ℝ (Fin d))
    (yHat : Fin K → Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ) {k : ℕ} (hk : k ≤ K) :
    reconPassAtK y yHat ε k =
      1 - (∑ i : Fin n, ∏ t : Fin k,
        (1 - if relReconError (y i) (yHat (Fin.castLE hk t) i) < ε then (1 : ℝ) else 0)) /
        (n : ℝ) := by
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    ∃ t : Fin k, ∃ ht : t.1 < K, relReconError (y i) (yHat ⟨t.1, ht⟩ i) < ε
  have hprod : ∀ i : Fin n,
      (∏ t : Fin k,
        (1 - if relReconError (y i) (yHat (Fin.castLE hk t) i) < ε then (1 : ℝ) else 0)) =
        if i ∈ S then (0 : ℝ) else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      rcases (Finset.mem_filter.mp hi).2 with ⟨t₀, ht₀, herr⟩
      refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
      have hcast : Fin.castLE hk t₀ = ⟨t₀.1, ht₀⟩ := rfl
      rw [hcast]
      simp [herr]
    · simp only [hi, ↓reduceIte]
      refine Finset.prod_eq_one fun t _ ↦ ?_
      have hnot : ¬ (relReconError (y i) (yHat (Fin.castLE hk t) i) < ε) := by
        intro herr
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, t, lt_of_lt_of_le t.2 hk, herr⟩)
      simp [hnot]
  have hsum : (∑ i : Fin n, ∏ t : Fin k,
      (1 - if relReconError (y i) (yHat (Fin.castLE hk t) i) < ε then (1 : ℝ) else 0)) =
      (n : ℝ) - (S.card : ℝ) := by
    simp_rw [hprod]
    have hsplit : ∀ i : Fin n, (if i ∈ S then (0 : ℝ) else 1) =
        (1 : ℝ) - if i ∈ S then (1 : ℝ) else 0 := fun i ↦ by
      by_cases hi : i ∈ S <;> simp [hi]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one, ← Finset.sum_filter]
    congr 1
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ i ∈ S) = S := by
      ext i
      simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [reconPassAtK_def]
  change (S.card : ℝ) / (n : ℝ) = _
  rw [hsum, sub_div, div_self hn_ne, sub_sub_cancel]

/-- When all `K` trials produce the same reconstruction `pred : Fin n → EuclideanSpace ℝ (Fin d)`,
`reconPassAtK` for `k ≤ K` equals `empPassAtK` with binary failure indicators. -/
theorem reconPassAtK_const_eq_empPassAtK {d n K : ℕ} (hn : 0 < n)
    (y pred : Fin n → EuclideanSpace ℝ (Fin d)) (ε : ℝ) {k : ℕ} (hk : k ≤ K) :
    reconPassAtK y (fun _ : Fin K ↦ pred) ε k =
      empPassAtK (fun i ↦ if relReconError (y i) (pred i) < ε then (0 : ℝ) else 1) k := by
  rw [reconPassAtK_eq_empPassAtK hn y (fun _ : Fin K ↦ pred) ε hk, empPassAtK_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : (1 - if relReconError (y i) (pred i) < ε then (1 : ℝ) else 0) =
      if relReconError (y i) (pred i) < ε then (0 : ℝ) else 1 := by
    split_ifs <;> norm_num
  simp [hterm]

/-! ### Empirical Trial Error Correlation Matrix and Spectral Properties -/

/-- Empirical reconstruction error matrix `E : Matrix (Fin n) (Fin K) ℝ` whose `(i, k)` entry is
`relReconError (y i) (yHat k i)`. -/
noncomputable def reconErrorMatrix {d n K : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin d))
    (yHat : Fin K → Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin K) ℝ :=
  Matrix.of fun i k ↦ relReconError (y i) (yHat k i)

/-- Unfolding lemma for `reconErrorMatrix`. -/
theorem reconErrorMatrix_def {d n K : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin d))
    (yHat : Fin K → Fin n → EuclideanSpace ℝ (Fin d)) :
    reconErrorMatrix y yHat = Matrix.of fun i k ↦ relReconError (y i) (yHat k i) := rfl

/-- Entrywise evaluation of `reconErrorMatrix`. -/
@[simp] theorem reconErrorMatrix_apply {d n K : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin d))
    (yHat : Fin K → Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) (k : Fin K) :
    reconErrorMatrix y yHat i k = relReconError (y i) (yHat k i) := rfl

/-- All entries of `reconErrorMatrix` are non-negative. -/
theorem reconErrorMatrix_nonneg {d n K : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin d))
    (yHat : Fin K → Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) (k : Fin K) :
    0 ≤ reconErrorMatrix y yHat i k :=
  relReconError_nonneg (y i) (yHat k i)

/-- Empirical trial-space error correlation matrix `((n : ℝ)⁻¹) • (Eᵀ * E)` of size `K × K`. -/
noncomputable def errorCorrMatrix {n K : ℕ} (E : Matrix (Fin n) (Fin K) ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  ((n : ℝ)⁻¹) • (Eᵀ * E)

/-- Unfolding lemma for `errorCorrMatrix`. -/
theorem errorCorrMatrix_def {n K : ℕ} (E : Matrix (Fin n) (Fin K) ℝ) :
    errorCorrMatrix E = ((n : ℝ)⁻¹) • (Eᵀ * E) := rfl

/-- With `n = 0` samples, `errorCorrMatrix E` vanishes identically. -/
@[simp] theorem errorCorrMatrix_zero_rows {K : ℕ} (E : Matrix (Fin 0) (Fin K) ℝ) :
    errorCorrMatrix E = 0 := by
  ext k k'
  simp [errorCorrMatrix_def]

/-- Entrywise formula `(∑ i : Fin n, E i k * E i k') / n` for `errorCorrMatrix E k k'`. -/
theorem errorCorrMatrix_apply {n K : ℕ} (E : Matrix (Fin n) (Fin K) ℝ) (k k' : Fin K) :
    errorCorrMatrix E k k' = (∑ i : Fin n, E i k * E i k') / (n : ℝ) := by
  rw [errorCorrMatrix_def, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
    div_eq_inv_mul]
  rfl

/-- Symmetry of the empirical trial error correlation matrix `errorCorrMatrix E`. -/
theorem errorCorrMatrix_isSymm {n K : ℕ} (E : Matrix (Fin n) (Fin K) ℝ) :
    (errorCorrMatrix E).IsSymm := by
  ext k k'
  rw [Matrix.transpose_apply, errorCorrMatrix_apply, errorCorrMatrix_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (E i k') (E i k)

/-- Hermiticity of the real symmetric matrix `errorCorrMatrix E`. -/
theorem errorCorrMatrix_isHermitian {n K : ℕ} (E : Matrix (Fin n) (Fin K) ℝ) :
    (errorCorrMatrix E).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (errorCorrMatrix_isSymm E)

/-- Quadratic form identity for `errorCorrMatrix E`:
`star v ⬝ᵥ (errorCorrMatrix E *ᵥ v) = (∑ i : Fin n, (∑ k : Fin K, E i k * v k) ^ 2) / n`. -/
theorem errorCorrMatrix_quadratic_form {n K : ℕ} (E : Matrix (Fin n) (Fin K) ℝ)
    (v : Fin K → ℝ) :
    star v ⬝ᵥ (errorCorrMatrix E *ᵥ v) =
      (∑ i : Fin n, (∑ k : Fin K, E i k * v k) ^ 2) / (n : ℝ) := by
  have hlhs : star v ⬝ᵥ (errorCorrMatrix E *ᵥ v) =
      ∑ k : Fin K, ∑ k' : Fin K, ∑ i : Fin n,
        (E i k * v k * (E i k' * v k')) / (n : ℝ) := by
    rw [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [errorCorrMatrix_apply, div_mul_eq_mul_div, mul_div_assoc', Finset.sum_mul,
      Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hrhs : (∑ i : Fin n, (∑ k : Fin K, E i k * v k) ^ 2) / (n : ℝ) =
      ∑ i : Fin n, ∑ k : Fin K, ∑ k' : Fin K,
        (E i k * v k * (E i k' * v k')) / (n : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sq, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_div]
  rw [hlhs, hrhs]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm

/-- Positive semidefiniteness of `errorCorrMatrix E`. -/
theorem errorCorrMatrix_posSemidef {n K : ℕ} (E : Matrix (Fin n) (Fin K) ℝ) :
    (errorCorrMatrix E).PosSemidef := by
  have hgram : (Eᵀ * E).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self E
  rw [errorCorrMatrix_def]
  exact hgram.smul (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Every eigenvalue of `errorCorrMatrix E` is non-negative. -/
theorem errorCorrMatrix_eigenvalues_nonneg {n K : ℕ} (E : Matrix (Fin n) (Fin K) ℝ) (j : Fin K) :
    0 ≤ (errorCorrMatrix_isHermitian E).eigenvalues j :=
  (errorCorrMatrix_posSemidef E).eigenvalues_nonneg j

/-- Trace identity `Matrix.trace (errorCorrMatrix E) = (∑ i, ∑ k, E i k ^ 2) / n`. -/
theorem errorCorrMatrix_trace {n K : ℕ} (E : Matrix (Fin n) (Fin K) ℝ) :
    Matrix.trace (errorCorrMatrix E) = (∑ i : Fin n, ∑ k : Fin K, E i k ^ 2) / (n : ℝ) := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, errorCorrMatrix_apply, ← Finset.sum_div, ← sq]
  rw [Finset.sum_comm]

/-- Spectral trace identity: the trace of `errorCorrMatrix E` equals the sum of its
eigenvalues. -/
theorem errorCorrMatrix_trace_eq_sum_eigenvalues {n K : ℕ} (E : Matrix (Fin n) (Fin K) ℝ) :
    Matrix.trace (errorCorrMatrix E) = ∑ j : Fin K, (errorCorrMatrix_isHermitian E).eigenvalues j :=
  (errorCorrMatrix_isHermitian E).trace_eq_sum_eigenvalues

/-- Cauchy–Schwarz bound on off-diagonal correlation entries:
`(errorCorrMatrix E k k') ^ 2 ≤ errorCorrMatrix E k k * errorCorrMatrix E k' k'`. -/
theorem errorCorrMatrix_sq_entry_le {n K : ℕ} (E : Matrix (Fin n) (Fin K) ℝ) (k k' : Fin K) :
    (errorCorrMatrix E k k') ^ 2 ≤ errorCorrMatrix E k k * errorCorrMatrix E k' k' := by
  rw [errorCorrMatrix_apply, errorCorrMatrix_apply, errorCorrMatrix_apply, div_pow,
    div_mul_div_comm, ← sq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg (n : ℝ))
  simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ E i k) (fun i ↦ E i k')

/-- Rank bound `Matrix.rank (errorCorrMatrix E) ≤ n`: when the trial count `K` exceeds the sample
count `n`, at most `n` eigenvalues of the `K × K` trial error correlation matrix can be nonzero. -/
theorem errorCorrMatrix_rank_le {n K : ℕ} (E : Matrix (Fin n) (Fin K) ℝ) :
    Matrix.rank (errorCorrMatrix E) ≤ n := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hinv : ((n : ℝ)⁻¹) ∈ nonZeroDivisors ℝ :=
      mem_nonZeroDivisors_of_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hn))
    rw [errorCorrMatrix_def, Matrix.rank_smul_of_mem_nonZeroDivisors _ hinv]
    exact (Matrix.rank_mul_le_left Eᵀ E).trans (Matrix.rank_le_width Eᵀ)

/-- At most `n` eigenvalues of `errorCorrMatrix E` can be nonzero. -/
theorem errorCorrMatrix_card_nonzero_eigs_le {n K : ℕ} (E : Matrix (Fin n) (Fin K) ℝ) :
    Fintype.card {j : Fin K // (errorCorrMatrix_isHermitian E).eigenvalues j ≠ 0} ≤ n :=
  (errorCorrMatrix_isHermitian E).rank_eq_card_non_zero_eigs ▸ errorCorrMatrix_rank_le E

/-- Exact bridge between a power-law eigenvalue spectrum `lam j = lam₀ * (j + 1) ^ (-κ)` and
`effectiveTrials k κ`: normalizing the trace of the spectrum by the leading eigenvalue `lam₀` yields
`effectiveTrials k κ`. -/
theorem effectiveRank_of_zipf_spectrum {k : ℕ} {lam₀ κ : ℝ} (hlam₀ : lam₀ ≠ 0)
    (lam : Fin k → ℝ) (hlam : ∀ j : Fin k, lam j = lam₀ * ((j.1 + 1 : ℕ) : ℝ) ^ (-κ)) :
    (∑ j : Fin k, lam j) / lam₀ = effectiveTrials k κ := by
  rw [effectiveTrials_def, Finset.sum_congr rfl fun j _ ↦ hlam j, ← Finset.mul_sum,
    mul_div_cancel_left₀ _ hlam₀,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (-κ)) k]

/-- Rank-truncated Zipf spectrum bridge: when a `K × K` correlation matrix has `m ≤ K` leading
power-law eigenvalues `lam₀ * (j + 1) ^ (-κ)` (`j < m`) and `K - m` zero eigenvalues (`m ≤ j`),
its normalized eigenvalue sum equals `effectiveTrials m κ`. -/
theorem truncatedZipf_effectiveRank {m K : ℕ} (hm : m ≤ K) {lam₀ κ : ℝ} (hlam₀ : lam₀ ≠ 0)
    (lam : Fin K → ℝ)
    (hlam : ∀ j : Fin K, lam j = if j.1 < m then lam₀ * ((j.1 + 1 : ℕ) : ℝ) ^ (-κ) else 0) :
    (∑ j : Fin K, lam j) / lam₀ = effectiveTrials m κ := by
  have hinj : Function.Injective (Fin.castLE hm) := Fin.castLE_injective hm
  have hsub : Finset.univ.image (Fin.castLE hm) ⊆ Finset.univ := Finset.subset_univ _
  have hzero : ∀ j ∈ (Finset.univ : Finset (Fin K)),
      j ∉ Finset.univ.image (Fin.castLE hm) → lam j = 0 := by
    intro j _ hj
    have hnot : ¬ (j.1 < m) := fun hlt ↦
      hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, rfl⟩)
    rw [hlam j]
    simp [hnot]
  have hsum : (∑ j : Fin K, lam j) = ∑ j : Fin m, lam (Fin.castLE hm j) := by
    rw [← Finset.sum_subset hsub hzero, Finset.sum_image fun a _ b _ hab ↦ hinj hab]
  rw [hsum]
  refine effectiveRank_of_zipf_spectrum hlam₀ (fun j : Fin m ↦ lam (Fin.castLE hm j)) fun j ↦ ?_
  rw [hlam (Fin.castLE hm j)]
  simp [j.2]

/-! ### VAE Decoder Architecture, Reparameterization, and ELBO Loss -/

/-- Logistic sigmoid activation function `x ↦ (1 + Real.exp (-x))⁻¹`. -/
noncomputable def sigmoid (x : ℝ) : ℝ :=
  (1 + Real.exp (-x))⁻¹

/-- Unfolding lemma for `sigmoid`. -/
theorem sigmoid_def (x : ℝ) : sigmoid x = (1 + Real.exp (-x))⁻¹ := rfl

/-- At `x = 0`, `sigmoid 0` equals `(2 : ℝ)⁻¹`. -/
@[simp] theorem sigmoid_zero : sigmoid 0 = (2 : ℝ)⁻¹ := by
  simp [sigmoid_def]
  norm_num

/-- Strict positivity of `sigmoid x` for all `x : ℝ`. -/
theorem sigmoid_pos (x : ℝ) : 0 < sigmoid x := by
  rw [sigmoid_def]
  exact inv_pos.mpr (by positivity)

/-- Strict upper bound `sigmoid x < 1` for all `x : ℝ`. -/
theorem sigmoid_lt_one (x : ℝ) : sigmoid x < 1 := by
  rw [sigmoid_def]
  exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (Real.exp_pos (-x)))

/-- Open unit interval membership `sigmoid x ∈ Set.Ioo 0 1` for all `x : ℝ`. -/
theorem sigmoid_mem_Ioo (x : ℝ) : sigmoid x ∈ Set.Ioo 0 1 :=
  ⟨sigmoid_pos x, sigmoid_lt_one x⟩

/-- Reflection symmetry `sigmoid (-x) = 1 - sigmoid x`. -/
theorem sigmoid_neg (x : ℝ) : sigmoid (-x) = 1 - sigmoid x := by
  rw [sigmoid_def, sigmoid_def, neg_neg]
  have hpos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have h1 : 1 + Real.exp (-x) ≠ 0 := by positivity
  have h2 : 1 + Real.exp x ≠ 0 := by positivity
  rw [Real.exp_neg]
  field_simp [h1, h2]
  ring

/-- Derivative of `sigmoid` at `x : ℝ` equals `sigmoid x * (1 - sigmoid x)`. -/
theorem hasDerivAt_sigmoid (x : ℝ) :
    HasDerivAt sigmoid (sigmoid x * (1 - sigmoid x)) x := by
  have hden : 1 + Real.exp (-x) ≠ 0 := by positivity
  have hraw : HasDerivAt (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹)
      (-(Real.exp (-x) * (-1)) / (1 + Real.exp (-x)) ^ 2) x :=
    ((hasDerivAt_neg x).exp.const_add 1).inv hden
  have hfun : (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹) = sigmoid := funext fun t ↦ rfl
  have hval : -(Real.exp (-x) * (-1)) / (1 + Real.exp (-x)) ^ 2 =
      sigmoid x * (1 - sigmoid x) := by
    rw [sigmoid_def]
    field_simp [hden]
    ring
  rwa [hfun, hval] at hraw

/-- Strict monotonicity of `sigmoid` on `ℝ`. -/
theorem strictMono_sigmoid : StrictMono sigmoid := by
  intro x y hxy
  rw [sigmoid_def, sigmoid_def]
  exact inv_strictAnti₀ (by positivity)
    (by linarith [Real.exp_lt_exp.mpr (neg_lt_neg hxy)])

/-- Two-layer fully connected VAE decoder mapping a `dLat`-dimensional latent vector through a
`dHid`-dimensional ReLU hidden layer to a `dIn`-dimensional sigmoid output vector. -/
@[ext]
structure TwoLayerDecoder (dLat dHid dIn : ℕ) where
  /-- First-layer weight matrix mapping `dLat` latent coordinates to `dHid` hidden units. -/
  w1 : Matrix (Fin dHid) (Fin dLat) ℝ
  /-- First-layer bias vector in `EuclideanSpace ℝ (Fin dHid)`. -/
  b1 : EuclideanSpace ℝ (Fin dHid)
  /-- Second-layer weight matrix mapping `dHid` hidden units to `dIn` output coordinates. -/
  w2 : Matrix (Fin dIn) (Fin dHid) ℝ
  /-- Second-layer bias vector in `EuclideanSpace ℝ (Fin dIn)`. -/
  b2 : EuclideanSpace ℝ (Fin dIn)

/-- Forward evaluation of a `TwoLayerDecoder`: applies `(w1, b1)` with coordinatewise ReLU
`max 0 ·`, followed by `(w2, b2)` with coordinatewise `sigmoid`. -/
noncomputable def TwoLayerDecoder.eval {dLat dHid dIn : ℕ}
    (dec : TwoLayerDecoder dLat dHid dIn) (z : EuclideanSpace ℝ (Fin dLat)) :
    EuclideanSpace ℝ (Fin dIn) :=
  let h : Fin dHid → ℝ := fun j ↦ max 0 ((∑ l : Fin dLat, dec.w1 j l * z l) + dec.b1 j)
  (WithLp.equiv 2 (Fin dIn → ℝ)).symm fun i ↦
    sigmoid ((∑ j : Fin dHid, dec.w2 i j * h j) + dec.b2 i)

/-- Unfolding lemma for `TwoLayerDecoder.eval`. -/
theorem TwoLayerDecoder.eval_def {dLat dHid dIn : ℕ}
    (dec : TwoLayerDecoder dLat dHid dIn) (z : EuclideanSpace ℝ (Fin dLat)) :
    dec.eval z =
      (WithLp.equiv 2 (Fin dIn → ℝ)).symm fun i ↦
        sigmoid ((∑ j : Fin dHid,
          dec.w2 i j * max 0 ((∑ l : Fin dLat, dec.w1 j l * z l) + dec.b1 j)) + dec.b2 i) := rfl

/-- Coordinatewise evaluation of `TwoLayerDecoder.eval`. -/
@[simp] theorem TwoLayerDecoder.eval_apply {dLat dHid dIn : ℕ}
    (dec : TwoLayerDecoder dLat dHid dIn) (z : EuclideanSpace ℝ (Fin dLat)) (i : Fin dIn) :
    dec.eval z i =
      sigmoid ((∑ j : Fin dHid,
        dec.w2 i j * max 0 ((∑ l : Fin dLat, dec.w1 j l * z l) + dec.b1 j)) + dec.b2 i) := rfl

/-- Every output coordinate of `TwoLayerDecoder.eval` lies strictly in `(0, 1)`. -/
theorem TwoLayerDecoder.eval_mem_Ioo {dLat dHid dIn : ℕ}
    (dec : TwoLayerDecoder dLat dHid dIn) (z : EuclideanSpace ℝ (Fin dLat)) (i : Fin dIn) :
    dec.eval z i ∈ Set.Ioo 0 1 := by
  rw [TwoLayerDecoder.eval_apply]
  exact sigmoid_mem_Ioo _

/-- Temperature-scaled Gaussian reparameterization `μ + √T • (σ ⊙ ε)` in `EuclideanSpace ℝ
(Fin dLat)`. -/
noncomputable def reparamLatent {dLat : ℕ} (T : ℝ)
    (μ σ ε : EuclideanSpace ℝ (Fin dLat)) : EuclideanSpace ℝ (Fin dLat) :=
  μ + Real.sqrt T • (WithLp.equiv 2 (Fin dLat → ℝ)).symm (fun j ↦ σ j * ε j)

/-- Unfolding lemma for `reparamLatent`. -/
theorem reparamLatent_def {dLat : ℕ} (T : ℝ)
    (μ σ ε : EuclideanSpace ℝ (Fin dLat)) :
    reparamLatent T μ σ ε =
      μ + Real.sqrt T • (WithLp.equiv 2 (Fin dLat → ℝ)).symm (fun j ↦ σ j * ε j) := rfl

/-- At zero temperature (`T = 0`), `reparamLatent` collapses deterministically to the mean `μ`. -/
@[simp] theorem reparamLatent_zero_temp {dLat : ℕ}
    (μ σ ε : EuclideanSpace ℝ (Fin dLat)) :
    reparamLatent 0 μ σ ε = μ := by
  simp [reparamLatent_def]

/-- Coordinatewise evaluation of `reparamLatent`. -/
@[simp] theorem reparamLatent_apply {dLat : ℕ} (T : ℝ)
    (μ σ ε : EuclideanSpace ℝ (Fin dLat)) (j : Fin dLat) :
    reparamLatent T μ σ ε j = μ j + Real.sqrt T * (σ j * ε j) := by
  simp [reparamLatent_def]

/-- Binary cross-entropy (BCE) reconstruction loss between target `y` and prediction `yHat` in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def bceReconLoss {d : ℕ} (y yHat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -∑ j : Fin d, (y j * Real.log (yHat j) + (1 - y j) * Real.log (1 - yHat j))

/-- Unfolding lemma for `bceReconLoss`. -/
theorem bceReconLoss_def {d : ℕ} (y yHat : EuclideanSpace ℝ (Fin d)) :
    bceReconLoss y yHat =
      -∑ j : Fin d, (y j * Real.log (yHat j) + (1 - y j) * Real.log (1 - yHat j)) := rfl

/-- In dimension `d = 0`, `bceReconLoss` vanishes identically. -/
@[simp] theorem bceReconLoss_zero_dim (y yHat : EuclideanSpace ℝ (Fin 0)) :
    bceReconLoss y yHat = 0 := by
  simp [bceReconLoss_def]

/-- Non-negativity of the binary cross-entropy reconstruction loss when `y j ∈ [0, 1]` and
`yHat j ∈ (0, 1)` for all coordinates `j`. -/
theorem bceReconLoss_nonneg {d : ℕ} {y yHat : EuclideanSpace ℝ (Fin d)}
    (hy : ∀ j, y j ∈ Set.Icc 0 1) (hyHat : ∀ j, yHat j ∈ Set.Ioo 0 1) :
    0 ≤ bceReconLoss y yHat := by
  rw [bceReconLoss_def, neg_nonneg]
  refine Finset.sum_nonpos fun j _ ↦ ?_
  have hy0 : 0 ≤ y j := (hy j).1
  have hy1 : 0 ≤ 1 - y j := sub_nonneg.mpr (hy j).2
  have hlog1 : Real.log (yHat j) ≤ 0 := Real.log_nonpos (hyHat j).1.le (hyHat j).2.le
  have hlog2 : Real.log (1 - yHat j) ≤ 0 :=
    Real.log_nonpos (sub_nonneg.mpr (hyHat j).2.le) (sub_le_self 1 (hyHat j).1.le)
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hy0 hlog1)
    (mul_nonpos_of_nonneg_of_nonpos hy1 hlog2)

/-- Closed-form Kullback–Leibler divergence `D_KL(N(μ, diag(σ²)) ‖ N(0, I))` between a diagonal
Gaussian posterior and the standard normal prior in `ℝ^dLat`. -/
noncomputable def diagGaussianKL {dLat : ℕ} (μ σ : EuclideanSpace ℝ (Fin dLat)) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin dLat, (σ j ^ 2 + μ j ^ 2 - 1 - Real.log (σ j ^ 2))

/-- Unfolding lemma for `diagGaussianKL`. -/
theorem diagGaussianKL_def {dLat : ℕ} (μ σ : EuclideanSpace ℝ (Fin dLat)) :
    diagGaussianKL μ σ =
      (1 / 2 : ℝ) * ∑ j : Fin dLat, (σ j ^ 2 + μ j ^ 2 - 1 - Real.log (σ j ^ 2)) := rfl

/-- In latent dimension `dLat = 0`, `diagGaussianKL` vanishes identically. -/
@[simp] theorem diagGaussianKL_zero_dim (μ σ : EuclideanSpace ℝ (Fin 0)) :
    diagGaussianKL μ σ = 0 := by
  simp [diagGaussianKL_def]

/-- Coordinatewise non-negativity of the diagonal Gaussian KL integrand for nonzero `σ j`. -/
private lemma diagGaussianKL_term_nonneg (m s : ℝ) (hs : s ≠ 0) :
    0 ≤ s ^ 2 + m ^ 2 - 1 - Real.log (s ^ 2) := by
  have hlog : Real.log (s ^ 2) ≤ s ^ 2 - 1 := Real.log_le_sub_one_of_pos (sq_pos_of_ne_zero hs)
  have hm : 0 ≤ m ^ 2 := sq_nonneg m
  linarith

/-- Gibbs' inequality for diagonal Gaussians: `0 ≤ diagGaussianKL μ σ` whenever every
coordinate standard deviation `σ j` is nonzero. -/
theorem diagGaussianKL_nonneg {dLat : ℕ} (μ : EuclideanSpace ℝ (Fin dLat))
    {σ : EuclideanSpace ℝ (Fin dLat)} (hσ : ∀ j, σ j ≠ 0) :
    0 ≤ diagGaussianKL μ σ := by
  rw [diagGaussianKL_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ ↦ diagGaussianKL_term_nonneg (μ j) (σ j) (hσ j))

/-- Equality characterization for Gibbs' inequality: for nonzero `σ j`, `diagGaussianKL μ σ = 0`
if and only if `μ j = 0` and `σ j ^ 2 = 1` for every latent coordinate `j`. -/
theorem diagGaussianKL_eq_zero_iff {dLat : ℕ} (μ : EuclideanSpace ℝ (Fin dLat))
    {σ : EuclideanSpace ℝ (Fin dLat)} (hσ : ∀ j, σ j ≠ 0) :
    diagGaussianKL μ σ = 0 ↔ ∀ j, μ j = 0 ∧ σ j ^ 2 = 1 := by
  rw [diagGaussianKL_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ diagGaussianKL_term_nonneg (μ j) (σ j) (hσ j)]
  refine ⟨fun h j ↦ ?_, fun h j _ ↦ ?_⟩
  · have hj : σ j ^ 2 + μ j ^ 2 - 1 - Real.log (σ j ^ 2) = 0 := h j (Finset.mem_univ j)
    have hs_pos : 0 < σ j ^ 2 := sq_pos_of_ne_zero (hσ j)
    have hlog_le : Real.log (σ j ^ 2) ≤ σ j ^ 2 - 1 := Real.log_le_sub_one_of_pos hs_pos
    have hm_sq : μ j ^ 2 = 0 := by nlinarith [sq_nonneg (μ j)]
    have hm : μ j = 0 := sq_eq_zero_iff.mp hm_sq
    have hlog_eq : Real.log (σ j ^ 2) = σ j ^ 2 - 1 := by linarith
    have hs_sq : σ j ^ 2 = 1 := by
      by_contra hne
      exact absurd hlog_eq (Real.log_lt_sub_one_of_pos hs_pos hne).ne
    exact ⟨hm, hs_sq⟩
  · rcases h j with ⟨hm, hs⟩
    rw [hm, hs]
    norm_num

/-- Combined VAE ELBO training objective `bceReconLoss y yHat + diagGaussianKL μ σ`. -/
noncomputable def vaeObjective {dLat dIn : ℕ}
    (y yHat : EuclideanSpace ℝ (Fin dIn)) (μ σ : EuclideanSpace ℝ (Fin dLat)) : ℝ :=
  bceReconLoss y yHat + diagGaussianKL μ σ

/-- Unfolding lemma for `vaeObjective`. -/
theorem vaeObjective_def {dLat dIn : ℕ}
    (y yHat : EuclideanSpace ℝ (Fin dIn)) (μ σ : EuclideanSpace ℝ (Fin dLat)) :
    vaeObjective y yHat μ σ = bceReconLoss y yHat + diagGaussianKL μ σ := rfl

/-- In dimensions `dLat = 0` and `dIn = 0`, `vaeObjective` vanishes identically. -/
@[simp] theorem vaeObjective_zero_dim
    (y yHat : EuclideanSpace ℝ (Fin 0)) (μ σ : EuclideanSpace ℝ (Fin 0)) :
    vaeObjective y yHat μ σ = 0 := by
  simp [vaeObjective_def]

/-- Non-negativity of `vaeObjective y yHat μ σ` when `y j ∈ [0, 1]`, `yHat j ∈ (0, 1)`, and
`σ j ≠ 0`. -/
theorem vaeObjective_nonneg {dLat dIn : ℕ} {y yHat : EuclideanSpace ℝ (Fin dIn)}
    (hy : ∀ j, y j ∈ Set.Icc 0 1) (hyHat : ∀ j, yHat j ∈ Set.Ioo 0 1)
    (μ : EuclideanSpace ℝ (Fin dLat)) {σ : EuclideanSpace ℝ (Fin dLat)}
    (hσ : ∀ j, σ j ≠ 0) :
    0 ≤ vaeObjective y yHat μ σ :=
  add_nonneg (bceReconLoss_nonneg hy hyHat) (diagGaussianKL_nonneg μ hσ)

/-- Non-negativity of `vaeObjective` evaluated on any `TwoLayerDecoder` output at temperature
`T` whenever `y j ∈ [0, 1]` and `σ j ≠ 0`. -/
theorem vaeObjective_decoder_nonneg {dLat dHid dIn : ℕ}
    (dec : TwoLayerDecoder dLat dHid dIn) (T : ℝ)
    {y : EuclideanSpace ℝ (Fin dIn)} (hy : ∀ j, y j ∈ Set.Icc 0 1)
    (μ : EuclideanSpace ℝ (Fin dLat)) {σ : EuclideanSpace ℝ (Fin dLat)}
    (hσ : ∀ j, σ j ≠ 0) (ε : EuclideanSpace ℝ (Fin dLat)) :
    0 ≤ vaeObjective y (dec.eval (reparamLatent T μ σ ε)) μ σ :=
  vaeObjective_nonneg hy (dec.eval_mem_Ioo _) μ hσ

/-! ### Fashion-MNIST VAE Benchmark Instantiation -/

/-- Flattened input image dimension `28 × 28 = 784` for Fashion-MNIST. -/
def fashionMnistDim : ℕ := 784

/-- Unfolding lemma for `fashionMnistDim`. -/
@[simp] theorem fashionMnistDim_def : fashionMnistDim = 784 := rfl

/-- Hidden layer width `400` in the Fashion-MNIST VAE decoder. -/
def fashionMnistHidden : ℕ := 400

/-- Unfolding lemma for `fashionMnistHidden`. -/
@[simp] theorem fashionMnistHidden_def : fashionMnistHidden = 400 := rfl

/-- Latent bottleneck dimension `20` in the Fashion-MNIST VAE. -/
def fashionMnistLatent : ℕ := 20

/-- Unfolding lemma for `fashionMnistLatent`. -/
@[simp] theorem fashionMnistLatent_def : fashionMnistLatent = 20 := rfl

/-- Training subset size `n = 400` from Fashion-MNIST. -/
def fashionMnistSamples : ℕ := 400

/-- Unfolding lemma for `fashionMnistSamples`. -/
@[simp] theorem fashionMnistSamples_def : fashionMnistSamples = 400 := rfl

/-- Number of repeated inference trials `K = 1000` per sample in the Fashion-MNIST experiment. -/
def fashionMnistTrials : ℕ := 1000

/-- Unfolding lemma for `fashionMnistTrials`. -/
@[simp] theorem fashionMnistTrials_def : fashionMnistTrials = 1000 := rfl

/-- Reparameterization temperature `T = 11 / 10` (`1.1`) used in the Fashion-MNIST VAE
experiment. -/
noncomputable def fashionMnistTemp : ℝ := 11 / 10

/-- Unfolding lemma for `fashionMnistTemp`. -/
theorem fashionMnistTemp_def : fashionMnistTemp = 11 / 10 := rfl

/-- Normalized simplification lemma for `fashionMnistTemp`. -/
@[simp] theorem fashionMnistTemp_eq : fashionMnistTemp = 11 * (10 : ℝ)⁻¹ := by
  rw [fashionMnistTemp_def, div_eq_mul_inv]

/-- Concrete two-layer VAE decoder instantiation matching the Fashion-MNIST architecture
(`dLat = 20`, `dHid = 400`, `dIn = 784`). -/
noncomputable def fashionMnistDecoder : TwoLayerDecoder 20 400 784 where
  w1 := Matrix.of fun j l ↦ if j.1 = l.1 then (1 : ℝ) else 0
  b1 := (WithLp.equiv 2 (Fin 400 → ℝ)).symm fun j ↦ ((j.1 + 1 : ℕ) : ℝ)⁻¹
  w2 := Matrix.of fun i j ↦ if i.1 % 400 = j.1 then (20 : ℝ)⁻¹ else 0
  b2 := (WithLp.equiv 2 (Fin 784 → ℝ)).symm fun _ ↦ 0

/-- Unfolding lemma for `fashionMnistDecoder`. -/
theorem fashionMnistDecoder_def :
    fashionMnistDecoder =
      { w1 := Matrix.of fun j l ↦ if j.1 = l.1 then (1 : ℝ) else 0
        b1 := (WithLp.equiv 2 (Fin 400 → ℝ)).symm fun j ↦ ((j.1 + 1 : ℕ) : ℝ)⁻¹
        w2 := Matrix.of fun i j ↦ if i.1 % 400 = j.1 then (20 : ℝ)⁻¹ else 0
        b2 := (WithLp.equiv 2 (Fin 784 → ℝ)).symm fun _ ↦ 0 } := rfl

/-- First-layer weight projection of `fashionMnistDecoder`. -/
@[simp] theorem fashionMnistDecoder_w1 (j : Fin 400) (l : Fin 20) :
    fashionMnistDecoder.w1 j l = if j.1 = l.1 then (1 : ℝ) else 0 := rfl

/-- First-layer bias projection of `fashionMnistDecoder`. -/
@[simp] theorem fashionMnistDecoder_b1 (j : Fin 400) :
    fashionMnistDecoder.b1 j = ((j.1 + 1 : ℕ) : ℝ)⁻¹ := rfl

/-- Second-layer weight projection of `fashionMnistDecoder`. -/
@[simp] theorem fashionMnistDecoder_w2 (i : Fin 784) (j : Fin 400) :
    fashionMnistDecoder.w2 i j = if i.1 % 400 = j.1 then (20 : ℝ)⁻¹ else 0 := rfl

/-- Second-layer bias projection of `fashionMnistDecoder`. -/
@[simp] theorem fashionMnistDecoder_b2 (i : Fin 784) :
    fashionMnistDecoder.b2 i = 0 := rfl

/-- Rank-drop dimension comparison `fashionMnistSamples < fashionMnistTrials` (`400 < 1000`). -/
theorem fashionMnist_samples_lt_trials :
    fashionMnistSamples < fashionMnistTrials := by
  decide

/-- For any `400 × 1000` empirical reconstruction error matrix on the Fashion-MNIST benchmark,
the `1000 × 1000` trial error correlation matrix has rank strictly less than `1000` (at most `400`).
-/
theorem fashionMnist_errorCorrMatrix_rank_lt
    (E : Matrix (Fin fashionMnistSamples) (Fin fashionMnistTrials) ℝ) :
    Matrix.rank (errorCorrMatrix E) ≤ fashionMnistSamples ∧
      Matrix.rank (errorCorrMatrix E) < fashionMnistTrials :=
  ⟨errorCorrMatrix_rank_le E,
    lt_of_le_of_lt (errorCorrMatrix_rank_le E) fashionMnist_samples_lt_trials⟩

/-- Joint Fashion-MNIST VAE benchmark witness: on a binary half-image target `y₀ ∈ [0, 1]^784`,
unit-scale latent posterior `(0, 1)^20`, and standard latent noise `ε₀` at temperature
`T = 11 / 10`, `fashionMnistDecoder` produces valid pixel probabilities in `(0, 1)^784`,
non-negative ELBO loss, and rank-deficient (`≤ 400 < 1000`) empirical error correlation matrices. -/
theorem fashionMnist_vae_witness
    (E : Matrix (Fin fashionMnistSamples) (Fin fashionMnistTrials) ℝ) :
    let y₀ : EuclideanSpace ℝ (Fin fashionMnistDim) :=
      (WithLp.equiv 2 (Fin 784 → ℝ)).symm fun i ↦ if i.1 < 392 then (1 : ℝ) else 0
    let μ₀ : EuclideanSpace ℝ (Fin fashionMnistLatent) := 0
    let σ₀ : EuclideanSpace ℝ (Fin fashionMnistLatent) :=
      (WithLp.equiv 2 (Fin 20 → ℝ)).symm fun _ ↦ 1
    let ε₀ : EuclideanSpace ℝ (Fin fashionMnistLatent) :=
      (WithLp.equiv 2 (Fin 20 → ℝ)).symm fun j ↦ ((j.1 + 1 : ℕ) : ℝ)⁻¹
    let z₀ := reparamLatent fashionMnistTemp μ₀ σ₀ ε₀
    let yHat₀ := fashionMnistDecoder.eval z₀
    (∀ i, y₀ i ∈ Set.Icc 0 1) ∧
      (∀ i, yHat₀ i ∈ Set.Ioo 0 1) ∧
      0 ≤ vaeObjective y₀ yHat₀ μ₀ σ₀ ∧
      Matrix.rank (errorCorrMatrix E) ≤ fashionMnistSamples ∧
      Matrix.rank (errorCorrMatrix E) < fashionMnistTrials := by
  intro y₀ μ₀ σ₀ ε₀ z₀ yHat₀
  have hy₀ : ∀ i, y₀ i ∈ Set.Icc 0 1 := fun i ↦ by
    by_cases hi : i.1 < 392 <;> simp [y₀, hi]
  have hσ₀ : ∀ j, σ₀ j ≠ 0 := fun j ↦ by simp [σ₀]
  exact ⟨hy₀, fashionMnistDecoder.eval_mem_Ioo z₀,
    vaeObjective_decoder_nonneg fashionMnistDecoder fashionMnistTemp hy₀ μ₀ hσ₀ ε₀,
    (fashionMnist_errorCorrMatrix_rank_lt E).1,
    (fashionMnist_errorCorrMatrix_rank_lt E).2⟩

end Papers.arxiv_2410_16377
