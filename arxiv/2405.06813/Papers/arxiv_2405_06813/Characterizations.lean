module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingyang Zhang, "A note on distance
   variance for categorical variables", arXiv:2405.06813 (v1), https://arxiv.org/abs/2405.06813.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06813.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Geometric, Algebraic, and Kernel Characterizations of Categorical Distance Variance

This module formalizes the main positive characterization theorems of Qingyang Zhang,
*"A note on distance variance for categorical variables"* (`arXiv:2405.06813v1`):

- **Section 1 & Appendix — Categorical distance variance and kernel invariances**:
  Closed-form distance variance for arbitrary two-valued dissimilarities (`c₁` on the diagonal,
  `c₂` off the diagonal), equivalence up to a constant factor of Euclidean distance variance
  (Equation 1), $\alpha$-distance variance, and Gaussian-kernel distance variance, nonnegativity
  of $\mathcal{V}^2(X)$, and exact unbiasedness of the fourth-order U-statistic estimator
  `unbiasedDistanceVarianceSqEstimator` for sample size `n ≥ 4`.
- **Section 2.1 — Geometric characterization and generalized class $\Delta_g$**:
  Decomposition
  $\mathcal{V}^2(X) = 2 \sum_{k=1}^K \pi_k^2 \|\mathbf{Z}(k) - \mathbb{E}[\mathbf{Z}]\|_2^2$
  (Equation 2) and specialization of $\Delta_g(X, w, l, p)$ to squared distance variance, the
  Gini index, Tsallis entropy (including its limit $q \to 1$ to Shannon entropy), and discrete
  extropy.
- **Section 2.2 — Algebraic characterization and generalized class $\Delta_a$**:
  Interpretation of `oneHotCovMatrix` as the covariance matrix $V(\mathbf{Z})$, the Frobenius
  norm identity $\mathcal{V}(X) = \sqrt{2}\|V(\mathbf{Z})\|_2$ (Equation 3), closed-form
  expression for $\Delta_a(X, p) = \|V(\mathbf{Z})\|_p$, specializations at $p = 1$ (Equation 4)
  and $p = \infty$ (Equation 5), and embedding
  $\Delta_a^p(X, p) = \Delta_g(X, t \mapsto t^p, p, p)$.

## Main declarations

* `Papers.arxiv_2405_06813.oneHotVec_dist_eq`,
  `Papers.arxiv_2405_06813.generalDistanceVarianceSq_twoValued`,
  `Papers.arxiv_2405_06813.twoValuedDistanceVariance_eq`,
  `Papers.arxiv_2405_06813.distanceVariance_eq_closed_form`,
  `Papers.arxiv_2405_06813.pmfDistanceVariance_eq_closed_form`,
  `Papers.arxiv_2405_06813.alphaDistanceVariance_eq`,
  `Papers.arxiv_2405_06813.gaussianKernelDistanceVariance_eq`,
  `Papers.arxiv_2405_06813.unbiasedDistanceVarianceSqEstimator_isUnbiased`
* `Papers.arxiv_2405_06813.oneHotVec_sub_probCenter_norm_sq`,
  `Papers.arxiv_2405_06813.distanceVarianceSq_eq_geom`,
  `Papers.arxiv_2405_06813.distanceVarianceSq_nonneg`,
  `Papers.arxiv_2405_06813.geomSpread_p1_l1_eq`,
  `Papers.arxiv_2405_06813.geomSpread_sq_eq_half_distanceVarianceSq`,
  `Papers.arxiv_2405_06813.geomSpread_gini_eq`,
  `Papers.arxiv_2405_06813.geomSpread_tsallis_eq`,
  `Papers.arxiv_2405_06813.tendsto_tsallisEntropy_shannon`,
  `Papers.arxiv_2405_06813.geomSpread_extropy_eq`
* `Papers.arxiv_2405_06813.oneHotCovMatrix_eq_cov`,
  `Papers.arxiv_2405_06813.distanceVariance_eq_sqrt_two_frobenius`,
  `Papers.arxiv_2405_06813.algSpread_eq_closed_form`,
  `Papers.arxiv_2405_06813.algSpread_one_eq_two_gini`,
  `Papers.arxiv_2405_06813.matrixEntrySupNorm_oneHotCovMatrix`,
  `Papers.arxiv_2405_06813.algSpread_rpow_eq_geomSpread`

## Source correspondence

Read against `manuscript.tex` (`arXiv:2405.06813v1`):

* Section 1 (`manuscript.tex:69-91`) & Appendix (`manuscript.tex:270-286`):
  `oneHotVec_dist_eq`, `twoValuedDistance_expect_eq`, `twoValuedDistance_sq_expect_eq`,
  `twoValuedDistance_triple_expect_eq`, `generalDistanceVarianceSq_twoValued`,
  `twoValuedDistanceVariance_eq`, `distanceVariance_eq_closed_form`,
  `pmfDistanceVariance_eq_closed_form`, `alphaDistanceVariance_eq`,
  `gaussianKernelDistanceVariance_eq`, `unbiasedDistanceVarianceSqEstimator_isUnbiased`.
* Section 2.1 (`manuscript.tex:105-142`): `oneHotVec_sub_probCenter_norm_sq`,
  `distanceVarianceSq_eq_geom`, `distanceVarianceSq_nonneg`, `geomSpread_p1_l1_eq`,
  `geomSpread_sq_eq_half_distanceVarianceSq`, `geomSpread_gini_eq`, `geomSpread_tsallis_eq`,
  `tsallisEntropyInt_eq_tsallisEntropy`, `tendsto_tsallisEntropy_shannon`,
  `geomSpread_extropy_eq`.
* Section 2.2 (`manuscript.tex:144-179`): `oneHotCovMatrix_eq_cov`,
  `distanceVariance_eq_sqrt_two_frobenius`, `algSpread_eq_closed_form`,
  `algSpread_one_eq_two_gini`, `matrixEntrySupNorm_oneHotCovMatrix`,
  `algSpread_rpow_eq_geomSpread`.
-/

public section

open Finset Function
open scoped BigOperators

namespace Papers.arxiv_2405_06813

/-! ### 1. Categorical distance variance and kernel invariances -/

section Section1AndAppendix

variable {K : ℕ}

/-- Euclidean distance between distinct one-hot vectors in $\mathbb{R}^K$ is $\sqrt{2}$, and $0$
when the categories coincide. -/
theorem oneHotVec_dist_eq (k₁ k₂ : Fin K) :
    ‖oneHotVec k₁ - oneHotVec k₂‖ = if k₁ = k₂ then 0 else Real.sqrt 2 := by
  by_cases h : k₁ = k₂
  · subst h
    simp
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h), EuclideanSpace.norm_eq]
    congr 1
    have hterm : ∀ i : Fin K,
        ‖(oneHotVec k₁ - oneHotVec k₂) i‖ ^ 2 =
          (if i = k₁ then (1 : ℝ) else 0) + (if i = k₂ then (1 : ℝ) else 0) := by
      intro i
      rw [Real.norm_eq_abs, sq_abs]
      change ((oneHotVec k₁ : Fin K → ℝ) i - (oneHotVec k₂ : Fin K → ℝ) i) ^ 2 = _
      simp only [oneHotVec_apply]
      by_cases hi1 : i = k₁
      · subst hi1
        simp [h]
      · by_cases hi2 : i = k₂
        · subst hi2
          simp [hi1]
        · simp [hi1, hi2]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num

/-- Pairwise expectation $\mathbb{E}[d(X_1, X_2)]$ for a two-valued dissimilarity taking value
`c₁` on the diagonal and `c₂` off the diagonal. -/
theorem twoValuedDistance_expect_eq (c₁ c₂ : ℝ) {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) :
    (∑ k₁ : Fin K, ∑ k₂ : Fin K, π k₁ * π k₂ * twoValuedDistance c₁ c₂ k₁ k₂) =
      c₁ * (∑ k : Fin K, π k ^ 2) + c₂ * (1 - ∑ k : Fin K, π k ^ 2) := by
  have hsplit : ∀ k₁ k₂ : Fin K,
      π k₁ * π k₂ * twoValuedDistance c₁ c₂ k₁ k₂ =
        (if k₁ = k₂ then (c₁ - c₂) * π k₁ ^ 2 else 0) + c₂ * (π k₁ * π k₂) := by
    intro k₁ k₂
    rw [twoValuedDistance_apply]
    split_ifs with h
    · subst h; ring
    · ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum, ← Finset.sum_mul, hπ.sum_eq_one]
  ring

/-- Pairwise second moment $\mathbb{E}[d^2(X_1, X_2)]$ for a two-valued dissimilarity. -/
theorem twoValuedDistance_sq_expect_eq (c₁ c₂ : ℝ) {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) :
    (∑ k₁ : Fin K, ∑ k₂ : Fin K, π k₁ * π k₂ * (twoValuedDistance c₁ c₂ k₁ k₂) ^ 2) =
      c₁ ^ 2 * (∑ k : Fin K, π k ^ 2) + c₂ ^ 2 * (1 - ∑ k : Fin K, π k ^ 2) := by
  have hsq : ∀ k₁ k₂ : Fin K,
      (twoValuedDistance c₁ c₂ k₁ k₂) ^ 2 = twoValuedDistance (c₁ ^ 2) (c₂ ^ 2) k₁ k₂ := by
    intro k₁ k₂
    simp only [twoValuedDistance_apply]
    split_ifs <;> ring
  simp_rw [hsq]
  exact twoValuedDistance_expect_eq (c₁ ^ 2) (c₂ ^ 2) hπ

/-- Three-copy cross expectation $\mathbb{E}[d(X_1, X_2) d(X_1, X_3)]$ for a two-valued
dissimilarity. -/
theorem twoValuedDistance_triple_expect_eq (c₁ c₂ : ℝ) {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) :
    (∑ k₁ : Fin K, ∑ k₂ : Fin K, ∑ k₃ : Fin K,
      π k₁ * π k₂ * π k₃ * twoValuedDistance c₁ c₂ k₁ k₂ * twoValuedDistance c₁ c₂ k₁ k₃) =
      c₁ ^ 2 * (∑ k : Fin K, π k ^ 3) + c₂ ^ 2 * (∑ k : Fin K, π k * (1 - π k) ^ 2) +
        c₁ * c₂ * (1 - (∑ k : Fin K, π k ^ 3) - ∑ k : Fin K, π k * (1 - π k) ^ 2) := by
  have hrow : ∀ k : Fin K,
      (∑ k' : Fin K, π k' * twoValuedDistance c₁ c₂ k k') = c₁ * π k + c₂ * (1 - π k) := by
    intro k
    have hterm : ∀ k' : Fin K,
        π k' * twoValuedDistance c₁ c₂ k k' =
          (if k = k' then (c₁ - c₂) * π k else 0) + c₂ * π k' := by
      intro k'
      rw [twoValuedDistance_apply]
      split_ifs with h
      · subst h; ring
      · ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum, hπ.sum_eq_one]
    ring
  have hfactor : ∀ k₁ : Fin K,
      (∑ k₂ : Fin K, ∑ k₃ : Fin K,
        π k₁ * π k₂ * π k₃ * twoValuedDistance c₁ c₂ k₁ k₂ * twoValuedDistance c₁ c₂ k₁ k₃) =
        π k₁ * (c₁ * π k₁ + c₂ * (1 - π k₁)) ^ 2 := by
    intro k₁
    have hinner : ∀ k₂ : Fin K,
        (∑ k₃ : Fin K,
          π k₁ * π k₂ * π k₃ * twoValuedDistance c₁ c₂ k₁ k₂ *
            twoValuedDistance c₁ c₂ k₁ k₃) =
          (π k₁ * (π k₂ * twoValuedDistance c₁ c₂ k₁ k₂)) *
            (∑ k₃ : Fin K, π k₃ * twoValuedDistance c₁ c₂ k₁ k₃) := by
      intro k₂
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₃ _ ↦ by ring
    simp_rw [hinner, hrow, ← Finset.sum_mul, ← Finset.mul_sum, hrow]
    ring
  have hcross :
      1 - (∑ k : Fin K, π k ^ 3) - ∑ k : Fin K, π k * (1 - π k) ^ 2 =
        2 * ∑ k : Fin K, π k ^ 2 * (1 - π k) := by
    calc (1 : ℝ) - (∑ k : Fin K, π k ^ 3) - ∑ k : Fin K, π k * (1 - π k) ^ 2
        = (∑ k : Fin K, π k) - (∑ k : Fin K, π k ^ 3) -
            ∑ k : Fin K, π k * (1 - π k) ^ 2 := by rw [hπ.sum_eq_one]
      _ = ∑ k : Fin K, (π k - π k ^ 3 - π k * (1 - π k) ^ 2) := by
            simp_rw [← Finset.sum_sub_distrib]
      _ = 2 * ∑ k : Fin K, π k ^ 2 * (1 - π k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hlin : ∀ k : Fin K,
      π k * (c₁ * π k + c₂ * (1 - π k)) ^ 2 =
        c₁ ^ 2 * π k ^ 3 + c₂ ^ 2 * (π k * (1 - π k) ^ 2) +
          c₁ * c₂ * (2 * (π k ^ 2 * (1 - π k))) := fun k ↦ by ring
  simp_rw [hfactor, hlin, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcross]

/-- Squared categorical distance variance for an arbitrary two-valued dissimilarity. -/
theorem generalDistanceVarianceSq_twoValued (c₁ c₂ : ℝ) {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) :
    generalDistanceVarianceSq (twoValuedDistance c₁ c₂) π =
      (c₁ - c₂) ^ 2 * ((∑ k : Fin K, π k ^ 2) ^ 2 + ∑ k : Fin K, π k ^ 2 -
        2 * ∑ k : Fin K, π k ^ 3) := by
  rw [generalDistanceVarianceSq_def, twoValuedDistance_sq_expect_eq c₁ c₂ hπ,
    twoValuedDistance_expect_eq c₁ c₂ hπ, twoValuedDistance_triple_expect_eq c₁ c₂ hπ]
  have hsum3 : (∑ k : Fin K, π k * (1 - π k) ^ 2) =
      1 - 2 * (∑ k : Fin K, π k ^ 2) + ∑ k : Fin K, π k ^ 3 := by
    have hterm : ∀ k : Fin K, π k * (1 - π k) ^ 2 = π k - 2 * π k ^ 2 + π k ^ 3 := fun k ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hπ.sum_eq_one]
  rw [hsum3]
  ring

/-- Categorical distance variance for an arbitrary two-valued dissimilarity equals
`twoValuedDistanceVariance c₁ c₂ π`. -/
theorem twoValuedDistanceVariance_eq (c₁ c₂ : ℝ) {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) :
    generalDistanceVariance (twoValuedDistance c₁ c₂) π =
      twoValuedDistanceVariance c₁ c₂ π := by
  rw [generalDistanceVariance_def, generalDistanceVarianceSq_twoValued c₁ c₂ hπ,
    Real.sqrt_mul (sq_nonneg (c₁ - c₂)), Real.sqrt_sq_eq_abs, twoValuedDistanceVariance_def]

/-- Euclidean categorical distance variance agrees with the closed-form expression
$\mathcal{V}(X) = \sqrt{2}\bigl[(\sum_{k=1}^K \pi_k^2)^2 + \sum_{k=1}^K \pi_k^2 -
2\sum_{k=1}^K \pi_k^3\bigr]^{1/2}$. -/
theorem distanceVariance_eq_closed_form {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) :
    generalDistanceVariance (fun k₁ k₂ ↦ ‖oneHotVec k₁ - oneHotVec k₂‖) π =
      distanceVariance π := by
  have hd : (fun k₁ k₂ : Fin K ↦ ‖oneHotVec k₁ - oneHotVec k₂‖) =
      twoValuedDistance 0 (Real.sqrt 2) := by
    ext k₁ k₂
    rw [oneHotVec_dist_eq, twoValuedDistance_apply]
  rw [hd, twoValuedDistanceVariance_eq 0 (Real.sqrt 2) hπ, twoValuedDistanceVariance_def,
    zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg 2), ← Real.sqrt_mul (by positivity),
    distanceVariance_def, distanceVarianceSq_def]

/-- Categorical distance variance of a probability mass function `P : PMF (Fin K)` agrees with the
Euclidean one-hot distance variance evaluated on `P.toProbDist`. -/
theorem pmfDistanceVariance_eq_closed_form (P : PMF (Fin K)) :
    pmfDistanceVariance P =
      generalDistanceVariance (fun k₁ k₂ ↦ ‖oneHotVec k₁ - oneHotVec k₂‖) P.toProbDist := by
  rw [pmfDistanceVariance_def, ← distanceVariance_eq_closed_form P.isProbDist_toProbDist]

/-- Closed form for $\alpha$-distance variance $\mathcal{V}_\alpha(X)$. -/
theorem alphaDistanceVariance_eq (α : ℝ) {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) :
    alphaDistanceVariance α π =
      (2 : ℝ) ^ (α / 2) *
        Real.sqrt ((∑ k : Fin K, π k ^ 2) ^ 2 + ∑ k : Fin K, π k ^ 2 -
          2 * ∑ k : Fin K, π k ^ 3) := by
  rw [alphaDistanceVariance_def, twoValuedDistanceVariance_eq 0 ((2 : ℝ) ^ (α / 2)) hπ,
    twoValuedDistanceVariance_def, zero_sub, abs_neg,
    abs_of_pos (Real.rpow_pos_of_pos zero_lt_two (α / 2))]

/-- Closed form for Gaussian-kernel distance variance $\mathcal{V}_\kappa(X, \sigma^2)$ with
positive bandwidth `σSq > 0`. -/
theorem gaussianKernelDistanceVariance_eq {σSq : ℝ} (hσ : 0 < σSq) {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) :
    gaussianKernelDistanceVariance σSq π =
      (1 - Real.exp (-Real.sqrt 2 / σSq)) *
        Real.sqrt ((∑ k : Fin K, π k ^ 2) ^ 2 + ∑ k : Fin K, π k ^ 2 -
          2 * ∑ k : Fin K, π k ^ 3) := by
  rw [gaussianKernelDistanceVariance_def,
    twoValuedDistanceVariance_eq 1 (Real.exp (-Real.sqrt 2 / σSq)) hπ,
    twoValuedDistanceVariance_def]
  have hnonneg : 0 ≤ 1 - Real.exp (-Real.sqrt 2 / σSq) := by
    have hneg : -Real.sqrt 2 / σSq ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg 2)) hσ.le
    linarith [Real.exp_le_one_iff.mpr hneg]
  rw [abs_of_nonneg hnonneg]

private noncomputable def sampleWeight {n : ℕ} (π : Fin K → ℝ) (x : Fin n → Fin K) : ℝ :=
  ∏ i : Fin n, π (x i)

private lemma sampleWeight_apply {n : ℕ} (π : Fin K → ℝ) (x : Fin n → Fin K) :
    sampleWeight π x = ∏ i : Fin n, π (x i) :=
  rfl

private noncomputable def catCount {n : ℕ} (x : Fin n → Fin K) (k : Fin K) : ℝ :=
  ((Finset.univ.filter fun i : Fin n ↦ x i = k).card : ℝ)

private lemma catCount_eq_sum {n : ℕ} (x : Fin n → Fin K) (k : Fin K) :
    catCount x k = ∑ i : Fin n, if x i = k then (1 : ℝ) else 0 := by
  rw [catCount, Finset.sum_boole]

private lemma catCount_cons {n : ℕ} (y : Fin K) (x' : Fin n → Fin K) (k : Fin K) :
    catCount (Fin.cons y x') k = catCount x' k + if y = k then (1 : ℝ) else 0 := by
  rw [catCount_eq_sum, Fin.sum_univ_succ, Fin.cons_zero]
  simp_rw [Fin.cons_succ, ← catCount_eq_sum]
  ring

private lemma expect_cons {n : ℕ} (π : Fin K → ℝ) (f : (Fin (n + 1) → Fin K) → ℝ) :
    (∑ x : Fin (n + 1) → Fin K, sampleWeight π x * f x) =
      ∑ y : Fin K, π y * ∑ x' : Fin n → Fin K, sampleWeight π x' * f (Fin.cons y x') := by
  let e : (Fin (n + 1) → Fin K) ≃ Fin K × (Fin n → Fin K) :=
    { toFun := fun x ↦ (x 0, Fin.tail x)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := Fin.cons_self_tail
      right_inv := fun p ↦ Prod.ext rfl (Fin.tail_cons (α := fun _ ↦ Fin K) p.1 p.2) }
  rw [Fintype.sum_equiv e _
    (fun p ↦ sampleWeight π (Fin.cons p.1 p.2) * f (Fin.cons p.1 p.2))
    (fun x ↦ by dsimp [e]; rw [Fin.cons_self_tail]), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  have hw : sampleWeight π (Fin.cons y x') = π y * sampleWeight π x' := by
    rw [sampleWeight, Fin.prod_univ_succ, Fin.cons_zero]
    simp_rw [Fin.cons_succ, sampleWeight]
  rw [hw, mul_assoc]

private lemma sum_sampleWeight_mul_const_left {n : ℕ} (π : Fin K → ℝ) (c : ℝ)
    (f : (Fin n → Fin K) → ℝ) :
    (∑ x : Fin n → Fin K, sampleWeight π x * (c * f x)) =
      c * ∑ x : Fin n → Fin K, sampleWeight π x * f x := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

private lemma sum_pi_mul_ite_eq (π : Fin K → ℝ) (k : Fin K) (c : ℝ) :
    (∑ y : Fin K, π y * (if y = k then c else 0)) = π k * c := by
  have hterm : ∀ y : Fin K,
      π y * (if y = k then c else 0) = if y = k then π k * c else 0 := by
    intro y; by_cases hy : y = k <;> simp [hy]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma expect_const_one (n : ℕ) {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) :
    (∑ x : Fin n → Fin K, sampleWeight π x) = 1 := by
  induction n with
  | zero => simp [sampleWeight]
  | succ n ih =>
    have h := expect_cons π (fun _ : Fin (n + 1) → Fin K ↦ (1 : ℝ))
    simp only [mul_one] at h
    rw [h]
    simp_rw [ih, mul_one, hπ.sum_eq_one]

private lemma expect_catCount (n : ℕ) {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) (k : Fin K) :
    (∑ x : Fin n → Fin K, sampleWeight π x * catCount x k) = (n : ℝ) * π k := by
  induction n with
  | zero => simp [catCount]
  | succ n ih =>
    rw [expect_cons]
    have hstep : ∀ y : Fin K,
        (∑ x' : Fin n → Fin K, sampleWeight π x' * catCount (Fin.cons y x') k) =
          (n : ℝ) * π k + (if y = k then (1 : ℝ) else 0) := by
      intro y
      have hsum : ∀ x' : Fin n → Fin K,
          catCount (Fin.cons y x') k =
            catCount x' k + (if y = k then (1 : ℝ) else 0) * (1 : ℝ) := by
        intro x'; rw [catCount_cons, mul_one]
      simp_rw [hsum, mul_add, Finset.sum_add_distrib, sum_sampleWeight_mul_const_left, ih,
        mul_one, expect_const_one n hπ, mul_one]
    simp_rw [hstep, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hπ.sum_eq_one, one_mul,
      sum_pi_mul_ite_eq, mul_one, Nat.cast_succ]
    ring

private lemma expect_catCount_sq (n : ℕ) {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) (k : Fin K) :
    (∑ x : Fin n → Fin K, sampleWeight π x * catCount x k ^ 2) =
      (n : ℝ) * π k + (n : ℝ) * ((n : ℝ) - 1) * π k ^ 2 := by
  induction n with
  | zero => simp [catCount]
  | succ n ih =>
    rw [expect_cons]
    have hstep : ∀ y : Fin K,
        (∑ x' : Fin n → Fin K, sampleWeight π x' * catCount (Fin.cons y x') k ^ 2) =
          ((n : ℝ) * π k + (n : ℝ) * ((n : ℝ) - 1) * π k ^ 2) +
            (if y = k then 2 * ((n : ℝ) * π k) + 1 else 0) := by
      intro y
      have hsq : ∀ x' : Fin n → Fin K,
          catCount (Fin.cons y x') k ^ 2 =
            catCount x' k ^ 2 +
              (if y = k then (2 : ℝ) else 0) * catCount x' k +
              (if y = k then (1 : ℝ) else 0) * (1 : ℝ) := by
        intro x'; rw [catCount_cons]; by_cases hy : y = k <;> simp [hy]; ring
      simp_rw [hsq, mul_add, Finset.sum_add_distrib, sum_sampleWeight_mul_const_left, ih,
        expect_catCount n hπ k, mul_one, expect_const_one n hπ, mul_one]
      by_cases hy : y = k <;> simp [hy]
      ring
    simp_rw [hstep, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hπ.sum_eq_one, one_mul,
      sum_pi_mul_ite_eq, Nat.cast_succ]
    ring

private lemma expect_catCount_cube (n : ℕ) {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) (k : Fin K) :
    (∑ x : Fin n → Fin K, sampleWeight π x * catCount x k ^ 3) =
      (n : ℝ) * π k + 3 * (n : ℝ) * ((n : ℝ) - 1) * π k ^ 2 +
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * π k ^ 3 := by
  induction n with
  | zero => simp [catCount]
  | succ n ih =>
    rw [expect_cons]
    have hstep : ∀ y : Fin K,
        (∑ x' : Fin n → Fin K, sampleWeight π x' * catCount (Fin.cons y x') k ^ 3) =
          ((n : ℝ) * π k + 3 * (n : ℝ) * ((n : ℝ) - 1) * π k ^ 2 +
            (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * π k ^ 3) +
            (if y = k then
              3 * ((n : ℝ) * π k + (n : ℝ) * ((n : ℝ) - 1) * π k ^ 2) + 3 * ((n : ℝ) * π k) + 1
             else 0) := by
      intro y
      have hcube : ∀ x' : Fin n → Fin K,
          catCount (Fin.cons y x') k ^ 3 =
            catCount x' k ^ 3 +
              (if y = k then (3 : ℝ) else 0) * catCount x' k ^ 2 +
              (if y = k then (3 : ℝ) else 0) * catCount x' k +
              (if y = k then (1 : ℝ) else 0) * (1 : ℝ) := by
        intro x'; rw [catCount_cons]; by_cases hy : y = k <;> simp [hy]; ring
      simp_rw [hcube, mul_add, Finset.sum_add_distrib, sum_sampleWeight_mul_const_left, ih,
        expect_catCount_sq n hπ k, expect_catCount n hπ k, mul_one, expect_const_one n hπ,
        mul_one]
      by_cases hy : y = k <;> simp [hy]
      ring
    simp_rw [hstep, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hπ.sum_eq_one, one_mul,
      sum_pi_mul_ite_eq, Nat.cast_succ]
    ring

private lemma expect_catCount_mul (n : ℕ) {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) (k₁ k₂ : Fin K) :
    (∑ x : Fin n → Fin K, sampleWeight π x * (catCount x k₁ * catCount x k₂)) =
      (if k₁ = k₂ then (n : ℝ) * π k₁ else 0) + (n : ℝ) * ((n : ℝ) - 1) * π k₁ * π k₂ := by
  induction n with
  | zero => simp [catCount]
  | succ n ih =>
    rw [expect_cons]
    have hstep : ∀ y : Fin K,
        (∑ x' : Fin n → Fin K,
          sampleWeight π x' * (catCount (Fin.cons y x') k₁ * catCount (Fin.cons y x') k₂)) =
          ((if k₁ = k₂ then (n : ℝ) * π k₁ else 0) +
            (n : ℝ) * ((n : ℝ) - 1) * π k₁ * π k₂) +
            (if y = k₁ then (n : ℝ) * π k₂ else 0) +
            (if y = k₂ then (n : ℝ) * π k₁ else 0) +
            (if y = k₁ ∧ y = k₂ then (1 : ℝ) else 0) := by
      intro y
      have hmul : ∀ x' : Fin n → Fin K,
          catCount (Fin.cons y x') k₁ * catCount (Fin.cons y x') k₂ =
            catCount x' k₁ * catCount x' k₂ +
              (if y = k₁ then (1 : ℝ) else 0) * catCount x' k₂ +
              (if y = k₂ then (1 : ℝ) else 0) * catCount x' k₁ +
              (if y = k₁ ∧ y = k₂ then (1 : ℝ) else 0) * (1 : ℝ) := by
        intro x'
        rw [catCount_cons, catCount_cons]
        by_cases h1 : y = k₁
        · subst h1
          by_cases h2 : y = k₂
          · subst h2; simp; ring
          · simp [h2]; ring
        · by_cases h2 : y = k₂
          · subst h2; simp [h1]; ring
          · simp [h1, h2]
      simp_rw [hmul, mul_add, Finset.sum_add_distrib, sum_sampleWeight_mul_const_left, ih,
        expect_catCount n hπ, mul_one, expect_const_one n hπ, mul_one]
      by_cases h1 : y = k₁
      · subst h1
        by_cases h2 : y = k₂
        · subst h2; simp
        · simp [h2]
      · by_cases h2 : y = k₂
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp_rw [hstep, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hπ.sum_eq_one, one_mul,
      sum_pi_mul_ite_eq]
    have hdiag : (∑ y : Fin K, π y * if y = k₁ ∧ y = k₂ then (1 : ℝ) else 0) =
        if k₁ = k₂ then π k₁ else 0 := by
      by_cases hk : k₁ = k₂
      · subst hk
        simp only [and_self, ite_true]
        rw [sum_pi_mul_ite_eq, mul_one]
      · have h0 : ∀ y : Fin K, ¬(y = k₁ ∧ y = k₂) := fun y ⟨h1, h2⟩ ↦ hk (h1.symm.trans h2)
        simp [hk, h0]
    rw [hdiag, Nat.cast_succ]
    split_ifs <;> ring

private lemma expect_sum_catCount_sq (n : ℕ) {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) :
    (∑ x : Fin n → Fin K, sampleWeight π x * ∑ k : Fin K, catCount x k ^ 2) =
      (n : ℝ) + (n : ℝ) * ((n : ℝ) - 1) * ∑ k : Fin K, π k ^ 2 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [expect_catCount_sq n hπ, Finset.sum_add_distrib, ← Finset.mul_sum, hπ.sum_eq_one,
    mul_one]

private lemma expect_sum_catCount_cube (n : ℕ) {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) :
    (∑ x : Fin n → Fin K, sampleWeight π x * ∑ k : Fin K, catCount x k ^ 3) =
      (n : ℝ) + 3 * (n : ℝ) * ((n : ℝ) - 1) * (∑ k : Fin K, π k ^ 2) +
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ∑ k : Fin K, π k ^ 3 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [expect_catCount_cube n hπ, Finset.sum_add_distrib, ← Finset.mul_sum, hπ.sum_eq_one,
    mul_one]

private lemma sum_catCount_sq_cons {n : ℕ} (y : Fin K) (x' : Fin n → Fin K) :
    (∑ j : Fin K, catCount (Fin.cons y x') j ^ 2) =
      (∑ j : Fin K, catCount x' j ^ 2) + 2 * catCount x' y + 1 := by
  have hterm : ∀ j : Fin K,
      catCount (Fin.cons y x') j ^ 2 =
        catCount x' j ^ 2 + (if y = j then 2 * catCount x' j + 1 else 0) := by
    intro j; rw [catCount_cons]; by_cases hy : y = j <;> simp [hy]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

private lemma expect_sum_catCount_sq_mul (n : ℕ) {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) (k : Fin K) :
    (∑ x : Fin n → Fin K,
      sampleWeight π x * ((∑ j : Fin K, catCount x j ^ 2) * catCount x k)) =
      π k * ((n : ℝ) ^ 2 + 2 * (n : ℝ) * ((n : ℝ) - 1) * π k +
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ∑ j : Fin K, π j ^ 2) := by
  induction n with
  | zero => simp [catCount]
  | succ n ih =>
    rw [expect_cons]
    have hstep : ∀ y : Fin K,
        (∑ x' : Fin n → Fin K,
          sampleWeight π x' *
            ((∑ j : Fin K, catCount (Fin.cons y x') j ^ 2) * catCount (Fin.cons y x') k)) =
          π k * ((n : ℝ) ^ 2 + 2 * (n : ℝ) * ((n : ℝ) - 1) * π k +
            (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ∑ j : Fin K, π j ^ 2) +
            (if y = k then 2 * (n : ℝ) * π k else 0) +
            (2 * (n : ℝ) * ((n : ℝ) - 1) * π k) * π y +
            (n : ℝ) * π k +
            (if y = k then
              (n : ℝ) + (n : ℝ) * ((n : ℝ) - 1) * (∑ j : Fin K, π j ^ 2) + 2 * ((n : ℝ) * π k) + 1
             else 0) := by
      intro y
      have hprod : ∀ x' : Fin n → Fin K,
          (∑ j : Fin K, catCount (Fin.cons y x') j ^ 2) * catCount (Fin.cons y x') k =
            (∑ j : Fin K, catCount x' j ^ 2) * catCount x' k +
              (2 : ℝ) * (catCount x' y * catCount x' k) + catCount x' k +
              (if y = k then (1 : ℝ) else 0) * (∑ j : Fin K, catCount x' j ^ 2) +
              (if y = k then (2 : ℝ) else 0) * catCount x' k +
              (if y = k then (1 : ℝ) else 0) * (1 : ℝ) := by
        intro x'
        rw [sum_catCount_sq_cons y x', catCount_cons]
        by_cases hy : y = k
        · subst hy; simp; ring
        · simp [hy]; ring
      simp_rw [hprod, mul_add, Finset.sum_add_distrib, sum_sampleWeight_mul_const_left, ih,
        expect_catCount_mul n hπ y k, expect_catCount n hπ k, expect_sum_catCount_sq n hπ,
        mul_one, expect_const_one n hπ, mul_one]
      by_cases hy : y = k
      · subst hy; simp; ring
      · simp [hy]; ring
    have hpow : ∀ y : Fin K,
        π y * ((2 * (n : ℝ) * ((n : ℝ) - 1) * π k) * π y) =
          (2 * (n : ℝ) * ((n : ℝ) - 1) * π k) * π y ^ 2 := fun y ↦ by ring
    simp_rw [hstep, mul_add, hpow, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      hπ.sum_eq_one, one_mul, sum_pi_mul_ite_eq, Nat.cast_succ]
    ring

private lemma expect_sum_catCount_sq_sq (n : ℕ) {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) :
    (∑ x : Fin n → Fin K, sampleWeight π x * (∑ k : Fin K, catCount x k ^ 2) ^ 2) =
      (n : ℝ) ^ 2 + 2 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1) * (∑ k : Fin K, π k ^ 2) +
        4 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (∑ k : Fin K, π k ^ 3) +
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (∑ k : Fin K, π k ^ 2) ^ 2 := by
  induction n with
  | zero => simp [catCount]
  | succ n ih =>
    rw [expect_cons]
    have hstep : ∀ y : Fin K,
        (∑ x' : Fin n → Fin K,
          sampleWeight π x' * (∑ k : Fin K, catCount (Fin.cons y x') k ^ 2) ^ 2) =
          ((n : ℝ) ^ 2 + 2 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1) * (∑ k : Fin K, π k ^ 2) +
            4 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (∑ k : Fin K, π k ^ 3) +
            (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
              (∑ k : Fin K, π k ^ 2) ^ 2) +
            2 * ((n : ℝ) + (n : ℝ) * ((n : ℝ) - 1) * ∑ k : Fin K, π k ^ 2) + 1 +
            4 * (π y * ((n : ℝ) ^ 2 + 2 * (n : ℝ) * ((n : ℝ) - 1) * π y +
              (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ∑ j : Fin K, π j ^ 2)) +
            4 * ((n : ℝ) * π y + (n : ℝ) * ((n : ℝ) - 1) * π y ^ 2) +
            4 * ((n : ℝ) * π y) := by
      intro y
      have hsq_exp : ∀ x' : Fin n → Fin K,
          (∑ k : Fin K, catCount (Fin.cons y x') k ^ 2) ^ 2 =
            (∑ k : Fin K, catCount x' k ^ 2) ^ 2 +
              2 * (∑ k : Fin K, catCount x' k ^ 2) + 1 +
              4 * ((∑ k : Fin K, catCount x' k ^ 2) * catCount x' y) +
              4 * catCount x' y ^ 2 + 4 * catCount x' y := by
        intro x'
        rw [sum_catCount_sq_cons y x']
        ring
      simp_rw [hsq_exp, mul_add, Finset.sum_add_distrib, mul_one,
        sum_sampleWeight_mul_const_left, ih, expect_sum_catCount_sq n hπ, expect_const_one n hπ,
        expect_sum_catCount_sq_mul n hπ y, expect_catCount_sq n hπ y, expect_catCount n hπ y]
      ring
    have hterm : ∀ y : Fin K,
        π y * (((n : ℝ) ^ 2 + 2 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1) *
            (∑ k : Fin K, π k ^ 2) +
            4 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (∑ k : Fin K, π k ^ 3) +
            (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
              (∑ k : Fin K, π k ^ 2) ^ 2) +
            2 * ((n : ℝ) + (n : ℝ) * ((n : ℝ) - 1) * ∑ k : Fin K, π k ^ 2) + 1 +
            4 * (π y * ((n : ℝ) ^ 2 + 2 * (n : ℝ) * ((n : ℝ) - 1) * π y +
              (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ∑ j : Fin K, π j ^ 2)) +
            4 * ((n : ℝ) * π y + (n : ℝ) * ((n : ℝ) - 1) * π y ^ 2) +
            4 * ((n : ℝ) * π y)) =
          π y * ((n : ℝ) ^ 2 + 2 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1) *
              (∑ k : Fin K, π k ^ 2) +
              4 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (∑ k : Fin K, π k ^ 3) +
              (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
                (∑ k : Fin K, π k ^ 2) ^ 2 +
              2 * ((n : ℝ) + (n : ℝ) * ((n : ℝ) - 1) * ∑ k : Fin K, π k ^ 2) + 1) +
            π y ^ 2 * (4 * (n : ℝ) ^ 2 + 8 * (n : ℝ) +
              4 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (∑ j : Fin K, π j ^ 2)) +
            π y ^ 3 * (12 * (n : ℝ) * ((n : ℝ) - 1)) := by
      intro y; ring
    simp_rw [hstep, hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hπ.sum_eq_one, one_mul,
      Nat.cast_succ]
    ring

/-- Exact unbiasedness of the fourth-order U-statistic estimator
`unbiasedDistanceVarianceSqEstimator` for sample size `n ≥ 4`:
$\mathbb{E}[\widehat{\mathcal{V}^2(X)}] = \mathcal{V}^2(X)$ under multinomial sampling of size
`n`. -/
theorem unbiasedDistanceVarianceSqEstimator_isUnbiased {n : ℕ} (hn : 4 ≤ n) {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) :
    (∑ x : Fin n → Fin K, (∏ i : Fin n, π (x i)) *
      unbiasedDistanceVarianceSqEstimator n
        (fun k ↦ ((Finset.univ.filter fun i : Fin n ↦ x i = k).card : ℝ) / (n : ℝ))) =
      distanceVarianceSq π := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn3 : (n : ℝ) - 3 ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hest : ∀ x : Fin n → Fin K,
      unbiasedDistanceVarianceSqEstimator n
        (fun k ↦ ((Finset.univ.filter fun i : Fin n ↦ x i = k).card : ℝ) / (n : ℝ)) =
        2 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) *
          (-(n : ℝ) ^ 2 * ((n : ℝ) - 2) +
            ((n : ℝ) ^ 2 - (n : ℝ) - 2) * (∑ k : Fin K, catCount x k ^ 2) -
            2 * ((n : ℝ) - 1) * (∑ k : Fin K, catCount x k ^ 3) +
            (∑ k : Fin K, catCount x k ^ 2) ^ 2) := by
    intro x
    rw [unbiasedDistanceVarianceSqEstimator_def]
    have hs2 :
        (∑ k : Fin K,
          (((Finset.univ.filter fun i : Fin n ↦ x i = k).card : ℝ) / (n : ℝ)) ^ 2) =
          (∑ k : Fin K, catCount x k ^ 2) / (n : ℝ) ^ 2 := by
      simp_rw [catCount, div_pow, ← Finset.sum_div]
    have hs3 :
        (∑ k : Fin K,
          (((Finset.univ.filter fun i : Fin n ↦ x i = k).card : ℝ) / (n : ℝ)) ^ 3) =
          (∑ k : Fin K, catCount x k ^ 3) / (n : ℝ) ^ 3 := by
      simp_rw [catCount, div_pow, ← Finset.sum_div]
    rw [hs2, hs3]
    field_simp [hn_ne, hn1, hn2, hn3]
    ring
  simp_rw [hest, ← sampleWeight_apply]
  have hfactor : ∀ x : Fin n → Fin K,
      sampleWeight π x *
        (2 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) *
          (-(n : ℝ) ^ 2 * ((n : ℝ) - 2) +
            ((n : ℝ) ^ 2 - (n : ℝ) - 2) * (∑ k : Fin K, catCount x k ^ 2) -
            2 * ((n : ℝ) - 1) * (∑ k : Fin K, catCount x k ^ 3) +
            (∑ k : Fin K, catCount x k ^ 2) ^ 2)) =
        2 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) *
          ((-(n : ℝ) ^ 2 * ((n : ℝ) - 2)) * sampleWeight π x +
            ((n : ℝ) ^ 2 - (n : ℝ) - 2) * (sampleWeight π x * ∑ k : Fin K, catCount x k ^ 2) -
            2 * ((n : ℝ) - 1) * (sampleWeight π x * ∑ k : Fin K, catCount x k ^ 3) +
            sampleWeight π x * (∑ k : Fin K, catCount x k ^ 2) ^ 2) := by
    intro x; ring
  simp_rw [hfactor, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [expect_const_one n hπ, expect_sum_catCount_sq n hπ, expect_sum_catCount_cube n hπ,
    expect_sum_catCount_sq_sq n hπ, distanceVarianceSq_def]
  field_simp [hn_ne, hn1, hn2, hn3]
  ring

end Section1AndAppendix

/-! ### 2. Geometric characterization and generalized class $\Delta_g$ -/

section GeometricChar

variable {K : ℕ}

/-- Squared Euclidean distance from one-hot vertex $\mathbf{Z}(k)$ to the probability center
$\mathbb{E}[\mathbf{Z}] = \pi$. -/
theorem oneHotVec_sub_probCenter_norm_sq (π : Fin K → ℝ) (k : Fin K) :
    ‖oneHotVec k - probCenter π‖ ^ 2 = (1 - π k) ^ 2 + ∑ k' ∈ univ.erase k, π k' ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    ← Finset.add_sum_erase univ _ (Finset.mem_univ k)]
  congr 1
  · rw [Real.norm_eq_abs, sq_abs]
    change ((oneHotVec k : Fin K → ℝ) k - (probCenter π : Fin K → ℝ) k) ^ 2 = _
    simp
  · refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hne : k' ≠ k := Finset.ne_of_mem_erase hk'
    rw [Real.norm_eq_abs, sq_abs]
    change ((oneHotVec k : Fin K → ℝ) k' - (probCenter π : Fin K → ℝ) k') ^ 2 = _
    simp [hne]

/-- Squared categorical distance variance as a weighted sum of squared Euclidean distances from
each one-hot vertex $\mathbf{Z}(k)$ to the probability center $\mathbb{E}[\mathbf{Z}]$. -/
theorem distanceVarianceSq_eq_geom (π : Fin K → ℝ) :
    distanceVarianceSq π = 2 * ∑ k : Fin K, π k ^ 2 * ‖oneHotVec k - probCenter π‖ ^ 2 := by
  simp_rw [oneHotVec_sub_probCenter_norm_sq]
  have hsum : ∀ k : Fin K,
      (1 - π k) ^ 2 + ∑ k' ∈ univ.erase k, π k' ^ 2 =
        (1 - π k) ^ 2 + (∑ k' : Fin K, π k' ^ 2) - π k ^ 2 := by
    intro k
    have herase := Finset.add_sum_erase univ (fun k' : Fin K ↦ π k' ^ 2) (Finset.mem_univ k)
    linarith
  simp_rw [hsum]
  have hexpand : ∀ k : Fin K,
      π k ^ 2 * ((1 - π k) ^ 2 + (∑ k' : Fin K, π k' ^ 2) - π k ^ 2) =
        π k ^ 2 - 2 * π k ^ 3 + π k ^ 2 * (∑ k' : Fin K, π k' ^ 2) := fun k ↦ by ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  rw [distanceVarianceSq_def]
  ring

/-- Nonnegativity of squared categorical distance variance $\mathcal{V}^2(X) \ge 0$, immediate
from the geometric sum-of-squares decomposition (`distanceVarianceSq_eq_geom`). -/
theorem distanceVarianceSq_nonneg (π : Fin K → ℝ) :
    0 ≤ distanceVarianceSq π := by
  rw [distanceVarianceSq_eq_geom]
  exact mul_nonneg zero_le_two
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Evaluation of $\Delta_g(X, w, l = 1, p = 1)$ on a probability distribution. -/
theorem geomSpread_p1_l1_eq (w : ℝ → ℝ) {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) :
    geomSpread w 1 1 π = 2 * ∑ k : Fin K, w (π k) * (1 - π k) := by
  rw [geomSpread_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : |1 - π k| = 1 - π k := abs_of_nonneg (sub_nonneg.mpr (hπ.le_one k))
  have h2 : ∑ k' ∈ univ.erase k, |π k'| = ∑ k' ∈ univ.erase k, π k' :=
    Finset.sum_congr rfl fun k' _ ↦ abs_of_nonneg (hπ.nonneg k')
  have h3 : ∑ k' ∈ univ.erase k, π k' = 1 - π k := by
    have herase := Finset.add_sum_erase univ π (Finset.mem_univ k)
    linarith [hπ.sum_eq_one]
  simp only [Real.rpow_one, div_one, h1, h2, h3]
  ring

/-- Specialization of $\Delta_g$ at $p = 2$, $l = 2$, $w(t) = t^2$ to half the squared
categorical distance variance. -/
theorem geomSpread_sq_eq_half_distanceVarianceSq (π : Fin K → ℝ) :
    geomSpread (fun t ↦ t ^ 2) 2 2 π = distanceVarianceSq π / 2 := by
  rw [geomSpread_def, distanceVarianceSq_eq_geom]
  have hterm : ∀ k : Fin K,
      π k ^ 2 *
        ((|1 - π k| ^ (2 : ℝ) + ∑ k' ∈ univ.erase k, |π k'| ^ (2 : ℝ)) ^
          (1 / (2 : ℝ))) ^ (2 : ℝ) =
        π k ^ 2 * ‖oneHotVec k - probCenter π‖ ^ 2 := by
    intro k
    congr 1
    have hsq1 : |1 - π k| ^ (2 : ℝ) = (1 - π k) ^ 2 := by norm_cast; exact sq_abs _
    have hsq2 : ∑ k' ∈ univ.erase k, |π k'| ^ (2 : ℝ) = ∑ k' ∈ univ.erase k, π k' ^ 2 :=
      Finset.sum_congr rfl fun k' _ ↦ by norm_cast; exact sq_abs _
    rw [hsq1, hsq2, ← oneHotVec_sub_probCenter_norm_sq]
    have hnonneg : 0 ≤ ‖oneHotVec k - probCenter π‖ ^ 2 := sq_nonneg _
    rw [← Real.rpow_mul hnonneg, one_div_mul_cancel two_ne_zero, Real.rpow_one]
  simp_rw [hterm]
  ring

/-- Specialization of $\Delta_g$ at $p = 1$, $l = 1$ to the Gini index:
$w(t) = t$ yields $2 G(X)$, $w(t) = t/2$ yields $G(X)$, and $w(t) = 1 + t$ yields
$2(K - 1 + G(X))$. -/
theorem geomSpread_gini_eq {π : Fin K → ℝ} (hπ : ProbabilityTheory.IsProbDist π) :
    geomSpread (fun t ↦ t) 1 1 π = 2 * giniIndex π ∧
      geomSpread (fun t ↦ t / 2) 1 1 π = giniIndex π ∧
      geomSpread (fun t ↦ 1 + t) 1 1 π = 2 * ((K : ℝ) - 1 + giniIndex π) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [geomSpread_p1_l1_eq _ hπ, giniIndex_def]
    have hterm : ∀ k : Fin K, π k * (1 - π k) = π k - π k ^ 2 := fun k ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, hπ.sum_eq_one]
  · rw [geomSpread_p1_l1_eq _ hπ, giniIndex_def]
    have hterm : ∀ k : Fin K, (π k / 2) * (1 - π k) = (π k - π k ^ 2) / 2 := fun k ↦ by ring
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, hπ.sum_eq_one]
    ring
  · rw [geomSpread_p1_l1_eq _ hπ, giniIndex_def]
    have hterm : ∀ k : Fin K, (1 + π k) * (1 - π k) = 1 - π k ^ 2 := fun k ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    ring

/-- Specialization of $\Delta_g$ at $p = 1$, $l = 1$ to Tsallis entropy $H_m(X)$ of integer
order $m > 1$: $w(t) = \frac{1}{m-1}\sum_{q=0}^{m-1} t^q$ yields
$2 H_m(X) + \frac{2(K - 1)}{m - 1}$, while $w(t) = \frac{1}{2(m-1)}\sum_{q=1}^{m-1} t^q$ yields
$H_m(X)$ exactly. -/
theorem geomSpread_tsallis_eq {m : ℕ} (hm : 1 < m) {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) :
    geomSpread (fun t ↦ (∑ q ∈ Finset.range m, t ^ q) / ((m : ℝ) - 1)) 1 1 π =
        2 * tsallisEntropyInt m π + 2 * ((K : ℝ) - 1) / ((m : ℝ) - 1) ∧
      geomSpread (fun t ↦ (∑ q ∈ Finset.Ico 1 m, t ^ q) / (2 * ((m : ℝ) - 1))) 1 1 π =
        tsallisEntropyInt m π := by
  have hm_ne : (m : ℝ) - 1 ≠ 0 := by
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    linarith
  refine ⟨?_, ?_⟩
  · rw [geomSpread_p1_l1_eq _ hπ, tsallisEntropyInt_def]
    have hterm : ∀ k : Fin K,
        ((∑ q ∈ Finset.range m, (π k) ^ q) / ((m : ℝ) - 1)) * (1 - π k) =
          (1 - (π k) ^ m) / ((m : ℝ) - 1) := by
      intro k
      rw [div_mul_eq_mul_div, geom_sum_mul_neg]
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hm_ne]
    ring
  · rw [geomSpread_p1_l1_eq _ hπ, tsallisEntropyInt_def]
    have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext q
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hterm : ∀ k : Fin K,
        ((∑ q ∈ Finset.Ico 1 m, (π k) ^ q) / (2 * ((m : ℝ) - 1))) * (1 - π k) =
          (π k - (π k) ^ m) / (2 * ((m : ℝ) - 1)) := by
      intro k
      have hico : ∑ q ∈ Finset.Ico 1 m, (π k) ^ q = (∑ q ∈ Finset.range m, (π k) ^ q) - 1 := by
        rw [hrange, Finset.sum_insert (by simp)]
        simp
      rw [hico, div_mul_eq_mul_div]
      congr 1
      have hgeom := geom_sum_mul_neg (π k) m
      linarith
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, hπ.sum_eq_one]
    field_simp [hm_ne]

/-- Agreement of integer-order `tsallisEntropyInt m π` (`m > 1`) with
`InformationTheory.tsallisEntropy (m : ℝ) π`. -/
theorem tsallisEntropyInt_eq_tsallisEntropy {m : ℕ} (hm : 1 < m) (π : Fin K → ℝ) :
    tsallisEntropyInt m π = InformationTheory.tsallisEntropy (m : ℝ) π := by
  have hm_ne : (m : ℝ) ≠ 1 := by exact_mod_cast hm.ne'
  rw [tsallisEntropyInt_def, InformationTheory.tsallisEntropy_of_ne_one hm_ne]
  simp [Real.rpow_natCast]

/-- Limit of Tsallis entropy as order $q \to 1$ equals Shannon entropy. -/
theorem tendsto_tsallisEntropy_shannon {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) :
    Filter.Tendsto (fun q : ℝ ↦ InformationTheory.tsallisEntropy q π) (nhds 1)
      (nhds (shannonEntropy π)) := by
  rw [shannonEntropy_def]
  exact InformationTheory.tendsto_tsallisEntropy_one hπ

/-- Specialization of $\Delta_g$ at $p = 1$, $l = 1$ to discrete extropy $J(X)$. -/
theorem geomSpread_extropy_eq {π : Fin K → ℝ} (hπ : ProbabilityTheory.IsProbDist π) :
    geomSpread (fun t ↦ -Real.log (1 - t)) 1 1 π = 2 * finiteExtropy π ∧
      geomSpread (fun t ↦ -(1 / 2 : ℝ) * Real.log (1 - t)) 1 1 π = finiteExtropy π := by
  refine ⟨?_, ?_⟩
  · rw [geomSpread_p1_l1_eq _ hπ, finiteExtropy_def]
    have hterm : ∀ k : Fin K,
        -Real.log (1 - π k) * (1 - π k) = -((1 - π k) * Real.log (1 - π k)) :=
      fun k ↦ by ring
    simp_rw [hterm, Finset.sum_neg_distrib]
  · rw [geomSpread_p1_l1_eq _ hπ, finiteExtropy_def]
    have hterm : ∀ k : Fin K,
        -(1 / 2 : ℝ) * Real.log (1 - π k) * (1 - π k) =
          -(1 / 2 : ℝ) * ((1 - π k) * Real.log (1 - π k)) := fun k ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum]
    ring

end GeometricChar

/-! ### 3. Algebraic characterization and generalized class $\Delta_a$ -/

section AlgebraicChar

variable {K : ℕ}

/-- Entry $(k, k')$ of `oneHotCovMatrix π` equals the population covariance
$\mathbb{E}[(Z_k - \pi_k)(Z_{k'} - \pi_{k'})]$ of the one-hot representation $\mathbf{Z}$. -/
theorem oneHotCovMatrix_eq_cov {π : Fin K → ℝ} (hπ : ProbabilityTheory.IsProbDist π)
    (k k' : Fin K) :
    oneHotCovMatrix π k k' =
      ∑ j : Fin K, π j * (((oneHotVec j : Fin K → ℝ) k - π k) *
        ((oneHotVec j : Fin K → ℝ) k' - π k')) := by
  have hexpand : ∀ j : Fin K,
      π j * (((oneHotVec j : Fin K → ℝ) k - π k) * ((oneHotVec j : Fin K → ℝ) k' - π k')) =
        (if k = j ∧ k' = j then π j else 0) -
          (if k' = j then π k * π j else 0) -
          (if k = j then π j * π k' else 0) +
          π j * (π k * π k') := by
    intro j
    simp only [oneHotVec_apply]
    by_cases h1 : k = j <;> by_cases h2 : k' = j <;> simp [h1, h2] <;> ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hπ.sum_eq_one]
  have hs2 : (∑ j : Fin K, if k' = j then π k * π j else 0) = π k * π k' := by
    simp
  have hs3 : (∑ j : Fin K, if k = j then π j * π k' else 0) = π k * π k' := by
    simp
  rw [hs2, hs3, oneHotCovMatrix_apply]
  by_cases hkk' : k = k'
  · subst hkk'
    simp only [and_self, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  · have hfalse : ∀ j : Fin K, ¬(k = j ∧ k' = j) := fun j ⟨h1, h2⟩ ↦ hkk' (h1.trans h2.symm)
    simp only [hfalse, ite_false, Finset.sum_const_zero, hkk']
    ring

private lemma sum_sq_oneHotCovMatrix (π : Fin K → ℝ) :
    (∑ k : Fin K, ∑ k' : Fin K, (oneHotCovMatrix π k k') ^ 2) = distanceVarianceSq π / 2 := by
  have hrow : ∀ k : Fin K,
      (∑ k' : Fin K, (oneHotCovMatrix π k k') ^ 2) =
        π k ^ 2 * (1 - π k) ^ 2 + (∑ k' : Fin K, π k ^ 2 * π k' ^ 2) - π k ^ 4 := by
    intro k
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ k), oneHotCovMatrix_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have herase : ∑ k' ∈ univ.erase k, (oneHotCovMatrix π k k') ^ 2 =
        ∑ k' ∈ univ.erase k, π k ^ 2 * π k' ^ 2 := by
      refine Finset.sum_congr rfl fun k' hk' ↦ ?_
      rw [oneHotCovMatrix_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hk')]
      ring
    rw [herase]
    have hfull := Finset.add_sum_erase univ (fun k' : Fin K ↦ π k ^ 2 * π k' ^ 2)
      (Finset.mem_univ k)
    have h4 : π k ^ 2 * π k ^ 2 = π k ^ 4 := by ring
    linarith
  simp_rw [hrow]
  have hterm : ∀ k : Fin K,
      π k ^ 2 * (1 - π k) ^ 2 + (∑ k' : Fin K, π k ^ 2 * π k' ^ 2) - π k ^ 4 =
        π k ^ 2 - 2 * π k ^ 3 + π k ^ 2 * (∑ k' : Fin K, π k' ^ 2) := by
    intro k
    rw [← Finset.mul_sum]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, distanceVarianceSq_def]
  ring

/-- Euclidean categorical distance variance equals $\sqrt{2}$ times the Frobenius ($L_2$) norm of
the one-hot covariance matrix $V(\mathbf{Z})$. -/
theorem distanceVariance_eq_sqrt_two_frobenius (π : Fin K → ℝ) :
    distanceVariance π = Real.sqrt 2 * algSpread 2 π := by
  rw [distanceVariance_def, algSpread_def, matrixEntryLpNorm_def]
  have hsq : ∀ k k' : Fin K,
      |oneHotCovMatrix π k k'| ^ (2 : ℝ) = (oneHotCovMatrix π k k') ^ 2 := by
    intro k k'; norm_cast; exact sq_abs _
  simp_rw [hsq, sum_sq_oneHotCovMatrix]
  have hnonneg : 0 ≤ distanceVarianceSq π / 2 := by
    linarith [distanceVarianceSq_nonneg π]
  have hsqrt : (distanceVarianceSq π / 2) ^ (1 / (2 : ℝ)) =
      Real.sqrt (distanceVarianceSq π / 2) := by
    rw [Real.sqrt_eq_rpow]
  rw [hsqrt, ← Real.sqrt_mul (by positivity)]
  congr 1
  ring

/-- Closed-form expression for the algebraic $L_p$ spread $\Delta_a(X, p) = \|V(\mathbf{Z})\|_p$
for `0 < p`. -/
theorem algSpread_eq_closed_form {p : ℝ} (hp : 0 < p) {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) :
    algSpread p π =
      ((∑ k : Fin K, π k ^ p * (1 - π k) ^ p) +
        (∑ k : Fin K, π k ^ p) ^ 2 - ∑ k : Fin K, π k ^ (2 * p)) ^ (1 / p) := by
  rw [algSpread_def, matrixEntryLpNorm_def]
  congr 1
  have hrow : ∀ k : Fin K,
      (∑ k' : Fin K, |oneHotCovMatrix π k k'| ^ p) =
        π k ^ p * (1 - π k) ^ p + (∑ k' : Fin K, π k ^ p * π k' ^ p) - π k ^ (2 * p) := by
    intro k
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ k), oneHotCovMatrix_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      abs_of_nonneg (mul_nonneg (hπ.nonneg k) (sub_nonneg.mpr (hπ.le_one k))),
      Real.mul_rpow (hπ.nonneg k) (sub_nonneg.mpr (hπ.le_one k))]
    have herase : ∑ k' ∈ univ.erase k, |oneHotCovMatrix π k k'| ^ p =
        ∑ k' ∈ univ.erase k, π k ^ p * π k' ^ p := by
      refine Finset.sum_congr rfl fun k' hk' ↦ ?_
      rw [oneHotCovMatrix_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hk'), abs_neg,
        abs_of_nonneg (mul_nonneg (hπ.nonneg k) (hπ.nonneg k')),
        Real.mul_rpow (hπ.nonneg k) (hπ.nonneg k')]
    rw [herase]
    have hfull := Finset.add_sum_erase univ (fun k' : Fin K ↦ π k ^ p * π k' ^ p)
      (Finset.mem_univ k)
    have h2p : π k ^ p * π k ^ p = π k ^ (2 * p) := by
      rw [← Real.rpow_add' (hπ.nonneg k) (by linarith), two_mul]
    linarith
  simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← sq]

/-- At $p = 1$, the algebraic spread $\Delta_a(X, 1) = \|V(\mathbf{Z})\|_1$ equals twice the Gini
index $2 G(X)$. -/
theorem algSpread_one_eq_two_gini {π : Fin K → ℝ} (hπ : ProbabilityTheory.IsProbDist π) :
    algSpread 1 π = 2 * giniIndex π := by
  rw [algSpread_eq_closed_form zero_lt_one hπ, giniIndex_def]
  simp only [div_one, Real.rpow_one, mul_one, Real.rpow_two]
  have hterm : ∀ k : Fin K, π k * (1 - π k) = π k - π k ^ 2 := fun k ↦ by ring
  simp_rw [hterm, Finset.sum_sub_distrib, hπ.sum_eq_one]
  ring

/-- Entrywise sup-norm $\Delta_a(X, \infty) = \|V(\mathbf{Z})\|_\infty$ of the one-hot covariance
matrix equals $\max_{1 \le k \le K} (\pi_k - \pi_k^2)$. -/
theorem matrixEntrySupNorm_oneHotCovMatrix [NeZero K] {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) :
    matrixEntrySupNorm (oneHotCovMatrix π) =
      univ.sup' univ_nonempty (fun k : Fin K ↦ π k - π k ^ 2) := by
  rw [matrixEntrySupNorm_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun ij _ ↦ ?_
    rcases ij with ⟨k, k'⟩
    rw [oneHotCovMatrix_apply]
    by_cases hkk' : k = k'
    · subst hkk'
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        abs_of_nonneg (mul_nonneg (hπ.nonneg k) (sub_nonneg.mpr (hπ.le_one k)))]
      have heq : π k * (1 - π k) = π k - π k ^ 2 := by ring
      rw [heq]
      exact Finset.le_sup' (fun j : Fin K ↦ π j - π j ^ 2) (Finset.mem_univ k)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkk', abs_neg,
        abs_of_nonneg (mul_nonneg (hπ.nonneg k) (hπ.nonneg k'))]
      have hpair : π k + π k' ≤ 1 := by
        have hsub : ({k, k'} : Finset (Fin K)) ⊆ univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hπ.nonneg j
        rw [Finset.sum_pair hkk', hπ.sum_eq_one] at hle
        exact hle
      have hle_diag : π k * π k' ≤ π k - π k ^ 2 := by
        nlinarith [hπ.nonneg k]
      exact hle_diag.trans (Finset.le_sup' (fun j : Fin K ↦ π j - π j ^ 2) (Finset.mem_univ k))
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    have hdiag : π k - π k ^ 2 = |oneHotCovMatrix π k k| := by
      rw [oneHotCovMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        abs_of_nonneg (mul_nonneg (hπ.nonneg k) (sub_nonneg.mpr (hπ.le_one k)))]
      ring
    rw [hdiag]
    exact Finset.le_sup' (b := (k, k)) (fun ij : Fin K × Fin K ↦ |oneHotCovMatrix π ij.1 ij.2|)
      (Finset.mem_product.mpr ⟨Finset.mem_univ k, Finset.mem_univ k⟩)

/-- Embedding of the algebraic $p$-th power $\Delta_a^p(X, p)$ into the geometric class
$\Delta_g(X, t \mapsto t^p, p, p)$ for `0 < p`. -/
theorem algSpread_rpow_eq_geomSpread {p : ℝ} (hp : 0 < p) {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) :
    (algSpread p π) ^ p = geomSpread (fun t ↦ t ^ p) p p π := by
  rw [algSpread_def, matrixEntryLpNorm_def, geomSpread_def]
  have hsum_nonneg : 0 ≤ ∑ k : Fin K, ∑ k' : Fin K, |oneHotCovMatrix π k k'| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [← Real.rpow_mul hsum_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner_nonneg : 0 ≤ |1 - π k| ^ p + ∑ k' ∈ univ.erase k, |π k'| ^ p :=
    add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  rw [← Real.rpow_mul hinner_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one,
    abs_of_nonneg (sub_nonneg.mpr (hπ.le_one k))]
  rw [← Finset.add_sum_erase univ _ (Finset.mem_univ k), oneHotCovMatrix_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    abs_of_nonneg (mul_nonneg (hπ.nonneg k) (sub_nonneg.mpr (hπ.le_one k))),
    Real.mul_rpow (hπ.nonneg k) (sub_nonneg.mpr (hπ.le_one k)), mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k' hk' ↦ ?_
  rw [oneHotCovMatrix_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hk'), abs_neg,
    abs_of_nonneg (mul_nonneg (hπ.nonneg k) (hπ.nonneg k')),
    Real.mul_rpow (hπ.nonneg k) (hπ.nonneg k'), abs_of_nonneg (hπ.nonneg k')]

end AlgebraicChar

end Papers.arxiv_2405_06813
