module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Deep ReLU networks --
   injectivity capacity upper bounds", arXiv:2412.19677 (v1), https://arxiv.org/abs/2412.19677v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19677.ContinuumGordon

import PaperLib.Probability.RandomMatrix.GaussianSketchBounds

/-!
# Layerwise Gordon Algebra, Flat Gaussian Coordinates, and Operator-Norm Tail Bounds

Provides the layerwise Gordon covariance and increment comparison identities, domain closedness and
compactness lemmas, measure-preserving flat Gaussian coordinate equivalences for 2-layer and
3-layer primal and dual networks, and high-probability Gaussian operator-norm bounds used by
Theorems 1, 2, and 3 of Mihailo Stojnic, *"Deep ReLU networks -- injectivity capacity upper
bounds"*, `arXiv:2412.19677v1`.

## Source Correspondence

- Layerwise Gordon covariance & increment algebra (`layer1_*`, `layerRelu_*`): Theorem 1
  (`thm:thm1`, L1259–1262), Theorem 2 (`thm:3laythm1`, L1702–1704), Theorem 3 (`thm:thm2`,
  L2171–2175).
- Measure-preserving flat Gaussian coordinates (`primal2OfFlat`, `dual2OfFlat`, `primal3OfFlat`,
  `dual3OfFlat`): Equations `(eq:ta11)`, `(eq:ta16)`, `(eq:3layta11)`, `(eq:3layta16)`.
- Gaussian operator-norm tail & proportional-regime bounds
  (`measureReal_opNorm_stdGaussianMatrix_gt_le`, `tendsto_measureReal_opNorm_stdGaussianMatrix_le`):
  finite-`n` ball-coercion prerequisite for Theorems 1, 2, and 3.
-/

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2412_19677

public section

/-! ### Part 1: Layerwise Gordon Covariance & Increment Algebra -/

/-- Layer-1 primal Gaussian coefficient `(i, a) ↦ y i * x a` for `⟨y, A₁ x⟩`. -/
def layer1PrimalCoeff {m₀ m₁ : ℕ} (x : Fin m₀ → ℝ) (y : Fin m₁ → ℝ) (p : Fin m₁ × Fin m₀) : ℝ :=
  y p.1 * x p.2

/-- Layer-1 dual Gaussian coefficient `Sum.elim y x` for `⟨y, g⁽¹⁾⟩ + ⟨x, h⁽¹⁾⟩`. -/
def layer1DualCoeff {m₀ m₁ : ℕ} (x : Fin m₀ → ℝ) (y : Fin m₁ → ℝ) : Fin m₁ ⊕ Fin m₀ → ℝ :=
  Sum.elim y x

/-- Layer-`l` ReLU-scaled primal Gaussian coefficient `(j, i) ↦ y j * u i` for `⟨y, A u⟩`. -/
def layerReluPrimalCoeff {k m : ℕ} (u : Fin k → ℝ) (y : Fin m → ℝ) (p : Fin m × Fin k) : ℝ :=
  y p.1 * u p.2

/-- Layer-`l` ReLU-scaled dual Gaussian coefficient for `‖u‖₂ ⟨y, g⟩ + c ⟨u, h⟩`. -/
noncomputable def layerReluDualCoeff {k m : ℕ} (c : ℝ) (u : Fin k → ℝ) (y : Fin m → ℝ) :
    Fin m ⊕ Fin k → ℝ :=
  Sum.elim (fun j ↦ euclNorm u * y j) (fun i ↦ c * u i)

/-- Unfolding lemma for `layer1PrimalCoeff`. -/
theorem layer1PrimalCoeff_apply {m₀ m₁ : ℕ} (x : Fin m₀ → ℝ) (y : Fin m₁ → ℝ)
    (p : Fin m₁ × Fin m₀) :
    layer1PrimalCoeff x y p = y p.1 * x p.2 := by
  unfold layer1PrimalCoeff; rfl

/-- Unfolding lemma for `layer1DualCoeff`. -/
theorem layer1DualCoeff_def {m₀ m₁ : ℕ} (x : Fin m₀ → ℝ) (y : Fin m₁ → ℝ) :
    layer1DualCoeff x y = Sum.elim y x := by
  unfold layer1DualCoeff; rfl

/-- Unfolding lemma for `layerReluPrimalCoeff`. -/
theorem layerReluPrimalCoeff_apply {k m : ℕ} (u : Fin k → ℝ) (y : Fin m → ℝ) (p : Fin m × Fin k) :
    layerReluPrimalCoeff u y p = y p.1 * u p.2 := by
  unfold layerReluPrimalCoeff; rfl

/-- Unfolding lemma for `layerReluDualCoeff`. -/
theorem layerReluDualCoeff_def {k m : ℕ} (c : ℝ) (u : Fin k → ℝ) (y : Fin m → ℝ) :
    layerReluDualCoeff c u y = Sum.elim (fun j ↦ euclNorm u * y j) (fun i ↦ c * u i) := by
  unfold layerReluDualCoeff; rfl

private lemma sum_prod_mul_eq {m k : ℕ} (u : Fin m → ℝ) (v : Fin k → ℝ) :
    (∑ p : Fin m × Fin k, u p.1 * v p.2) = (∑ j : Fin m, u j) * (∑ i : Fin k, v i) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum Finset.univ v (u j)).symm

private lemma sum_sub_sq_eq {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    (∑ a : ι, (f a - g a) ^ 2) =
      (∑ a : ι, f a ^ 2) + (∑ a : ι, g a ^ 2) - 2 * (∑ a : ι, f a * g a) := by
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-- Layer-1 primal variance equals `1` on unit spheres `‖x‖₂ = 1`, `‖y‖₂ = 1`. -/
theorem layer1_primal_var_eq {m₀ m₁ : ℕ} {x : Fin m₀ → ℝ} {y : Fin m₁ → ℝ}
    (hx : euclNorm x = 1) (hy : euclNorm y = 1) :
    (∑ p : Fin m₁ × Fin m₀, layer1PrimalCoeff x y p ^ 2) = 1 := by
  have h1 : (∑ p : Fin m₁ × Fin m₀, layer1PrimalCoeff x y p ^ 2) =
      (∑ i : Fin m₁, y i ^ 2) * (∑ a : Fin m₀, x a ^ 2) := by
    simpa only [layer1PrimalCoeff, mul_pow] using
      sum_prod_mul_eq (fun i ↦ y i ^ 2) (fun a ↦ x a ^ 2)
  rw [h1, ← euclNorm_sq, ← euclNorm_sq, hx, hy, one_pow, mul_one]

/-- Layer-1 dual variance equals `2` on unit spheres `‖x‖₂ = 1`, `‖y‖₂ = 1`. -/
theorem layer1_dual_var_eq {m₀ m₁ : ℕ} {x : Fin m₀ → ℝ} {y : Fin m₁ → ℝ}
    (hx : euclNorm x = 1) (hy : euclNorm y = 1) :
    (∑ b : Fin m₁ ⊕ Fin m₀, layer1DualCoeff x y b ^ 2) = 2 := by
  rw [Fintype.sum_sum_type]
  simp only [layer1DualCoeff, Sum.elim_inl, Sum.elim_inr, ← euclNorm_sq, hx, hy]; norm_num

/-- Layer-1 cross covariance difference equals `1 - (1 - ⟨y, y'⟩)(1 - ⟨x, x'⟩)`. -/
theorem layer1_cov_sub_eq {m₀ m₁ : ℕ} (x x' : Fin m₀ → ℝ) (y y' : Fin m₁ → ℝ) :
    (∑ b : Fin m₁ ⊕ Fin m₀, layer1DualCoeff x y b * layer1DualCoeff x' y' b) -
      (∑ p : Fin m₁ × Fin m₀, layer1PrimalCoeff x y p * layer1PrimalCoeff x' y' p) =
      1 - (1 - ∑ i : Fin m₁, y i * y' i) * (1 - ∑ a : Fin m₀, x a * x' a) := by
  rw [Fintype.sum_sum_type]
  have hprod : (∑ p : Fin m₁ × Fin m₀, layer1PrimalCoeff x y p * layer1PrimalCoeff x' y' p) =
      (∑ i : Fin m₁, y i * y' i) * (∑ a : Fin m₀, x a * x' a) := by
    simpa only [layer1PrimalCoeff, mul_mul_mul_comm] using
      sum_prod_mul_eq (fun i ↦ y i * y' i) (fun a ↦ x a * x' a)
  simp only [layer1DualCoeff, Sum.elim_inl, Sum.elim_inr, hprod]; ring

/-- Layer-1 cross covariance difference bound `≤ 1` on unit spheres. -/
theorem layer1_cov_sub_le {m₀ m₁ : ℕ} {x x' : Fin m₀ → ℝ} {y y' : Fin m₁ → ℝ}
    (hx : euclNorm x = 1) (hx' : euclNorm x' = 1)
    (hy : euclNorm y = 1) (hy' : euclNorm y' = 1) :
    (∑ b : Fin m₁ ⊕ Fin m₀, layer1DualCoeff x y b * layer1DualCoeff x' y' b) -
      (∑ p : Fin m₁ × Fin m₀, layer1PrimalCoeff x y p * layer1PrimalCoeff x' y' p) ≤ 1 := by
  rw [layer1_cov_sub_eq]
  have hcsy := (abs_le.mp (abs_sum_mul_le_euclNorm y y')).2
  have hcsx := (abs_le.mp (abs_sum_mul_le_euclNorm x x')).2
  rw [hy, hy', mul_one] at hcsy; rw [hx, hx', mul_one] at hcsx
  linarith [mul_nonneg (sub_nonneg.mpr hcsy) (sub_nonneg.mpr hcsx)]

/-- Exact Layer-1 increment identity on unit spheres:
`(Dual increment) - (Primal increment) = 2 * (1 - ⟨y, y'⟩) * (1 - ⟨x, x'⟩)`. -/
theorem layer1_increment_sub_eq {m₀ m₁ : ℕ} {x x' : Fin m₀ → ℝ} {y y' : Fin m₁ → ℝ}
    (hx : euclNorm x = 1) (hx' : euclNorm x' = 1)
    (hy : euclNorm y = 1) (hy' : euclNorm y' = 1) :
    (∑ b : Fin m₁ ⊕ Fin m₀, (layer1DualCoeff x y b - layer1DualCoeff x' y' b) ^ 2) -
      (∑ p : Fin m₁ × Fin m₀, (layer1PrimalCoeff x y p - layer1PrimalCoeff x' y' p) ^ 2) =
      2 * (1 - ∑ i : Fin m₁, y i * y' i) * (1 - ∑ a : Fin m₀, x a * x' a) := by
  rw [sum_sub_sq_eq, sum_sub_sq_eq, layer1_primal_var_eq hx hy, layer1_primal_var_eq hx' hy',
    layer1_dual_var_eq hx hy, layer1_dual_var_eq hx' hy']
  linarith [layer1_cov_sub_eq x x' y y']

/-- Nonnegativity of Layer-1 increment difference on unit spheres. -/
theorem layer1_increment_sub_nonneg {m₀ m₁ : ℕ} {x x' : Fin m₀ → ℝ} {y y' : Fin m₁ → ℝ}
    (hx : euclNorm x = 1) (hx' : euclNorm x' = 1)
    (hy : euclNorm y = 1) (hy' : euclNorm y' = 1) :
    0 ≤ (∑ b : Fin m₁ ⊕ Fin m₀, (layer1DualCoeff x y b - layer1DualCoeff x' y' b) ^ 2) -
      (∑ p : Fin m₁ × Fin m₀, (layer1PrimalCoeff x y p - layer1PrimalCoeff x' y' p) ^ 2) := by
  rw [layer1_increment_sub_eq hx hx' hy hy']
  have hcsy := (abs_le.mp (abs_sum_mul_le_euclNorm y y')).2
  have hcsx := (abs_le.mp (abs_sum_mul_le_euclNorm x x')).2
  rw [hy, hy', mul_one] at hcsy; rw [hx, hx', mul_one] at hcsx
  exact mul_nonneg (mul_nonneg zero_le_two (by linarith)) (by linarith)

/-- Exact vanishing of Layer-1 increment difference along fixed outer variable `x = x'`. -/
theorem layer1_increment_sub_eq_zero_of_eq {m₀ m₁ : ℕ} {x : Fin m₀ → ℝ} {y y' : Fin m₁ → ℝ}
    (hx : euclNorm x = 1) (hy : euclNorm y = 1) (hy' : euclNorm y' = 1) :
    (∑ b : Fin m₁ ⊕ Fin m₀, (layer1DualCoeff x y b - layer1DualCoeff x y' b) ^ 2) -
      (∑ p : Fin m₁ × Fin m₀, (layer1PrimalCoeff x y p - layer1PrimalCoeff x y' p) ^ 2) = 0 := by
  rw [layer1_increment_sub_eq hx hx hy hy']
  have hsq : (∑ a : Fin m₀, x a * x a) = 1 := by
    simpa only [← sq, ← euclNorm_sq, hx] using one_pow 2
  rw [hsq, sub_self, mul_zero]

/-- Layer-`l` ReLU-scaled primal variance `c ^ 2 * euclNorm u ^ 2` when `euclNorm y = c`. -/
theorem layerRelu_primal_var_eq {k m : ℕ} {c : ℝ} (u : Fin k → ℝ) {y : Fin m → ℝ}
    (hy : euclNorm y = c) :
    (∑ p : Fin m × Fin k, layerReluPrimalCoeff u y p ^ 2) = c ^ 2 * euclNorm u ^ 2 := by
  have h1 : (∑ p : Fin m × Fin k, layerReluPrimalCoeff u y p ^ 2) =
      (∑ j : Fin m, y j ^ 2) * (∑ i : Fin k, u i ^ 2) := by
    simpa only [layerReluPrimalCoeff, mul_pow] using
      sum_prod_mul_eq (fun j ↦ y j ^ 2) (fun i ↦ u i ^ 2)
  rw [h1, ← euclNorm_sq, ← euclNorm_sq, hy]

/-- Layer-`l` ReLU-scaled dual variance `2 * c ^ 2 * euclNorm u ^ 2` when `euclNorm y = c`. -/
theorem layerRelu_dual_var_eq {k m : ℕ} {c : ℝ} (u : Fin k → ℝ) {y : Fin m → ℝ}
    (hy : euclNorm y = c) :
    (∑ b : Fin m ⊕ Fin k, layerReluDualCoeff c u y b ^ 2) = 2 * c ^ 2 * euclNorm u ^ 2 := by
  rw [Fintype.sum_sum_type]
  simp only [layerReluDualCoeff, Sum.elim_inl, Sum.elim_inr, mul_pow, ← Finset.mul_sum,
    ← euclNorm_sq, hy]; ring

/-- Layer-`l` cross covariance difference identity. -/
theorem layerRelu_cov_sub_eq {k m : ℕ} (c : ℝ) (u u' : Fin k → ℝ) (y y' : Fin m → ℝ) :
    (∑ b : Fin m ⊕ Fin k, layerReluDualCoeff c u y b * layerReluDualCoeff c u' y' b) -
      (∑ p : Fin m × Fin k, layerReluPrimalCoeff u y p * layerReluPrimalCoeff u' y' p) =
      (∑ j : Fin m, y j * y' j) * (euclNorm u * euclNorm u' - ∑ i : Fin k, u i * u' i) +
        c ^ 2 * (∑ i : Fin k, u i * u' i) := by
  rw [Fintype.sum_sum_type]
  have hprod : (∑ p : Fin m × Fin k, layerReluPrimalCoeff u y p * layerReluPrimalCoeff u' y' p) =
      (∑ j : Fin m, y j * y' j) * (∑ i : Fin k, u i * u' i) := by
    simpa only [layerReluPrimalCoeff, mul_mul_mul_comm] using
      sum_prod_mul_eq (fun j ↦ y j * y' j) (fun i ↦ u i * u' i)
  have hinl : (∑ j : Fin m, (euclNorm u * y j) * (euclNorm u' * y' j)) =
      euclNorm u * euclNorm u' * ∑ j : Fin m, y j * y' j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hinr : (∑ i : Fin k, (c * u i) * (c * u' i)) = c ^ 2 * ∑ i : Fin k, u i * u' i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [layerReluDualCoeff, Sum.elim_inl, Sum.elim_inr, hinl, hinr, hprod]; ring

/-- Layer-`l` cross covariance difference bound `≤ c ^ 2 * euclNorm u * euclNorm u'` when
`euclNorm y = c` and `euclNorm y' = c`. -/
theorem layerRelu_cov_sub_le {k m : ℕ} {c : ℝ} (u u' : Fin k → ℝ) {y y' : Fin m → ℝ}
    (hy : euclNorm y = c) (hy' : euclNorm y' = c) :
    (∑ b : Fin m ⊕ Fin k, layerReluDualCoeff c u y b * layerReluDualCoeff c u' y' b) -
      (∑ p : Fin m × Fin k, layerReluPrimalCoeff u y p * layerReluPrimalCoeff u' y' p) ≤
      c ^ 2 * euclNorm u * euclNorm u' := by
  rw [layerRelu_cov_sub_eq]
  have hcsu : 0 ≤ euclNorm u * euclNorm u' - ∑ i : Fin k, u i * u' i := by
    linarith [(abs_le.mp (abs_sum_mul_le_euclNorm u u')).2]
  have hcsy : ∑ j : Fin m, y j * y' j ≤ c ^ 2 := by
    have h1 := (abs_le.mp (abs_sum_mul_le_euclNorm y y')).2; rwa [hy, hy', ← sq] at h1
  calc _ ≤ c ^ 2 * (euclNorm u * euclNorm u' - ∑ i : Fin k, u i * u' i) +
        c ^ 2 * (∑ i : Fin k, u i * u' i) := by gcongr
    _ = c ^ 2 * euclNorm u * euclNorm u' := by ring

/-- Exact Layer-`l` ReLU-scaled increment difference identity and Cauchy–Schwarz lower bound
`c ^ 2 * (euclNorm u - euclNorm u') ^ 2 ≥ 0`. -/
theorem layerRelu_increment_sub_eq_and_ge {k m : ℕ} {c : ℝ} (u u' : Fin k → ℝ)
    {y y' : Fin m → ℝ} (hy : euclNorm y = c) (hy' : euclNorm y' = c) :
    let diff :=
      (∑ b : Fin m ⊕ Fin k, (layerReluDualCoeff c u y b - layerReluDualCoeff c u' y' b) ^ 2) -
        (∑ p : Fin m × Fin k, (layerReluPrimalCoeff u y p - layerReluPrimalCoeff u' y' p) ^ 2)
    diff = c ^ 2 * (euclNorm u ^ 2 + euclNorm u' ^ 2 - 2 * ∑ i : Fin k, u i * u' i) -
        2 * (∑ j : Fin m, y j * y' j) * (euclNorm u * euclNorm u' - ∑ i : Fin k, u i * u' i) ∧
      c ^ 2 * (euclNorm u - euclNorm u') ^ 2 ≤ diff := by
  dsimp only
  rw [sum_sub_sq_eq, sum_sub_sq_eq, layerRelu_primal_var_eq u hy, layerRelu_primal_var_eq u' hy',
    layerRelu_dual_var_eq u hy, layerRelu_dual_var_eq u' hy']
  refine ⟨by linarith [layerRelu_cov_sub_eq c u u' y y'], ?_⟩
  nlinarith [layerRelu_cov_sub_le u u' hy hy', sq_nonneg (euclNorm u - euclNorm u')]

/-- Nonnegativity of Layer-`l` ReLU-scaled increment difference when `euclNorm y = c` and
`euclNorm y' = c`. -/
theorem layerRelu_increment_sub_nonneg {k m : ℕ} {c : ℝ} (u u' : Fin k → ℝ)
    {y y' : Fin m → ℝ} (hy : euclNorm y = c) (hy' : euclNorm y' = c) :
    0 ≤ (∑ b : Fin m ⊕ Fin k, (layerReluDualCoeff c u y b - layerReluDualCoeff c u' y' b) ^ 2) -
      (∑ p : Fin m × Fin k, (layerReluPrimalCoeff u y p - layerReluPrimalCoeff u' y' p) ^ 2) :=
  (mul_nonneg (sq_nonneg c) (sq_nonneg _)).trans (layerRelu_increment_sub_eq_and_ge u u' hy hy').2

/-- Exact vanishing of Layer-`l` ReLU-scaled increment difference along `u = u'`. -/
theorem layerRelu_increment_sub_eq_zero_of_eq {k m : ℕ} {c : ℝ} (u : Fin k → ℝ)
    {y y' : Fin m → ℝ} (hy : euclNorm y = c) (hy' : euclNorm y' = c) :
    (∑ b : Fin m ⊕ Fin k, (layerReluDualCoeff c u y b - layerReluDualCoeff c u y' b) ^ 2) -
      (∑ p : Fin m × Fin k, (layerReluPrimalCoeff u y p - layerReluPrimalCoeff u y' p) ^ 2) =
      0 := by
  rw [(layerRelu_increment_sub_eq_and_ge u u hy hy').1]
  have hsq : (∑ i : Fin k, u i * u i) = euclNorm u ^ 2 := by simp only [← sq, euclNorm_sq]
  rw [hsq]; ring

/-! ### Part 2: Domain Closedness, Ball Compactness & Lattice Helpers -/

private lemma activeSupportCard_lt_iff {m : ℕ} (t : Fin m → ℝ) (k : ℕ) :
    activeSupportCard t < k ↔ ∀ S : Finset (Fin m), S.card = k → ∃ j ∈ S, t j ≤ 0 := by
  rw [activeSupportCard_def]
  refine ⟨fun hlt S hSc ↦ ?_, fun hcond ↦ ?_⟩
  · by_contra! hpos
    exact absurd (hSc ▸ Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, hpos j hj⟩) (not_le_of_gt hlt)
  · by_contra! hge
    obtain ⟨S, hSP, hSc⟩ := Finset.exists_subset_card_eq hge
    obtain ⟨j, hjS, hle⟩ := hcond S hSc
    exact not_lt_of_ge hle (Finset.mem_filter.mp (hSP hjS)).2

/-- The active-support constraint `{t : Fin m → ℝ | fInj mode n t < 0}` is a closed subset of
`Fin m → ℝ`. -/
theorem isClosed_setOf_fInj_lt_zero (mode : InjectivityMode) (n m : ℕ) :
    IsClosed {t : Fin m → ℝ | fInj mode n t < 0} := by
  have heq : {t : Fin m → ℝ | fInj mode n t < 0} =
      ⋂ (S : Finset (Fin m)) (_ : S.card = mode.threshold n),
        ⋃ j ∈ (S : Set (Fin m)), {t : Fin m → ℝ | t j ≤ 0} := by
    ext t; simp only [Set.mem_ofPred_eq, fInj_lt_zero_iff, activeSupportCard_lt_iff,
      Set.mem_iInter, Finset.mem_coe, Set.mem_iUnion, exists_prop]
  rw [heq]
  exact isClosed_iInter fun S ↦ isClosed_iInter fun _ ↦
    S.finite_toSet.isClosed_biUnion fun j _ ↦ isClosed_le (continuous_apply j) continuous_const

/-- Continuity of `euclNorm` on `Fin d → ℝ`. -/
theorem continuous_euclNorm (d : ℕ) : Continuous (euclNorm (d := d)) := by
  rw [show (euclNorm (d := d)) = fun v : Fin d → ℝ ↦ √(∑ i : Fin d, v i ^ 2) from
    funext euclNorm_def]
  fun_prop

/-- Continuity of `reluVec` on `Fin m → ℝ`. -/
theorem continuous_reluVec (m : ℕ) : Continuous (reluVec (m := m)) := by
  rw [show (reluVec (m := m)) = fun v : Fin m → ℝ ↦ fun i ↦ max (v i) 0 from
    funext fun v ↦ funext fun i ↦ by rw [reluVec_apply, relu_def]]
  fun_prop

/-- Componentwise ReLU does not increase Euclidean norm. -/
theorem euclNorm_reluVec_le_norm {m : ℕ} (v : Fin m → ℝ) : euclNorm (reluVec v) ≤ euclNorm v := by
  rw [euclNorm_def, euclNorm_def]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [reluVec_apply, relu_def]
  rcases le_total 0 (v i) with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _

/-- Compactness of closed Euclidean balls `{v | euclNorm v ≤ R}`. -/
theorem isCompact_euclNorm_le (d : ℕ) (R : ℝ) :
    IsCompact {v : Fin d → ℝ | euclNorm v ≤ R} := by
  refine (isCompact_closedBall (0 : Fin d → ℝ) R).of_isClosed_subset
    (isClosed_le (continuous_euclNorm d) continuous_const) fun v hv ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases lt_or_ge R 0 with hR | hR
  · exact absurd ((euclNorm_nonneg v).trans hv) (not_le_of_gt hR)
  · refine (pi_norm_le_iff_of_nonneg hR).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    have hsq : v i ^ 2 ≤ euclNorm v ^ 2 := by
      rw [euclNorm_sq]; exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact (Real.sqrt_sq_eq_abs (v i)) ▸
      (Real.sqrt_le_sqrt hsq).trans ((Real.sqrt_sq (euclNorm_nonneg v)).trans_le hv)

/-- Compactness of Euclidean spheres `{v | euclNorm v = R}`. -/
theorem isCompact_euclNorm_eq (d : ℕ) (R : ℝ) : IsCompact {v : Fin d → ℝ | euclNorm v = R} :=
  (isCompact_euclNorm_le d R).of_isClosed_subset
    (isClosed_eq (continuous_euclNorm d) continuous_const) fun _ h ↦ h.le

/-- Euclidean norm of `c • Pi.single 0 1` equals `c` for `0 ≤ c`. -/
theorem euclNorm_single_eq {d : ℕ} [NeZero d] {c : ℝ} (hc : 0 ≤ c) :
    euclNorm (c • Pi.single (0 : Fin d) (1 : ℝ)) = c := by
  rw [euclNorm_smul, abs_of_nonneg hc, euclNorm_def]; simp [Pi.single_apply]

/-- Zero output strictly satisfies `fInj mode n 0 < 0` for `n > 0`. -/
theorem fInj_zero_lt_zero (mode : InjectivityMode) (n m : ℕ) [NeZero n] :
    fInj mode n (0 : Fin m → ℝ) < 0 := by
  rw [fInj_lt_zero_iff, activeSupportCard_def]
  have hpos : 0 < mode.threshold n := by cases mode <;> simp [NeZero.pos n]
  simpa using hpos

/-- Matrix inner product `⟨y, M u⟩` expanded over matrix entries `Fin m × Fin k`. -/
theorem matrix_inner_eq_sum_prod {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (y : Fin m → ℝ) (u : Fin k → ℝ) :
    (∑ j : Fin m, y j * M.mulVec u j) = ∑ p : Fin m × Fin k, (y p.1 * u p.2) * M p.1 p.2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Equivalence between set-based `sInf {v | ∃ p ∈ SP, v = sSup ...}` and `⨅ p : ↥SP, ⨆ q : ↥SQ`. -/
theorem sInf_sSup_subtype_eq {P Q : Type*} (SP : Set P) (SQ : Set Q) (Φ : P → Q → ℝ) :
    sInf {v : ℝ | ∃ p : P, p ∈ SP ∧ v = sSup {w : ℝ | ∃ q : Q, q ∈ SQ ∧ w = Φ p q}} =
      ⨅ p : ↥SP, ⨆ q : ↥SQ, Φ p.1 q.1 := by
  have hinner (p : P) :
      sSup {w : ℝ | ∃ q : Q, q ∈ SQ ∧ w = Φ p q} = ⨆ q : ↥SQ, Φ p q.1 := by
    rw [iSup]; congr 1; ext w; simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists]
    exact ⟨fun ⟨q, hq, hw⟩ ↦ ⟨q, hq, hw.symm⟩, fun ⟨q, hq, hw⟩ ↦ ⟨q, hq, hw.symm⟩⟩
  rw [iInf]; congr 1; ext v; simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists, hinner]
  exact ⟨fun ⟨p, hp, hv⟩ ↦ ⟨p, hp, hv.symm⟩, fun ⟨p, hp, hv⟩ ↦ ⟨p, hp, hv.symm⟩⟩

private lemma norm_inv_sq_mul_le {a R b u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ R * b)
    (hab : a * b = 1 ∨ b = 0) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 * u ^ 2 ≤ R ^ 2 := by
  have h1 : u ^ 2 ≤ (R * b) ^ 2 := sq_le_sq' (by linarith) hu
  have hab1 : a * b ≤ 1 := by rcases hab with h | rfl <;> linarith [mul_zero a]
  calc a ^ 2 * u ^ 2 ≤ a ^ 2 * (R * b) ^ 2 := by gcongr
    _ = R ^ 2 * (a * b) ^ 2 := by ring
    _ ≤ R ^ 2 * 1 ^ 2 := by gcongr
    _ = R ^ 2 := by ring

/-- Scaling identity `(√n)⁻¹ ^ 2 * u ^ 2 ≤ R ^ 2` when `0 ≤ u ≤ R * √n`. -/
theorem norm_inv_sqrt_sq_mul_le {R : ℝ} {n : ℕ} {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u ≤ R * √(n : ℝ)) : (√(n : ℝ))⁻¹ ^ 2 * u ^ 2 ≤ R ^ 2 :=
  norm_inv_sq_mul_le hu0 hu (if h : √(n : ℝ) = 0 then Or.inr h else Or.inl (inv_mul_cancel₀ h))
    (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

/-- Scaling identity `n⁻¹ ^ 2 * u ^ 2 ≤ R ^ 2` when `0 ≤ u ≤ R * n`. -/
theorem norm_inv_nat_sq_mul_le {R : ℝ} {n : ℕ} {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u ≤ R * (n : ℝ)) : (n : ℝ)⁻¹ ^ 2 * u ^ 2 ≤ R ^ 2 :=
  norm_inv_sq_mul_le hu0 hu (if h : (n : ℝ) = 0 then Or.inr h else Or.inl (inv_mul_cancel₀ h))
    (inv_nonneg.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-! ### Part 3: Measure-Preserving Flat Gaussian Coordinates -/

/-- Measure-preserving sum-index to product-space map for standard Gaussian measures. -/
theorem measurePreserving_sum_to_prod {ι₁ ι₂ α β : Type*}
    [Fintype ι₁] [Fintype ι₂] [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β}
    {f₁ : (ι₁ → ℝ) → α} {f₂ : (ι₂ → ℝ) → β}
    (hf₁ : MeasurePreserving f₁ (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) μ₁)
    (hf₂ : MeasurePreserving f₂ (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) μ₂) :
    MeasurePreserving (fun g : ι₁ ⊕ ι₂ → ℝ ↦ (f₁ (g ∘ Sum.inl), f₂ (g ∘ Sum.inr)))
      (Measure.pi fun _ : ι₁ ⊕ ι₂ ↦ gaussianReal 0 1) (μ₁.prod μ₂) :=
  (hf₁.prod hf₂).comp
    (MeasureTheory.measurePreserving_sumPiEquivProdPi fun _ : ι₁ ⊕ ι₂ ↦ gaussianReal 0 1)

private lemma measurePreserving_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') :
    MeasurePreserving (fun h : ι' → ℝ ↦ h ∘ e)
      (Measure.pi fun _ : ι' ↦ gaussianReal 0 1)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  convert MeasureTheory.measurePreserving_piCongrLeft (fun _ : ι ↦ gaussianReal 0 1) e.symm using 1
  ext x i; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- Measurable equivalence between flat `Fin m × Fin n → ℝ` vectors and `Matrix (Fin m) (Fin n) ℝ`.
-/
def matrixFlatEquiv (m n : ℕ) :
    (Fin m × Fin n → ℝ) ≃ᵐ Matrix (Fin m) (Fin n) ℝ where
  toFun g := Matrix.of fun i j ↦ g (i, j)
  invFun M p := M p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable fun g : Fin m × Fin n → ℝ ↦ fun i j ↦ g (i, j)
    rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro j
    exact measurable_pi_apply (i, j)
  measurable_invFun := by
    rw [measurable_pi_iff]; intro p
    exact (measurable_pi_apply p.2 : Measurable fun v : Fin n → ℝ ↦ v p.2).comp
      (measurable_pi_apply p.1 : Measurable fun M : Fin m → Fin n → ℝ ↦ M p.1)

/-- Flat Gaussian index type for the 2-layer primal matrix pair `(A₁, A₂)`. -/
abbrev Primal2Idx (m₀ m₁ m₂ : ℕ) := (Fin m₁ × Fin m₀) ⊕ (Fin m₂ × Fin m₁)

/-- Flat Gaussian index type `(Fin m₁ ⊕ Fin m₀) ⊕ (Fin m₂ ⊕ Fin m₁)` for `GaussianDual2`. -/
abbrev Dual2Idx (m₀ m₁ m₂ : ℕ) := (Fin m₁ ⊕ Fin m₀) ⊕ (Fin m₂ ⊕ Fin m₁)

/-- Reconstruction of `(A₁, A₂)` from flat i.i.d. standard normal coordinates. -/
def primal2OfFlat {m₀ m₁ m₂ : ℕ} (g : Primal2Idx m₀ m₁ m₂ → ℝ) :
    Matrix (Fin m₁) (Fin m₀) ℝ × Matrix (Fin m₂) (Fin m₁) ℝ :=
  (Matrix.of fun i a ↦ g (.inl (i, a)), Matrix.of fun j i ↦ g (.inr (j, i)))

/-- Reconstruction of `G : GaussianDual2 m₀ m₁ m₂` from layer-grouped flat coordinates. -/
def dual2OfFlat {m₀ m₁ m₂ : ℕ} (h : Dual2Idx m₀ m₁ m₂ → ℝ) : GaussianDual2 m₀ m₁ m₂ :=
  (h ∘ .inl ∘ .inl, h ∘ .inr ∘ .inl, h ∘ .inl ∘ .inr, h ∘ .inr ∘ .inr)

/-- Measurable equivalence for flat 2-layer primal matrix coordinates. -/
def primal2MeasEquiv (m₀ m₁ m₂ : ℕ) :
    (Primal2Idx m₀ m₁ m₂ → ℝ) ≃ᵐ
      Matrix (Fin m₁) (Fin m₀) ℝ × Matrix (Fin m₂) (Fin m₁) ℝ :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Primal2Idx m₀ m₁ m₂ ↦ ℝ)).trans
    ((matrixFlatEquiv m₁ m₀).prodCongr (matrixFlatEquiv m₂ m₁))

private def dual2EquivIdx (m₀ m₁ m₂ : ℕ) :
    (Fin m₁ ⊕ (Fin m₂ ⊕ (Fin m₀ ⊕ Fin m₁))) ≃ Dual2Idx m₀ m₁ m₂ where
  toFun := fun
    | .inl i => .inl (.inl i) | .inr (.inl j) => .inr (.inl j)
    | .inr (.inr (.inl a)) => .inl (.inr a) | .inr (.inr (.inr i)) => .inr (.inr i)
  invFun := fun
    | .inl (.inl i) => .inl i | .inl (.inr a) => .inr (.inr (.inl a))
    | .inr (.inl j) => .inr (.inl j) | .inr (.inr i) => .inr (.inr (.inr i))
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro ((_ | _) | (_ | _)) <;> rfl

/-- Measurable equivalence for flat 2-layer Gaussian dual coordinates. -/
def dual2MeasEquiv (m₀ m₁ m₂ : ℕ) :
    (Dual2Idx m₀ m₁ m₂ → ℝ) ≃ᵐ GaussianDual2 m₀ m₁ m₂ :=
  ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (dual2EquivIdx m₀ m₁ m₂)).symm).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).trans ((MeasurableEquiv.refl _).prodCongr
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).trans ((MeasurableEquiv.refl _).prodCongr
        (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ))))))

/-- Unfolding lemma for `primal2OfFlat`. -/
theorem primal2OfFlat_def {m₀ m₁ m₂ : ℕ} (g : Primal2Idx m₀ m₁ m₂ → ℝ) :
    primal2OfFlat g =
      (Matrix.of fun i a ↦ g (.inl (i, a)), Matrix.of fun j i ↦ g (.inr (j, i))) := by
  unfold primal2OfFlat; rfl

/-- Unfolding lemma for `dual2OfFlat`. -/
theorem dual2OfFlat_def {m₀ m₁ m₂ : ℕ} (h : Dual2Idx m₀ m₁ m₂ → ℝ) :
    dual2OfFlat h = (h ∘ .inl ∘ .inl, h ∘ .inr ∘ .inl, h ∘ .inl ∘ .inr, h ∘ .inr ∘ .inr) := by
  unfold dual2OfFlat; rfl

/-- Evaluation of `primal2MeasEquiv` equals `primal2OfFlat`. -/
theorem primal2MeasEquiv_apply {m₀ m₁ m₂ : ℕ} (g : Primal2Idx m₀ m₁ m₂ → ℝ) :
    primal2MeasEquiv m₀ m₁ m₂ g = primal2OfFlat g := by
  unfold primal2MeasEquiv primal2OfFlat matrixFlatEquiv
  rfl

/-- Evaluation of `dual2MeasEquiv` equals `dual2OfFlat`. -/
theorem dual2MeasEquiv_apply {m₀ m₁ m₂ : ℕ} (h : Dual2Idx m₀ m₁ m₂ → ℝ) :
    dual2MeasEquiv m₀ m₁ m₂ h = dual2OfFlat h := by
  unfold dual2MeasEquiv dual2OfFlat dual2EquivIdx
  rfl

/-- `primal2MeasEquiv` preserves standard Gaussian product measure. -/
theorem measurePreserving_primal2MeasEquiv (m₀ m₁ m₂ : ℕ) :
    MeasurePreserving (⇑(primal2MeasEquiv m₀ m₁ m₂))
      (Measure.pi fun _ : Primal2Idx m₀ m₁ m₂ ↦ gaussianReal 0 1)
      ((stdGaussianMatrix m₁ m₀).prod (stdGaussianMatrix m₂ m₁)) := by
  change MeasurePreserving (primal2OfFlat (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)) _ _
  exact measurePreserving_sum_to_prod (measurePreserving_of_pi_stdGaussianMatrix m₁ m₀)
    (measurePreserving_of_pi_stdGaussianMatrix m₂ m₁)

/-- `dual2OfFlat` pushes the flat standard Gaussian product measure onto `gaussianDual2Measure`. -/
theorem measurePreserving_dual2OfFlat (m₀ m₁ m₂ : ℕ) :
    MeasurePreserving (dual2OfFlat (m₀ := m₀) (m₁ := m₁) (m₂ := m₂))
      (Measure.pi fun _ : Dual2Idx m₀ m₁ m₂ ↦ gaussianReal 0 1)
      (gaussianDual2Measure m₀ m₁ m₂) := by
  rw [gaussianDual2Measure_def]
  have h1 := measurePreserving_comp_equiv (dual2EquivIdx m₀ m₁ m₂)
  have h2 := measurePreserving_sum_to_prod
    (MeasurePreserving.id (Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1))
    (measurePreserving_sum_to_prod
      (MeasurePreserving.id (Measure.pi fun _ : Fin m₂ ↦ gaussianReal 0 1))
      (measurePreserving_sum_to_prod
        (MeasurePreserving.id (Measure.pi fun _ : Fin m₀ ↦ gaussianReal 0 1))
        (MeasurePreserving.id (Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1))))
  have heq : dual2OfFlat (m₀ := m₀) (m₁ := m₁) (m₂ := m₂) =
      (fun g : Fin m₁ ⊕ (Fin m₂ ⊕ (Fin m₀ ⊕ Fin m₁)) → ℝ ↦
        (g ∘ Sum.inl, (g ∘ Sum.inr) ∘ Sum.inl, ((g ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl,
          ((g ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) ∘
        fun h : Dual2Idx m₀ m₁ m₂ → ℝ ↦ h ∘ ⇑(dual2EquivIdx m₀ m₁ m₂) := by
    ext h <;> rfl
  rw [heq]; exact h2.comp h1

/-- `dual2MeasEquiv` preserves standard Gaussian product measure. -/
theorem measurePreserving_dual2MeasEquiv (m₀ m₁ m₂ : ℕ) :
    MeasurePreserving (⇑(dual2MeasEquiv m₀ m₁ m₂))
      (Measure.pi fun _ : Dual2Idx m₀ m₁ m₂ ↦ gaussianReal 0 1)
      (gaussianDual2Measure m₀ m₁ m₂) := by
  change MeasurePreserving (dual2OfFlat (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)) _ _
  exact measurePreserving_dual2OfFlat m₀ m₁ m₂

/-- Flat Gaussian index type for the 3-layer primal matrix triple `(A₁, (A₂, A₃))`. -/
abbrev Primal3Idx (m₀ m₁ m₂ m₃ : ℕ) :=
  (Fin m₁ × Fin m₀) ⊕ ((Fin m₂ × Fin m₁) ⊕ (Fin m₃ × Fin m₂))

/-- Flat Gaussian index type for `GaussianDual3 m₀ m₁ m₂ m₃`. -/
abbrev Dual3Idx (m₀ m₁ m₂ m₃ : ℕ) :=
  (Fin m₁ ⊕ Fin m₀) ⊕ ((Fin m₂ ⊕ Fin m₁) ⊕ (Fin m₃ ⊕ Fin m₂))

/-- Reconstruction of `(A₁, (A₂, A₃))` from flat i.i.d. standard normal coordinates. -/
def primal3OfFlat {m₀ m₁ m₂ m₃ : ℕ} (g : Primal3Idx m₀ m₁ m₂ m₃ → ℝ) :
    Matrix (Fin m₁) (Fin m₀) ℝ × (Matrix (Fin m₂) (Fin m₁) ℝ × Matrix (Fin m₃) (Fin m₂) ℝ) :=
  (Matrix.of fun i a ↦ g (.inl (i, a)),
    (Matrix.of fun j i ↦ g (.inr (.inl (j, i))), Matrix.of fun k j ↦ g (.inr (.inr (k, j)))))

/-- Reconstruction of `G : GaussianDual3 m₀ m₁ m₂ m₃` from layer-grouped flat coordinates. -/
def dual3OfFlat {m₀ m₁ m₂ m₃ : ℕ} (h : Dual3Idx m₀ m₁ m₂ m₃ → ℝ) :
    GaussianDual3 m₀ m₁ m₂ m₃ :=
  (h ∘ .inl ∘ .inl, h ∘ .inr ∘ .inl ∘ .inl, h ∘ .inr ∘ .inr ∘ .inl,
    h ∘ .inl ∘ .inr, h ∘ .inr ∘ .inl ∘ .inr, h ∘ .inr ∘ .inr ∘ .inr)

/-- Measurable equivalence for flat 3-layer primal matrix coordinates. -/
def primal3MeasEquiv (m₀ m₁ m₂ m₃ : ℕ) :
    (Primal3Idx m₀ m₁ m₂ m₃ → ℝ) ≃ᵐ
      Matrix (Fin m₁) (Fin m₀) ℝ ×
        (Matrix (Fin m₂) (Fin m₁) ℝ × Matrix (Fin m₃) (Fin m₂) ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Primal3Idx m₀ m₁ m₂ m₃ ↦ ℝ)).trans
    ((matrixFlatEquiv m₁ m₀).prodCongr
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).trans
        ((matrixFlatEquiv m₂ m₁).prodCongr (matrixFlatEquiv m₃ m₂))))

private def dual3EquivIdx (m₀ m₁ m₂ m₃ : ℕ) :
    (Fin m₁ ⊕ (Fin m₂ ⊕ (Fin m₃ ⊕ (Fin m₀ ⊕ (Fin m₁ ⊕ Fin m₂))))) ≃
      Dual3Idx m₀ m₁ m₂ m₃ where
  toFun := fun
    | .inl i => .inl (.inl i) | .inr (.inl j) => .inr (.inl (.inl j))
    | .inr (.inr (.inl k)) => .inr (.inr (.inl k))
    | .inr (.inr (.inr (.inl a))) => .inl (.inr a)
    | .inr (.inr (.inr (.inr (.inl i)))) => .inr (.inl (.inr i))
    | .inr (.inr (.inr (.inr (.inr j)))) => .inr (.inr (.inr j))
  invFun := fun
    | .inl (.inl i) => .inl i | .inl (.inr a) => .inr (.inr (.inr (.inl a)))
    | .inr (.inl (.inl j)) => .inr (.inl j)
    | .inr (.inl (.inr i)) => .inr (.inr (.inr (.inr (.inl i))))
    | .inr (.inr (.inl k)) => .inr (.inr (.inl k))
    | .inr (.inr (.inr j)) => .inr (.inr (.inr (.inr (.inr j))))
  left_inv := by rintro (_ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro ((_ | _) | (_ | _) | (_ | _)) <;> rfl

/-- Measurable equivalence for flat 3-layer Gaussian dual coordinates. -/
def dual3MeasEquiv (m₀ m₁ m₂ m₃ : ℕ) :
    (Dual3Idx m₀ m₁ m₂ m₃ → ℝ) ≃ᵐ GaussianDual3 m₀ m₁ m₂ m₃ :=
  ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (dual3EquivIdx m₀ m₁ m₂ m₃)).symm).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).trans ((MeasurableEquiv.refl _).prodCongr
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).trans ((MeasurableEquiv.refl _).prodCongr
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).trans ((MeasurableEquiv.refl _).prodCongr
          ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).trans ((MeasurableEquiv.refl _).prodCongr
            (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ))))))))))

/-- Unfolding lemma for `primal3OfFlat`. -/
theorem primal3OfFlat_def {m₀ m₁ m₂ m₃ : ℕ} (g : Primal3Idx m₀ m₁ m₂ m₃ → ℝ) :
    primal3OfFlat g = (Matrix.of fun i a ↦ g (.inl (i, a)),
      (Matrix.of fun j i ↦ g (.inr (.inl (j, i))),
        Matrix.of fun k j ↦ g (.inr (.inr (k, j))))) := by
  unfold primal3OfFlat; rfl

/-- Unfolding lemma for `dual3OfFlat`. -/
theorem dual3OfFlat_def {m₀ m₁ m₂ m₃ : ℕ} (h : Dual3Idx m₀ m₁ m₂ m₃ → ℝ) :
    dual3OfFlat h = (h ∘ .inl ∘ .inl, h ∘ .inr ∘ .inl ∘ .inl, h ∘ .inr ∘ .inr ∘ .inl,
      h ∘ .inl ∘ .inr, h ∘ .inr ∘ .inl ∘ .inr, h ∘ .inr ∘ .inr ∘ .inr) := by
  unfold dual3OfFlat; rfl

/-- Evaluation of `primal3MeasEquiv` equals `primal3OfFlat`. -/
theorem primal3MeasEquiv_apply {m₀ m₁ m₂ m₃ : ℕ} (g : Primal3Idx m₀ m₁ m₂ m₃ → ℝ) :
    primal3MeasEquiv m₀ m₁ m₂ m₃ g = primal3OfFlat g := by
  unfold primal3MeasEquiv primal3OfFlat matrixFlatEquiv
  rfl

/-- Evaluation of `dual3MeasEquiv` equals `dual3OfFlat`. -/
theorem dual3MeasEquiv_apply {m₀ m₁ m₂ m₃ : ℕ} (h : Dual3Idx m₀ m₁ m₂ m₃ → ℝ) :
    dual3MeasEquiv m₀ m₁ m₂ m₃ h = dual3OfFlat h := by
  unfold dual3MeasEquiv dual3OfFlat dual3EquivIdx
  rfl

/-- `primal3MeasEquiv` preserves standard Gaussian product measure. -/
theorem measurePreserving_primal3MeasEquiv (m₀ m₁ m₂ m₃ : ℕ) :
    MeasurePreserving (⇑(primal3MeasEquiv m₀ m₁ m₂ m₃))
      (Measure.pi fun _ : Primal3Idx m₀ m₁ m₂ m₃ ↦ gaussianReal 0 1)
      ((stdGaussianMatrix m₁ m₀).prod
        ((stdGaussianMatrix m₂ m₁).prod (stdGaussianMatrix m₃ m₂))) := by
  change MeasurePreserving (primal3OfFlat (m₀ := m₀) (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) _ _
  exact measurePreserving_sum_to_prod (measurePreserving_of_pi_stdGaussianMatrix m₁ m₀)
    (measurePreserving_sum_to_prod (measurePreserving_of_pi_stdGaussianMatrix m₂ m₁)
      (measurePreserving_of_pi_stdGaussianMatrix m₃ m₂))

/-- `dual3OfFlat` pushes the flat standard Gaussian product measure onto `gaussianDual3Measure`. -/
theorem measurePreserving_dual3OfFlat (m₀ m₁ m₂ m₃ : ℕ) :
    MeasurePreserving (dual3OfFlat (m₀ := m₀) (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))
      (Measure.pi fun _ : Dual3Idx m₀ m₁ m₂ m₃ ↦ gaussianReal 0 1)
      (gaussianDual3Measure m₀ m₁ m₂ m₃) := by
  rw [gaussianDual3Measure_def]
  have h1 := measurePreserving_comp_equiv (dual3EquivIdx m₀ m₁ m₂ m₃)
  have h2 := measurePreserving_sum_to_prod
    (MeasurePreserving.id (Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1))
    (measurePreserving_sum_to_prod
      (MeasurePreserving.id (Measure.pi fun _ : Fin m₂ ↦ gaussianReal 0 1))
      (measurePreserving_sum_to_prod
        (MeasurePreserving.id (Measure.pi fun _ : Fin m₃ ↦ gaussianReal 0 1))
        (measurePreserving_sum_to_prod
          (MeasurePreserving.id (Measure.pi fun _ : Fin m₀ ↦ gaussianReal 0 1))
          (measurePreserving_sum_to_prod
            (MeasurePreserving.id (Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1))
            (MeasurePreserving.id (Measure.pi fun _ : Fin m₂ ↦ gaussianReal 0 1))))))
  have heq : dual3OfFlat (m₀ := m₀) (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) =
      (fun g : Fin m₁ ⊕ (Fin m₂ ⊕ (Fin m₃ ⊕ (Fin m₀ ⊕ (Fin m₁ ⊕ Fin m₂)))) → ℝ ↦
        (g ∘ Sum.inl, (g ∘ Sum.inr) ∘ Sum.inl, ((g ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl,
          (((g ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl,
          ((((g ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl,
          ((((g ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr)) ∘
        fun h : Dual3Idx m₀ m₁ m₂ m₃ → ℝ ↦ h ∘ ⇑(dual3EquivIdx m₀ m₁ m₂ m₃) := by
    ext h <;> rfl
  rw [heq]; exact h2.comp h1

/-- `dual3MeasEquiv` preserves standard Gaussian product measure. -/
theorem measurePreserving_dual3MeasEquiv (m₀ m₁ m₂ m₃ : ℕ) :
    MeasurePreserving (⇑(dual3MeasEquiv m₀ m₁ m₂ m₃))
      (Measure.pi fun _ : Dual3Idx m₀ m₁ m₂ m₃ ↦ gaussianReal 0 1)
      (gaussianDual3Measure m₀ m₁ m₂ m₃) := by
  change MeasurePreserving (dual3OfFlat (m₀ := m₀) (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) _ _
  exact measurePreserving_dual3OfFlat m₀ m₁ m₂ m₃

/-! ### Part 4: Gaussian Operator-Norm Tails and Asymptotic Probability Helpers -/

/-- Euclidean operator-norm bound `euclNorm (M.mulVec v) ≤ ‖M‖_{op} * euclNorm v`. -/
theorem euclNorm_mulVec_le_of_opNorm {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) (v : Fin k → ℝ) :
    euclNorm (M.mulVec v) ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ * euclNorm v := by
  rw [euclNorm_eq_norm_toLp, euclNorm_eq_norm_toLp]
  have hact : WithLp.toLp 2 (M.mulVec v) =
      M.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 v) := rfl
  rw [hact]
  exact ContinuousLinearMap.le_opNorm _ _

private lemma opNorm_one_le (d : ℕ) :
    ‖(1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  have hv : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin.toContinuousLinearMap v = v := by
    ext i; simp
  rw [hv, one_mul]

private lemma trace_one_transpose_mul_one (d : ℕ) :
    ((1 : Matrix (Fin d) (Fin d) ℝ)ᵀ * (1 : Matrix (Fin d) (Fin d) ℝ)).trace = (d : ℝ) := by
  simp [Matrix.trace, Matrix.diag]

/-- One-sided Gaussian operator-norm upper tail:
`ℙ(‖G‖_{op} > √r + √k + u) ≤ exp (-u² / 2)` for `u ≥ 0`. -/
theorem measureReal_opNorm_stdGaussianMatrix_gt_le (r k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (stdGaussianMatrix r k).real
        {G | √(r : ℝ) + √(k : ℝ) + u < ‖G.toEuclideanLin.toContinuousLinearMap‖} ≤
      Real.exp (-u ^ 2 / 2) := by
  let T : Matrix (Fin r) (Fin r) ℝ := 1
  let S : Matrix (Fin k) (Fin k) ℝ := 1
  have hT := opNorm_one_le r
  have hS := opNorm_one_le k
  have htrT : ((1 : Matrix (Fin r) (Fin r) ℝ)ᵀ * 1).trace = (r : ℝ) := trace_one_transpose_mul_one r
  have htrS : ((1 : Matrix (Fin k) (Fin k) ℝ)ᵀ * 1).trace = (k : ℝ) := trace_one_transpose_mul_one k
  have hsub : {G : Matrix (Fin r) (Fin k) ℝ |
        √(r : ℝ) + √(k : ℝ) + u < ‖G.toEuclideanLin.toContinuousLinearMap‖} ⊆
      {G | ‖T.toEuclideanLin.toContinuousLinearMap‖ * √(Sᵀ * S).trace +
          √(Tᵀ * T).trace * ‖S.toEuclideanLin.toContinuousLinearMap‖ +
          u * ‖T.toEuclideanLin.toContinuousLinearMap‖ *
            ‖S.toEuclideanLin.toContinuousLinearMap‖ <
        ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    have hTGS : T * G * S = G := by simp [T, S]
    have htrT' : (Tᵀ * T).trace = (r : ℝ) := htrT
    have htrS' : (Sᵀ * S).trace = (k : ℝ) := htrS
    rw [hTGS, htrT', htrS']
    have h1 : ‖T.toEuclideanLin.toContinuousLinearMap‖ * √(k : ℝ) ≤ √(k : ℝ) :=
      mul_le_of_le_one_left (Real.sqrt_nonneg _) hT
    have h2 : √(r : ℝ) * ‖S.toEuclideanLin.toContinuousLinearMap‖ ≤ √(r : ℝ) :=
      mul_le_of_le_one_right (Real.sqrt_nonneg _) hS
    have h3 : u * ‖T.toEuclideanLin.toContinuousLinearMap‖ *
        ‖S.toEuclideanLin.toContinuousLinearMap‖ ≤ u := by
      calc u * ‖T.toEuclideanLin.toContinuousLinearMap‖ *
            ‖S.toEuclideanLin.toContinuousLinearMap‖
          ≤ u * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hT hu) hS (norm_nonneg _)
              (mul_nonneg hu zero_le_one)
        _ = u := by ring
    linarith
  exact (measureReal_mono hsub).trans
    (TauCeti.Probability.measureReal_opNorm_mul_mul_stdGaussianMatrix_gt_le T S hu)

/-- Exponential decay `1 - C * exp (-a * n) → 1` along `n → ∞` for `a > 0`. -/
theorem tendsto_one_sub_const_mul_exp_neg_mul {C a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ 1 - C * Real.exp (-a * (n : ℝ))) atTop (nhds 1) := by
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-a * (n : ℝ))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_natCast_atTop_atTop)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hexp.const_mul C)

/-- Lower-squeeze limit `μ_n.real (S_n) → 1` whenever `1 - f n ≤ μ_n.real (S_n)` eventually and
`f n → 0`. -/
theorem tendsto_measureReal_one_of_one_sub_le {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (S : ∀ n, Set (Ω n)) (f : ℕ → ℝ) (hf : Tendsto f atTop (nhds 0))
    (hle : ∀ᶠ n : ℕ in atTop, 1 - f n ≤ (μ n).real (S n)) :
    Tendsto (fun n ↦ (μ n).real (S n)) atTop (nhds 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hf)
    tendsto_const_nhds hle (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- Union-bound convergence: if `μ_n.real (S_n) → 1` and `μ_n.real (T_n) → 1` with measurable
`S_n` and `T_n`, then `μ_n.real (S_n ∩ T_n) → 1`. -/
theorem tendsto_measureReal_inter_one {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (S T : ∀ n, Set (Ω n)) (hS_m : ∀ n, MeasurableSet (S n)) (hT_m : ∀ n, MeasurableSet (T n))
    (hS : Tendsto (fun n ↦ (μ n).real (S n)) atTop (nhds 1))
    (hT : Tendsto (fun n ↦ (μ n).real (T n)) atTop (nhds 1)) :
    Tendsto (fun n ↦ (μ n).real (S n ∩ T n)) atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (hS.add hT).sub (tendsto_const_nhds (x := (1 : ℝ))))
    tendsto_const_nhds (Eventually.of_forall fun n ↦ ?_)
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  have hcompl : (S n ∩ T n)ᶜ = (S n)ᶜ ∪ (T n)ᶜ := by ext x; simp
  have hle : (μ n).real (S n ∩ T n)ᶜ ≤ (μ n).real (S n)ᶜ + (μ n).real (T n)ᶜ := by
    rw [hcompl]; exact measureReal_union_le _ _
  rw [probReal_compl_eq_one_sub ((hS_m n).inter (hT_m n)), probReal_compl_eq_one_sub (hS_m n),
    probReal_compl_eq_one_sub (hT_m n)] at hle
  linarith

/-- Measurability of the operator-norm ball `{A | ‖A‖_{op} ≤ B}`. -/
theorem measurableSet_opNorm_le (r k : ℕ) (B : ℝ) :
    MeasurableSet {A : Matrix (Fin r) (Fin k) ℝ | ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ B} :=
  let L : Matrix (Fin r) (Fin k) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
    { toFun := fun A ↦ A.toEuclideanLin.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext v i; simp
      map_smul' := fun _ _ ↦ by ext v i; simp }
  (isClosed_le (continuous_norm.comp L.continuous_of_finiteDimensional)
    continuous_const).measurableSet

/-- Proportional-regime high-probability operator-norm bound: if `m₁ / n → α₁`, `m₀ / n → α₀`,
and `√α₁ + √α₀ < C`, then `ℙ(‖A‖_{op} ≤ C * √n) → 1`. -/
theorem tendsto_measureReal_opNorm_le {m₁ m₀ : ℕ → ℕ} {α₁ α₀ C : ℝ}
    (hm₁ : Tendsto (fun n ↦ (m₁ n : ℝ) / (n : ℝ)) atTop (nhds α₁))
    (hm₀ : Tendsto (fun n ↦ (m₀ n : ℝ) / (n : ℝ)) atTop (nhds α₀))
    (hC : √α₁ + √α₀ < C) :
    Tendsto (fun n ↦ (stdGaussianMatrix (m₁ n) (m₀ n)).real
        {A | ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ C * √(n : ℝ)})
      atTop (nhds 1) := by
  let δ : ℝ := (C - (√α₁ + √α₀)) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hC)
  have hs₁ : Tendsto (fun n ↦ √((m₁ n : ℝ) / (n : ℝ))) atTop (nhds (√α₁)) :=
    (Real.continuous_sqrt.tendsto α₁).comp hm₁
  have hs₀ : Tendsto (fun n ↦ √((m₀ n : ℝ) / (n : ℝ))) atTop (nhds (√α₀)) :=
    (Real.continuous_sqrt.tendsto α₀).comp hm₀
  have hsum : Tendsto (fun n ↦ √((m₁ n : ℝ) / (n : ℝ)) + √((m₀ n : ℝ) / (n : ℝ)))
      atTop (nhds (√α₁ + √α₀)) := hs₁.add hs₀
  refine tendsto_measureReal_one_of_one_sub_le
    (fun n ↦ stdGaussianMatrix (m₁ n) (m₀ n))
    (fun n ↦ {A | ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ C * √(n : ℝ)})
    (fun n ↦ Real.exp (-(δ ^ 2 / 2) * (n : ℝ)))
    (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
      (neg_lt_zero.mpr (by positivity)) tendsto_natCast_atTop_atTop)) ?_
  filter_upwards [Filter.eventually_ge_atTop 1,
    hsum.eventually (gt_mem_nhds (by linarith : √α₁ + √α₀ < √α₁ + √α₀ + δ))] with n hn hlt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hdiv : √(m₁ n : ℝ) + √(m₀ n : ℝ) =
      (√((m₁ n : ℝ) / (n : ℝ)) + √((m₀ n : ℝ) / (n : ℝ))) * √(n : ℝ) := by
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _)]
    field_simp [hsn_pos.ne']
  have hbound : √(m₁ n : ℝ) + √(m₀ n : ℝ) + δ * √(n : ℝ) ≤ C * √(n : ℝ) := by
    rw [hdiv]
    nlinarith [show √α₁ + √α₀ + 2 * δ = C by dsimp [δ]; ring]
  let B := √(m₁ n : ℝ) + √(m₀ n : ℝ) + δ * √(n : ℝ)
  have hsub : {A : Matrix (Fin (m₁ n)) (Fin (m₀ n)) ℝ |
      ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ B} ⊆
      {A | ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ C * √(n : ℝ)} :=
    fun _ hA ↦ hA.trans hbound
  have hms : MeasurableSet {A : Matrix (Fin (m₁ n)) (Fin (m₀ n)) ℝ |
      ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ B} := measurableSet_opNorm_le _ _ _
  have htail := measureReal_opNorm_stdGaussianMatrix_gt_le (m₁ n) (m₀ n)
    (mul_nonneg hδ.le hsn_pos.le)
  have hexp_eq : -(δ * √(n : ℝ)) ^ 2 / 2 = -(δ ^ 2 / 2) * (n : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hn_pos.le]; ring
  have htail' : (stdGaussianMatrix (m₁ n) (m₀ n)).real
      {A | B < ‖A.toEuclideanLin.toContinuousLinearMap‖} ≤ Real.exp (-(δ ^ 2 / 2) * (n : ℝ)) := by
    rwa [hexp_eq] at htail
  have hcompl := probReal_compl_eq_one_sub (μ := stdGaussianMatrix (m₁ n) (m₀ n)) hms
  have hcomp_eq : {A : Matrix (Fin (m₁ n)) (Fin (m₀ n)) ℝ |
      ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ B}ᶜ =
      {A | B < ‖A.toEuclideanLin.toContinuousLinearMap‖} := by
    ext A; simp [not_le]
  rw [hcomp_eq] at hcompl
  have hmono := measureReal_mono (μ := stdGaussianMatrix (m₁ n) (m₀ n)) hsub
  linarith [htail', hcompl]

/-- High-probability `fRd > 0` transfer from Lipschitz concentration and convergence of mean. -/
theorem tendsto_measureReal_pos_of_concentration {GD : ℕ → Type*} [∀ n, MeasurableSpace (GD n)]
    (μ : ∀ n, Measure (GD n)) [∀ n, IsProbabilityMeasure (μ n)]
    (f : ∀ n, GD n → ℝ) (hf_m : ∀ n, Measurable (f n)) (V φ : ℝ) (hV : 0 < V) (hφ : 0 < φ)
    (hconv : ∃ L : ℝ, Tendsto (fun n ↦ ∫ G, f n G ∂(μ n)) atTop (nhds L))
    (hlim : φ = limUnder atTop fun n ↦ ∫ G, f n G ∂(μ n))
    (hconc : ∀ᶠ n : ℕ in atTop, (μ n).real {G | φ / 2 ≤ |f n G - ∫ G', f n G' ∂(μ n)|} ≤
      2 * Real.exp (-((n : ℝ) * (φ / 2) ^ 2 / (2 * V)))) :
    Tendsto (fun n ↦ (μ n).real {G | 0 < f n G}) atTop (nhds 1) := by
  obtain ⟨L, hL⟩ := hconv
  rw [hL.limUnder_eq] at hlim
  have hmean_ev : ∀ᶠ n : ℕ in atTop, φ / 2 < ∫ G, f n G ∂(μ n) :=
    (hlim ▸ hL).eventually (lt_mem_nhds (by linarith : φ / 2 < φ))
  refine tendsto_measureReal_one_of_one_sub_le μ (fun n ↦ {G | 0 < f n G})
    (fun n ↦ 2 * Real.exp (-((φ / 2) ^ 2 / (2 * V)) * (n : ℝ)))
    (by simpa using (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
      (neg_lt_zero.mpr (by positivity)) tendsto_natCast_atTop_atTop)).const_mul (2 : ℝ)) ?_
  filter_upwards [hmean_ev, hconc] with n hmean hcn
  let Bad := {G | φ / 2 ≤ |f n G - ∫ G', f n G' ∂(μ n)|}
  have hBad_m : MeasurableSet Bad := measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((hf_m n).sub measurable_const))
  have hgood_sub : Badᶜ ⊆ {G | 0 < f n G} := fun G hG ↦ by
    simp only [Bad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hG ⊢
    linarith [(abs_lt.mp hG).1]
  have h1 : 1 - (μ n).real Bad ≤ (μ n).real {G | 0 < f n G} := by
    rw [← probReal_compl_eq_one_sub hBad_m]; exact measureReal_mono hgood_sub
  have hexp_eq : -((n : ℝ) * (φ / 2) ^ 2 / (2 * V)) = -((φ / 2) ^ 2 / (2 * V)) * (n : ℝ) := by
    ring
  rw [hexp_eq] at hcn; linarith

end

end Papers.arxiv_2412_19677
