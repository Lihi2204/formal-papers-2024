module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Piotr Godlewski, "Some
   remarks on the Gram-Schmidt walk algorithm and consequences for Komlos conjecture",
   arXiv:2404.03534, https://arxiv.org/abs/2404.03534. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2404_03534.GSWAlgorithm
public import Papers.arxiv_2404_03534.GaussianComparison

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Augmented GSW Tilted Measure, Second-Moment Split, and Parameter Counterexamples

This module formalizes the augmented Komlós matrix $\bar{M} = 2^{-1/2}(M^\top, \mathrm{Id}_n)^\top$,
its GSW endpoint distribution $\bar{X}$, the half-variance $V$, the good event $B$, the
exponentially tilted sign-vector measure $Y$, the first-moment lower and upper slab bounds, the
Fubini and Paley–Zygmund second-moment decomposition into small-overlap and large-overlap regimes,
and explicit Komlós-matrix counterexamples to the final parameter specializations in Section 8 of
Bednorz and Godlewski (`arXiv:2404.03534v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_03534.augmentedMatrix`, `isKomlosMatrix_augmentedMatrix`, `embedTop`,
  `embedBot`, `inner_augmentedMatrix_mulVec_embedTop`, `inner_augmentedMatrix_mulVec_embedBot`:
  augmented $(d + n) \times n$ Komlós matrix and Euclidean block embeddings.
* `Papers.arxiv_2404_03534.augmentedGSWMeasure`, `augmentedGSWOutput`, `gswHalfVariance`,
  `gswGoodSet`, `augmentedGSWMeasure_goodSet_ge`, `gswTiltNorm`, `gswOutcomeTiltedWeight`,
  `gswOutcomeTiltedMeasure`, `gswTiltedMeasure`, `isProbabilityMeasure_gswTiltedMeasure`:
  augmented GSW law, Markov bound on the good event, normalization $W$, and tilted distribution.
* `Papers.arxiv_2404_03534.integral_slab_gswOutcomeTiltedMeasure_ge`,
  `integral_slab_gswTiltedMeasure_ge`, `integral_mul_slab_gswOutcomeTiltedMeasure_le`,
  `sum_gswOutcomeTiltedWeight_le_of_good`, `integral_sq_tilted_slab_eq_split`,
  `small_overlap_double_sum_le`, `large_overlap_double_sum_le`,
  `gaussianMatrixMeasure_pos_tilted_slab_ge`: first-moment bounds, overlap split, and
  Paley–Zygmund positive-measure inequality.
* `Papers.arxiv_2404_03534.paddedIdentityMatrix`, `isKomlosMatrix_paddedIdentityMatrix`,
  `gswHalfVariance_paddedIdentityMatrix`, `section8_delta_ge_thirty_two_of_kappa_le_sixteen`,
  `tendsto_section8_delta_atTop_of_kappa_lt_sixteen`, `section8_exp_exponent_paddedIdentityMatrix`,
  `tendsto_section8_exp_exponent_atTop_of_kappa_lt_sixteen`,
  `section8_third_factor_paddedIdentityMatrix_at_log_sq`: Komlós counterexamples for the
  concluding parameter choices.

## Source correspondence

* Section 5 (`main.tex:529–595`): `augmentedMatrix`, `isKomlosMatrix_augmentedMatrix`, `embedTop`,
  `embedBot`, `augmentedGSWMeasure`, `gswHalfVariance`, `gswGoodSet`, `gswTiltNorm`,
  `gswTiltedMeasure`, `gaussianMatrixMeasure_pos_tilted_slab_ge`.
* Section 7 (`main.tex:760–797`, equations `(eq:4.1)` and `(eq:4.3)`):
  `integral_slab_gswOutcomeTiltedMeasure_ge`, `integral_slab_gswTiltedMeasure_ge`,
  `integral_slab_gswOutcomeTiltedMeasure_le`, `integral_sq_tilted_slab_eq_split`.
* Section 8 (`main.tex:806–808, 816–818`): `sum_gswOutcomeTiltedWeight_le_of_good`,
  `large_overlap_double_sum_le`.
* Section 9 (`main.tex:883–888, 997–1049`): `small_overlap_double_sum_le`,
  `paddedIdentityMatrix`, and parameter-specialization counterexamples.

## Formalization Notes

* In `main.tex:997–1049` (`arXiv:2404.03534v1`, second section numbered 8 in the source), the
  concluding specialization $n = \kappa d \log d$, $\varepsilon = \sigma \sqrt{\log d}\,
  d^{-\kappa / 32}$, $\delta = 32 d^{1/2 - \kappa / 32}$, and $C = (\log d)^2$ requires
  $\kappa > 16$ (so that $1/2 - \kappa / 32 < 0$) and $C = o((\log d)^2)$ (so that
  $32 d C V / (\sigma^2 n^2) \to 0$ when $V = d / 2$): on `paddedIdentityMatrix d n`
  (`V = d / 2`), for $\kappa \le 16$ we have $\delta \ge 32$ and for $\kappa < 16$ the exponential
  factor $d^2 \varepsilon^2 C V / (\sigma^4 n^2)$ diverges as $d \to \infty$, while at
  $C = (\log d)^2$ the factor $(1 + 32 d C V / (\sigma^2 n^2))^{1/4}$ equals the constant
  $(1 + 16 / (\sigma^2 \kappa^2))^{1/4} > 1$.
-/

@[expose] public section

namespace Papers.arxiv_2404_03534

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open scoped RealInnerProductSpace BigOperators ENNReal NNReal

variable {d n : ℕ}

/-! ### Section 1: Augmented Komlós Matrix and Block Embeddings -/

/-- Augmented $(d + n) \times n$ matrix $\bar{M} = 2^{-1/2} (M^\top, \mathrm{Id}_n)^\top$. -/
noncomputable def augmentedMatrix (M : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin (d + n)) (Fin n) ℝ :=
  Fin.addCases (fun i j ↦ (1 / √2) * M i j) (fun j₁ j₂ ↦ if j₁ = j₂ then 1 / √2 else 0)

/-- Explicit definitional formula for `augmentedMatrix`. -/
theorem augmentedMatrix_def (M : Matrix (Fin d) (Fin n) ℝ) :
    augmentedMatrix M = Fin.addCases (fun i j ↦ (1 / √2) * M i j)
      (fun j₁ j₂ ↦ if j₁ = j₂ then 1 / √2 else 0) := rfl

/-- Top-block entry of `augmentedMatrix M` at `Fin.castAdd n i`. -/
@[simp, grind =]
theorem augmentedMatrix_castAdd (M : Matrix (Fin d) (Fin n) ℝ) (i : Fin d) (j : Fin n) :
    augmentedMatrix M (Fin.castAdd n i) j = (1 / √2) * M i j := by simp [augmentedMatrix]

/-- Bottom-block entry of `augmentedMatrix M` at `Fin.natAdd d j₁`. -/
@[simp, grind =]
theorem augmentedMatrix_natAdd (M : Matrix (Fin d) (Fin n) ℝ) (j₁ j₂ : Fin n) :
    augmentedMatrix M (Fin.natAdd d j₁) j₂ = if j₁ = j₂ then 1 / √2 else 0 := by
  simp [augmentedMatrix]

/-- Top-block coordinate of `(augmentedMatrix M).mulVec x`. -/
@[simp, grind =]
theorem augmentedMatrix_mulVec_castAdd (M : Matrix (Fin d) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin d) :
    (augmentedMatrix M).mulVec x (Fin.castAdd n i) = (1 / √2) * M.mulVec x i := by
  simp only [Matrix.mulVec, dotProduct, augmentedMatrix_castAdd, mul_assoc, ← Finset.mul_sum]

/-- Bottom-block coordinate of `(augmentedMatrix M).mulVec x`. -/
@[simp, grind =]
theorem augmentedMatrix_mulVec_natAdd (M : Matrix (Fin d) (Fin n) ℝ) (x : Fin n → ℝ) (j : Fin n) :
    (augmentedMatrix M).mulVec x (Fin.natAdd d j) = (1 / √2) * x j := by
  simp [Matrix.mulVec, dotProduct]

/-- If $M$ is a Komlós matrix, then its vertical augmentation $\bar{M}$ is also a Komlós matrix. -/
theorem isKomlosMatrix_augmentedMatrix {M : Matrix (Fin d) (Fin n) ℝ} (hM : IsKomlosMatrix M) :
    IsKomlosMatrix (augmentedMatrix M) := by
  rw [isKomlosMatrix_iff_sum_sq_le_one] at hM ⊢; intro j; rw [Fin.sum_univ_add]
  have hsq : (1 / √(2 : ℝ)) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have htop : ∑ i : Fin d, (augmentedMatrix M (Fin.castAdd n i) j) ^ 2 ≤ 1 / 2 := by
    calc
      ∑ i : Fin d, (augmentedMatrix M (Fin.castAdd n i) j) ^ 2
        = ∑ i : Fin d, (1 / √(2 : ℝ)) ^ 2 * (M i j) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [augmentedMatrix_castAdd, mul_pow]
      _ = (1 / 2) * ∑ i : Fin d, (M i j) ^ 2 := by rw [← Finset.mul_sum, hsq]
      _ ≤ (1 / 2) * 1 := mul_le_mul_of_nonneg_left (hM j) (by positivity)
      _ = 1 / 2 := mul_one _
  have hbot : ∑ j₁ : Fin n, (augmentedMatrix M (Fin.natAdd d j₁) j) ^ 2 = 1 / 2 := by
    rw [Fintype.sum_eq_single j]; · simp
    intro j₁ hj₁; simp [hj₁]
  linarith

/-- Embedding $w \in \mathbb{R}^d$ into the first $d$ coordinates of $\mathbb{R}^{d + n}$. -/
noncomputable def embedTop {d n : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + n)) := WithLp.toLp 2 (Fin.addCases w.ofLp (0 : Fin n → ℝ))

/-- Explicit definitional formula for `embedTop`. -/
theorem embedTop_def {d n : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    embedTop (n := n) w = WithLp.toLp 2 (Fin.addCases w.ofLp (0 : Fin n → ℝ)) := rfl

/-- Top-block coordinate evaluation of `embedTop`. -/
@[simp, grind =]
theorem embedTop_castAdd {d n : ℕ} (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (embedTop (n := n) w).ofLp (Fin.castAdd n i) = w.ofLp i := by simp [embedTop]

/-- Bottom-block coordinate evaluation of `embedTop`. -/
@[simp, grind =]
theorem embedTop_natAdd {d n : ℕ} (w : EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    (embedTop (n := n) w).ofLp (Fin.natAdd d j) = 0 := by simp [embedTop]

/-- Embedding $v \in \mathbb{R}^n$ into the last $n$ coordinates of $\mathbb{R}^{d + n}$. -/
noncomputable def embedBot {d n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (d + n)) := WithLp.toLp 2 (Fin.addCases (0 : Fin d → ℝ) v.ofLp)

/-- Explicit definitional formula for `embedBot`. -/
theorem embedBot_def {d n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    embedBot (d := d) v = WithLp.toLp 2 (Fin.addCases (0 : Fin d → ℝ) v.ofLp) := rfl

/-- Top-block coordinate evaluation of `embedBot`. -/
@[simp, grind =]
theorem embedBot_castAdd {d n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin d) :
    (embedBot (d := d) v).ofLp (Fin.castAdd n i) = 0 := by simp [embedBot]

/-- Bottom-block coordinate evaluation of `embedBot`. -/
@[simp, grind =]
theorem embedBot_natAdd {d n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (embedBot (d := d) v).ofLp (Fin.natAdd d j) = v.ofLp j := by simp [embedBot]

/-- `embedTop` preserves the Euclidean norm. -/
@[simp]
theorem norm_embedTop (w : EuclideanSpace ℝ (Fin d)) : ‖embedTop (n := n) w‖ = ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_add]; simp

/-- `embedBot` preserves the Euclidean norm. -/
@[simp]
theorem norm_embedBot (v : EuclideanSpace ℝ (Fin n)) : ‖embedBot (d := d) v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_add]; simp

/-- Inner product of $\bar{M} x$ against the top-block vector $(w, 0)$. -/
theorem inner_augmentedMatrix_mulVec_embedTop (M : Matrix (Fin d) (Fin n) ℝ) (x : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    ⟪WithLp.toLp 2 ((augmentedMatrix M).mulVec x), embedTop w⟫_ℝ =
      (1 / √2) * ⟪WithLp.toLp 2 (M.mulVec x), w⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_add, Finset.mul_sum, embedTop_castAdd, embedTop_natAdd,
    augmentedMatrix_mulVec_castAdd, RCLike.inner_apply, conj_trivial, zero_mul,
    Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Inner product of $\bar{M} x$ against the bottom-block vector $(0, v)$. -/
theorem inner_augmentedMatrix_mulVec_embedBot (M : Matrix (Fin d) (Fin n) ℝ) (x : Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪WithLp.toLp 2 ((augmentedMatrix M).mulVec x), embedBot v⟫_ℝ =
      (1 / √2) * ∑ j : Fin n, x j * v.ofLp j := by
  simp only [PiLp.inner_apply, Fin.sum_univ_add, Finset.mul_sum, embedBot_castAdd, embedBot_natAdd,
    augmentedMatrix_mulVec_natAdd, RCLike.inner_apply, conj_trivial, zero_mul,
    Finset.sum_const_zero, zero_add]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Section 2: Augmented GSW Law, Half-Variance, Good Event, and Tilted Measure -/

/-- Discrete probability measure of the GSW walk run on `augmentedMatrix M`. -/
noncomputable def augmentedGSWMeasure (M : Matrix (Fin d) (Fin n) ℝ) : Measure (GSWOutcome n) :=
  gswMeasure (augmentedMatrix M)

/-- Explicit definitional formula for `augmentedGSWMeasure`. -/
theorem augmentedGSWMeasure_def (M : Matrix (Fin d) (Fin n) ℝ) :
    augmentedGSWMeasure M = gswMeasure (augmentedMatrix M) := rfl

/-- `augmentedGSWMeasure M` is a probability measure. -/
instance instIsProbabilityMeasureAugmentedGSWMeasure (M : Matrix (Fin d) (Fin n) ℝ) :
    IsProbabilityMeasure (augmentedGSWMeasure M) :=
  instIsProbabilityMeasureGSWMeasure (augmentedMatrix M)

/-- Terminal sign output $\bar{X} \in \{\pm 1\}^n$ of GSW on `augmentedMatrix M`. -/
noncomputable def augmentedGSWOutput (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) :
    Fin n → ℝ := gswOutput (augmentedMatrix M) ω

/-- Explicit definitional formula for `augmentedGSWOutput`. -/
theorem augmentedGSWOutput_def (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) :
    augmentedGSWOutput M ω = gswOutput (augmentedMatrix M) ω := rfl

/-- Every output of the augmented GSW walk is a hypercube sign vector in $\{\pm 1\}^n$. -/
theorem isSignVector_augmentedGSWOutput (M : Matrix (Fin d) (Fin n) ℝ) (ω : GSWOutcome n) :
    Discrepancy.IsSignVector (augmentedGSWOutput M ω) :=
  isSignVector_gswOutput (augmentedMatrix M) ω

/-- Expectation under `augmentedGSWMeasure M` as a finite sum weighted by `gswWeight`. -/
theorem integral_augmentedGSWMeasure_eq_sum (M : Matrix (Fin d) (Fin n) ℝ)
    (f : GSWOutcome n → ℝ) :
    ∫ ω, f ω ∂(augmentedGSWMeasure M) = ∑ ω : GSWOutcome n, gswWeight (augmentedMatrix M) ω * f ω :=
  integral_gswMeasure_eq_sum (augmentedMatrix M) f

/-- Real-valued probability of an outcome event under `augmentedGSWMeasure M` as a finite sum. -/
theorem augmentedGSWMeasure_real_eq_sum (M : Matrix (Fin d) (Fin n) ℝ)
    (S : Set (GSWOutcome n)) [DecidablePred (· ∈ S)] :
    (augmentedGSWMeasure M).real S =
      ∑ ω : GSWOutcome n, if ω ∈ S then gswWeight (augmentedMatrix M) ω else 0 := by
  rw [← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet S),
    integral_augmentedGSWMeasure_eq_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_; split_ifs with hω <;> simp [hω]

/-- Half-expected squared Euclidean discrepancy $V = \frac{1}{2} \mathbb{E}[\lVert M \bar{X}
\rVert_2^2]$ under `augmentedGSWMeasure M`. -/
noncomputable def gswHalfVariance (M : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  (1 / 2) * ∫ ω, (∑ i : Fin d, (M.mulVec (augmentedGSWOutput M ω) i) ^ 2) ∂(augmentedGSWMeasure M)

/-- Explicit definitional formula for `gswHalfVariance`. -/
theorem gswHalfVariance_def (M : Matrix (Fin d) (Fin n) ℝ) :
    gswHalfVariance M = (1 / 2) * ∫ ω, (∑ i : Fin d, (M.mulVec (augmentedGSWOutput M ω) i) ^ 2)
      ∂(augmentedGSWMeasure M) := rfl

/-- Twice `gswHalfVariance M` equals $\mathbb{E}[\lVert M \bar{X} \rVert_2^2]$. -/
theorem two_mul_gswHalfVariance (M : Matrix (Fin d) (Fin n) ℝ) :
    2 * gswHalfVariance M =
      ∫ ω, (∑ i : Fin d, (M.mulVec (augmentedGSWOutput M ω) i) ^ 2) ∂(augmentedGSWMeasure M) := by
  rw [gswHalfVariance_def]; ring

/-- `gswHalfVariance M` is nonnegative. -/
theorem gswHalfVariance_nonneg (M : Matrix (Fin d) (Fin n) ℝ) : 0 ≤ gswHalfVariance M :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Good sign-vector set $B = \{x \in \{\pm 1\}^n \mid \lVert M x \rVert_2^2 \le 2 C V\}$. -/
def gswGoodSet (M : Matrix (Fin d) (Fin n) ℝ) (C : ℝ) : Set (Fin n → ℝ) :=
  {x | Discrepancy.IsSignVector x ∧ ∑ i : Fin d, (M.mulVec x i) ^ 2 ≤ 2 * C * gswHalfVariance M}

/-- Explicit definitional formula for `gswGoodSet`. -/
theorem gswGoodSet_def (M : Matrix (Fin d) (Fin n) ℝ) (C : ℝ) :
    gswGoodSet M C = {x | Discrepancy.IsSignVector x ∧
      ∑ i : Fin d, (M.mulVec x i) ^ 2 ≤ 2 * C * gswHalfVariance M} := rfl

/-- Membership characterization for `gswGoodSet`. -/
@[simp, grind =]
theorem mem_gswGoodSet_iff {M : Matrix (Fin d) (Fin n) ℝ} {C : ℝ} {x : Fin n → ℝ} :
    x ∈ gswGoodSet M C ↔
      Discrepancy.IsSignVector x ∧ ∑ i : Fin d, (M.mulVec x i) ^ 2 ≤ 2 * C * gswHalfVariance M :=
  Iff.rfl

/-- `gswGoodSet M C` is Borel measurable in $\mathbb{R}^n$. -/
theorem measurableSet_gswGoodSet (M : Matrix (Fin d) (Fin n) ℝ) (C : ℝ) :
    MeasurableSet (gswGoodSet M C) := by
  have hsign : MeasurableSet {x : Fin n → ℝ | Discrepancy.IsSignVector x} := by
    rw [show {x : Fin n → ℝ | Discrepancy.IsSignVector x} =
        ⋂ j : Fin n, {x : Fin n → ℝ | x j = 1 ∨ x j = -1} by ext x; simp]
    exact MeasurableSet.iInter fun j ↦
      ((measurableSet_singleton (1 : ℝ)).preimage (measurable_pi_apply j)).union
        ((measurableSet_singleton (-1 : ℝ)).preimage (measurable_pi_apply j))
  have hm : Measurable (fun x : Fin n → ℝ ↦ ∑ i : Fin d, (M.mulVec x i) ^ 2) := by
    simp only [Matrix.mulVec, dotProduct]; fun_prop
  exact hsign.inter (measurableSet_le hm measurable_const)

/-- Markov lower bound $\mathbb{P}(\bar{X} \in B) \ge 1 - C^{-1}$ for $C > 1$, valid whether
$V = 0$ or $V > 0$. -/
theorem augmentedGSWMeasure_goodSet_ge (M : Matrix (Fin d) (Fin n) ℝ) {C : ℝ} (hC : 1 < C) :
    1 - C⁻¹ ≤ (augmentedGSWMeasure M).real {ω | augmentedGSWOutput M ω ∈ gswGoodSet M C} := by
  classical
  have hC0 : 0 < C := zero_lt_one.trans hC
  let w : GSWOutcome n → ℝ := gswWeight (augmentedMatrix M)
  let q : GSWOutcome n → ℝ := fun ω ↦ ∑ i : Fin d, (M.mulVec (augmentedGSWOutput M ω) i) ^ 2
  have hq_nn : ∀ ω, 0 ≤ q ω := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw_nn : ∀ ω, 0 ≤ w ω := fun ω ↦ gswWeight_nonneg (augmentedMatrix M) ω
  have h2V : ∑ ω : GSWOutcome n, w ω * q ω = 2 * gswHalfVariance M := by
    rw [two_mul_gswHalfVariance, integral_augmentedGSWMeasure_eq_sum]
  rw [augmentedGSWMeasure_real_eq_sum]
  rcases eq_or_lt_of_le (gswHalfVariance_nonneg M) with hV0 | hVpos
  · have hsum0 : ∑ ω : GSWOutcome n, w ω * q ω = 0 := by linarith
    have hq_zero : ∀ ω : GSWOutcome n, q ω = 0 := fun ω ↦
      (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
        mul_nonneg (hw_nn u) (hq_nn u)).mp hsum0 ω (Finset.mem_univ ω))).resolve_left
        (gswWeight_pos (augmentedMatrix M) ω).ne'
    have hall : ∀ ω : GSWOutcome n, augmentedGSWOutput M ω ∈ gswGoodSet M C := fun ω ↦
      ⟨isSignVector_augmentedGSWOutput M ω, by simp [q, hq_zero ω, ← hV0]⟩
    have hsum1 : (∑ ω : GSWOutcome n,
        if ω ∈ {ω | augmentedGSWOutput M ω ∈ gswGoodSet M C} then w ω else 0) = 1 := by
      simp [w, hall]
    rw [hsum1]; linarith [inv_nonneg.mpr hC0.le]
  · let G : Set (GSWOutcome n) := {ω | augmentedGSWOutput M ω ∈ gswGoodSet M C}
    have hbad_le : (∑ ω : GSWOutcome n, if ω ∉ G then w ω else 0) *
        (2 * C * gswHalfVariance M) ≤ 2 * gswHalfVariance M := by
      rw [Finset.sum_mul, ← h2V]; refine Finset.sum_le_sum fun ω _ ↦ ?_
      by_cases hω : ω ∈ G
      · simp only [hω, not_true_eq_false, ↓reduceIte, zero_mul]
        exact mul_nonneg (hw_nn ω) (hq_nn ω)
      · simp only [hω, not_false_eq_true, ↓reduceIte]
        have hgt : 2 * C * gswHalfVariance M < q ω :=
          by_contra fun hle ↦ hω ⟨isSignVector_augmentedGSWOutput M ω, not_lt.mp hle⟩
        exact mul_le_mul_of_nonneg_left hgt.le (hw_nn ω)
    have hbad_inv : (∑ ω : GSWOutcome n, if ω ∉ G then w ω else 0) ≤ C⁻¹ :=
      ((le_div_iff₀ (by positivity : 0 < 2 * C * gswHalfVariance M)).mpr hbad_le).trans_eq
        (by field_simp [hVpos.ne', hC0.ne'])
    have hpart : (∑ ω : GSWOutcome n, if ω ∈ G then w ω else 0) +
        (∑ ω : GSWOutcome n, if ω ∉ G then w ω else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun ω _ ↦ ?_).trans (sum_gswWeight (augmentedMatrix M))
      by_cases hω : ω ∈ G <;> simp [hω, w]
    change 1 - C⁻¹ ≤ ∑ ω : GSWOutcome n, if ω ∈ G then w ω else 0; linarith

/-- Normalization constant $W = \mathbb{E}[\mathbf{1}_{\bar{X} \in B}
\exp(d \lVert M \bar{X} \rVert_2^2 / (2 \sigma^2 n))]$. -/
noncomputable def gswTiltNorm (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ) : ℝ :=
  ∫ ω, (gswGoodSet M C).indicator
    (fun x ↦ Real.exp (d * (∑ i : Fin d, (M.mulVec x i) ^ 2) / (2 * σ ^ 2 * n)))
    (augmentedGSWOutput M ω) ∂(augmentedGSWMeasure M)

/-- Explicit definitional formula for `gswTiltNorm`. -/
theorem gswTiltNorm_def (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ) :
    gswTiltNorm M σ C = ∫ ω, (gswGoodSet M C).indicator
      (fun x ↦ Real.exp (d * (∑ i : Fin d, (M.mulVec x i) ^ 2) / (2 * σ ^ 2 * n)))
      (augmentedGSWOutput M ω) ∂(augmentedGSWMeasure M) := rfl

/-- Conditional `ite` formula for `gswTiltNorm`. -/
theorem gswTiltNorm_eq_ite (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ)
    [DecidablePred (· ∈ gswGoodSet M C)] :
    gswTiltNorm M σ C = ∫ ω, (if augmentedGSWOutput M ω ∈ gswGoodSet M C then
        Real.exp (d * (∑ i : Fin d, (M.mulVec (augmentedGSWOutput M ω) i) ^ 2) / (2 * σ ^ 2 * n))
      else 0) ∂(augmentedGSWMeasure M) := by
  rw [gswTiltNorm_def]; congr with ω
  by_cases hω : augmentedGSWOutput M ω ∈ gswGoodSet M C <;> simp [hω]

/-- `gswTiltNorm M σ C` is always nonnegative. -/
theorem gswTiltNorm_nonneg (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ) : 0 ≤ gswTiltNorm M σ C := by
  refine integral_nonneg fun ω ↦ ?_
  by_cases hω : augmentedGSWOutput M ω ∈ gswGoodSet M C <;> simp [hω, Real.exp_nonneg]

/-- Lower bound $1 - C^{-1} \le W$ for $C > 1$. -/
theorem one_sub_inv_le_gswTiltNorm (M : Matrix (Fin d) (Fin n) ℝ) (σ : ℝ) {C : ℝ} (hC : 1 < C) :
    1 - C⁻¹ ≤ gswTiltNorm M σ C := by
  classical
  refine (augmentedGSWMeasure_goodSet_ge M hC).trans ?_
  rw [augmentedGSWMeasure_real_eq_sum, gswTiltNorm_def, integral_augmentedGSWMeasure_eq_sum]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases hω : augmentedGSWOutput M ω ∈ gswGoodSet M C
  · have hmem : ω ∈ {ω | augmentedGSWOutput M ω ∈ gswGoodSet M C} := hω
    simp only [hmem, ↓reduceIte, hω, Set.indicator_of_mem]
    exact le_mul_of_one_le_right (gswWeight_nonneg (augmentedMatrix M) ω) <| Real.one_le_exp <|
      div_nonneg (mul_nonneg (Nat.cast_nonneg d) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (by positivity)
  · simp only [Set.indicator_of_notMem hω, mul_zero]; split_ifs with hmem
    · exact absurd hmem hω
    · exact le_rfl

/-- Strict positivity $0 < W$ for $C > 1$. -/
theorem gswTiltNorm_pos (M : Matrix (Fin d) (Fin n) ℝ) (σ : ℝ) {C : ℝ} (hC : 1 < C) :
    0 < gswTiltNorm M σ C :=
  (sub_pos.mpr (inv_lt_one_of_one_lt₀ hC)).trans_le (one_sub_inv_le_gswTiltNorm M σ hC)

private lemma exp_goodSet_le (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ) {x : Fin n → ℝ}
    (hx : x ∈ gswGoodSet M C) :
    Real.exp ((d : ℝ) * (∑ i : Fin d, (M.mulVec x i) ^ 2) / (2 * σ ^ 2 * n)) ≤
      Real.exp ((d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * n)) := by
  rw [Real.exp_le_exp]
  have hnum : (d : ℝ) * (∑ i : Fin d, (M.mulVec x i) ^ 2) ≤ 2 * ((d : ℝ) * C * gswHalfVariance M) :=
    by linarith [mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg d)]
  calc
    (d : ℝ) * (∑ i : Fin d, (M.mulVec x i) ^ 2) / (2 * σ ^ 2 * n)
      ≤ 2 * ((d : ℝ) * C * gswHalfVariance M) / (2 * (σ ^ 2 * n)) := by
        rw [show 2 * σ ^ 2 * (n : ℝ) = 2 * (σ ^ 2 * n) by ring]
        exact div_le_div_of_nonneg_right hnum (by positivity)
    _ = (d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * n) := mul_div_mul_left _ _ two_ne_zero

/-- Upper bound $W \le \exp(d C V / (\sigma^2 n))$ on the tilt normalization constant. -/
theorem gswTiltNorm_le_exp (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ) :
    gswTiltNorm M σ C ≤ Real.exp (d * C * gswHalfVariance M / (σ ^ 2 * n)) := by
  rw [gswTiltNorm_def, integral_augmentedGSWMeasure_eq_sum]
  calc
    ∑ ω : GSWOutcome n, gswWeight (augmentedMatrix M) ω * (gswGoodSet M C).indicator
        (fun x ↦ Real.exp (d * (∑ i : Fin d, (M.mulVec x i) ^ 2) / (2 * σ ^ 2 * n)))
        (augmentedGSWOutput M ω)
      ≤ ∑ ω : GSWOutcome n, gswWeight (augmentedMatrix M) ω *
          Real.exp (d * C * gswHalfVariance M / (σ ^ 2 * n)) := by
        refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_
          (gswWeight_nonneg (augmentedMatrix M) ω)
        by_cases hω : augmentedGSWOutput M ω ∈ gswGoodSet M C
        · simp only [hω, Set.indicator_of_mem]; exact exp_goodSet_le M σ C hω
        · simp [hω, Real.exp_nonneg]
    _ = _ := by rw [← Finset.sum_mul, sum_gswWeight, one_mul]

/-- Tilted probability weight on `GSWOutcome n` supported on outcomes landing in `gswGoodSet`. -/
noncomputable def gswOutcomeTiltedWeight (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ)
    (ω : GSWOutcome n) : ℝ :=
  (gswGoodSet M C).indicator (fun x ↦ gswWeight (augmentedMatrix M) ω *
    Real.exp (d * (∑ i : Fin d, (M.mulVec x i) ^ 2) / (2 * σ ^ 2 * n)))
    (augmentedGSWOutput M ω) / gswTiltNorm M σ C

/-- Explicit definitional formula for `gswOutcomeTiltedWeight`. -/
theorem gswOutcomeTiltedWeight_def (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ) (ω : GSWOutcome n) :
    gswOutcomeTiltedWeight M σ C ω = (gswGoodSet M C).indicator
      (fun x ↦ gswWeight (augmentedMatrix M) ω *
        Real.exp (d * (∑ i : Fin d, (M.mulVec x i) ^ 2) / (2 * σ ^ 2 * n)))
      (augmentedGSWOutput M ω) / gswTiltNorm M σ C := rfl

/-- Conditional `ite` formula for `gswOutcomeTiltedWeight`. -/
theorem gswOutcomeTiltedWeight_eq_ite (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ) (ω : GSWOutcome n)
    [DecidablePred (· ∈ gswGoodSet M C)] :
    gswOutcomeTiltedWeight M σ C ω = (if augmentedGSWOutput M ω ∈ gswGoodSet M C then
        gswWeight (augmentedMatrix M) ω *
          Real.exp (d * (∑ i : Fin d, (M.mulVec (augmentedGSWOutput M ω) i) ^ 2) / (2 * σ ^ 2 * n))
      else 0) / gswTiltNorm M σ C := by
  by_cases hω : augmentedGSWOutput M ω ∈ gswGoodSet M C <;> simp [gswOutcomeTiltedWeight_def, hω]

/-- `gswOutcomeTiltedWeight` is always nonnegative. -/
theorem gswOutcomeTiltedWeight_nonneg (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ)
    (ω : GSWOutcome n) : 0 ≤ gswOutcomeTiltedWeight M σ C ω := by
  refine div_nonneg ?_ (gswTiltNorm_nonneg M σ C)
  by_cases hω : augmentedGSWOutput M ω ∈ gswGoodSet M C
  · simp only [hω, Set.indicator_of_mem]
    exact mul_nonneg (gswWeight_nonneg (augmentedMatrix M) ω) (Real.exp_nonneg _)
  · simp [hω]

/-- `gswOutcomeTiltedWeight` vanishes whenever `augmentedGSWOutput M ω ∉ gswGoodSet M C`. -/
theorem gswOutcomeTiltedWeight_eq_zero_of_notMem {M : Matrix (Fin d) (Fin n) ℝ} {σ C : ℝ}
    {ω : GSWOutcome n} (hω : augmentedGSWOutput M ω ∉ gswGoodSet M C) :
    gswOutcomeTiltedWeight M σ C ω = 0 := by simp [gswOutcomeTiltedWeight_def, hω]

/-- For $C > 1$, the tilted outcome weights sum to $1$. -/
@[simp]
theorem sum_gswOutcomeTiltedWeight (M : Matrix (Fin d) (Fin n) ℝ) (σ : ℝ) {C : ℝ} (hC : 1 < C) :
    ∑ ω : GSWOutcome n, gswOutcomeTiltedWeight M σ C ω = 1 := by
  simp only [gswOutcomeTiltedWeight_def, ← Finset.sum_div]
  have hnum : (∑ ω : GSWOutcome n, (gswGoodSet M C).indicator
      (fun x ↦ gswWeight (augmentedMatrix M) ω *
        Real.exp (d * (∑ i : Fin d, (M.mulVec x i) ^ 2) / (2 * σ ^ 2 * n)))
      (augmentedGSWOutput M ω)) = gswTiltNorm M σ C := by
    rw [gswTiltNorm_def, integral_augmentedGSWMeasure_eq_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : augmentedGSWOutput M ω ∈ gswGoodSet M C <;> simp [hω]
  rw [hnum]; exact div_self (gswTiltNorm_pos M σ hC).ne'

/-- Tilted discrete measure on `GSWOutcome n` with point masses `gswOutcomeTiltedWeight`. -/
noncomputable def gswOutcomeTiltedMeasure (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ) :
    Measure (GSWOutcome n) :=
  ∑ ω : GSWOutcome n, ENNReal.ofReal (gswOutcomeTiltedWeight M σ C ω) • Measure.dirac ω

/-- Explicit definitional formula for `gswOutcomeTiltedMeasure`. -/
theorem gswOutcomeTiltedMeasure_def (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ) :
    gswOutcomeTiltedMeasure M σ C =
      ∑ ω : GSWOutcome n, ENNReal.ofReal (gswOutcomeTiltedWeight M σ C ω) • Measure.dirac ω := rfl

/-- `gswOutcomeTiltedMeasure` is always a finite measure. -/
instance instIsFiniteMeasureGSWOutcomeTiltedMeasure (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ) :
    IsFiniteMeasure (gswOutcomeTiltedMeasure M σ C) := by
  refine ⟨?_⟩; rw [gswOutcomeTiltedMeasure_def]
  simp only [sum_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

/-- For $C > 1$, `gswOutcomeTiltedMeasure M σ C` is a probability measure. -/
theorem isProbabilityMeasure_gswOutcomeTiltedMeasure (M : Matrix (Fin d) (Fin n) ℝ) (σ : ℝ)
    {C : ℝ} (hC : 1 < C) : IsProbabilityMeasure (gswOutcomeTiltedMeasure M σ C) := by
  refine ⟨?_⟩; rw [gswOutcomeTiltedMeasure_def]
  simp only [sum_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ gswOutcomeTiltedWeight_nonneg M σ C ω),
    sum_gswOutcomeTiltedWeight M σ hC, ENNReal.ofReal_one]

/-- Integral with respect to `gswOutcomeTiltedMeasure` as a finite weighted sum. -/
theorem integral_gswOutcomeTiltedMeasure_eq_sum (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ)
    (f : GSWOutcome n → ℝ) : ∫ ω, f ω ∂(gswOutcomeTiltedMeasure M σ C) =
      ∑ ω : GSWOutcome n, gswOutcomeTiltedWeight M σ C ω * f ω := by
  rw [gswOutcomeTiltedMeasure_def, integral_finsetSum_measure fun ω _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (gswOutcomeTiltedWeight_nonneg M σ C ω), smul_eq_mul]

/-- Real measure of a set under `gswOutcomeTiltedMeasure` as a finite sum. -/
theorem gswOutcomeTiltedMeasure_real_eq_sum (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ)
    (S : Set (GSWOutcome n)) [DecidablePred (· ∈ S)] :
    (gswOutcomeTiltedMeasure M σ C).real S =
      ∑ ω : GSWOutcome n, if ω ∈ S then gswOutcomeTiltedWeight M σ C ω else 0 := by
  rw [← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet S),
    integral_gswOutcomeTiltedMeasure_eq_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_; split_ifs with hω <;> simp [hω]

/-- Exponentially tilted sign-vector distribution on $\mathbb{R}^n$, defined as the pushforward of
`gswOutcomeTiltedMeasure M σ C` along `augmentedGSWOutput M`. -/
noncomputable def gswTiltedMeasure (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ) :
    Measure (Fin n → ℝ) := (gswOutcomeTiltedMeasure M σ C).map (augmentedGSWOutput M)

/-- Explicit definitional formula for `gswTiltedMeasure`. -/
theorem gswTiltedMeasure_def (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ) :
    gswTiltedMeasure M σ C = (gswOutcomeTiltedMeasure M σ C).map (augmentedGSWOutput M) := rfl

/-- Decomposition of `gswTiltedMeasure` as a finite linear combination of Dirac masses. -/
theorem gswTiltedMeasure_eq_sum_dirac (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ) :
    gswTiltedMeasure M σ C = ∑ ω : GSWOutcome n,
      ENNReal.ofReal (gswOutcomeTiltedWeight M σ C ω) • Measure.dirac (augmentedGSWOutput M ω) := by
  refine Measure.ext fun S hS ↦ ?_
  rw [gswTiltedMeasure_def, Measure.map_apply (measurable_of_finite _) hS,
    gswOutcomeTiltedMeasure_def]
  simp only [sum_apply, smul_apply, Measure.dirac_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_; by_cases hω : augmentedGSWOutput M ω ∈ S <;> simp [hω]

/-- `gswTiltedMeasure M σ C` is always a finite measure. -/
instance instIsFiniteMeasureGSWTiltedMeasure (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ) :
    IsFiniteMeasure (gswTiltedMeasure M σ C) := by
  refine ⟨?_⟩; rw [gswTiltedMeasure_eq_sum_dirac]
  simp only [sum_apply, smul_apply, Measure.dirac_apply, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

/-- For $C > 1$, `gswTiltedMeasure M σ C` is a probability measure on $\mathbb{R}^n$. -/
theorem isProbabilityMeasure_gswTiltedMeasure (M : Matrix (Fin d) (Fin n) ℝ) (σ : ℝ) {C : ℝ}
    (hC : 1 < C) : IsProbabilityMeasure (gswTiltedMeasure M σ C) := by
  refine ⟨?_⟩; rw [gswTiltedMeasure_eq_sum_dirac]
  simp only [sum_apply, smul_apply, Measure.dirac_apply, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ gswOutcomeTiltedWeight_nonneg M σ C ω),
    sum_gswOutcomeTiltedWeight M σ hC, ENNReal.ofReal_one]

/-- Integral of any function $f : \mathbb{R}^n \to \mathbb{R}$ under `gswTiltedMeasure` as a
finite sum over `GSWOutcome n`. -/
theorem integral_gswTiltedMeasure_eq_sum (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ)
    (f : (Fin n → ℝ) → ℝ) : ∫ y, f y ∂(gswTiltedMeasure M σ C) =
      ∑ ω : GSWOutcome n, gswOutcomeTiltedWeight M σ C ω * f (augmentedGSWOutput M ω) := by
  rw [gswTiltedMeasure_eq_sum_dirac, integral_finsetSum_measure fun ω _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (gswOutcomeTiltedWeight_nonneg M σ C ω), smul_eq_mul]

/-- Integral under `gswTiltedMeasure` as a tilted expectation under `augmentedGSWMeasure`. -/
theorem integral_gswTiltedMeasure_eq_integral_augmentedGSWMeasure (M : Matrix (Fin d) (Fin n) ℝ)
    (σ C : ℝ) (f : (Fin n → ℝ) → ℝ) :
    ∫ y, f y ∂(gswTiltedMeasure M σ C) = (gswTiltNorm M σ C)⁻¹ * ∫ ω,
      (gswGoodSet M C).indicator
        (fun x ↦ Real.exp (d * (∑ i : Fin d, (M.mulVec x i) ^ 2) / (2 * σ ^ 2 * n)) * f x)
        (augmentedGSWOutput M ω) ∂(augmentedGSWMeasure M) := by
  rw [integral_gswTiltedMeasure_eq_sum, integral_augmentedGSWMeasure_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : augmentedGSWOutput M ω ∈ gswGoodSet M C
  · simp only [gswOutcomeTiltedWeight_def, hω, Set.indicator_of_mem, div_eq_mul_inv]; ring
  · simp [gswOutcomeTiltedWeight_def, hω]

/-- Real measure of any set $S \subseteq \mathbb{R}^n$ under `gswTiltedMeasure` as a finite sum. -/
theorem gswTiltedMeasure_real_eq_sum (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ)
    (S : Set (Fin n → ℝ)) [DecidablePred (· ∈ S)] :
    (gswTiltedMeasure M σ C).real S = ∑ ω : GSWOutcome n,
      if augmentedGSWOutput M ω ∈ S then gswOutcomeTiltedWeight M σ C ω else 0 := by
  rw [measureReal_def, gswTiltedMeasure_eq_sum_dirac]
  simp only [sum_apply, smul_apply, Measure.dirac_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun ω _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
    by_cases h : augmentedGSWOutput M ω ∈ S <;> simp [h]))]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_; split_ifs with hω
  · simp [hω, ENNReal.toReal_ofReal (gswOutcomeTiltedWeight_nonneg M σ C ω)]
  · simp [hω]

/-- Real measure under `gswTiltedMeasure` expressed as a tilted expectation under
`augmentedGSWMeasure`. -/
theorem gswTiltedMeasure_real_eq_integral_augmentedGSWMeasure (M : Matrix (Fin d) (Fin n) ℝ)
    (σ C : ℝ) (S : Set (Fin n → ℝ)) :
    (gswTiltedMeasure M σ C).real S = (gswTiltNorm M σ C)⁻¹ * ∫ ω,
      (S ∩ gswGoodSet M C).indicator
        (fun x ↦ Real.exp (d * (∑ i : Fin d, (M.mulVec x i) ^ 2) / (2 * σ ^ 2 * n)))
        (augmentedGSWOutput M ω) ∂(augmentedGSWMeasure M) := by
  classical
  rw [gswTiltedMeasure_real_eq_sum, integral_augmentedGSWMeasure_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hS : augmentedGSWOutput M ω ∈ S <;> by_cases hB : augmentedGSWOutput M ω ∈ gswGoodSet M C
  · simp only [gswOutcomeTiltedWeight_def, hS, hB, ↓reduceIte, Set.mem_inter_iff, and_self,
      Set.indicator_of_mem, div_eq_mul_inv]; ring
  · simp [gswOutcomeTiltedWeight_def, hS, hB]
  · simp [hS, hB]
  · simp [hS, hB]

/-- Support congruence for `gswTiltedMeasure` integrals: functions agreeing on `gswGoodSet M C`
have identical integrals. -/
theorem integral_gswTiltedMeasure_congr_goodSet (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ)
    {f g : (Fin n → ℝ) → ℝ} (hfg : ∀ y ∈ gswGoodSet M C, f y = g y) :
    ∫ y, f y ∂(gswTiltedMeasure M σ C) = ∫ y, g y ∂(gswTiltedMeasure M σ C) := by
  rw [integral_gswTiltedMeasure_eq_sum, integral_gswTiltedMeasure_eq_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : augmentedGSWOutput M ω ∈ gswGoodSet M C
  · rw [hfg _ hω]
  · simp [gswOutcomeTiltedWeight_eq_zero_of_notMem hω]

/-- Support congruence for `gswTiltedMeasure` probabilities: sets with the same intersection with
`gswGoodSet M C` have the same `.real` measure. -/
theorem gswTiltedMeasure_real_congr_goodSet (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ)
    {S T : Set (Fin n → ℝ)} (hST : ∀ y ∈ gswGoodSet M C, y ∈ S ↔ y ∈ T) :
    (gswTiltedMeasure M σ C).real S = (gswTiltedMeasure M σ C).real T := by
  classical
  rw [gswTiltedMeasure_real_eq_sum, gswTiltedMeasure_real_eq_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : augmentedGSWOutput M ω ∈ gswGoodSet M C
  · by_cases hS : augmentedGSWOutput M ω ∈ S
    · have hT : augmentedGSWOutput M ω ∈ T := (hST _ hω).mp hS; simp [hS, hT]
    · have hT : augmentedGSWOutput M ω ∉ T := fun h ↦ hS ((hST _ hω).mpr h); simp [hS, hT]
  · simp [gswOutcomeTiltedWeight_eq_zero_of_notMem hω]

/-- Intersecting any event with `gswGoodSet M C` leaves its `gswTiltedMeasure` unchanged. -/
@[simp]
theorem gswTiltedMeasure_real_inter_goodSet (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ)
    (S : Set (Fin n → ℝ)) :
    (gswTiltedMeasure M σ C).real (S ∩ gswGoodSet M C) = (gswTiltedMeasure M σ C).real S :=
  gswTiltedMeasure_real_congr_goodSet M σ C fun _ hy ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hy⟩⟩

/-- For $C > 1$, `gswGoodSet M C` has full measure $1$ under `gswTiltedMeasure M σ C`. -/
@[simp]
theorem gswTiltedMeasure_real_goodSet (M : Matrix (Fin d) (Fin n) ℝ) (σ : ℝ) {C : ℝ}
    (hC : 1 < C) : (gswTiltedMeasure M σ C).real (gswGoodSet M C) = 1 := by
  classical
  rw [gswTiltedMeasure_real_eq_sum, ← sum_gswOutcomeTiltedWeight M σ hC]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  split_ifs with hω
  · rfl
  · exact (gswOutcomeTiltedWeight_eq_zero_of_notMem hω).symm

/-- For $C > 1$, `{y | Discrepancy.IsSignVector y}` has full measure $1$ under `gswTiltedMeasure`.
-/
theorem gswTiltedMeasure_real_isSignVector (M : Matrix (Fin d) (Fin n) ℝ) (σ : ℝ) {C : ℝ}
    (hC : 1 < C) : (gswTiltedMeasure M σ C).real {y | Discrepancy.IsSignVector y} = 1 := by
  rw [← gswTiltedMeasure_real_goodSet M σ hC]
  exact gswTiltedMeasure_real_congr_goodSet M σ C fun _ hy ↦ ⟨fun _ ↦ hy, fun _ ↦ hy.1⟩

/-! ### Section 3: First-Moment Slab Bounds, Second-Moment Overlap Split, and Paley–Zygmund -/

/-- Measurability of the slab event $\{y \in \mathbb{R}^n \mid \lVert (M + R) y \rVert_\infty \le
\varepsilon\}$ for fixed $M, R \in \mathbb{R}^{d \times n}$. -/
theorem measurableSet_sign_norm_add_mulVec_le (M R : Matrix (Fin d) (Fin n) ℝ) (ε : ℝ) :
    MeasurableSet {y : Fin n → ℝ | ‖(M + R).mulVec y‖ ≤ ε} := by
  refine measurableSet_le (continuous_norm.measurable.comp (Measurable.of_eval fun i ↦ ?_))
    measurable_const
  simp only [Matrix.mulVec, dotProduct]; fun_prop

private lemma tilted_slab_eq_sum_indicator (M : Matrix (Fin d) (Fin n) ℝ) (σ C ε : ℝ) :
    (fun R : Matrix (Fin d) (Fin n) ℝ ↦
        (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}) =
      fun R ↦ ∑ ω : GSWOutcome n,
        {R' : Matrix (Fin d) (Fin n) ℝ |
          ‖(M + R').mulVec (augmentedGSWOutput M ω)‖ ≤ ε}.indicator
          (fun _ ↦ gswOutcomeTiltedWeight M σ C ω) R := by
  classical
  ext R; rw [gswTiltedMeasure_real_eq_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hR : ‖(M + R).mulVec (augmentedGSWOutput M ω)‖ ≤ ε <;> simp [hR]

private lemma measurable_tilted_slab (M : Matrix (Fin d) (Fin n) ℝ) (σ C ε : ℝ) :
    Measurable fun R : Matrix (Fin d) (Fin n) ℝ ↦
      (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε} := by
  rw [tilted_slab_eq_sum_indicator]
  exact Finset.measurable_sum _ fun ω _ ↦
    measurable_const.indicator (measurableSet_norm_add_mulVec_le M _ ε)

private lemma norm_tilted_slab_le (M : Matrix (Fin d) (Fin n) ℝ) (σ C ε : ℝ)
    (R : Matrix (Fin d) (Fin n) ℝ) :
    ‖(gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}‖ ≤
      ∑ ω : GSWOutcome n, gswOutcomeTiltedWeight M σ C ω := by
  classical
  rw [Real.norm_of_nonneg measureReal_nonneg, gswTiltedMeasure_real_eq_sum]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  split_ifs; · exact le_rfl
  exact gswOutcomeTiltedWeight_nonneg M σ C ω

private lemma integrable_tilted_slab (M : Matrix (Fin d) (Fin n) ℝ) (σ C ε : ℝ) :
    Integrable (fun R : Matrix (Fin d) (Fin n) ℝ ↦
      (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}) (gaussianMatrixMeasure d n σ) :=
  Integrable.of_bound (measurable_tilted_slab M σ C ε).aestronglyMeasurable
    (∑ ω : GSWOutcome n, gswOutcomeTiltedWeight M σ C ω) (ae_of_all _ (norm_tilted_slab_le M σ C ε))

private lemma integrable_sq_tilted_slab (M : Matrix (Fin d) (Fin n) ℝ) (σ C ε : ℝ) :
    Integrable (fun R : Matrix (Fin d) (Fin n) ℝ ↦
      ((gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}) ^ 2)
      (gaussianMatrixMeasure d n σ) :=
  Integrable.of_bound ((measurable_tilted_slab M σ C ε).pow_const 2).aestronglyMeasurable
    ((∑ ω : GSWOutcome n, gswOutcomeTiltedWeight M σ C ω) ^ 2) <| ae_of_all _ fun R ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.norm_of_nonneg measureReal_nonneg]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_tilted_slab_le M σ C ε R) 2

/-- Fubini identity expressing $\mathbb{E}_R[\mathbb{P}_Y(\lVert (M + R) Y \rVert_\infty \le
\varepsilon)]$ as a finite sum over `GSWOutcome n`. -/
theorem integral_tilted_slab_eq_sum (M : Matrix (Fin d) (Fin n) ℝ) (σ C ε : ℝ) :
    ∫ R, (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}
        ∂(gaussianMatrixMeasure d n σ) =
      ∑ ω : GSWOutcome n, gswOutcomeTiltedWeight M σ C ω *
        (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec (augmentedGSWOutput M ω)‖ ≤ ε} := by
  rw [tilted_slab_eq_sum_indicator, integral_finsetSum _ fun ω _ ↦
    (integrable_const _).indicator (measurableSet_norm_add_mulVec_le M _ ε)]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_norm_add_mulVec_le M _ ε), smul_eq_mul, mul_comm]

/-- Fubini identity with the `gswOutcomeTiltedMeasure` integral. -/
theorem integral_tilted_slab_eq_integral_gswOutcomeTiltedMeasure (M : Matrix (Fin d) (Fin n) ℝ)
    (σ C ε : ℝ) : ∫ R, (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}
      ∂(gaussianMatrixMeasure d n σ) = ∫ ω, (gaussianMatrixMeasure d n σ).real
        {R | ‖(M + R).mulVec (augmentedGSWOutput M ω)‖ ≤ ε} ∂(gswOutcomeTiltedMeasure M σ C) := by
  rw [integral_tilted_slab_eq_sum, integral_gswOutcomeTiltedMeasure_eq_sum]

/-- Fubini identity with the `gswTiltedMeasure` integral. -/
theorem integral_tilted_slab_eq_integral_gswTiltedMeasure (M : Matrix (Fin d) (Fin n) ℝ)
    (σ C ε : ℝ) : ∫ R, (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}
      ∂(gaussianMatrixMeasure d n σ) = ∫ y, (gaussianMatrixMeasure d n σ).real
        {R | ‖(M + R).mulVec y‖ ≤ ε} ∂(gswTiltedMeasure M σ C) := by
  rw [integral_tilted_slab_eq_sum, integral_gswTiltedMeasure_eq_sum]

/-- First-moment Gaussian slab lower bound on `gswOutcomeTiltedMeasure`:
$W^{-1} (1 - C^{-1}) \gamma_d((\sqrt{d}\,\varepsilon / (\sqrt{n}\,\sigma)) K_d) \le
\mathbb{E}_Y[\mathbb{P}_R(\lVert (M + R) Y \rVert_\infty \le \varepsilon)]$. -/
theorem integral_slab_gswOutcomeTiltedMeasure_ge {d n : ℕ} {σ ε C : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hσ : 0 < σ) (hε : 0 ≤ ε) (hC : 1 < C) (M : Matrix (Fin d) (Fin n) ℝ) :
    (gswTiltNorm M σ C)⁻¹ * (1 - C⁻¹) *
        stdGaussianCubeProb d (√(d : ℝ) * ε / (√(n : ℝ) * σ)) ≤
      ∫ ω, (gaussianMatrixMeasure d n σ).real
          {R | ‖(M + R).mulVec (augmentedGSWOutput M ω)‖ ≤ ε}
        ∂(gswOutcomeTiltedMeasure M σ C) := by
  classical
  let r : ℝ := √(d : ℝ) * ε / (√(n : ℝ) * σ)
  rw [integral_gswOutcomeTiltedMeasure_eq_sum]
  have hterm : ∀ ω : GSWOutcome n,
      (gswTiltNorm M σ C)⁻¹ *
          (if ω ∈ {ω | augmentedGSWOutput M ω ∈ gswGoodSet M C} then
            gswWeight (augmentedMatrix M) ω else 0) * stdGaussianCubeProb d r ≤
        gswOutcomeTiltedWeight M σ C ω *
          (gaussianMatrixMeasure d n σ).real
            {R | ‖(M + R).mulVec (augmentedGSWOutput M ω)‖ ≤ ε} := by
    intro ω; by_cases hω : augmentedGSWOutput M ω ∈ gswGoodSet M C
    · have hite : (if ω ∈ {ω | augmentedGSWOutput M ω ∈ gswGoodSet M C} then
          gswWeight (augmentedMatrix M) ω else 0) = gswWeight (augmentedMatrix M) ω := by
        split_ifs with hmem; · rfl
        exact absurd hω hmem
      rw [hite]; simp only [gswOutcomeTiltedWeight_def, hω, Set.indicator_of_mem]
      have hge := gaussianMatrixMeasure_norm_le_ge hd hn hσ hε M
        (isSignVector_augmentedGSWOutput M ω)
      let e : ℝ := (d : ℝ) * (∑ i : Fin d, (M.mulVec (augmentedGSWOutput M ω) i) ^ 2) /
        (2 * σ ^ 2 * n)
      have hprod := mul_le_mul_of_nonneg_left hge (mul_nonneg
        (div_nonneg (gswWeight_nonneg (augmentedMatrix M) ω) (gswTiltNorm_nonneg M σ C))
        (Real.exp_nonneg e))
      have hexp_cancel : Real.exp e *
          Real.exp (-(d * ∑ i : Fin d, (M.mulVec (augmentedGSWOutput M ω) i) ^ 2) /
            (2 * σ ^ 2 * n)) = 1 := by
        have h0 : e + (-(d * ∑ i : Fin d, (M.mulVec (augmentedGSWOutput M ω) i) ^ 2) /
            (2 * σ ^ 2 * n)) = 0 := by dsimp [e]; ring
        rw [← Real.exp_add, h0, Real.exp_zero]
      have hlhs : (gswTiltNorm M σ C)⁻¹ * gswWeight (augmentedMatrix M) ω *
            stdGaussianCubeProb d r =
          (gswWeight (augmentedMatrix M) ω / gswTiltNorm M σ C * Real.exp e) *
            (Real.exp (-(d * ∑ i : Fin d, (M.mulVec (augmentedGSWOutput M ω) i) ^ 2) /
              (2 * σ ^ 2 * n)) * stdGaussianCubeProb d r) := by
        rw [div_eq_mul_inv]
        calc
          (gswTiltNorm M σ C)⁻¹ * gswWeight (augmentedMatrix M) ω * stdGaussianCubeProb d r
            = gswWeight (augmentedMatrix M) ω * (gswTiltNorm M σ C)⁻¹ *
                (Real.exp e * Real.exp
                  (-(d * ∑ i : Fin d, (M.mulVec (augmentedGSWOutput M ω) i) ^ 2) /
                    (2 * σ ^ 2 * n))) * stdGaussianCubeProb d r := by rw [hexp_cancel]; ring
          _ = _ := by ring
      exact (le_of_eq hlhs).trans (hprod.trans_eq (by dsimp [e]; ring))
    · have hite : (if ω ∈ {ω | augmentedGSWOutput M ω ∈ gswGoodSet M C} then
          gswWeight (augmentedMatrix M) ω else 0) = 0 := by
        split_ifs with hmem; · exact absurd hmem hω
        rfl
      rw [hite, gswOutcomeTiltedWeight_eq_zero_of_notMem hω]; simp
  calc
    (gswTiltNorm M σ C)⁻¹ * (1 - C⁻¹) * stdGaussianCubeProb d r
      ≤ (gswTiltNorm M σ C)⁻¹ *
          (augmentedGSWMeasure M).real {ω | augmentedGSWOutput M ω ∈ gswGoodSet M C} *
          stdGaussianCubeProb d r :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (augmentedGSWMeasure_goodSet_ge M hC)
            (inv_nonneg.mpr (gswTiltNorm_nonneg M σ C))) (stdGaussianCubeProb_nonneg d r)
    _ = ∑ ω : GSWOutcome n, (gswTiltNorm M σ C)⁻¹ *
          (if ω ∈ {ω | augmentedGSWOutput M ω ∈ gswGoodSet M C} then
            gswWeight (augmentedMatrix M) ω else 0) * stdGaussianCubeProb d r := by
        rw [augmentedGSWMeasure_real_eq_sum, Finset.mul_sum, Finset.sum_mul]
    _ ≤ ∑ ω : GSWOutcome n, gswOutcomeTiltedWeight M σ C ω *
          (gaussianMatrixMeasure d n σ).real
            {R | ‖(M + R).mulVec (augmentedGSWOutput M ω)‖ ≤ ε} :=
        Finset.sum_le_sum fun ω _ ↦ hterm ω

/-- First-moment Gaussian slab lower bound on `gswTiltedMeasure`. -/
theorem integral_slab_gswTiltedMeasure_ge {d n : ℕ} {σ ε C : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hσ : 0 < σ) (hε : 0 ≤ ε) (hC : 1 < C) (M : Matrix (Fin d) (Fin n) ℝ) :
    (gswTiltNorm M σ C)⁻¹ * (1 - C⁻¹) *
        stdGaussianCubeProb d (√(d : ℝ) * ε / (√(n : ℝ) * σ)) ≤
      ∫ y, (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec y‖ ≤ ε}
        ∂(gswTiltedMeasure M σ C) := by
  rw [← integral_tilted_slab_eq_integral_gswTiltedMeasure,
    integral_tilted_slab_eq_integral_gswOutcomeTiltedMeasure]
  exact integral_slab_gswOutcomeTiltedMeasure_ge hd hn hσ hε hC M

/-- First-moment Gaussian slab lower bound for $\mathbb{E}_R[\mathbb{P}_Y(\lVert (M + R) Y
\rVert_\infty \le \varepsilon)]$. -/
theorem integral_tilted_slab_ge {d n : ℕ} {σ ε C : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hσ : 0 < σ) (hε : 0 ≤ ε) (hC : 1 < C) (M : Matrix (Fin d) (Fin n) ℝ) :
    (gswTiltNorm M σ C)⁻¹ * (1 - C⁻¹) *
        stdGaussianCubeProb d (√(d : ℝ) * ε / (√(n : ℝ) * σ)) ≤
      ∫ R, (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}
        ∂(gaussianMatrixMeasure d n σ) := by
  rw [integral_tilted_slab_eq_integral_gswOutcomeTiltedMeasure]
  exact integral_slab_gswOutcomeTiltedMeasure_ge hd hn hσ hε hC M

/-- Strict positivity of the first moment $\mathbb{E}_R[\mathbb{P}_Y(\lVert (M + R) Y
\rVert_\infty \le \varepsilon)]$ for $d, n > 0$, $\sigma > 0$, $\varepsilon > 0$, and $C > 1$. -/
theorem integral_tilted_slab_pos {d n : ℕ} {σ ε C : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hσ : 0 < σ) (hε : 0 < ε) (hC : 1 < C) (M : Matrix (Fin d) (Fin n) ℝ) :
    0 < ∫ R, (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}
      ∂(gaussianMatrixMeasure d n σ) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1C : 0 < 1 - C⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hC)
  have hW : 0 < (gswTiltNorm M σ C)⁻¹ := inv_pos.mpr (gswTiltNorm_pos M σ hC)
  have hcube : 0 < stdGaussianCubeProb d (√(d : ℝ) * ε / (√(n : ℝ) * σ)) :=
    stdGaussianCubeProb_pos (by positivity)
  exact (by positivity : 0 < (gswTiltNorm M σ C)⁻¹ * (1 - C⁻¹) *
    stdGaussianCubeProb d (√(d : ℝ) * ε / (√(n : ℝ) * σ))).trans_le
    (integral_tilted_slab_ge hd hn hσ hε.le hC M)

/-- Weighted Gaussian slab upper bound restricted to `gswGoodSet M C` for any function $f$
nonnegative on `gswGoodSet M C`. -/
theorem integral_mul_slab_gswOutcomeTiltedMeasure_le_goodSet {d n : ℕ} {σ ε C : ℝ} (hd : 0 < d)
    (hn : 0 < n) (hσ : 0 < σ) (hε : 0 ≤ ε) (M : Matrix (Fin d) (Fin n) ℝ)
    {f : (Fin n → ℝ) → ℝ} (hf : ∀ x ∈ gswGoodSet M C, 0 ≤ f x) :
    ∑ ω : GSWOutcome n, gswOutcomeTiltedWeight M σ C ω *
        (f (augmentedGSWOutput M ω) * (gaussianMatrixMeasure d n σ).real
          {R | ‖(M + R).mulVec (augmentedGSWOutput M ω)‖ ≤ ε}) ≤
      (gswTiltNorm M σ C)⁻¹ *
        Real.exp ((d : ℝ) ^ 2 * ε ^ 2 * C * gswHalfVariance M / (σ ^ 4 * (n : ℝ) ^ 2)) *
        stdGaussianCubeProb d (√(d : ℝ) * ε / (√(n : ℝ) * σ)) *
        ∫ ω, (gswGoodSet M C).indicator f (augmentedGSWOutput M ω) ∂(augmentedGSWMeasure M) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [integral_augmentedGSWMeasure_eq_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases hω : augmentedGSWOutput M ω ∈ gswGoodSet M C
  · simp only [gswOutcomeTiltedWeight_def, hω, Set.indicator_of_mem]
    let S : ℝ := ∑ i : Fin d, (M.mulVec (augmentedGSWOutput M ω) i) ^ 2
    have hslab := gaussianMatrixMeasure_norm_le_le hd hn hσ hε M
      (isSignVector_augmentedGSWOutput M ω)
    have hexp_prod : Real.exp ((d : ℝ) * S / (2 * σ ^ 2 * n)) *
        Real.exp (((d : ℝ) * ε ^ 2 / (σ ^ 2 * n) - 1) * ((d : ℝ) * S) / (2 * σ ^ 2 * n)) ≤
        Real.exp ((d : ℝ) ^ 2 * ε ^ 2 * C * gswHalfVariance M / (σ ^ 4 * (n : ℝ) ^ 2)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hcomb : (d : ℝ) * S / (2 * σ ^ 2 * n) +
          ((d : ℝ) * ε ^ 2 / (σ ^ 2 * n) - 1) * ((d : ℝ) * S) / (2 * σ ^ 2 * n) =
          (d : ℝ) ^ 2 * ε ^ 2 * S / (2 * σ ^ 4 * (n : ℝ) ^ 2) := by
        field_simp [hσ.ne', hnR.ne']; ring
      rw [hcomb]
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hω.2 (by positivity : 0 ≤ (d : ℝ) ^ 2 * ε ^ 2))
        (by positivity)).trans_eq (by field_simp [hσ.ne', hnR.ne'])
    let r : ℝ := √(d : ℝ) * ε / (√(n : ℝ) * σ)
    have h1 : Real.exp ((d : ℝ) * S / (2 * σ ^ 2 * n)) *
        (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec (augmentedGSWOutput M ω)‖ ≤ ε} ≤
        Real.exp ((d : ℝ) ^ 2 * ε ^ 2 * C * gswHalfVariance M / (σ ^ 4 * (n : ℝ) ^ 2)) *
          stdGaussianCubeProb d r := by
      calc
        Real.exp ((d : ℝ) * S / (2 * σ ^ 2 * n)) *
            (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec (augmentedGSWOutput M ω)‖ ≤ ε}
          ≤ Real.exp ((d : ℝ) * S / (2 * σ ^ 2 * n)) *
              (Real.exp (((d : ℝ) * ε ^ 2 / (σ ^ 2 * n) - 1) * ((d : ℝ) * S) / (2 * σ ^ 2 * n)) *
                stdGaussianCubeProb d r) := mul_le_mul_of_nonneg_left hslab (Real.exp_nonneg _)
        _ = (Real.exp ((d : ℝ) * S / (2 * σ ^ 2 * n)) *
              Real.exp (((d : ℝ) * ε ^ 2 / (σ ^ 2 * n) - 1) * ((d : ℝ) * S) / (2 * σ ^ 2 * n))) *
              stdGaussianCubeProb d r := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hexp_prod (stdGaussianCubeProb_nonneg d r)
    have hcoeff : 0 ≤ (gswTiltNorm M σ C)⁻¹ * gswWeight (augmentedMatrix M) ω *
        f (augmentedGSWOutput M ω) :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (gswTiltNorm_nonneg M σ C))
        (gswWeight_nonneg (augmentedMatrix M) ω)) (hf _ hω)
    have hmul := mul_le_mul_of_nonneg_left h1 hcoeff
    exact (le_of_eq (by dsimp [S]; rw [div_eq_mul_inv]; ring)).trans
      (hmul.trans_eq (by dsimp [r]; ring))
  · simp [gswOutcomeTiltedWeight_def, hω]

/-- Weighted Gaussian slab upper bound for any function $f$ nonnegative on sign vectors:
$\sum_\omega \tilde{w}_\omega f(\bar{X}_\omega) \mathbb{P}_R(\lVert (M + R) \bar{X}_\omega
\rVert_\infty \le \varepsilon) \le W^{-1} \exp(d^2 \varepsilon^2 C V / (\sigma^4 n^2))
\gamma_d((\sqrt{d}\,\varepsilon / (\sqrt{n}\,\sigma)) K_d) \mathbb{E}[f(\bar{X})]$. -/
theorem integral_mul_slab_gswOutcomeTiltedMeasure_le {d n : ℕ} {σ ε C : ℝ} (hd : 0 < d)
    (hn : 0 < n) (hσ : 0 < σ) (hε : 0 ≤ ε) (M : Matrix (Fin d) (Fin n) ℝ)
    {f : (Fin n → ℝ) → ℝ} (hf : ∀ x, Discrepancy.IsSignVector x → 0 ≤ f x) :
    ∑ ω : GSWOutcome n, gswOutcomeTiltedWeight M σ C ω *
        (f (augmentedGSWOutput M ω) * (gaussianMatrixMeasure d n σ).real
          {R | ‖(M + R).mulVec (augmentedGSWOutput M ω)‖ ≤ ε}) ≤
      (gswTiltNorm M σ C)⁻¹ *
        Real.exp ((d : ℝ) ^ 2 * ε ^ 2 * C * gswHalfVariance M / (σ ^ 4 * (n : ℝ) ^ 2)) *
        stdGaussianCubeProb d (√(d : ℝ) * ε / (√(n : ℝ) * σ)) *
        ∫ ω, f (augmentedGSWOutput M ω) ∂(augmentedGSWMeasure M) := by
  refine (integral_mul_slab_gswOutcomeTiltedMeasure_le_goodSet hd hn hσ hε M
    (fun x hx ↦ hf x hx.1)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg
    (mul_nonneg (inv_nonneg.mpr (gswTiltNorm_nonneg M σ C)) (Real.exp_nonneg _))
    (stdGaussianCubeProb_nonneg _ _))
  rw [integral_augmentedGSWMeasure_eq_sum, integral_augmentedGSWMeasure_eq_sum]
  refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_
    (gswWeight_nonneg (augmentedMatrix M) ω)
  by_cases hω : augmentedGSWOutput M ω ∈ gswGoodSet M C
  · simp [hω]
  · simp [hω, hf _ (isSignVector_augmentedGSWOutput M ω)]

/-- First-moment Gaussian slab upper bound on `gswOutcomeTiltedMeasure` ($f = 1$ specialization). -/
theorem integral_slab_gswOutcomeTiltedMeasure_le {d n : ℕ} {σ ε C : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hσ : 0 < σ) (hε : 0 ≤ ε) (M : Matrix (Fin d) (Fin n) ℝ) :
    ∫ ω, (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec (augmentedGSWOutput M ω)‖ ≤ ε}
      ∂(gswOutcomeTiltedMeasure M σ C) ≤
      (gswTiltNorm M σ C)⁻¹ *
        Real.exp ((d : ℝ) ^ 2 * ε ^ 2 * C * gswHalfVariance M / (σ ^ 4 * (n : ℝ) ^ 2)) *
        stdGaussianCubeProb d (√(d : ℝ) * ε / (√(n : ℝ) * σ)) := by
  rw [integral_gswOutcomeTiltedMeasure_eq_sum]
  simpa [integral_const, probReal_univ] using
    integral_mul_slab_gswOutcomeTiltedMeasure_le (C := C) hd hn hσ hε M
      (f := fun _ ↦ 1) (fun _ _ ↦ zero_le_one)

/-- First-moment Gaussian slab upper bound on `gswTiltedMeasure`. -/
theorem integral_slab_gswTiltedMeasure_le {d n : ℕ} {σ ε C : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hσ : 0 < σ) (hε : 0 ≤ ε) (M : Matrix (Fin d) (Fin n) ℝ) :
    ∫ y, (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec y‖ ≤ ε}
      ∂(gswTiltedMeasure M σ C) ≤
      (gswTiltNorm M σ C)⁻¹ *
        Real.exp ((d : ℝ) ^ 2 * ε ^ 2 * C * gswHalfVariance M / (σ ^ 4 * (n : ℝ) ^ 2)) *
        stdGaussianCubeProb d (√(d : ℝ) * ε / (√(n : ℝ) * σ)) := by
  rw [← integral_tilted_slab_eq_integral_gswTiltedMeasure,
    integral_tilted_slab_eq_integral_gswOutcomeTiltedMeasure]
  exact integral_slab_gswOutcomeTiltedMeasure_le hd hn hσ hε M

/-- First-moment Gaussian slab upper bound for $\mathbb{E}_R[\mathbb{P}_Y(\lVert (M + R) Y
\rVert_\infty \le \varepsilon)]$. -/
theorem integral_tilted_slab_le {d n : ℕ} {σ ε C : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hσ : 0 < σ) (hε : 0 ≤ ε) (M : Matrix (Fin d) (Fin n) ℝ) :
    ∫ R, (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}
      ∂(gaussianMatrixMeasure d n σ) ≤
      (gswTiltNorm M σ C)⁻¹ *
        Real.exp ((d : ℝ) ^ 2 * ε ^ 2 * C * gswHalfVariance M / (σ ^ 4 * (n : ℝ) ^ 2)) *
        stdGaussianCubeProb d (√(d : ℝ) * ε / (√(n : ℝ) * σ)) := by
  rw [integral_tilted_slab_eq_integral_gswOutcomeTiltedMeasure]
  exact integral_slab_gswOutcomeTiltedMeasure_le hd hn hσ hε M

/-- Event probability transfer from `gswOutcomeTiltedWeight` to `augmentedGSWMeasure`:
$\mathbb{P}_Y(P(Y)) \le W^{-1} \exp(d C V / (\sigma^2 n)) \mathbb{P}_{\bar{Y}}(P(\bar{Y}))$. -/
theorem sum_gswOutcomeTiltedWeight_le_of_good (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ)
    (P : (Fin n → ℝ) → Prop) [DecidablePred P] :
    ∑ ω : GSWOutcome n,
        (if P (augmentedGSWOutput M ω) then gswOutcomeTiltedWeight M σ C ω else 0) ≤
      (gswTiltNorm M σ C)⁻¹ * Real.exp ((d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * n)) *
        (augmentedGSWMeasure M).real {ω | P (augmentedGSWOutput M ω)} := by
  classical
  rw [augmentedGSWMeasure_real_eq_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases hP : P (augmentedGSWOutput M ω)
  · have h1 : (if P (augmentedGSWOutput M ω) then gswOutcomeTiltedWeight M σ C ω else 0) =
        gswOutcomeTiltedWeight M σ C ω := by simp [hP]
    have h2 : (if ω ∈ {ω | P (augmentedGSWOutput M ω)} then
        gswWeight (augmentedMatrix M) ω else 0) = gswWeight (augmentedMatrix M) ω := by
      split_ifs with hm; · rfl
      exact absurd hP hm
    rw [h1, h2]
    by_cases hω : augmentedGSWOutput M ω ∈ gswGoodSet M C
    · simp only [gswOutcomeTiltedWeight_def, hω, Set.indicator_of_mem, div_eq_mul_inv]
      calc
        gswWeight (augmentedMatrix M) ω *
            Real.exp (d * (∑ i : Fin d, (M.mulVec (augmentedGSWOutput M ω) i) ^ 2) /
              (2 * σ ^ 2 * n)) * (gswTiltNorm M σ C)⁻¹
          = (gswTiltNorm M σ C)⁻¹ * gswWeight (augmentedMatrix M) ω *
              Real.exp ((d : ℝ) * (∑ i : Fin d, (M.mulVec (augmentedGSWOutput M ω) i) ^ 2) /
                (2 * σ ^ 2 * n)) := by ring
        _ ≤ (gswTiltNorm M σ C)⁻¹ * gswWeight (augmentedMatrix M) ω *
              Real.exp ((d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * n)) :=
            mul_le_mul_of_nonneg_left (exp_goodSet_le M σ C hω) (mul_nonneg
              (inv_nonneg.mpr (gswTiltNorm_nonneg M σ C)) (gswWeight_nonneg (augmentedMatrix M) ω))
        _ = (gswTiltNorm M σ C)⁻¹ * Real.exp ((d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * n)) *
              gswWeight (augmentedMatrix M) ω := by ring
    · simp only [gswOutcomeTiltedWeight_eq_zero_of_notMem hω]
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (gswTiltNorm_nonneg M σ C))
        (Real.exp_nonneg _)) (gswWeight_nonneg (augmentedMatrix M) ω)
  · have h1 : (if P (augmentedGSWOutput M ω) then gswOutcomeTiltedWeight M σ C ω else 0) = 0 := by
      simp [hP]
    have h2 : (if ω ∈ {ω | P (augmentedGSWOutput M ω)} then
        gswWeight (augmentedMatrix M) ω else 0) = 0 := by
      split_ifs with hm; · exact absurd hm hP
      rfl
    rw [h1, h2, mul_zero]

/-- Set-measure version of `sum_gswOutcomeTiltedWeight_le_of_good` for `gswTiltedMeasure`. -/
theorem gswTiltedMeasure_real_le_of_good (M : Matrix (Fin d) (Fin n) ℝ) (σ C : ℝ)
    (S : Set (Fin n → ℝ)) :
    (gswTiltedMeasure M σ C).real S ≤
      (gswTiltNorm M σ C)⁻¹ * Real.exp ((d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * n)) *
        (augmentedGSWMeasure M).real {ω | augmentedGSWOutput M ω ∈ S} := by
  classical
  rw [gswTiltedMeasure_real_eq_sum]; exact sum_gswOutcomeTiltedWeight_le_of_good M σ C (· ∈ S)

/-- Second-moment Fubini expansion $\mathbb{E}_R[\mathbb{P}_Y(\lVert (M + R) Y \rVert_\infty \le
\varepsilon)^2]$ as a double sum of joint slab probabilities over `GSWOutcome n`. -/
theorem integral_sq_tilted_slab_eq_double_sum (M : Matrix (Fin d) (Fin n) ℝ) (σ C ε : ℝ) :
    ∫ R, ((gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}) ^ 2
        ∂(gaussianMatrixMeasure d n σ) =
      ∑ ω₁ : GSWOutcome n, ∑ ω₂ : GSWOutcome n,
        gswOutcomeTiltedWeight M σ C ω₁ * gswOutcomeTiltedWeight M σ C ω₂ *
          (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε ∧
            ‖(M + R).mulVec (augmentedGSWOutput M ω₂)‖ ≤ ε} := by
  classical
  have hfun : (fun R : Matrix (Fin d) (Fin n) ℝ ↦
        ((gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}) ^ 2) =
      fun R ↦ ∑ ω₁ : GSWOutcome n, ∑ ω₂ : GSWOutcome n,
        {R' : Matrix (Fin d) (Fin n) ℝ | ‖(M + R').mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε ∧
          ‖(M + R').mulVec (augmentedGSWOutput M ω₂)‖ ≤ ε}.indicator
          (fun _ ↦ gswOutcomeTiltedWeight M σ C ω₁ * gswOutcomeTiltedWeight M σ C ω₂) R := by
    ext R; rw [gswTiltedMeasure_real_eq_sum, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω₂ _ ↦ ?_
    by_cases h1 : ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε <;>
      by_cases h2 : ‖(M + R).mulVec (augmentedGSWOutput M ω₂)‖ ≤ ε <;> simp [h1, h2]
  have hint_pair : ∀ ω₁ ω₂ : GSWOutcome n,
      Integrable ({R' : Matrix (Fin d) (Fin n) ℝ |
        ‖(M + R').mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε ∧
          ‖(M + R').mulVec (augmentedGSWOutput M ω₂)‖ ≤ ε}.indicator
        fun _ ↦ gswOutcomeTiltedWeight M σ C ω₁ * gswOutcomeTiltedWeight M σ C ω₂)
        (gaussianMatrixMeasure d n σ) :=
    fun ω₁ ω₂ ↦ (integrable_const _).indicator (measurableSet_pair_norm_add_mulVec_le M _ _ ε)
  rw [hfun, integral_finsetSum _ fun ω₁ _ ↦ integrable_finsetSum _ fun ω₂ _ ↦ hint_pair ω₁ ω₂]
  refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_; rw [integral_finsetSum _ fun ω₂ _ ↦ hint_pair ω₁ ω₂]
  refine Finset.sum_congr rfl fun ω₂ _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_pair_norm_add_mulVec_le M _ _ ε), smul_eq_mul,
    mul_comm]

/-- Decomposition of the second moment into small-overlap ($|\langle X, Y \rangle| \le n / 2$) and
large-overlap ($|\langle X, Y \rangle| > n / 2$) terms. -/
theorem integral_sq_tilted_slab_eq_split (M : Matrix (Fin d) (Fin n) ℝ) (σ C ε : ℝ) :
    ∫ R, ((gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}) ^ 2
        ∂(gaussianMatrixMeasure d n σ) =
      (∑ ω₁ : GSWOutcome n, ∑ ω₂ : GSWOutcome n,
        if |∑ j : Fin n, augmentedGSWOutput M ω₁ j * augmentedGSWOutput M ω₂ j| ≤ (n : ℝ) / 2 then
          gswOutcomeTiltedWeight M σ C ω₁ * gswOutcomeTiltedWeight M σ C ω₂ *
            (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε ∧
              ‖(M + R).mulVec (augmentedGSWOutput M ω₂)‖ ≤ ε} else 0) +
      (∑ ω₁ : GSWOutcome n, ∑ ω₂ : GSWOutcome n,
        if (n : ℝ) / 2 < |∑ j : Fin n, augmentedGSWOutput M ω₁ j * augmentedGSWOutput M ω₂ j| then
          gswOutcomeTiltedWeight M σ C ω₁ * gswOutcomeTiltedWeight M σ C ω₂ *
            (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε ∧
              ‖(M + R).mulVec (augmentedGSWOutput M ω₂)‖ ≤ ε} else 0) := by
  rw [integral_sq_tilted_slab_eq_double_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω₂ _ ↦ ?_
  by_cases hle : |∑ j : Fin n, augmentedGSWOutput M ω₁ j * augmentedGSWOutput M ω₂ j| ≤ (n : ℝ) / 2
  · simp [hle, not_lt.mpr hle]
  · simp [hle, lt_of_not_ge hle]

/-- Pairwise Gaussian comparison factor $C(x, y)$ with half-variance $V = \mathrm{gswHalfVariance}\,
M$. -/
noncomputable def gswPairComparisonFactor (M : Matrix (Fin d) (Fin n) ℝ) (σ ε C : ℝ)
    (x y : Fin n → ℝ) : ℝ :=
  (1 / √(1 - (∑ j : Fin n, x j * y j) ^ 2 / (n : ℝ) ^ 2)) ^ d *
    Real.exp (d * |∑ j : Fin n, x j * y j| / ((n : ℝ) ^ 2 * σ ^ 2) *
      (ε * √(d : ℝ) * √(8 * C * gswHalfVariance M) + ε ^ 2 * d +
        |∑ i : Fin d, M.mulVec x i * M.mulVec y i|))

/-- Explicit definitional formula for `gswPairComparisonFactor`. -/
theorem gswPairComparisonFactor_def (M : Matrix (Fin d) (Fin n) ℝ) (σ ε C : ℝ)
    (x y : Fin n → ℝ) : gswPairComparisonFactor M σ ε C x y =
      (1 / √(1 - (∑ j : Fin n, x j * y j) ^ 2 / (n : ℝ) ^ 2)) ^ d *
        Real.exp (d * |∑ j : Fin n, x j * y j| / ((n : ℝ) ^ 2 * σ ^ 2) *
          (ε * √(d : ℝ) * √(8 * C * gswHalfVariance M) + ε ^ 2 * d +
            |∑ i : Fin d, M.mulVec x i * M.mulVec y i|)) := rfl

/-- `gswPairComparisonFactor` is always nonnegative. -/
theorem gswPairComparisonFactor_nonneg (M : Matrix (Fin d) (Fin n) ℝ) (σ ε C : ℝ)
    (x y : Fin n → ℝ) : 0 ≤ gswPairComparisonFactor M σ ε C x y :=
  mul_nonneg (pow_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _)) d) (Real.exp_nonneg _)

/-- Upper bound on the small-overlap ($|\langle X, Y \rangle| \le n / 2$) double sum in terms of
`gswPairComparisonFactor` under `augmentedGSWMeasure`. -/
theorem small_overlap_double_sum_le {d n : ℕ} {σ ε C : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hσ : 0 < σ) (hε : 0 ≤ ε) (M : Matrix (Fin d) (Fin n) ℝ) :
    ∑ ω₁ : GSWOutcome n, ∑ ω₂ : GSWOutcome n,
        (if |∑ j : Fin n, augmentedGSWOutput M ω₁ j * augmentedGSWOutput M ω₂ j| ≤ (n : ℝ) / 2 then
          gswOutcomeTiltedWeight M σ C ω₁ * gswOutcomeTiltedWeight M σ C ω₂ *
            (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε ∧
              ‖(M + R).mulVec (augmentedGSWOutput M ω₂)‖ ≤ ε} else 0) ≤
      (gswTiltNorm M σ C)⁻¹ *
        Real.exp ((d : ℝ) ^ 2 * ε ^ 2 * C * gswHalfVariance M / (σ ^ 4 * (n : ℝ) ^ 2)) *
        stdGaussianCubeProb d (√(d : ℝ) * ε / (√(n : ℝ) * σ)) *
        ∑ ω₁ : GSWOutcome n, gswOutcomeTiltedWeight M σ C ω₁ *
          (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε} *
          ∫ ω₂, (if |∑ j : Fin n, augmentedGSWOutput M ω₁ j * augmentedGSWOutput M ω₂ j| ≤
              (n : ℝ) / 2 then
            gswPairComparisonFactor M σ ε C (augmentedGSWOutput M ω₁) (augmentedGSWOutput M ω₂)
          else 0) ∂(augmentedGSWMeasure M) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ω₁ _ ↦ ?_
  by_cases hω₁ : augmentedGSWOutput M ω₁ ∈ gswGoodSet M C
  · let x₁ := augmentedGSWOutput M ω₁
    let f₁ : (Fin n → ℝ) → ℝ := fun y ↦ if |∑ j : Fin n, x₁ j * y j| ≤ (n : ℝ) / 2 then
      gswPairComparisonFactor M σ ε C x₁ y else 0
    have hf₁_nn : ∀ y, Discrepancy.IsSignVector y → 0 ≤ f₁ y := fun y _ ↦ by
      dsimp [f₁]; split_ifs; · exact gswPairComparisonFactor_nonneg M σ ε C x₁ y
      exact le_rfl
    have hstep1 : ∑ ω₂ : GSWOutcome n,
        (if |∑ j : Fin n, x₁ j * augmentedGSWOutput M ω₂ j| ≤ (n : ℝ) / 2 then
          gswOutcomeTiltedWeight M σ C ω₁ * gswOutcomeTiltedWeight M σ C ω₂ *
            (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec x₁‖ ≤ ε ∧
              ‖(M + R).mulVec (augmentedGSWOutput M ω₂)‖ ≤ ε} else 0) ≤
        gswOutcomeTiltedWeight M σ C ω₁ *
          (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec x₁‖ ≤ ε} *
          ∑ ω₂ : GSWOutcome n, gswOutcomeTiltedWeight M σ C ω₂ *
            (f₁ (augmentedGSWOutput M ω₂) * (gaussianMatrixMeasure d n σ).real
              {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₂)‖ ≤ ε}) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ω₂ _ ↦ ?_
      by_cases hω₂ : augmentedGSWOutput M ω₂ ∈ gswGoodSet M C
      · by_cases hdot : |∑ j : Fin n, x₁ j * augmentedGSWOutput M ω₂ j| ≤ (n : ℝ) / 2
        · simp only [f₁, hdot, ↓reduceIte]
          have hpair := gaussianMatrixMeasure_pair_norm_le_of_two_mul_le hd hσ hε M
            hω₁.1 hω₂.1 (hdot.trans_lt (by linarith)) hω₁.2 hω₂.2
          exact (mul_le_mul_of_nonneg_left hpair
            (mul_nonneg (gswOutcomeTiltedWeight_nonneg M σ C ω₁)
              (gswOutcomeTiltedWeight_nonneg M σ C ω₂))).trans_eq
            (by rw [← gswPairComparisonFactor_def]; ring)
        · simp [f₁, hdot]
      · simp [gswOutcomeTiltedWeight_eq_zero_of_notMem hω₂]
    have hpr_nn : 0 ≤ gswOutcomeTiltedWeight M σ C ω₁ *
        (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec x₁‖ ≤ ε} :=
      mul_nonneg (gswOutcomeTiltedWeight_nonneg M σ C ω₁) measureReal_nonneg
    have hstep2 := mul_le_mul_of_nonneg_left
      (integral_mul_slab_gswOutcomeTiltedMeasure_le (C := C) hd hn hσ hε M hf₁_nn) hpr_nn
    exact hstep1.trans (hstep2.trans_eq (by dsimp [f₁, x₁]; ring))
  · simp [gswOutcomeTiltedWeight_eq_zero_of_notMem hω₁]

/-- Upper bound on the large-overlap ($|\langle X, Y \rangle| > n / 2$) double sum in terms of
augmented GSW overlap tail probabilities. -/
theorem large_overlap_double_sum_le (M : Matrix (Fin d) (Fin n) ℝ) (σ C ε : ℝ) :
    ∑ ω₁ : GSWOutcome n, ∑ ω₂ : GSWOutcome n,
        (if (n : ℝ) / 2 < |∑ j : Fin n, augmentedGSWOutput M ω₁ j * augmentedGSWOutput M ω₂ j| then
          gswOutcomeTiltedWeight M σ C ω₁ * gswOutcomeTiltedWeight M σ C ω₂ *
            (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε ∧
              ‖(M + R).mulVec (augmentedGSWOutput M ω₂)‖ ≤ ε} else 0) ≤
      (gswTiltNorm M σ C)⁻¹ * Real.exp ((d : ℝ) * C * gswHalfVariance M / (σ ^ 2 * n)) *
        ∑ ω₁ : GSWOutcome n, gswOutcomeTiltedWeight M σ C ω₁ *
          (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε} *
          (augmentedGSWMeasure M).real {ω₂ | (n : ℝ) / 2 <
            |∑ j : Fin n, augmentedGSWOutput M ω₁ j * augmentedGSWOutput M ω₂ j|} := by
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ω₁ _ ↦ ?_
  have hstep1 : ∑ ω₂ : GSWOutcome n,
      (if (n : ℝ) / 2 < |∑ j : Fin n, augmentedGSWOutput M ω₁ j * augmentedGSWOutput M ω₂ j| then
        gswOutcomeTiltedWeight M σ C ω₁ * gswOutcomeTiltedWeight M σ C ω₂ *
          (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε ∧
            ‖(M + R).mulVec (augmentedGSWOutput M ω₂)‖ ≤ ε} else 0) ≤
      gswOutcomeTiltedWeight M σ C ω₁ *
        (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε} *
        ∑ ω₂ : GSWOutcome n, if (n : ℝ) / 2 <
            |∑ j : Fin n, augmentedGSWOutput M ω₁ j * augmentedGSWOutput M ω₂ j| then
          gswOutcomeTiltedWeight M σ C ω₂ else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ω₂ _ ↦ ?_; split_ifs
    · have hmono : (gaussianMatrixMeasure d n σ).real
          {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε ∧
            ‖(M + R).mulVec (augmentedGSWOutput M ω₂)‖ ≤ ε} ≤
          (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε} :=
        measureReal_mono fun _ h ↦ h.1
      exact (mul_le_mul_of_nonneg_left hmono
        (mul_nonneg (gswOutcomeTiltedWeight_nonneg M σ C ω₁)
          (gswOutcomeTiltedWeight_nonneg M σ C ω₂))).trans_eq (by ring)
    · simp
  have hpr_nn : 0 ≤ gswOutcomeTiltedWeight M σ C ω₁ *
      (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec (augmentedGSWOutput M ω₁)‖ ≤ ε} :=
    mul_nonneg (gswOutcomeTiltedWeight_nonneg M σ C ω₁) measureReal_nonneg
  have hstep2 := mul_le_mul_of_nonneg_left
    (sum_gswOutcomeTiltedWeight_le_of_good M σ C
      (fun y ↦ (n : ℝ) / 2 < |∑ j : Fin n, augmentedGSWOutput M ω₁ j * y j|)) hpr_nn
  exact hstep1.trans (hstep2.trans_eq (by ring))

private lemma sq_integral_tilted_slab_le (M : Matrix (Fin d) (Fin n) ℝ) (σ C ε : ℝ) :
    (∫ R, (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}
        ∂(gaussianMatrixMeasure d n σ)) ^ 2 ≤
      ∫ R, ((gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}) ^ 2
        ∂(gaussianMatrixMeasure d n σ) := by
  let μ := gaussianMatrixMeasure d n σ
  let Z : Matrix (Fin d) (Fin n) ℝ → ℝ := fun R ↦
    (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}
  let M₁ : ℝ := ∫ R, Z R ∂μ
  have hZ_int : Integrable Z μ := integrable_tilted_slab M σ C ε
  have hZ2_int : Integrable (fun R ↦ (Z R) ^ 2) μ := integrable_sq_tilted_slab M σ C ε
  have hint1 : Integrable (fun R ↦ (Z R) ^ 2 - 2 * M₁ * Z R) μ :=
    hZ2_int.sub (hZ_int.const_mul (2 * M₁))
  have hnn : 0 ≤ ∫ R, (Z R - M₁) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun R ↦ (Z R - M₁) ^ 2) = fun R ↦ ((Z R) ^ 2 - 2 * M₁ * Z R) + M₁ ^ 2 := by
    ext R; ring
  rw [hexp, integral_add hint1 (integrable_const (M₁ ^ 2)),
    integral_sub hZ2_int (hZ_int.const_mul (2 * M₁)), integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at hnn
  change 0 ≤ (∫ R, (Z R) ^ 2 ∂μ) - 2 * M₁ * M₁ + M₁ ^ 2 at hnn; linarith

/-- Paley–Zygmund positive-measure inequality for the tilted slab probability: whenever the first
moment $M_1 = \mathbb{E}_R[\mathbb{P}_Y(\lVert (M + R) Y \rVert_\infty \le \varepsilon)]$ is
strictly positive, $\mathbb{P}_R(\mathbb{P}_Y(\lVert (M + R) Y \rVert_\infty \le \varepsilon) > 0)
\ge M_1^2 / \mathbb{E}_R[\mathbb{P}_Y(\lVert (M + R) Y \rVert_\infty \le \varepsilon)^2]$. -/
theorem gaussianMatrixMeasure_pos_tilted_slab_ge (M : Matrix (Fin d) (Fin n) ℝ) (σ C ε : ℝ)
    (hpos : 0 < ∫ R, (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}
      ∂(gaussianMatrixMeasure d n σ)) :
    (∫ R, (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}
        ∂(gaussianMatrixMeasure d n σ)) ^ 2 /
      (∫ R, ((gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}) ^ 2
        ∂(gaussianMatrixMeasure d n σ)) ≤
      (gaussianMatrixMeasure d n σ).real
        {R | 0 < (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}} := by
  let μ := gaussianMatrixMeasure d n σ
  let Z : Matrix (Fin d) (Fin n) ℝ → ℝ := fun R ↦
    (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}
  have hZ_int : Integrable Z μ := integrable_tilted_slab M σ C ε
  have hZ2_int : Integrable (fun R ↦ (Z R) ^ 2) μ := integrable_sq_tilted_slab M σ C ε
  let S : Set (Matrix (Fin d) (Fin n) ℝ) := {R | 0 < Z R}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const
    (measurable_tilted_slab M σ C ε)
  have h1S_int : Integrable (S.indicator (1 : Matrix (Fin d) (Fin n) ℝ → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  let M₁ : ℝ := ∫ R, Z R ∂μ; let M₂ : ℝ := ∫ R, (Z R) ^ 2 ∂μ; let P : ℝ := μ.real S
  have hM₁_ne : M₁ ≠ 0 := hpos.ne'
  have hM₂_pos : 0 < M₂ := (sq_pos_of_pos hpos).trans_le (sq_integral_tilted_slab_le M σ C ε)
  have hM₂_ne : M₂ ≠ 0 := hM₂_pos.ne'
  let t : ℝ := M₂ / M₁
  have hint1 : Integrable (fun R ↦ (Z R) ^ 2 - 2 * t * Z R) μ :=
    hZ2_int.sub (hZ_int.const_mul (2 * t))
  have hint2 : Integrable (fun R ↦ t ^ 2 * S.indicator 1 R) μ := h1S_int.const_mul (t ^ 2)
  have hpt : (fun R ↦ (Z R - t * S.indicator 1 R) ^ 2) =
      fun R ↦ ((Z R) ^ 2 - 2 * t * Z R) + t ^ 2 * S.indicator 1 R := by
    ext R; by_cases hR : R ∈ S
    · simp only [hR, Set.indicator_of_mem, Pi.one_apply, mul_one]; ring
    · have hZ0 : Z R = 0 := le_antisymm (not_lt.mp hR) measureReal_nonneg
      simp [hR, hZ0]
  have hnn : 0 ≤ ∫ R, (Z R - t * S.indicator 1 R) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [hpt, integral_add hint1 hint2, integral_sub hZ2_int (hZ_int.const_mul (2 * t)),
    integral_const_mul, integral_const_mul, integral_indicator_one hS_meas] at hnn
  change 0 ≤ (M₂ - 2 * (M₂ / M₁) * M₁) + (M₂ / M₁) ^ 2 * P at hnn
  have hsimp : (M₂ - 2 * (M₂ / M₁) * M₁) + (M₂ / M₁) ^ 2 * P = (M₂ / M₁) ^ 2 * P - M₂ := by
    field_simp [hM₁_ne]; ring
  rw [hsimp] at hnn
  have hmul := mul_le_mul_of_nonneg_left (show M₂ ≤ (M₂ / M₁) ^ 2 * P by linarith)
    (by positivity : 0 ≤ (M₁ / M₂) ^ 2)
  have hlhs : (M₁ / M₂) ^ 2 * M₂ = M₁ ^ 2 / M₂ := by field_simp [hM₂_ne]
  have hrhs : (M₁ / M₂) ^ 2 * ((M₂ / M₁) ^ 2 * P) = P := by field_simp [hM₁_ne, hM₂_ne]
  rw [hlhs, hrhs] at hmul; exact hmul

/-- Ratio-bound corollary of `gaussianMatrixMeasure_pos_tilted_slab_ge`: if $M_1 > 0$ and
$M_2 \le K M_1^2$, then $\mathbb{P}_R(\mathbb{P}_Y(\lVert (M + R) Y \rVert_\infty \le \varepsilon)
> 0) \ge K^{-1}$. -/
theorem gaussianMatrixMeasure_pos_tilted_slab_ge_inv_of_secondMoment_le
    (M : Matrix (Fin d) (Fin n) ℝ) (σ C ε : ℝ) {K : ℝ}
    (hpos : 0 < ∫ R, (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}
      ∂(gaussianMatrixMeasure d n σ))
    (hle : ∫ R, ((gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}) ^ 2
      ∂(gaussianMatrixMeasure d n σ) ≤
      K * (∫ R, (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}
        ∂(gaussianMatrixMeasure d n σ)) ^ 2) :
    K⁻¹ ≤ (gaussianMatrixMeasure d n σ).real
      {R | 0 < (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}} := by
  refine le_trans ?_ (gaussianMatrixMeasure_pos_tilted_slab_ge M σ C ε hpos)
  let M₁ := ∫ R, (gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}
    ∂(gaussianMatrixMeasure d n σ)
  let M₂ := ∫ R, ((gswTiltedMeasure M σ C).real {y | ‖(M + R).mulVec y‖ ≤ ε}) ^ 2
    ∂(gaussianMatrixMeasure d n σ)
  have hM₁_ne : M₁ ≠ 0 := hpos.ne'
  have hM₂_pos : 0 < M₂ := (sq_pos_of_pos hpos).trans_le (sq_integral_tilted_slab_le M σ C ε)
  have hK_ne : K ≠ 0 :=
    ((mul_pos_iff_of_pos_right (sq_pos_of_pos hpos)).mp (hM₂_pos.trans_le hle)).ne'
  calc
    K⁻¹ = M₁ ^ 2 / (K * M₁ ^ 2) := by field_simp [hM₁_ne, hK_ne]
    _ ≤ M₁ ^ 2 / M₂ := div_le_div_of_nonneg_left (sq_nonneg M₁) hM₂_pos hle

/-! ### Section 4: Komlós Counterexamples for Concluding Parameter Specializations -/

/-- The $d \times n$ horizontal zero-padded identity matrix $(\mathrm{Id}_d \mid 0)$. -/
def paddedIdentityMatrix (d n : ℕ) : Matrix (Fin d) (Fin n) ℝ :=
  fun i j ↦ if i.1 = j.1 then 1 else 0

/-- Explicit definitional formula for `paddedIdentityMatrix`. -/
theorem paddedIdentityMatrix_def (d n : ℕ) :
    paddedIdentityMatrix d n = fun i j ↦ if i.1 = j.1 then 1 else 0 := rfl

/-- Entrywise evaluation of `paddedIdentityMatrix`. -/
@[simp, grind =]
theorem paddedIdentityMatrix_apply (d n : ℕ) (i : Fin d) (j : Fin n) :
    paddedIdentityMatrix d n i j = if i.1 = j.1 then 1 else 0 := rfl

/-- `paddedIdentityMatrix d n` is a Komlós matrix for all $d, n \in \mathbb{N}$. -/
theorem isKomlosMatrix_paddedIdentityMatrix (d n : ℕ) :
    IsKomlosMatrix (paddedIdentityMatrix d n) := by
  rw [isKomlosMatrix_iff_sum_sq_le_one]; intro j
  by_cases hjd : j.1 < d
  · rw [Fintype.sum_eq_single (⟨j.1, hjd⟩ : Fin d)]; · simp
    intro i hi; simp [show i.1 ≠ j.1 from fun h ↦ hi (Fin.ext h)]
  · refine (Finset.sum_eq_zero fun i _ ↦ ?_).trans_le zero_le_one
    simp [show i.1 ≠ j.1 by have := i.2; omega]

/-- For $d \le n$, `paddedIdentityMatrix d n` extracts the first $d$ coordinates of $x$. -/
theorem paddedIdentityMatrix_mulVec_apply {d n : ℕ} (hdn : d ≤ n) (x : Fin n → ℝ) (i : Fin d) :
    (paddedIdentityMatrix d n).mulVec x i = x ⟨i.1, i.2.trans_le hdn⟩ := by
  simp only [Matrix.mulVec, dotProduct, paddedIdentityMatrix_apply]
  rw [Fintype.sum_eq_single (⟨i.1, i.2.trans_le hdn⟩ : Fin n)]; · simp
  intro j hj; simp [show i.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]

/-- For $d \le n$ and any sign vector $x \in \{\pm 1\}^n$,
$\lVert (\mathrm{Id}_d \mid 0) x \rVert_2^2 = d$. -/
theorem sum_mulVec_sq_paddedIdentityMatrix_of_isSignVector {d n : ℕ} (hdn : d ≤ n)
    {x : Fin n → ℝ} (hx : Discrepancy.IsSignVector x) :
    ∑ i : Fin d, ((paddedIdentityMatrix d n).mulVec x i) ^ 2 = d := by
  calc
    ∑ i : Fin d, ((paddedIdentityMatrix d n).mulVec x i) ^ 2
      = ∑ i : Fin d, (x ⟨i.1, i.2.trans_le hdn⟩) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [paddedIdentityMatrix_mulVec_apply hdn]
    _ = ∑ _ : Fin d, (1 : ℝ) := Finset.sum_congr rfl fun _ _ ↦ hx.sq_eq_one _
    _ = d := by simp

/-- Exact half-variance $V = d / 2$ on `paddedIdentityMatrix d n` whenever $d \le n$. -/
theorem gswHalfVariance_paddedIdentityMatrix {d n : ℕ} (hdn : d ≤ n) :
    gswHalfVariance (paddedIdentityMatrix d n) = (d : ℝ) / 2 := by
  rw [gswHalfVariance_def]
  have hconst : (fun ω : GSWOutcome n ↦ ∑ i : Fin d, ((paddedIdentityMatrix d n).mulVec
      (augmentedGSWOutput (paddedIdentityMatrix d n) ω) i) ^ 2) = fun _ ↦ (d : ℝ) :=
    funext fun ω ↦ sum_mulVec_sq_paddedIdentityMatrix_of_isSignVector hdn
      (isSignVector_augmentedGSWOutput _ ω)
  rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]; ring

/-- Counterexample 1: for $d \ge 2$ and $\kappa \le 16$, the parameter choice
$\delta = 32 d^{1 / 2 - \kappa / 32}$ satisfies $\delta \ge 32$ and hence cannot be small. -/
theorem section8_delta_ge_thirty_two_of_kappa_le_sixteen {d : ℕ} (hd : 2 ≤ d) {κ : ℝ}
    (hκ : κ ≤ 16) : 32 ≤ 32 * (d : ℝ) ^ ((1 : ℝ) / 2 - κ / 32) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  linarith [Real.one_le_rpow hd1 (show (0 : ℝ) ≤ 1 / 2 - κ / 32 by linarith)]

/-- Moreover, for $\kappa < 16$, $\delta(d) = 32 d^{1 / 2 - \kappa / 32} \to +\infty$ as
$d \to \infty$. -/
theorem tendsto_section8_delta_atTop_of_kappa_lt_sixteen {κ : ℝ} (hκ : κ < 16) :
    Tendsto (fun d : ℕ ↦ 32 * (d : ℝ) ^ ((1 : ℝ) / 2 - κ / 32)) atTop atTop :=
  Tendsto.const_mul_atTop (by positivity)
    ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop)

/-- Counterexample 2 (exact exponent formula): on `paddedIdentityMatrix d n` with $2 \le d \le n$,
$n = \kappa d \log d$, and $\varepsilon = \sigma \sqrt{\log d}\, d^{-\kappa / 32}$, the exponential
argument $d^2 \varepsilon^2 C V / (\sigma^4 n^2)$ equals
$\frac{C}{2 \sigma^2 \kappa^2 \log d} d^{1 - \kappa / 16}$. -/
theorem section8_exp_exponent_paddedIdentityMatrix {d n : ℕ} {κ σ ε C : ℝ} (hd : 2 ≤ d)
    (hdn : d ≤ n) (hκ : 0 < κ) (hσ : 0 < σ) (hn : (n : ℝ) = κ * (d : ℝ) * Real.log (d : ℝ))
    (hε : ε = σ * √(Real.log (d : ℝ)) * (d : ℝ) ^ (-κ / 32)) :
    (d : ℝ) ^ 2 * ε ^ 2 * C * gswHalfVariance (paddedIdentityMatrix d n) /
        (σ ^ 4 * (n : ℝ) ^ 2) =
      C / (2 * σ ^ 2 * κ ^ 2 * Real.log (d : ℝ)) * (d : ℝ) ^ (1 - κ / 16) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := zero_lt_one.trans hd1
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  have hε2 : ε ^ 2 = σ ^ 2 * Real.log (d : ℝ) * (d : ℝ) ^ (-κ / 16) := by
    rw [hε, mul_pow, mul_pow, Real.sq_sqrt hlog.le, ← Real.rpow_natCast ((d : ℝ) ^ (-κ / 32)) 2,
      ← Real.rpow_mul hd0.le]; congr 2; push_cast; ring
  have hrpow : (d : ℝ) * (d : ℝ) ^ (-κ / 16) = (d : ℝ) ^ (1 - κ / 16) := by
    conv_lhs => enter [1]; rw [← Real.rpow_one (d : ℝ)]
    rw [← Real.rpow_add hd0]; congr 1; ring
  rw [gswHalfVariance_paddedIdentityMatrix hdn, hε2, hn]
  calc
    (d : ℝ) ^ 2 * (σ ^ 2 * Real.log (d : ℝ) * (d : ℝ) ^ (-κ / 16)) * C * ((d : ℝ) / 2) /
        (σ ^ 4 * (κ * (d : ℝ) * Real.log (d : ℝ)) ^ 2)
      = C / (2 * σ ^ 2 * κ ^ 2 * Real.log (d : ℝ)) * ((d : ℝ) * (d : ℝ) ^ (-κ / 16)) := by
        field_simp [hd0.ne', hlog.ne', hκ.ne', hσ.ne']
    _ = C / (2 * σ ^ 2 * κ ^ 2 * Real.log (d : ℝ)) * (d : ℝ) ^ (1 - κ / 16) := by rw [hrpow]

/-- Counterexample 2 (divergence): for $0 < \kappa < 16$, $\sigma > 0$, and $C > 0$, the exponent
$\frac{C}{2 \sigma^2 \kappa^2 \log d} d^{1 - \kappa / 16}$ diverges to $+\infty$ as $d \to \infty$.
-/
theorem tendsto_section8_exp_exponent_atTop_of_kappa_lt_sixteen {κ σ C : ℝ} (hκ_pos : 0 < κ)
    (hκ_lt : κ < 16) (hσ : 0 < σ) (hC : 0 < C) :
    Tendsto (fun d : ℕ ↦ C / (2 * σ ^ 2 * κ ^ 2 * Real.log (d : ℝ)) * (d : ℝ) ^ (1 - κ / 16))
      atTop atTop := by
  let r : ℝ := 1 - κ / 16; have hr : 0 < r := by dsimp [r]; linarith
  let K : ℝ := C / (2 * σ ^ 2 * κ ^ 2) * (r / 2); have hK : 0 < K := by dsimp [K]; positivity
  refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop hK
    ((tendsto_rpow_atTop (half_pos hr)).comp tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_ge_atTop 2] with d hd
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := zero_lt_one.trans hd1
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  have hy_pos : 0 < (d : ℝ) ^ (r / 2) := Real.rpow_pos_of_pos hd0 (r / 2)
  have hlog_le : Real.log (d : ℝ) ≤ (2 / r) * (d : ℝ) ^ (r / 2) := by
    have hlt : Real.log ((d : ℝ) ^ (r / 2)) ≤ (d : ℝ) ^ (r / 2) := by
      linarith [Real.add_one_le_exp (Real.log ((d : ℝ) ^ (r / 2))), Real.exp_log hy_pos]
    rw [Real.log_rpow hd0] at hlt
    exact (le_div_iff₀' (half_pos hr)).mpr hlt |>.trans_eq (by field_simp [hr.ne'])
  have hquo : (r / 2) * (d : ℝ) ^ (r / 2) ≤ (d : ℝ) ^ r / Real.log (d : ℝ) := by
    rw [le_div_iff₀ hlog, show (d : ℝ) ^ r = (d : ℝ) ^ (r / 2) * (d : ℝ) ^ (r / 2) by
      rw [← Real.rpow_add hd0, add_halves]]
    exact (mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ (r / 2) * (d : ℝ) ^ (r / 2)))
      |>.trans_eq (by field_simp [hr.ne'])
  calc
    K * (d : ℝ) ^ (r / 2)
      = C / (2 * σ ^ 2 * κ ^ 2) * ((r / 2) * (d : ℝ) ^ (r / 2)) := by dsimp [K]; ring
    _ ≤ C / (2 * σ ^ 2 * κ ^ 2) * ((d : ℝ) ^ r / Real.log (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hquo (by positivity)
    _ = C / (2 * σ ^ 2 * κ ^ 2 * Real.log (d : ℝ)) * (d : ℝ) ^ (1 - κ / 16) := by
        dsimp [r]; field_simp [hσ.ne', hκ_pos.ne', hlog.ne']

/-- Counterexample 3: on `paddedIdentityMatrix d n` with $2 \le d \le n$, $n = \kappa d \log d$,
and $C = (\log d)^2$, the third comparison factor
$(1 + 32 d C V / (\sigma^2 n^2))^{1 / 4}$ equals the constant
$(1 + 16 / (\sigma^2 \kappa^2))^{1 / 4} > 1$, staying strictly bounded away from $1$. -/
theorem section8_third_factor_paddedIdentityMatrix_at_log_sq {d n : ℕ} {κ σ C : ℝ} (hd : 2 ≤ d)
    (hdn : d ≤ n) (hκ : 0 < κ) (hσ : 0 < σ) (hn : (n : ℝ) = κ * (d : ℝ) * Real.log (d : ℝ))
    (hC : C = (Real.log (d : ℝ)) ^ 2) :
    (1 + 32 * (d : ℝ) * C * gswHalfVariance (paddedIdentityMatrix d n) /
        (σ ^ 2 * (n : ℝ) ^ 2)) ^ ((1 : ℝ) / 4) =
      (1 + 16 / (σ ^ 2 * κ ^ 2)) ^ ((1 : ℝ) / 4) ∧
    1 < (1 + 16 / (σ ^ 2 * κ ^ 2)) ^ ((1 : ℝ) / 4) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := zero_lt_one.trans hd1
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  refine ⟨?_, Real.one_lt_rpow (by linarith [show 0 < 16 / (σ ^ 2 * κ ^ 2) by positivity])
    (by positivity)⟩
  congr 1; rw [gswHalfVariance_paddedIdentityMatrix hdn, hC, hn]
  field_simp [hd0.ne', hlog.ne', hκ.ne', hσ.ne']; ring

end Papers.arxiv_2404_03534
