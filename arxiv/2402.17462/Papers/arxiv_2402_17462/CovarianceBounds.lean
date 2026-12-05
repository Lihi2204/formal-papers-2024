module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinpeng Li, Jingxu Niu, Ke Zhou, "On the upper and lower covariances under multiple
probabilities", arXiv:2402.17462 (v1), https://arxiv.org/abs/2402.17462. Original paper copyright
(c) 2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2402.17462/README.md.
-/

public import Papers.arxiv_2402_17462.CovarianceRepresentations

/-!
# Envelope Bounds, Mean-Certainty Reductions, and Correlation under Multiple Probabilities

Corner, product, midpoint, and duality-gap bounds for upper and lower covariances, exact
evaluations under single-variable mean certainty, and upper and lower correlation coefficients
under zero-mean variance certainty.

## Main declarations

* `upperMeanProd`, `lowerMeanProd`, `midMean`, `upperCorrelation`, `lowerCorrelation`.
* `upperCovariance_upperMean_corner_bounds`, `lowerCovariance_upperMean_corner_bounds`,
  `upperCovariance_lowerMean_corner_bounds`, `lowerCovariance_lowerMean_corner_bounds`,
  `upperCovariance_lower_upper_corner_bounds`, `lowerCovariance_lower_upper_corner_bounds`,
  `upperCovariance_upper_lower_corner_bounds`, `lowerCovariance_upper_lower_corner_bounds`.
* `upperExpectation_mul_bounds`, `lowerExpectation_mul_bounds`,
  `upperCovariance_midMean_bounds`, `lowerCovariance_midMean_bounds`,
  `upperCovariance_sub_lowerCovariance_nonneg`, `upperCovariance_sub_lowerCovariance_le`.
* `upperCovariance_eq_of_lowerMean_eq_upperMean_left`,
  `lowerCovariance_eq_of_lowerMean_eq_upperMean_left`,
  `upperCovariance_eq_of_lowerMean_eq_upperMean_right`,
  `lowerCovariance_eq_of_lowerMean_eq_upperMean_right`,
  `upperCorrelation_eq_of_zero_mean_var_certainty`,
  `lowerCorrelation_eq_of_zero_mean_var_certainty`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2402.17462v1`, Section 3):
`\label{p1}` lines 609–690 (Proposition 3.16 (1)–(4)), `\label{c316}` lines 693–704
(Corollary 3.17), and lines 706–714 (Remark 3.18).
-/

@[expose] public section

namespace Papers.arxiv_2402_17462

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

/-! ### 1. Product mean envelopes, midpoint mean, and correlation coefficients -/

section BoundsAndCorrelationDefs
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Upper corner product `\overline{M}(X, Y) =
\max\{\underline{\mu}_X \underline{\mu}_Y, \overline{\mu}_X \underline{\mu}_Y,
\underline{\mu}_X \overline{\mu}_Y, \overline{\mu}_X \overline{\mu}_Y\}`. -/
noncomputable def upperMeanProd (𝓟 : Set (Measure Ω)) (X Y : Ω → ℝ) : ℝ :=
  max (max (lowerMean 𝓟 X * lowerMean 𝓟 Y) (upperMean 𝓟 X * lowerMean 𝓟 Y))
    (max (lowerMean 𝓟 X * upperMean 𝓟 Y) (upperMean 𝓟 X * upperMean 𝓟 Y))

theorem upperMeanProd_def (𝓟 : Set (Measure Ω)) (X Y : Ω → ℝ) :
    upperMeanProd 𝓟 X Y =
      max (max (lowerMean 𝓟 X * lowerMean 𝓟 Y) (upperMean 𝓟 X * lowerMean 𝓟 Y))
        (max (lowerMean 𝓟 X * upperMean 𝓟 Y) (upperMean 𝓟 X * upperMean 𝓟 Y)) :=
  rfl

theorem upperMeanProd_apply (𝓟 : Set (Measure Ω)) (X Y : Ω → ℝ) :
    upperMeanProd 𝓟 X Y =
      max (max (lowerMean 𝓟 X * lowerMean 𝓟 Y) (upperMean 𝓟 X * lowerMean 𝓟 Y))
        (max (lowerMean 𝓟 X * upperMean 𝓟 Y) (upperMean 𝓟 X * upperMean 𝓟 Y)) :=
  rfl

/-- Lower corner product `\underline{M}(X, Y) =
\min\{\underline{\mu}_X \underline{\mu}_Y, \overline{\mu}_X \underline{\mu}_Y,
\underline{\mu}_X \overline{\mu}_Y, \overline{\mu}_X \overline{\mu}_Y\}`. -/
noncomputable def lowerMeanProd (𝓟 : Set (Measure Ω)) (X Y : Ω → ℝ) : ℝ :=
  min (min (lowerMean 𝓟 X * lowerMean 𝓟 Y) (upperMean 𝓟 X * lowerMean 𝓟 Y))
    (min (lowerMean 𝓟 X * upperMean 𝓟 Y) (upperMean 𝓟 X * upperMean 𝓟 Y))

theorem lowerMeanProd_def (𝓟 : Set (Measure Ω)) (X Y : Ω → ℝ) :
    lowerMeanProd 𝓟 X Y =
      min (min (lowerMean 𝓟 X * lowerMean 𝓟 Y) (upperMean 𝓟 X * lowerMean 𝓟 Y))
        (min (lowerMean 𝓟 X * upperMean 𝓟 Y) (upperMean 𝓟 X * upperMean 𝓟 Y)) :=
  rfl

theorem lowerMeanProd_apply (𝓟 : Set (Measure Ω)) (X Y : Ω → ℝ) :
    lowerMeanProd 𝓟 X Y =
      min (min (lowerMean 𝓟 X * lowerMean 𝓟 Y) (upperMean 𝓟 X * lowerMean 𝓟 Y))
        (min (lowerMean 𝓟 X * upperMean 𝓟 Y) (upperMean 𝓟 X * upperMean 𝓟 Y)) :=
  rfl

/-- Midpoint mean `\rho_X = \frac{1}{2}(\overline{\mu}_X + \underline{\mu}_X)`. -/
noncomputable def midMean (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) : ℝ :=
  (upperMean 𝓟 X + lowerMean 𝓟 X) / 2

theorem midMean_def (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) :
    midMean 𝓟 X = (upperMean 𝓟 X + lowerMean 𝓟 X) / 2 :=
  rfl

theorem midMean_apply (𝓟 : Set (Measure Ω)) (X : Ω → ℝ) :
    midMean 𝓟 X = (upperMean 𝓟 X + lowerMean 𝓟 X) / 2 :=
  rfl

/-- Upper correlation coefficient
`\overline{\rho}_{XY} = \overline{C}(X, Y) / \sqrt{\overline{V}(X)\overline{V}(Y)}`. -/
noncomputable def upperCorrelation (𝓟 : Set (Measure Ω)) (X Y : Ω → ℝ) : ℝ :=
  upperCovariance 𝓟 X Y / Real.sqrt (upperVariance 𝓟 X * upperVariance 𝓟 Y)

theorem upperCorrelation_def (𝓟 : Set (Measure Ω)) (X Y : Ω → ℝ) :
    upperCorrelation 𝓟 X Y =
      upperCovariance 𝓟 X Y / Real.sqrt (upperVariance 𝓟 X * upperVariance 𝓟 Y) :=
  rfl

theorem upperCorrelation_apply (𝓟 : Set (Measure Ω)) (X Y : Ω → ℝ) :
    upperCorrelation 𝓟 X Y =
      upperCovariance 𝓟 X Y / Real.sqrt (upperVariance 𝓟 X * upperVariance 𝓟 Y) :=
  rfl

/-- Lower correlation coefficient
`\underline{\rho}_{XY} = \underline{C}(X, Y) / \sqrt{\overline{V}(X)\overline{V}(Y)}`. -/
noncomputable def lowerCorrelation (𝓟 : Set (Measure Ω)) (X Y : Ω → ℝ) : ℝ :=
  lowerCovariance 𝓟 X Y / Real.sqrt (upperVariance 𝓟 X * upperVariance 𝓟 Y)

theorem lowerCorrelation_def (𝓟 : Set (Measure Ω)) (X Y : Ω → ℝ) :
    lowerCorrelation 𝓟 X Y =
      lowerCovariance 𝓟 X Y / Real.sqrt (upperVariance 𝓟 X * upperVariance 𝓟 Y) :=
  rfl

theorem lowerCorrelation_apply (𝓟 : Set (Measure Ω)) (X Y : Ω → ℝ) :
    lowerCorrelation 𝓟 X Y =
      lowerCovariance 𝓟 X Y / Real.sqrt (upperVariance 𝓟 X * upperVariance 𝓟 Y) :=
  rfl

end BoundsAndCorrelationDefs

/-! ### 2. Proposition 3.16: Envelope bounds and duality gap -/

section Proposition315
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma bddAbove_sub_mul_sub_bound {𝓟 : Set (Measure Ω)}
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) (μ₁ μ₂ : ℝ) :
    BddAbove ((fun P : Measure Ω ↦ ∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂P) '' 𝓟) := by
  simpa only [Pi.sub_apply] using
    (hX.sub_const h𝓟_prob μ₁).bddAbove_integral_mul (hY.sub_const h𝓟_prob μ₂)

private lemma bddBelow_sub_mul_sub_bound {𝓟 : Set (Measure Ω)}
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) (μ₁ μ₂ : ℝ) :
    BddBelow ((fun P : Measure Ω ↦ ∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂P) '' 𝓟) := by
  refine bddBelow_image_integral_of_bddAbove_neg ?_
  convert (hX.sub_const h𝓟_prob μ₁).bddAbove_integral_mul
    (hY.neg.add_const h𝓟_prob μ₂) using 4 with P ω
  simp only [Pi.neg_apply]; ring

private lemma upper_lower_exp_sub_mul_sub_bounds {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y)
    (μ₁ μ₂ a b : ℝ)
    (hab : ∀ x ∈ meanUncertainty 𝓟 X, ∀ y ∈ meanUncertainty 𝓟 Y,
      a ≤ (x - μ₁) * (y - μ₂) ∧ (x - μ₁) * (y - μ₂) ≤ b) :
    (upperCovariance 𝓟 X Y + a ≤ upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂)) ∧
      upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂)) ≤ upperCovariance 𝓟 X Y + b) ∧
    (lowerCovariance 𝓟 X Y + a ≤
        -upperExpectation 𝓟 (fun ω ↦ -((X ω - μ₁) * (Y ω - μ₂))) ∧
      -upperExpectation 𝓟 (fun ω ↦ -((X ω - μ₁) * (Y ω - μ₂))) ≤
        lowerCovariance 𝓟 X Y + b) := by
  have hco_ne := nonempty_credalConvexHull h𝓟_ne
  have hco_prob : ∀ Q ∈ credalConvexHull 𝓟, IsProbabilityMeasure Q :=
    fun _ hQ ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  have hco_X := hX.mem_credalConvexHull; have hco_Y := hY.mem_credalConvexHull
  have hint : ∀ P ∈ 𝓟, Integrable (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂)) P := fun P hP ↦
    (hX.sub_const h𝓟_prob μ₁).integrable_mul (hY.sub_const h𝓟_prob μ₂) hP
  have hneg_eq : -upperExpectation 𝓟 (fun ω ↦ -((X ω - μ₁) * (Y ω - μ₂))) =
      lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂)) := by
    rw [lowerExpectationMeasure_eq_neg_upperExpectation_neg h𝓟_ne (by
      convert bddAbove_sub_mul_sub_bound h𝓟_prob hX hY.neg μ₁ (-μ₂) using 4 with P ω
      simp only [Pi.neg_apply]; ring)]
    rfl
  rw [hneg_eq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX hY,
      ← upperExpectation_credalConvexHull_eq h𝓟_ne hint
        (bddAbove_sub_mul_sub_bound h𝓟_prob hX hY μ₁ μ₂)]
    have hsup_le : sSup ((fun Q : Measure Ω ↦ cov[X, Y; Q]) '' credalConvexHull 𝓟) ≤
        upperExpectation (credalConvexHull 𝓟) (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂)) - a := by
      refine csSup_le (hco_ne.image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸ ?_
      have := hco_prob Q hQ
      have hQ_ab := hab _
        (integral_mem_meanUncertainty_of_mem_credalConvexHull h𝓟_ne h𝓟_prob hX hQ) _
        (integral_mem_meanUncertainty_of_mem_credalConvexHull h𝓟_ne h𝓟_prob hY hQ)
      have hle := le_upperExpectation_of_mem
        (bddAbove_sub_mul_sub_bound hco_prob hco_X hco_Y μ₁ μ₂) hQ
      rw [integral_sub_mul_sub_eq_covariance_add (hco_X.1 Q hQ) (hco_Y.1 Q hQ)] at hle
      linarith [hQ_ab.1]
    linarith
  · rw [upperExpectation_apply, upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX hY]
    refine csSup_le (h𝓟_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ ?_
    dsimp only; have := h𝓟_prob P hP
    rw [integral_sub_mul_sub_eq_covariance_add (hX.1 P hP) (hY.1 P hP)]
    have hP_ab := hab _ (integral_mem_meanUncertainty h𝓟_prob hX hP) _
      (integral_mem_meanUncertainty h𝓟_prob hY hP)
    linarith [hP_ab.2, le_csSup (bddAbove_covariance_credalConvexHull h𝓟_prob hX hY)
      ⟨P, subset_credalConvexHull 𝓟 hP, rfl⟩]
  · rw [lowerExpectationMeasure_apply,
      lowerCovariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob hX hY]
    refine le_csInf (h𝓟_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ ?_
    dsimp only; have := h𝓟_prob P hP
    rw [integral_sub_mul_sub_eq_covariance_add (hX.1 P hP) (hY.1 P hP)]
    have hP_ab := hab _ (integral_mem_meanUncertainty h𝓟_prob hX hP) _
      (integral_mem_meanUncertainty h𝓟_prob hY hP)
    linarith [hP_ab.1, csInf_le (bddBelow_covariance_credalConvexHull h𝓟_prob hX hY)
      ⟨P, subset_credalConvexHull 𝓟 hP, rfl⟩]
  · rw [lowerCovariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob hX hY,
      ← lowerExpectationMeasure_credalConvexHull_eq h𝓟_ne hint
        (bddBelow_sub_mul_sub_bound h𝓟_prob hX hY μ₁ μ₂)]
    have hinf_ge : lowerExpectationMeasure (credalConvexHull 𝓟)
        (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂)) - b ≤
        sInf ((fun Q : Measure Ω ↦ cov[X, Y; Q]) '' credalConvexHull 𝓟) := by
      refine le_csInf (hco_ne.image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸ ?_
      have := hco_prob Q hQ
      have hQ_ab := hab _
        (integral_mem_meanUncertainty_of_mem_credalConvexHull h𝓟_ne h𝓟_prob hX hQ) _
        (integral_mem_meanUncertainty_of_mem_credalConvexHull h𝓟_ne h𝓟_prob hY hQ)
      have hle := lowerExpectationMeasure_le_of_mem
        (bddBelow_sub_mul_sub_bound hco_prob hco_X hco_Y μ₁ μ₂) hQ
      rw [integral_sub_mul_sub_eq_covariance_add (hco_X.1 Q hQ) (hco_Y.1 Q hQ)] at hle
      linarith [hQ_ab.2]
    linarith

/-- Upper-corner upper covariance bounds (`\label{p1}`, Proposition 3.16 (1)). -/
theorem upperCovariance_upperMean_corner_bounds {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    upperCovariance 𝓟 X Y ≤
      upperExpectation 𝓟 (fun ω ↦ (X ω - upperMean 𝓟 X) * (Y ω - upperMean 𝓟 Y)) ∧
    upperExpectation 𝓟 (fun ω ↦ (X ω - upperMean 𝓟 X) * (Y ω - upperMean 𝓟 Y)) ≤
      upperCovariance 𝓟 X Y +
        (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) := by
  simpa only [add_zero] using (upper_lower_exp_sub_mul_sub_bounds h𝓟_ne h𝓟_prob hX hY
    (upperMean 𝓟 X) (upperMean 𝓟 Y) 0
    ((upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y))
    fun x hx y hy ↦ ⟨mul_nonneg_of_nonpos_of_nonpos (by linarith [hx.2]) (by linarith [hy.2]), by
      nlinarith [hx.1, hx.2, hy.1, hy.2]⟩).1

/-- Upper-corner lower covariance bounds (`\label{p1}`, Proposition 3.16 (1)). -/
theorem lowerCovariance_upperMean_corner_bounds {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    lowerCovariance 𝓟 X Y ≤
      -upperExpectation 𝓟 (fun ω ↦ -((X ω - upperMean 𝓟 X) * (Y ω - upperMean 𝓟 Y))) ∧
    -upperExpectation 𝓟 (fun ω ↦ -((X ω - upperMean 𝓟 X) * (Y ω - upperMean 𝓟 Y))) ≤
      lowerCovariance 𝓟 X Y +
        (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) := by
  simpa only [add_zero] using (upper_lower_exp_sub_mul_sub_bounds h𝓟_ne h𝓟_prob hX hY
    (upperMean 𝓟 X) (upperMean 𝓟 Y) 0
    ((upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y))
    fun x hx y hy ↦ ⟨mul_nonneg_of_nonpos_of_nonpos (by linarith [hx.2]) (by linarith [hy.2]), by
      nlinarith [hx.1, hx.2, hy.1, hy.2]⟩).2

/-- Lower-corner upper covariance bounds (`\label{p1}`, Proposition 3.16 (1)). -/
theorem upperCovariance_lowerMean_corner_bounds {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    upperCovariance 𝓟 X Y ≤
      upperExpectation 𝓟 (fun ω ↦ (X ω - lowerMean 𝓟 X) * (Y ω - lowerMean 𝓟 Y)) ∧
    upperExpectation 𝓟 (fun ω ↦ (X ω - lowerMean 𝓟 X) * (Y ω - lowerMean 𝓟 Y)) ≤
      upperCovariance 𝓟 X Y +
        (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) := by
  simpa only [add_zero] using (upper_lower_exp_sub_mul_sub_bounds h𝓟_ne h𝓟_prob hX hY
    (lowerMean 𝓟 X) (lowerMean 𝓟 Y) 0
    ((upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y))
    fun x hx y hy ↦ ⟨mul_nonneg (by linarith [hx.1]) (by linarith [hy.1]), by
      nlinarith [hx.1, hx.2, hy.1, hy.2]⟩).1

/-- Lower-corner lower covariance bounds (`\label{p1}`, Proposition 3.16 (1)). -/
theorem lowerCovariance_lowerMean_corner_bounds {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    lowerCovariance 𝓟 X Y ≤
      -upperExpectation 𝓟 (fun ω ↦ -((X ω - lowerMean 𝓟 X) * (Y ω - lowerMean 𝓟 Y))) ∧
    -upperExpectation 𝓟 (fun ω ↦ -((X ω - lowerMean 𝓟 X) * (Y ω - lowerMean 𝓟 Y))) ≤
      lowerCovariance 𝓟 X Y +
        (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) := by
  simpa only [add_zero] using (upper_lower_exp_sub_mul_sub_bounds h𝓟_ne h𝓟_prob hX hY
    (lowerMean 𝓟 X) (lowerMean 𝓟 Y) 0
    ((upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y))
    fun x hx y hy ↦ ⟨mul_nonneg (by linarith [hx.1]) (by linarith [hy.1]), by
      nlinarith [hx.1, hx.2, hy.1, hy.2]⟩).2

/-- Opposite-corner `(lowerMean X, upperMean Y)` upper covariance bounds (`\label{p1}`,
Proposition 3.16 (1)). -/
theorem upperCovariance_lower_upper_corner_bounds {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    upperCovariance 𝓟 X Y -
        (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) ≤
      upperExpectation 𝓟 (fun ω ↦ (X ω - lowerMean 𝓟 X) * (Y ω - upperMean 𝓟 Y)) ∧
    upperExpectation 𝓟 (fun ω ↦ (X ω - lowerMean 𝓟 X) * (Y ω - upperMean 𝓟 Y)) ≤
      upperCovariance 𝓟 X Y +
        (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) := by
  simpa only [sub_eq_add_neg] using (upper_lower_exp_sub_mul_sub_bounds h𝓟_ne h𝓟_prob hX hY
    (lowerMean 𝓟 X) (upperMean 𝓟 Y)
    (-((upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y)))
    ((upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y))
    fun x hx y hy ↦ ⟨by nlinarith [hx.1, hx.2, hy.1, hy.2], by
      nlinarith [hx.1, hx.2, hy.1, hy.2]⟩).1

/-- Opposite-corner `(lowerMean X, upperMean Y)` lower covariance bounds (`\label{p1}`,
Proposition 3.16 (1)). -/
theorem lowerCovariance_lower_upper_corner_bounds {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    lowerCovariance 𝓟 X Y -
        (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) ≤
      -upperExpectation 𝓟 (fun ω ↦ -((X ω - lowerMean 𝓟 X) * (Y ω - upperMean 𝓟 Y))) ∧
    -upperExpectation 𝓟 (fun ω ↦ -((X ω - lowerMean 𝓟 X) * (Y ω - upperMean 𝓟 Y))) ≤
      lowerCovariance 𝓟 X Y +
        (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) := by
  simpa only [sub_eq_add_neg] using (upper_lower_exp_sub_mul_sub_bounds h𝓟_ne h𝓟_prob hX hY
    (lowerMean 𝓟 X) (upperMean 𝓟 Y)
    (-((upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y)))
    ((upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y))
    fun x hx y hy ↦ ⟨by nlinarith [hx.1, hx.2, hy.1, hy.2], by
      nlinarith [hx.1, hx.2, hy.1, hy.2]⟩).2

/-- Opposite-corner `(upperMean X, lowerMean Y)` upper covariance bounds (`\label{p1}`,
Proposition 3.16 (1)). -/
theorem upperCovariance_upper_lower_corner_bounds {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    upperCovariance 𝓟 X Y -
        (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) ≤
      upperExpectation 𝓟 (fun ω ↦ (X ω - upperMean 𝓟 X) * (Y ω - lowerMean 𝓟 Y)) ∧
    upperExpectation 𝓟 (fun ω ↦ (X ω - upperMean 𝓟 X) * (Y ω - lowerMean 𝓟 Y)) ≤
      upperCovariance 𝓟 X Y +
        (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) := by
  simpa only [sub_eq_add_neg] using (upper_lower_exp_sub_mul_sub_bounds h𝓟_ne h𝓟_prob hX hY
    (upperMean 𝓟 X) (lowerMean 𝓟 Y)
    (-((upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y)))
    ((upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y))
    fun x hx y hy ↦ ⟨by nlinarith [hx.1, hx.2, hy.1, hy.2], by
      nlinarith [hx.1, hx.2, hy.1, hy.2]⟩).1

/-- Opposite-corner `(upperMean X, lowerMean Y)` lower covariance bounds (`\label{p1}`,
Proposition 3.16 (1)). -/
theorem lowerCovariance_upper_lower_corner_bounds {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    lowerCovariance 𝓟 X Y -
        (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) ≤
      -upperExpectation 𝓟 (fun ω ↦ -((X ω - upperMean 𝓟 X) * (Y ω - lowerMean 𝓟 Y))) ∧
    -upperExpectation 𝓟 (fun ω ↦ -((X ω - upperMean 𝓟 X) * (Y ω - lowerMean 𝓟 Y))) ≤
      lowerCovariance 𝓟 X Y +
        (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) := by
  simpa only [sub_eq_add_neg] using (upper_lower_exp_sub_mul_sub_bounds h𝓟_ne h𝓟_prob hX hY
    (upperMean 𝓟 X) (lowerMean 𝓟 Y)
    (-((upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y)))
    ((upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y))
    fun x hx y hy ↦ ⟨by nlinarith [hx.1, hx.2, hy.1, hy.2], by
      nlinarith [hx.1, hx.2, hy.1, hy.2]⟩).2

private lemma mul_mem_Icc_meanProd {𝓟 : Set (Measure Ω)} {X Y : Ω → ℝ}
    {x y : ℝ} (hx : x ∈ meanUncertainty 𝓟 X) (hy : y ∈ meanUncertainty 𝓟 Y) :
    lowerMeanProd 𝓟 X Y ≤ x * y ∧ x * y ≤ upperMeanProd 𝓟 X Y := by
  dsimp only [lowerMeanProd, upperMeanProd]
  have hx1 : lowerMean 𝓟 X * y ≤ x * y ∨ upperMean 𝓟 X * y ≤ x * y := by
    rcases le_total 0 y with hy0 | hy0
    · exact Or.inl (mul_le_mul_of_nonneg_right hx.1 hy0)
    · exact Or.inr (mul_le_mul_of_nonpos_right hx.2 hy0)
  have hx2 : x * y ≤ lowerMean 𝓟 X * y ∨ x * y ≤ upperMean 𝓟 X * y := by
    rcases le_total 0 y with hy0 | hy0
    · exact Or.inr (mul_le_mul_of_nonneg_right hx.2 hy0)
    · exact Or.inl (mul_le_mul_of_nonpos_right hx.1 hy0)
  have hly : min (lowerMean 𝓟 X * lowerMean 𝓟 Y) (lowerMean 𝓟 X * upperMean 𝓟 Y) ≤
      lowerMean 𝓟 X * y ∧
      lowerMean 𝓟 X * y ≤
        max (lowerMean 𝓟 X * lowerMean 𝓟 Y) (lowerMean 𝓟 X * upperMean 𝓟 Y) := by
    rcases le_total 0 (lowerMean 𝓟 X) with h0 | h0
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 h0),
        (mul_le_mul_of_nonneg_left hy.2 h0).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 h0),
        (mul_le_mul_of_nonpos_left hy.1 h0).trans (le_max_left _ _)⟩
  have huy : min (upperMean 𝓟 X * lowerMean 𝓟 Y) (upperMean 𝓟 X * upperMean 𝓟 Y) ≤
      upperMean 𝓟 X * y ∧
      upperMean 𝓟 X * y ≤
        max (upperMean 𝓟 X * lowerMean 𝓟 Y) (upperMean 𝓟 X * upperMean 𝓟 Y) := by
    rcases le_total 0 (upperMean 𝓟 X) with h0 | h0
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 h0),
        (mul_le_mul_of_nonneg_left hy.2 h0).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 h0),
        (mul_le_mul_of_nonpos_left hy.1 h0).trans (le_max_left _ _)⟩
  refine ⟨?_, ?_⟩
  · rcases hx1 with h1 | h1
    · exact ((le_min ((min_le_left _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_left _ _))).trans hly.1).trans h1
    · exact ((le_min ((min_le_left _ _).trans (min_le_right _ _))
        ((min_le_right _ _).trans (min_le_right _ _))).trans huy.1).trans h1
  · rcases hx2 with h2 | h2
    · exact h2.trans (hly.2.trans (max_le ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _))))
    · exact h2.trans (huy.2.trans (max_le ((le_max_right _ _).trans (le_max_left _ _))
        ((le_max_right _ _).trans (le_max_right _ _))))

/-- Upper product-expectation bounds (`\label{p1}`, Proposition 3.16 (2)). -/
theorem upperExpectation_mul_bounds {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    upperCovariance 𝓟 X Y + lowerMeanProd 𝓟 X Y ≤ upperExpectation 𝓟 (fun ω ↦ X ω * Y ω) ∧
      upperExpectation 𝓟 (fun ω ↦ X ω * Y ω) ≤ upperCovariance 𝓟 X Y + upperMeanProd 𝓟 X Y := by
  simpa only [sub_zero] using (upper_lower_exp_sub_mul_sub_bounds h𝓟_ne h𝓟_prob hX hY 0 0
    (lowerMeanProd 𝓟 X Y) (upperMeanProd 𝓟 X Y) fun x hx y hy ↦ by
      simpa only [sub_zero] using mul_mem_Icc_meanProd hx hy).1

/-- Lower product-expectation bounds (`\label{p1}`, Proposition 3.16 (2)). -/
theorem lowerExpectation_mul_bounds {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    lowerCovariance 𝓟 X Y + lowerMeanProd 𝓟 X Y ≤
        -upperExpectation 𝓟 (fun ω ↦ -(X ω * Y ω)) ∧
      -upperExpectation 𝓟 (fun ω ↦ -(X ω * Y ω)) ≤
        lowerCovariance 𝓟 X Y + upperMeanProd 𝓟 X Y := by
  simpa only [sub_zero] using (upper_lower_exp_sub_mul_sub_bounds h𝓟_ne h𝓟_prob hX hY 0 0
    (lowerMeanProd 𝓟 X Y) (upperMeanProd 𝓟 X Y) fun x hx y hy ↦ by
      simpa only [sub_zero] using mul_mem_Icc_meanProd hx hy).2

private lemma sub_midMean_mul_bounds {𝓟 : Set (Measure Ω)} {X Y : Ω → ℝ}
    {x y : ℝ} (hx : x ∈ meanUncertainty 𝓟 X) (hy : y ∈ meanUncertainty 𝓟 Y) :
    -((1 / 4 : ℝ) * (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y)) ≤
        (x - midMean 𝓟 X) * (y - midMean 𝓟 Y) ∧
      (x - midMean 𝓟 X) * (y - midMean 𝓟 Y) ≤
        (1 / 4 : ℝ) * (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) := by
  dsimp only [midMean]
  have h1 : |x - (upperMean 𝓟 X + lowerMean 𝓟 X) / 2| ≤
      (upperMean 𝓟 X - lowerMean 𝓟 X) / 2 := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have h2 : |y - (upperMean 𝓟 Y + lowerMean 𝓟 Y) / 2| ≤
      (upperMean 𝓟 Y - lowerMean 𝓟 Y) / 2 := by
    rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  have habs : |(x - (upperMean 𝓟 X + lowerMean 𝓟 X) / 2) *
      (y - (upperMean 𝓟 Y + lowerMean 𝓟 Y) / 2)| ≤
      (1 / 4 : ℝ) * (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) := by
    rw [abs_mul]
    calc |x - (upperMean 𝓟 X + lowerMean 𝓟 X) / 2| * |y - (upperMean 𝓟 Y + lowerMean 𝓟 Y) / 2|
        ≤ ((upperMean 𝓟 X - lowerMean 𝓟 X) / 2) * ((upperMean 𝓟 Y - lowerMean 𝓟 Y) / 2) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by linarith [hx.1, hx.2])
      _ = (1 / 4 : ℝ) * (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) := by
          ring
  exact abs_le.mp habs

/-- Midpoint bounds for upper covariance (`\label{p1}`, Proposition 3.16 (3)). -/
theorem upperCovariance_midMean_bounds {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    upperExpectation 𝓟 (fun ω ↦ (X ω - midMean 𝓟 X) * (Y ω - midMean 𝓟 Y)) -
        (1 / 4) * (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) ≤
      upperCovariance 𝓟 X Y ∧
    upperCovariance 𝓟 X Y ≤
      upperExpectation 𝓟 (fun ω ↦ (X ω - midMean 𝓟 X) * (Y ω - midMean 𝓟 Y)) +
        (1 / 4) * (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) := by
  have hb := (upper_lower_exp_sub_mul_sub_bounds h𝓟_ne h𝓟_prob hX hY
    (midMean 𝓟 X) (midMean 𝓟 Y)
    (-((1 / 4 : ℝ) * (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y)))
    ((1 / 4 : ℝ) * (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y))
    fun _ hx _ hy ↦ sub_midMean_mul_bounds hx hy).1
  exact ⟨by linarith [hb.2], by linarith [hb.1]⟩

/-- Midpoint bounds for lower covariance (`\label{p1}`, Proposition 3.16 (3)). -/
theorem lowerCovariance_midMean_bounds {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    -upperExpectation 𝓟 (fun ω ↦ -((X ω - midMean 𝓟 X) * (Y ω - midMean 𝓟 Y))) -
        (1 / 4) * (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) ≤
      lowerCovariance 𝓟 X Y ∧
    lowerCovariance 𝓟 X Y ≤
      -upperExpectation 𝓟 (fun ω ↦ -((X ω - midMean 𝓟 X) * (Y ω - midMean 𝓟 Y))) +
        (1 / 4) * (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) := by
  have hb := (upper_lower_exp_sub_mul_sub_bounds h𝓟_ne h𝓟_prob hX hY
    (midMean 𝓟 X) (midMean 𝓟 Y)
    (-((1 / 4 : ℝ) * (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y)))
    ((1 / 4 : ℝ) * (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y))
    fun _ hx _ hy ↦ sub_midMean_mul_bounds hx hy).2
  exact ⟨by linarith [hb.2], by linarith [hb.1]⟩

/-- Nonnegativity of the covariance duality gap (`\label{p1}`, Proposition 3.16 (4), left). -/
theorem upperCovariance_sub_lowerCovariance_nonneg {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    0 ≤ upperCovariance 𝓟 X Y - lowerCovariance 𝓟 X Y :=
  sub_nonneg.mpr (lowerCovariance_le_upperCovariance h𝓟_ne h𝓟_prob hX hY)

/-- Upper bound on the covariance duality gap (`\label{p1}`, Proposition 3.16 (4), right). -/
theorem upperCovariance_sub_lowerCovariance_le {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    upperCovariance 𝓟 X Y - lowerCovariance 𝓟 X Y ≤
      upperExpectation 𝓟 (fun ω ↦ (X ω - midMean 𝓟 X) * (Y ω - midMean 𝓟 Y)) +
        upperExpectation 𝓟 (fun ω ↦ -((X ω - midMean 𝓟 X) * (Y ω - midMean 𝓟 Y))) +
        (1 / 2) * (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) := by
  have hup := (upperCovariance_midMean_bounds h𝓟_ne h𝓟_prob hX hY).2
  have hlow := (lowerCovariance_midMean_bounds h𝓟_ne h𝓟_prob hX hY).1
  linarith

end Proposition315

/-! ### 3. Corollary 3.17 and Remark 3.18: Mean certainty and correlation -/

section Corollary316AndRemark317
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Upper covariance under left mean certainty (`\label{c316}`, Corollary 3.17). -/
theorem upperCovariance_eq_of_lowerMean_eq_upperMean_left {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y)
    (hmean : lowerMean 𝓟 X = upperMean 𝓟 X) :
    upperCovariance 𝓟 X Y =
      upperExpectation 𝓟 (fun ω ↦ (X ω - upperMean 𝓟 X) * (Y ω - midMean 𝓟 Y)) := by
  have hmid : midMean 𝓟 X = upperMean 𝓟 X := by dsimp only [midMean]; linarith
  have hb := upperCovariance_midMean_bounds h𝓟_ne h𝓟_prob hX hY
  rw [hmid, hmean, sub_self, mul_zero, zero_mul, add_zero, sub_zero] at hb
  exact le_antisymm hb.2 hb.1

/-- Lower covariance under left mean certainty (`\label{c316}`, Corollary 3.17). -/
theorem lowerCovariance_eq_of_lowerMean_eq_upperMean_left {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y)
    (hmean : lowerMean 𝓟 X = upperMean 𝓟 X) :
    lowerCovariance 𝓟 X Y =
      -upperExpectation 𝓟 (fun ω ↦ -((X ω - upperMean 𝓟 X) * (Y ω - midMean 𝓟 Y))) := by
  have hmid : midMean 𝓟 X = upperMean 𝓟 X := by dsimp only [midMean]; linarith
  have hb := lowerCovariance_midMean_bounds h𝓟_ne h𝓟_prob hX hY
  rw [hmid, hmean, sub_self, mul_zero, zero_mul, add_zero, sub_zero] at hb
  exact le_antisymm hb.2 hb.1

/-- Upper covariance under right mean certainty (`\label{c316}`, Corollary 3.17). -/
theorem upperCovariance_eq_of_lowerMean_eq_upperMean_right {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y)
    (hmean : lowerMean 𝓟 Y = upperMean 𝓟 Y) :
    upperCovariance 𝓟 X Y =
      upperExpectation 𝓟 (fun ω ↦ (X ω - midMean 𝓟 X) * (Y ω - upperMean 𝓟 Y)) := by
  have hmid : midMean 𝓟 Y = upperMean 𝓟 Y := by dsimp only [midMean]; linarith
  have hb := upperCovariance_midMean_bounds h𝓟_ne h𝓟_prob hX hY
  rw [hmid, hmean, sub_self, mul_zero, add_zero, sub_zero] at hb
  exact le_antisymm hb.2 hb.1

/-- Lower covariance under right mean certainty (`\label{c316}`, Corollary 3.17). -/
theorem lowerCovariance_eq_of_lowerMean_eq_upperMean_right {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y)
    (hmean : lowerMean 𝓟 Y = upperMean 𝓟 Y) :
    lowerCovariance 𝓟 X Y =
      -upperExpectation 𝓟 (fun ω ↦ -((X ω - midMean 𝓟 X) * (Y ω - upperMean 𝓟 Y))) := by
  have hmid : midMean 𝓟 Y = upperMean 𝓟 Y := by dsimp only [midMean]; linarith
  have hb := lowerCovariance_midMean_bounds h𝓟_ne h𝓟_prob hX hY
  rw [hmid, hmean, sub_self, mul_zero, add_zero, sub_zero] at hb
  exact le_antisymm hb.2 hb.1

private lemma upperVariance_eq_upperExpectation_sq_of_zero_mean {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X)
    (hX0_up : upperExpectation 𝓟 X = 0) (hX0_neg : upperExpectation 𝓟 (-X) = 0) :
    upperVariance 𝓟 X = upperExpectation 𝓟 (fun ω ↦ X ω ^ 2) := by
  have hmean : meanUncertainty 𝓟 X = {0} := by
    rw [meanUncertainty_def, lowerMean_eq_neg_upperExpectation_neg h𝓟_ne h𝓟_prob hX,
      upperMean_apply, hX0_up, hX0_neg, neg_zero, Set.Icc_self]
  rw [upperVariance_apply, hmean, Set.image_singleton, csInf_singleton]
  simp only [sub_zero]

private lemma lowerVariance_eq_neg_upperExpectation_neg_sq_of_zero_mean {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X)
    (hX0_up : upperExpectation 𝓟 X = 0) (hX0_neg : upperExpectation 𝓟 (-X) = 0) :
    lowerVariance 𝓟 X = -upperExpectation 𝓟 (fun ω ↦ -(X ω ^ 2)) := by
  have hmean : meanUncertainty 𝓟 X = {0} := by
    rw [meanUncertainty_def, lowerMean_eq_neg_upperExpectation_neg h𝓟_ne h𝓟_prob hX,
      upperMean_apply, hX0_up, hX0_neg, neg_zero, Set.Icc_self]
  rw [lowerVariance_apply, hmean, Set.image_singleton, csInf_singleton,
    lowerExpectationMeasure_eq_neg_upperExpectation_neg h𝓟_ne
      (by simpa only [sub_zero] using hX.bddAbove_integral_neg_sub_sq h𝓟_prob 0)]
  simp only [sub_zero]; rfl

/-- Upper correlation coefficient under zero-mean variance certainty (Remark 3.18). -/
theorem upperCorrelation_eq_of_zero_mean_var_certainty {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y)
    (hX0_up : upperExpectation 𝓟 X = 0) (hX0_neg : upperExpectation 𝓟 (-X) = 0)
    (hY0_up : upperExpectation 𝓟 Y = 0) (hY0_neg : upperExpectation 𝓟 (-Y) = 0)
    {VX VY : ℝ}
    (hVX_up : upperExpectation 𝓟 (fun ω ↦ X ω ^ 2) = VX)
    (hVX_low : -upperExpectation 𝓟 (fun ω ↦ -(X ω ^ 2)) = VX)
    (hVY_up : upperExpectation 𝓟 (fun ω ↦ Y ω ^ 2) = VY)
    (hVY_low : -upperExpectation 𝓟 (fun ω ↦ -(Y ω ^ 2)) = VY) :
    upperVariance 𝓟 X = VX ∧ lowerVariance 𝓟 X = VX ∧
      upperVariance 𝓟 Y = VY ∧ lowerVariance 𝓟 Y = VY ∧
      upperCorrelation 𝓟 X Y = upperExpectation 𝓟 (fun ω ↦ X ω * Y ω) / Real.sqrt (VX * VY) := by
  have hlX : lowerMean 𝓟 X = 0 := by
    rw [lowerMean_eq_neg_upperExpectation_neg h𝓟_ne h𝓟_prob hX, hX0_neg, neg_zero]
  have huX : upperMean 𝓟 X = 0 := hX0_up
  have hmY : midMean 𝓟 Y = 0 := by
    dsimp only [midMean]
    rw [upperMean_apply, lowerMean_eq_neg_upperExpectation_neg h𝓟_ne h𝓟_prob hY, hY0_up, hY0_neg]
    norm_num
  have hcov : upperCovariance 𝓟 X Y = upperExpectation 𝓟 (fun ω ↦ X ω * Y ω) := by
    rw [upperCovariance_eq_of_lowerMean_eq_upperMean_left h𝓟_ne h𝓟_prob hX hY (hlX.trans huX.symm),
      huX, hmY]
    simp only [sub_zero]
  have hVX1 : upperVariance 𝓟 X = VX :=
    (upperVariance_eq_upperExpectation_sq_of_zero_mean h𝓟_ne h𝓟_prob hX hX0_up hX0_neg).trans hVX_up
  have hVX2 : lowerVariance 𝓟 X = VX :=
    (lowerVariance_eq_neg_upperExpectation_neg_sq_of_zero_mean
      h𝓟_ne h𝓟_prob hX hX0_up hX0_neg).trans hVX_low
  have hVY1 : upperVariance 𝓟 Y = VY :=
    (upperVariance_eq_upperExpectation_sq_of_zero_mean h𝓟_ne h𝓟_prob hY hY0_up hY0_neg).trans hVY_up
  have hVY2 : lowerVariance 𝓟 Y = VY :=
    (lowerVariance_eq_neg_upperExpectation_neg_sq_of_zero_mean
      h𝓟_ne h𝓟_prob hY hY0_up hY0_neg).trans hVY_low
  refine ⟨hVX1, hVX2, hVY1, hVY2, ?_⟩
  rw [upperCorrelation_apply, hcov, hVX1, hVY1]

/-- Lower correlation coefficient under zero-mean variance certainty (Remark 3.18). -/
theorem lowerCorrelation_eq_of_zero_mean_var_certainty {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y)
    (hX0_up : upperExpectation 𝓟 X = 0) (hX0_neg : upperExpectation 𝓟 (-X) = 0)
    (hY0_up : upperExpectation 𝓟 Y = 0) (hY0_neg : upperExpectation 𝓟 (-Y) = 0)
    {VX VY : ℝ}
    (hVX_up : upperExpectation 𝓟 (fun ω ↦ X ω ^ 2) = VX)
    (hVX_low : -upperExpectation 𝓟 (fun ω ↦ -(X ω ^ 2)) = VX)
    (hVY_up : upperExpectation 𝓟 (fun ω ↦ Y ω ^ 2) = VY)
    (hVY_low : -upperExpectation 𝓟 (fun ω ↦ -(Y ω ^ 2)) = VY) :
    upperVariance 𝓟 X = VX ∧ lowerVariance 𝓟 X = VX ∧
      upperVariance 𝓟 Y = VY ∧ lowerVariance 𝓟 Y = VY ∧
      lowerCorrelation 𝓟 X Y =
        -upperExpectation 𝓟 (fun ω ↦ -(X ω * Y ω)) / Real.sqrt (VX * VY) := by
  have hlX : lowerMean 𝓟 X = 0 := by
    rw [lowerMean_eq_neg_upperExpectation_neg h𝓟_ne h𝓟_prob hX, hX0_neg, neg_zero]
  have huX : upperMean 𝓟 X = 0 := hX0_up
  have hmY : midMean 𝓟 Y = 0 := by
    dsimp only [midMean]
    rw [upperMean_apply, lowerMean_eq_neg_upperExpectation_neg h𝓟_ne h𝓟_prob hY, hY0_up, hY0_neg]
    norm_num
  have hcov : lowerCovariance 𝓟 X Y = -upperExpectation 𝓟 (fun ω ↦ -(X ω * Y ω)) := by
    rw [lowerCovariance_eq_of_lowerMean_eq_upperMean_left h𝓟_ne h𝓟_prob hX hY (hlX.trans huX.symm),
      huX, hmY]
    simp only [sub_zero]
  have hVX1 : upperVariance 𝓟 X = VX :=
    (upperVariance_eq_upperExpectation_sq_of_zero_mean h𝓟_ne h𝓟_prob hX hX0_up hX0_neg).trans hVX_up
  have hVX2 : lowerVariance 𝓟 X = VX :=
    (lowerVariance_eq_neg_upperExpectation_neg_sq_of_zero_mean
      h𝓟_ne h𝓟_prob hX hX0_up hX0_neg).trans hVX_low
  have hVY1 : upperVariance 𝓟 Y = VY :=
    (upperVariance_eq_upperExpectation_sq_of_zero_mean h𝓟_ne h𝓟_prob hY hY0_up hY0_neg).trans hVY_up
  have hVY2 : lowerVariance 𝓟 Y = VY :=
    (lowerVariance_eq_neg_upperExpectation_neg_sq_of_zero_mean
      h𝓟_ne h𝓟_prob hY hY0_up hY0_neg).trans hVY_low
  refine ⟨hVX1, hVX2, hVY1, hVY2, ?_⟩
  rw [lowerCorrelation_apply, hcov, hVX1, hVY1]

end Corollary316AndRemark317

end Papers.arxiv_2402_17462
