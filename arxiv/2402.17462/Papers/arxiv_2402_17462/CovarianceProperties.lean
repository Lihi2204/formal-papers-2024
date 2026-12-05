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

public import Papers.arxiv_2402_17462.UpperLowerCovariance

/-!
# Algebraic Properties, Inequalities, and Standardization of Upper and Lower Covariances

Symmetry, translation invariance, sub-additivity and super-additivity, positive homogeneity,
conjugate negation identities, variance-covariance inequalities (sum bounds, polarization bounds,
Cauchy-Schwarz), and location-scale standardization.

## Main declarations

* `upperCovariance_comm`, `lowerCovariance_comm`, `upperCovariance_add_const`,
  `lowerCovariance_add_const`, `upperCovariance_add_left`, `upperCovariance_add_right`,
  `lowerCovariance_add_left`, `lowerCovariance_add_right`, `upperCovariance_smul_of_mul_nonneg`,
  `lowerCovariance_smul_of_mul_nonneg`, `upperCovariance_smul_of_mul_nonpos`,
  `lowerCovariance_neg_left`, `lowerCovariance_neg_right`.
* `upperVariance_add_le`, `lowerVariance_add_ge`, `lowerCovariance_polarization_bounds`,
  `upperCovariance_polarization_bounds`, `abs_upperCovariance_le_sqrt_mul`,
  `abs_lowerCovariance_le_sqrt_mul`.
* `meanUncertainty_standardized_eq_Icc_zero_one`, `upperCovariance_eq_mul_standardized`,
  `lowerCovariance_eq_mul_standardized`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2402.17462v1`, Section 3):
`\label{prop_property}` lines 360–390 (`upperCovariance_comm` through `lowerCovariance_neg_right`),
`\label{p38}` lines 393–423 (`upperVariance_add_le` through `abs_lowerCovariance_le_sqrt_mul`),
`\label{r37}` lines 425–433 (`meanUncertainty_standardized_eq_Icc_zero_one`,
`upperCovariance_eq_mul_standardized`, `lowerCovariance_eq_mul_standardized`).
-/

@[expose] public section

namespace Papers.arxiv_2402_17462

open MeasureTheory ProbabilityTheory Optimization Set
open scoped ENNReal ProbabilityTheory

section CovarianceEnvelopeAndCalculus
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Symmetry of upper covariance (`\label{prop_property}` (1)). -/
theorem upperCovariance_comm {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    upperCovariance 𝓟 X Y = upperCovariance 𝓟 Y X := by
  rw [upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX hY,
    upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hY hX]
  congr 1; exact Set.image_congr fun Q _ ↦ covariance_comm X Y

/-- Symmetry of lower covariance (`\label{prop_property}` (1)). -/
theorem lowerCovariance_comm {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    lowerCovariance 𝓟 X Y = lowerCovariance 𝓟 Y X := by
  rw [lowerCovariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob hX hY,
    lowerCovariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob hY hX]
  congr 1; exact Set.image_congr fun Q _ ↦ covariance_comm X Y

/-- Translation invariance of upper covariance (`\label{prop_property}` (2)). -/
theorem upperCovariance_add_const {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) (a b : ℝ) :
    upperCovariance 𝓟 (fun ω ↦ X ω + a) (fun ω ↦ Y ω + b) = upperCovariance 𝓟 X Y := by
  have hco_prob : ∀ Q ∈ credalConvexHull 𝓟, IsProbabilityMeasure Q :=
    fun _ hQ ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  rw [upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob
    (hX.add_const h𝓟_prob a) (hY.add_const h𝓟_prob b),
    upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX hY]
  congr 1; refine Set.image_congr fun Q hQ ↦ ?_
  have := hco_prob Q hQ
  rw [covariance_add_const_left (hX.mem_credalConvexHull.integrable hco_prob hQ) a,
    covariance_add_const_right (hY.mem_credalConvexHull.integrable hco_prob hQ) b]

/-- Translation invariance of lower covariance (`\label{prop_property}` (2)). -/
theorem lowerCovariance_add_const {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) (a b : ℝ) :
    lowerCovariance 𝓟 (fun ω ↦ X ω + a) (fun ω ↦ Y ω + b) = lowerCovariance 𝓟 X Y := by
  have hco_prob : ∀ Q ∈ credalConvexHull 𝓟, IsProbabilityMeasure Q :=
    fun _ hQ ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  rw [lowerCovariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob
    (hX.add_const h𝓟_prob a) (hY.add_const h𝓟_prob b),
    lowerCovariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob hX hY]
  congr 1; refine Set.image_congr fun Q hQ ↦ ?_
  have := hco_prob Q hQ
  rw [covariance_add_const_left (hX.mem_credalConvexHull.integrable hco_prob hQ) a,
    covariance_add_const_right (hY.mem_credalConvexHull.integrable hco_prob hQ) b]

/-- Left sub-additivity of upper covariance (`\label{prop_property}` (3)). -/
theorem upperCovariance_add_left {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y Z : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y)
    (hZ : HasFiniteUpperSqMoment 𝓟 Z) :
    upperCovariance 𝓟 (X + Y) Z ≤ upperCovariance 𝓟 X Z + upperCovariance 𝓟 Y Z := by
  have hco_prob : ∀ Q ∈ credalConvexHull 𝓟, IsProbabilityMeasure Q :=
    fun _ hQ ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  rw [upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob (hX.add hY) hZ]
  refine csSup_le ((nonempty_credalConvexHull h𝓟_ne).image _) fun _ ⟨Q, hQ, h⟩ ↦ by
    subst h; dsimp only; have := hco_prob Q hQ
    rw [covariance_add_left (hX.mem_credalConvexHull.1 Q hQ)
      (hY.mem_credalConvexHull.1 Q hQ) (hZ.mem_credalConvexHull.1 Q hQ),
      upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX hZ,
      upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hY hZ]
    exact add_le_add
      (le_csSup (bddAbove_covariance_credalConvexHull h𝓟_prob hX hZ) ⟨Q, hQ, rfl⟩)
      (le_csSup (bddAbove_covariance_credalConvexHull h𝓟_prob hY hZ) ⟨Q, hQ, rfl⟩)

/-- Right sub-additivity of upper covariance (`\label{prop_property}` (3)). -/
theorem upperCovariance_add_right {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y Z : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y)
    (hZ : HasFiniteUpperSqMoment 𝓟 Z) :
    upperCovariance 𝓟 X (Y + Z) ≤ upperCovariance 𝓟 X Y + upperCovariance 𝓟 X Z := by
  rw [upperCovariance_comm h𝓟_ne h𝓟_prob hX (hY.add hZ),
    upperCovariance_comm h𝓟_ne h𝓟_prob hX hY, upperCovariance_comm h𝓟_ne h𝓟_prob hX hZ]
  exact upperCovariance_add_left h𝓟_ne h𝓟_prob hY hZ hX

/-- Left super-additivity of lower covariance (`\label{prop_property}` (4)). -/
theorem lowerCovariance_add_left {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y Z : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y)
    (hZ : HasFiniteUpperSqMoment 𝓟 Z) :
    lowerCovariance 𝓟 X Z + lowerCovariance 𝓟 Y Z ≤ lowerCovariance 𝓟 (X + Y) Z := by
  have hco_prob : ∀ Q ∈ credalConvexHull 𝓟, IsProbabilityMeasure Q :=
    fun _ hQ ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  rw [lowerCovariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob (hX.add hY) hZ]
  refine le_csInf ((nonempty_credalConvexHull h𝓟_ne).image _) fun _ ⟨Q, hQ, h⟩ ↦ by
    subst h; dsimp only; have := hco_prob Q hQ
    rw [covariance_add_left (hX.mem_credalConvexHull.1 Q hQ)
      (hY.mem_credalConvexHull.1 Q hQ) (hZ.mem_credalConvexHull.1 Q hQ),
      lowerCovariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob hX hZ,
      lowerCovariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob hY hZ]
    exact add_le_add
      (csInf_le (bddBelow_covariance_credalConvexHull h𝓟_prob hX hZ) ⟨Q, hQ, rfl⟩)
      (csInf_le (bddBelow_covariance_credalConvexHull h𝓟_prob hY hZ) ⟨Q, hQ, rfl⟩)

/-- Right super-additivity of lower covariance (`\label{prop_property}` (4)). -/
theorem lowerCovariance_add_right {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y Z : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y)
    (hZ : HasFiniteUpperSqMoment 𝓟 Z) :
    lowerCovariance 𝓟 X Y + lowerCovariance 𝓟 X Z ≤ lowerCovariance 𝓟 X (Y + Z) := by
  rw [lowerCovariance_comm h𝓟_ne h𝓟_prob hX (hY.add hZ),
    lowerCovariance_comm h𝓟_ne h𝓟_prob hX hY, lowerCovariance_comm h𝓟_ne h𝓟_prob hX hZ]
  exact lowerCovariance_add_left h𝓟_ne h𝓟_prob hY hZ hX

/-- Joint positive homogeneity of upper covariance when `a * b ≥ 0`
(`\label{prop_property}` (5)). -/
theorem upperCovariance_smul_of_mul_nonneg {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) {a b : ℝ}
    (hab : 0 ≤ a * b) :
    upperCovariance 𝓟 (a • X) (b • Y) = a * b * upperCovariance 𝓟 X Y := by
  rw [upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob (hX.smul a) (hY.smul b),
    upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX hY]
  have himg : (fun Q : Measure Ω ↦ cov[a • X, b • Y; Q]) '' credalConvexHull 𝓟 =
      (fun z : ℝ ↦ (a * b) * z) '' ((fun Q : Measure Ω ↦ cov[X, Y; Q]) '' credalConvexHull 𝓟) := by
    rw [Set.image_image]; refine Set.image_congr fun Q _ ↦ ?_
    rw [covariance_smul_left, covariance_smul_right]; ring
  rw [himg, Monotone.map_csSup_of_continuousAt (f := fun z : ℝ ↦ (a * b) * z)
    (by fun_prop) (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hab)
    ((nonempty_credalConvexHull h𝓟_ne).image _)
    (bddAbove_covariance_credalConvexHull h𝓟_prob hX hY)]

/-- Joint positive homogeneity of lower covariance when `a * b ≥ 0`
(`\label{prop_property}` (5)). -/
theorem lowerCovariance_smul_of_mul_nonneg {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) {a b : ℝ}
    (hab : 0 ≤ a * b) :
    lowerCovariance 𝓟 (a • X) (b • Y) = a * b * lowerCovariance 𝓟 X Y := by
  rw [lowerCovariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob (hX.smul a) (hY.smul b),
    lowerCovariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob hX hY]
  have himg : (fun Q : Measure Ω ↦ cov[a • X, b • Y; Q]) '' credalConvexHull 𝓟 =
      (fun z : ℝ ↦ (a * b) * z) '' ((fun Q : Measure Ω ↦ cov[X, Y; Q]) '' credalConvexHull 𝓟) := by
    rw [Set.image_image]; refine Set.image_congr fun Q _ ↦ ?_
    rw [covariance_smul_left, covariance_smul_right]; ring
  rw [himg, Monotone.map_csInf_of_continuousAt (f := fun z : ℝ ↦ (a * b) * z)
    (by fun_prop) (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hab)
    ((nonempty_credalConvexHull h𝓟_ne).image _)
    (bddBelow_covariance_credalConvexHull h𝓟_prob hX hY)]

/-- Negative coupling of upper and lower covariances when `a * b ≤ 0`
(`\label{prop_property}` (6)). -/
theorem upperCovariance_smul_of_mul_nonpos {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) {a b : ℝ}
    (hab : a * b ≤ 0) :
    upperCovariance 𝓟 (a • X) (b • Y) = a * b * lowerCovariance 𝓟 X Y := by
  rw [upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob (hX.smul a) (hY.smul b),
    lowerCovariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob hX hY]
  have himg : (fun Q : Measure Ω ↦ cov[a • X, b • Y; Q]) '' credalConvexHull 𝓟 =
      (fun z : ℝ ↦ (a * b) * z) '' ((fun Q : Measure Ω ↦ cov[X, Y; Q]) '' credalConvexHull 𝓟) := by
    rw [Set.image_image]; refine Set.image_congr fun Q _ ↦ ?_
    rw [covariance_smul_left, covariance_smul_right]; ring
  rw [himg, Antitone.map_csInf_of_continuousAt (f := fun z : ℝ ↦ (a * b) * z)
    (by fun_prop) (fun _ _ h ↦ mul_le_mul_of_nonpos_left h hab)
    ((nonempty_credalConvexHull h𝓟_ne).image _)
    (bddBelow_covariance_credalConvexHull h𝓟_prob hX hY)]

/-- Conjugate relation `lowerCovariance 𝓟 X Y = -upperCovariance 𝓟 (-X) Y`
(`\label{prop_property}` (6)). -/
theorem lowerCovariance_neg_left {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    lowerCovariance 𝓟 X Y = -upperCovariance 𝓟 (-X) Y := by
  have h := upperCovariance_smul_of_mul_nonpos h𝓟_ne h𝓟_prob hX hY (a := -1) (b := 1) (by norm_num)
  simp only [neg_one_smul, one_smul, neg_mul, one_mul] at h
  linarith

/-- Conjugate relation `lowerCovariance 𝓟 X Y = -upperCovariance 𝓟 X (-Y)`
(`\label{prop_property}` (6)). -/
theorem lowerCovariance_neg_right {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    lowerCovariance 𝓟 X Y = -upperCovariance 𝓟 X (-Y) := by
  have h := upperCovariance_smul_of_mul_nonpos h𝓟_ne h𝓟_prob hX hY (a := 1) (b := -1) (by norm_num)
  simp only [one_smul, neg_one_smul, mul_neg, mul_one] at h
  linarith

end CovarianceEnvelopeAndCalculus

/-! ### 4. Variance-covariance inequalities and standardization -/

section VarianceCovarianceInequalities
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma variance_add_eq_add_two_cov {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Var[X + Y; P] = Var[X; P] + Var[Y; P] + 2 * cov[X, Y; P] := by
  rw [← covariance_self (hX.add hY).aemeasurable, covariance_add_left hX hY (hX.add hY),
    covariance_add_right hX hX hY, covariance_add_right hY hX hY,
    covariance_self hX.aemeasurable, covariance_self hY.aemeasurable, covariance_comm Y X]
  ring

private lemma covariance_eq_variance_half_sub {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[X, Y; P] = Var[fun ω ↦ (X ω + Y ω) / 2; P] - Var[fun ω ↦ (X ω - Y ω) / 2; P] := by
  have hU : (fun ω ↦ (X ω + Y ω) / 2) = fun ω ↦ (1 / 2 : ℝ) * (X + Y) ω := by
    ext; simp [div_eq_inv_mul]
  have hV : (fun ω ↦ (X ω - Y ω) / 2) = fun ω ↦ (1 / 2 : ℝ) * (X + -Y) ω := by
    ext; simp [div_eq_inv_mul, sub_eq_add_neg]
  rw [hU, hV, variance_const_mul, variance_const_mul,
    variance_add_eq_add_two_cov hX hY,
    variance_add_eq_add_two_cov hX hY.neg, variance_neg, covariance_neg_right]
  ring

private lemma abs_covariance_le_sqrt_variance_mul {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    |cov[X, Y; P]| ≤ Real.sqrt (Var[X; P] * Var[Y; P]) := by
  have hquad : ∀ t : ℝ, 0 ≤ Var[X; P] + 2 * t * cov[X, Y; P] + t ^ 2 * Var[Y; P] := by
    intro t
    have h0 : 0 ≤ Var[X + t • Y; P] := variance_nonneg _ P
    rw [variance_add_eq_add_two_cov hX (hY.const_smul t),
      show t • Y = fun ω ↦ t * Y ω from rfl, variance_const_mul,
      show (fun ω ↦ t * Y ω) = t • Y from rfl, covariance_smul_right] at h0
    linarith
  have hsq : cov[X, Y; P] ^ 2 ≤ Var[X; P] * Var[Y; P] := by
    rcases eq_or_lt_of_le (variance_nonneg Y P) with hvY0 | hvYpos
    · have hlin : ∀ t : ℝ, 0 ≤ Var[X; P] + 2 * t * cov[X, Y; P] := fun t ↦ by
        have := hquad t; rw [← hvY0, mul_zero, add_zero] at this; exact this
      have hcov0 : cov[X, Y; P] = 0 := by
        by_contra hne
        have h := hlin (-(Var[X; P] + 1) / (2 * cov[X, Y; P]))
        have h2 : 2 * cov[X, Y; P] ≠ 0 := mul_ne_zero two_ne_zero hne
        have hid : 2 * (-(Var[X; P] + 1) / (2 * cov[X, Y; P])) * cov[X, Y; P] =
            -(Var[X; P] + 1) := by field_simp [h2]
        linarith
      rw [hcov0, ← hvY0]; simp
    · have h := hquad (-cov[X, Y; P] / Var[Y; P])
      have hvYne : Var[Y; P] ≠ 0 := hvYpos.ne'
      have hid : Var[Y; P] * (Var[X; P] + 2 * (-cov[X, Y; P] / Var[Y; P]) * cov[X, Y; P] +
          (-cov[X, Y; P] / Var[Y; P]) ^ 2 * Var[Y; P]) =
          Var[X; P] * Var[Y; P] - cov[X, Y; P] ^ 2 := by field_simp [hvYne]; ring
      have hmul : 0 ≤ Var[X; P] * Var[Y; P] - cov[X, Y; P] ^ 2 :=
        hid ▸ mul_nonneg hvYpos.le h
      linarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- Sub-additivity bound for upper variance (`\label{p38}` (1)):
`\overline{V}(X + Y) \le \overline{V}(X) + \overline{V}(Y) + 2\overline{C}(X, Y)`. -/
theorem upperVariance_add_le {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    upperVariance 𝓟 (X + Y) ≤
      upperVariance 𝓟 X + upperVariance 𝓟 Y + 2 * upperCovariance 𝓟 X Y := by
  have hco_prob : ∀ Q ∈ credalConvexHull 𝓟, IsProbabilityMeasure Q :=
    fun _ hQ ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  obtain ⟨BX, hBX⟩ := hX.mem_credalConvexHull.2
  obtain ⟨BY, hBY⟩ := hY.mem_credalConvexHull.2
  have hbddX : BddAbove ((fun Q : Measure Ω ↦ Var[X; Q]) '' credalConvexHull 𝓟) := by
    refine ⟨BX, ?_⟩; rintro _ ⟨Q, hQ, rfl⟩; have := hco_prob Q hQ
    exact (variance_le_expectation_sq (hX.mem_credalConvexHull.1 Q hQ).aestronglyMeasurable).trans
      (hBX ⟨Q, hQ, rfl⟩)
  have hbddY : BddAbove ((fun Q : Measure Ω ↦ Var[Y; Q]) '' credalConvexHull 𝓟) := by
    refine ⟨BY, ?_⟩; rintro _ ⟨Q, hQ, rfl⟩; have := hco_prob Q hQ
    exact (variance_le_expectation_sq (hY.mem_credalConvexHull.1 Q hQ).aestronglyMeasurable).trans
      (hBY ⟨Q, hQ, rfl⟩)
  rw [upperVariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob (hX.add hY),
    upperVariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX,
    upperVariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hY,
    upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX hY]
  refine csSup_le ((nonempty_credalConvexHull h𝓟_ne).image _) fun _ ⟨Q, hQ, h⟩ ↦ by
    subst h; dsimp only; have := hco_prob Q hQ
    rw [variance_add_eq_add_two_cov
      (hX.mem_credalConvexHull.1 Q hQ) (hY.mem_credalConvexHull.1 Q hQ)]
    linarith [le_csSup hbddX ⟨Q, hQ, rfl⟩, le_csSup hbddY ⟨Q, hQ, rfl⟩,
      le_csSup (bddAbove_covariance_credalConvexHull h𝓟_prob hX hY) ⟨Q, hQ, rfl⟩]

/-- Super-additivity bound for lower variance (`\label{p38}` (2)):
`\underline{V}(X + Y) \ge \underline{V}(X) + \underline{V}(Y) + 2\underline{C}(X, Y)`. -/
theorem lowerVariance_add_ge {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    lowerVariance 𝓟 X + lowerVariance 𝓟 Y + 2 * lowerCovariance 𝓟 X Y ≤
      lowerVariance 𝓟 (X + Y) := by
  have hco_prob : ∀ Q ∈ credalConvexHull 𝓟, IsProbabilityMeasure Q :=
    fun _ hQ ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  have hbddX : BddBelow ((fun Q : Measure Ω ↦ Var[X; Q]) '' credalConvexHull 𝓟) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact variance_nonneg _ _⟩
  have hbddY : BddBelow ((fun Q : Measure Ω ↦ Var[Y; Q]) '' credalConvexHull 𝓟) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact variance_nonneg _ _⟩
  rw [lowerVariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob (hX.add hY),
    lowerVariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob hX,
    lowerVariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob hY,
    lowerCovariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob hX hY]
  refine le_csInf ((nonempty_credalConvexHull h𝓟_ne).image _) fun _ ⟨Q, hQ, h⟩ ↦ by
    subst h; dsimp only; have := hco_prob Q hQ
    rw [variance_add_eq_add_two_cov
      (hX.mem_credalConvexHull.1 Q hQ) (hY.mem_credalConvexHull.1 Q hQ)]
    linarith [csInf_le hbddX ⟨Q, hQ, rfl⟩, csInf_le hbddY ⟨Q, hQ, rfl⟩,
      csInf_le (bddBelow_covariance_credalConvexHull h𝓟_prob hX hY) ⟨Q, hQ, rfl⟩]

/-- Polarization lower bound on lower covariance (`\label{p38}` (3), left). -/
theorem lowerCovariance_polarization_bounds {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    lowerVariance 𝓟 (fun ω ↦ (X ω + Y ω) / 2) - upperVariance 𝓟 (fun ω ↦ (X ω - Y ω) / 2) ≤
      lowerCovariance 𝓟 X Y := by
  have hco_prob : ∀ Q ∈ credalConvexHull 𝓟, IsProbabilityMeasure Q :=
    fun _ hQ ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  have hU : HasFiniteUpperSqMoment 𝓟 (fun ω ↦ (X ω + Y ω) / 2) := by
    simpa [div_eq_inv_mul] using (hX.add hY).const_mul (1 / 2 : ℝ)
  have hV : HasFiniteUpperSqMoment 𝓟 (fun ω ↦ (X ω - Y ω) / 2) := by
    simpa [div_eq_inv_mul] using (hX.sub hY).const_mul (1 / 2 : ℝ)
  obtain ⟨BV, hBV⟩ := hV.mem_credalConvexHull.2
  have hbddU : BddBelow ((fun Q : Measure Ω ↦ Var[fun ω ↦ (X ω + Y ω) / 2; Q]) ''
      credalConvexHull 𝓟) := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact variance_nonneg _ _⟩
  have hbddV : BddAbove ((fun Q : Measure Ω ↦ Var[fun ω ↦ (X ω - Y ω) / 2; Q]) ''
      credalConvexHull 𝓟) := by
    refine ⟨BV, ?_⟩; rintro _ ⟨Q, hQ, rfl⟩; have := hco_prob Q hQ
    exact (variance_le_expectation_sq (hV.mem_credalConvexHull.1 Q hQ).aestronglyMeasurable).trans
      (hBV ⟨Q, hQ, rfl⟩)
  rw [lowerCovariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob hX hY,
    lowerVariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob hU,
    upperVariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hV]
  refine le_csInf ((nonempty_credalConvexHull h𝓟_ne).image _) fun _ ⟨Q, hQ, h⟩ ↦ by
    subst h; dsimp only; have := hco_prob Q hQ
    rw [covariance_eq_variance_half_sub (hX.mem_credalConvexHull.1 Q hQ)
      (hY.mem_credalConvexHull.1 Q hQ)]
    linarith [csInf_le hbddU ⟨Q, hQ, rfl⟩, le_csSup hbddV ⟨Q, hQ, rfl⟩]

/-- Polarization upper bound on upper covariance (`\label{p38}` (3), right). -/
theorem upperCovariance_polarization_bounds {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    upperCovariance 𝓟 X Y ≤
      upperVariance 𝓟 (fun ω ↦ (X ω + Y ω) / 2) - lowerVariance 𝓟 (fun ω ↦ (X ω - Y ω) / 2) := by
  have hco_prob : ∀ Q ∈ credalConvexHull 𝓟, IsProbabilityMeasure Q :=
    fun _ hQ ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  have hU : HasFiniteUpperSqMoment 𝓟 (fun ω ↦ (X ω + Y ω) / 2) := by
    simpa [div_eq_inv_mul] using (hX.add hY).const_mul (1 / 2 : ℝ)
  have hV : HasFiniteUpperSqMoment 𝓟 (fun ω ↦ (X ω - Y ω) / 2) := by
    simpa [div_eq_inv_mul] using (hX.sub hY).const_mul (1 / 2 : ℝ)
  obtain ⟨BU, hBU⟩ := hU.mem_credalConvexHull.2
  have hbddU : BddAbove ((fun Q : Measure Ω ↦ Var[fun ω ↦ (X ω + Y ω) / 2; Q]) ''
      credalConvexHull 𝓟) := by
    refine ⟨BU, ?_⟩; rintro _ ⟨Q, hQ, rfl⟩; have := hco_prob Q hQ
    exact (variance_le_expectation_sq (hU.mem_credalConvexHull.1 Q hQ).aestronglyMeasurable).trans
      (hBU ⟨Q, hQ, rfl⟩)
  have hbddV : BddBelow ((fun Q : Measure Ω ↦ Var[fun ω ↦ (X ω - Y ω) / 2; Q]) ''
      credalConvexHull 𝓟) := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact variance_nonneg _ _⟩
  rw [upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX hY,
    upperVariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hU,
    lowerVariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob hV]
  refine csSup_le ((nonempty_credalConvexHull h𝓟_ne).image _) fun _ ⟨Q, hQ, h⟩ ↦ by
    subst h; dsimp only; have := hco_prob Q hQ
    rw [covariance_eq_variance_half_sub (hX.mem_credalConvexHull.1 Q hQ)
      (hY.mem_credalConvexHull.1 Q hQ)]
    linarith [le_csSup hbddU ⟨Q, hQ, rfl⟩, csInf_le hbddV ⟨Q, hQ, rfl⟩]

/-- Cauchy-Schwarz inequality for upper covariance (`\label{p38}` (4)):
`|\overline{C}(X, Y)| \le \sqrt{\overline{V}(X) \overline{V}(Y)}`. -/
theorem abs_upperCovariance_le_sqrt_mul {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    |upperCovariance 𝓟 X Y| ≤ Real.sqrt (upperVariance 𝓟 X * upperVariance 𝓟 Y) := by
  have hco_prob : ∀ Q ∈ credalConvexHull 𝓟, IsProbabilityMeasure Q :=
    fun _ hQ ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  obtain ⟨BX, hBX⟩ := hX.mem_credalConvexHull.2
  obtain ⟨BY, hBY⟩ := hY.mem_credalConvexHull.2
  have hbddX : BddAbove ((fun Q : Measure Ω ↦ Var[X; Q]) '' credalConvexHull 𝓟) := by
    refine ⟨BX, ?_⟩; rintro _ ⟨Q, hQ, rfl⟩; have := hco_prob Q hQ
    exact (variance_le_expectation_sq (hX.mem_credalConvexHull.1 Q hQ).aestronglyMeasurable).trans
      (hBX ⟨Q, hQ, rfl⟩)
  have hbddY : BddAbove ((fun Q : Measure Ω ↦ Var[Y; Q]) '' credalConvexHull 𝓟) := by
    refine ⟨BY, ?_⟩; rintro _ ⟨Q, hQ, rfl⟩; have := hco_prob Q hQ
    exact (variance_le_expectation_sq (hY.mem_credalConvexHull.1 Q hQ).aestronglyMeasurable).trans
      (hBY ⟨Q, hQ, rfl⟩)
  rw [upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX hY,
    upperVariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX,
    upperVariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hY, abs_le]
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP⟩ := h𝓟_ne; have := h𝓟_prob P hP
    have h1 := (abs_le.mp (abs_covariance_le_sqrt_variance_mul (hX.1 P hP) (hY.1 P hP))).1
    have h2 : Real.sqrt (Var[X; P] * Var[Y; P]) ≤
        Real.sqrt (sSup ((fun Q ↦ Var[X; Q]) '' credalConvexHull 𝓟) *
          sSup ((fun Q ↦ Var[Y; Q]) '' credalConvexHull 𝓟)) :=
      Real.sqrt_le_sqrt (mul_le_mul
        (le_csSup hbddX ⟨P, subset_credalConvexHull 𝓟 hP, rfl⟩)
        (le_csSup hbddY ⟨P, subset_credalConvexHull 𝓟 hP, rfl⟩)
        (variance_nonneg _ _)
        (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact variance_nonneg _ _)))
    have h3 := le_csSup (bddAbove_covariance_credalConvexHull h𝓟_prob hX hY)
      ⟨P, subset_credalConvexHull 𝓟 hP, rfl⟩
    linarith
  · refine csSup_le ((nonempty_credalConvexHull h𝓟_ne).image _) fun _ ⟨Q, hQ, h⟩ ↦ by
      subst h; dsimp only; have := hco_prob Q hQ
      have h1 := (abs_le.mp (abs_covariance_le_sqrt_variance_mul
        (hX.mem_credalConvexHull.1 Q hQ) (hY.mem_credalConvexHull.1 Q hQ))).2
      exact h1.trans (Real.sqrt_le_sqrt (mul_le_mul
        (le_csSup hbddX ⟨Q, hQ, rfl⟩) (le_csSup hbddY ⟨Q, hQ, rfl⟩)
        (variance_nonneg _ _)
        (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact variance_nonneg _ _))))

/-- Cauchy-Schwarz inequality for lower covariance:
`|\underline{C}(X, Y)| \le \sqrt{\overline{V}(X) \overline{V}(Y)}`. -/
theorem abs_lowerCovariance_le_sqrt_mul {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    |lowerCovariance 𝓟 X Y| ≤ Real.sqrt (upperVariance 𝓟 X * upperVariance 𝓟 Y) := by
  have hVX : upperVariance 𝓟 (-X) = upperVariance 𝓟 X := by
    rw [upperVariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX.neg,
      upperVariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX]
    congr 1; exact Set.image_congr fun _ _ ↦ variance_neg
  rw [lowerCovariance_neg_left h𝓟_ne h𝓟_prob hX hY, abs_neg, ← hVX]
  exact abs_upperCovariance_le_sqrt_mul h𝓟_ne h𝓟_prob hX.neg hY

/-- Location-scale standardization maps `meanUncertainty 𝓟 X` onto `[0, 1]`
(`\label{r37}`, Remark 3.9). -/
theorem meanUncertainty_standardized_eq_Icc_zero_one {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hΔ : lowerMean 𝓟 X < upperMean 𝓟 X) :
    meanUncertainty 𝓟 (fun ω ↦ (X ω - lowerMean 𝓟 X) / (upperMean 𝓟 X - lowerMean 𝓟 X)) =
      Set.Icc 0 1 := by
  set Δ : ℝ := upperMean 𝓟 X - lowerMean 𝓟 X
  have hΔpos : 0 < Δ := sub_pos.mpr hΔ
  have hX' : HasFiniteUpperSqMoment 𝓟 (fun ω ↦ (X ω - lowerMean 𝓟 X) / Δ) := by
    simpa [div_eq_inv_mul] using (hX.sub_const h𝓟_prob (lowerMean 𝓟 X)).const_mul Δ⁻¹
  have hup : upperMean 𝓟 (fun ω ↦ (X ω - lowerMean 𝓟 X) / Δ) = 1 := by
    rw [upperMean_apply, show (fun ω ↦ (X ω - lowerMean 𝓟 X) / Δ) =
        Δ⁻¹ • (fun ω ↦ X ω + (-lowerMean 𝓟 X)) by ext; simp [div_eq_inv_mul, sub_eq_add_neg],
      upperExpectation_smul_of_nonneg h𝓟_ne h𝓟_prob (hX.add_const h𝓟_prob _)
        (inv_nonneg.mpr hΔpos.le),
      upperExpectation_add_const h𝓟_ne h𝓟_prob hX _, ← upperMean_apply]
    dsimp only [Δ]; rw [← sub_eq_add_neg]; exact inv_mul_cancel₀ hΔpos.ne'
  have hlow : lowerMean 𝓟 (fun ω ↦ (X ω - lowerMean 𝓟 X) / Δ) = 0 := by
    have hneg : upperExpectation 𝓟 (-X) + lowerMean 𝓟 X = 0 := by
      linarith [lowerMean_eq_neg_upperExpectation_neg h𝓟_ne h𝓟_prob hX]
    rw [lowerMean_eq_neg_upperExpectation_neg h𝓟_ne h𝓟_prob hX',
      show -(fun ω ↦ (X ω - lowerMean 𝓟 X) / Δ) =
        Δ⁻¹ • (fun ω ↦ (-X) ω + lowerMean 𝓟 X) by
          ext; simp [div_eq_inv_mul]; ring,
      upperExpectation_smul_of_nonneg h𝓟_ne h𝓟_prob (hX.neg.add_const h𝓟_prob _)
        (inv_nonneg.mpr hΔpos.le),
      upperExpectation_add_const h𝓟_ne h𝓟_prob hX.neg _, hneg, mul_zero, neg_zero]
  rw [meanUncertainty_def, hlow, hup]

/-- Exact scaling relation for upper covariance under standardization (`\label{r37}` repaired):
`\overline{C}(X, Y) = \Delta_X \Delta_Y \overline{C}(\tilde{X}, \tilde{Y})`. -/
theorem upperCovariance_eq_mul_standardized {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y)
    (hΔX : lowerMean 𝓟 X < upperMean 𝓟 X) (hΔY : lowerMean 𝓟 Y < upperMean 𝓟 Y) :
    upperCovariance 𝓟 X Y = (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) *
      upperCovariance 𝓟 (fun ω ↦ (X ω - lowerMean 𝓟 X) / (upperMean 𝓟 X - lowerMean 𝓟 X))
        (fun ω ↦ (Y ω - lowerMean 𝓟 Y) / (upperMean 𝓟 Y - lowerMean 𝓟 Y)) := by
  set ΔX : ℝ := upperMean 𝓟 X - lowerMean 𝓟 X
  set ΔY : ℝ := upperMean 𝓟 Y - lowerMean 𝓟 Y
  have hΔXpos : 0 < ΔX := sub_pos.mpr hΔX
  have hΔYpos : 0 < ΔY := sub_pos.mpr hΔY
  have hX' : HasFiniteUpperSqMoment 𝓟 (fun ω ↦ (X ω - lowerMean 𝓟 X) / ΔX) := by
    simpa [div_eq_inv_mul] using (hX.sub_const h𝓟_prob (lowerMean 𝓟 X)).const_mul ΔX⁻¹
  have hY' : HasFiniteUpperSqMoment 𝓟 (fun ω ↦ (Y ω - lowerMean 𝓟 Y) / ΔY) := by
    simpa [div_eq_inv_mul] using (hY.sub_const h𝓟_prob (lowerMean 𝓟 Y)).const_mul ΔY⁻¹
  have hscale := upperCovariance_smul_of_mul_nonneg h𝓟_ne h𝓟_prob hX' hY'
    (mul_nonneg hΔXpos.le hΔYpos.le)
  have h1 : ΔX • (fun ω ↦ (X ω - lowerMean 𝓟 X) / ΔX) = fun ω ↦ X ω + (-lowerMean 𝓟 X) := by
    ext ω; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hΔXpos.ne']; ring
  have h2 : ΔY • (fun ω ↦ (Y ω - lowerMean 𝓟 Y) / ΔY) = fun ω ↦ Y ω + (-lowerMean 𝓟 Y) := by
    ext ω; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hΔYpos.ne']; ring
  rw [h1, h2, upperCovariance_add_const h𝓟_ne h𝓟_prob hX hY] at hscale
  exact hscale

/-- Exact scaling relation for lower covariance under standardization (`\label{r37}` repaired):
`\underline{C}(X, Y) = \Delta_X \Delta_Y \underline{C}(\tilde{X}, \tilde{Y})`. -/
theorem lowerCovariance_eq_mul_standardized {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y)
    (hΔX : lowerMean 𝓟 X < upperMean 𝓟 X) (hΔY : lowerMean 𝓟 Y < upperMean 𝓟 Y) :
    lowerCovariance 𝓟 X Y = (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) *
      lowerCovariance 𝓟 (fun ω ↦ (X ω - lowerMean 𝓟 X) / (upperMean 𝓟 X - lowerMean 𝓟 X))
        (fun ω ↦ (Y ω - lowerMean 𝓟 Y) / (upperMean 𝓟 Y - lowerMean 𝓟 Y)) := by
  set ΔX : ℝ := upperMean 𝓟 X - lowerMean 𝓟 X
  set ΔY : ℝ := upperMean 𝓟 Y - lowerMean 𝓟 Y
  have hΔXpos : 0 < ΔX := sub_pos.mpr hΔX
  have hΔYpos : 0 < ΔY := sub_pos.mpr hΔY
  have hX' : HasFiniteUpperSqMoment 𝓟 (fun ω ↦ (X ω - lowerMean 𝓟 X) / ΔX) := by
    simpa [div_eq_inv_mul] using (hX.sub_const h𝓟_prob (lowerMean 𝓟 X)).const_mul ΔX⁻¹
  have hY' : HasFiniteUpperSqMoment 𝓟 (fun ω ↦ (Y ω - lowerMean 𝓟 Y) / ΔY) := by
    simpa [div_eq_inv_mul] using (hY.sub_const h𝓟_prob (lowerMean 𝓟 Y)).const_mul ΔY⁻¹
  have hscale := lowerCovariance_smul_of_mul_nonneg h𝓟_ne h𝓟_prob hX' hY'
    (mul_nonneg hΔXpos.le hΔYpos.le)
  have h1 : ΔX • (fun ω ↦ (X ω - lowerMean 𝓟 X) / ΔX) = fun ω ↦ X ω + (-lowerMean 𝓟 X) := by
    ext ω; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hΔXpos.ne']; ring
  have h2 : ΔY • (fun ω ↦ (Y ω - lowerMean 𝓟 Y) / ΔY) = fun ω ↦ Y ω + (-lowerMean 𝓟 Y) := by
    ext ω; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hΔYpos.ne']; ring
  rw [h1, h2, lowerCovariance_add_const h𝓟_ne h𝓟_prob hX hY] at hscale
  exact hscale

end VarianceCovarianceInequalities

end Papers.arxiv_2402_17462
