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

public import Papers.arxiv_2402_17462.CovarianceProperties
public import PaperLib.Optimization.Minimax.SionMinimax

/-!
# Bilinear Saddle Representations and Classical Polarization Shift Identity

Unbounded and interval-enlarged bilinear saddle representations of upper and lower covariances
(Proposition 3.10 and Remark 3.11), together with the classical polarization variance-difference
identity and `EReal` minimax/maximin representations (`\label{eq_cov_2}`).

## Main declarations

* `upperCovariance_eq_sSup_sInf_ereal`, `lowerCovariance_eq_sInf_sSup_ereal`.
* `sSup_sInf_Icc_upperExpectation_eq_upperCovariance`, `exists_isGreatest_Icc_upperCovariance`,
  `sInf_sSup_Icc_lowerExpectation_eq_lowerCovariance`, `exists_isLeast_Icc_lowerCovariance`.
* `covariance_eq_integral_sub_sq_sub_add`, `isLeast_sSup_range_integral_half_sub`,
  `isGreatest_sInf_range_integral_half_sub`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2402.17462v1`, Section 3):
Proposition 3.10 (`\label{pp310}`, `\label{eq3-1}`, `\label{eq3-2}`) lines 438–473
(`upperCovariance_eq_sSup_sInf_ereal`, `lowerCovariance_eq_sInf_sSup_ereal`),
Remark 3.11 (`\label{r31}`) lines 475–482 (`sSup_sInf_Icc_upperExpectation_eq_upperCovariance`,
`exists_isGreatest_Icc_upperCovariance`, `sInf_sSup_Icc_lowerExpectation_eq_lowerCovariance`,
`exists_isLeast_Icc_lowerCovariance`), and `\label{eq_cov_2}` lines 500–515
(`covariance_eq_integral_sub_sq_sub_add`, `isLeast_sSup_range_integral_half_sub`,
`isGreatest_sInf_range_integral_half_sub`).
-/

@[expose] public section

namespace Papers.arxiv_2402_17462

open MeasureTheory ProbabilityTheory Optimization Set
open scoped ENNReal ProbabilityTheory

/-! ### 1. Proposition 3.10 and Remark 3.11: Unbounded and interval bilinear saddles -/

section BilinearSaddleRepresentations
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma bddAbove_sub_mul_sub {𝓟 : Set (Measure Ω)}
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) (μ₁ μ₂ : ℝ) :
    BddAbove ((fun P : Measure Ω ↦ ∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂P) '' 𝓟) := by
  simpa only [Pi.sub_apply] using
    (hX.sub_const h𝓟_prob μ₁).bddAbove_integral_mul (hY.sub_const h𝓟_prob μ₂)

private lemma bddBelow_sub_mul_sub {𝓟 : Set (Measure Ω)}
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) (μ₁ μ₂ : ℝ) :
    BddBelow ((fun P : Measure Ω ↦ ∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂P) '' 𝓟) := by
  refine bddBelow_image_integral_of_bddAbove_neg ?_
  convert (hX.sub_const h𝓟_prob μ₁).bddAbove_integral_mul
    (hY.neg.add_const h𝓟_prob μ₂) using 4 with P ω
  simp only [Pi.neg_apply]; ring

lemma sInf_neg_image_eq_aux {α : Type*} {s : Set α} {f : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddAbove (f '' s)) : sInf ((fun x ↦ -f x) '' s) = -sSup (f '' s) := by
  obtain ⟨B, hB⟩ := hbdd
  have hlow : BddBelow ((fun y ↦ -f y) '' s) :=
    ⟨-B, by rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (hB ⟨y, hy, rfl⟩)⟩
  refine le_antisymm ?_ (le_csInf (hs.image _) fun _ ⟨x, hx, h⟩ ↦ h ▸ neg_le_neg
    (le_csSup ⟨B, hB⟩ ⟨x, hx, rfl⟩))
  rw [← neg_le_neg_iff, neg_neg]
  exact csSup_le (hs.image _) fun _ ⟨x, hx, h⟩ ↦ h ▸ by linarith [csInf_le hlow ⟨x, hx, rfl⟩]

lemma sSup_neg_image_eq_aux {α : Type*} {s : Set α} {f : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddBelow (f '' s)) : sSup ((fun x ↦ -f x) '' s) = -sInf (f '' s) := by
  obtain ⟨b, hb⟩ := hbdd
  have hup : BddAbove ((fun y ↦ -f y) '' s) :=
    ⟨-b, by rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (hb ⟨y, hy, rfl⟩)⟩
  have h := sInf_neg_image_eq_aux hs hup; rw [show (fun x ↦ -(-f x)) '' s = f '' s by simp] at h
  linarith

lemma integral_binary_comb_aux {Q₁ Q₂ : Measure Ω} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f : Ω → ℝ} (hf₁ : Integrable f Q₁) (hf₂ : Integrable f Q₂) :
    ∫ ω, f ω ∂(ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂) =
      a * ∫ ω, f ω ∂Q₁ + b * ∫ ω, f ω ∂Q₂ := by
  rw [integral_add_measure (hf₁.smul_measure ENNReal.ofReal_ne_top)
    (hf₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

lemma continuous_upperExpectation_of_lip {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (F : ℝ × ℝ → Ω → ℝ) (hbdd : ∀ p, BddAbove ((fun P : Measure Ω ↦ ∫ ω, F p ω ∂P) '' 𝓟))
    (hLip : ∀ p : ℝ × ℝ, ∃ K > 0, ∀ q : ℝ × ℝ, dist q p ≤ 1 → ∀ P ∈ 𝓟,
      |∫ ω, F q ω ∂P - ∫ ω, F p ω ∂P| ≤ K * dist q p) :
    Continuous (fun p : ℝ × ℝ ↦ upperExpectation 𝓟 (F p)) := by
  rw [continuous_iff_continuousAt]; intro p; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨K, hKpos, hK⟩ := hLip p
  refine ⟨min 1 (ε / (2 * K)), lt_min one_pos (div_pos hε (by positivity)), fun {q} hq ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]; simp only [upperExpectation_apply]
  have hq1 : dist q p ≤ 1 := (lt_of_lt_of_le hq (min_le_left _ _)).le
  have hqK : K * dist q p < ε := by
    calc K * dist q p < K * (ε / (2 * K)) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le hq (min_le_right _ _)) hKpos
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  refine ⟨?_, ?_⟩
  · have hle : sSup ((fun P ↦ ∫ ω, F p ω ∂P) '' 𝓟) ≤
        sSup ((fun P ↦ ∫ ω, F q ω ∂P) '' 𝓟) + K * dist q p :=
      csSup_le (h𝓟_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ by
        linarith [le_csSup (hbdd q) ⟨P, hP, rfl⟩, (abs_le.mp (hK q hq1 P hP)).1]
    linarith
  · have hle : sSup ((fun P ↦ ∫ ω, F q ω ∂P) '' 𝓟) ≤
        sSup ((fun P ↦ ∫ ω, F p ω ∂P) '' 𝓟) + K * dist q p :=
      csSup_le (h𝓟_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ by
        linarith [le_csSup (hbdd p) ⟨P, hP, rfl⟩, (abs_le.mp (hK q hq1 P hP)).2]
    linarith

lemma continuous_sInf_compact {K : Set ℝ} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) (hbdd : ∀ y, BddBelow ((fun x ↦ f (x, y)) '' K)) :
    Continuous (fun y : ℝ ↦ sInf ((fun x ↦ f (x, y)) '' K)) := by
  rw [continuous_iff_continuousAt]; intro y₀; rw [Metric.continuousAt_iff]; intro ε hε
  have huc := (hK_comp.prod (isCompact_Icc (a := y₀ - 1) (b := y₀ + 1)))
    |>.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨min 1 (δ / 2), lt_min one_pos (half_pos hδpos), fun {y} hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hy_mem : y ∈ Set.Icc (y₀ - 1) (y₀ + 1) := by
    rw [abs_lt] at hy; constructor <;> linarith [min_le_left (1 : ℝ) (δ / 2)]
  have hy₀_mem : y₀ ∈ Set.Icc (y₀ - 1) (y₀ + 1) := ⟨by linarith, by linarith⟩
  have hpt : ∀ x ∈ K, |f (x, y) - f (x, y₀)| < ε / 2 := by
    intro x hx
    have hdist : dist (x, y) (x, y₀) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
      exact lt_of_lt_of_le hy ((min_le_right _ _).trans (half_lt_self hδpos).le)
    exact hδ (x, y) ⟨hx, hy_mem⟩ (x, y₀) ⟨hx, hy₀_mem⟩ hdist
  rw [abs_lt]; constructor
  · obtain ⟨x', hx', hmin'⟩ := hK_comp.exists_isMinOn hK_ne
      (hf.comp (by fun_prop : Continuous fun x : ℝ ↦ (x, y))).continuousOn
    have hinf' : sInf ((fun x ↦ f (x, y)) '' K) = f (x', y) :=
      IsLeast.csInf_eq ⟨⟨x', hx', rfl⟩, fun _ ⟨x, hx, h⟩ ↦ h ▸ hmin' hx⟩
    have hle := csInf_le (hbdd y₀) ⟨x', hx', rfl⟩; dsimp only at hle
    linarith [(abs_lt.mp (hpt x' hx')).1, half_lt_self hε]
  · obtain ⟨x₀, hx₀, hmin₀⟩ := hK_comp.exists_isMinOn hK_ne
      (hf.comp (by fun_prop : Continuous fun x : ℝ ↦ (x, y₀))).continuousOn
    have hinf₀ : sInf ((fun x ↦ f (x, y₀)) '' K) = f (x₀, y₀) :=
      IsLeast.csInf_eq ⟨⟨x₀, hx₀, rfl⟩, fun _ ⟨x, hx, h⟩ ↦ h ▸ hmin₀ hx⟩
    have hle := csInf_le (hbdd y) ⟨x₀, hx₀, rfl⟩; dsimp only at hle
    linarith [(abs_lt.mp (hpt x₀ hx₀)).2, half_lt_self hε]

private lemma bddBelow_slice_upperExp_sub_mul_sub' {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y)
    {a b : ℝ} (s : Set ℝ) (hs : s ⊆ Set.Icc a b) (μ₂ : ℝ) :
    BddBelow ((fun μ₁ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) '' s) := by
  obtain ⟨P, hP⟩ := h𝓟_ne; have := h𝓟_prob P hP
  refine ⟨cov[X, Y; P] - (max (upperMean 𝓟 X) b - min (lowerMean 𝓟 X) a) *
    |∫ ω, Y ω ∂P - μ₂|, ?_⟩
  rintro _ ⟨μ₁, hμ₁, rfl⟩; dsimp only
  refine le_trans ?_ (le_upperExpectation_of_mem
    (bddAbove_sub_mul_sub h𝓟_prob hX hY μ₁ μ₂) hP)
  rw [integral_sub_mul_sub_eq_covariance_add (hX.1 P hP) (hY.1 P hP)]
  have hXm := integral_mem_meanUncertainty h𝓟_prob hX hP; have hμ := hs hμ₁
  have hb1 : |∫ ω, X ω ∂P - μ₁| ≤ max (upperMean 𝓟 X) b - min (lowerMean 𝓟 X) a := by
    rw [abs_le]; constructor <;>
      linarith [hXm.1, hXm.2, hμ.1, hμ.2, le_max_left (upperMean 𝓟 X) b,
        le_max_right (upperMean 𝓟 X) b, min_le_left (lowerMean 𝓟 X) a,
        min_le_right (lowerMean 𝓟 X) a]
  have hprod : -(∫ ω, X ω ∂P - μ₁) * (∫ ω, Y ω ∂P - μ₂) ≤
      (max (upperMean 𝓟 X) b - min (lowerMean 𝓟 X) a) * |∫ ω, Y ω ∂P - μ₂| :=
    (le_abs_self _).trans (by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right hb1 (abs_nonneg _))
  linarith

private lemma bddAbove_slice_lowerExp_sub_mul_sub' {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y)
    {a b : ℝ} (s : Set ℝ) (hs : s ⊆ Set.Icc a b) (μ₂ : ℝ) :
    BddAbove ((fun μ₁ : ℝ ↦
      lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) '' s) := by
  obtain ⟨P, hP⟩ := h𝓟_ne; have := h𝓟_prob P hP
  refine ⟨cov[X, Y; P] + (max (upperMean 𝓟 X) b - min (lowerMean 𝓟 X) a) *
    |∫ ω, Y ω ∂P - μ₂|, ?_⟩
  rintro _ ⟨μ₁, hμ₁, rfl⟩; dsimp only
  refine (lowerExpectationMeasure_le_of_mem
    (bddBelow_sub_mul_sub h𝓟_prob hX hY μ₁ μ₂) hP).trans ?_
  rw [integral_sub_mul_sub_eq_covariance_add (hX.1 P hP) (hY.1 P hP)]
  have hXm := integral_mem_meanUncertainty h𝓟_prob hX hP; have hμ := hs hμ₁
  have hb1 : |∫ ω, X ω ∂P - μ₁| ≤ max (upperMean 𝓟 X) b - min (lowerMean 𝓟 X) a := by
    rw [abs_le]; constructor <;>
      linarith [hXm.1, hXm.2, hμ.1, hμ.2, le_max_left (upperMean 𝓟 X) b,
        le_max_right (upperMean 𝓟 X) b, min_le_left (lowerMean 𝓟 X) a,
        min_le_right (lowerMean 𝓟 X) a]
  have hprod : (∫ ω, X ω ∂P - μ₁) * (∫ ω, Y ω ∂P - μ₂) ≤
      (max (upperMean 𝓟 X) b - min (lowerMean 𝓟 X) a) * |∫ ω, Y ω ∂P - μ₂| :=
    (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb1 (abs_nonneg _))
  linarith

private lemma bddAbove_outer_upperCovariance {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    BddAbove ((fun μ₂ : ℝ ↦
      sInf ((fun μ₁ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) ''
        meanUncertainty 𝓟 X)) '' meanUncertainty 𝓟 Y) := by
  obtain ⟨Bcov, hBcov⟩ := bddAbove_covariance_credalConvexHull h𝓟_prob hX hY
  have ⟨P₀, hP₀⟩ := h𝓟_ne; have := h𝓟_prob P₀ hP₀
  refine ⟨Bcov + (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y), ?_⟩
  rintro _ ⟨μ₂, hμ₂, rfl⟩; dsimp only
  refine (csInf_le (bddBelow_slice_upperExp_sub_mul_sub' h𝓟_ne h𝓟_prob hX hY
    (meanUncertainty 𝓟 X) Subset.rfl μ₂)
    ⟨∫ ω, X ω ∂P₀, integral_mem_meanUncertainty h𝓟_prob hX hP₀, rfl⟩).trans ?_
  dsimp only; rw [upperExpectation_apply]
  refine csSup_le (h𝓟_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ ?_
  dsimp only; have := h𝓟_prob P hP
  rw [integral_sub_mul_sub_eq_covariance_add (hX.1 P hP) (hY.1 P hP)]
  have hXm0 := integral_mem_meanUncertainty h𝓟_prob hX hP₀
  have hXm := integral_mem_meanUncertainty h𝓟_prob hX hP
  have hYm := integral_mem_meanUncertainty h𝓟_prob hY hP
  have hb1 : |∫ ω, X ω ∂P - ∫ z, X z ∂P₀| ≤ upperMean 𝓟 X - lowerMean 𝓟 X := by
    rw [abs_le]; constructor <;> linarith [hXm0.1, hXm0.2, hXm.1, hXm.2]
  have hb2 : |∫ ω, Y ω ∂P - μ₂| ≤ upperMean 𝓟 Y - lowerMean 𝓟 Y := by
    rw [abs_le]; constructor <;> linarith [hYm.1, hYm.2, hμ₂.1, hμ₂.2]
  have hprod : (∫ ω, X ω ∂P - ∫ z, X z ∂P₀) * (∫ ω, Y ω ∂P - μ₂) ≤
      (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) :=
    (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul hb1 hb2 (abs_nonneg _) (by linarith [hXm.1, hXm.2]))
  linarith [hBcov ⟨P, subset_credalConvexHull 𝓟 hP, rfl⟩]

private lemma bddBelow_outer_lowerCovariance {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    BddBelow ((fun μ₂ : ℝ ↦
      sSup ((fun μ₁ : ℝ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) ''
        meanUncertainty 𝓟 X)) '' meanUncertainty 𝓟 Y) := by
  obtain ⟨Bcov, hBcov⟩ := bddBelow_covariance_credalConvexHull h𝓟_prob hX hY
  have ⟨P₀, hP₀⟩ := h𝓟_ne; have := h𝓟_prob P₀ hP₀
  refine ⟨Bcov - (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y), ?_⟩
  rintro _ ⟨μ₂, hμ₂, rfl⟩; dsimp only
  refine le_trans ?_ (le_csSup (bddAbove_slice_lowerExp_sub_mul_sub' h𝓟_ne h𝓟_prob hX hY
    (meanUncertainty 𝓟 X) Subset.rfl μ₂)
    ⟨∫ ω, X ω ∂P₀, integral_mem_meanUncertainty h𝓟_prob hX hP₀, rfl⟩)
  dsimp only; rw [lowerExpectationMeasure_apply]
  refine le_csInf (h𝓟_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ ?_
  dsimp only; have := h𝓟_prob P hP
  rw [integral_sub_mul_sub_eq_covariance_add (hX.1 P hP) (hY.1 P hP)]
  have hXm0 := integral_mem_meanUncertainty h𝓟_prob hX hP₀
  have hXm := integral_mem_meanUncertainty h𝓟_prob hX hP
  have hYm := integral_mem_meanUncertainty h𝓟_prob hY hP
  have hb1 : |∫ ω, X ω ∂P - ∫ z, X z ∂P₀| ≤ upperMean 𝓟 X - lowerMean 𝓟 X := by
    rw [abs_le]; constructor <;> linarith [hXm0.1, hXm0.2, hXm.1, hXm.2]
  have hb2 : |∫ ω, Y ω ∂P - μ₂| ≤ upperMean 𝓟 Y - lowerMean 𝓟 Y := by
    rw [abs_le]; constructor <;> linarith [hYm.1, hYm.2, hμ₂.1, hμ₂.2]
  have hprod : -(∫ ω, X ω ∂P - ∫ z, X z ∂P₀) * (∫ ω, Y ω ∂P - μ₂) ≤
      (upperMean 𝓟 X - lowerMean 𝓟 X) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) :=
    (le_abs_self _).trans (by
      rw [abs_mul, abs_neg]; exact mul_le_mul hb1 hb2 (abs_nonneg _) (by linarith [hXm.1, hXm.2]))
  linarith [hBcov ⟨P, subset_credalConvexHull 𝓟 hP, rfl⟩]

/-- Unbounded `EReal` maximin saddle representation of upper covariance (`\label{pp310}`,
`\label{eq3-1}`). -/
theorem upperCovariance_eq_sSup_sInf_ereal {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    (upperCovariance 𝓟 X Y : EReal) =
      sSup (Set.range fun μ₂ : ℝ ↦
        sInf (Set.range fun μ₁ : ℝ ↦
          ((upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂)) : ℝ) : EReal))) := by
  have hco_ne := nonempty_credalConvexHull h𝓟_ne
  have hco_prob : ∀ Q ∈ credalConvexHull 𝓟, IsProbabilityMeasure Q :=
    fun _ hQ ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  have hco_X := hX.mem_credalConvexHull; have hco_Y := hY.mem_credalConvexHull
  set R : EReal := sSup (Set.range fun μ₂ : ℝ ↦
    sInf (Set.range fun μ₁ : ℝ ↦
      ((upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂)) : ℝ) : EReal)))
  have hQ_le : ∀ Q ∈ credalConvexHull 𝓟, (cov[X, Y; Q] : EReal) ≤ R := by
    intro Q hQ; have := hco_prob Q hQ
    rw [← sSup_sInf_range_integral_sub_mul_sub (hco_X.1 Q hQ) (hco_Y.1 Q hQ)]
    refine sSup_le ?_; rintro _ ⟨μ₂, rfl⟩; dsimp only
    refine le_sSup_of_le ⟨μ₂, rfl⟩ (le_sInf ?_); rintro _ ⟨μ₁, rfl⟩; dsimp only
    refine sInf_le_of_le ⟨μ₁, rfl⟩ (EReal.coe_le_coe_iff.mpr ?_)
    have hint : ∀ P ∈ 𝓟, Integrable (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂)) P := fun P hP ↦
      (hX.sub_const h𝓟_prob μ₁).integrable_mul (hY.sub_const h𝓟_prob μ₂) hP
    rw [← upperExpectation_credalConvexHull_eq h𝓟_ne hint
      (bddAbove_sub_mul_sub h𝓟_prob hX hY μ₁ μ₂)]
    exact le_upperExpectation_of_mem (bddAbove_sub_mul_sub hco_prob hco_X hco_Y μ₁ μ₂) hQ
  refine le_antisymm ?_ ?_
  · rcases eq_top_or_lt_top R with htop | htop
    · rw [htop]; exact le_top
    · have ⟨P₀, hP₀⟩ := h𝓟_ne
      have hbot : ⊥ < R := (EReal.bot_lt_coe _).trans_le
        (hQ_le P₀ (subset_credalConvexHull 𝓟 hP₀))
      clear_value R; lift R to ℝ using ⟨htop.ne, hbot.ne'⟩
      rw [upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX hY, EReal.coe_le_coe_iff]
      exact csSup_le (hco_ne.image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸
        EReal.coe_le_coe_iff.mp (hQ_le Q hQ)
  · refine sSup_le ?_; rintro _ ⟨μ₂, rfl⟩; dsimp only
    rcases lt_or_ge (upperMean 𝓟 Y) μ₂ with hgt | hle
    · refine sInf_le_of_le ⟨lowerMean 𝓟 X, rfl⟩ (EReal.coe_le_coe_iff.mpr ?_)
      rw [upperExpectation_apply]; refine csSup_le (h𝓟_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ ?_
      dsimp only; have := h𝓟_prob P hP
      rw [integral_sub_mul_sub_eq_covariance_add (hX.1 P hP) (hY.1 P hP)]
      have hXm := integral_mem_meanUncertainty h𝓟_prob hX hP
      have hYm := integral_mem_meanUncertainty h𝓟_prob hY hP
      have hnp : (∫ ω, X ω ∂P - lowerMean 𝓟 X) * (∫ ω, Y ω ∂P - μ₂) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [hXm.1]) (by linarith [hYm.2])
      rw [upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX hY]
      linarith [le_csSup (bddAbove_covariance_credalConvexHull h𝓟_prob hX hY)
        ⟨P, subset_credalConvexHull 𝓟 hP, rfl⟩]
    · rcases lt_or_ge μ₂ (lowerMean 𝓟 Y) with hlt | hge
      · refine sInf_le_of_le ⟨upperMean 𝓟 X, rfl⟩ (EReal.coe_le_coe_iff.mpr ?_)
        rw [upperExpectation_apply]; refine csSup_le (h𝓟_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ ?_
        dsimp only; have := h𝓟_prob P hP
        rw [integral_sub_mul_sub_eq_covariance_add (hX.1 P hP) (hY.1 P hP)]
        have hXm := integral_mem_meanUncertainty h𝓟_prob hX hP
        have hYm := integral_mem_meanUncertainty h𝓟_prob hY hP
        have hnp : (∫ ω, X ω ∂P - upperMean 𝓟 X) * (∫ ω, Y ω ∂P - μ₂) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith [hXm.2]) (by linarith [hYm.1])
        rw [upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX hY]
        linarith [le_csSup (bddAbove_covariance_credalConvexHull h𝓟_prob hX hY)
          ⟨P, subset_credalConvexHull 𝓟 hP, rfl⟩]
      · set L : EReal := sInf (Set.range fun μ₁ : ℝ ↦
          ((upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂)) : ℝ) : EReal))
        have hL_eq : L = sInf (Set.range fun μ₁ : ℝ ↦
            ((upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂)) : ℝ) : EReal)) := rfl
        rcases eq_bot_or_bot_lt L with hbot | hbot
        · rw [hbot]; exact bot_le
        · have htop : L < ⊤ := (sInf_le (s := Set.range fun μ₁ : ℝ ↦
              ((upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂)) : ℝ) : EReal))
            ⟨(0 : ℝ), rfl⟩).trans_lt (EReal.coe_lt_top _)
          clear_value L; lift L to ℝ using ⟨htop.ne, hbot.ne'⟩
          rw [EReal.coe_le_coe_iff, upperCovariance_apply]
          refine (le_csInf ((nonempty_meanUncertainty h𝓟_ne h𝓟_prob hX).image _)
            fun _ ⟨μ₁, _, h⟩ ↦ h ▸ EReal.coe_le_coe_iff.mp
              (hL_eq ▸ sInf_le (s := Set.range fun μ : ℝ ↦
                ((upperExpectation 𝓟 (fun ω ↦ (X ω - μ) * (Y ω - μ₂)) : ℝ) : EReal))
                ⟨μ₁, rfl⟩)).trans ?_
          exact le_csSup (bddAbove_outer_upperCovariance h𝓟_ne h𝓟_prob hX hY)
            ⟨μ₂, ⟨hge, hle⟩, rfl⟩

/-- Unbounded `EReal` minimax saddle representation of lower covariance (`\label{pp310}`,
`\label{eq3-2}`). -/
theorem lowerCovariance_eq_sInf_sSup_ereal {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    (lowerCovariance 𝓟 X Y : EReal) =
      sInf (Set.range fun μ₂ : ℝ ↦
        sSup (Set.range fun μ₁ : ℝ ↦
          ((lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂)) : ℝ) : EReal))) := by
  have hco_ne := nonempty_credalConvexHull h𝓟_ne
  have hco_prob : ∀ Q ∈ credalConvexHull 𝓟, IsProbabilityMeasure Q :=
    fun _ hQ ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  have hco_X := hX.mem_credalConvexHull; have hco_Y := hY.mem_credalConvexHull
  set L : EReal := sInf (Set.range fun μ₂ : ℝ ↦
    sSup (Set.range fun μ₁ : ℝ ↦
      ((lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂)) : ℝ) : EReal)))
  have hQ_ge : ∀ Q ∈ credalConvexHull 𝓟, L ≤ (cov[X, Y; Q] : EReal) := by
    intro Q hQ; have := hco_prob Q hQ
    rw [← sInf_sSup_range_integral_sub_mul_sub (hco_X.1 Q hQ) (hco_Y.1 Q hQ)]
    refine le_sInf ?_; rintro _ ⟨μ₁, rfl⟩; dsimp only
    refine sInf_le_of_le ⟨∫ ω, Y ω ∂Q, rfl⟩ (sSup_le ?_); rintro _ ⟨μ₁', rfl⟩; dsimp only
    refine le_sSup_of_le ⟨∫ ω, Y ω ∂Q, rfl⟩ (EReal.coe_le_coe_iff.mpr ?_)
    have hint : ∀ P ∈ 𝓟, Integrable (fun ω ↦ (X ω - μ₁') * (Y ω - ∫ z, Y z ∂Q)) P := fun P hP ↦
      (hX.sub_const h𝓟_prob μ₁').integrable_mul (hY.sub_const h𝓟_prob (∫ z, Y z ∂Q)) hP
    rw [← lowerExpectationMeasure_credalConvexHull_eq h𝓟_ne hint
      (bddBelow_sub_mul_sub h𝓟_prob hX hY μ₁' (∫ z, Y z ∂Q))]
    refine (lowerExpectationMeasure_le_of_mem
      (bddBelow_sub_mul_sub hco_prob hco_X hco_Y μ₁' (∫ z, Y z ∂Q)) hQ).trans_eq ?_
    rw [integral_sub_mul_sub_eq_covariance_add (hco_X.1 Q hQ) (hco_Y.1 Q hQ),
      integral_sub_mul_sub_eq_covariance_add (hco_X.1 Q hQ) (hco_Y.1 Q hQ)]
    ring
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_; rintro _ ⟨μ₂, rfl⟩; dsimp only
    rcases lt_or_ge (upperMean 𝓟 Y) μ₂ with hgt | hle
    · refine le_sSup_of_le ⟨upperMean 𝓟 X, rfl⟩ (EReal.coe_le_coe_iff.mpr ?_)
      rw [lowerExpectationMeasure_apply]
      refine le_csInf (h𝓟_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ ?_
      dsimp only; have := h𝓟_prob P hP
      rw [integral_sub_mul_sub_eq_covariance_add (hX.1 P hP) (hY.1 P hP)]
      have hXm := integral_mem_meanUncertainty h𝓟_prob hX hP
      have hYm := integral_mem_meanUncertainty h𝓟_prob hY hP
      have hnn : 0 ≤ (∫ ω, X ω ∂P - upperMean 𝓟 X) * (∫ ω, Y ω ∂P - μ₂) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith [hXm.2]) (by linarith [hYm.2])
      rw [lowerCovariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob hX hY]
      linarith [csInf_le (bddBelow_covariance_credalConvexHull h𝓟_prob hX hY)
        ⟨P, subset_credalConvexHull 𝓟 hP, rfl⟩]
    · rcases lt_or_ge μ₂ (lowerMean 𝓟 Y) with hlt | hge
      · refine le_sSup_of_le ⟨lowerMean 𝓟 X, rfl⟩ (EReal.coe_le_coe_iff.mpr ?_)
        rw [lowerExpectationMeasure_apply]
        refine le_csInf (h𝓟_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ ?_
        dsimp only; have := h𝓟_prob P hP
        rw [integral_sub_mul_sub_eq_covariance_add (hX.1 P hP) (hY.1 P hP)]
        have hXm := integral_mem_meanUncertainty h𝓟_prob hX hP
        have hYm := integral_mem_meanUncertainty h𝓟_prob hY hP
        have hnn : 0 ≤ (∫ ω, X ω ∂P - lowerMean 𝓟 X) * (∫ ω, Y ω ∂P - μ₂) :=
          mul_nonneg (by linarith [hXm.1]) (by linarith [hYm.1])
        rw [lowerCovariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob hX hY]
        linarith [csInf_le (bddBelow_covariance_credalConvexHull h𝓟_prob hX hY)
          ⟨P, subset_credalConvexHull 𝓟 hP, rfl⟩]
      · set U : EReal := sSup (Set.range fun μ₁ : ℝ ↦
          ((lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂)) : ℝ) : EReal))
        have hU_eq : U = sSup (Set.range fun μ₁ : ℝ ↦
            ((lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂)) : ℝ) : EReal)) := rfl
        rcases eq_top_or_lt_top U with htop | htop
        · rw [htop]; exact le_top
        · have hbot : ⊥ < U := (EReal.bot_lt_coe _).trans_le
            (le_sSup (s := Set.range fun μ₁ : ℝ ↦
              ((lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂)) : ℝ) : EReal))
              ⟨(0 : ℝ), rfl⟩)
          clear_value U; lift U to ℝ using ⟨htop.ne, hbot.ne'⟩
          rw [EReal.coe_le_coe_iff, lowerCovariance_apply]
          refine (csInf_le (bddBelow_outer_lowerCovariance h𝓟_ne h𝓟_prob hX hY)
            ⟨μ₂, ⟨hge, hle⟩, rfl⟩).trans ?_
          exact csSup_le ((nonempty_meanUncertainty h𝓟_ne h𝓟_prob hX).image _)
            fun _ ⟨μ₁, _, h⟩ ↦ h ▸ EReal.coe_le_coe_iff.mp (hU_eq ▸ le_sSup ⟨μ₁, rfl⟩)
  · rcases eq_bot_or_bot_lt L with hbot | hbot
    · rw [hbot]; exact bot_le
    · have ⟨P₀, hP₀⟩ := h𝓟_ne
      have htop : L < ⊤ := (hQ_ge P₀ (subset_credalConvexHull 𝓟 hP₀)).trans_lt
        (EReal.coe_lt_top _)
      clear_value L; lift L to ℝ using ⟨htop.ne, hbot.ne'⟩
      rw [lowerCovariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob hX hY, EReal.coe_le_coe_iff]
      exact le_csInf (hco_ne.image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸
        EReal.coe_le_coe_iff.mp (hQ_ge Q hQ)

private lemma continuous_upperExp_bilinear {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    Continuous (fun p : ℝ × ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - p.1) * (Y ω - p.2))) := by
  obtain ⟨BX, hBX⟩ := hX.bddAbove_integral h𝓟_prob
  obtain ⟨BX', hBX'⟩ := hX.bddAbove_integral_neg h𝓟_prob
  obtain ⟨BY, hBY⟩ := hY.bddAbove_integral h𝓟_prob
  obtain ⟨BY', hBY'⟩ := hY.bddAbove_integral_neg h𝓟_prob
  let MX : ℝ := max (|BX| + 1) (|BX'| + 1)
  let MY : ℝ := max (|BY| + 1) (|BY'| + 1)
  have hmb : ∀ P ∈ 𝓟, |∫ ω, X ω ∂P| ≤ MX ∧ |∫ ω, Y ω ∂P| ≤ MY := by
    intro P hP; have := h𝓟_prob P hP
    have hx1 : ∫ ω, X ω ∂P ≤ BX := hBX ⟨P, hP, rfl⟩
    have hx2 : -∫ ω, X ω ∂P ≤ BX' := by
      have := hBX' ⟨P, hP, rfl⟩; dsimp only at this; rwa [integral_neg] at this
    have hy1 : ∫ ω, Y ω ∂P ≤ BY := hBY ⟨P, hP, rfl⟩
    have hy2 : -∫ ω, Y ω ∂P ≤ BY' := by
      have := hBY' ⟨P, hP, rfl⟩; dsimp only at this; rwa [integral_neg] at this
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    · have h2 : |BX'| + 1 ≤ MX := le_max_right _ _
      calc -MX ≤ -(|BX'| + 1) := neg_le_neg h2
        _ ≤ -(BX' + 1) := by linarith [le_abs_self BX']
        _ ≤ ∫ ω, X ω ∂P := by linarith
    · have h1 := le_abs_self BX; have h2 : |BX| + 1 ≤ MX := le_max_left _ _
      dsimp only [MX] at h2 ⊢; linarith
    · have h2 : |BY'| + 1 ≤ MY := le_max_right _ _
      calc -MY ≤ -(|BY'| + 1) := neg_le_neg h2
        _ ≤ -(BY' + 1) := by linarith [le_abs_self BY']
        _ ≤ ∫ ω, Y ω ∂P := by linarith
    · have h1 := le_abs_self BY; have h2 : |BY| + 1 ≤ MY := le_max_left _ _
      dsimp only [MY] at h2 ⊢; linarith
  refine continuous_upperExpectation_of_lip h𝓟_ne _
    (fun p ↦ bddAbove_sub_mul_sub h𝓟_prob hX hY p.1 p.2) fun p ↦
    ⟨MY + |p.2| + MX + |p.1| + 1, by positivity, fun q _ P hP ↦ ?_⟩
  have := h𝓟_prob P hP; obtain ⟨hmX, hmY⟩ := hmb P hP
  have hq1 : |q.1 - p.1| ≤ dist q p := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  have hq2 : |q.2 - p.2| ≤ dist q p := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
  rw [integral_sub_mul_sub_eq_covariance_add (hX.1 P hP) (hY.1 P hP),
    integral_sub_mul_sub_eq_covariance_add (hX.1 P hP) (hY.1 P hP),
    show cov[X, Y; P] + (∫ ω, X ω ∂P - q.1) * (∫ ω, Y ω ∂P - q.2) -
      (cov[X, Y; P] + (∫ ω, X ω ∂P - p.1) * (∫ ω, Y ω ∂P - p.2)) =
      (p.1 - q.1) * (∫ ω, Y ω ∂P - p.2) + (∫ ω, X ω ∂P - q.1) * (p.2 - q.2) by ring]
  have h1 : |(p.1 - q.1) * (∫ ω, Y ω ∂P - p.2)| ≤ (MY + |p.2|) * dist q p := by
    rw [abs_mul, abs_sub_comm, mul_comm (MY + |p.2|)]
    exact mul_le_mul hq1 ((abs_sub _ _).trans (add_le_add hmY le_rfl))
      (abs_nonneg _) (by positivity)
  have h2 : |(∫ ω, X ω ∂P - q.1) * (p.2 - q.2)| ≤ (MX + |p.1| + 1) * dist q p := by
    rw [abs_mul, abs_sub_comm p.2 q.2]
    have hq1_abs : |q.1| ≤ |p.1| + 1 := by
      have := abs_sub_abs_le_abs_sub q.1 p.1; linarith
    exact mul_le_mul ((abs_sub _ _).trans (by linarith)) hq2
      (abs_nonneg _) (by positivity)
  calc |(p.1 - q.1) * (∫ ω, Y ω ∂P - p.2) + (∫ ω, X ω ∂P - q.1) * (p.2 - q.2)|
      ≤ |(p.1 - q.1) * (∫ ω, Y ω ∂P - p.2)| + |(∫ ω, X ω ∂P - q.1) * (p.2 - q.2)| :=
        abs_add_le _ _
    _ ≤ (MY + |p.2|) * dist q p + (MX + |p.1| + 1) * dist q p := add_le_add h1 h2
    _ = (MY + |p.2| + MX + |p.1| + 1) * dist q p := by ring

private lemma sInf_Icc_upperExp_sub_mul_sub_le {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y)
    {aX bX : ℝ} (hsubX : meanUncertainty 𝓟 X ⊆ Set.Icc aX bX) (μ₂ : ℝ) :
    sInf ((fun μ₁ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) ''
      Set.Icc aX bX) ≤ upperCovariance 𝓟 X Y := by
  have hco_ne := nonempty_credalConvexHull h𝓟_ne
  have hco_prob : ∀ Q ∈ credalConvexHull 𝓟, IsProbabilityMeasure Q :=
    fun _ hQ ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  have hco_X := hX.mem_credalConvexHull; have hco_Y := hY.mem_credalConvexHull
  have hIcc_ne : (Set.Icc aX bX).Nonempty := (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hX).mono hsubX
  let S : Set (ℝ × ℝ × ℝ) :=
    (fun Q : Measure Ω ↦ (∫ ω, X ω ∂Q, ∫ ω, Y ω ∂Q, ∫ ω, X ω * Y ω ∂Q)) '' credalConvexHull 𝓟
  let L : (ℝ × ℝ × ℝ) → ℝ → ℝ := fun p μ₁ ↦ -(p.2.2 - μ₂ * p.1 - μ₁ * p.2.1 + μ₁ * μ₂)
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨Q₁, hQ₁, rfl⟩ _ ⟨Q₂, hQ₂, rfl⟩ a b ha hb hab
    refine ⟨ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂,
      convexComb_mem_credalConvexHull hQ₁ hQ₂ ha hb hab, ?_⟩
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    · exact integral_binary_comb_aux ha hb (hco_X.integrable hco_prob hQ₁)
        (hco_X.integrable hco_prob hQ₂)
    · exact integral_binary_comb_aux ha hb (hco_Y.integrable hco_prob hQ₁)
        (hco_Y.integrable hco_prob hQ₂)
    · exact integral_binary_comb_aux ha hb (hco_X.integrable_mul hco_Y hQ₁)
        (hco_X.integrable_mul hco_Y hQ₂)
  have hL_eval : ∀ {Q : Measure Ω}, Q ∈ credalConvexHull 𝓟 → ∀ μ₁ : ℝ,
      L (∫ ω, X ω ∂Q, ∫ ω, Y ω ∂Q, ∫ ω, X ω * Y ω ∂Q) μ₁ =
        -∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂Q := by
    intro Q hQ μ₁; have := hco_prob Q hQ
    rw [integral_sub_mul_sub_eq_covariance_add (hco_X.1 Q hQ) (hco_Y.1 Q hQ) μ₁ μ₂,
      covariance_eq_sub (hco_X.1 Q hQ) (hco_Y.1 Q hQ)]
    dsimp only [L]; simp only [Pi.mul_apply]; ring
  have hbdd_below : ∀ μ₁ ∈ Set.Icc aX bX, BddBelow ((fun p ↦ L p μ₁) '' S) := fun μ₁ _ ↦ by
    obtain ⟨B, hB⟩ := bddAbove_sub_mul_sub hco_prob hco_X hco_Y μ₁ μ₂
    refine ⟨-B, ?_⟩; rintro _ ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩; dsimp only
    rw [hL_eval hQ μ₁]; exact neg_le_neg (hB ⟨Q, hQ, rfl⟩)
  have hconv : ∀ μ₁ ∈ Set.Icc aX bX, ConvexOn ℝ S (fun p : ℝ × ℝ × ℝ ↦ L p μ₁) := fun μ₁ _ ↦
    ⟨hS_conv, fun p₁ _ p₂ _ a b _ _ hab ↦ by
      dsimp only [L]; simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul]; rw [show b = 1 - a by linarith]; exact le_of_eq (by ring)⟩
  have hconc : ∀ p ∈ S, ConcaveOn ℝ (Set.Icc aX bX) (fun μ₁ : ℝ ↦ L p μ₁) := fun p _ ↦
    ⟨convex_Icc aX bX, fun μ₁ _ μ₁' _ a b _ _ hab ↦ by
      dsimp only [L]; simp only [smul_eq_mul]; rw [show b = 1 - a by linarith]
      exact le_of_eq (by ring)⟩
  have hSion := Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn (hco_ne.image _)
    hIcc_ne isCompact_Icc hbdd_below
    (fun μ₁ _ ↦ (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦ L p μ₁).continuousOn) hconv
    (fun p _ ↦ (by fun_prop : Continuous fun μ₁ : ℝ ↦ L p μ₁).continuousOn) hconc
  have hbdd_Q : ∀ Q ∈ credalConvexHull 𝓟,
      BddBelow ((fun μ₁ : ℝ ↦ ∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂Q) '' Set.Icc aX bX) := by
    intro Q hQ; have := hco_prob Q hQ
    refine ⟨cov[X, Y; Q] - (bX - aX) * |∫ ω, Y ω ∂Q - μ₂|, ?_⟩
    rintro _ ⟨μ₁, hμ₁, rfl⟩; dsimp only
    rw [integral_sub_mul_sub_eq_covariance_add (hco_X.1 Q hQ) (hco_Y.1 Q hQ)]
    have hQm := hsubX (integral_mem_meanUncertainty_of_mem_credalConvexHull h𝓟_ne h𝓟_prob hX hQ)
    have hb1 : |∫ ω, X ω ∂Q - μ₁| ≤ bX - aX := by
      rw [abs_le]; constructor <;> linarith [hQm.1, hQm.2, hμ₁.1, hμ₁.2]
    have hprod : -(∫ ω, X ω ∂Q - μ₁) * (∫ ω, Y ω ∂Q - μ₂) ≤ (bX - aX) * |∫ ω, Y ω ∂Q - μ₂| :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right hb1 (abs_nonneg _))
    linarith
  obtain ⟨Bcov, hBcov⟩ := bddAbove_covariance_credalConvexHull h𝓟_prob hX hY
  have hbdd_Q_sup : BddAbove ((fun Q : Measure Ω ↦
      sInf ((fun μ₁ : ℝ ↦ ∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂Q) '' Set.Icc aX bX)) ''
      credalConvexHull 𝓟) := by
    refine ⟨Bcov, ?_⟩; rintro _ ⟨Q, hQ, rfl⟩; dsimp only; have := hco_prob Q hQ
    have hmemX := hsubX (integral_mem_meanUncertainty_of_mem_credalConvexHull h𝓟_ne h𝓟_prob hX hQ)
    refine (csInf_le (hbdd_Q Q hQ) ⟨∫ ω, X ω ∂Q, hmemX, rfl⟩).trans ?_
    dsimp only; rw [integral_sub_mul_sub_eq_covariance_add (hco_X.1 Q hQ) (hco_Y.1 Q hQ)]
    simp only [sub_self, zero_mul, add_zero]; exact hBcov ⟨Q, hQ, rfl⟩
  have hmaximin : GameTheory.maximinValue S (Set.Icc aX bX) L =
      -sInf ((fun μ₁ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) ''
        Set.Icc aX bX) := by
    rw [GameTheory.maximinValue_def]
    have himg : (fun μ₁ ↦ sInf ((fun p ↦ L p μ₁) '' S)) '' Set.Icc aX bX =
        (fun μ₁ ↦ -upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) '' Set.Icc aX bX := by
      refine Set.image_congr fun μ₁ _ ↦ ?_
      have himg_S : (fun p ↦ L p μ₁) '' S =
          (fun Q : Measure Ω ↦ -∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂Q) '' credalConvexHull 𝓟 := by
        simp only [S, Set.image_image]; exact Set.image_congr fun _ hQ ↦ hL_eval hQ μ₁
      rw [himg_S, sInf_neg_image_eq_aux hco_ne (bddAbove_sub_mul_sub hco_prob hco_X hco_Y μ₁ μ₂),
        ← upperExpectation_apply, upperExpectation_credalConvexHull_eq h𝓟_ne
        (fun P hP ↦ (hX.sub_const h𝓟_prob μ₁).integrable_mul (hY.sub_const h𝓟_prob μ₂) hP)
        (bddAbove_sub_mul_sub h𝓟_prob hX hY μ₁ μ₂)]
    rw [himg, sSup_neg_image_eq_aux hIcc_ne
      (bddBelow_slice_upperExp_sub_mul_sub' h𝓟_ne h𝓟_prob hX hY (Set.Icc aX bX) Subset.rfl μ₂)]
  have hminimax : GameTheory.minimaxValue S (Set.Icc aX bX) L =
      -sSup ((fun Q : Measure Ω ↦
        sInf ((fun μ₁ : ℝ ↦ ∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂Q) '' Set.Icc aX bX)) ''
        credalConvexHull 𝓟) := by
    rw [GameTheory.minimaxValue_def]
    have himg : (fun p ↦ sSup ((fun μ₁ ↦ L p μ₁) '' Set.Icc aX bX)) '' S =
        (fun Q : Measure Ω ↦
          -sInf ((fun μ₁ : ℝ ↦ ∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂Q) '' Set.Icc aX bX)) ''
            credalConvexHull 𝓟 := by
      simp only [S, Set.image_image]; refine Set.image_congr fun Q hQ ↦ ?_
      have h_eq : (fun μ₁ ↦ L (∫ ω, X ω ∂Q, ∫ ω, Y ω ∂Q, ∫ ω, X ω * Y ω ∂Q) μ₁) ''
          Set.Icc aX bX = (fun μ₁ : ℝ ↦ -∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂Q) '' Set.Icc aX bX :=
        Set.image_congr fun μ₁ _ ↦ hL_eval hQ μ₁
      rw [h_eq, sSup_neg_image_eq_aux hIcc_ne (hbdd_Q Q hQ)]
    rw [himg, sInf_neg_image_eq_aux hco_ne hbdd_Q_sup]
  have hslice_eq : sInf ((fun μ₁ : ℝ ↦
      upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) '' Set.Icc aX bX) =
      sSup ((fun Q : Measure Ω ↦
        sInf ((fun μ₁ : ℝ ↦ ∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂Q) '' Set.Icc aX bX)) ''
        credalConvexHull 𝓟) :=
    neg_inj.mp (hmaximin.symm.trans (hSion.trans hminimax))
  rw [hslice_eq, upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX hY]
  refine csSup_le (hco_ne.image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸ ?_
  dsimp only; have := hco_prob Q hQ
  refine (csInf_le (hbdd_Q Q hQ) ⟨∫ ω, X ω ∂Q,
    hsubX (integral_mem_meanUncertainty_of_mem_credalConvexHull h𝓟_ne h𝓟_prob hX hQ), rfl⟩).trans ?_
  dsimp only; rw [integral_sub_mul_sub_eq_covariance_add (hco_X.1 Q hQ) (hco_Y.1 Q hQ)]
  simp only [sub_self, zero_mul, add_zero]
  exact le_csSup (bddAbove_covariance_credalConvexHull h𝓟_prob hX hY) ⟨Q, hQ, rfl⟩

/-- Interval-enlarged maximin attainment for upper covariance (`\label{r31}`, Remark 3.11). -/
theorem exists_isGreatest_Icc_upperCovariance {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y)
    {aX bX aY bY : ℝ} (hsubX : meanUncertainty 𝓟 X ⊆ Set.Icc aX bX)
    (hsubY : meanUncertainty 𝓟 Y ⊆ Set.Icc aY bY) :
    ∃ μ₂Star ∈ Set.Icc aY bY, ∃ μ₁Star ∈ Set.Icc aX bX,
      IsGreatest ((fun μ₂ : ℝ ↦
        sInf ((fun μ₁ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) ''
          Set.Icc aX bX)) '' Set.Icc aY bY) (upperCovariance 𝓟 X Y) ∧
      IsLeast ((fun μ₁ : ℝ ↦
        upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂Star))) '' Set.Icc aX bX)
        (upperCovariance 𝓟 X Y) ∧
      upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁Star) * (Y ω - μ₂Star)) = upperCovariance 𝓟 X Y := by
  have hco_ne := nonempty_credalConvexHull h𝓟_ne
  have hco_prob : ∀ Q ∈ credalConvexHull 𝓟, IsProbabilityMeasure Q :=
    fun _ hQ ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  have hco_X := hX.mem_credalConvexHull; have hco_Y := hY.mem_credalConvexHull
  have hIccX_ne : (Set.Icc aX bX).Nonempty := (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hX).mono hsubX
  have hIccY_ne : (Set.Icc aY bY).Nonempty := (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hY).mono hsubY
  have hcont := continuous_upperExp_bilinear h𝓟_ne h𝓟_prob hX hY
  have hslice_cont : Continuous (fun μ₂ : ℝ ↦
      sInf ((fun μ₁ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) ''
        Set.Icc aX bX)) :=
    continuous_sInf_compact hIccX_ne (isCompact_Icc (a := aX) (b := bX)) hcont
      (bddBelow_slice_upperExp_sub_mul_sub' h𝓟_ne h𝓟_prob hX hY (Set.Icc aX bX) Subset.rfl)
  obtain ⟨μ₂Star, hμ₂Star, hmax⟩ :=
    (isCompact_Icc (a := aY) (b := bY)).exists_isMaxOn hIccY_ne hslice_cont.continuousOn
  obtain ⟨μ₁Star, hμ₁Star, hmin⟩ := (isCompact_Icc (a := aX) (b := bX)).exists_isMinOn hIccX_ne
    (hcont.comp (by fun_prop : Continuous fun μ₁ : ℝ ↦ (μ₁, μ₂Star))).continuousOn
  have hval : sInf ((fun μ₁ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂Star))) ''
      Set.Icc aX bX) = upperCovariance 𝓟 X Y := by
    refine le_antisymm (sInf_Icc_upperExp_sub_mul_sub_le h𝓟_ne h𝓟_prob hX hY hsubX μ₂Star) ?_
    rw [upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX hY]
    refine csSup_le (hco_ne.image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸ ?_
    dsimp only; have := hco_prob Q hQ
    have hQmY := hsubY (integral_mem_meanUncertainty_of_mem_credalConvexHull h𝓟_ne h𝓟_prob hY hQ)
    refine le_trans ?_ (hmax hQmY)
    refine le_csInf (hIccX_ne.image _) fun _ ⟨μ₁, _, h'⟩ ↦ h' ▸ ?_
    dsimp only
    have hint : ∀ P ∈ 𝓟, Integrable (fun ω ↦ (X ω - μ₁) * (Y ω - ∫ z, Y z ∂Q)) P := fun P hP ↦
      (hX.sub_const h𝓟_prob μ₁).integrable_mul (hY.sub_const h𝓟_prob (∫ z, Y z ∂Q)) hP
    have hle := le_upperExpectation_of_mem
      (bddAbove_sub_mul_sub hco_prob hco_X hco_Y μ₁ (∫ z, Y z ∂Q)) hQ
    rw [upperExpectation_credalConvexHull_eq h𝓟_ne hint
      (bddAbove_sub_mul_sub h𝓟_prob hX hY μ₁ (∫ z, Y z ∂Q))] at hle
    rwa [integral_sub_mul_sub_eq_covariance_add (hco_X.1 Q hQ) (hco_Y.1 Q hQ),
      sub_self, mul_zero, add_zero] at hle
  have hleast : IsLeast ((fun μ₁ : ℝ ↦
      upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂Star))) '' Set.Icc aX bX)
      (upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁Star) * (Y ω - μ₂Star))) :=
    ⟨⟨μ₁Star, hμ₁Star, rfl⟩, fun _ ⟨μ₁, hμ₁, h⟩ ↦ h ▸ hmin hμ₁⟩
  have hstar_eq : upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁Star) * (Y ω - μ₂Star)) =
      upperCovariance 𝓟 X Y := hleast.csInf_eq.symm.trans hval
  refine ⟨μ₂Star, hμ₂Star, μ₁Star, hμ₁Star,
    ⟨⟨μ₂Star, hμ₂Star, hval⟩, fun _ ⟨μ₂, hμ₂, h⟩ ↦ h ▸ (hmax hμ₂).trans_eq hval⟩, ?_, hstar_eq⟩
  rwa [← hstar_eq]

/-- Interval-enlarged maximin identity for upper covariance (`\label{r31}`, Remark 3.11). -/
theorem sSup_sInf_Icc_upperExpectation_eq_upperCovariance {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y)
    {aX bX aY bY : ℝ} (hsubX : meanUncertainty 𝓟 X ⊆ Set.Icc aX bX)
    (hsubY : meanUncertainty 𝓟 Y ⊆ Set.Icc aY bY) :
    sSup ((fun μ₂ : ℝ ↦
      sInf ((fun μ₁ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) ''
        Set.Icc aX bX)) '' Set.Icc aY bY) = upperCovariance 𝓟 X Y := by
  obtain ⟨_, _, _, _, hgreat, _, _⟩ :=
    exists_isGreatest_Icc_upperCovariance h𝓟_ne h𝓟_prob hX hY hsubX hsubY
  exact hgreat.csSup_eq

/-- Interval-enlarged minimax attainment for lower covariance (`\label{r31}`, Remark 3.11). -/
theorem exists_isLeast_Icc_lowerCovariance {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y)
    {aX bX aY bY : ℝ} (hsubX : meanUncertainty 𝓟 X ⊆ Set.Icc aX bX)
    (hsubY : meanUncertainty 𝓟 Y ⊆ Set.Icc aY bY) :
    ∃ μ₂Star ∈ Set.Icc aY bY, ∃ μ₁Star ∈ Set.Icc aX bX,
      IsLeast ((fun μ₂ : ℝ ↦
        sSup ((fun μ₁ : ℝ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) ''
          Set.Icc aX bX)) '' Set.Icc aY bY) (lowerCovariance 𝓟 X Y) ∧
      IsGreatest ((fun μ₁ : ℝ ↦
        lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂Star))) '' Set.Icc aX bX)
        (lowerCovariance 𝓟 X Y) ∧
      lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁Star) * (Y ω - μ₂Star)) =
        lowerCovariance 𝓟 X Y := by
  have hneg_sub : meanUncertainty 𝓟 (-X) ⊆ Set.Icc (-bX) (-aX) := by
    intro μ hμ
    have hμ' : -μ ∈ meanUncertainty 𝓟 X := by
      rw [meanUncertainty_def, lowerMean_apply, upperMean_apply,
        lowerExpectationMeasure_eq_neg_upperExpectation_neg h𝓟_ne
          (hX.neg.bddAbove_integral_neg h𝓟_prob), neg_neg] at hμ
      have hlow : lowerMean 𝓟 X = -upperExpectation 𝓟 (-X) :=
        lowerMean_eq_neg_upperExpectation_neg h𝓟_ne h𝓟_prob hX
      rw [meanUncertainty_def, upperMean_apply]
      exact ⟨by linarith [hμ.2, hlow], by linarith [hμ.1]⟩
    have hmem := hsubX hμ'
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  obtain ⟨μ₂Star, hμ₂Star, μ₁Neg, hμ₁Neg, hgreat, hleast, hstar_eq⟩ :=
    exists_isGreatest_Icc_upperCovariance h𝓟_ne h𝓟_prob hX.neg hY hneg_sub hsubY
  have hIccX_ne : (Set.Icc aX bX).Nonempty := (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hX).mono hsubX
  have hneg_eq : ∀ (μ₁ μ₂ : ℝ),
      lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂)) =
        -upperExpectation 𝓟 (fun ω ↦ ((-X) ω - (-μ₁)) * (Y ω - μ₂)) := by
    intro μ₁ μ₂
    rw [lowerExpectationMeasure_eq_neg_upperExpectation_neg h𝓟_ne (by
      convert bddAbove_sub_mul_sub h𝓟_prob hX.neg hY (-μ₁) μ₂ using 4 with P ω
      simp only [Pi.neg_apply]; ring)]
    congr 2; ext ω; simp only [Pi.neg_apply]; ring
  have hslice_eq : ∀ μ₂ : ℝ,
      sSup ((fun μ₁ : ℝ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) ''
        Set.Icc aX bX) =
      -sInf ((fun μ₁' : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ ((-X) ω - μ₁') * (Y ω - μ₂))) ''
        Set.Icc (-bX) (-aX)) := by
    intro μ₂
    have himg1 : (fun μ₁ : ℝ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) ''
        Set.Icc aX bX =
        (fun μ₁ : ℝ ↦ -upperExpectation 𝓟 (fun ω ↦ ((-X) ω - (-μ₁)) * (Y ω - μ₂))) ''
          Set.Icc aX bX :=
      Set.image_congr fun μ₁ _ ↦ hneg_eq μ₁ μ₂
    have himg2 : (fun μ₁ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ ((-X) ω - (-μ₁)) * (Y ω - μ₂))) ''
        Set.Icc aX bX =
        (fun μ₁' : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ ((-X) ω - μ₁') * (Y ω - μ₂))) ''
          Set.Icc (-bX) (-aX) := by
      ext z; simp only [Set.mem_image, Set.mem_Icc]; constructor
      · rintro ⟨μ₁, ⟨h1, h2⟩, rfl⟩; exact ⟨-μ₁, ⟨by linarith, by linarith⟩, rfl⟩
      · rintro ⟨μ₁', ⟨h1, h2⟩, rfl⟩
        exact ⟨-μ₁', ⟨by linarith, by linarith⟩, by simp only [neg_neg]⟩
    rw [himg1, sSup_neg_image_eq_aux hIccX_ne (by
      rw [himg2]
      exact bddBelow_slice_upperExp_sub_mul_sub' h𝓟_ne h𝓟_prob hX.neg hY
        (Set.Icc (-bX) (-aX)) Subset.rfl μ₂), himg2]
  have hlow_star : lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - (-μ₁Neg)) * (Y ω - μ₂Star)) =
      -upperCovariance 𝓟 (-X) Y := by
    rw [hneg_eq (-μ₁Neg) μ₂Star, neg_neg, hstar_eq]
  rw [lowerCovariance_neg_left h𝓟_ne h𝓟_prob hX hY]
  refine ⟨μ₂Star, hμ₂Star, -μ₁Neg, ⟨by linarith [hμ₁Neg.2], by linarith [hμ₁Neg.1]⟩,
    ?_, ?_, hlow_star⟩
  · refine ⟨?_, ?_⟩
    · rcases hgreat.1 with ⟨μ₂, hμ₂, hval⟩
      refine ⟨μ₂, hμ₂, ?_⟩
      dsimp only at hval ⊢; rw [hslice_eq μ₂, hval]
    · rintro _ ⟨μ₂, hμ₂, rfl⟩; dsimp only
      rw [hslice_eq μ₂]; exact neg_le_neg (hgreat.2 ⟨μ₂, hμ₂, rfl⟩)
  · refine ⟨⟨-μ₁Neg, ⟨by linarith [hμ₁Neg.2], by linarith [hμ₁Neg.1]⟩, hlow_star⟩, ?_⟩
    rintro _ ⟨μ₁, hμ₁, rfl⟩; dsimp only
    rw [hneg_eq μ₁ μ₂Star]
    exact neg_le_neg (hleast.2 ⟨-μ₁, ⟨by linarith [hμ₁.2], by linarith [hμ₁.1]⟩, rfl⟩)

/-- Interval-enlarged minimax identity for lower covariance (`\label{r31}`, Remark 3.11). -/
theorem sInf_sSup_Icc_lowerExpectation_eq_lowerCovariance {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y)
    {aX bX aY bY : ℝ} (hsubX : meanUncertainty 𝓟 X ⊆ Set.Icc aX bX)
    (hsubY : meanUncertainty 𝓟 Y ⊆ Set.Icc aY bY) :
    sInf ((fun μ₂ : ℝ ↦
      sSup ((fun μ₁ : ℝ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) ''
        Set.Icc aX bX)) '' Set.Icc aY bY) = lowerCovariance 𝓟 X Y := by
  obtain ⟨_, _, _, _, hleast, _, _⟩ :=
    exists_isLeast_Icc_lowerCovariance h𝓟_ne h𝓟_prob hX hY hsubX hsubY
  exact hleast.csInf_eq

end BilinearSaddleRepresentations

/-! ### 2. Classical polarization shift identity (`\label{eq_cov_2}`) -/

section ClassicalPolarizationIdentity
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma memLp_half_add {P : Measure Ω} {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) : MemLp (fun ω ↦ (X ω + Y ω) / 2) 2 P := by
  have h : (fun ω ↦ (X ω + Y ω) / 2) = (1 / 2 : ℝ) • (X + Y) := by
    ext ω; simp [div_eq_inv_mul]
  rw [h]; exact (hX.add hY).const_smul (1 / 2 : ℝ)

private lemma memLp_half_sub {P : Measure Ω} {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) : MemLp (fun ω ↦ (X ω - Y ω) / 2) 2 P := by
  have h : (fun ω ↦ (X ω - Y ω) / 2) = (1 / 2 : ℝ) • (X - Y) := by
    ext ω; simp [div_eq_inv_mul]
  rw [h]; exact (hX.sub hY).const_smul (1 / 2 : ℝ)

lemma hasFiniteUpperSqMoment_half_add {𝓟 : Set (Measure Ω)} {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    HasFiniteUpperSqMoment 𝓟 (fun ω ↦ (X ω + Y ω) / 2) := by
  simpa [div_eq_inv_mul] using (hX.add hY).const_mul (1 / 2 : ℝ)

lemma hasFiniteUpperSqMoment_half_sub {𝓟 : Set (Measure Ω)} {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    HasFiniteUpperSqMoment 𝓟 (fun ω ↦ (X ω - Y ω) / 2) := by
  simpa [div_eq_inv_mul] using (hX.sub hY).const_mul (1 / 2 : ℝ)

lemma integral_sq_sub_sq_eq_variance_sub_add {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) (α β : ℝ) :
    ∫ ω, ((U ω - α) ^ 2 - (V ω - β) ^ 2) ∂P =
      Var[U; P] - Var[V; P] + (∫ ω, U ω ∂P - α) ^ 2 - (∫ ω, V ω ∂P - β) ^ 2 := by
  have hU' : Integrable (fun ω ↦ (U ω - α) ^ 2) P := (hU.sub (memLp_const α)).integrable_sq
  have hV' : Integrable (fun ω ↦ (V ω - β) ^ 2) P := (hV.sub (memLp_const β)).integrable_sq
  rw [integral_sub hU' hV',
    integral_sub_sq_eq_variance_add_sq hU α, integral_sub_sq_eq_variance_add_sq hV β]
  ring

lemma variance_half_add_sub_half_sub {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Var[fun ω ↦ (X ω + Y ω) / 2; P] - Var[fun ω ↦ (X ω - Y ω) / 2; P] = cov[X, Y; P] := by
  have hU := memLp_half_add hX hY; have hV := memLp_half_sub hX hY
  have hXi := hX.integrable one_le_two; have hYi := hY.integrable one_le_two
  rw [variance_eq_sub hU, variance_eq_sub hV, covariance_eq_sub hX hY]
  have h1 : ∫ x, (X x + Y x) / 2 ∂P = (∫ x, X x ∂P + ∫ x, Y x ∂P) / 2 := by
    rw [integral_div, integral_add hXi hYi]
  have h2 : ∫ x, (X x - Y x) / 2 ∂P = (∫ x, X x ∂P - ∫ x, Y x ∂P) / 2 := by
    rw [integral_div, integral_sub hXi hYi]
  have h3 : ∫ x, ((X x + Y x) / 2) ^ 2 ∂P - ∫ x, ((X x - Y x) / 2) ^ 2 ∂P =
      ∫ x, X x * Y x ∂P := by
    rw [← integral_sub hU.integrable_sq hV.integrable_sq]
    congr 1; ext x; ring
  simp only [Pi.pow_apply, Pi.mul_apply] at h1 h2 h3 ⊢
  rw [h1, h2]
  linarith [h3, show ((∫ x, X x ∂P + ∫ x, Y x ∂P) / 2) ^ 2 -
    ((∫ x, X x ∂P - ∫ x, Y x ∂P) / 2) ^ 2 = (∫ x, X x ∂P) * ∫ x, Y x ∂P by ring]

/-- Classical polarization variance-difference identity (`\label{eq_cov_2}` repaired):
`cov[X, Y; P] = E_P[(U - α)^2 - (V - β)^2] - (E_P[U] - α)^2 + (E_P[V] - β)^2`. -/
theorem covariance_eq_integral_sub_sq_sub_add {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (α β : ℝ) :
    cov[X, Y; P] =
      ∫ ω, (((X ω + Y ω) / 2 - α) ^ 2 - ((X ω - Y ω) / 2 - β) ^ 2) ∂P -
        (∫ ω, (X ω + Y ω) / 2 ∂P - α) ^ 2 + (∫ ω, (X ω - Y ω) / 2 ∂P - β) ^ 2 := by
  rw [integral_sq_sub_sq_eq_variance_sub_add (memLp_half_add hX hY) (memLp_half_sub hX hY) α β,
    variance_half_add_sub_half_sub hX hY]
  ring

/-- Classical polarization minimax identity in `EReal` (`\label{eq_cov_2}`). -/
theorem isLeast_sSup_range_integral_half_sub {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    IsLeast
      (Set.range fun α : ℝ ↦
        sSup (Set.range fun β : ℝ ↦
          ((∫ ω, (((X ω + Y ω) / 2 - α) ^ 2 - ((X ω - Y ω) / 2 - β) ^ 2) ∂P : ℝ) : EReal)))
      (cov[X, Y; P] : EReal) := by
  set U : Ω → ℝ := fun ω ↦ (X ω + Y ω) / 2
  set V : Ω → ℝ := fun ω ↦ (X ω - Y ω) / 2
  refine ⟨⟨∫ ω, U ω ∂P, ?_⟩, ?_⟩
  · dsimp only; refine le_antisymm (sSup_le ?_) ?_
    · rintro _ ⟨β, rfl⟩; dsimp only; rw [EReal.coe_le_coe_iff]
      have h := covariance_eq_integral_sub_sq_sub_add hX hY (∫ ω, U ω ∂P) β
      linarith [sq_nonneg (∫ ω, V ω ∂P - β)]
    · refine le_sSup_of_le ⟨∫ ω, V ω ∂P, rfl⟩ (EReal.coe_le_coe_iff.mpr ?_)
      have h := covariance_eq_integral_sub_sq_sub_add hX hY (∫ ω, U ω ∂P) (∫ ω, V ω ∂P)
      linarith [show (∫ ω, U ω ∂P - ∫ ω, U ω ∂P) ^ 2 = 0 by ring,
        show (∫ ω, V ω ∂P - ∫ ω, V ω ∂P) ^ 2 = 0 by ring]
  · rintro _ ⟨α, rfl⟩; dsimp only
    refine le_sSup_of_le ⟨∫ ω, V ω ∂P, rfl⟩ (EReal.coe_le_coe_iff.mpr ?_)
    have h := covariance_eq_integral_sub_sq_sub_add hX hY α (∫ ω, V ω ∂P)
    linarith [sq_nonneg (∫ ω, U ω ∂P - α)]

/-- Classical polarization maximin identity in `EReal` (`\label{eq_cov_2}`). -/
theorem isGreatest_sInf_range_integral_half_sub {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    IsGreatest
      (Set.range fun β : ℝ ↦
        sInf (Set.range fun α : ℝ ↦
          ((∫ ω, (((X ω + Y ω) / 2 - α) ^ 2 - ((X ω - Y ω) / 2 - β) ^ 2) ∂P : ℝ) : EReal)))
      (cov[X, Y; P] : EReal) := by
  set U : Ω → ℝ := fun ω ↦ (X ω + Y ω) / 2
  set V : Ω → ℝ := fun ω ↦ (X ω - Y ω) / 2
  refine ⟨⟨∫ ω, V ω ∂P, ?_⟩, ?_⟩
  · dsimp only; refine le_antisymm ?_ (le_sInf ?_)
    · refine sInf_le_of_le ⟨∫ ω, U ω ∂P, rfl⟩ (EReal.coe_le_coe_iff.mpr ?_)
      have h := covariance_eq_integral_sub_sq_sub_add hX hY (∫ ω, U ω ∂P) (∫ ω, V ω ∂P)
      linarith [show (∫ ω, U ω ∂P - ∫ ω, U ω ∂P) ^ 2 = 0 by ring,
        show (∫ ω, V ω ∂P - ∫ ω, V ω ∂P) ^ 2 = 0 by ring]
    · rintro _ ⟨α, rfl⟩; dsimp only; rw [EReal.coe_le_coe_iff]
      have h := covariance_eq_integral_sub_sq_sub_add hX hY α (∫ ω, V ω ∂P)
      linarith [sq_nonneg (∫ ω, U ω ∂P - α)]
  · rintro _ ⟨β, rfl⟩; dsimp only
    refine sInf_le_of_le ⟨∫ ω, U ω ∂P, rfl⟩ (EReal.coe_le_coe_iff.mpr ?_)
    have h := covariance_eq_integral_sub_sq_sub_add hX hY (∫ ω, U ω ∂P) β
    linarith [sq_nonneg (∫ ω, V ω ∂P - β)]

end ClassicalPolarizationIdentity

end Papers.arxiv_2402_17462
