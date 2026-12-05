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
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Concrete Gaussian Examples and Source Discrepancy Counterexamples

Concrete univariate and multivariate Gaussian examples and counterexamples to source remarks from
`main.tex` (`arXiv:2402.17462v1`):

* **Example 2.4 (`\label{em1}`, lines 235–238)**: two univariate Gaussians $N(0.1, 0.4)$ and
  $N(-0.1, 0.4)$ with $\underline{V}(X) = 2/5$ and $\overline{V}(X) = 41/100 > 2/5$.
* **Example 3.2 (`\label{em2}`, lines 297–312) and Remark 3.11 (`\label{r31}`, lines 479–488)**:
  bivariate Gaussians $N((-1, 0), \Sigma)$ and $N((0, 1), \Sigma)$ with $\overline{C}(X, Y) = 5/4$
  versus minimax $3/2$ on $M_X \times M_Y$, plus the unbounded counterexample
  $\sup_{\mu_2 \in \mathbb{R}} \mathbb{E}^{\mathcal{P}}[(X - \mu_1)(Y - \mu_2)] = \top$ for all
  $\mu_1 \in \mathbb{R}$.
* **Example 3.3 (`\label{emem3}`, lines 314–327), Remark 3.4 (lines 329–332), and Remark 3.15
  (lines 588–602)**: bivariate Gaussians $N((-1, 0), \Sigma)$ and $N((0, -1), \Sigma)$ with
  $\underline{C}(X, Y) = 3/4$ versus maximin $1/2$, non-unique upper-covariance maximizers
  $(0, 0)$ and $(-1, -1)$ achieving $\overline{C}(X, Y) = 1$, and the polarization minimax
  analysis for $U = (X + Y)/2$, $V = (X - Y)/2$.
* **Remark 3.9 (`\label{r37}`, lines 430–431)**: standardization scaling counterexample on
  $N(0, 1)$ and $N(2, 1)$ showing $\overline{C}(X, Y) = \Delta_X \Delta_Y \overline{C}(\tilde{X},
  \tilde{Y}) \ne \overline{C}(\tilde{X}, \tilde{Y}) / (\Delta_X \Delta_Y)$.
* **Example 4.6 (`\label{em54}`, lines 882–916)**: trivariate Gaussian $3 \times 3$ covariance
  matrices $\Sigma_1$, $\Sigma_2$, $\overline{\Sigma}$, and $\underline{\Sigma}$ (including the
  $(1, 2)$ entry $-1.20$ versus $-3.46$), certifying positive semidefiniteness of $\Sigma_1$ and
  non-positive-semidefiniteness of $\Sigma_2$, $\overline{\Sigma}$, and $\underline{\Sigma}$.
* **Remark 5.4 (lines 1036–1038)**: positive-semidefinite covariance realization
  $\begin{pmatrix} 1 & \kappa - \mu\nu \\ \kappa - \mu\nu & 1 + |\kappa| + (\kappa - \mu\nu)^2
  \end{pmatrix}$ achieving $\mathbb{E}[XY] = \kappa$, alongside counterexamples to the unshifted
  matrix $\begin{pmatrix} 1 & \kappa \\ \kappa & 1 + |\kappa| \end{pmatrix}$.
-/

@[expose] public section

namespace Papers.arxiv_2402_17462

open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal ProbabilityTheory MatrixOrder

/-! ### Helper lemmas for two-measure credal sets and multivariate Gaussian coordinates -/

section Helpers

private lemma upperExpectation_pair {Ω : Type*} [MeasurableSpace Ω]
    (P₁ P₂ : Measure Ω) (f : Ω → ℝ) :
    upperExpectation {P₁, P₂} f = max (∫ ω, f ω ∂P₁) (∫ ω, f ω ∂P₂) := by
  rw [upperExpectation_apply, Set.image_pair, csSup_pair]

private lemma lowerExpectationMeasure_pair {Ω : Type*} [MeasurableSpace Ω]
    (P₁ P₂ : Measure Ω) (f : Ω → ℝ) :
    lowerExpectationMeasure {P₁, P₂} f = min (∫ ω, f ω ∂P₁) (∫ ω, f ω ∂P₂) := by
  rw [lowerExpectationMeasure_apply, Set.image_pair, csInf_pair]

private lemma hasFiniteUpperSqMoment_pair {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₂ : Measure Ω} {X : Ω → ℝ} (h1 : MemLp X 2 P₁) (h2 : MemLp X 2 P₂) :
    HasFiniteUpperSqMoment {P₁, P₂} X := by
  refine ⟨?_, ?_⟩
  · rintro P (rfl | rfl) <;> assumption
  · rw [Set.image_pair]
    exact ⟨max (∫ ω, X ω ^ 2 ∂P₁) (∫ ω, X ω ^ 2 ∂P₂), by
      rintro _ (rfl | rfl)
      · exact le_max_left _ _
      · exact le_max_right _ _⟩

private lemma memLp_coord_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (i : ι) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2 (multivariateGaussian m S) :=
  (IsGaussian.memLp_two_id (μ := multivariateGaussian m S)).continuousLinearMap_comp
    (𝕜 := ℝ) (EuclideanSpace.proj i)

private lemma integral_sub_mul_sub_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) (μ₁ μ₂ : ℝ) :
    ∫ x, (x i - μ₁) * (x j - μ₂) ∂multivariateGaussian m S =
      S i j + (m i - μ₁) * (m j - μ₂) := by
  rw [integral_sub_mul_sub_eq_covariance_add
      (memLp_coord_multivariateGaussian m S i) (memLp_coord_multivariateGaussian m S j) μ₁ μ₂,
    covariance_eval_multivariateGaussian hS i j,
    TauCeti.Probability.integral_eval_multivariateGaussian m S i,
    TauCeti.Probability.integral_eval_multivariateGaussian m S j]

private lemma posSemidef_allOnesTwo :
    (!![(1 : ℝ), 1; 1, 1]).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (x 0 + x 1)]

end Helpers

/-! ### 1. Example 2.4 (`\label{em1}`): univariate Gaussians with distinct means -/

section Example24

/-- First univariate Gaussian $P_1 = N(1/10, 2/5)$ in Example 2.4 (`\label{em1}`). -/
noncomputable def example24P₁ : Measure ℝ :=
  gaussianReal (1 / 10) (2 / 5 : ℝ≥0)

/-- Second univariate Gaussian $P_2 = N(-1/10, 2/5)$ in Example 2.4 (`\label{em1}`). -/
noncomputable def example24P₂ : Measure ℝ :=
  gaussianReal (-1 / 10) (2 / 5 : ℝ≥0)

private lemma meanUncertainty_example24 :
    meanUncertainty {example24P₁, example24P₂} id = Set.Icc (-1 / 10) (1 / 10) := by
  rw [meanUncertainty_def, lowerMean_apply, upperMean_apply,
    lowerExpectationMeasure_pair, upperExpectation_pair]
  simp only [id_eq, example24P₁, example24P₂, integral_id_gaussianReal]
  norm_num

/-- Lower variance in Example 2.4 (`\label{em1}`): $\underline{V}(X) = 2/5$. -/
theorem lowerVariance_example24 :
    lowerVariance {example24P₁, example24P₂} id = 2 / 5 := by
  have h𝓟_ne : ({example24P₁, example24P₂} : Set (Measure ℝ)).Nonempty := ⟨example24P₁, by simp⟩
  have h𝓟_prob : ∀ P ∈ ({example24P₁, example24P₂} : Set (Measure ℝ)), IsProbabilityMeasure P := by
    rintro P (rfl | rfl) <;> dsimp only [example24P₁, example24P₂] <;> infer_instance
  have hX : HasFiniteUpperSqMoment {example24P₁, example24P₂} id :=
    hasFiniteUpperSqMoment_pair (memLp_id_gaussianReal 2) (memLp_id_gaussianReal 2)
  rw [lowerVariance_eq_sInf h𝓟_ne h𝓟_prob hX, Set.image_pair, csInf_pair]
  simp only [example24P₁, example24P₂, variance_id_gaussianReal]
  norm_num

/-- Upper variance in Example 2.4 (`\label{em1}`): $\overline{V}(X) = 41/100$. -/
theorem upperVariance_example24 :
    upperVariance {example24P₁, example24P₂} id = 41 / 100 := by
  rw [upperVariance_apply, meanUncertainty_example24]
  have hslice : ∀ μ : ℝ,
      upperExpectation {example24P₁, example24P₂} (fun ω ↦ (id ω - μ) ^ 2) =
        max (2 / 5 + (1 / 10 - μ) ^ 2) (2 / 5 + (-1 / 10 - μ) ^ 2) := by
    intro μ
    rw [upperExpectation_pair]
    simp only [id_eq, example24P₁, example24P₂]
    have hmem : ∀ {m : ℝ} {v : ℝ≥0}, MemLp (fun x : ℝ ↦ x) 2 (gaussianReal m v) :=
      memLp_id_gaussianReal 2
    rw [integral_sub_sq_eq_variance_add_sq hmem, integral_sub_sq_eq_variance_add_sq hmem]
    simp only [variance_fun_id_gaussianReal, integral_id_gaussianReal]
    norm_num
  simp_rw [hslice]
  refine IsLeast.csInf_eq ⟨⟨0, ⟨by norm_num, by norm_num⟩, by norm_num⟩, ?_⟩
  rintro _ ⟨μ, _, rfl⟩
  dsimp only
  rcases le_total 0 μ with hμ | hμ
  · exact le_trans (by nlinarith) (le_max_right _ _)
  · exact le_trans (by nlinarith) (le_max_left _ _)

/-- Strict gap $\overline{V}(X) = 41/100 > 2/5 = \max_{P \in \mathcal{P}} V_P(X)$ in Example 2.4
(`\label{em1}`). -/
theorem max_variance_lt_upperVariance_example24 :
    max (Var[id; example24P₁]) (Var[id; example24P₂]) <
      upperVariance {example24P₁, example24P₂} id := by
  rw [upperVariance_example24]
  simp only [example24P₁, example24P₂, variance_id_gaussianReal]
  norm_num

end Example24

/-! ### 2. Example 3.2 (`\label{em2}`) and Remark 3.11 (`\label{r31}`) -/

section Example32

/-- First coordinate projection $X(\omega) = \omega_0$ on $\mathbb{R}^2$. -/
def coordX (ω : EuclideanSpace ℝ (Fin 2)) : ℝ := ω 0

/-- Second coordinate projection $Y(\omega) = \omega_1$ on $\mathbb{R}^2$. -/
def coordY (ω : EuclideanSpace ℝ (Fin 2)) : ℝ := ω 1

/-- First bivariate Gaussian $P_1 = N((-1, 0), \Sigma)$ in Example 3.2 (`\label{em2}`). -/
noncomputable def example32P₁ : Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian !₂[-1, 0] !![1, 1; 1, 1]

/-- Second bivariate Gaussian $P_2 = N((0, 1), \Sigma)$ in Example 3.2 (`\label{em2}`). -/
noncomputable def example32P₂ : Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian !₂[0, 1] !![1, 1; 1, 1]

private lemma meanUncertainty_example32_X :
    meanUncertainty {example32P₁, example32P₂} coordX = Set.Icc (-1) 0 := by
  rw [meanUncertainty_def, lowerMean_apply, upperMean_apply,
    lowerExpectationMeasure_pair, upperExpectation_pair]
  simp only [coordX, example32P₁, example32P₂,
    TauCeti.Probability.integral_eval_multivariateGaussian, Matrix.cons_val_zero]
  norm_num

private lemma meanUncertainty_example32_Y :
    meanUncertainty {example32P₁, example32P₂} coordY = Set.Icc 0 1 := by
  rw [meanUncertainty_def, lowerMean_apply, upperMean_apply,
    lowerExpectationMeasure_pair, upperExpectation_pair]
  simp only [coordY, example32P₁, example32P₂,
    TauCeti.Probability.integral_eval_multivariateGaussian,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- Closed-form upper bilinear expectation $f(\mu_1, \mu_2) =
\mathbb{E}^{\mathcal{P}}[(X - \mu_1)(Y - \mu_2)]$ in Example 3.2 (`\label{em2}`). -/
theorem upperExpectation_example32 (μ₁ μ₂ : ℝ) :
    upperExpectation {example32P₁, example32P₂}
      (fun ω ↦ (coordX ω - μ₁) * (coordY ω - μ₂)) =
      if 0 ≤ μ₁ + μ₂ then 1 + (μ₁ + 1) * μ₂ else 1 + μ₁ * (μ₂ - 1) := by
  rw [upperExpectation_pair]
  have h1 : ∫ ω, (coordX ω - μ₁) * (coordY ω - μ₂) ∂example32P₁ = 1 + (μ₁ + 1) * μ₂ := by
    simp only [coordX, coordY, example32P₁]
    rw [integral_sub_mul_sub_multivariateGaussian _ posSemidef_allOnesTwo 0 1 μ₁ μ₂]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have h2 : ∫ ω, (coordX ω - μ₁) * (coordY ω - μ₂) ∂example32P₂ = 1 + μ₁ * (μ₂ - 1) := by
    simp only [coordX, coordY, example32P₂]
    rw [integral_sub_mul_sub_multivariateGaussian _ posSemidef_allOnesTwo 0 1 μ₁ μ₂]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [h1, h2]
  split_ifs with h
  · exact max_eq_left (by nlinarith)
  · exact max_eq_right (by nlinarith)

/-- Upper covariance in Example 3.2 (`\label{em2}`): $\overline{C}(X, Y) = 5/4$. -/
theorem upperCovariance_example32 :
    upperCovariance {example32P₁, example32P₂} coordX coordY = 5 / 4 := by
  rw [upperCovariance_apply, meanUncertainty_example32_X, meanUncertainty_example32_Y]
  simp_rw [upperExpectation_example32]
  have hslice : ∀ μ₂ ∈ Set.Icc (0 : ℝ) 1,
      sInf ((fun μ₁ : ℝ ↦
        if 0 ≤ μ₁ + μ₂ then 1 + (μ₁ + 1) * μ₂ else 1 + μ₁ * (μ₂ - 1)) '' Set.Icc (-1) 0) =
        1 + μ₂ - μ₂ ^ 2 := by
    intro μ₂ hμ₂
    refine IsLeast.csInf_eq ⟨⟨-μ₂, ⟨by linarith [hμ₂.2], by linarith [hμ₂.1]⟩, ?_⟩, ?_⟩
    · dsimp only
      rw [ite_eq_left (by linarith)]
      ring
    · rintro _ ⟨μ₁, hμ₁, rfl⟩
      dsimp only
      split_ifs with h
      · nlinarith [hμ₂.1]
      · nlinarith [hμ₂.2]
  refine IsGreatest.csSup_eq ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [hslice (1 / 2) ⟨by norm_num, by norm_num⟩]
    norm_num
  · rintro _ ⟨μ₂, hμ₂, rfl⟩
    dsimp only
    rw [hslice μ₂ hμ₂]
    nlinarith [sq_nonneg (μ₂ - 1 / 2)]

/-- Minimax value over $M_X \times M_Y$ in Example 3.2 (`\label{em2}`):
$\inf_{\mu_1 \in M_X} \sup_{\mu_2 \in M_Y} f(\mu_1, \mu_2) = 3/2 \ne \overline{C}(X, Y)$. -/
theorem minimax_example32 :
    sInf ((fun μ₁ ↦ sSup ((fun μ₂ ↦ upperExpectation {example32P₁, example32P₂}
      (fun ω ↦ (coordX ω - μ₁) * (coordY ω - μ₂))) ''
      meanUncertainty {example32P₁, example32P₂} coordY)) ''
      meanUncertainty {example32P₁, example32P₂} coordX) = 3 / 2 := by
  rw [meanUncertainty_example32_X, meanUncertainty_example32_Y]
  simp_rw [upperExpectation_example32]
  have hslice : ∀ μ₁ ∈ Set.Icc (-1 : ℝ) 0,
      sSup ((fun μ₂ : ℝ ↦
        if 0 ≤ μ₁ + μ₂ then 1 + (μ₁ + 1) * μ₂ else 1 + μ₁ * (μ₂ - 1)) '' Set.Icc 0 1) =
        max (1 - μ₁) (2 + μ₁) := by
    intro μ₁ hμ₁
    refine IsGreatest.csSup_eq ⟨?_, ?_⟩
    · rcases le_total (1 - μ₁) (2 + μ₁) with hle | hle
      · rw [max_eq_right hle]
        refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        dsimp only
        rw [ite_eq_left (by linarith [hμ₁.1])]
        ring
      · rw [max_eq_left hle]
        refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        dsimp only
        split_ifs with h0
        · linarith [hμ₁.2]
        · ring
    · rintro _ ⟨μ₂, hμ₂, rfl⟩
      dsimp only
      split_ifs with h
      · exact le_trans (by nlinarith [hμ₁.1, hμ₂.2]) (le_max_right _ _)
      · exact le_trans (by nlinarith [hμ₁.2, hμ₂.1]) (le_max_left _ _)
  refine IsLeast.csInf_eq ⟨⟨-1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [hslice (-1 / 2) ⟨by norm_num, by norm_num⟩]
    norm_num
  · rintro _ ⟨μ₁, hμ₁, rfl⟩
    dsimp only
    rw [hslice μ₁ hμ₁]
    have hsum : (1 - μ₁) + (2 + μ₁) = 3 := by ring
    linarith [le_max_left (1 - μ₁) (2 + μ₁), le_max_right (1 - μ₁) (2 + μ₁)]

/-- Counterexample to Remark 3.11 (`\label{r31}`, lines 479–481) on unbounded intervals
$T_X = T_Y = \mathbb{R}$: in Example 3.2, the inner supremum over $\mu_2 \in \mathbb{R}$ is
$+\infty$ for every $\mu_1 \in \mathbb{R}$. -/
theorem sSup_range_upperExpectation_example32_eq_top (μ₁ : ℝ) :
    sSup (Set.range fun μ₂ : ℝ ↦
      ((upperExpectation {example32P₁, example32P₂}
        (fun ω ↦ (coordX ω - μ₁) * (coordY ω - μ₂)) : ℝ) : EReal)) = ⊤ := by
  simp_rw [upperExpectation_example32]
  rw [sSup_eq_top]
  intro b hb
  rcases eq_bot_or_bot_lt b with rfl | hbot
  · exact ⟨_, ⟨0, rfl⟩, EReal.bot_lt_coe _⟩
  · lift b to ℝ using ⟨hb.ne, hbot.ne'⟩
    rcases lt_or_ge (-1 : ℝ) μ₁ with hgt | hle
    · have hpos : 0 < μ₁ + 1 := by linarith
      let μ₂ : ℝ := max (-μ₁) ((|b| + 1) / (μ₁ + 1))
      have hge : -μ₁ ≤ μ₂ := le_max_left _ _
      refine ⟨_, ⟨μ₂, rfl⟩, ?_⟩
      rw [EReal.coe_lt_coe_iff, ite_eq_left (by linarith)]
      have hμ₂ : (|b| + 1) / (μ₁ + 1) ≤ μ₂ := le_max_right _ _
      have hmul : |b| + 1 ≤ (μ₁ + 1) * μ₂ := by
        have := (div_le_iff₀ hpos).mp hμ₂
        linarith
      linarith [le_abs_self b]
    · have hpos : 1 ≤ -μ₁ := by linarith
      let μ₂ : ℝ := min (-μ₁ - 1) (1 - |b| / (-μ₁))
      have hle' : μ₂ ≤ -μ₁ - 1 := min_le_left _ _
      refine ⟨_, ⟨μ₂, rfl⟩, ?_⟩
      rw [EReal.coe_lt_coe_iff, ite_eq_right (by linarith)]
      have hμ₂ : μ₂ ≤ 1 - |b| / (-μ₁) := min_le_right _ _
      have hdiv : |b| / (-μ₁) ≤ 1 - μ₂ := by linarith
      have hmul : |b| ≤ (-μ₁) * (1 - μ₂) := by
        have := (div_le_iff₀ (by linarith : 0 < -μ₁)).mp hdiv
        linarith
      have hid : 1 + μ₁ * (μ₂ - 1) = 1 + (-μ₁) * (1 - μ₂) := by ring
      linarith [le_abs_self b]

/-- Consequently, $\inf_{\mu_1 \in \mathbb{R}} \sup_{\mu_2 \in \mathbb{R}} f(\mu_1, \mu_2) =
\top \ne \overline{C}(X, Y)$ in Example 3.2 (`\label{r31}`). -/
theorem sInf_sSup_range_upperExpectation_example32_eq_top :
    sInf (Set.range fun μ₁ : ℝ ↦ sSup (Set.range fun μ₂ : ℝ ↦
      ((upperExpectation {example32P₁, example32P₂}
        (fun ω ↦ (coordX ω - μ₁) * (coordY ω - μ₂)) : ℝ) : EReal))) = ⊤ := by
  simp_rw [sSup_range_upperExpectation_example32_eq_top, Set.range_const, csInf_singleton]

end Example32

/-! ### 3. Example 3.3 (`\label{emem3}`), Remark 3.4, and Remark 3.15 -/

section Example33

/-- First bivariate Gaussian $P_1 = N((-1, 0), \Sigma)$ in Example 3.3 (`\label{emem3}`). -/
noncomputable def example33P₁ : Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian !₂[-1, 0] !![1, 1; 1, 1]

/-- Second bivariate Gaussian $P_2 = N((0, -1), \Sigma)$ in Example 3.3 (`\label{emem3}`). -/
noncomputable def example33P₂ : Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian !₂[0, -1] !![1, 1; 1, 1]

private lemma meanUncertainty_example33_X :
    meanUncertainty {example33P₁, example33P₂} coordX = Set.Icc (-1) 0 := by
  rw [meanUncertainty_def, lowerMean_apply, upperMean_apply,
    lowerExpectationMeasure_pair, upperExpectation_pair]
  simp only [coordX, example33P₁, example33P₂,
    TauCeti.Probability.integral_eval_multivariateGaussian, Matrix.cons_val_zero]
  norm_num

private lemma meanUncertainty_example33_Y :
    meanUncertainty {example33P₁, example33P₂} coordY = Set.Icc (-1) 0 := by
  rw [meanUncertainty_def, lowerMean_apply, upperMean_apply,
    lowerExpectationMeasure_pair, upperExpectation_pair]
  simp only [coordY, example33P₁, example33P₂,
    TauCeti.Probability.integral_eval_multivariateGaussian,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- Closed-form lower bilinear expectation $g(\mu_1, \mu_2) =
-\mathbb{E}^{\mathcal{P}}[-(X - \mu_1)(Y - \mu_2)]$ in Example 3.3 (`\label{emem3}`). -/
theorem lowerExpectation_example33 (μ₁ μ₂ : ℝ) :
    lowerExpectationMeasure {example33P₁, example33P₂}
      (fun ω ↦ (coordX ω - μ₁) * (coordY ω - μ₂)) =
      if -μ₁ + μ₂ ≤ 0 then 1 + (μ₁ + 1) * μ₂ else 1 + μ₁ * (μ₂ + 1) := by
  rw [lowerExpectationMeasure_pair]
  have h1 : ∫ ω, (coordX ω - μ₁) * (coordY ω - μ₂) ∂example33P₁ = 1 + (μ₁ + 1) * μ₂ := by
    simp only [coordX, coordY, example33P₁]
    rw [integral_sub_mul_sub_multivariateGaussian _ posSemidef_allOnesTwo 0 1 μ₁ μ₂]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have h2 : ∫ ω, (coordX ω - μ₁) * (coordY ω - μ₂) ∂example33P₂ = 1 + μ₁ * (μ₂ + 1) := by
    simp only [coordX, coordY, example33P₂]
    rw [integral_sub_mul_sub_multivariateGaussian _ posSemidef_allOnesTwo 0 1 μ₁ μ₂]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [h1, h2]
  split_ifs with h
  · exact min_eq_left (by nlinarith)
  · exact min_eq_right (by nlinarith)

/-- Lower covariance in Example 3.3 (`\label{emem3}`): $\underline{C}(X, Y) = 3/4$. -/
theorem lowerCovariance_example33 :
    lowerCovariance {example33P₁, example33P₂} coordX coordY = 3 / 4 := by
  rw [lowerCovariance_apply, meanUncertainty_example33_X, meanUncertainty_example33_Y]
  simp_rw [lowerExpectation_example33]
  have hslice : ∀ μ₂ ∈ Set.Icc (-1 : ℝ) 0,
      sSup ((fun μ₁ : ℝ ↦
        if -μ₁ + μ₂ ≤ 0 then 1 + (μ₁ + 1) * μ₂ else 1 + μ₁ * (μ₂ + 1)) '' Set.Icc (-1) 0) =
        1 + μ₂ + μ₂ ^ 2 := by
    intro μ₂ hμ₂
    refine IsGreatest.csSup_eq ⟨⟨μ₂, hμ₂, ?_⟩, ?_⟩
    · dsimp only
      rw [ite_eq_left (by linarith)]
      ring
    · rintro _ ⟨μ₁, hμ₁, rfl⟩
      dsimp only
      split_ifs with h
      · nlinarith [hμ₂.2]
      · nlinarith [hμ₂.1]
  refine IsLeast.csInf_eq ⟨⟨-1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [hslice (-1 / 2) ⟨by norm_num, by norm_num⟩]
    norm_num
  · rintro _ ⟨μ₂, hμ₂, rfl⟩
    dsimp only
    rw [hslice μ₂ hμ₂]
    nlinarith [sq_nonneg (μ₂ + 1 / 2)]

/-- Maximin value over $M_X \times M_Y$ in Example 3.3 (`\label{emem3}`):
$\sup_{\mu_2 \in M_Y} \inf_{\mu_1 \in M_X} g(\mu_1, \mu_2) = 1/2 \ne \underline{C}(X, Y)$. -/
theorem maximin_example33 :
    sSup ((fun μ₂ ↦ sInf ((fun μ₁ ↦ lowerExpectationMeasure {example33P₁, example33P₂}
      (fun ω ↦ (coordX ω - μ₁) * (coordY ω - μ₂))) ''
      meanUncertainty {example33P₁, example33P₂} coordX)) ''
      meanUncertainty {example33P₁, example33P₂} coordY) = 1 / 2 := by
  rw [meanUncertainty_example33_X, meanUncertainty_example33_Y]
  simp_rw [lowerExpectation_example33]
  have hslice : ∀ μ₂ ∈ Set.Icc (-1 : ℝ) 0,
      sInf ((fun μ₁ : ℝ ↦
        if -μ₁ + μ₂ ≤ 0 then 1 + (μ₁ + 1) * μ₂ else 1 + μ₁ * (μ₂ + 1)) '' Set.Icc (-1) 0) =
        min (-μ₂) (1 + μ₂) := by
    intro μ₂ hμ₂
    refine IsLeast.csInf_eq ⟨?_, ?_⟩
    · rcases le_total (-μ₂) (1 + μ₂) with hle | hle
      · rw [min_eq_left hle]
        refine ⟨-1, ⟨le_rfl, by norm_num⟩, ?_⟩
        dsimp only
        split_ifs with h0
        · linarith [hμ₂.1]
        · ring
      · rw [min_eq_right hle]
        refine ⟨0, ⟨by norm_num, le_rfl⟩, ?_⟩
        dsimp only
        rw [ite_eq_left (by linarith [hμ₂.2])]
        ring
    · rintro _ ⟨μ₁, hμ₁, rfl⟩
      dsimp only
      split_ifs with h
      · exact le_trans (min_le_right _ _) (by nlinarith [hμ₁.2, hμ₂.2])
      · exact le_trans (min_le_left _ _) (by nlinarith [hμ₁.1, hμ₂.1])
  refine IsGreatest.csSup_eq ⟨⟨-1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [hslice (-1 / 2) ⟨by norm_num, by norm_num⟩]
    norm_num
  · rintro _ ⟨μ₂, hμ₂, rfl⟩
    dsimp only
    rw [hslice μ₂ hμ₂]
    have hsum : (-μ₂) + (1 + μ₂) = 1 := by ring
    linarith [min_le_left (-μ₂) (1 + μ₂), min_le_right (-μ₂) (1 + μ₂)]

/-- Upper covariance in Example 3.3 (`Remark 3.4`, lines 329–332): $\overline{C}(X, Y) = 1$. -/
theorem upperCovariance_example33 :
    upperCovariance {example33P₁, example33P₂} coordX coordY = 1 := by
  have h𝓟_ne : ({example33P₁, example33P₂} : Set (Measure (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
    ⟨example33P₁, by simp⟩
  have h𝓟_prob : ∀ P ∈ ({example33P₁, example33P₂} : Set (Measure (EuclideanSpace ℝ (Fin 2)))),
      IsProbabilityMeasure P := by
    rintro P (rfl | rfl) <;> dsimp only [example33P₁, example33P₂] <;> infer_instance
  have hX : HasFiniteUpperSqMoment {example33P₁, example33P₂} coordX :=
    hasFiniteUpperSqMoment_pair
      (memLp_coord_multivariateGaussian _ _ 0) (memLp_coord_multivariateGaussian _ _ 0)
  have hY : HasFiniteUpperSqMoment {example33P₁, example33P₂} coordY :=
    hasFiniteUpperSqMoment_pair
      (memLp_coord_multivariateGaussian _ _ 1) (memLp_coord_multivariateGaussian _ _ 1)
  rw [upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX hY]
  refine IsGreatest.csSup_eq ⟨⟨example33P₁, subset_credalConvexHull _ (by simp), ?_⟩, ?_⟩
  · simp only [example33P₁]
    exact covariance_eval_multivariateGaussian posSemidef_allOnesTwo 0 1
  · rintro _ ⟨Q, hQ, rfl⟩
    dsimp only
    have hQprob : ∀ R ∈ credalConvexHull ({example33P₁, example33P₂} :
        Set (Measure (EuclideanSpace ℝ (Fin 2)))), IsProbabilityMeasure R :=
      fun _ hR ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hR
    have := hQprob Q hQ
    have hXQ := hX.mem_credalConvexHull.1 Q hQ
    have hYQ := hY.mem_credalConvexHull.1 Q hQ
    have hle := integral_sub_mul_sub_eq_covariance_add hXQ hYQ (-1) (-1)
    have hXm := integral_mem_meanUncertainty_of_mem_credalConvexHull h𝓟_ne h𝓟_prob hX hQ
    have hYm := integral_mem_meanUncertainty_of_mem_credalConvexHull h𝓟_ne h𝓟_prob hY hQ
    rw [meanUncertainty_example33_X, Set.mem_Icc] at hXm
    rw [meanUncertainty_example33_Y, Set.mem_Icc] at hYm
    have hprod : 0 ≤ (∫ ω, coordX ω ∂Q - (-1)) * (∫ ω, coordY ω ∂Q - (-1)) :=
      mul_nonneg (by linarith [hXm.1]) (by linarith [hYm.1])
    have h1 : ∫ ω, (coordX ω - (-1)) * (coordY ω - (-1)) ∂example33P₁ = 1 := by
      simp only [coordX, coordY, example33P₁]
      rw [integral_sub_mul_sub_multivariateGaussian _ posSemidef_allOnesTwo 0 1 (-1) (-1)]
      simp only [Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have h2 : ∫ ω, (coordX ω - (-1)) * (coordY ω - (-1)) ∂example33P₂ = 1 := by
      simp only [coordX, coordY, example33P₂]
      rw [integral_sub_mul_sub_multivariateGaussian _ posSemidef_allOnesTwo 0 1 (-1) (-1)]
      simp only [Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hup : upperExpectation {example33P₁, example33P₂}
        (fun ω ↦ (coordX ω - (-1)) * (coordY ω - (-1))) = 1 := by
      rw [upperExpectation_pair, h1, h2, max_self]
    have hbdd_co := (hX.mem_credalConvexHull.sub_const hQprob (-1)).bddAbove_integral_mul
      (hY.mem_credalConvexHull.sub_const hQprob (-1))
    have hleQ := le_upperExpectation_of_mem
      (X := fun ω ↦ (coordX ω - (-1)) * (coordY ω - (-1))) hbdd_co hQ
    have hcred := upperExpectation_credalConvexHull_eq h𝓟_ne
      (fun P hP ↦ (hX.sub_const h𝓟_prob (-1)).integrable_mul (hY.sub_const h𝓟_prob (-1)) hP)
      ((hX.sub_const h𝓟_prob (-1)).bddAbove_integral_mul (hY.sub_const h𝓟_prob (-1)))
    linarith

/-- Non-unique maximizers $(0, 0)$ and $(-1, -1)$ in $M_X \times M_Y$ achieving
$\overline{C}(X, Y) = 1$ in Example 3.3 (`Remark 3.4`, lines 329–332). -/
theorem nonunique_maximizers_example33 :
    (0 : ℝ) ∈ meanUncertainty {example33P₁, example33P₂} coordX ∧
      (0 : ℝ) ∈ meanUncertainty {example33P₁, example33P₂} coordY ∧
      (-1 : ℝ) ∈ meanUncertainty {example33P₁, example33P₂} coordX ∧
      (-1 : ℝ) ∈ meanUncertainty {example33P₁, example33P₂} coordY ∧
      upperExpectation {example33P₁, example33P₂} (fun ω ↦ (coordX ω - 0) * (coordY ω - 0)) =
        upperCovariance {example33P₁, example33P₂} coordX coordY ∧
      upperExpectation {example33P₁, example33P₂}
        (fun ω ↦ (coordX ω - (-1)) * (coordY ω - (-1))) =
        upperCovariance {example33P₁, example33P₂} coordX coordY := by
  rw [meanUncertainty_example33_X, meanUncertainty_example33_Y, upperCovariance_example33]
  refine ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩,
    ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, ?_, ?_⟩
  · rw [upperExpectation_pair]
    have h1 : ∫ ω, (coordX ω - 0) * (coordY ω - 0) ∂example33P₁ = 1 := by
      simp only [coordX, coordY, example33P₁]
      rw [integral_sub_mul_sub_multivariateGaussian _ posSemidef_allOnesTwo 0 1 0 0]
      simp only [Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have h2 : ∫ ω, (coordX ω - 0) * (coordY ω - 0) ∂example33P₂ = 1 := by
      simp only [coordX, coordY, example33P₂]
      rw [integral_sub_mul_sub_multivariateGaussian _ posSemidef_allOnesTwo 0 1 0 0]
      simp only [Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [h1, h2, max_self]
  · rw [upperExpectation_pair]
    have h1 : ∫ ω, (coordX ω - (-1)) * (coordY ω - (-1)) ∂example33P₁ = 1 := by
      simp only [coordX, coordY, example33P₁]
      rw [integral_sub_mul_sub_multivariateGaussian _ posSemidef_allOnesTwo 0 1 (-1) (-1)]
      simp only [Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have h2 : ∫ ω, (coordX ω - (-1)) * (coordY ω - (-1)) ∂example33P₂ = 1 := by
      simp only [coordX, coordY, example33P₂]
      rw [integral_sub_mul_sub_multivariateGaussian _ posSemidef_allOnesTwo 0 1 (-1) (-1)]
      simp only [Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [h1, h2, max_self]

/-- Polarization coordinate $U = (X + Y) / 2$ in Remark 3.15 (lines 588–602). -/
noncomputable def example33U (ω : EuclideanSpace ℝ (Fin 2)) : ℝ := (coordX ω + coordY ω) / 2

/-- Polarization coordinate $V = (X - Y) / 2$ in Remark 3.15 (lines 588–602). -/
noncomputable def example33V (ω : EuclideanSpace ℝ (Fin 2)) : ℝ := (coordX ω - coordY ω) / 2

/-- Exact polarization envelope $h(\alpha, \beta) = \mathbb{E}^{\mathcal{P}}[(U - \alpha)^2 -
(V - \beta)^2]$ in Remark 3.15 (lines 588–602). -/
theorem upperExpectation_polarization_example33 (α β : ℝ) :
    upperExpectation {example33P₁, example33P₂}
      (fun ω ↦ (example33U ω - α) ^ 2 - (example33V ω - β) ^ 2) =
      if β ≤ 0 then 1 + (α + 1 / 2) ^ 2 - (β + 1 / 2) ^ 2
      else 1 + (α + 1 / 2) ^ 2 - (β - 1 / 2) ^ 2 := by
  have hpol : (fun ω ↦ (example33U ω - α) ^ 2 - (example33V ω - β) ^ 2) =
      fun ω ↦ (coordX ω - (α + β)) * (coordY ω - (α - β)) := by
    ext ω
    dsimp only [example33U, example33V]
    ring
  rw [hpol, upperExpectation_pair]
  have h1 : ∫ ω, (coordX ω - (α + β)) * (coordY ω - (α - β)) ∂example33P₁ =
      1 + (α + 1 / 2) ^ 2 - (β + 1 / 2) ^ 2 := by
    simp only [coordX, coordY, example33P₁]
    rw [integral_sub_mul_sub_multivariateGaussian _ posSemidef_allOnesTwo 0 1 (α + β) (α - β)]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have h2 : ∫ ω, (coordX ω - (α + β)) * (coordY ω - (α - β)) ∂example33P₂ =
      1 + (α + 1 / 2) ^ 2 - (β - 1 / 2) ^ 2 := by
    simp only [coordX, coordY, example33P₂]
    rw [integral_sub_mul_sub_multivariateGaussian _ posSemidef_allOnesTwo 0 1 (α + β) (α - β)]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [h1, h2]
  split_ifs with h
  · exact max_eq_left (by nlinarith)
  · exact max_eq_right (by nlinarith)

private lemma meanUncertainty_example33_U :
    meanUncertainty {example33P₁, example33P₂} example33U = {-1 / 2} := by
  have h1 : ∫ ω, example33U ω ∂example33P₁ = -1 / 2 := by
    dsimp only [example33U, coordX, coordY, example33P₁]
    rw [integral_div, integral_add (memLp_coord_multivariateGaussian _ _ 0 |>.integrable one_le_two)
      (memLp_coord_multivariateGaussian _ _ 1 |>.integrable one_le_two),
      TauCeti.Probability.integral_eval_multivariateGaussian,
      TauCeti.Probability.integral_eval_multivariateGaussian]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have h2 : ∫ ω, example33U ω ∂example33P₂ = -1 / 2 := by
    dsimp only [example33U, coordX, coordY, example33P₂]
    rw [integral_div, integral_add (memLp_coord_multivariateGaussian _ _ 0 |>.integrable one_le_two)
      (memLp_coord_multivariateGaussian _ _ 1 |>.integrable one_le_two),
      TauCeti.Probability.integral_eval_multivariateGaussian,
      TauCeti.Probability.integral_eval_multivariateGaussian]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  rw [meanUncertainty_def, lowerMean_apply, upperMean_apply,
    lowerExpectationMeasure_pair, upperExpectation_pair, h1, h2, min_self, max_self, Set.Icc_self]

private lemma meanUncertainty_example33_V :
    meanUncertainty {example33P₁, example33P₂} example33V = Set.Icc (-1 / 2) (1 / 2) := by
  have h1 : ∫ ω, example33V ω ∂example33P₁ = -1 / 2 := by
    dsimp only [example33V, coordX, coordY, example33P₁]
    rw [integral_div, integral_sub (memLp_coord_multivariateGaussian _ _ 0 |>.integrable one_le_two)
      (memLp_coord_multivariateGaussian _ _ 1 |>.integrable one_le_two),
      TauCeti.Probability.integral_eval_multivariateGaussian,
      TauCeti.Probability.integral_eval_multivariateGaussian]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have h2 : ∫ ω, example33V ω ∂example33P₂ = 1 / 2 := by
    dsimp only [example33V, coordX, coordY, example33P₂]
    rw [integral_div, integral_sub (memLp_coord_multivariateGaussian _ _ 0 |>.integrable one_le_two)
      (memLp_coord_multivariateGaussian _ _ 1 |>.integrable one_le_two),
      TauCeti.Probability.integral_eval_multivariateGaussian,
      TauCeti.Probability.integral_eval_multivariateGaussian]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  rw [meanUncertainty_def, lowerMean_apply, upperMean_apply,
    lowerExpectationMeasure_pair, upperExpectation_pair, h1, h2]
  norm_num

/-- Maximin value of the polarization envelope over $M_U \times M_V$ in Remark 3.15
(lines 588–602): $\sup_{\beta \in M_V} \inf_{\alpha \in M_U} h(\alpha, \beta) = 1$. -/
theorem maximin_polarization_example33 :
    sSup ((fun β ↦ sInf ((fun α ↦ upperExpectation {example33P₁, example33P₂}
      (fun ω ↦ (example33U ω - α) ^ 2 - (example33V ω - β) ^ 2)) ''
      meanUncertainty {example33P₁, example33P₂} example33U)) ''
      meanUncertainty {example33P₁, example33P₂} example33V) = 1 := by
  rw [meanUncertainty_example33_U, meanUncertainty_example33_V]
  simp_rw [Set.image_singleton, csInf_singleton, upperExpectation_polarization_example33]
  refine IsGreatest.csSup_eq ⟨⟨-1 / 2, ⟨le_rfl, by norm_num⟩, by norm_num⟩, ?_⟩
  rintro _ ⟨β, hβ, rfl⟩
  dsimp only
  split_ifs with h
  · nlinarith [sq_nonneg (β + 1 / 2)]
  · nlinarith [sq_nonneg (β - 1 / 2)]

/-- Printed piecewise formula $h_{\mathrm{paper}}(\alpha, \beta)$ written in Remark 3.15
(lines 591–595), which attains $7/4$ at $(\alpha, \beta) = (-1/2, 0) \in M_U \times M_V$. -/
noncomputable def remark316PaperH (α β : ℝ) : ℝ :=
  if 0 ≤ α - β then 1 + (α + 1 / 2) ^ 2 - (β + 1 / 2) ^ 2
  else 1 + (α - 1 / 2) ^ 2 - (β - 1 / 2) ^ 2

/-- Evaluation of `remark316PaperH` at $(-1/2, 0) \in M_U \times M_V$ gives $7/4$, whereas the true
polarization upper expectation equals $3/4$. -/
theorem remark316PaperH_neg_half_zero :
    remark316PaperH (-1 / 2) 0 = 7 / 4 ∧
      upperExpectation {example33P₁, example33P₂}
        (fun ω ↦ (example33U ω - (-1 / 2)) ^ 2 - (example33V ω - 0) ^ 2) = 3 / 4 := by
  rw [upperExpectation_polarization_example33]
  unfold remark316PaperH
  norm_num

end Example33

/-! ### 4. Erratum 1 (`Remark 3.9`, `\label{r37}`): standardization scaling -/

section Erratum1

/-- Counterexample to Remark 3.9 (`\label{r37}`, lines 430–431): for $P_1 = N(0, 1)$ and
$P_2 = N(2, 1)$, $\overline{C}(X, X) = 2$ and $\overline{C}(\tilde{X}, \tilde{X}) = 1/2$, so
$\overline{C}(X, X) = \Delta_X^2 \overline{C}(\tilde{X}, \tilde{X}) = 4 \cdot (1/2) \ne
(1/2) / 4$. -/
theorem erratum1_remark38_counterexample :
    let P₁ : Measure ℝ := gaussianReal 0 1
    let P₂ : Measure ℝ := gaussianReal 2 1
    let Xtilde : ℝ → ℝ := fun x ↦ (x - 0) / 2
    upperCovariance {P₁, P₂} id id = 2 ∧
      upperCovariance {P₁, P₂} Xtilde Xtilde = 1 / 2 ∧
      upperCovariance {P₁, P₂} id id = (2 * 2) * upperCovariance {P₁, P₂} Xtilde Xtilde ∧
      upperCovariance {P₁, P₂} id id ≠ upperCovariance {P₁, P₂} Xtilde Xtilde / (2 * 2) := by
  intro P₁ P₂ Xtilde
  have h𝓟_ne : ({P₁, P₂} : Set (Measure ℝ)).Nonempty := ⟨P₁, by simp⟩
  have h𝓟_prob : ∀ P ∈ ({P₁, P₂} : Set (Measure ℝ)), IsProbabilityMeasure P := by
    rintro P (rfl | rfl) <;> dsimp only [P₁, P₂] <;> infer_instance
  have hX : HasFiniteUpperSqMoment {P₁, P₂} id :=
    hasFiniteUpperSqMoment_pair (memLp_id_gaussianReal 2) (memLp_id_gaussianReal 2)
  have hlow : lowerMean {P₁, P₂} id = 0 := by
    rw [lowerMean_apply, lowerExpectationMeasure_pair]
    simp only [id_eq, P₁, P₂, integral_id_gaussianReal]
    norm_num
  have hup : upperMean {P₁, P₂} id = 2 := by
    rw [upperMean_apply, upperExpectation_pair]
    simp only [id_eq, P₁, P₂, integral_id_gaussianReal]
    norm_num
  have hmean : meanUncertainty {P₁, P₂} id = Set.Icc 0 2 := by
    rw [meanUncertainty_def, hlow, hup]
  have hcov : upperCovariance {P₁, P₂} id id = 2 := by
    rw [upperCovariance_apply, hmean]
    have hslice : ∀ μ₂ ∈ Set.Icc (0 : ℝ) 2,
        sInf ((fun μ₁ : ℝ ↦ upperExpectation {P₁, P₂} (fun ω ↦ (id ω - μ₁) * (id ω - μ₂))) ''
          Set.Icc 0 2) = 2 - (μ₂ - 1) ^ 2 := by
      intro μ₂ hμ₂
      have heval : ∀ μ₁ : ℝ,
          upperExpectation {P₁, P₂} (fun ω ↦ (id ω - μ₁) * (id ω - μ₂)) =
            max (1 + μ₁ * μ₂) (1 + (2 - μ₁) * (2 - μ₂)) := by
        intro μ₁
        rw [upperExpectation_pair]
        have hi1 : ∫ ω, (id ω - μ₁) * (id ω - μ₂) ∂P₁ = 1 + μ₁ * μ₂ := by
          dsimp only [P₁]
          rw [integral_sub_mul_sub_eq_covariance_add (memLp_id_gaussianReal 2)
            (memLp_id_gaussianReal 2),
            show (id : ℝ → ℝ) = fun x ↦ x from rfl,
            covariance_self measurable_id'.aemeasurable,
            variance_fun_id_gaussianReal, integral_id_gaussianReal]
          norm_num
        have hi2 : ∫ ω, (id ω - μ₁) * (id ω - μ₂) ∂P₂ = 1 + (2 - μ₁) * (2 - μ₂) := by
          dsimp only [P₂]
          rw [integral_sub_mul_sub_eq_covariance_add (memLp_id_gaussianReal 2)
            (memLp_id_gaussianReal 2),
            show (id : ℝ → ℝ) = fun x ↦ x from rfl,
            covariance_self measurable_id'.aemeasurable,
            variance_fun_id_gaussianReal, integral_id_gaussianReal]
          norm_num
        rw [hi1, hi2]
      simp_rw [heval]
      refine IsLeast.csInf_eq ⟨⟨2 - μ₂, ⟨by linarith [hμ₂.2], by linarith [hμ₂.1]⟩, ?_⟩, ?_⟩
      · dsimp only
        rw [show 1 + (2 - μ₂) * μ₂ = 2 - (μ₂ - 1) ^ 2 by ring,
          show 1 + (2 - (2 - μ₂)) * (2 - μ₂) = 2 - (μ₂ - 1) ^ 2 by ring, max_self]
      · rintro _ ⟨μ₁, hμ₁, rfl⟩
        dsimp only
        rcases le_total (1 + μ₁ * μ₂) (1 + (2 - μ₁) * (2 - μ₂)) with hle | hle
        · exact le_trans (by nlinarith [hμ₂.1, hμ₂.2]) (le_max_right _ _)
        · exact le_trans (by nlinarith [hμ₂.1, hμ₂.2]) (le_max_left _ _)
    refine IsGreatest.csSup_eq ⟨⟨1, ⟨zero_le_one, by norm_num⟩, ?_⟩, ?_⟩
    · dsimp only
      rw [hslice 1 ⟨zero_le_one, by norm_num⟩]
      norm_num
    · rintro _ ⟨μ₂, hμ₂, rfl⟩
      dsimp only
      rw [hslice μ₂ hμ₂]
      nlinarith [sq_nonneg (μ₂ - 1)]
  have hscale := upperCovariance_eq_mul_standardized h𝓟_ne h𝓟_prob hX hX
    (by rw [hlow, hup]; norm_num : lowerMean {P₁, P₂} id < upperMean {P₁, P₂} id)
    (by rw [hlow, hup]; norm_num : lowerMean {P₁, P₂} id < upperMean {P₁, P₂} id)
  rw [hlow, hup, sub_zero, hcov] at hscale
  simp only [id_eq] at hscale
  have htilde : upperCovariance {P₁, P₂} Xtilde Xtilde = 1 / 2 := by
    dsimp only [Xtilde]
    linarith
  refine ⟨hcov, htilde, ?_, ?_⟩
  · rw [hcov, htilde]; norm_num
  · rw [hcov, htilde]; norm_num

end Erratum1

/-! ### 5. Example 4.6 (`\label{em54}`) and Erratum 3: $3 \times 3$ covariance matrices -/

section Example47

/-- First covariance matrix $\Sigma_1$ in Example 4.6 (`\label{em54}`, lines 886–891). -/
noncomputable def sigma1Example47 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, -6 / 5, -99 / 50;
     -6 / 5, 2, 51 / 20;
     -99 / 50, 51 / 20, 4]

/-- Second covariance matrix $\Sigma_2$ in Example 4.6 (`\label{em54}`, lines 892–897). -/
noncomputable def sigma2Example47 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, 2 / 5, 283 / 100;
     2 / 5, 2, -99 / 50;
     283 / 100, -99 / 50, 4]

/-- Upper covariance matrix $\overline{\Sigma}$ in Example 4.6 (`\label{em54}`, lines 902–907). -/
noncomputable def sigmaUpperPaperExample47 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![9 / 4, 2 / 5, 283 / 100;
     2 / 5, 2, 51 / 20;
     283 / 100, 51 / 20, 17 / 4]

/-- Printed lower covariance matrix $\underline{\Sigma}_{\mathrm{paper}}$ in Example 4.6
(`\label{em54}`, lines 908–913), with $-3.46$ in the $(0, 1)$ and $(1, 0)$ entries. -/
noncomputable def sigmaLowerPaperExample47 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, -173 / 50, -121 / 50;
     -173 / 50, 2, -12 / 5;
     -121 / 50, -12 / 5, 4]

/-- Corrected lower covariance matrix $\underline{\Sigma}_{\mathrm{true}}$ in Example 4.6,
replacing $-3.46$ with $-1.20 = -6/5$ in the $(0, 1)$ and $(1, 0)$ entries. -/
noncomputable def sigmaLowerTrueExample47 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, -6 / 5, -121 / 50;
     -6 / 5, 2, -12 / 5;
     -121 / 50, -12 / 5, 4]

/-- $\Sigma_1$ in Example 4.6 (`\label{em54}`) is positive semidefinite. -/
theorem posSemidef_sigma1Example47 : sigma1Example47.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [sigma1Example47]
  · simp only [sigma1Example47, dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    nlinarith [sq_nonneg (x 0 - (3 / 5) * x 1 - (99 / 100) * x 2),
      sq_nonneg (x 1 + (681 / 640) * x 2), sq_nonneg (x 2)]

/-- $\Sigma_2$ in Example 4.6 (`\label{em54}`) is not positive semidefinite: the test vector
$v = (283, 0, -200)^T$ yields $v^T \Sigma_2 v = -178 < 0$. -/
theorem not_posSemidef_sigma2Example47 : ¬ sigma2Example47.PosSemidef := by
  intro h
  have h0 := h.dotProduct_mulVec_nonneg ![283, 0, -200]
  simp only [sigma2Example47, dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0
  norm_num at h0

/-- $\overline{\Sigma}$ in Example 4.6 (`\label{em54}`) is not positive semidefinite: the test
vector $v = (1, 1, -1)^T$ yields $v^T \overline{\Sigma} v = -1.46 < 0$. -/
theorem not_posSemidef_sigmaUpperPaperExample47 : ¬ sigmaUpperPaperExample47.PosSemidef := by
  intro h
  have h0 := h.dotProduct_mulVec_nonneg ![1, 1, -1]
  simp only [sigmaUpperPaperExample47, dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0
  norm_num at h0

/-- $\underline{\Sigma}_{\mathrm{paper}}$ in Example 4.6 (`\label{em54}`) is not positive
semidefinite: the test vector $v = (1, 1, 0)^T$ yields $v^T \underline{\Sigma}_{\mathrm{paper}} v
= -2.92 < 0$. -/
theorem not_posSemidef_sigmaLowerPaperExample47 : ¬ sigmaLowerPaperExample47.PosSemidef := by
  intro h
  have h0 := h.dotProduct_mulVec_nonneg ![1, 1, 0]
  simp only [sigmaLowerPaperExample47, dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0
  norm_num at h0

/-- The corrected lower covariance matrix $\underline{\Sigma}_{\mathrm{true}}$ in Example 4.6
(with $-1.20 \ne -3.46$ in entry $(0, 1)$) is likewise not positive semidefinite: the test vector
$v = (1, 1, 1)^T$ yields $v^T \underline{\Sigma}_{\mathrm{true}} v = -4.04 < 0$. -/
theorem not_posSemidef_sigmaLowerTrueExample47 :
    ¬ sigmaLowerTrueExample47.PosSemidef ∧
      sigmaLowerTrueExample47 0 1 ≠ sigmaLowerPaperExample47 0 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 := h.dotProduct_mulVec_nonneg ![1, 1, 1]
    simp only [sigmaLowerTrueExample47, dotProduct, Matrix.mulVec, Fin.sum_univ_three, star_trivial,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0
    norm_num at h0
  · simp only [sigmaLowerTrueExample47, sigmaLowerPaperExample47, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

end Example47

/-! ### 6. Remark 5.4 (lines 1036–1038) and Erratum 4 -/

section Remark54

/-- Repaired $2 \times 2$ covariance matrix for Remark 5.4 (lines 1036–1038) realizing
$\mathbb{E}[XY] = \kappa$ for any prescribed $(\mu, \nu, \kappa) \in \mathbb{R}^3$. -/
noncomputable def remark54CovMatrix (μ ν κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, κ - μ * ν; κ - μ * ν, 1 + |κ| + (κ - μ * ν) ^ 2]

/-- `remark54CovMatrix μ ν κ` is positive semidefinite for all $\mu, \nu, \kappa \in \mathbb{R}$. -/
theorem posSemidef_remark54CovMatrix (μ ν κ : ℝ) : (remark54CovMatrix μ ν κ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [remark54CovMatrix]
  · simp only [remark54CovMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (x 0 + (κ - μ * ν) * x 1), sq_nonneg (x 1), abs_nonneg κ]

/-- Under $P = N((\mu, \nu), \mathrm{remark54CovMatrix}\,\mu\,\nu\,\kappa)$, the cross-moment
equals $\kappa$: $\int x_0 x_1 \, dP = \kappa$. -/
theorem integral_mul_remark54CovMatrix (μ ν κ : ℝ) :
    ∫ x, x 0 * x 1 ∂multivariateGaussian !₂[μ, ν] (remark54CovMatrix μ ν κ) = κ := by
  have h := integral_sub_mul_sub_multivariateGaussian !₂[μ, ν]
    (posSemidef_remark54CovMatrix μ ν κ) 0 1 0 0
  simp only [sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  have hentry : remark54CovMatrix μ ν κ 0 1 = κ - μ * ν := by
    simp only [remark54CovMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linarith

/-- Counterexamples to the unshifted matrix $\begin{pmatrix} 1 & \kappa \\ \kappa & 1 + |\kappa|
\end{pmatrix}$ in Remark 5.4 (lines 1036–1038): at $(\mu, \nu, \kappa) = (1, 1, 0)$ it yields
$\mathbb{E}[XY] = 1 \ne 0 = \kappa$, and at $\kappa = 2$ the matrix $\begin{pmatrix} 1 & 2 \\ 2 & 3
\end{pmatrix}$ is not positive semidefinite. -/
theorem erratum4_remark54_counterexamples :
    (∫ x, x 0 * x 1 ∂multivariateGaussian !₂[(1 : ℝ), 1] !![1, 0; 0, 1 + |(0 : ℝ)|]) ≠ 0 ∧
      ¬ (!![(1 : ℝ), 2; 2, 3]).PosSemidef := by
  refine ⟨?_, fun h ↦ ?_⟩
  · have hS : (!![(1 : ℝ), 0; 0, 1 + |(0 : ℝ)|]).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
      · ext i j
        fin_cases i <;> fin_cases j <;> simp
      · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), abs_nonneg (0 : ℝ)]
    have h := integral_sub_mul_sub_multivariateGaussian !₂[(1 : ℝ), 1] hS 0 1 0 0
    simp only [sub_zero, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    linarith
  · have h0 := h.dotProduct_mulVec_nonneg ![2, -1]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
    norm_num at h0

end Remark54

end Papers.arxiv_2402_17462
