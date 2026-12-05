module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Javanmard, Lin Chen, Vahab Mirrokni,
   Ashwinkumar Badanidiyuru, Gang Fu, "Learning from Aggregate responses: Instance Level versus
   Bag Level Loss Functions", arXiv:2401.11081 (v1), https://arxiv.org/abs/2401.11081. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance

/-!
# Core Definitions for Learning from Aggregate Responses

This module defines the mathematical objects for aggregate response learning, linear interpolating
estimators, conditional prediction risk, proportional high-dimensional asymptotics, and label
differential privacy from `arXiv:2401.11081v1`:

1. **Bagging configurations and aggregate losses**: uniform non-overlapping bag partitions
   `IsBagPartition`, canonical contiguous partitions `canonicalBagPartition`, bag-averaged scalars
   `bagMean`, bag-level loss `bagLevelLoss`, instance-level loss `instanceLevelLoss`, normalized
   within-bag prediction variation `withinBagPenalty`, and interpolating loss `interpolatingLoss`.
2. **Linear regression and closed-form interpolating estimators**: Euclidean linear predictors
   `linearPredictor`, row feature embeddings `featureRow`, bagging projection matrices
   `baggingMatrix`, `interpWeightMatrix`, `interpLambdaMatrix`, `interpGainMatrix`,
   `interpEstimatorMatrix`, and the estimators `interpolatingEstimator`, `bagEstimator`, and
   `instanceEstimator`.
3. **Conditional prediction risk, bias, and variance**: conditional expectation, risk, squared bias,
   and variance given the design matrix (`conditionalMean`, `conditionalRisk`, `conditionalBias`,
   `conditionalVar`), together with signal-to-noise ratio `modelSNR`.
4. **Proportional asymptotic schedules and fixed-point equations**: `IsProportionalAsymptoticRegime`
   for high-dimensional linear models with $n / d \to \psi > 1$ and $\|\theta_0\| \to 1$, the scalar
   bias and variance fixed-point relations `IsBiasFixedPoint` and `IsVarFixedPoint`, and the
   limiting risk functionals `asymptoticBiasFormula` and `asymptoticVarFormula`.
5. **Label differential privacy and privatized aggregate learning**: dataset label adjacency
   `LabelAdjacent`, measure-theoretic $\varepsilon$-label differential privacy `IsLabelDP`,
   symmetric response clipping `clipResponse`, clipped bag means `clippedBagMean`, the Laplace
   aggregate mechanism `labelDPMechanism` (and its sensitivity-calibrated counterpart
   `calibratedLabelDPMechanism`), and the privatized estimator `dpInterpolatingEstimator`.

## Main declarations

* `Papers.«arxiv-2401.11081».IsBagPartition`,
  `Papers.«arxiv-2401.11081».bagLevelLoss`,
  `Papers.«arxiv-2401.11081».instanceLevelLoss`,
  `Papers.«arxiv-2401.11081».withinBagPenalty`,
  `Papers.«arxiv-2401.11081».interpolatingLoss`
* `Papers.«arxiv-2401.11081».baggingMatrix`,
  `Papers.«arxiv-2401.11081».interpWeightMatrix`,
  `Papers.«arxiv-2401.11081».interpLambdaMatrix`,
  `Papers.«arxiv-2401.11081».interpGainMatrix`,
  `Papers.«arxiv-2401.11081».interpEstimatorMatrix`,
  `Papers.«arxiv-2401.11081».interpolatingEstimator`,
  `Papers.«arxiv-2401.11081».bagEstimator`,
  `Papers.«arxiv-2401.11081».instanceEstimator`
* `Papers.«arxiv-2401.11081».conditionalMean`,
  `Papers.«arxiv-2401.11081».conditionalRisk`,
  `Papers.«arxiv-2401.11081».conditionalBias`,
  `Papers.«arxiv-2401.11081».conditionalVar`,
  `Papers.«arxiv-2401.11081».modelSNR`
* `Papers.«arxiv-2401.11081».IsProportionalAsymptoticRegime`,
  `Papers.«arxiv-2401.11081».IsBiasFixedPoint`,
  `Papers.«arxiv-2401.11081».asymptoticBiasFormula`,
  `Papers.«arxiv-2401.11081».IsVarFixedPoint`,
  `Papers.«arxiv-2401.11081».asymptoticVarFormula`
* `Papers.«arxiv-2401.11081».LabelAdjacent`,
  `Papers.«arxiv-2401.11081».IsLabelDP`,
  `Papers.«arxiv-2401.11081».clipResponse`,
  `Papers.«arxiv-2401.11081».clippedBagMean`,
  `Papers.«arxiv-2401.11081».labelDPMechanism`,
  `Papers.«arxiv-2401.11081».calibratedLabelDPMechanism`,
  `Papers.«arxiv-2401.11081».dpInterpolatingEstimator`

## Source correspondence

* `ICLR.tex` (`arXiv:2401.11081v1`):
  `\label{eq:lagg}`, `\label{eq:lev}`, `\label{eq:regularization}`, `\label{eq:lint}`,
  `\label{eq:risk}`, `\label{eq:lint_LR}`, `\label{ass:asymp}`, `\label{ass:bags}`,
  `\label{eq:bias}`, `\label{eq:var}`, Definition 4.1 (Label Differential Privacy),
  `\label{alg:label-DP}`.
* `main_thm_proof.tex`: bagging matrix $\bm{S}$, matrices
  $\bm{E}, \bm{\Lambda}, \bm{M}, \bm{B}$.
-/

public section

namespace Papers.arxiv_2401_11081

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix ENNReal

/-! ### Bagging configurations and aggregate loss functionals -/

section BaggingAndLosses

/-- A family of $m$ bags $B : \mathrm{Fin}\,m \to \mathrm{Finset}\,(\mathrm{Fin}\,n)$ forms a
uniform non-overlapping partition of sample size $k$ if every bag has cardinality $k$, distinct
bags are disjoint, and the union of all bags covers $\mathrm{Fin}\,n$. -/
def IsBagPartition {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) : Prop :=
  (∀ a : Fin m, (B a).card = k) ∧ Pairwise (Disjoint on B) ∧
    Finset.univ.biUnion B = Finset.univ

lemma isBagPartition_def {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) :
    IsBagPartition B k =
      ((∀ a : Fin m, (B a).card = k) ∧ Pairwise (Disjoint on B) ∧
        Finset.univ.biUnion B = Finset.univ) := by rfl

@[simp, grind =]
lemma isBagPartition_iff {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) :
    IsBagPartition B k ↔
      (∀ a : Fin m, (B a).card = k) ∧ Pairwise (Disjoint on B) ∧
        Finset.univ.biUnion B = Finset.univ := by rfl

/-- Every bag in an `IsBagPartition` has cardinality $k$. -/
lemma IsBagPartition.card_eq {m n : ℕ} {B : Fin m → Finset (Fin n)} {k : ℕ}
    (hB : IsBagPartition B k) (a : Fin m) : (B a).card = k := hB.1 a

/-- Distinct bags in an `IsBagPartition` are disjoint. -/
lemma IsBagPartition.pairwise_disjoint {m n : ℕ} {B : Fin m → Finset (Fin n)} {k : ℕ}
    (hB : IsBagPartition B k) : Pairwise (Disjoint on B) := hB.2.1

/-- The bags in an `IsBagPartition` cover all $n$ samples. -/
lemma IsBagPartition.biUnion_eq_univ {m n : ℕ} {B : Fin m → Finset (Fin n)} {k : ℕ}
    (hB : IsBagPartition B k) : Finset.univ.biUnion B = Finset.univ := hB.2.2

/-- Total sample count $n = m \cdot k$ for a uniform bag partition of $\mathrm{Fin}\,n$ into $m$
bags of size $k$. -/
theorem IsBagPartition.sample_eq_mul {m n : ℕ} {B : Fin m → Finset (Fin n)} {k : ℕ}
    (hB : IsBagPartition B k) : n = m * k := by
  have hcard := congrArg Finset.card hB.biUnion_eq_univ
  rw [Finset.card_biUnion (fun a _ b _ hab ↦ hB.pairwise_disjoint hab), Finset.card_univ,
    Fintype.card_fin] at hcard
  simpa [hB.card_eq] using hcard.symm

/-- Every sample $i \in \mathrm{Fin}\,n$ belongs to a unique bag $a \in \mathrm{Fin}\,m$ under
`IsBagPartition`. -/
theorem IsBagPartition.existsUnique_mem {m n : ℕ} {B : Fin m → Finset (Fin n)} {k : ℕ}
    (hB : IsBagPartition B k) (i : Fin n) : ∃! a : Fin m, i ∈ B a := by
  have hmem : i ∈ Finset.univ.biUnion B := by
    rw [hB.biUnion_eq_univ]
    exact Finset.mem_univ i
  obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hmem
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hB.pairwise_disjoint (Ne.symm hne)) ha hb

/-- Canonical contiguous partition of $\mathrm{Fin}\,(m \cdot k)$ into $m$ consecutive blocks of
size $k$. -/
def canonicalBagPartition (m k : ℕ) (a : Fin m) : Finset (Fin (m * k)) :=
  Finset.univ.filter fun i : Fin (m * k) ↦ a.val * k ≤ i.val ∧ i.val < (a.val + 1) * k

lemma canonicalBagPartition_def (m k : ℕ) (a : Fin m) :
    canonicalBagPartition m k a =
      Finset.univ.filter fun i : Fin (m * k) ↦ a.val * k ≤ i.val ∧ i.val < (a.val + 1) * k := by
  rfl

@[simp, grind =]
lemma mem_canonicalBagPartition_iff {m k : ℕ} {a : Fin m} {i : Fin (m * k)} :
    i ∈ canonicalBagPartition m k a ↔ a.val * k ≤ i.val ∧ i.val < (a.val + 1) * k := by
  simp [canonicalBagPartition]

/-- `canonicalBagPartition m k` is a valid uniform non-overlapping bag partition of size $k$. -/
theorem isBagPartition_canonicalBagPartition (m k : ℕ) :
    IsBagPartition (canonicalBagPartition m k) k := by
  rw [isBagPartition_iff]
  refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_, ?_⟩
  · have hbij :
        Finset.card (canonicalBagPartition m k a) = Finset.card (Finset.range k) := by
      refine Finset.card_bij (fun (i : Fin (m * k)) _ ↦ i.val - a.val * k) ?_ ?_ ?_
      · intro i hi
        rw [mem_canonicalBagPartition_iff, Nat.add_one_mul] at hi
        rw [Finset.mem_range]
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        rw [mem_canonicalBagPartition_iff] at hi₁ hi₂
        ext
        omega
      · intro r hr
        rw [Finset.mem_range] at hr
        have hmul : a.val * k + k ≤ m * k := by
          simpa [Nat.add_one_mul] using Nat.mul_le_mul_right k a.isLt
        have hlt : a.val * k + r < m * k := by omega
        refine ⟨⟨a.val * k + r, hlt⟩, ?_, ?_⟩
        · rw [mem_canonicalBagPartition_iff, Nat.add_one_mul]
          exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hr _⟩
        · exact Nat.add_sub_cancel_left (a.val * k) r
    simpa using hbij
  · change Disjoint (canonicalBagPartition m k a) (canonicalBagPartition m k b)
    rw [Finset.disjoint_left]
    intro i hia hib
    rw [mem_canonicalBagPartition_iff] at hia hib
    have hval : a.val ≠ b.val := Fin.val_ne_of_ne hab
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have hle : (a.val + 1) * k ≤ b.val * k := Nat.mul_le_mul_right k hlt
      omega
    · have hle : (b.val + 1) * k ≤ a.val * k := Nat.mul_le_mul_right k hgt
      omega
  · ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true,
      mem_canonicalBagPartition_iff]
    have hk : 0 < k := by
      by_contra hk0
      have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0
      exact Nat.not_lt_zero i.val (by simpa [hk0'] using i.isLt)
    have hdiv : i.val / k < m := (Nat.div_lt_iff_lt_mul hk).mpr i.isLt
    refine ⟨⟨i.val / k, hdiv⟩, ?_, ?_⟩
    · exact Nat.div_mul_le_self i.val k
    · dsimp
      rw [Nat.add_one_mul]
      exact Nat.lt_div_mul_add hk

/-- Average of a scalar vector $v : \mathrm{Fin}\,n \to \mathbb{R}$ over bag $a$ normalized by bag
size $k$: $\bar{v}_a = \frac{1}{k} \sum_{i \in B_a} v_i$. -/
noncomputable def bagMean {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (v : Fin n → ℝ) (a : Fin m) : ℝ :=
  (k : ℝ)⁻¹ * ∑ i ∈ B a, v i

lemma bagMean_def {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) (v : Fin n → ℝ) :
    bagMean B k v = fun a ↦ (k : ℝ)⁻¹ * ∑ i ∈ B a, v i := by rfl

@[simp, grind =]
lemma bagMean_apply {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (v : Fin n → ℝ) (a : Fin m) :
    bagMean B k v a = (k : ℝ)⁻¹ * ∑ i ∈ B a, v i := by rfl

/-- Bag-level empirical loss $\mathcal{L}_{\mathrm{bag}}(\theta) =
\frac{1}{m} \sum_{a=1}^m \ell\bigl(\bar{y}_a, \frac{1}{k} \sum_{i \in B_a} f_\theta(x_i)\bigr)$. -/
noncomputable def bagLevelLoss {Θ X : Type*} {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (ell : ℝ → ℝ → ℝ) (y : Fin n → ℝ) (f : Θ → X → ℝ) (x : Fin n → X) (θ : Θ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ a : Fin m, ell (bagMean B k y a) (bagMean B k (fun i ↦ f θ (x i)) a)

lemma bagLevelLoss_def {Θ X : Type*} {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (ell : ℝ → ℝ → ℝ) (y : Fin n → ℝ) (f : Θ → X → ℝ) (x : Fin n → X) :
    bagLevelLoss B k ell y f x = fun θ ↦
      (m : ℝ)⁻¹ * ∑ a : Fin m, ell (bagMean B k y a) (bagMean B k (fun i ↦ f θ (x i)) a) := by rfl

@[simp, grind =]
lemma bagLevelLoss_apply {Θ X : Type*} {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (ell : ℝ → ℝ → ℝ) (y : Fin n → ℝ) (f : Θ → X → ℝ) (x : Fin n → X) (θ : Θ) :
    bagLevelLoss B k ell y f x θ =
      (m : ℝ)⁻¹ * ∑ a : Fin m, ell (bagMean B k y a) (bagMean B k (fun i ↦ f θ (x i)) a) := by rfl

/-- Instance-level empirical loss $\mathcal{L}_{\mathrm{ins}}(\theta) =
\frac{1}{m k} \sum_{a=1}^m \sum_{i \in B_a} \ell\bigl(\bar{y}_a, f_\theta(x_i)\bigr)$. -/
noncomputable def instanceLevelLoss {Θ X : Type*} {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (ell : ℝ → ℝ → ℝ) (y : Fin n → ℝ) (f : Θ → X → ℝ) (x : Fin n → X) (θ : Θ) : ℝ :=
  ((m : ℝ) * (k : ℝ))⁻¹ * ∑ a : Fin m, ∑ i ∈ B a, ell (bagMean B k y a) (f θ (x i))

lemma instanceLevelLoss_def {Θ X : Type*} {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (ell : ℝ → ℝ → ℝ) (y : Fin n → ℝ) (f : Θ → X → ℝ) (x : Fin n → X) :
    instanceLevelLoss B k ell y f x = fun θ ↦
      ((m : ℝ) * (k : ℝ))⁻¹ * ∑ a : Fin m, ∑ i ∈ B a, ell (bagMean B k y a) (f θ (x i)) := by rfl

@[simp, grind =]
lemma instanceLevelLoss_apply {Θ X : Type*} {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (ell : ℝ → ℝ → ℝ) (y : Fin n → ℝ) (f : Θ → X → ℝ) (x : Fin n → X) (θ : Θ) :
    instanceLevelLoss B k ell y f x θ =
      ((m : ℝ) * (k : ℝ))⁻¹ * ∑ a : Fin m, ∑ i ∈ B a, ell (bagMean B k y a) (f θ (x i)) := by rfl

/-- Normalized within-bag prediction variation penalty
$\mathcal{R}(\theta) = \frac{1}{2 m k^2} \sum_{a=1}^m \sum_{i \in B_a} \sum_{j \in B_a}
(f_\theta(x_i) - f_\theta(x_j))^2$. -/
noncomputable def withinBagPenalty {Θ X : Type*} {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (f : Θ → X → ℝ) (x : Fin n → X) (θ : Θ) : ℝ :=
  ((2 : ℝ) * (m : ℝ) * (k : ℝ) ^ 2)⁻¹ *
    ∑ a : Fin m, ∑ i ∈ B a, ∑ j ∈ B a, (f θ (x i) - f θ (x j)) ^ 2

lemma withinBagPenalty_def {Θ X : Type*} {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (f : Θ → X → ℝ) (x : Fin n → X) :
    withinBagPenalty B k f x = fun θ ↦
      ((2 : ℝ) * (m : ℝ) * (k : ℝ) ^ 2)⁻¹ *
        ∑ a : Fin m, ∑ i ∈ B a, ∑ j ∈ B a, (f θ (x i) - f θ (x j)) ^ 2 := by rfl

@[simp, grind =]
lemma withinBagPenalty_apply {Θ X : Type*} {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (f : Θ → X → ℝ) (x : Fin n → X) (θ : Θ) :
    withinBagPenalty B k f x θ =
      ((2 : ℝ) * (m : ℝ) * (k : ℝ) ^ 2)⁻¹ *
        ∑ a : Fin m, ∑ i ∈ B a, ∑ j ∈ B a, (f θ (x i) - f θ (x j)) ^ 2 := by rfl

/-- Interpolating aggregate loss $\mathcal{L}_{\mathrm{int}}(\theta) =
\mathcal{L}_{\mathrm{bag}}(\theta) + \rho \mathcal{R}(\theta)$ controlled by regularization
parameter $\rho \in \mathbb{R}$. -/
noncomputable def interpolatingLoss {Θ X : Type*} {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (ell : ℝ → ℝ → ℝ) (y : Fin n → ℝ) (f : Θ → X → ℝ) (x : Fin n → X) (ρ : ℝ) (θ : Θ) : ℝ :=
  bagLevelLoss B k ell y f x θ + ρ * withinBagPenalty B k f x θ

lemma interpolatingLoss_def {Θ X : Type*} {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (ell : ℝ → ℝ → ℝ) (y : Fin n → ℝ) (f : Θ → X → ℝ) (x : Fin n → X) (ρ : ℝ) :
    interpolatingLoss B k ell y f x ρ = fun θ ↦
      bagLevelLoss B k ell y f x θ + ρ * withinBagPenalty B k f x θ := by rfl

@[simp, grind =]
lemma interpolatingLoss_apply {Θ X : Type*} {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (ell : ℝ → ℝ → ℝ) (y : Fin n → ℝ) (f : Θ → X → ℝ) (x : Fin n → X) (ρ : ℝ) (θ : Θ) :
    interpolatingLoss B k ell y f x ρ θ =
      bagLevelLoss B k ell y f x θ + ρ * withinBagPenalty B k f x θ := by rfl

/-- Quadratic scalar loss $\ell(a, b) = (a - b)^2$. -/
def sqLoss (a b : ℝ) : ℝ := (a - b) ^ 2

lemma sqLoss_def : sqLoss = fun a b : ℝ ↦ (a - b) ^ 2 := by rfl

@[simp, grind =]
lemma sqLoss_apply (a b : ℝ) : sqLoss a b = (a - b) ^ 2 := by rfl

end BaggingAndLosses

/-! ### Linear regression carriers and closed-form estimator matrices -/

section LinearEstimators

/-- Euclidean inner-product linear predictor $f_\theta(x) = \langle x, \theta \rangle$. -/
noncomputable def linearPredictor {d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪x, θ⟫_ℝ

lemma linearPredictor_def {d : ℕ} :
    linearPredictor (d := d) = fun θ x ↦ ⟪x, θ⟫_ℝ := by rfl

@[simp, grind =]
lemma linearPredictor_apply {d : ℕ} (θ x : EuclideanSpace ℝ (Fin d)) :
    linearPredictor θ x = ⟪x, θ⟫_ℝ := by rfl

/-- The $i$-th row of a design matrix $X \in \mathbb{R}^{n \times d}$ viewed in
`EuclideanSpace ℝ (Fin d)`. -/
def featureRow {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (X i)

lemma featureRow_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    featureRow X = fun i ↦ WithLp.toLp 2 (X i) := by rfl

@[simp, grind =]
lemma featureRow_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    featureRow X i = WithLp.toLp 2 (X i) := by rfl

/-- Average feature vector $\bar{x}_a = \frac{1}{k} \sum_{i \in B_a} x_i$ in bag $a$. -/
noncomputable def bagFeatureMean {m n d : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (a : Fin m) : EuclideanSpace ℝ (Fin d) :=
  (k : ℝ)⁻¹ • ∑ i ∈ B a, featureRow X i

lemma bagFeatureMean_def {m n d : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    bagFeatureMean B k X = fun a ↦ (k : ℝ)⁻¹ • ∑ i ∈ B a, featureRow X i := by rfl

@[simp, grind =]
lemma bagFeatureMean_apply {m n d : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (a : Fin m) :
    bagFeatureMean B k X a = (k : ℝ)⁻¹ • ∑ i ∈ B a, featureRow X i := by rfl

/-- Bagging incidence matrix $S \in \mathbb{R}^{m \times n}$ with entries
$S_{a, i} = k^{-1/2} \mathbf{1}_{i \in B_a}$. -/
noncomputable def baggingMatrix {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun a i ↦ if i ∈ B a then (Real.sqrt (k : ℝ))⁻¹ else 0

lemma baggingMatrix_def {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) :
    baggingMatrix B k = Matrix.of fun a i ↦ if i ∈ B a then (Real.sqrt (k : ℝ))⁻¹ else 0 := by
  rfl

@[simp, grind =]
lemma baggingMatrix_apply {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (a : Fin m) (i : Fin n) :
    baggingMatrix B k a i = if i ∈ B a then (Real.sqrt (k : ℝ))⁻¹ else 0 := by rfl

/-- Normal-equation weight matrix $E = \rho I_n + (1 - \rho) S^\top S \in \mathbb{R}^{n \times n}$
associated with regularization parameter $\rho$. -/
noncomputable def interpWeightMatrix {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) (ρ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ρ • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 - ρ) • ((baggingMatrix B k)ᵀ * baggingMatrix B k)

lemma interpWeightMatrix_def {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) (ρ : ℝ) :
    interpWeightMatrix B k ρ =
      ρ • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (1 - ρ) • ((baggingMatrix B k)ᵀ * baggingMatrix B k) := by rfl

/-- Within-bag residual projection matrix $\Lambda = \rho (I_n - S^\top S) \in
\mathbb{R}^{n \times n}$ governing estimator bias. -/
noncomputable def interpLambdaMatrix {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) (ρ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ρ • ((1 : Matrix (Fin n) (Fin n) ℝ) - (baggingMatrix B k)ᵀ * baggingMatrix B k)

lemma interpLambdaMatrix_def {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) (ρ : ℝ) :
    interpLambdaMatrix B k ρ =
      ρ • ((1 : Matrix (Fin n) (Fin n) ℝ) - (baggingMatrix B k)ᵀ * baggingMatrix B k) := by rfl

/-- Gain matrix $M = (X^\top E X)^{-1} X^\top \in \mathbb{R}^{d \times n}$ of the interpolating
least-squares estimator. -/
noncomputable def interpGainMatrix {m n d : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) (ρ : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  (Xᵀ * interpWeightMatrix B k ρ * X)⁻¹ * Xᵀ

lemma interpGainMatrix_def {m n d : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) (ρ : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    interpGainMatrix B k ρ X = (Xᵀ * interpWeightMatrix B k ρ * X)⁻¹ * Xᵀ := by rfl

/-- Linear response-to-parameter operator $B_{\mathrm{est}} = M S^\top S \in
\mathbb{R}^{d \times n}$ mapping individual responses $y$ to $\hat{\theta}_{\mathrm{int}}$. -/
noncomputable def interpEstimatorMatrix {m n d : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) (ρ : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  interpGainMatrix B k ρ X * (baggingMatrix B k)ᵀ * baggingMatrix B k

lemma interpEstimatorMatrix_def {m n d : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) (ρ : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    interpEstimatorMatrix B k ρ X =
      interpGainMatrix B k ρ X * (baggingMatrix B k)ᵀ * baggingMatrix B k := by rfl

/-- Closed-form interpolating linear regression estimator
$\hat{\theta}_{\mathrm{int}} = (X^\top E X)^{-1} X^\top S^\top S y \in \mathbb{R}^d$. -/
noncomputable def interpolatingEstimator {m n d : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (ρ : ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (interpEstimatorMatrix B k ρ X *ᵥ y)

lemma interpolatingEstimator_def {m n d : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) (ρ : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    interpolatingEstimator B k ρ X y = WithLp.toLp 2 (interpEstimatorMatrix B k ρ X *ᵥ y) := by
  rfl

@[simp, grind =]
lemma ofLp_interpolatingEstimator {m n d : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) (ρ : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    (interpolatingEstimator B k ρ X y).ofLp = interpEstimatorMatrix B k ρ X *ᵥ y := by rfl

/-- Bag-level least-squares estimator $\hat{\theta}_{\mathrm{bag}}$ corresponding to $\rho = 0$. -/
noncomputable def bagEstimator {m n d : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) : EuclideanSpace ℝ (Fin d) :=
  interpolatingEstimator B k 0 X y

lemma bagEstimator_def {m n d : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    bagEstimator B k X y = interpolatingEstimator B k 0 X y := by rfl

/-- Instance-level least-squares estimator $\hat{\theta}_{\mathrm{ins}}$ corresponding to
$\rho = 1$. -/
noncomputable def instanceEstimator {m n d : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) : EuclideanSpace ℝ (Fin d) :=
  interpolatingEstimator B k 1 X y

lemma instanceEstimator_def {m n d : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    instanceEstimator B k X y = interpolatingEstimator B k 1 X y := by rfl

end LinearEstimators

/-! ### Conditional prediction risk, bias, variance, and SNR -/

section ConditionalRisk

/-- Conditional mean $\mathbb{E}[\hat{\theta} \mid X = X_0]$ of an estimator
$\mathrm{est}(X_0, \eta)$ integrated over the response-noise law $\mu_\eta$. -/
noncomputable def conditionalMean {α : Type*} [MeasurableSpace α] {n d : ℕ}
    (est : Matrix (Fin n) (Fin d) ℝ → α → EuclideanSpace ℝ (Fin d))
    (μη : Measure α) (X₀ : Matrix (Fin n) (Fin d) ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∫ u, est X₀ u ∂μη

lemma conditionalMean_def {α : Type*} [MeasurableSpace α] {n d : ℕ}
    (est : Matrix (Fin n) (Fin d) ℝ → α → EuclideanSpace ℝ (Fin d))
    (μη : Measure α) (X₀ : Matrix (Fin n) (Fin d) ℝ) :
    conditionalMean est μη X₀ = ∫ u, est X₀ u ∂μη := by rfl

/-- Conditional prediction risk $\mathsf{Risk}_X(\hat{\theta}) =
\mathbb{E}[\|\hat{\theta} - \theta_0\|_2^2 \mid X = X_0]$ given design matrix $X_0$. -/
noncomputable def conditionalRisk {α : Type*} [MeasurableSpace α] {n d : ℕ}
    (est : Matrix (Fin n) (Fin d) ℝ → α → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (μη : Measure α) (X₀ : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  ∫ u, ‖est X₀ u - θ₀‖ ^ 2 ∂μη

lemma conditionalRisk_def {α : Type*} [MeasurableSpace α] {n d : ℕ}
    (est : Matrix (Fin n) (Fin d) ℝ → α → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (μη : Measure α) (X₀ : Matrix (Fin n) (Fin d) ℝ) :
    conditionalRisk est θ₀ μη X₀ = ∫ u, ‖est X₀ u - θ₀‖ ^ 2 ∂μη := by rfl

/-- Conditional squared bias $\mathsf{Bias}_X(\hat{\theta}) =
\|\theta_0 - \mathbb{E}[\hat{\theta} \mid X = X_0]\|_2^2$ given design matrix $X_0$. -/
noncomputable def conditionalBias {α : Type*} [MeasurableSpace α] {n d : ℕ}
    (est : Matrix (Fin n) (Fin d) ℝ → α → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (μη : Measure α) (X₀ : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  ‖θ₀ - conditionalMean est μη X₀‖ ^ 2

lemma conditionalBias_def {α : Type*} [MeasurableSpace α] {n d : ℕ}
    (est : Matrix (Fin n) (Fin d) ℝ → α → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (μη : Measure α) (X₀ : Matrix (Fin n) (Fin d) ℝ) :
    conditionalBias est θ₀ μη X₀ = ‖θ₀ - conditionalMean est μη X₀‖ ^ 2 := by rfl

/-- Conditional variance $\mathsf{Var}_X(\hat{\theta}) =
\mathbb{E}[\|\hat{\theta} - \mathbb{E}[\hat{\theta} \mid X = X_0]\|_2^2 \mid X = X_0]$ given design
matrix $X_0$. -/
noncomputable def conditionalVar {α : Type*} [MeasurableSpace α] {n d : ℕ}
    (est : Matrix (Fin n) (Fin d) ℝ → α → EuclideanSpace ℝ (Fin d))
    (μη : Measure α) (X₀ : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  ∫ u, ‖est X₀ u - conditionalMean est μη X₀‖ ^ 2 ∂μη

lemma conditionalVar_def {α : Type*} [MeasurableSpace α] {n d : ℕ}
    (est : Matrix (Fin n) (Fin d) ℝ → α → EuclideanSpace ℝ (Fin d))
    (μη : Measure α) (X₀ : Matrix (Fin n) (Fin d) ℝ) :
    conditionalVar est μη X₀ = ∫ u, ‖est X₀ u - conditionalMean est μη X₀‖ ^ 2 ∂μη := by rfl

/-- Signal-to-noise ratio $\mathrm{SNR} = \|\theta_0\|_2^2 / \sigma^2$ of a linear regression model
with true parameter $\theta_0$ and noise standard deviation $\sigma$. -/
noncomputable def modelSNR {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) : ℝ :=
  ‖θ₀‖ ^ 2 / σ ^ 2

lemma modelSNR_def {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    modelSNR θ₀ σ = ‖θ₀‖ ^ 2 / σ ^ 2 := by rfl

@[simp, grind =]
lemma modelSNR_apply {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    modelSNR θ₀ σ = ‖θ₀‖ ^ 2 / σ ^ 2 := by rfl

end ConditionalRisk

/-! ### Proportional asymptotic setting and fixed-point characterizations -/

section AsymptoticSetting

/-- Proportional high-dimensional asymptotic regime (`\label{ass:asymp}`): dimensions
$d_r \to \infty$ and $n_r > 0$ grow in fixed proportion $n_r / d_r \to \psi$ with $\psi > 1$, bag
size $k \ge 1$ is fixed, and the true parameter norms satisfy
$\lim_{r \to \infty} \|\theta_{0,r}\|_2 = 1$. -/
def IsProportionalAsymptoticRegime (d n : ℕ → ℕ) (k : ℕ) (ψ : ℝ)
    (θ₀ : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d r))) : Prop :=
  0 < k ∧ 1 < ψ ∧ (∀ r, 0 < d r) ∧ (∀ r, 0 < n r) ∧
    Tendsto d atTop atTop ∧
    Tendsto (fun r ↦ (n r : ℝ) / (d r : ℝ)) atTop (𝓝 ψ) ∧
    Tendsto (fun r ↦ ‖θ₀ r‖) atTop (𝓝 1)

lemma isProportionalAsymptoticRegime_def (d n : ℕ → ℕ) (k : ℕ) (ψ : ℝ)
    (θ₀ : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d r))) :
    IsProportionalAsymptoticRegime d n k ψ θ₀ =
      (0 < k ∧ 1 < ψ ∧ (∀ r, 0 < d r) ∧ (∀ r, 0 < n r) ∧
        Tendsto d atTop atTop ∧
        Tendsto (fun r ↦ (n r : ℝ) / (d r : ℝ)) atTop (𝓝 ψ) ∧
        Tendsto (fun r ↦ ‖θ₀ r‖) atTop (𝓝 1)) := by rfl

@[simp, grind =]
lemma isProportionalAsymptoticRegime_iff (d n : ℕ → ℕ) (k : ℕ) (ψ : ℝ)
    (θ₀ : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d r))) :
    IsProportionalAsymptoticRegime d n k ψ θ₀ ↔
      0 < k ∧ 1 < ψ ∧ (∀ r, 0 < d r) ∧ (∀ r, 0 < n r) ∧
        Tendsto d atTop atTop ∧
        Tendsto (fun r ↦ (n r : ℝ) / (d r : ℝ)) atTop (𝓝 ψ) ∧
        Tendsto (fun r ↦ ‖θ₀ r‖) atTop (𝓝 1) := by rfl

/-- Fixed-point relation for the asymptotic bias parameter $\alpha_* \in (0, 1)$:
$\rho + \frac{\psi}{k(1 - \alpha_*)} - 1 = \frac{\psi}{k \alpha_*} \rho (k - 1)$ with
$\alpha_* \ge 0$ and $\alpha_* \neq 0, 1$. -/
def IsBiasFixedPoint (ψ : ℝ) (k : ℕ) (ρ α : ℝ) : Prop :=
  0 < α ∧ α < 1 ∧
    ρ + ψ / ((k : ℝ) * (1 - α)) - 1 = ψ / ((k : ℝ) * α) * ρ * ((k : ℝ) - 1)

lemma isBiasFixedPoint_def (ψ : ℝ) (k : ℕ) (ρ α : ℝ) :
    IsBiasFixedPoint ψ k ρ α =
      (0 < α ∧ α < 1 ∧
        ρ + ψ / ((k : ℝ) * (1 - α)) - 1 = ψ / ((k : ℝ) * α) * ρ * ((k : ℝ) - 1)) := by rfl

@[simp, grind =]
lemma isBiasFixedPoint_iff (ψ : ℝ) (k : ℕ) (ρ α : ℝ) :
    IsBiasFixedPoint ψ k ρ α ↔
      0 < α ∧ α < 1 ∧
        ρ + ψ / ((k : ℝ) * (1 - α)) - 1 = ψ / ((k : ℝ) * α) * ρ * ((k : ℝ) - 1) := by rfl

/-- Asymptotic squared-bias formula (`\label{eq:bias}`) evaluated at $\alpha_*$:
$\alpha_*^2 + \frac{\alpha_*^2}{\frac{(k - 1)\psi}{k^2 (1 - \alpha_*)^2}
- (\frac{\alpha_*}{1 - \alpha_*})^2 \frac{1}{k} - \frac{k - 1}{k}}$. -/
noncomputable def asymptoticBiasFormula (ψ : ℝ) (k : ℕ) (α : ℝ) : ℝ :=
  α ^ 2 +
    α ^ 2 /
      ((((k : ℝ) - 1) * ψ) / ((k : ℝ) ^ 2 * (1 - α) ^ 2) -
        (α / (1 - α)) ^ 2 * (1 / (k : ℝ)) -
        ((k : ℝ) - 1) / (k : ℝ))

lemma asymptoticBiasFormula_def (ψ : ℝ) (k : ℕ) (α : ℝ) :
    asymptoticBiasFormula ψ k α =
      α ^ 2 +
        α ^ 2 /
          ((((k : ℝ) - 1) * ψ) / ((k : ℝ) ^ 2 * (1 - α) ^ 2) -
            (α / (1 - α)) ^ 2 * (1 / (k : ℝ)) -
            ((k : ℝ) - 1) / (k : ℝ)) := by rfl

/-- Fixed-point system in $(v, u)$ with $u > 0$ governing asymptotic estimator variance:
$\frac{\psi}{1 + u} + \frac{\rho \psi (k - 1)}{\rho + u} = k$ and
$\frac{\psi (1 + v)}{(1 + u)^2} + \frac{\rho^2 \psi (k - 1)}{(\rho + u)^2} = k$. -/
def IsVarFixedPoint (ψ : ℝ) (k : ℕ) (ρ v u : ℝ) : Prop :=
  0 < u ∧
    ψ / (1 + u) + ρ * ψ * ((k : ℝ) - 1) / (ρ + u) = (k : ℝ) ∧
    ψ * (1 + v) / (1 + u) ^ 2 + ρ ^ 2 * ψ * ((k : ℝ) - 1) / (ρ + u) ^ 2 = (k : ℝ)

lemma isVarFixedPoint_def (ψ : ℝ) (k : ℕ) (ρ v u : ℝ) :
    IsVarFixedPoint ψ k ρ v u =
      (0 < u ∧
        ψ / (1 + u) + ρ * ψ * ((k : ℝ) - 1) / (ρ + u) = (k : ℝ) ∧
        ψ * (1 + v) / (1 + u) ^ 2 + ρ ^ 2 * ψ * ((k : ℝ) - 1) / (ρ + u) ^ 2 = (k : ℝ)) := by rfl

@[simp, grind =]
lemma isVarFixedPoint_iff (ψ : ℝ) (k : ℕ) (ρ v u : ℝ) :
    IsVarFixedPoint ψ k ρ v u ↔
      0 < u ∧
        ψ / (1 + u) + ρ * ψ * ((k : ℝ) - 1) / (ρ + u) = (k : ℝ) ∧
        ψ * (1 + v) / (1 + u) ^ 2 + ρ ^ 2 * ψ * ((k : ℝ) - 1) / (ρ + u) ^ 2 = (k : ℝ) := by
  rfl

/-- Asymptotic variance formula (`\label{eq:var}`) $\sigma^2 / v_*$. -/
noncomputable def asymptoticVarFormula (σ v : ℝ) : ℝ :=
  σ ^ 2 / v

lemma asymptoticVarFormula_def (σ v : ℝ) : asymptoticVarFormula σ v = σ ^ 2 / v := by rfl

@[simp, grind =]
lemma asymptoticVarFormula_apply (σ v : ℝ) : asymptoticVarFormula σ v = σ ^ 2 / v := by rfl

end AsymptoticSetting

/-! ### Label differential privacy and privatized aggregate mechanism -/

section LabelDifferentialPrivacy

/-- Two $n$-sample feature-response datasets $D, D' : \mathrm{Fin}\,n \to X \times Y$ are
label-adjacent if they have identical feature vectors on all $n$ records and agree on the labels of
all records outside at most one index. -/
def LabelAdjacent {X Y : Type*} {n : ℕ} (D D' : Fin n → X × Y) : Prop :=
  (∀ i : Fin n, (D i).1 = (D' i).1) ∧
    AdjacentDatasets (fun i ↦ (D i).2) (fun i ↦ (D' i).2)

lemma labelAdjacent_def {X Y : Type*} {n : ℕ} (D D' : Fin n → X × Y) :
    LabelAdjacent D D' =
      ((∀ i : Fin n, (D i).1 = (D' i).1) ∧
        AdjacentDatasets (fun i ↦ (D i).2) (fun i ↦ (D' i).2)) := by rfl

@[simp, grind =]
lemma labelAdjacent_iff {X Y : Type*} {n : ℕ} (D D' : Fin n → X × Y) :
    LabelAdjacent D D' ↔
      (∀ i : Fin n, (D i).1 = (D' i).1) ∧
        AdjacentDatasets (fun i ↦ (D i).2) (fun i ↦ (D' i).2) := by rfl

/-- A randomized mechanism $\mathcal{M} : (\mathrm{Fin}\,n \to X \times Y) \to \mathrm{Measure}\,O$
is $\varepsilon$-label differentially private (`Definition 4.1`) if every output distribution has
finite total mass and for any two label-adjacent datasets $D, D'$ and any subset $S \subseteq O$,
$\mathbb{P}[\mathcal{M}(D) \in S] \le e^\varepsilon \mathbb{P}[\mathcal{M}(D') \in S]$. -/
def IsLabelDP {X Y O : Type*} [MeasurableSpace O] {n : ℕ}
    (M : (Fin n → X × Y) → Measure O) (ε : ℝ) : Prop :=
  (∀ D, IsFiniteMeasure (M D)) ∧
    ∀ D D' : Fin n → X × Y, LabelAdjacent D D' →
      ∀ S : Set O, (M D).real S ≤ Real.exp ε * (M D').real S

lemma isLabelDP_def {X Y O : Type*} [MeasurableSpace O] {n : ℕ}
    (M : (Fin n → X × Y) → Measure O) (ε : ℝ) :
    IsLabelDP M ε =
      ((∀ D, IsFiniteMeasure (M D)) ∧
        ∀ D D' : Fin n → X × Y, LabelAdjacent D D' →
          ∀ S : Set O, (M D).real S ≤ Real.exp ε * (M D').real S) := by rfl

@[simp, grind =]
lemma isLabelDP_iff {X Y O : Type*} [MeasurableSpace O] {n : ℕ}
    (M : (Fin n → X × Y) → Measure O) (ε : ℝ) :
    IsLabelDP M ε ↔
      (∀ D, IsFiniteMeasure (M D)) ∧
        ∀ D D' : Fin n → X × Y, LabelAdjacent D D' →
          ∀ S : Set O, (M D).real S ≤ Real.exp ε * (M D').real S := by rfl

/-- Symmetric response truncation `clipResponse L u = max (min u L) (-L)` to $[-L, L]$. -/
def clipResponse (L u : ℝ) : ℝ :=
  max (min u L) (-L)

lemma clipResponse_def (L u : ℝ) : clipResponse L u = max (min u L) (-L) := by rfl

@[simp, grind =]
lemma clipResponse_apply (L u : ℝ) : clipResponse L u = max (min u L) (-L) := by rfl

/-- Truncation threshold $C \sqrt{\log n}$ used in `\label{alg:label-DP}`. -/
noncomputable def dpTruncationLevel (C : ℝ) (n : ℕ) : ℝ :=
  C * Real.sqrt (Real.log (n : ℝ))

lemma dpTruncationLevel_def (C : ℝ) (n : ℕ) :
    dpTruncationLevel C n = C * Real.sqrt (Real.log (n : ℝ)) := by rfl

@[simp, grind =]
lemma dpTruncationLevel_apply (C : ℝ) (n : ℕ) :
    dpTruncationLevel C n = C * Real.sqrt (Real.log (n : ℝ)) := by rfl

/-- Bag-averaged clipped responses $\bar{y}_a^c = \frac{1}{k} \sum_{i \in B_a} y_i^c$ with
$y_i^c = \mathrm{clipResponse}(C \sqrt{\log n}, y_i)$. -/
noncomputable def clippedBagMean {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) (C : ℝ)
    (y : Fin n → ℝ) (a : Fin m) : ℝ :=
  bagMean B k (fun i ↦ clipResponse (dpTruncationLevel C n) (y i)) a

lemma clippedBagMean_def {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) (C : ℝ)
    (y : Fin n → ℝ) :
    clippedBagMean B k C y =
      bagMean B k (fun i ↦ clipResponse (dpTruncationLevel C n) (y i)) := by rfl

@[simp, grind =]
lemma clippedBagMean_apply {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) (C : ℝ)
    (y : Fin n → ℝ) (a : Fin m) :
    clippedBagMean B k C y a =
      bagMean B k (fun i ↦ clipResponse (dpTruncationLevel C n) (y i)) a := by rfl

/-- Laplace scale parameter $b = \frac{C \sqrt{\log n}}{k \varepsilon}$ specified in
`\label{alg:label-DP}`. -/
noncomputable def dpLaplaceScale (C : ℝ) (n k : ℕ) (ε : ℝ) : ℝ :=
  dpTruncationLevel C n / ((k : ℝ) * ε)

lemma dpLaplaceScale_def (C : ℝ) (n k : ℕ) (ε : ℝ) :
    dpLaplaceScale C n k ε = dpTruncationLevel C n / ((k : ℝ) * ε) := by rfl

@[simp, grind =]
lemma dpLaplaceScale_apply (C : ℝ) (n k : ℕ) (ε : ℝ) :
    dpLaplaceScale C n k ε = dpTruncationLevel C n / ((k : ℝ) * ε) := by rfl

/-- Output measure on $\mathbb{R}^m$ of `\label{alg:label-DP}` adding independent
$\mathrm{Laplace}\bigl(\frac{C \sqrt{\log n}}{k \varepsilon}\bigr)$ noise to the clipped bag means
$\bar{y}_a^c$. -/
noncomputable def labelDPMechanism {X : Type*} {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (C ε : ℝ) (D : Fin n → X × ℝ) : Measure (Fin m → ℝ) :=
  laplacePiMeasure (clippedBagMean B k C (fun i ↦ (D i).2)) (dpLaplaceScale C n k ε)

lemma labelDPMechanism_def {X : Type*} {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (C ε : ℝ) (D : Fin n → X × ℝ) :
    labelDPMechanism B k C ε D =
      laplacePiMeasure (clippedBagMean B k C (fun i ↦ (D i).2)) (dpLaplaceScale C n k ε) := by rfl

/-- Sensitivity-calibrated Laplace mechanism on $\mathbb{R}^m$ using scale
$2 \cdot \frac{C \sqrt{\log n}}{k \varepsilon}$ matching the symmetric clipping diameter
$2 C \sqrt{\log n}$ of $[-C \sqrt{\log n}, C \sqrt{\log n}]$. -/
noncomputable def calibratedLabelDPMechanism {X : Type*} {m n : ℕ}
    (B : Fin m → Finset (Fin n)) (k : ℕ) (C ε : ℝ) (D : Fin n → X × ℝ) : Measure (Fin m → ℝ) :=
  laplacePiMeasure (clippedBagMean B k C (fun i ↦ (D i).2)) (2 * dpLaplaceScale C n k ε)

lemma calibratedLabelDPMechanism_def {X : Type*} {m n : ℕ}
    (B : Fin m → Finset (Fin n)) (k : ℕ) (C ε : ℝ) (D : Fin n → X × ℝ) :
    calibratedLabelDPMechanism B k C ε D =
      laplacePiMeasure (clippedBagMean B k C (fun i ↦ (D i).2)) (2 * dpLaplaceScale C n k ε) := by
  rfl

/-- Interpolating linear estimator $\hat{\theta}_{\mathrm{int}}$ computed from privatized aggregate
bag responses $\tilde{y} \in \mathbb{R}^m$:
$\hat{\theta}_{\mathrm{int}} = (M S^\top) (\sqrt{k} \tilde{y})$. -/
noncomputable def dpInterpolatingEstimator {m n d : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (ρ : ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (yTilde : Fin m → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2
    ((interpGainMatrix B k ρ X * (baggingMatrix B k)ᵀ) *ᵥ (Real.sqrt (k : ℝ) • yTilde))

lemma dpInterpolatingEstimator_def {m n d : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) (ρ : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (yTilde : Fin m → ℝ) :
    dpInterpolatingEstimator B k ρ X yTilde =
      WithLp.toLp 2
        ((interpGainMatrix B k ρ X * (baggingMatrix B k)ᵀ) *ᵥ
          (Real.sqrt (k : ℝ) • yTilde)) := by rfl

@[simp, grind =]
lemma ofLp_dpInterpolatingEstimator {m n d : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) (ρ : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (yTilde : Fin m → ℝ) :
    (dpInterpolatingEstimator B k ρ X yTilde).ofLp =
      (interpGainMatrix B k ρ X * (baggingMatrix B k)ᵀ) *ᵥ (Real.sqrt (k : ℝ) • yTilde) := by rfl

end LabelDifferentialPrivacy

end Papers.arxiv_2401_11081
