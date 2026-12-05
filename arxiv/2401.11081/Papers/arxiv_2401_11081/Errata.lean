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

public import Papers.arxiv_2401_11081.Defs
import Papers.arxiv_2401_11081.Regularization

/-!
# Source Discrepancy Counterexamples

This module formalizes genuine-carrier counterexamples under standard Lean axioms for the two
compiled source discrepancies in `arXiv:2401.11081v1` (`ICLR.tex`):

1. **Normalization factor in Equation (3) (`\label{eq:regularization}`, Lemma 2.1)**:
   The literal display in Equation (3), formalized as `literalEq3Penalty`, has prefactor
   $k^{-1}$ rather than $(2 m k^2)^{-1}$ (`withinBagPenalty`), inflating the penalty by a factor
   of $2 m k$ (`literalEq3Penalty_eq_mul_withinBagPenalty`). On any uniform bag partition with
   $m, k > 0$ and positive within-bag prediction variation, Equation (3) strictly overestimates
   $\mathcal{L}_{\mathrm{ins}}(\theta) - \mathcal{L}_{\mathrm{bag}}(\theta)$
   (`instanceLevelLoss_lt_bagLevelLoss_add_literalEq3Penalty`), witnessed concretely by a
   non-degenerate linear-regression instance on `EuclideanSpace ℝ (Fin 1)` with $m = 2$, $k = 2$,
   $n = 4$ (`exists_counterexample_literalEq3Penalty`).
2. **Unclipped mean typo and symmetric clipping sensitivity in Algorithm 1
   (`\label{alg:label-DP}`) and Lemma 4.2 (`\label{lem:privacy}`)**:
   Reading line 328 of Algorithm 1 literally with unclipped bag means
   (`unclippedLabelDPMechanism`) fails `IsLabelDP ... ε` for every $C > 0$ and $\varepsilon > 0$
   (`not_isLabelDP_unclippedLabelDPMechanism`). Moreover, even after substituting the clipped
   responses $y_i^c \in [-C \sqrt{\log n}, C \sqrt{\log n}]$ (`labelDPMechanism`), symmetric
   clipping has $\ell_1$-sensitivity $\frac{2 C \sqrt{\log n}}{k}$ rather than
   $\frac{C \sqrt{\log n}}{k}$, so `labelDPMechanism` fails `IsLabelDP ... ε` for every
   $C > 0$ and $\varepsilon > 0$ on `canonicalBagPartition 1 2`
   (`not_isLabelDP_labelDPMechanism`).

## Main declarations

* `Papers.«arxiv-2401.11081».literalEq3Penalty`
* `Papers.«arxiv-2401.11081».literalEq3Penalty_eq_mul_withinBagPenalty`
* `Papers.«arxiv-2401.11081».withinBagPenalty_lt_literalEq3Penalty`
* `Papers.«arxiv-2401.11081».instanceLevelLoss_lt_bagLevelLoss_add_literalEq3Penalty`
* `Papers.«arxiv-2401.11081».exists_counterexample_literalEq3Penalty`
* `Papers.«arxiv-2401.11081».unclippedLabelDPMechanism`
* `Papers.«arxiv-2401.11081».not_isLabelDP_unclippedLabelDPMechanism`
* `Papers.«arxiv-2401.11081».not_isLabelDP_labelDPMechanism`

## Source correspondence

* `ICLR.tex` (`arXiv:2401.11081v1`):
  Equation (3) (`\label{eq:regularization}`, lines 165–167),
  Lemma 2.1 (`\label{lem:regularization}`, lines 159–168, 379–413),
  Algorithm 1 (`\label{alg:label-DP}`, lines 321–331),
  Lemma 4.2 (`\label{lem:privacy}`, lines 341–343, 445–455).
-/

public section

namespace Papers.arxiv_2401_11081

open InformationTheory MeasureTheory Set
open scoped BigOperators InnerProductSpace

/-! ### Discrepancy 1: Equation (3) normalization factor in Lemma 2.1 -/

section RegularizationFactorErratum

/-- Literal display penalty from Equation (3) (`\label{eq:regularization}`, `ICLR.tex:165-167`),
$\mathcal{R}_{\mathrm{eq3}}(\theta) = \frac{1}{k} \sum_{a=1}^m \sum_{i \in B_a} \sum_{j \in B_a}
(f_\theta(x_i) - f_\theta(x_j))^2$, omitting the factor $(2 m k)^{-1}$ required for
Lemma 2.1. -/
noncomputable def literalEq3Penalty {Θ X : Type*} {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (f : Θ → X → ℝ) (x : Fin n → X) (θ : Θ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ a : Fin m, ∑ i ∈ B a, ∑ j ∈ B a, (f θ (x i) - f θ (x j)) ^ 2

lemma literalEq3Penalty_def {Θ X : Type*} {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (f : Θ → X → ℝ) (x : Fin n → X) :
    literalEq3Penalty B k f x = fun θ ↦
      (k : ℝ)⁻¹ * ∑ a : Fin m, ∑ i ∈ B a, ∑ j ∈ B a, (f θ (x i) - f θ (x j)) ^ 2 := by rfl

@[simp, grind =]
lemma literalEq3Penalty_apply {Θ X : Type*} {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (f : Θ → X → ℝ) (x : Fin n → X) (θ : Θ) :
    literalEq3Penalty B k f x θ =
      (k : ℝ)⁻¹ * ∑ a : Fin m, ∑ i ∈ B a, ∑ j ∈ B a, (f θ (x i) - f θ (x j)) ^ 2 := by rfl

/-- Exact algebraic scaling relation between `literalEq3Penalty` and the repaired
`withinBagPenalty`: for $m > 0$ and $k > 0$, $\mathcal{R}_{\mathrm{eq3}}(\theta) =
2 m k \cdot \mathcal{R}(\theta)$. -/
theorem literalEq3Penalty_eq_mul_withinBagPenalty {Θ X : Type*} {m n : ℕ}
    (B : Fin m → Finset (Fin n)) (k : ℕ) (f : Θ → X → ℝ) (x : Fin n → X) (θ : Θ)
    (hm : 0 < m) (hk : 0 < k) :
    literalEq3Penalty B k f x θ =
      2 * (m : ℝ) * (k : ℝ) * withinBagPenalty B k f x θ := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [literalEq3Penalty_apply, withinBagPenalty_apply]
  field_simp [hm0, hk0]

/-- Whenever $m > 0$, $k > 0$, and `withinBagPenalty` is strictly positive, the literal Equation
(3) penalty strictly exceeds `withinBagPenalty`. -/
theorem withinBagPenalty_lt_literalEq3Penalty {Θ X : Type*} {m n : ℕ}
    (B : Fin m → Finset (Fin n)) (k : ℕ) (f : Θ → X → ℝ) (x : Fin n → X) (θ : Θ)
    (hm : 0 < m) (hk : 0 < k) (hpos : 0 < withinBagPenalty B k f x θ) :
    withinBagPenalty B k f x θ < literalEq3Penalty B k f x θ := by
  rw [literalEq3Penalty_eq_mul_withinBagPenalty B k f x θ hm hk]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hfactor : (1 : ℝ) < 2 * (m : ℝ) * (k : ℝ) := by nlinarith
  nlinarith

/-- Whenever $m > 0$, $k > 0$, every bag has cardinality $k$, and `withinBagPenalty` is strictly
positive, the quadratic instance-level loss is strictly smaller than the sum of the bag-level loss
and `literalEq3Penalty`. -/
theorem instanceLevelLoss_lt_bagLevelLoss_add_literalEq3Penalty {Θ X : Type*} {m n : ℕ}
    (B : Fin m → Finset (Fin n)) (k : ℕ) (y : Fin n → ℝ) (f : Θ → X → ℝ) (x : Fin n → X)
    (θ : Θ) (hm : 0 < m) (hk : 0 < k) (hcard : ∀ a : Fin m, (B a).card = k)
    (hpos : 0 < withinBagPenalty B k f x θ) :
    instanceLevelLoss B k sqLoss y f x θ <
      bagLevelLoss B k sqLoss y f x θ + literalEq3Penalty B k f x θ := by
  rw [instanceLevelLoss_sqLoss_eq_add_withinBagPenalty B k y f x θ hm hk hcard]
  linarith [withinBagPenalty_lt_literalEq3Penalty B k f x θ hm hk hpos]

/-- Concrete non-degenerate linear-regression counterexample on `EuclideanSpace ℝ (Fin 1)` with
$m = 2$, $k = 2$, $n = 4$ (`canonicalBagPartition 2 2`) and nonzero parameter $\theta \neq 0$,
showing that `literalEq3Penalty` fails Lemma 2.1 while the repaired `withinBagPenalty` satisfies
it exactly. -/
theorem exists_counterexample_literalEq3Penalty :
    ∃ (θ : EuclideanSpace ℝ (Fin 1)) (x : Fin 4 → EuclideanSpace ℝ (Fin 1))
      (y : Fin 4 → ℝ),
      θ ≠ 0 ∧
      IsBagPartition (canonicalBagPartition 2 2) 2 ∧
      instanceLevelLoss (canonicalBagPartition 2 2) 2 sqLoss y linearPredictor x θ =
        bagLevelLoss (canonicalBagPartition 2 2) 2 sqLoss y linearPredictor x θ +
          withinBagPenalty (canonicalBagPartition 2 2) 2 linearPredictor x θ ∧
      instanceLevelLoss (canonicalBagPartition 2 2) 2 sqLoss y linearPredictor x θ ≠
        bagLevelLoss (canonicalBagPartition 2 2) 2 sqLoss y linearPredictor x θ +
          literalEq3Penalty (canonicalBagPartition 2 2) 2 linearPredictor x θ := by
  let θ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let x : Fin 4 → EuclideanSpace ℝ (Fin 1) := fun i ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (i.val : ℝ))
  let y : Fin 4 → ℝ := fun i ↦ (i.val : ℝ) + 1
  have hθ : θ ≠ 0 := by
    intro hzero
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hzero
    simp [θ] at h0
  have hpart : IsBagPartition (canonicalBagPartition 2 2) 2 :=
    isBagPartition_canonicalBagPartition 2 2
  have heq :
      instanceLevelLoss (canonicalBagPartition 2 2) 2 sqLoss y linearPredictor x θ =
        bagLevelLoss (canonicalBagPartition 2 2) 2 sqLoss y linearPredictor x θ +
          withinBagPenalty (canonicalBagPartition 2 2) 2 linearPredictor x θ :=
    instanceLevelLoss_sqLoss_eq_add_withinBagPenalty (canonicalBagPartition 2 2) 2 y
      linearPredictor x θ (by decide) (by decide) hpart.card_eq
  have h0mem : (0 : Fin 4) ∈ canonicalBagPartition 2 2 0 := by
    rw [mem_canonicalBagPartition_iff]
    decide
  have h1mem : (1 : Fin 4) ∈ canonicalBagPartition 2 2 0 := by
    rw [mem_canonicalBagPartition_iff]
    decide
  have hterm :
      (linearPredictor θ (x 0) - linearPredictor θ (x 1)) ^ 2 = 1 := by
    simp only [linearPredictor_apply, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
      conj_trivial, x, θ]
    norm_num
  have hinner :
      1 ≤ ∑ j ∈ canonicalBagPartition 2 2 0,
        (linearPredictor θ (x 0) - linearPredictor θ (x j)) ^ 2 := by
    have hle :
        (linearPredictor θ (x 0) - linearPredictor θ (x 1)) ^ 2 ≤
          ∑ j ∈ canonicalBagPartition 2 2 0,
            (linearPredictor θ (x 0) - linearPredictor θ (x j)) ^ 2 :=
      Finset.single_le_sum
        (f := fun j ↦ (linearPredictor θ (x 0) - linearPredictor θ (x j)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) h1mem
    linarith [hterm, hle]
  have hbag0 :
      1 ≤ ∑ i ∈ canonicalBagPartition 2 2 0, ∑ j ∈ canonicalBagPartition 2 2 0,
        (linearPredictor θ (x i) - linearPredictor θ (x j)) ^ 2 := by
    have hle :
        ∑ j ∈ canonicalBagPartition 2 2 0,
            (linearPredictor θ (x 0) - linearPredictor θ (x j)) ^ 2 ≤
          ∑ i ∈ canonicalBagPartition 2 2 0, ∑ j ∈ canonicalBagPartition 2 2 0,
            (linearPredictor θ (x i) - linearPredictor θ (x j)) ^ 2 :=
      Finset.single_le_sum
        (f := fun i ↦ ∑ j ∈ canonicalBagPartition 2 2 0,
          (linearPredictor θ (x i) - linearPredictor θ (x j)) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h0mem
    linarith [hinner, hle]
  have hsum :
      1 ≤ ∑ a : Fin 2, ∑ i ∈ canonicalBagPartition 2 2 a,
        ∑ j ∈ canonicalBagPartition 2 2 a,
          (linearPredictor θ (x i) - linearPredictor θ (x j)) ^ 2 := by
    have hle :
        ∑ i ∈ canonicalBagPartition 2 2 0, ∑ j ∈ canonicalBagPartition 2 2 0,
            (linearPredictor θ (x i) - linearPredictor θ (x j)) ^ 2 ≤
          ∑ a : Fin 2, ∑ i ∈ canonicalBagPartition 2 2 a,
            ∑ j ∈ canonicalBagPartition 2 2 a,
              (linearPredictor θ (x i) - linearPredictor θ (x j)) ^ 2 :=
      Finset.single_le_sum
        (f := fun a ↦ ∑ i ∈ canonicalBagPartition 2 2 a,
          ∑ j ∈ canonicalBagPartition 2 2 a,
            (linearPredictor θ (x i) - linearPredictor θ (x j)) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ (0 : Fin 2))
    linarith [hbag0, hle]
  have hpos : 0 < withinBagPenalty (canonicalBagPartition 2 2) 2 linearPredictor x θ := by
    rw [withinBagPenalty_apply]
    have hcoeff : (0 : ℝ) < ((2 : ℝ) * (2 : ℝ) * (2 : ℝ) ^ 2)⁻¹ := by norm_num
    nlinarith
  have hlt :=
    instanceLevelLoss_lt_bagLevelLoss_add_literalEq3Penalty (canonicalBagPartition 2 2) 2 y
      linearPredictor x θ (by decide) (by decide) hpart.card_eq hpos
  exact ⟨θ, x, y, hθ, hpart, heq, hlt.ne⟩

end RegularizationFactorErratum

/-! ### Discrepancy 2: Unclipped bag means and factor-of-2 clipping sensitivity in Algorithm 1 -/

section LabelDifferentialPrivacyErrata

/-- Literal unclipped reading of Algorithm 1 line 328 (`\label{alg:label-DP}`,
`ICLR.tex:328-329`), adding `Laplace(dpLaplaceScale C n k ε)` noise to the unclipped bag means
`bagMean B k (fun i ↦ (D i).2)` instead of the clipped bag means `clippedBagMean`. -/
noncomputable def unclippedLabelDPMechanism {X : Type*} {m n : ℕ} (B : Fin m → Finset (Fin n))
    (k : ℕ) (C ε : ℝ) (D : Fin n → X × ℝ) : Measure (Fin m → ℝ) :=
  laplacePiMeasure (bagMean B k (fun i ↦ (D i).2)) (dpLaplaceScale C n k ε)

lemma unclippedLabelDPMechanism_def {X : Type*} {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (C ε : ℝ) (D : Fin n → X × ℝ) :
    unclippedLabelDPMechanism B k C ε D =
      laplacePiMeasure (bagMean B k (fun i ↦ (D i).2)) (dpLaplaceScale C n k ε) := by rfl

@[simp, grind =]
lemma unclippedLabelDPMechanism_apply {X : Type*} {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ)
    (C ε : ℝ) (D : Fin n → X × ℝ) :
    unclippedLabelDPMechanism B k C ε D =
      laplacePiMeasure (bagMean B k (fun i ↦ (D i).2)) (dpLaplaceScale C n k ε) := by rfl

private lemma canonicalBagPartition_one_two_zero :
    canonicalBagPartition 1 2 0 = Finset.univ := by
  ext i
  rw [mem_canonicalBagPartition_iff]
  simp only [Fin.val_zero, zero_mul, zero_le, zero_add, one_mul, true_and, Finset.mem_univ,
    iff_true]
  exact i.isLt

private lemma dpTruncationLevel_pos_two {C : ℝ} (hC : 0 < C) :
    0 < dpTruncationLevel C 2 := by
  rw [dpTruncationLevel_apply]
  have hlog : 0 < Real.log ((2 : ℕ) : ℝ) := Real.log_pos (by norm_num)
  exact mul_pos hC (Real.sqrt_pos.mpr hlog)

private lemma dpLaplaceScale_pos_two {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    0 < dpLaplaceScale C 2 2 ε := by
  rw [dpLaplaceScale_apply]
  exact div_pos (dpTruncationLevel_pos_two hC) (by positivity)

private lemma laplacePiMeasure_one_Ioi_real (μ : Fin 1 → ℝ) (b t : ℝ) :
    (laplacePiMeasure μ b).real (Set.univ.pi fun _ : Fin 1 ↦ Set.Ioi t) =
      (TauCeti.Probability.laplaceMeasure (μ 0) b).real (Set.Ioi t) := by
  simp only [Measure.real_def, laplacePiMeasure_pi, Fin.prod_univ_one]

private lemma clipResponse_self_of_nonneg {L : ℝ} (hL : 0 ≤ L) :
    clipResponse L L = L := by
  rw [clipResponse_apply, min_self, max_eq_left]
  linarith

private lemma clipResponse_neg_self_of_nonneg {L : ℝ} (hL : 0 ≤ L) :
    clipResponse L (-L) = -L := by
  rw [clipResponse_apply, min_eq_left (by linarith), max_self]

private lemma clipResponse_zero_of_nonneg {L : ℝ} (hL : 0 ≤ L) :
    clipResponse L 0 = 0 := by
  rw [clipResponse_apply, min_eq_left hL, max_eq_left (by linarith)]

private lemma not_isLabelDP_of_laplace_gap {X : Type*} {M : (Fin 2 → X × ℝ) → Measure (Fin 1 → ℝ)}
    {D D' : Fin 2 → X × ℝ} {μ μ' b ε : ℝ}
    (hε : 0 < ε) (hb : 0 < b) (hgap : ε * b < μ - μ')
    (hadj : LabelAdjacent D D')
    (hMD : M D = laplacePiMeasure (fun _ : Fin 1 ↦ μ) b)
    (hMD' : M D' = laplacePiMeasure (fun _ : Fin 1 ↦ μ') b) :
    ¬ IsLabelDP M ε := by
  intro hDP
  let S : Set (Fin 1 → ℝ) := Set.univ.pi fun _ : Fin 1 ↦ Set.Ioi μ
  have hle := ((isLabelDP_iff M ε).mp hDP).2 D D' hadj S
  have hμle : μ' ≤ μ := by
    have h0 : 0 < ε * b := mul_pos hε hb
    linarith
  have hmD : (M D).real S = 1 / 2 := by
    rw [hMD, laplacePiMeasure_one_Ioi_real,
      TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb le_rfl]
    norm_num
  have hmD' : (M D').real S = Real.exp (-(μ - μ') / b) / 2 := by
    rw [hMD', laplacePiMeasure_one_Ioi_real,
      TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb hμle]
  rw [hmD, hmD'] at hle
  have hexp_arg : ε + -(μ - μ') / b < 0 := by
    have hdiv : ε < (μ - μ') / b := (lt_div_iff₀ hb).mpr hgap
    have hneg : -(μ - μ') / b = -((μ - μ') / b) := neg_div _ _
    linarith
  have hexp_lt : Real.exp ε * Real.exp (-(μ - μ') / b) < 1 := by
    rw [← Real.exp_add]
    exact Real.exp_lt_one_iff.mpr hexp_arg
  have hrhs_lt : Real.exp ε * (Real.exp (-(μ - μ') / b) / 2) < 1 / 2 := by
    have hmul : Real.exp ε * (Real.exp (-(μ - μ') / b) / 2) =
        (Real.exp ε * Real.exp (-(μ - μ') / b)) / 2 := by ring
    rw [hmul]
    linarith
  linarith

/-- If line 328 of Algorithm 1 (`\label{alg:label-DP}`, `ICLR.tex:328`) is read literally with
unclipped bag means `bagMean`, the resulting mechanism `unclippedLabelDPMechanism` fails
$\varepsilon$-label DP on `canonicalBagPartition 1 2` for every $C > 0$ and $\varepsilon > 0$. -/
theorem not_isLabelDP_unclippedLabelDPMechanism {X : Type*} [Nonempty X] {C ε : ℝ}
    (hC : 0 < C) (hε : 0 < ε) :
    ¬ IsLabelDP (unclippedLabelDPMechanism (X := X) (canonicalBagPartition 1 2) 2 C ε) ε := by
  let x₀ : X := Classical.arbitrary X
  let L : ℝ := dpTruncationLevel C 2
  let b : ℝ := dpLaplaceScale C 2 2 ε
  have hL : 0 < L := dpTruncationLevel_pos_two hC
  have hb : 0 < b := dpLaplaceScale_pos_two hC hε
  let D : Fin 2 → X × ℝ := fun i ↦ (x₀, if i = 0 then 2 * L else 0)
  let D' : Fin 2 → X × ℝ := fun _ ↦ (x₀, 0)
  have hadj : LabelAdjacent D D' := by
    rw [labelAdjacent_iff]
    refine ⟨fun _ ↦ rfl, ?_⟩
    rw [adjacentDatasets_iff]
    refine ⟨0, fun i hi ↦ ?_⟩
    simp [D, D', hi]
  have hMD :
      unclippedLabelDPMechanism (canonicalBagPartition 1 2) 2 C ε D =
        laplacePiMeasure (fun _ : Fin 1 ↦ L) b := by
    rw [unclippedLabelDPMechanism_apply]
    congr 1
    ext a
    rw [Fin.eq_zero a, bagMean_apply, canonicalBagPartition_one_two_zero, Fin.sum_univ_two]
    simp [D]
  have hMD' :
      unclippedLabelDPMechanism (canonicalBagPartition 1 2) 2 C ε D' =
        laplacePiMeasure (fun _ : Fin 1 ↦ 0) b := by
    rw [unclippedLabelDPMechanism_apply]
    congr 1
    ext a
    rw [Fin.eq_zero a, bagMean_apply, canonicalBagPartition_one_two_zero, Fin.sum_univ_two]
    simp [D']
  have hgap : ε * b < L - 0 := by
    have hb_eq : b = L / (2 * ε) := dpLaplaceScale_apply C 2 2 ε
    rw [hb_eq, sub_zero]
    have hmul : ε * (L / (2 * ε)) = L / 2 := by
      field_simp [hε.ne']
    rw [hmul]
    linarith
  exact not_isLabelDP_of_laplace_gap hε hb hgap hadj hMD hMD'

/-- Even after replacing the unclipped mean at Algorithm 1 line 328 with the clipped bag means
`clippedBagMean`, `labelDPMechanism` uses Laplace scale
$b = \frac{C \sqrt{\log n}}{k \varepsilon}$ rather than the symmetric clipping sensitivity
$\frac{2 C \sqrt{\log n}}{k}$, and therefore fails `IsLabelDP ... ε` on
`canonicalBagPartition 1 2` for every $C > 0$ and $\varepsilon > 0$. -/
theorem not_isLabelDP_labelDPMechanism {X : Type*} [Nonempty X] {C ε : ℝ}
    (hC : 0 < C) (hε : 0 < ε) :
    ¬ IsLabelDP (labelDPMechanism (X := X) (canonicalBagPartition 1 2) 2 C ε) ε := by
  let x₀ : X := Classical.arbitrary X
  let L : ℝ := dpTruncationLevel C 2
  let b : ℝ := dpLaplaceScale C 2 2 ε
  have hL : 0 < L := dpTruncationLevel_pos_two hC
  have hb : 0 < b := dpLaplaceScale_pos_two hC hε
  let D : Fin 2 → X × ℝ := fun i ↦ (x₀, if i = 0 then L else 0)
  let D' : Fin 2 → X × ℝ := fun i ↦ (x₀, if i = 0 then -L else 0)
  have hadj : LabelAdjacent D D' := by
    rw [labelAdjacent_iff]
    refine ⟨fun _ ↦ rfl, ?_⟩
    rw [adjacentDatasets_iff]
    refine ⟨0, fun i hi ↦ ?_⟩
    simp [D, D', hi]
  have hMD :
      labelDPMechanism (canonicalBagPartition 1 2) 2 C ε D =
        laplacePiMeasure (fun _ : Fin 1 ↦ L / 2) b := by
    rw [labelDPMechanism_def]
    congr 1
    ext a
    rw [Fin.eq_zero a, clippedBagMean_apply, bagMean_apply, canonicalBagPartition_one_two_zero,
      Fin.sum_univ_two]
    simp only [D, Fin.isValue, ↓reduceIte, one_ne_zero, Nat.cast_ofNat, Nat.one_mul]
    change (2 : ℝ)⁻¹ * (clipResponse L L + clipResponse L 0) = L / 2
    rw [clipResponse_self_of_nonneg hL.le, clipResponse_zero_of_nonneg hL.le]
    ring
  have hMD' :
      labelDPMechanism (canonicalBagPartition 1 2) 2 C ε D' =
        laplacePiMeasure (fun _ : Fin 1 ↦ -L / 2) b := by
    rw [labelDPMechanism_def]
    congr 1
    ext a
    rw [Fin.eq_zero a, clippedBagMean_apply, bagMean_apply, canonicalBagPartition_one_two_zero,
      Fin.sum_univ_two]
    simp only [D', Fin.isValue, ↓reduceIte, one_ne_zero, Nat.cast_ofNat, Nat.one_mul]
    change (2 : ℝ)⁻¹ * (clipResponse L (-L) + clipResponse L 0) = -L / 2
    rw [clipResponse_neg_self_of_nonneg hL.le, clipResponse_zero_of_nonneg hL.le]
    ring
  have hgap : ε * b < L / 2 - -L / 2 := by
    have hb_eq : b = L / (2 * ε) := dpLaplaceScale_apply C 2 2 ε
    rw [hb_eq]
    have hmul : ε * (L / (2 * ε)) = L / 2 := by
      field_simp [hε.ne']
    rw [hmul]
    linarith
  exact not_isLabelDP_of_laplace_gap hε hb hgap hadj hMD hMD'

end LabelDifferentialPrivacyErrata

end Papers.arxiv_2401_11081
