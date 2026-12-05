module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Sid-Ali, Ioannis Lambadaris, Yiqiang
   Q. Zhao, Gennady Shaikhet, Amirhossein Asgharnia, "Exponentially Weighted Algorithm for
   Online Network Resource Allocation with Long-Term Constraints", arXiv:2405.02373,
   https://arxiv.org/abs/2405.02373. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2405_02373.Algorithm
public import Papers.arxiv_2405_02373.NetworkModel
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.Moments.Azuma

/-!
# High-Probability and Expected Regret Bounds

This module formalizes the expected and high-probability regret analysis for the exponentially
weighted online resource allocation algorithm with long-term constraints from `arXiv:2405.02373v1`.

## Main declarations

- `Papers.arxiv_2405_02373.log_sum_expWeight_div_card_eq_sum` and
  `Papers.arxiv_2405_02373.log_sum_expWeight_step_eq`: telescoping logarithmic weight-ratio
  identities and their exponential moment representation.
- `Papers.arxiv_2405_02373.penalized_cumExpectedCost_sub_le`: relative-entropy bound on
  cumulative expected reservation cost plus penalized violation cost against any comparator
  distribution `q : PMF A`.
- `Papers.arxiv_2405_02373.expectedStaticRegret_le` and
  `Papers.arxiv_2405_02373.expectedRegret_optimalStatic_le`: expected static regret bounds
  against hindsight-feasible actions and the optimal static benchmark.
- `Papers.arxiv_2405_02373.regret_high_prob_of_condLaw`: martingale-difference high-probability
  static regret bound on an arbitrary filtered probability space via Azuma-Hoeffding.
- `Papers.arxiv_2405_02373.trajMeasSpace`, `Papers.arxiv_2405_02373.TrajSpace`,
  `Papers.arxiv_2405_02373.trajMeasure`: canonical trajectory space `ℕ → A` equipped with the
  infinite product probability measure of the algorithm's round distributions.
- `Papers.arxiv_2405_02373.regret_high_prob` and
  `Papers.arxiv_2405_02373.regret_sublinear_sqrt_T`: high-probability static regret bound on
  `TrajSpace A` and its $\mathcal{O}(\sqrt{T})$ specialization at $\eta = T^{-1/2}$.
- `Papers.arxiv_2405_02373.network_regret_high_prob`: instantiation on multi-server
  `NetworkReservation` spaces and `NetworkCostModel` cost structures.

## Source correspondence

Corresponds to Section V-A (Theorem V.1, eqs. (9)–(14)) of `arXiv:2405.02373v1`:
- Eq. (10): `log_sum_expWeight_div_card_eq_sum`, `log_sum_expWeight_step_eq`.
- Eq. (11) (deterministic-comparator form): `penalized_cumExpectedCost_sub_le`,
  `expectedStaticRegret_le`, `expectedRegret_optimalStatic_le`.
- Theorem V.1 and eq. (9): `regret_high_prob_of_condLaw`, `regret_high_prob`,
  `regret_sublinear_sqrt_T`, `network_regret_high_prob`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2405_02373

/-! ### Weight-Ratio Identities and Expected Regret Bounds -/

section ExpectedRegretBounds

/-- Telescoping logarithmic identity for total exponential weights across rounds
`0, ..., t - 1`. -/
lemma log_sum_expWeight_div_card_eq_sum {A : Type*} [Fintype A] [Nonempty A]
    (C : A → ℝ) (C₀ : A → A → ℝ) (B : ℕ → A) (v η lam : ℝ) (t : ℕ) :
    Real.log ((∑ a : A, expWeight C C₀ B v η lam t a) / (Fintype.card A : ℝ)) =
      ∑ s ∈ Finset.range t,
        Real.log ((∑ a : A, expWeight C C₀ B v η lam (s + 1) a) /
          (∑ a : A, expWeight C C₀ B v η lam s a)) := by
  let Z : ℕ → ℝ := fun s ↦ ∑ a : A, expWeight C C₀ B v η lam s a
  have hZ_pos : ∀ s, 0 < Z s := fun s ↦
    Finset.sum_pos (fun a _ ↦ expWeight_pos C C₀ B v η lam s a) Finset.univ_nonempty
  have hZ0 : Z 0 = (Fintype.card A : ℝ) :=
    (Finset.sum_congr rfl fun a _ ↦ expWeight_zero C C₀ B v η lam a).trans
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one])
  have hterm : ∀ s,
      Real.log (Z (s + 1) / Z s) = Real.log (Z (s + 1)) - Real.log (Z s) :=
    fun s ↦ Real.log_div (hZ_pos (s + 1)).ne' (hZ_pos s).ne'
  rw [← hZ0]
  change Real.log (Z t / Z 0) = ∑ s ∈ Finset.range t, Real.log (Z (s + 1) / Z s)
  simp_rw [hterm]
  rw [Finset.sum_range_sub (fun s ↦ Real.log (Z s)) t]
  exact Real.log_div (hZ_pos t).ne' (hZ_pos 0).ne'

/-- One-step logarithmic weight ratio expressed as the log-moment generating function under
`expAlgoDist`. -/
lemma log_sum_expWeight_step_eq {A : Type*} [Fintype A] [Nonempty A]
    (C : A → ℝ) (C₀ : A → A → ℝ) (B : ℕ → A) (v η lam : ℝ) (s : ℕ) :
    Real.log ((∑ a : A, expWeight C C₀ B v η lam (s + 1) a) /
        (∑ a : A, expWeight C C₀ B v η lam s a)) =
      Real.log (∑ a : A, (expAlgoDist C C₀ B v η lam s a).toReal *
        Real.exp (-η * penalizedLoss C C₀ B v lam s a)) := by
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [expWeight_succ, toReal_expAlgoDist_eq, mul_div_right_comm]

private lemma kl_uniformPMF_le_log_card {A : Type*} [Fintype A] [Nonempty A] (q : PMF A) :
    ∑ a : A, (q a).toReal *
        Real.log ((q a).toReal / (ProbabilityTheory.uniformPMF A a).toReal) ≤
      Real.log (Fintype.card A) := by
  have hcard_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ a : A,
      (q a).toReal * Real.log ((q a).toReal / (ProbabilityTheory.uniformPMF A a).toReal) ≤
        (q a).toReal * Real.log (Fintype.card A) := by
    intro a
    rw [ProbabilityTheory.toReal_uniformPMF_apply]
    rcases (ENNReal.toReal_nonneg : 0 ≤ (q a).toReal).eq_or_lt with hq0 | hq_pos
    · rw [← hq0]
      simp
    · have hq_le : (q a).toReal ≤ 1 := by
        calc
          (q a).toReal ≤ ∑ x : A, (q x).toReal :=
            Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a)
          _ = 1 := q.sum_toReal_eq_one
      have hdiv : (q a).toReal / (Fintype.card A : ℝ)⁻¹ = (q a).toReal * (Fintype.card A : ℝ) :=
        div_inv_eq_mul _ _
      rw [hdiv, Real.log_mul hq_pos.ne' hcard_pos.ne', mul_add]
      have hlog_nonpos : Real.log (q a).toReal ≤ 0 := Real.log_nonpos hq_pos.le hq_le
      linarith [mul_nonpos_of_nonneg_of_nonpos hq_pos.le hlog_nonpos]
  calc
    ∑ a : A, (q a).toReal *
        Real.log ((q a).toReal / (ProbabilityTheory.uniformPMF A a).toReal)
      ≤ ∑ a : A, (q a).toReal * Real.log (Fintype.card A) :=
        Finset.sum_le_sum fun a _ ↦ hterm a
    _ = (∑ a : A, (q a).toReal) * Real.log (Fintype.card A) := (Finset.sum_mul _ _ _).symm
    _ = Real.log (Fintype.card A) := by rw [q.sum_toReal_eq_one, one_mul]

/-- Cumulative expected reservation cost plus `lam`-weighted cumulative expected violation
penalty compared against any static randomized strategy `q : PMF A`. -/
theorem penalized_cumExpectedCost_sub_le {A : Type*} [Fintype A] [Nonempty A]
    (C : A → ℝ) (C_V C_T : A → A → ℝ) (B : ℕ → A) (v Θ η lam : ℝ) (T : ℕ)
    (hv : 0 < v) (hC0 : ∀ a, 0 ≤ C a) (hCΘ : ∀ a, C a ≤ Θ)
    (hCV : ∀ a b, |C_V a b| ≤ Θ) (hCT : ∀ a b, |C_T a b| ≤ Θ)
    (hΘ : 0 < Θ) (hlam : 0 ≤ lam) (hη : 0 < η) (q : PMF A) :
    (∑ t ∈ Finset.range T,
        expectedCost C (expAlgoDist C (fun a b ↦ C_V a b + C_T a b) B v η lam t)) +
      lam * (∑ t ∈ Finset.range T,
        expectedCost (fun a ↦ cumViolationPenalty (fun a b ↦ C_V a b + C_T a b) B v (t + 1) a)
          (expAlgoDist C (fun a b ↦ C_V a b + C_T a b) B v η lam t)) -
      (∑ t ∈ Finset.range T,
        expectedCost (penalizedLoss C (fun a b ↦ C_V a b + C_T a b) B v lam t) q) ≤
      kappaParam η lam Θ * (T : ℝ) + Real.log (Fintype.card A) / η := by
  let C₀ : A → A → ℝ := fun a b ↦ C_V a b + C_T a b
  let ℓ : ℕ → A → ℝ := penalizedLoss C C₀ B v lam
  let P : ℕ → PMF A := expAlgoDist C C₀ B v η lam
  have hC₀ : ∀ a b, C₀ a b ≤ 2 * Θ := fun a b ↦ by
    linarith [(le_abs_self (C_V a b)).trans (hCV a b), (le_abs_self (C_T a b)).trans (hCT a b)]
  have hab : (0 : ℝ) ≤ (1 + 2 * lam) * Θ :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg (by norm_num) hlam)) hΘ.le
  have hℓ : ∀ t < T, ∀ a, ℓ t a ∈ Set.Icc 0 ((1 + 2 * lam) * Θ) := fun t _ a ↦
    penalizedLoss_mem_Icc B hC0 hCΘ hC₀ hv hΘ.le hlam t a
  have hcard_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hq_supp : ∀ a, 0 < (q a).toReal → 0 < (ProbabilityTheory.uniformPMF A a).toReal :=
    fun a _ ↦ by rw [ProbabilityTheory.toReal_uniformPMF_apply]; exact inv_pos.mpr hcard_pos
  have hhedge := ProbabilityTheory.cumLearnerLoss_hedgeForecaster_sub_le
    (ProbabilityTheory.uniformPMF A) hab hℓ hη q hq_supp
  have hP_eq : ProbabilityTheory.hedgeForecaster (ProbabilityTheory.uniformPMF A) ℓ η = P := by
    ext t a
    exact (expAlgoDist_def C C₀ B v η lam t) ▸ rfl
  rw [hP_eq, cumLearnerLoss_penalizedLoss_eq] at hhedge
  have hcost_eq :
      ProbabilityTheory.cumLearnerLoss (fun _ ↦ C) P T =
        ∑ t ∈ Finset.range T, expectedCost C (P t) := by
    simp only [ProbabilityTheory.cumLearnerLoss_def, expectedCost_def]
  have hq_eq :
      (∑ t ∈ Finset.range T, ∑ a : A, (q a).toReal * ℓ t a) =
        ∑ t ∈ Finset.range T, expectedCost (ℓ t) q := by
    simp only [expectedCost_def]
  have hkl :
      η⁻¹ * (∑ a : A, (q a).toReal *
          Real.log ((q a).toReal / (ProbabilityTheory.uniformPMF A a).toReal)) ≤
        Real.log (Fintype.card A) / η := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (kl_uniformPMF_le_log_card q) (inv_nonneg.mpr hη.le)
  have hkap :
      η * (T : ℝ) * ((1 + 2 * lam) * Θ - 0) ^ 2 / 8 = kappaParam η lam Θ * (T : ℝ) := by
    rw [kappaParam_def]
    ring
  rw [hcost_eq, hq_eq] at hhedge
  linarith

/-- Expected static regret against any deterministic hindsight-feasible action
`aStar ∈ hindsightFeasibleSet (fun a b ↦ C_V a b + C_T a b) B v T`. -/
theorem expectedStaticRegret_le {A : Type*} [Fintype A] [Nonempty A]
    (C : A → ℝ) (C_V C_T : A → A → ℝ) (B : ℕ → A) (v Θ η lam : ℝ) (T : ℕ)
    (hv : 0 < v) (hC0 : ∀ a, 0 ≤ C a) (hCΘ : ∀ a, C a ≤ Θ)
    (hCV : ∀ a b, |C_V a b| ≤ Θ) (hCT : ∀ a b, |C_T a b| ≤ Θ)
    (hΘ : 0 < Θ) (hlam : 0 ≤ lam) (hη : 0 < η) {aStar : A}
    (haStar : aStar ∈ hindsightFeasibleSet (fun a b ↦ C_V a b + C_T a b) B v T) :
    expectedRegret C (expAlgoDist C (fun a b ↦ C_V a b + C_T a b) B v η lam)
        (PMF.pure aStar) T ≤
      kappaParam η lam Θ * (T : ℝ) + Real.log (Fintype.card A) / η := by
  let C₀ : A → A → ℝ := fun a b ↦ C_V a b + C_T a b
  let P : ℕ → PMF A := expAlgoDist C C₀ B v η lam
  have hbase := penalized_cumExpectedCost_sub_le
    C C_V C_T B v Θ η lam T hv hC0 hCΘ hCV hCT hΘ hlam hη (PMF.pure aStar)
  have hfeas : ∀ s ≤ T, cumViolationPenalty C₀ B v s aStar = 0 :=
    cumViolationPenalty_eq_zero_of_feasible ((mem_hindsightFeasibleSet_iff C₀ B v T aStar).1 haStar)
  have hq_loss :
      (∑ t ∈ Finset.range T, expectedCost (penalizedLoss C C₀ B v lam t) (PMF.pure aStar)) =
        ∑ t ∈ Finset.range T, C aStar := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [expectedCost_pure, penalizedLoss_def, hfeas (t + 1) (Finset.mem_range.1 ht),
      mul_zero, add_zero]
  have hpen_nonneg :
      0 ≤ lam * (∑ t ∈ Finset.range T,
        expectedCost (fun a ↦ cumViolationPenalty C₀ B v (t + 1) a) (P t)) :=
    mul_nonneg hlam (Finset.sum_nonneg fun t _ ↦
      expectedCost_nonneg (P t) fun a ↦ cumViolationPenalty_nonneg C₀ B v (t + 1) a)
  rw [expectedRegret_def]
  simp only [expectedCost_pure, Finset.sum_sub_distrib]
  change (∑ t ∈ Finset.range T, expectedCost C (P t)) - (∑ t ∈ Finset.range T, C aStar) ≤ _
  linarith

/-- Expected regret against the optimal static hindsight cost over
`hindsightFeasibleSet (fun a b ↦ C_V a b + C_T a b) B v T`. -/
theorem expectedRegret_optimalStatic_le {A : Type*} [Fintype A] [Nonempty A]
    (C : A → ℝ) (C_V C_T : A → A → ℝ) (B : ℕ → A) (v Θ η lam : ℝ) (T : ℕ)
    (hv : 0 < v) (hC0 : ∀ a, 0 ≤ C a) (hCΘ : ∀ a, C a ≤ Θ)
    (hCV : ∀ a b, |C_V a b| ≤ Θ) (hCT : ∀ a b, |C_T a b| ≤ Θ)
    (hΘ : 0 < Θ) (hlam : 0 ≤ lam) (hη : 0 < η)
    (hG : (hindsightFeasibleSet (fun a b ↦ C_V a b + C_T a b) B v T).Nonempty) :
    (∑ t ∈ Finset.range T,
        expectedCost C (expAlgoDist C (fun a b ↦ C_V a b + C_T a b) B v η lam t)) -
      (T : ℝ) * optimalStaticCost C
        (hindsightFeasibleSet (fun a b ↦ C_V a b + C_T a b) B v T) hG ≤
      kappaParam η lam Θ * (T : ℝ) + Real.log (Fintype.card A) / η := by
  obtain ⟨aStar, haStar, hopt⟩ :=
    exists_mem_optimalStaticCost_eq C
      (hindsightFeasibleSet (fun a b ↦ C_V a b + C_T a b) B v T) hG
  have hreg := expectedStaticRegret_le
    C C_V C_T B v Θ η lam T hv hC0 hCΘ hCV hCT hΘ hlam hη haStar
  rw [expectedRegret_def] at hreg
  simp only [expectedCost_pure, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hreg
  rw [hopt]
  exact hreg

end ExpectedRegretBounds

/-! ### High-Probability Regret Bounds via Azuma-Hoeffding and Hoeffding -/

section HighProbabilityRegretBounds

private lemma prob_sum_sub_le_of_tail_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ}
    {T : ℕ} {Θ δ R : ℝ} (hΘ : 0 < Θ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (htail : ∀ ε : ℝ, 0 ≤ ε →
      μ.real {ω | ε ≤ ∑ t ∈ Finset.range T, Z t ω} ≤
        Real.exp (-2 * ε ^ 2 / ((T : ℝ) * Θ ^ 2)))
    {F : Ω → ℝ} (hF_meas : Measurable F)
    (hF_le : ∀ ω, F ω ≤ (∑ t ∈ Finset.range T, Z t ω) + R) :
    1 - δ ≤ μ.real {ω | F ω ≤ R + Θ * Real.sqrt (1 / 2 * Real.log δ⁻¹ * (T : ℝ))} := by
  let ε : ℝ := Θ * Real.sqrt (1 / 2 * Real.log δ⁻¹ * (T : ℝ))
  have hlog_pos : 0 < Real.log δ⁻¹ := Real.log_pos ((one_lt_inv₀ hδ0).mpr hδ1)
  have hε_nonneg : 0 ≤ ε := mul_nonneg hΘ.le (Real.sqrt_nonneg _)
  have hstrict_tail : μ.real {ω | ε < ∑ t ∈ Finset.range T, Z t ω} ≤ δ := by
    rcases Nat.eq_zero_or_pos T with rfl | hT_pos
    · have hε0 : ε = 0 := by simp [ε]
      have hempty : {ω | ε < ∑ t ∈ Finset.range 0, Z t ω} = ∅ := by
        ext ω
        simp [hε0]
      rw [hempty, measureReal_empty]
      exact hδ0.le
    · have hT_real : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
      have hsub :
          {ω | ε < ∑ t ∈ Finset.range T, Z t ω} ⊆
            {ω | ε ≤ ∑ t ∈ Finset.range T, Z t ω} := by
        intro ω hω
        change ε < ∑ t ∈ Finset.range T, Z t ω at hω
        change ε ≤ ∑ t ∈ Finset.range T, Z t ω
        exact le_of_lt hω
      have hexp_eq : -2 * ε ^ 2 / ((T : ℝ) * Θ ^ 2) = Real.log δ := by
        have hsq :
            Real.sqrt (1 / 2 * Real.log δ⁻¹ * (T : ℝ)) ^ 2 =
              1 / 2 * Real.log δ⁻¹ * (T : ℝ) :=
          Real.sq_sqrt (by positivity)
        have hε_sq : ε ^ 2 = Θ ^ 2 * (1 / 2 * Real.log δ⁻¹ * (T : ℝ)) := by
          dsimp [ε]
          rw [mul_pow, hsq]
        rw [hε_sq]
        have hT_ne : (T : ℝ) ≠ 0 := hT_real.ne'
        have hΘ_ne : Θ ≠ 0 := hΘ.ne'
        calc
          -2 * (Θ ^ 2 * (1 / 2 * Real.log δ⁻¹ * (T : ℝ))) / ((T : ℝ) * Θ ^ 2)
            = -Real.log δ⁻¹ := by field_simp
          _ = Real.log δ := by rw [Real.log_inv, neg_neg]
      calc
        μ.real {ω | ε < ∑ t ∈ Finset.range T, Z t ω}
          ≤ μ.real {ω | ε ≤ ∑ t ∈ Finset.range T, Z t ω} := measureReal_mono hsub
        _ ≤ Real.exp (-2 * ε ^ 2 / ((T : ℝ) * Θ ^ 2)) := htail ε hε_nonneg
        _ = δ := by rw [hexp_eq, Real.exp_log hδ0]
  let S : Set Ω := {ω | F ω ≤ R + ε}
  have hS_meas : MeasurableSet S := hF_meas measurableSet_Iic
  have hS_compl : Sᶜ = {ω | R + ε < F ω} := by
    ext ω
    simp [S]
  have hsub_compl : Sᶜ ⊆ {ω | ε < ∑ t ∈ Finset.range T, Z t ω} := by
    intro ω hω
    rw [hS_compl] at hω
    change R + ε < F ω at hω
    change ε < ∑ t ∈ Finset.range T, Z t ω
    linarith [hF_le ω]
  have hcompl_le : μ.real Sᶜ ≤ δ := by
    calc
      μ.real Sᶜ ≤ μ.real {ω | ε < ∑ t ∈ Finset.range T, Z t ω} :=
        measureReal_mono hsub_compl
      _ ≤ δ := hstrict_tail
  have hprob_compl : μ.real Sᶜ = 1 - μ.real S := by
    rw [measureReal_compl hS_meas]
    simp [measureReal_def]
  change 1 - δ ≤ μ.real S
  linarith

/-- High-probability static regret bound (general filtered probability space form) via the
Azuma-Hoeffding inequality for bounded martingale differences. -/
theorem regret_high_prob_of_condLaw {A : Type*} [Fintype A] [Nonempty A]
    (C : A → ℝ) (C_V C_T : A → A → ℝ) (B : ℕ → A) (v Θ η lam : ℝ) (T : ℕ) (δ : ℝ)
    (hv : 0 < v) (hC0 : ∀ a, 0 ≤ C a) (hCΘ : ∀ a, C a ≤ Θ)
    (hCV : ∀ a b, |C_V a b| ≤ Θ) (hCT : ∀ a b, |C_T a b| ≤ Θ)
    (hΘ : 0 < Θ) (hlam : 0 ≤ lam) (hη : 0 < η)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (seqA : ℕ → Ω → A)
    (hA_meas : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ C (seqA t ω)))
    (hA_mean0 : ∫ ω, C (seqA 0 ω) ∂μ =
      expectedCost C (expAlgoDist C (fun a b ↦ C_V a b + C_T a b) B v η lam 0))
    (hA_cond : ∀ t, μ[fun ω ↦ C (seqA (t + 1) ω) | ℱ t] =ᵐ[μ]
      fun _ ↦ expectedCost C (expAlgoDist C (fun a b ↦ C_V a b + C_T a b) B v η lam (t + 1)))
    {aStar : A}
    (haStar : aStar ∈ hindsightFeasibleSet (fun a b ↦ C_V a b + C_T a b) B v T)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω | staticRegret C (fun t ↦ seqA t ω) aStar T ≤
      kappaParam η lam Θ * (T : ℝ) + Real.log (Fintype.card A) / η +
        Θ * Real.sqrt (1 / 2 * Real.log δ⁻¹ * (T : ℝ))} := by
  let C₀ : A → A → ℝ := fun a b ↦ C_V a b + C_T a b
  let P : ℕ → PMF A := expAlgoDist C C₀ B v η lam
  let Z : ℕ → Ω → ℝ := fun t ω ↦ C (seqA t ω) - expectedCost C (P t)
  have hZ_adapted : StronglyAdapted ℱ Z :=
    fun t ↦ (hA_meas t).sub stronglyMeasurable_const
  have hC_int : ∀ t, Integrable (fun ω ↦ C (seqA t ω)) μ := fun t ↦
    Integrable.of_bound ((hA_meas t).mono (ℱ.le t)).aestronglyMeasurable Θ
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hC0 (seqA t ω))]
        exact hCΘ (seqA t ω))
  have hZ_mean0 : ∫ ω, Z 0 ω ∂μ = 0 := by
    rw [integral_sub (hC_int 0) (integrable_const _), integral_const]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    exact sub_eq_zero.mpr hA_mean0
  have hZ_cond : ∀ t < T - 1, μ[Z (t + 1) | ℱ t] =ᵐ[μ] 0 := by
    intro t _
    have hsub := condExp_sub (hC_int (t + 1)) (integrable_const (expectedCost C (P (t + 1))))
      (ℱ t)
    have hconst : μ[fun _ : Ω ↦ expectedCost C (P (t + 1)) | ℱ t] =
        fun _ ↦ expectedCost C (P (t + 1)) :=
      condExp_const (ℱ.le t) _
    filter_upwards [hsub, hA_cond t] with ω h1 h2
    change (μ[(fun x ↦ C (seqA (t + 1) x)) - fun _ ↦ expectedCost C (P (t + 1)) | ℱ t]) ω = 0
    rw [h1, Pi.sub_apply, h2, hconst, sub_self]
  have hZ_bdd : ∀ t < T, ∀ᵐ ω ∂μ,
      Z t ω ∈ Set.Icc (-expectedCost C (P t)) (Θ - expectedCost C (P t)) := by
    intro t _
    exact Filter.Eventually.of_forall fun ω ↦
      ⟨by linarith [hC0 (seqA t ω)], by linarith [hCΘ (seqA t ω)]⟩
  have htail : ∀ ε : ℝ, 0 ≤ ε →
      μ.real {ω | ε ≤ ∑ t ∈ Finset.range T, Z t ω} ≤
        Real.exp (-2 * ε ^ 2 / ((T : ℝ) * Θ ^ 2)) := by
    intro ε hε
    have haz := TauCeti.Probability.measureReal_sum_range_ge_le_of_mem_Icc_martingale_differences
      hZ_adapted T hZ_bdd hZ_mean0 hZ_cond hε
    have hwidth : ∀ t,
        (((‖(Θ - expectedCost C (P t)) - (-expectedCost C (P t))‖₊ / 2) ^ 2 : ℝ)) =
          Θ ^ 2 / 4 := fun t ↦ by
      have hdiff : (Θ - expectedCost C (P t)) - (-expectedCost C (P t)) = Θ := by ring
      rw [hdiff, Real.nnNorm_of_nonneg hΘ.le]
      push_cast
      ring
    have hdenom :
        2 * ∑ t ∈ Finset.range T,
            (((‖(Θ - expectedCost C (P t)) - (-expectedCost C (P t))‖₊ / 2) ^ 2 : ℝ)) =
          (T : ℝ) * Θ ^ 2 / 2 := by
      simp_rw [hwidth, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hdenom] at haz
    convert haz using 2
    ring
  have hF_meas : Measurable (fun ω ↦ staticRegret C (fun t ↦ seqA t ω) aStar T) := by
    simp_rw [staticRegret_def]
    exact Finset.measurable_fun_sum _ fun t _ ↦
      (((hA_meas t).mono (ℱ.le t)).measurable).sub measurable_const
  have hF_le : ∀ ω,
      staticRegret C (fun t ↦ seqA t ω) aStar T ≤
        (∑ t ∈ Finset.range T, Z t ω) +
          (kappaParam η lam Θ * (T : ℝ) + Real.log (Fintype.card A) / η) := by
    intro ω
    have hreg := expectedStaticRegret_le
      C C_V C_T B v Θ η lam T hv hC0 hCΘ hCV hCT hΘ hlam hη haStar
    rw [expectedRegret_def] at hreg
    rw [staticRegret_def]
    simp only [expectedCost_pure] at hreg
    have hsum :
        (∑ t ∈ Finset.range T, (C (seqA t ω) - C aStar)) =
          (∑ t ∈ Finset.range T, Z t ω) +
            ∑ t ∈ Finset.range T, (expectedCost C (P t) - C aStar) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp [Z]
      ring
    linarith
  exact prob_sum_sub_le_of_tail_bound μ hΘ hδ0 hδ1 htail hF_meas hF_le

/-- Discrete measurable space `⊤` on an action type `A` used for trajectory product measures. -/
abbrev trajMeasSpace (A : Type*) : MeasurableSpace A := ⊤

/-- Canonical trajectory space `ℕ → A` of infinite action sequences. -/
def TrajSpace (A : Type*) : Type _ := ℕ → A

instance {A : Type*} : CoeFun (TrajSpace A) (fun _ ↦ ℕ → A) :=
  ⟨id⟩

/-- Canonical product measurable space on `TrajSpace A` induced by discrete per-round action
measurable spaces. -/
instance instMeasurableSpaceTrajSpace (A : Type*) : MeasurableSpace (TrajSpace A) :=
  @MeasurableSpace.pi ℕ (fun _ ↦ A) (fun _ ↦ trajMeasSpace A)

/-- Canonical product probability measure on `TrajSpace A` induced by a sequence of action
distributions `P : ℕ → PMF A`. -/
noncomputable def trajMeasure {A : Type*} (P : ℕ → PMF A) : Measure (TrajSpace A) :=
  let _ : MeasurableSpace A := trajMeasSpace A
  Measure.infinitePi (fun t ↦ (P t).toMeasure)

/-- `trajMeasure P` is a probability measure on `TrajSpace A`. -/
instance instIsProbabilityMeasureTrajMeasure {A : Type*} (P : ℕ → PMF A) :
    IsProbabilityMeasure (trajMeasure P) := by
  let _ : MeasurableSpace A := trajMeasSpace A
  change IsProbabilityMeasure (Measure.infinitePi (fun t ↦ (P t).toMeasure))
  infer_instance

/-- High-probability static regret bound on the canonical trajectory space `TrajSpace A`
equipped with `trajMeasure`. -/
theorem regret_high_prob {A : Type*} [Fintype A] [Nonempty A]
    (C : A → ℝ) (C_V C_T : A → A → ℝ) (B : ℕ → A) (v Θ η lam : ℝ) (T : ℕ) (δ : ℝ)
    (hv : 0 < v) (hC0 : ∀ a, 0 ≤ C a) (hCΘ : ∀ a, C a ≤ Θ)
    (hCV : ∀ a b, |C_V a b| ≤ Θ) (hCT : ∀ a b, |C_T a b| ≤ Θ)
    (hΘ : 0 < Θ) (hlam : 0 ≤ lam) (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hG : (hindsightFeasibleSet (fun a b ↦ C_V a b + C_T a b) B v T).Nonempty) :
    1 - δ ≤ (trajMeasure (expAlgoDist C (fun a b ↦ C_V a b + C_T a b) B v η lam)).real
      {ω : TrajSpace A |
        (∑ t ∈ Finset.range T, C (ω t)) -
          (T : ℝ) * optimalStaticCost C
            (hindsightFeasibleSet (fun a b ↦ C_V a b + C_T a b) B v T) hG ≤
        kappaParam η lam Θ * (T : ℝ) + Real.log (Fintype.card A) / η +
          Θ * Real.sqrt (1 / 2 * Real.log δ⁻¹ * (T : ℝ))} := by
  let _ : MeasurableSpace A := trajMeasSpace A
  have _ : MeasurableSingletonClass A := ⟨fun _ ↦ trivial⟩
  let C₀ : A → A → ℝ := fun a b ↦ C_V a b + C_T a b
  let P : ℕ → PMF A := expAlgoDist C C₀ B v η lam
  let μ : Measure (TrajSpace A) := trajMeasure P
  have hmA : ∀ t : ℕ, Measurable (fun a : A ↦ C a - expectedCost C (P t)) :=
    fun _ _ _ ↦ trivial
  have hindep : iIndepFun (fun t (ω : TrajSpace A) ↦ C (ω t) - expectedCost C (P t)) μ :=
    iIndepFun_infinitePi (P := fun t ↦ (P t).toMeasure)
      (X := fun t a ↦ C a - expectedCost C (P t)) hmA
  let Z : ℕ → TrajSpace A → ℝ := fun t ω ↦ C (ω t) - expectedCost C (P t)
  have hZ_meas : ∀ t, Measurable (Z t) := fun t ↦
    (hmA t).comp (@measurable_pi_apply ℕ (fun _ ↦ A) (fun _ ↦ trajMeasSpace A) t)
  have hZ_mean : ∀ t ∈ Finset.range T, ∫ ω, Z t ω ∂μ = 0 := by
    intro t _
    have hmap : Measure.map (fun ω : TrajSpace A ↦ ω t) μ = (P t).toMeasure :=
      Measure.infinitePi_map_eval (fun s ↦ (P s).toMeasure) t
    have hint_map :
        ∫ a, (C a - expectedCost C (P t)) ∂(Measure.map (fun ω : TrajSpace A ↦ ω t) μ) =
          ∫ ω, Z t ω ∂μ :=
      integral_map
        (@measurable_pi_apply ℕ (fun _ ↦ A) (fun _ ↦ trajMeasSpace A) t).aemeasurable
        (hmA t).aestronglyMeasurable
    rw [← hint_map, hmap, PMF.integral_eq_sum]
    simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      (P t).sum_toReal_eq_one, one_mul, expectedCost_def, sub_self]
  have hZ_bdd : ∀ t ∈ Finset.range T, ∀ᵐ ω ∂μ,
      Z t ω ∈ Set.Icc (-expectedCost C (P t)) (Θ - expectedCost C (P t)) :=
    fun t _ ↦ Filter.Eventually.of_forall fun ω ↦
      ⟨by linarith [hC0 (ω t)], by linarith [hCΘ (ω t)]⟩
  have htail : ∀ ε : ℝ, 0 ≤ ε →
      μ.real {ω | ε ≤ ∑ t ∈ Finset.range T, Z t ω} ≤
        Real.exp (-2 * ε ^ 2 / ((T : ℝ) * Θ ^ 2)) := by
    intro ε hε
    let c : ℕ → NNReal := fun _ ↦ ⟨(Θ / 2) ^ 2, sq_nonneg _⟩
    have hsubG : ∀ t < T, HasSubgaussianMGF (Z t) (c t) μ := by
      intro t ht
      have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        (hZ_meas t).aemeasurable (hZ_bdd t (Finset.mem_range.2 ht))
        (hZ_mean t (Finset.mem_range.2 ht))
      have hc_eq :
          ((‖(Θ - expectedCost C (P t)) - (-expectedCost C (P t))‖₊ / 2) ^ 2 : NNReal) = c t := by
        ext
        have hdiff : (Θ - expectedCost C (P t)) - (-expectedCost C (P t)) = Θ := by ring
        rw [hdiff]
        simp [Real.norm_of_nonneg hΘ.le]
        rfl
      rwa [hc_eq] at hsub
    have hhoeff' :
        μ.real {ω | ε ≤ ∑ t ∈ Finset.range T, Z t ω} ≤
          Real.exp (-ε ^ 2 / (2 * (T : ℝ) * ((Θ / 2) ^ 2))) :=
      HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hindep hsubG hε
    rwa [show -ε ^ 2 / (2 * (T : ℝ) * ((Θ / 2) ^ 2)) = -2 * ε ^ 2 / ((T : ℝ) * Θ ^ 2) by ring]
      at hhoeff'
  let opt := optimalStaticCost C (hindsightFeasibleSet C₀ B v T) hG
  have hC_meas : Measurable C := fun _ _ ↦ trivial
  have hF_meas :
      Measurable (fun ω : TrajSpace A ↦ (∑ t ∈ Finset.range T, C (ω t)) - (T : ℝ) * opt) :=
    (Finset.measurable_fun_sum _ fun t _ ↦
      hC_meas.comp (@measurable_pi_apply ℕ (fun _ ↦ A) (fun _ ↦ trajMeasSpace A) t)).sub
      measurable_const
  have hF_le : ∀ ω : TrajSpace A,
      (∑ t ∈ Finset.range T, C (ω t)) - (T : ℝ) * opt ≤
        (∑ t ∈ Finset.range T, Z t ω) +
          (kappaParam η lam Θ * (T : ℝ) + Real.log (Fintype.card A) / η) := by
    intro ω
    have hopt_le := expectedRegret_optimalStatic_le
      C C_V C_T B v Θ η lam T hv hC0 hCΘ hCV hCT hΘ hlam hη hG
    have hsum :
        (∑ t ∈ Finset.range T, C (ω t)) =
          (∑ t ∈ Finset.range T, Z t ω) + ∑ t ∈ Finset.range T, expectedCost C (P t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp [Z]
      ring
    linarith
  exact prob_sum_sub_le_of_tail_bound μ hΘ hδ0 hδ1 htail hF_meas hF_le

/-- Sublinear $\mathcal{O}(\sqrt{T})$ high-probability static regret bound obtained by choosing
learning rate $\eta = T^{-1/2}$ for horizons $T \ge 1$. -/
theorem regret_sublinear_sqrt_T {A : Type*} [Fintype A] [Nonempty A]
    (C : A → ℝ) (C_V C_T : A → A → ℝ) (B : ℕ → A) (v Θ lam : ℝ) {T : ℕ} (hT : 1 ≤ T) (δ : ℝ)
    (hv : 0 < v) (hC0 : ∀ a, 0 ≤ C a) (hCΘ : ∀ a, C a ≤ Θ)
    (hCV : ∀ a b, |C_V a b| ≤ Θ) (hCT : ∀ a b, |C_T a b| ≤ Θ)
    (hΘ : 0 < Θ) (hlam : 0 ≤ lam) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hG : (hindsightFeasibleSet (fun a b ↦ C_V a b + C_T a b) B v T).Nonempty) :
    1 - δ ≤ (trajMeasure
        (expAlgoDist C (fun a b ↦ C_V a b + C_T a b) B v (1 / Real.sqrt T) lam)).real
      {ω : TrajSpace A |
        (∑ t ∈ Finset.range T, C (ω t)) -
          (T : ℝ) * optimalStaticCost C
            (hindsightFeasibleSet (fun a b ↦ C_V a b + C_T a b) B v T) hG ≤
        (1 / 8 * (1 + 2 * lam) ^ 2 * Θ ^ 2 + Real.log (Fintype.card A) +
          Θ * Real.sqrt (1 / 2 * Real.log δ⁻¹)) * Real.sqrt T} := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hη : 0 < 1 / Real.sqrt T := one_div_pos.mpr hsqrt_pos
  have hreg := regret_high_prob
    C C_V C_T B v Θ (1 / Real.sqrt T) lam T δ hv hC0 hCΘ hCV hCT hΘ hlam hη hδ0 hδ1 hG
  have hlog_nonneg : 0 ≤ 1 / 2 * Real.log δ⁻¹ :=
    mul_nonneg (by norm_num) (Real.log_pos ((one_lt_inv₀ hδ0).mpr hδ1)).le
  have hrhs :
      kappaParam (1 / Real.sqrt T) lam Θ * (T : ℝ) +
          Real.log (Fintype.card A) / (1 / Real.sqrt T) +
          Θ * Real.sqrt (1 / 2 * Real.log δ⁻¹ * (T : ℝ)) =
        (1 / 8 * (1 + 2 * lam) ^ 2 * Θ ^ 2 + Real.log (Fintype.card A) +
          Θ * Real.sqrt (1 / 2 * Real.log δ⁻¹)) * Real.sqrt T := by
    have h1 :
        kappaParam (1 / Real.sqrt T) lam Θ * (T : ℝ) =
          (1 / 8 * (1 + 2 * lam) ^ 2 * Θ ^ 2) * Real.sqrt T := by
      rw [kappaParam_def]
      calc
        1 / Real.sqrt T / 8 * (1 + 2 * lam) ^ 2 * Θ ^ 2 * (T : ℝ)
          = (1 / 8 * (1 + 2 * lam) ^ 2 * Θ ^ 2) * ((T : ℝ) / Real.sqrt T) := by ring
        _ = (1 / 8 * (1 + 2 * lam) ^ 2 * Θ ^ 2) *
              ((Real.sqrt T * Real.sqrt T) / Real.sqrt T) := by
            rw [Real.mul_self_sqrt hT_pos.le]
        _ = (1 / 8 * (1 + 2 * lam) ^ 2 * Θ ^ 2) * Real.sqrt T := by
            rw [mul_div_cancel_right₀ _ hsqrt_pos.ne']
    have h2 :
        Real.log (Fintype.card A) / (1 / Real.sqrt T) =
          Real.log (Fintype.card A) * Real.sqrt T := by
      rw [one_div, div_inv_eq_mul]
    rw [h1, h2, Real.sqrt_mul hlog_nonneg (T : ℝ)]
    ring
  simpa only [hrhs] using hreg

/-- High-probability static regret bound instantiated on the multi-server network resource
reservation space `NetworkReservation m` and cost model `NetworkCostModel N`. -/
theorem network_regret_high_prob {N : ℕ} (m : Fin N → ℕ) (hm : ∀ n, 1 ≤ m n)
    (M : NetworkCostModel N) (hM : M.IsNonneg)
    (hV : ∀ n, Continuous (M.fV n)) (hT : ∀ n m', Continuous (M.fT n m'))
    (B : ℕ → NetworkReservation m) (v Θ η lam : ℝ) (T : ℕ) (δ : ℝ)
    (hv : 0 < v)
    (hRΘ : ∀ A : NetworkReservation m, reservationCost M A.toNat ≤ Θ)
    (hVΘ : ∀ (A B' : NetworkReservation m) (d : Fin N → Fin N → ℝ),
      IsFeasibleTransfer A.toNat B'.toNat d →
      IsMinOn (transferObjective M A.toNat B'.toNat)
        {d' | IsFeasibleTransfer A.toNat B'.toNat d'} d →
      violationCost M A.toNat B'.toNat d ≤ Θ)
    (hTΘ : ∀ (A B' : NetworkReservation m) (d : Fin N → Fin N → ℝ),
      IsFeasibleTransfer A.toNat B'.toNat d →
      IsMinOn (transferObjective M A.toNat B'.toNat)
        {d' | IsFeasibleTransfer A.toNat B'.toNat d'} d →
      transferCost M d ≤ Θ)
    (hΘ : 0 < Θ) (hlam : 0 ≤ lam) (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hG : (hindsightFeasibleSet
      (fun A B' : NetworkReservation m ↦ combinedCost M A.toNat B'.toNat) B v T).Nonempty) :
    1 - δ ≤ (trajMeasure (@expAlgoDist (NetworkReservation m) _
      (nonempty_networkReservation hm)
      (fun A : NetworkReservation m ↦ reservationCost M A.toNat)
      (fun A B' : NetworkReservation m ↦ combinedCost M A.toNat B'.toNat) B v η lam)).real
      {ω : TrajSpace (NetworkReservation m) |
        (∑ t ∈ Finset.range T, reservationCost M (ω t).toNat) -
          (T : ℝ) * optimalStaticCost
            (fun A : NetworkReservation m ↦ reservationCost M A.toNat)
            (hindsightFeasibleSet
              (fun A B' : NetworkReservation m ↦ combinedCost M A.toNat B'.toNat) B v T) hG ≤
        kappaParam η lam Θ * (T : ℝ) + Real.log (∏ n : Fin N, m n) / η +
          Θ * Real.sqrt (1 / 2 * Real.log δ⁻¹ * (T : ℝ))} := by
  classical
  have : Nonempty (NetworkReservation m) := nonempty_networkReservation hm
  choose dOpt hdOpt_feas hdOpt_min using
    fun A B' : NetworkReservation m ↦ exists_isMinOn_transferObjective M hV hT A.toNat B'.toNat
  let C : NetworkReservation m → ℝ := fun A ↦ reservationCost M A.toNat
  let C_V : NetworkReservation m → NetworkReservation m → ℝ :=
    fun A B' ↦ violationCost M A.toNat B'.toNat (dOpt A B')
  let C_T : NetworkReservation m → NetworkReservation m → ℝ :=
    fun A B' ↦ transferCost M (dOpt A B')
  have hC0 : ∀ A, 0 ≤ C A := fun A ↦ reservationCost_nonneg M hM A.toNat
  have hCV : ∀ A B', |C_V A B'| ≤ Θ := by
    intro A B'
    rw [abs_of_nonneg (violationCost_nonneg M hM A.toNat B'.toNat (dOpt A B'))]
    exact hVΘ A B' (dOpt A B') (hdOpt_feas A B') (hdOpt_min A B')
  have hCT : ∀ A B', |C_T A B'| ≤ Θ := by
    intro A B'
    rw [abs_of_nonneg (transferCost_nonneg M hM (dOpt A B'))]
    exact hTΘ A B' (dOpt A B') (hdOpt_feas A B') (hdOpt_min A B')
  have hC₀_eq :
      (fun A B' ↦ C_V A B' + C_T A B') =
        (fun A B' : NetworkReservation m ↦ combinedCost M A.toNat B'.toNat) := by
    ext A B'
    rw [combinedCost_def,
      optimalTransferCost_eq_of_isMinOn M (hdOpt_feas A B') (hdOpt_min A B'),
      transferObjective_def, add_comm]
  have hG' : (hindsightFeasibleSet (fun A B' ↦ C_V A B' + C_T A B') B v T).Nonempty := by
    simpa [hC₀_eq] using hG
  have hreg := regret_high_prob
    C C_V C_T B v Θ η lam T δ hv hC0 hRΘ hCV hCT hΘ hlam hη hδ0 hδ1 hG'
  dsimp only [C] at hreg
  rw [card_networkReservation, Nat.cast_prod] at hreg
  simpa only [hC₀_eq] using hreg

end HighProbabilityRegretBounds

end Papers.arxiv_2405_02373
