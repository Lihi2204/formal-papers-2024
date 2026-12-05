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

public import Papers.arxiv_2405_02373.Algorithm
public import Papers.arxiv_2405_02373.NetworkModel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Cumulative Constraint Violation Bounds

This module formalizes the finite-horizon and asymptotic time-averaged expected constraint
violation bounds for the exponentially weighted algorithm with long-term constraints from
`arXiv:2405.02373v1`.

## Main declarations

- `Papers.arxiv_2405_02373.timeAvgExpectedViolation`: time-averaged expected cumulative
  constraint violation penalty over horizon `T`.
- `Papers.arxiv_2405_02373.constraint_violation_bound_sharp`: finite-horizon upper bound on
  `timeAvgExpectedViolation` retaining the algorithm's average reservation cost offset.
- `Papers.arxiv_2405_02373.constraint_violation_bound`: finite-horizon upper bound on
  `timeAvgExpectedViolation` in terms of the hindsight static benchmark cost.
- `Papers.arxiv_2405_02373.constraint_violation_tendsto_zero_of_sqrt_o`: asymptotic vanishing of
  the time-averaged expected constraint violation when $\eta_T = 1 / \sqrt{T}$,
  $\lambda_T \to \infty$, and $\lambda_T / \sqrt{T} \to 0$.
- `Papers.arxiv_2405_02373.constraint_violation_tendsto_zero`: asymptotic vanishing under the
  parameter scaling $\eta_T = 1 / \sqrt{T}$, $\lambda_T \to \infty$, and
  $\lambda_T = o(T^{1/4})$.
- `Papers.arxiv_2405_02373.network_constraint_violation_bound` and
  `Papers.arxiv_2405_02373.network_constraint_violation_tendsto_zero`: specializations to the
  multi-server resource reservation network model.

## Source correspondence

Corresponds to `arXiv:2405.02373v1`:
- Section V-B ("Violation constraint bound", Theorem V.2, eqs. (15)–(16)):
  `timeAvgExpectedViolation`, `constraint_violation_bound_sharp`, `constraint_violation_bound`,
  `constraint_violation_tendsto_zero_of_sqrt_o`, `constraint_violation_tendsto_zero`,
  `network_constraint_violation_bound`, and `network_constraint_violation_tendsto_zero`.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2405_02373

/-! ### Time-Averaged Expected Constraint Violation -/

section TimeAvgViolation

/-- Time-averaged cumulative expected constraint violation penalty
$\frac{1}{T} \sum_{t=0}^{T-1} \mathbb{E}_{P_t}[\digamma(t + 1, a)]$ over horizon `T`. -/
noncomputable def timeAvgExpectedViolation {A : Type*} [Fintype A] (C₀ : A → A → ℝ) (B : ℕ → A)
    (v : ℝ) (P : ℕ → PMF A) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T, expectedCost (fun a ↦ cumViolationPenalty C₀ B v (t + 1) a) (P t)) /
    (T : ℝ)

/-- Definitional unfolding of `timeAvgExpectedViolation`. -/
lemma timeAvgExpectedViolation_def {A : Type*} [Fintype A] (C₀ : A → A → ℝ) (B : ℕ → A)
    (v : ℝ) (P : ℕ → PMF A) (T : ℕ) :
    timeAvgExpectedViolation C₀ B v P T =
      (∑ t ∈ Finset.range T,
        expectedCost (fun a ↦ cumViolationPenalty C₀ B v (t + 1) a) (P t)) / (T : ℝ) := by
  rfl

/-- At horizon `0`, `timeAvgExpectedViolation` vanishes. -/
@[simp]
lemma timeAvgExpectedViolation_zero {A : Type*} [Fintype A] (C₀ : A → A → ℝ) (B : ℕ → A)
    (v : ℝ) (P : ℕ → PMF A) :
    timeAvgExpectedViolation C₀ B v P 0 = 0 := by
  simp [timeAvgExpectedViolation_def]

/-- Nonnegativity of `timeAvgExpectedViolation`. -/
lemma timeAvgExpectedViolation_nonneg {A : Type*} [Fintype A] (C₀ : A → A → ℝ) (B : ℕ → A)
    (v : ℝ) (P : ℕ → PMF A) (T : ℕ) :
    0 ≤ timeAvgExpectedViolation C₀ B v P T := by
  rw [timeAvgExpectedViolation_def]
  refine div_nonneg (Finset.sum_nonneg fun t _ ↦ ?_) (Nat.cast_nonneg T)
  exact expectedCost_nonneg (P t) fun a ↦ cumViolationPenalty_nonneg C₀ B v (t + 1) a

end TimeAvgViolation

/-! ### Finite-Horizon Constraint Violation Upper Bounds -/

section FiniteHorizonBounds

/-- Sharp finite-horizon upper bound on the time-averaged expected constraint violation of the
exponentially weighted algorithm, retaining the algorithm's average reservation cost offset. -/
theorem constraint_violation_bound_sharp {A : Type*} [Fintype A] [Nonempty A]
    (C : A → ℝ) (C_V C_T : A → A → ℝ) (B : ℕ → A) (v Θ η lam : ℝ) {T : ℕ}
    (hT : 1 ≤ T) (hv : 0 < v) (hC0 : ∀ a, 0 ≤ C a) (hCΘ : ∀ a, C a ≤ Θ)
    (hCV : ∀ a b, |C_V a b| ≤ Θ) (hCT : ∀ a b, |C_T a b| ≤ Θ)
    (hΘ : 0 < Θ) (hη : 0 < η) (hlam : 0 < lam)
    (hG : (hindsightFeasibleSet (fun a b ↦ C_V a b + C_T a b) B v T).Nonempty) :
    timeAvgExpectedViolation (fun a b ↦ C_V a b + C_T a b) B v
      (expAlgoDist C (fun a b ↦ C_V a b + C_T a b) B v η lam) T ≤
      (optimalStaticCost C (hindsightFeasibleSet (fun a b ↦ C_V a b + C_T a b) B v T) hG -
        (∑ t ∈ Finset.range T,
          expectedCost C (expAlgoDist C (fun a b ↦ C_V a b + C_T a b) B v η lam t)) /
          (T : ℝ)) / lam +
        Real.log (Fintype.card A) / ((T : ℝ) * lam * η) +
        kappaParam η lam Θ / lam := by
  let C₀ : A → A → ℝ := fun a b ↦ C_V a b + C_T a b
  let ℓ : ℕ → A → ℝ := penalizedLoss C C₀ B v lam
  let P : ℕ → PMF A := expAlgoDist C C₀ B v η lam
  have hC₀ : ∀ a b, C₀ a b ≤ 2 * Θ := fun a b ↦ by
    have h1 : C_V a b ≤ Θ := (le_abs_self _).trans (hCV a b)
    have h2 : C_T a b ≤ Θ := (le_abs_self _).trans (hCT a b)
    linarith
  have hab : 0 ≤ (1 + 2 * lam) * Θ := mul_nonneg (by linarith) hΘ.le
  have hℓ : ∀ t < T, ∀ a, ℓ t a ∈ Set.Icc 0 ((1 + 2 * lam) * Θ) :=
    fun t _ a ↦ penalizedLoss_mem_Icc B hC0 hCΘ hC₀ hv hΘ.le hlam.le t a
  obtain ⟨aStar, haStar_mem, haStar_eq⟩ :=
    exists_mem_optimalStaticCost_eq C (hindsightFeasibleSet C₀ B v T) hG
  have hcard_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hq : ∀ e, 0 < (PMF.pure aStar e).toReal →
      0 < (ProbabilityTheory.uniformPMF A e).toReal := fun e _ ↦ by
    rw [ProbabilityTheory.toReal_uniformPMF_apply]
    exact inv_pos.mpr hcard_pos
  have hhedge := ProbabilityTheory.cumLearnerLoss_hedgeForecaster_sub_le
    (ProbabilityTheory.uniformPMF A) hab hℓ hη (PMF.pure aStar) hq
  have hP : ProbabilityTheory.hedgeForecaster (ProbabilityTheory.uniformPMF A) ℓ η = P :=
    funext fun t ↦ (expAlgoDist_def C C₀ B v η lam t).symm
  rw [hP] at hhedge
  have hcum := cumLearnerLoss_penalizedLoss_eq C C₀ B v lam P T
  have hcumC : ProbabilityTheory.cumLearnerLoss (fun _ ↦ C) P T =
      ∑ t ∈ Finset.range T, expectedCost C (P t) := by
    simp only [ProbabilityTheory.cumLearnerLoss_def, expectedCost_def]
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hviol_sum :
      (∑ t ∈ Finset.range T, expectedCost (fun a ↦ cumViolationPenalty C₀ B v (t + 1) a) (P t)) =
        (T : ℝ) * timeAvgExpectedViolation C₀ B v P T := by
    rw [timeAvgExpectedViolation_def]
    field_simp [hT_pos.ne']
  have hfeas : ∀ s ≤ T, cumViolationPenalty C₀ B v s aStar = 0 :=
    cumViolationPenalty_eq_zero_of_feasible
      ((mem_hindsightFeasibleSet_iff C₀ B v T aStar).mp haStar_mem)
  have hpen_zero : ∀ t ∈ Finset.range T, ℓ t aStar = C aStar := by
    intro t ht
    dsimp only [ℓ]
    rw [penalizedLoss_def, hfeas (t + 1) (Finset.mem_range.mp ht), mul_zero, add_zero]
  have hcomp : (∑ t ∈ Finset.range T, ∑ e : A, (PMF.pure aStar e).toReal * ℓ t e) =
      (T : ℝ) * optimalStaticCost C (hindsightFeasibleSet C₀ B v T) hG := by
    rw [← ProbabilityTheory.cumLearnerLoss_def, ProbabilityTheory.cumLearnerLoss_const_pure,
      ProbabilityTheory.cumExpertLoss_def, Finset.sum_congr rfl hpen_zero, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, haStar_eq]
  have hkl : (∑ e : A, (PMF.pure aStar e).toReal *
      Real.log ((PMF.pure aStar e).toReal / (ProbabilityTheory.uniformPMF A e).toReal)) =
      Real.log (Fintype.card A) := by
    classical
    rw [Finset.sum_eq_single aStar]
    · simp [div_inv_eq_mul]
    · intro e _ hne
      simp [PMF.pure_apply, hne]
    · intro hmem
      exact absurd (Finset.mem_univ aStar) hmem
  rw [hcum, hcumC, hviol_sum, hcomp, hkl] at hhedge
  have hkap : η * (T : ℝ) * ((1 + 2 * lam) * Θ - 0) ^ 2 / 8 = (T : ℝ) * kappaParam η lam Θ := by
    rw [kappaParam_def]
    ring
  rw [hkap] at hhedge
  have hmul : (T : ℝ) * lam * timeAvgExpectedViolation C₀ B v P T ≤
      (T : ℝ) * optimalStaticCost C (hindsightFeasibleSet C₀ B v T) hG -
        (∑ t ∈ Finset.range T, expectedCost C (P t)) +
        η⁻¹ * Real.log (Fintype.card A) + (T : ℝ) * kappaParam η lam Θ := by
    linarith
  have hTlam_pos : 0 < (T : ℝ) * lam := mul_pos hT_pos hlam
  have hdiv := div_le_div_of_nonneg_right hmul hTlam_pos.le
  have hlhs : ((T : ℝ) * lam * timeAvgExpectedViolation C₀ B v P T) / ((T : ℝ) * lam) =
      timeAvgExpectedViolation C₀ B v P T := by
    field_simp [hT_pos.ne', hlam.ne']
  have hrhs : ((T : ℝ) * optimalStaticCost C (hindsightFeasibleSet C₀ B v T) hG -
      (∑ t ∈ Finset.range T, expectedCost C (P t)) +
      η⁻¹ * Real.log (Fintype.card A) + (T : ℝ) * kappaParam η lam Θ) / ((T : ℝ) * lam) =
      (optimalStaticCost C (hindsightFeasibleSet C₀ B v T) hG -
        (∑ t ∈ Finset.range T, expectedCost C (P t)) / (T : ℝ)) / lam +
        Real.log (Fintype.card A) / ((T : ℝ) * lam * η) + kappaParam η lam Θ / lam := by
    field_simp [hT_pos.ne', hlam.ne', hη.ne']
  rw [hlhs, hrhs] at hdiv
  exact hdiv

/-- Finite-horizon upper bound on the time-averaged expected constraint violation of the
exponentially weighted algorithm in terms of the hindsight static benchmark cost. -/
theorem constraint_violation_bound {A : Type*} [Fintype A] [Nonempty A]
    (C : A → ℝ) (C_V C_T : A → A → ℝ) (B : ℕ → A) (v Θ η lam : ℝ) {T : ℕ}
    (hT : 1 ≤ T) (hv : 0 < v) (hC0 : ∀ a, 0 ≤ C a) (hCΘ : ∀ a, C a ≤ Θ)
    (hCV : ∀ a b, |C_V a b| ≤ Θ) (hCT : ∀ a b, |C_T a b| ≤ Θ)
    (hΘ : 0 < Θ) (hη : 0 < η) (hlam : 0 < lam)
    (hG : (hindsightFeasibleSet (fun a b ↦ C_V a b + C_T a b) B v T).Nonempty) :
    timeAvgExpectedViolation (fun a b ↦ C_V a b + C_T a b) B v
      (expAlgoDist C (fun a b ↦ C_V a b + C_T a b) B v η lam) T ≤
      optimalStaticCost C (hindsightFeasibleSet (fun a b ↦ C_V a b + C_T a b) B v T) hG / lam +
        Real.log (Fintype.card A) / ((T : ℝ) * lam * η) +
        kappaParam η lam Θ / lam := by
  have hsharp :=
    constraint_violation_bound_sharp C C_V C_T B v Θ η lam hT hv hC0 hCΘ hCV hCT hΘ hη hlam hG
  have hsum_nonneg : 0 ≤ (∑ t ∈ Finset.range T,
      expectedCost C (expAlgoDist C (fun a b ↦ C_V a b + C_T a b) B v η lam t)) / (T : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun t _ ↦ expectedCost_nonneg _ hC0) (Nat.cast_nonneg T)
  have hdiv_le :
      (optimalStaticCost C (hindsightFeasibleSet (fun a b ↦ C_V a b + C_T a b) B v T) hG -
        (∑ t ∈ Finset.range T,
          expectedCost C (expAlgoDist C (fun a b ↦ C_V a b + C_T a b) B v η lam t)) /
          (T : ℝ)) / lam ≤
      optimalStaticCost C (hindsightFeasibleSet (fun a b ↦ C_V a b + C_T a b) B v T) hG / lam :=
    div_le_div_of_nonneg_right (sub_le_self _ hsum_nonneg) hlam.le
  linarith

end FiniteHorizonBounds

/-! ### Asymptotic Constraint Satisfaction -/

section AsymptoticBounds

/-- Asymptotic vanishing of the time-averaged expected constraint violation when
$\eta_T = 1 / \sqrt{T}$, $\lambda_T \to \infty$, and $\lambda_T / \sqrt{T} \to 0$. -/
theorem constraint_violation_tendsto_zero_of_sqrt_o {A : Type*} [Fintype A] [Nonempty A]
    (C : A → ℝ) (C_V C_T : A → A → ℝ) (B : ℕ → A) (v Θ : ℝ) (lam : ℕ → ℝ)
    (hv : 0 < v) (hC0 : ∀ a, 0 ≤ C a) (hCΘ : ∀ a, C a ≤ Θ)
    (hCV : ∀ a b, |C_V a b| ≤ Θ) (hCT : ∀ a b, |C_T a b| ≤ Θ) (hΘ : 0 < Θ)
    (hlam_pos : ∀ T, 0 < lam T)
    (hlam_top : Filter.Tendsto lam Filter.atTop Filter.atTop)
    (hlam_o : Filter.Tendsto (fun T : ℕ ↦ lam T / Real.sqrt T) Filter.atTop (nhds 0))
    (hG : ∀ T, (hindsightFeasibleSet (fun a b ↦ C_V a b + C_T a b) B v T).Nonempty) :
    Filter.Tendsto
      (fun T : ℕ ↦ timeAvgExpectedViolation (fun a b ↦ C_V a b + C_T a b) B v
        (expAlgoDist C (fun a b ↦ C_V a b + C_T a b) B v (1 / Real.sqrt T) (lam T)) T)
      Filter.atTop (nhds 0) := by
  let C₀ : A → A → ℝ := fun a b ↦ C_V a b + C_T a b
  let f : ℕ → ℝ := fun T ↦
    timeAvgExpectedViolation C₀ B v (expAlgoDist C C₀ B v (1 / Real.sqrt T) (lam T)) T
  let g : ℕ → ℝ := fun T ↦
    Θ / lam T + Real.log (Fintype.card A) / (lam T * Real.sqrt T) +
      (Θ ^ 2 / 8) * (1 / (lam T * Real.sqrt T) + 4 / Real.sqrt T + 4 * (lam T / Real.sqrt T))
  have hf_nonneg : ∀ᶠ T in Filter.atTop, 0 ≤ f T :=
    Filter.Eventually.of_forall fun T ↦ timeAvgExpectedViolation_nonneg C₀ B v _ T
  have hf_le : ∀ᶠ T in Filter.atTop, f T ≤ g T := by
    refine Filter.eventually_atTop.2 ⟨1, fun T hT ↦ ?_⟩
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
    have hη_pos : 0 < 1 / Real.sqrt T := one_div_pos.mpr hsqrt_pos
    have hbound := constraint_violation_bound C C_V C_T B v Θ (1 / Real.sqrt T) (lam T)
      hT hv hC0 hCΘ hCV hCT hΘ hη_pos (hlam_pos T) (hG T)
    obtain ⟨aStar, _, haStar_eq⟩ :=
      exists_mem_optimalStaticCost_eq C (hindsightFeasibleSet C₀ B v T) (hG T)
    have hopt_le :
        optimalStaticCost C (hindsightFeasibleSet C₀ B v T) (hG T) / lam T ≤ Θ / lam T :=
      div_le_div_of_nonneg_right (haStar_eq ▸ hCΘ aStar) (hlam_pos T).le
    have hsq : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
    have hlog_eq : Real.log (Fintype.card A) / ((T : ℝ) * lam T * (1 / Real.sqrt T)) =
        Real.log (Fintype.card A) / (lam T * Real.sqrt T) := by
      calc
        Real.log (Fintype.card A) / ((T : ℝ) * lam T * (1 / Real.sqrt T))
          = Real.log (Fintype.card A) * Real.sqrt T / ((T : ℝ) * lam T) := by
            field_simp [hT_pos.ne', hsqrt_pos.ne', (hlam_pos T).ne']
        _ = Real.log (Fintype.card A) * Real.sqrt T / (Real.sqrt T * Real.sqrt T * lam T) := by
            rw [hsq]
        _ = Real.log (Fintype.card A) / (lam T * Real.sqrt T) := by
            field_simp [hsqrt_pos.ne', (hlam_pos T).ne']
    have hkap_eq : kappaParam (1 / Real.sqrt T) (lam T) Θ / lam T =
        (Θ ^ 2 / 8) *
          (1 / (lam T * Real.sqrt T) + 4 / Real.sqrt T + 4 * (lam T / Real.sqrt T)) := by
      rw [kappaParam_def]
      field_simp [hsqrt_pos.ne', (hlam_pos T).ne']
      ring
    dsimp only [f, g]
    linarith
  have hinv_lam : Filter.Tendsto (fun T : ℕ ↦ (lam T)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hlam_top
  have hsqrt_top : Filter.Tendsto (fun T : ℕ ↦ Real.sqrt T) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_sqrt : Filter.Tendsto (fun T : ℕ ↦ (Real.sqrt T)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_top
  have hinv_prod : Filter.Tendsto (fun T : ℕ ↦ 1 / (lam T * Real.sqrt T)) Filter.atTop (nhds 0) :=
    by simpa [one_div, mul_comm] using hinv_lam.mul hinv_sqrt
  have hterm1 : Filter.Tendsto (fun T : ℕ ↦ Θ / lam T) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Θ)).mul hinv_lam
  have hterm2 :
      Filter.Tendsto (fun T : ℕ ↦ Real.log (Fintype.card A) / (lam T * Real.sqrt T))
        Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv, one_div] using
      (tendsto_const_nhds (x := Real.log (Fintype.card A))).mul hinv_prod
  have hterm3a : Filter.Tendsto (fun T : ℕ ↦ 4 / Real.sqrt T) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (4 : ℝ))).mul hinv_sqrt
  have hterm3b :
      Filter.Tendsto (fun T : ℕ ↦ 4 * (lam T / Real.sqrt T)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul hlam_o
  have hterm3 : Filter.Tendsto
      (fun T : ℕ ↦ (Θ ^ 2 / 8) *
        (1 / (lam T * Real.sqrt T) + 4 / Real.sqrt T + 4 * (lam T / Real.sqrt T)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := Θ ^ 2 / 8)).mul ((hinv_prod.add hterm3a).add hterm3b)
  have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds 0) := by
    simpa [g] using (hterm1.add hterm2).add hterm3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_tendsto hf_nonneg hf_le

/-- Asymptotic vanishing of the time-averaged expected constraint violation under the standard
parameter scaling $\eta_T = 1 / \sqrt{T}$, $\lambda_T \to \infty$, and
$\lambda_T = o(T^{1/4})$. -/
theorem constraint_violation_tendsto_zero {A : Type*} [Fintype A] [Nonempty A]
    (C : A → ℝ) (C_V C_T : A → A → ℝ) (B : ℕ → A) (v Θ : ℝ) (lam : ℕ → ℝ)
    (hv : 0 < v) (hC0 : ∀ a, 0 ≤ C a) (hCΘ : ∀ a, C a ≤ Θ)
    (hCV : ∀ a b, |C_V a b| ≤ Θ) (hCT : ∀ a b, |C_T a b| ≤ Θ) (hΘ : 0 < Θ)
    (hlam_pos : ∀ T, 0 < lam T)
    (hlam_top : Filter.Tendsto lam Filter.atTop Filter.atTop)
    (hlam_o : Filter.Tendsto (fun T : ℕ ↦ lam T / (T : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop (nhds 0))
    (hG : ∀ T, (hindsightFeasibleSet (fun a b ↦ C_V a b + C_T a b) B v T).Nonempty) :
    Filter.Tendsto
      (fun T : ℕ ↦ timeAvgExpectedViolation (fun a b ↦ C_V a b + C_T a b) B v
        (expAlgoDist C (fun a b ↦ C_V a b + C_T a b) B v (1 / Real.sqrt T) (lam T)) T)
      Filter.atTop (nhds 0) := by
  have hneg : Filter.Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (-(1 / 4 : ℝ))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hprod := hlam_o.mul hneg
  rw [mul_zero] at hprod
  have hsqrt_o : Filter.Tendsto (fun T : ℕ ↦ lam T / Real.sqrt T) Filter.atTop (nhds 0) := by
    refine Filter.Tendsto.congr' ?_ hprod
    refine Filter.eventually_atTop.2 ⟨1, fun T hT ↦ ?_⟩
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hpow_pos : (0 : ℝ) < (T : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hT_pos (1 / 4)
    have hsqrt_eq : Real.sqrt T = (T : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT_pos (1 / 4) (1 / 4)]
      norm_num
    dsimp only
    rw [Real.rpow_neg hT_pos.le (1 / 4), hsqrt_eq]
    field_simp [hpow_pos.ne']
  exact constraint_violation_tendsto_zero_of_sqrt_o C C_V C_T B v Θ lam hv hC0 hCΘ hCV hCT hΘ
    hlam_pos hlam_top hsqrt_o hG

end AsymptoticBounds

/-! ### Multi-Server Network Model Instantiations -/

section NetworkInstantiation

/-- Finite-horizon upper bound on the time-averaged expected constraint violation for the
multi-server resource reservation network model. -/
theorem network_constraint_violation_bound {N : ℕ} (m : Fin N → ℕ) (hm : ∀ n, 1 ≤ m n)
    (M : NetworkCostModel N) (hM : M.IsNonneg)
    (hV : ∀ n, Continuous (M.fV n)) (hT : ∀ n m', Continuous (M.fT n m'))
    (B : ℕ → NetworkReservation m) (v Θ η lam : ℝ) {T : ℕ} (hT1 : 1 ≤ T) (hv : 0 < v)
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
    (hΘ : 0 < Θ) (hη : 0 < η) (hlam : 0 < lam)
    (hG : (hindsightFeasibleSet
      (fun A B' : NetworkReservation m ↦ combinedCost M A.toNat B'.toNat) B v T).Nonempty) :
    timeAvgExpectedViolation (fun A B' : NetworkReservation m ↦ combinedCost M A.toNat B'.toNat) B v
      (@expAlgoDist (NetworkReservation m) _ (nonempty_networkReservation hm)
        (fun A : NetworkReservation m ↦ reservationCost M A.toNat)
        (fun A B' : NetworkReservation m ↦ combinedCost M A.toNat B'.toNat) B v η lam) T ≤
      optimalStaticCost (fun A : NetworkReservation m ↦ reservationCost M A.toNat)
        (hindsightFeasibleSet
          (fun A B' : NetworkReservation m ↦ combinedCost M A.toNat B'.toNat) B v T) hG / lam +
        Real.log (∏ n : Fin N, m n) / ((T : ℝ) * lam * η) +
        kappaParam η lam Θ / lam := by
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
    simpa only [hC₀_eq] using hG
  have hbound := @constraint_violation_bound (NetworkReservation m) _
    (nonempty_networkReservation hm) C C_V C_T B v Θ η lam T hT1 hv hC0 hRΘ hCV hCT hΘ hη hlam hG'
  rw [card_networkReservation m, Nat.cast_prod] at hbound
  simpa only [C, hC₀_eq] using hbound

/-- Asymptotic vanishing of the time-averaged expected constraint violation for the
multi-server resource reservation network model under $\eta_T = 1 / \sqrt{T}$,
$\lambda_T \to \infty$, and $\lambda_T = o(T^{1/4})$. -/
theorem network_constraint_violation_tendsto_zero {N : ℕ} (m : Fin N → ℕ) (hm : ∀ n, 1 ≤ m n)
    (M : NetworkCostModel N) (hM : M.IsNonneg)
    (hV : ∀ n, Continuous (M.fV n)) (hT : ∀ n m', Continuous (M.fT n m'))
    (B : ℕ → NetworkReservation m) (v Θ : ℝ) (lam : ℕ → ℝ) (hv : 0 < v)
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
    (hΘ : 0 < Θ) (hlam_pos : ∀ T, 0 < lam T)
    (hlam_top : Filter.Tendsto lam Filter.atTop Filter.atTop)
    (hlam_o : Filter.Tendsto (fun T : ℕ ↦ lam T / (T : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop (nhds 0))
    (hG : ∀ T, (hindsightFeasibleSet
      (fun A B' : NetworkReservation m ↦ combinedCost M A.toNat B'.toNat) B v T).Nonempty) :
    Filter.Tendsto
      (fun T : ℕ ↦ timeAvgExpectedViolation
        (fun A B' : NetworkReservation m ↦ combinedCost M A.toNat B'.toNat) B v
        (@expAlgoDist (NetworkReservation m) _ (nonempty_networkReservation hm)
          (fun A : NetworkReservation m ↦ reservationCost M A.toNat)
          (fun A B' : NetworkReservation m ↦ combinedCost M A.toNat B'.toNat)
          B v (1 / Real.sqrt T) (lam T)) T)
      Filter.atTop (nhds 0) := by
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
  have hG' : ∀ T, (hindsightFeasibleSet (fun A B' ↦ C_V A B' + C_T A B') B v T).Nonempty :=
    fun T ↦ by simpa only [hC₀_eq] using hG T
  have htend := @constraint_violation_tendsto_zero (NetworkReservation m) _
    (nonempty_networkReservation hm) C C_V C_T B v Θ lam hv hC0 hRΘ hCV hCT hΘ hlam_pos hlam_top
    hlam_o hG'
  simpa only [C, hC₀_eq] using htend

end NetworkInstantiation

end Papers.arxiv_2405_02373
