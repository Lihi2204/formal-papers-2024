module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parsa Moradi, Behrooz Tahmasebi, Mohammad
   Ali Maddah-Ali, "Coded Computing for Resilient Distributed Computing: A Learning-Theoretic
   Framework", arXiv:2406.00300 (v3), https://arxiv.org/abs/2406.00300. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.IntervalSobolevRKHS
public import PaperLib.NumericalAnalysis.Approximation.SmoothingSpline
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Problem Setting, Risk Decomposition, and Scalar 1D Decoder Design

Core definitions, stochastic worker-straggler/noise model, risk decomposition, and second-order
smoothing-spline decoder design for Learning-Theoretic Coded Computing (`LeTCC`).

## Source correspondence
`neurips_2024.tex` (`arXiv:2406.00300v3`):
* `\label{sec:framework}`, `\label{lem:lt}`:
  `Vec`, `IsStragglerProcess`, `IsWorkerNoise`, `StragglerNoiseIndep`, `letccEst`, `letccRisk`,
  `decLoss`, `encLoss`, `letccRisk_le_decLoss_add_encLoss`, `encLoss_le_of_lipschitz`,
  `letccRiskScalar_le_decLossScalar_add_encLossScalar`, `encLoss_scalar_le_of_lipschitz`.
* `\label{sec:mainreults}`, `\label{eq:dec_sol_form}`:
  `subKnots`, `subNoise`, `decoderObjective`, `optimalDecoderLinear`, `optimalDecoder`,
  `isMinOn_optimalDecoder`, `optimalDecoder_unique`, `optimalDecoder_eq_affine_add_kernel`.
-/

public section
noncomputable section
namespace Papers.arxiv_2406_00300

open MeasureTheory Set SmoothingSpline intervalIntegral
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. General Vector-Valued LeTCC Problem Setting and Risk Decomposition -/

/-- Canonical `d`-dimensional Euclidean carrier `ℝ^d` under standard Lean axioms. -/
abbrev Vec (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Isometric scalar embedding `ℝ → Vec 1`. -/
def toVec1 (r : ℝ) : Vec 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ r)

@[simp, grind =] theorem toVec1_apply (r : ℝ) (i : Fin 1) : toVec1 r i = r := by rfl

private lemma norm_toVec1_sub_sq (a b : ℝ) : ‖toVec1 a - toVec1 b‖ ^ 2 = (a - b) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.univ_unique, Finset.sum_singleton]; rfl

/-- Random non-straggler worker subset process with measurable fibers and `N - S ≤ (ℱ ω).card`. -/
structure IsStragglerProcess {Ω_prob : Type*} [MeasurableSpace Ω_prob] (N S : ℕ)
    (ℱ : Ω_prob → Finset (Fin N)) : Prop where
  /-- Every subset fiber `{ω | ℱ ω = A}` is measurable. -/
  measurableSet_eq : ∀ A : Finset (Fin N), MeasurableSet {ω | ℱ ω = A}
  /-- At most `S` workers are stragglers on every sample `ω`. -/
  card_ge : ∀ ω, N - S ≤ (ℱ ω).card

section StochasticModel
variable {Ω_prob : Type*} [MeasurableSpace Ω_prob] {N S m : ℕ} {ℱ : Ω_prob → Finset (Fin N)}

/-- Subsets with fewer than `N - S` workers have empty fiber under `IsStragglerProcess`. -/
theorem IsStragglerProcess.fiber_eq_empty_of_lt (hℱ : IsStragglerProcess N S ℱ)
    {A : Finset (Fin N)} (hA : A.card < N - S) : {ω | ℱ ω = A} = ∅ :=
  Set.eq_empty_of_forall_notMem fun ω hω ↦ (hA.not_ge (hω ▸ hℱ.card_ge ω)).elim

/-- Any function of `ℱ ω` is measurable under `IsStragglerProcess`. -/
theorem IsStragglerProcess.measurable_comp {α : Type*} [MeasurableSpace α]
    (hℱ : IsStragglerProcess N S ℱ) (g : Finset (Fin N) → α) :
    Measurable fun ω ↦ g (ℱ ω) := fun s _ ↦ by
  classical
  have hp : (fun ω ↦ g (ℱ ω)) ⁻¹' s =
      ⋃ A ∈ Finset.univ.filter (fun A : Finset (Fin N) ↦ g A ∈ s), {ω | ℱ ω = A} := by ext ω; simp
  exact hp ▸ Finset.measurableSet_biUnion _ fun A _ ↦ hℱ.measurableSet_eq A

/-- Finite-sum expectation expansion for `g (ℱ ω)` over all subsets of `Fin N`. -/
theorem IsStragglerProcess.integral_comp (hℱ : IsStragglerProcess N S ℱ)
    (ℙ : Measure Ω_prob) [IsFiniteMeasure ℙ] (g : Finset (Fin N) → ℝ) :
    ∫ ω, g (ℱ ω) ∂ℙ = ∑ A : Finset (Fin N), ℙ.real {ω | ℱ ω = A} * g A := by
  classical
  have hs : (fun ω ↦ g (ℱ ω)) = fun ω ↦ ∑ A : Finset (Fin N), {ω | ℱ ω = A}.indicator
      (fun _ ↦ g A) ω := by ext ω; simp [Set.indicator_apply]
  rw [hs, integral_finsetSum Finset.univ fun A _ ↦
    (integrable_const (g A)).indicator (hℱ.measurableSet_eq A)]
  exact Finset.sum_congr rfl fun A _ ↦ by
    rw [integral_indicator_const (g A) (hℱ.measurableSet_eq A), smul_eq_mul]

/-- Fiber probabilities of `ℱ` sum to `1` under a probability measure `ℙ`. -/
theorem IsStragglerProcess.sum_measureReal_eq_one (hℱ : IsStragglerProcess N S ℱ)
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] :
    ∑ A : Finset (Fin N), ℙ.real {ω | ℱ ω = A} = 1 := by
  simpa using (hℱ.integral_comp ℙ (fun _ ↦ (1 : ℝ))).symm

/-- Uniform bound over all surviving subsets `A` with `N - S ≤ A.card` bounds `∫ ω, g (ℱ ω) ∂ℙ`. -/
theorem IsStragglerProcess.integral_le_of_forall (hℱ : IsStragglerProcess N S ℱ)
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {g : Finset (Fin N) → ℝ} {M : ℝ}
    (hM : ∀ A : Finset (Fin N), N - S ≤ A.card → g A ≤ M) : ∫ ω, g (ℱ ω) ∂ℙ ≤ M := by
  rw [hℱ.integral_comp ℙ g, ← one_mul M, ← hℱ.sum_measureReal_eq_one ℙ, Finset.sum_mul]
  refine Finset.sum_le_sum fun A _ ↦ ?_
  by_cases hA : N - S ≤ A.card
  · exact mul_le_mul_of_nonneg_left (hM A hA) measureReal_nonneg
  · rw [hℱ.fiber_eq_empty_of_lt (lt_of_not_ge hA), measureReal_empty, zero_mul, zero_mul]

/-- Uniform bound over realized sample subsets `ℱ ω` bounds `∫ ω, g (ℱ ω) ∂ℙ`. -/
theorem IsStragglerProcess.integral_le_of_forall_sample (hℱ : IsStragglerProcess N S ℱ)
    (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] {g : Finset (Fin N) → ℝ} {M : ℝ}
    (hM : ∀ ω : Ω_prob, g (ℱ ω) ≤ M) : ∫ ω, g (ℱ ω) ∂ℙ ≤ M := by
  rw [hℱ.integral_comp ℙ g, ← one_mul M, ← hℱ.sum_measureReal_eq_one ℙ, Finset.sum_mul]
  refine Finset.sum_le_sum fun A _ ↦ ?_
  by_cases hne : {ω | ℱ ω = A}.Nonempty
  · obtain ⟨ω, rfl⟩ := hne
    exact mul_le_mul_of_nonneg_left (hM ω) measureReal_nonneg
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measureReal_empty, zero_mul, zero_mul]

/-- Zero-mean, square-integrable, pairwise uncorrelated worker-noise process `ε`. -/
structure IsWorkerNoise (ℙ : Measure Ω_prob) (σ₀ : ℝ) (ε : Ω_prob → Fin N → Vec m) : Prop where
  /-- Nonnegativity of the noise scale parameter `σ₀`. -/
  sigma_nonneg : 0 ≤ σ₀
  /-- Coordinatewise measurability of `ε`. -/
  measurable_coord : ∀ (n : Fin N) (j : Fin m), Measurable fun ω ↦ ε ω n j
  /-- Square-integrability of each worker noise coordinate. -/
  memLp_two : ∀ (n : Fin N) (j : Fin m), MemLp (fun ω ↦ ε ω n j) 2 ℙ
  /-- Zero mean `𝔼[ε_{n, j}] = 0`. -/
  mean_zero : ∀ (n : Fin N) (j : Fin m), ∫ ω, ε ω n j ∂ℙ = 0
  /-- Second-moment upper bound `𝔼[ε_{n, j}^2] ≤ σ₀^2`. -/
  second_moment_le : ∀ (n : Fin N) (j : Fin m), ∫ ω, (ε ω n j) ^ 2 ∂ℙ ≤ σ₀ ^ 2
  /-- Pairwise uncorrelatedness across distinct worker/coordinate pairs. -/
  uncorrelated : ∀ (n₁ : Fin N) (j₁ : Fin m) (n₂ : Fin N) (j₂ : Fin m),
    (n₁, j₁) ≠ (n₂, j₂) → ∫ ω, ε ω n₁ j₁ * ε ω n₂ j₂ ∂ℙ = 0

/-- Statistical independence between `ℱ` and `ε` under `ℙ` via `ProbabilityTheory.IndepFun`. -/
def StragglerNoiseIndep (ℙ : Measure Ω_prob) (ℱ : Ω_prob → Finset (Fin N))
    (ε : Ω_prob → Fin N → Vec m) : Prop :=
  ProbabilityTheory.IndepFun (fun ω (n : Fin N) ↦ decide (n ∈ ℱ ω))
    (fun ω (n : Fin N) (j : Fin m) ↦ ε ω n j) ℙ

@[simp, grind =] theorem stragglerNoiseIndep_iff (ℙ : Measure Ω_prob) (ℱ : Ω_prob → Finset (Fin N))
    (ε : Ω_prob → Fin N → Vec m) :
    StragglerNoiseIndep ℙ ℱ ε ↔
      ProbabilityTheory.IndepFun (fun ω (n : Fin N) ↦ decide (n ∈ ℱ ω))
        (fun ω (n : Fin N) (j : Fin m) ↦ ε ω n j) ℙ := Iff.rfl

/-- Indicator expectation factorization under `StragglerNoiseIndep` over `{ω | ℱ ω = A}`. -/
theorem integral_indicator_straggler_eq_mul {ℙ : Measure Ω_prob}
    {σ₀ : ℝ} {ε : Ω_prob → Fin N → Vec m} (hℱ : IsStragglerProcess N S ℱ)
    (hε : IsWorkerNoise ℙ σ₀ ε) (hindep : StragglerNoiseIndep ℙ ℱ ε) (A : Finset (Fin N))
    {g : (Fin N → Vec m) → ℝ}
    (hg : Measurable fun e : Fin N → Fin m → ℝ ↦ g (fun n ↦ WithLp.toLp 2 (e n))) :
    ∫ ω in {ω | ℱ ω = A}, g (ε ω) ∂ℙ = ℙ.real {ω | ℱ ω = A} * ∫ ω, g (ε ω) ∂ℙ := by
  let φ : (Fin N → Bool) → ℝ :=
    {b : Fin N → Bool | b = fun n ↦ decide (n ∈ A)}.indicator (fun _ ↦ 1)
  have hX := hℱ.measurable_comp (fun B (n : Fin N) ↦ decide (n ∈ B))
  have hY : Measurable fun ω (n : Fin N) (j : Fin m) ↦ ε ω n j :=
    measurable_pi_iff.mpr fun n ↦ measurable_pi_iff.mpr fun j ↦ hε.measurable_coord n j
  have hφ : Measurable φ := Measurable.of_discrete
  have hmul := (hindep.comp hφ hg).integral_fun_mul_eq_mul_integral
    (hφ.comp hX).aestronglyMeasurable (hg.comp hY).aestronglyMeasurable
  dsimp only [Function.comp_def] at hmul
  have hφ_eq : (fun ω ↦ φ (fun n ↦ decide (n ∈ ℱ ω))) =
      {ω | ℱ ω = A}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; simp [φ, Set.indicator_apply, funext_iff, Finset.ext_iff]
  have hprod : (fun ω ↦ φ (fun n ↦ decide (n ∈ ℱ ω)) *
      g (fun n ↦ WithLp.toLp 2 (fun j ↦ ε ω n j))) = {ω | ℱ ω = A}.indicator (fun ω ↦ g (ε ω)) := by
    ext ω; rw [congrFun hφ_eq ω]; by_cases hω : ℱ ω = A <;> simp [hω]
  rw [hprod, MeasureTheory.integral_indicator (hℱ.measurableSet_eq A), hφ_eq,
    integral_indicator_const (1 : ℝ) (hℱ.measurableSet_eq A), smul_eq_mul, mul_one] at hmul
  exact hmul

/-- Law of total expectation for `G (ℱ ω) (ε ω)` under `StragglerNoiseIndep`. -/
theorem integral_straggler_noise_eq_sum {ℙ : Measure Ω_prob}
    {σ₀ : ℝ} {ε : Ω_prob → Fin N → Vec m} (hℱ : IsStragglerProcess N S ℱ)
    (hε : IsWorkerNoise ℙ σ₀ ε) (hindep : StragglerNoiseIndep ℙ ℱ ε)
    (G : Finset (Fin N) → (Fin N → Vec m) → ℝ)
    (hG_meas : ∀ A : Finset (Fin N), N - S ≤ A.card →
      Measurable fun e : Fin N → Fin m → ℝ ↦ G A (fun n ↦ WithLp.toLp 2 (e n)))
    (hG_int : ∀ A : Finset (Fin N), N - S ≤ A.card → Integrable (fun ω ↦ G A (ε ω)) ℙ) :
    Integrable (fun ω ↦ G (ℱ ω) (ε ω)) ℙ ∧ ∫ ω, G (ℱ ω) (ε ω) ∂ℙ =
      ∑ A : Finset (Fin N) with N - S ≤ A.card, ℙ.real {ω | ℱ ω = A} * ∫ ω, G A (ε ω) ∂ℙ := by
  classical
  let sV := Finset.univ.filter (fun A : Finset (Fin N) ↦ N - S ≤ A.card)
  have hdec : (fun ω ↦ G (ℱ ω) (ε ω)) = fun ω ↦ ∑ A ∈ sV, {ω | ℱ ω = A}.indicator
      (fun ω' ↦ G A (ε ω')) ω := by
    ext ω; rw [Finset.sum_eq_single (ℱ ω)]; · simp [Set.indicator_of_mem]
    · intro A _ hne; simp [Set.indicator_of_notMem, hne.symm]
    · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℱ.card_ge ω⟩)).elim
  have hint : ∀ A ∈ sV, Integrable ({ω | ℱ ω = A}.indicator (fun ω' ↦ G A (ε ω'))) ℙ :=
    fun A hA ↦ (hG_int A (Finset.mem_filter.mp hA).2).indicator (hℱ.measurableSet_eq A)
  refine ⟨hdec ▸ integrable_finsetSum sV hint, ?_⟩; rw [hdec, integral_finsetSum sV hint]
  exact Finset.sum_congr rfl fun A hA ↦ (MeasureTheory.integral_indicator
    (hℱ.measurableSet_eq A)).trans
      (integral_indicator_straggler_eq_mul hℱ hε hindep A (hG_meas A (Finset.mem_filter.mp hA).2))

/-- Fiberwise expectation bound implies global expectation bound under `StragglerNoiseIndep`. -/
theorem integral_straggler_noise_le_of_forall {ℙ : Measure Ω_prob} [IsProbabilityMeasure ℙ]
    {σ₀ : ℝ} {ε : Ω_prob → Fin N → Vec m} (hℱ : IsStragglerProcess N S ℱ)
    (hε : IsWorkerNoise ℙ σ₀ ε) (hindep : StragglerNoiseIndep ℙ ℱ ε)
    (G : Finset (Fin N) → (Fin N → Vec m) → ℝ)
    (hG_meas : ∀ A : Finset (Fin N), N - S ≤ A.card →
      Measurable fun e : Fin N → Fin m → ℝ ↦ G A (fun n ↦ WithLp.toLp 2 (e n)))
    (hG_int : ∀ A : Finset (Fin N), N - S ≤ A.card → Integrable (fun ω ↦ G A (ε ω)) ℙ)
    {M : ℝ} (hM : ∀ A : Finset (Fin N), N - S ≤ A.card → ∫ ω, G A (ε ω) ∂ℙ ≤ M) :
    ∫ ω, G (ℱ ω) (ε ω) ∂ℙ ≤ M := by
  classical
  rw [(integral_straggler_noise_eq_sum hℱ hε hindep G hG_meas hG_int).2]
  have hs := (Finset.sum_subset (Finset.filter_subset (fun A : Finset (Fin N) ↦ N - S ≤ A.card)
    Finset.univ) fun A _ hnot ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      rw [hℱ.fiber_eq_empty_of_lt hnot, measureReal_empty, zero_mul]).trans
    (hℱ.integral_comp ℙ (fun A ↦ ∫ ω', G A (ε ω') ∂ℙ)).symm
  exact hs ▸ hℱ.integral_le_of_forall ℙ hM

/-- Realization-scoped fiberwise expectation bound implies global expectation bound under
`StragglerNoiseIndep`. -/
theorem integral_straggler_noise_le_of_forall_sample {ℙ : Measure Ω_prob} [IsProbabilityMeasure ℙ]
    {σ₀ : ℝ} {ε : Ω_prob → Fin N → Vec m} (hℱ : IsStragglerProcess N S ℱ)
    (hε : IsWorkerNoise ℙ σ₀ ε) (hindep : StragglerNoiseIndep ℙ ℱ ε)
    (G : Finset (Fin N) → (Fin N → Vec m) → ℝ)
    (hG_meas : ∀ A : Finset (Fin N), N - S ≤ A.card →
      Measurable fun e : Fin N → Fin m → ℝ ↦ G A (fun n ↦ WithLp.toLp 2 (e n)))
    (hG_int : ∀ A : Finset (Fin N), N - S ≤ A.card → Integrable (fun ω ↦ G A (ε ω)) ℙ)
    {M : ℝ} (hM : ∀ ω : Ω_prob, ∫ ω', G (ℱ ω) (ε ω') ∂ℙ ≤ M) :
    ∫ ω, G (ℱ ω) (ε ω) ∂ℙ ≤ M := by
  classical
  rw [(integral_straggler_noise_eq_sum hℱ hε hindep G hG_meas hG_int).2]
  have hs := (Finset.sum_subset (Finset.filter_subset (fun A : Finset (Fin N) ↦ N - S ≤ A.card)
    Finset.univ) fun A _ hnot ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      rw [hℱ.fiber_eq_empty_of_lt hnot, measureReal_empty, zero_mul]).trans
    (hℱ.integral_comp ℙ (fun A ↦ ∫ ω', G A (ε ω') ∂ℙ)).symm
  exact hs ▸ hℱ.integral_le_of_forall_sample ℙ (g := fun A ↦ ∫ ω', G A (ε ω') ∂ℙ) hM

/-- Deterministic noiseless worker-noise process (`ε = 0`). -/
def zeroWorkerNoise (Ω_prob : Type*) (N m : ℕ) : Ω_prob → Fin N → Vec m := fun _ _ ↦ 0

@[simp, grind =] theorem zeroWorkerNoise_apply (Ω_prob : Type*) (N m : ℕ) (ω : Ω_prob) (n : Fin N) :
    zeroWorkerNoise Ω_prob N m ω n = 0 := by rfl

/-- Zero worker noise satisfies `IsWorkerNoise` with `σ₀ = 0`. -/
theorem isWorkerNoise_zeroWorkerNoise (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ] :
    IsWorkerNoise ℙ 0 (zeroWorkerNoise Ω_prob N m) :=
  ⟨le_rfl, fun _ _ ↦ measurable_const, fun _ _ ↦ memLp_const 0, fun _ _ ↦ integral_zero Ω_prob ℝ,
   fun _ _ ↦ by simp [zeroWorkerNoise], fun _ _ _ _ _ ↦ by simp [zeroWorkerNoise]⟩

/-- Zero worker noise is independent of any straggler subset process `ℱ`. -/
theorem stragglerNoiseIndep_zeroWorkerNoise (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ]
    (ℱ : Ω_prob → Finset (Fin N)) : StragglerNoiseIndep ℙ ℱ (zeroWorkerNoise Ω_prob N m) :=
  ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t _ _ ↦ by
    change ℙ (_ ∩ (fun _ ↦ fun _ _ ↦ (0 : ℝ)) ⁻¹' t) = _ * ℙ ((fun _ ↦ fun _ _ ↦ (0 : ℝ)) ⁻¹' t)
    by_cases h0 : (fun _ : Fin N ↦ fun _ : Fin m ↦ (0 : ℝ)) ∈ t <;> simp [h0]
end StochasticModel

/-- Finite type of boolean worker masks with at least `N - S` surviving workers. -/
@[ext]
structure StragglerMask (N S : ℕ) : Type where
  /-- Boolean indicator for each worker (`true` = surviving). -/
  mask : Fin N → Bool
  /-- Surviving worker count constraint `N - S ≤ |{n | mask n}|`. -/
  card_ge : N - S ≤ (Finset.univ.filter (fun n ↦ mask n)).card

/-- Finite typeclass on `StragglerMask N S`. -/
instance instFintypeStragglerMask (N S : ℕ) : Fintype (StragglerMask N S) :=
  Fintype.ofEquiv {b : Fin N → Bool // N - S ≤ (Finset.univ.filter (fun n ↦ b n)).card}
    { toFun := fun b ↦ ⟨b.1, b.2⟩
      invFun := fun a ↦ ⟨a.mask, a.card_ge⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Discrete measurable space structure on `StragglerMask N S`. -/
instance instMeasurableSpaceStragglerMask (N S : ℕ) : MeasurableSpace (StragglerMask N S) := ⊤

/-- Discrete measurability on `StragglerMask N S`. -/
instance instDiscreteMeasurableStragglerMask (N S : ℕ) :
    DiscreteMeasurableSpace (StragglerMask N S) := ⟨fun _ ↦ trivial⟩

/-- Every `StragglerMask N S` is nonempty via the all-surviving mask. -/
instance instNonemptyStragglerMask (N S : ℕ) : Nonempty (StragglerMask N S) :=
  ⟨⟨fun _ ↦ true, by simp⟩⟩

/-- Uniform counting probability measure on a nonempty finite discrete space. -/
def unifCountProb (α : Type*) [Fintype α] [MeasurableSpace α] : Measure α :=
  (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count

/-- `unifCountProb α` is a probability measure on any nonempty finite measurable space. -/
instance instIsProbabilityMeasureUnifCountProb (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] : IsProbabilityMeasure (unifCountProb α) :=
  ⟨by simp only [unifCountProb, smul_apply, smul_eq_mul, Measure.count_univ,
        ENat.card_eq_coe_fintype_card]
      exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)⟩

/-- Canonical finite product sample space for straggler subsets and Rademacher worker noise. -/
abbrev CanonicalSample (N S m : ℕ) : Type := StragglerMask N S × (Fin N → Fin m → Bool)
/-- Product probability measure on `CanonicalSample N S m`. -/
def canonicalProb (N S m : ℕ) : Measure (CanonicalSample N S m) :=
  (unifCountProb (StragglerMask N S)).prod (unifCountProb (Fin N → Fin m → Bool))

/-- `canonicalProb N S m` is a probability measure. -/
instance instIsProbabilityMeasureCanonicalProb (N S m : ℕ) :
    IsProbabilityMeasure (canonicalProb N S m) := by dsimp only [canonicalProb]; infer_instance
/-- Canonical straggler subset random variable on `CanonicalSample N S m`. -/
def canonicalStragglers (N S m : ℕ) (ω : CanonicalSample N S m) : Finset (Fin N) :=
  Finset.univ.filter (fun n ↦ ω.1.mask n)
/-- Canonical Rademacher `±σ₀` worker-noise random variable on `CanonicalSample N S m`. -/
def canonicalNoise (N S m : ℕ) (σ₀ : ℝ) (ω : CanonicalSample N S m) (n : Fin N) : Vec m :=
  WithLp.toLp 2 (fun j ↦ if ω.2 n j then σ₀ else -σ₀)

@[simp, grind =] theorem canonicalNoise_apply (N S m : ℕ) (σ₀ : ℝ) (ω : CanonicalSample N S m)
    (n : Fin N) (j : Fin m) : canonicalNoise N S m σ₀ ω n j = if ω.2 n j then σ₀ else -σ₀ := by rfl

/-- `canonicalStragglers` satisfies `IsStragglerProcess`. -/
theorem isStragglerProcess_canonical (N S m : ℕ) :
    IsStragglerProcess N S (canonicalStragglers N S m) :=
  ⟨fun A ↦ measurable_fst (DiscreteMeasurableSpace.forall_measurableSet
    {a : StragglerMask N S | Finset.univ.filter (fun n ↦ a.mask n) = A}), fun ω ↦ ω.1.card_ge⟩

/-- `canonicalStragglers` and `canonicalNoise` are independent under `canonicalProb`. -/
theorem stragglerNoiseIndep_canonical (N S m : ℕ) (σ₀ : ℝ) :
    StragglerNoiseIndep (canonicalProb N S m) (canonicalStragglers N S m)
      (canonicalNoise N S m σ₀) :=
  ProbabilityTheory.indepFun_prod
    (X := fun a : StragglerMask N S ↦
      fun n : Fin N ↦ decide (n ∈ Finset.univ.filter (fun k ↦ a.mask k)))
    (Y := fun b : Fin N → Fin m → Bool ↦ fun n j ↦ if b n j then σ₀ else -σ₀)
    Measurable.of_discrete
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Measurable.of_discrete)

/-- `canonicalNoise` satisfies `IsWorkerNoise` with exact second moment `σ₀^2`. -/
theorem isWorkerNoise_canonical (N S m : ℕ) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) :
    IsWorkerNoise (canonicalProb N S m) σ₀ (canonicalNoise N S m σ₀) ∧ ∀ (n : Fin N) (j : Fin m),
      ∫ ω, (canonicalNoise N S m σ₀ ω n j) ^ 2 ∂(canonicalProb N S m) = σ₀ ^ 2 := by
  have hint_snd : ∀ g : (Fin N → Fin m → Bool) → ℝ, ∫ ω, g ω.2 ∂(canonicalProb N S m) =
      (Fintype.card (Fin N → Fin m → Bool) : ℝ)⁻¹ * ∑ b : Fin N → Fin m → Bool, g b := fun g ↦ by
    rw [canonicalProb, integral_prod (fun ω : CanonicalSample N S m ↦ g ω.2) Integrable.of_finite]
    dsimp only; rw [MeasureTheory.integral_const, probReal_univ, one_smul, unifCountProb,
      MeasureTheory.integral_smul_measure, integral_fintype Integrable.of_finite]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, smul_eq_mul, one_mul]
  have hzero : ∀ (n₀ : Fin N) (j₀ : Fin m) (h : (Fin N → Fin m → Bool) → ℝ),
      (∀ b, h (fun n j ↦ if n = n₀ ∧ j = j₀ then !(b n j) else b n j) = h b) →
      (∑ b : Fin N → Fin m → Bool, (if b n₀ j₀ then σ₀ else -σ₀) * h b) = 0 := fun n₀ j₀ h hh ↦ by
    let fSw : (Fin N → Fin m → Bool) → (Fin N → Fin m → Bool) :=
      fun b n j ↦ if n = n₀ ∧ j = j₀ then !(b n j) else b n j
    have hinv : Function.Involutive fSw := fun b ↦ by
      ext n j; by_cases hc : n = n₀ ∧ j = j₀ <;> simp [fSw, hc]
    have hs := Fintype.sum_equiv ⟨fSw, fSw, fun b ↦ hinv b, fun b ↦ hinv b⟩
      (fun b ↦ (if b n₀ j₀ then σ₀ else -σ₀) * h b)
      (fun b ↦ -((if b n₀ j₀ then σ₀ else -σ₀) * h b)) fun b ↦ by
        change (if b n₀ j₀ then σ₀ else -σ₀) * h b =
          -((if fSw b n₀ j₀ then σ₀ else -σ₀) * h (fSw b))
        dsimp only [fSw]; rw [hh b]; simp only [and_self, ↓reduceIte]; cases b n₀ j₀ <;> simp
    rw [Finset.sum_neg_distrib] at hs; linarith
  have hsq : ∀ (n : Fin N) (j : Fin m),
      ∫ ω, (canonicalNoise N S m σ₀ ω n j) ^ 2 ∂(canonicalProb N S m) = σ₀ ^ 2 := fun n j ↦ by
    have hpt : ∀ ω : CanonicalSample N S m, (canonicalNoise N S m σ₀ ω n j) ^ 2 = σ₀ ^ 2 := by
      intro ω; change (if ω.2 n j then σ₀ else -σ₀) ^ 2 = σ₀ ^ 2; split_ifs <;> ring
    simp_rw [hpt, MeasureTheory.integral_const, probReal_univ, one_smul]
  have hmc : ∀ (n : Fin N) (j : Fin m), Measurable fun ω ↦ canonicalNoise N S m σ₀ ω n j :=
    fun n j ↦ (Measurable.of_discrete
      (f := fun b : Fin N → Fin m → Bool ↦ if b n j then σ₀ else -σ₀)).comp measurable_snd
  refine ⟨⟨hσ₀, hmc, fun n j ↦ MemLp.of_bound (hmc n j).aestronglyMeasurable σ₀ (ae_of_all _
      fun ω ↦ by change ‖if ω.2 n j then σ₀ else -σ₀‖ ≤ σ₀; split_ifs <;> simp [abs_of_nonneg hσ₀]),
    fun n j ↦ by
      change ∫ ω, (fun b : Fin N → Fin m → Bool ↦ if b n j then σ₀ else -σ₀) ω.2
        ∂(canonicalProb N S m) = 0
      rw [hint_snd (fun b ↦ if b n j then σ₀ else -σ₀),
        show (∑ b : Fin N → Fin m → Bool, if b n j then σ₀ else -σ₀) =
          ∑ b : Fin N → Fin m → Bool, (if b n j then σ₀ else -σ₀) * 1 by simp,
        hzero n j _ (fun _ ↦ rfl), mul_zero],
    fun n j ↦ (hsq n j).le, fun n₁ j₁ n₂ j₂ hne ↦ by
      have hne' : ¬(n₂ = n₁ ∧ j₂ = j₁) := fun ⟨e1, e2⟩ ↦ hne (Prod.ext e1.symm e2.symm)
      change ∫ ω, (fun b : Fin N → Fin m → Bool ↦
        (if b n₁ j₁ then σ₀ else -σ₀) * (if b n₂ j₂ then σ₀ else -σ₀)) ω.2
        ∂(canonicalProb N S m) = 0
      rw [hint_snd (fun b ↦ (if b n₁ j₁ then σ₀ else -σ₀) * (if b n₂ j₂ then σ₀ else -σ₀)),
        hzero n₁ j₁ _ (fun _ ↦ by simp [hne']), mul_zero]⟩, hsq⟩

section RiskAndLosses
variable {Ω_prob : Type*} [MeasurableSpace Ω_prob] {K d m : ℕ}

/-- `LeTCC` estimator evaluating the random decoder `u_dec ω` at `α k`. -/
def letccEst (u_dec : Ω_prob → ℝ → Vec m) (α : Fin K → ℝ) (ω : Ω_prob) (k : Fin K) : Vec m :=
  u_dec ω (α k)

omit [MeasurableSpace Ω_prob] in
@[simp, grind =] theorem letccEst_apply (u_dec : Ω_prob → ℝ → Vec m) (α : Fin K → ℝ) (ω : Ω_prob)
    (k : Fin K) : letccEst u_dec α ω k = u_dec ω (α k) := by rfl

/-- Expected mean-squared estimation risk `ℛ(f̂)`. -/
def letccRisk (ℙ : Measure Ω_prob) (x : Fin K → Vec d) (α : Fin K → ℝ) (f : Vec d → Vec m)
    (u_dec : Ω_prob → ℝ → Vec m) : ℝ :=
  ∫ ω, ((1 / (K : ℝ)) * ∑ k : Fin K, ‖u_dec ω (α k) - f (x k)‖ ^ 2) ∂ℙ

theorem letccRisk_def (ℙ : Measure Ω_prob) (x : Fin K → Vec d) (α : Fin K → ℝ) (f : Vec d → Vec m)
    (u_dec : Ω_prob → ℝ → Vec m) :
    letccRisk ℙ x α f u_dec =
      ∫ ω, ((1 / (K : ℝ)) * ∑ k : Fin K, ‖u_dec ω (α k) - f (x k)‖ ^ 2) ∂ℙ := by rfl

/-- Expected decoder generalization loss `ℒ_dec(f̂)`. -/
def decLoss (ℙ : Measure Ω_prob) (α : Fin K → ℝ) (f : Vec d → Vec m) (u_enc : ℝ → Vec d)
    (u_dec : Ω_prob → ℝ → Vec m) : ℝ :=
  ∫ ω, ((2 / (K : ℝ)) * ∑ k : Fin K, ‖u_dec ω (α k) - f (u_enc (α k))‖ ^ 2) ∂ℙ

theorem decLoss_def (ℙ : Measure Ω_prob) (α : Fin K → ℝ) (f : Vec d → Vec m) (u_enc : ℝ → Vec d)
    (u_dec : Ω_prob → ℝ → Vec m) :
    decLoss ℙ α f u_enc u_dec =
      ∫ ω, ((2 / (K : ℝ)) * ∑ k : Fin K, ‖u_dec ω (α k) - f (u_enc (α k))‖ ^ 2) ∂ℙ := by rfl

/-- Deterministic encoder training loss proxy `ℒ_enc(f̂)`. -/
def encLoss (x : Fin K → Vec d) (α : Fin K → ℝ) (f : Vec d → Vec m) (u_enc : ℝ → Vec d) : ℝ :=
  (2 / (K : ℝ)) * ∑ k : Fin K, ‖f (u_enc (α k)) - f (x k)‖ ^ 2

omit [MeasurableSpace Ω_prob] in
theorem encLoss_def (x : Fin K → Vec d) (α : Fin K → ℝ) (f : Vec d → Vec m) (u_enc : ℝ → Vec d) :
    encLoss x α f u_enc = (2 / (K : ℝ)) * ∑ k : Fin K, ‖f (u_enc (α k)) - f (x k)‖ ^ 2 := by rfl

/-- **End-to-end `LeTCC` risk decomposition**. -/
theorem letccRisk_le_decLoss_add_encLoss (ℙ : Measure Ω_prob) [IsProbabilityMeasure ℙ]
    (x : Fin K → Vec d) (α : Fin K → ℝ) (f : Vec d → Vec m) (u_enc : ℝ → Vec d)
    (u_dec : Ω_prob → ℝ → Vec m) (hdec : ∀ k : Fin K, MemLp (fun ω ↦ u_dec ω (α k)) 2 ℙ) :
    letccRisk ℙ x α f u_dec ≤ decLoss ℙ α f u_enc u_dec + encLoss x α f u_enc := by
  have hint : ∀ c : Fin K → Vec m,
      Integrable (fun ω ↦ ∑ k : Fin K, ‖u_dec ω (α k) - c k‖ ^ 2) ℙ := fun c ↦
    integrable_finsetSum Finset.univ fun k _ ↦
      ((hdec k).sub (memLp_const (c k))).integrable_norm_pow two_ne_zero
  have hlhs := (hint fun k ↦ f (x k)).const_mul (1 / (K : ℝ))
  have hdl := (hint fun k ↦ f (u_enc (α k))).const_mul (2 / (K : ℝ))
  have henc := integrable_const (encLoss x α f u_enc) (μ := ℙ)
  refine (integral_mono hlhs (hdl.add henc) fun ω ↦ ?_).trans_eq ?_
  · have hsum : (∑ k : Fin K, ‖u_dec ω (α k) - f (x k)‖ ^ 2) ≤
        2 * (∑ k : Fin K, ‖u_dec ω (α k) - f (u_enc (α k))‖ ^ 2) +
          2 * ∑ k : Fin K, ‖f (u_enc (α k)) - f (x k)‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      set a := u_dec ω (α k) - f (u_enc (α k)); set b := f (u_enc (α k)) - f (x k)
      rw [show u_dec ω (α k) - f (x k) = a + b by simp [a, b]]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2, sq_nonneg (‖a‖ - ‖b‖)]
    simpa [encLoss, div_eq_mul_inv, mul_add, mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (1 / (K : ℝ)))
  · dsimp only [Pi.add_apply]
    rw [integral_add hdl henc, MeasureTheory.integral_const, probReal_univ, one_smul]; rfl

/-- Vector-valued `q`-Lipschitz encoder loss upper bound. -/
theorem encLoss_le_of_lipschitz (x : Fin K → Vec d) (α : Fin K → ℝ) (f : Vec d → Vec m)
    (u_enc : ℝ → Vec d) {q : ℝ} (hlip : ∀ u v : Vec d, ‖f u - f v‖ ≤ q * ‖u - v‖) :
    encLoss x α f u_enc ≤ (2 * q ^ 2 / (K : ℝ)) * ∑ k : Fin K, ‖u_enc (α k) - x k‖ ^ 2 := by
  rw [encLoss, show (2 * q ^ 2 / (K : ℝ)) * (∑ k, ‖u_enc (α k) - x k‖ ^ 2) =
    (2 / (K : ℝ)) * ∑ k, q ^ 2 * ‖u_enc (α k) - x k‖ ^ 2 by rw [← Finset.mul_sum]; ring]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) (hlip (u_enc (α k)) (x k)) 2).trans_eq (mul_pow _ _ 2)

/-- Scalar 1D expected estimation risk `ℛ(f̂)` on `ℝ → ℝ`. -/
def letccRiskScalar (ℙ : Measure Ω_prob) (x α : Fin K → ℝ) (f : ℝ → ℝ)
    (u_dec : Ω_prob → ℝ → ℝ) : ℝ :=
  ∫ ω, ((1 / (K : ℝ)) * ∑ k : Fin K, (u_dec ω (α k) - f (x k)) ^ 2) ∂ℙ

theorem letccRiskScalar_def (ℙ : Measure Ω_prob) (x α : Fin K → ℝ) (f : ℝ → ℝ)
    (u_dec : Ω_prob → ℝ → ℝ) :
    letccRiskScalar ℙ x α f u_dec =
      ∫ ω, ((1 / (K : ℝ)) * ∑ k : Fin K, (u_dec ω (α k) - f (x k)) ^ 2) ∂ℙ := by rfl

/-- Scalar 1D expected decoder generalization loss `ℒ_dec(f̂)`. -/
def decLossScalar (ℙ : Measure Ω_prob) (α : Fin K → ℝ) (f u_enc : ℝ → ℝ)
    (u_dec : Ω_prob → ℝ → ℝ) : ℝ :=
  ∫ ω, ((2 / (K : ℝ)) * ∑ k : Fin K, (u_dec ω (α k) - f (u_enc (α k))) ^ 2) ∂ℙ

theorem decLossScalar_def (ℙ : Measure Ω_prob) (α : Fin K → ℝ) (f u_enc : ℝ → ℝ)
    (u_dec : Ω_prob → ℝ → ℝ) :
    decLossScalar ℙ α f u_enc u_dec =
      ∫ ω, ((2 / (K : ℝ)) * ∑ k : Fin K, (u_dec ω (α k) - f (u_enc (α k))) ^ 2) ∂ℙ := by rfl

/-- Scalar 1D deterministic encoder loss `ℒ_enc(f̂)`. -/
def encLossScalar (x α : Fin K → ℝ) (f u_enc : ℝ → ℝ) : ℝ :=
  (2 / (K : ℝ)) * ∑ k : Fin K, (f (u_enc (α k)) - f (x k)) ^ 2

omit [MeasurableSpace Ω_prob] in
theorem encLossScalar_def (x α : Fin K → ℝ) (f u_enc : ℝ → ℝ) :
    encLossScalar x α f u_enc = (2 / (K : ℝ)) * ∑ k : Fin K, (f (u_enc (α k)) - f (x k)) ^ 2 := by
  rfl

/-- Scalar 1D `LeTCC` risk decomposition `ℛ(f̂) ≤ ℒ_dec(f̂) + ℒ_enc(f̂)`. -/
theorem letccRiskScalar_le_decLossScalar_add_encLossScalar (ℙ : Measure Ω_prob)
    [IsProbabilityMeasure ℙ] (x α : Fin K → ℝ) (f u_enc : ℝ → ℝ) (u_dec : Ω_prob → ℝ → ℝ)
    (hdec : ∀ k : Fin K, MemLp (fun ω ↦ u_dec ω (α k)) 2 ℙ) :
    letccRiskScalar ℙ x α f u_dec ≤
      decLossScalar ℙ α f u_enc u_dec + encLossScalar x α f u_enc := by
  have hd : ∀ k : Fin K, MemLp (fun ω ↦ toVec1 (u_dec ω (α k))) 2 ℙ := fun k ↦ by
    have heq : (⇑(ContinuousLinearMap.toSpanSingleton ℝ (toVec1 1)) ∘ fun ω ↦ u_dec ω (α k)) =
        fun ω ↦ toVec1 (u_dec ω (α k)) := by ext ω i; simp [toVec1]
    exact heq ▸ (ContinuousLinearMap.toSpanSingleton ℝ (toVec1 1)).comp_memLp' (hdec k)
  simpa only [letccRisk, decLoss, encLoss, letccRiskScalar, decLossScalar, encLossScalar,
    norm_toVec1_sub_sq, show ∀ r : ℝ, toVec1 r 0 = r from fun _ ↦ rfl] using
    letccRisk_le_decLoss_add_encLoss ℙ (fun k ↦ toVec1 (x k)) α (fun v ↦ toVec1 (f (v 0)))
      (fun t ↦ toVec1 (u_enc t)) (fun ω t ↦ toVec1 (u_dec ω t)) hd

/-- Scalar `q`-Lipschitz encoder loss bound. -/
theorem encLoss_scalar_le_of_lipschitz (x α : Fin K → ℝ) (f u_enc : ℝ → ℝ) {q : ℝ}
    (hlip : ∀ s t : ℝ, |f s - f t| ≤ q * |s - t|) :
    encLossScalar x α f u_enc ≤ (2 * q ^ 2 / (K : ℝ)) * ∑ k : Fin K, (u_enc (α k) - x k) ^ 2 := by
  rw [encLossScalar, show (2 * q ^ 2 / (K : ℝ)) * (∑ k, (u_enc (α k) - x k) ^ 2) =
    (2 / (K : ℝ)) * ∑ k, q ^ 2 * (u_enc (α k) - x k) ^ 2 by rw [← Finset.mul_sum]; ring]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  rw [← sq_abs (f (u_enc (α k)) - f (x k)), ← sq_abs (u_enc (α k) - x k)]
  exact (pow_le_pow_left₀ (abs_nonneg _) (hlip (u_enc (α k)) (x k)) 2).trans_eq (mul_pow _ _ 2)
end RiskAndLosses

/-! ### 2. Scalar 1D Decoder Design on `IntervalH2 (-1) 1 ℝ` and Straggler Knot Gaps -/

/-- Ordered surviving-worker knot sequence `(β_{i_1}, …, β_{i_{|A|}})`. -/
def subKnots {N : ℕ} (β : Fin N → ℝ) (A : Finset (Fin N)) : Fin A.card → ℝ :=
  fun r ↦ β (A.orderEmbOfFin rfl r)

@[simp, grind =] theorem subKnots_apply {N : ℕ} (β : Fin N → ℝ) (A : Finset (Fin N))
    (r : Fin A.card) : subKnots β A r = β (A.orderEmbOfFin rfl r) := by rfl

/-- `subKnots β A` preserves strict monotonicity of `β`. -/
theorem strictMono_subKnots {N : ℕ} {β : Fin N → ℝ} (hβ : StrictMono β) (A : Finset (Fin N)) :
    StrictMono (subKnots β A) := hβ.comp (A.orderEmbOfFin rfl).strictMono

/-- Every surviving knot `subKnots β A r` lies in `(-1, 1)` when `β` does. -/
theorem subKnots_mem_Ioo {N : ℕ} {β : Fin N → ℝ} (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    (A : Finset (Fin N)) (r : Fin A.card) : subKnots β A r ∈ Ioo (-1 : ℝ) 1 := hβ_mem _

/-- Two distinct surviving knots exist whenever `2 ≤ A.card`. -/
theorem distinct_subKnots {N : ℕ} {β : Fin N → ℝ} (hβ : StrictMono β) {A : Finset (Fin N)}
    (hA : 2 ≤ A.card) : ∃ idx : Fin 2 ↪ Fin A.card, Function.Injective (subKnots β A ∘ idx) :=
  ⟨Fin.castLEEmb hA, (strictMono_subKnots hβ A).injective.comp (Fin.castLEEmb hA).injective⟩

/-- Reindexing a sum over `Fin A.card` via `A.orderEmbOfFin rfl` equals `∑ v ∈ A, g v`. -/
theorem sum_subKnots_eq {N : ℕ} {M : Type*} [AddCommMonoid M] (A : Finset (Fin N))
    (g : Fin N → M) : (∑ r : Fin A.card, g (A.orderEmbOfFin rfl r)) = ∑ v ∈ A, g v :=
  (Finset.sum_coe_sort A g ▸ Fintype.sum_equiv (A.orderIsoOfFin rfl).toEquiv _ _ fun _ ↦ rfl)

/-- Scalar 1D worker noise restricted to the ordered surviving worker set `A`. -/
def subNoise {Ω_prob : Type*} {N : ℕ} (ε : Ω_prob → Fin N → Vec 1) (A : Finset (Fin N))
    (ω : Ω_prob) (r : Fin A.card) : ℝ := ε ω (A.orderEmbOfFin rfl r) 0

@[simp, grind =] theorem subNoise_apply {Ω_prob : Type*} {N : ℕ} (ε : Ω_prob → Fin N → Vec 1)
    (A : Finset (Fin N)) (ω : Ω_prob) (r : Fin A.card) :
    subNoise ε A ω r = ε ω (A.orderEmbOfFin rfl r) 0 := by rfl

/-- Measurability, square-integrability, zero mean, variance bound, and pairwise uncorrelatedness
of `subNoise ε A` inherited from `IsWorkerNoise`. -/
theorem IsWorkerNoise.subNoise_props {Ω_prob : Type*} [MeasurableSpace Ω_prob] {N : ℕ}
    {ℙ : Measure Ω_prob} {σ₀ : ℝ} {ε : Ω_prob → Fin N → Vec 1} (hε : IsWorkerNoise ℙ σ₀ ε)
    (A : Finset (Fin N)) :
    (∀ r : Fin A.card, Measurable fun ω ↦ subNoise ε A ω r) ∧
      (∀ r : Fin A.card, MemLp (fun ω ↦ subNoise ε A ω r) 2 ℙ) ∧
      (∀ r : Fin A.card, ∫ ω, subNoise ε A ω r ∂ℙ = 0) ∧
      (∀ r : Fin A.card, ∫ ω, (subNoise ε A ω r) ^ 2 ∂ℙ ≤ σ₀ ^ 2) ∧
      (∀ r₁ r₂ : Fin A.card, r₁ ≠ r₂ → ∫ ω, subNoise ε A ω r₁ * subNoise ε A ω r₂ ∂ℙ = 0) :=
  ⟨fun r ↦ hε.measurable_coord (A.orderEmbOfFin rfl r) 0,
   fun r ↦ hε.memLp_two (A.orderEmbOfFin rfl r) 0,
   fun r ↦ hε.mean_zero (A.orderEmbOfFin rfl r) 0,
   fun r ↦ hε.second_moment_le (A.orderEmbOfFin rfl r) 0,
   fun r₁ r₂ hne ↦ hε.uncorrelated (A.orderEmbOfFin rfl r₁) 0 (A.orderEmbOfFin rfl r₂) 0 fun h ↦
     hne ((A.orderEmbOfFin rfl).injective (Prod.ext_iff.mp h).1)⟩

section DecoderDesign
variable {N : ℕ} (β : Fin N → ℝ) (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
  (A : Finset (Fin N)) (hA : 2 ≤ A.card) {lam_d : ℝ} (hlam : 0 < lam_d)

/-- Scalar 1D regularized decoder objective. -/
def decoderObjective (y_full : Fin N → ℝ) (lam_d : ℝ) (u : IntervalH2 (-1) 1 ℝ) : ℝ :=
  (1 / (A.card : ℝ)) * (∑ v ∈ A, (u.eval (β v) - y_full v) ^ 2) + lam_d * ‖u.deriv2‖ ^ 2

theorem decoderObjective_def (y_full : Fin N → ℝ) (lam_d : ℝ) (u : IntervalH2 (-1) 1 ℝ) :
    decoderObjective β A y_full lam_d u =
      (1 / (A.card : ℝ)) * (∑ v ∈ A, (u.eval (β v) - y_full v) ^ 2) + lam_d * ‖u.deriv2‖ ^ 2 := by
  rfl

/-- Integral representation of `decoderObjective` on `(-1, 1)`. -/
theorem decoderObjective_eq_integral (y_full : Fin N → ℝ) (lam_d : ℝ) (u : IntervalH2 (-1) 1 ℝ) :
    decoderObjective β A y_full lam_d u = (1 / (A.card : ℝ)) *
      (∑ v ∈ A, (u.eval (β v) - y_full v) ^ 2) + lam_d * ∫ t in Ioo (-1 : ℝ) 1, (u.deriv2 t) ^ 2 :=
  by rw [decoderObjective, u.norm_deriv2_sq_eq_integral, integral_Ioc_eq_integral_Ioo]
     simp_rw [Real.norm_eq_abs, sq_abs]

/-- Continuous linear smoothing-spline decoder operator `(Fin A.card → ℝ) →L[ℝ] IntervalH2`. -/
def optimalDecoderLinear : (Fin A.card → ℝ) →L[ℝ] IntervalH2 (-1) 1 ℝ :=
  (IntervalHm.equivIntervalH2 (-1) 1 ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (SmoothingSpline.smoothingSplineHmLinear (by norm_num : (-1 : ℝ) ≤ 1) (by norm_num : 1 ≤ 2)
      (subKnots β A) (fun r ↦ Ioo_subset_Icc_self (subKnots_mem_Ioo hβ_mem A r))
      (distinct_subKnots hβ hA) hlam)

/-- Optimal second-order smoothing-spline decoder `u_dec^★`. -/
def optimalDecoder (y_sub : Fin A.card → ℝ) : IntervalH2 (-1) 1 ℝ :=
  optimalDecoderLinear β hβ hβ_mem A hA hlam y_sub

theorem optimalDecoder_def (y_sub : Fin A.card → ℝ) :
    optimalDecoder β hβ hβ_mem A hA hlam y_sub =
      optimalDecoderLinear β hβ hβ_mem A hA hlam y_sub := by rfl

/-- Bridge from `optimalDecoder` to `SmoothingSpline.smoothingSplineHm` under `equivIntervalH2`. -/
theorem equivIntervalH2_symm_optimalDecoder (y_sub : Fin A.card → ℝ) :
    (IntervalHm.equivIntervalH2 (-1) 1 ℝ).symm (optimalDecoder β hβ hβ_mem A hA hlam y_sub) =
      SmoothingSpline.smoothingSplineHm (by norm_num : (-1 : ℝ) ≤ 1) (by norm_num : 1 ≤ 2)
        (subKnots β A) (fun r ↦ Ioo_subset_Icc_self (subKnots_mem_Ioo hβ_mem A r))
        (distinct_subKnots hβ hA) hlam y_sub :=
  (IntervalHm.equivIntervalH2 (-1) 1 ℝ).symm_apply_apply _

/-- Pointwise evaluation compatibility between `optimalDecoder` and `smoothingSplineHm`. -/
theorem optimalDecoder_eval (y_sub : Fin A.card → ℝ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (optimalDecoder β hβ hβ_mem A hA hlam y_sub).eval t =
      (SmoothingSpline.smoothingSplineHm (by norm_num : (-1 : ℝ) ≤ 1) (by norm_num : 1 ≤ 2)
        (subKnots β A) (fun r ↦ Ioo_subset_Icc_self (subKnots_mem_Ioo hβ_mem A r))
        (distinct_subKnots hβ hA) hlam y_sub).eval t :=
  IntervalHm.equivIntervalH2_eval (by norm_num : (-1 : ℝ) ≤ 1) _ ht

private lemma decoderObjective_equivIntervalH2 (hβ_m : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    (y_full : Fin N → ℝ) (lam_d : ℝ) (u : IntervalHm (-1) 1 2 ℝ) :
    decoderObjective β A y_full lam_d (IntervalHm.equivIntervalH2 (-1) 1 ℝ u) =
      SmoothingSpline.smoothingSplineHmObjective (subKnots β A)
        (fun r ↦ y_full (A.orderEmbOfFin rfl r)) lam_d u := by
  change (1 / (A.card : ℝ)) * (∑ v ∈ A, ((IntervalHm.equivIntervalH2 (-1) 1 ℝ u).eval (β v) -
      y_full v) ^ 2) + lam_d * ‖u.derivM‖ ^ 2 = (1 / (A.card : ℝ)) *
      (∑ r : Fin A.card, ‖u.eval (subKnots β A r) - y_full (A.orderEmbOfFin rfl r)‖ ^ 2) +
        lam_d * ‖u.derivM‖ ^ 2
  congr 2; rw [← sum_subKnots_eq A]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [IntervalHm.equivIntervalH2_eval (by norm_num : (-1 : ℝ) ≤ 1) u
    (Ioo_subset_Icc_self (hβ_m _)), Real.norm_eq_abs, sq_abs]; rfl

private lemma isMinOn_rawSpline (y_sub : Fin A.card → ℝ) :
    IsMinOn (SmoothingSpline.smoothingSplineHmObjective (subKnots β A) y_sub lam_d) Set.univ
      ((IntervalHm.equivIntervalH2 (-1) 1 ℝ).symm
        (optimalDecoder β hβ hβ_mem A hA hlam y_sub)) := by
  rw [equivIntervalH2_symm_optimalDecoder]; intro w _
  have h1 : (-1 : ℝ) ≤ 1 := by norm_num
  have h2 : 1 ≤ 2 := by norm_num
  have ht := fun r ↦ Ioo_subset_Icc_self (subKnots_mem_Ioo hβ_mem A r)
  have hd := distinct_subKnots hβ hA
  change SmoothingSpline.smoothingSplineHmObjective _ _ _ _ ≤
    SmoothingSpline.smoothingSplineHmObjective _ _ _ w
  linarith [SmoothingSpline.smoothingSplineHmObjective_sub_minimizer h1 h2 (subKnots β A) ht hd
      hlam y_sub w, (SmoothingSpline.isCoercive_smoothingSplineHmBilin (E := ℝ) h1 h2
        (subKnots β A) ht hd hlam).apply_self_nonneg
          (w - SmoothingSpline.smoothingSplineHm h1 h2 (subKnots β A) ht hd hlam y_sub)]

/-- `optimalDecoder` globally minimizes `decoderObjective` over `IntervalH2 (-1) 1 ℝ`. -/
theorem isMinOn_optimalDecoder (y_full : Fin N → ℝ) :
    IsMinOn (decoderObjective β A y_full lam_d) Set.univ
      (optimalDecoder β hβ hβ_mem A hA hlam (fun r ↦ y_full (A.orderEmbOfFin rfl r))) :=
  fun v _ ↦ by
    change decoderObjective β A y_full lam_d (optimalDecoder ..) ≤
      decoderObjective β A y_full lam_d v
    rw [← (IntervalHm.equivIntervalH2 (-1) 1 ℝ).apply_symm_apply v,
      ← (IntervalHm.equivIntervalH2 (-1) 1 ℝ).apply_symm_apply (optimalDecoder ..),
      decoderObjective_equivIntervalH2 β A hβ_mem, decoderObjective_equivIntervalH2 β A hβ_mem]
    exact isMinOn_rawSpline β hβ hβ_mem A hA hlam _ (Set.mem_univ _)

/-- Uniqueness of the global minimizer of `decoderObjective`. -/
theorem optimalDecoder_unique (y_full : Fin N → ℝ) {u : IntervalH2 (-1) 1 ℝ}
    (hu : IsMinOn (decoderObjective β A y_full lam_d) Set.univ u) :
    u = optimalDecoder β hβ hβ_mem A hA hlam (fun r ↦ y_full (A.orderEmbOfFin rfl r)) := by
  have heu := SmoothingSpline.existsUnique_isMinOn_smoothingSplineHmObjective
    (a := -1) (b := 1) (m := 2) (E := ℝ) (by norm_num) (by norm_num) (subKnots β A)
    (fun r ↦ Ioo_subset_Icc_self (subKnots_mem_Ioo hβ_mem A r)) (distinct_subKnots hβ hA) hlam
    (fun r ↦ y_full (A.orderEmbOfFin rfl r))
  have hu' : IsMinOn (SmoothingSpline.smoothingSplineHmObjective (subKnots β A)
      (fun r ↦ y_full (A.orderEmbOfFin rfl r)) lam_d) Set.univ
      ((IntervalHm.equivIntervalH2 (-1) 1 ℝ).symm u) := fun w _ ↦ by
    change SmoothingSpline.smoothingSplineHmObjective _ _ _ _ ≤
      SmoothingSpline.smoothingSplineHmObjective _ _ _ w
    rw [← decoderObjective_equivIntervalH2 β A hβ_mem,
      ← decoderObjective_equivIntervalH2 β A hβ_mem,
      (IntervalHm.equivIntervalH2 (-1) 1 ℝ).apply_symm_apply]; exact hu (Set.mem_univ _)
  exact (IntervalHm.equivIntervalH2 (-1) 1 ℝ).symm.injective
    (heu.unique hu' (isMinOn_rawSpline β hβ hβ_mem A hA hlam _))

/-- **Wahba--Duchon kernel solution form of `optimalDecoder`**. -/
theorem optimalDecoder_eq_affine_add_kernel (y_sub : Fin A.card → ℝ) :
    ∃ (d₀ d₁ : ℝ) (c : Fin A.card → ℝ), ∀ t ∈ Icc (-1 : ℝ) 1,
      (optimalDecoder β hβ hβ_mem A hA hlam y_sub).eval t = d₀ + d₁ * t +
        ∑ r : Fin A.card, c r * SmoothingSpline.intervalHm0Kernel (-1) 1 2 t (subKnots β A r) := by
  obtain ⟨d, c, hrepr⟩ := SmoothingSpline.exists_kernel_repr_smoothingSplineHm
    (a := -1) (b := 1) (m := 2) (by norm_num) (by norm_num) (subKnots β A)
    (fun r ↦ Ioo_subset_Icc_self (subKnots_mem_Ioo hβ_mem A r)) (distinct_subKnots hβ hA) hlam y_sub
  refine ⟨d 0 + d 1, d 1, c, fun t ht ↦ ?_⟩
  rw [optimalDecoder_eval β hβ hβ_mem A hA hlam y_sub ht, hrepr t ht, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one]; ring
end DecoderDesign

end Papers.arxiv_2406_00300
