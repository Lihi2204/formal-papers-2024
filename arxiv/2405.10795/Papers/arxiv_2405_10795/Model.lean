module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Bernardi, Alberto Lanconelli,
   Christopher S. A. Lauria, Berk Tan Perçin, "Non trivial optimal sampling rate for estimating
   a Lipschitz-continuous function in presence of mean-reverting Ornstein-Uhlenbeck noise",
   arXiv:2405.10795 (v1), https://arxiv.org/abs/2405.10795. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.InfinitePi

/-!
# Ornstein-Uhlenbeck Observation Model and Exponential Smoothing Estimator

Defines the discrete-time observation model for a Lipschitz-continuous drift perturbed by a
stationary mean-reverting Ornstein-Uhlenbeck process, constructs a canonical Gaussian realization
of the stationary Ornstein-Uhlenbeck observation sequence, defines the recursive exponential
smoothing estimator, and establishes its closed-form expansion, stochastic gradient ascent
representation, and first- and second-moment identities.

## Main declarations

- `IsLipschitzOnUnitInterval`: Lipschitz continuity of a drift function on `[0, 1]`.
- `IsOrnsteinUhlenbeckSample`: stationary Gaussian marginal and exponential covariance
  specification for equally spaced observations on `[0, 1]`.
- `canonicalOUProcess` & `isOrnsteinUhlenbeckSample_canonicalOUProcess`: canonical realization
  of the stationary Ornstein-Uhlenbeck observation process on an i.i.d. standard Gaussian
  product probability space.
- `recursiveEstimator`: recursive exponential smoothing estimator `\hat{m}_t`.
- `recursiveEstimator_eq_sum`: closed-form representation of `\hat{m}_t`.
- `recursiveEstimator_eq_sga`: identification of `\hat{m}_t` with online stochastic gradient
  ascent on the Gaussian log-likelihood.
- `integral_recursiveEstimator_sub_drift`: exact bias expansion of `\hat{m}_t - m^\star(t/N)`.

## Source correspondence

- `mean_reverting_OU.tex` (`arXiv:2405.10795v1`), Section 1:
  equations `\eqref{model}`, `\eqref{11}`, `\eqref{OU}`, `\eqref{12}`, `\eqref{L_N}`,
  `\eqref{13}`, `\eqref{14}`, and the stochastic gradient ascent identity on lines 146–150;
  Section 4.1: equations `\eqref{3}`, `\eqref{a}`, and the bias identity on line 347.

## Formalization Notes

- In Section 1 (line 150 of `mean_reverting_OU.tex`), the inline step-size constant for the
  stochastic gradient ascent reformulation is written as `\tilde{\alpha} = 2\alpha\theta/\sigma^2`;
  differentiating the log-density of `\mathcal{N}(\hat{m}, \sigma^2/(2\theta))` yields
  `\frac{d}{d\hat{m}} \ln p(x \mid \hat{m}) = \frac{2\theta}{\sigma^2}(x - \hat{m})`, so the
  exact matching step size is `\tilde{\alpha} = \alpha \sigma^2 / (2\theta)`.
-/

namespace Papers.arxiv_2405_10795

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

public section

/-- A real-valued drift function `mStar` is `K`-Lipschitz on the unit interval `[0, 1]`. -/
def IsLipschitzOnUnitInterval (K : ℝ) (mStar : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, |mStar t - mStar s| ≤ K * |t - s|

lemma isLipschitzOnUnitInterval_def (K : ℝ) (mStar : ℝ → ℝ) :
    IsLipschitzOnUnitInterval K mStar ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, |mStar t - mStar s| ≤ K * |t - s| :=
  Iff.rfl

/-- Discrete-time increment bound `|mStar (t / N) - mStar (s / N)| ≤ (K / N) * |t - s|` for
`t, s ∈ {1, ..., N}` implied by `K`-Lipschitz continuity on `[0, 1]`. -/
lemma abs_drift_sub_le {K : ℝ} {mStar : ℝ → ℝ} (hm : IsLipschitzOnUnitInterval K mStar)
    {N : ℕ} (hN : 1 ≤ N) {t s : ℕ} (ht : t ∈ Finset.Icc 1 N) (hs : s ∈ Finset.Icc 1 N) :
    |mStar ((t : ℝ) / N) - mStar ((s : ℝ) / N)| ≤ (K / N) * |(t : ℝ) - (s : ℝ)| := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  simp only [Finset.mem_Icc] at ht hs
  have ht_mem : (t : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg t) hN_pos.le, ?_⟩
    rw [div_le_one hN_pos]
    exact Nat.cast_le.mpr ht.2
  have hs_mem : (s : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg s) hN_pos.le, ?_⟩
    rw [div_le_one hN_pos]
    exact Nat.cast_le.mpr hs.2
  calc
    |mStar ((t : ℝ) / N) - mStar ((s : ℝ) / N)|
        ≤ K * |(t : ℝ) / N - (s : ℝ) / N| := hm _ ht_mem _ hs_mem
    _ = K * (|(t : ℝ) - (s : ℝ)| / (N : ℝ)) := by
        rw [← sub_div, abs_div, Nat.abs_cast]
    _ = (K / N) * |(t : ℝ) - (s : ℝ)| := by ring

/-- Equally spaced observations `X 1, ..., X N` of `mStar(t) + Y_t` where `Y_t` is a stationary
mean-reverting Ornstein-Uhlenbeck process with mean-reversion rate `θ > 0` and volatility `σ > 0`.
Each `X t` (`1 ≤ t ≤ N`) has law `N(mStar(t / N), σ^2 / (2θ))` and covariance
`cov(X t, X s) = (σ^2 / (2θ)) * exp(-(θ / N) * |t - s|)`. -/
def IsOrnsteinUhlenbeckSample {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (θ σ : ℝ) (N : ℕ) (mStar : ℝ → ℝ) (X : ℕ → Ω → ℝ) : Prop :=
  (∀ t ∈ Finset.Icc 1 N,
    HasLaw (X t) (gaussianReal (mStar ((t : ℝ) / N)) (Real.toNNReal (σ ^ 2 / (2 * θ)))) P) ∧
  (∀ t ∈ Finset.Icc 1 N, ∀ s ∈ Finset.Icc 1 N,
    cov[X t, X s; P] = (σ ^ 2 / (2 * θ)) * Real.exp (-(θ / N) * |(t : ℝ) - (s : ℝ)|))

lemma isOrnsteinUhlenbeckSample_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (θ σ : ℝ) (N : ℕ) (mStar : ℝ → ℝ) (X : ℕ → Ω → ℝ) :
    IsOrnsteinUhlenbeckSample P θ σ N mStar X ↔
      (∀ t ∈ Finset.Icc 1 N,
        HasLaw (X t) (gaussianReal (mStar ((t : ℝ) / N)) (Real.toNNReal (σ ^ 2 / (2 * θ)))) P) ∧
      (∀ t ∈ Finset.Icc 1 N, ∀ s ∈ Finset.Icc 1 N,
        cov[X t, X s; P] = (σ ^ 2 / (2 * θ)) * Real.exp (-(θ / N) * |(t : ℝ) - (s : ℝ)|)) :=
  Iff.rfl

/-- Stationary Ornstein-Uhlenbeck noise sequence built recursively on the i.i.d. standard normal
product space `ℕ → ℝ` via `Y_1 = √(σ^2/(2θ)) Z_1` and
`Y_{t+1} = exp(-θ/N) Y_t + √((σ^2/(2θ))(1 - exp(-2θ/N))) Z_{t+1}`. -/
noncomputable def canonicalOUNoise (θ σ : ℝ) (N : ℕ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | 1, ω => Real.sqrt (σ ^ 2 / (2 * θ)) * ω 1
  | t + 2, ω =>
      Real.exp (-(θ / N)) * canonicalOUNoise θ σ N (t + 1) ω +
        Real.sqrt ((σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * (θ / N)))) * ω (t + 2)

/-- Canonical observation sequence `X_t(ω) = mStar(t / N) + Y_t(ω)` driven by
`canonicalOUNoise`. -/
noncomputable def canonicalOUProcess (θ σ : ℝ) (N : ℕ) (mStar : ℝ → ℝ)
    (t : ℕ) (ω : ℕ → ℝ) : ℝ :=
  mStar ((t : ℝ) / N) + canonicalOUNoise θ σ N t ω

/-- Standard product Gaussian probability measure on `ℕ → ℝ`. -/
noncomputable def canonicalOUMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)

instance instIsProbabilityMeasureCanonicalOUMeasure :
    IsProbabilityMeasure canonicalOUMeasure := by
  unfold canonicalOUMeasure
  infer_instance

private lemma measurable_canonicalOUNoise (θ σ : ℝ) (N : ℕ) :
    ∀ t : ℕ, Measurable (canonicalOUNoise θ σ N t)
  | 0 => measurable_const
  | 1 => measurable_const.mul (measurable_pi_apply 1)
  | t + 2 =>
      (measurable_const.mul (measurable_canonicalOUNoise θ σ N (t + 1))).add
        (measurable_const.mul (measurable_pi_apply (t + 2)))

private lemma canonicalOUNoise_factor (θ σ : ℝ) (N : ℕ) :
    ∀ k : ℕ, ∃ g : (Finset.Icc 1 k → ℝ) → ℝ,
      Measurable g ∧
      canonicalOUNoise θ σ N k = g ∘ (fun ω : ℕ → ℝ ↦ fun i : Finset.Icc 1 k ↦ ω i)
  | 0 => ⟨fun _ ↦ 0, measurable_const, rfl⟩
  | 1 =>
      ⟨fun x ↦ Real.sqrt (σ ^ 2 / (2 * θ)) * x ⟨1, by simp⟩,
        measurable_const.mul (measurable_pi_apply _), rfl⟩
  | k + 2 => by
      obtain ⟨g₀, hg₀m, hg₀eq⟩ := canonicalOUNoise_factor θ σ N (k + 1)
      refine ⟨fun x ↦ Real.exp (-(θ / N)) *
          g₀ (fun i ↦ x ⟨i.1, Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp i.2).1,
             Nat.le_succ_of_le (Finset.mem_Icc.mp i.2).2⟩⟩) +
          Real.sqrt ((σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * (θ / N)))) *
            x ⟨k + 2, by simp⟩, ?_, ?_⟩
      · exact (measurable_const.mul (hg₀m.comp (Measurable.of_eval
          (fun _ ↦ measurable_pi_apply _)))).add
          (measurable_const.mul (measurable_pi_apply _))
      · ext ω
        simp [canonicalOUNoise, hg₀eq]

private lemma indepFun_canonicalOUNoise_coord (θ σ : ℝ) (N : ℕ) {k m : ℕ} (hkm : k < m) :
    IndepFun (canonicalOUNoise θ σ N k) (fun ω : ℕ → ℝ ↦ ω m) canonicalOUMeasure := by
  have hIndepAll : iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) canonicalOUMeasure :=
    iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hDisj : Disjoint (Finset.Icc 1 k) {m} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_Icc]
    omega
  have hSub := hIndepAll.indepFun_finset (Finset.Icc 1 k) {m} hDisj
    (fun _ ↦ measurable_pi_apply _)
  obtain ⟨g, hgm, hgeq⟩ := canonicalOUNoise_factor θ σ N k
  rw [hgeq]
  exact hSub.comp hgm (measurable_pi_apply ⟨m, Finset.mem_singleton_self m⟩)

private lemma hasLaw_canonicalOUNoise (θ σ : ℝ) (N : ℕ) (hθ : 0 < θ) (hN : 1 ≤ N) :
    ∀ t : ℕ, 1 ≤ t →
      HasLaw (canonicalOUNoise θ σ N t) (gaussianReal 0 (Real.toNNReal (σ ^ 2 / (2 * θ))))
        canonicalOUMeasure
  | 0, ht => by omega
  | 1, _ => by
      have hv_nonneg : 0 ≤ σ ^ 2 / (2 * θ) := div_nonneg (sq_nonneg σ) (by positivity)
      have hEval : HasLaw (fun ω : ℕ → ℝ ↦ ω 1) (gaussianReal 0 1) canonicalOUMeasure :=
        (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ gaussianReal 0 1) 1).hasLaw
      have hMul := gaussianReal_const_mul hEval (Real.sqrt (σ ^ 2 / (2 * θ)))
      have hv_eq : NNReal.mk (Real.sqrt (σ ^ 2 / (2 * θ)) ^ 2) (sq_nonneg _) =
          Real.toNNReal (σ ^ 2 / (2 * θ)) := by
        ext
        simp [Real.sq_sqrt hv_nonneg, Real.coe_toNNReal _ hv_nonneg]
      rwa [mul_zero, mul_one, hv_eq] at hMul
  | t + 2, _ => by
      have ih := hasLaw_canonicalOUNoise θ σ N hθ hN (t + 1) (by omega)
      have hv_nonneg : 0 ≤ σ ^ 2 / (2 * θ) := div_nonneg (sq_nonneg σ) (by positivity)
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hExp_le : Real.exp (-2 * (θ / N)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 < θ / N := div_pos hθ hN_pos
        linarith
      have h1r2_nonneg : 0 ≤ 1 - Real.exp (-2 * (θ / N)) := sub_nonneg.mpr hExp_le
      have hNoiseVar_nonneg : 0 ≤ (σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * (θ / N))) :=
        mul_nonneg hv_nonneg h1r2_nonneg
      have hEval : HasLaw (fun ω : ℕ → ℝ ↦ ω (t + 2)) (gaussianReal 0 1) canonicalOUMeasure :=
        (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ gaussianReal 0 1) (t + 2)).hasLaw
      have hTerm1 := gaussianReal_const_mul ih (Real.exp (-(θ / N)))
      have hTerm2 :=
        gaussianReal_const_mul hEval
          (Real.sqrt ((σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * (θ / N)))))
      have hIndepNoise :
          IndepFun (fun ω ↦ Real.exp (-(θ / N)) * canonicalOUNoise θ σ N (t + 1) ω)
            (fun ω ↦ Real.sqrt ((σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * (θ / N)))) * ω (t + 2))
            canonicalOUMeasure :=
        (indepFun_canonicalOUNoise_coord θ σ N (by omega)).comp
          (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
      have hSum := gaussianReal_add_gaussianReal_of_indepFun hIndepNoise hTerm1 hTerm2
      have hv_eq : NNReal.mk (Real.exp (-(θ / N)) ^ 2) (sq_nonneg _) *
          Real.toNNReal (σ ^ 2 / (2 * θ)) +
          NNReal.mk (Real.sqrt ((σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * (θ / N)))) ^ 2)
            (sq_nonneg _) = Real.toNNReal (σ ^ 2 / (2 * θ)) := by
        ext
        simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk,
          Real.coe_toNNReal _ hv_nonneg, Real.sq_sqrt hNoiseVar_nonneg]
        have hexp : Real.exp (-(θ / N)) ^ 2 = Real.exp (-2 * (θ / N)) := by
          rw [← Real.exp_nat_mul]
          ring_nf
        rw [hexp]
        ring
      rw [mul_zero, mul_zero, zero_add, mul_one, hv_eq] at hSum
      exact ⟨(measurable_canonicalOUNoise θ σ N (t + 2)).aemeasurable, hSum⟩

private lemma memLp_canonicalOUNoise (θ σ : ℝ) (N : ℕ) (hθ : 0 < θ) (hN : 1 ≤ N)
    {t : ℕ} (ht : 1 ≤ t) :
    MemLp (canonicalOUNoise θ σ N t) 2 canonicalOUMeasure :=
  (hasLaw_canonicalOUNoise θ σ N hθ hN t ht).memLp (memLp_id_gaussianReal 2)

private lemma integral_canonicalOUNoise (θ σ : ℝ) (N : ℕ) (hθ : 0 < θ) (hN : 1 ≤ N)
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, canonicalOUNoise θ σ N t ω ∂canonicalOUMeasure = 0 := by
  change canonicalOUMeasure[canonicalOUNoise θ σ N t] = 0
  rw [(hasLaw_canonicalOUNoise θ σ N hθ hN t ht).integral_eq, integral_id_gaussianReal]

private lemma variance_canonicalOUNoise (θ σ : ℝ) (N : ℕ) (hθ : 0 < θ) (hN : 1 ≤ N)
    {t : ℕ} (ht : 1 ≤ t) :
    Var[canonicalOUNoise θ σ N t; canonicalOUMeasure] = σ ^ 2 / (2 * θ) := by
  have hv_nonneg : 0 ≤ σ ^ 2 / (2 * θ) := div_nonneg (sq_nonneg σ) (by positivity)
  rw [(hasLaw_canonicalOUNoise θ σ N hθ hN t ht).variance_eq, variance_id_gaussianReal,
    Real.coe_toNNReal _ hv_nonneg]

private lemma cov_canonicalOUNoise_le (θ σ : ℝ) (N : ℕ) (hθ : 0 < θ) (hN : 1 ≤ N) :
    ∀ s t : ℕ, 1 ≤ s → s ≤ t →
      cov[canonicalOUNoise θ σ N s, canonicalOUNoise θ σ N t; canonicalOUMeasure] =
        (σ ^ 2 / (2 * θ)) * Real.exp (-(θ / N) * ((t : ℝ) - (s : ℝ)))
  | s, 0, hs, hst => by omega
  | s, 1, hs, hst => by
      have hs1 : s = 1 := by omega
      subst hs1
      rw [covariance_self (measurable_canonicalOUNoise θ σ N 1).aemeasurable,
        variance_canonicalOUNoise θ σ N hθ hN le_rfl]
      simp
  | s, t + 2, hs, hst => by
      by_cases hEq : s = t + 2
      · subst hEq
        rw [covariance_self (measurable_canonicalOUNoise θ σ N (t + 2)).aemeasurable,
          variance_canonicalOUNoise θ σ N hθ hN (by omega)]
        simp
      · have hst' : s ≤ t + 1 := by omega
        have ih := cov_canonicalOUNoise_le θ σ N hθ hN s (t + 1) hs hst'
        have hMemS := memLp_canonicalOUNoise θ σ N hθ hN hs
        have hMemT := memLp_canonicalOUNoise θ σ N hθ hN (t := t + 1) (by omega)
        have hMemZ : MemLp (fun ω : ℕ → ℝ ↦ ω (t + 2)) 2 canonicalOUMeasure :=
          (measurePreserving_eval_infinitePi
            (μ := fun _ : ℕ ↦ gaussianReal 0 1) (t + 2)).hasLaw.memLp
            (memLp_id_gaussianReal 2)
        have hCovZero : cov[canonicalOUNoise θ σ N s, fun ω : ℕ → ℝ ↦ ω (t + 2);
            canonicalOUMeasure] = 0 :=
          (indepFun_canonicalOUNoise_coord θ σ N (by omega)).covariance_eq_zero hMemS hMemZ
        have hSplit : canonicalOUNoise θ σ N (t + 2) =
            (fun ω ↦ Real.exp (-(θ / N)) * canonicalOUNoise θ σ N (t + 1) ω) +
              (fun ω ↦ Real.sqrt ((σ ^ 2 / (2 * θ)) * (1 - Real.exp (-2 * (θ / N)))) *
                ω (t + 2)) := by
          ext ω
          rfl
        rw [hSplit, covariance_add_right hMemS (hMemT.const_mul _) (hMemZ.const_mul _),
          covariance_const_mul_right, covariance_const_mul_right, hCovZero, mul_zero, add_zero, ih]
        have hDiff : ((t + 2 : ℕ) : ℝ) - (s : ℝ) = (((t + 1 : ℕ) : ℝ) - (s : ℝ)) + 1 := by
          push_cast
          ring
        rw [hDiff, mul_add, mul_one, Real.exp_add]
        ring

/-- The canonical process `canonicalOUProcess θ σ N mStar` satisfies `IsOrnsteinUhlenbeckSample`
under `canonicalOUMeasure` for every `θ > 0`, `σ > 0`, `N ≥ 1`, and drift `mStar`. -/
theorem isOrnsteinUhlenbeckSample_canonicalOUProcess {θ σ : ℝ} (hθ : 0 < θ)
    {N : ℕ} (hN : 1 ≤ N) (mStar : ℝ → ℝ) :
    IsOrnsteinUhlenbeckSample canonicalOUMeasure θ σ N mStar
      (canonicalOUProcess θ σ N mStar) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_Icc] at ht
    have hY := hasLaw_canonicalOUNoise θ σ N hθ hN t ht.1
    have hShift := gaussianReal_add_const hY (mStar ((t : ℝ) / N))
    rw [zero_add] at hShift
    convert hShift using 1
    ext ω
    simp [canonicalOUProcess, add_comm]
  · intro t ht s hs
    simp only [Finset.mem_Icc] at ht hs
    have hMemT := memLp_canonicalOUNoise θ σ N hθ hN ht.1
    have hMemS := memLp_canonicalOUNoise θ σ N hθ hN hs.1
    have hShift :
        cov[canonicalOUProcess θ σ N mStar t, canonicalOUProcess θ σ N mStar s;
          canonicalOUMeasure] =
        cov[canonicalOUNoise θ σ N t, canonicalOUNoise θ σ N s; canonicalOUMeasure] := by
      unfold canonicalOUProcess
      rw [covariance_const_add_left (hMemT.integrable one_le_two),
        covariance_const_add_right (hMemS.integrable one_le_two)]
    rw [hShift]
    rcases le_total s t with hst | hts
    · rw [covariance_comm, cov_canonicalOUNoise_le θ σ N hθ hN s t hs.1 hst, abs_of_nonneg]
      exact sub_nonneg.mpr (Nat.cast_le.mpr hst)
    · rw [cov_canonicalOUNoise_le θ σ N hθ hN t s ht.1 hts, abs_of_nonpos]
      · congr 2
        ring
      · exact sub_nonpos.mpr (Nat.cast_le.mpr hts)

/-- Recursive exponential smoothing estimator `\hat{m}_t` with learning rate `α`:
`\hat{m}_1 = X_1` and `\hat{m}_t = (1 - α)\hat{m}_{t-1} + α X_t` for `t ≥ 2` (`0` at `t = 0`). -/
@[expose] def recursiveEstimator {Ω : Type*} (α : ℝ) (X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | 1, ω => X 1 ω
  | t + 2, ω => (1 - α) * recursiveEstimator α X (t + 1) ω + α * X (t + 2) ω

@[simp]
lemma recursiveEstimator_zero {Ω : Type*} (α : ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    recursiveEstimator α X 0 ω = 0 :=
  rfl

@[simp]
lemma recursiveEstimator_one {Ω : Type*} (α : ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    recursiveEstimator α X 1 ω = X 1 ω :=
  rfl

lemma recursiveEstimator_succ_succ {Ω : Type*} (α : ℝ) (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    recursiveEstimator α X (t + 2) ω =
      (1 - α) * recursiveEstimator α X (t + 1) ω + α * X (t + 2) ω :=
  rfl

/-- Closed-form expansion of `\hat{m}_t` for `t ≥ 1`:
`\hat{m}_t = β^{t-1} X_1 + α \sum_{j=2}^t β^{t-j} X_j` with `β = 1 - α`. -/
theorem recursiveEstimator_eq_sum {Ω : Type*} (α : ℝ) (X : ℕ → Ω → ℝ) :
    ∀ {t : ℕ}, 1 ≤ t → ∀ ω : Ω,
      recursiveEstimator α X t ω =
        (1 - α) ^ (t - 1) * X 1 ω +
          α * ∑ j ∈ Finset.Icc 2 t, (1 - α) ^ (t - j) * X j ω
  | 0, ht, _ => by omega
  | 1, _, ω => by simp
  | t + 2, _, ω => by
      have ih := recursiveEstimator_eq_sum α X (t := t + 1) (by omega) ω
      rw [recursiveEstimator_succ_succ, ih]
      have hIcc : Finset.Icc 2 (t + 2) = insert (t + 2) (Finset.Icc 2 (t + 1)) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hNotMem : t + 2 ∉ Finset.Icc 2 (t + 1) := by simp
      rw [hIcc, Finset.sum_insert hNotMem, Nat.sub_self, pow_zero, one_mul]
      have hShift :
          ∑ j ∈ Finset.Icc 2 (t + 1), (1 - α) ^ (t + 2 - j) * X j ω =
            (1 - α) * ∑ j ∈ Finset.Icc 2 (t + 1), (1 - α) ^ (t + 1 - j) * X j ω := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_Icc] at hj
        have hExp : t + 2 - j = (t + 1 - j) + 1 := by omega
        rw [hExp, pow_succ]
        ring
      have hExp1 : t + 2 - 1 = t + 1 := by omega
      rw [hShift, hExp1]
      simp only [Nat.add_sub_cancel]
      ring

/-- Equivalence of the recursive update `\hat{m}_t = (1 - α)\hat{m}_{t-1} + α X_t` with one step
of online gradient ascent on the Gaussian log-likelihood `m ↦ log gaussianPDFReal m v (X_t)`
with variance `v = σ^2 / (2θ)` and step size `\tilde{α} = α σ^2 / (2θ)`. -/
theorem recursiveEstimator_eq_sga {Ω : Type*} {θ σ α : ℝ} (hθ : 0 < θ) (hσ : 0 < σ)
    (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    recursiveEstimator α X (t + 2) ω =
      recursiveEstimator α X (t + 1) ω +
        (α * σ ^ 2 / (2 * θ)) *
          deriv (fun m ↦ Real.log (gaussianPDFReal m (Real.toNNReal (σ ^ 2 / (2 * θ)))
            (X (t + 2) ω))) (recursiveEstimator α X (t + 1) ω) := by
  have hv_pos : 0 < σ ^ 2 / (2 * θ) := div_pos (sq_pos_of_pos hσ) (by positivity)
  have hv_coe : (Real.toNNReal (σ ^ 2 / (2 * θ)) : ℝ) = σ ^ 2 / (2 * θ) :=
    Real.coe_toNNReal _ hv_pos.le
  set x := X (t + 2) ω
  set m₀ := recursiveEstimator α X (t + 1) ω
  have hLog :
      (fun m ↦ Real.log (gaussianPDFReal m (Real.toNNReal (σ ^ 2 / (2 * θ))) x)) =
        fun m ↦ Real.log ((Real.sqrt (2 * Real.pi * (σ ^ 2 / (2 * θ))))⁻¹) -
          (x - m) ^ 2 / (2 * (σ ^ 2 / (2 * θ))) := by
    ext m
    rw [gaussianPDFReal_def, hv_coe, Real.log_mul
      (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))) (Real.exp_ne_zero _),
      Real.log_exp]
    ring
  have hDeriv :
      HasDerivAt (fun m ↦ Real.log ((Real.sqrt (2 * Real.pi * (σ ^ 2 / (2 * θ))))⁻¹) -
          (x - m) ^ 2 / (2 * (σ ^ 2 / (2 * θ))))
        ((2 * θ / σ ^ 2) * (x - m₀)) m₀ := by
    have h1 : HasDerivAt (fun m : ℝ ↦ x - m) (-1) m₀ := (hasDerivAt_id m₀).const_sub x
    have h2 : HasDerivAt (fun m : ℝ ↦ (x - m) ^ 2) (2 * (x - m₀) ^ 1 * (-1)) m₀ :=
      h1.pow 2
    have h3 : HasDerivAt (fun m : ℝ ↦ (x - m) ^ 2 / (2 * (σ ^ 2 / (2 * θ))))
        ((2 * (x - m₀) ^ 1 * (-1)) / (2 * (σ ^ 2 / (2 * θ)))) m₀ :=
      h2.div_const _
    have h4 := h3.const_sub (Real.log ((Real.sqrt (2 * Real.pi * (σ ^ 2 / (2 * θ))))⁻¹))
    convert h4 using 1
    field_simp [hθ.ne', hσ.ne']
  rw [hLog, hDeriv.deriv, recursiveEstimator_succ_succ]
  field_simp [hθ.ne', hσ.ne']
  ring

/-- Second-moment integrability of each observation `X t` under `IsOrnsteinUhlenbeckSample`. -/
lemma memLp_two_of_isOrnsteinUhlenbeckSample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ σ : ℝ} {N : ℕ} {mStar : ℝ → ℝ} {X : ℕ → Ω → ℝ}
    (hOU : IsOrnsteinUhlenbeckSample P θ σ N mStar X) {t : ℕ} (ht : t ∈ Finset.Icc 1 N) :
    MemLp (X t) 2 P :=
  (hOU.1 t ht).memLp (memLp_id_gaussianReal 2)

/-- Mean of each observation `X t` under `IsOrnsteinUhlenbeckSample`: `E[X t] = mStar(t / N)`. -/
lemma integral_of_isOrnsteinUhlenbeckSample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ σ : ℝ} {N : ℕ} {mStar : ℝ → ℝ} {X : ℕ → Ω → ℝ}
    (hOU : IsOrnsteinUhlenbeckSample P θ σ N mStar X) {t : ℕ} (ht : t ∈ Finset.Icc 1 N) :
    ∫ ω, X t ω ∂P = mStar ((t : ℝ) / N) := by
  change P[X t] = mStar ((t : ℝ) / N)
  rw [(hOU.1 t ht).integral_eq, integral_id_gaussianReal]

/-- Variance of each observation `X t` under `IsOrnsteinUhlenbeckSample`:
`Var[X t] = σ^2 / (2θ)`. -/
lemma variance_of_isOrnsteinUhlenbeckSample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ σ : ℝ} (hθ : 0 < θ) {N : ℕ} {mStar : ℝ → ℝ} {X : ℕ → Ω → ℝ}
    (hOU : IsOrnsteinUhlenbeckSample P θ σ N mStar X) {t : ℕ} (ht : t ∈ Finset.Icc 1 N) :
    Var[X t; P] = σ ^ 2 / (2 * θ) := by
  have hv_nonneg : 0 ≤ σ ^ 2 / (2 * θ) := div_nonneg (sq_nonneg σ) (by positivity)
  rw [(hOU.1 t ht).variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ hv_nonneg]

/-- Second-moment integrability of `\hat{m}_t` for `t ∈ {1, ..., N}`. -/
lemma memLp_two_recursiveEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ σ : ℝ} {N : ℕ} {mStar : ℝ → ℝ} {X : ℕ → Ω → ℝ}
    (hOU : IsOrnsteinUhlenbeckSample P θ σ N mStar X) (α : ℝ) :
    ∀ {t : ℕ}, 1 ≤ t → t ≤ N → MemLp (recursiveEstimator α X t) 2 P
  | 0, ht1, _ => by omega
  | 1, _, htN => memLp_two_of_isOrnsteinUhlenbeckSample hOU (Finset.mem_Icc.mpr ⟨le_rfl, htN⟩)
  | t + 2, _, htN => by
      have ih := memLp_two_recursiveEstimator hOU α (t := t + 1) (by omega) (by omega)
      have hX := memLp_two_of_isOrnsteinUhlenbeckSample hOU
        (Finset.mem_Icc.mpr ⟨by omega, htN⟩)
      exact (ih.const_mul (1 - α)).add (hX.const_mul α)

/-- Exact bias expansion for `\hat{m}_t - m^\star(t/N)` (`1 ≤ t ≤ N`):
`E[\hat{m}_t - m^\star(t/N)] = -β \sum_{j=2}^t β^{t-j} (m^\star(j/N) - m^\star((j-1)/N))`
with `β = 1 - α`. -/
theorem integral_recursiveEstimator_sub_drift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θ σ : ℝ} {N : ℕ} {mStar : ℝ → ℝ} {X : ℕ → Ω → ℝ}
    (hOU : IsOrnsteinUhlenbeckSample P θ σ N mStar X) (α : ℝ) :
    ∀ {t : ℕ}, 1 ≤ t → t ≤ N →
      ∫ ω, (recursiveEstimator α X t ω - mStar ((t : ℝ) / N)) ∂P =
        -(1 - α) * ∑ j ∈ Finset.Icc 2 t,
          (1 - α) ^ (t - j) * (mStar ((j : ℝ) / N) - mStar (((j - 1 : ℕ) : ℝ) / N))
  | 0, ht1, _ => by omega
  | 1, _, htN => by
      have hInt : Integrable (X 1) P :=
        (memLp_two_of_isOrnsteinUhlenbeckSample hOU (Finset.mem_Icc.mpr ⟨le_rfl, htN⟩)).integrable
          one_le_two
      simp only [recursiveEstimator_one, Nat.cast_one]
      rw [integral_sub hInt (integrable_const _),
        integral_of_isOrnsteinUhlenbeckSample hOU (Finset.mem_Icc.mpr ⟨le_rfl, htN⟩)]
      simp
  | t + 2, _, htN => by
      have ih := integral_recursiveEstimator_sub_drift hOU α (t := t + 1) (by omega) (by omega)
      have hMemPrev := memLp_two_recursiveEstimator hOU α (t := t + 1) (by omega) (by omega)
      have hMemCurr := memLp_two_of_isOrnsteinUhlenbeckSample hOU
        (Finset.mem_Icc.mpr ⟨by omega, htN⟩)
      have hIntPrev : Integrable (fun ω ↦ recursiveEstimator α X (t + 1) ω -
          mStar (((t + 1 : ℕ) : ℝ) / N)) P :=
        (hMemPrev.integrable one_le_two).sub (integrable_const _)
      have hIntCurr : Integrable (fun ω ↦ X (t + 2) ω - mStar (((t + 2 : ℕ) : ℝ) / N)) P :=
        (hMemCurr.integrable one_le_two).sub (integrable_const _)
      have hPoint :
          (fun ω ↦ recursiveEstimator α X (t + 2) ω - mStar (((t + 2 : ℕ) : ℝ) / N)) =
            (fun ω ↦ ((1 - α) * (recursiveEstimator α X (t + 1) ω -
              mStar (((t + 1 : ℕ) : ℝ) / N)) +
              α * (X (t + 2) ω - mStar (((t + 2 : ℕ) : ℝ) / N))) -
              (1 - α) * (mStar (((t + 2 : ℕ) : ℝ) / N) - mStar (((t + 1 : ℕ) : ℝ) / N))) := by
        ext ω
        rw [recursiveEstimator_succ_succ]
        ring
      rw [hPoint,
        integral_sub (f := fun ω ↦ (1 - α) * (recursiveEstimator α X (t + 1) ω -
          mStar (((t + 1 : ℕ) : ℝ) / N)) +
          α * (X (t + 2) ω - mStar (((t + 2 : ℕ) : ℝ) / N)))
          (g := fun _ ↦ (1 - α) * (mStar (((t + 2 : ℕ) : ℝ) / N) -
            mStar (((t + 1 : ℕ) : ℝ) / N)))
          ((hIntPrev.const_mul (1 - α)).add (hIntCurr.const_mul α)) (integrable_const _),
        integral_add (hIntPrev.const_mul (1 - α)) (hIntCurr.const_mul α),
        integral_const_mul, integral_const_mul, integral_const, smul_eq_mul, probReal_univ,
        one_mul, ih]
      have hZeroCurr : ∫ ω, (X (t + 2) ω - mStar (((t + 2 : ℕ) : ℝ) / N)) ∂P = 0 := by
        rw [integral_sub (hMemCurr.integrable one_le_two) (integrable_const _),
          integral_of_isOrnsteinUhlenbeckSample hOU (Finset.mem_Icc.mpr ⟨by omega, htN⟩)]
        simp
      rw [hZeroCurr, mul_zero, add_zero]
      have hIcc : Finset.Icc 2 (t + 2) = insert (t + 2) (Finset.Icc 2 (t + 1)) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hNotMem : t + 2 ∉ Finset.Icc 2 (t + 1) := by simp
      rw [hIcc, Finset.sum_insert hNotMem, Nat.sub_self, pow_zero, one_mul]
      have hShift :
          ∑ j ∈ Finset.Icc 2 (t + 1),
              (1 - α) ^ (t + 2 - j) * (mStar ((j : ℝ) / N) - mStar (((j - 1 : ℕ) : ℝ) / N)) =
            (1 - α) * ∑ j ∈ Finset.Icc 2 (t + 1),
              (1 - α) ^ (t + 1 - j) * (mStar ((j : ℝ) / N) - mStar (((j - 1 : ℕ) : ℝ) / N)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_Icc] at hj
        have hExp : t + 2 - j = (t + 1 - j) + 1 := by omega
        rw [hExp, pow_succ]
        ring
      have hSubLast : t + 2 - 1 = t + 1 := by omega
      rw [hShift, hSubLast]
      ring

end

end Papers.arxiv_2405_10795
