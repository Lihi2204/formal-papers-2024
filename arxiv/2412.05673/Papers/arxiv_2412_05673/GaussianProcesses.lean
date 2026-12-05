module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Chakraborty, Kshitij Khare,
   George Michailidis, "A generalized Bayesian approach for high-dimensional robust regression
   with serially correlated errors and predictors", arXiv:2412.05673 (v1),
   https://arxiv.org/abs/2412.05673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05673.Assumptions

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2412_05673.ObjectiveConvexity
import Papers.arxiv_2412_05673.ScoreAndCovariance
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Shared Infinite Gaussian Product Spaces and Triangular-Array Sequences

Shared infinite i.i.d. standard Gaussian sequence spaces, logarithmic dimension/tuning schedules,
i.i.d. predictor laws, tail bounds for `sphLoss`, and triangular-array setup lemmas used by the
joint non-vacuity witness and errata counterexamples for `arXiv:2412.05673v1`.

## Main declarations

* `Papers.arxiv_2412_05673.gpOmega`, `Papers.arxiv_2412_05673.gpMeasure`,
  `Papers.arxiv_2412_05673.isProbabilityMeasure_gpMeasure`,
  `Papers.arxiv_2412_05673.gpPred`
* `Papers.arxiv_2412_05673.hasLaw_flatGaussian`,
  `Papers.arxiv_2412_05673.hasLaw_toEuclideanLin_flatGaussian`
* `Papers.arxiv_2412_05673.pLog`, `Papers.arxiv_2412_05673.alphaLog`,
  `Papers.arxiv_2412_05673.eZeroSeq`, `Papers.arxiv_2412_05673.expArrEps`
* `Papers.arxiv_2412_05673.assumptionA1_pLog_alphaLog`,
  `Papers.arxiv_2412_05673.assumptionB1_pLog_alphaLog`,
  `Papers.arxiv_2412_05673.xIID_assumptionA2`,
  `Papers.arxiv_2412_05673.exp_array_assumptions`
* `Papers.arxiv_2412_05673.sphLoss_tail_bounds`

## Source correspondence

* `paper_arxiv.tex` (`arXiv:2412.05673v1`): setup for Section 3
  (`Assumptions` A1–A4, B1–B4, and `\label{sph}`) supporting the non-vacuity witness and
  triangular-array counterexamples.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_05673

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder NNReal
  RealInnerProductSpace Topology

/-! ### 1. Infinite Gaussian product space and linear projections -/

/-- Infinite product sample space indexed by observation and coordinate pairs `(i, j)`. -/
abbrev gpOmega : Type := ℕ × ℕ → ℝ

/-- Infinite product of independent standard Gaussian measures on `gpOmega`. -/
def gpMeasure : Measure gpOmega := Measure.infinitePi fun _ ↦ gaussianReal 0 1

/-- `gpMeasure` is a probability measure on `gpOmega`. -/
theorem isProbabilityMeasure_gpMeasure : IsProbabilityMeasure gpMeasure := by
  dsimp [gpMeasure]; infer_instance

private instance instIsProbabilityMeasureGpMeasure : IsProbabilityMeasure gpMeasure :=
  isProbabilityMeasure_gpMeasure

/-- Coordinate-projection Gaussian predictor vector $x_i(\omega) \in \mathbb{R}^{p(n)}$. -/
def gpPred (p : ℕ → ℕ) (n : ℕ) (i : Fin n) (ω : gpOmega) :
    EuclideanSpace ℝ (Fin (p n)) :=
  WithLp.toLp 2 fun j : Fin (p n) ↦ ω (i.1, j.1)

theorem gpPred_def (p : ℕ → ℕ) (n : ℕ) (i : Fin n) (ω : gpOmega) :
    gpPred p n i ω = WithLp.toLp 2 fun j : Fin (p n) ↦ ω (i.1, j.1) := by rfl

@[simp]
theorem gpPred_apply (p : ℕ → ℕ) (n : ℕ) (i : Fin n) (ω : gpOmega) (j : Fin (p n)) :
    gpPred p n i ω j = ω (i.1, j.1) := by rfl

private lemma measurable_flatGaussian (p : ℕ → ℕ) (n m : ℕ) :
    Measurable (fun z : gpOmega ↦
      WithLp.toLp 2 fun kj : Fin m × Fin (p n) ↦ z (kj.1.1, kj.2.1)) :=
  (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun (kj : Fin m × Fin (p n)) ↦ measurable_pi_apply (kj.1.1, kj.2.1))

/-- Any `m × p(n)` block of distinct coordinates from `gpOmega` has standard multivariate Gaussian
law under `gpMeasure`. -/
theorem hasLaw_flatGaussian (p : ℕ → ℕ) (n m : ℕ) :
    HasLaw (fun z : gpOmega ↦
        WithLp.toLp 2 fun kj : Fin m × Fin (p n) ↦ z (kj.1.1, kj.2.1))
      (multivariateGaussian 0 (1 : Matrix (Fin m × Fin (p n)) (Fin m × Fin (p n)) ℝ))
      gpMeasure := by
  let f : Fin m × Fin (p n) → ℕ × ℕ := fun kj ↦ (kj.1.1, kj.2.1)
  have hf : Function.Injective f := fun _ _ h ↦
    Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  have hm : Measurable (fun (z : gpOmega) (kj : Fin m × Fin (p n)) ↦ z (f kj)) :=
    measurable_pi_iff.mpr fun kj ↦ measurable_pi_apply (f kj)
  refine ⟨(measurable_flatGaussian p n m).aemeasurable, ?_⟩
  rw [show (fun z : gpOmega ↦ WithLp.toLp 2 fun kj : Fin m × Fin (p n) ↦ z (f kj)) =
      (WithLp.toLp 2) ∘ (fun z kj ↦ z (f kj)) from rfl,
    ← Measure.map_map (PiLp.continuous_toLp 2 _).measurable hm, gpMeasure,
    Measure.map_infinitePi_infinitePi_of_inj hf, Measure.infinitePi_eq_pi,
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]
  simp

private lemma toEuclideanLin_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (u : EuclideanSpace ℝ κ) (i : ι) :
    (M.toEuclideanLin u).ofLp i = ∑ k : κ, M i k * u.ofLp k := by
  rw [congr_fun (Matrix.ofLp_toLpLin (p := 2) (q := 2) M u) i]
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

/-- A matrix linear image `M.toEuclideanLin` of the `m × p(n)` standard Gaussian block on
`gpOmega` has centered multivariate Gaussian law with covariance `M * Mᵀ`. -/
theorem hasLaw_toEuclideanLin_flatGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ → ℕ} (n m : ℕ) (M : Matrix ι (Fin m × Fin (p n)) ℝ)
    {S : Matrix ι ι ℝ} (hcov : M * Mᵀ = S) :
    HasLaw (fun z : gpOmega ↦ M.toEuclideanLin
        (WithLp.toLp 2 fun kj : Fin m × Fin (p n) ↦ z (kj.1.1, kj.2.1)))
      (multivariateGaussian 0 S) gpMeasure := by
  have hpush := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin m × Fin (p n))) Matrix.PosSemidef.one M 0
  simp only [map_zero, add_zero, Matrix.mul_one, hcov] at hpush
  have hmL : Measurable (fun x : EuclideanSpace ℝ (Fin m × Fin (p n)) ↦ M.toEuclideanLin x) :=
    M.toEuclideanLin.toContinuousLinearMap.measurable
  exact ⟨(hmL.comp (measurable_flatGaussian p n m)).aemeasurable, by
    rw [show (fun z : gpOmega ↦ M.toEuclideanLin
          (WithLp.toLp 2 fun kj : Fin m × Fin (p n) ↦ z (kj.1.1, kj.2.1))) =
        (fun x ↦ M.toEuclideanLin x) ∘
          (fun z : gpOmega ↦ WithLp.toLp 2 fun kj : Fin m × Fin (p n) ↦ z (kj.1.1, kj.2.1))
        from rfl,
      ← Measure.map_map hmL (measurable_flatGaussian p n m),
      (hasLaw_flatGaussian p n m).map_eq, hpush]⟩

/-! ### 2. Logarithmic dimension/tuning schedules and `AssumptionA1`/`B1` verification -/

/-- Slowly growing dimension schedule $p(n) = \lfloor \log_2(n + 4) \rfloor + 2$. -/
def pLog (n : ℕ) : ℕ := Nat.log 2 (n + 4) + 2

theorem pLog_def (n : ℕ) : pLog n = Nat.log 2 (n + 4) + 2 := by rfl

/-- Slowly diverging SPH scaling schedule $\alpha(n) = (\log(n + 4))^{1/4}$. -/
def alphaLog (n : ℕ) : ℝ := (Real.log ((n : ℝ) + 4)) ^ (1 / 4 : ℝ)

theorem alphaLog_def (n : ℕ) : alphaLog n = (Real.log ((n : ℝ) + 4)) ^ (1 / 4 : ℝ) := by rfl

/-- First-coordinate unit indicator sequence `1` at `0` and `0` elsewhere. -/
def eZeroSeq (j : ℕ) : ℝ := if j = 0 then 1 else 0

theorem eZeroSeq_def (j : ℕ) : eZeroSeq j = if j = 0 then 1 else 0 := by rfl

/-- Deterministic exponentially growing triangular error array $\varepsilon_{i,n} = e^n$. -/
def expArrEps (n : ℕ) (_ : Fin n) (_ : gpOmega) : ℝ := Real.exp (n : ℝ)

theorem expArrEps_def (n : ℕ) (i : Fin n) (ω : gpOmega) :
    expArrEps n i ω = Real.exp (n : ℝ) := by rfl

@[simp]
theorem expArrEps_apply (n : ℕ) (i : Fin n) (ω : gpOmega) :
    expArrEps n i ω = Real.exp (n : ℝ) := by rfl

/-- `pLog n` is at least `2` for every `n`. -/
theorem pLog_ge_two (n : ℕ) : 2 ≤ pLog n := by simp [pLog]

private lemma log_n_add_ge_one (c : ℝ) (hc : 4 ≤ c) (n : ℕ) : 1 ≤ Real.log ((n : ℝ) + c) :=
  (Real.le_log_iff_exp_le (by positivity)).mpr (Real.exp_one_lt_d9.le.trans (by linarith))

private lemma log_add_sq_div_tendsto_zero (c : ℝ) (hc : 1 ≤ c) :
    Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + c)) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  have h1 : (fun n : ℕ ↦ (Real.log ((n : ℝ) + c)) ^ 2) =o[atTop] fun n : ℕ ↦ (n : ℝ) + c :=
    ((_root_.isLittleO_log_rpow_rpow_atTop (s := 1) 2 one_pos).comp_tendsto
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := c)))).congr'
      (Filter.Eventually.of_forall fun _ ↦ by simp) (Filter.Eventually.of_forall fun _ ↦ by simp)
  have h2 : (fun n : ℕ ↦ (n : ℝ) + c) =O[atTop] fun n : ℕ ↦ (n : ℝ) :=
    Asymptotics.IsBigO.of_bound 2 (eventually_ge_atTop (Nat.ceil c) |>.mono fun n hn ↦ by
      have hcn : c ≤ n := (Nat.le_ceil c).trans (Nat.cast_le.mpr hn)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg n)]; linarith)
  exact (h1.trans_isBigO h2).tendsto_div_nhds_zero

/-- Upper bound `(pLog n : ℝ) ≤ 4 * Real.log (n + 4)`. -/
theorem pLog_le_real (n : ℕ) : (pLog n : ℝ) ≤ 4 * Real.log ((n : ℝ) + 4) := by
  have hpow : ((2 ^ Nat.log 2 (n + 4) : ℕ) : ℝ) ≤ (n : ℝ) + 4 := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + 4 ≠ 0)
  have hmul : (Nat.log 2 (n + 4) : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) + 4) := by
    rw [← Real.log_pow, Real.log_le_log_iff (by positivity) (by positivity)]
    push_cast at hpow; exact hpow
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : (1 : ℝ) ≤ Real.log ((2 : ℝ) ^ (2 : ℕ)) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr (Real.exp_one_lt_d9.le.trans (by norm_num))
    rw [Real.log_pow] at h1; norm_num at h1; linarith
  have hlog_n4 := log_n_add_ge_one 4 le_rfl n
  have hnat : (Nat.log 2 (n + 4) : ℝ) ≤ 2 * Real.log ((n : ℝ) + 4) := by nlinarith
  simp only [pLog, Nat.cast_add, Nat.cast_ofNat]; nlinarith

/-- For `6 ≤ n`, `pLog n ≤ n`. -/
theorem pLog_le_nat {n : ℕ} (hn6 : 6 ≤ n) : pLog n ≤ n := by
  have hlt : n + 4 < 2 ^ (n - 2) := Nat.le_induction (by decide)
    (fun k hk ih ↦ by rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]; omega) n hn6
  have hlog := (Nat.log_lt_iff_lt_pow (by decide) (by omega : n + 4 ≠ 0)).mpr hlt
  dsimp [pLog]; omega

/-- For `6 ≤ n`, `(pLog n : ℝ) ≤ 4 * (n : ℝ)`. -/
theorem pLog_le_four_nat {n : ℕ} (hn6 : 6 ≤ n) : (pLog n : ℝ) ≤ 4 * (n : ℝ) := by
  have h : (pLog n : ℝ) ≤ n := by exact_mod_cast pLog_le_nat hn6
  linarith

/-- `pLog` diverges to `atTop`. -/
theorem tendsto_pLog : Tendsto pLog atTop atTop := by
  rw [tendsto_atTop_atTop]; intro b; refine ⟨2 ^ b, fun n hn ↦ ?_⟩
  have hle : b ≤ Nat.log 2 (n + 4) :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  simp only [pLog]; omega

private lemma tendsto_alphaLog : Tendsto alphaLog atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp (Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (4 : ℝ)))))

/-- `1 ≤ alphaLog n` for all `n`. -/
theorem alphaLog_ge_one (n : ℕ) : 1 ≤ alphaLog n :=
  Real.one_le_rpow (log_n_add_ge_one 4 le_rfl n) (by norm_num)

/-- For `4 ≤ n`, `alphaLog n ≤ n`. -/
theorem alphaLog_le_nat (n : ℕ) (hn4 : 4 ≤ n) : alphaLog n ≤ (n : ℝ) := by
  have hlog := log_n_add_ge_one 4 le_rfl n; have hn_r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hlog_bd : Real.log ((n : ℝ) + 4) ≤ 2 * (n : ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hn4_pow : 2 * (n : ℝ) ≤ (n : ℝ) ^ (4 : ℕ) := by nlinarith [sq_nonneg ((n : ℝ) - 4)]
  calc alphaLog n ≤ (2 * (n : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (zero_le_one.trans hlog) hlog_bd (by norm_num)
    _ ≤ ((n : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hn4_pow (by norm_num)
    _ = (n : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

/-- `(pLog, alphaLog)` satisfies `AssumptionA1`. -/
theorem assumptionA1_pLog_alphaLog : AssumptionA1 pLog alphaLog := by
  rw [assumptionA1_def]
  have hlim4 := log_add_sq_div_tendsto_zero 4 (by norm_num)
  refine ⟨isLittleO_of_tendsto' ?_ ?_, tendsto_pLog, tendsto_alphaLog, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    exact absurd h0 (Nat.cast_ne_zero.mpr (by omega))
  · refine squeeze_zero_norm'
      (a := fun n : ℕ ↦ 16 * ((Real.log ((n : ℝ) + 4)) ^ 2 / (n : ℝ))) ?_
      (by simpa [mul_zero] using hlim4.const_mul 16)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hlog := log_n_add_ge_one 4 le_rfl n
    have hp := pLog_le_real n; have hp2 : (2 : ℝ) ≤ pLog n := by exact_mod_cast pLog_ge_two n
    have hlogp : 0 ≤ Real.log (pLog n : ℝ) := Real.log_nonneg (by linarith)
    have hlogp_le : Real.log (pLog n : ℝ) ≤ 4 * Real.log ((n : ℝ) + 4) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogp) hn_pos.le)]
    calc (pLog n : ℝ) * Real.log (pLog n : ℝ) / (n : ℝ)
        ≤ (4 * Real.log ((n : ℝ) + 4) * (4 * Real.log ((n : ℝ) + 4))) / (n : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul hp hlogp_le hlogp (by linarith)) hn_pos.le
      _ = 16 * ((Real.log ((n : ℝ) + 4)) ^ 2 / (n : ℝ)) := by ring
  · have hsq_lim :
        Tendsto (fun n : ℕ ↦ (alphaLog n * Real.sqrt ((pLog n : ℝ) / (n : ℝ))) ^ 2)
          atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa [mul_zero] using hlim4.const_mul 4)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hlog := log_n_add_ge_one 4 le_rfl n
      have ha2 : (alphaLog n) ^ 2 ≤ Real.log ((n : ℝ) + 4) := by
        dsimp [alphaLog]
        rw [← Real.rpow_natCast (_ ^ (1 / 4 : ℝ)), ← Real.rpow_mul (by linarith)]
        exact (Real.rpow_le_rpow_of_exponent_le hlog (by norm_num)).trans_eq (Real.rpow_one _)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc (alphaLog n) ^ 2 * ((pLog n : ℝ) / (n : ℝ))
          ≤ Real.log ((n : ℝ) + 4) * (4 * Real.log ((n : ℝ) + 4) / (n : ℝ)) :=
            mul_le_mul ha2 (div_le_div_of_nonneg_right (pLog_le_real n) hn_pos.le)
              (by positivity) (by linarith)
        _ = 4 * ((Real.log ((n : ℝ) + 4)) ^ 2 / (n : ℝ)) := by ring
    have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hrt
    exact hrt.congr fun n ↦ Real.sqrt_sq (mul_nonneg (zero_le_one.trans (alphaLog_ge_one n))
      (Real.sqrt_nonneg _))

/-- `(pLog, alphaLog, 1)` satisfies `AssumptionB1`. -/
theorem assumptionB1_pLog_alphaLog : AssumptionB1 pLog alphaLog 1 := by
  rw [assumptionB1_def]
  refine ⟨one_pos, tendsto_pLog, tendsto_alphaLog, isLittleO_of_tendsto' ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    exact absurd h0 (Nat.cast_ne_zero.mpr (by omega))
  · refine squeeze_zero_norm'
      (a := fun n : ℕ ↦ 4 * ((Real.log ((n : ℝ) + 4)) ^ 2 / (n : ℝ))) ?_
      (by simpa [mul_zero] using (log_add_sq_div_tendsto_zero 4 (by norm_num)).const_mul 4)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hlog := log_n_add_ge_one 4 le_rfl n
    have ha3 : (alphaLog n) ^ (2 + (1 : ℝ)) ≤ Real.log ((n : ℝ) + 4) := by
      rw [alphaLog, ← Real.rpow_mul (by linarith)]
      exact (Real.rpow_le_rpow_of_exponent_le hlog (by norm_num)).trans_eq (Real.rpow_one _)
    have hp2 : (2 : ℝ) ≤ pLog n := by exact_mod_cast pLog_ge_two n
    have hlogp : 0 ≤ Real.log (pLog n : ℝ) := Real.log_nonneg (by linarith)
    have hlogp_le : Real.log (pLog n : ℝ) ≤ 4 * Real.log ((n : ℝ) + 4) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith [pLog_le_real n])
    have ha3_nn : 0 ≤ (alphaLog n) ^ (2 + (1 : ℝ)) :=
      Real.rpow_nonneg (zero_le_one.trans (alphaLog_ge_one n)) _
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg ha3_nn hlogp) hn_pos.le)]
    calc (alphaLog n) ^ (2 + (1 : ℝ)) * Real.log (pLog n : ℝ) / (n : ℝ)
        ≤ (Real.log ((n : ℝ) + 4) * (4 * Real.log ((n : ℝ) + 4))) / (n : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul ha3 hlogp_le hlogp (by positivity)) hn_pos.le
      _ = 4 * ((Real.log ((n : ℝ) + 4)) ^ 2 / (n : ℝ)) := by ring

/-! ### 3. Sparse true vector `eZeroSeq`, i.i.d. predictors, and SPH tail lemmas -/

/-- Inner product with `embedTrueCoeffs eZeroSeq p` extracts coordinate `0`. -/
theorem inner_embedTrueCoeffs_eZero {p : ℕ} (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin p)) :
    ⟪x, embedTrueCoeffs eZeroSeq p⟫ = x ⟨0, hp⟩ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, embedTrueCoeffs_apply, eZeroSeq]
  rw [Finset.sum_eq_single ⟨0, hp⟩
    (fun j _ hj ↦ by simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- `embedTrueCoeffs eZeroSeq p` has Euclidean norm `1` when `1 ≤ p`. -/
theorem norm_embedTrueCoeffs_eZero {p : ℕ} (hp : 1 ≤ p) :
    ‖embedTrueCoeffs eZeroSeq p‖ = 1 := by
  have hsq : ‖embedTrueCoeffs eZeroSeq p‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_embedTrueCoeffs_eZero hp,
      embedTrueCoeffs_apply, eZeroSeq]; simp
  nlinarith [norm_nonneg (embedTrueCoeffs eZeroSeq p)]

/-- The support of `embedTrueCoeffs eZeroSeq p` is `{⟨0, hp⟩}` for `1 ≤ p`. -/
theorem trueSupport_eZero {p : ℕ} (hp : 1 ≤ p) :
    trueSupport (embedTrueCoeffs eZeroSeq p) = {⟨0, hp⟩} := by
  ext j; simp only [mem_trueSupport_iff, embedTrueCoeffs_apply, eZeroSeq, Finset.mem_singleton,
    Fin.ext_iff]
  exact ⟨fun h ↦ by_contra fun h0 ↦ h (ite_eq_right_iff.mpr fun h' ↦ absurd h' h0),
    fun h ↦ by simp [h]⟩

/-- Eventually `{0}` and `{0, 1}` both belong to `realisticPatterns n (pLog n) 1`. -/
theorem pLog_two_cards_mem_realisticPatterns :
    ∀ᶠ n : ℕ in atTop,
      let hp : 2 ≤ pLog n := pLog_ge_two n
      (trueSupport (embedTrueCoeffs eZeroSeq (pLog n)) ∈ realisticPatterns n (pLog n) 1 ∧
        (trueSupport (embedTrueCoeffs eZeroSeq (pLog n))).Nonempty) ∧
        ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (pLog n))) ∈
          realisticPatterns n (pLog n) 1 := by
  have h1 : ∀ᶠ n : ℕ in atTop, (Real.log ((n : ℝ) + 4)) ^ 2 / (n : ℝ) < 1 / 8 :=
    (log_add_sq_div_tendsto_zero 4 (by norm_num)).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [eventually_ge_atTop 6, h1] with n hn hdiv
  have hp2 : 2 ≤ pLog n := pLog_ge_two n
  have hsup := trueSupport_eZero (by omega : 1 ≤ pLog n)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsq_lt : (Real.log ((n : ℝ) + 4)) ^ 2 < (n : ℝ) / 8 := by
    have := (div_lt_iff₀ hn_pos).mp hdiv; linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsq := pow_le_pow_left₀ hlog_pos.le
    (Real.log_le_log hn_pos (by linarith : (n : ℝ) ≤ (n : ℝ) + 4)) 2
  have h2le : (2 : ℝ) ≤ (n : ℝ) / (Real.log (max (n : ℝ) (pLog n : ℝ))) ^ (1 + (1 : ℝ)) := by
    rw [max_eq_left (by exact_mod_cast pLog_le_nat hn),
      show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      le_div_iff₀ (pow_pos hlog_pos 2)]
    linarith
  refine ⟨⟨?_, by rw [hsup]; exact Finset.singleton_nonempty _⟩, ?_⟩
  · rw [mem_realisticPatterns_iff, hsup, Finset.card_singleton, Nat.cast_one]; linarith
  · rw [mem_realisticPatterns_iff]
    exact (by exact_mod_cast Finset.card_le_two : ((({⟨0, by omega⟩, ⟨1, by omega⟩} :
      Finset (Fin (pLog n))).card : ℝ) ≤ 2)).trans h2le

private lemma l2_opNorm_one_le (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by simp

/-- The i.i.d. predictor array `gpPred p` satisfies `AssumptionA2` for any error sequence
measurable in each coordinate and independent of `gpOmega`. -/
theorem xIID_assumptionA2 {p : ℕ → ℕ} (ε : ∀ n : ℕ, Fin n → gpOmega → ℝ)
    (hε_meas : ∀ n i, Measurable (ε n i))
    (hε_ind : ∀ n, 1 ≤ n → IndepFun (id : gpOmega → gpOmega) (fun ω i ↦ ε n i ω) gpMeasure) :
    AssumptionA2 gpMeasure (gpPred p) ε (fun _ h ↦ if h = 0 then 1 else 0) (1 / 2) 2 := by
  rw [assumptionA2_def]
  let Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ := fun _ h ↦ if h = 0 then 1 else 0
  have hX_meas : ∀ n i, Measurable (gpPred p n i) := fun n i ↦
    (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun (j : Fin (p n)) ↦ measurable_pi_apply (i.1, j.1))
  have hΘ_eq : ∀ n, blockToeplitzCov n (p n) (Γ n) = 1 := fun n ↦ by
    ext ik jl; simp only [blockToeplitzCov_apply, Γ]
    split_ifs with h
    · rw [show ((ik.1 : ℤ) - (jl.1 : ℤ) = 0) ↔ ik.1.1 = jl.1.1 by omega] at h
      by_cases h2 : ik.2 = jl.2
      · rw [Prod.ext (Fin.ext h) h2]; simp
      · simp [Prod.ext_iff, h2]
    · simp [Prod.ext_iff, Fin.ext_iff, show ik.1.1 ≠ jl.1.1 by omega]
  refine ⟨by norm_num, by norm_num, hX_meas, hε_meas, fun n hn ↦ ?_,
    fun n _ ↦ by rw [hΘ_eq n]; exact Matrix.PosSemidef.one, fun n _ ↦ ?_,
    fun n _ u hu ↦ ?_, fun n hn ↦ ?_⟩
  · exact (hε_ind n hn).comp (measurable_pi_iff.mpr fun i ↦ hX_meas n i) measurable_id
  · rw [hΘ_eq n]
    have hst : stackPredictors (gpPred p n) =
        fun g : gpOmega ↦ WithLp.toLp 2 fun kj : Fin n × Fin (p n) ↦ g (kj.1.1, kj.2.1) := by
      ext ω ik; simp [stackPredictors_apply, gpPred]
    rw [hst]
    exact ⟨(measurable_flatGaussian p n n).aemeasurable, (hasLaw_flatGaussian p n n).map_eq⟩
  · have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq]
    exact ⟨by linarith, by linarith⟩
  · rw [Finset.sum_eq_single 0 (fun h _ hh ↦ by simp [hh])
      (fun h0 ↦ absurd (Finset.mem_range.mpr hn) h0), Int.ofNat_zero,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact (l2_opNorm_one_le (Fin (p n))).trans (by norm_num)

/-- The scaled sum `n⁻¹ᐟ² • ∑ i, gpPred p n i` has standard multivariate Gaussian law. -/
theorem xIID_hasLaw_sum_vec {p : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (fun z : gpOmega ↦ (Real.sqrt n)⁻¹ • ∑ i : Fin n, gpPred p n i z)
      (multivariateGaussian 0 (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ)) gpMeasure := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let M : Matrix (Fin (p n)) (Fin n × Fin (p n)) ℝ :=
    Matrix.of fun j ik ↦ if j = ik.2 then (Real.sqrt n)⁻¹ else 0
  have hM_cov : M * Mᵀ = 1 := by
    ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      simp_rw [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, ← mul_inv, Real.mul_self_sqrt hn_pos.le, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
      refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases h1 : a = x
      · by_cases h2 : b = x
        · exact absurd (h1.trans h2.symm) hab
        · simp [h1, h2]
      · simp [h1]
  have heq : (fun z : gpOmega ↦ (Real.sqrt n)⁻¹ • ∑ i : Fin n, gpPred p n i z) =
      fun z : gpOmega ↦ M.toEuclideanLin
        (WithLp.toLp 2 fun kj : Fin n × Fin (p n) ↦ z (kj.1.1, kj.2.1)) := by
    ext z j
    let ev : EuclideanSpace ℝ (Fin (p n)) →+ ℝ :=
      { toFun := fun v ↦ v j, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hsum_ev : (∑ i : Fin n, gpPred p n i z) j = ∑ i : Fin n, z (i.1, j.1) :=
      (map_sum ev (fun i : Fin n ↦ gpPred p n i z) Finset.univ).trans rfl
    change (Real.sqrt n)⁻¹ * (∑ i : Fin n, gpPred p n i z) j =
      (M.toEuclideanLin (WithLp.toLp 2 fun kj : Fin n × Fin (p n) ↦ z (kj.1.1, kj.2.1))).ofLp j
    rw [hsum_ev, toEuclideanLin_apply]
    simp only [M, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, ← Finset.mul_sum]
  rw [heq]; exact hasLaw_toEuclideanLin_flatGaussian n n M hM_cov

/-- Coordinate `1` of the scaled predictor sum has standard normal distribution `gaussianReal 0 1`.
-/
theorem xIID_hasLaw_sum_coord {p : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p n) :
    HasLaw (fun z : gpOmega ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, z (i.1, 1))
      (gaussianReal 0 1) gpMeasure := by
  let j₁ : Fin (p n) := ⟨1, by omega⟩
  have h1 : HasLaw (fun y : EuclideanSpace ℝ (Fin (p n)) ↦ y j₁) (gaussianReal 0 1)
      (multivariateGaussian 0 (1 : Matrix (Fin (p n)) (Fin (p n)) ℝ)) := by
    refine ⟨(PiLp.continuous_apply 2 _ j₁).measurable.aemeasurable, ?_⟩
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
      Measure.map_map (PiLp.continuous_apply 2 _ j₁).measurable
        (PiLp.continuous_toLp 2 _).measurable]
    exact (measurePreserving_eval (fun _ : Fin (p n) ↦ gaussianReal 0 1) j₁).map_eq
  refine (h1.fun_comp (xIID_hasLaw_sum_vec (p := p) hn)).congr
    (Filter.Eventually.of_forall fun z ↦ ?_)
  let ev : EuclideanSpace ℝ (Fin (p n)) →+ ℝ :=
    { toFun := fun v ↦ v j₁, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  simp only [PiLp.smul_apply, smul_eq_mul]; congr 1
  exact ((map_sum ev (fun i : Fin n ↦ gpPred p n i z) Finset.univ).trans rfl).symm

/-- Asymptotic tail linearity bounds for `sphLoss α` on `[M, ∞)`. -/
theorem sphLoss_tail_bounds {α M : ℝ} (hα : 0 < α) (hM : 0 < M) :
    let L := Real.sqrt (1 + α ^ 2)
    (∀ u v : ℝ, M ≤ u → M ≤ v →
      sphLoss α v - sphLoss α u ≤ L * (v - u) + L * (α / M) ^ 2 * |v - u|) ∧
    (∀ a d : ℝ, M ≤ a → M ≤ a + d →
      sphLoss α (a + d) - sphLoss α a - sphLossDeriv α a * d ≤ 2 * L * (α / M) ^ 2 * |d|) := by
  intro L
  have hderiv : ∀ t : ℝ, M ≤ t →
      L * (1 - (α / M) ^ 2) ≤ sphLossDeriv α t ∧ sphLossDeriv α t ≤ L := fun t ht ↦ by
    have ht_pos : 0 < t := hM.trans_le ht
    have hden_pos : 0 < Real.sqrt (1 + (α / t) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hden_ge : 1 ≤ Real.sqrt (1 + (α / t) ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (α / t)])
    have hratio : sphLossDeriv α t = L / Real.sqrt (1 + (α / t) ^ 2) := by
      rw [sphLossDeriv_def, show L = α * Real.sqrt (1 + α⁻¹ ^ 2) from
        (mul_sqrt_one_add_inv_sq hα).symm]
      have hsqrt_t : Real.sqrt (1 + (t / α) ^ 2) = (t / α) * Real.sqrt (1 + (α / t) ^ 2) := by
        rw [show 1 + (t / α) ^ 2 = (t / α) ^ 2 * (1 + (α / t) ^ 2) by
          field_simp [hα.ne', ht_pos.ne']; ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos ht_pos hα).le]
      rw [hsqrt_t]; field_simp [hα.ne', ht_pos.ne', hden_pos.ne']
    have hsq_le : Real.sqrt (1 + (α / t) ^ 2) - 1 ≤ (α / t) ^ 2 := by
      have hsq1 : 1 + (α / t) ^ 2 ≤ (1 + (α / t) ^ 2) ^ 2 := by
        have := sq_nonneg ((α / t) ^ 2); rw [sq]; nlinarith
      linarith [Real.sqrt_le_iff.mpr ⟨by positivity, hsq1⟩]
    have hle_M : (α / t) ^ 2 ≤ (α / M) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hα.le hM ht) 2
    have hdiff : L - sphLossDeriv α t ≤ L * (α / M) ^ 2 := by
      rw [hratio]; set s : ℝ := Real.sqrt (1 + (α / t) ^ 2)
      have h1 : 1 - 1 / s ≤ s - 1 := by
        rw [one_div, show 1 - s⁻¹ = (s - 1) * s⁻¹ by field_simp [hden_pos.ne']]
        exact mul_le_of_le_one_right (sub_nonneg.mpr hden_ge) (inv_le_one_of_one_le₀ hden_ge)
      exact (show L - L / s = L * (1 - 1 / s) by ring).trans_le
        (mul_le_mul_of_nonneg_left (h1.trans (hsq_le.trans hle_M)) (Real.sqrt_nonneg _))
    exact ⟨by linarith, (le_abs_self _).trans (abs_sphLossDeriv_le hα t)⟩
  have hd : ∀ x, deriv (sphLoss α) x = sphLossDeriv α x := fun x ↦ (hasDerivAt_sphLoss hα x).deriv
  have hdiff := differentiable_sphLoss hα
  have hseg : ∀ u v : ℝ, M ≤ u → M ≤ v →
      sphLoss α v - sphLoss α u ≤ L * (v - u) + L * (α / M) ^ 2 * |v - u| := fun u v hu hv ↦ by
    rcases le_or_gt u v with huv | hvu
    · have hhi := (convex_Icc u v).image_sub_le_mul_sub_of_deriv_le hdiff.continuous.continuousOn
        hdiff.differentiableOn
        (fun x hx ↦ by rw [hd x]; exact (hderiv x (hu.trans (interior_subset hx).1)).2)
        u ⟨le_rfl, huv⟩ v ⟨huv, le_rfl⟩ huv
      have hnn : 0 ≤ L * (α / M) ^ 2 * |v - u| := by positivity
      linarith
    · have hlo := (convex_Icc v u).mul_sub_le_image_sub_of_le_deriv hdiff.continuous.continuousOn
        hdiff.differentiableOn
        (fun x hx ↦ by rw [hd x]; exact (hderiv x (hv.trans (interior_subset hx).1)).1)
        v ⟨le_rfl, hvu.le⟩ u ⟨hvu.le, le_rfl⟩ hvu.le
      rw [abs_of_neg (sub_neg.mpr hvu)]; linarith
  refine ⟨hseg, fun a d ha had ↦ ?_⟩
  have h1 := (hderiv a ha).1; have h2 := (hderiv a ha).2
  have hs := hseg a (a + d) ha had; rw [show a + d - a = d by ring] at hs
  rcases le_or_gt 0 d with hd0 | hd0
  · rw [abs_of_nonneg hd0] at hs ⊢; nlinarith
  · rw [abs_of_neg hd0] at hs ⊢; nlinarith

private lemma eventually_poly_le_exp (k : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ k ≤ Real.exp (n : ℝ) := by
  have ht : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) ^ k * Real.exp (-(n : ℝ)))) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (gt_mem_nhds one_pos)] with n hn
  have h2 := mul_le_mul_of_nonneg_right
    (show C * (n : ℝ) ^ k * Real.exp (-(n : ℝ)) ≤ 1 by linarith) (Real.exp_pos (n : ℝ)).le
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at h2

/-- Any deterministic error triangular array `fun n _ _ ↦ c n` satisfies `AssumptionB3`. -/
theorem const_assumptionB3 (c : ℕ → ℝ) :
    AssumptionB3 gpMeasure (fun n _ _ ↦ c n) := by
  rw [assumptionB3_def]
  refine ⟨fun n _ ↦ (isFiniteStationary_def gpMeasure _).mpr ⟨fun _ ↦ measurable_const,
    fun k _ _ ↦ IdentDistrib.refl
      (measurable_const (a := fun _ : Fin k ↦ c n)).aemeasurable⟩,
    Or.inl ⟨0, fun n _ ↦ ?_⟩⟩
  rw [isMDependent_iff]; intro _ _ _; exact indepFun_const_right _ (fun _ ↦ c n)

/-- Tail probability of the high-energy predictor event `E₁ᶜ` tends to `0`. -/
theorem eOne_compl_tendsto_zero
    (hA2 : AssumptionA2 gpMeasure (gpPred pLog) expArrEps
      (fun _ h ↦ if h = 0 then 1 else 0) (1 / 2) 2) :
    Tendsto (fun n : ℕ ↦ gpMeasure.real
        {ω : gpOmega | (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gpPred pLog n i ω‖ ^ 2 ≤ 8 * (pLog n : ℝ)}ᶜ)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * (pLog n : ℝ) / 8)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun n : ℕ ↦ -((n : ℝ) * (2 : ℝ) / 8)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
          (by norm_num : (0 : ℝ) < 2)).atTop_div_const (by norm_num : (0 : ℝ) < 8))
    exact Real.tendsto_exp_atBot.comp (tendsto_atBot_mono (fun n ↦ by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hp2 : (2 : ℝ) ≤ pLog n := by exact_mod_cast pLog_ge_two n
      nlinarith) hlin)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hcompl :
      {ω : gpOmega | (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gpPred pLog n i ω‖ ^ 2 ≤ 8 * (pLog n : ℝ)}ᶜ =
        {ω : gpOmega | 8 * (pLog n : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gpPred pLog n i ω‖ ^ 2} := by
    ext ω; simp [not_le]
  rw [hcompl]
  simpa [show max (2 : ℝ) 1 = 2 by norm_num, show (4 : ℝ) * 2 = 8 by norm_num] using
    measureReal_sum_norm_sq_gt_le hA2 hn

/-- On the event `E₁`, each coordinate `|gpPred p n i ω j|` is bounded by `8 * n`. -/
theorem coord_le_eight_mul_of_eOne {p : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hp : (p n : ℝ) ≤ 4 * (n : ℝ)) {ω : gpOmega}
    (hE1 : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gpPred p n i ω‖ ^ 2 ≤ 8 * (p n : ℝ))
    (i : Fin n) (j : Fin (p n)) : |gpPred p n i ω j| ≤ 8 * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : ∑ i' : Fin n, ‖gpPred p n i' ω‖ ^ 2 ≤ 8 * (n : ℝ) * (p n : ℝ) := by
    have := (inv_mul_le_iff₀ hn_pos).mp hE1; linarith
  have hi_le : ‖gpPred p n i ω‖ ^ 2 ≤ 8 * (n : ℝ) * (p n : ℝ) :=
    (Finset.single_le_sum (f := fun i' : Fin n ↦ ‖gpPred p n i' ω‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hsum
  have hj_le : (gpPred p n i ω j) ^ 2 ≤ ‖gpPred p n i ω‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (fun j' _ ↦ sq_nonneg (gpPred p n i ω j')) (Finset.mem_univ j)
  have hsq : (gpPred p n i ω j) ^ 2 ≤ (8 * (n : ℝ)) ^ 2 :=
    (hj_le.trans hi_le).trans (by
      calc 8 * (n : ℝ) * (p n : ℝ) ≤ 8 * (n : ℝ) * (4 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hp (by positivity)
        _ ≤ (8 * (n : ℝ)) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)])
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

/-- The `(gpPred pLog, expArrEps)` triangular array satisfies A1, A2, B1, B2, and B3. -/
theorem exp_array_assumptions :
    AssumptionA1 pLog alphaLog ∧
      AssumptionA2 gpMeasure (gpPred pLog) expArrEps
        (fun _ h ↦ if h = 0 then 1 else 0) (1 / 2) 2 ∧
      AssumptionB1 pLog alphaLog 1 ∧
      AssumptionB2 gpMeasure (gpPred pLog) expArrEps
        (fun _ h ↦ if h = 0 then 1 else 0) (1 / 2) 2 ∧
      AssumptionB3 gpMeasure expArrEps :=
  let hA2 := xIID_assumptionA2 expArrEps (fun _ _ ↦ measurable_const)
    (fun n _ ↦ indepFun_const_right id (fun _ : Fin n ↦ Real.exp (n : ℝ)))
  ⟨assumptionA1_pLog_alphaLog, hA2, assumptionB1_pLog_alphaLog,
    (assumptionB2_iff_assumptionA2 _ _ _ _ _ _).mpr hA2,
    const_assumptionB3 (fun n ↦ Real.exp (n : ℝ))⟩

/-- Polynomial-vs-exponential domination inequalities used in triangular-array counterexamples. -/
theorem exp_array_tail_poly_bounds :
    ∀ᶠ n : ℕ in atTop,
      32 * (n : ℝ) ^ 3 ≤ Real.exp (n : ℝ) ∧
        10240 * (n : ℝ) ^ 4 ≤ Real.exp (n : ℝ) ∧
        512 * (n : ℝ) ^ 7 ≤ Real.exp (2 * (n : ℝ)) := by
  filter_upwards [eventually_ge_atTop 4, eventually_poly_le_exp 3 32,
      eventually_poly_le_exp 4 10240, eventually_poly_le_exp 4 23] with n hn4 h3 h4 h23
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 23 * (n : ℝ) ^ 4) h23 2
  rw [← Real.exp_nat_mul] at hsq
  refine ⟨h3, h4, ?_⟩
  have hpow7 : 0 ≤ (n : ℝ) ^ 7 := by positivity
  calc 512 * (n : ℝ) ^ 7 ≤ 529 * (n : ℝ) ^ 8 := by nlinarith
    _ = (23 * (n : ℝ) ^ 4) ^ 2 := by ring
    _ ≤ Real.exp (2 * (n : ℝ)) := by simpa using hsq

end Papers.arxiv_2412_05673
