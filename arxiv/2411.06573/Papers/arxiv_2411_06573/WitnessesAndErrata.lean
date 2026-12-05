module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahao Zhang, Christian Moya, Guang Lin,
   "An Energy-Based Self-Adaptive Learning Rate for Stochastic Gradient Descent: Enhancing
   Unconstrained Optimization with VAV method", arXiv:2411.06573 (v1),
   https://arxiv.org/abs/2411.06573. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2411_06573.HighProbConvergence
public import Papers.arxiv_2411_06573.LowerBoundR

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Joint Non-Vacuity Witness and Errata Counterexamples

Constructive intended-domain non-vacuity witness jointly satisfying all hypotheses of
Theorem 4.1 (`sgSav_expected_energy_dissipation`), Theorem 4.2 (`sgSav_convergence_prob_bound`),
and Theorem 4.3 (`sgSav_r_expectation_lower_bound`) on `ℝ` with the smooth non-convex objective
`f(x) = 1 - cos x` and symmetric Bernoulli stochastic gradients, together with formal
counterexamples for the four algebraic discrepancies documented in
`README.md#formalization-notes`.

## Main declarations

* `Papers.«arxiv-2411.06573».sgSav_intended_domain_witness`:
  concrete non-degenerate intended-domain witness (`E = ℝ`, `f(x) = 1 - cos x`, `c = 1`, `a = 1`,
  `B = 3`, `γ = 1`, `L = 1`, `σ₀ = 1/2`, `σf = 0`, `η = 1/16`, `T = 1`, `δ = 1`) jointly
  inhabiting all hypotheses of Theorems 4.1, 4.2, and 4.3 and concluding both
  `1 / 2 ≤ 𝔼[r_1] ∧ 0 < 𝔼[r_1]` and `ℙ(min_{t < 1} ‖∇f(x_t)‖^2 ≥ C_N / δ^{3/2}) ≤ δ`.
* `Papers.«arxiv-2411.06573».erratum_smoothness_const_missing_L_counterexample`:
  counterexample showing the missing `L` factor in `L_F` at line 595 of `arXiv:2411.06573v1`.
* `Papers.«arxiv-2411.06573».erratum_D_bound_missing_B_counterexample`:
  counterexample showing the missing `B / a` factor in the Stage I `D` bound at line 535.
* `Papers.«arxiv-2411.06573».erratum_unbounded_stochastic_grad_fourth_moment_counterexample`:
  family of zero-mean unit-variance stochastic gradients with unbounded fourth moment (`m^2 → ∞`),
  showing Assumption (A.3) alone does not uniformly bound `𝔼[‖G_t‖^4]`.
* `Papers.«arxiv-2411.06573».erratum_holder_first_vs_second_moment_counterexample`:
  counterexample on `Bool` showing `(𝔼[‖∇f(x_t)‖^{4/3}])^{3/2} ≤ 𝔼[r_t ‖∇f(x_t)‖^2] * 𝔼[1 / r_T]`
  at line 555 fails without the square root on the second moment `(𝔼[1 / r_T^2])^{1/2}`.
-/

public section

namespace Papers.arxiv_2411_06573

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal RealInnerProductSpace

/-! ### Part I: Concrete Intended-Domain Joint Non-Vacuity Witness -/

section IntendedDomainWitness

/-- Non-convex `1`-smooth test objective `f(x) = 1 - cos x` on `ℝ`. -/
noncomputable def witnessObj (x : ℝ) : ℝ := 1 - Real.cos x

/-- Exact gradient `∇f(x) = sin x` of `witnessObj`. -/
noncomputable def witnessGrad (x : ℝ) : ℝ := Real.sin x

/-- Symmetric two-point Bernoulli noise `±1/2` on `Bool`. -/
noncomputable def witnessNoise (b : Bool) : ℝ := if b then (1 : ℝ) / 2 else -((1 : ℝ) / 2)

/-- Fair Bernoulli probability measure `(1/2) δ_true + (1/2) δ_false` on `Bool`. -/
noncomputable def witnessBoolMeasure : Measure Bool :=
  ((1 : ℝ≥0∞) / 2) • Measure.dirac true + ((1 : ℝ≥0∞) / 2) • Measure.dirac false

private instance : IsProbabilityMeasure witnessBoolMeasure where
  measure_univ := by
    simp only [witnessBoolMeasure, add_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

private theorem integrable_witnessBoolMeasure (g : Bool → ℝ) :
    Integrable g witnessBoolMeasure := by
  have hint_t : Integrable g (((1 : ℝ≥0∞) / 2) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hint_f : Integrable g (((1 : ℝ≥0∞) / 2) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  exact hint_t.add_measure hint_f

private theorem integral_witnessBoolMeasure (g : Bool → ℝ) :
    ∫ b : Bool, g b ∂witnessBoolMeasure = ((1 : ℝ) / 2) * g true + ((1 : ℝ) / 2) * g false := by
  have hint_t : Integrable g (((1 : ℝ≥0∞) / 2) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hint_f : Integrable g (((1 : ℝ≥0∞) / 2) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  simp only [witnessBoolMeasure]
  rw [integral_add_measure hint_t hint_f, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

private theorem hasLipschitzGrad_witnessObj :
    TauCeti.HasLipschitzGrad 1 witnessObj witnessGrad := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsub : HasDerivAt ((fun _ : ℝ ↦ (1 : ℝ)) - Real.cos) (0 - (-Real.sin x)) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)
    have hd : HasDerivAt witnessObj (witnessGrad x) x := by
      convert hsub using 1
      · ext t; simp [witnessObj]
      · simp [witnessGrad]
    convert hd.hasFDerivAt using 1
    ext
    simp [innerSL_apply_apply]
  · have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := witnessGrad) (f' := Real.cos) (s := Set.univ) (C := 1)
      (fun t _ ↦ (Real.hasDerivAt_sin t).hasDerivWithinAt)
      (fun t _ ↦ by
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one t)
      convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa using hlip

/-- Product Bernoulli probability measure on `ℕ → Bool` for the intended-domain witness. -/
noncomputable def witnessMu : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ witnessBoolMeasure

private instance : IsProbabilityMeasure witnessMu := by
  unfold witnessMu
  infer_instance

/-- Coordinate projection `ξ_t(ω) = ω t` on `ℕ → Bool`. -/
def witnessXi (t : ℕ) (ω : ℕ → Bool) : Bool := ω t

/-- Noise-independent objective evaluation `f(x, b) = 1 - cos x`. -/
noncomputable def witnessFEval (x : ℝ) (_ : Bool) : ℝ := witnessObj x

/-- Unbiased stochastic gradient `G(x, b) = sin x ± 1/2`. -/
noncomputable def witnessGEval (x : ℝ) (b : Bool) : ℝ := witnessGrad x + witnessNoise b

private theorem witness_r0 (ω : ℕ → Bool) :
    sgSavTrajR ((1 : ℝ) / 16) 1 0
      (fun s x ↦ witnessFEval x (witnessXi s ω))
      (fun s x ↦ witnessGEval x (witnessXi s ω)) 0 = 1 := by
  simp [sgSavTrajR_zero, witnessFEval, witnessObj]

private theorem witness_r1 (ω : ℕ → Bool) :
    sgSavTrajR ((1 : ℝ) / 16) 1 0
      (fun s x ↦ witnessFEval x (witnessXi s ω))
      (fun s x ↦ witnessGEval x (witnessXi s ω)) 1 = 128 / 129 := by
  rw [sgSavTrajR_succ, sgSavTrajX_zero, witness_r0, sgSavNextR_def]
  have hf0 : witnessFEval 0 (witnessXi 0 ω) + 1 = 1 := by simp [witnessFEval, witnessObj]
  have hg0 : ‖witnessGEval 0 (witnessXi 0 ω)‖ ^ 2 = 1 / 4 := by
    dsimp [witnessGEval, witnessGrad, witnessNoise]
    rw [Real.sin_zero, zero_add, sq_abs]
    split_ifs <;> norm_num
  rw [hf0, hg0]
  norm_num

private theorem witness_x1 (ω : ℕ → Bool) :
    sgSavTrajX ((1 : ℝ) / 16) 1 0
      (fun s x ↦ witnessFEval x (witnessXi s ω))
      (fun s x ↦ witnessGEval x (witnessXi s ω)) 1 =
    -((1 : ℝ) / 16) * (128 / 129) * witnessNoise (ω 0) := by
  rw [sgSavTrajX_succ, sgSavTrajX_zero, witness_r0, sgSavNextX_def]
  have hr1' : sgSavNextR ((1 : ℝ) / 16) 1 1
      (witnessFEval 0 (witnessXi 0 ω)) (witnessGEval 0 (witnessXi 0 ω)) = 128 / 129 := by
    have h := witness_r1 ω
    rw [sgSavTrajR_succ, sgSavTrajX_zero, witness_r0] at h
    exact h
  rw [hr1']
  have hf0 : witnessFEval 0 (witnessXi 0 ω) + 1 = 1 := by simp [witnessFEval, witnessObj]
  rw [hf0, Real.sqrt_one, div_one]
  simp [witnessGEval, witnessGrad, witnessXi]

private theorem witness_hfa (x : ℝ) (z : Bool) : (1 : ℝ) ≤ witnessFEval x z + 1 := by
  dsimp [witnessFEval, witnessObj]
  linarith [Real.cos_le_one x]

private theorem witness_hfB (x : ℝ) (z : Bool) : witnessFEval x z + 1 ≤ (3 : ℝ) := by
  dsimp [witnessFEval, witnessObj]
  linarith [Real.neg_one_le_cos x]

private theorem witness_hfStar (x : ℝ) : (0 : ℝ) ≤ witnessObj x := by
  dsimp [witnessObj]
  linarith [Real.cos_le_one x]

private theorem witness_hgrad (x : ℝ) : ‖witnessGrad x‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
  dsimp [witnessGrad]
  rw [sq_abs]
  nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]

private theorem witness_hfUnbiased (t : ℕ) (x : ℝ) :
    ∫ ω, witnessFEval x (witnessXi t ω) ∂witnessMu = witnessObj x := by
  simp [witnessFEval, integral_const, probReal_univ]

private theorem witness_hgUnbiased (t : ℕ) (x : ℝ) :
    ∫ ω, witnessGEval x (witnessXi t ω) ∂witnessMu = witnessGrad x := by
  have hξ : Measurable (witnessXi t) := measurable_pi_apply t
  have hmp : MeasurePreserving (witnessXi t) witnessMu witnessBoolMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ witnessBoolMeasure) t
  have hcomp : ∫ ω, witnessGEval x (witnessXi t ω) ∂witnessMu =
      ∫ b, witnessGEval x b ∂witnessBoolMeasure := by
    rw [← hmp.map_eq,
      integral_map hξ.aemeasurable
        (Measurable.of_discrete (f := witnessGEval x)).aestronglyMeasurable]
  rw [hcomp, integral_witnessBoolMeasure]
  dsimp [witnessGEval, witnessNoise]
  ring

private theorem witness_hgInt (t : ℕ) (x : ℝ) :
    Integrable (fun ω ↦ witnessGEval x (witnessXi t ω)) witnessMu := by
  have hξ : Measurable (witnessXi t) := measurable_pi_apply t
  exact Integrable.of_bound
    (((Measurable.of_discrete (f := witnessGEval x)).comp hξ).aestronglyMeasurable)
    (|witnessGrad x| + 1) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      dsimp [witnessGEval]
      calc |witnessGrad x + witnessNoise (witnessXi t ω)|
          ≤ |witnessGrad x| + |witnessNoise (witnessXi t ω)| := abs_add_le _ _
        _ ≤ |witnessGrad x| + 1 := by
            gcongr
            dsimp [witnessNoise]
            split_ifs <;> norm_num)

private theorem witness_hgVarInt (t : ℕ) (x : ℝ) :
    Integrable (fun ω ↦ ‖witnessGEval x (witnessXi t ω) - witnessGrad x‖ ^ 2) witnessMu := by
  have hξ : Measurable (witnessXi t) := measurable_pi_apply t
  exact Integrable.of_bound
    ((((Measurable.of_discrete (f := witnessGEval x)).comp hξ).sub
      measurable_const).norm.pow_const 2).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
      dsimp [witnessGEval, witnessNoise]
      split_ifs <;> norm_num)

private theorem witness_hgVar (t : ℕ) (x : ℝ) :
    ∫ ω, ‖witnessGEval x (witnessXi t ω) - witnessGrad x‖ ^ 2 ∂witnessMu ≤ ((1 : ℝ) / 2) ^ 2 := by
  have hξ : Measurable (witnessXi t) := measurable_pi_apply t
  have hmp : MeasurePreserving (witnessXi t) witnessMu witnessBoolMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ witnessBoolMeasure) t
  have hcomp : ∫ ω, ‖witnessGEval x (witnessXi t ω) - witnessGrad x‖ ^ 2 ∂witnessMu =
      ∫ b, ‖witnessGEval x b - witnessGrad x‖ ^ 2 ∂witnessBoolMeasure := by
    rw [← hmp.map_eq,
      integral_map hξ.aemeasurable
        (Measurable.of_discrete (f := fun b ↦
          ‖witnessGEval x b - witnessGrad x‖ ^ 2)).aestronglyMeasurable]
  rw [hcomp, integral_witnessBoolMeasure]
  dsimp [witnessGEval, witnessNoise]
  norm_num

private theorem witness_int_F1 :
    Integrable (fun ω ↦ sqrtObj witnessObj 1
      (sgSavTrajX ((1 : ℝ) / 16) 1 0
        (fun s x ↦ witnessFEval x (witnessXi s ω))
        (fun s x ↦ witnessGEval x (witnessXi s ω)) 1)) witnessMu := by
  have hξ0 : Measurable (witnessXi 0) := measurable_pi_apply 0
  have hsub : ∀ ω, sqrtObj witnessObj 1
      (sgSavTrajX ((1 : ℝ) / 16) 1 0
        (fun s x ↦ witnessFEval x (witnessXi s ω))
        (fun s x ↦ witnessGEval x (witnessXi s ω)) 1) =
      sqrtObj witnessObj 1 (-((1 : ℝ) / 16) * (128 / 129) * witnessNoise (ω 0)) :=
    fun ω ↦ by rw [witness_x1]
  exact (integrable_congr (Filter.Eventually.of_forall hsub)).2
    (Integrable.of_bound
      ((Measurable.of_discrete (f := fun b : Bool ↦ sqrtObj witnessObj 1
        (-((1 : ℝ) / 16) * (128 / 129) * witnessNoise b))).comp hξ0).aestronglyMeasurable
      10 (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, sqrtObj_def, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hle : witnessObj (-((1 : ℝ) / 16) * (128 / 129) * witnessNoise (witnessXi 0 ω)) +
            1 ≤ 10 ^ 2 := by
          dsimp [witnessObj]
          linarith [Real.neg_one_le_cos
            (-((1 : ℝ) / 16) * (128 / 129) * witnessNoise (witnessXi 0 ω))]
        exact (Real.sqrt_le_sqrt hle).trans
          (by rw [show (10 : ℝ) ^ 2 = 10 ^ 2 from rfl, Real.sqrt_sq (by norm_num)])))

private theorem witness_int_A (t : ℕ) (ht : t < 1) :
    Integrable (fun ω ↦
      ⟪sqrtObjGrad witnessObj witnessGrad 1
          (sgSavTrajX ((1 : ℝ) / 16) 1 0
            (fun s x ↦ witnessFEval x (witnessXi s ω))
            (fun s x ↦ witnessGEval x (witnessXi s ω)) t) -
        (1 / (2 * Real.sqrt (witnessFEval
          (sgSavTrajX ((1 : ℝ) / 16) 1 0
            (fun s x ↦ witnessFEval x (witnessXi s ω))
            (fun s x ↦ witnessGEval x (witnessXi s ω)) t) (witnessXi t ω) + 1))) •
          witnessGEval
            (sgSavTrajX ((1 : ℝ) / 16) 1 0
              (fun s x ↦ witnessFEval x (witnessXi s ω))
              (fun s x ↦ witnessGEval x (witnessXi s ω)) t) (witnessXi t ω),
        sgSavTrajX ((1 : ℝ) / 16) 1 0
          (fun s x ↦ witnessFEval x (witnessXi s ω))
          (fun s x ↦ witnessGEval x (witnessXi s ω)) (t + 1) -
        sgSavTrajX ((1 : ℝ) / 16) 1 0
          (fun s x ↦ witnessFEval x (witnessXi s ω))
          (fun s x ↦ witnessGEval x (witnessXi s ω)) t⟫) witnessMu := by
  have hξ0 : Measurable (witnessXi 0) := measurable_pi_apply 0
  interval_cases t
  have hsub : ∀ ω,
      ⟪sqrtObjGrad witnessObj witnessGrad 1
          (sgSavTrajX ((1 : ℝ) / 16) 1 0
            (fun s x ↦ witnessFEval x (witnessXi s ω))
            (fun s x ↦ witnessGEval x (witnessXi s ω)) 0) -
        (1 / (2 * Real.sqrt (witnessFEval
          (sgSavTrajX ((1 : ℝ) / 16) 1 0
            (fun s x ↦ witnessFEval x (witnessXi s ω))
            (fun s x ↦ witnessGEval x (witnessXi s ω)) 0) (witnessXi 0 ω) + 1))) •
          witnessGEval
            (sgSavTrajX ((1 : ℝ) / 16) 1 0
              (fun s x ↦ witnessFEval x (witnessXi s ω))
              (fun s x ↦ witnessGEval x (witnessXi s ω)) 0) (witnessXi 0 ω),
        sgSavTrajX ((1 : ℝ) / 16) 1 0
          (fun s x ↦ witnessFEval x (witnessXi s ω))
          (fun s x ↦ witnessGEval x (witnessXi s ω)) 1 -
        sgSavTrajX ((1 : ℝ) / 16) 1 0
          (fun s x ↦ witnessFEval x (witnessXi s ω))
          (fun s x ↦ witnessGEval x (witnessXi s ω)) 0⟫ =
      ⟪sqrtObjGrad witnessObj witnessGrad 1 0 -
        (1 / (2 * Real.sqrt (witnessFEval 0 (ω 0) + 1))) • witnessGEval 0 (ω 0),
        -((1 : ℝ) / 16) * (128 / 129) * witnessNoise (ω 0) - 0⟫ :=
    fun ω ↦ by rw [sgSavTrajX_zero, witness_x1]; rfl
  exact (integrable_congr (Filter.Eventually.of_forall hsub)).2
    (Integrable.of_bound
      ((Measurable.of_discrete (f := fun b : Bool ↦
        ⟪sqrtObjGrad witnessObj witnessGrad 1 0 -
          (1 / (2 * Real.sqrt (witnessFEval 0 b + 1))) • witnessGEval 0 b,
          -((1 : ℝ) / 16) * (128 / 129) * witnessNoise b - 0⟫)).comp
        hξ0).aestronglyMeasurable
      10 (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, sqrtObjGrad_def]
        dsimp [witnessGrad, witnessFEval, witnessObj, witnessGEval, witnessNoise]
        rw [Real.sin_zero, Real.cos_zero]
        norm_num
        split_ifs <;> norm_num))

private theorem witness_int_step (t : ℕ) (ht : t < 1) :
    Integrable (fun ω ↦
      ‖sgSavTrajX ((1 : ℝ) / 16) 1 0
          (fun s x ↦ witnessFEval x (witnessXi s ω))
          (fun s x ↦ witnessGEval x (witnessXi s ω)) (t + 1) -
        sgSavTrajX ((1 : ℝ) / 16) 1 0
          (fun s x ↦ witnessFEval x (witnessXi s ω))
          (fun s x ↦ witnessGEval x (witnessXi s ω)) t‖ ^ 2) witnessMu := by
  have hξ0 : Measurable (witnessXi 0) := measurable_pi_apply 0
  interval_cases t
  have hsub : ∀ ω,
      ‖sgSavTrajX ((1 : ℝ) / 16) 1 0
          (fun s x ↦ witnessFEval x (witnessXi s ω))
          (fun s x ↦ witnessGEval x (witnessXi s ω)) 1 -
        sgSavTrajX ((1 : ℝ) / 16) 1 0
          (fun s x ↦ witnessFEval x (witnessXi s ω))
          (fun s x ↦ witnessGEval x (witnessXi s ω)) 0‖ ^ 2 =
      ‖-((1 : ℝ) / 16) * (128 / 129) * witnessNoise (ω 0) - 0‖ ^ 2 :=
    fun ω ↦ by rw [sgSavTrajX_zero, witness_x1]
  exact (integrable_congr (Filter.Eventually.of_forall hsub)).2
    (Integrable.of_bound
      ((Measurable.of_discrete (f := fun b : Bool ↦
        ‖-((1 : ℝ) / 16) * (128 / 129) * witnessNoise b - 0‖ ^ 2)).comp
        hξ0).aestronglyMeasurable
      10 (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
        dsimp [witnessNoise]
        split_ifs <;> norm_num))

private theorem witness_int_diff (t : ℕ) (ht : t < 1) :
    Integrable (fun ω ↦
      ‖sqrtObjGrad witnessObj witnessGrad 1
          (sgSavTrajX ((1 : ℝ) / 16) 1 0
            (fun s x ↦ witnessFEval x (witnessXi s ω))
            (fun s x ↦ witnessGEval x (witnessXi s ω)) t) -
        (1 / (2 * Real.sqrt (witnessFEval
          (sgSavTrajX ((1 : ℝ) / 16) 1 0
            (fun s x ↦ witnessFEval x (witnessXi s ω))
            (fun s x ↦ witnessGEval x (witnessXi s ω)) t) (witnessXi t ω) + 1))) •
          witnessGEval
            (sgSavTrajX ((1 : ℝ) / 16) 1 0
              (fun s x ↦ witnessFEval x (witnessXi s ω))
              (fun s x ↦ witnessGEval x (witnessXi s ω)) t) (witnessXi t ω)‖ ^ 2) witnessMu := by
  have hξ0 : Measurable (witnessXi 0) := measurable_pi_apply 0
  interval_cases t
  have hsub : ∀ ω,
      ‖sqrtObjGrad witnessObj witnessGrad 1
          (sgSavTrajX ((1 : ℝ) / 16) 1 0
            (fun s x ↦ witnessFEval x (witnessXi s ω))
            (fun s x ↦ witnessGEval x (witnessXi s ω)) 0) -
        (1 / (2 * Real.sqrt (witnessFEval
          (sgSavTrajX ((1 : ℝ) / 16) 1 0
            (fun s x ↦ witnessFEval x (witnessXi s ω))
            (fun s x ↦ witnessGEval x (witnessXi s ω)) 0) (witnessXi 0 ω) + 1))) •
          witnessGEval
            (sgSavTrajX ((1 : ℝ) / 16) 1 0
              (fun s x ↦ witnessFEval x (witnessXi s ω))
              (fun s x ↦ witnessGEval x (witnessXi s ω)) 0) (witnessXi 0 ω)‖ ^ 2 =
      ‖sqrtObjGrad witnessObj witnessGrad 1 0 -
        (1 / (2 * Real.sqrt (witnessFEval 0 (ω 0) + 1))) • witnessGEval 0 (ω 0)‖ ^ 2 :=
    fun ω ↦ by rw [sgSavTrajX_zero]; rfl
  exact (integrable_congr (Filter.Eventually.of_forall hsub)).2
    (Integrable.of_bound
      ((Measurable.of_discrete (f := fun b : Bool ↦
        ‖sqrtObjGrad witnessObj witnessGrad 1 0 -
          (1 / (2 * Real.sqrt (witnessFEval 0 b + 1))) • witnessGEval 0 b‖ ^ 2)).comp
        hξ0).aestronglyMeasurable
      10 (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs, sqrtObjGrad_def]
        dsimp [witnessGrad, witnessFEval, witnessObj, witnessGEval, witnessNoise]
        rw [Real.sin_zero, Real.cos_zero]
        norm_num))

private theorem witness_int_varG (t : ℕ) (ht : t < 1) :
    Integrable (fun ω ↦
      ‖witnessGEval
          (sgSavTrajX ((1 : ℝ) / 16) 1 0
            (fun s x ↦ witnessFEval x (witnessXi s ω))
            (fun s x ↦ witnessGEval x (witnessXi s ω)) t) (witnessXi t ω) -
        witnessGrad
          (sgSavTrajX ((1 : ℝ) / 16) 1 0
            (fun s x ↦ witnessFEval x (witnessXi s ω))
            (fun s x ↦ witnessGEval x (witnessXi s ω)) t)‖ ^ 2) witnessMu := by
  interval_cases t
  have hsub : ∀ ω,
      ‖witnessGEval
          (sgSavTrajX ((1 : ℝ) / 16) 1 0
            (fun s x ↦ witnessFEval x (witnessXi s ω))
            (fun s x ↦ witnessGEval x (witnessXi s ω)) 0) (witnessXi 0 ω) -
        witnessGrad
          (sgSavTrajX ((1 : ℝ) / 16) 1 0
            (fun s x ↦ witnessFEval x (witnessXi s ω))
            (fun s x ↦ witnessGEval x (witnessXi s ω)) 0)‖ ^ 2 =
      ‖witnessGEval 0 (witnessXi 0 ω) - witnessGrad 0‖ ^ 2 :=
    fun ω ↦ by rw [sgSavTrajX_zero]
  simp_rw [hsub]
  exact witness_hgVarInt 0 0

private theorem witness_hlr :
    sgSavLowerBoundC1 (witnessObj 0) 1 1 1 0 ((1 : ℝ) / 2) 1 * Real.sqrt ((1 : ℝ) / 16) +
      sgSavLowerBoundC2 1 1 0 1 (witnessObj 0) * ((1 : ℝ) / 16) +
      sgSavLowerBoundC3 1 0 ≤ 0 := by
  have hw0 : witnessObj 0 = 0 := by simp [witnessObj]
  have hsq16 : Real.sqrt ((1 : ℝ) / 16) = 1 / 4 := by
    rw [show (1 : ℝ) / 16 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq8 : Real.sqrt ((1 : ℝ) * (1 ^ 2 / (8 * 1 ^ 3) * 0 ^ 2 +
      1 / (2 * 1) * ((1 / 2) ^ 2))) ≤ 1 := by
    have h0 : (1 : ℝ) * (1 ^ 2 / (8 * 1 ^ 3) * 0 ^ 2 +
        1 / (2 * 1) * ((1 / 2) ^ 2)) ≤ 1 ^ 2 := by
      norm_num
    exact (Real.sqrt_le_sqrt h0).trans
      (by rw [show (1 : ℝ) ^ 2 = 1 ^ 2 from rfl, Real.sqrt_sq (by norm_num)])
  have h1 : sgSavLowerBoundC1 (witnessObj 0) 1 1 1 0 ((1 : ℝ) / 2) 1 *
      Real.sqrt ((1 : ℝ) / 16) ≤ 1 / 4 := by
    rw [sgSavLowerBoundC1_def, hw0, zero_add, Nat.cast_one, Real.sqrt_one, hsq16, one_mul]
    linarith
  have h2 : sgSavLowerBoundC2 1 1 0 1 (witnessObj 0) * ((1 : ℝ) / 16) = 3 / 128 := by
    simp only [sgSavLowerBoundC2_def, sqrtObjSmoothConst_def, hw0, zero_add, Real.sqrt_one]
    norm_num
  have h3 : sgSavLowerBoundC3 1 0 = -(1 / 2) := by
    rw [sgSavLowerBoundC3_def, Real.sqrt_one]
    norm_num
  linarith

private theorem witness_hint_r1 : Integrable (fun ω ↦
    sgSavTrajR ((1 : ℝ) / 16) 1 0
      (fun s x ↦ witnessFEval x (witnessXi s ω))
      (fun s x ↦ witnessGEval x (witnessXi s ω)) 1) witnessMu :=
  (integrable_congr (Filter.Eventually.of_forall witness_r1)).2
    (integrable_const ((128 : ℝ) / 129))

private theorem witness_hint_r0 : Integrable (fun ω ↦
    sgSavTrajR ((1 : ℝ) / 16) 1 0
      (fun s x ↦ witnessFEval x (witnessXi s ω))
      (fun s x ↦ witnessGEval x (witnessXi s ω)) 0) witnessMu :=
  (integrable_congr (Filter.Eventually.of_forall witness_r0)).2
    (integrable_const (1 : ℝ))

private theorem witness_hvarG_traj (t : ℕ) (ht : t < 1) :
    ∫ ω, ‖witnessGEval
        (sgSavTrajX ((1 : ℝ) / 16) 1 0
          (fun s x ↦ witnessFEval x (witnessXi s ω))
          (fun s x ↦ witnessGEval x (witnessXi s ω)) t) (witnessXi t ω) -
      witnessGrad
        (sgSavTrajX ((1 : ℝ) / 16) 1 0
          (fun s x ↦ witnessFEval x (witnessXi s ω))
          (fun s x ↦ witnessGEval x (witnessXi s ω)) t)‖ ^ 2 ∂witnessMu ≤
      ((1 : ℝ) / 2) ^ 2 := by
  interval_cases t
  simp only [sgSavTrajX_zero]
  exact witness_hgVar 0 0

private theorem witness_hvarF_traj (t : ℕ) (_ : t < 1) :
    ∫ ω, (witnessFEval
        (sgSavTrajX ((1 : ℝ) / 16) 1 0
          (fun s x ↦ witnessFEval x (witnessXi s ω))
          (fun s x ↦ witnessGEval x (witnessXi s ω)) t) (witnessXi t ω) -
      witnessObj
        (sgSavTrajX ((1 : ℝ) / 16) 1 0
          (fun s x ↦ witnessFEval x (witnessXi s ω))
          (fun s x ↦ witnessGEval x (witnessXi s ω)) t)) ^ 2 ∂witnessMu ≤
      (0 : ℝ) ^ 2 := by
  simp [witnessFEval]

private theorem witness_hint_f0 :
    Integrable (fun ω ↦ witnessFEval 0 (witnessXi 0 ω)) witnessMu := by
  simp [witnessFEval]

private theorem witness_hint_varF (t : ℕ) (_ : t < 1) :
    Integrable (fun ω ↦
      (witnessFEval
          (sgSavTrajX ((1 : ℝ) / 16) 1 0
            (fun s x ↦ witnessFEval x (witnessXi s ω))
            (fun s x ↦ witnessGEval x (witnessXi s ω)) t) (witnessXi t ω) -
        witnessObj
          (sgSavTrajX ((1 : ℝ) / 16) 1 0
            (fun s x ↦ witnessFEval x (witnessXi s ω))
            (fun s x ↦ witnessGEval x (witnessXi s ω)) t)) ^ 2) witnessMu := by
  simp [witnessFEval]

private theorem witness_r_lower_bound :
    (1 : ℝ) / 2 ≤ ∫ ω, sgSavTrajR ((1 : ℝ) / 16) 1 0
        (fun s x ↦ witnessFEval x (witnessXi s ω))
        (fun s x ↦ witnessGEval x (witnessXi s ω)) 1 ∂witnessMu ∧
      0 < ∫ ω, sgSavTrajR ((1 : ℝ) / 16) 1 0
        (fun s x ↦ witnessFEval x (witnessXi s ω))
        (fun s x ↦ witnessGEval x (witnessXi s ω)) 1 ∂witnessMu := by
  have hthm := sgSav_r_expectation_lower_bound (μ := witnessMu) (x₀ := 0) (f := witnessObj)
    (gradF := witnessGrad) (fEval := witnessFEval) (gEval := witnessGEval) (T := 1)
    (by norm_num : (0 : ℝ) < 1 / 16) zero_lt_one (by norm_num) zero_le_one le_rfl
    hasLipschitzGrad_witnessObj witness_hfStar (fun x ↦ witness_hfa x true) witness_hfa
    witness_hgrad (witness_hfUnbiased 0 0) witness_hvarG_traj witness_hvarF_traj
    witness_int_F1 witness_hint_r1 witness_hint_r0 witness_hint_f0
    witness_int_A witness_int_step witness_int_diff witness_hint_varF witness_int_varG
    witness_hlr
  rw [Real.sqrt_one] at hthm
  exact hthm

private theorem witness_prob_bound :
    let xTraj : ℕ → (ℕ → Bool) → ℝ := fun t ω ↦
      sgSavTrajX ((1 : ℝ) / 16) 1 0
        (fun s x ↦ witnessFEval x (witnessXi s ω))
        (fun s x ↦ witnessGEval x (witnessXi s ω)) t
    let rTraj : ℕ → (ℕ → Bool) → ℝ := fun t ω ↦
      sgSavTrajR ((1 : ℝ) / 16) 1 0
        (fun s x ↦ witnessFEval x (witnessXi s ω))
        (fun s x ↦ witnessGEval x (witnessXi s ω)) t
    let cN := sgSavConvCN 3 1 (∫ ω, 1 / rTraj 1 ω ^ 2 ∂witnessMu)
      (sgSavConvCF ((1 : ℝ) / 16) 1 1 3 1 ((1 : ℝ) / 2) 1 (witnessObj 0) 0 1)
    witnessMu.real {ω | cN / (1 : ℝ) ^ ((3 : ℝ) / 2) ≤
      (Finset.range 1).inf' ⟨0, Finset.mem_range.2 Nat.zero_lt_one⟩
        (fun t ↦ ‖witnessGrad (xTraj t ω)‖ ^ 2)} ≤ 1 := by
  have hIndep : iIndepFun witnessXi witnessMu := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hξ : ∀ t, Measurable (witnessXi t) := fun t ↦ measurable_pi_apply t
  have hmeasObj : Measurable witnessObj := by unfold witnessObj; fun_prop
  exact sgSav_convergence_prob_bound (μ := witnessMu)
    (by norm_num : (0 : ℝ) < 1 / 16) zero_lt_one zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    zero_lt_one 0 witnessObj witnessGrad witnessFEval witnessGEval
    (hmeasObj.comp measurable_fst)
    ((Real.measurable_sin.comp measurable_fst).add
      ((Measurable.of_discrete (f := witnessNoise)).comp measurable_snd))
    witness_hfa witness_hfB witness_hfStar witness_hgrad hasLipschitzGrad_witnessObj hIndep hξ
    witness_hfUnbiased witness_hgUnbiased witness_hgInt witness_hgVarInt witness_hgVar
    Nat.zero_lt_one
    (fun ω ↦ by rw [witness_r1]; norm_num)
    (by simp_rw [witness_r1]; exact integrable_const _)

/-- **Concrete intended-domain joint non-vacuity witness** on `E = ℝ`:
with `f(x) = 1 - cos x`, `c = 1`, `a = 1`, `B = 3`, `γ = 1`, `L = 1`, `f* = 0`, `σ₀ = 1/2`,
`σf = 0`, `η = 1/16`, `T = 1`, `δ = 1`, and i.i.d. symmetric `±1/2` Bernoulli gradient noise
on `(ℕ → Bool, witnessMu)`, every hypothesis of Theorem 4.1 (`sgSav_expected_energy_dissipation`),
Theorem 4.2 (`sgSav_convergence_prob_bound`), and Theorem 4.3 (`sgSav_r_expectation_lower_bound`)
is jointly satisfied, yielding both `1 / 2 ≤ 𝔼[r_1] ∧ 0 < 𝔼[r_1]` and the high-probability
convergence bound `ℙ(min_{t < 1} ‖∇f(x_t)‖^2 ≥ C_N / 1^{3/2}) ≤ 1`. -/
theorem sgSav_intended_domain_witness :
    let xTraj : ℕ → (ℕ → Bool) → ℝ := fun t ω ↦
      sgSavTrajX ((1 : ℝ) / 16) 1 0
        (fun s x ↦ witnessFEval x (witnessXi s ω))
        (fun s x ↦ witnessGEval x (witnessXi s ω)) t
    let rTraj : ℕ → (ℕ → Bool) → ℝ := fun t ω ↦
      sgSavTrajR ((1 : ℝ) / 16) 1 0
        (fun s x ↦ witnessFEval x (witnessXi s ω))
        (fun s x ↦ witnessGEval x (witnessXi s ω)) t
    let cN := sgSavConvCN 3 1 (∫ ω, 1 / rTraj 1 ω ^ 2 ∂witnessMu)
      (sgSavConvCF ((1 : ℝ) / 16) 1 1 3 1 ((1 : ℝ) / 2) 1 (witnessObj 0) 0 1)
    ((1 : ℝ) / 2 ≤ ∫ ω, rTraj 1 ω ∂witnessMu ∧ 0 < ∫ ω, rTraj 1 ω ∂witnessMu) ∧
    (witnessMu.real {ω | cN / (1 : ℝ) ^ ((3 : ℝ) / 2) ≤
      (Finset.range 1).inf' ⟨0, Finset.mem_range.2 Nat.zero_lt_one⟩
        (fun t ↦ ‖witnessGrad (xTraj t ω)‖ ^ 2)} ≤ 1) :=
  ⟨witness_r_lower_bound, witness_prob_bound⟩

end IntendedDomainWitness

/-! ### Part II: Compiling Disproofs for Source Discrepancies (`README.md#formalization-notes`) -/

section ErrataCounterexamples

/-- **Erratum 1 counterexample (`arXiv:2411.06573v1`, line 595)**:
in the proof of Theorem A.3 (`\label{thm:r-strictly-positive}`), the paper omits the Lipschitz
constant `L` of `∇f` from the first term of `L_F`, writing
`L_F^{paper} = (1 / (2 F(x*))) (1 + γ^2 / (2 F(x*)^2))`.
For the `L = 100`-smooth objective `f(x) = (1 - cos (100 x)) / 100` with `c = 1`, `a = 1`
(`F(x*) = 1`), and `γ = 1` (`|∇f(x)| = |sin (100 x)| ≤ 1`), the paper's constant evaluates to
`L_F^{paper} = 3 / 4`, which is violated at `x = 0`, `y = π / 200`. -/
theorem erratum_smoothness_const_missing_L_counterexample :
    let f : ℝ → ℝ := fun x ↦ (1 - Real.cos (100 * x)) / 100
    let gradF : ℝ → ℝ := fun x ↦ Real.sin (100 * x)
    let c : ℝ := 1
    let a : ℝ := 1
    let γ : ℝ := 1
    let L : ℝ := 100
    let L_F_paper : ℝ := (1 / (2 * Real.sqrt a)) * (1 + γ ^ 2 / (2 * a))
    (∀ x, a ≤ f x + c) ∧
    (∀ x, ‖gradF x‖ ^ 2 ≤ γ ^ 2) ∧
    TauCeti.HasLipschitzGrad L f gradF ∧
    ∃ x y : ℝ, L_F_paper * ‖x - y‖ <
      ‖sqrtObjGrad f gradF c x - sqrtObjGrad f gradF c y‖ := by
  intro f gradF c a γ L L_F_paper
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, ?_, 0, Real.pi / 200, ?_⟩
  · dsimp [f, a, c]
    linarith [Real.cos_le_one (100 * x)]
  · dsimp [gradF, γ]
    rw [sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq (100 * x), sq_nonneg (Real.cos (100 * x))]
  · refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd1 : HasDerivAt (fun t ↦ 100 * t) 100 x := by
        simpa using (hasDerivAt_id x).const_mul (100 : ℝ)
      have hd2 : HasDerivAt f (gradF x) x := by
        have hcos := (Real.hasDerivAt_cos (100 * x)).comp x hd1
        have hsub := (hasDerivAt_const x (1 : ℝ)).sub hcos
        convert hsub.div_const 100 using 1
        · ext t; simp [f]
        · dsimp [gradF]; ring
      convert hd2.hasFDerivAt using 1
      ext
      simp [innerSL_apply_apply]
    · have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := gradF) (f' := fun t ↦ 100 * Real.cos (100 * t)) (s := Set.univ) (C := 100)
        (fun t _ ↦ by
          have hd1 : HasDerivAt (fun s ↦ 100 * s) 100 t := by
            simpa using (hasDerivAt_id t).const_mul (100 : ℝ)
          have hd2 : HasDerivAt gradF (Real.cos (100 * t) * 100) t :=
            (Real.hasDerivAt_sin (100 * t)).comp t hd1
          convert hd2.hasDerivWithinAt using 1
          ring)
        (fun t _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
          nlinarith [Real.abs_cos_le_one (100 * t)])
        convex_univ (Set.mem_univ y) (Set.mem_univ x)
      simpa [L] using hlip
  · have hLF : L_F_paper = 3 / 4 := by
      dsimp [L_F_paper, a, γ]; norm_num
    have hgrad0 : sqrtObjGrad f gradF c 0 = 0 := by
      rw [sqrtObjGrad_def]; simp [gradF]
    have hgrady : sqrtObjGrad f gradF c (Real.pi / 200) = 1 / (2 * Real.sqrt (101 / 100)) := by
      have h100 : 100 * (Real.pi / 200) = Real.pi / 2 := by ring
      rw [sqrtObjGrad_def]; simp [f, gradF, c, h100]
      norm_num
    rw [hLF, hgrad0, hgrady, zero_sub, zero_sub, norm_neg, norm_neg,
      Real.norm_of_nonneg (div_nonneg Real.pi_pos.le (by norm_num)),
      Real.norm_of_nonneg (by positivity)]
    have hpi : Real.pi < 4 := Real.pi_lt_d2.trans (by norm_num)
    have hsq : Real.sqrt (101 / 100) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hlow : (1 : ℝ) / 4 < 1 / (2 * Real.sqrt (101 / 100)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith

/-- **Erratum 2 counterexample (`arXiv:2411.06573v1`, line 535)**:
in Stage I of Theorem A.2 (line 535), the paper bounds `D` using `2 (f(x_0) + c) B / η` inside
the square root instead of `2 (f(x_0) + c) B^2 / (a η)`, dropping the `1 / a` factor from
`E ≤ 2 (f(x_0) + c) B / (a η)` (line 532) as well as the `B` factor from `r_{t+1}^2 ≤ B ρ_t^2`.
For `f(x_0) + c = 1/8 = a = B`, `η = 1`, `T = 1`, `G_0 = 1/2`, we have
`ρ_0^2 ‖G_0‖^2 = 1 / 16 > 1 / 32 = 2 (f(x_0) + c) B / η`, whereas
`r_1^2 ‖G_0‖^2 = 1 / 128 ≤ 1 / 4 = 2 (f(x_0) + c) B^2 / (a η)`. -/
theorem erratum_D_bound_missing_B_counterexample :
    let η : ℝ := 1
    let c : ℝ := 0
    let a : ℝ := (1 : ℝ) / 8
    let B : ℝ := (1 : ℝ) / 8
    let f₀ : ℝ := (1 : ℝ) / 8
    let g₀ : ℝ := (1 : ℝ) / 2
    let r₀ : ℝ := Real.sqrt (f₀ + c)
    let r₁ : ℝ := sgSavNextR η c r₀ f₀ g₀
    let ρ₀ : ℝ := r₁ / Real.sqrt (f₀ + c)
    2 * (f₀ + c) * B / η < ρ₀ ^ 2 * ‖g₀‖ ^ 2 ∧
    r₁ ^ 2 * ‖g₀‖ ^ 2 ≤ 2 * (f₀ + c) * B ^ 2 / (a * η) := by
  intro η c a B f₀ g₀ r₀ r₁ ρ₀
  have hr1 : r₁ = Real.sqrt ((1 : ℝ) / 8) / 2 := by
    dsimp [r₁, r₀, f₀, c, g₀, η]
    rw [sgSavNextR_def, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  have hρ0 : ρ₀ = 1 / 2 := by
    dsimp [ρ₀, f₀, c]
    rw [hr1, show (1 : ℝ) / 8 + 0 = 1 / 8 by ring]
    have hne : Real.sqrt ((1 : ℝ) / 8) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    field_simp [hne]
  have hsq_ρ : ρ₀ ^ 2 * ‖g₀‖ ^ 2 = 1 / 16 := by
    rw [hρ0]
    dsimp [g₀]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  have hsq_r : r₁ ^ 2 * ‖g₀‖ ^ 2 = 1 / 128 := by
    rw [hr1, div_pow, Real.sq_sqrt (by norm_num)]
    dsimp [g₀]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  rw [hsq_ρ, hsq_r]
  dsimp [f₀, c, B, a, η]
  constructor <;> norm_num

/-- **Erratum 3 counterexample (`arXiv:2411.06573v1`, lines 230 and 503–536)**:
Assumption (A.3) (`𝔼[‖G_t - ∇f(x_t)‖^2] ≤ σ_0^2`) bounds only the second moment of the
stochastic gradient noise, which does not uniformly bound fourth moments `𝔼[‖G_t‖^4]` or
guarantee integrability of `r_{t+1} |⟨∇f(x_t) - G_t, G_t⟩|` without a bounded-gradient-norm or
fourth-moment assumption. For every `m ≥ 2`, the symmetric three-point noise taking `±m` with
probability `1 / (2 m^2)` and `0` with probability `1 - 1 / m^2` has mean `0` and variance `1`,
while its fourth moment equals `m^2`. -/
theorem erratum_unbounded_stochastic_grad_fourth_moment_counterexample (m : ℝ) (hm : 2 ≤ m) :
    let p_pos : ℝ := 1 / (2 * m ^ 2)
    let p_zero : ℝ := 1 - 1 / m ^ 2
    let p_neg : ℝ := 1 / (2 * m ^ 2)
    0 ≤ p_pos ∧ 0 ≤ p_zero ∧ 0 ≤ p_neg ∧
    p_pos + p_zero + p_neg = 1 ∧
    p_pos * m + p_zero * 0 + p_neg * (-m) = 0 ∧
    p_pos * m ^ 2 + p_zero * 0 ^ 2 + p_neg * (-m) ^ 2 = 1 ∧
    p_pos * m ^ 4 + p_zero * 0 ^ 4 + p_neg * (-m) ^ 4 = m ^ 2 := by
  intro p_pos p_zero p_neg
  have hm_pos : 0 < m := by linarith
  have hm2_ge : 4 ≤ m ^ 2 := by nlinarith
  refine ⟨by positivity, ?_, by positivity, ?_, ?_, ?_, ?_⟩
  · dsimp [p_zero]
    have h1 : 1 / m ^ 2 ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  · dsimp [p_pos, p_zero, p_neg]; field_simp [hm_pos.ne']; ring
  · dsimp [p_pos, p_zero, p_neg]; ring
  · dsimp [p_pos, p_zero, p_neg]; field_simp [hm_pos.ne']; ring
  · dsimp [p_pos, p_zero, p_neg]; field_simp [hm_pos.ne']; ring

/-- **Erratum 4 counterexample (`arXiv:2411.06573v1`, lines 240, 247, 555, 560, 564)**:
in Stage II of Theorem A.2 (line 555), Hölder's inequality with conjugate exponents `(3/2, 3)`
applied to `X = (r_t ‖∇f(x_t)‖^2)^{2/3}` and `Y = (1 / r_t)^{2/3}` produces the second-moment
factor `(𝔼[1 / r_T^2])^{1/2}`, which can be strictly larger than the first moment `𝔼[1 / r_T]`
written in the paper. On `Bool` with fair Bernoulli probability, `r_T(true) = 1`,
`r_T(false) = 1/8`, and `‖∇f(x_t)(ω)‖ = 1 / r_T(ω)`, the paper's inequality
`(𝔼[‖∇f(x_t)‖^{4/3}])^{3/2} ≤ 𝔼[r_t ‖∇f(x_t)‖^2] * 𝔼[1 / r_T]` fails (`(17/2)^{3/2} > 81/4`),
whereas the repaired bound with `(𝔼[1 / r_T^2])^{1/2}` holds (`(17/2)^{3/2} ≤ (9/2) √(65/2)`). -/
theorem erratum_holder_first_vs_second_moment_counterexample :
    let rT : Bool → ℝ := fun b ↦ if b then 1 else (1 : ℝ) / 8
    let gNorm : Bool → ℝ := fun b ↦ 1 / rT b
    (∫ b, rT b * gNorm b ^ 2 ∂witnessBoolMeasure) *
      (∫ b, 1 / rT b ∂witnessBoolMeasure) <
    (∫ b, gNorm b ^ ((4 : ℝ) / 3) ∂witnessBoolMeasure) ^ ((3 : ℝ) / 2) ∧
    (∫ b, gNorm b ^ ((4 : ℝ) / 3) ∂witnessBoolMeasure) ^ ((3 : ℝ) / 2) ≤
    (∫ b, rT b * gNorm b ^ 2 ∂witnessBoolMeasure) *
      (∫ b, 1 / rT b ^ 2 ∂witnessBoolMeasure) ^ ((1 : ℝ) / 2) := by
  intro rT gNorm
  have hrg2 : ∫ b, rT b * gNorm b ^ 2 ∂witnessBoolMeasure = 9 / 2 := by
    rw [integral_witnessBoolMeasure]
    dsimp [gNorm, rT]
    norm_num
  have hinv1 : ∫ b, 1 / rT b ∂witnessBoolMeasure = 9 / 2 := by
    rw [integral_witnessBoolMeasure]
    dsimp [rT]
    norm_num
  have hinv2 : ∫ b, 1 / rT b ^ 2 ∂witnessBoolMeasure = 65 / 2 := by
    rw [integral_witnessBoolMeasure]
    dsimp [rT]
    norm_num
  have hg43 : ∫ b, gNorm b ^ ((4 : ℝ) / 3) ∂witnessBoolMeasure = 17 / 2 := by
    rw [integral_witnessBoolMeasure]
    dsimp [gNorm, rT]
    norm_num
  rw [hrg2, hinv1, hinv2, hg43]
  have hbase : (9 : ℝ) / 2 * ((9 : ℝ) / 2) < ((17 : ℝ) / 2) ^ ((3 : ℝ) / 2) := by
    have hsq : ((9 : ℝ) / 2 * ((9 : ℝ) / 2)) ^ (2 : ℝ) <
        (((17 : ℝ) / 2) ^ ((3 : ℝ) / 2)) ^ (2 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra! hle
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hle (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hupper : ((17 : ℝ) / 2) ^ ((3 : ℝ) / 2) ≤ (9 : ℝ) / 2 * ((65 : ℝ) / 2) ^ ((1 : ℝ) / 2) := by
    have hhold := sgSav_holder_grad_norm_rpow (μ := witnessBoolMeasure)
      (r_t := rT) (r_T := rT) (gNorm := gNorm)
      (fun b ↦ by dsimp [rT]; split_ifs <;> norm_num)
      (fun _ ↦ le_rfl)
      (fun b ↦ by dsimp [gNorm, rT]; split_ifs <;> norm_num)
      (integrable_witnessBoolMeasure _) (integrable_witnessBoolMeasure _)
      (integrable_witnessBoolMeasure _) (integrable_witnessBoolMeasure _)
    rw [hrg2, hinv2, hg43] at hhold
    exact hhold
  exact ⟨hbase, hupper⟩

end ErrataCounterexamples

end Papers.arxiv_2411_06573

end
