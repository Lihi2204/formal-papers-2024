module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaming Liang, "Variance Reduction and Low
   Sample Complexity in Stochastic Optimization via Proximal Point Method", arXiv:2402.08992v3,
   https://arxiv.org/abs/2402.08992. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08992.ProximalAnalysis

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Formalization Notes: Lemma 4.4(a) Expectation Step Counterexample

This module formalizes a concrete one-dimensional counterexample under all standing assumptions
`(A1)`–`(A5)` to the expectation step at line 614 of `arXiv:2402.08992v3`
(`paper_ver3.tex`) inside the proof of Lemma 4.4(a)
(`\label{lem:qk}`, lines 580–625).

In `paper_ver3.tex`, equation `\eqref{ineq:u}` (line 595) states that for every deterministic
`x \in \mathrm{dom}\, h`,
`\phi(x) \ge \phi(\bar{y}) + \mathbb{E}[\langle v_k, x - \bar{y} \rangle] +`
`\frac{\mu}{2}\|x - \bar{y}\|^2`, where `\bar{y}` is the unique global minimizer of
`y \mapsto \phi(y) - \langle \mathbb{E}[v_k], y \rangle` over `\mathrm{dom}\, h`. At line 614,
substituting the random iterate `x = w_k` and taking expectation yields
`\langle \mathbb{E}[v_k], \mathbb{E}[w_k] - \bar{y} \rangle`, whereas line 614 writes
`\mathbb{E}[\langle v_k, w_k - \bar{y} \rangle]`, omitting the subgradient-iterate covariance
`C_k = \mathrm{ppmGradIterateCov} = \mathbb{E}[\langle v_k - \mathbb{E}[v_k], w_k \rangle]`.

On `errataQkExampleProblem` (`d = 1`, `\mathrm{dom}\, h = [-1/2, 1]`, `f(x) = \frac{1}{2}\|x\|^2`,
`h(x) = \max\{0, 2 x_1\}`, `\mu = 1`, `L = 2`, `\sigma = 200`, `D = 2`, uniform Bernoulli noise on
`Bool`) with `I = 1`, `\lambda = 1`, `\alpha = 19/20`, `\bar{z}_0 = 0`, and two independent draws
`(\xi_0, \xi_1)` on `Bool \times Bool`:
- `C_2 = \mathrm{ppmGradIterateCov} = 19 / 1280 > 0` (`errataQk_gradIterateCov_eq`),
- `\bar{y} = -\frac{1}{8} e_1 \in \mathrm{dom}\, h` is the unique global minimizer of
  `y \mapsto \phi(y) - \langle \mathbb{E}[v_2], y \rangle` (`errataQk_yBar_isUniqueMin`), and
- all Lemma 4.4 hypotheses hold on `errataQkExampleProblem` and `errataQkSamples` while the
  literal inequality at line 614 of `arXiv:2402.08992v3` (`paper_ver3.tex`) fails strictly by
  `19 / 1280 > 0` (`lem_qk_line614_expectation_counterexample`).

## Main declarations

- `Papers.arxiv_2402_08992.qkTwoPointProb`: Uniform Bernoulli probability measure on `Bool`.
- `Papers.arxiv_2402_08992.errataQkExampleProblem`: Concrete 1D `CompositeObjective 1 Bool`
  satisfying `(A1)`–`(A5)`.
- `Papers.arxiv_2402_08992.errataQkSamples`: Sample adapter extracting the two independent draws
  `(\xi_0, \xi_1)` from `Bool \times Bool` used at `k = 2`.
- `Papers.arxiv_2402_08992.errataQk_gradIterateCov_eq`: Exact evaluation
  `ppmGradIterateCov ... = 19 / 1280 > 0`.
- `Papers.arxiv_2402_08992.errataQk_yBar_isUniqueMin`: Verification that
  `\bar{y} = -\frac{1}{8} e_1` is the unique global minimizer of
  `y \mapsto \phi(y) - \langle \mathbb{E}[v_2], y \rangle` on `\mathrm{dom}\, h`.
- `Papers.arxiv_2402_08992.lem_qk_line614_expectation_counterexample`: Verification of all
  Lemma 4.4 hypotheses and falsification of the literal expectation step at line 614 of
  `arXiv:2402.08992v3` (`paper_ver3.tex`).

## Source correspondence

- `arXiv:2402.08992v3` (`paper_ver3.tex`,
  lines 580–625, specifically `\eqref{ineq:u}` at line 595 and the expectation step at line 614):
  - `Papers.arxiv_2402_08992.errataQk_gradIterateCov_eq`,
    `Papers.arxiv_2402_08992.lem_qk_line614_expectation_counterexample`.

## Formalization notes

- Lemma 4.4(a) (`\label{lem:qk}`, `arXiv:2402.08992v3`, `paper_ver3.tex` line 614) substitutes the
  random iterate `x = w_k` into `\eqref{ineq:u}` and writes
  `\mathbb{E}[\langle v_k, w_k - \bar{y} \rangle]` instead of
  `\langle \mathbb{E}[v_k], \mathbb{E}[w_k] - \bar{y} \rangle`, dropping
  `C_k = \mathbb{E}[\langle v_k - \mathbb{E}[v_k], w_k \rangle]`. On `errataQkExampleProblem`
  with `I = 1`, `\lambda = 1`, `\alpha = 19/20`, and `\bar{z}_0 = 0`, `C_2 = 19/1280 > 0`,
  `\mathbb{E}[\phi(w_2)] = 689/12800`, and the literal line-614 lower bound equals `879/12800`,
  falsifying the literal line-614 inequality.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2402_08992

attribute [local instance] CompositeObjective.isProbabilityMeasure_P
/-- Uniform two-point probability measure on `Bool` assigning mass `1/2` to each outcome. -/
noncomputable def qkTwoPointProb : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

theorem qkTwoPointProb_def :
    qkTwoPointProb =
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := by
  unfold qkTwoPointProb; rfl

section

local instance instIsProbabilityMeasureQkTwoPointProb : IsProbabilityMeasure qkTwoPointProb where
  measure_univ := by
    simp only [qkTwoPointProb_def, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

private lemma integral_qkTwoPointProb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Bool → E) :
    ∫ b, g b ∂qkTwoPointProb = (1 / 2 : ℝ) • (g true + g false) := by
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  simp only [qkTwoPointProb_def]
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_add]

private lemma integral_qkProdProb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Bool × Bool → E) :
    ∫ ω, g ω ∂(Measure.prod qkTwoPointProb qkTwoPointProb) =
      (1 / 4 : ℝ) • (g (true, true) + g (true, false) + g (false, true) + g (false, false)) := by
  rw [integral_prod g Integrable.of_finite]
  simp only [integral_qkTwoPointProb]
  module

private lemma integral_qkProdProb_real (g : Bool × Bool → ℝ) :
    ∫ ω, g ω ∂(Measure.prod qkTwoPointProb qkTwoPointProb) =
      (1 / 4 : ℝ) * (g (true, true) + g (true, false) + g (false, true) + g (false, false)) := by
  simpa [smul_eq_mul] using integral_qkProdProb g

private noncomputable def errataQkGradOracle (x : EuclideanSpace ℝ (Fin 1)) (b : Bool) :
    EuclideanSpace ℝ (Fin 1) :=
  x + (if b then (1 : ℝ) else (-1 : ℝ)) • EuclideanSpace.single 0 (196 * x 0 - 2)

private lemma errataQk_domH_convex :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1 / 2 : ℝ) 1} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    at hx hy ⊢
  constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

private lemma errataQk_half_norm_sq_hasGradientAt (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
  rw [hasGradientAt_iff_tendsto]
  have hid : ∀ y : EuclideanSpace ℝ (Fin 1),
      (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 - ⟪x, y - x⟫_ℝ =
        (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
    intro y
    have h1 : (1 / 2 : ℝ) * ‖(y - x) + x‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 - ⟪x, y - x⟫_ℝ =
        (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_comm (y - x) x]; ring
    rwa [sub_add_cancel] at h1
  have hsimp : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      ‖y - x‖⁻¹ * ‖(1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 - ⟪x, y - x⟫_ℝ‖) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y - x‖ := by
    ext y
    rw [hid y, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hyx : y = x
    · simp [hyx]
    · have hpos : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx)
      field_simp
  rw [hsimp]
  have h0 : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y - x‖)
      (nhds x) (nhds ((1 / 2 : ℝ) * ‖x - x‖)) :=
    (continuous_const.mul (continuous_id.sub continuous_const).norm).tendsto x
  simpa using h0

/-- Concrete one-dimensional stochastic composite problem satisfying all standing assumptions
`(A1)`–`(A5)` with `\mathrm{dom}\, h = [-1/2, 1]`, `f(x) = \frac{1}{2}\|x\|^2`,
`h(x) = \max\{0, 2 x_1\}`, `\mu = 1`, `L = 2`, `\sigma = 200`, and `D = 2`. -/
noncomputable def errataQkExampleProblem : CompositeObjective 1 Bool where
  f := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  h := fun x ↦ max 0 (2 * x 0)
  domH := {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1 / 2 : ℝ) 1}
  gradF := fun x ↦ x
  F := fun x _ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  s := errataQkGradOracle
  P := qkTwoPointProb
  μ := 1
  L := 2
  σ := 200
  D := 2
  isProbabilityMeasure_P := inferInstance
  mu_pos := zero_lt_one
  L_pos := zero_lt_two
  sigma_nonneg := by norm_num
  D_pos := zero_lt_two
  domH_nonempty := ⟨0, by
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, PiLp.zero_apply]; constructor <;> norm_num⟩
  domH_closed := isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  domH_convex := errataQk_domH_convex
  h_lsc := (continuous_const.max
    (continuous_const.mul
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0))).continuousOn.lowerSemicontinuousOn
  h_convex := ⟨errataQk_domH_convex, fun x _ y _ a b ha hb _ ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine max_le (by positivity) ?_
    have hx0 : 2 * x 0 ≤ max 0 (2 * x 0) := le_max_right _ _
    have hy0 : 2 * y 0 ≤ max 0 (2 * y 0) := le_max_right _ _
    nlinarith⟩
  f_strongConvex := by
    have h := CompositeObjective.half_norm_sq_strongConvex (d := 1) 1 0
    refine ⟨errataQk_domH_convex, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h2 := h.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [sub_zero, mul_one, div_one] at h2; exact h2
  f_hasGradientAt := fun x _ ↦ errataQk_half_norm_sq_hasGradientAt x
  gradF_lipschitz := fun x _ y _ ↦ by linarith [norm_nonneg (x - y)]
  domH_diam := fun x hx y hy ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hx hy
    rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, PiLp.sub_apply,
      Real.norm_eq_abs, sq_abs, Finset.sum_singleton, Real.sqrt_sq_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  oracleF_unbiased := fun _ _ ↦ by
    rw [integral_qkTwoPointProb]; simp only [← two_smul ℝ, smul_smul]; norm_num
  oracleS_unbiased := fun x _ ↦ by
    rw [integral_qkTwoPointProb]
    simp only [errataQkGradOracle, ↓reduceIte, Bool.false_eq_true]; module
  oracleS_variance := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hx
    rw [integral_qkTwoPointProb]
    have hnorm : ‖EuclideanSpace.single (0 : Fin 1) (196 * x 0 - 2)‖ = |196 * x 0 - 2| := by
      simp [PiLp.norm_single]
    simp only [errataQkGradOracle, add_sub_cancel_left, ↓reduceIte, Bool.false_eq_true, norm_smul,
      Real.norm_eq_abs, hnorm, abs_one, abs_neg, one_mul, sq_abs, smul_eq_mul]
    have hlo : -200 ≤ 196 * x 0 - 2 := by linarith [hx.1]
    have hhi : 196 * x 0 - 2 ≤ 200 := by linarith [hx.2]
    nlinarith
  oracleF_meas := measurable_const.mul (measurable_fst.norm.pow_const 2)
  oracleS_meas := by
    have hcoeff : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × Bool ↦
        (if p.2 = true then (1 : ℝ) else (-1 : ℝ)) * (196 * p.1 0 - 2)) :=
      ((measurable_of_countable (fun b : Bool ↦ if b = true then (1 : ℝ) else (-1 : ℝ))).comp
        measurable_snd).mul
        ((measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp
          measurable_fst)).sub measurable_const)
    have hvec : (fun p : EuclideanSpace ℝ (Fin 1) × Bool ↦ errataQkGradOracle p.1 p.2) =
        fun p ↦ p.1 +
          ((if p.2 = true then (1 : ℝ) else (-1 : ℝ)) * (196 * p.1 0 - 2)) •
            EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext ⟨x, b⟩ i; fin_cases i; by_cases hb : b <;> simp [errataQkGradOracle, hb]
    rw [show Function.uncurry errataQkGradOracle =
      fun p : EuclideanSpace ℝ (Fin 1) × Bool ↦ errataQkGradOracle p.1 p.2 from rfl, hvec]
    exact measurable_fst.add (hcoeff.smul_const _)
  gradF_meas := measurable_id
  oracleF_integrable := fun _ _ ↦ Integrable.of_finite
  oracleS_integrable := fun _ _ ↦ Integrable.of_finite
  oracleS_sq_integrable := fun _ _ ↦ Integrable.of_finite

/-- Two-draw sample adapter on `Bool \times Bool` extracting the two independent draws
`(\xi_0, \xi_1) = (\mathrm{fst}, \mathrm{snd})` used at `k = 2` (`0 ↦ Prod.fst` and
`m + 1 ↦ Prod.snd`, since only `\xi_0` and `\xi_1` enter the `I = 1`, `k = 2` iterates). -/
def errataQkSamples : ℕ → Bool × Bool → Bool
  | 0 => Prod.fst
  | _ + 1 => Prod.snd

private lemma errataQk_subproblemObj_eq (S x : EuclideanSpace ℝ (Fin 1)) :
    pssSubproblemObj errataQkExampleProblem 0 1 S x =
      max 0 (2 * x 0) + S 0 * x 0 + (1 / 2 : ℝ) * (x 0) ^ 2 := by
  rw [pssSubproblemObj_def]
  have hh : errataQkExampleProblem.h x = max 0 (2 * x 0) := rfl
  have hip : ⟪S, x⟫_ℝ = S 0 * x 0 := by simp [PiLp.inner_apply, mul_comm]
  have hnorm : ‖x - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = (x 0) ^ 2 := by
    rw [sub_zero, EuclideanSpace.norm_eq]; simp [Real.sq_sqrt (sq_nonneg _)]
  rw [hh, hip, hnorm]; ring

private lemma errataQk_minimizer_eq {S : EuclideanSpace ℝ (Fin 1)} {c : ℝ}
    (hc_lo : -1 / 2 ≤ c) (hc_hi : c ≤ 1)
    (hopt : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ∈ Set.Icc (-1 / 2 : ℝ) 1 →
      max 0 (2 * c) + S 0 * c + (1 / 2 : ℝ) * c ^ 2 ≤
        max 0 (2 * x 0) + S 0 * x 0 + (1 / 2 : ℝ) * (x 0) ^ 2) :
    pssSubproblemMinimizer errataQkExampleProblem 0 1 S = EuclideanSpace.single 0 c := by
  set p : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 c
  have hp_mem : p ∈ errataQkExampleProblem.domH := by
    simp only [errataQkExampleProblem, Set.mem_ofPred_eq, Set.mem_Icc, p, PiLp.single_apply,
      ↓reduceIte]
    exact ⟨hc_lo, hc_hi⟩
  refine (existsUnique_isMinOn_pssSubproblemObj errataQkExampleProblem 0 zero_lt_one S).unique
    ⟨pssSubproblemMinimizer_mem errataQkExampleProblem 0 zero_lt_one S,
     pssSubproblemMinimizer_isMinOn errataQkExampleProblem 0 zero_lt_one S⟩ ⟨hp_mem, fun x hx ↦ ?_⟩
  dsimp only [Set.mem_ofPred_eq]
  simp only [errataQkExampleProblem, Set.mem_ofPred_eq, Set.mem_Icc] at hx
  rw [errataQk_subproblemObj_eq, errataQk_subproblemObj_eq]
  have hp0 : p 0 = c := by simp [p]
  rw [hp0]; exact hopt x hx

private lemma errataQk_iterates_eval (b₀ b₁ : Bool) :
    let (x2, y2, v2) := match b₀, b₁ with
      | true, _ => ((0 : ℝ), (0 : ℝ), (0 : ℝ))
      | false, true => ((1 : ℝ), (-17 / 40 : ℝ), (-1 : ℝ))
      | false, false => ((-1 / 2 : ℝ), (-1 / 2 : ℝ), (1 / 2 : ℝ))
    pssIterateX errataQkExampleProblem 0 (19 / 20) 1
        (fun m ↦ errataQkSamples m (b₀, b₁)) 2 = EuclideanSpace.single 0 x2 ∧
      pssIterateY errataQkExampleProblem 0 (19 / 20) 1
        (fun m ↦ errataQkSamples m (b₀, b₁)) 2 = EuclideanSpace.single 0 y2 ∧
      ppmSubgrad 1 0 (pssIterateX errataQkExampleProblem 0 (19 / 20) 1
        (fun m ↦ errataQkSamples m (b₀, b₁)) 2) = EuclideanSpace.single 0 v2 := by
  have hS1 : pssGradSeq errataQkExampleProblem 0 (19 / 20) 1
      (fun m ↦ errataQkSamples m (b₀, b₁)) 1 =
      EuclideanSpace.single 0 (if b₀ then (-2 : ℝ) else 2) := by
    rw [pssGradSeq_one]; ext i; fin_cases i
    by_cases hb₀ : b₀ <;> simp [errataQkExampleProblem, errataQkGradOracle, errataQkSamples, hb₀]
  have hx1 : pssIterateX errataQkExampleProblem 0 (19 / 20) 1
      (fun m ↦ errataQkSamples m (b₀, b₁)) 1 =
      EuclideanSpace.single 0 (if b₀ then (0 : ℝ) else (-1 / 2 : ℝ)) := by
    rw [pssIterateX_one, hS1]
    by_cases hb₀ : b₀
    · simp only [hb₀, ↓reduceIte]
      refine errataQk_minimizer_eq (by norm_num) (by norm_num) fun x _ ↦ ?_
      simp only [PiLp.single_apply, ↓reduceIte, mul_zero, max_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      by_cases hx0 : 0 ≤ x 0
      · have := le_max_right (0 : ℝ) (2 * x 0); nlinarith [sq_nonneg (x 0)]
      · push Not at hx0; have := le_max_left (0 : ℝ) (2 * x 0); nlinarith [sq_nonneg (x 0)]
    · simp only [hb₀, Bool.false_eq_true, ↓reduceIte]
      refine errataQk_minimizer_eq (by norm_num) (by norm_num) fun x hx ↦ ?_
      simp only [PiLp.single_apply, ↓reduceIte]
      rw [max_eq_left (by norm_num)]
      have hmax_x : 0 ≤ max (0 : ℝ) (2 * x 0) := le_max_left _ _
      have hx_lo : -1 / 2 ≤ x 0 := hx.1
      nlinarith [sq_nonneg (x 0 + 1 / 2)]
  have hy1 := (pssIterateY_one errataQkExampleProblem 0 (19 / 20) 1
    (fun m ↦ errataQkSamples m (b₀, b₁))).trans hx1
  cases b₀
  · cases b₁
    · have hS2 : pssGradSeq errataQkExampleProblem 0 (19 / 20) 1
          (fun m ↦ errataQkSamples m (false, false)) 2 = EuclideanSpace.single 0 (55 / 8 : ℝ) := by
        rw [pssGradSeq_succ, hS1, hx1]; ext i; fin_cases i
        simp [errataQkExampleProblem, errataQkGradOracle, errataQkSamples]; norm_num
      have hx2 : pssIterateX errataQkExampleProblem 0 (19 / 20) 1
          (fun m ↦ errataQkSamples m (false, false)) 2 = EuclideanSpace.single 0 (-1 / 2 : ℝ) := by
        rw [pssIterateX_succ, hS2]
        refine errataQk_minimizer_eq (by norm_num) (by norm_num) fun x hx ↦ ?_
        simp only [PiLp.single_apply, ↓reduceIte]; rw [max_eq_left (by norm_num)]
        have := le_max_left (0 : ℝ) (2 * x 0); have := hx.1; nlinarith [sq_nonneg (x 0 + 1 / 2)]
      have hy2 : pssIterateY errataQkExampleProblem 0 (19 / 20) 1
          (fun m ↦ errataQkSamples m (false, false)) 2 = EuclideanSpace.single 0 (-1 / 2 : ℝ) := by
        rw [pssIterateY_succ, hy1, hx2]; simp [← add_smul]
      refine ⟨hx2, hy2, ?_⟩
      rw [hx2, ppmSubgrad_def]; ext i; fin_cases i; simp; norm_num
    · have hS2 : pssGradSeq errataQkExampleProblem 0 (19 / 20) 1
          (fun m ↦ errataQkSamples m (false, true)) 2 = EuclideanSpace.single 0 (-25 / 8 : ℝ) := by
        rw [pssGradSeq_succ, hS1, hx1]; ext i; fin_cases i
        simp [errataQkExampleProblem, errataQkGradOracle, errataQkSamples]; norm_num
      have hx2 : pssIterateX errataQkExampleProblem 0 (19 / 20) 1
          (fun m ↦ errataQkSamples m (false, true)) 2 = EuclideanSpace.single 0 (1 : ℝ) := by
        rw [pssIterateX_succ, hS2]
        refine errataQk_minimizer_eq (by norm_num) (by norm_num) fun x hx ↦ ?_
        simp only [PiLp.single_apply, ↓reduceIte]; rw [max_eq_right (by norm_num)]
        have := le_max_right (0 : ℝ) (2 * x 0); have := hx.2; nlinarith [sq_nonneg (1 - x 0)]
      have hy2 : pssIterateY errataQkExampleProblem 0 (19 / 20) 1
          (fun m ↦ errataQkSamples m (false, true)) 2 = EuclideanSpace.single 0 (-17 / 40 : ℝ) := by
        rw [pssIterateY_succ, hy1, hx2]; ext i; fin_cases i; simp; norm_num
      refine ⟨hx2, hy2, ?_⟩
      rw [hx2, ppmSubgrad_def]; ext i; fin_cases i; simp
  · have hS2 : pssGradSeq errataQkExampleProblem 0 (19 / 20) 1
        (fun m ↦ errataQkSamples m (true, b₁)) 2 =
        EuclideanSpace.single 0 (if b₁ then (-2 : ℝ) else (-9 / 5 : ℝ)) := by
      rw [pssGradSeq_succ, hS1, hx1]; ext i; fin_cases i
      by_cases hb₁ : b₁ <;>
        simp [errataQkExampleProblem, errataQkGradOracle, errataQkSamples, hb₁] <;> norm_num
    have hx2 : pssIterateX errataQkExampleProblem 0 (19 / 20) 1
        (fun m ↦ errataQkSamples m (true, b₁)) 2 = EuclideanSpace.single 0 (0 : ℝ) := by
      rw [pssIterateX_succ, hS2]
      refine errataQk_minimizer_eq (by norm_num) (by norm_num) fun x _ ↦ ?_
      simp only [PiLp.single_apply, ↓reduceIte, mul_zero, max_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have hS2_bounds : -2 ≤ (if b₁ then (-2 : ℝ) else (-9 / 5 : ℝ)) ∧
          (if b₁ then (-2 : ℝ) else (-9 / 5 : ℝ)) ≤ 0 := by split_ifs <;> norm_num
      by_cases hx0 : 0 ≤ x 0
      · have := le_max_right (0 : ℝ) (2 * x 0); nlinarith [sq_nonneg (x 0)]
      · push Not at hx0; have := le_max_left (0 : ℝ) (2 * x 0); nlinarith [sq_nonneg (x 0)]
    have hy2 : pssIterateY errataQkExampleProblem 0 (19 / 20) 1
        (fun m ↦ errataQkSamples m (true, b₁)) 2 = EuclideanSpace.single 0 (0 : ℝ) := by
      rw [pssIterateY_succ, hy1, hx2]; simp [← add_smul]
    refine ⟨hx2, hy2, ?_⟩
    rw [hx2, ppmSubgrad_def]; ext i; fin_cases i; simp

private lemma errataQk_vBar_eq :
    (∫ ω, ppmSubgrad 1 0 (pssIterateX errataQkExampleProblem 0 (19 / 20) 1
      (fun m ↦ errataQkSamples m ω) 2) ∂(Measure.prod qkTwoPointProb qkTwoPointProb)) =
      EuclideanSpace.single 0 (-1 / 8 : ℝ) := by
  rw [integral_qkProdProb]
  obtain ⟨_, _, hv_tt⟩ := errataQk_iterates_eval true true
  obtain ⟨_, _, hv_tf⟩ := errataQk_iterates_eval true false
  obtain ⟨_, _, hv_ft⟩ := errataQk_iterates_eval false true
  obtain ⟨_, _, hv_ff⟩ := errataQk_iterates_eval false false
  rw [hv_tt, hv_tf, hv_ft, hv_ff]; ext i; fin_cases i
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, PiLp.single_apply]; norm_num

/-- Exact evaluation of the subgradient-iterate covariance on `errataQkExampleProblem` for
`I = 1`, `\lambda = 1`, `\alpha = 19/20`, and `\bar{z}_0 = 0`:
`ppmGradIterateCov ... = 19 / 1280 > 0`. -/
theorem errataQk_gradIterateCov_eq :
    ppmGradIterateCov errataQkExampleProblem 0 (19 / 20) 1 1 errataQkSamples
      (Measure.prod qkTwoPointProb qkTwoPointProb) = 19 / 1280 := by
  rw [ppmGradIterateCov_def]
  change ∫ ω, ⟪ppmSubgrad 1 0 (pssIterateX errataQkExampleProblem 0 (19 / 20) 1
      (fun m ↦ errataQkSamples m ω) 2) -
      ∫ ω', ppmSubgrad 1 0 (pssIterateX errataQkExampleProblem 0 (19 / 20) 1
        (fun m ↦ errataQkSamples m ω') 2) ∂(Measure.prod qkTwoPointProb qkTwoPointProb),
      pssIterateY errataQkExampleProblem 0 (19 / 20) 1
        (fun m ↦ errataQkSamples m ω) 2⟫_ℝ
      ∂(Measure.prod qkTwoPointProb qkTwoPointProb) = 19 / 1280
  rw [errataQk_vBar_eq, integral_qkProdProb_real]
  obtain ⟨_, hw_tt, hv_tt⟩ := errataQk_iterates_eval true true
  obtain ⟨_, hw_tf, hv_tf⟩ := errataQk_iterates_eval true false
  obtain ⟨_, hw_ft, hv_ft⟩ := errataQk_iterates_eval false true
  obtain ⟨_, hw_ff, hv_ff⟩ := errataQk_iterates_eval false false
  rw [hv_tt, hw_tt, hv_tf, hw_tf, hv_ft, hw_ft, hv_ff, hw_ff]
  simp only [PiLp.inner_apply, PiLp.sub_apply, PiLp.single_apply, RCLike.inner_apply, conj_trivial]
  norm_num

/-- At `I = 1`, `\lambda = 1`, `\alpha = 19/20`, and `\bar{z}_0 = 0`, the point
`\bar{y} = -\frac{1}{8} e_1 \in \mathrm{dom}\, h` equals `\mathbb{E}[v_2]` and is the unique
global minimizer of `y \mapsto \phi(y) - \langle \mathbb{E}[v_2], y \rangle` over
`\mathrm{dom}\, h`. -/
theorem errataQk_yBar_isUniqueMin :
    let ℙ := Measure.prod qkTwoPointProb qkTwoPointProb
    let vBar := ∫ ω, ppmSubgrad 1 0 (pssIterateX errataQkExampleProblem 0 (19 / 20) 1
      (fun m ↦ errataQkSamples m ω) 2) ∂ℙ
    let yBar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1 / 8 : ℝ)
    yBar ∈ errataQkExampleProblem.domH ∧
      vBar = yBar ∧
      (∀ y ∈ errataQkExampleProblem.domH,
        errataQkExampleProblem.compositeObj yBar - ⟪vBar, yBar⟫_ℝ +
          (errataQkExampleProblem.μ / 2) * ‖y - yBar‖ ^ 2 ≤
          errataQkExampleProblem.compositeObj y - ⟪vBar, y⟫_ℝ) ∧
      (∀ y ∈ errataQkExampleProblem.domH,
        IsMinOn (fun z ↦ errataQkExampleProblem.compositeObj z - ⟪vBar, z⟫_ℝ)
          errataQkExampleProblem.domH y → y = yBar) := by
  intro ℙ vBar yBar
  have hvBar : vBar = yBar := errataQk_vBar_eq
  have hyBar_mem : yBar ∈ errataQkExampleProblem.domH := by
    simp only [errataQkExampleProblem, Set.mem_ofPred_eq, Set.mem_Icc, yBar, PiLp.single_apply,
      ↓reduceIte]
    constructor <;> norm_num
  have hquad : ∀ y ∈ errataQkExampleProblem.domH,
      errataQkExampleProblem.compositeObj yBar - ⟪vBar, yBar⟫_ℝ +
        (errataQkExampleProblem.μ / 2) * ‖y - yBar‖ ^ 2 ≤
        errataQkExampleProblem.compositeObj y - ⟪vBar, y⟫_ℝ := by
    intro y _
    rw [hvBar]
    simp only [CompositeObjective.compositeObj_apply, errataQkExampleProblem, yBar,
      PiLp.inner_apply, PiLp.single_apply, ↓reduceIte, RCLike.inner_apply, conj_trivial,
      EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Finset.sum_singleton, Real.sq_sqrt (sq_nonneg _)]
    have hmax_yBar : max (0 : ℝ) (2 * (-1 / 8 : ℝ)) = 0 := max_eq_left (by norm_num)
    have hmax_y : 0 ≤ max (0 : ℝ) (2 * y 0) := le_max_left _ _
    rw [hmax_yBar]; linarith
  refine ⟨hyBar_mem, hvBar, hquad, fun y hy hmin ↦ ?_⟩
  have hq := hquad y hy
  have hle : errataQkExampleProblem.compositeObj y - ⟪vBar, y⟫_ℝ ≤
      errataQkExampleProblem.compositeObj yBar - ⟪vBar, yBar⟫_ℝ :=
    isMinOn_iff.mp hmin yBar hyBar_mem
  have hmu : errataQkExampleProblem.μ = 1 := rfl
  rw [hmu] at hq
  have hnorm_sq : ‖y - yBar‖ ^ 2 ≤ 0 := by linarith
  have hnorm_zero : ‖y - yBar‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

private lemma errataQk_compositeObj_single (c : ℝ) :
    errataQkExampleProblem.compositeObj (EuclideanSpace.single 0 c) =
      (1 / 2 : ℝ) * c ^ 2 + max 0 (2 * c) := by
  simp [CompositeObjective.compositeObj_apply, errataQkExampleProblem, PiLp.norm_single, sq_abs]

/-- Compiling counterexample to the literal expectation step in Lemma 4.4(a) (`\label{lem:qk}`,
`arXiv:2402.08992v3`, `paper_ver3.tex` line 614): on `errataQkExampleProblem` (which satisfies
`(A1)`–`(A5)`) with `I = 1`, `\lambda = 1`, `\alpha = 19/20`, `\bar{z}_0 = 0`, and two independent
draws `(\xi_0, \xi_1)` from `qkTwoPointProb` on `Bool \times Bool`:
1. All Lemma 4.4 hypotheses hold (`0 ∈ domH`, `0 < 19/20 < 1`, `pssStepsizeCond`,
   `IsProbabilityMeasure ℙ`, measurability of `errataQkSamples`, `IndepFun` and `qkTwoPointProb`
   marginals of `(\xi_0, \xi_1)`, and `hint_F1` integrability),
2. `0 < ppmGradIterateCov ...` (specifically `= 19 / 1280`),
3. Deterministic `\eqref{ineq:u}` holds for all `x \in \mathrm{dom}\, h` at
   `\bar{y} = -\frac{1}{8} e_1`,
4. The true expectation of `\eqref{ineq:u}` at `x = w_2` holds with
   `\langle \mathbb{E}[v_2], \mathbb{E}[w_2] - \bar{y} \rangle`, and
5. The literal inequality written at line 614 of `paper_ver3.tex`
   (`\mathbb{E}[\phi(w_2)] \ge \phi(\bar{y}) + \mathbb{E}[\langle v_2, w_2 - \bar{y} \rangle] +
   \frac{\mu}{2}\mathbb{E}[\|w_2 - \bar{y}\|^2]`) fails strictly by `19 / 1280 > 0`. -/
theorem lem_qk_line614_expectation_counterexample :
    let ℙ := Measure.prod qkTwoPointProb qkTwoPointProb
    let vK : Bool × Bool → EuclideanSpace ℝ (Fin 1) :=
      fun ω ↦ ppmSubgrad 1 0 (pssIterateX errataQkExampleProblem 0 (19 / 20) 1
        (fun m ↦ errataQkSamples m ω) 2)
    let wK : Bool × Bool → EuclideanSpace ℝ (Fin 1) :=
      fun ω ↦ pssIterateY errataQkExampleProblem 0 (19 / 20) 1
        (fun m ↦ errataQkSamples m ω) 2
    let vBar := ∫ ω, vK ω ∂ℙ
    let yBar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1 / 8 : ℝ)
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ errataQkExampleProblem.domH ∧
      (0 < (19 / 20 : ℝ) ∧ (19 / 20 : ℝ) < 1) ∧
      pssStepsizeCond 1 1 errataQkExampleProblem.L (19 / 20) ∧
      IsProbabilityMeasure ℙ ∧
      (∀ m, Measurable (errataQkSamples m)) ∧
      IndepFun (fun ω ↦ errataQkSamples 0 ω) (fun ω ↦ errataQkSamples 1 ω) ℙ ∧
      Measure.map (fun ω ↦ errataQkSamples 0 ω) ℙ = qkTwoPointProb ∧
      Measure.map (fun ω ↦ errataQkSamples 1 ω) ℙ = qkTwoPointProb ∧
      Integrable (fun p : EuclideanSpace ℝ (Fin 1) × Bool ↦ errataQkExampleProblem.F p.1 p.2)
        ((ℙ.map (fun ω ↦ pssIterateX errataQkExampleProblem 0 (19 / 20) 1
          (fun m ↦ errataQkSamples m ω) 1)).prod errataQkExampleProblem.P) ∧
      0 < ppmGradIterateCov errataQkExampleProblem 0 (19 / 20) 1 1 errataQkSamples ℙ ∧
      (∀ x ∈ errataQkExampleProblem.domH,
        errataQkExampleProblem.compositeObj yBar + ⟪vBar, x - yBar⟫_ℝ +
          (errataQkExampleProblem.μ / 2) * ‖x - yBar‖ ^ 2 ≤
          errataQkExampleProblem.compositeObj x) ∧
      (errataQkExampleProblem.compositeObj yBar + ⟪vBar, (∫ ω, wK ω ∂ℙ) - yBar⟫_ℝ +
        (errataQkExampleProblem.μ / 2) * ∫ ω, ‖wK ω - yBar‖ ^ 2 ∂ℙ ≤
        ∫ ω, errataQkExampleProblem.compositeObj (wK ω) ∂ℙ) ∧
      ¬ (errataQkExampleProblem.compositeObj yBar + (∫ ω, ⟪vK ω, wK ω - yBar⟫_ℝ ∂ℙ) +
        (errataQkExampleProblem.μ / 2) * ∫ ω, ‖wK ω - yBar‖ ^ 2 ∂ℙ ≤
        ∫ ω, errataQkExampleProblem.compositeObj (wK ω) ∂ℙ) := by
  intro ℙ vK wK vBar yBar
  have hz0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ errataQkExampleProblem.domH := by
    simp only [errataQkExampleProblem, Set.mem_ofPred_eq, Set.mem_Icc, PiLp.zero_apply]
    constructor <;> norm_num
  have hα : 0 < (19 / 20 : ℝ) ∧ (19 / 20 : ℝ) < 1 := ⟨by norm_num, by norm_num⟩
  have htau : pssStepsizeCond 1 1 errataQkExampleProblem.L (19 / 20) := by
    rw [pssStepsizeCond_iff]
    simp only [errataQkExampleProblem]
    norm_num
  have hprobP : IsProbabilityMeasure ℙ := inferInstance
  have hmeas : ∀ m, Measurable (errataQkSamples m) := by
    intro m
    cases m with
    | zero => exact measurable_fst
    | succ _ => exact measurable_snd
  have hindep : IndepFun (fun ω ↦ errataQkSamples 0 ω) (fun ω ↦ errataQkSamples 1 ω) ℙ := by
    change IndepFun (fun ω : Bool × Bool ↦ id ω.1) (fun ω : Bool × Bool ↦ id ω.2)
      (Measure.prod qkTwoPointProb qkTwoPointProb)
    exact indepFun_prod measurable_id measurable_id
  have hmap0 : Measure.map (fun ω ↦ errataQkSamples 0 ω) ℙ = qkTwoPointProb := by
    change Measure.map Prod.fst (Measure.prod qkTwoPointProb qkTwoPointProb) = qkTwoPointProb
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hmap1 : Measure.map (fun ω ↦ errataQkSamples 1 ω) ℙ = qkTwoPointProb := by
    change Measure.map Prod.snd (Measure.prod qkTwoPointProb qkTwoPointProb) = qkTwoPointProb
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hint_F1 :
      Integrable (fun p : EuclideanSpace ℝ (Fin 1) × Bool ↦ errataQkExampleProblem.F p.1 p.2)
        ((ℙ.map (fun ω ↦ pssIterateX errataQkExampleProblem 0 (19 / 20) 1
          (fun m ↦ errataQkSamples m ω) 1)).prod errataQkExampleProblem.P) := by
    set X₁ : Bool × Bool → EuclideanSpace ℝ (Fin 1) :=
      fun ω ↦ pssIterateX errataQkExampleProblem 0 (19 / 20) 1 (fun m ↦ errataQkSamples m ω) 1
    have hX₁_meas : Measurable X₁ :=
      measurable_pssIterateX errataQkExampleProblem 0 (19 / 20) zero_lt_one hmeas 1
    have hX₁_mem : ∀ ω, X₁ ω ∈ errataQkExampleProblem.domH :=
      fun ω ↦ (pssIterate_mem errataQkExampleProblem hz0 (by norm_num) (by norm_num)
        zero_lt_one _ 1).1
    have hae_X₁ : ∀ᵐ x ∂(ℙ.map X₁), x ∈ errataQkExampleProblem.domH :=
      (ae_map_iff hX₁_meas.aemeasurable errataQkExampleProblem.domH_closed.measurableSet).mpr
        (ae_of_all _ hX₁_mem)
    have hae_prod : ∀ᵐ p ∂((ℙ.map X₁).prod errataQkExampleProblem.P),
        p.1 ∈ errataQkExampleProblem.domH :=
      (measurePreserving_fst (μ := ℙ.map X₁)
        (ν := errataQkExampleProblem.P)).quasiMeasurePreserving.ae hae_X₁
    refine Integrable.of_bound errataQkExampleProblem.oracleF_meas.aestronglyMeasurable
      (2 : ℝ) (hae_prod.mono fun p hp ↦ ?_)
    have hnorm : ‖p.1‖ ≤ 2 := by
      have hd := errataQkExampleProblem.domH_diam p.1 hp 0 hz0
      rw [sub_zero] at hd
      exact hd
    have hsq : ‖p.1‖ ^ 2 ≤ 2 ^ 2 := sq_le_sq' (by linarith [norm_nonneg p.1]) hnorm
    have hF_nn : 0 ≤ errataQkExampleProblem.F p.1 p.2 := by
      simp only [errataQkExampleProblem]; positivity
    rw [Real.norm_of_nonneg hF_nn]
    simp only [errataQkExampleProblem]
    linarith
  have hcov : ppmGradIterateCov errataQkExampleProblem 0 (19 / 20) 1 1 errataQkSamples ℙ =
      19 / 1280 := errataQk_gradIterateCov_eq
  obtain ⟨_, hvBar, hquad, _⟩ := errataQk_yBar_isUniqueMin
  change vBar = yBar at hvBar
  have hdet_u : ∀ x ∈ errataQkExampleProblem.domH,
      errataQkExampleProblem.compositeObj yBar + ⟪vBar, x - yBar⟫_ℝ +
        (errataQkExampleProblem.μ / 2) * ‖x - yBar‖ ^ 2 ≤
        errataQkExampleProblem.compositeObj x := by
    intro x hx
    have h1 := hquad x hx
    change errataQkExampleProblem.compositeObj yBar - ⟪vBar, yBar⟫_ℝ +
      (errataQkExampleProblem.μ / 2) * ‖x - yBar‖ ^ 2 ≤
      errataQkExampleProblem.compositeObj x - ⟪vBar, x⟫_ℝ at h1
    rw [inner_sub_right]; linarith
  obtain ⟨_, hw_tt, hv_tt⟩ := errataQk_iterates_eval true true
  obtain ⟨_, hw_tf, hv_tf⟩ := errataQk_iterates_eval true false
  obtain ⟨_, hw_ft, hv_ft⟩ := errataQk_iterates_eval false true
  obtain ⟨_, hw_ff, hv_ff⟩ := errataQk_iterates_eval false false
  have hφ_yBar : errataQkExampleProblem.compositeObj yBar = 1 / 128 := by
    rw [errataQk_compositeObj_single, max_eq_left (by norm_num)]; norm_num
  have hEw : ∫ ω, wK ω ∂ℙ = EuclideanSpace.single 0 (-37 / 160 : ℝ) := by
    change ∫ ω, pssIterateY errataQkExampleProblem 0 (19 / 20) 1
      (fun m ↦ errataQkSamples m ω) 2 ∂(Measure.prod qkTwoPointProb qkTwoPointProb) = _
    rw [integral_qkProdProb, hw_tt, hw_tf, hw_ft, hw_ff]; ext i; fin_cases i
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, PiLp.single_apply]; norm_num
  have hE_norm : ∫ ω, ‖wK ω - yBar‖ ^ 2 ∂ℙ = 419 / 6400 := by
    change ∫ ω, ‖pssIterateY errataQkExampleProblem 0 (19 / 20) 1
      (fun m ↦ errataQkSamples m ω) 2 - yBar‖ ^ 2
      ∂(Measure.prod qkTwoPointProb qkTwoPointProb) = _
    rw [integral_qkProdProb_real, hw_tt, hw_tf, hw_ft, hw_ff]
    simp only [yBar, EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      PiLp.sub_apply, PiLp.single_apply, ↓reduceIte, Real.norm_eq_abs, sq_abs,
      Finset.sum_singleton, Real.sq_sqrt (sq_nonneg _)]
    norm_num
  have hE_phi : ∫ ω, errataQkExampleProblem.compositeObj (wK ω) ∂ℙ = 689 / 12800 := by
    change ∫ ω, errataQkExampleProblem.compositeObj
      (pssIterateY errataQkExampleProblem 0 (19 / 20) 1 (fun m ↦ errataQkSamples m ω) 2)
      ∂(Measure.prod qkTwoPointProb qkTwoPointProb) = _
    rw [integral_qkProdProb_real, hw_tt, hw_tf, hw_ft, hw_ff]
    simp only [errataQk_compositeObj_single]
    rw [max_eq_left (by norm_num), max_eq_left (by norm_num), max_eq_left (by norm_num)]
    norm_num
  have hE_ip : ∫ ω, ⟪vK ω, wK ω - yBar⟫_ℝ ∂ℙ = 9 / 320 := by
    change ∫ ω, ⟪ppmSubgrad 1 0 (pssIterateX errataQkExampleProblem 0 (19 / 20) 1
        (fun m ↦ errataQkSamples m ω) 2),
      pssIterateY errataQkExampleProblem 0 (19 / 20) 1
        (fun m ↦ errataQkSamples m ω) 2 - yBar⟫_ℝ
        ∂(Measure.prod qkTwoPointProb qkTwoPointProb) = _
    rw [integral_qkProdProb_real, hv_tt, hw_tt, hv_tf, hw_tf, hv_ft, hw_ft, hv_ff, hw_ff]
    simp only [yBar, PiLp.inner_apply, PiLp.sub_apply, PiLp.single_apply,
      RCLike.inner_apply, conj_trivial]
    norm_num
  have hvBar_ip : ⟪vBar, (∫ ω, wK ω ∂ℙ) - yBar⟫_ℝ = 17 / 1280 := by
    rw [hvBar, hEw]
    simp only [yBar, PiLp.inner_apply, PiLp.sub_apply, PiLp.single_apply,
      RCLike.inner_apply, conj_trivial]
    norm_num
  have hmu : errataQkExampleProblem.μ = 1 := rfl
  refine ⟨hz0, hα, htau, hprobP, hmeas, hindep, hmap0, hmap1, hint_F1, by linarith, hdet_u,
    ?_, ?_⟩
  · rw [hφ_yBar, hvBar_ip, hmu, hE_norm, hE_phi]; norm_num
  · rw [hφ_yBar, hE_ip, hmu, hE_norm, hE_phi]; norm_num

end

end Papers.arxiv_2402_08992
