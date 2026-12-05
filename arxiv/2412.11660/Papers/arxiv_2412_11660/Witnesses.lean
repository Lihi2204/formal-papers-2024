module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipanwita Thakur, Antonella Guzzo,
   Giancarlo Fortino, Sajal K. Das, "Non-Convex Optimization in Federated Learning via Variance
   Reduction and Adaptive Learning", arXiv:2412.11660, https://arxiv.org/abs/2412.11660.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11660.Convergence
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity Witnesses and Formalization-Notes Counterexamples

Provides:
1. A concrete non-degenerate, non-convex, heterogeneous, stochastic two-client `FedProblem` on
   `EuclideanSpace ℝ (Fin 2)` witnessing joint satisfiability of all assumptions and instantiating
   `theorem_convergence_master_bound` and `theorem2_convergence_and_complexity`.
2. Three compiling counterexample theorems documenting the exact mathematical discrepancies noted
   in `Papers/arxiv_2412_11660/README.md` (`## Formalization Notes`):
   * `counterexample_literal_paramW_beta_gt_one`: the literal `w` formula (`main.tex:1280, 1338`)
     produces `c η_1^2 > 1` at `L = σ = b = N = E = t = 1`.
   * `counterexample_omitted_log_factor`: omitting the `log(T + 1)` factor from Theorem 2 (ii)–(iii)
     (`main.tex:1344-1345, 1354-1361`) violates `log(T + 1) / (N^{2v/3} T^{1 - v/3}) ≤ ε` for
     small `ε > 0`.
   * `counterexample_smoothness_without_sample_smoothness`: literal Assumption 1 (`IsLSmooth` of
     the population objective `F_i`) together with Assumptions 2–5 does not imply mean-squared
     sample smoothness `IsMeanSquaredSmooth`.
-/

public section

open MeasureTheory Finset Real
open scoped RealInnerProductSpace

namespace Papers.arxiv_2412_11660

/-! ### Uniform probability measure on `Bool` -/

/-- Uniform probability measure on `Bool` assigning mass `1 / 2` to `true` and `false`. -/
noncomputable def uniformBoolMeasure : Measure Bool :=
  ((2 : ENNReal)⁻¹) • Measure.dirac true + ((2 : ENNReal)⁻¹) • Measure.dirac false

/-- `uniformBoolMeasure` is a probability measure. -/
theorem isProbabilityMeasure_uniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure := by
  refine ⟨?_⟩
  unfold uniformBoolMeasure
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  exact ENNReal.inv_two_add_inv_two

/-- Exact expectation formula under `uniformBoolMeasure`. -/
theorem integral_uniformBoolMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂uniformBoolMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  have : IsFiniteMeasure (((2 : ENNReal)⁻¹) • Measure.dirac true) := ⟨by simp⟩
  have : IsFiniteMeasure (((2 : ENNReal)⁻¹) • Measure.dirac false) := ⟨by simp⟩
  have h1 : Integrable f (((2 : ENNReal)⁻¹) • Measure.dirac true) :=
    Integrable.of_finite
  have h2 : Integrable f (((2 : ENNReal)⁻¹) • Measure.dirac false) :=
    Integrable.of_finite
  unfold uniformBoolMeasure
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

/-! ### Non-degenerate non-convex multi-client witness -/

section NonVacuityWitness

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def mkE2 (a b : ℝ) : E2 :=
  WithLp.toLp 2 ![a, b]

private lemma mkE2_apply_zero (a b : ℝ) : mkE2 a b 0 = a := rfl
private lemma mkE2_apply_one (a b : ℝ) : mkE2 a b 1 = b := rfl

private noncomputable def witnessObj (i : Fin 2) (x : E2) : ℝ :=
  if i.val = 0 then (1 - Real.cos (x 0)) + (1 / 2 : ℝ) * (1 - Real.cos (x 1))
  else 1 + (1 / 2 : ℝ) * (1 - Real.cos (x 0)) + (1 - Real.cos (x 1))

private noncomputable def witnessGrad (i : Fin 2) (x : E2) : E2 :=
  if i.val = 0 then mkE2 (Real.sin (x 0)) ((1 / 2 : ℝ) * Real.sin (x 1))
  else mkE2 ((1 / 2 : ℝ) * Real.sin (x 0)) (Real.sin (x 1))

private def boolSign (ξ : Bool) : ℝ := if ξ then 1 else -1

private noncomputable def witnessStochGrad (i : Fin 2) (x : E2) (ξ : Bool) : E2 :=
  witnessGrad i x + boolSign ξ • mkE2 ((1 / 2 : ℝ) * Real.cos (x 0)) 0

private lemma hasGradientAt_cosPair (a c₀ c₁ : ℝ) (x : E2) :
    HasGradientAt (fun y : E2 ↦ a + c₀ * (1 - Real.cos (y 0)) + c₁ * (1 - Real.cos (y 1)))
      (mkE2 (c₀ * Real.sin (x 0)) (c₁ * Real.sin (x 1))) x := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have h0 : HasFDerivAt (fun y : E2 ↦ y 0) p0 x := p0.hasFDerivAt
  have h1 : HasFDerivAt (fun y : E2 ↦ y 1) p1 x := p1.hasFDerivAt
  have hc0 : HasDerivAt (fun t : ℝ ↦ c₀ * (1 - Real.cos t)) (c₀ * Real.sin (x 0)) (x 0) := by
    simpa using ((Real.hasDerivAt_cos (x 0)).const_sub 1).const_mul c₀
  have hc1 : HasDerivAt (fun t : ℝ ↦ c₁ * (1 - Real.cos t)) (c₁ * Real.sin (x 1)) (x 1) := by
    simpa using ((Real.hasDerivAt_cos (x 1)).const_sub 1).const_mul c₁
  have hf : HasFDerivAt
      (fun y : E2 ↦ a + c₀ * (1 - Real.cos (y 0)) + c₁ * (1 - Real.cos (y 1)))
      (0 + (c₀ * Real.sin (x 0)) • p0 + (c₁ * Real.sin (x 1)) • p1) x :=
    ((hasFDerivAt_const a x).fun_add
      (by simpa only [Function.comp_def] using hc0.comp_hasFDerivAt x h0)).fun_add
      (by simpa only [Function.comp_def] using hc1.comp_hasFDerivAt x h1)
  have hL : InnerProductSpace.toDual ℝ E2 (mkE2 (c₀ * Real.sin (x 0)) (c₁ * Real.sin (x 1))) =
      0 + (c₀ * Real.sin (x 0)) • p0 + (c₁ * Real.sin (x 1)) • p1 := by
    ext v
    simp only [p0, p1, add_apply, smul_apply, zero_add,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial, mkE2_apply_zero, mkE2_apply_one, smul_eq_mul]
    change v 0 * (c₀ * Real.sin (x 0)) + v 1 * (c₁ * Real.sin (x 1)) =
      c₀ * Real.sin (x 0) * v 0 + c₁ * Real.sin (x 1) * v 1
    ring
  rw [HasGradientAt, HasGradientAtFilter, hL]
  exact hf

private lemma witness_smooth : ∀ i : Fin 2, IsLSmooth 2 (witnessObj i) (witnessGrad i) := by
  intro i
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · fin_cases i
    · convert hasGradientAt_cosPair 0 1 (1 / 2) x using 1
      · ext y; simp [witnessObj]
      · simp [witnessGrad]
    · convert hasGradientAt_cosPair 1 (1 / 2) 1 x using 1
      · ext y; simp [witnessObj]
      · simp [witnessGrad]
  · have hsin0 : |Real.sin (x 0) - Real.sin (y 0)| ≤ |x 0 - y 0| := Real.abs_sin_sub_sin_le _ _
    have hsin1 : |Real.sin (x 1) - Real.sin (y 1)| ≤ |x 1 - y 1| := Real.abs_sin_sub_sin_le _ _
    have hsq0 : (Real.sin (x 0) - Real.sin (y 0)) ^ 2 ≤ (x 0 - y 0) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hsin0 2
      simpa only [sq_abs] using this
    have hsq1 : (Real.sin (x 1) - Real.sin (y 1)) ^ 2 ≤ (x 1 - y 1) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hsin1 2
      simpa only [sq_abs] using this
    have hxy_sq : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hle_sq : ‖witnessGrad i x - witnessGrad i y‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, hxy_sq]
      fin_cases i
      · simp only [witnessGrad, ↓reduceIte, PiLp.sub_apply, mkE2_apply_zero, mkE2_apply_one,
          Real.norm_eq_abs, sq_abs]
        nlinarith [hsq0, hsq1, sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
      · simp only [witnessGrad, Nat.one_ne_zero, ↓reduceIte, PiLp.sub_apply, mkE2_apply_zero,
          mkE2_apply_one, Real.norm_eq_abs, sq_abs]
        nlinarith [hsq0, hsq1, sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    have hnonneg : 0 ≤ 2 * ‖x - y‖ := by positivity
    nlinarith [sq_nonneg (‖witnessGrad i x - witnessGrad i y‖ - 2 * ‖x - y‖),
      norm_nonneg (witnessGrad i x - witnessGrad i y)]

private lemma witness_msSmooth :
    ∀ i : Fin 2, IsMeanSquaredSmooth 2 uniformBoolMeasure (witnessStochGrad i) := by
  intro i
  have _ := isProbabilityMeasure_uniformBoolMeasure
  refine ⟨by norm_num, fun x y ↦ ?_⟩
  rw [integral_uniformBoolMeasure]
  have hpw : ∀ ξ : Bool, ‖witnessStochGrad i x ξ - witnessStochGrad i y ξ‖ ^ 2 ≤
      (2 : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
    intro ξ
    have hsin0 : (Real.sin (x 0) - Real.sin (y 0)) ^ 2 ≤ (x 0 - y 0) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (Real.abs_sin_sub_sin_le (x 0) (y 0)) 2
    have hsin1 : (Real.sin (x 1) - Real.sin (y 1)) ^ 2 ≤ (x 1 - y 1) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (Real.abs_sin_sub_sin_le (x 1) (y 1)) 2
    have hcos0 : (Real.cos (x 0) - Real.cos (y 0)) ^ 2 ≤ (x 0 - y 0) ^ 2 := by
      have hlip : |Real.cos (x 0) - Real.cos (y 0)| ≤ |x 0 - y 0| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (x 0) (y 0)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hlip 2
    have hxy_sq : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hsg : boolSign ξ ^ 2 = 1 := by cases ξ <;> simp [boolSign]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hxy_sq]
    fin_cases i
    · simp only [witnessStochGrad, witnessGrad, ↓reduceIte, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, mkE2_apply_zero, mkE2_apply_one, smul_eq_mul, mul_zero, add_zero,
        Real.norm_eq_abs, sq_abs]
      have htri : (Real.sin (x 0) + boolSign ξ * ((1 / 2 : ℝ) * Real.cos (x 0)) -
          (Real.sin (y 0) + boolSign ξ * ((1 / 2 : ℝ) * Real.cos (y 0)))) ^ 2 ≤
          2 * (Real.sin (x 0) - Real.sin (y 0)) ^ 2 +
            2 * ((1 / 2 : ℝ) * (Real.cos (x 0) - Real.cos (y 0))) ^ 2 := by
        have heq : Real.sin (x 0) + boolSign ξ * ((1 / 2 : ℝ) * Real.cos (x 0)) -
            (Real.sin (y 0) + boolSign ξ * ((1 / 2 : ℝ) * Real.cos (y 0))) =
            (Real.sin (x 0) - Real.sin (y 0)) +
              boolSign ξ * ((1 / 2 : ℝ) * (Real.cos (x 0) - Real.cos (y 0))) := by ring
        rw [heq]
        have h2 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
          nlinarith [sq_nonneg (a - b)]
        have hstep := h2 (Real.sin (x 0) - Real.sin (y 0))
          (boolSign ξ * ((1 / 2 : ℝ) * (Real.cos (x 0) - Real.cos (y 0))))
        rw [mul_pow, hsg, one_mul] at hstep
        exact hstep
      nlinarith [htri, hsin0, hsin1, hcos0, sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    · simp only [witnessStochGrad, witnessGrad, Nat.one_ne_zero, ↓reduceIte, PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, mkE2_apply_zero, mkE2_apply_one, smul_eq_mul, mul_zero,
        add_zero, Real.norm_eq_abs, sq_abs]
      have htri : ((1 / 2 : ℝ) * Real.sin (x 0) + boolSign ξ * ((1 / 2 : ℝ) * Real.cos (x 0)) -
          ((1 / 2 : ℝ) * Real.sin (y 0) + boolSign ξ * ((1 / 2 : ℝ) * Real.cos (y 0)))) ^ 2 ≤
          2 * ((1 / 2 : ℝ) * (Real.sin (x 0) - Real.sin (y 0))) ^ 2 +
            2 * ((1 / 2 : ℝ) * (Real.cos (x 0) - Real.cos (y 0))) ^ 2 := by
        have heq : (1 / 2 : ℝ) * Real.sin (x 0) + boolSign ξ * ((1 / 2 : ℝ) * Real.cos (x 0)) -
            ((1 / 2 : ℝ) * Real.sin (y 0) + boolSign ξ * ((1 / 2 : ℝ) * Real.cos (y 0))) =
            (1 / 2 : ℝ) * (Real.sin (x 0) - Real.sin (y 0)) +
              boolSign ξ * ((1 / 2 : ℝ) * (Real.cos (x 0) - Real.cos (y 0))) := by ring
        rw [heq]
        have h2 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
          nlinarith [sq_nonneg (a - b)]
        have hstep := h2 ((1 / 2 : ℝ) * (Real.sin (x 0) - Real.sin (y 0)))
          (boolSign ξ * ((1 / 2 : ℝ) * (Real.cos (x 0) - Real.cos (y 0))))
        rw [mul_pow (boolSign ξ), hsg, one_mul] at hstep
        exact hstep
      nlinarith [htri, hsin0, hsin1, hcos0, sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  simp only [smul_eq_mul]
  linarith [hpw true, hpw false]

/-- Concrete non-degenerate, non-convex, heterogeneous, stochastic two-client `FedProblem` on
`EuclideanSpace ℝ (Fin 2)` (`N = 2`, `L = 2`, `σ = 1`, `G = 3`, `ζ = 1`, `f* = 0`). -/
noncomputable def witnessFedProblem : FedProblem 2 (EuclideanSpace ℝ (Fin 2)) Bool where
  hN := by decide
  obj := witnessObj
  grad := witnessGrad
  dist := fun _ ↦ uniformBoolMeasure
  isProb := fun _ ↦ isProbabilityMeasure_uniformBoolMeasure
  stochGrad := witnessStochGrad
  meas_stochGrad := fun i ↦ by
    have hcont : Continuous (Function.uncurry (witnessStochGrad i)) := by
      unfold Function.uncurry witnessStochGrad
      have hproj0 : Continuous (fun p : E2 × Bool ↦ p.1 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst
      have hproj1 : Continuous (fun p : E2 × Bool ↦ p.1 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst
      have hmk2 : ∀ {a b : E2 × Bool → ℝ}, Continuous a → Continuous b →
          Continuous (fun p ↦ mkE2 (a p) (b p)) := by
        intro a b ha hb
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
        rw [continuous_pi_iff]
        intro j; fin_cases j
        · exact ha
        · exact hb
      have hsin0 : Continuous (fun p : E2 × Bool ↦ Real.sin (p.1 0)) :=
        Real.continuous_sin.comp hproj0
      have hsin1 : Continuous (fun p : E2 × Bool ↦ Real.sin (p.1 1)) :=
        Real.continuous_sin.comp hproj1
      have hcos0 : Continuous (fun p : E2 × Bool ↦ Real.cos (p.1 0)) :=
        Real.continuous_cos.comp hproj0
      have hsign : Continuous (fun p : E2 × Bool ↦ boolSign p.2) :=
        (continuous_of_discreteTopology (f := boolSign)).comp continuous_snd
      have hsin1_half : Continuous (fun p : E2 × Bool ↦ (1 / 2 : ℝ) * Real.sin (p.1 1)) :=
        continuous_const.mul hsin1
      have hsin0_half : Continuous (fun p : E2 × Bool ↦ (1 / 2 : ℝ) * Real.sin (p.1 0)) :=
        continuous_const.mul hsin0
      have hgrad : Continuous (fun p : E2 × Bool ↦ witnessGrad i p.1) := by
        fin_cases i
        · simpa only [witnessGrad, ↓reduceIte] using hmk2 hsin0 hsin1_half
        · simpa only [witnessGrad, Nat.one_ne_zero, ↓reduceIte] using hmk2 hsin0_half hsin1
      have hnoise : Continuous (fun p : E2 × Bool ↦
          boolSign p.2 • mkE2 ((1 / 2 : ℝ) * Real.cos (p.1 0)) 0) :=
        hsign.smul (hmk2 (continuous_const.mul hcos0) continuous_const)
      exact hgrad.add hnoise
    exact hcont.measurable
  L := 2
  hL := by norm_num
  σ := 1
  hσ := by norm_num
  G := 3
  hG := by norm_num
  ζ := 1
  hζ := by norm_num
  fStar := 0
  smooth := witness_smooth
  msSmooth := witness_msSmooth
  boundedVar := fun i x ↦ by
    rw [integral_uniformBoolMeasure]
    have hpw : ∀ ξ : Bool, ‖witnessStochGrad i x ξ - witnessGrad i x‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
      intro ξ
      rw [witnessStochGrad, add_sub_cancel_left, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hsg : boolSign ξ ^ 2 = 1 := by cases ξ <;> simp [boolSign]
      simp only [PiLp.smul_apply, mkE2_apply_zero, mkE2_apply_one, smul_eq_mul, mul_zero,
        norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Real.norm_eq_abs, sq_abs]
      have hcos : Real.cos (x 0) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (x 0)]
      rw [mul_pow, hsg, one_mul]
      nlinarith
    simp only [smul_eq_mul]
    linarith [hpw true, hpw false]
  boundedHet := fun x ↦ by
    have hglob : globalGrad witnessGrad x =
        mkE2 ((3 / 4 : ℝ) * Real.sin (x 0)) ((3 / 4 : ℝ) * Real.sin (x 1)) := by
      ext j
      rw [globalGrad_apply]
      simp only [Fin.sum_univ_two, witnessGrad, Fin.val_zero, Fin.val_one, Nat.one_ne_zero,
        ↓reduceIte, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      fin_cases j <;> simp [mkE2_apply_zero, mkE2_apply_one] <;> ring
    rw [Fin.sum_univ_two, hglob]
    have h0 : ‖witnessGrad 0 x -
        mkE2 ((3 / 4 : ℝ) * Real.sin (x 0)) ((3 / 4 : ℝ) * Real.sin (x 1))‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [witnessGrad, Fin.val_zero, ↓reduceIte, PiLp.sub_apply, mkE2_apply_zero,
        mkE2_apply_one, Real.norm_eq_abs, sq_abs]
      have hs0 : Real.sin (x 0) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (x 0)]
      have hs1 : Real.sin (x 1) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (x 1)]
      nlinarith
    have h1 : ‖witnessGrad 1 x -
        mkE2 ((3 / 4 : ℝ) * Real.sin (x 0)) ((3 / 4 : ℝ) * Real.sin (x 1))‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [witnessGrad, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, PiLp.sub_apply,
        mkE2_apply_zero, mkE2_apply_one, Real.norm_eq_abs, sq_abs]
      have hs0 : Real.sin (x 0) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (x 0)]
      have hs1 : Real.sin (x 1) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (x 1)]
      nlinarith
    norm_num; linarith
  boundedGrad := fun i x ξ ↦ by
    have hsq : ‖witnessStochGrad i x ξ‖ ^ 2 ≤ (3 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hs0 : Real.sin (x 0) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (x 0)]
      have hs1 : Real.sin (x 1) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (x 1)]
      have hc0 : Real.cos (x 0) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (x 0)]
      have hsg : boolSign ξ ^ 2 = 1 := by cases ξ <;> simp [boolSign]
      fin_cases i
      · simp only [witnessStochGrad, witnessGrad, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply,
          mkE2_apply_zero, mkE2_apply_one, smul_eq_mul, mul_zero, add_zero, Real.norm_eq_abs,
          sq_abs]
        have htri : (Real.sin (x 0) + boolSign ξ * ((1 / 2 : ℝ) * Real.cos (x 0))) ^ 2 ≤
            2 * Real.sin (x 0) ^ 2 + 2 * ((1 / 2 : ℝ) * Real.cos (x 0)) ^ 2 := by
          have h2 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
            nlinarith [sq_nonneg (a - b)]
          have h := h2 (Real.sin (x 0)) (boolSign ξ * ((1 / 2 : ℝ) * Real.cos (x 0)))
          rw [mul_pow, hsg, one_mul] at h; exact h
        nlinarith
      · simp only [witnessStochGrad, witnessGrad, Nat.one_ne_zero, ↓reduceIte, PiLp.add_apply,
          PiLp.smul_apply, mkE2_apply_zero, mkE2_apply_one, smul_eq_mul, mul_zero, add_zero,
          Real.norm_eq_abs, sq_abs]
        have htri : ((1 / 2 : ℝ) * Real.sin (x 0) +
            boolSign ξ * ((1 / 2 : ℝ) * Real.cos (x 0))) ^ 2 ≤
            2 * ((1 / 2 : ℝ) * Real.sin (x 0)) ^ 2 + 2 * ((1 / 2 : ℝ) * Real.cos (x 0)) ^ 2 := by
          have h2 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
            nlinarith [sq_nonneg (a - b)]
          have h := h2 ((1 / 2 : ℝ) * Real.sin (x 0)) (boolSign ξ * ((1 / 2 : ℝ) * Real.cos (x 0)))
          rw [mul_pow (boolSign ξ), hsg, one_mul] at h; exact h
        nlinarith
    nlinarith [norm_nonneg (witnessStochGrad i x ξ), sq_nonneg (‖witnessStochGrad i x ξ‖ - 3)]
  unbiased := fun i x ↦ by
    rw [integral_uniformBoolMeasure]
    simp only [witnessStochGrad, boolSign, ↓reduceIte, Bool.false_eq_true, one_smul, neg_smul,
      smul_add, smul_neg]
    module
  lowerBound := fun x ↦ by
    rw [globalObjective_apply]
    rw [Fin.sum_univ_two]
    simp only [witnessObj, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
    have hc0 : Real.cos (x 0) ≤ 1 := Real.cos_le_one _
    have hc1 : Real.cos (x 1) ≤ 1 := Real.cos_le_one _
    norm_num; linarith

/-- **Joint Non-Vacuity Theorem**: `witnessFedProblem` is genuinely non-convex (strictly violating
convexity on `Set.univ`), strictly heterogeneous (`∇ F_0 ≠ ∇ F_1`), strictly noisy (`σ > 0`
witnessed by nonzero stochastic gradient variance at `0`), nonnegative (`IsNonnegObjective`),
and instantiates `theorem_convergence_master_bound` at `T = 4, b = 2, E = 2`. -/
theorem nonvacuity_fedProblem_nonconvex :
    ¬ ConvexOn ℝ Set.univ (globalObjective witnessFedProblem.obj) ∧
    (∃ x, witnessFedProblem.grad 0 x ≠ witnessFedProblem.grad 1 x) ∧
    (0 < ∫ ξ, ‖witnessFedProblem.stochGrad 0 0 ξ - witnessFedProblem.grad 0 0‖ ^ 2
      ∂witnessFedProblem.dist 0) ∧
    IsNonnegObjective (globalObjective witnessFedProblem.obj) ∧
    let η := stepSize witnessFedProblem.L witnessFedProblem.σ 2 2 2
    let β := momentumWeight witnessFedProblem.L witnessFedProblem.σ 2 2 2
    let st := fun s ξ ↦ fedMVR (T := 4) (by decide : 0 < 2) witnessFedProblem.stochGrad η β
      (0 : EuclideanSpace ℝ (Fin 2)) ξ s
    let μ := sampleMeasure (T := 4) (B := 2 * 2) witnessFedProblem.dist
    ((4 : ℝ)⁻¹) * ∑ t ∈ Finset.range 4,
        ∫ ξ, ‖globalGrad witnessFedProblem.grad (avgIter (st t ξ))‖ ^ 2 ∂μ ≤
      (32 * witnessFedProblem.L * (2 : ℝ) / (4 : ℝ) +
          2 * witnessFedProblem.L /
            (((2 : ℝ) * (2 : ℝ)) ^ ((2 : ℝ) / 3) * (4 : ℝ) ^ ((2 : ℝ) / 3))) *
        (globalObjective witnessFedProblem.obj 0 - witnessFedProblem.fStar) +
      (8 * (2 : ℝ) / (4 : ℝ) +
          1 / (2 * (((2 : ℝ) * (2 : ℝ)) ^ ((2 : ℝ) / 3) * (4 : ℝ) ^ ((2 : ℝ) / 3)))) *
        witnessFedProblem.σ ^ 2 +
      (256 ^ 2 * (2 : ℝ) / (4 : ℝ) +
          64 ^ 2 / (((2 : ℝ) * (2 : ℝ)) ^ ((2 : ℝ) / 3) * (4 : ℝ) ^ ((2 : ℝ) / 3))) *
        witnessFedProblem.σ ^ 2 * Real.log ((4 : ℝ) + 1) +
      (256 ^ 2 * (2 : ℝ) / (4 : ℝ) +
          64 ^ 2 / (((2 : ℝ) * (2 : ℝ)) ^ ((2 : ℝ) / 3) * (4 : ℝ) ^ ((2 : ℝ) / 3))) *
        witnessFedProblem.ζ ^ 2 * (((2 : ℝ) - 1) / (2 : ℝ)) * Real.log ((4 : ℝ) + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hconv
    let x := mkE2 (Real.pi / 2) 0
    let y := mkE2 (3 * Real.pi / 2) 0
    have hmid := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hxy : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = mkE2 Real.pi 0 := by
      ext j; fin_cases j
      · simp only [x, y, Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, mkE2_apply_zero,
          smul_eq_mul]; ring
      · simp only [x, y, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, mkE2_apply_one,
          smul_eq_mul]; ring
    rw [hxy] at hmid
    have hfx : globalObjective witnessFedProblem.obj x = 5 / 4 := by
      rw [globalObjective_apply]
      unfold witnessFedProblem
      rw [Fin.sum_univ_two]
      simp only [witnessObj, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, x,
        mkE2_apply_zero, mkE2_apply_one, Real.cos_pi_div_two, Real.cos_zero]
      norm_num
    have hfy : globalObjective witnessFedProblem.obj y = 5 / 4 := by
      rw [globalObjective_apply]
      unfold witnessFedProblem
      rw [Fin.sum_univ_two]
      have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
        have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
        rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
      simp only [witnessObj, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, y,
        mkE2_apply_zero, mkE2_apply_one, hcos3, Real.cos_zero]
      norm_num
    have hfmid : globalObjective witnessFedProblem.obj (mkE2 Real.pi 0) = 2 := by
      rw [globalObjective_apply]
      unfold witnessFedProblem
      rw [Fin.sum_univ_two]
      simp only [witnessObj, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
        mkE2_apply_zero, mkE2_apply_one, Real.cos_pi, Real.cos_zero]
      norm_num
    rw [hfx, hfy, hfmid] at hmid
    norm_num at hmid
  · refine ⟨mkE2 (Real.pi / 2) 0, fun heq ↦ ?_⟩
    have h0 := congrFun (congrArg WithLp.ofLp heq) 0
    simp only [witnessFedProblem, witnessGrad, Fin.val_zero, Fin.val_one, Nat.one_ne_zero,
      ↓reduceIte, mkE2_apply_zero, Real.sin_pi_div_two] at h0
    norm_num at h0
  · change 0 < ∫ ξ, ‖witnessStochGrad 0 0 ξ - witnessGrad 0 0‖ ^ 2 ∂uniformBoolMeasure
    rw [integral_uniformBoolMeasure]
    have hval : ∀ ξ : Bool, ‖witnessStochGrad 0 0 ξ - witnessGrad 0 0‖ ^ 2 = 1 / 4 := fun ξ ↦ by
      rw [witnessStochGrad, add_sub_cancel_left, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hsg : boolSign ξ ^ 2 = 1 := by cases ξ <;> simp [boolSign]
      simp only [PiLp.smul_apply, mkE2_apply_zero, mkE2_apply_one, PiLp.zero_apply,
        Real.cos_zero, mul_one, mul_zero, smul_eq_mul, norm_zero,
        zero_pow (by decide : 2 ≠ 0), add_zero, Real.norm_eq_abs, sq_abs]
      rw [mul_pow, hsg]; norm_num
    simp only [hval, smul_eq_mul]
    norm_num
  · exact witnessFedProblem.lowerBound
  · exact theorem_convergence_master_bound (T := 4) (b := 2) (E := 2)
      (by decide) (by decide) (by decide) witnessFedProblem (0 : EuclideanSpace ℝ (Fin 2))

end NonVacuityWitness

/-! ### Compiling Counterexamples for `## Formalization Notes` -/

section Counterexamples

/-- **Counterexample 1 (`main.tex:1280, 1338`, literal `w` formula)**:
At `L = σ = 1` and `b = N = E = t = 1`, the printed formula
`w = max { (4 L k E)^3 - σ^2 t, 2 σ^2, (c k / (16 L E))^3 }` (`paramWLiteral`) yields a step
size `η_1 = stepSizeLiteral 1 1 1 1 1 1` with `c * η_1^2 > 1` (in fact `> 2`), violating the
required momentum weight condition `β_t ∈ [0, 1]`. -/
theorem counterexample_literal_paramW_beta_gt_one :
    1 < paramC 1 1 1 1 1 * stepSizeLiteral 1 1 1 1 1 1 ^ 2 := by
  have hk : paramK 1 1 1 1 = 1 := by
    rw [paramK_eq]; norm_num
  have hc : paramC 1 1 1 1 1 = 1537 / 24 := by
    rw [paramC_eq (by norm_num) (by norm_num) (by decide) (by decide) (by decide)]; norm_num
  have hw : paramWLiteral 1 1 1 1 1 1 = (1537 / 384 : ℝ) ^ 3 := by
    rw [paramWLiteral_eq]
    simp only [hk, hc, Nat.cast_one]
    have h1 : (4 * 1 * 1 * (1 : ℝ)) ^ 3 - 1 ^ 2 * (1 : ℝ) ≤
        ((1537 / 24 : ℝ) * 1 / (16 * 1 * (1 : ℝ))) ^ 3 := by norm_num
    have h2 : (2 : ℝ) * 1 ^ 2 ≤ ((1537 / 24 : ℝ) * 1 / (16 * 1 * (1 : ℝ))) ^ 3 := by norm_num
    rw [max_eq_right h2, max_eq_right h1]
    norm_num
  have hden_lt : (paramWLiteral 1 1 1 1 1 1 + 1 ^ 2 * (1 : ℝ)) ^ ((1 : ℝ) / 3) < 5 := by
    rw [hw]
    have hlt : (1537 / 384 : ℝ) ^ 3 + 1 ^ 2 * (1 : ℝ) < (5 : ℝ) ^ 3 := by norm_num
    calc
      ((1537 / 384 : ℝ) ^ 3 + 1 ^ 2 * (1 : ℝ)) ^ ((1 : ℝ) / 3)
          < ((5 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) :=
            Real.rpow_lt_rpow (by positivity) hlt (by norm_num)
      _ = 5 := by
            rw [← Real.rpow_natCast (5 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num
  have hden_pos : 0 < (paramWLiteral 1 1 1 1 1 1 + 1 ^ 2 * (1 : ℝ)) ^ ((1 : ℝ) / 3) := by
    rw [hw]; positivity
  have hη_gt : (1 / 5 : ℝ) < stepSizeLiteral 1 1 1 1 1 1 := by
    rw [stepSizeLiteral_eq]
    simp only [hk, Nat.cast_one]
    exact one_div_lt_one_div_of_lt hden_pos hden_lt
  have hη_sq : (1 / 25 : ℝ) < stepSizeLiteral 1 1 1 1 1 1 ^ 2 := by
    nlinarith
  rw [hc]
  nlinarith

/-- **Counterexample 2 (`main.tex:1344-1345, 1354-1361`, omitted logarithmic factor)**:
For any `N > 0`, `v ≤ 1`, and constant `C > 0`, the unlogged iteration budget
`T(ε) = C * N^{-2v/(3-v)} * ε^{-3/(3-v)}` fails to drive
`log(T(ε) + 1) / (N^{2v/3} T(ε)^{1 - v/3})` below `ε` for sufficiently small `ε > 0`.
Consequently the sample and communication complexities necessarily carry logarithmic factors
(`Õ(ε^{-3/2})` and `Õ(ε^{-1})`, matching `main.tex:1296`). -/
theorem counterexample_omitted_log_factor {N v C : ℝ} (hN : 0 < N)
    (hv1 : v ≤ 1) (hC : 0 < C) :
    ∃ ε > 0,
      let T := C * N ^ (-(2 * v / (3 - v))) * ε ^ (-(3 / (3 - v)))
      ε < Real.log (T + 1) / (N ^ (2 * v / 3) * T ^ (1 - v / 3)) := by
  have h3v : (3 - v : ℝ) ≠ 0 := by linarith
  have h3v_pos : (0 : ℝ) < 3 - v := by linarith
  set K := Real.exp (C ^ (1 - v / 3))
  have hKpos : 0 < K := Real.exp_pos _
  set B := (K + 1) / (C * N ^ (-(2 * v / (3 - v))))
  have hBpos : 0 < B := by positivity
  set ε := B ^ (-((3 - v) / 3))
  have hεpos : 0 < ε := by positivity
  refine ⟨ε, hεpos, ?_⟩
  intro T
  have hT_eq : T = K + 1 := by
    dsimp only [T, ε]
    rw [← Real.rpow_mul hBpos.le]
    have hexp : (-((3 - v) / 3)) * (-(3 / (3 - v))) = 1 := by field_simp [h3v]
    rw [hexp, Real.rpow_one]
    dsimp only [B]
    have hCN : C * N ^ (-(2 * v / (3 - v))) ≠ 0 := by positivity
    field_simp [hCN]
  have hNT : N ^ (2 * v / 3) * T ^ (1 - v / 3) = C ^ (1 - v / 3) * ε⁻¹ := by
    have hscale := complexity_scaling_identities hN hεpos (by linarith : v ≠ 3)
    dsimp only at hscale
    have hT_split : T = C * (N ^ (-(2 * v / (3 - v))) * ε ^ (-(3 / (3 - v)))) := by
      dsimp only [T]; ring
    rw [hT_split, Real.mul_rpow hC.le (by positivity)]
    have hbase : N ^ (2 * v / 3) *
        (N ^ (-(2 * v / (3 - v))) * ε ^ (-(3 / (3 - v)))) ^ (1 - v / 3) = ε⁻¹ := by
      have h1 := hscale.1
      rw [one_div] at h1
      have := congrArg Inv.inv h1
      simpa using this
    calc
      N ^ (2 * v / 3) *
          (C ^ (1 - v / 3) * (N ^ (-(2 * v / (3 - v))) * ε ^ (-(3 / (3 - v)))) ^ (1 - v / 3))
          = C ^ (1 - v / 3) * (N ^ (2 * v / 3) *
              (N ^ (-(2 * v / (3 - v))) * ε ^ (-(3 / (3 - v)))) ^ (1 - v / 3)) := by ring
      _ = C ^ (1 - v / 3) * ε⁻¹ := by rw [hbase]
  have hlog_gt : C ^ (1 - v / 3) < Real.log (T + 1) := by
    rw [hT_eq]
    have h1 : Real.exp (C ^ (1 - v / 3)) < K + 1 + 1 := by dsimp only [K]; linarith
    calc
      C ^ (1 - v / 3) = Real.log (Real.exp (C ^ (1 - v / 3))) := (Real.log_exp _).symm
      _ < Real.log (K + 1 + 1) := Real.log_lt_log (Real.exp_pos _) h1
  rw [hNT, lt_div_iff₀ (by positivity)]
  calc
    ε * (C ^ (1 - v / 3) * ε⁻¹) = C ^ (1 - v / 3) := by field_simp [hεpos.ne']
    _ < Real.log (T + 1) := hlog_gt

/-- **Counterexample 3 (`main.tex:314-316`, population vs. sample smoothness)**:
The zero objective `F_0 ≡ 0` with discontinuous zero-mean stochastic oracle
`g_0(x, ξ) = (if x = 0 then 1 else -1) * (if ξ then 1 else -1)` under `uniformBoolMeasure`
satisfies Assumptions 1–5 literally (`L = 1`, `σ = 1`, `ζ = 0`, `G = 1`, unbiased, nonnegative),
yet fails `IsMeanSquaredSmooth L` for every `L : ℝ`. -/
theorem counterexample_smoothness_without_sample_smoothness :
    let F : ℝ → ℝ := fun _ ↦ 0
    let gradF : ℝ → ℝ := fun _ ↦ 0
    let g : ℝ → Bool → ℝ := fun x ξ ↦ (if x = 0 then (1 : ℝ) else -1) * (if ξ then 1 else -1)
    IsLSmooth 1 F gradF ∧
    HasBoundedLocalVariance 1 uniformBoolMeasure gradF g ∧
    HasBoundedHeterogeneity 0 (fun _ : Fin 1 ↦ gradF) ∧
    HasBoundedStochasticGrad 1 g ∧
    HasUnbiasedStochasticGrad uniformBoolMeasure gradF g ∧
    IsNonnegObjective F ∧
    ¬ ∃ L : ℝ, IsMeanSquaredSmooth L uniformBoolMeasure g := by
  intro F gradF g
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, fun x ↦ hasGradientAt_const x (0 : ℝ), fun x y ↦ by simp [gradF]⟩
  · intro x
    rw [integral_uniformBoolMeasure]
    have hsq : ∀ ξ : Bool, ‖g x ξ - gradF x‖ ^ 2 = 1 := fun ξ ↦ by
      dsimp only [g, gradF]
      by_cases hx : x = 0 <;> cases ξ <;> simp [hx]
    simp only [hsq, smul_eq_mul]
    norm_num
  · intro x
    simp [globalGrad_apply, gradF]
  · intro x ξ
    dsimp only [g]
    by_cases hx : x = 0 <;> cases ξ <;> simp [hx]
  · intro x
    rw [integral_uniformBoolMeasure]
    dsimp only [g, gradF]
    by_cases hx : x = 0 <;> simp [hx]
  · intro x; exact le_rfl
  · rintro ⟨L, hL0, hms⟩
    let x : ℝ := 1 / (L + 1)
    have hx_pos : 0 < x := by positivity
    have hbound := hms x 0
    rw [integral_uniformBoolMeasure] at hbound
    have hdiff : ∀ ξ : Bool, ‖g x ξ - g 0 ξ‖ ^ 2 = 4 := fun ξ ↦ by
      dsimp only [g]
      cases ξ <;> simp [hx_pos.ne'] <;> norm_num
    rw [hdiff true, hdiff false] at hbound
    simp only [smul_eq_mul, sub_zero, Real.norm_eq_abs, abs_of_pos hx_pos] at hbound
    have hLx : L * x ≤ 1 := by
      dsimp only [x]; rw [mul_one_div, div_le_one (by linarith)]; linarith
    have hLsq : L ^ 2 * x ^ 2 ≤ 1 := by
      have : L ^ 2 * x ^ 2 = (L * x) ^ 2 := by ring
      rw [this]; nlinarith [mul_nonneg hL0 hx_pos.le]
    nlinarith

end Counterexamples

end Papers.arxiv_2412_11660
