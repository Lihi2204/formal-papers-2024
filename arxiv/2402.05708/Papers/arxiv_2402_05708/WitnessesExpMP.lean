module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "On the role of
   parametrization in models with a misspecified nuisance component", arXiv:2402.05708,
   https://arxiv.org/abs/2402.05708. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2402_05708.Defs
public import Papers.arxiv_2402_05708.ExponentialMatchedPairs
public import Papers.arxiv_2402_05708.ExponentialRatioAndSymmetry
public import Papers.arxiv_2402_05708.MatchedPairsConsistency
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Concrete Exponential Matched-Pairs Witness (`arXiv:2402.05708`)

This module constructs a concrete, non-degenerate, standard-Lean-axiom joint non-vacuity witness
instantiating `exExpMP_propConsistencyPairs`.

## Main declarations

- `exExpMP_witness`: exponential matched-pairs witness with `PosRate` pushforward of
  `gammaMeasure 1 1` instantiating `exExpMP_propConsistencyPairs`.
-/

namespace Papers.arxiv_2402_05708

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace Matrix

public section

section ExpMPWitness

private noncomputable def expCoordCLM {ι : Type*} (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ where
  toFun v := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 _ i

private lemma expCoordCLM_apply {ι : Type*} (i : ι) (v : EuclideanSpace ℝ ι) :
    expCoordCLM i v = v i :=
  rfl

private lemma expWitness_exponentialPDFReal_eq_ite (r x : ℝ) :
    exponentialPDFReal r x = if 0 ≤ x then r * Real.exp (-(r * x)) else 0 := by
  rw [exponentialPDFReal, gammaPDFReal]
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]

private lemma expWitness_tendsto_log_div_sq :
    Tendsto (fun t : ℝ ↦ (2 * Real.log t + 1) / (2 * t ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ Real.log t / t ^ 2) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ ↦ Real.log t ^ 1 / (1 * t + 0) * t⁻¹) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero).mul
        tendsto_inv_atTop_zero
    exact h.congr fun t ↦ by simp only [pow_one, one_mul, add_zero]; ring
  have h2 : Tendsto (fun t : ℝ ↦ 1 / (2 * t ^ 2)) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * t⁻¹ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.pow 2).const_mul (1 / 2 : ℝ)
    exact h.congr fun t ↦ by ring
  have heq : (fun t : ℝ ↦ (2 * Real.log t + 1) / (2 * t ^ 2)) =
      fun t ↦ (Real.log t / t ^ 2) + 1 / (2 * t ^ 2) := funext fun t ↦ by ring
  rw [heq]; simpa using h1.add h2

private lemma expWitness_tendsto_log_div :
    Tendsto (fun t : ℝ ↦ (Real.log t + 3 / 2) / t) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ ↦ Real.log t ^ 1 / (1 * t + 0)) atTop (𝓝 0) :=
      Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
    exact h.congr fun t ↦ by simp
  have h2 : Tendsto (fun t : ℝ ↦ (3 / 2 : ℝ) / t) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ ↦ (3 / 2 : ℝ) * t⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (3 / 2 : ℝ)
    exact h.congr fun t ↦ by ring
  have heq : (fun t : ℝ ↦ (Real.log t + 3 / 2) / t) =
      fun t ↦ Real.log t / t + (3 / 2) / t := funext fun t ↦ by ring
  rw [heq]; simpa using h1.add h2

private lemma expWitness_inv_pow_integral (n : ℕ) (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y : ℝ ↦ (y + c)⁻¹ ^ (n + 1)) (Set.Ioi 0) ∧
      ∫ y in Set.Ioi (0 : ℝ), (y + c)⁻¹ ^ (n + 1) = ((n : ℝ) * c ^ n)⁻¹ := by
  let F : ℝ → ℝ := fun y ↦ -((n : ℝ) * (y + c) ^ n)⁻¹
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    have hne : (n : ℝ) * (0 + c) ^ n ≠ 0 := by positivity
    exact ((continuousWithinAt_id.add continuousWithinAt_const).pow n |>.const_mul (n : ℝ)
      |>.inv₀ hne).neg
  have hderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt F ((y + c)⁻¹ ^ (n + 1)) y := by
    intro y hy
    have hy_pos : 0 < y := hy
    have hne : y + c ≠ 0 := by positivity
    have h1 : HasDerivAt (fun z : ℝ ↦ (z + c) ^ n) ((n : ℝ) * (y + c) ^ n / (y + c)) y := by
      refine (((hasDerivAt_id' y).add_const c).fun_pow n).congr_deriv ?_
      have hpow : (y + c) ^ n = (y + c) ^ (n - 1) * (y + c) := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [hpow]; field_simp [hne]
    have hF_eq : F = fun z : ℝ ↦ -((n : ℝ)⁻¹ * ((z + c) ^ n)⁻¹) :=
      funext fun z ↦ by dsimp [F]; rw [mul_inv, mul_comm]
    rw [hF_eq]
    refine ((h1.inv (pow_ne_zero n hne)).const_mul ((n : ℝ)⁻¹)).neg.congr_deriv ?_
    rw [inv_pow, pow_succ]
    field_simp [hn_pos.ne', hne, pow_ne_zero n hne]; ring
  have hnonneg : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ (y + c)⁻¹ ^ (n + 1) := by
    intro y hy
    have hy_pos : 0 < y := hy
    positivity
  have htend : Tendsto F atTop (𝓝 0) := by
    have hpow : Tendsto (fun y : ℝ ↦ (n : ℝ) * (y + c) ^ n) atTop atTop :=
      Tendsto.const_mul_atTop hn_pos
        ((tendsto_pow_atTop (Nat.pos_iff_ne_zero.mp hn)).comp
          (tendsto_atTop_add_const_right _ c tendsto_id))
    simpa [F] using (tendsto_inv_atTop_zero.comp hpow).neg
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnonneg htend
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  simp only [F, zero_add, zero_sub, neg_neg] at hval
  exact ⟨hint, hval⟩

private lemma expWitness_log_div_cube_integral {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun y : ℝ ↦ 2 * Real.log (y + c) / (y + c) ^ 3) (Set.Ioi 0) ∧
      ∫ y in Set.Ioi (0 : ℝ), 2 * Real.log (y + c) / (y + c) ^ 3 =
        (2 * Real.log c + 1) / (2 * c ^ 2) := by
  let F : ℝ → ℝ := fun y ↦ -(2 * Real.log (y + c) + 1) / (2 * (y + c) ^ 2)
  have hc_pos : 0 < c := by linarith
  have hcont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    have hne : 2 * (0 + c) ^ 2 ≠ 0 := by positivity
    have hlog : ContinuousWithinAt (fun y : ℝ ↦ Real.log (y + c)) (Set.Ici 0) 0 :=
      (continuousWithinAt_id.add continuousWithinAt_const).log (by simp [hc_pos.ne'])
    exact ((hlog.const_mul 2 |>.add continuousWithinAt_const).neg).div
      ((continuousWithinAt_id.add continuousWithinAt_const).pow 2 |>.const_mul 2) hne
  have hderiv : ∀ y ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F (2 * Real.log (y + c) / (y + c) ^ 3) y := by
    intro y hy
    have hy_pos : 0 < y := hy
    have hne : y + c ≠ 0 := by linarith
    have hlog : HasDerivAt (fun z : ℝ ↦ Real.log (z + c)) (y + c)⁻¹ y :=
      (((hasDerivAt_id' y).add_const c).log hne).congr_deriv (by ring)
    have hnum : HasDerivAt (fun z : ℝ ↦ -(2 * Real.log (z + c) + 1)) (-2 * (y + c)⁻¹) y :=
      (((hlog.const_mul 2).add_const 1).neg).congr_deriv (by ring)
    have hden : HasDerivAt (fun z : ℝ ↦ 2 * (z + c) ^ 2) (4 * (y + c)) y :=
      (((hasDerivAt_id' y).add_const c).fun_pow 2 |>.const_mul 2).congr_deriv (by ring)
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    field_simp [hne]; ring
  have hnonneg : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ 2 * Real.log (y + c) / (y + c) ^ 3 :=
    fun y hy ↦ by
      have hy1 : 1 ≤ y + c := by linarith [Set.mem_Ioi.mp hy]
      exact div_nonneg (mul_nonneg two_pos.le (Real.log_nonneg hy1)) (by positivity)
  have htend : Tendsto F atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -((2 * Real.log t + 1) / (2 * t ^ 2))) atTop (𝓝 0) := by
      simpa using expWitness_tendsto_log_div_sq.neg
    have heq : F = fun y ↦ -((2 * Real.log (y + c) + 1) / (2 * (y + c) ^ 2)) :=
      funext fun y ↦ by dsimp [F]; ring
    rw [heq]
    exact hneg.comp (tendsto_atTop_add_const_right _ c tendsto_id)
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnonneg htend
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  simp only [F, zero_add, zero_sub] at hval
  have heq_val : -(-(2 * Real.log c + 1) / (2 * c ^ 2)) = (2 * Real.log c + 1) / (2 * c ^ 2) := by
    ring
  rw [heq_val] at hval
  exact ⟨hint, hval⟩

private lemma expWitness_outer_log_integral :
    IntegrableOn (fun x : ℝ ↦ (2 * Real.log (x + 1) + 1) / (2 * (x + 1) ^ 2)) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), (2 * Real.log (x + 1) + 1) / (2 * (x + 1) ^ 2) = 3 / 2 := by
  let F : ℝ → ℝ := fun x ↦ -(Real.log (x + 1) + 3 / 2) / (x + 1)
  have hcont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    have hlog : ContinuousWithinAt (fun x : ℝ ↦ Real.log (x + 1)) (Set.Ici 0) 0 :=
      (continuousWithinAt_id.add continuousWithinAt_const).log (by simp)
    exact ((hlog.add continuousWithinAt_const).neg).div
      (continuousWithinAt_id.add continuousWithinAt_const) (by simp)
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F ((2 * Real.log (x + 1) + 1) / (2 * (x + 1) ^ 2)) x := by
    intro x hx
    have hx_pos : 0 < x := hx
    have hne : x + 1 ≠ 0 := by linarith
    have hlog : HasDerivAt (fun z : ℝ ↦ Real.log (z + 1)) (x + 1)⁻¹ x :=
      (((hasDerivAt_id' x).add_const 1).log hne).congr_deriv (by ring)
    have hnum : HasDerivAt (fun z : ℝ ↦ -(Real.log (z + 1) + 3 / 2)) (-(x + 1)⁻¹) x :=
      (hlog.add_const (3 / 2 : ℝ)).neg
    have hden : HasDerivAt (fun z : ℝ ↦ z + 1) 1 x := (hasDerivAt_id' x).add_const 1
    refine (hnum.div hden hne).congr_deriv ?_
    field_simp [hne]; ring
  have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ),
      0 ≤ (2 * Real.log (x + 1) + 1) / (2 * (x + 1) ^ 2) := fun x hx ↦ by
    have hx1 : 1 ≤ x + 1 := by linarith [Set.mem_Ioi.mp hx]
    have hlog_nn := Real.log_nonneg hx1
    positivity
  have htend : Tendsto F atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -((Real.log t + 3 / 2) / t)) atTop (𝓝 0) := by
      simpa using expWitness_tendsto_log_div.neg
    have heq : F = fun x ↦ -((Real.log (x + 1) + 3 / 2) / (x + 1)) :=
      funext fun x ↦ by dsimp [F]; ring
    rw [heq]
    exact hneg.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnonneg htend
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  simp only [F, zero_add, Real.log_one, zero_sub, div_one] at hval
  norm_num at hval
  exact ⟨hint, hval⟩

private lemma expWitness_fderiv_lam {y₁ y₀ : ℝ} (hy₁ : 0 ≤ y₁) (hy₀ : 0 ≤ y₀) :
    fderiv ℝ (fun lam' : EuclideanSpace ℝ (Fin 2) ↦
        expGammaFittedLogLik 1 lam' (y₁, y₀)) (WithLp.toLp 2 ![1, 1]) =
      (3 / 2 - Real.log (y₁ + y₀ + 1)) • expCoordCLM 0 +
        (1 - 3 / (y₁ + y₀ + 1)) • expCoordCLM 1 := by
  let lam₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hlam00 : lam₀ 0 = 1 := rfl
  have hlam01 : lam₀ 1 = 1 := rfl
  have hs : y₁ * 1 + y₀ / 1 + lam₀ 1 ≠ 0 := by rw [hlam01]; positivity
  have hκ0 : lam₀ 0 ≠ 0 := by rw [hlam00]; norm_num
  have hκ20 : lam₀ 0 + 2 ≠ 0 := by rw [hlam00]; norm_num
  have hρ0 : lam₀ 1 ≠ 0 := by rw [hlam01]; norm_num
  have hp0 : HasFDerivAt (fun lam' : EuclideanSpace ℝ (Fin 2) ↦ lam' 0) (expCoordCLM 0) lam₀ :=
    (expCoordCLM 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun lam' : EuclideanSpace ℝ (Fin 2) ↦ lam' 1) (expCoordCLM 1) lam₀ :=
    (expCoordCLM 1).hasFDerivAt
  have hG2_reg : ∀ m : ℕ, lam₀ 0 + 2 ≠ -(m : ℝ) := fun m ↦ by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [hlam00]; linarith
  have hG0_reg : ∀ m : ℕ, lam₀ 0 ≠ -(m : ℝ) := fun m ↦ by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [hlam00]; linarith
  have hdG2 : HasFDerivAt (fun lam' : EuclideanSpace ℝ (Fin 2) ↦ Real.log (Real.Gamma (lam' 0 + 2)))
      (Real.digamma (lam₀ 0 + 2) • expCoordCLM 0) lam₀ := by
    have hlogG := (Real.hasDerivAt_log_Gamma hG2_reg).comp_hasFDerivAt lam₀ (hp0.add_const 2)
    simpa [Function.comp_def] using hlogG
  have hdG0 : HasFDerivAt (fun lam' : EuclideanSpace ℝ (Fin 2) ↦ Real.log (Real.Gamma (lam' 0)))
      (Real.digamma (lam₀ 0) • expCoordCLM 0) lam₀ := by
    have hlogG := (Real.hasDerivAt_log_Gamma hG0_reg).comp_hasFDerivAt lam₀ hp0
    simpa [Function.comp_def] using hlogG
  have hlogρ : HasFDerivAt (fun lam' : EuclideanSpace ℝ (Fin 2) ↦ Real.log (lam' 1))
      ((lam₀ 1)⁻¹ • expCoordCLM 1) lam₀ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log hρ0).comp_hasFDerivAt lam₀ hp1
  have hprodρ : HasFDerivAt (fun lam' : EuclideanSpace ℝ (Fin 2) ↦ lam' 0 * Real.log (lam' 1))
      (lam₀ 0 • ((lam₀ 1)⁻¹ • expCoordCLM 1) + Real.log (lam₀ 1) • expCoordCLM 0) lam₀ :=
    hp0.mul hlogρ
  have hlogS : HasFDerivAt
      (fun lam' : EuclideanSpace ℝ (Fin 2) ↦ Real.log (y₁ * 1 + y₀ / 1 + lam' 1))
      ((y₁ * 1 + y₀ / 1 + lam₀ 1)⁻¹ • expCoordCLM 1) lam₀ := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_log hs).comp_hasFDerivAt lam₀ (hp1.const_add _)
  have hprodS : HasFDerivAt
      (fun lam' : EuclideanSpace ℝ (Fin 2) ↦
        (lam' 0 + 2) * Real.log (y₁ * 1 + y₀ / 1 + lam' 1))
      ((lam₀ 0 + 2) • ((y₁ * 1 + y₀ / 1 + lam₀ 1)⁻¹ • expCoordCLM 1) +
        Real.log (y₁ * 1 + y₀ / 1 + lam₀ 1) • expCoordCLM 0) lam₀ :=
    (hp0.add_const 2).mul hlogS
  have htot := ((hdG2.sub hdG0).add hprodρ).sub hprodS
  have hdig : Real.digamma 3 - Real.digamma 1 = 3 / 2 := by
    have hr1 : ∀ m : ℕ, (1 : ℝ) ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hr2 : ∀ m : ℕ, (2 : ℝ) ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have h12 := Real.digamma_apply_add_one hr1
    have h23 := Real.digamma_apply_add_one hr2
    norm_num at h12 h23
    linarith
  have heq : (fun lam' : EuclideanSpace ℝ (Fin 2) ↦ expGammaFittedLogLik 1 lam' (y₁, y₀)) =
      fun lam' ↦ Real.log (Real.Gamma (lam' 0 + 2)) - Real.log (Real.Gamma (lam' 0)) +
        lam' 0 * Real.log (lam' 1) - (lam' 0 + 2) * Real.log (y₁ * 1 + y₀ / 1 + lam' 1) :=
    funext fun lam' ↦ expGammaFittedLogLik_apply 1 lam' (y₁, y₀)
  have htot' : HasFDerivAt (fun lam' : EuclideanSpace ℝ (Fin 2) ↦
      Real.log (Real.Gamma (lam' 0 + 2)) - Real.log (Real.Gamma (lam' 0)) +
        lam' 0 * Real.log (lam' 1) - (lam' 0 + 2) * Real.log (y₁ * 1 + y₀ / 1 + lam' 1))
      _ lam₀ := htot
  rw [heq, htot'.fderiv]
  ext v
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, hlam00, hlam01,
    Real.log_one, zero_smul, add_zero, inv_one, one_mul, div_one, expCoordCLM_apply]
  rw [show (1 + 2 : ℝ) = 3 by norm_num, ← sub_mul, hdig, div_eq_mul_inv]
  ring_nf

/-- Concrete exponential matched-pairs witness pushing forward `gammaMeasure 1 1` into `PosRate`
with `ψStar = 1` and `lam₀ = (1, 1)` instantiating `exExpMP_propConsistencyPairs`. -/
theorem exExpMP_witness :
    let toPos : ℝ → PosRate := fun γ ↦ ⟨if 0 < γ then γ else 1, by split_ifs with h <;> linarith⟩
    let ν_true : Measure PosRate := (gammaMeasure 1 1).map toPos
    let ψStar : ℝ := 1
    let lam₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let μ_pair := marginalPairMeasure ν_true
      (fun ψ γ y ↦ expPosPDF (gExpRate ψ • γ) y)
      (fun ψ γ y ↦ expPosPDF ((gExpRate ψ)⁻¹ • γ) y) ψStar
    let Λ : Set (EuclideanSpace ℝ (Fin 2)) := {lam | 0 < lam 0 ∧ 0 < lam 1}
    IsProbabilityMeasure ν_true ∧
      IsScoreLimit μ_pair expGammaFittedLogLik (Set.Ioi 0) Λ ψStar lam₀ ∧
      IsLocalMOrthogonalPsi μ_pair expGammaFittedLogLik ψStar Λ ∧
      (∀ lam ∈ Λ, expectedScorePsi μ_pair expGammaFittedLogLik ψStar lam = 0) ∧
      (∀ ψ₀ : ℝ, IsScoreLimit μ_pair expGammaFittedLogLik (Set.Ioi 0) Λ ψ₀ lam₀ →
        ψ₀ = ψStar) := by
  intro toPos ν_true ψStar lam₀ μ_pair Λ
  have htoPos_meas : Measurable toPos :=
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_id
      measurable_const).subtype_mk
  have : IsProbabilityMeasure (gammaMeasure (1 : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  have hprob : IsProbabilityMeasure ν_true :=
    ⟨by rw [Measure.map_apply htoPos_meas MeasurableSet.univ]; simp⟩
  have hdens_eq : ∀ y₁ y₀ : ℝ, 0 ≤ y₁ → 0 ≤ y₀ →
      marginalPairDensity ν_true (fun ψ γ y ↦ expPosPDF (gExpRate ψ • γ) y)
        (fun ψ γ y ↦ expPosPDF ((gExpRate ψ)⁻¹ • γ) y) ψStar y₁ y₀ =
      2 / (y₁ + y₀ + 1) ^ 3 := by
    intro y₁ y₀ hy₁ hy₀
    rw [marginalPairDensity_def]
    have hsm : StronglyMeasurable (fun γ : PosRate ↦
        expPosPDF (gExpRate ψStar • γ) y₁ * expPosPDF ((gExpRate ψStar)⁻¹ • γ) y₀) := by
      have heq : (fun γ : PosRate ↦
          expPosPDF (gExpRate ψStar • γ) y₁ * expPosPDF ((gExpRate ψStar)⁻¹ • γ) y₀) =
          fun γ ↦ (if 0 ≤ y₁ then γ.1 * Real.exp (-(γ.1 * y₁)) else 0) *
            (if 0 ≤ y₀ then γ.1 * Real.exp (-(γ.1 * y₀)) else 0) := by
        ext γ
        dsimp only [ψStar]
        simp only [expPosPDF_def, gExpRate_smul_posRate_coe one_pos,
          gExpRate_inv_smul_posRate_coe one_pos, one_mul, div_one,
          expWitness_exponentialPDFReal_eq_ite]
      rw [heq]
      exact (((measurable_subtype_coe.mul
        (Real.measurable_exp.comp (measurable_subtype_coe.mul_const y₁).neg)).ite
          (MeasurableSet.const _) measurable_const).mul
        ((measurable_subtype_coe.mul
          (Real.measurable_exp.comp (measurable_subtype_coe.mul_const y₀).neg)).ite
            (MeasurableSet.const _) measurable_const)).stronglyMeasurable
    rw [integral_map htoPos_meas.aemeasurable hsm.aestronglyMeasurable]
    have hae_gam : (fun γ : ℝ ↦
        expPosPDF (gExpRate ψStar • toPos γ) y₁ * expPosPDF ((gExpRate ψStar)⁻¹ • toPos γ) y₀) =ᵐ[
          gammaMeasure 1 1]
        fun γ : ℝ ↦ exponentialPDFReal (γ * 1) y₁ * exponentialPDFReal (γ / 1) y₀ := by
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 1 1] with γ (hγ : 0 < γ)
      have ht : (toPos γ).1 = γ := ite_eq_left_iff.mpr fun h ↦ (h hγ).elim
      dsimp only [ψStar]
      simp only [expPosPDF_def, gExpRate_smul_posRate_coe one_pos,
        gExpRate_inv_smul_posRate_coe one_pos, one_mul, div_one, ht, mul_one]
    rw [integral_congr_ae hae_gam]
    have hG := eqFitted_marginalPairDensity one_pos one_pos one_pos hy₁ hy₀
    rw [marginalPairDensity_def] at hG
    rw [hG, expGammaFittedDensity_def]
    have hG3 : Real.Gamma (1 + 2 : ℝ) = 2 := by
      rw [show (1 + 2 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
      norm_num
    rw [hG3, Real.Gamma_one]
    norm_num
  have hμ_dens : μ_pair = (volume.prod volume).withDensity (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (if 0 ≤ p.1 ∧ 0 ≤ p.2 then 2 / (p.1 + p.2 + 1) ^ 3 else 0)) := by
    have hcongr : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (marginalPairDensity ν_true
        (fun ψ γ y ↦ expPosPDF (gExpRate ψ • γ) y)
        (fun ψ γ y ↦ expPosPDF ((gExpRate ψ)⁻¹ • γ) y) ψStar p.1 p.2)) =
        fun p : ℝ × ℝ ↦
          ENNReal.ofReal (if 0 ≤ p.1 ∧ 0 ≤ p.2 then 2 / (p.1 + p.2 + 1) ^ 3 else 0) := by
      ext p
      by_cases hp : 0 ≤ p.1 ∧ 0 ≤ p.2
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim, hdens_eq p.1 p.2 hp.1 hp.2]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hp h).elim]
        have hzero : marginalPairDensity ν_true
            (fun ψ γ y ↦ expPosPDF (gExpRate ψ • γ) y)
            (fun ψ γ y ↦ expPosPDF ((gExpRate ψ)⁻¹ • γ) y) ψStar p.1 p.2 = 0 := by
          rw [marginalPairDensity_def]
          have h0 : ∀ γ : PosRate,
              expPosPDF (gExpRate ψStar • γ) p.1 * expPosPDF ((gExpRate ψStar)⁻¹ • γ) p.2 = 0 := by
            intro γ
            rw [not_and_or] at hp
            rcases hp with h1 | h2
            · simp only [expPosPDF_def, expWitness_exponentialPDFReal_eq_ite]
              rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, zero_mul]
            · simp only [expPosPDF_def, expWitness_exponentialPDFReal_eq_ite]
              rw [ite_eq_right_iff.mpr fun h ↦ (h2 h).elim, mul_zero]
          simp [h0]
        rw [hzero]
    rw [show μ_pair = marginalPairMeasure ν_true
        (fun ψ γ y ↦ expPosPDF (gExpRate ψ • γ) y)
        (fun ψ γ y ↦ expPosPDF ((gExpRate ψ)⁻¹ • γ) y) ψStar from rfl,
      marginalPairMeasure_def, hcongr]
  have hf_int_pos : ∀ {f : ℝ × ℝ → ℝ}, Measurable f →
      (∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), 0 ≤ f p) →
      IntegrableOn (fun p : ℝ × ℝ ↦ f p * (2 / (p.1 + p.2 + 1) ^ 3))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) (volume.prod volume) →
      Integrable f μ_pair ∧
        ∫ p, f p ∂μ_pair = ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
          f p * (2 / (p.1 + p.2 + 1) ^ 3) ∂(volume.prod volume) := by
    intro f hf_m _hf_nn hf_int
    let d : ℝ × ℝ → ℝ := fun p ↦ if 0 ≤ p.1 ∧ 0 ≤ p.2 then 2 / (p.1 + p.2 + 1) ^ 3 else 0
    have hd_m : Measurable d := Measurable.ite
      ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_const measurable_snd))
      (measurable_const.div
        (((measurable_fst.add measurable_snd).add_const 1).pow_const 3))
      measurable_const
    have hd_nn : ∀ p : ℝ × ℝ, 0 ≤ d p := fun p ↦ by
      dsimp [d]; split_ifs with h
      · rcases h with ⟨h1, h2⟩; positivity
      · exact le_rfl
    have hae_pos : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
        0 ≤ p.1 ∧ 0 ≤ p.2 → p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
      have hae_v : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
      have hae_ne : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ≠ 0 ∧ p.2 ≠ 0 :=
        ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae hae_v).and
          ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae hae_v)
      filter_upwards [hae_ne] with p ⟨hp1, hp2⟩ ⟨h1, h2⟩
      exact ⟨lt_of_le_of_ne h1 hp1.symm, lt_of_le_of_ne h2 hp2.symm⟩
    have hS : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
      measurableSet_Ioi.prod measurableSet_Ioi
    have heq_ind : (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)).indicator
          (fun p : ℝ × ℝ ↦ f p * (2 / (p.1 + p.2 + 1) ^ 3)) =ᵐ[volume.prod volume]
        fun p ↦ f p * d p := by
      filter_upwards [hae_pos] with p hp
      by_cases hm : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
      · have hle : 0 ≤ p.1 ∧ 0 ≤ p.2 := ⟨hm.1.le, hm.2.le⟩
        simp [d, hm, hle]
      · have hnot : ¬ (0 ≤ p.1 ∧ 0 ≤ p.2) := fun h ↦ hm (hp h)
        simp [d, hm, hnot]
    have hfd_int : Integrable (fun p : ℝ × ℝ ↦ f p * d p) (volume.prod volume) :=
      ((integrableOn_iff_integrable_of_support_subset (f :=
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)).indicator
        (fun p : ℝ × ℝ ↦ f p * (2 / (p.1 + p.2 + 1) ^ 3))) Set.support_indicator_subset).mp
        (hf_int.indicator hS)).congr heq_ind
    have hμ_int : Integrable f μ_pair := by
      rw [hμ_dens, integrable_withDensity_iff hd_m.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine hfd_int.congr (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hd_nn p)]
    have hμ_eq : ∫ p, f p ∂μ_pair =
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
          f p * (2 / (p.1 + p.2 + 1) ^ 3) ∂(volume.prod volume) := by
      let dNN : ℝ × ℝ → ℝ≥0 := fun p ↦ ⟨d p, hd_nn p⟩
      have hdNN_m : Measurable dNN := hd_m.subtype_mk
      have hμ_nn : μ_pair = (volume.prod volume).withDensity (fun p ↦ (dNN p : ℝ≥0∞)) := by
        rw [hμ_dens]; congr 1; ext p
        exact ENNReal.ofReal_eq_coe_nnreal (hd_nn p)
      rw [hμ_nn, integral_withDensity_eq_integral_smul hdNN_m f]
      have hsm_eq : (fun p : ℝ × ℝ ↦ dNN p • f p) = fun p ↦ f p * d p := funext fun p ↦ by
        exact mul_comm (d p) (f p)
      rw [hsm_eq, ← integral_congr_ae heq_ind, integral_indicator hS]
    exact ⟨hμ_int, hμ_eq⟩
  let Q : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
  have hQ_meas : MeasurableSet Q := measurableSet_Ioi.prod measurableSet_Ioi
  have hI_one_prod : IntegrableOn (fun p : ℝ × ℝ ↦ (1 : ℝ) *
        (2 / (p.1 + p.2 + 1) ^ 3)) Q (volume.prod volume) ∧
      ∫ p in Q, (1 : ℝ) * (2 / (p.1 + p.2 + 1) ^ 3) ∂(volume.prod volume) = 1 := by
    let F : ℝ × ℝ → ℝ := fun p ↦ 2 * (p.1 + p.2 + 1)⁻¹ ^ 3
    have hF_eq : (fun p : ℝ × ℝ ↦ (1 : ℝ) * (2 / (p.1 + p.2 + 1) ^ 3)) = F :=
      funext fun p ↦ by dsimp [F]; simp only [div_eq_mul_inv, inv_pow]; ring
    have hF_meas : AEStronglyMeasurable F
        ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) :=
      (((((measurable_fst.add measurable_snd).add_const 1).inv).pow_const 3).const_mul 2)
        |>.aestronglyMeasurable
    have hslice_int : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        Integrable (fun y ↦ F (x, y)) (volume.restrict (Set.Ioi 0)) := by
      refine (ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) ↦ ?_
      have heq : (fun y : ℝ ↦ F (x, y)) = fun y ↦ 2 * (y + (x + 1))⁻¹ ^ 3 := funext fun y ↦ by
        dsimp [F]; ring_nf
      rw [heq]
      exact (expWitness_inv_pow_integral 2 (by norm_num) (c := x + 1) (by linarith)).1.const_mul 2
    have hslice_norm_int :
        Integrable (fun x ↦ ∫ y in Set.Ioi 0, ‖F (x, y)‖) (volume.restrict (Set.Ioi 0)) := by
      have hcongr : EqOn (fun x ↦ ∫ y in Set.Ioi 0, ‖F (x, y)‖)
          (fun x ↦ (x + 1)⁻¹ ^ 2) (Set.Ioi 0) := by
        intro x (hx : 0 < x)
        dsimp only
        have hpos : EqOn (fun y ↦ ‖F (x, y)‖)
            (fun y ↦ 2 * (y + (x + 1))⁻¹ ^ 3) (Set.Ioi 0) := fun y (hy : 0 < y) ↦ by
          dsimp only
          have hnn : 0 ≤ F (x, y) := by dsimp [F]; positivity
          rw [Real.norm_of_nonneg hnn]; dsimp [F]; ring_nf
        rw [setIntegral_congr_fun measurableSet_Ioi hpos, integral_const_mul,
          (expWitness_inv_pow_integral 2 (by norm_num) (c := x + 1) (by linarith)).2]
        field_simp [(by linarith : x + 1 ≠ 0)]; ring
      exact IntegrableOn.congr_fun (expWitness_inv_pow_integral 1 le_rfl one_pos).1 hcongr.symm
        measurableSet_Ioi
    have hprod_int : IntegrableOn F Q (volume.prod volume) := by
      rw [IntegrableOn, (Measure.prod_restrict (Set.Ioi 0) (Set.Ioi 0)).symm]
      exact (integrable_prod_iff hF_meas).mpr ⟨hslice_int, hslice_norm_int⟩
    have hprod_val : ∫ p in Q, F p ∂(volume.prod volume) = 1 := by
      rw [setIntegral_prod F hprod_int]
      have houter : EqOn (fun x ↦ ∫ y in Set.Ioi (0 : ℝ), F (x, y))
          (fun x ↦ (x + 1)⁻¹ ^ 2) (Set.Ioi 0) := by
        intro x (hx : 0 < x)
        dsimp only
        have hswap : EqOn (fun y ↦ F (x, y)) (fun y ↦ 2 * (y + (x + 1))⁻¹ ^ 3) (Set.Ioi 0) :=
          fun y _ ↦ by dsimp [F]; ring_nf
        rw [setIntegral_congr_fun measurableSet_Ioi hswap, integral_const_mul,
          (expWitness_inv_pow_integral 2 (by norm_num) (c := x + 1) (by linarith)).2]
        field_simp [(by linarith : x + 1 ≠ 0)]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi houter,
        (expWitness_inv_pow_integral 1 le_rfl one_pos).2]
      norm_num
    rw [hF_eq]; exact ⟨hprod_int, hprod_val⟩
  obtain ⟨h1_int, h1_val⟩ := hf_int_pos measurable_const (fun _ _ ↦ zero_le_one) hI_one_prod.1
  have hfin_μ : IsFiniteMeasure μ_pair :=
    (integrable_const_iff.mp h1_int).resolve_left one_ne_zero
  have hprob_μ : IsProbabilityMeasure μ_pair := ⟨by
    rw [integral_const, smul_eq_mul, mul_one, hI_one_prod.2, measureReal_def,
      ENNReal.toReal_eq_one_iff] at h1_val
    exact h1_val⟩
  have hI_log_prod : IntegrableOn (fun p : ℝ × ℝ ↦ Real.log (p.1 + p.2 + 1) *
        (2 / (p.1 + p.2 + 1) ^ 3)) Q (volume.prod volume) ∧
      ∫ p in Q, Real.log (p.1 + p.2 + 1) * (2 / (p.1 + p.2 + 1) ^ 3) ∂(volume.prod volume) =
        3 / 2 := by
    let F : ℝ × ℝ → ℝ := fun p ↦ 2 * Real.log (p.1 + p.2 + 1) / (p.1 + p.2 + 1) ^ 3
    have hF_eq : (fun p : ℝ × ℝ ↦ Real.log (p.1 + p.2 + 1) * (2 / (p.1 + p.2 + 1) ^ 3)) = F :=
      funext fun p ↦ by dsimp [F]; ring
    have hF_meas : AEStronglyMeasurable F
        ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) :=
      (((Real.measurable_log.comp
          ((measurable_fst.add measurable_snd).add_const 1)).const_mul 2).div
        (((measurable_fst.add measurable_snd).add_const 1).pow_const 3)).aestronglyMeasurable
    have hslice_int : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        Integrable (fun y ↦ F (x, y)) (volume.restrict (Set.Ioi 0)) := by
      refine (ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) ↦ ?_
      exact (expWitness_log_div_cube_integral (c := x + 1) (by linarith)).1.congr_fun
        (fun y _ ↦ by dsimp [F]; ring_nf) measurableSet_Ioi
    have hslice_norm_int :
        Integrable (fun x ↦ ∫ y in Set.Ioi 0, ‖F (x, y)‖) (volume.restrict (Set.Ioi 0)) := by
      have hcongr : EqOn (fun x ↦ ∫ y in Set.Ioi 0, ‖F (x, y)‖)
          (fun x ↦ (2 * Real.log (x + 1) + 1) / (2 * (x + 1) ^ 2)) (Set.Ioi 0) := by
        intro x (hx : 0 < x)
        dsimp only
        have hpos : EqOn (fun y ↦ ‖F (x, y)‖)
            (fun y ↦ 2 * Real.log (y + (x + 1)) / (y + (x + 1)) ^ 3) (Set.Ioi 0) := by
          intro y (hy : 0 < y)
          have hge1 : 1 ≤ x + y + 1 := by linarith
          have hl : 0 ≤ Real.log (x + y + 1) := Real.log_nonneg hge1
          have hp : 0 ≤ 2 * Real.log (x + y + 1) / (x + y + 1) ^ 3 := by positivity
          simp only [F, Real.norm_of_nonneg hp]
          rw [show x + y + 1 = y + (x + 1) by ring]
        rw [setIntegral_congr_fun measurableSet_Ioi hpos]
        exact (expWitness_log_div_cube_integral (c := x + 1) (by linarith)).2
      exact IntegrableOn.congr_fun expWitness_outer_log_integral.1 hcongr.symm measurableSet_Ioi
    have hprod_int : IntegrableOn F Q (volume.prod volume) := by
      rw [IntegrableOn, (Measure.prod_restrict (Set.Ioi 0) (Set.Ioi 0)).symm]
      exact (integrable_prod_iff hF_meas).mpr ⟨hslice_int, hslice_norm_int⟩
    have hprod_val : ∫ p in Q, F p ∂(volume.prod volume) = 3 / 2 := by
      rw [setIntegral_prod F hprod_int]
      have houter : EqOn (fun x ↦ ∫ y in Set.Ioi (0 : ℝ), F (x, y))
          (fun x ↦ (2 * Real.log (x + 1) + 1) / (2 * (x + 1) ^ 2)) (Set.Ioi 0) := by
        intro x (hx : 0 < x)
        dsimp only
        have hswap : EqOn (fun y ↦ F (x, y))
            (fun y ↦ 2 * Real.log (y + (x + 1)) / (y + (x + 1)) ^ 3) (Set.Ioi 0) := fun y _ ↦ by
          dsimp [F]; rw [show x + y + 1 = y + (x + 1) by ring]
        rw [setIntegral_congr_fun measurableSet_Ioi hswap]
        exact (expWitness_log_div_cube_integral (c := x + 1) (by linarith)).2
      rw [setIntegral_congr_fun measurableSet_Ioi houter]
      exact expWitness_outer_log_integral.2
    rw [hF_eq]; exact ⟨hprod_int, hprod_val⟩
  have hI_inv_prod : IntegrableOn (fun p : ℝ × ℝ ↦ (3 / (p.1 + p.2 + 1)) *
        (2 / (p.1 + p.2 + 1) ^ 3)) Q (volume.prod volume) ∧
      ∫ p in Q, (3 / (p.1 + p.2 + 1)) * (2 / (p.1 + p.2 + 1) ^ 3) ∂(volume.prod volume) = 1 := by
    let F : ℝ × ℝ → ℝ := fun p ↦ 6 * (p.1 + p.2 + 1)⁻¹ ^ 4
    have hF_eq : (fun p : ℝ × ℝ ↦ (3 / (p.1 + p.2 + 1)) * (2 / (p.1 + p.2 + 1) ^ 3)) = F :=
      funext fun p ↦ by
        dsimp [F]
        set s : ℝ := p.1 + p.2 + 1
        rw [div_eq_mul_inv, div_eq_mul_inv, inv_pow,
          show 3 * s⁻¹ * (2 * (s ^ 3)⁻¹) = 6 * (s ^ 3 * s)⁻¹ by rw [mul_inv]; ring, ← pow_succ]
    have hF_meas : AEStronglyMeasurable F
        ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) :=
      ((((((measurable_fst.add measurable_snd).add_const 1).inv).pow_const 4)).const_mul 6)
        |>.aestronglyMeasurable
    have hslice_int : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        Integrable (fun y ↦ F (x, y)) (volume.restrict (Set.Ioi 0)) := by
      refine (ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) ↦ ?_
      have heq : (fun y : ℝ ↦ F (x, y)) = fun y ↦ 6 * (y + (x + 1))⁻¹ ^ 4 := funext fun y ↦ by
        dsimp [F]; ring_nf
      rw [heq]
      exact (expWitness_inv_pow_integral 3 (by norm_num) (c := x + 1) (by linarith)).1.const_mul 6
    have hslice_norm_int :
        Integrable (fun x ↦ ∫ y in Set.Ioi 0, ‖F (x, y)‖) (volume.restrict (Set.Ioi 0)) := by
      have hcongr : EqOn (fun x ↦ ∫ y in Set.Ioi 0, ‖F (x, y)‖)
          (fun x ↦ 2 * (x + 1)⁻¹ ^ 3) (Set.Ioi 0) := by
        intro x (hx : 0 < x)
        dsimp only
        have hpos : EqOn (fun y ↦ ‖F (x, y)‖)
            (fun y ↦ 6 * (y + (x + 1))⁻¹ ^ 4) (Set.Ioi 0) := fun y (hy : 0 < y) ↦ by
          dsimp only
          have hnn : 0 ≤ F (x, y) := by dsimp [F]; positivity
          rw [Real.norm_of_nonneg hnn]; dsimp [F]; ring_nf
        rw [setIntegral_congr_fun measurableSet_Ioi hpos, integral_const_mul,
          (expWitness_inv_pow_integral 3 (by norm_num) (c := x + 1) (by linarith)).2]
        field_simp [(by linarith : x + 1 ≠ 0)]; ring
      exact IntegrableOn.congr_fun
        ((expWitness_inv_pow_integral 2 (by norm_num) one_pos).1.const_mul 2)
        hcongr.symm measurableSet_Ioi
    have hprod_int : IntegrableOn F Q (volume.prod volume) := by
      rw [IntegrableOn, (Measure.prod_restrict (Set.Ioi 0) (Set.Ioi 0)).symm]
      exact (integrable_prod_iff hF_meas).mpr ⟨hslice_int, hslice_norm_int⟩
    have hprod_val : ∫ p in Q, F p ∂(volume.prod volume) = 1 := by
      rw [setIntegral_prod F hprod_int]
      have houter : EqOn (fun x ↦ ∫ y in Set.Ioi (0 : ℝ), F (x, y))
          (fun x ↦ 2 * (x + 1)⁻¹ ^ 3) (Set.Ioi 0) := by
        intro x (hx : 0 < x)
        dsimp only
        have hswap : EqOn (fun y ↦ F (x, y)) (fun y ↦ 6 * (y + (x + 1))⁻¹ ^ 4) (Set.Ioi 0) :=
          fun y _ ↦ by dsimp [F]; ring_nf
        rw [setIntegral_congr_fun measurableSet_Ioi hswap, integral_const_mul,
          (expWitness_inv_pow_integral 3 (by norm_num) (c := x + 1) (by linarith)).2]
        field_simp [(by linarith : x + 1 ≠ 0)]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi houter, integral_const_mul,
        (expWitness_inv_pow_integral 2 (by norm_num) one_pos).2]
      norm_num
    rw [hF_eq]; exact ⟨hprod_int, hprod_val⟩
  obtain ⟨hlog_int, hlog_val⟩ := hf_int_pos
    (Real.measurable_log.comp ((measurable_fst.add measurable_snd).add_const 1))
    (fun p ⟨(hp1 : 0 < p.1), (hp2 : 0 < p.2)⟩ ↦
      Real.log_nonneg (by simp only [Pi.add_apply]; linarith))
    hI_log_prod.1
  obtain ⟨hinv_int, hinv_val⟩ := hf_int_pos
    (measurable_const.div ((measurable_fst.add measurable_snd).add_const 1))
    (fun p ⟨(hp1 : 0 < p.1), (hp2 : 0 < p.2)⟩ ↦
      div_nonneg (by norm_num) (by simp only [Pi.add_apply]; linarith))
    hI_inv_prod.1
  have hscore_lam : expectedScoreLambda μ_pair expGammaFittedLogLik ψStar lam₀ = 0 := by
    have hae : ∀ᵐ y : ℝ × ℝ ∂μ_pair, 0 < y.1 ∧ 0 < y.2 :=
      ae_pos_marginalPairMeasure_expPosPDF ν_true one_pos
    have hcongr_fd : (fun y : ℝ × ℝ ↦
        fderiv ℝ (fun lam' ↦ expGammaFittedLogLik ψStar lam' y) lam₀) =ᵐ[μ_pair]
        fun y ↦ (3 / 2 - Real.log (y.1 + y.2 + 1)) • expCoordCLM (ι := Fin 2) 0 +
          (1 - 3 / (y.1 + y.2 + 1)) • expCoordCLM (ι := Fin 2) 1 := by
      filter_upwards [hae] with y ⟨hy₁, hy₀⟩
      exact expWitness_fderiv_lam hy₁.le hy₀.le
    have hi0 : Integrable (fun y : ℝ × ℝ ↦ 3 / 2 - Real.log (y.1 + y.2 + 1)) μ_pair :=
      (integrable_const _).sub hlog_int
    have hi1 : Integrable (fun y : ℝ × ℝ ↦ 1 - 3 / (y.1 + y.2 + 1)) μ_pair :=
      (integrable_const _).sub hinv_int
    have hv0 : ∫ y : ℝ × ℝ, (3 / 2 - Real.log (y.1 + y.2 + 1)) ∂μ_pair = 0 := by
      have hsub : (fun y : ℝ × ℝ ↦ 3 / 2 - Real.log (y.1 + y.2 + 1)) =
          (fun _ : ℝ × ℝ ↦ (3 / 2 : ℝ)) - fun y ↦ Real.log (y.1 + y.2 + 1) := rfl
      rw [hsub]
      erw [integral_sub (integrable_const _) hlog_int, integral_const, hlog_val, hI_log_prod.2]
      simp
    have hv1 : ∫ y : ℝ × ℝ, (1 - 3 / (y.1 + y.2 + 1)) ∂μ_pair = 0 := by
      have hsub : (fun y : ℝ × ℝ ↦ 1 - 3 / (y.1 + y.2 + 1)) =
          (fun _ : ℝ × ℝ ↦ (1 : ℝ)) - fun y ↦ 3 / (y.1 + y.2 + 1) := rfl
      rw [hsub]
      erw [integral_sub (integrable_const _) hinv_int, integral_const, hinv_val, hI_inv_prod.2]
      simp
    rw [expectedScoreLambda_def, integral_congr_ae hcongr_fd]
    erw [integral_add (hi0.smul_const (expCoordCLM (ι := Fin 2) 0))
      (hi1.smul_const (expCoordCLM (ι := Fin 2) 1)),
      integral_smul_const, integral_smul_const, hv0, hv1, zero_smul, zero_smul, add_zero]
  have hlim : IsScoreLimit μ_pair expGammaFittedLogLik (Set.Ioi 0) Λ ψStar lam₀ := by
    rw [isScoreLimit_iff]
    refine ⟨one_pos, ⟨one_pos, one_pos⟩,
      expectedScorePsi_expGammaFitted_eq_zero ν_true one_pos one_pos one_pos, hscore_lam⟩
  obtain ⟨horth, hunbiased, _⟩ := exExpMP_propConsistencyPairs ν_true one_pos hlim
  refine ⟨hprob, hlim, horth, hunbiased, fun ψ₀ hlim₀ ↦ ?_⟩
  exact (exExpMP_propConsistencyPairs ν_true one_pos hlim₀).2.2

end ExpMPWitness

end

end Papers.arxiv_2402_05708
