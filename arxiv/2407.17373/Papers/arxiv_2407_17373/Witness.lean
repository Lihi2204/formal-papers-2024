module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Borghi, Hui Huang, Jinniao Qiu, "A
   Particle Consensus Approach to Solving Nonconvex-Nonconcave Min-Max Problems",
   arXiv:2407.17373v1, https://arxiv.org/abs/2407.17373, DOI: https://doi.org/10.1137/25m1766760.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2407_17373.Convergence

import PaperLib.Probability.FunctionalLimit.BrownianGluing
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Joint Intended-Domain Non-Vacuity Witness for Theorem 3.4

Constructs a concrete, genuine-carrier witness on `EuclideanSpace ℝ (Fin 1)` under standard Lean
axioms verifying that all hypotheses of Theorem 3.4 (`global_convergence_minmax_cbo`) and
`IsMeanFieldCBO` are jointly inhabited on a nonconvex, nonconcave, nondifferentiable objective:

- `witnessObj` satisfies `IsMinMaxLandscape` (`isMinMaxLandscape_witnessObj`) while failing
  convexity in `x`, concavity in `y`, and differentiability at `0`.
- `(witnessX, witnessY)` is an explicit Gaussian-initialized geometric Brownian motion on
  `(WitnessSpace, witnessFiltration, witnessMeasure, witnessB)` solving `IsMeanFieldCBO` for every
  `(α, β)` with `lam = 1`, `sig = 1 / 2`, initial variance `2`, admissible parameters, and
  strictly positive initial mollifier mass at every radius `r > 0` and center `yB`.
- `global_convergence_witness_law` and `global_convergence_witness` apply
  `global_convergence_minmax_cbo` directly to `(witnessObj, witnessInitLaw, witnessX, witnessY)`.

## Main declarations

- `Papers.«arxiv-2407.17373».witnessObj`, `isMinMaxLandscape_witnessObj`,
  `not_convexOn_witnessObj_left`, `not_concaveOn_witnessObj_right`,
  `not_differentiableAt_witnessObj_left`.
- `Papers.«arxiv-2407.17373».WitnessSpace`, `Papers.«arxiv-2407.17373».witnessMeasure`,
  `isProbabilityMeasure_witnessMeasure`, `Papers.«arxiv-2407.17373».witnessWienerFiltration`,
  `Papers.«arxiv-2407.17373».witnessFiltration`, `Papers.«arxiv-2407.17373».witnessB`,
  `isFilteredIndepPreBrownian_witnessB`, `Papers.«arxiv-2407.17373».witnessX`,
  `Papers.«arxiv-2407.17373».witnessY`, `mfInnerConsensus_witnessY_eq_zero`,
  `mfOuterConsensus_witnessX_eq_zero`, `isMeanFieldCBO_witness`, `variance_witness_zero`,
  `witness_params_ok`, `integral_mollifier_witness_pos`,
  `Papers.«arxiv-2407.17373».witnessInitLaw`, `isProbabilityMeasure_witnessInitLaw`,
  `global_convergence_witness_law`, `global_convergence_witness`.

## Source correspondence

- `assum2`, `MVeq`, `theorem:main` (`CBO_for_MinMax_Problems.tex`, lines 465--516, 415--431,
  and 712--725): intended-domain joint non-vacuity witness on Gaussian initial data (`witnessObj`,
  `isMeanFieldCBO_witness`, `global_convergence_witness`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2407_17373

/-! ### Private Analytic and Measure-Theoretic Helpers -/

section Helpers

private lemma norm_fin1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma single_zero_apply (c : ℝ) :
    (PiLp.single 2 (0 : Fin 1) c : EuclideanSpace ℝ (Fin 1)) 0 = c := by simp

private lemma hasDerivAt_real_tanh (t : ℝ) : HasDerivAt Real.tanh (1 / (Real.cosh t) ^ 2) t := by
  rw [show Real.tanh = fun s ↦ Real.sinh s / Real.cosh s from funext Real.tanh_eq_sinh_div_cosh]
  have hpos : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  convert (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hpos using 1
  field_simp [hpos]; linarith [Real.cosh_sq_sub_sinh_sq t]

private lemma continuous_real_tanh : Continuous Real.tanh :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_real_tanh t).continuousAt

private lemma abs_tanh_sub_le (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  have hlip : LipschitzWith 1 Real.tanh :=
    lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hasDerivAt_real_tanh t).differentiableAt)
      fun t ↦ by
        rw [(hasDerivAt_real_tanh t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
        exact (div_le_one (by positivity)).mpr (by nlinarith [Real.one_le_cosh t])
  simpa [Real.dist_eq] using hlip.dist_le_mul a b

private lemma strictMono_real_tanh : StrictMono Real.tanh :=
  strictMono_of_deriv_pos fun t ↦ by
    rw [(hasDerivAt_real_tanh t).deriv]; exact div_pos one_pos (sq_pos_of_pos (Real.cosh_pos t))

private lemma tanh_one_gt_three_fourths : (3 / 4 : ℝ) < Real.tanh 1 := by
  rw [Real.tanh_eq, lt_div_iff₀ (by positivity)]
  have hmul : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  nlinarith [Real.exp_pos 1]

private lemma abs_tanh_ge_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) :
    (1 / 4 : ℝ) * |t| ≤ |Real.tanh t| := by
  wlog hnonneg : 0 ≤ t generalizing t
  · simpa [Real.tanh_neg, abs_neg] using this (t := -t) (by simpa using ht) (by linarith)
  have htan_nn : 0 ≤ Real.tanh t := by
    rw [← Real.tanh_zero]; exact strictMono_real_tanh.monotone hnonneg
  rw [abs_of_nonneg hnonneg, abs_of_nonneg htan_nn]
  rcases eq_or_lt_of_le hnonneg with rfl | hpos
  · simp [Real.tanh_zero]
  · obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope Real.tanh hpos continuous_real_tanh.continuousOn
      fun s _ ↦ (hasDerivAt_real_tanh s).differentiableAt.differentiableWithinAt
    have hderiv : (1 / 4 : ℝ) ≤ deriv Real.tanh c := by
      rw [(hasDerivAt_real_tanh c).deriv, le_div_iff₀ (sq_pos_of_pos (Real.cosh_pos c))]
      have hc_le : Real.cosh c ≤ (2.72 + 1) / 2 := by
        rw [Real.cosh_eq]
        have h1 : Real.exp c ≤ Real.exp 1 := Real.exp_le_exp.mpr (hc.2.le.trans (abs_le.mp ht).2)
        have h2 : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hc.1])
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.cosh_pos c]
    rw [hmv, Real.tanh_zero, sub_zero, sub_zero, le_div_iff₀ hpos] at hderiv; linarith

private lemma ratSq_lip (u v : ℝ) : |u ^ 2 / (1 + u ^ 2) - v ^ 2 / (1 + v ^ 2)| ≤ |u - v| := by
  have hu : 0 < 1 + u ^ 2 := by positivity
  have hv : 0 < 1 + v ^ 2 := by positivity
  rw [show u ^ 2 / (1 + u ^ 2) - v ^ 2 / (1 + v ^ 2) =
      (u - v) * ((u + v) / ((1 + u ^ 2) * (1 + v ^ 2))) by field_simp [hu.ne', hv.ne']; ring,
    abs_mul]
  have hbound : |(u + v) / ((1 + u ^ 2) * (1 + v ^ 2))| ≤ 1 := by
    rw [abs_div, abs_of_pos (mul_pos hu hv), div_le_one (mul_pos hu hv)]
    have h1 : |u| ≤ (1 + u ^ 2) / 2 := by nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
    have h2 : |v| ≤ (1 + v ^ 2) / 2 := by nlinarith [sq_abs v, sq_nonneg (|v| - 1)]
    nlinarith [abs_add_le u v, sq_nonneg u, sq_nonneg v]
  exact (mul_le_mul_of_nonneg_left hbound (abs_nonneg _)).trans_eq (mul_one _)

private lemma integral_eq_zero_of_map_neg_eq {d : ℕ} {ρ : Measure (EuclideanSpace ℝ (Fin d))}
    (hsym : ρ.map (fun v ↦ -v) = ρ) {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hodd : ∀ v, f (-v) = -f v) : ∫ v, f v ∂ρ = 0 := by
  have hmp : MeasurePreserving (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d))) ρ ρ :=
    ⟨(MeasurableEquiv.neg _).measurable, hsym⟩
  have heq : ∫ v, f v ∂ρ = -(∫ v, f v ∂ρ) := by
    calc ∫ v, f v ∂ρ = ∫ v, f (-v) ∂ρ := (hmp.integral_comp' f).symm
      _ = ∫ v, -f v ∂ρ := integral_congr_ae (.of_forall hodd)
      _ = -(∫ v, f v ∂ρ) := integral_neg _
  exact (smul_eq_zero.mp (by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp heq :
    (2 : ℝ) • (∫ v, f v ∂ρ) = 0)).resolve_left two_ne_zero

end Helpers

/-! ### Nonconvex-Nonconcave Nondifferentiable Objective `witnessObj` -/

section ObjectiveWitness

/-- Nonconvex, nonconcave, nondifferentiable, even objective on `EuclideanSpace ℝ (Fin 1)`:
`E(x, y) = -(y 0)² / (1 + (y 0)²) + |tanh (x 0)|`. -/
@[expose] noncomputable def witnessObj (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -(y 0) ^ 2 / (1 + (y 0) ^ 2) + |Real.tanh (x 0)|

lemma witnessObj_def (x y : EuclideanSpace ℝ (Fin 1)) :
    witnessObj x y = -(y 0) ^ 2 / (1 + (y 0) ^ 2) + |Real.tanh (x 0)| := rfl

@[simp, grind =]
lemma witnessObj_apply (x y : EuclideanSpace ℝ (Fin 1)) :
    witnessObj x y = -(y 0) ^ 2 / (1 + (y 0) ^ 2) + |Real.tanh (x 0)| := rfl

/-- `witnessObj` satisfies `IsMinMaxLandscape` with `(x*, y*) = (0, 0)` and `yBar ≡ 0`. -/
theorem isMinMaxLandscape_witnessObj :
    IsMinMaxLandscape witnessObj 0 0 (fun _ ↦ 0)
      (-1) 1 1 (1 / 1000) 1 (1 / 2) (1 / 2) (1 / 2) 1 (1 / 2) (1 / 2) := by
  have hE0 (x : EuclideanSpace ℝ (Fin 1)) : witnessObj x 0 = |Real.tanh (x 0)| := by simp
  have hsub (x y : EuclideanSpace ℝ (Fin 1)) :
      witnessObj x 0 - witnessObj x y = (y 0) ^ 2 / (1 + (y 0) ^ 2) := by
    rw [hE0, witnessObj_apply]; ring
  have hsub_nn (x y : EuclideanSpace ℝ (Fin 1)) : 0 ≤ (y 0) ^ 2 / (1 + (y 0) ^ 2) :=
    div_nonneg (sq_nonneg _) (by positivity)
  exact
  { continuous_E := by
      have hx : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          p.1 0) := (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst
      have hy : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          p.2 0) := (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd
      exact ((hy.pow 2).neg.div (continuous_const.add (hy.pow 2))
        fun p ↦ ne_of_gt (by positivity : (0 : ℝ) < 1 + (p.2 0) ^ 2)).add
        (continuous_real_tanh.comp hx).abs
    cLow_le := fun x y ↦ by
      rw [witnessObj_apply, neg_div]
      have hf1 : (y 0) ^ 2 / (1 + (y 0) ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      nlinarith [div_nonneg (sq_nonneg (y 0)) (by positivity : (0 : ℝ) ≤ 1 + (y 0) ^ 2),
        abs_nonneg (Real.tanh (x 0))]
    le_cHigh := fun x y ↦ by
      rw [witnessObj_apply, neg_div]
      nlinarith [div_nonneg (sq_nonneg (y 0)) (by positivity : (0 : ℝ) ≤ 1 + (y 0) ^ 2),
        le_of_lt (Real.abs_tanh_lt_one (x 0))]
    L_pos := by norm_num
    lip_E := fun x₁ x₂ y₁ y₂ ↦ by
      rw [witnessObj_apply, witnessObj_apply]
      set f₁ := (y₁ 0) ^ 2 / (1 + (y₁ 0) ^ 2); set f₂ := (y₂ 0) ^ 2 / (1 + (y₂ 0) ^ 2)
      have hfg : |f₁ - f₂| ≤ |y₁ 0 - y₂ 0| := ratSq_lip (y₁ 0) (y₂ 0)
      have htanh : |(|Real.tanh (x₁ 0)| - |Real.tanh (x₂ 0)|)| ≤ |x₁ 0 - x₂ 0| :=
        (abs_abs_sub_abs_le_abs_sub _ _).trans (abs_tanh_sub_le (x₁ 0) (x₂ 0))
      have hnx : |x₁ 0 - x₂ 0| = ‖x₁ - x₂‖ := by rw [norm_fin1, PiLp.sub_apply]
      have hny : |y₁ 0 - y₂ 0| = ‖y₁ - y₂‖ := by rw [norm_fin1, PiLp.sub_apply]
      rw [hnx] at htanh; rw [hny] at hfg
      rw [show (-(y₁ 0) ^ 2 / (1 + (y₁ 0) ^ 2) + |Real.tanh (x₁ 0)|) -
          (-(y₂ 0) ^ 2 / (1 + (y₂ 0) ^ 2) + |Real.tanh (x₂ 0)|) =
          -(f₁ - f₂) + (|Real.tanh (x₁ 0)| - |Real.tanh (x₂ 0)|) by
        dsimp [f₁, f₂]; ring]
      have htri := abs_add_le (-(f₁ - f₂)) (|Real.tanh (x₁ 0)| - |Real.tanh (x₂ 0)|)
      rw [abs_neg] at htri
      have hsum : |-(f₁ - f₂) + (|Real.tanh (x₁ 0)| - |Real.tanh (x₂ 0)|)| ≤
          1 * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by linarith
      have hL1 : (1 : ℝ) ≤ 1 * (1 + ‖x₁‖ + ‖x₂‖ + ‖y₁‖ + ‖y₂‖) := by
        nlinarith [norm_nonneg x₁, norm_nonneg x₂, norm_nonneg y₁, norm_nonneg y₂]
      exact hsum.trans (mul_le_mul_of_nonneg_right hL1 (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    isMax_yBar := fun x y ↦ by linarith [hsub x y, hsub_nn x y]
    yBar_xStar := rfl
    isMin_xStar := fun x ↦ by simp [Real.tanh_zero]
    cBar1_pos := by norm_num
    cBar2_pos := by norm_num
    lip_yBar := fun _ _ ↦ by simp [norm_nonneg]
    norm_yBar_le := fun _ ↦ by norm_num
    EInf_pos := by norm_num
    eta_pos := by norm_num
    nu_pos := by norm_num
    R0_pos := by norm_num
    invCont_y := fun x y hy ↦ by
      rw [← Real.sqrt_eq_rpow, norm_fin1, sub_zero, abs_sub_comm, hsub,
        abs_of_nonneg (hsub_nn x y)]
      have hy_le : |y 0| ≤ 1 := by simpa using hy 0
      have hy_sq : (y 0) ^ 2 ≤ 1 := by nlinarith [sq_abs (y 0), abs_nonneg (y 0)]
      have hf : (y 0) ^ 2 / 2 ≤ (y 0) ^ 2 / (1 + (y 0) ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg (y 0)) (by positivity) (by linarith)
      have hsq : ((1 / 2 : ℝ) * |y 0|) ^ 2 ≤ (y 0) ^ 2 / (1 + (y 0) ^ 2) := by
        nlinarith [sq_abs (y 0), sq_nonneg (y 0)]
      simpa [Real.sqrt_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (abs_nonneg (y 0)))]
        using Real.sqrt_le_sqrt hsq
    farField_y := fun x y hy ↦ by
      rw [mem_linfClosedBall_iff] at hy; push Not at hy
      obtain ⟨k, hk⟩ := hy; obtain rfl : k = 0 := Subsingleton.elim k 0
      simp only [PiLp.zero_apply, sub_zero] at hk
      have hy_sq : 1 < (y 0) ^ 2 := by nlinarith [sq_abs (y 0), hk]
      have hf : (1 / 2 : ℝ) < (y 0) ^ 2 / (1 + (y 0) ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      rw [hsub]; linarith
    unifMod_y := fun q hq ↦ ⟨min 1 q, ⟨lt_min one_pos hq, min_le_left 1 q⟩, fun x y hy ↦ by
      rw [abs_sub_comm, hsub, abs_of_nonneg (hsub_nn x y)]
      have hy_le : |y 0| ≤ min 1 q := by simpa using hy 0
      have h1 : (y 0) ^ 2 / (1 + (y 0) ^ 2) ≤ (y 0) ^ 2 :=
        div_le_self (sq_nonneg _) (by linarith [sq_nonneg (y 0)])
      calc (y 0) ^ 2 / (1 + (y 0) ^ 2) ≤ (y 0) ^ 2 := h1
        _ = |y 0| * |y 0| := by rw [← sq_abs, sq]
        _ ≤ 1 * q := mul_le_mul (hy_le.trans (min_le_left 1 q)) (hy_le.trans (min_le_right 1 q))
            (abs_nonneg _) zero_le_one
        _ = q := one_mul q⟩
    EInfStar_pos := by norm_num
    etaStar_pos := by norm_num
    invCont_x := fun x hx ↦ by
      rw [← Real.sqrt_eq_rpow, hE0, hE0, norm_fin1, sub_zero]
      simp only [PiLp.zero_apply, Real.tanh_zero, abs_zero, sub_zero, abs_abs]
      have hx_le : |x 0| ≤ 1 := by simpa using hx 0
      have htan := abs_tanh_ge_of_abs_le_one hx_le
      have hsq : ((1 / 2 : ℝ) * |x 0|) ^ 2 ≤ |Real.tanh (x 0)| := by
        nlinarith [sq_abs (x 0), abs_nonneg (x 0)]
      simpa [Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * |x 0|)] using Real.sqrt_le_sqrt hsq
    farField_x := fun x hx ↦ by
      rw [mem_linfClosedBall_iff] at hx; push Not at hx
      obtain ⟨k, hk⟩ := hx; obtain rfl : k = 0 := Subsingleton.elim k 0
      simp only [PiLp.zero_apply, sub_zero] at hk
      rw [hE0, hE0]; simp only [PiLp.zero_apply, Real.tanh_zero, abs_zero, sub_zero]
      have ht1 : (1 / 2 : ℝ) < Real.tanh 1 := by linarith [tanh_one_gt_three_fourths]
      rcases lt_or_gt_of_ne (show x 0 ≠ 0 by intro h0; rw [h0, abs_zero] at hk; linarith) with
        hneg | hpos
      · have h1 := strictMono_real_tanh (by rw [abs_of_neg hneg] at hk; linarith : x 0 < -1)
        rw [Real.tanh_neg] at h1; rw [abs_of_neg (by linarith)]; linarith
      · have h1 := strictMono_real_tanh (by rw [abs_of_pos hpos] at hk; linarith : 1 < x 0)
        rw [abs_of_pos (by linarith)]; linarith
    unifMod_x := fun q hq ↦ ⟨min 1 q, ⟨lt_min one_pos hq, min_le_left 1 q⟩, fun x hx ↦ by
      rw [hE0, hE0]; simp only [PiLp.zero_apply, Real.tanh_zero, abs_zero, sub_zero, abs_abs]
      have hx_le : |x 0| ≤ min 1 q := by simpa using hx 0
      have htan : |Real.tanh (x 0)| ≤ |x 0| := by
        simpa [Real.tanh_zero] using abs_tanh_sub_le (x 0) 0
      exact htan.trans (hx_le.trans (min_le_right 1 q))⟩ }

/-- `witnessObj` is not convex in `x` (at `y = 0`). -/
theorem not_convexOn_witnessObj_left : ¬ ConvexOn ℝ Set.univ (fun x ↦ witnessObj x 0) := by
  intro hconv
  let x2 : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 (0 : Fin 1) (2 : ℝ)
  have hmid := hconv.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 1))) (Set.mem_univ x2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [witnessObj_apply, PiLp.zero_apply,
    show ((1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1)) + (1 / 2 : ℝ) • x2) 0 = 1 by simp [x2],
    show x2 0 = 2 by simp [x2], zero_pow two_ne_zero, neg_zero, zero_div, zero_add,
    Real.tanh_zero, abs_zero, smul_eq_mul, mul_zero] at hmid
  have ht1 := tanh_one_gt_three_fourths
  have ht2 : 0 < Real.tanh 2 := by rw [← Real.tanh_zero]; exact strictMono_real_tanh (by norm_num)
  rw [abs_of_pos (by linarith), abs_of_pos ht2] at hmid; linarith [Real.tanh_lt_one 2]

/-- `witnessObj` is not concave in `y` (at `x = 0`). -/
theorem not_concaveOn_witnessObj_right : ¬ ConcaveOn ℝ Set.univ (fun y ↦ witnessObj 0 y) := by
  simpa [show (fun y ↦ witnessObj 0 y) = fun y ↦ sampleNonconvexObj 0 y by
    ext y; simp [witnessObj_apply, sampleNonconvexObj_apply, Real.tanh_zero]]
    using not_concaveOn_sampleNonconvexObj_right

/-- `witnessObj` is not differentiable in `x` at `0` (with `y = 0`). -/
theorem not_differentiableAt_witnessObj_left :
    ¬ DifferentiableAt ℝ (fun x ↦ witnessObj x 0) 0 := by
  intro hdiff
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (PiLp.single 2 (0 : Fin 1) (1 : ℝ))
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ witnessObj (e t) 0) 0 :=
    (show DifferentiableAt ℝ (fun x ↦ witnessObj x 0) (e 0) by
      rwa [map_zero e]).comp 0 e.differentiableAt
  have hfun : (fun t : ℝ ↦ witnessObj (e t) 0) = fun t : ℝ ↦ |Real.tanh t| := by
    ext t
    have het : (e t) 0 = t := by simp [e]
    simp [witnessObj_apply, het]
  rw [hfun] at hcomp
  have hd0 : HasDerivAt Real.tanh 1 0 := by simpa [Real.cosh_zero] using hasDerivAt_real_tanh 0
  have hsub_pos : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ ht ↦ ne_of_gt ht
  have hsub_neg : Iio (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ ht ↦ ne_of_lt ht
  have hlim_pos : Tendsto (fun t : ℝ ↦ (|Real.tanh t| - |Real.tanh 0|) / t)
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hEq : (fun t : ℝ ↦ (|Real.tanh t| - |Real.tanh 0|) / t) =ᶠ[nhdsWithin 0 (Ioi 0)]
        fun t : ℝ ↦ (Real.tanh t - Real.tanh 0) / t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htp : 0 < Real.tanh t := by rw [← Real.tanh_zero]; exact strictMono_real_tanh ht
      simp [Real.tanh_zero, abs_of_pos htp]
    have hs : Tendsto (fun t : ℝ ↦ (Real.tanh t - Real.tanh 0) / t)
        (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hd0).mono_left (nhdsWithin_mono 0 hsub_pos)
      simpa [div_eq_inv_mul] using h0
    exact hs.congr' hEq.symm
  have hlim_neg : Tendsto (fun t : ℝ ↦ (|Real.tanh t| - |Real.tanh 0|) / t)
      (nhdsWithin 0 (Iio 0)) (nhds (-1)) := by
    have hEq : (fun t : ℝ ↦ (|Real.tanh t| - |Real.tanh 0|) / t) =ᶠ[nhdsWithin 0 (Iio 0)]
        fun t : ℝ ↦ -((Real.tanh t - Real.tanh 0) / t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htn : Real.tanh t < 0 := by rw [← Real.tanh_zero]; exact strictMono_real_tanh ht
      simp [Real.tanh_zero, abs_of_neg htn, neg_div]
    have hs : Tendsto (fun t : ℝ ↦ -((Real.tanh t - Real.tanh 0) / t))
        (nhdsWithin 0 (Iio 0)) (nhds (-1)) := by
      have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hd0).mono_left (nhdsWithin_mono 0 hsub_neg)
      simpa [div_eq_inv_mul] using h0.neg
    exact hs.congr' hEq.symm
  have hd_pos : Tendsto (fun t : ℝ ↦ (|Real.tanh t| - |Real.tanh 0|) / t)
      (nhdsWithin 0 (Ioi 0)) (nhds (deriv (fun t : ℝ ↦ |Real.tanh t|) 0)) := by
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp.hasDerivAt).mono_left
      (nhdsWithin_mono 0 hsub_pos)
    simpa [div_eq_inv_mul] using hs
  have hd_neg : Tendsto (fun t : ℝ ↦ (|Real.tanh t| - |Real.tanh 0|) / t)
      (nhdsWithin 0 (Iio 0)) (nhds (deriv (fun t : ℝ ↦ |Real.tanh t|) 0)) := by
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp.hasDerivAt).mono_left
      (nhdsWithin_mono 0 hsub_neg)
    simpa [div_eq_inv_mul] using hs
  linarith [tendsto_nhds_unique hd_pos hlim_pos, tendsto_nhds_unique hd_neg hlim_neg]

end ObjectiveWitness

/-! ### Explicit Gaussian-Initialized Mean-Field CBO Solution and Theorem 3.4 Instantiation -/

section ProbabilityWitness

/-- Product probability space supporting Gaussian initial data `(X₀, Y₀)` and a `2`-dimensional
independent Brownian motion. -/
abbrev WitnessSpace : Type := (ℝ × ℝ) × ((Fin 1 ⊕ Fin 1) → ℕ → C(unitInterval, ℝ))

/-- Product probability measure `((N(0, 1) ⊗ N(0, 1)) ⊗ W²)` on `WitnessSpace`. -/
@[expose] noncomputable def witnessMeasure : Measure WitnessSpace :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (piGluedWienerMeasure (Fin 1 ⊕ Fin 1))

lemma witnessMeasure_def :
    witnessMeasure =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (piGluedWienerMeasure (Fin 1 ⊕ Fin 1)) :=
  rfl

/-- `witnessMeasure` is a probability measure on `WitnessSpace`. -/
theorem isProbabilityMeasure_witnessMeasure : IsProbabilityMeasure witnessMeasure := by
  rw [witnessMeasure_def]; infer_instance

/-- Natural filtration of the canonical `2`-dimensional glued Wiener process. -/
@[expose] noncomputable def witnessWienerFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace ((Fin 1 ⊕ Fin 1) → ℕ → C(unitInterval, ℝ))) :=
  Filtration.natural
    (fun u ω (i : Fin 1 ⊕ Fin 1) ↦ piGluedWienerProcess (Fin 1 ⊕ Fin 1) i u ω)
    (fun u ↦ (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable)

lemma witnessWienerFiltration_def :
    witnessWienerFiltration =
      Filtration.natural
        (fun u ω (i : Fin 1 ⊕ Fin 1) ↦ piGluedWienerProcess (Fin 1 ⊕ Fin 1) i u ω)
        (fun u ↦ (Measurable.of_eval fun i ↦
          (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable) :=
  rfl

/-- Product filtration `t ↦ ℬ(ℝ × ℝ) ⊗ ℱ^W_t` on `WitnessSpace`. -/
@[expose] noncomputable def witnessFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace WitnessSpace) where
  seq t := @Prod.instMeasurableSpace (ℝ × ℝ) _ inferInstance (witnessWienerFiltration t)
  mono' _ _ hst := sup_le_sup le_rfl (MeasurableSpace.comap_mono (witnessWienerFiltration.mono hst))
  le' t := sup_le_sup le_rfl (MeasurableSpace.comap_mono (witnessWienerFiltration.le t))

lemma witnessFiltration_apply (t : ℝ≥0) :
    witnessFiltration t =
      @Prod.instMeasurableSpace (ℝ × ℝ) _ inferInstance (witnessWienerFiltration t) :=
  rfl

/-- Driving `2`-dimensional Brownian motion `(B^X, B^Y)` lifted onto `WitnessSpace`. -/
@[expose] noncomputable def witnessB (i : Fin 1 ⊕ Fin 1) (t : ℝ≥0) (ω : WitnessSpace) : ℝ :=
  piGluedWienerProcess (Fin 1 ⊕ Fin 1) i t ω.2

lemma witnessB_def (i : Fin 1 ⊕ Fin 1) (t : ℝ≥0) (ω : WitnessSpace) :
    witnessB i t ω = piGluedWienerProcess (Fin 1 ⊕ Fin 1) i t ω.2 := rfl

@[simp, grind =]
lemma witnessB_apply (i : Fin 1 ⊕ Fin 1) (t : ℝ≥0) (ω : WitnessSpace) :
    witnessB i t ω = piGluedWienerProcess (Fin 1 ⊕ Fin 1) i t ω.2 := rfl

private lemma witnessB_zero (i : Fin 1 ⊕ Fin 1) (ω : WitnessSpace) : witnessB i 0 ω = 0 :=
  gluedWienerProcess_zero (ω.2 i)

private lemma continuous_witnessB (i : Fin 1 ⊕ Fin 1) (ω : WitnessSpace) :
    Continuous (fun t ↦ witnessB i t ω) := continuous_gluedWienerProcess (ω.2 i)

/-- `witnessB` is an independent filtered pre-Brownian family on
`(witnessFiltration, witnessMeasure)`. -/
theorem isFilteredIndepPreBrownian_witnessB :
    IsFilteredIndepPreBrownian witnessFiltration witnessB witnessMeasure := by
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  have hW : IsFilteredIndepPreBrownian witnessWienerFiltration
      (piGluedWienerProcess (Fin 1 ⊕ Fin 1)) (piGluedWienerMeasure (Fin 1 ⊕ Fin 1)) :=
    isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 1 ⊕ Fin 1)
  have hsnd_mp : MeasurePreserving Prod.snd witnessMeasure (piGluedWienerMeasure (Fin 1 ⊕ Fin 1)) :=
    by rw [witnessMeasure_def]; exact measurePreserving_snd
  refine ⟨inferInstance, fun i ↦ ⟨fun I ↦ ((hW.2.1 i).hasLaw I).comp hsnd_mp.hasLaw⟩,
    fun i t ↦ ?_, fun s t hst ↦ ?_⟩
  · have hm_snd : Measurable[witnessFiltration t, witnessWienerFiltration t]
        (Prod.snd : WitnessSpace → _) := by
      let _ : MeasurableSpace ((Fin 1 ⊕ Fin 1) → ℕ → C(unitInterval, ℝ)) :=
        witnessWienerFiltration t
      exact measurable_snd
    exact (hW.2.2.1 i t).comp hm_snd
  · refine ⟨?_, ?_⟩
    · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
      have hm_inc (i : Fin 1 ⊕ Fin 1) : Measurable (fun w ↦
          piGluedWienerProcess (Fin 1 ⊕ Fin 1) i t w -
            piGluedWienerProcess (Fin 1 ⊕ Fin 1) i s w) :=
        ((measurable_gluedWienerProcess t).comp (measurable_pi_apply i)).sub
          ((measurable_gluedWienerProcess s).comp (measurable_pi_apply i))
      have hpre (i : Fin 1 ⊕ Fin 1) :
          (fun ω : WitnessSpace ↦ witnessB i t ω - witnessB i s ω) ⁻¹' sets i =
            Prod.snd ⁻¹' ((fun w ↦ piGluedWienerProcess (Fin 1 ⊕ Fin 1) i t w -
              piGluedWienerProcess (Fin 1 ⊕ Fin 1) i s w) ⁻¹' sets i) := rfl
      simp_rw [hpre, ← Set.preimage_iInter₂]
      rw [hsnd_mp.measure_preimage
        (Finset.measurableSet_biInter S fun i hi ↦ hm_inc i (hsets i hi)).nullMeasurableSet,
        (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hW.2.2.2 hst).1) S hsets]
      exact Finset.prod_congr rfl fun i hi ↦
        (hsnd_mp.measure_preimage (hm_inc i (hsets i hi)).nullMeasurableSet).symm
    · let f (w : (Fin 1 ⊕ Fin 1) → ℕ → C(unitInterval, ℝ)) (i : Fin 1 ⊕ Fin 1) : ℝ :=
        piGluedWienerProcess (Fin 1 ⊕ Fin 1) i t w - piGluedWienerProcess (Fin 1 ⊕ Fin 1) i s w
      have hf : Measurable f := Measurable.of_eval fun i ↦
        ((measurable_gluedWienerProcess t).comp (measurable_pi_apply i)).sub
          ((measurable_gluedWienerProcess s).comp (measurable_pi_apply i))
      let mf : MeasurableSpace WitnessSpace :=
        MeasurableSpace.comap (fun ω ↦ f ω.2) inferInstance
      refine IndepSets.indep (hf.comp measurable_snd).comap_le (witnessFiltration.le s)
        (fun _ hS₁ _ hS₂ _ ↦ @MeasurableSet.inter _ mf _ _ hS₁ hS₂)
        (by rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩ _
            exact ⟨A₁ ∩ A₂, Set.mem_ofPred.mpr (MeasurableSet.inter hA₁ hA₂), B₁ ∩ B₂,
              Set.mem_ofPred.mpr
                (@MeasurableSet.inter _ (witnessWienerFiltration s) _ _ hB₁ hB₂),
              prod_inter_prod.symm⟩)
        (@MeasurableSpace.generateFrom_measurableSet WitnessSpace mf).symm
        (@generateFrom_prod (ℝ × ℝ) _ inferInstance (witnessWienerFiltration s)).symm
        ((IndepSets_iff _ _ _).mpr ?_)
      rintro _ _ ⟨U, hU, rfl⟩ ⟨A, hA, B, hB, rfl⟩
      have hpre : (fun ω : WitnessSpace ↦ f ω.2) ⁻¹' U = univ ×ˢ (f ⁻¹' U) := by ext ⟨_, _⟩; simp
      rw [hpre, prod_inter_prod, univ_inter, witnessMeasure_def, Measure.prod_prod,
        Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul,
        (Indep_iff _ _ _).mp (hW.2.2.2 hst).2 (f ⁻¹' U) B ⟨U, hU, rfl⟩ hB]; ring

/-- Explicit outer geometric Brownian motion process `witnessX` for `lam = 1`, `sig = 1 / 2`. -/
@[expose] noncomputable def witnessX (t : ℝ≥0) (ω : WitnessSpace) : EuclideanSpace ℝ (Fin 1) :=
  PiLp.single 2 (0 : Fin 1)
    (ω.1.1 * Real.exp (-(1 + (1 / 2 : ℝ) ^ 2 / 2) * (t : ℝ) +
      (1 / 2 : ℝ) * witnessB (Sum.inl 0) t ω))

lemma witnessX_def (t : ℝ≥0) (ω : WitnessSpace) :
    witnessX t ω = PiLp.single 2 (0 : Fin 1)
      (ω.1.1 * Real.exp (-(1 + (1 / 2 : ℝ) ^ 2 / 2) * (t : ℝ) +
        (1 / 2 : ℝ) * witnessB (Sum.inl 0) t ω)) := rfl

@[simp, grind =]
lemma witnessX_apply_zero (t : ℝ≥0) (ω : WitnessSpace) :
    witnessX t ω 0 = ω.1.1 * Real.exp (-(1 + (1 / 2 : ℝ) ^ 2 / 2) * (t : ℝ) +
      (1 / 2 : ℝ) * witnessB (Sum.inl 0) t ω) := by simp [witnessX]

/-- Explicit inner geometric Brownian motion process `witnessY` for `lam = 1`, `sig = 1 / 2`. -/
@[expose] noncomputable def witnessY (t : ℝ≥0) (ω : WitnessSpace) : EuclideanSpace ℝ (Fin 1) :=
  PiLp.single 2 (0 : Fin 1)
    (ω.1.2 * Real.exp (-(1 + (1 / 2 : ℝ) ^ 2 / 2) * (t : ℝ) +
      (1 / 2 : ℝ) * witnessB (Sum.inr 0) t ω))

lemma witnessY_def (t : ℝ≥0) (ω : WitnessSpace) :
    witnessY t ω = PiLp.single 2 (0 : Fin 1)
      (ω.1.2 * Real.exp (-(1 + (1 / 2 : ℝ) ^ 2 / 2) * (t : ℝ) +
        (1 / 2 : ℝ) * witnessB (Sum.inr 0) t ω)) := rfl

@[simp, grind =]
lemma witnessY_apply_zero (t : ℝ≥0) (ω : WitnessSpace) :
    witnessY t ω 0 = ω.1.2 * Real.exp (-(1 + (1 / 2 : ℝ) ^ 2 / 2) * (t : ℝ) +
      (1 / 2 : ℝ) * witnessB (Sum.inr 0) t ω) := by simp [witnessY]

private lemma measurable_witness_coord (i : Fin 1 ⊕ Fin 1) {ξ : ℝ × ℝ → ℝ} (hξ : Measurable ξ)
    (t : ℝ≥0) :
    Measurable (fun ω : WitnessSpace ↦ (PiLp.single 2 (0 : Fin 1)
      (ξ ω.1 * Real.exp (-(1 + (1 / 2 : ℝ) ^ 2 / 2) * (t : ℝ) +
        (1 / 2 : ℝ) * witnessB i t ω)) : EuclideanSpace ℝ (Fin 1))) := by
  have h1 : Measurable (fun ω : WitnessSpace ↦ ξ ω.1 *
      Real.exp (-(1 + (1 / 2 : ℝ) ^ 2 / 2) * (t : ℝ) + (1 / 2 : ℝ) * witnessB i t ω)) :=
    (hξ.comp measurable_fst).mul (Real.continuous_exp.measurable.comp
      (measurable_const.add (measurable_const.mul
        ((measurable_gluedWienerProcess t).comp ((measurable_pi_apply i).comp measurable_snd)))))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun k ↦ by obtain rfl : k = 0 := Subsingleton.elim k 0; simpa using h1)

private lemma measurePreserving_neg_gaussian :
    MeasurePreserving (fun u : ℝ ↦ -u) (gaussianReal 0 1) (gaussianReal 0 1) :=
  ⟨measurable_neg, by simpa using (gaussianReal_map_neg (μ := 0) (v := 1))⟩

private lemma map_neg_witness_coord {Z : WitnessSpace → EuclideanSpace ℝ (Fin 1)}
    {g : WitnessSpace → WitnessSpace} (hZ : Measurable Z)
    (hg : MeasurePreserving g witnessMeasure witnessMeasure) (hodd : ∀ ω, Z (g ω) = -Z ω) :
    (witnessMeasure.map Z).map (fun v ↦ -v) = witnessMeasure.map Z := by
  have hcomp : (fun v ↦ -v) ∘ Z = Z ∘ g := by ext ω k; simp [hodd ω]
  rw [Measure.map_map measurable_neg hZ, hcomp, ← Measure.map_map hZ hg.measurable, hg.map_eq]

/-- By symmetry of `witnessY` and evenness of `witnessObj`, the mean-field inner consensus point
vanishes identically for all `β`, `t`, and `x`. -/
theorem mfInnerConsensus_witnessY_eq_zero (β : ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 1)) :
    mfInnerConsensus witnessMeasure witnessObj β witnessY t x = 0 := by
  rw [mfInnerConsensus_apply, innerConsensus_apply]
  have hsym := map_neg_witness_coord (Z := witnessY t) (g := fun ω ↦ ((ω.1.1, -ω.1.2), ω.2))
    (measurable_witness_coord (Sum.inr 0) measurable_snd t)
    (by rw [witnessMeasure_def]; exact ((MeasurePreserving.id _).prod
      measurePreserving_neg_gaussian).prod (MeasurePreserving.id _))
    (fun ω ↦ by ext k; obtain rfl : k = 0 := Subsingleton.elim k 0; simp [witnessY_apply_zero])
  have h0 : ∫ y, cboWeight witnessObj (-β) x y • y ∂(witnessMeasure.map (witnessY t)) = 0 :=
    integral_eq_zero_of_map_neg_eq hsym fun y ↦ by simp [cboWeight_apply, witnessObj_apply]
  rw [h0, smul_zero]

/-- By symmetry of `witnessX` and evenness of `witnessObj`, the mean-field outer consensus point
vanishes identically for all `α`, `β`, and `t`. -/
theorem mfOuterConsensus_witnessX_eq_zero (α β : ℝ) (t : ℝ≥0) :
    mfOuterConsensus witnessMeasure witnessObj α β witnessX witnessY t = 0 := by
  rw [mfOuterConsensus_apply, outerConsensus_apply]
  have hsym := map_neg_witness_coord (Z := witnessX t) (g := fun ω ↦ ((-ω.1.1, ω.1.2), ω.2))
    (measurable_witness_coord (Sum.inl 0) measurable_fst t)
    (by rw [witnessMeasure_def]; exact (measurePreserving_neg_gaussian.prod
      (MeasurePreserving.id _)).prod (MeasurePreserving.id _))
    (fun ω ↦ by ext k; obtain rfl : k = 0 := Subsingleton.elim k 0; simp [witnessX_apply_zero])
  have h0 : ∫ x, cboWeight witnessObj α x
      (innerConsensus witnessObj β (witnessMeasure.map (witnessY t)) x) • x
      ∂(witnessMeasure.map (witnessX t)) = 0 :=
    integral_eq_zero_of_map_neg_eq hsym fun x ↦ by
      have h1 : innerConsensus witnessObj β (witnessMeasure.map (witnessY t)) (-x) = 0 :=
        mfInnerConsensus_witnessY_eq_zero β t (-x)
      have h2 : innerConsensus witnessObj β (witnessMeasure.map (witnessY t)) x = 0 :=
        mfInnerConsensus_witnessY_eq_zero β t x
      simp only [h1, h2, cboWeight_apply, witnessObj_apply, PiLp.neg_apply, Real.tanh_neg, abs_neg,
        smul_neg]
  rw [h0, smul_zero]

private lemma witness_coord_cont (i : Fin 1 ⊕ Fin 1) (c : ℝ) (ω : WitnessSpace) :
    Continuous (fun t : ℝ≥0 ↦ c * Real.exp (-(1 + (1 / 2 : ℝ) ^ 2 / 2) * (t : ℝ) +
      (1 / 2 : ℝ) * witnessB i t ω)) :=
  continuous_const.mul (Real.continuous_exp.comp
    ((continuous_const.mul NNReal.continuous_coe).add
      (continuous_const.mul (continuous_witnessB i ω))))

private lemma witness_coord_pred (i : Fin 1 ⊕ Fin 1) {ξ : WitnessSpace → ℝ}
    (hξ : StronglyMeasurable[witnessFiltration 0] ξ) :
    IsStronglyPredictable witnessFiltration (fun t ω ↦
      ξ ω * Real.exp (-(1 + (1 / 2 : ℝ) ^ 2 / 2) * (t : ℝ) + (1 / 2 : ℝ) * witnessB i t ω)) :=
  StronglyAdapted.isStronglyPredictable_of_continuous
    (fun t ↦ (hξ.mono (witnessFiltration.mono zero_le)).mul
      (Real.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_const.add
        (stronglyMeasurable_const.mul
          (isFilteredIndepPreBrownian_witnessB.2.2.1 i t).stronglyMeasurable))))
    (fun ω ↦ witness_coord_cont i (ξ ω) ω)

private lemma witness_gbm_sde (i : Fin 1 ⊕ Fin 1) {ξ : WitnessSpace → ℝ}
    (hξ : StronglyMeasurable[witnessFiltration 0] ξ) (T : ℝ≥0) :
    let Z : ℝ≥0 → WitnessSpace → ℝ := fun t ω ↦
      ξ ω * Real.exp (-(1 + (1 / 2 : ℝ) ^ 2 / 2) * (t : ℝ) + (1 / 2 : ℝ) * witnessB i t ω)
    ∀ᵐ ω ∂witnessMeasure, ∀ t ≤ T,
      Z t ω = Z 0 ω +
        (isFilteredIndepPreBrownian_witnessB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun s ω' ↦ (1 / 2 : ℝ) * Z s ω') t ω +
        ∫ s in Set.Iic t, (-(1 : ℝ) * Z s ω) ∂nnvolume := by
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  set hB := isFilteredIndepPreBrownian_witnessB
  have hcB : ∀ j, ∀ᵐ ω ∂witnessMeasure, Continuous (fun t ↦ witnessB j t ω) :=
    fun j ↦ .of_forall (continuous_witnessB j)
  set μ : ℝ := -(1 + (1 / 2 : ℝ) ^ 2 / 2)
  let L (j : Fin 1 ⊕ Fin 1) (t : ℝ≥0) (ω : WitnessSpace) : ℝ :=
    μ * (t : ℝ) + (1 / 2 : ℝ) * witnessB j t ω
  let E (t : ℝ≥0) (ω : WitnessSpace) : ℝ := Real.exp (L i t ω)
  let Z (t : ℝ≥0) (ω : WitnessSpace) : ℝ := ξ ω * E t ω
  have hL_cont (j : Fin 1 ⊕ Fin 1) (ω : WitnessSpace) : Continuous (fun t ↦ L j t ω) :=
    (continuous_const.mul NNReal.continuous_coe).add
      (continuous_const.mul (continuous_witnessB j ω))
  have hconst_loc (c : ℝ) :
      LocallyBrownianIntegrable witnessFiltration witnessMeasure (fun _ _ ↦ c) :=
    (locallyBrownianIntegrable_const_iff (P := witnessMeasure)).mpr stronglyMeasurable_const
  have hL_sde (j : Fin 1 ⊕ Fin 1) : ∀ᵐ ω ∂witnessMeasure, ∀ t ≤ T,
      L j t ω = L j 0 ω +
        (hB.coord_isFilteredPreBrownianReal j).localItoIntegral (fun _ _ ↦ (1 / 2 : ℝ)) t ω +
        ∫ _ in Set.Iic t, μ ∂nnvolume := by
    filter_upwards [(hB.coord_isFilteredPreBrownianReal j).localItoIntegral_const_indist (hcB j)
      (stronglyMeasurable_const (b := (1 / 2 : ℝ)))] with ω hω t _
    have hint : ∫ _ in Set.Iic t, μ ∂nnvolume = μ * (t : ℝ) := by
      rw [show nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) by
            rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl,
        integral_Ioc_eq_intervalIntegral zero_le, intervalIntegral.integral_const,
        NNReal.coe_zero, sub_zero, smul_eq_mul, mul_comm]
    dsimp only [L]; rw [hω t, hint, witnessB_zero j ω, NNReal.coe_zero]; ring
  have hE_ito := hB.ito_finsetProd_comp_contDiff hcB ({i} : Finset (Fin 1 ⊕ Fin 1))
    (g := fun _ ↦ Real.exp) (b := fun _ _ _ ↦ μ) (σ := fun _ _ _ ↦ (1 / 2 : ℝ)) (T := T)
    (fun _ ↦ Real.contDiff_exp.of_le le_top)
    (fun j ↦ StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ stronglyMeasurable_const.add
        (stronglyMeasurable_const.mul (hB.2.2.1 j t).stronglyMeasurable)) (hL_cont j))
    (fun j ↦ .of_forall (hL_cont j)) (fun _ ↦ hconst_loc _)
    (fun _ ↦ .of_forall fun _ ↦ integrableOn_Iic_of_continuous continuous_const T) hL_sde
  let σE (j : Fin 1 ⊕ Fin 1) (u : ℝ≥0) (ω : WitnessSpace) : ℝ :=
    if j ∈ ({i} : Finset (Fin 1 ⊕ Fin 1)) then
      (∏ k ∈ ({i} : Finset (Fin 1 ⊕ Fin 1)).erase j, Real.exp (L k u ω)) *
        Real.exp (L j u ω) * (1 / 2 : ℝ) else 0
  have hE_pred : IsStronglyPredictable witnessFiltration E :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ Real.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_const.add
        (stronglyMeasurable_const.mul (hB.2.2.1 i t).stronglyMeasurable)))
      (fun ω ↦ Real.continuous_exp.comp (hL_cont i ω))
  have hE_cont : ∀ᵐ ω ∂witnessMeasure, Continuous (fun t ↦ E t ω) :=
    .of_forall fun ω ↦ Real.continuous_exp.comp (hL_cont i ω)
  have hσE_i : σE i = fun u ω ↦ (1 / 2 : ℝ) * E u ω := by ext u ω; simp [σE, E, mul_comm]
  have hσE_ne {j : Fin 1 ⊕ Fin 1} (hji : j ≠ i) : σE j = 0 := by ext u ω; simp [σE, hji]
  have hσE_loc (j : Fin 1 ⊕ Fin 1) :
      LocallyBrownianIntegrable witnessFiltration witnessMeasure (σE j) := by
    by_cases hji : j = i
    · subst hji; rw [hσE_i]
      simpa [mul_comm] using (hconst_loc (1 / 2 : ℝ)).mul_continuous_predictable hE_pred hE_cont
    · rw [hσE_ne hji]; exact hconst_loc 0
  have hE_sde : ∀ᵐ ω ∂witnessMeasure, ∀ t ≤ T,
      E t ω = E 0 ω + multiLocalItoIntegral hB σE t ω +
        ∫ u in Set.Iic t, (-(1 : ℝ) * E u ω) ∂nnvolume := by
    filter_upwards [hE_ito] with ω hω t ht
    have h1 := hω t ht
    simp only [Finset.prod_singleton, Finset.sum_singleton, Finset.erase_singleton,
      Finset.prod_empty, one_mul, Real.deriv_exp] at h1
    have hL_rew (k : Fin 1 ⊕ Fin 1) (u : ℝ≥0) (ω' : WitnessSpace) :
        ((fun _ : WitnessSpace ↦ μ * (u : ℝ)) +
          (fun _ : WitnessSpace ↦ (1 / 2 : ℝ)) * witnessB k u) ω' = L k u ω' := rfl
    simp_rw [hL_rew] at h1
    rw [show (fun u ↦ Real.exp (L i u ω) * μ +
        (1 / 2 : ℝ) * Real.exp (L i u ω) * (1 / 2 : ℝ) ^ 2) = fun u ↦ -(1 : ℝ) * E u ω by
      ext u; dsimp only [E, μ]; ring] at h1
    dsimp only [E, σE] at h1 ⊢; linarith
  have hzero_ind (j : Fin 1 ⊕ Fin 1) :
      (hB.coord_isFilteredPreBrownianReal j).localItoIntegral 0 ≡ᵐ[witnessMeasure] 0 :=
    (hB.coord_isFilteredPreBrownianReal j).localItoIntegral_zero_indist (hcB j)
  have hξ_sde : ∀ᵐ ω ∂witnessMeasure, ∀ t ≤ T,
      ξ ω = ξ ω + multiLocalItoIntegral hB (fun _ ↦ (0 : ℝ≥0 → WitnessSpace → ℝ)) t ω +
        ∫ _ in Set.Iic t, (0 : ℝ) ∂nnvolume := by
    filter_upwards [ae_all_iff.mpr hzero_ind] with ω hω t _
    rw [multiLocalItoIntegral_apply, integral_zero, Finset.sum_eq_zero fun j _ ↦ hω j t]; ring
  have hmul := hB.ito_mul_multiLocal hcB (bX := fun _ _ ↦ (0 : ℝ))
    (bY := fun s ω ↦ -(1 : ℝ) * E s ω) (σX := fun _ ↦ (0 : ℝ≥0 → WitnessSpace → ℝ))
    (StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ hξ.mono (witnessFiltration.mono zero_le)) (fun _ ↦ continuous_const))
    (.of_forall fun _ ↦ continuous_const) hE_pred hE_cont (fun _ ↦ hconst_loc 0) hσE_loc
    (.of_forall fun _ ↦ integrableOn_Iic_of_continuous continuous_const T)
    (hE_cont.mono fun _ hc ↦ integrableOn_Iic_of_continuous (continuous_const.mul hc) T)
    hξ_sde hE_sde
  filter_upwards [hmul, ae_all_iff.mpr hzero_ind] with ω hmulω hzω t ht
  have hm1 := hmulω t ht; rw [multiLocalItoIntegral_apply] at hm1
  have hsum : ∑ j : Fin 1 ⊕ Fin 1, (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
      (fun s ω' ↦ ξ ω' * σE j s ω' + E s ω' * (0 : ℝ≥0 → WitnessSpace → ℝ) s ω') t ω =
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ (1 / 2 : ℝ) * Z s ω') t ω := by
    rw [Finset.sum_eq_single i]
    · rw [show (fun s ω' ↦ ξ ω' * σE i s ω' + E s ω' * (0 : ℝ≥0 → WitnessSpace → ℝ) s ω') =
          fun s ω' ↦ (1 / 2 : ℝ) * Z s ω' by ext s ω'; rw [hσE_i]; dsimp only [Z]; simp; ring]
    · intro j _ hji
      rw [show (fun s ω' ↦ ξ ω' * σE j s ω' + E s ω' * (0 : ℝ≥0 → WitnessSpace → ℝ) s ω') = 0 by
        ext s ω'; rw [hσE_ne hji]; simp]
      exact hzω j t
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hdrift : (fun s ↦ ξ ω * (-(1 : ℝ) * E s ω) + E s ω * 0 +
      ∑ j : Fin 1 ⊕ Fin 1, (0 : ℝ≥0 → WitnessSpace → ℝ) s ω * σE j s ω) =
      fun s ↦ -(1 : ℝ) * Z s ω := by ext s; dsimp only [Z]; simp
  rw [hsum, hdrift] at hm1; dsimp only [Z, E, L] at hm1 ⊢; linarith

private lemma integrable_pow_four_gaussian : Integrable (fun u : ℝ ↦ u ^ 4) (gaussianReal 0 1) := by
  have h4 := (memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by norm_num)).integrable_norm_rpow
    (by norm_num) (by norm_num)
  refine h4.congr (.of_forall fun u ↦ ?_)
  simp only [id_eq, Real.norm_eq_abs, ENNReal.toReal_ofNat]
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show |u| ^ 4 = (|u| ^ 2) ^ 2 by ring, sq_abs]; ring

private lemma exp_fourthMoment_le_one (i : Fin 1 ⊕ Fin 1) (t : ℝ≥0) :
    let g (w : (Fin 1 ⊕ Fin 1) → ℕ → C(unitInterval, ℝ)) : ℝ :=
      Real.exp (4 * (-(1 + (1 / 2 : ℝ) ^ 2 / 2) * (t : ℝ) +
        (1 / 2 : ℝ) * piGluedWienerProcess (Fin 1 ⊕ Fin 1) i t w))
    Integrable g (piGluedWienerMeasure (Fin 1 ⊕ Fin 1)) ∧
      ∫ w, g w ∂(piGluedWienerMeasure (Fin 1 ⊕ Fin 1)) ≤ 1 := by
  have hlaw : HasLaw (piGluedWienerProcess (Fin 1 ⊕ Fin 1) i t) (gaussianReal 0 t)
      (piGluedWienerMeasure (Fin 1 ⊕ Fin 1)) :=
    ((isIndepPreBrownian_piGluedWienerProcess (Fin 1 ⊕ Fin 1)).coord i).hasLaw_eval t
  have hsplit : (fun w ↦ Real.exp (4 * (-(1 + (1 / 2 : ℝ) ^ 2 / 2) * (t : ℝ) +
      (1 / 2 : ℝ) * piGluedWienerProcess (Fin 1 ⊕ Fin 1) i t w))) =
      fun w ↦ Real.exp (-(9 / 2 : ℝ) * (t : ℝ)) *
        Real.exp (2 * piGluedWienerProcess (Fin 1 ⊕ Fin 1) i t w) := by
    ext w; rw [← Real.exp_add]; congr 1; ring
  dsimp only; rw [hsplit]
  have hint_exp : Integrable (fun w ↦ Real.exp (2 * piGluedWienerProcess (Fin 1 ⊕ Fin 1) i t w))
      (piGluedWienerMeasure (Fin 1 ⊕ Fin 1)) := by
    have h1 := integrable_exp_mul_gaussianReal (μ := 0) (v := t) 2
    rw [← hlaw.map_eq] at h1; exact (integrable_map_measure h1.1 hlaw.aemeasurable).mp h1
  refine ⟨hint_exp.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hmgf : ∫ w, Real.exp (2 * piGluedWienerProcess (Fin 1 ⊕ Fin 1) i t w)
      ∂(piGluedWienerMeasure (Fin 1 ⊕ Fin 1)) = Real.exp (2 * (t : ℝ)) := by
    have h2 : ∫ x, Real.exp (2 * x) ∂(gaussianReal 0 t) = Real.exp (2 * (t : ℝ)) := by
      have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := t)) 2
      simp only [mgf, id_eq, zero_mul, zero_add] at hm; rw [hm]; congr 1; ring
    rw [← h2, ← hlaw.map_eq, integral_map (f := fun x : ℝ ↦ Real.exp (2 * x)) hlaw.aemeasurable
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable]
  rw [hmgf, ← Real.exp_add]
  exact Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])

private lemma witness_coord_fourthMoment (i : Fin 1 ⊕ Fin 1) {ξ : ℝ × ℝ → ℝ}
    (hξ_m : Measurable ξ)
    (hξ_int : Integrable (fun p : ℝ × ℝ ↦ ξ p ^ 4) ((gaussianReal 0 1).prod (gaussianReal 0 1)))
    (hξ_val : ∫ p : ℝ × ℝ, ξ p ^ 4 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ u : ℝ, u ^ 4 ∂gaussianReal 0 1)
    {Z : ℝ≥0 → WitnessSpace → EuclideanSpace ℝ (Fin 1)}
    (hZ : ∀ t ω, Z t ω = PiLp.single 2 (0 : Fin 1)
      (ξ ω.1 * Real.exp (-(1 + (1 / 2 : ℝ) ^ 2 / 2) * (t : ℝ) +
        (1 / 2 : ℝ) * witnessB i t ω))) (t : ℝ≥0) :
    Integrable (fun ω ↦ ‖Z t ω‖ ^ 4) witnessMeasure ∧
      MemLp (fun ω ↦ ‖Z t ω‖ ^ 2) 2 witnessMeasure ∧
      ∫ ω, ‖Z t ω‖ ^ 4 ∂witnessMeasure ≤ ∫ u : ℝ, u ^ 4 ∂gaussianReal 0 1 := by
  let g (w : (Fin 1 ⊕ Fin 1) → ℕ → C(unitInterval, ℝ)) : ℝ :=
    Real.exp (4 * (-(1 + (1 / 2 : ℝ) ^ 2 / 2) * (t : ℝ) +
      (1 / 2 : ℝ) * piGluedWienerProcess (Fin 1 ⊕ Fin 1) i t w))
  have hZ_meas : Measurable (Z t) := by
    rw [show Z t = _ from funext (hZ t)]; exact measurable_witness_coord i hξ_m t
  have hZ4_eq : (fun ω : WitnessSpace ↦ ‖Z t ω‖ ^ 4) = fun ω ↦ (ξ ω.1 ^ 4) * g ω.2 := by
    ext ω; rw [hZ t ω, norm_fin1, single_zero_apply, abs_mul, abs_of_pos (Real.exp_pos _), mul_pow,
      show |ξ ω.1| ^ 4 = (|ξ ω.1| ^ 2) ^ 2 by ring, sq_abs, ← Real.exp_nat_mul]
    dsimp only [g]; simp [witnessB_apply]; ring
  obtain ⟨hg_int, hg_le⟩ := exp_fourthMoment_le_one i t
  have hZ4_int : Integrable (fun ω ↦ ‖Z t ω‖ ^ 4) witnessMeasure := by
    rw [hZ4_eq, witnessMeasure_def]; exact hξ_int.mul_prod hg_int
  refine ⟨hZ4_int, (memLp_two_iff_integrable_sq
      (hZ_meas.norm.pow_const 2).aestronglyMeasurable).mpr (hZ4_int.congr (.of_forall fun _ ↦ by
        ring)), ?_⟩
  rw [hZ4_eq, witnessMeasure_def, integral_prod_mul (f := fun p : ℝ × ℝ ↦ ξ p ^ 4) (g := g),
    hξ_val]
  exact mul_le_of_le_one_right (integral_nonneg fun _ ↦ by positivity) hg_le

/-- `(witnessX, witnessY)` solves `IsMeanFieldCBO` for `witnessObj` with `lam = 1`, `sig = 1 / 2`,
and every `(α, β) : ℝ × ℝ`. -/
theorem isMeanFieldCBO_witness (α β : ℝ) :
    IsMeanFieldCBO witnessFiltration witnessMeasure witnessB witnessObj 1 (1 / 2) α β
      witnessX witnessY where
  isIndepBrownian := isFilteredIndepPreBrownian_witnessB
  ae_continuous_B i := .of_forall (continuous_witnessB i)
  isStronglyPredictable_X k := by
    obtain rfl : k = 0 := Subsingleton.elim k 0
    simpa only [witnessX_apply_zero] using witness_coord_pred (Sum.inl 0)
      (ξ := fun ω : WitnessSpace ↦ ω.1.1) (measurable_fst.comp measurable_fst).stronglyMeasurable
  isStronglyPredictable_Y k := by
    obtain rfl : k = 0 := Subsingleton.elim k 0
    simpa only [witnessY_apply_zero] using witness_coord_pred (Sum.inr 0)
      (ξ := fun ω : WitnessSpace ↦ ω.1.2) (measurable_snd.comp measurable_fst).stronglyMeasurable
  ae_continuous_X k := by
    obtain rfl : k = 0 := Subsingleton.elim k 0
    exact .of_forall fun ω ↦ by
      simpa only [witnessX_apply_zero] using witness_coord_cont (Sum.inl 0) ω.1.1 ω
  ae_continuous_Y k := by
    obtain rfl : k = 0 := Subsingleton.elim k 0
    exact .of_forall fun ω ↦ by
      simpa only [witnessY_apply_zero] using witness_coord_cont (Sum.inr 0) ω.1.2 ω
  fourthMoment_bound _ := by
    refine ⟨2 * ∫ u : ℝ, u ^ 4 ∂gaussianReal 0 1, fun t _ ↦ ?_⟩
    obtain ⟨hX_int, hX_lp, hX_le⟩ := witness_coord_fourthMoment (Sum.inl 0) measurable_fst
      (by simpa using integrable_pow_four_gaussian.mul_prod (integrable_const (1 : ℝ)))
      (by rw [show (fun p : ℝ × ℝ ↦ p.1 ^ 4) = fun p ↦ p.1 ^ 4 * (1 : ℝ) by ext; ring,
            integral_prod_mul (f := fun u : ℝ ↦ u ^ 4) (g := fun _ : ℝ ↦ (1 : ℝ)),
            integral_const, probReal_univ, one_smul, mul_one])
      witnessX_def t
    obtain ⟨hY_int, hY_lp, hY_le⟩ := witness_coord_fourthMoment (Sum.inr 0) measurable_snd
      (by simpa using (integrable_const (1 : ℝ)).mul_prod integrable_pow_four_gaussian)
      (by rw [show (fun p : ℝ × ℝ ↦ p.2 ^ 4) = fun p ↦ (1 : ℝ) * p.2 ^ 4 by ext; ring,
            integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun u : ℝ ↦ u ^ 4),
            integral_const, probReal_univ, one_smul, one_mul])
      witnessY_def t
    exact ⟨hX_lp, hY_lp, by rw [integral_add hX_int hY_int]; linarith⟩
  sde_X k T := by
    obtain rfl : k = 0 := Subsingleton.elim k 0
    filter_upwards [witness_gbm_sde (Sum.inl 0) (ξ := fun ω : WitnessSpace ↦ ω.1.1)
      (measurable_fst.comp measurable_fst).stronglyMeasurable T] with ω hω t ht
    simpa only [witnessX_apply_zero, mfOuterConsensus_witnessX_eq_zero, PiLp.zero_apply, sub_zero]
      using hω t ht
  sde_Y k T := by
    obtain rfl : k = 0 := Subsingleton.elim k 0
    filter_upwards [witness_gbm_sde (Sum.inr 0) (ξ := fun ω : WitnessSpace ↦ ω.1.2)
      (measurable_snd.comp measurable_fst).stronglyMeasurable T] with ω hω t ht
    simpa only [witnessY_apply_zero, mfInnerConsensus_witnessY_eq_zero, PiLp.zero_apply, sub_zero]
      using hω t ht

/-- Initial cumulative variance of `(witnessX, witnessY)` around `(0, 0)` equals `2`. -/
theorem variance_witness_zero : variance witnessMeasure 0 0 witnessX witnessY 0 = 2 := by
  have hsq : ∫ u : ℝ, u ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_eq_sub (μ := gaussianReal 0 1) (X := id)
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    rw [variance_id_gaussianReal] at hv
    simp only [NNReal.coe_one, Pi.pow_apply, id_eq, integral_id_gaussianReal, zero_pow two_ne_zero,
      sub_zero] at hv; exact hv.symm
  have hdrop (f : ℝ × ℝ → ℝ) : ∫ ω : WitnessSpace, f ω.1 ∂witnessMeasure =
      ∫ p : ℝ × ℝ, f p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    rw [witnessMeasure_def, show (fun ω : WitnessSpace ↦ f ω.1) = fun ω ↦ f ω.1 * (1 : ℝ) by
        ext; ring, integral_prod_mul (f := f) (g := fun _ ↦ (1 : ℝ)),
      integral_const, probReal_univ, one_smul, mul_one]
  have hX : varianceX witnessMeasure 0 witnessX 0 = 1 := by
    rw [varianceX_apply, show (fun ω : WitnessSpace ↦ ‖witnessX 0 ω - 0‖ ^ 2) = fun ω ↦ ω.1.1 ^ 2
        by ext ω; rw [sub_zero, norm_fin1, witnessX_apply_zero, witnessB_zero, NNReal.coe_zero]
           simp [sq_abs], hdrop (fun p : ℝ × ℝ ↦ p.1 ^ 2),
      show (fun p : ℝ × ℝ ↦ p.1 ^ 2) = fun p ↦ p.1 ^ 2 * (1 : ℝ) by ext; ring,
      integral_prod_mul (f := fun u : ℝ ↦ u ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ)),
      hsq, integral_const, probReal_univ, one_smul, mul_one]
  have hY : varianceY witnessMeasure 0 witnessY 0 = 1 := by
    rw [varianceY_apply, show (fun ω : WitnessSpace ↦ ‖witnessY 0 ω - 0‖ ^ 2) = fun ω ↦ ω.1.2 ^ 2
        by ext ω; rw [sub_zero, norm_fin1, witnessY_apply_zero, witnessB_zero, NNReal.coe_zero]
           simp [sq_abs], hdrop (fun p : ℝ × ℝ ↦ p.2 ^ 2),
      show (fun p : ℝ × ℝ ↦ p.2 ^ 2) = fun p ↦ (1 : ℝ) * p.2 ^ 2 by ext; ring,
      integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun u : ℝ ↦ u ^ 2),
      hsq, integral_const, probReal_univ, one_smul, one_mul]
  rw [variance_apply, hX, hY]; norm_num

/-- Parameter admissibility on `witnessObj` with `lam = 1`, `sig = 1 / 2`, and
`cBar1 = 1 / 1000`. -/
theorem witness_params_ok :
    0 < (1 : ℝ) ∧ 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ^ 2 < 2 * 1 ∧
      (1 / 1000 : ℝ) ≤ c3Const 1 (1 / 2) / 4 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [c3Const_def, le_div_iff₀ (by norm_num)]
  refine le_min (by norm_num) ?_
  have hs : (1 / 2 : ℝ) ≤ Real.sqrt ((2 * 1 - (1 / 2 : ℝ) ^ 2) / (16 * (1 / 2 : ℝ) ^ 2)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  linarith

private lemma integral_mollifier1D_gaussian_pos {r : ℝ} (hr : 0 < r) (a : ℝ) :
    0 < ∫ u : ℝ, mollifier1D r a u ∂gaussianReal 0 1 := by
  have hint : Integrable (mollifier1D r a) (gaussianReal 0 1) :=
    Integrable.of_bound (contDiff_mollifier1D r a).continuous.aestronglyMeasurable 1
      (.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (mollifier1D_nonneg r a u)]; exact mollifier1D_le_one hr a u)
  rw [integral_pos_iff_support_of_nonneg (fun u ↦ mollifier1D_nonneg r a u) hint]
  have hsupp : Function.support (mollifier1D r a) = Set.Ioo (a - r) (a + r) := by
    ext u
    rw [Function.mem_support, ne_comm, ← (mollifier1D_nonneg r a u).lt_iff_ne,
      mollifier1D_pos_iff hr, abs_sub_lt_iff, Set.mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hsupp, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.ofReal_pos,
    setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun u ↦ gaussianPDFReal_nonneg 0 1 u)
      (integrable_gaussianPDFReal 0 1).integrableOn]
  have hsp : Function.support (gaussianPDFReal 0 1) = Set.univ := by
    ext u; simp [(gaussianPDFReal_pos 0 1 u one_ne_zero).ne']
  rw [hsp, Set.univ_inter, Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)

/-- Initial preparation condition `(*)`: for every radius `r > 0` and center `yB`, the initial
mollifier expectation under `witnessMeasure` is strictly positive. -/
theorem integral_mollifier_witness_pos (r : ℝ) (hr : 0 < r) (yB : EuclideanSpace ℝ (Fin 1)) :
    0 < ∫ ω, mollifier r 0 yB (witnessX 0 ω) (witnessY 0 ω) ∂witnessMeasure := by
  rw [witnessMeasure_def,
    show (fun ω : WitnessSpace ↦ mollifier r 0 yB (witnessX 0 ω) (witnessY 0 ω)) =
      fun ω ↦ (mollifier1D r 0 ω.1.1 * mollifier1D r (yB 0) ω.1.2) * (1 : ℝ) by
      ext ω; simp [mollifier_apply, witnessX_apply_zero, witnessY_apply_zero],
    integral_prod_mul (f := fun p : ℝ × ℝ ↦ mollifier1D r 0 p.1 * mollifier1D r (yB 0) p.2)
      (g := fun _ ↦ (1 : ℝ)),
    integral_const, probReal_univ, one_smul, mul_one,
    integral_prod_mul (f := mollifier1D r 0) (g := mollifier1D r (yB 0))]
  exact mul_pos (integral_mollifier1D_gaussian_pos hr 0)
    (integral_mollifier1D_gaussian_pos hr (yB 0))

/-- Initial joint probability law `(X_0, Y_0)_# witnessMeasure` on
`EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)`. -/
@[expose] noncomputable def witnessInitLaw :
    Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  witnessMeasure.map (fun ω ↦ (witnessX 0 ω, witnessY 0 ω))

lemma witnessInitLaw_def :
    witnessInitLaw = witnessMeasure.map (fun ω ↦ (witnessX 0 ω, witnessY 0 ω)) := rfl

/-- `witnessInitLaw` is a probability measure. -/
theorem isProbabilityMeasure_witnessInitLaw : IsProbabilityMeasure witnessInitLaw := by
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  have hm : Measurable (fun ω ↦ (witnessX 0 ω, witnessY 0 ω)) :=
    (measurable_witness_coord (Sum.inl 0) measurable_fst 0).prodMk
      (measurable_witness_coord (Sum.inr 0) measurable_snd 0)
  rw [witnessInitLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr this

private lemma witnessInitLaw_variance_eq :
    (∫ p, ‖p.1 - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ∂witnessInitLaw) +
      ∫ p, ‖p.2 - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ∂witnessInitLaw = 2 := by
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  have hm : Measurable (fun ω ↦ (witnessX 0 ω, witnessY 0 ω)) :=
    (measurable_witness_coord (Sum.inl 0) measurable_fst 0).prodMk
      (measurable_witness_coord (Sum.inr 0) measurable_snd 0)
  have hf1 : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        ‖p.1 - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2) witnessInitLaw :=
    ((continuous_fst.sub continuous_const).norm.pow 2).aestronglyMeasurable
  have hf2 : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        ‖p.2 - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2) witnessInitLaw :=
    ((continuous_snd.sub continuous_const).norm.pow 2).aestronglyMeasurable
  have h1 : ∫ p, ‖p.1 - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ∂witnessInitLaw =
      varianceX witnessMeasure 0 witnessX 0 := by
    rw [witnessInitLaw_def] at hf1 ⊢
    rw [integral_map hm.aemeasurable hf1, varianceX_apply]
  have h2 : ∫ p, ‖p.2 - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ∂witnessInitLaw =
      varianceY witnessMeasure 0 witnessY 0 := by
    rw [witnessInitLaw_def] at hf2 ⊢
    rw [integral_map hm.aemeasurable hf2, varianceY_apply]
  rw [h1, h2, ← variance_apply, variance_witness_zero]

private lemma witnessInitLaw_mollifier_pos (r : ℝ) (hr : 0 < r)
    (yB : EuclideanSpace ℝ (Fin 1)) :
    0 < ∫ p, mollifier r 0 yB p.1 p.2 ∂witnessInitLaw := by
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  have hm : Measurable (fun ω ↦ (witnessX 0 ω, witnessY 0 ω)) :=
    (measurable_witness_coord (Sum.inl 0) measurable_fst 0).prodMk
      (measurable_witness_coord (Sum.inr 0) measurable_snd 0)
  rw [witnessInitLaw_def, integral_map hm.aemeasurable
    (continuous_mollifier r 0 yB).aestronglyMeasurable]
  exact integral_mollifier_witness_pos r hr yB

/-- Global convergence theorem (`global_convergence_minmax_cbo`) instantiated on the
nonconvex-nonconcave nondifferentiable objective `witnessObj` and Gaussian initial law
`witnessInitLaw` at accuracy `ε = 1 / 2`: for all sufficiently large `α` and `β`, every
`IsMeanFieldCBO` solution starting from `witnessInitLaw` contracts exponentially to
`V(T_*) = 1 / 2`. -/
theorem global_convergence_witness_law.{u} :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, α₀ ≤ α → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
        {P : Measure Ω} {B : (Fin 1 ⊕ Fin 1) → ℝ≥0 → Ω → ℝ}
        {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)},
        IsMeanFieldCBO ℱ P B witnessObj 1 (1 / 2) α β X Y →
        P.map (fun ω ↦ (X 0 ω, Y 0 ω)) = witnessInitLaw →
        ∃ TStar : ℝ≥0, 0 < TStar ∧
          (TStar : ℝ) ≤ convergenceHorizon 1 (1 / 2) (variance P 0 0 X Y 0) (1 / 2) ∧
          (∀ t ≤ TStar, variance P 0 0 X Y t ≤
            variance P 0 0 X Y 0 *
              Real.exp (-((2 * (1 : ℝ) - (1 / 2 : ℝ) ^ 2) / 2) * (t : ℝ))) ∧
          variance P 0 0 X Y TStar = 1 / 2 := by
  have : IsProbabilityMeasure witnessInitLaw := isProbabilityMeasure_witnessInitLaw
  obtain ⟨hlam, hsig, hgap, hcBar1⟩ := witness_params_ok
  exact global_convergence_minmax_cbo.{u} isMinMaxLandscape_witnessObj hlam hsig hgap hcBar1
    (by norm_num : (0 : ℝ) < 1 / 2) witnessInitLaw
    (by rw [witnessInitLaw_variance_eq]; norm_num)
    fun r hr yB _ ↦ witnessInitLaw_mollifier_pos r hr yB

/-- Concrete joint intended-domain witness verifying that `global_convergence_minmax_cbo` and
`IsMeanFieldCBO` are simultaneously inhabited on the nonconvex-nonconcave nondifferentiable
objective `witnessObj` and the explicit geometric Brownian motion `(witnessX, witnessY)`. -/
theorem global_convergence_witness :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, α₀ ≤ α → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ TStar : ℝ≥0, 0 < TStar ∧
        (TStar : ℝ) ≤ convergenceHorizon 1 (1 / 2) 2 (1 / 2) ∧
        (∀ t ≤ TStar, variance witnessMeasure 0 0 witnessX witnessY t ≤
          2 * Real.exp (-((2 * (1 : ℝ) - (1 / 2 : ℝ) ^ 2) / 2) * (t : ℝ))) ∧
        variance witnessMeasure 0 0 witnessX witnessY TStar = 1 / 2 := by
  obtain ⟨α₀, hα₀, hmain⟩ := global_convergence_witness_law.{0}
  refine ⟨α₀, hα₀, fun α hα ↦ ?_⟩
  obtain ⟨β₀, hβ₀, hsub⟩ := hmain α hα
  refine ⟨β₀, hβ₀, fun β hβ ↦ ?_⟩
  simpa only [variance_witness_zero] using hsub β hβ (isMeanFieldCBO_witness α β) rfl

end ProbabilityWitness

end Papers.arxiv_2407_17373

end
