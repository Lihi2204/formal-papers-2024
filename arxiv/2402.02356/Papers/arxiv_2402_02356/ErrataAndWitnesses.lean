/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuanghua Liu, Bryan Kian Hsiang Low,
   "Decentralized Sum-of-Nonconvex Optimization", arXiv:2402.02356v1,
   https://arxiv.org/abs/2402.02356v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2402_02356.Defs
public import Papers.arxiv_2402_02356.FastMix
public import Papers.arxiv_2402_02356.PMGTSVRG
public import Papers.arxiv_2402_02356.PMGTKatyushaXTheorem
public import Papers.arxiv_2402_02356.GeneralConvex

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Domain Witnesses and Genuine-Carrier Errata Counterexamples (`arXiv:2402.02356v1`)

Joint non-degenerate domain witnesses for `ProblemSpec` and `GeneralConvexSpec` on
`EuclideanSpace ℝ (Fin 2)` (`m = 2`, `n = 2`, strictly nonconvex components with `0 < ℓ₁ < ℓ₂`,
heterogeneous agents, nonzero convex regularizer `ψ`, and `Matrix.IsGossipMixing` weight matrix),
instantiation witnesses for the main theorems, and compiling genuine-carrier counterexamples for all
verified source discrepancies.

## Main declarations

* `witnessProblemSpec`, `witnessProblemSpec_properties`: joint non-degenerate `ProblemSpec` on
  `EuclideanSpace ℝ (Fin 2)` (`m = 2, n = 2`, `ℓ₁ = 2 < 3 = ℓ₂`, `σf = 3 / 4`, `σψ = 1`).
* `witnessProblemSpecZeroF`: joint non-degenerate `ProblemSpec` with `σf = 0, σψ = 1`.
* `witness_pmgt_svrg`, `witness_pmgt_svrg_zeroF`, `witness_centralized_svrg`: non-degenerate
  instantiation witnesses of `theorem_strong_SVRG` and `centralized_svrg_minibatch_theorem`.
* `witness_pmgt_katyushaX`, `witness_pmgt_katyushaX_zeroF`, `witness_pmgt_katyushaX_complexity`,
  `witness_pmgt_katyushaX_complexity_zeroF`: non-degenerate instantiation witnesses of
  `theorem_strong_convex` and `corollary_strong_complexity`.
* `witnessGeneralConvexSpec`, `witnessGeneralConvexSpec_properties`, `witness_pmgt_general_convex`,
  `witness_pmgt_general_convex_zero_init`: joint non-degenerate `σf = 0, σψ = 0`
  `GeneralConvexSpec` witness (`x* = (2, 1) ≠ 0`) and instantiations of `theorem_general_convex`
  and `theorem_general_convex_zero_init`.
* `counterexample_smooth_bound_off_consensus`, `counterexample_decentral_grad_off_consensus`:
  falsification of off-consensus `ℓ₁ * ℓ₂` gradient-difference bounds (`appendix.tex:407-409`).
* `counterexample_sigma_f_zero_inner`: falsification of the `σ_f` denominator step in
  `inner_lemma_2` (`appendix.tex:353, 400`) when `σ_f = 0 < σ_f + σ_ψ`.
* `counterexample_geom_p_one`: failure of `(p / (1 - p))` (`appendix.tex:17`) at `p = 1` (`t₀ = 1`).
* `counterexample_outer_recur_factor`: falsification of the `J * b` intermediate bound in
  `outer_recur` (`appendix.tex:994-1000`), repaired to `10 * J * b`.
* `counterexample_strong_convex_iterate_bound`: falsification of `(128 L / σ)` and
  `(1750 L / (σ τ⁴))` iterate bounds (`main.tex:642, 647`) when `σ_ψ ≫ L`.
* `counterexample_centralized_svrg_smooth_only`: falsification of `f(y^0) - f(x*)` in place of
  `F(y^0) - F(x*)` in centralized SVRG (`appendix.tex:1157`).
* `counterexample_general_convex_log_and_tikhonov`: negative unguarded `log` when
  `F(ȳ^0) - F(x*) < ε` and degeneracy of unguarded `ε / ‖x*‖²` (`appendix.tex:1402`).
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

public section

namespace Papers.arxiv_2402_02356

section QuadraticHelpers

private def quad2 (a b c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (a / 2) * x 0 ^ 2 + (b / 2) * x 1 ^ 2 + c₀ * x 0 + c₁ * x 1

private def quad2Grad (a b c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then a * x 0 + c₀ else b * x 1 + c₁

private lemma quad2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma quad2_taylor (a b c₀ c₁ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    quad2 a b c₀ c₁ x - quad2 a b c₀ c₁ y - ⟪quad2Grad a b c₀ c₁ y, x - y⟫ =
      (a / 2) * (x 0 - y 0) ^ 2 + (b / 2) * (x 1 - y 1) ^ 2 := by
  simp only [quad2, quad2Grad, PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, RCLike.inner_apply, conj_trivial]
  ring

private lemma hasFDerivAt_quad2 (a b c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (quad2 a b c₀ c₁) (innerSL ℝ (quad2Grad a b c₀ c₁ x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have heq : (fun h : EuclideanSpace ℝ (Fin 2) ↦
      quad2 a b c₀ c₁ (x + h) - quad2 a b c₀ c₁ x -
        (innerSL ℝ (quad2Grad a b c₀ c₁ x)) h) =
      fun h ↦ (a / 2) * h 0 ^ 2 + (b / 2) * h 1 ^ 2 := by
    ext h
    simpa [add_sub_cancel_left] using quad2_taylor a b c₀ c₁ (x + h) x
  rw [heq]
  have hbound : ∀ h : EuclideanSpace ℝ (Fin 2),
      ‖(a / 2) * h 0 ^ 2 + (b / 2) * h 1 ^ 2‖ ≤
        ((|a| + |b|) / 2) * ‖‖h‖ * ‖h‖‖ := fun h ↦ by
    have hnsq := quad2_norm_sq h
    have h0 : h 0 ^ 2 ≤ ‖h‖ ^ 2 := by linarith [sq_nonneg (h 1)]
    have h1 : h 1 ^ 2 ≤ ‖h‖ ^ 2 := by linarith [sq_nonneg (h 0)]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (norm_nonneg h) (norm_nonneg h))]
    calc |(a / 2) * h 0 ^ 2 + (b / 2) * h 1 ^ 2|
        ≤ |(a / 2) * h 0 ^ 2| + |(b / 2) * h 1 ^ 2| := abs_add_le _ _
      _ = (|a| / 2) * h 0 ^ 2 + (|b| / 2) * h 1 ^ 2 := by
          simp [abs_mul, abs_div, abs_of_nonneg (sq_nonneg (h 0)),
            abs_of_nonneg (sq_nonneg (h 1))]
      _ ≤ (|a| / 2) * ‖h‖ ^ 2 + (|b| / 2) * ‖h‖ ^ 2 := by gcongr
      _ = ((|a| + |b|) / 2) * (‖h‖ * ‖h‖) := by ring
  have ho2 : (fun h : EuclideanSpace ℝ (Fin 2) ↦ ‖h‖ * ‖h‖) =o[𝓝 0]
      (fun h : EuclideanSpace ℝ (Fin 2) ↦ h) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hc] with h hh
    have hlt : ‖h‖ < c := by simpa [Metric.mem_ball, dist_zero_right] using hh
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg h) (norm_nonneg h))]
    exact mul_le_mul_of_nonneg_right hlt.le (norm_nonneg h)
  have hBigO : (fun h : EuclideanSpace ℝ (Fin 2) ↦ (a / 2) * h 0 ^ 2 + (b / 2) * h 1 ^ 2) =O[𝓝 0]
      (fun h ↦ ‖h‖ * ‖h‖) :=
    Asymptotics.IsBigO.of_bound ((|a| + |b|) / 2) (Eventually.of_forall hbound)
  exact hBigO.trans_isLittleO ho2

private lemma continuous_quad2 (a b c₀ c₁ : ℝ) : Continuous (quad2 a b c₀ c₁) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasFDerivAt_quad2 a b c₀ c₁ x).continuousAt

private lemma isLowerUpperSmooth_quad2 {ℓ₁ ℓ₂ a b c₀ c₁ : ℝ} (h1 : 0 ≤ ℓ₁) (h2 : 0 ≤ ℓ₂)
    (ha_low : -ℓ₂ ≤ a) (ha_upp : a ≤ ℓ₁) (hb_low : -ℓ₂ ≤ b) (hb_upp : b ≤ ℓ₁) :
    IsLowerUpperSmooth ℓ₁ ℓ₂ (quad2 a b c₀ c₁) (quad2Grad a b c₀ c₁) := by
  refine ⟨h1, h2, hasFDerivAt_quad2 a b c₀ c₁, fun x y ↦ ?_⟩
  rw [quad2_taylor, quad2_norm_sq]
  simp only [PiLp.sub_apply]
  have hx0 : 0 ≤ (x 0 - y 0) ^ 2 := sq_nonneg _
  have hx1 : 0 ≤ (x 1 - y 1) ^ 2 := sq_nonneg _
  exact ⟨by nlinarith, by nlinarith⟩

private lemma hasLipschitzGrad_quad2 {L a b c₀ c₁ : ℝ} (hL : 0 ≤ L)
    (ha : |a| ≤ L) (hb : |b| ≤ L) :
    TauCeti.HasLipschitzGrad L (quad2 a b c₀ c₁) (quad2Grad a b c₀ c₁) := by
  refine ⟨hL, hasFDerivAt_quad2 a b c₀ c₁, fun x y ↦ ?_⟩
  have hdg : ‖quad2Grad a b c₀ c₁ x - quad2Grad a b c₀ c₁ y‖ ^ 2 =
      a ^ 2 * (x 0 - y 0) ^ 2 + b ^ 2 * (x 1 - y 1) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [quad2Grad, PiLp.sub_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
      Real.norm_eq_abs, sq_abs]
    ring
  have ha2 : a ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hL])
  have hb2 : b ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hL])
  have hsq : ‖quad2Grad a b c₀ c₁ x - quad2Grad a b c₀ c₁ y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
    rw [hdg, mul_pow, quad2_norm_sq]
    simp only [PiLp.sub_apply]
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  exact le_of_sq_le_sq hsq (mul_nonneg hL (norm_nonneg _))

private lemma strongConvexOn_quad2 {σ a b c₀ c₁ : ℝ} (ha : σ ≤ a) (hb : σ ≤ b) :
    StrongConvexOn univ σ (quad2 a b c₀ c₁) := by
  refine ⟨convex_univ, fun x _ y _ t₀ t₁ ht₀ ht₁ hsum ↦ ?_⟩
  have hnsq := quad2_norm_sq (x - y)
  simp only [quad2, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hnsq]
  have ht : t₀ = 1 - t₁ := by linarith
  subst ht
  have hid : (1 - t₁) * ((a / 2) * x 0 ^ 2 + (b / 2) * x 1 ^ 2 + c₀ * x 0 + c₁ * x 1) +
      t₁ * ((a / 2) * y 0 ^ 2 + (b / 2) * y 1 ^ 2 + c₀ * y 0 + c₁ * y 1) -
      ((a / 2) * ((1 - t₁) * x 0 + t₁ * y 0) ^ 2 +
        (b / 2) * ((1 - t₁) * x 1 + t₁ * y 1) ^ 2 +
        c₀ * ((1 - t₁) * x 0 + t₁ * y 0) + c₁ * ((1 - t₁) * x 1 + t₁ * y 1)) -
      (σ / 2) * (1 - t₁) * t₁ * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) =
      (1 - t₁) * t₁ * (((a - σ) / 2) * (x 0 - y 0) ^ 2 +
        ((b - σ) / 2) * (x 1 - y 1) ^ 2) := by ring
  have hnn : 0 ≤ (1 - t₁) * t₁ *
      (((a - σ) / 2) * (x 0 - y 0) ^ 2 + ((b - σ) / 2) * (x 1 - y 1) ^ 2) := by
    have ha' : 0 ≤ (a - σ) / 2 := by linarith
    have hb' : 0 ≤ (b - σ) / 2 := by linarith
    positivity
  linarith

private def vec2 (x₀ x₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then x₀ else x₁

@[simp] private lemma vec2_zero (x₀ x₁ : ℝ) : vec2 x₀ x₁ 0 = x₀ := rfl
@[simp] private lemma vec2_one (x₀ x₁ : ℝ) : vec2 x₀ x₁ 1 = x₁ := rfl

end QuadraticHelpers

section DomainWitnesses

/-- Joint non-degenerate `ProblemSpec` on `EuclideanSpace ℝ (Fin 2)` with `m = 2, n = 2`,
strictly nonconvex component `f_{0,0}`, asymmetric `ℓ₁ = 2 < 3 = ℓ₂`, heterogeneous agents
(`localGrad P 0 ≠ localGrad P 1`), `σf = 3 / 4`, `σψ = 1`, and `Matrix.IsGossipMixing` `W`. -/
def witnessProblemSpec : ProblemSpec (EuclideanSpace ℝ (Fin 2)) 2 2 :=
  let fc : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i j ↦ match i, j with
    | 0, 0 => quad2 1 (-3) 1 0 | 0, 1 => quad2 1 2 1 0
    | 1, 0 => quad2 1 2 (-1) 0 | 1, 1 => quad2 1 2 (-1) 0
  let gc : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i j ↦
    match i, j with
    | 0, 0 => quad2Grad 1 (-3) 1 0 | 0, 1 => quad2Grad 1 2 1 0
    | 1, 0 => quad2Grad 1 2 (-1) 0 | 1, 1 => quad2Grad 1 2 (-1) 0
  { hm := by norm_num, hn := by norm_num, fComp := fc, gComp := gc, ψ := quad2 1 1 0 0,
    L := 1, ℓ₁ := 2, ℓ₂ := 3, σf := 3 / 4, σψ := 1,
    hL_pos := by norm_num, hℓ₁_nonneg := by norm_num, hℓ₁_le_ℓ₂ := by norm_num,
    hℓ₂_pos := by norm_num, hσf_nonneg := by norm_num, hσψ_nonneg := by norm_num,
    hσ_pos := by norm_num,
    hcomp_smooth := fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        exact isLowerUpperSmooth_quad2 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hf_smooth := by
      have hf_eq : (fun x ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, (2 : ℝ)⁻¹ * ∑ j : Fin 2, fc i j x) =
          quad2 1 (3 / 4) 0 0 := by ext x; simp [fc, Fin.sum_univ_two, quad2]; ring
      have hg_eq : (fun x ↦ (2 : ℝ)⁻¹ • ∑ i : Fin 2, (2 : ℝ)⁻¹ • ∑ j : Fin 2, gc i j x) =
          quad2Grad 1 (3 / 4) 0 0 := by
        ext x i; fin_cases i <;> simp [gc, Fin.sum_univ_two, quad2Grad] <;> ring
      simp only [Nat.cast_ofNat]; rw [hf_eq, hg_eq]
      exact hasLipschitzGrad_quad2 (by norm_num) (by norm_num) (by norm_num),
    hf_strong := by
      have hf_eq : (fun x ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, (2 : ℝ)⁻¹ * ∑ j : Fin 2, fc i j x) =
          quad2 1 (3 / 4) 0 0 := by ext x; simp [fc, Fin.sum_univ_two, quad2]; ring
      simp only [Nat.cast_ofNat]; rw [hf_eq]
      exact strongConvexOn_quad2 (by norm_num) (by norm_num),
    hψ_strong := strongConvexOn_quad2 (by norm_num) (by norm_num),
    hψ_cont := continuous_quad2 1 1 0 0,
    W := Matrix.of fun i j : Fin 2 ↦ if i = j then (4 / 5 : ℝ) else 1 / 5,
    hW_gm := Matrix.isGossipMixing_finTwo_witness.1 }

/-- Non-degeneracy verification for `witnessProblemSpec`: `ℓ₁ < ℓ₂`, `f_{0,0}` is strictly
nonconvex, agents are heterogeneous (`localGrad P 0 ≠ localGrad P 1`), `σf, σψ > 0`, and
`0` is the unique minimizer of `compObj witnessProblemSpec`. -/
theorem witnessProblemSpec_properties :
    witnessProblemSpec.ℓ₁ < witnessProblemSpec.ℓ₂ ∧
      ¬ ConvexOn ℝ univ (witnessProblemSpec.fComp 0 0) ∧
      localGrad witnessProblemSpec 0 ≠ localGrad witnessProblemSpec 1 ∧
      0 < witnessProblemSpec.σf ∧
      0 < witnessProblemSpec.σψ ∧
      totalStrong witnessProblemSpec = 7 / 4 ∧
      IsMinOn (compObj witnessProblemSpec) univ 0 := by
  refine ⟨by norm_num [witnessProblemSpec], ?_, ?_, by norm_num [witnessProblemSpec],
    by norm_num [witnessProblemSpec], by simp [totalStrong_def, witnessProblemSpec]; norm_num, ?_⟩
  · intro hconv
    have hm := hconv.2 (mem_univ (vec2 0 1)) (mem_univ (vec2 0 (-1)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • vec2 0 1 + (1 / 2 : ℝ) • vec2 0 (-1) = vec2 0 0 := by
      ext i; fin_cases i <;> simp
    rw [hmid] at hm
    simp only [witnessProblemSpec, quad2, smul_eq_mul, vec2_zero, vec2_one] at hm; norm_num at hm
  · intro hgrad
    have h0 := congrFun (congrArg (fun g ↦ (g 0 : Fin 2 → ℝ)) hgrad) 0
    simp only [localGrad_def, witnessProblemSpec, Fin.sum_univ_two, PiLp.smul_apply,
      PiLp.add_apply, quad2Grad, Fin.isValue, ↓reduceIte, smul_eq_mul] at h0; norm_num at h0
  · intro x _
    have h0 : compObj witnessProblemSpec 0 = 0 := by
      simp [compObj_def, globalSmooth_def, witnessProblemSpec, Fin.sum_univ_two, quad2]
    have hx : compObj witnessProblemSpec x = x 0 ^ 2 + (7 / 8 : ℝ) * x 1 ^ 2 := by
      simp [compObj_def, globalSmooth_def, witnessProblemSpec, Fin.sum_univ_two, quad2]; ring
    change compObj witnessProblemSpec 0 ≤ compObj witnessProblemSpec x
    rw [h0, hx]; positivity

/-- Joint non-degenerate `ProblemSpec` with `σf = 0` and `σψ = 1` (`0 < σf + σψ`),
confirming admissibility of `σ_f = 0` under the standing assumptions (`main.tex:405-406`). -/
def witnessProblemSpecZeroF : ProblemSpec (EuclideanSpace ℝ (Fin 2)) 2 2 :=
  let fc : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i j ↦ match i, j with
    | 0, 0 => quad2 1 (-3) 0 0 | _, _ => quad2 1 1 0 0
  let gc : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i j ↦
    match i, j with
    | 0, 0 => quad2Grad 1 (-3) 0 0 | _, _ => quad2Grad 1 1 0 0
  { hm := by norm_num, hn := by norm_num, fComp := fc, gComp := gc, ψ := quad2 1 1 0 0,
    L := 1, ℓ₁ := 1, ℓ₂ := 3, σf := 0, σψ := 1,
    hL_pos := by norm_num, hℓ₁_nonneg := by norm_num, hℓ₁_le_ℓ₂ := by norm_num,
    hℓ₂_pos := by norm_num, hσf_nonneg := by norm_num, hσψ_nonneg := by norm_num,
    hσ_pos := by norm_num,
    hcomp_smooth := fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        exact isLowerUpperSmooth_quad2 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hf_smooth := by
      have hf_eq : (fun x ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, (2 : ℝ)⁻¹ * ∑ j : Fin 2, fc i j x) =
          quad2 1 0 0 0 := by ext x; simp [fc, Fin.sum_univ_two, quad2]; ring
      have hg_eq : (fun x ↦ (2 : ℝ)⁻¹ • ∑ i : Fin 2, (2 : ℝ)⁻¹ • ∑ j : Fin 2, gc i j x) =
          quad2Grad 1 0 0 0 := by
        ext x i; fin_cases i <;> simp [gc, Fin.sum_univ_two, quad2Grad] <;> ring
      simp only [Nat.cast_ofNat]; rw [hf_eq, hg_eq]
      exact hasLipschitzGrad_quad2 (by norm_num) (by norm_num) (by norm_num),
    hf_strong := by
      have hf_eq : (fun x ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, (2 : ℝ)⁻¹ * ∑ j : Fin 2, fc i j x) =
          quad2 1 0 0 0 := by ext x; simp [fc, Fin.sum_univ_two, quad2]; ring
      simp only [Nat.cast_ofNat]; rw [hf_eq]
      exact strongConvexOn_quad2 (by norm_num) (by norm_num),
    hψ_strong := strongConvexOn_quad2 (by norm_num) (by norm_num),
    hψ_cont := continuous_quad2 1 1 0 0,
    W := Matrix.of fun i j : Fin 2 ↦ if i = j then (4 / 5 : ℝ) else 1 / 5,
    hW_gm := Matrix.isGossipMixing_finTwo_witness.1 }

/-- Joint non-degenerate `GeneralConvexSpec` on `EuclideanSpace ℝ (Fin 2)` with `m = 2, n = 2`,
strictly nonconvex component `f_{0,0}`, asymmetric `ℓ₁ = 1 < 3 = ℓ₂`, heterogeneous agents,
nonzero convex non-strongly-convex regularizer `ψ(x) = (1 / 2) x₁² - x₁`, `σf = 0`, `σψ = 0`,
and `Matrix.IsGossipMixing` `W`, attaining its global minimum at `x* = (2, 1) ≠ 0`. -/
def witnessGeneralConvexSpec : GeneralConvexSpec (EuclideanSpace ℝ (Fin 2)) 2 2 :=
  let fc : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i j ↦ match i, j with
    | 0, 0 => quad2 1 (-3) (-1) 0 | 0, 1 => quad2 1 1 (-1) 0
    | 1, 0 => quad2 1 1 (-3) 0 | 1, 1 => quad2 1 1 (-3) 0
  let gc : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i j ↦
    match i, j with
    | 0, 0 => quad2Grad 1 (-3) (-1) 0 | 0, 1 => quad2Grad 1 1 (-1) 0
    | 1, 0 => quad2Grad 1 1 (-3) 0 | 1, 1 => quad2Grad 1 1 (-3) 0
  { hm := by norm_num, hn := by norm_num, fComp := fc, gComp := gc, ψ := quad2 0 1 0 (-1),
    L := 1, ℓ₁ := 1, ℓ₂ := 3, σf := 0, σψ := 0,
    hL_pos := by norm_num, hℓ₁_nonneg := by norm_num, hℓ₁_le_ℓ₂ := by norm_num,
    hℓ₂_pos := by norm_num, hσf_nonneg := by norm_num, hσψ_nonneg := by norm_num,
    hcomp_smooth := fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        exact isLowerUpperSmooth_quad2 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hf_smooth := by
      have hf_eq : (fun x ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, (2 : ℝ)⁻¹ * ∑ j : Fin 2, fc i j x) =
          quad2 1 0 (-2) 0 := by ext x; simp [fc, Fin.sum_univ_two, quad2]; ring
      have hg_eq : (fun x ↦ (2 : ℝ)⁻¹ • ∑ i : Fin 2, (2 : ℝ)⁻¹ • ∑ j : Fin 2, gc i j x) =
          quad2Grad 1 0 (-2) 0 := by
        ext x i; fin_cases i <;> simp [gc, Fin.sum_univ_two, quad2Grad] <;> ring
      simp only [Nat.cast_ofNat]; rw [hf_eq, hg_eq]
      exact hasLipschitzGrad_quad2 (by norm_num) (by norm_num) (by norm_num),
    hf_strong := by
      have hf_eq : (fun x ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, (2 : ℝ)⁻¹ * ∑ j : Fin 2, fc i j x) =
          quad2 1 0 (-2) 0 := by ext x; simp [fc, Fin.sum_univ_two, quad2]; ring
      simp only [Nat.cast_ofNat]; rw [hf_eq]
      exact strongConvexOn_quad2 (by norm_num) (by norm_num),
    hψ_strong := strongConvexOn_quad2 (by norm_num) (by norm_num),
    hψ_cont := continuous_quad2 0 1 0 (-1),
    W := Matrix.of fun i j : Fin 2 ↦ if i = j then (4 / 5 : ℝ) else 1 / 5,
    hW_gm := Matrix.isGossipMixing_finTwo_witness.1 }

/-- Non-degeneracy verification for `witnessGeneralConvexSpec`: `σf = 0`, `σψ = 0`, `ℓ₁ < ℓ₂`,
`f_{0,0}` is strictly nonconvex, agents are heterogeneous, neither `generalSmooth` nor `ψ` is
strongly convex for any `c > 0`, and `x* = (2, 1) ≠ 0` minimizes `generalCompObj`. -/
theorem witnessGeneralConvexSpec_properties :
    let P := witnessGeneralConvexSpec
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    P.σf = 0 ∧ P.σψ = 0 ∧
      P.ℓ₁ < P.ℓ₂ ∧
      ¬ ConvexOn ℝ univ (P.fComp 0 0) ∧
      (fun x ↦ (2 : ℝ)⁻¹ • ∑ j : Fin 2, P.gComp 0 j x) ≠
        (fun x ↦ (2 : ℝ)⁻¹ • ∑ j : Fin 2, P.gComp 1 j x) ∧
      (∀ c : ℝ, 0 < c → ¬ StrongConvexOn univ c (generalSmooth P)) ∧
      (∀ c : ℝ, 0 < c → ¬ StrongConvexOn univ c P.ψ) ∧
      xStar ≠ 0 ∧
      IsMinOn (generalCompObj P) univ xStar := by
  intro P xStar
  refine ⟨rfl, rfl, by norm_num [P, witnessGeneralConvexSpec], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hconv
    have hm := hconv.2 (mem_univ (vec2 0 1)) (mem_univ (vec2 0 (-1)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • vec2 0 1 + (1 / 2 : ℝ) • vec2 0 (-1) = vec2 0 0 := by
      ext i; fin_cases i <;> simp
    rw [hmid] at hm
    simp only [P, witnessGeneralConvexSpec, quad2, smul_eq_mul, vec2_zero, vec2_one] at hm
    norm_num at hm
  · intro hgrad
    have h0 := congrFun (congrArg (fun g ↦ (g 0 : Fin 2 → ℝ)) hgrad) 0
    simp only [P, witnessGeneralConvexSpec, Fin.sum_univ_two, PiLp.smul_apply,
      PiLp.add_apply, quad2Grad, Fin.isValue, ↓reduceIte, smul_eq_mul] at h0
    norm_num at h0
  · intro c hc hstrong
    have hm := hstrong.2 (mem_univ (vec2 0 1)) (mem_univ (vec2 0 (-1)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • vec2 0 1 + (1 / 2 : ℝ) • vec2 0 (-1) = vec2 0 0 := by
      ext i; fin_cases i <;> simp
    have hnsq : ‖vec2 0 1 - vec2 0 (-1)‖ ^ 2 = 4 := by
      rw [quad2_norm_sq]; simp [vec2_zero, vec2_one]; norm_num
    rw [hmid] at hm
    simp only [generalSmooth_def, P, witnessGeneralConvexSpec, Fin.sum_univ_two,
      quad2, smul_eq_mul, vec2_zero, vec2_one, hnsq] at hm
    linarith
  · intro c hc hstrong
    have hm := hstrong.2 (mem_univ (vec2 1 0)) (mem_univ (vec2 (-1) 0))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • vec2 1 0 + (1 / 2 : ℝ) • vec2 (-1) 0 = vec2 0 0 := by
      ext i; fin_cases i <;> simp
    have hnsq : ‖vec2 1 0 - vec2 (-1) 0‖ ^ 2 = 4 := by
      rw [quad2_norm_sq]; simp [vec2_zero, vec2_one]; norm_num
    rw [hmid] at hm
    simp only [P, witnessGeneralConvexSpec, quad2, smul_eq_mul, vec2_zero, vec2_one, hnsq] at hm
    linarith
  · intro hx
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx
    simp [xStar] at h0
  · intro x _
    have hx0 : generalCompObj P xStar = -(5 / 2 : ℝ) := by
      simp only [generalCompObj_def, generalSmooth_def, P, witnessGeneralConvexSpec,
        Fin.sum_univ_two, quad2, xStar]
      norm_num
    have hx : generalCompObj P x =
        -(5 / 2 : ℝ) + (1 / 2 : ℝ) * (x 0 - 2) ^ 2 + (1 / 2 : ℝ) * (x 1 - 1) ^ 2 := by
      simp only [generalCompObj_def, generalSmooth_def, P, witnessGeneralConvexSpec,
        Fin.sum_univ_two, quad2]
      ring
    change generalCompObj P xStar ≤ generalCompObj P x
    rw [hx0, hx]
    linarith [sq_nonneg (x 0 - 2), sq_nonneg (x 1 - 1)]

/-- Joint non-degenerate `GeneralConvexSpec` (`m = 2, n = 2`, strictly nonconvex `f_{0,0}`,
heterogeneous agents, `ℓ₁ = 1 < 3 = ℓ₂`, `σf = 0, σψ = 0`) attaining its global minimum
at `x* = 0`, used to witness `log < 0` and `0 / 0` degeneracy in `appendix.tex:1402-1410`. -/
def zeroMinGeneralConvexSpec : GeneralConvexSpec (EuclideanSpace ℝ (Fin 2)) 2 2 :=
  let fc : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i j ↦ match i, j with
    | 0, 0 => quad2 1 (-3) 0 0 | _, _ => quad2 1 1 0 0
  let gc : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i j ↦
    match i, j with
    | 0, 0 => quad2Grad 1 (-3) 0 0 | _, _ => quad2Grad 1 1 0 0
  { hm := by norm_num, hn := by norm_num, fComp := fc, gComp := gc, ψ := quad2 0 1 0 0,
    L := 1, ℓ₁ := 1, ℓ₂ := 3, σf := 0, σψ := 0,
    hL_pos := by norm_num, hℓ₁_nonneg := by norm_num, hℓ₁_le_ℓ₂ := by norm_num,
    hℓ₂_pos := by norm_num, hσf_nonneg := by norm_num, hσψ_nonneg := by norm_num,
    hcomp_smooth := fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        exact isLowerUpperSmooth_quad2 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hf_smooth := by
      have hf_eq : (fun x ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, (2 : ℝ)⁻¹ * ∑ j : Fin 2, fc i j x) =
          quad2 1 0 0 0 := by ext x; simp [fc, Fin.sum_univ_two, quad2]; ring
      have hg_eq : (fun x ↦ (2 : ℝ)⁻¹ • ∑ i : Fin 2, (2 : ℝ)⁻¹ • ∑ j : Fin 2, gc i j x) =
          quad2Grad 1 0 0 0 := by
        ext x i; fin_cases i <;> simp [gc, Fin.sum_univ_two, quad2Grad] <;> ring
      simp only [Nat.cast_ofNat]; rw [hf_eq, hg_eq]
      exact hasLipschitzGrad_quad2 (by norm_num) (by norm_num) (by norm_num),
    hf_strong := by
      have hf_eq : (fun x ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, (2 : ℝ)⁻¹ * ∑ j : Fin 2, fc i j x) =
          quad2 1 0 0 0 := by ext x; simp [fc, Fin.sum_univ_two, quad2]; ring
      simp only [Nat.cast_ofNat]; rw [hf_eq]
      exact strongConvexOn_quad2 (by norm_num) (by norm_num),
    hψ_strong := strongConvexOn_quad2 (by norm_num) (by norm_num),
    hψ_cont := continuous_quad2 0 1 0 0,
    W := Matrix.of fun i j : Fin 2 ↦ if i = j then (4 / 5 : ℝ) else 1 / 5,
    hW_gm := Matrix.isGossipMixing_finTwo_witness.1 }

end DomainWitnesses

section ErrataCounterexamples

/-- **Counterexample 1a (`appendix.tex:208, 407-409, 444-451, 638-643, 668, 1238`)**:
Without convexity of individual components `f_{i,j}`, `IsLowerUpperSmooth` with `ℓ₁ < ℓ₂`
does NOT imply `‖gComp i j x - gComp i j y‖² ≤ ℓ₁ * ℓ₂ * ‖x - y‖²`. On `witnessProblemSpec`
(`ℓ₁ = 2, ℓ₂ = 3`), `‖gComp 0 0 (0, 1) - gComp 0 0 (0, 0)‖² = 9 > 6`. -/
theorem counterexample_smooth_bound_off_consensus :
    let P := witnessProblemSpec
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let y : EuclideanSpace ℝ (Fin 2) := 0
    P.ℓ₁ * P.ℓ₂ * ‖x - y‖ ^ 2 < ‖P.gComp 0 0 x - P.gComp 0 0 y‖ ^ 2 := by
  intro P x y
  have hnorm_xy : ‖x - y‖ ^ 2 = 1 := by rw [quad2_norm_sq]; simp [x, y]
  have hnorm_g : ‖P.gComp 0 0 x - P.gComp 0 0 y‖ ^ 2 = 9 := by
    rw [quad2_norm_sq]; simp [P, witnessProblemSpec, quad2Grad, x, y]; norm_num
  rw [hnorm_xy, hnorm_g]; norm_num [P, witnessProblemSpec]

/-- Genuine `3`-agent, `1`-component `ProblemSpec` (`ℓ₁ = 1, ℓ₂ = 2`, `f` convex) using
`Matrix.isGossipMixing_completeGraph_witness`, witnessing failure of `appendix.tex:407-409`. -/
def counterexampleDegradSpec : ProblemSpec (EuclideanSpace ℝ (Fin 2)) 3 1 :=
  let fc : Fin 3 → Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i _ ↦ match i with
    | 0 => quad2 1 (-2) 0 0 | _ => quad2 1 1 0 0
  let gc : Fin 3 → Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i _ ↦
    match i with
    | 0 => quad2Grad 1 (-2) 0 0 | _ => quad2Grad 1 1 0 0
  { hm := by norm_num, hn := by norm_num, fComp := fc, gComp := gc, ψ := quad2 1 1 0 0,
    L := 1, ℓ₁ := 1, ℓ₂ := 2, σf := 0, σψ := 1,
    hL_pos := by norm_num, hℓ₁_nonneg := by norm_num, hℓ₁_le_ℓ₂ := by norm_num,
    hℓ₂_pos := by norm_num, hσf_nonneg := by norm_num, hσψ_nonneg := by norm_num,
    hσ_pos := by norm_num,
    hcomp_smooth := fun i _ ↦ by
      fin_cases i <;>
        exact isLowerUpperSmooth_quad2 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hf_smooth := by
      have hf_eq : (fun x ↦ (3 : ℝ)⁻¹ * ∑ i : Fin 3, (1 : ℝ)⁻¹ * ∑ j : Fin 1, fc i j x) =
          quad2 1 0 0 0 := by ext x; simp [fc, Fin.sum_univ_three, quad2]; ring
      have hg_eq : (fun x ↦ (3 : ℝ)⁻¹ • ∑ i : Fin 3, (1 : ℝ)⁻¹ • ∑ j : Fin 1, gc i j x) =
          quad2Grad 1 0 0 0 := by
        ext x i; fin_cases i <;> simp [gc, Fin.sum_univ_three, quad2Grad] <;> ring
      simp only [Nat.cast_ofNat, Nat.cast_one]; rw [hf_eq, hg_eq]
      exact hasLipschitzGrad_quad2 (by norm_num) (by norm_num) (by norm_num),
    hf_strong := by
      have hf_eq : (fun x ↦ (3 : ℝ)⁻¹ * ∑ i : Fin 3, (1 : ℝ)⁻¹ * ∑ j : Fin 1, fc i j x) =
          quad2 1 0 0 0 := by ext x; simp [fc, Fin.sum_univ_three, quad2]; ring
      simp only [Nat.cast_ofNat, Nat.cast_one]; rw [hf_eq]
      exact strongConvexOn_quad2 (by norm_num) (by norm_num),
    hψ_strong := strongConvexOn_quad2 (by norm_num) (by norm_num),
    hψ_cont := continuous_quad2 1 1 0 0,
    W := Matrix.of fun i j : Fin 3 ↦ if i = j then (1 / 2 : ℝ) else 1 / 4,
    hW_gm := Matrix.isGossipMixing_completeGraph_witness }

/-- **Counterexample 1b (`appendix.tex:407-409`)**:
The intermediate claim `(1/m) ∑ i, ‖∇f_i(w̄) - ∇f_i(w_i)‖² ≤ (ℓ₁ ℓ₂ / m) ∑ i, ‖w_i - w̄‖²`
fails on `counterexampleDegradSpec` (`6 > 4` at `w = ((0, 2), (0, -1), (0, -1))`). -/
theorem counterexample_decentral_grad_off_consensus :
    let P := counterexampleDegradSpec
    let w : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 2], WithLp.toLp 2 ![0, -1], WithLp.toLp 2 ![0, -1]]
    let wBar : EuclideanSpace ℝ (Fin 2) := TauCeti.finiteMean ℝ w
    (P.ℓ₁ * P.ℓ₂ / 3) * ∑ i : Fin 3, ‖w i - wBar‖ ^ 2 <
      (3 : ℝ)⁻¹ * ∑ i : Fin 3, ‖localGrad P i wBar - localGrad P i (w i)‖ ^ 2 := by
  intro P w wBar
  have hwBar : wBar = 0 := by
    rw [show wBar = TauCeti.finiteMean ℝ w from rfl, TauCeti.finiteMean_eq_inv_smul_sum]
    ext j; fin_cases j <;> simp [w, Fin.sum_univ_three]; norm_num
  have hsum_w : ∑ i : Fin 3, ‖w i - wBar‖ ^ 2 = 6 := by
    rw [hwBar, Fin.sum_univ_three]; simp only [sub_zero, quad2_norm_sq, w]; norm_num
  have hsum_g : ∑ i : Fin 3, ‖localGrad P i wBar - localGrad P i (w i)‖ ^ 2 = 18 := by
    rw [hwBar, Fin.sum_univ_three]
    simp only [localGrad_def, P, counterexampleDegradSpec, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, quad2_norm_sq, PiLp.sub_apply, quad2Grad, w]; norm_num
  rw [hsum_w, hsum_g]; norm_num [P, counterexampleDegradSpec]

/-- **Counterexample 2 (`appendix.tex:353, 400`, `inner_lemma_2` when `σ_f = 0`)**:
On `witnessProblemSpecZeroF` (`σ_f = 0, σ_ψ = 1`, `0 < σ_f + σ_ψ`), the `σ_f = 0` term makes
the paper's `1 / σ_f` Young bound (`appendix.tex:400`) and `ℓ₁ ℓ₂ / (σ_f m)` (`appendix.tex:353`)
evaluate to `0`, whereas `‖∇f(w̄) - m⁻¹ ∑ ∇f_i(w_i)‖ * ‖w̄ - u‖ - (σ_f / 4) ‖w̄ - u‖² = 10 > 0`. -/
theorem counterexample_sigma_f_zero_inner :
    let P := witnessProblemSpecZeroF
    let w : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1]]
    let wBar : EuclideanSpace ℝ (Fin 2) := TauCeti.finiteMean ℝ w
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 10]
    let e := globalGrad P wBar - (2 : ℝ)⁻¹ • ∑ i : Fin 2, localGrad P i (w i)
    0 < P.ℓ₁ * P.ℓ₂ ∧
      0 < ∑ i : Fin 2, ‖w i - wBar‖ ^ 2 ∧
      P.ℓ₁ * P.ℓ₂ / (P.σf * 2) = 0 ∧
      P.σf⁻¹ * ‖e‖ ^ 2 < ‖e‖ * ‖wBar - u‖ - (P.σf / 4) * ‖wBar - u‖ ^ 2 := by
  intro P w wBar u e
  have hwBar : wBar = 0 := by
    rw [show wBar = TauCeti.finiteMean ℝ w from rfl, TauCeti.finiteMean_eq_inv_smul_sum]
    ext j; fin_cases j <;> simp [w, Fin.sum_univ_two]
  have hw_sq : ∑ i : Fin 2, ‖w i - wBar‖ ^ 2 = 2 := by
    rw [hwBar, Fin.sum_univ_two]; simp [quad2_norm_sq, w]; norm_num
  have he_eq : e = vec2 0 1 := by
    dsimp only [e]; rw [hwBar]; ext j
    fin_cases j <;>
      simp [globalGrad_def, localGrad_def, P, witnessProblemSpecZeroF, Fin.sum_univ_two,
        quad2Grad, w]; norm_num
  have hne : ‖e‖ = 1 := by
    rw [he_eq]
    have hsq : ‖vec2 0 1‖ ^ 2 = 1 := by rw [quad2_norm_sq]; simp
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])
  have hnu : ‖wBar - u‖ = 10 := by
    rw [hwBar, zero_sub, norm_neg]
    have hsq : ‖u‖ ^ 2 = 10 ^ 2 := by rw [quad2_norm_sq]; simp [u]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  refine ⟨by norm_num [P, witnessProblemSpecZeroF], by linarith,
    by simp [P, witnessProblemSpecZeroF], ?_⟩
  rw [hne, hnu]; simp [P, witnessProblemSpecZeroF]

/-- **Counterexample 3 (`appendix.tex:17`, `geom` at `p = 1` / `t₀ = 1`)**:
When `p = 1`, `(p / (1 - p)) * (D 0 - ∫ D) = 0` under Lean division by zero, whereas
`∫ n, (D n - D (n + 1)) ∂geometricMeasure 1 = -1` for `D n = n`. -/
theorem counterexample_geom_p_one :
    let p : unitInterval := 1
    let D : ℕ → ℝ := fun n ↦ (n : ℝ)
    ∫ n : ℕ, (D n - D (n + 1)) ∂(geometricMeasure p) ≠
      ((p : ℝ) / (1 - (p : ℝ))) * (D 0 - ∫ n : ℕ, D n ∂(geometricMeasure p)) := by
  intro p D; have hp1 : (p : ℝ) = 1 := rfl
  rw [TauCeti.Probability.geometricMeasure_one, integral_dirac, hp1, sub_self, div_zero, zero_mul]
  simp [D]

/-- **Counterexample 4 (`appendix.tex:994-1000`, `outer_recur` factor and asymmetric `ρ²`)**:
On `witnessProblemSpec` with `b = 1 ≤ n`, `t₀ = 2 = ⌈n/b⌉`, `η = katyushaXStepSize P b t₀`,
`τ = katyushaXMomentum P b t₀`, `J = innerJ P b η`, and non-consensus state `st` (`qCurr = ((1, 0),
(-1, 0))`, `xCurr = yCurr = sHat = 0`), we have `(4 * η * 2)⁻¹ ≤ J` and `kxZOut η st = 2 > 0`,
yet:
(1) `appendix.tex:997-1000` (`2 (2 J + (4 η m)⁻¹ + 9 ℓ₁ ℓ₂ η² J) ≤ J b`) fails strictly
    (`≥ 4 * J > J * b`);
(2) for EVERY `M : ℕ` (including mixing-valid `M` from `exists_fastMix_rounds`), at `τ₁ = 1`
    (allowed by Algorithm 1, `main.tex:530`), the literal quadratic form `appendix.tex:994-996`
    (which drops `ρ²` on `q` and `x` while keeping `ρ²` on `y` and `ŝ`) strictly exceeds
    `J * b * kxZOut η st`. -/
theorem counterexample_outer_recur_factor :
    let P := witnessProblemSpec
    let b : ℕ := 1
    let t₀ : ℕ := 2
    let η := katyushaXStepSize P b t₀
    let τ := katyushaXMomentum P b t₀
    let J := innerJ P b η
    let st : KatyushaXState (EuclideanSpace ℝ (Fin 2)) 2 :=
      { xCurr := 0, yCurr := 0, yPrev := 0,
        qCurr := WithLp.toLp 2 ![WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![-(1 : ℝ), 0]],
        qPrev := 0, sHat := 0 }
    1 / (4 * η * (2 : ℝ)) ≤ J ∧
      0 < kxZOut η st ∧
      J * (b : ℝ) * kxZOut η st <
        2 * (2 * J + 1 / (4 * η * (2 : ℝ)) + 9 * P.ℓ₁ * P.ℓ₂ * η ^ 2 * J) * kxZOut η st ∧
      (∃ M : ℕ, fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1 ∧
        64 * fastMixRate P.hW_gm M ^ 2 * (1 + (b : ℝ) + τ⁻¹ ^ 4) ≤ 1) ∧
      ∀ M : ℕ,
        let ρ := fastMixRate P.hW_gm M
        let τ₁ : ℝ := 1
        J * (b : ℝ) * kxZOut η st <
          2 * τ₁ ^ 2 * (J + 1 / (4 * η * (2 : ℝ)) + 6 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * η ^ 2 * J) *
              kxQCons st +
            2 * ρ ^ 2 * (1 - τ₁) ^ 2 *
              (J + 1 / (4 * η * (2 : ℝ)) + 6 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * η ^ 2 * J) * kxYCons st +
            6 * P.ℓ₁ * P.ℓ₂ * J * η ^ 2 * kxXCons st +
            2 * ρ ^ 2 * J * η ^ 2 * kxSCons st := by
  intro P b t₀ η τ J st
  have hp := katyushaX_params_valid P (by norm_num : 0 < b) (by norm_num : 1 ≤ t₀)
  have hη : 0 < η := hp.1
  have hτ : 0 < τ := hp.2.2.1
  have hJ_pos : 0 < J := innerJ_pos P b hη
  have hzero : WithLp.toLp 2 (fun _ : Fin 2 ↦ TauCeti.finiteMean ℝ
      (0 : PiLp 2 fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))) = 0 := by
    ext i j; rw [TauCeti.finiteMean_eq_inv_smul_sum]; simp
  have hx0 : kxXCons st = 0 := by rw [kxXCons_def]; dsimp only [st]; rw [hzero]; simp
  have hy0 : kxYCons st = 0 := by rw [kxYCons_def]; dsimp only [st]; rw [hzero]; simp
  have hs0 : kxSCons st = 0 := by rw [kxSCons_def]; dsimp only [st]; rw [hzero]; simp
  have hqMean : TauCeti.finiteMean ℝ st.qCurr = 0 := by
    rw [TauCeti.finiteMean_eq_inv_smul_sum]
    ext j; fin_cases j <;> simp [st, Fin.sum_univ_two]
  have hqSub : st.qCurr - WithLp.toLp 2 (fun _ : Fin 2 ↦ TauCeti.finiteMean ℝ st.qCurr) =
      st.qCurr := by rw [hqMean]; ext i j; simp
  have hq2 : kxQCons st = 2 := by
    rw [kxQCons_def, hqSub, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [st, Matrix.cons_val_zero, Matrix.cons_val_one, quad2_norm_sq]
    norm_num
  have hz2 : kxZOut η st = 2 := by rw [kxZOut_def, hx0, hy0, hq2, hs0]; ring
  have hσ_pos : 0 < totalStrong P := totalStrong_pos P
  have hJ_ge : 1 / (4 * η * (2 : ℝ)) ≤ J := by
    dsimp only [J]
    rw [innerJ_def]
    have h1 : 0 ≤ 48 * η * P.ℓ₂ ^ 2 / ((2 : ℝ) * (b : ℝ)) := by positivity
    have h2 : 0 ≤ 4 * η * P.ℓ₂ ^ 2 / (2 : ℝ) := by positivity
    have h3 : 0 ≤ (2 * η + 2 / totalStrong P) * P.ℓ₂ ^ 2 / (2 : ℝ) := by positivity
    have h5 : 0 ≤ (4 * η + 1 / 2) / ((2 : ℝ) * η ^ 2) := by positivity
    have h4 : 1 / (4 * η * (2 : ℝ)) ≤ (1 + η) / (2 * (2 : ℝ) * η) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hη]
    simp only [Nat.cast_ofNat]
    linarith only [h1, h2, h3, h4, h5]
  have hb1 : (b : ℝ) = 1 := by norm_num [b]
  have hℓ_nn : 0 ≤ 9 * P.ℓ₁ * P.ℓ₂ * η ^ 2 * J := by
    have := P.hℓ₁_nonneg; have := P.hℓ₂_pos; positivity
  have hmix_ex : ∃ M : ℕ, fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1 ∧
      64 * fastMixRate P.hW_gm M ^ 2 * (1 + (b : ℝ) + τ⁻¹ ^ 4) ≤ 1 := by
    set T : ℝ := max (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) (64 * (1 + (b : ℝ) + τ⁻¹ ^ 4))
    obtain ⟨M, hM, _⟩ := exists_fastMix_rounds P.hW_gm T
    have hr_nn : 0 ≤ fastMixRate P.hW_gm M ^ 2 := sq_nonneg _
    refine ⟨M, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hr_nn).trans hM
    · exact ((mul_le_mul_of_nonneg_left (le_max_right _ _) hr_nn).trans hM).trans_eq' (by ring)
  refine ⟨hJ_ge, by linarith [hz2], ?_, hmix_ex, fun M ↦ ?_⟩
  · rw [hb1, hz2]
    have hinv_nn : 0 ≤ 1 / (4 * η * (2 : ℝ)) := by positivity
    linarith only [hJ_pos, hinv_nn, hℓ_nn]
  · intro ρ τ₁
    rw [hb1, hz2, hq2, hy0, hx0, hs0]
    have hinv_pos : 0 < 1 / (4 * η * (2 : ℝ)) := by positivity
    have hρ_nn : 0 ≤ 6 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * η ^ 2 * J := by
      have := P.hℓ₁_nonneg; have := P.hℓ₂_pos; positivity
    dsimp only [τ₁]
    linarith [hJ_pos, hinv_pos, hρ_nn]

/-- Genuine `ProblemSpec` with `L = 1, σf = 1, σψ = 40000` (`σ = 40001`), demonstrating that
`128 * L / σ < 1` and `1750 * L / (σ * (1/2)^4) < 1` when `ψ` is strongly convex (`σψ ≫ L`). -/
def highPsiProblemSpec : ProblemSpec (EuclideanSpace ℝ (Fin 2)) 2 2 :=
  { hm := by norm_num, hn := by norm_num,
    fComp := fun _ _ ↦ quad2 1 1 0 0, gComp := fun _ _ ↦ quad2Grad 1 1 0 0,
    ψ := quad2 40000 40000 0 0, L := 1, ℓ₁ := 1, ℓ₂ := 1, σf := 1, σψ := 40000,
    hL_pos := by norm_num, hℓ₁_nonneg := by norm_num, hℓ₁_le_ℓ₂ := by norm_num,
    hℓ₂_pos := by norm_num, hσf_nonneg := by norm_num, hσψ_nonneg := by norm_num,
    hσ_pos := by norm_num,
    hcomp_smooth := fun _ _ ↦ isLowerUpperSmooth_quad2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hf_smooth := by
      have hf_eq : (fun x ↦ (2 : ℝ)⁻¹ * ∑ _i : Fin 2, (2 : ℝ)⁻¹ * ∑ _j : Fin 2,
          quad2 1 1 0 0 x) = quad2 1 1 0 0 := by ext x; simp [quad2]; ring
      have hg_eq : (fun x ↦ (2 : ℝ)⁻¹ • ∑ _i : Fin 2, (2 : ℝ)⁻¹ • ∑ _j : Fin 2,
          quad2Grad 1 1 0 0 x) = quad2Grad 1 1 0 0 := by ext x i; fin_cases i <;> simp [quad2Grad]
      simp only [Nat.cast_ofNat]; rw [hf_eq, hg_eq]
      exact hasLipschitzGrad_quad2 (by norm_num) (by norm_num) (by norm_num),
    hf_strong := by
      have hf_eq : (fun x ↦ (2 : ℝ)⁻¹ * ∑ _i : Fin 2, (2 : ℝ)⁻¹ * ∑ _j : Fin 2,
          quad2 1 1 0 0 x) = quad2 1 1 0 0 := by ext x; simp [quad2]; ring
      simp only [Nat.cast_ofNat]; rw [hf_eq]
      exact strongConvexOn_quad2 (by norm_num) (by norm_num),
    hψ_strong := strongConvexOn_quad2 (by norm_num) (by norm_num),
    hψ_cont := continuous_quad2 40000 40000 0 0,
    W := Matrix.of fun i j : Fin 2 ↦ if i = j then (4 / 5 : ℝ) else 1 / 5,
    hW_gm := Matrix.isGossipMixing_finTwo_witness.1 }

/-- **Counterexample 5 (`main.tex:642, 647`, `theorem_strong_convex` distance bounds)**:
On `highPsiProblemSpec` (`L = 1, σ = 40001`), with minimizer `x* = 0` and initial point
`x̄^0 = q̄^0 = (1, 0)`, even at `K = 0` (and `τ = 1/2`), BOTH
`‖x̄^0 - x*‖² ≤ (128 L / σ) ‖x̄^0 - x*‖²` and `‖q̄^0 - x*‖² ≤ (1750 L / (σ τ⁴)) ‖x̄^0 - x*‖²`
fail strictly. -/
theorem counterexample_strong_convex_iterate_bound :
    let P := highPsiProblemSpec
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let τ : ℝ := 1 / 2
    IsMinOn (compObj P) univ xStar ∧
      (128 * P.L / (totalStrong P * (1 + τ / 2) ^ (0 : ℕ))) * ‖x0 - xStar‖ ^ 2 <
        ‖x0 - xStar‖ ^ 2 ∧
      (1750 * P.L / (totalStrong P * τ ^ 4 * (1 + τ / 2) ^ (0 : ℕ))) * ‖x0 - xStar‖ ^ 2 <
        ‖x0 - xStar‖ ^ 2 := by
  intro P xStar x0 τ
  have hmin : IsMinOn (compObj P) univ xStar := fun z _ ↦ by
    have h0 : compObj P xStar = 0 := by
      simp [compObj_def, globalSmooth_def, P, highPsiProblemSpec, xStar, quad2]
    have hz : compObj P z = (40001 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2) := by
      simp [compObj_def, globalSmooth_def, P, highPsiProblemSpec, quad2]; ring
    change compObj P xStar ≤ compObj P z; rw [h0, hz]; positivity
  have hnorm : ‖x0 - xStar‖ ^ 2 = 1 := by rw [sub_zero, quad2_norm_sq]; simp [x0]
  refine ⟨hmin, ?_, ?_⟩ <;> · rw [hnorm]; simp [P, highPsiProblemSpec, totalStrong_def, τ]; norm_num

/-- Genuine `2`-agent `ProblemSpec` with `f(x) = (1/2) ‖x‖²` and `ψ(x) = (1/2) ‖x - (1, 0)‖²`,
shifting the composite minimizer `x* = (1/2, 0)` away from `argmin f = (0, 0)`. -/
def shiftedPsiProblemSpec : ProblemSpec (EuclideanSpace ℝ (Fin 2)) 2 1 :=
  { hm := by norm_num, hn := by norm_num,
    fComp := fun _ _ ↦ quad2 1 1 0 0, gComp := fun _ _ ↦ quad2Grad 1 1 0 0,
    ψ := quad2 1 1 (-1) 0, L := 1, ℓ₁ := 1, ℓ₂ := 1, σf := 1, σψ := 1,
    hL_pos := by norm_num, hℓ₁_nonneg := by norm_num, hℓ₁_le_ℓ₂ := by norm_num,
    hℓ₂_pos := by norm_num, hσf_nonneg := by norm_num, hσψ_nonneg := by norm_num,
    hσ_pos := by norm_num,
    hcomp_smooth := fun _ _ ↦ isLowerUpperSmooth_quad2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hf_smooth := by
      have hf_eq : (fun x ↦ (2 : ℝ)⁻¹ * ∑ _i : Fin 2, (1 : ℝ)⁻¹ * ∑ _j : Fin 1,
          quad2 1 1 0 0 x) = quad2 1 1 0 0 := by ext x; simp [quad2]; ring
      have hg_eq : (fun x ↦ (2 : ℝ)⁻¹ • ∑ _i : Fin 2, (1 : ℝ)⁻¹ • ∑ _j : Fin 1,
          quad2Grad 1 1 0 0 x) = quad2Grad 1 1 0 0 := by ext x i; fin_cases i <;> simp [quad2Grad]
      simp only [Nat.cast_ofNat, Nat.cast_one]; rw [hf_eq, hg_eq]
      exact hasLipschitzGrad_quad2 (by norm_num) (by norm_num) (by norm_num),
    hf_strong := by
      have hf_eq : (fun x ↦ (2 : ℝ)⁻¹ * ∑ _i : Fin 2, (1 : ℝ)⁻¹ * ∑ _j : Fin 1,
          quad2 1 1 0 0 x) = quad2 1 1 0 0 := by ext x; simp [quad2]; ring
      simp only [Nat.cast_ofNat, Nat.cast_one]; rw [hf_eq]
      exact strongConvexOn_quad2 (by norm_num) (by norm_num),
    hψ_strong := strongConvexOn_quad2 (by norm_num) (by norm_num),
    hψ_cont := continuous_quad2 1 1 (-1) 0,
    W := Matrix.of fun i j : Fin 2 ↦ if i = j then (4 / 5 : ℝ) else 1 / 5,
    hW_gm := Matrix.isGossipMixing_finTwo_witness.1 }

/-- **Counterexample 6 (`appendix.tex:1157`, centralized SVRG `f` vs `F`)**:
On `shiftedPsiProblemSpec` (`σ = 2`), with composite minimizer `x* = (1/2, 0)` and `y⁰ = 0`,
`f(y⁰) - f(x*) = -1/8 < 0`, so `(1 + 1/(m η σ)) / (1 + m η σ/2)^{k+1} * (f(y⁰) - f(x*)) < 0`
while `0 ≤ F(y) - F(x*)` for every `y` and every `k : ℕ`. -/
theorem counterexample_centralized_svrg_smooth_only (m k : ℕ) (hm : 0 < m)
    {η : ℝ} (hη : 0 < η) (y : EuclideanSpace ℝ (Fin 2)) :
    let P := shiftedPsiProblemSpec
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let y0 : EuclideanSpace ℝ (Fin 2) := 0
    let σ := totalStrong P
    IsMinOn (compObj P) univ xStar ∧
      (1 + 1 / ((m : ℝ) * η * σ)) / (1 + (m : ℝ) * η * σ / 2) ^ (k + 1) *
          (globalSmooth P y0 - globalSmooth P xStar) <
        compObj P y - compObj P xStar := by
  intro P xStar y0 σ
  have hmin : IsMinOn (compObj P) univ xStar := fun z _ ↦ by
    have hval : ∀ w : EuclideanSpace ℝ (Fin 2),
        compObj P w = (w 0 - 1 / 2) ^ 2 + w 1 ^ 2 - 1 / 4 := fun w ↦ by
      simp only [compObj_def, globalSmooth_def, P, shiftedPsiProblemSpec, Fin.sum_univ_two,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, quad2]
      ring
    change compObj P xStar ≤ compObj P z
    rw [hval z, hval xStar]
    have hx0 : xStar 0 = 1 / 2 := by simp [xStar]
    have hx1 : xStar 1 = 0 := by simp [xStar]
    rw [hx0, hx1]
    nlinarith [sq_nonneg (z 0 - 1 / 2), sq_nonneg (z 1)]
  refine ⟨hmin, ?_⟩
  have hf_diff : globalSmooth P y0 - globalSmooth P xStar = -(1 / 8 : ℝ) := by
    simp [globalSmooth_def, P, shiftedPsiProblemSpec, quad2, y0, xStar]; norm_num
  have hF_nn : 0 ≤ compObj P y - compObj P xStar := sub_nonneg.mpr (hmin (mem_univ y))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hσ_pos : 0 < σ := totalStrong_pos P
  have hcoeff : 0 < (1 + 1 / ((m : ℝ) * η * σ)) / (1 + (m : ℝ) * η * σ / 2) ^ (k + 1) := by
    positivity
  rw [hf_diff]
  nlinarith

/-- **Counterexample 7 (`appendix.tex:1402-1410, 1430, 1435`, general convex `log` & `ε_f`)**:
(a) On `zeroMinGeneralConvexSpec` (`x* = 0`, `ȳ⁰ = (1/2, 0)`, `ε = 1`),
    `generalCompObj P₁ y0₁ - generalCompObj P₁ xStar₁ = 1/8 < ε`, making unguarded
    `Real.log ((F ȳ⁰ - F x*) / ε) < 0` and unguarded `min ε (ε / ‖x*‖²) = 0`.
(b) On `witnessGeneralConvexSpec` (`x* = (2, 1)`), choosing unscaled `ε_f = ε = 1` in
    `tikhonovSpec P₂ hε` gives minimizer `x_ε^* = (1, 1/2)` with both
    `compObj P₂eps x_ε^* - generalCompObj P₂ x* = 5/4 > 1/2 = ε/2` and
    `(ε_f / 2) max ‖x_ε^*‖² 1 = 5/8 > 1/2 = ε/2`, whereas `generalConvexTikhonovParam ε x* = 1/5`
    is positive and yields `(efRep / 2) ‖x*‖² = 1/2 ≤ ε/2`. -/
theorem counterexample_general_convex_log_and_tikhonov :
    let P₁ := zeroMinGeneralConvexSpec
    let xStar₁ : EuclideanSpace ℝ (Fin 2) := 0
    let y0₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let ε : ℝ := 1
    let P₂ := witnessGeneralConvexSpec
    let xStar₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    have hε : 0 < ε := by norm_num
    let P₂eps := tikhonovSpec P₂ hε
    let xEps : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
    let efRep := generalConvexTikhonovParam ε xStar₂
    IsMinOn (generalCompObj P₁) univ xStar₁ ∧
      Real.log ((generalCompObj P₁ y0₁ - generalCompObj P₁ xStar₁) / ε) < 0 ∧
      min ε (ε / ‖xStar₁‖ ^ 2) = 0 ∧
      IsMinOn (generalCompObj P₂) univ xStar₂ ∧
      IsMinOn (compObj P₂eps) univ xEps ∧
      ε / 2 < compObj P₂eps xEps - generalCompObj P₂ xStar₂ ∧
      ε / 2 < (ε / 2) * max (‖xEps‖ ^ 2) 1 ∧
      0 < efRep ∧
      (efRep / 2) * ‖xStar₂‖ ^ 2 ≤ ε / 2 := by
  intro P₁ xStar₁ y0₁ ε P₂ xStar₂ hε P₂eps xEps efRep
  have hmin1 : IsMinOn (generalCompObj P₁) univ xStar₁ := fun z _ ↦ by
    have h0 : generalCompObj P₁ xStar₁ = 0 := by
      simp [generalCompObj_def, generalSmooth_def, P₁, zeroMinGeneralConvexSpec,
        Fin.sum_univ_two, quad2, xStar₁]
    have hz : generalCompObj P₁ z = (1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2) := by
      simp [generalCompObj_def, generalSmooth_def, P₁, zeroMinGeneralConvexSpec,
        Fin.sum_univ_two, quad2]
      ring
    change generalCompObj P₁ xStar₁ ≤ generalCompObj P₁ z
    rw [h0, hz]
    positivity
  have hF1 : (generalCompObj P₁ y0₁ - generalCompObj P₁ xStar₁) / ε = 1 / 8 := by
    simp [generalCompObj_def, generalSmooth_def, P₁, zeroMinGeneralConvexSpec,
      Fin.sum_univ_two, quad2, y0₁, xStar₁, ε]
    norm_num
  have hlog : Real.log ((generalCompObj P₁ y0₁ - generalCompObj P₁ xStar₁) / ε) < 0 := by
    rw [hF1]; exact Real.log_neg (by norm_num) (by norm_num)
  have hmin0 : min ε (ε / ‖xStar₁‖ ^ 2) = 0 := by simp [xStar₁, ε]
  have hmin2 : IsMinOn (generalCompObj P₂) univ xStar₂ :=
    witnessGeneralConvexSpec_properties.2.2.2.2.2.2.2.2
  have hval2 : ∀ w : EuclideanSpace ℝ (Fin 2),
      compObj P₂eps w = -(5 / 4 : ℝ) + (w 0 - 1) ^ 2 + (w 1 - 1 / 2) ^ 2 := fun w ↦ by
    have hnsq : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := quad2_norm_sq w
    simp only [P₂eps, compObj_tikhonovSpec, generalCompObj_def, generalSmooth_def, P₂,
      witnessGeneralConvexSpec, Fin.sum_univ_two, quad2, hnsq, ε]
    ring
  have hmin2eps : IsMinOn (compObj P₂eps) univ xEps := fun z _ ↦ by
    change compObj P₂eps xEps ≤ compObj P₂eps z
    rw [hval2 z, hval2 xEps]
    have hx0 : xEps 0 = 1 := by simp [xEps]
    have hx1 : xEps 1 = 1 / 2 := by simp [xEps]
    rw [hx0, hx1]
    nlinarith [sq_nonneg (z 0 - 1), sq_nonneg (z 1 - 1 / 2)]
  have hdiff2 : compObj P₂eps xEps - generalCompObj P₂ xStar₂ = 5 / 4 := by
    have hv0 : compObj P₂eps xEps = -(5 / 4 : ℝ) := by
      rw [hval2 xEps]
      have hx0 : xEps 0 = 1 := by simp [xEps]
      have hx1 : xEps 1 = 1 / 2 := by simp [xEps]
      rw [hx0, hx1]; norm_num
    have hv2 : generalCompObj P₂ xStar₂ = -(5 / 2 : ℝ) := by
      simp [generalCompObj_def, generalSmooth_def, P₂, witnessGeneralConvexSpec,
        Fin.sum_univ_two, quad2, xStar₂]
      norm_num
    rw [hv0, hv2]; norm_num
  have hxEps_norm : ‖xEps‖ ^ 2 = 5 / 4 := by
    rw [quad2_norm_sq]; simp [xEps]; norm_num
  have hx2_norm : ‖xStar₂‖ ^ 2 = 5 := by
    rw [quad2_norm_sq]; simp [xStar₂]; norm_num
  refine ⟨hmin1, hlog, hmin0, hmin2, hmin2eps, by rw [hdiff2]; norm_num [ε], ?_, ?_, ?_⟩
  · rw [hxEps_norm]; norm_num [ε]
  · exact generalConvexTikhonovParam_pos hε xStar₂
  · exact generalConvexTikhonovParam_mul_norm_sq_le hε.le xStar₂

end ErrataCounterexamples

section SVRGWitnesses

/-- `0` is the unique global minimizer of `compObj witnessProblemSpecZeroF`. -/
theorem witnessProblemSpecZeroF_isMin : IsMinOn (compObj witnessProblemSpecZeroF) univ 0 := by
  intro x _
  have h0 : compObj witnessProblemSpecZeroF 0 = 0 := by
    simp [compObj_def, globalSmooth_def, witnessProblemSpecZeroF, Fin.sum_univ_two, quad2]
  have hx : compObj witnessProblemSpecZeroF x = x 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 := by
    simp [compObj_def, globalSmooth_def, witnessProblemSpecZeroF, Fin.sum_univ_two, quad2]; ring
  change compObj witnessProblemSpecZeroF 0 ≤ compObj witnessProblemSpecZeroF x
  rw [h0, hx]; positivity

/-- **Joint Non-Degenerate Instantiation Witness (`theorem_strong_SVRG`)**:
instantiates `theorem_strong_SVRG` on `witnessProblemSpec` (`m = 2, n = 2`, strictly nonconvex
`f_{0,0}`, heterogeneous agents, `ℓ₁ = 2 < 3 = ℓ₂`, `σf = 3 / 4`, `σψ = 1`) at `x0 = (1, 1)`
and `ε = 1 / 10` with concrete minimizer `xStar = 0`. -/
theorem witness_pmgt_svrg :
    let P := witnessProblemSpec
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let ε : ℝ := 1 / 10
    let κ := (P.L + Real.sqrt (P.ℓ₁ * P.ℓ₂)) / totalStrong P
    let Δ₀ := compObj P x0 - compObj P 0
    let logTerm := Real.log (max 2 ((2 + 16 * κ / Real.sqrt 2) * Δ₀ / ε))
    let J_ub := 4 * P.ℓ₂ ^ 2 / P.L + 2 * P.ℓ₂ ^ 2 / totalStrong P + 1 / 2 +
      72 * (P.L + P.ℓ₂) + 128 * (P.L + P.ℓ₂) ^ 2
    let R_ub := 40 + (P.ℓ₂ / P.L) ^ 2 + (Real.sqrt 2 / P.L) * J_ub +
      10 * ((6 + 128 * (P.L + P.ℓ₂) / totalStrong P) * logTerm) ^ 2 *
        J_ub * Real.sqrt 2 * (2 * Real.sqrt 2 / P.L + 4 / totalStrong P)
    ∃ (b t₀ k M : ℕ) (η : ℝ≥0) (p : unitInterval),
      0 < b ∧ 1 ≤ t₀ ∧ 0 < η ∧ (p : ℝ) = (t₀ : ℝ)⁻¹ ∧
      Integrable (fun ξ ↦
        compObj P (TauCeti.finiteMean ℝ
          (svrgOuterTrace P (η : ℝ) η.coe_nonneg M b x0 (k + 1) ξ).yCurr) - compObj P 0)
        (outerEpochMeasure (k + 1) 2 b 2 p) ∧
      ∫ ξ, (compObj P (TauCeti.finiteMean ℝ
          (svrgOuterTrace P (η : ℝ) η.coe_nonneg M b x0 (k + 1) ξ).yCurr) - compObj P 0)
          ∂outerEpochMeasure (k + 1) 2 b 2 p ≤ ε ∧
      ((k + 1 : ℕ) : ℝ) * (2 + (t₀ : ℝ) * (b : ℝ)) ≤
        384 * (2 + κ * Real.sqrt 2) * logTerm ∧
      4 * ((k + 1 : ℕ) : ℝ) * (t₀ : ℝ) * (M : ℝ) ≤
        6144 * Real.log (14 * R_ub) *
          ((Real.sqrt 2 + κ) / Real.sqrt (Matrix.hermitianSpectralGap P.hW_gm.isHermitian)) *
          logTerm := by
  intro P x0 ε κ Δ₀ logTerm J_ub R_ub
  obtain ⟨xStar, hxStar, hres⟩ := theorem_strong_SVRG P x0 (by norm_num : (0 : ℝ) < ε)
  obtain ⟨_, _, huniq⟩ := existsUnique_minimizer P
  have hx0 : xStar = 0 :=
    (huniq xStar hxStar).trans (huniq 0 witnessProblemSpec_properties.2.2.2.2.2.2).symm
  subst hx0
  simpa only [Nat.cast_ofNat] using hres

/-- **Joint Non-Degenerate `σ_f = 0` Witness (`theorem_strong_SVRG`)**:
instantiates `theorem_strong_SVRG` on `witnessProblemSpecZeroF` (`σ_f = 0, σ_ψ = 1`) at
`x0 = (1, 1)` and `ε = 1 / 10`. -/
theorem witness_pmgt_svrg_zeroF :
    let P := witnessProblemSpecZeroF
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let ε : ℝ := 1 / 10
    ∃ (b t₀ k M : ℕ) (η : ℝ≥0) (p : unitInterval),
      0 < b ∧ 1 ≤ t₀ ∧ 0 < η ∧ (p : ℝ) = (t₀ : ℝ)⁻¹ ∧
      Integrable (fun ξ ↦
        compObj P (TauCeti.finiteMean ℝ
          (svrgOuterTrace P (η : ℝ) η.coe_nonneg M b x0 (k + 1) ξ).yCurr) - compObj P 0)
        (outerEpochMeasure (k + 1) 2 b 2 p) ∧
      ∫ ξ, (compObj P (TauCeti.finiteMean ℝ
          (svrgOuterTrace P (η : ℝ) η.coe_nonneg M b x0 (k + 1) ξ).yCurr) - compObj P 0)
          ∂outerEpochMeasure (k + 1) 2 b 2 p ≤ ε := by
  intro P x0 ε
  obtain ⟨xStar, hxStar, b, t₀, k, M, η, p, hb, ht₀, hη, hp, hInt, hBd, _, _⟩ :=
    theorem_strong_SVRG P x0 (by norm_num : (0 : ℝ) < ε)
  obtain ⟨_, _, huniq⟩ := existsUnique_minimizer P
  have hx0 : xStar = 0 := (huniq xStar hxStar).trans (huniq 0 witnessProblemSpecZeroF_isMin).symm
  subst hx0
  exact ⟨b, t₀, k, M, η, p, hb, ht₀, hη, hp, hInt, hBd⟩

/-- **Joint Non-Degenerate Witness (`centralized_svrg_minibatch_theorem`)**:
instantiates `centralized_svrg_minibatch_theorem` on `witnessProblemSpec` with `b = 2, t₀ = 1`,
`η = 1 / 12`, and `y0 = (1, 1)` for every outer step `k`. -/
theorem witness_centralized_svrg (k : ℕ) :
    let P := witnessProblemSpec
    let y0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let μ := unifCentBatchMeasure 2 2 2
    let p : unitInterval := ⟨1, zero_le_one, le_rfl⟩
    let y := centSvrgTrace P.ψ (1 / 12) (by norm_num) (centSvrgMinibatchGradEst P 2) y0
    Integrable (fun ξ ↦ compObj P (y (k + 1) ξ) - compObj P 0) (centOuterMeasure (k + 1) μ p) ∧
      ∫ ξ, (compObj P (y (k + 1) ξ) - compObj P 0) ∂centOuterMeasure (k + 1) μ p ≤
        ((1 + ((1 : ℝ) * (1 / 12) * totalStrong P)⁻¹) /
            (1 + (1 : ℝ) * (1 / 12) * totalStrong P / 2) ^ (k + 1)) *
          (compObj P y0 - compObj P 0) := by
  intro P y0 μ p y
  have hηL : (1 / 12 : ℝ) ≤ (2 * P.L)⁻¹ := by norm_num [P, witnessProblemSpec]
  have hηQ : 4 * (P.ℓ₁ * P.ℓ₂ / ((2 : ℕ) : ℝ)) * ((1 : ℕ) : ℝ) * (1 / 12 : ℝ) ^ 2 ≤ 1 := by
    norm_num [P, witnessProblemSpec]
  obtain ⟨xStar, hxStar, hInt, hBd⟩ := centralized_svrg_minibatch_theorem P (b := 2)
    (by norm_num) (t₀ := 1) (by norm_num) (by norm_num) hηL hηQ y0 k
  obtain ⟨_, _, huniq⟩ := existsUnique_minimizer P
  have hx0 : xStar = 0 :=
    (huniq xStar hxStar).trans (huniq 0 witnessProblemSpec_properties.2.2.2.2.2.2).symm
  subst hx0
  have hp : ∀ h1 h2, (⟨((1 : ℕ) : ℝ)⁻¹, h1, h2⟩ : unitInterval) = p :=
    fun _ _ ↦ Subtype.ext (by simp [p])
  rw [hp (by norm_num) (by norm_num)] at hInt hBd
  rw [Nat.cast_one] at hBd
  exact ⟨hInt, hBd⟩

end SVRGWitnesses

section KatyushaXWitnesses

/-- **Joint Non-Degenerate Instantiation Witness (`theorem_strong_convex`)**:
instantiates `theorem_strong_convex` on `witnessProblemSpec` (`m = 2, n = 2`, strictly nonconvex
`f_{0,0}`, heterogeneous agents, `ℓ₁ = 2 < 3 = ℓ₂`, `σf = 3 / 4`, `σψ = 1`) with `b = 2, t₀ = 1`,
`x0 = (1, 1)`, and concrete minimizer `xStar = 0` for any horizon `K`. -/
theorem witness_pmgt_katyushaX (K : ℕ) :
    let P := witnessProblemSpec
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let b : ℕ := 2
    let t₀ : ℕ := 1
    let η := katyushaXStepSize P b t₀
    let τ := katyushaXMomentum P b t₀
    let α := katyushaXDualStep P b t₀
    let p := epochStopProb t₀ (by norm_num : 1 ≤ t₀)
    let σ := totalStrong P
    let rInv : ℝ := (1 + τ / 2)⁻¹
    let Δ₀ : ℝ := compObj P x0 - compObj P 0
    ∃ M : ℕ,
      (M : ℝ) ≤ 1 + (2 / Real.sqrt (Matrix.hermitianSpectralGap P.hW_gm.isHermitian)) *
        Real.log (max 1 (14 * katyushaXMixingThreshold P η τ b K)) ∧
      ∀ k ≤ K,
        katyushaXTraceIntegrable P η τ α
            (katyushaX_params_valid P (by norm_num : 0 < b) (by norm_num : 1 ≤ t₀)).1.le
            M b t₀ p x0 0 k ∧
        ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (katyushaXTrace P η
              (katyushaX_params_valid P (by norm_num : 0 < b) (by norm_num : 1 ≤ t₀)).1.le
              τ α M b t₀ x0 k ξ).yCurr) - compObj P 0)
              ∂katyushaXMeasure k 2 b 2 p ≤
            3 * rInv ^ k * Δ₀ ∧
        ∫ ξ, ‖TauCeti.finiteMean ℝ (katyushaXTrace P η
              (katyushaX_params_valid P (by norm_num : 0 < b) (by norm_num : 1 ≤ t₀)).1.le
              τ α M b t₀ x0 k ξ).xCurr - 0‖ ^ 2
              ∂katyushaXMeasure k 2 b 2 p ≤
            rInv ^ k * (‖x0 - 0‖ ^ 2 + (128 / σ) * Δ₀) ∧
        ∫ ξ, ‖TauCeti.finiteMean ℝ (katyushaXTrace P η
              (katyushaX_params_valid P (by norm_num : 0 < b) (by norm_num : 1 ≤ t₀)).1.le
              τ α M b t₀ x0 k ξ).qCurr - 0‖ ^ 2
              ∂katyushaXMeasure k 2 b 2 p ≤
            rInv ^ k * (‖x0 - 0‖ ^ 2 + (1750 / (σ * τ ^ 4)) * Δ₀) := by
  intro P x0 b t₀ η τ α p σ rInv Δ₀
  exact theorem_strong_convex P (by norm_num : 0 < b) (by norm_num : 1 ≤ t₀) K x0
    witnessProblemSpec_properties.2.2.2.2.2.2

/-- **Joint Non-Degenerate `σ_f = 0` Witness (`theorem_strong_convex`)**:
instantiates `theorem_strong_convex` on `witnessProblemSpecZeroF` (`σf = 0, σψ = 1`) with
`b = 1, t₀ = 2`, `x0 = (1, 1)`, and concrete minimizer `xStar = 0`. -/
theorem witness_pmgt_katyushaX_zeroF (K : ℕ) :
    let P := witnessProblemSpecZeroF
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let b : ℕ := 1
    let t₀ : ℕ := 2
    let η := katyushaXStepSize P b t₀
    let τ := katyushaXMomentum P b t₀
    let α := katyushaXDualStep P b t₀
    let p := epochStopProb t₀ (by norm_num : 1 ≤ t₀)
    let rInv : ℝ := (1 + τ / 2)⁻¹
    let Δ₀ : ℝ := compObj P x0 - compObj P 0
    ∃ M : ℕ,
      (M : ℝ) ≤ 1 + (2 / Real.sqrt (Matrix.hermitianSpectralGap P.hW_gm.isHermitian)) *
        Real.log (max 1 (14 * katyushaXMixingThreshold P η τ b K)) ∧
      ∀ k ≤ K,
        katyushaXTraceIntegrable P η τ α
            (katyushaX_params_valid P (by norm_num : 0 < b) (by norm_num : 1 ≤ t₀)).1.le
            M b t₀ p x0 0 k ∧
        ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (katyushaXTrace P η
              (katyushaX_params_valid P (by norm_num : 0 < b) (by norm_num : 1 ≤ t₀)).1.le
              τ α M b t₀ x0 k ξ).yCurr) - compObj P 0)
              ∂katyushaXMeasure k 2 b 2 p ≤
            3 * rInv ^ k * Δ₀ := by
  intro P x0 b t₀ η τ α p rInv Δ₀
  obtain ⟨M, hM, hconv⟩ := theorem_strong_convex P (by norm_num : 0 < b) (by norm_num : 1 ≤ t₀) K
    x0 witnessProblemSpecZeroF_isMin
  exact ⟨M, hM, fun k hk ↦ ⟨(hconv k hk).1, (hconv k hk).2.1⟩⟩

/-- **Joint Non-Degenerate Complexity Witness (`corollary_strong_complexity`)**:
instantiates `corollary_strong_complexity` on `witnessProblemSpec` at `x0 = (1, 1)` and
`ε = 1 / 10` with concrete minimizer `xStar = 0`. -/
theorem witness_pmgt_katyushaX_complexity :
    let P := witnessProblemSpec
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let ε : ℝ := 1 / 10
    let b : ℕ := Nat.ceil (Real.sqrt 2)
    let t₀ : ℕ := Nat.ceil ((2 : ℝ) / b)
    have hb : 0 < b := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    have ht₀ : 1 ≤ t₀ := Nat.ceil_pos.mpr (div_pos (by norm_num) (Nat.cast_pos.mpr hb))
    let η := katyushaXStepSize P b t₀
    let τ := katyushaXMomentum P b t₀
    let α := katyushaXDualStep P b t₀
    let p := epochStopProb t₀ ht₀
    let σ := totalStrong P
    let Δ₀ : ℝ := compObj P x0 - compObj P 0
    ∃ M K : ℕ, 1 ≤ K ∧
      ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (katyushaXTrace P η
            (katyushaX_params_valid P hb ht₀).1.le τ α M b t₀ x0 K ξ).yCurr) - compObj P 0)
            ∂katyushaXMeasure K 2 b 2 p ≤ ε ∧
      (K : ℝ) * ((2 : ℝ) + (t₀ : ℝ) * (b : ℝ)) ≤
        4 * (2 : ℝ) +
          4 * (5 * (2 : ℝ) +
            8 * Real.sqrt 2 * ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
              Real.sqrt σ) * (2 : ℝ) ^ (3 / 4 : ℝ)) * Real.log (max 1 (3 * Δ₀ / ε)) ∧
      (K : ℝ) * (t₀ : ℝ) ≤
        2 * Real.sqrt 2 +
          2 * (5 * Real.sqrt 2 +
            8 * Real.sqrt 2 * ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
              Real.sqrt σ) * (2 : ℝ) ^ (1 / 4 : ℝ)) * Real.log (max 1 (3 * Δ₀ / ε)) ∧
      (M : ℝ) ≤ 1 + (2 / Real.sqrt (Matrix.hermitianSpectralGap P.hW_gm.isHermitian)) *
          Real.log (max 1 (14 * katyushaXMixingThreshold P η τ b K)) ∧
      (K : ℝ) * (t₀ : ℝ) * (M : ℝ) ≤
        (2 * Real.sqrt 2 +
          2 * (5 * Real.sqrt 2 +
            8 * Real.sqrt 2 * ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
              Real.sqrt σ) * (2 : ℝ) ^ (1 / 4 : ℝ)) * Real.log (max 1 (3 * Δ₀ / ε))) *
        (1 + (2 / Real.sqrt (Matrix.hermitianSpectralGap P.hW_gm.isHermitian)) *
          Real.log (max 1 (14 * katyushaXMixingThreshold P η τ b K))) := by
  intro P x0 ε b t₀ hb ht₀ η τ α p σ Δ₀
  have hres := corollary_strong_complexity P x0 witnessProblemSpec_properties.2.2.2.2.2.2
    (by norm_num : (0 : ℝ) < ε)
  dsimp only at hres ⊢
  simpa only [Nat.cast_ofNat] using hres

/-- **Joint Non-Degenerate `σ_f = 0` Complexity Witness (`corollary_strong_complexity`)**:
instantiates `corollary_strong_complexity` on `witnessProblemSpecZeroF` (`σf = 0, σψ = 1`) at
`x0 = (1, 1)` and `ε = 1 / 10`. -/
theorem witness_pmgt_katyushaX_complexity_zeroF :
    let P := witnessProblemSpecZeroF
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let ε : ℝ := 1 / 10
    let b : ℕ := Nat.ceil (Real.sqrt 2)
    let t₀ : ℕ := Nat.ceil ((2 : ℝ) / b)
    have hb : 0 < b := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    have ht₀ : 1 ≤ t₀ := Nat.ceil_pos.mpr (div_pos (by norm_num) (Nat.cast_pos.mpr hb))
    let η := katyushaXStepSize P b t₀
    let τ := katyushaXMomentum P b t₀
    let α := katyushaXDualStep P b t₀
    let p := epochStopProb t₀ ht₀
    ∃ M K : ℕ, 1 ≤ K ∧
      ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (katyushaXTrace P η
            (katyushaX_params_valid P hb ht₀).1.le τ α M b t₀ x0 K ξ).yCurr) - compObj P 0)
            ∂katyushaXMeasure K 2 b 2 p ≤ ε := by
  intro P x0 ε b t₀ hb ht₀ η τ α p
  have hres := corollary_strong_complexity P x0 witnessProblemSpecZeroF_isMin
    (by norm_num : (0 : ℝ) < ε)
  dsimp only at hres ⊢
  simp only [Nat.cast_ofNat] at hres
  obtain ⟨M, K, hK1, hBd, _⟩ := hres
  exact ⟨M, K, hK1, hBd⟩

end KatyushaXWitnesses

section GeneralConvexWitnesses

/-- **Joint Non-Degenerate `σ_f = 0, σ_ψ = 0` Witness (`theorem_general_convex`)**:
instantiates `theorem_general_convex` on `witnessGeneralConvexSpec` at `x0 = (1, 1)`,
nonzero minimizer `x* = (2, 1)`, and target `ε = 1 / 10`. -/
theorem witness_pmgt_general_convex :
    let P := witnessGeneralConvexSpec
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let ε : ℝ := 1 / 10
    let Pε := tikhonovSpec P (generalConvexTikhonovParam_pos (by norm_num : (0 : ℝ) < ε) xStar)
    let b : ℕ := Nat.ceil (Real.sqrt 2)
    let t₀ : ℕ := Nat.ceil ((2 : ℝ) / b)
    have hb : 0 < b := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    have ht₀ : 1 ≤ t₀ := Nat.ceil_pos.mpr (div_pos (by norm_num) (Nat.cast_pos.mpr hb))
    let η := katyushaXStepSize Pε b t₀
    let τ := katyushaXMomentum Pε b t₀
    let α := katyushaXDualStep Pε b t₀
    let p := epochStopProb t₀ ht₀
    let Δ₀ : ℝ := generalCompObj P x0 - generalCompObj P xStar
    let logTerm : ℝ := Real.log (max 1 (6 * Δ₀ / ε + 3 * ‖x0‖ ^ 2))
    ∃ xEps : EuclideanSpace ℝ (Fin 2), IsMinOn (compObj Pε) univ xEps ∧
      ∃ M K : ℕ, 1 ≤ K ∧
        Integrable (fun ξ ↦ generalCompObj P (TauCeti.finiteMean ℝ (katyushaXTrace Pε η
              (katyushaX_params_valid Pε hb ht₀).1.le τ α M b t₀ x0 K ξ).yCurr) -
              generalCompObj P xStar) (katyushaXMeasure K 2 b 2 p) ∧
        ∫ ξ, (generalCompObj P (TauCeti.finiteMean ℝ (katyushaXTrace Pε η
              (katyushaX_params_valid Pε hb ht₀).1.le τ α M b t₀ x0 K ξ).yCurr) -
              generalCompObj P xStar) ∂katyushaXMeasure K 2 b 2 p ≤ ε ∧
        (K : ℝ) * ((2 : ℝ) + (t₀ : ℝ) * (b : ℝ)) ≤
          4 * (2 : ℝ) +
            4 * (5 * (2 : ℝ) +
              8 * Real.sqrt 2 * Real.sqrt (max 1 (‖xStar‖ ^ 2)) *
                ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) / Real.sqrt ε) *
                (2 : ℝ) ^ (3 / 4 : ℝ)) * logTerm ∧
        (K : ℝ) * (t₀ : ℝ) ≤
          2 * Real.sqrt 2 +
            2 * (5 * Real.sqrt 2 +
              8 * Real.sqrt 2 * Real.sqrt (max 1 (‖xStar‖ ^ 2)) *
                ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) / Real.sqrt ε) *
                (2 : ℝ) ^ (1 / 4 : ℝ)) * logTerm ∧
        (M : ℝ) ≤ 1 + (2 / Real.sqrt (Matrix.hermitianSpectralGap P.hW_gm.isHermitian)) *
            Real.log (max 1 (14 * katyushaXMixingThreshold Pε η τ b K)) := by
  intro P x0 xStar ε Pε b t₀ hb ht₀ η τ α p Δ₀ logTerm
  have hres := theorem_general_convex P x0 witnessGeneralConvexSpec_properties.2.2.2.2.2.2.2.2
    (by norm_num : (0 : ℝ) < ε)
  dsimp only at hres ⊢
  simpa only [Nat.cast_ofNat] using hres

/-- **Joint Non-Degenerate `σ_f = 0, σ_ψ = 0` Zero-Init Witness
(`theorem_general_convex_zero_init`)**: instantiates `theorem_general_convex_zero_init` on
`witnessGeneralConvexSpec` at nonzero minimizer `x* = (2, 1)` and `ε = 1 / 10`. -/
theorem witness_pmgt_general_convex_zero_init :
    let P := witnessGeneralConvexSpec
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let ε : ℝ := 1 / 10
    let Pε := tikhonovSpec P (generalConvexTikhonovParam_pos (by norm_num : (0 : ℝ) < ε) xStar)
    let b : ℕ := Nat.ceil (Real.sqrt 2)
    let t₀ : ℕ := Nat.ceil ((2 : ℝ) / b)
    have hb : 0 < b := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    have ht₀ : 1 ≤ t₀ := Nat.ceil_pos.mpr (div_pos (by norm_num) (Nat.cast_pos.mpr hb))
    let η := katyushaXStepSize Pε b t₀
    let τ := katyushaXMomentum Pε b t₀
    let α := katyushaXDualStep Pε b t₀
    let p := epochStopProb t₀ ht₀
    let Δ₀ : ℝ := generalCompObj P 0 - generalCompObj P xStar
    let logTerm : ℝ := Real.log (max 1 (6 * Δ₀ / ε))
    ∃ xEps : EuclideanSpace ℝ (Fin 2), IsMinOn (compObj Pε) univ xEps ∧
      ∃ M K : ℕ, 1 ≤ K ∧
        Integrable (fun ξ ↦ generalCompObj P (TauCeti.finiteMean ℝ (katyushaXTrace Pε η
              (katyushaX_params_valid Pε hb ht₀).1.le τ α M b t₀ 0 K ξ).yCurr) -
              generalCompObj P xStar) (katyushaXMeasure K 2 b 2 p) ∧
        ∫ ξ, (generalCompObj P (TauCeti.finiteMean ℝ (katyushaXTrace Pε η
              (katyushaX_params_valid Pε hb ht₀).1.le τ α M b t₀ 0 K ξ).yCurr) -
              generalCompObj P xStar) ∂katyushaXMeasure K 2 b 2 p ≤ ε ∧
        (K : ℝ) * ((2 : ℝ) + (t₀ : ℝ) * (b : ℝ)) ≤
          4 * (2 : ℝ) +
            4 * (5 * (2 : ℝ) +
              8 * Real.sqrt 2 * Real.sqrt (max 1 (‖xStar‖ ^ 2)) *
                ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) / Real.sqrt ε) *
                (2 : ℝ) ^ (3 / 4 : ℝ)) * logTerm ∧
        (K : ℝ) * (t₀ : ℝ) ≤
          2 * Real.sqrt 2 +
            2 * (5 * Real.sqrt 2 +
              8 * Real.sqrt 2 * Real.sqrt (max 1 (‖xStar‖ ^ 2)) *
                ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) / Real.sqrt ε) *
                (2 : ℝ) ^ (1 / 4 : ℝ)) * logTerm ∧
        (M : ℝ) ≤ 1 + (2 / Real.sqrt (Matrix.hermitianSpectralGap P.hW_gm.isHermitian)) *
            Real.log (max 1 (14 * katyushaXMixingThreshold Pε η τ b K)) := by
  intro P xStar ε Pε b t₀ hb ht₀ η τ α p Δ₀ logTerm
  have hres := theorem_general_convex_zero_init P
    witnessGeneralConvexSpec_properties.2.2.2.2.2.2.2.2 (by norm_num : (0 : ℝ) < ε)
  dsimp only at hres ⊢
  simpa only [Nat.cast_ofNat] using hres

end GeneralConvexWitnesses

end Papers.arxiv_2402_02356

end
