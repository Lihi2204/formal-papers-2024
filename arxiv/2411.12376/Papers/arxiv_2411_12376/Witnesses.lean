/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Leo Lehmann, "Convergence
   of Nonmonotone Proximal Gradient Methods under the Kurdyka-Lojasiewicz Property without a
   Global Lipschitz Assumption", arXiv:2411.12376, https://arxiv.org/abs/2411.12376. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2411_12376.RatesAndExamples

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Concrete Intended-Domain Witnesses

Constructs two concrete, nondegenerate constrained optimization witnesses on
`EuclideanSpace ℝ (Fin 2)` over the nonnegative quadrant cone `cone2`, demonstrating joint
satisfiability of `IsStandingAssumption`, `IsNonmonotoneProxGradParams`,
`IsNonmonotoneProxGradSeq`, `MapClusterPt`, and `HasKLDesingularizerAt` where `gradient f` is
locally Lipschitz but NOT globally Lipschitz:

1. **Linear-rate regime (`κ = 1 / 2`)**: `fA(x) = ‖x‖⁴ / 4 + ‖x‖² / 2` over `cone2`, starting at
   `x0E2 = (1 / 2, 1 / 2)` with Zhang–Hager averaging weight `p_k = 1 / 2` and adaptive stepsizes
   `γ_k = 1 / (2 (‖x^k‖² + 1)) ∈ [1 / 3, 1 / 2]`, realizing Q-linear convergence of `{R_k}` and
   R-linear convergence of `{x^k}` (`witness_genProjGrad_linear_rate`).
2. **Sublinear-rate regime (`κ = 1 / 4`)**: `fB(x) = ‖x‖⁴ / 4` over `cone2`, starting at
   `x0E2 = (1 / 2, 1 / 2)` with `p_k = 1 / 2` and constant stepsize `γ_k = 1 / 4`, realizing
   polynomial decay `R_k - ψ(0) ≤ η₁ k^{-2}` and `‖x^k‖ ≤ η₂ k^{-1/2}`
   (`witness_genProjGrad_sublinear_rate`).

## Main declarations

- `Papers.arxiv_2411_12376.E2`, `Papers.arxiv_2411_12376.cone2`,
  `Papers.arxiv_2411_12376.x0E2`, `Papers.arxiv_2411_12376.fA`,
  `Papers.arxiv_2411_12376.fB`.
- `Papers.arxiv_2411_12376.witness_genProjGrad_linear_rate`,
  `Papers.arxiv_2411_12376.witness_genProjGrad_sublinear_rate`.

## Source correspondence

- `convergence_theory_nonmonotone_prox_gradient2.tex` (`arXiv:2411.12376`):
  - `\label{thm:convergencerate}` (a), `\label{Ex:GenProjGrad}`:
    `witness_genProjGrad_linear_rate`.
  - `\label{thm:convergencerate}` (b), `\label{Ex:GenProjGrad}`:
    `witness_genProjGrad_sublinear_rate`.

## Formalization Notes

None (uses `prm.eps = 0` in accordance with Source Erratum 2 so infinite non-terminating sequences
with cluster points exist).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2411_12376

section AmbientConeAndCalculus

/-- Two-dimensional Euclidean inner product space `ℝ²` used for concrete constrained witnesses. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Nonnegative quadrant cone `{x ∈ ℝ² | 0 ≤ x₀ ∧ 0 ≤ x₁}`. -/
def cone2 : Set E2 := {x : E2 | 0 ≤ x 0 ∧ 0 ≤ x 1}

/-- Definitional unfolding of `cone2`. -/
theorem cone2_def : cone2 = {x : E2 | 0 ≤ x 0 ∧ 0 ≤ x 1} := rfl

/-- Membership characterization for `cone2`. -/
@[simp, grind =]
theorem mem_cone2_iff {x : E2} : x ∈ cone2 ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := Iff.rfl

/-- Starting point `x^0 = (1 / 2, 1 / 2)` inside the interior of `cone2`. -/
noncomputable def x0E2 : E2 := !₂[(1 / 2 : ℝ), 1 / 2]

/-- Definitional unfolding of `x0E2`. -/
theorem x0E2_def : x0E2 = !₂[(1 / 2 : ℝ), 1 / 2] := rfl

/-- Evaluation of `x0E2`. -/
@[simp, grind =]
theorem x0E2_apply (i : Fin 2) : x0E2 i = (!₂[(1 / 2 : ℝ), 1 / 2] : E2) i := rfl

private lemma isClosed_cone2 : IsClosed cone2 :=
  (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).inter
    (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1))

private lemma convex_cone2 : Convex ℝ cone2 := fun _ hx _ hy _ _ ha hb _ ↦
  ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
   add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩

private lemma zero_mem_cone2 : (0 : E2) ∈ cone2 := ⟨le_rfl, le_rfl⟩

private lemma smul_mem_cone2 {c : ℝ} (hc : 0 ≤ c) {x : E2} (hx : x ∈ cone2) : c • x ∈ cone2 :=
  ⟨mul_nonneg hc hx.1, mul_nonneg hc hx.2⟩

private lemma norm_gradient_le_of_mem_innerLimitingSubdiff_cone2 {f : E2 → ℝ} (hf : ContDiff ℝ 1 f)
    {x v : E2} (hx : x ∈ cone2) (hc : ∃ c : ℝ, gradient f x = c • x)
    (hv : v ∈ VariationalAnalysis.innerLimitingSubdiff
      (compositeObj f (VariationalAnalysis.charIndicator cone2)) x) :
    ‖gradient f x‖ ≤ ‖v‖ := by
  have hv_cone : v - gradient f x ∈
      VariationalAnalysis.innerLimitingSubdiff (VariationalAnalysis.charIndicator cone2) x :=
    (mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt
      (φ := VariationalAnalysis.charIndicator cone2) (x := x) hf.contDiffAt).1 hv
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hx,
    VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex convex_cone2 hx,
    VariationalAnalysis.mem_frechetNormalCone_iff_of_convex convex_cone2 hx] at hv_cone
  have h1 : ⟪v - gradient f x, x⟫_ℝ ≤ 0 := by
    have hle := hv_cone (2 • x) (smul_mem_cone2 (by norm_num) hx)
    rw [two_smul, add_sub_cancel_right] at hle
    exact hle
  have h2 : 0 ≤ ⟪v - gradient f x, x⟫_ℝ := by
    have hle := hv_cone 0 zero_mem_cone2
    change ⟪v - gradient f x, 0 - x⟫_ℝ ≤ 0 at hle
    rwa [zero_sub, inner_neg_right, neg_nonpos] at hle
  have hperp : ⟪v - gradient f x, x⟫_ℝ = 0 := le_antisymm h1 h2
  rcases hc with ⟨c, hce⟩
  have hperp_g : ⟪v - gradient f x, gradient f x⟫_ℝ = 0 := by
    nth_rw 2 [hce]
    rw [inner_smul_right, hperp, mul_zero]
  have hnorm_sq : ‖v‖ ^ 2 = ‖v - gradient f x‖ ^ 2 + ‖gradient f x‖ ^ 2 := by
    have hv_eq : v = (v - gradient f x) + gradient f x := by abel
    conv_lhs => rw [hv_eq]
    rw [norm_add_sq_real, hperp_g, mul_zero, add_zero]
  exact le_of_sq_le_sq (by linarith [sq_nonneg ‖v - gradient f x‖]) (norm_nonneg _)

private lemma hasFDerivAt_norm_sq_e2 (x : E2) :
    HasFDerivAt (fun z : E2 ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
  have hfun : (fun z : E2 ↦ ⟪id z, id z⟫_ℝ) = fun z : E2 ↦ ‖z‖ ^ 2 :=
    funext fun z ↦ real_inner_self_eq_norm_sq z
  rw [hfun] at h
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [two_mul, real_inner_comm]

private lemma contDiff_norm_sq_e2 : ContDiff ℝ ⊤ (fun z : E2 ↦ ‖z‖ ^ 2) := by
  have hfun : (fun z : E2 ↦ ‖z‖ ^ 2) = fun z : E2 ↦ ⟪z, z⟫_ℝ :=
    funext fun z ↦ (real_inner_self_eq_norm_sq z).symm
  rw [hfun]
  exact contDiff_id.inner ℝ contDiff_id

private lemma hasFDerivAt_norm_four_div_four_e2 (x : E2) :
    HasFDerivAt (fun z : E2 ↦ ‖z‖ ^ 4 / 4) ((‖x‖ ^ 2) • innerSL ℝ x) x := by
  have hsq := ((hasFDerivAt_norm_sq_e2 x).pow 2).const_mul (1 / 4 : ℝ)
  have hfun : (fun z : E2 ↦ (1 / 4 : ℝ) * (‖z‖ ^ 2) ^ 2) = fun z : E2 ↦ ‖z‖ ^ 4 / 4 :=
    funext fun z ↦ by ring
  rw [hfun] at hsq
  refine hsq.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, smul_eq_mul]
  ring

private lemma gradient_eq_of_hasFDerivAt_innerSL {f : E2 → ℝ} {x g : E2}
    (hf : HasFDerivAt f (innerSL ℝ g) x) : gradient f x = g := by
  apply (InnerProductSpace.toDual ℝ E2).injective
  rw [toDual_gradient, hf.fderiv]
  ext v
  simp

private lemma not_lipschitzWith_smul_e2 {g : E2 → E2} (c : ℝ → ℝ)
    (hg : ∀ t : ℝ, g (t • !₂[(1 : ℝ), 0]) = c t • !₂[(1 : ℝ), 0])
    (hc_grow : ∀ L : ℝ≥0, ∃ t : ℝ, 0 < t ∧ (L : ℝ) * t < |c t - c 0|) :
    ¬ ∃ L : ℝ≥0, LipschitzWith L g := by
  rintro ⟨L, hL⟩
  obtain ⟨t, ht, hgt⟩ := hc_grow L
  let e1 : E2 := !₂[(1 : ℝ), 0]
  have he1 : ‖e1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e1]
  have hdist := hL.dist_le_mul (t • e1) ((0 : ℝ) • e1)
  rw [hg t, hg 0] at hdist
  change dist (c t • e1) (c 0 • e1) ≤ (L : ℝ) * dist (t • e1) ((0 : ℝ) • e1) at hdist
  rw [dist_eq_norm, ← sub_smul, norm_smul, he1, mul_one, Real.norm_eq_abs,
    dist_eq_norm, zero_smul, sub_zero, norm_smul, he1, mul_one, Real.norm_eq_abs,
    abs_of_pos ht] at hdist
  linarith

private noncomputable def rSeq (f : E2 → ℝ) (xSeq : ℕ → E2) : ℕ → ℝ
  | 0 => f (xSeq 0)
  | k + 1 => (1 - 1 / 2) * rSeq f xSeq k + (1 / 2) * f (xSeq (k + 1))

private lemma f_le_rSeq {f : E2 → ℝ} {xSeq : ℕ → E2}
    (hf_anti : ∀ k, f (xSeq (k + 1)) ≤ f (xSeq k)) (k : ℕ) :
    f (xSeq k) ≤ rSeq f xSeq k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    dsimp [rSeq]
    linarith [hf_anti k]

end AmbientConeAndCalculus

section WitnessA

/-- Smooth quartic-quadratic test objective `f_A(x) = ‖x‖⁴ / 4 + ‖x‖² / 2` on `ℝ²` (`κ = 1 / 2` KL
exponent, locally Lipschitz but not globally Lipschitz gradient). -/
noncomputable def fA (x : E2) : ℝ := ‖x‖ ^ 4 / 4 + ‖x‖ ^ 2 / 2

/-- Definitional unfolding of `fA`. -/
theorem fA_def : fA = fun x : E2 ↦ ‖x‖ ^ 4 / 4 + ‖x‖ ^ 2 / 2 := rfl

/-- Pointwise evaluation of `fA`. -/
@[simp, grind =]
theorem fA_apply (x : E2) : fA x = ‖x‖ ^ 4 / 4 + ‖x‖ ^ 2 / 2 := rfl

private lemma contDiff_fA : ContDiff ℝ 1 fA := by
  have hfun : fA = fun z : E2 ↦ (‖z‖ ^ 2) ^ 2 / 4 + ‖z‖ ^ 2 / 2 :=
    funext fun z ↦ by rw [fA_apply]; ring
  rw [hfun]
  exact (((contDiff_norm_sq_e2.pow 2).div_const 4).add
    (contDiff_norm_sq_e2.div_const 2)).of_le (by norm_num)

private lemma gradient_fA (x : E2) : gradient fA x = (‖x‖ ^ 2 + 1) • x := by
  refine gradient_eq_of_hasFDerivAt_innerSL ?_
  have h1 := hasFDerivAt_norm_four_div_four_e2 x
  have h2 := (hasFDerivAt_norm_sq_e2 x).const_mul (1 / 2 : ℝ)
  have hfun : (fun z : E2 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) = fun z : E2 ↦ ‖z‖ ^ 2 / 2 :=
    funext fun z ↦ by ring
  rw [hfun] at h2
  have hsum : HasFDerivAt fA
      ((‖x‖ ^ 2) • innerSL ℝ x + (1 / 2 : ℝ) • ((2 : ℝ) • innerSL ℝ x)) x :=
    h1.add h2
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, smul_apply, smul_eq_mul, map_smul]
  ring

private lemma locallyLipschitz_gradient_fA : LocallyLipschitz (gradient fA) := by
  have hfun : gradient fA = fun x : E2 ↦ (‖x‖ ^ 2 + 1) • x := funext gradient_fA
  rw [hfun]
  exact (((contDiff_norm_sq_e2.add contDiff_const).smul contDiff_id).of_le
    (by norm_num)).locallyLipschitz

private lemma not_lipschitzWith_gradient_fA : ¬ ∃ L : ℝ≥0, LipschitzWith L (gradient fA) := by
  refine not_lipschitzWith_smul_e2 (fun t ↦ t ^ 3 + t) (fun t ↦ ?_) (fun L ↦ ?_)
  · rw [gradient_fA, norm_smul, Real.norm_eq_abs]
    have he1 : ‖(!₂[(1 : ℝ), 0] : E2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp
    rw [he1, mul_one, sq_abs, smul_smul]
    congr 1
    ring
  · refine ⟨(L : ℝ) + 2, by positivity, ?_⟩
    have hL : (0 : ℝ) ≤ L := L.coe_nonneg
    norm_num
    rw [abs_of_pos (by positivity)]
    nlinarith [sq_nonneg (L : ℝ)]

private lemma hasKLDesingularizerAt_fA_zero :
    HasKLDesingularizerAt (compositeObj fA (VariationalAnalysis.charIndicator cone2))
      0 1 (fun t ↦ 2 * t ^ (1 / 2 : ℝ)) := by
  have hψ0 : compositeObj fA (VariationalAnalysis.charIndicator cone2) 0 = 0 := by
    simp [compositeObj_apply]
  have hmin : IsLocalMin (compositeObj fA (VariationalAnalysis.charIndicator cone2)) 0 := by
    refine Eventually.of_forall fun y ↦ ?_
    rw [hψ0, compositeObj_apply]
    by_cases hy : y ∈ cone2
    · rw [VariationalAnalysis.charIndicator_of_mem hy, add_zero, EReal.coe_nonneg]
      rw [fA_apply]
      positivity
    · rw [VariationalAnalysis.charIndicator_of_notMem hy,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  have hmstat : 0 ∈ VariationalAnalysis.innerLimitingSubdiff
      (compositeObj fA (VariationalAnalysis.charIndicator cone2)) 0 := by
    refine isMStationary_of_isLocalMin ?_ ?_ hmin
    · exact EReal.add_ne_bot_iff.2
        ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot _ _⟩
    · simp
  refine ⟨⟨0, hmstat⟩,
    isKLDesingularizer_mul_rpow zero_lt_one (by norm_num) (by constructor <;> norm_num),
    Set.univ, isOpen_univ, Set.mem_univ 0, fun x _ hgt hlt v hv ↦ ?_⟩
  have hx_cone : x ∈ cone2 := by
    by_contra hx
    have htop : compositeObj fA (VariationalAnalysis.charIndicator cone2) x = ⊤ := by
      simp [compositeObj_apply, VariationalAnalysis.charIndicator_of_notMem hx]
    rw [htop, hψ0, zero_add] at hlt
    exact (not_le.2 hlt) le_top
  have hψx : compositeObj fA (VariationalAnalysis.charIndicator cone2) x = (fA x : EReal) := by
    simp [compositeObj_apply, VariationalAnalysis.charIndicator_of_mem hx_cone]
  rw [hψ0, hψx] at hgt
  have hf_pos : 0 < fA x := EReal.coe_pos.1 hgt
  have hv_lb : ‖gradient fA x‖ ≤ ‖v‖ :=
    norm_gradient_le_of_mem_innerLimitingSubdiff_cone2 contDiff_fA hx_cone
      ⟨‖x‖ ^ 2 + 1, gradient_fA x⟩ hv
  have hgrad_norm : ‖gradient fA x‖ = (‖x‖ ^ 2 + 1) * ‖x‖ := by
    rw [gradient_fA, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hval_diff : (compositeObj fA (VariationalAnalysis.charIndicator cone2) x).toReal -
      (compositeObj fA (VariationalAnalysis.charIndicator cone2) 0).toReal = fA x := by
    rw [hψx, hψ0, EReal.toReal_coe, EReal.toReal_zero, sub_zero]
  rw [hval_diff, ((Real.hasDerivAt_rpow_const (Or.inl hf_pos.ne')).const_mul 2).deriv,
    ← mul_assoc, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hf_pos.le,
    show (2 : ℝ) * (1 / 2) = 1 by ring, one_mul]
  have hgrad_sq : fA x ≤ ‖gradient fA x‖ ^ 2 := by
    rw [hgrad_norm, fA_apply]
    nlinarith [sq_nonneg ‖x‖, sq_nonneg (‖x‖ ^ 2)]
  have hsqrt_le : (fA x) ^ (1 / 2 : ℝ) ≤ ‖v‖ := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt hgrad_sq).trans ((Real.sqrt_sq (norm_nonneg _)).le.trans hv_lb)
  rw [inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hf_pos _), one_mul]
  exact hsqrt_le

/-- **Intended-domain witness for linear convergence (`κ = 1 / 2`)**: on `E2 = ℝ²` with the
nonnegative cone `cone2` and objective `fA(x) = ‖x‖⁴ / 4 + ‖x‖² / 2` (which has locally Lipschitz
but not globally Lipschitz gradient), `IsStandingAssumption`, `IsNonmonotoneProxGradParams`,
`IsNonmonotoneProxGradSeq`, `MapClusterPt 0`, and `HasKLDesingularizerAt` (`κ = 1 / 2`) hold
jointly, and `generalizedProjGrad_convergenceRate` yields Q-linear convergence of `{R_k}` and
R-linear convergence of `{x^k}` to `0`. -/
theorem witness_genProjGrad_linear_rate :
    ∃ (f : E2 → ℝ) (S : Set E2) (prm : ProxGradParams E2) (tr : ProxGradTrace E2),
      IsStandingAssumption f (VariationalAnalysis.charIndicator S) ∧
        (¬ ∃ L : ℝ≥0, LipschitzWith L (gradient f)) ∧
        IsNonmonotoneProxGradParams (VariationalAnalysis.charIndicator S) prm ∧
        IsNonmonotoneProxGradSeq f (VariationalAnalysis.charIndicator S) prm tr ∧
        MapClusterPt 0 atTop tr.x ∧
        HasKLDesingularizerAt (compositeObj f (VariationalAnalysis.charIndicator S))
          0 1 (fun t ↦ 2 * t ^ (1 / 2 : ℝ)) ∧
        Tendsto tr.x atTop (𝓝 0) ∧
        (∃ r, Optimization.ConvergesQLinearlyTo tr.rVal
          (compositeObj f (VariationalAnalysis.charIndicator S) 0).toReal r) ∧
        Optimization.ConvergesRLinearlyTo tr.x 0 ∧ IsRootTestRLin tr.x 0 := by
  let xSeq : ℕ → E2 := fun k ↦ (1 / 2 : ℝ) ^ k • x0E2
  let γSeq : ℕ → ℝ := fun k ↦ 1 / (2 * (‖xSeq k‖ ^ 2 + 1))
  let prm : ProxGradParams E2 :=
    { eps := 0, gammaMin := 1 / 3, gammaMax := 1 / 2, alphaMin := 1 / 2, alphaMax := 1 / 2,
      betaMin := 1 / 2, betaMax := 1 / 2, pMin := 1 / 2, x0 := x0E2 }
  let tr : ProxGradTrace E2 :=
    { x := xSeq, rVal := rSeq fA xSeq, gamma := γSeq, gammaInit := γSeq, alpha := fun _ ↦ 1 / 2,
      p := fun _ ↦ 1 / 2, backtrackCount := fun _ ↦ 0, gammaTrial := fun k _ ↦ γSeq k,
      xTrial := fun k _ ↦ xSeq (k + 1), alphaTrial := fun _ _ ↦ 1 / 2,
      betaTrial := fun _ _ ↦ 1 / 2 }
  have hx0_cone : x0E2 ∈ cone2 := ⟨by norm_num [x0E2], by norm_num [x0E2]⟩
  have hx0_norm_sq : ‖x0E2‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [x0E2]; norm_num
  have hx0_ne : x0E2 ≠ 0 := by
    intro h0
    have : ‖x0E2‖ ^ 2 = 0 := by rw [h0, norm_zero]; norm_num
    linarith [hx0_norm_sq]
  have hx_cone : ∀ k, xSeq k ∈ cone2 := fun k ↦
    smul_mem_cone2 (pow_nonneg (by norm_num) k) hx0_cone
  have hx_norm_sq : ∀ k, ‖xSeq k‖ ^ 2 ≤ 1 / 2 := fun k ↦ by
    dsimp [xSeq]
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (pow_nonneg (by norm_num) k), hx0_norm_sq]
    have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpow : ((1 / 2 : ℝ) ^ k) ^ 2 ≤ 1 := by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
    linarith
  have hx_ne : ∀ k, xSeq k ≠ 0 := fun k ↦ by
    dsimp [xSeq]
    exact smul_ne_zero (pow_ne_zero k (by norm_num)) hx0_ne
  have hfa_anti : ∀ k, fA (xSeq (k + 1)) ≤ fA (xSeq k) := fun k ↦ by
    have hnext : xSeq (k + 1) = (1 / 2 : ℝ) • xSeq k := by
      dsimp [xSeq]; rw [pow_succ', mul_smul]
    rw [hnext, fA_apply, fA_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
    nlinarith [sq_nonneg ‖xSeq k‖, sq_nonneg (‖xSeq k‖ ^ 2)]
  have hr_ge := f_le_rSeq hfa_anti
  have hbdd : ∃ cLb : ℝ, ∀ x ∈ cone2, cLb ≤ fA x := ⟨0, fun x _ ↦ by rw [fA_apply]; positivity⟩
  have hsa : IsStandingAssumption fA (VariationalAnalysis.charIndicator cone2) :=
    isStandingAssumption_charIndicator_iff.2
      ⟨contDiff_fA, ⟨0, zero_mem_cone2⟩, isClosed_cone2, hbdd, locallyLipschitz_gradient_fA⟩
  have hprm : IsNonmonotoneProxGradParams (VariationalAnalysis.charIndicator cone2) prm := by
    refine ⟨le_rfl, by norm_num, by norm_num, by norm_num, le_rfl, by norm_num, by norm_num,
      le_rfl, by norm_num, by norm_num, by norm_num, ?_⟩
    simp [prm]
  have htr : IsNonmonotoneProxGradSeq fA (VariationalAnalysis.charIndicator cone2) prm tr := by
    refine ⟨by simp [tr, prm, xSeq], by simp [tr, prm, rSeq, xSeq, hx0_cone], fun k ↦ ?_⟩
    have hγ_pos : 0 < γSeq k := by dsimp [γSeq]; positivity
    have hγ_ge : 1 / 3 ≤ γSeq k := by
      dsimp [γSeq]
      rw [le_div_iff₀ (by positivity)]
      linarith [hx_norm_sq k]
    have hγ_le : γSeq k ≤ 1 / 2 := by
      dsimp [γSeq]
      rw [div_le_iff₀ (by positivity)]
      linarith [sq_nonneg ‖xSeq k‖]
    have hstep_vec : xSeq k - γSeq k • gradient fA (xSeq k) = xSeq (k + 1) := by
      rw [gradient_fA, smul_smul]
      have hcoef : γSeq k * (‖xSeq k‖ ^ 2 + 1) = 1 / 2 := by
        dsimp [γSeq]
        have hpos : ‖xSeq k‖ ^ 2 + 1 ≠ 0 := by positivity
        field_simp [hpos]
      rw [hcoef]
      dsimp [xSeq]
      rw [pow_succ', mul_smul]
      module
    refine ⟨⟨hγ_ge, hγ_le⟩, rfl, fun t ht ↦ ?_, fun t ht ↦ by dsimp [tr] at ht; omega, ?_,
      rfl, rfl, rfl, ⟨le_rfl, by norm_num⟩, ?_⟩
    · have hmem : tr.xTrial k t ∈ VariationalAnalysis.highOrderProxOp
          (VariationalAnalysis.charIndicator cone2) 2 (tr.gammaTrial k t)
          (tr.x k - tr.gammaTrial k t • gradient fA (tr.x k)) := by
        dsimp only [tr]
        rw [mem_highOrderProxOp_charIndicator_iff_mem_nearestPts hγ_pos, hstep_vec]
        exact VariationalAnalysis.self_mem_nearestPts (hx_cone (k + 1))
      refine ⟨hmem, ?_, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩
      dsimp only [tr, prm]
      have hres_eq : (1 / γSeq k) • (xSeq (k + 1) - xSeq k) - gradient fA (xSeq (k + 1)) +
          gradient fA (xSeq k) = -gradient fA (xSeq (k + 1)) := by
        have h1 : (1 / γSeq k) • (xSeq (k + 1) - xSeq k) = -gradient fA (xSeq k) := by
          rw [← hstep_vec, sub_sub_cancel_left, smul_neg, smul_smul,
            one_div_mul_cancel hγ_pos.ne', one_smul]
        rw [h1]
        abel
      rw [hres_eq, norm_neg, gradient_fA, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_pos (by positivity) (norm_pos_iff.2 (hx_ne (k + 1)))
    · dsimp only [tr]
      rw [compositeObj_apply, VariationalAnalysis.charIndicator_of_mem (hx_cone (k + 1)), add_zero,
        EReal.coe_le_coe_iff]
      have hnext : xSeq (k + 1) = (1 / 2 : ℝ) • xSeq k := by
        dsimp [xSeq]; rw [pow_succ', mul_smul]
      have hpen : (1 - (1 / 2 : ℝ)) / (2 * γSeq k) * ‖xSeq (k + 1) - xSeq k‖ ^ 2 =
          (‖xSeq k‖ ^ 2 + 1) / 8 * ‖xSeq k‖ ^ 2 := by
        have hdiff : xSeq (k + 1) - xSeq k = (-(1 / 2 : ℝ)) • xSeq k := by
          rw [hnext]; module
        rw [hdiff, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        dsimp [γSeq]
        have hpos : ‖xSeq k‖ ^ 2 + 1 ≠ 0 := by positivity
        field_simp [hpos]
        ring
      have hfa_diff : fA (xSeq (k + 1)) + (‖xSeq k‖ ^ 2 + 1) / 8 * ‖xSeq k‖ ^ 2 ≤ fA (xSeq k) := by
        rw [hnext, fA_apply, fA_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
        nlinarith [sq_nonneg ‖xSeq k‖, sq_nonneg (‖xSeq k‖ ^ 2)]
      linarith [hr_ge k]
    · dsimp only [tr, rSeq]
      rw [VariationalAnalysis.charIndicator_of_mem (hx_cone (k + 1)), EReal.toReal_zero, add_zero]
  have hx_lim : Tendsto tr.x atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [tr, xSeq, zero_smul] using hpow.smul_const x0E2
  have hrate := generalizedProjGrad_convergenceRate contDiff_fA ⟨0, zero_mem_cone2⟩ isClosed_cone2
    hbdd locallyLipschitz_gradient_fA hprm htr hx_lim.mapClusterPt (by norm_num)
    ⟨by norm_num, by norm_num⟩ hasKLDesingularizerAt_fA_zero
  exact ⟨fA, cone2, prm, tr, hsa, not_lipschitzWith_gradient_fA, hprm, htr, hx_lim.mapClusterPt,
    hasKLDesingularizerAt_fA_zero, hrate.1, hrate.2.1 (by norm_num)⟩

end WitnessA

section WitnessB

/-- Smooth quartic test objective `f_B(x) = ‖x‖⁴ / 4` on `ℝ²` (`κ = 1 / 4` KL exponent, locally
Lipschitz but not globally Lipschitz gradient). -/
noncomputable def fB (x : E2) : ℝ := ‖x‖ ^ 4 / 4

/-- Definitional unfolding of `fB`. -/
theorem fB_def : fB = fun x : E2 ↦ ‖x‖ ^ 4 / 4 := rfl

/-- Pointwise evaluation of `fB`. -/
@[simp, grind =]
theorem fB_apply (x : E2) : fB x = ‖x‖ ^ 4 / 4 := rfl

private lemma contDiff_fB : ContDiff ℝ 1 fB := by
  have hfun : fB = fun z : E2 ↦ (‖z‖ ^ 2) ^ 2 / 4 := funext fun z ↦ by rw [fB_apply]; ring
  rw [hfun]
  exact ((contDiff_norm_sq_e2.pow 2).div_const 4).of_le (by norm_num)

private lemma gradient_fB (x : E2) : gradient fB x = (‖x‖ ^ 2) • x := by
  refine gradient_eq_of_hasFDerivAt_innerSL ?_
  refine (hasFDerivAt_norm_four_div_four_e2 x).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [smul_apply, smul_eq_mul]

private lemma locallyLipschitz_gradient_fB : LocallyLipschitz (gradient fB) := by
  have hfun : gradient fB = fun x : E2 ↦ (‖x‖ ^ 2) • x := funext gradient_fB
  rw [hfun]
  exact ((contDiff_norm_sq_e2.smul contDiff_id).of_le (by norm_num)).locallyLipschitz

private lemma not_lipschitzWith_gradient_fB : ¬ ∃ L : ℝ≥0, LipschitzWith L (gradient fB) := by
  refine not_lipschitzWith_smul_e2 (fun t ↦ t ^ 3) (fun t ↦ ?_) (fun L ↦ ?_)
  · rw [gradient_fB, norm_smul, Real.norm_eq_abs]
    have he1 : ‖(!₂[(1 : ℝ), 0] : E2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp
    rw [he1, mul_one, sq_abs, smul_smul]
    congr 1
  · refine ⟨(L : ℝ) + 2, by positivity, ?_⟩
    have hL : (0 : ℝ) ≤ L := L.coe_nonneg
    norm_num
    rw [abs_of_pos (by positivity)]
    nlinarith [sq_nonneg (L : ℝ)]

private lemma hasKLDesingularizerAt_fB_zero :
    HasKLDesingularizerAt (compositeObj fB (VariationalAnalysis.charIndicator cone2))
      0 1 (fun t ↦ 4 * t ^ (1 / 4 : ℝ)) := by
  have hψ0 : compositeObj fB (VariationalAnalysis.charIndicator cone2) 0 = 0 := by
    simp [compositeObj_apply]
  have hmin : IsLocalMin (compositeObj fB (VariationalAnalysis.charIndicator cone2)) 0 := by
    refine Eventually.of_forall fun y ↦ ?_
    rw [hψ0, compositeObj_apply]
    by_cases hy : y ∈ cone2
    · rw [VariationalAnalysis.charIndicator_of_mem hy, add_zero, EReal.coe_nonneg, fB_apply]
      positivity
    · rw [VariationalAnalysis.charIndicator_of_notMem hy,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  have hmstat : 0 ∈ VariationalAnalysis.innerLimitingSubdiff
      (compositeObj fB (VariationalAnalysis.charIndicator cone2)) 0 := by
    refine isMStationary_of_isLocalMin ?_ ?_ hmin
    · exact EReal.add_ne_bot_iff.2
        ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot _ _⟩
    · simp
  refine ⟨⟨0, hmstat⟩,
    isKLDesingularizer_mul_rpow zero_lt_one (by norm_num) (by constructor <;> norm_num),
    Set.univ, isOpen_univ, Set.mem_univ 0, fun x _ hgt hlt v hv ↦ ?_⟩
  have hx_cone : x ∈ cone2 := by
    by_contra hx
    have htop : compositeObj fB (VariationalAnalysis.charIndicator cone2) x = ⊤ := by
      simp [compositeObj_apply, VariationalAnalysis.charIndicator_of_notMem hx]
    rw [htop, hψ0, zero_add] at hlt
    exact (not_le.2 hlt) le_top
  have hψx : compositeObj fB (VariationalAnalysis.charIndicator cone2) x = (fB x : EReal) := by
    simp [compositeObj_apply, VariationalAnalysis.charIndicator_of_mem hx_cone]
  rw [hψ0, hψx] at hgt
  have hf_pos : 0 < fB x := EReal.coe_pos.1 hgt
  have hv_lb : ‖gradient fB x‖ ≤ ‖v‖ :=
    norm_gradient_le_of_mem_innerLimitingSubdiff_cone2 contDiff_fB hx_cone
      ⟨‖x‖ ^ 2, gradient_fB x⟩ hv
  have hgrad_norm : ‖gradient fB x‖ = ‖x‖ ^ 3 := by
    rw [gradient_fB, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    ring
  have hval_diff : (compositeObj fB (VariationalAnalysis.charIndicator cone2) x).toReal -
      (compositeObj fB (VariationalAnalysis.charIndicator cone2) 0).toReal = fB x := by
    rw [hψx, hψ0, EReal.toReal_coe, EReal.toReal_zero, sub_zero]
  rw [hval_diff, ((Real.hasDerivAt_rpow_const (Or.inl hf_pos.ne')).const_mul 4).deriv,
    ← mul_assoc, show (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) by ring, Real.rpow_neg hf_pos.le,
    show (4 : ℝ) * (1 / 4) = 1 by ring, one_mul]
  have hf_le_pow : fB x ≤ ‖x‖ ^ 4 := by
    rw [fB_apply]
    linarith [pow_nonneg (norm_nonneg x) 4]
  have hrpow_le : (fB x) ^ (3 / 4 : ℝ) ≤ ‖x‖ ^ 3 := by
    calc (fB x) ^ (3 / 4 : ℝ)
        ≤ (‖x‖ ^ 4) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow hf_pos.le hf_le_pow (by norm_num)
      _ = ‖x‖ ^ 3 := by
          rw [← Real.rpow_natCast ‖x‖ 4, ← Real.rpow_mul (norm_nonneg _),
            show ((4 : ℕ) : ℝ) * (3 / 4 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hf_pos _), one_mul]
  exact hrpow_le.trans (hgrad_norm ▸ hv_lb)

private noncomputable def iterB : ℕ → E2
  | 0 => x0E2
  | k + 1 => (1 - (1 / 4 : ℝ) * ‖iterB k‖ ^ 2) • iterB k

/-- **Intended-domain witness for sublinear convergence (`κ = 1 / 4`)**: on `E2 = ℝ²` with the
nonnegative cone `cone2` and objective `fB(x) = ‖x‖⁴ / 4` (which has locally Lipschitz but not
globally Lipschitz gradient), `IsStandingAssumption`, `IsNonmonotoneProxGradParams`,
`IsNonmonotoneProxGradSeq`, `MapClusterPt 0`, and `HasKLDesingularizerAt` (`κ = 1 / 4`) hold
jointly, and `generalizedProjGrad_convergenceRate` yields polynomial rates
`R_k - ψ(0) ≤ η₁ k^{-2}` and `‖x^k - 0‖ ≤ η₂ k^{-1/2}`. -/
theorem witness_genProjGrad_sublinear_rate :
    ∃ (f : E2 → ℝ) (S : Set E2) (prm : ProxGradParams E2) (tr : ProxGradTrace E2),
      IsStandingAssumption f (VariationalAnalysis.charIndicator S) ∧
        (¬ ∃ L : ℝ≥0, LipschitzWith L (gradient f)) ∧
        IsNonmonotoneProxGradParams (VariationalAnalysis.charIndicator S) prm ∧
        IsNonmonotoneProxGradSeq f (VariationalAnalysis.charIndicator S) prm tr ∧
        MapClusterPt 0 atTop tr.x ∧
        HasKLDesingularizerAt (compositeObj f (VariationalAnalysis.charIndicator S))
          0 1 (fun t ↦ 4 * t ^ (1 / 4 : ℝ)) ∧
        Tendsto tr.x atTop (𝓝 0) ∧
        ∃ η₁ > (0 : ℝ), ∃ η₂ > (0 : ℝ), ∀ᶠ k in atTop,
          tr.rVal k - (compositeObj f (VariationalAnalysis.charIndicator S) 0).toReal ≤
            η₁ * (k : ℝ) ^ (-(1 / (1 - 2 * (1 / 4 : ℝ)))) ∧
            ‖tr.x k - 0‖ ≤ η₂ * (k : ℝ) ^ (-((1 / 4 : ℝ) / (1 - 2 * (1 / 4 : ℝ)))) := by
  let prm : ProxGradParams E2 :=
    { eps := 0, gammaMin := 1 / 4, gammaMax := 1 / 4, alphaMin := 1 / 4, alphaMax := 1 / 4,
      betaMin := 1 / 2, betaMax := 1 / 2, pMin := 1 / 2, x0 := x0E2 }
  let tr : ProxGradTrace E2 :=
    { x := iterB, rVal := rSeq fB iterB, gamma := fun _ ↦ 1 / 4, gammaInit := fun _ ↦ 1 / 4,
      alpha := fun _ ↦ 1 / 4, p := fun _ ↦ 1 / 2, backtrackCount := fun _ ↦ 0,
      gammaTrial := fun _ _ ↦ 1 / 4, xTrial := fun k _ ↦ iterB (k + 1),
      alphaTrial := fun _ _ ↦ 1 / 4, betaTrial := fun _ _ ↦ 1 / 2 }
  have hx0_cone : x0E2 ∈ cone2 := ⟨by norm_num [x0E2], by norm_num [x0E2]⟩
  have hx0_norm_sq : ‖x0E2‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [x0E2]; norm_num
  have hinv : ∀ k, 0 < ‖iterB k‖ ^ 2 ∧ ‖iterB k‖ ^ 2 ≤ 1 / 2 ∧ iterB k ∈ cone2 := by
    intro k
    induction k with
    | zero => exact ⟨by rw [iterB, hx0_norm_sq]; norm_num, by rw [iterB, hx0_norm_sq], hx0_cone⟩
    | succ k ih =>
      rcases ih with ⟨hs_pos, hs_le, hcone⟩
      have hsq : ‖iterB (k + 1)‖ ^ 2 =
          (1 - (1 / 4 : ℝ) * ‖iterB k‖ ^ 2) ^ 2 * ‖iterB k‖ ^ 2 := by
        rw [iterB, norm_smul, mul_pow, Real.norm_of_nonneg (by linarith)]
      refine ⟨?_, ?_, smul_mem_cone2 (by linarith) hcone⟩
      · rw [hsq]
        exact mul_pos (sq_pos_of_pos (by linarith)) hs_pos
      · rw [hsq]
        have hc_sq : (1 - (1 / 4 : ℝ) * ‖iterB k‖ ^ 2) ^ 2 ≤ 1 := by nlinarith
        nlinarith
  have hs_anti : ∀ k, ‖iterB (k + 1)‖ ^ 2 ≤ ‖iterB k‖ ^ 2 := fun k ↦ by
    rcases hinv k with ⟨hs_pos, hs_le, _⟩
    rw [iterB, norm_smul, mul_pow, Real.norm_of_nonneg (by linarith)]
    have hc_sq : (1 - (1 / 4 : ℝ) * ‖iterB k‖ ^ 2) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hfb_anti : ∀ k, fB (iterB (k + 1)) ≤ fB (iterB k) := fun k ↦ by
    have h1 := hs_anti k
    have hnn := sq_nonneg ‖iterB (k + 1)‖
    rw [fB_apply, fB_apply]
    nlinarith [show ‖iterB (k + 1)‖ ^ 4 = (‖iterB (k + 1)‖ ^ 2) ^ 2 by ring,
      show ‖iterB k‖ ^ 4 = (‖iterB k‖ ^ 2) ^ 2 by ring]
  have hr_ge := f_le_rSeq hfb_anti
  have hbdd : ∃ cLb : ℝ, ∀ x ∈ cone2, cLb ≤ fB x := ⟨0, fun x _ ↦ by rw [fB_apply]; positivity⟩
  have hsa : IsStandingAssumption fB (VariationalAnalysis.charIndicator cone2) :=
    isStandingAssumption_charIndicator_iff.2
      ⟨contDiff_fB, ⟨0, zero_mem_cone2⟩, isClosed_cone2, hbdd, locallyLipschitz_gradient_fB⟩
  have hprm : IsNonmonotoneProxGradParams (VariationalAnalysis.charIndicator cone2) prm := by
    refine ⟨le_rfl, by norm_num, le_rfl, by norm_num, le_rfl, by norm_num, by norm_num,
      le_rfl, by norm_num, by norm_num, by norm_num, ?_⟩
    simp [prm]
  have htr : IsNonmonotoneProxGradSeq fB (VariationalAnalysis.charIndicator cone2) prm tr := by
    refine ⟨rfl, by simp [tr, prm, rSeq, iterB, hx0_cone], fun k ↦ ?_⟩
    have hstep_vec : iterB k - (1 / 4 : ℝ) • gradient fB (iterB k) = iterB (k + 1) := by
      rw [gradient_fB, smul_smul, iterB]
      module
    refine ⟨⟨le_rfl, le_rfl⟩, rfl, fun t ht ↦ ?_, fun t ht ↦ by dsimp [tr] at ht; omega, ?_,
      rfl, rfl, rfl, ⟨le_rfl, by norm_num⟩, ?_⟩
    · have hmem : tr.xTrial k t ∈ VariationalAnalysis.highOrderProxOp
          (VariationalAnalysis.charIndicator cone2) 2 (tr.gammaTrial k t)
          (tr.x k - tr.gammaTrial k t • gradient fB (tr.x k)) := by
        dsimp only [tr]
        rw [mem_highOrderProxOp_charIndicator_iff_mem_nearestPts (by norm_num), hstep_vec]
        exact VariationalAnalysis.self_mem_nearestPts (hinv (k + 1)).2.2
      refine ⟨hmem, ?_, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩
      dsimp only [tr, prm]
      have hres_eq : (1 / (1 / 4 : ℝ)) • (iterB (k + 1) - iterB k) - gradient fB (iterB (k + 1)) +
          gradient fB (iterB k) = -gradient fB (iterB (k + 1)) := by
        have h1 : (1 / (1 / 4 : ℝ)) • (iterB (k + 1) - iterB k) = -gradient fB (iterB k) := by
          rw [← hstep_vec, sub_sub_cancel_left, smul_neg, smul_smul]
          norm_num
        rw [h1]
        abel
      rw [hres_eq, norm_neg, gradient_fB, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      have hs_pos1 := (hinv (k + 1)).1
      exact mul_pos hs_pos1 (Real.sqrt_pos.2 hs_pos1 |>.trans_eq (Real.sqrt_sq (norm_nonneg _)))
    · dsimp only [tr]
      rw [compositeObj_apply, VariationalAnalysis.charIndicator_of_mem (hinv (k + 1)).2.2,
        add_zero, EReal.coe_le_coe_iff]
      rcases hinv k with ⟨hs_pos, hs_le, _⟩
      set u : ℝ := ‖iterB k‖ ^ 2
      have hdiff : iterB (k + 1) - iterB k = (-(1 / 4 : ℝ) * u) • iterB k := by
        rw [iterB]; module
      have hnorm_diff : ‖iterB (k + 1) - iterB k‖ ^ 2 = (1 / 16 : ℝ) * u ^ 3 := by
        rw [hdiff, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        dsimp [u]; ring
      have hnorm_next : ‖iterB (k + 1)‖ ^ 2 = (1 - u / 4) ^ 2 * u := by
        rw [iterB, norm_smul, mul_pow, Real.norm_of_nonneg (by linarith)]
        dsimp [u]; ring
      have hfb_next : fB (iterB (k + 1)) = (1 / 4 : ℝ) * (1 - u / 4) ^ 4 * u ^ 2 := by
        rw [fB_apply, show ‖iterB (k + 1)‖ ^ 4 = (‖iterB (k + 1)‖ ^ 2) ^ 2 by ring, hnorm_next]
        ring
      have hfb_cur : fB (iterB k) = (1 / 4 : ℝ) * u ^ 2 := by
        rw [fB_apply]; dsimp [u]; ring
      have hpoly : (1 / 4 : ℝ) * (1 - u / 4) ^ 4 + (3 / 32 : ℝ) * u ≤ 1 / 4 := by
        have h1 : (1 - u / 4) ^ 4 =
            1 - u + (3 / 8 : ℝ) * u ^ 2 - (1 / 16 : ℝ) * u ^ 3 + (1 / 256 : ℝ) * u ^ 4 := by
          ring
        rw [h1]
        have h2 : (5 / 32 : ℝ) - (3 / 32 : ℝ) * u + (1 / 64 : ℝ) * u ^ 2 -
            (1 / 1024 : ℝ) * u ^ 3 ≥ 0 := by
          nlinarith [sq_nonneg u]
        nlinarith [sq_nonneg u]
      have hdesc_f : fB (iterB (k + 1)) +
          (1 - 1 / 4 : ℝ) / (2 * (1 / 4 : ℝ)) * ‖iterB (k + 1) - iterB k‖ ^ 2 ≤ fB (iterB k) := by
        rw [hfb_next, hnorm_diff, hfb_cur]
        nlinarith [sq_nonneg u]
      linarith [hr_ge k]
    · dsimp only [tr, rSeq]
      rw [VariationalAnalysis.charIndicator_of_mem (hinv (k + 1)).2.2, EReal.toReal_zero, add_zero]
  have hsB_lim : Tendsto (fun k ↦ ‖iterB k‖ ^ 2) atTop (𝓝 0) := by
    let sB : ℕ → ℝ := fun k ↦ ‖iterB k‖ ^ 2
    have hs_anti_all : Antitone sB := antitone_nat_of_succ_le hs_anti
    have hs_bdd : BddBelow (Set.range sB) := ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩
    have hlimL : Tendsto sB atTop (𝓝 (⨅ k, sB k)) := tendsto_atTop_ciInf hs_anti_all hs_bdd
    set L : ℝ := ⨅ k, sB k
    have hL_nn : 0 ≤ L := le_ciInf fun k ↦ sq_nonneg _
    have hL_le : L ≤ 1 / 2 := (ciInf_le hs_bdd 0).trans (hinv 0).2.1
    have hstep_sq : ∀ k, sB (k + 1) = (1 - (1 / 4 : ℝ) * sB k) ^ 2 * sB k := fun k ↦ by
      rcases hinv k with ⟨hs_pos, hs_le, _⟩
      dsimp [sB]
      rw [iterB, norm_smul, mul_pow, Real.norm_of_nonneg (by linarith)]
    have hlim_rhs : Tendsto (fun k ↦ (1 - (1 / 4 : ℝ) * sB k) ^ 2 * sB k) atTop
        (𝓝 ((1 - (1 / 4 : ℝ) * L) ^ 2 * L)) :=
      (((tendsto_const_nhds.sub (tendsto_const_nhds.mul hlimL)).pow 2).mul hlimL)
    have hlim_lhs : Tendsto (fun k ↦ sB (k + 1)) atTop (𝓝 L) :=
      hlimL.comp (tendsto_add_atTop_nat 1)
    have hL_eq : L = (1 - (1 / 4 : ℝ) * L) ^ 2 * L :=
      tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun k ↦ (hstep_sq k).symm)
    have hL_zero : L = 0 := by
      rcases eq_or_lt_of_le hL_nn with h0 | hpos
      · exact h0.symm
      · have hsq_lt : (1 - (1 / 4 : ℝ) * L) ^ 2 < 1 := by nlinarith
        nlinarith
    rwa [hL_zero] at hlimL
  have hx_lim : Tendsto tr.x atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsB_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hrate := generalizedProjGrad_convergenceRate contDiff_fB ⟨0, zero_mem_cone2⟩ isClosed_cone2
    hbdd locallyLipschitz_gradient_fB hprm htr hx_lim.mapClusterPt (by norm_num)
    ⟨by norm_num, by norm_num⟩ hasKLDesingularizerAt_fB_zero
  exact ⟨fB, cone2, prm, tr, hsa, not_lipschitzWith_gradient_fB, hprm, htr, hx_lim.mapClusterPt,
    hasKLDesingularizerAt_fB_zero, hrate.1, hrate.2.2 (by norm_num)⟩

end WitnessB

end Papers.arxiv_2411_12376
