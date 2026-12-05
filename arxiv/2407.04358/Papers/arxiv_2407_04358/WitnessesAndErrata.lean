/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, Lin Xiao, "An Adaptive
   Stochastic Gradient Method with Non-negative Gauss-Newton Stepsizes", arXiv:2407.04358,
   https://arxiv.org/abs/2407.04358v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2407_04358.StochasticModel

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Square-Root Chain Rule, Gap-Regime Witnesses, Warmup Dynamics, and Source Discrepancies

Formalizes the square-root residual chain rule, minimizer-invariance of `interpolationGap`,
two-dimensional Euclidean witnesses across all `(Δ_pos, Δ_int)` and gradient-variance regimes,
joint intended-domain inhabitation for the convex, strongly convex, annealed, SPS, and non-convex
stochastic NGN theorems, single-step deterministic NGN stepsize warmup, and universal
counterexamples for the two compiled-source discrepancies in Antonio Orvieto and Lin Xiao,
"An Adaptive Stochastic Gradient Method with Non-negative Gauss-Newton Stepsizes"
(`arXiv:2407.04358`). All results hold under standard Lean axioms.

## Source correspondence

Read against `main.tex` (`arXiv:2407.04358`):

* `main.tex:312-313`: `hasFDerivAt_sqrt_obj`.
* `\label{eq:errors}` (`main.tex:785-792`): `interpolationGap_eq_of_isMinOn`,
  `exists_euclidean_fin2_gap_pos_zero_int_pos`, `exists_euclidean_fin2_gap_pos_pos_int_zero`,
  `exists_euclidean_fin2_joint_strongConvex_ngn_witness`.
* Remark (`main.tex:794-796`): `exists_finite_gaps_unbounded_stochGradVar`.
* Remark (`main.tex:917-919`): `exists_ngnStepsize_warmup_increase`.
* `\label{thm:stoc_nc}` (`main.tex:1124-1137`): `exists_euclidean_fin2_nonconvex_ngn_witness`.

## Formalization Notes

* `main.tex:865`: `isMaxOn_ngnEta_and_not_isMinOn` proves that for every `L > 0`,
  `σ = 1 / (2 * L)` maximizes `η_σ` on `(0, ∞)` (minimizing `1 / η_σ`) and never minimizes `η_σ`.
* `main.tex:1333`: `log_succ_lt_harmonic_sum` proves `ln (K + 1) < H_K` for every `K ≥ 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_04358

open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Set Topology
open scoped RealInnerProductSpace

/-- Chain-rule identity for the square-root residual `r(y) = √(f(y))` on any real inner product
space `H`: wherever `f` has Fréchet derivative `innerSL ℝ (g x)` and `0 < f x`, `r` has Fréchet
derivative `innerSL ℝ ((2 * √(f x))⁻¹ • g x)` and `2 * r x • ∇r(x) = g x`. -/
theorem hasFDerivAt_sqrt_obj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} {g : H → H} {x : H}
    (hd : HasFDerivAt f (innerSL ℝ (g x)) x) (hpos : 0 < f x) :
    let r : H → ℝ := fun y ↦ Real.sqrt (f y)
    HasFDerivAt r (innerSL ℝ ((2 * Real.sqrt (f x))⁻¹ • g x)) x ∧
      (2 * r x) • ((2 * Real.sqrt (f x))⁻¹ • g x) = g x := by
  intro r
  have h2r_ne : 2 * Real.sqrt (f x) ≠ 0 := by have := Real.sqrt_pos.2 hpos; positivity
  refine ⟨(hd.sqrt hpos.ne').congr_fderiv (by ext v; simp [one_div]), ?_⟩
  dsimp only [r]; rw [smul_smul, mul_inv_cancel₀ h2r_ne, one_smul]

/-- Invariance of `interpolationGap f` across global minimizers of `TauCeti.finiteSumObj f`. -/
theorem interpolationGap_eq_of_isMinOn {H : Type*} {N : ℕ} {f : Fin N → H → ℝ} {x₁ x₂ : H}
    (h₁ : IsMinOn (TauCeti.finiteSumObj f) univ x₁)
    (h₂ : IsMinOn (TauCeti.finiteSumObj f) univ x₂) :
    interpolationGap f x₁ = interpolationGap f x₂ := by
  linarith [isMinOn_univ_iff.1 h₁ x₂, isMinOn_univ_iff.1 h₂ x₁,
    interpolationGap_add_positionGap f x₁, interpolationGap_add_positionGap f x₂]

private lemma hasFDerivAt_shifted_quad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : ℝ) (c x : H) :
    HasFDerivAt (fun y : H ↦ (a / 2) * ‖y - c‖ ^ 2 + b) (innerSL ℝ (a • (x - c))) x := by
  have hsub := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const c
  have hnsq := (hasStrictFDerivAt_norm_sq (x - c)).hasFDerivAt
  refine (((hnsq.comp x hsub).const_mul (a / 2)).add_const b).congr_fderiv ?_
  ext v
  simp only [comp_apply, id_apply, smul_apply, innerSL_apply_apply, real_inner_smul_left,
    nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]; ring

private lemma hasLipschitzGrad_shifted_quad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {L a : ℝ} (ha : 0 ≤ a) (haL : a ≤ L) (b : ℝ) (c : H) :
    TauCeti.HasLipschitzGrad L (fun y : H ↦ (a / 2) * ‖y - c‖ ^ 2 + b)
      (fun y : H ↦ a • (y - c)) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨ha.trans haL, fun x ↦ hasFDerivAt_shifted_quad a b c x, fun x y ↦ ?_⟩
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg ha]
  exact mul_le_mul_of_nonneg_right haL (norm_nonneg _)

private lemma strongConvexOn_shifted_quad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b : ℝ) (c : H) :
    StrongConvexOn univ a (fun y : H ↦ (a / 2) * ‖y - c‖ ^ 2 + b) := by
  rw [strongConvexOn_univ_iff_first_order (fun x ↦ hasFDerivAt_shifted_quad a b c x)]; intro x y
  have hnorm : ‖x - c‖ ^ 2 = ‖y - c‖ ^ 2 + 2 * ⟪y - c, x - y⟫ + ‖x - y‖ ^ 2 := by
    rw [show x - c = (y - c) + (x - y) by abel, norm_add_sq_real]
  rw [hnorm, real_inner_smul_left]; linarith

private lemma convexOn_shifted_quad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (c : H) :
    ConvexOn ℝ univ (fun y : H ↦ (a / 2) * ‖y - c‖ ^ 2 + b) := by
  rw [← strongConvexOn_zero_iff_convexOn,
    strongConvexOn_univ_iff_first_order (fun x ↦ hasFDerivAt_shifted_quad a b c x)]; intro x y
  have hsc := (strongConvexOn_univ_iff_first_order
    (fun z ↦ hasFDerivAt_shifted_quad a b c z)).1 (strongConvexOn_shifted_quad a b c) x y
  have hnn : 0 ≤ (a / 2) * ‖x - y‖ ^ 2 := by positivity
  linarith

private lemma compInf_eq_of_isMinOn {H : Type*} {N : ℕ} {f : Fin N → H → ℝ} {i : Fin N} {c : H}
    (hmin : IsMinOn (f i) univ c) : compInf f i = f i c := by
  rw [compInf_def]
  exact le_antisymm
    (csInf_le ⟨f i c, by rintro _ ⟨y, rfl⟩; exact isMinOn_univ_iff.1 hmin y⟩ (mem_range_self c))
    (le_csInf ⟨f i c, mem_range_self c⟩ (by rintro _ ⟨y, rfl⟩; exact isMinOn_univ_iff.1 hmin y))

private lemma norm_sq_ec2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private def ec2Basis0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

private def symQuadObj (b : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun y ↦ ((1 : ℝ) / 2) * ‖y - ec2Basis0‖ ^ 2 + b,
    fun y ↦ ((1 : ℝ) / 2) * ‖y - (-ec2Basis0)‖ ^ 2 + b]

private def symQuadGrad : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  ![fun y ↦ (1 : ℝ) • (y - ec2Basis0), fun y ↦ (1 : ℝ) • (y - (-ec2Basis0))]

private lemma symQuad_props {b : ℝ} (hb : 0 ≤ b) :
    (∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (symQuadObj b i) (symQuadGrad i)) ∧
    (∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)), 0 ≤ symQuadObj b i x) ∧
    (∀ i : Fin 2, ConvexOn ℝ univ (symQuadObj b i)) ∧
    StrongConvexOn univ 1 (TauCeti.finiteSumObj (symQuadObj b)) ∧
    IsMinOn (TauCeti.finiteSumObj (symQuadObj b)) univ 0 ∧
    positionGap (symQuadObj b) = b ∧ interpolationGap (symQuadObj b) 0 = 1 / 2 := by
  have he₀_sq : ‖ec2Basis0‖ ^ 2 = 1 := by rw [norm_sq_ec2]; simp [ec2Basis0]
  have hf_eq : TauCeti.finiteSumObj (symQuadObj b) =
      fun y ↦ ((1 : ℝ) / 2) * ‖y - 0‖ ^ 2 + (b + 1 / 2) := by
    ext y; rw [TauCeti.finiteSumObj_def, Fin.sum_univ_two]; dsimp [symQuadObj]
    have h2 : ‖y - (-ec2Basis0)‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪y, ec2Basis0⟫ + ‖ec2Basis0‖ ^ 2 := by
      rw [sub_neg_eq_add, norm_add_sq_real]
    rw [norm_sub_sq_real y ec2Basis0, h2, he₀_sq, sub_zero]; ring
  have hc0 : compInf (symQuadObj b) 0 = b := by
    simpa [symQuadObj] using compInf_eq_of_isMinOn (f := symQuadObj b) (i := 0) (c := ec2Basis0)
      (isMinOn_univ_iff.2 fun y ↦ by simp [symQuadObj])
  have hc1 : compInf (symQuadObj b) 1 = b := by
    simpa [symQuadObj] using compInf_eq_of_isMinOn (f := symQuadObj b) (i := 1) (c := -ec2Basis0)
      (isMinOn_univ_iff.2 fun y ↦ by simp [symQuadObj])
  have hpos : positionGap (symQuadObj b) = b := by
    rw [positionGap_def, Fin.sum_univ_two, hc0, hc1]; ring
  refine ⟨Fin.forall_fin_two.2 ⟨hasLipschitzGrad_shifted_quad (by norm_num) le_rfl b ec2Basis0,
      hasLipschitzGrad_shifted_quad (by norm_num) le_rfl b (-ec2Basis0)⟩,
    Fin.forall_fin_two.2 ⟨fun x ↦ by dsimp [symQuadObj]; positivity,
      fun x ↦ by dsimp [symQuadObj]; positivity⟩,
    Fin.forall_fin_two.2 ⟨convexOn_shifted_quad (by norm_num) b ec2Basis0,
      convexOn_shifted_quad (by norm_num) b (-ec2Basis0)⟩,
    hf_eq ▸ strongConvexOn_shifted_quad 1 (b + 1 / 2) 0, ?_, hpos, ?_⟩
  · rw [hf_eq, isMinOn_univ_iff]; intro x
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add, sub_zero]
    linarith [sq_nonneg ‖x‖]
  · have hf0 : TauCeti.finiteSumObj (symQuadObj b) 0 = b + 1 / 2 := by rw [hf_eq]; simp
    linarith [interpolationGap_add_positionGap (symQuadObj b) 0]

/-- Concrete two-component problem on `EuclideanSpace ℝ (Fin 2)` whose components are
non-negative, `2`-smooth, and convex, whose global objective `TauCeti.finiteSumObj f` is
`1`-strongly convex with `interpolationGap f 0 = 0` and `positionGap f = 0`, yet whose pointwise
stochastic gradient variance `stochGradVar g` is unbounded above. -/
theorem exists_finite_gaps_unbounded_stochGradVar :
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad 2 (f i) (g i)) ∧
      (∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)), 0 ≤ f i x) ∧
      (∀ i : Fin 2, ConvexOn ℝ univ (f i)) ∧
      StrongConvexOn univ 1 (TauCeti.finiteSumObj f) ∧
      IsMinOn (TauCeti.finiteSumObj f) univ (0 : EuclideanSpace ℝ (Fin 2)) ∧
      (interpolationGap f (0 : EuclideanSpace ℝ (Fin 2)) = 0 ∧ positionGap f = 0) ∧
      ¬ BddAbove (Set.range (stochGradVar g)) := by
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    ![fun y ↦ ((2 : ℝ) / 2) * ‖y - 0‖ ^ 2 + 0, fun y ↦ ((0 : ℝ) / 2) * ‖y - 0‖ ^ 2 + 0]
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    ![fun y ↦ (2 : ℝ) • (y - 0), fun y ↦ (0 : ℝ) • (y - 0)]
  have hf_eq : TauCeti.finiteSumObj f = fun y ↦ ((1 : ℝ) / 2) * ‖y - 0‖ ^ 2 + 0 := by
    ext y; rw [TauCeti.finiteSumObj_def, Fin.sum_univ_two]; dsimp [f]; ring
  have hf_nn : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)), 0 ≤ f i x :=
    Fin.forall_fin_two.2 ⟨fun x ↦ by dsimp [f]; positivity, fun x ↦ by dsimp [f]; positivity⟩
  have hmin_i : ∀ i : Fin 2, IsMinOn (f i) univ (0 : EuclideanSpace ℝ (Fin 2)) :=
    Fin.forall_fin_two.2 ⟨isMinOn_univ_iff.2 fun x ↦ by simp [f],
      isMinOn_univ_iff.2 fun x ↦ by simp [f]⟩
  have hc0 : compInf f 0 = 0 := by simpa [f] using compInf_eq_of_isMinOn (hmin_i 0)
  have hc1 : compInf f 1 = 0 := by simpa [f] using compInf_eq_of_isMinOn (hmin_i 1)
  refine ⟨f, g, Fin.forall_fin_two.2 ⟨hasLipschitzGrad_shifted_quad (by norm_num) le_rfl 0 0,
      hasLipschitzGrad_shifted_quad le_rfl (by norm_num) 0 0⟩, hf_nn,
    Fin.forall_fin_two.2 ⟨convexOn_shifted_quad (by norm_num) 0 0,
      convexOn_shifted_quad le_rfl 0 0⟩,
    hf_eq ▸ strongConvexOn_shifted_quad 1 0 0, isMinOn_finiteSumObj_of_forall_isMinOn hmin_i,
    ⟨by rw [interpolationGap_def, Fin.sum_univ_two, hc0, hc1]; simp [f],
      by rw [positionGap_def, Fin.sum_univ_two, hc0, hc1]; norm_num⟩, ?_⟩
  rintro ⟨M, hM⟩
  let t : ℝ := max M 0 + 1
  let xt : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 t
  have hxt_norm : ‖xt‖ ^ 2 = t ^ 2 := by rw [norm_sq_ec2]; simp [xt]
  have hfg : TauCeti.finiteSumGrad g xt = xt := by
    rw [TauCeti.finiteSumGrad_def, Fin.sum_univ_two]; ext j; simp [g]
  have hvar : stochGradVar g xt = t ^ 2 := by
    rw [stochGradVar_def, Fin.sum_univ_two, hfg]
    have h0 : xt - g 0 xt = -xt := by dsimp [g]; rw [sub_zero, two_smul, sub_add_cancel_left]
    have h1 : xt - g 1 xt = xt := by simp [g]
    rw [h0, h1, norm_neg, hxt_norm]; ring
  have hle : t ^ 2 ≤ M := hvar ▸ hM (mem_range_self xt)
  have ht_ge1 : 1 ≤ t := by dsimp [t]; linarith [le_max_right M 0]
  have ht_gtM : M < t := by dsimp [t]; linarith [le_max_left M 0]
  nlinarith

/-- Two-dimensional Euclidean witness for the regime `positionGap f = 0` and
`0 < interpolationGap f xStar` on a `1`-strongly convex finite-sum problem with `1`-smooth
non-negative convex components. -/
theorem exists_euclidean_fin2_gap_pos_zero_int_pos :
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xStar : EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (f i) (g i)) ∧
      (∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)), 0 ≤ f i x) ∧
      (∀ i : Fin 2, ConvexOn ℝ univ (f i)) ∧
      StrongConvexOn univ 1 (TauCeti.finiteSumObj f) ∧
      IsMinOn (TauCeti.finiteSumObj f) univ xStar ∧
      positionGap f = 0 ∧ 0 < interpolationGap f xStar := by
  obtain ⟨hs, hnn, hcvx, hsc, hmin, hpos, hint⟩ := symQuad_props (le_rfl : (0 : ℝ) ≤ 0)
  exact ⟨symQuadObj 0, symQuadGrad, 0, hs, hnn, hcvx, hsc, hmin, hpos, by linarith⟩

/-- Two-dimensional Euclidean witness for the interpolating positive-offset regime
`0 < positionGap f` and `interpolationGap f xStar = 0` (`IsInterpolating f`) on a `1`-strongly
convex finite-sum problem with `1`-smooth non-negative convex components. -/
theorem exists_euclidean_fin2_gap_pos_pos_int_zero :
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xStar : EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (f i) (g i)) ∧
      (∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)), 0 ≤ f i x) ∧
      (∀ i : Fin 2, ConvexOn ℝ univ (f i)) ∧
      StrongConvexOn univ 1 (TauCeti.finiteSumObj f) ∧
      IsMinOn (TauCeti.finiteSumObj f) univ xStar ∧
      IsInterpolating f ∧ 0 < positionGap f ∧ interpolationGap f xStar = 0 := by
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    ![fun y ↦ ((1 : ℝ) / 2) * ‖y - 0‖ ^ 2 + 1, fun y ↦ ((1 : ℝ) / 2) * ‖y - 0‖ ^ 2 + 2]
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    ![fun y ↦ (1 : ℝ) • (y - 0), fun y ↦ (1 : ℝ) • (y - 0)]
  have hf_eq : TauCeti.finiteSumObj f = fun y ↦ ((1 : ℝ) / 2) * ‖y - 0‖ ^ 2 + 3 / 2 := by
    ext y; rw [TauCeti.finiteSumObj_def, Fin.sum_univ_two]; dsimp [f]; ring
  have hmin_i : ∀ i : Fin 2, IsMinOn (f i) univ (0 : EuclideanSpace ℝ (Fin 2)) :=
    Fin.forall_fin_two.2 ⟨isMinOn_univ_iff.2 fun y ↦ by simp [f],
      isMinOn_univ_iff.2 fun y ↦ by simp [f]⟩
  have hc0 : compInf f 0 = 1 := by simpa [f] using compInf_eq_of_isMinOn (hmin_i 0)
  have hc1 : compInf f 1 = 2 := by simpa [f] using compInf_eq_of_isMinOn (hmin_i 1)
  have hbdd : ∀ i : Fin 2, BddBelow (Set.range (f i)) := fun i ↦
    ⟨0, by rintro _ ⟨y, rfl⟩; fin_cases i <;> dsimp [f] <;> positivity⟩
  exact ⟨f, g, 0,
    Fin.forall_fin_two.2 ⟨hasLipschitzGrad_shifted_quad (by norm_num) le_rfl 1 0,
      hasLipschitzGrad_shifted_quad (by norm_num) le_rfl 2 0⟩,
    Fin.forall_fin_two.2 ⟨fun x ↦ by dsimp [f]; positivity, fun x ↦ by dsimp [f]; positivity⟩,
    Fin.forall_fin_two.2 ⟨convexOn_shifted_quad (by norm_num) 1 0,
      convexOn_shifted_quad (by norm_num) 2 0⟩,
    hf_eq ▸ strongConvexOn_shifted_quad 1 (3 / 2) 0,
    isMinOn_finiteSumObj_of_forall_isMinOn hmin_i, isInterpolating_iff.2 ⟨0, hmin_i⟩,
    by rw [positionGap_def, Fin.sum_univ_two, hc0, hc1]; norm_num,
    (forall_isMinOn_iff_interpolationGap_eq_zero (by decide) hbdd 0).1 hmin_i⟩

/-- Joint intended-domain inhabitation on `EuclideanSpace ℝ (Fin 2)` (`N = 2`) with
`P = uniformTrajectoryMeasure 2 (by decide)` satisfying all hypotheses of the convex, strongly
convex, annealed-regularization, and stochastic Polyak theorems simultaneously, with strictly
positive `interpolationGap` and `positionGap`, active large-`σ` threshold `1 / (2 * L) < σ`,
`xInit ≠ xStar`, and initial `stochNgnStepsize` strictly inside `(σ / (1 + σ * L), σ)`. -/
theorem exists_euclidean_fin2_joint_strongConvex_ngn_witness :
    let P := uniformTrajectoryMeasure 2 (by decide)
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xStar xInit : EuclideanSpace ℝ (Fin 2)) (L μ σ γ_b : ℝ),
      let x₀ : (ℕ → Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ xInit
      let idx : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
      0 < L ∧ 0 < μ ∧ 0 < σ ∧ 1 / (2 * L) < σ ∧ 0 < γ_b ∧
      0 < μ * ngnRho σ L ∧ μ * ngnRho σ L < 1 ∧
      0 < μ * min (1 / (2 * L)) γ_b ∧ μ * min (1 / (2 * L)) γ_b < 1 ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
      (∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)), 0 ≤ f i x) ∧
      (∀ i : Fin 2, ConvexOn ℝ univ (f i)) ∧
      StrongConvexOn univ μ (TauCeti.finiteSumObj f) ∧
      IsMinOn (TauCeti.finiteSumObj f) univ xStar ∧
      0 < interpolationGap f xStar ∧ 0 < positionGap f ∧ xInit ≠ xStar ∧
      IsUniformIndexSampling P x₀ idx ∧ StronglyMeasurable x₀ ∧
      Integrable (fun ω ↦ ‖x₀ ω - xStar‖ ^ 2) P ∧
      (∀ ω, stochNgnStepsize σ f g x₀ idx 0 ω ∈ Ioo (σ / (1 + σ * L)) σ) := by
  intro P; let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  obtain ⟨hs, hnn, hcvx, hsc, hmin, hpos, hint⟩ := symQuad_props (zero_le_one : (0 : ℝ) ≤ 1)
  refine ⟨symQuadObj 1, symQuadGrad, 0, e₁, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by rw [ngnRho_def]; norm_num, by rw [ngnRho_def]; norm_num,
    by norm_num, by norm_num, hs, hnn, hcvx, hsc, hmin, by linarith, by linarith, ?_,
    isUniformIndexSampling_trajectory (N := 2) (by decide) e₁, stronglyMeasurable_const,
    integrable_const _, ?_⟩
  · intro heq; simpa [e₁] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq
  · intro ω; rw [stochNgnStepsize_def, stochNgnIter_zero]
    have hnorm0 : ‖e₁ - ec2Basis0‖ ^ 2 = 2 := by rw [norm_sq_ec2]; simp [ec2Basis0, e₁]; norm_num
    have hnorm1 : ‖e₁ - (-ec2Basis0)‖ ^ 2 = 2 := by
      rw [norm_sq_ec2]; simp [ec2Basis0, e₁]; norm_num
    have hstep : ngnStepsize 1 (symQuadObj 1 (ω 0)) (symQuadGrad (ω 0)) e₁ = 2 / 3 := by
      rcases Fin.eq_zero_or_eq_succ (ω 0) with hω | ⟨j, hj⟩
      · rw [hω, ngnStepsize_def]; dsimp [symQuadObj, symQuadGrad]; rw [one_smul, hnorm0]; norm_num
      · rw [Fin.eq_zero j] at hj
        rw [hj, show Fin.succ (0 : Fin 1) = (1 : Fin 2) from rfl, ngnStepsize_def]
        dsimp [symQuadObj, symQuadGrad]; rw [one_smul, hnorm1]; norm_num
    rw [hstep]; constructor <;> norm_num

private lemma hasLipschitzGrad_one_sub_cos_coord (a L : ℝ) (ha : 0 ≤ a) (haL : a ≤ L) :
    TauCeti.HasLipschitzGrad L
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ a * (1 - Real.cos (x.ofLp 0)))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.single 0 (a * Real.sin (x.ofLp 0))) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  rw [TauCeti.hasLipschitzGrad_iff]; refine ⟨ha.trans haL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hcos := (Real.hasDerivAt_cos (p₀ x)).comp_hasFDerivAt x p₀.hasFDerivAt
    have h1 := ((hasFDerivAt_const (1 : ℝ) x).sub hcos).const_mul a
    refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    ext v
    have hin : ⟪EuclideanSpace.single (0 : Fin 2) (a * Real.sin (x.ofLp 0)), v⟫ =
        (a * Real.sin (x.ofLp 0)) * v.ofLp 0 := by rw [EuclideanSpace.inner_single_left]; simp
    simp only [smul_apply, sub_apply, zero_apply, innerSL_apply_apply, smul_eq_mul, hin]
    change a * (0 - -Real.sin (x.ofLp 0) * v.ofLp 0) = a * Real.sin (x.ofLp 0) * v.ofLp 0; ring
  · let gx := EuclideanSpace.single (0 : Fin 2) (a * Real.sin (x.ofLp 0))
    let gy := EuclideanSpace.single (0 : Fin 2) (a * Real.sin (y.ofLp 0))
    have hdiff_sq : ‖gx - gy‖ ^ 2 = (a * |Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)|) ^ 2 := by
      rw [norm_sq_ec2, mul_pow, sq_abs]; simp [gx, gy]; ring
    have hnorm_eq : ‖gx - gy‖ = a * |Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)| := by
      have : 0 ≤ a * |Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)| := by positivity
      nlinarith [norm_nonneg (gx - gy)]
    have hcoord_le : |x.ofLp 0 - y.ofLp 0| ≤ ‖x - y‖ := by
      have hsq : (x.ofLp 0 - y.ofLp 0) ^ 2 ≤ ‖x - y‖ ^ 2 := by
        rw [norm_sq_ec2]; simp only [PiLp.sub_apply]; linarith [sq_nonneg (x.ofLp 1 - y.ofLp 1)]
      nlinarith [abs_nonneg (x.ofLp 0 - y.ofLp 0), norm_nonneg (x - y),
        sq_abs (x.ofLp 0 - y.ofLp 0)]
    calc ‖gx - gy‖
        = a * |Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)| := hnorm_eq
      _ ≤ a * |x.ofLp 0 - y.ofLp 0| := mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) ha
      _ ≤ a * ‖x - y‖ := mul_le_mul_of_nonneg_left hcoord_le ha
      _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_right haL (norm_nonneg _)

/-- Genuine two-dimensional non-convex intended-domain witness on `EuclideanSpace ℝ (Fin 2)`
(`N = 2`) with `P = uniformTrajectoryMeasure 2 (by decide)` satisfying all hypotheses of the
non-convex stochastic NGN convergence theorem while `TauCeti.finiteSumObj f` is provably not
convex (`¬ ConvexOn ℝ univ (TauCeti.finiteSumObj f)`) and `0 < stochGradNoiseSq g`. -/
theorem exists_euclidean_fin2_nonconvex_ngn_witness :
    let P := uniformTrajectoryMeasure 2 (by decide)
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xInit : EuclideanSpace ℝ (Fin 2)) (L σ : ℝ),
      let x₀ : (ℕ → Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ xInit
      let idx : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
      0 < L ∧ 0 < σ ∧ σ ≤ 1 / (2 * L) ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad L (f i) (g i)) ∧
      (∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)), 0 ≤ f i x) ∧
      ¬ ConvexOn ℝ univ (TauCeti.finiteSumObj f) ∧
      BddAbove (Set.range (stochGradVar g)) ∧ 0 < stochGradNoiseSq g ∧
      IsUniformIndexSampling P x₀ idx ∧ StronglyMeasurable x₀ ∧
      Integrable (fun ω ↦ TauCeti.finiteSumObj f (x₀ ω)) P := by
  intro P
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    ![fun x ↦ 1 * (1 - Real.cos (x.ofLp 0)), fun x ↦ 2 * (1 - Real.cos (x.ofLp 0))]
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    ![fun x ↦ EuclideanSpace.single 0 (1 * Real.sin (x.ofLp 0)),
      fun x ↦ EuclideanSpace.single 0 (2 * Real.sin (x.ofLp 0))]
  let xInit : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (Real.pi / 2)
  have hvar_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      stochGradVar g x = (1 / 4) * Real.sin (x.ofLp 0) ^ 2 := fun x ↦ by
    have hfg : TauCeti.finiteSumGrad g x =
        EuclideanSpace.single 0 ((3 / 2) * Real.sin (x.ofLp 0)) := by
      rw [TauCeti.finiteSumGrad_def, Fin.sum_univ_two]; ext j; fin_cases j
      · simp [g]; ring
      · simp [g]
    rw [stochGradVar_def, Fin.sum_univ_two, hfg, norm_sq_ec2, norm_sq_ec2]; simp [g]; ring
  have hbdd_var : BddAbove (Set.range (stochGradVar g)) :=
    ⟨1 / 4, by rintro _ ⟨x, rfl⟩; rw [hvar_eq]; linarith [Real.sin_sq_le_one (x.ofLp 0)]⟩
  refine ⟨f, g, xInit, 2, 1 / 4, by norm_num, by norm_num, by norm_num,
    Fin.forall_fin_two.2 ⟨hasLipschitzGrad_one_sub_cos_coord 1 2 (by norm_num) (by norm_num),
      hasLipschitzGrad_one_sub_cos_coord 2 2 (by norm_num) le_rfl⟩,
    Fin.forall_fin_two.2 ⟨fun x ↦ by dsimp [f]; linarith [Real.cos_le_one (x.ofLp 0)],
      fun x ↦ by dsimp [f]; linarith [Real.cos_le_one (x.ofLp 0)]⟩,
    ?_, hbdd_var, ?_, isUniformIndexSampling_trajectory (N := 2) (by decide) xInit,
    stronglyMeasurable_const, integrable_const _⟩
  · intro hconv
    let u : EuclideanSpace ℝ (Fin 2) := 0
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (2 * Real.pi)
    have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = EuclideanSpace.single 0 Real.pi := by
      ext j; fin_cases j <;> simp [u, v]
    have hineq := hconv.2 (mem_univ u) (mem_univ v) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hfu : TauCeti.finiteSumObj f u = 0 := by
      rw [TauCeti.finiteSumObj_def, Fin.sum_univ_two]; simp [f, u]
    have hfv : TauCeti.finiteSumObj f v = 0 := by
      rw [TauCeti.finiteSumObj_def, Fin.sum_univ_two]; simp [f, v, Real.cos_two_pi]
    have hfm : TauCeti.finiteSumObj f (EuclideanSpace.single 0 Real.pi) = 3 := by
      rw [TauCeti.finiteSumObj_def, Fin.sum_univ_two]; simp [f, Real.cos_pi]; norm_num
    rw [hmid, hfu, hfv, hfm] at hineq; norm_num at hineq
  · have hval : stochGradVar g xInit = 1 / 4 := by
      rw [hvar_eq]; simp [xInit, Real.sin_pi_div_two]
    linarith [hval ▸ stochGradVar_le_stochGradNoiseSq hbdd_var xInit]

/-- On `EuclideanSpace ℝ (Fin 2)`, the anisotropic strongly convex quadratic
`f(x) = (1 / 2) * (10 * x₀² + x₁²)` exhibits strict single-step NGN stepsize warmup
`ngnStepsize 1 f g x₀ < ngnStepsize 1 f g (ngnIter 1 f g x₀ 1)` from `x₀ = (1, 1)` under
constant regularization `σ = 1`. -/
theorem exists_ngnStepsize_warmup_increase :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2)),
      TauCeti.HasLipschitzGrad 10 f g ∧ (∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ f x) ∧
      StrongConvexOn univ 1 f ∧ ConvexOn ℝ univ f ∧
      ngnStepsize 1 f g x₀ < ngnStepsize 1 f g (ngnIter 1 f g x₀ 1) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * (10 * (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2)
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ EuclideanSpace.single 0 (10 * x.ofLp 0) + EuclideanSpace.single 1 (x.ofLp 1)
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  have hin_g : ∀ x v : EuclideanSpace ℝ (Fin 2),
      ⟪g x, v⟫ = (10 * x.ofLp 0) * v.ofLp 0 + x.ofLp 1 * v.ofLp 1 := fun x v ↦ by
    dsimp [g]; rw [inner_add_left, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left]; simp
  have hfd : ∀ x : EuclideanSpace ℝ (Fin 2), HasFDerivAt f (innerSL ℝ (g x)) x := fun x ↦ by
    have hd0 := p₀.hasFDerivAt (x := x) |>.mul (p₀.hasFDerivAt (x := x))
    have hd1 := p₁.hasFDerivAt (x := x) |>.mul (p₁.hasFDerivAt (x := x))
    have hsum := ((hd0.const_mul (10 : ℝ)).add hd1).const_mul (1 / 2 : ℝ)
    refine (hsum.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ ?_)
    · ext v; simp only [smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul, hin_g x v]
      change (1 / 2 : ℝ) * (10 * (x.ofLp 0 * v.ofLp 0 + x.ofLp 0 * v.ofLp 0) +
        (x.ofLp 1 * v.ofLp 1 + x.ofLp 1 * v.ofLp 1)) = _; ring
    · dsimp [f, p₀, p₁]; ring
  have hsmooth : TauCeti.HasLipschitzGrad 10 f g := by
    rw [TauCeti.hasLipschitzGrad_iff]; refine ⟨by norm_num, hfd, fun x y ↦ ?_⟩
    have hsq : ‖g x - g y‖ ^ 2 ≤ (10 * ‖x - y‖) ^ 2 := by
      rw [norm_sq_ec2, mul_pow, norm_sq_ec2]
      simp only [g, PiLp.sub_apply, PiLp.add_apply, PiLp.ofLp_single, Pi.single_eq_same,
        Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne, one_ne_zero,
        add_zero, zero_add]
      nlinarith [sq_nonneg (x.ofLp 1 - y.ofLp 1)]
    nlinarith [norm_nonneg (g x - g y), norm_nonneg (x - y)]
  have hsc : StrongConvexOn univ 1 f := by
    rw [strongConvexOn_univ_iff_first_order hfd]; intro x y; rw [hin_g y (x - y), norm_sq_ec2]
    simp only [f, WithLp.ofLp_sub, Pi.sub_apply]; nlinarith [sq_nonneg (x.ofLp 0 - y.ofLp 0)]
  have hconv : ConvexOn ℝ univ f := by
    rw [← strongConvexOn_zero_iff_convexOn, strongConvexOn_univ_iff_first_order hfd]
    intro x y; linarith [(strongConvexOn_univ_iff_first_order hfd).1 hsc x y, sq_nonneg ‖x - y‖]
  refine ⟨f, g, x₀, hsmooth, fun x ↦ by dsimp [f]; positivity, hsc, hconv, ?_⟩
  have hfx0 : f x₀ = 11 / 2 := by simp [f, x₀]; norm_num
  have hgx0_sq : ‖g x₀‖ ^ 2 = 101 := by rw [norm_sq_ec2]; simp [g, x₀]; norm_num
  have hγ0 : ngnStepsize 1 f g x₀ = 11 / 112 := by rw [ngnStepsize_def, hfx0, hgx0_sq]; norm_num
  let x₁ : EuclideanSpace ℝ (Fin 2) := ngnIter 1 f g x₀ 1
  have hx1_eq : x₁ = ngnStep 1 f g x₀ := by simp [x₁]
  have hx1_0 : x₁.ofLp 0 = 1 / 56 := by rw [hx1_eq, ngnStep_def, hγ0]; simp [g, x₀]; norm_num
  have hx1_1 : x₁.ofLp 1 = 101 / 112 := by rw [hx1_eq, ngnStep_def, hγ0]; simp [g, x₀]; norm_num
  have hfx1 : f x₁ = 10241 / 25088 := by dsimp [f]; rw [hx1_0, hx1_1]; norm_num
  have hgx1_sq : ‖g x₁‖ ^ 2 = 10601 / 12544 := by
    rw [norm_sq_ec2]; simp [g, hx1_0, hx1_1]; norm_num
  have hγ1 : ngnStepsize 1 f g x₁ = 10241 / 20842 := by
    rw [ngnStepsize_def, hfx1, hgx1_sq]; norm_num
  change ngnStepsize 1 f g x₀ < ngnStepsize 1 f g x₁; rw [hγ0, hγ1]; norm_num

/-- Strict logarithmic lower bound on every positive harmonic number: for every `K : ℕ` with
`1 ≤ K`, `Real.log ((K : ℝ) + 1) < ∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1)`. -/
theorem log_succ_lt_harmonic_sum {K : ℕ} (hK : 1 ≤ K) :
    Real.log ((K : ℝ) + 1) < ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) := by
  have hterm : ∀ k ∈ Finset.range K,
      Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k : ℝ) + 1) < (1 : ℝ) / ((k : ℝ) + 1) := by
    intro k _
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hquot_ne : ((k : ℝ) + 2) / ((k : ℝ) + 1) ≠ 1 := by
      intro heq; linarith [(div_eq_one_iff_eq hk1_pos.ne').1 heq]
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hk2_pos hk1_pos) hquot_ne
    rw [Real.log_div hk2_pos.ne' hk1_pos.ne'] at hlt
    have hsub : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = (1 : ℝ) / ((k : ℝ) + 1) := by
      field_simp [hk1_pos.ne']; ring
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    rw [hcast]; linarith
  have hsum := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 (by omega)) hterm
  rw [Finset.sum_range_sub (fun n : ℕ ↦ Real.log ((n : ℝ) + 1)) K] at hsum
  simpa using hsum

/-- For every `L > 0`, `σStar := 1 / (2 * L)` belongs to `Ioi 0`, maximizes `σ ↦ ngnEta σ L` on
`Ioi 0` (and hence minimizes the sublinear rate factor `σ ↦ (ngnEta σ L)⁻¹` on `Ioi 0`), and is
never a minimizer of `σ ↦ ngnEta σ L` on `Ioi 0`. -/
theorem isMaxOn_ngnEta_and_not_isMinOn {L : ℝ} (hL : 0 < L) :
    let σStar := 1 / (2 * L)
    σStar ∈ Ioi (0 : ℝ) ∧ IsMaxOn (fun σ ↦ ngnEta σ L) (Ioi 0) σStar ∧
      IsMinOn (fun σ ↦ (ngnEta σ L)⁻¹) (Ioi 0) σStar ∧
      ¬ IsMinOn (fun σ ↦ ngnEta σ L) (Ioi 0) σStar := by
  intro σStar
  have hσStar_pos : 0 < σStar := by dsimp [σStar]; positivity
  have hval_star : ngnEta σStar L = 1 / (4 * L) := by
    rw [ngnEta_def]; dsimp [σStar]; field_simp [hL.ne']; ring
  have hmax : IsMaxOn (fun σ ↦ ngnEta σ L) (Ioi 0) σStar := by
    intro σ hσ; have hσ_pos : 0 < σ := hσ
    change ngnEta σ L ≤ ngnEta σStar L; rw [hval_star, ngnEta_def]
    rw [div_le_div_iff₀ (by positivity : 0 < (1 + 2 * σ * L) ^ 2) (by positivity : 0 < 4 * L)]
    nlinarith [sq_nonneg (1 - 2 * σ * L)]
  have hmin_inv : IsMinOn (fun σ ↦ (ngnEta σ L)⁻¹) (Ioi 0) σStar :=
    fun _ hσ ↦ inv_anti₀ (ngnEta_pos hσ hL.le) (hmax hσ)
  have hnot_min : ¬ IsMinOn (fun σ ↦ ngnEta σ L) (Ioi 0) σStar := by
    intro hmin
    have hle : ngnEta σStar L ≤ ngnEta (1 / L) L := hmin (div_pos one_pos hL)
    have hval_1L : ngnEta (1 / L) L = 2 / (9 * L) := by
      rw [ngnEta_def]; field_simp [hL.ne']; ring
    rw [hval_star, hval_1L, div_le_div_iff₀ (by positivity) (by positivity)] at hle; linarith
  exact ⟨hσStar_pos, hmax, hmin_inv, hnot_min⟩

end Papers.arxiv_2407_04358

end
