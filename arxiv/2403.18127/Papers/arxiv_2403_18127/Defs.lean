module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Feng, Nuoya Xiong, Zhijie Zhang, Wei
   Chen, "A Correction of Pseudo Log-Likelihood Method", arXiv:2403.18127 (v1),
   https://arxiv.org/abs/2403.18127. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions and First-Order API for Pseudo Log-Likelihood Estimation

This module defines the mathematical objects and baseline calculus/convexity API for generalized
linear pseudo log-likelihood estimation over `[0, 1]^d` covariates and its two-stage logarithmic
tail modification (`arXiv:2403.18127v1`).

## Main declarations

- `Papers.«arxiv-2403.18127».unitCube`: the covariate hypercube `[0, 1]^d` in
  `EuclideanSpace ℝ (Fin d)`, together with compactness, convexity, and inner-product bounds.
- `Papers.«arxiv-2403.18127».pseudoCumulant`: the integral primitive `m(x) = ∫ t in 0..x, μ t`
  (written piecewise over `0 ≤ x` and `x < 0` with corrected negative-branch integration limits),
  its derivatives, and its global convexity when `μ` is monotone.
- `Papers.«arxiv-2403.18127».pseudoLogLikelihood`: the empirical pseudo log-likelihood objective
  `H(θ) = ∑ i, (y i * ⟪x i, θ⟫_ℝ - m ⟪x i, θ⟫_ℝ)`, its gradient, concavity, and global
  maximizer characterization via the estimating equation.
- `Papers.«arxiv-2403.18127».linkBallInfDeriv`: the local slope infimum
  `κ = inf { μ'(⟪x, θ⟫_ℝ) | x ∈ [0, 1]^d, ‖θ - θStar‖ ≤ 1 }`.
- `Papers.«arxiv-2403.18127».upperTailExtend`, `Papers.«arxiv-2403.18127».lowerTailExtend`,
  `Papers.«arxiv-2403.18127».upperConvert`, `Papers.«arxiv-2403.18127».lowerConvert`,
  `Papers.«arxiv-2403.18127».correctedLink`: the two-stage piecewise logarithmic tail extension
  converting a bounded monotone twice-differentiable link `μ` into an unbounded link `h`.

## Source correspondence

- `\label{sec.problem}`: `unitCube`, `pseudoCumulant`, `pseudoLogLikelihood`, and
  `isMaxOn_pseudoLogLikelihood_iff`.
- `\label{asm.1}`: `linkBallInfDeriv` and `linkBallInfDeriv_pos_iff`.
- `\label{lemma.1}`, `\label{lemma.2}`: `upperTailExtend`, `lowerTailExtend`, `upperConvert`,
  `lowerConvert`, `correctedLink`.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2403_18127

/-! ### Covariate hypercube and ReLU inner-product range -/

/-- The covariate hypercube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional equality for `unitCube`. -/
theorem unitCube_def (d : ℕ) :
    unitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} :=
  rfl

/-- Membership characterization for `unitCube`. -/
@[simp, grind =]
theorem mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 :=
  Iff.rfl

/-- The origin belongs to `unitCube d`. -/
theorem zero_mem_unitCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCube d := by
  intro i
  simp

/-- Standard basis vectors belong to `unitCube d`. -/
theorem single_mem_unitCube {d : ℕ} (i : Fin d) :
    EuclideanSpace.single i (1 : ℝ) ∈ unitCube d := by
  intro j
  simp only [EuclideanSpace.single, PiLp.single_apply]
  split_ifs <;> simp

/-- `unitCube d` is nonempty for every dimension `d`. -/
theorem unitCube_nonempty (d : ℕ) : (unitCube d).Nonempty :=
  ⟨0, zero_mem_unitCube d⟩

/-- `unitCube d` is convex over `ℝ`. -/
theorem convex_unitCube (d : ℕ) : Convex ℝ (unitCube d) := by
  intro x hx y hy a b ha hb hab i
  have h1 : (0 : ℝ) ≤ a * x i + b * y i :=
    add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1)
  have h2 : a * x i + b * y i ≤ 1 := by
    calc
      a * x i + b * y i ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha)
          (mul_le_mul_of_nonneg_left (hy i).2 hb)
      _ = 1 := by rw [← add_mul, hab, one_mul]
  exact ⟨h1, h2⟩

/-- `unitCube d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  have himg :
      (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ''
          Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) =
        unitCube d := by
    ext x
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const,
      mem_unitCube_iff]
    exact ⟨fun ⟨f, hf, hfx⟩ i ↦ hfx ▸ hf i, fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩⟩
  rw [← himg]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))

/-- For any `x ∈ unitCube d`, the inner product `⟪x, θStar⟫_ℝ` lies in the ReLU range
`[-∑ i, max 0 (-θStar i), ∑ i, max 0 (θStar i)]`. -/
theorem inner_mem_Icc_relu {d : ℕ} {x θStar : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) :
    inner ℝ x θStar ∈
      Set.Icc (- ∑ i : Fin d, max 0 (- θStar i)) (∑ i : Fin d, max 0 (θStar i)) := by
  rw [PiLp.inner_apply]
  refine ⟨?_, ?_⟩
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    have hxi := (mem_unitCube_iff.mp hx) i
    rcases le_total 0 (θStar i) with hθ | hθ
    · have hmax : max 0 (-θStar i) = 0 := max_eq_left (neg_nonpos.mpr hθ)
      rw [hmax, neg_zero]
      exact mul_nonneg hθ hxi.1
    · have hmax : max 0 (-θStar i) = -θStar i := max_eq_right (neg_nonneg.mpr hθ)
      rw [hmax, neg_neg]
      calc
        θStar i = θStar i * 1 := (mul_one _).symm
        _ ≤ θStar i * x i := mul_le_mul_of_nonpos_left hxi.2 hθ
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    have hxi := (mem_unitCube_iff.mp hx) i
    rcases le_total 0 (θStar i) with hθ | hθ
    · have hmax : max 0 (θStar i) = θStar i := max_eq_right hθ
      rw [hmax]
      calc
        θStar i * x i ≤ θStar i * 1 := mul_le_mul_of_nonneg_left hxi.2 hθ
        _ = θStar i := mul_one _
    · have hmax : max 0 (θStar i) = 0 := max_eq_left hθ
      rw [hmax]
      exact mul_nonpos_of_nonpos_of_nonneg hθ hxi.1

/-- There exists `x ∈ unitCube d` attaining the upper ReLU bound `∑ i, max 0 (θStar i)`. -/
theorem exists_mem_unitCube_inner_eq_sum_relu {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) :
    ∃ x ∈ unitCube d, inner ℝ x θStar = ∑ i : Fin d, max 0 (θStar i) := by
  refine ⟨WithLp.toLp 2 (fun i : Fin d ↦ if 0 ≤ θStar i then 1 else 0), fun i ↦ ?_, ?_⟩
  · simp only
    split_ifs <;> simp
  · rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    split_ifs with h
    · simp [max_eq_right h]
    · have hlt : θStar i < 0 := lt_of_not_ge h
      simp [max_eq_left hlt.le]

/-- There exists `x ∈ unitCube d` attaining the lower ReLU bound `-∑ i, max 0 (-θStar i)`. -/
theorem exists_mem_unitCube_inner_eq_neg_sum_relu {d : ℕ} (θStar : EuclideanSpace ℝ (Fin d)) :
    ∃ x ∈ unitCube d, inner ℝ x θStar = - ∑ i : Fin d, max 0 (- θStar i) := by
  refine ⟨WithLp.toLp 2 (fun i : Fin d ↦ if θStar i < 0 then 1 else 0), fun i ↦ ?_, ?_⟩
  · simp only
    split_ifs <;> simp
  · rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    split_ifs with h
    · have hnn : 0 ≤ -θStar i := neg_nonneg.mpr h.le
      simp [max_eq_right hnn]
    · have hge : 0 ≤ θStar i := le_of_not_gt h
      have hnp : -θStar i ≤ 0 := neg_nonpos.mpr hge
      simp [max_eq_left hnp]

/-! ### Cumulant primitive and pseudo log-likelihood objective -/

/-- The cumulant primitive `m(x)` associated to a link function `μ : ℝ → ℝ`:
`∫ t in 0..x, μ t` for `0 ≤ x` and `- ∫ t in x..0, μ t` for `x < 0`. -/
noncomputable def pseudoCumulant (μ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then ∫ t in (0 : ℝ)..x, μ t else - ∫ t in x..(0 : ℝ), μ t

/-- Definitional equality for `pseudoCumulant`. -/
theorem pseudoCumulant_def (μ : ℝ → ℝ) (x : ℝ) :
    pseudoCumulant μ x =
      if 0 ≤ x then ∫ t in (0 : ℝ)..x, μ t else - ∫ t in x..(0 : ℝ), μ t :=
  rfl

/-- `pseudoCumulant μ x` equals the interval integral `∫ t in 0..x, μ t` for all `x : ℝ`. -/
theorem pseudoCumulant_eq_intervalIntegral (μ : ℝ → ℝ) (x : ℝ) :
    pseudoCumulant μ x = ∫ t in (0 : ℝ)..x, μ t := by
  rw [pseudoCumulant_def]
  split_ifs
  · rfl
  · rw [intervalIntegral.integral_symm, neg_neg]

/-- At `0`, `pseudoCumulant μ 0 = 0`. -/
@[simp, grind =]
theorem pseudoCumulant_zero (μ : ℝ → ℝ) : pseudoCumulant μ 0 = 0 := by
  simp [pseudoCumulant_eq_intervalIntegral]

/-- If `μ` is continuous, `pseudoCumulant μ` is differentiable everywhere with derivative `μ`. -/
theorem hasDerivAt_pseudoCumulant {μ : ℝ → ℝ} (hμ : Continuous μ) (x : ℝ) :
    HasDerivAt (pseudoCumulant μ) (μ x) x := by
  have heq : pseudoCumulant μ = fun z ↦ ∫ t in (0 : ℝ)..z, μ t :=
    funext (pseudoCumulant_eq_intervalIntegral μ)
  rw [heq]
  exact intervalIntegral.integral_hasDerivAt_right (hμ.intervalIntegrable 0 x)
    (hμ.stronglyMeasurableAtFilter _ _) hμ.continuousAt

/-- Closed-form derivative `deriv (pseudoCumulant μ) = μ` when `μ` is continuous. -/
theorem deriv_pseudoCumulant {μ : ℝ → ℝ} (hμ : Continuous μ) :
    deriv (pseudoCumulant μ) = μ :=
  funext fun x ↦ (hasDerivAt_pseudoCumulant hμ x).deriv

/-- If `μ` is differentiable everywhere, `deriv (pseudoCumulant μ)` has derivative `deriv μ`. -/
theorem hasDerivAt_deriv_pseudoCumulant {μ : ℝ → ℝ} (hμ : Differentiable ℝ μ) (x : ℝ) :
    HasDerivAt (deriv (pseudoCumulant μ)) (deriv μ x) x := by
  rw [deriv_pseudoCumulant hμ.continuous]
  exact (hμ x).hasDerivAt

/-- If `μ` is monotone non-decreasing, `pseudoCumulant μ` is globally convex on `ℝ`. -/
theorem convexOn_univ_pseudoCumulant {μ : ℝ → ℝ} (hμ : Monotone μ) :
    ConvexOn ℝ Set.univ (pseudoCumulant μ) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable μ volume a b :=
    fun a b ↦ hμ.intervalIntegrable
  refine convexOn_of_slope_mono_adjacent convex_univ ?_
  intro x y z _ _ hxy hyz
  have hmx : pseudoCumulant μ y - pseudoCumulant μ x = ∫ t in x..y, μ t := by
    rw [pseudoCumulant_eq_intervalIntegral, pseudoCumulant_eq_intervalIntegral,
      intervalIntegral.integral_interval_sub_left (hint 0 y) (hint 0 x)]
  have hmy : pseudoCumulant μ z - pseudoCumulant μ y = ∫ t in y..z, μ t := by
    rw [pseudoCumulant_eq_intervalIntegral, pseudoCumulant_eq_intervalIntegral,
      intervalIntegral.integral_interval_sub_left (hint 0 z) (hint 0 y)]
  rw [hmx, hmy, div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)]
  have h1 : ∫ t in x..y, μ t ≤ ∫ _t in x..y, μ y :=
    intervalIntegral.integral_mono_on hxy.le (hint x y) intervalIntegrable_const
      fun t ht ↦ hμ ht.2
  have h2 : ∫ _t in y..z, μ y ≤ ∫ t in y..z, μ t :=
    intervalIntegral.integral_mono_on hyz.le intervalIntegrable_const (hint y z)
      fun t ht ↦ hμ ht.1
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
  calc
    (∫ t in x..y, μ t) * (z - y) ≤ ((y - x) * μ y) * (z - y) :=
      mul_le_mul_of_nonneg_right h1 (sub_pos.mpr hyz).le
    _ = ((z - y) * μ y) * (y - x) := by ring
    _ ≤ (∫ t in y..z, μ t) * (y - x) :=
      mul_le_mul_of_nonneg_right h2 (sub_pos.mpr hxy).le

/-- The pseudo log-likelihood objective
`H(θ) = ∑ i, (y i * ⟪x i, θ⟫_ℝ - pseudoCumulant μ ⟪x i, θ⟫_ℝ)`. -/
noncomputable def pseudoLogLikelihood (μ : ℝ → ℝ) {d t : ℕ}
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin t, (y i * inner ℝ (x i) θ - pseudoCumulant μ (inner ℝ (x i) θ))

/-- Definitional equality for `pseudoLogLikelihood`. -/
theorem pseudoLogLikelihood_def (μ : ℝ → ℝ) {d t : ℕ}
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    pseudoLogLikelihood μ x y θ =
      ∑ i : Fin t, (y i * inner ℝ (x i) θ - pseudoCumulant μ (inner ℝ (x i) θ)) :=
  rfl

/-- Exact Euclidean gradient of `pseudoLogLikelihood μ x y` when `μ` is continuous:
`∇ H(θ) = ∑ i, (y i - μ ⟪x i, θ⟫_ℝ) • x i`. -/
theorem hasGradientAt_pseudoLogLikelihood {μ : ℝ → ℝ} (hμ : Continuous μ) {d t : ℕ}
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (pseudoLogLikelihood μ x y)
      (∑ i : Fin t, (y i - μ (inner ℝ (x i) θ)) • x i) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm :
      ∀ i : Fin t,
        HasFDerivAt (fun v ↦ y i * inner ℝ (x i) v - pseudoCumulant μ (inner ℝ (x i) v))
          ((y i - μ (inner ℝ (x i) θ)) • innerSL ℝ (x i)) θ := by
    intro i
    have hlin : HasFDerivAt (fun v ↦ y i * inner ℝ (x i) v) (y i • innerSL ℝ (x i)) θ :=
      (innerSL ℝ (x i)).hasFDerivAt.const_mul (y i)
    have hcum :
        HasFDerivAt (fun v ↦ pseudoCumulant μ (inner ℝ (x i) v))
          (μ (inner ℝ (x i) θ) • innerSL ℝ (x i)) θ :=
      (hasDerivAt_pseudoCumulant hμ (inner ℝ (x i) θ)).comp_hasFDerivAt θ
        (innerSL ℝ (x i)).hasFDerivAt
    rw [sub_smul]
    exact hlin.sub hcum
  have heq :
      pseudoLogLikelihood μ x y =
        fun v ↦ ∑ i : Fin t, (y i * inner ℝ (x i) v - pseudoCumulant μ (inner ℝ (x i) v)) :=
    funext (pseudoLogLikelihood_def μ x y)
  have hsum :
      HasFDerivAt (pseudoLogLikelihood μ x y)
        (∑ i : Fin t, (y i - μ (inner ℝ (x i) θ)) • innerSL ℝ (x i)) θ := by
    rw [heq]
    exact HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
  refine hsum.congr_fderiv ?_
  ext v
  simp only [toDual_apply_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left]

/-- When `μ` is monotone non-decreasing, `pseudoLogLikelihood μ x y` is globally concave on
`EuclideanSpace ℝ (Fin d)`. -/
theorem concaveOn_univ_pseudoLogLikelihood {μ : ℝ → ℝ} (hμ : Monotone μ) {d t : ℕ}
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ) :
    ConcaveOn ℝ Set.univ (pseudoLogLikelihood μ x y) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [pseudoLogLikelihood_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlin :
      inner ℝ (x i) (a • u + b • v) = a * inner ℝ (x i) u + b * inner ℝ (x i) v := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hconv := (convexOn_univ_pseudoCumulant hμ).2 (Set.mem_univ (inner ℝ (x i) u))
    (Set.mem_univ (inner ℝ (x i) v)) ha hb hab
  simp only [smul_eq_mul] at hconv
  rw [hlin]
  linarith

/-- First-order optimality characterization: for continuous monotone `μ`, `θHat` is a global
maximizer of `pseudoLogLikelihood μ x y` if and only if the estimating equation
`∑ i, (y i - μ ⟪x i, θHat⟫_ℝ) • x i = 0` holds. -/
theorem isMaxOn_pseudoLogLikelihood_iff {μ : ℝ → ℝ} (hμc : Continuous μ) (hμm : Monotone μ)
    {d t : ℕ} (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (θHat : EuclideanSpace ℝ (Fin d)) :
    IsMaxOn (pseudoLogLikelihood μ x y) Set.univ θHat ↔
      ∑ i : Fin t, (y i - μ (inner ℝ (x i) θHat)) • x i = 0 := by
  set grad := ∑ i : Fin t, (y i - μ (inner ℝ (x i) θHat)) • x i
  have hg := hasGradientAt_pseudoLogLikelihood hμc x y θHat
  constructor
  · intro hmax
    have hloc : IsLocalMax (pseudoLogLikelihood μ x y) θHat :=
      hmax.isLocalMax Filter.univ_mem
    have hf0 : fderiv ℝ (pseudoLogLikelihood μ x y) θHat = 0 := hloc.fderiv_eq_zero
    rw [hg.hasFDerivAt.fderiv] at hf0
    have hnorm0 : inner ℝ grad grad = 0 := by
      have h0 : (toDual ℝ (EuclideanSpace ℝ (Fin d)) grad) grad = 0 := by
        rw [hf0]
        simp
      simpa only [toDual_apply_apply] using h0
    exact inner_self_eq_zero.mp hnorm0
  · intro hgrad0 θ _
    let φ : ℝ → ℝ := fun s ↦ - pseudoLogLikelihood μ x y (θHat + s • (θ - θHat))
    have hconc := concaveOn_univ_pseudoLogLikelihood hμm x y
    have hconv : ConvexOn ℝ Set.univ φ := by
      refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
      have hpt :
          θHat + (a • s₁ + b • s₂) • (θ - θHat) =
            a • (θHat + s₁ • (θ - θHat)) + b • (θHat + s₂ • (θ - θHat)) := by
        rw [smul_eq_mul, smul_eq_mul]
        calc
          θHat + (a * s₁ + b * s₂) • (θ - θHat)
              = (a + b) • θHat + (a * s₁ + b * s₂) • (θ - θHat) := by
                  rw [hab, one_smul]
          _ = a • (θHat + s₁ • (θ - θHat)) + b • (θHat + s₂ • (θ - θHat)) := by module
      simp only [φ, smul_eq_mul]
      rw [← smul_eq_mul (a := a) (b := s₁), ← smul_eq_mul (a := b) (b := s₂), hpt]
      have hc := hconc.2 (Set.mem_univ (θHat + s₁ • (θ - θHat)))
        (Set.mem_univ (θHat + s₂ • (θ - θHat))) ha hb hab
      simp only [smul_eq_mul] at hc
      linarith
    have hderiv0 : HasDerivAt φ 0 0 := by
      have hpath : HasDerivAt (fun s : ℝ ↦ θHat + s • (θ - θHat)) (θ - θHat) 0 := by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (θ - θHat)).const_add θHat
      have hg0 :
          HasFDerivAt (pseudoLogLikelihood μ x y) (toDual ℝ (EuclideanSpace ℝ (Fin d)) grad)
            (θHat + (0 : ℝ) • (θ - θHat)) := by
        simpa only [zero_smul, add_zero] using hg.hasFDerivAt
      have hcomp := (hg0.comp_hasDerivAt 0 hpath).neg
      simp only [toDual_apply_apply] at hcomp
      rwa [hgrad0, inner_zero_left, neg_zero] at hcomp
    have ht : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 0) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv0).mono_left
        (nhdsWithin_mono 0 fun _ hz ↦ ne_of_gt hz)
    have hle : ∀ᶠ u : ℝ in 𝓝[>] 0, slope φ 0 u ≤ φ 1 - φ 0 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
      have hc := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
        (sub_nonneg.mpr hu.2.le) hu.1.le (sub_add_cancel 1 u)
      have hpt : (1 - u) • (0 : ℝ) + u • (1 : ℝ) = u := by simp
      rw [hpt] at hc
      rw [slope_def_field, sub_zero, div_le_iff₀ hu.1]
      simp only [smul_eq_mul] at hc
      linarith
    have h01 : (0 : ℝ) ≤ φ 1 - φ 0 := le_of_tendsto ht hle
    simp only [φ, zero_smul, add_zero, one_smul, add_sub_cancel, sub_neg_eq_add,
      le_neg_add_iff_add_le, add_zero] at h01
    exact h01

/-! ### Local slope infimum and inner-product ball extrema -/

/-- The local slope infimum
`κ = inf { deriv μ ⟪x, θ⟫_ℝ | x ∈ unitCube d, ‖θ - θStar‖ ≤ 1 }`. -/
noncomputable def linkBallInfDeriv (d : ℕ) (μ : ℝ → ℝ)
    (θStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    deriv μ (inner ℝ p.1 p.2)) '' (unitCube d ×ˢ Metric.closedBall θStar 1))

/-- Definitional equality for `linkBallInfDeriv`. -/
theorem linkBallInfDeriv_def (d : ℕ) (μ : ℝ → ℝ) (θStar : EuclideanSpace ℝ (Fin d)) :
    linkBallInfDeriv d μ θStar =
      sInf ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        deriv μ (inner ℝ p.1 p.2)) '' (unitCube d ×ˢ Metric.closedBall θStar 1)) :=
  rfl

/-- `linkBallInfDeriv d μ θStar` bounds `deriv μ ⟪x, θ⟫_ℝ` from below on
`unitCube d ×ˢ closedBall θStar 1` whenever `deriv μ` is continuous. -/
theorem linkBallInfDeriv_le {d : ℕ} (μ : ℝ → ℝ) {θStar : EuclideanSpace ℝ (Fin d)}
    (hcont : Continuous (deriv μ)) {x θ : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) (hθ : θ ∈ Metric.closedBall θStar 1) :
    linkBallInfDeriv d μ θStar ≤ deriv μ (inner ℝ x θ) := by
  have hcomp :
      IsCompact ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        deriv μ (inner ℝ p.1 p.2)) '' (unitCube d ×ˢ Metric.closedBall θStar 1)) :=
    ((isCompact_unitCube d).prod (isCompact_closedBall θStar 1)).image
      (hcont.comp (continuous_fst.inner continuous_snd))
  exact csInf_le hcomp.bddBelow ⟨(x, θ), ⟨hx, hθ⟩, rfl⟩

/-- Positivity of `linkBallInfDeriv d μ θStar` is equivalent to a uniform positive lower bound on
`deriv μ ⟪x, θ⟫_ℝ` over `x ∈ unitCube d` and `‖θ - θStar‖ ≤ 1` when `deriv μ` is continuous. -/
theorem linkBallInfDeriv_pos_iff {d : ℕ} (μ : ℝ → ℝ) (θStar : EuclideanSpace ℝ (Fin d))
    (hcont : Continuous (deriv μ)) :
    0 < linkBallInfDeriv d μ θStar ↔
      ∃ κ > 0, ∀ x ∈ unitCube d, ∀ θ ∈ Metric.closedBall θStar 1,
        κ ≤ deriv μ (inner ℝ x θ) := by
  constructor
  · intro hpos
    exact ⟨linkBallInfDeriv d μ θStar, hpos, fun x hx θ hθ ↦
      linkBallInfDeriv_le μ hcont hx hθ⟩
  · rintro ⟨κ, hκ, hbound⟩
    have hne :
        ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          deriv μ (inner ℝ p.1 p.2)) '' (unitCube d ×ˢ Metric.closedBall θStar 1)).Nonempty :=
      ⟨deriv μ (inner ℝ (0 : EuclideanSpace ℝ (Fin d)) θStar),
        ⟨(0, θStar), ⟨zero_mem_unitCube d, Metric.mem_closedBall_self zero_le_one⟩, rfl⟩⟩
    have hle : κ ≤ linkBallInfDeriv d μ θStar := by
      refine le_csInf hne ?_
      rintro z ⟨⟨x, θ⟩, ⟨hx, hθ⟩, rfl⟩
      exact hbound x hx θ hθ
    exact hκ.trans_le hle

/-- Congruence lemma for `linkBallInfDeriv` when two link functions have equal derivatives on
all inner products `⟪x, θ⟫_ℝ` for `x ∈ unitCube d` and `θ ∈ closedBall θStar 1`. -/
theorem linkBallInfDeriv_congr {d : ℕ} {μ₁ μ₂ : ℝ → ℝ} {θStar : EuclideanSpace ℝ (Fin d)}
    (h : ∀ x ∈ unitCube d, ∀ θ ∈ Metric.closedBall θStar 1,
      deriv μ₁ (inner ℝ x θ) = deriv μ₂ (inner ℝ x θ)) :
    linkBallInfDeriv d μ₁ θStar = linkBallInfDeriv d μ₂ θStar := by
  simp only [linkBallInfDeriv_def]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_prod, Prod.exists]
  constructor
  · rintro ⟨x, θ, ⟨hx, hθ⟩, rfl⟩
    exact ⟨x, θ, ⟨hx, hθ⟩, (h x hx θ hθ).symm⟩
  · rintro ⟨x, θ, ⟨hx, hθ⟩, rfl⟩
    exact ⟨x, θ, ⟨hx, hθ⟩, h x hx θ hθ⟩

/-- Maximum of `⟪x, θ⟫_ℝ` over `x ∈ unitCube d` and `θ ∈ Metric.closedBall θStar 1`. -/
noncomputable def ballMaxInner (d : ℕ) (θStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    inner ℝ p.1 p.2) '' (unitCube d ×ˢ Metric.closedBall θStar 1))

/-- Minimum of `⟪x, θ⟫_ℝ` over `x ∈ unitCube d` and `θ ∈ Metric.closedBall θStar 1`. -/
noncomputable def ballMinInner (d : ℕ) (θStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    inner ℝ p.1 p.2) '' (unitCube d ×ˢ Metric.closedBall θStar 1))

/-- Definitional equality for `ballMaxInner`. -/
theorem ballMaxInner_def (d : ℕ) (θStar : EuclideanSpace ℝ (Fin d)) :
    ballMaxInner d θStar =
      sSup ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        inner ℝ p.1 p.2) '' (unitCube d ×ˢ Metric.closedBall θStar 1)) :=
  rfl

/-- Definitional equality for `ballMinInner`. -/
theorem ballMinInner_def (d : ℕ) (θStar : EuclideanSpace ℝ (Fin d)) :
    ballMinInner d θStar =
      sInf ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        inner ℝ p.1 p.2) '' (unitCube d ×ˢ Metric.closedBall θStar 1)) :=
  rfl

private theorem isCompact_image_inner_ball (d : ℕ) (θStar : EuclideanSpace ℝ (Fin d)) :
    IsCompact ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      inner ℝ p.1 p.2) '' (unitCube d ×ˢ Metric.closedBall θStar 1)) :=
  ((isCompact_unitCube d).prod (isCompact_closedBall θStar 1)).image
    (continuous_fst.inner continuous_snd)

private theorem nonempty_image_inner_ball (d : ℕ) (θStar : EuclideanSpace ℝ (Fin d)) :
    ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      inner ℝ p.1 p.2) '' (unitCube d ×ˢ Metric.closedBall θStar 1)).Nonempty :=
  ⟨inner ℝ (0 : EuclideanSpace ℝ (Fin d)) θStar,
    ⟨(0, θStar), ⟨zero_mem_unitCube d, Metric.mem_closedBall_self zero_le_one⟩, rfl⟩⟩

/-- Every inner product `⟪x, θ⟫_ℝ` with `x ∈ unitCube d` and `θ ∈ closedBall θStar 1` is at most
`ballMaxInner d θStar`. -/
theorem inner_le_ballMaxInner {d : ℕ} {θStar x θ : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) (hθ : θ ∈ Metric.closedBall θStar 1) :
    inner ℝ x θ ≤ ballMaxInner d θStar := by
  rw [ballMaxInner_def]
  exact le_csSup (isCompact_image_inner_ball d θStar).bddAbove ⟨(x, θ), ⟨hx, hθ⟩, rfl⟩

/-- Every inner product `⟪x, θ⟫_ℝ` with `x ∈ unitCube d` and `θ ∈ closedBall θStar 1` is at least
`ballMinInner d θStar`. -/
theorem ballMinInner_le_inner {d : ℕ} {θStar x θ : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) (hθ : θ ∈ Metric.closedBall θStar 1) :
    ballMinInner d θStar ≤ inner ℝ x θ := by
  rw [ballMinInner_def]
  exact csInf_le (isCompact_image_inner_ball d θStar).bddBelow ⟨(x, θ), ⟨hx, hθ⟩, rfl⟩

/-- `ballMaxInner d θStar` is attained at some `(x, θ) ∈ unitCube d ×ˢ closedBall θStar 1`. -/
theorem exists_mem_ball_inner_eq_ballMaxInner (d : ℕ) (θStar : EuclideanSpace ℝ (Fin d)) :
    ∃ x ∈ unitCube d, ∃ θ ∈ Metric.closedBall θStar 1, inner ℝ x θ = ballMaxInner d θStar := by
  obtain ⟨z, hz, hmax⟩ := (isCompact_image_inner_ball d θStar).exists_isMaxOn
    (nonempty_image_inner_ball d θStar) continuousOn_id
  rcases hz with ⟨⟨x, θ⟩, ⟨hx, hθ⟩, rfl⟩
  refine ⟨x, hx, θ, hθ, le_antisymm (inner_le_ballMaxInner hx hθ) ?_⟩
  rw [ballMaxInner_def]
  exact csSup_le (nonempty_image_inner_ball d θStar) hmax

/-- `ballMinInner d θStar` is attained at some `(x, θ) ∈ unitCube d ×ˢ closedBall θStar 1`. -/
theorem exists_mem_ball_inner_eq_ballMinInner (d : ℕ) (θStar : EuclideanSpace ℝ (Fin d)) :
    ∃ x ∈ unitCube d, ∃ θ ∈ Metric.closedBall θStar 1, inner ℝ x θ = ballMinInner d θStar := by
  obtain ⟨z, hz, hmin⟩ := (isCompact_image_inner_ball d θStar).exists_isMinOn
    (nonempty_image_inner_ball d θStar) continuousOn_id
  rcases hz with ⟨⟨x, θ⟩, ⟨hx, hθ⟩, rfl⟩
  refine ⟨x, hx, θ, hθ, le_antisymm ?_ (ballMinInner_le_inner hx hθ)⟩
  rw [ballMinInner_def]
  exact le_csInf (nonempty_image_inner_ball d θStar) hmin

/-- The upper ReLU endpoint `∑ i, max 0 (θStar i)` is at most `ballMaxInner d θStar`. -/
theorem sum_relu_le_ballMaxInner (d : ℕ) (θStar : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin d, max 0 (θStar i)) ≤ ballMaxInner d θStar := by
  obtain ⟨x, hx, hxeq⟩ := exists_mem_unitCube_inner_eq_sum_relu θStar
  rw [← hxeq]
  exact inner_le_ballMaxInner hx (Metric.mem_closedBall_self zero_le_one)

/-- The lower ReLU endpoint `-∑ i, max 0 (-θStar i)` is at least `ballMinInner d θStar`. -/
theorem ballMinInner_le_neg_sum_relu (d : ℕ) (θStar : EuclideanSpace ℝ (Fin d)) :
    ballMinInner d θStar ≤ - ∑ i : Fin d, max 0 (- θStar i) := by
  obtain ⟨x, hx, hxeq⟩ := exists_mem_unitCube_inner_eq_neg_sum_relu θStar
  rw [← hxeq]
  exact ballMinInner_le_inner hx (Metric.mem_closedBall_self zero_le_one)

/-! ### Piecewise logarithmic tail conversions -/

/-- Upper-tail logarithmic conversion `g` around a point `xStar` where `μ''(xStar) < 0`:
equals `μ x` for `x ≤ xStar`, and
`μ xStar + (μ'(xStar)^2 / μ''(xStar)) * log(-μ'(xStar) / μ''(xStar))`
`- (μ'(xStar)^2 / μ''(xStar)) * log(x - xStar - μ'(xStar) / μ''(xStar))`
for `xStar < x`. -/
noncomputable def upperTailExtend (μ : ℝ → ℝ) (xStar x : ℝ) : ℝ :=
  if x ≤ xStar then μ x
  else
    μ xStar +
      (deriv μ xStar ^ 2 / deriv (deriv μ) xStar) *
        Real.log (- deriv μ xStar / deriv (deriv μ) xStar) -
      (deriv μ xStar ^ 2 / deriv (deriv μ) xStar) *
        Real.log (x - xStar - deriv μ xStar / deriv (deriv μ) xStar)

/-- Definitional equality for `upperTailExtend`. -/
theorem upperTailExtend_def (μ : ℝ → ℝ) (xStar x : ℝ) :
    upperTailExtend μ xStar x =
      if x ≤ xStar then μ x
      else
        μ xStar +
          (deriv μ xStar ^ 2 / deriv (deriv μ) xStar) *
            Real.log (- deriv μ xStar / deriv (deriv μ) xStar) -
          (deriv μ xStar ^ 2 / deriv (deriv μ) xStar) *
            Real.log (x - xStar - deriv μ xStar / deriv (deriv μ) xStar) :=
  rfl

/-- On `x ≤ xStar`, `upperTailExtend μ xStar x = μ x`. -/
@[simp, grind =]
theorem upperTailExtend_of_le (μ : ℝ → ℝ) {xStar x : ℝ} (hx : x ≤ xStar) :
    upperTailExtend μ xStar x = μ x := by
  rw [upperTailExtend_def]
  split_ifs
  rfl

/-- On `xStar < x`, closed-form logarithmic expression for `upperTailExtend μ xStar x`. -/
theorem upperTailExtend_of_gt (μ : ℝ → ℝ) {xStar x : ℝ} (hx : xStar < x) :
    upperTailExtend μ xStar x =
      μ xStar +
        (deriv μ xStar ^ 2 / deriv (deriv μ) xStar) *
          Real.log (- deriv μ xStar / deriv (deriv μ) xStar) -
        (deriv μ xStar ^ 2 / deriv (deriv μ) xStar) *
          Real.log (x - xStar - deriv μ xStar / deriv (deriv μ) xStar) := by
  rw [upperTailExtend_def]
  split_ifs with h
  · exact (not_le_of_gt hx h).elim
  · rfl

/-- Lower-tail logarithmic conversion `h` around a point `xStar2` where `0 < g''(xStar2)` (with
corrected signs in the logarithmic terms): equals `g x` for `xStar2 ≤ x`, and
`g xStar2 + (g'(xStar2)^2 / g''(xStar2)) * log(g'(xStar2) / g''(xStar2))`
`- (g'(xStar2)^2 / g''(xStar2)) * log(-x + xStar2 + g'(xStar2) / g''(xStar2))`
for `x < xStar2`. -/
noncomputable def lowerTailExtend (g : ℝ → ℝ) (xStar2 x : ℝ) : ℝ :=
  if xStar2 ≤ x then g x
  else
    g xStar2 +
      (deriv g xStar2 ^ 2 / deriv (deriv g) xStar2) *
        Real.log (deriv g xStar2 / deriv (deriv g) xStar2) -
      (deriv g xStar2 ^ 2 / deriv (deriv g) xStar2) *
        Real.log (-x + xStar2 + deriv g xStar2 / deriv (deriv g) xStar2)

/-- Definitional equality for `lowerTailExtend`. -/
theorem lowerTailExtend_def (g : ℝ → ℝ) (xStar2 x : ℝ) :
    lowerTailExtend g xStar2 x =
      if xStar2 ≤ x then g x
      else
        g xStar2 +
          (deriv g xStar2 ^ 2 / deriv (deriv g) xStar2) *
            Real.log (deriv g xStar2 / deriv (deriv g) xStar2) -
          (deriv g xStar2 ^ 2 / deriv (deriv g) xStar2) *
            Real.log (-x + xStar2 + deriv g xStar2 / deriv (deriv g) xStar2) :=
  rfl

/-- On `xStar2 ≤ x`, `lowerTailExtend g xStar2 x = g x`. -/
@[simp, grind =]
theorem lowerTailExtend_of_le (g : ℝ → ℝ) {xStar2 x : ℝ} (hx : xStar2 ≤ x) :
    lowerTailExtend g xStar2 x = g x := by
  rw [lowerTailExtend_def]
  split_ifs
  rfl

/-- On `x < xStar2`, closed-form logarithmic expression for `lowerTailExtend g xStar2 x`. -/
theorem lowerTailExtend_of_lt (g : ℝ → ℝ) {xStar2 x : ℝ} (hx : x < xStar2) :
    lowerTailExtend g xStar2 x =
      g xStar2 +
        (deriv g xStar2 ^ 2 / deriv (deriv g) xStar2) *
          Real.log (deriv g xStar2 / deriv (deriv g) xStar2) -
        (deriv g xStar2 ^ 2 / deriv (deriv g) xStar2) *
          Real.log (-x + xStar2 + deriv g xStar2 / deriv (deriv g) xStar2) := by
  rw [lowerTailExtend_def]
  split_ifs with h
  · exact (not_le_of_gt hx h).elim
  · rfl

/-- Canonical choice of upper cutoff point `xStar > ballMaxInner d θStar` with
`μ''(xStar) < 0`. -/
noncomputable def upperCutPoint (d : ℕ) (μ : ℝ → ℝ)
    (θStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Classical.epsilon fun xStar ↦ ballMaxInner d θStar < xStar ∧ deriv (deriv μ) xStar < 0

/-- Definitional equality for `upperCutPoint`. -/
theorem upperCutPoint_def (d : ℕ) (μ : ℝ → ℝ) (θStar : EuclideanSpace ℝ (Fin d)) :
    upperCutPoint d μ θStar =
      Classical.epsilon fun xStar ↦ ballMaxInner d θStar < xStar ∧ deriv (deriv μ) xStar < 0 :=
  rfl

/-- Canonical choice of lower cutoff point `xStar2 < ballMinInner d θStar` with
`0 < g''(xStar2)`. -/
noncomputable def lowerCutPoint (d : ℕ) (g : ℝ → ℝ)
    (θStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Classical.epsilon fun xStar2 ↦ xStar2 < ballMinInner d θStar ∧ 0 < deriv (deriv g) xStar2

/-- Definitional equality for `lowerCutPoint`. -/
theorem lowerCutPoint_def (d : ℕ) (g : ℝ → ℝ) (θStar : EuclideanSpace ℝ (Fin d)) :
    lowerCutPoint d g θStar =
      Classical.epsilon fun xStar2 ↦ xStar2 < ballMinInner d θStar ∧ 0 < deriv (deriv g) xStar2 :=
  rfl

/-- First-stage link conversion `g`: applies `upperTailExtend` at `upperCutPoint d μ θStar` when
`μ` is upper-bounded, and leaves `μ` unchanged otherwise. -/
noncomputable def upperConvert (d : ℕ) (μ : ℝ → ℝ)
    (θStar : EuclideanSpace ℝ (Fin d)) : ℝ → ℝ := by
  classical
  exact if BddAbove (Set.range μ) then upperTailExtend μ (upperCutPoint d μ θStar) else μ

/-- Definitional equality for `upperConvert`. -/
theorem upperConvert_def (d : ℕ) (μ : ℝ → ℝ) (θStar : EuclideanSpace ℝ (Fin d)) :
    upperConvert d μ θStar = by
      classical
      exact if BddAbove (Set.range μ) then upperTailExtend μ (upperCutPoint d μ θStar) else μ :=
  rfl

/-- Second-stage link conversion: applies `lowerTailExtend` at `lowerCutPoint d g θStar` when `g`
is lower-bounded, and leaves `g` unchanged otherwise. -/
noncomputable def lowerConvert (d : ℕ) (g : ℝ → ℝ)
    (θStar : EuclideanSpace ℝ (Fin d)) : ℝ → ℝ := by
  classical
  exact if BddBelow (Set.range g) then lowerTailExtend g (lowerCutPoint d g θStar) else g

/-- Definitional equality for `lowerConvert`. -/
theorem lowerConvert_def (d : ℕ) (g : ℝ → ℝ) (θStar : EuclideanSpace ℝ (Fin d)) :
    lowerConvert d g θStar = by
      classical
      exact if BddBelow (Set.range g) then lowerTailExtend g (lowerCutPoint d g θStar) else g :=
  rfl

/-- Complete two-stage corrected link function `h` obtained from `μ` via `upperConvert` followed
by `lowerConvert`. -/
noncomputable def correctedLink (d : ℕ) (μ : ℝ → ℝ)
    (θStar : EuclideanSpace ℝ (Fin d)) : ℝ → ℝ :=
  lowerConvert d (upperConvert d μ θStar) θStar

/-- Definitional equality for `correctedLink`. -/
theorem correctedLink_def (d : ℕ) (μ : ℝ → ℝ) (θStar : EuclideanSpace ℝ (Fin d)) :
    correctedLink d μ θStar = lowerConvert d (upperConvert d μ θStar) θStar :=
  rfl

end Papers.arxiv_2403_18127
