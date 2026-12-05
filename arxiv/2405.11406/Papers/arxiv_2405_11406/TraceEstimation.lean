module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingdong Zhang, Luan Yang, Qunxi Zhu, Wei
   Lin, "FESSNC: Fast Exponentially Stable and Safe Neural Controller", arXiv:2405.11406,
   https://arxiv.org/abs/2405.11406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.HansonWright.Hutchinson
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2405_11406.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Supervision Loss Certificates and Stochastic Hessian Trace Identities (`arXiv:2405.11406`)

Supervision loss nonnegativity and zero-loss pointwise generator certificates, gradient-descent
step stationarity and `L`-smooth descent inequalities, together with vector-Jacobian Hutchinson
Hessian trace unbiasedness and exact detached rank-one Hessian trace identities for
`arXiv:2405.11406` (*"FESSNC: Fast Exponentially Stable and Safe Neural Controller"*), under
standard Lean axioms.

## Main declarations

- **Supervision loss certificates & gradient-descent updates**: `stabilizationLoss_nonneg`,
  `safetyLoss_nonneg`, `fessncTotalLoss_nonneg`, `stabilizationLoss_eq_zero_iff`,
  `safetyLoss_eq_zero_iff`, `fessncTotalLoss_eq_zero_iff`, `fessncGradStep_norm_sub`,
  `fessncGradStep_fixed_iff`, `fessncGradStep_lipschitz_grad_descent`,
  `fessncGradStep_monotone_decrease`.
- **Hutchinson and rank-one VJP trace identities**:
  `gradient_inner_gradient_eq_hessianMatrix_mulVec`, `hutchinsonTraceSample_eq_hutchinsonEst`,
  `hutchinsonTraceEstimator_eq_hutchinsonSampleEst`, `integral_hutchinsonTraceSample_eq_trace`,
  `integral_hutchinsonTraceEstimator_eq_trace`, `integral_hutchinsonTraceSample_rademacher`,
  `integral_hutchinsonTraceSample_gaussian`, `rankOneVJPTrace_eq_trace`,
  `derivativeOperator_eq_rankOneVJPTrace`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.11406`):

- Sections 3.1, 4.1 & Algorithm 1 (`\label{loss1}`, `\label{loss2}`, `\label{algo1}`):
  supervision loss nonnegativity and zero-loss pointwise generator certificates.
- Section 5 (`\label{acceleration section}`, `\label{hutch1}`, `\label{hutch2}`):
  vector-Jacobian Hutchinson unbiasedness and exact detached rank-one Hessian trace identity.

## Formalization notes

None in supervision loss certificates or trace estimation identities.
-/

public section

namespace Papers.arxiv_2405_11406

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Gradient Topology Matrix RealInnerProductSpace

/-! ### 1. Supervision loss nonnegativity and zero-loss certificates (`Secs. 3.1, 4.1, Alg. 1`) -/

section SupervisionLosses

variable {d r N : ℕ}

private theorem dotProduct_mulVec_nonneg_of_posSemidef {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R.PosSemidef) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ dotProduct (↑v) (R *ᵥ ↑v) := by
  simpa using hR.dotProduct_mulVec_nonneg (↑v)

/-- Nonnegativity of `stabilizationLoss` for positive semidefinite control weight `R` and
nonnegative penalty weight `lam1`. -/
theorem stabilizationLoss_nonneg {R : Matrix (Fin d) (Fin d) ℝ} {lam1 : ℝ}
    (hR : R.PosSemidef) (hlam1 : 0 ≤ lam1)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xs : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ stabilizationLoss R lam1 f g V c u xs := by
  rw [stabilizationLoss_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact add_nonneg (dotProduct_mulVec_nonneg_of_posSemidef hR (u (xs i)))
    (mul_nonneg hlam1 (le_max_left 0 _))

/-- Nonnegativity of `safetyLoss` for positive semidefinite control weight `R` and nonnegative
penalty weight `lam2`. -/
theorem safetyLoss_nonneg {R : Matrix (Fin d) (Fin d) ℝ} {lam2 : ℝ}
    (hR : R.PosSemidef) (hlam2 : 0 ≤ lam2)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xs : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ safetyLoss R lam2 f g h α u xs := by
  rw [safetyLoss_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact add_nonneg (dotProduct_mulVec_nonneg_of_posSemidef hR (u (xs i)))
    (mul_nonneg hlam2 (le_max_left 0 _))

/-- Nonnegativity of `fessncTotalLoss` for positive semidefinite `R` and `0 ≤ lam1`, `0 ≤ lam2`. -/
theorem fessncTotalLoss_nonneg {R : Matrix (Fin d) (Fin d) ℝ} {lam1 lam2 : ℝ}
    (hR : R.PosSemidef) (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xs : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ fessncTotalLoss R lam1 lam2 f g V c h α u xs := by
  rw [fessncTotalLoss_apply]
  exact add_nonneg (stabilizationLoss_nonneg hR hlam1 f g V c u xs)
    (safetyLoss_nonneg hR hlam2 f g h α u xs)

/-- Zero-loss certificate for `stabilizationLoss`: when `0 < N`, `R` is positive semidefinite, and
`0 < lam1`, the empirical stabilization loss vanishes if and only if at every sampled state `xs i`
both the control quadratic form vanishes and `ℒ_u V(xs i) ≤ c V(xs i)`. -/
theorem stabilizationLoss_eq_zero_iff {R : Matrix (Fin d) (Fin d) ℝ} {lam1 : ℝ}
    (hN : 0 < N) (hR : R.PosSemidef) (hlam1 : 0 < lam1)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xs : Fin N → EuclideanSpace ℝ (Fin d)) :
    stabilizationLoss R lam1 f g V c u xs = 0 ↔
      ∀ i : Fin N, dotProduct (↑(u (xs i))) (R *ᵥ ↑(u (xs i))) = 0 ∧
        derivativeOperator f g u V (xs i) ≤ c * V (xs i) := by
  rw [stabilizationLoss_apply]
  have hNne : (1 / (N : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [mul_eq_zero, or_iff_right hNne, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ add_nonneg
    (dotProduct_mulVec_nonneg_of_posSemidef hR (u (xs i)))
    (mul_nonneg hlam1.le (le_max_left 0 _)))]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i)
    have hq := dotProduct_mulVec_nonneg_of_posSemidef hR (u (xs i))
    have hm : 0 ≤ lam1 * max 0 (derivativeOperator f g u V (xs i) - c * V (xs i)) :=
      mul_nonneg hlam1.le (le_max_left 0 _)
    have h1 : dotProduct (↑(u (xs i))) (R *ᵥ ↑(u (xs i))) = 0 := by linarith
    have h2 : max 0 (derivativeOperator f g u V (xs i) - c * V (xs i)) = 0 :=
      (mul_eq_zero.mp (by linarith : lam1 * max 0 _ = 0)).resolve_left hlam1.ne'
    have hle : derivativeOperator f g u V (xs i) - c * V (xs i) ≤ 0 := by
      linarith [le_max_right 0 (derivativeOperator f g u V (xs i) - c * V (xs i))]
    exact ⟨h1, sub_nonpos.mp hle⟩
  · rcases h i with ⟨h1, h2⟩
    rw [h1, zero_add, max_eq_left (sub_nonpos.mpr h2), mul_zero]

/-- Zero-loss certificate for `safetyLoss`: when `0 < N`, `R` is positive semidefinite, and
`0 < lam2`, the empirical safety loss vanishes if and only if at every sampled state `xs i` both
the control quadratic form vanishes and `-ℒ_u h(xs i) - α(h(xs i)) ≤ 0`. -/
theorem safetyLoss_eq_zero_iff {R : Matrix (Fin d) (Fin d) ℝ} {lam2 : ℝ}
    (hN : 0 < N) (hR : R.PosSemidef) (hlam2 : 0 < lam2)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xs : Fin N → EuclideanSpace ℝ (Fin d)) :
    safetyLoss R lam2 f g h α u xs = 0 ↔
      ∀ i : Fin N, dotProduct (↑(u (xs i))) (R *ᵥ ↑(u (xs i))) = 0 ∧
        -derivativeOperator f g u h (xs i) - α (h (xs i)) ≤ 0 := by
  rw [safetyLoss_apply]
  have hNne : (1 / (N : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [mul_eq_zero, or_iff_right hNne, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ add_nonneg
    (dotProduct_mulVec_nonneg_of_posSemidef hR (u (xs i)))
    (mul_nonneg hlam2.le (le_max_left 0 _)))]
  refine ⟨fun hs i ↦ ?_, fun hs i _ ↦ ?_⟩
  · have hi := hs i (Finset.mem_univ i)
    have hq := dotProduct_mulVec_nonneg_of_posSemidef hR (u (xs i))
    have hm : 0 ≤ lam2 * max 0 (-derivativeOperator f g u h (xs i) - α (h (xs i))) :=
      mul_nonneg hlam2.le (le_max_left 0 _)
    have h1 : dotProduct (↑(u (xs i))) (R *ᵥ ↑(u (xs i))) = 0 := by linarith
    have h2 : max 0 (-derivativeOperator f g u h (xs i) - α (h (xs i))) = 0 :=
      (mul_eq_zero.mp (by linarith : lam2 * max 0 _ = 0)).resolve_left hlam2.ne'
    have hle : -derivativeOperator f g u h (xs i) - α (h (xs i)) ≤ 0 := by
      linarith [le_max_right 0 (-derivativeOperator f g u h (xs i) - α (h (xs i)))]
    exact ⟨h1, hle⟩
  · rcases hs i with ⟨h1, h2⟩
    rw [h1, zero_add, max_eq_left h2, mul_zero]

/-- Joint zero-loss certificate for `fessncTotalLoss` over `N > 0` sampled states. -/
theorem fessncTotalLoss_eq_zero_iff {R : Matrix (Fin d) (Fin d) ℝ} {lam1 lam2 : ℝ}
    (hN : 0 < N) (hR : R.PosSemidef) (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xs : Fin N → EuclideanSpace ℝ (Fin d)) :
    fessncTotalLoss R lam1 lam2 f g V c h α u xs = 0 ↔
      (∀ i : Fin N, dotProduct (↑(u (xs i))) (R *ᵥ ↑(u (xs i))) = 0 ∧
        derivativeOperator f g u V (xs i) ≤ c * V (xs i)) ∧
      (∀ i : Fin N, dotProduct (↑(u (xs i))) (R *ᵥ ↑(u (xs i))) = 0 ∧
        -derivativeOperator f g u h (xs i) - α (h (xs i)) ≤ 0) := by
  rw [fessncTotalLoss_apply]
  have h1 := stabilizationLoss_nonneg hR hlam1.le f g V c u xs
  have h2 := safetyLoss_nonneg hR hlam2.le f g h α u xs
  rw [← stabilizationLoss_eq_zero_iff hN hR hlam1 f g V c u xs,
    ← safetyLoss_eq_zero_iff hN hR hlam2 f g h α u xs]
  exact ⟨fun hsum ↦ ⟨by linarith, by linarith⟩, fun ⟨hz1, hz2⟩ ↦ by rw [hz1, hz2, add_zero]⟩

/-- Step-length identity `‖fessncGradStep L γ θ - θ‖ = |γ| * ‖∇ L θ‖`. -/
theorem fessncGradStep_norm_sub {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    [CompleteSpace Θ] (L : Θ → ℝ) (γ : ℝ) (θ : Θ) :
    ‖fessncGradStep L γ θ - θ‖ = |γ| * ‖∇ L θ‖ := by
  rw [fessncGradStep_apply, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]

/-- Fixed-point characterization: for `γ ≠ 0`, `fessncGradStep L γ θ = θ` iff `∇ L θ = 0`. -/
theorem fessncGradStep_fixed_iff {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    [CompleteSpace Θ] (L : Θ → ℝ) {γ : ℝ} (hγ : γ ≠ 0) (θ : Θ) :
    fessncGradStep L γ θ = θ ↔ ∇ L θ = 0 := by
  rw [← sub_eq_zero, ← norm_eq_zero, fessncGradStep_norm_sub, mul_eq_zero, abs_eq_zero,
    or_iff_right hγ, norm_eq_zero]

/-- Smooth descent lemma for `fessncGradStep`: when `L : Θ → ℝ` is differentiable with
`KL`-Lipschitz gradient `∇ L` and `0 ≤ γ`,
`L (fessncGradStep L γ θ) ≤ L θ - γ * (1 - (KL : ℝ) * γ / 2) * ‖∇ L θ‖²`. -/
theorem fessncGradStep_lipschitz_grad_descent {Θ : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {L : Θ → ℝ} (hL : Differentiable ℝ L) {KL : NNReal}
    (hLip : LipschitzWith KL (∇ L)) {γ : ℝ} (hγ : 0 ≤ γ) (θ : Θ) :
    L (fessncGradStep L γ θ) ≤ L θ - γ * (1 - (KL : ℝ) * γ / 2) * ‖∇ L θ‖ ^ 2 := by
  let d : Θ := -γ • ∇ L θ
  let φ : ℝ → ℝ := fun t ↦ L (θ + t • d)
  have hderiv : ∀ t : ℝ, HasDerivAt φ ⟪∇ L (θ + t • d), d⟫ t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ θ + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add θ
    have hfd : HasFDerivAt L (InnerProductSpace.toDual ℝ Θ (∇ L (θ + t • d))) (θ + t • d) :=
      (hL (θ + t • d)).hasGradientAt.hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt t hline
    change HasDerivAt φ (InnerProductSpace.toDual ℝ Θ (∇ L (θ + t • d)) d) t at hcomp
    rwa [InnerProductSpace.toDual_apply_apply] at hcomp
  have hcont : Continuous (fun t : ℝ ↦ ⟪∇ L (θ + t • d), d⟫) :=
    (hLip.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
      continuous_const
  have hftc : (∫ t in (0 : ℝ)..1, ⟪∇ L (θ + t • d), d⟫) =
      L (fessncGradStep L γ θ) - L θ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hcont.intervalIntegrable 0 1)
    have h1 : φ 1 = L (fessncGradStep L γ θ) := by
      simp [φ, fessncGradStep_apply, d, sub_eq_add_neg]
    have h0 : φ 0 = L θ := by simp [φ]
    linarith [h]
  have hd_norm : ‖d‖ = γ * ‖∇ L θ‖ := by
    rw [show d = (-γ) • ∇ L θ from rfl, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hγ]
  have h0_inner : ⟪∇ L θ, d⟫ = -γ * ‖∇ L θ‖ ^ 2 := by
    rw [show d = (-γ) • ∇ L θ from rfl, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ⟪∇ L (θ + t • d), d⟫ ≤ -γ * ‖∇ L θ‖ ^ 2 + ((KL : ℝ) * γ ^ 2 * ‖∇ L θ‖ ^ 2) * t :=
    fun t ht ↦ by
      have hdiff : ⟪∇ L (θ + t • d), d⟫ - ⟪∇ L θ, d⟫ ≤
          ‖∇ L (θ + t • d) - ∇ L θ‖ * ‖d‖ := by
        rw [← inner_sub_left]; exact real_inner_le_norm _ _
      have hlip_t : ‖∇ L (θ + t • d) - ∇ L θ‖ ≤ (KL : ℝ) * (t * ‖d‖) := by
        have h1 := hLip.dist_le_mul (θ + t • d) θ
        rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht.1] at h1
        exact h1
      have hmul : ‖∇ L (θ + t • d) - ∇ L θ‖ * ‖d‖ ≤
          ((KL : ℝ) * γ ^ 2 * ‖∇ L θ‖ ^ 2) * t := by
        calc ‖∇ L (θ + t • d) - ∇ L θ‖ * ‖d‖
            ≤ ((KL : ℝ) * (t * ‖d‖)) * ‖d‖ := mul_le_mul_of_nonneg_right hlip_t (norm_nonneg d)
          _ = ((KL : ℝ) * ‖d‖ ^ 2) * t := by ring
          _ = ((KL : ℝ) * γ ^ 2 * ‖∇ L θ‖ ^ 2) * t := by rw [hd_norm]; ring
      linarith [h0_inner]
  have hrhs_int : IntervalIntegrable
      (fun t : ℝ ↦ -γ * ‖∇ L θ‖ ^ 2 + ((KL : ℝ) * γ ^ 2 * ‖∇ L θ‖ ^ 2) * t) volume 0 1 :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (hcont.intervalIntegrable 0 1) hrhs_int hpt
  have hid : (∫ t in (0 : ℝ)..1, t) = (1 / 2 : ℝ) := by rw [integral_id]; norm_num
  have hlin : (∫ t in (0 : ℝ)..1, -γ * ‖∇ L θ‖ ^ 2 + ((KL : ℝ) * γ ^ 2 * ‖∇ L θ‖ ^ 2) * t) =
      -γ * (1 - (KL : ℝ) * γ / 2) * ‖∇ L θ‖ ^ 2 := by
    rw [intervalIntegral.integral_add (f := fun _ : ℝ ↦ -γ * ‖∇ L θ‖ ^ 2)
      (g := fun t : ℝ ↦ ((KL : ℝ) * γ ^ 2 * ‖∇ L θ‖ ^ 2) * t)
      (continuous_const.intervalIntegrable 0 1)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hid]
    simp only [sub_zero, smul_eq_mul]; ring
  linarith

/-- Sufficient-step monotone objective decrease when `0 ≤ γ` and `(KL : ℝ) * γ ≤ 1`. -/
theorem fessncGradStep_monotone_decrease {Θ : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {L : Θ → ℝ} (hL : Differentiable ℝ L) {KL : NNReal}
    (hLip : LipschitzWith KL (∇ L)) {γ : ℝ} (hγ : 0 ≤ γ) (hstep : (KL : ℝ) * γ ≤ 1) (θ : Θ) :
    L (fessncGradStep L γ θ) ≤ L θ - (γ / 2) * ‖∇ L θ‖ ^ 2 := by
  have hd := fessncGradStep_lipschitz_grad_descent hL hLip hγ θ
  have hge : (1 / 2 : ℝ) ≤ 1 - (KL : ℝ) * γ / 2 := by linarith
  have hmul : γ * (1 / 2 : ℝ) * ‖∇ L θ‖ ^ 2 ≤ γ * (1 - (KL : ℝ) * γ / 2) * ‖∇ L θ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hge hγ) (sq_nonneg _)
  linarith

end SupervisionLosses

/-! ### 2. Hutchinson trace estimator and detached rank-one VJP identity (`Section 5`) -/

section TraceEstimation

variable {d r M : ℕ}

private theorem trace_hessianMatrix_mul_diff_transpose
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (hessianMatrix V x * g x * (g x)ᵀ).trace =
      Matrix.trace ((g x)ᵀ * hessianMatrix V x * g x) := by
  rw [Matrix.trace_mul_comm (hessianMatrix V x * g x) (g x)ᵀ, ← Matrix.mul_assoc]

private theorem hessianMatrix_entry_symm {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ContDiff ℝ 2 V) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    hessianMatrix V x i j = hessianMatrix V x j i := by
  have htr := congr_arg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M j i)
    (hessianMatrix_transpose (x := x) hV.contDiffAt)
  rw [Matrix.transpose_apply] at htr
  exact htr

/-- Gradient of a directional derivative `y ↦ ⟪xi, ∇ V y⟫` equals `hessianMatrix V x *ᵥ xi` for
any `C²` scalar potential `V`. -/
theorem gradient_inner_gradient_eq_hessianMatrix_mulVec
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (xi x : EuclideanSpace ℝ (Fin d)) :
    ∇ (fun y ↦ ⟪xi, ∇ V y⟫) x =
      (WithLp.equiv 2 (Fin d → ℝ)).symm (hessianMatrix V x *ᵥ xi.ofLp) := by
  have heq : (fun y ↦ ⟪xi, ∇ V y⟫) = fun y ↦ (ContinuousLinearMap.apply ℝ ℝ xi) (fderiv ℝ V y) := by
    ext y
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
    rfl
  have hfderiv2 : DifferentiableAt ℝ (fderiv ℝ V) x :=
    (hV.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  have hfd : HasFDerivAt (fun y ↦ ⟪xi, ∇ V y⟫)
      ((ContinuousLinearMap.apply ℝ ℝ xi).comp (fderiv ℝ (fderiv ℝ V) x)) x := by
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ xi).hasFDerivAt.comp x hfderiv2.hasFDerivAt
  apply ext_inner_right ℝ
  intro w
  rw [real_inner_comm, inner_gradient_right, hfd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have hw : w = ∑ i : Fin d, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hxi : xi = ∑ j : Fin d, xi j • EuclideanSpace.single j (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw, hxi]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [WithLp.equiv_symm_apply, Matrix.mulVec, dotProduct, hessianMatrix_apply,
    RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Exact identification of `hutchinsonTraceSample` with `ProbabilityTheory.hutchinsonEst` applied
to `hessianMatrix V x * g x * (g x)ᵀ` for `C²` potentials `V`. -/
theorem hutchinsonTraceSample_eq_hutchinsonEst {Ω : Type*}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (xi : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    hutchinsonTraceSample V g x (xi ω) =
      ProbabilityTheory.hutchinsonEst (hessianMatrix V x * g x * (g x)ᵀ)
        (fun i ω' ↦ xi ω' i) ω := by
  rw [hutchinsonTraceSample_apply, gradient_inner_gradient_eq_hessianMatrix_mulVec hV,
    ProbabilityTheory.hutchinsonEst_def, ProbabilityTheory.quadForm_def, PiLp.inner_apply]
  let G : Matrix (Fin d) (Fin d) ℝ := g x * (g x)ᵀ
  let H : Matrix (Fin d) (Fin d) ℝ := hessianMatrix V x
  change (∑ i : Fin d, RCLike.re (inner ℝ (((WithLp.equiv 2 (Fin d → ℝ)).symm
      (H *ᵥ (xi ω).ofLp)).ofLp i) (((WithLp.equiv 2 (Fin d → ℝ)).symm
      (G *ᵥ (xi ω).ofLp)).ofLp i))) =
    ∑ k : Fin d, ∑ j : Fin d, (H * g x * (g x)ᵀ) k j * xi ω k * xi ω j
  have hHG : H * g x * (g x)ᵀ = H * G := Matrix.mul_assoc H (g x) (g x)ᵀ
  rw [hHG]
  simp only [WithLp.equiv_symm_apply, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
    Matrix.mulVec, dotProduct]
  have hmid : (∑ i : Fin d, (∑ j : Fin d, G i j * xi ω j) * (∑ k : Fin d, H i k * xi ω k)) =
      ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d, H k i * G i j * (xi ω k * xi ω j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym : H i k = H k i := hessianMatrix_entry_symm hV x i k
    rw [hsym]; ring
  refine hmid.trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, ← Matrix.mul_apply, mul_assoc]

/-- Exact identification of `hutchinsonTraceEstimator` over `M` probe vectors with
`ProbabilityTheory.hutchinsonSampleEst` for `C²` potentials `V`. -/
theorem hutchinsonTraceEstimator_eq_hutchinsonSampleEst {Ω : Type*}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (xis : Fin M → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    hutchinsonTraceEstimator V g x (fun m ↦ xis m ω) =
      ProbabilityTheory.hutchinsonSampleEst (hessianMatrix V x * g x * (g x)ᵀ) M
        (fun m i ω' ↦ xis m ω' i) ω := by
  rw [hutchinsonTraceEstimator_apply, ProbabilityTheory.hutchinsonSampleEst_def, one_div]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ hutchinsonTraceSample_eq_hutchinsonEst hV g x (xis m) ω

private theorem integrable_hutchinsonTraceSample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {xi : Ω → EuclideanSpace ℝ (Fin d)}
    (hint : ∀ i j : Fin d, Integrable (fun ω ↦ xi ω i * xi ω j) P) :
    Integrable (fun ω ↦ hutchinsonTraceSample V g x (xi ω)) P := by
  let A : Matrix (Fin d) (Fin d) ℝ := hessianMatrix V x * g x * (g x)ᵀ
  refine (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul (A i j)).congr ?_
  exact Filter.Eventually.of_forall fun ω ↦ by
    dsimp only
    rw [hutchinsonTraceSample_eq_hutchinsonEst hV, ProbabilityTheory.hutchinsonEst_def,
      ProbabilityTheory.quadForm_def]
    exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_assoc (A i j) _ _).symm

/-- Unbiasedness of `hutchinsonTraceSample` for any random probe vector `xi` with identity second
moment `∫ ω, xi ω i * xi ω j ∂P = δᵢⱼ`. -/
theorem integral_hutchinsonTraceSample_eq_trace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {xi : Ω → EuclideanSpace ℝ (Fin d)}
    (hint : ∀ i j : Fin d, Integrable (fun ω ↦ xi ω i * xi ω j) P)
    (hcov : ∀ i j : Fin d, ∫ ω, xi ω i * xi ω j ∂P = if i = j then 1 else 0) :
    ∫ ω, hutchinsonTraceSample V g x (xi ω) ∂P =
      Matrix.trace ((g x)ᵀ * hessianMatrix V x * g x) := by
  let A : Matrix (Fin d) (Fin d) ℝ := hessianMatrix V x * g x * (g x)ᵀ
  have hcongr : ∫ ω, hutchinsonTraceSample V g x (xi ω) ∂P =
      ∫ ω, ∑ i : Fin d, ∑ j : Fin d, A i j * (xi ω i * xi ω j) ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only
      rw [hutchinsonTraceSample_eq_hutchinsonEst hV, ProbabilityTheory.hutchinsonEst_def,
        ProbabilityTheory.quadForm_def]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_assoc (A i j) _ _)
  rw [hcongr, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul (A i j)]
  have hsum : (∑ i : Fin d, ∫ ω, ∑ j : Fin d, A i j * (xi ω i * xi ω j) ∂P) = A.trace := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul (A i j), Matrix.diag_apply]
    simp_rw [integral_const_mul, hcov]
    simp
  rw [hsum]
  exact trace_hessianMatrix_mul_diff_transpose V g x

/-- Multi-sample unbiasedness of `hutchinsonTraceEstimator` over `M > 0` isotropic probes. -/
theorem integral_hutchinsonTraceEstimator_eq_trace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hM : 0 < M)
    {xis : Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hint : ∀ m : Fin M, ∀ i j : Fin d, Integrable (fun ω ↦ xis m ω i * xis m ω j) P)
    (hcov : ∀ m : Fin M, ∀ i j : Fin d,
      ∫ ω, xis m ω i * xis m ω j ∂P = if i = j then 1 else 0) :
    ∫ ω, hutchinsonTraceEstimator V g x (fun m ↦ xis m ω) ∂P =
      Matrix.trace ((g x)ᵀ * hessianMatrix V x * g x) := by
  simp_rw [hutchinsonTraceEstimator_apply]
  rw [integral_const_mul,
    integral_finsetSum Finset.univ fun m _ ↦ integrable_hutchinsonTraceSample hV g x (hint m)]
  simp_rw [integral_hutchinsonTraceSample_eq_trace hV g x (hint _) (hcov _)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hM.ne'), one_mul]

/-- Unbiasedness of `hutchinsonTraceSample` for independent Rademacher coordinates. -/
theorem integral_hutchinsonTraceSample_rademacher {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {xi : Ω → EuclideanSpace ℝ (Fin d)}
    (hindep : iIndepFun (fun i ω ↦ xi ω i) P)
    (hLaw : ∀ i : Fin d, HasLaw (fun ω ↦ xi ω i) TauCeti.Probability.rademacherMeasure P) :
    ∫ ω, hutchinsonTraceSample V g x (xi ω) ∂P =
      Matrix.trace ((g x)ᵀ * hessianMatrix V x * g x) := by
  simp_rw [hutchinsonTraceSample_eq_hutchinsonEst hV]
  rw [ProbabilityTheory.integral_hutchinsonEst_eq_trace_rademacher _ hindep hLaw,
    trace_hessianMatrix_mul_diff_transpose]

/-- Unbiasedness of `hutchinsonTraceSample` for independent standard Gaussian coordinates. -/
theorem integral_hutchinsonTraceSample_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {xi : Ω → EuclideanSpace ℝ (Fin d)}
    (hindep : iIndepFun (fun i ω ↦ xi ω i) P)
    (hLaw : ∀ i : Fin d, HasLaw (fun ω ↦ xi ω i) (gaussianReal 0 1) P) :
    ∫ ω, hutchinsonTraceSample V g x (xi ω) ∂P =
      Matrix.trace ((g x)ᵀ * hessianMatrix V x * g x) := by
  simp_rw [hutchinsonTraceSample_eq_hutchinsonEst hV]
  rw [ProbabilityTheory.integral_hutchinsonEst_eq_trace_gaussian _ hindep hLaw,
    trace_hessianMatrix_mul_diff_transpose]

/-- Exact deterministic identity for the detached rank-one (`r = 1`) vector-Jacobian product
`rankOneVJPTrace` and `Tr(g(x)ᵀ ∇²V(x) g(x))`. -/
theorem rankOneVJPTrace_eq_trace
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (gVec : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    rankOneVJPTrace V gVec x =
      Matrix.trace ((Matrix.of fun i (_ : Fin 1) ↦ gVec x i)ᵀ * hessianMatrix V x *
        Matrix.of fun i (_ : Fin 1) ↦ gVec x i) := by
  rw [rankOneVJPTrace_apply, gradient_inner_gradient_eq_hessianMatrix_mulVec hV, PiLp.inner_apply]
  rw [Matrix.trace, Fin.sum_univ_one]
  simp only [WithLp.equiv_symm_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hessianMatrix_entry_symm hV x i j]; ring

/-- Exact representation of `derivativeOperator` via `rankOneVJPTrace` for `r = 1` diffusion. -/
theorem derivativeOperator_eq_rankOneVJPTrace
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
    (f u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin 1) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    derivativeOperator f g u V x =
      ⟪∇ V x, controlledDrift f u x⟫ +
        (1 / 2 : ℝ) * rankOneVJPTrace V
          (fun y ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ g y i 0) x := by
  rw [derivativeOperator_apply, rankOneVJPTrace_eq_trace hV]
  have hmat : (Matrix.of fun i (_ : Fin 1) ↦
      ((WithLp.equiv 2 (Fin d → ℝ)).symm fun k ↦ g x k 0) i) = g x := by
    ext i j; rw [Subsingleton.elim j 0]; simp
  rw [hmat]

end TraceEstimation

end

end Papers.arxiv_2405_11406

end
