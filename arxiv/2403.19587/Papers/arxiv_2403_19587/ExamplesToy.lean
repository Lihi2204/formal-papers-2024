module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Johnston, Nikolaos Makras, Sotirios
   Sabanis, "Taming the Interacting Particle Langevin Algorithm: The Superlinear case",
   arXiv:2403.19587, https://arxiv.org/abs/2403.19587. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19587.Assumptions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Model Examples: Higher-Order and Mixed-Term Superlinear Potentials

Higher-order and mixed-term superlinear toy models and joint intended-domain witnesses from Tim
Johnston, Nikolaos Makras, and Sotirios Sabanis, *Taming the Interacting Particle Langevin
Algorithm: The Superlinear case* (`arXiv:2403.19587`,
`tIPLA_arxiv.tex`):

1. **Higher-order superlinear toy potential** (Sec 4.2 & 5.2): `higherOrderCorePot`,
   `higherOrderToyPot`, smoothness, gradients, polynomial Lipschitz gradient (`L = 3m * 2^(4m)`,
   `ℓ = 4m - 2`), `2`-strong convexity, `4`- and `2`-coordinate-wise dissipativity, and zero
   optimizers `jointMinimizer`, `marginalMaximizer`.
2. **Mixed-term superlinear toy potential** (Sec 4.3 & 5.3): `mixedTermToyPot`, exact gradient,
   polynomial Lipschitz gradient (`L = 52`, `ℓ = 3`), `1`-strong convexity, failure of uncoupled
   coordinate-wise dissipativity for `0 < d`, and coupled coordinate-wise dissipativity (`μ = 3`,
   `ρ = 1/2`).
3. **Joint intended-domain witnesses**: `tIplaUnitInit`, `higherOrderToyPot_intendedDomain_witness`,
   `mixedTermToyPot_intendedDomain_witness`, and `tIpla_examples_intendedDomain_witness`.

## Main declarations

* `Papers.arxiv_2403_19587.higherOrderCorePot`,
  `Papers.arxiv_2403_19587.higherOrderCorePot_def`,
  `Papers.arxiv_2403_19587.higherOrderToyPot`, `Papers.arxiv_2403_19587.higherOrderToyPot_def`,
  `Papers.arxiv_2403_19587.higherOrderToyPot_eq_add_core`,
  `Papers.arxiv_2403_19587.contDiff_higherOrderCorePot`,
  `Papers.arxiv_2403_19587.contDiff_higherOrderToyPot`,
  `Papers.arxiv_2403_19587.gradient_higherOrderCorePot`,
  `Papers.arxiv_2403_19587.gradient_higherOrderToyPot`,
  `Papers.arxiv_2403_19587.gradient_higherOrderToyPot_zero`,
  `Papers.arxiv_2403_19587.hasPolyLipGrad_higherOrderCorePot`,
  `Papers.arxiv_2403_19587.hasPolyLipGrad_higherOrderToyPot`,
  `Papers.arxiv_2403_19587.hasStrongConvexGrad_higherOrderToyPot`,
  `Papers.arxiv_2403_19587.hasCoordDissipativity_four_higherOrderToyPot`,
  `Papers.arxiv_2403_19587.hasCoordDissipativity_two_higherOrderToyPot`,
  `Papers.arxiv_2403_19587.jointMinimizer_higherOrderToyPot`,
  `Papers.arxiv_2403_19587.marginalMaximizer_higherOrderToyPot`.
* `Papers.arxiv_2403_19587.mixedTermToyPot`, `Papers.arxiv_2403_19587.mixedTermToyPot_def`,
  `Papers.arxiv_2403_19587.contDiff_mixedTermToyPot`,
  `Papers.arxiv_2403_19587.gradient_mixedTermToyPot`,
  `Papers.arxiv_2403_19587.gradient_mixedTermToyPot_zero`,
  `Papers.arxiv_2403_19587.hasPolyLipGrad_mixedTermToyPot`,
  `Papers.arxiv_2403_19587.hasStrongConvexGrad_mixedTermToyPot`,
  `Papers.arxiv_2403_19587.not_hasCoordDissipativity_mixedTermToyPot`,
  `Papers.arxiv_2403_19587.hasCoupledCoordDissipativity_mixedTermToyPot`.
* `Papers.arxiv_2403_19587.tIplaUnitInit`, `Papers.arxiv_2403_19587.tIplaUnitInit_def`,
  `Papers.arxiv_2403_19587.higherOrderToyPot_intendedDomain_witness`,
  `Papers.arxiv_2403_19587.mixedTermToyPot_intendedDomain_witness`,
  `Papers.arxiv_2403_19587.tIpla_examples_intendedDomain_witness`.

## Source correspondence

* `tIPLA_arxiv.tex`:
  * Section 4.2 (`\label{toy}`, `\eqref{toyU}`, lines 488–509) & Section 5.2 (`\label{remark5}`,
    lines 1459–1542): `higherOrderCorePot`, `higherOrderToyPot`,
    `hasPolyLipGrad_higherOrderCorePot`, `hasPolyLipGrad_higherOrderToyPot`,
    `hasStrongConvexGrad_higherOrderToyPot`, `hasCoordDissipativity_four_higherOrderToyPot`,
    `hasCoordDissipativity_two_higherOrderToyPot`, `jointMinimizer_higherOrderToyPot`,
    `marginalMaximizer_higherOrderToyPot`.
  * Section 4.3 (lines 631–693) & Section 5.3 (`\label{remark7}`, lines 1544–1567):
    `mixedTermToyPot`, `hasPolyLipGrad_mixedTermToyPot`, `hasStrongConvexGrad_mixedTermToyPot`,
    `not_hasCoordDissipativity_mixedTermToyPot`, `hasCoupledCoordDissipativity_mixedTermToyPot`.

## Formalization Notes

* Section 5.2 (`\label{remark6}`, line 1506): the formula for
  `\partial^2 U / \partial x_i \partial x_j` prints `+ 8 x_i \theta_j` where `+ 8 x_i x_j` is
  intended; `\mu = 2` holds unconditionally (`hasStrongConvexGrad_higherOrderToyPot`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2403_19587

section Helpers

private lemma norm_tIplaPairTheta_le {dθ dx : ℕ} (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    ‖tIplaPairTheta v‖ ≤ ‖v‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [norm_sq_eq_tIplaPairTheta_add_tIplaPairX]; exact le_add_of_nonneg_right (sq_nonneg _))

private lemma norm_tIplaPairX_le {dθ dx : ℕ} (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    ‖tIplaPairX v‖ ≤ ‖v‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [norm_sq_eq_tIplaPairTheta_add_tIplaPairX]; exact le_add_of_nonneg_left (sq_nonneg _))

private lemma contDiff_norm_pow_two_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : WithTop ℕ∞} (k : ℕ) : ContDiff ℝ n (fun x : E ↦ ‖x‖ ^ (2 * k)) := by
  simpa [pow_mul] using (contDiff_norm_sq ℝ (n := n) (E := E)).pow k

private lemma hasFDerivAt_norm_pow_two_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (k : ℕ) (x : E) :
    HasFDerivAt (fun z : E ↦ ‖z‖ ^ (2 * k))
      ((2 * (k : ℝ) * ‖x‖ ^ (2 * k - 2)) • innerSL ℝ x) x := by
  have hpow := (hasDerivAt_pow k (‖x‖ ^ 2)).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [show (fun z : E ↦ ‖z‖ ^ (2 * k)) = fun z : E ↦ (‖z‖ ^ 2) ^ k from by ext z; rw [pow_mul]]
  refine hpow.congr_fderiv ?_; ext h
  cases k with
  | zero => simp
  | succ k' =>
    rw [show 2 * (k' + 1) - 2 = 2 * k' by omega, pow_mul, Nat.add_sub_cancel]
    simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_add, Nat.cast_one]; ring

private lemma hasGradientAt_of_tIplaPair_fderiv {dθ dx : ℕ}
    {f : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ}
    {gθ : EuclideanSpace ℝ (Fin dθ)} {gx : EuclideanSpace ℝ (Fin dx)}
    {v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)}
    {L : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) →L[ℝ] ℝ}
    (hf : HasFDerivAt f L v)
    (hL : ∀ h : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx),
      L h = ⟪gθ, tIplaPairTheta h⟫_ℝ + ⟪gx, tIplaPairX h⟫_ℝ) :
    HasGradientAt f (tIplaPair gθ gx) v := by
  rw [hasGradientAt_iff_hasFDerivAt]; refine hf.congr_fderiv ?_; ext h
  rw [hL h, InnerProductSpace.toDual_apply_apply, inner_eq_tIplaPairTheta_add_tIplaPairX,
    tIplaPairTheta_tIplaPair, tIplaPairX_tIplaPair]

private lemma convexOn_norm_pow_linearMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗ[ℝ] F) (k : ℕ) :
    ConvexOn ℝ univ (fun x : E ↦ ‖L x‖ ^ k) := by
  have h1 : ConvexOn ℝ univ (fun x : E ↦ ‖L x‖) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [map_add, map_smul, smul_eq_mul]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  exact h1.pow (fun _ _ ↦ norm_nonneg _) k

private lemma convexOn_higherOrder_quartic_sum {dθ dx : ℕ} (m : ℕ) :
    ConvexOn ℝ univ (fun v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) ↦
      (1 / 2 : ℝ) * (‖tIplaPairX v‖ ^ (2 * m) + ‖tIplaPairTheta v‖ ^ (2 * m)) ^ 2 +
        (1 / 2 : ℝ) * ‖tIplaPairX v‖ ^ (4 * m) +
        (1 / 2 : ℝ) * ‖tIplaPairTheta v‖ ^ (4 * m)) := by
  have hx2 := convexOn_norm_pow_linearMap (tIplaPairXCLM dθ dx).toLinearMap (2 * m)
  have hθ2 := convexOn_norm_pow_linearMap (tIplaPairThetaCLM dθ dx).toLinearMap (2 * m)
  have hx4 := convexOn_norm_pow_linearMap (tIplaPairXCLM dθ dx).toLinearMap (4 * m)
  have hθ4 := convexOn_norm_pow_linearMap (tIplaPairThetaCLM dθ dx).toLinearMap (4 * m)
  have hsq : ConvexOn ℝ univ (fun v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) ↦
      (‖tIplaPairX v‖ ^ (2 * m) + ‖tIplaPairTheta v‖ ^ (2 * m)) ^ 2) :=
    (hx2.add hθ2).pow (fun _ _ ↦ by dsimp; positivity) 2
  exact ((hsq.smul (by norm_num)).add (hx4.smul (by norm_num))).add (hθ4.smul (by norm_num))

private lemma abs_pow_sub_pow_le (k : ℕ) {r s R : ℝ}
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (hr : r ≤ R) (hs : s ≤ R) :
    |r ^ k - s ^ k| ≤ (k : ℝ) * R ^ (k - 1) * |r - s| := by
  have hbound : ∀ t ∈ Icc 0 R, ‖deriv (fun x : ℝ ↦ x ^ k) t‖ ≤ (k : ℝ) * R ^ (k - 1) := by
    intro t ht; rw [(hasDerivAt_pow k t).deriv, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1 _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 _) (Nat.cast_nonneg _)
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hasDerivAt_pow k t).differentiableAt) hbound (convex_Icc 0 R)
    ⟨hs0, hs⟩ ⟨hr0, hr⟩

private lemma norm_pow_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {a b : E} {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖‖a‖ ^ k • a - ‖b‖ ^ k • b‖ ≤ ((k : ℝ) + 1) * R ^ k * ‖a - b‖ := by
  have hR : 0 ≤ R := (norm_nonneg a).trans ha
  rw [show ‖a‖ ^ k • a - ‖b‖ ^ k • b = ‖a‖ ^ k • (a - b) + (‖a‖ ^ k - ‖b‖ ^ k) • b from by
    rw [smul_sub, sub_smul]; abel]
  have h1 : ‖‖a‖ ^ k • (a - b)‖ ≤ R ^ k * ‖a - b‖ := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ha _) (norm_nonneg _)
  have h2 : ‖(‖a‖ ^ k - ‖b‖ ^ k) • b‖ ≤ (k : ℝ) * R ^ k * ‖a - b‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hmul := mul_le_mul ((abs_pow_sub_pow_le k (norm_nonneg a) (norm_nonneg b) ha hb).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le a b) (by positivity))) hb (norm_nonneg _)
      (by positivity)
    cases k with
    | zero => simp
    | succ k' =>
      refine hmul.trans_eq ?_; rw [Nat.add_sub_cancel, show ((k' + 1 : ℕ) : ℝ) * R ^ k' *
        ‖a - b‖ * R = ((k' + 1 : ℕ) : ℝ) * (R ^ k' * R) * ‖a - b‖ from by ring, ← pow_succ]
  calc _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = ((k : ℝ) + 1) * R ^ k * ‖a - b‖ := by ring

end Helpers

/-! ### Part 1: Higher-order superlinear toy example -/

section HigherOrderToy

/-- Core higher-order superlinear potential
`‖x‖ ^ (4 * m) + (‖x‖ ^ (2 * m) + 1) * (‖θ‖ ^ (2 * m) + 1) + ‖θ‖ ^ (4 * m)`
on `EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)`. -/
def higherOrderCorePot {dθ dx : ℕ} (m : ℕ) (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) : ℝ :=
  ‖tIplaPairX v‖ ^ (4 * m) + (‖tIplaPairX v‖ ^ (2 * m) + 1) * (‖tIplaPairTheta v‖ ^ (2 * m) + 1) +
    ‖tIplaPairTheta v‖ ^ (4 * m)

/-- Definitional formula for `higherOrderCorePot`. -/
theorem higherOrderCorePot_def {dθ dx : ℕ} (m : ℕ) (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    higherOrderCorePot m v =
      ‖tIplaPairX v‖ ^ (4 * m) +
        (‖tIplaPairX v‖ ^ (2 * m) + 1) * (‖tIplaPairTheta v‖ ^ (2 * m) + 1) +
        ‖tIplaPairTheta v‖ ^ (4 * m) := rfl

/-- Full higher-order superlinear toy potential combining `higherOrderCorePot m` with the
quartic/quadratic stabilization term `higherOrderCorePot 1`. -/
def higherOrderToyPot {dθ dx : ℕ} (m : ℕ) (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) : ℝ :=
  ‖tIplaPairX v‖ ^ (4 * m) + (‖tIplaPairX v‖ ^ (2 * m) + 1) * (‖tIplaPairTheta v‖ ^ (2 * m) + 1) +
    ‖tIplaPairTheta v‖ ^ (4 * m) +
    ‖tIplaPairX v‖ ^ 4 + (‖tIplaPairX v‖ ^ 2 + 1) * (‖tIplaPairTheta v‖ ^ 2 + 1) +
    ‖tIplaPairTheta v‖ ^ 4

/-- Definitional formula for `higherOrderToyPot`. -/
theorem higherOrderToyPot_def {dθ dx : ℕ} (m : ℕ) (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    higherOrderToyPot m v =
      ‖tIplaPairX v‖ ^ (4 * m) +
        (‖tIplaPairX v‖ ^ (2 * m) + 1) * (‖tIplaPairTheta v‖ ^ (2 * m) + 1) +
        ‖tIplaPairTheta v‖ ^ (4 * m) +
        ‖tIplaPairX v‖ ^ 4 + (‖tIplaPairX v‖ ^ 2 + 1) * (‖tIplaPairTheta v‖ ^ 2 + 1) +
        ‖tIplaPairTheta v‖ ^ 4 := rfl

/-- Decomposition of `higherOrderToyPot m` as `higherOrderCorePot m + higherOrderCorePot 1`. -/
theorem higherOrderToyPot_eq_add_core {dθ dx : ℕ} (m : ℕ)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    higherOrderToyPot m v = higherOrderCorePot m v + higherOrderCorePot 1 v := by
  rw [higherOrderToyPot_def, higherOrderCorePot_def, higherOrderCorePot_def]; ring

/-- Smoothness (`ContDiff ℝ n`) of `higherOrderCorePot m`. -/
theorem contDiff_higherOrderCorePot {dθ dx : ℕ} {n : WithTop ℕ∞} (m : ℕ) :
    ContDiff ℝ n (higherOrderCorePot (dθ := dθ) (dx := dx) m) := by
  rw [show higherOrderCorePot (dθ := dθ) (dx := dx) m = fun v ↦
      ‖tIplaPairX v‖ ^ (2 * (2 * m)) +
        (‖tIplaPairX v‖ ^ (2 * m) + 1) * (‖tIplaPairTheta v‖ ^ (2 * m) + 1) +
        ‖tIplaPairTheta v‖ ^ (2 * (2 * m)) from by
    ext v; rw [higherOrderCorePot_def, show 4 * m = 2 * (2 * m) by ring]]
  exact (((contDiff_norm_pow_two_mul (E := EuclideanSpace ℝ (Fin dx)) (2 * m)).comp
    contDiff_tIplaPairX).add
    ((((contDiff_norm_pow_two_mul (E := EuclideanSpace ℝ (Fin dx)) m).comp
      contDiff_tIplaPairX).add contDiff_const).mul
    (((contDiff_norm_pow_two_mul (E := EuclideanSpace ℝ (Fin dθ)) m).comp
      contDiff_tIplaPairTheta).add contDiff_const))).add
    ((contDiff_norm_pow_two_mul (E := EuclideanSpace ℝ (Fin dθ)) (2 * m)).comp
      contDiff_tIplaPairTheta)

/-- Smoothness (`ContDiff ℝ n`) of `higherOrderToyPot m`. -/
theorem contDiff_higherOrderToyPot {dθ dx : ℕ} {n : WithTop ℕ∞} (m : ℕ) :
    ContDiff ℝ n (higherOrderToyPot (dθ := dθ) (dx := dx) m) := by
  rw [show higherOrderToyPot (dθ := dθ) (dx := dx) m = _ from
    funext (higherOrderToyPot_eq_add_core m)]
  exact (contDiff_higherOrderCorePot m).add (contDiff_higherOrderCorePot 1)

private lemma hasGradientAt_higherOrderCorePot {dθ dx : ℕ} (m : ℕ)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    HasGradientAt (higherOrderCorePot (dθ := dθ) (dx := dx) m)
      (tIplaPair
        ((4 * (m : ℝ) * ‖tIplaPairTheta v‖ ^ (4 * m - 2) +
            2 * (m : ℝ) * (‖tIplaPairX v‖ ^ (2 * m) + 1) * ‖tIplaPairTheta v‖ ^ (2 * m - 2)) •
          tIplaPairTheta v)
        ((4 * (m : ℝ) * ‖tIplaPairX v‖ ^ (4 * m - 2) +
            2 * (m : ℝ) * (‖tIplaPairTheta v‖ ^ (2 * m) + 1) * ‖tIplaPairX v‖ ^ (2 * m - 2)) •
          tIplaPairX v)) v := by
  have h4m {df : ℕ} (L : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) →L[ℝ] EuclideanSpace ℝ (Fin df)) :
      HasFDerivAt (fun w ↦ ‖L w‖ ^ (4 * m))
        ((4 * (m : ℝ) * ‖L v‖ ^ (4 * m - 2)) • ((innerSL ℝ (L v)).comp L)) v := by
    have h0 := (hasFDerivAt_norm_pow_two_mul (2 * m) (L v)).comp v L.hasFDerivAt
    rw [show (fun w ↦ ‖L w‖ ^ (4 * m)) = fun w ↦ ‖L w‖ ^ (2 * (2 * m)) from by
      ext w; congr 1; ring]
    refine h0.congr_fderiv ?_; ext h
    simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat]
    rw [show 2 * (2 * m) - 2 = 4 * m - 2 by omega]; ring
  have hx2 := ((hasFDerivAt_norm_pow_two_mul m (tIplaPairX v)).comp v
    (tIplaPairXCLM dθ dx).hasFDerivAt).add_const 1
  have hθ2 := ((hasFDerivAt_norm_pow_two_mul m (tIplaPairTheta v)).comp v
    (tIplaPairThetaCLM dθ dx).hasFDerivAt).add_const 1
  refine hasGradientAt_of_tIplaPair_fderiv
    (((h4m (tIplaPairXCLM dθ dx)).fun_add (hx2.fun_mul hθ2)).fun_add
      (h4m (tIplaPairThetaCLM dθ dx))) fun h ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    innerSL_apply_apply, tIplaPairXCLM_apply, tIplaPairThetaCLM_apply, smul_eq_mul,
    real_inner_smul_left]; ring

/-- Exact gradient of `higherOrderCorePot m` everywhere (including at `0`). -/
theorem gradient_higherOrderCorePot {dθ dx : ℕ} (m : ℕ)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    gradient (higherOrderCorePot (dθ := dθ) (dx := dx) m) v =
      tIplaPair
        ((4 * (m : ℝ) * ‖tIplaPairTheta v‖ ^ (4 * m - 2) +
            2 * (m : ℝ) * (‖tIplaPairX v‖ ^ (2 * m) + 1) * ‖tIplaPairTheta v‖ ^ (2 * m - 2)) •
          tIplaPairTheta v)
        ((4 * (m : ℝ) * ‖tIplaPairX v‖ ^ (4 * m - 2) +
            2 * (m : ℝ) * (‖tIplaPairTheta v‖ ^ (2 * m) + 1) * ‖tIplaPairX v‖ ^ (2 * m - 2)) •
          tIplaPairX v) :=
  (hasGradientAt_higherOrderCorePot m v).gradient

/-- Exact gradient of `higherOrderToyPot m` everywhere (including at `0`). -/
theorem gradient_higherOrderToyPot {dθ dx : ℕ} (m : ℕ)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    gradient (higherOrderToyPot (dθ := dθ) (dx := dx) m) v =
      tIplaPair
        ((4 * (m : ℝ) * ‖tIplaPairTheta v‖ ^ (4 * m - 2) +
            2 * (m : ℝ) * (‖tIplaPairX v‖ ^ (2 * m) + 1) * ‖tIplaPairTheta v‖ ^ (2 * m - 2) +
            4 * ‖tIplaPairTheta v‖ ^ 2 + 2 * (‖tIplaPairX v‖ ^ 2 + 1)) •
          tIplaPairTheta v)
        ((4 * (m : ℝ) * ‖tIplaPairX v‖ ^ (4 * m - 2) +
            2 * (m : ℝ) * (‖tIplaPairTheta v‖ ^ (2 * m) + 1) * ‖tIplaPairX v‖ ^ (2 * m - 2) +
            4 * ‖tIplaPairX v‖ ^ 2 + 2 * (‖tIplaPairTheta v‖ ^ 2 + 1)) •
          tIplaPairX v) := by
  rw [show higherOrderToyPot (dθ := dθ) (dx := dx) m =
      higherOrderCorePot m + higherOrderCorePot 1 from funext (higherOrderToyPot_eq_add_core m),
    TauCeti.gradient_add ((hasGradientAt_higherOrderCorePot m v).differentiableAt)
      ((hasGradientAt_higherOrderCorePot 1 v).differentiableAt),
    gradient_higherOrderCorePot m, gradient_higherOrderCorePot 1, ← tIplaPair_add]
  congr 1 <;> rw [← add_smul] <;> congr 1 <;> norm_num <;> ring

/-- Vanishing of `gradient (higherOrderToyPot m) 0`. -/
theorem gradient_higherOrderToyPot_zero {dθ dx : ℕ} (m : ℕ) :
    gradient (higherOrderToyPot (dθ := dθ) (dx := dx) m) 0 = 0 := by
  rw [gradient_higherOrderToyPot]; simp

private lemma norm_cross_pow_smul_sub_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
    {m : ℕ} (hm : 1 ≤ m) {a₁ a₂ : E₁} {b₁ b₂ : E₂} {R : ℝ}
    (ha₁ : ‖a₁‖ ≤ R) (ha₂ : ‖a₂‖ ≤ R) (hb₁ : ‖b₁‖ ≤ R) (hb₂ : ‖b₂‖ ≤ R) :
    ‖‖b₁‖ ^ (2 * m) • (‖a₁‖ ^ (2 * m - 2) • a₁) -
        ‖b₂‖ ^ (2 * m) • (‖a₂‖ ^ (2 * m - 2) • a₂)‖ ≤
      (2 * (m : ℝ) - 1) * R ^ (4 * m - 2) * ‖a₁ - a₂‖ +
        2 * (m : ℝ) * R ^ (4 * m - 2) * ‖b₁ - b₂‖ := by
  have hR : 0 ≤ R := (norm_nonneg a₁).trans ha₁
  let g (z : E₁) : E₁ := ‖z‖ ^ (2 * m - 2) • z
  rw [show ‖b₁‖ ^ (2 * m) • (‖a₁‖ ^ (2 * m - 2) • a₁) -
      ‖b₂‖ ^ (2 * m) • (‖a₂‖ ^ (2 * m - 2) • a₂) =
    ‖b₁‖ ^ (2 * m) • (g a₁ - g a₂) + (‖b₁‖ ^ (2 * m) - ‖b₂‖ ^ (2 * m)) • g a₂ from by
    dsimp [g]; rw [smul_sub, sub_smul]; abel]
  have hcast : ((2 * m - 2 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hg := (norm_pow_smul_sub_le (2 * m - 2) ha₁ ha₂).trans_eq (by rw [hcast])
  have ht1 : ‖‖b₁‖ ^ (2 * m) • (g a₁ - g a₂)‖ ≤
      (2 * (m : ℝ) - 1) * R ^ (4 * m - 2) * ‖a₁ - a₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb₁ _) hg (norm_nonneg _)
      (pow_nonneg hR _)).trans_eq ?_
    rw [show R ^ (2 * m) * ((2 * (m : ℝ) - 1) * R ^ (2 * m - 2) * ‖a₁ - a₂‖) =
      (2 * (m : ℝ) - 1) * (R ^ (2 * m) * R ^ (2 * m - 2)) * ‖a₁ - a₂‖ from by ring,
      ← pow_add, show 2 * m + (2 * m - 2) = 4 * m - 2 by omega]
  have ht2 : ‖(‖b₁‖ ^ (2 * m) - ‖b₂‖ ^ (2 * m)) • g a₂‖ ≤
      2 * (m : ℝ) * R ^ (4 * m - 2) * ‖b₁ - b₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hg_n : ‖g a₂‖ ≤ R ^ (2 * m - 1) := by
      rw [show g a₂ = ‖a₂‖ ^ (2 * m - 2) • a₂ from rfl, norm_smul,
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
        show ‖a₂‖ ^ (2 * m - 2) * ‖a₂‖ = ‖a₂‖ ^ (2 * m - 1) from by
          rw [← pow_succ]; congr 1; omega]
      exact pow_le_pow_left₀ (norm_nonneg _) ha₂ _
    have hp := (abs_pow_sub_pow_le (2 * m) (norm_nonneg b₁) (norm_nonneg b₂) hb₁ hb₂).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le b₁ b₂) (by positivity))
    refine (mul_le_mul hp hg_n (norm_nonneg _) (by positivity)).trans_eq ?_; push_cast
    rw [show 2 * (m : ℝ) * R ^ (2 * m - 1) * ‖b₁ - b₂‖ * R ^ (2 * m - 1) =
      2 * (m : ℝ) * (R ^ (2 * m - 1) * R ^ (2 * m - 1)) * ‖b₁ - b₂‖ from by ring,
      ← pow_add, show (2 * m - 1) + (2 * m - 1) = 4 * m - 2 by omega]
  exact (norm_add_le _ _).trans (add_le_add ht1 ht2)

private lemma norm_grad_higherOrderCorePot_sub_le {dθ dx : ℕ} {m : ℕ} (hm : 1 ≤ m)
    (v v' : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    ‖gradient (higherOrderCorePot (dθ := dθ) (dx := dx) m) v -
        gradient (higherOrderCorePot (dθ := dθ) (dx := dx) m) v'‖ ≤
      (8 * (m : ℝ) * (4 * (m : ℝ) - 1) * (max ‖v‖ ‖v'‖) ^ (4 * m - 2) +
        2 * (m : ℝ) * (2 * (m : ℝ) - 1) * (max ‖v‖ ‖v'‖) ^ (2 * m - 2)) * ‖v - v'‖ := by
  let R := max ‖v‖ ‖v'‖
  let θ := tIplaPairTheta v; let θ' := tIplaPairTheta v'
  let x := tIplaPairX v; let x' := tIplaPairX v'
  have hθ : ‖θ‖ ≤ R := (norm_tIplaPairTheta_le v).trans (le_max_left _ _)
  have hθ' : ‖θ'‖ ≤ R := (norm_tIplaPairTheta_le v').trans (le_max_right _ _)
  have hx : ‖x‖ ≤ R := (norm_tIplaPairX_le v).trans (le_max_left _ _)
  have hx' : ‖x'‖ ≤ R := (norm_tIplaPairX_le v').trans (le_max_right _ _)
  have hR : 0 ≤ R := (norm_nonneg θ).trans hθ
  have hdiag (k : ℕ) :
      ‖tIplaPair (‖θ‖ ^ k • θ - ‖θ'‖ ^ k • θ') (‖x‖ ^ k • x - ‖x'‖ ^ k • x')‖ ≤
        ((k : ℝ) + 1) * R ^ k * ‖v - v'‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_; rw [norm_sq_tIplaPair, mul_pow]
    have ha := pow_le_pow_left₀ (norm_nonneg _) (norm_pow_smul_sub_le k hθ hθ') 2
    have hb := pow_le_pow_left₀ (norm_nonneg _) (norm_pow_smul_sub_le k hx hx') 2
    have hsum : ‖θ - θ'‖ ^ 2 + ‖x - x'‖ ^ 2 = ‖v - v'‖ ^ 2 := by
      rw [← tIplaPairTheta_sub, ← tIplaPairX_sub, norm_sq_eq_tIplaPairTheta_add_tIplaPairX]
    nlinarith [ha, hb, hsum]
  have hd4 := (hdiag (4 * m - 2)).trans_eq (by
    rw [show ((4 * m - 2 : ℕ) : ℝ) + 1 = 4 * (m : ℝ) - 1 from by
      rw [Nat.cast_sub (by omega)]; push_cast; ring])
  have hd2 := (hdiag (2 * m - 2)).trans_eq (by
    rw [show ((2 * m - 2 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) - 1 from by
      rw [Nat.cast_sub (by omega)]; push_cast; ring])
  have hθd : ‖θ - θ'‖ ≤ ‖v - v'‖ := by rw [← tIplaPairTheta_sub]; exact norm_tIplaPairTheta_le _
  have hxd : ‖x - x'‖ ≤ ‖v - v'‖ := by rw [← tIplaPairX_sub]; exact norm_tIplaPairX_le _
  have hcross {d₁ d₂ : ℕ} {a₁ a₂ : EuclideanSpace ℝ (Fin d₁)} {b₁ b₂ : EuclideanSpace ℝ (Fin d₂)}
      (ha₁ : ‖a₁‖ ≤ R) (ha₂ : ‖a₂‖ ≤ R) (hb₁ : ‖b₁‖ ≤ R) (hb₂ : ‖b₂‖ ≤ R)
      (had : ‖a₁ - a₂‖ ≤ ‖v - v'‖) (hbd : ‖b₁ - b₂‖ ≤ ‖v - v'‖) :
      ‖‖b₁‖ ^ (2 * m) • (‖a₁‖ ^ (2 * m - 2) • a₁) -
          ‖b₂‖ ^ (2 * m) • (‖a₂‖ ^ (2 * m - 2) • a₂)‖ ≤
        (4 * (m : ℝ) - 1) * R ^ (4 * m - 2) * ‖v - v'‖ := by
    have hm1 : 0 ≤ (2 * (m : ℝ) - 1) * R ^ (4 * m - 2) := by
      have : (1 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
      positivity
    linarith [norm_cross_pow_smul_sub_le hm ha₁ ha₂ hb₁ hb₂,
      mul_le_mul_of_nonneg_left had hm1,
      mul_le_mul_of_nonneg_left hbd (by positivity : 0 ≤ 2 * (m : ℝ) * R ^ (4 * m - 2))]
  have hcθ' : ‖tIplaPair (‖x‖ ^ (2 * m) • (‖θ‖ ^ (2 * m - 2) • θ) -
      ‖x'‖ ^ (2 * m) • (‖θ'‖ ^ (2 * m - 2) • θ')) (0 : EuclideanSpace ℝ (Fin dx))‖ ≤
      (4 * (m : ℝ) - 1) * R ^ (4 * m - 2) * ‖v - v'‖ := by
    rw [show ‖tIplaPair (‖x‖ ^ (2 * m) • (‖θ‖ ^ (2 * m - 2) • θ) -
        ‖x'‖ ^ (2 * m) • (‖θ'‖ ^ (2 * m - 2) • θ')) (0 : EuclideanSpace ℝ (Fin dx))‖ =
        ‖‖x‖ ^ (2 * m) • (‖θ‖ ^ (2 * m - 2) • θ) -
          ‖x'‖ ^ (2 * m) • (‖θ'‖ ^ (2 * m - 2) • θ')‖ from
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [norm_sq_tIplaPair])]
    exact hcross hθ hθ' hx hx' hθd hxd
  have hcx' : ‖tIplaPair (0 : EuclideanSpace ℝ (Fin dθ))
      (‖θ‖ ^ (2 * m) • (‖x‖ ^ (2 * m - 2) • x) -
        ‖θ'‖ ^ (2 * m) • (‖x'‖ ^ (2 * m - 2) • x'))‖ ≤
      (4 * (m : ℝ) - 1) * R ^ (4 * m - 2) * ‖v - v'‖ := by
    rw [show ‖tIplaPair (0 : EuclideanSpace ℝ (Fin dθ))
        (‖θ‖ ^ (2 * m) • (‖x‖ ^ (2 * m - 2) • x) -
          ‖θ'‖ ^ (2 * m) • (‖x'‖ ^ (2 * m - 2) • x'))‖ =
        ‖‖θ‖ ^ (2 * m) • (‖x‖ ^ (2 * m - 2) • x) -
          ‖θ'‖ ^ (2 * m) • (‖x'‖ ^ (2 * m - 2) • x')‖ from
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [norm_sq_tIplaPair])]
    exact hcross hx hx' hθ hθ' hxd hθd
  let p4 := tIplaPair (‖θ‖ ^ (4 * m - 2) • θ - ‖θ'‖ ^ (4 * m - 2) • θ')
    (‖x‖ ^ (4 * m - 2) • x - ‖x'‖ ^ (4 * m - 2) • x')
  let p2 := tIplaPair (‖θ‖ ^ (2 * m - 2) • θ - ‖θ'‖ ^ (2 * m - 2) • θ')
    (‖x‖ ^ (2 * m - 2) • x - ‖x'‖ ^ (2 * m - 2) • x')
  let cθ := tIplaPair (‖x‖ ^ (2 * m) • (‖θ‖ ^ (2 * m - 2) • θ) -
    ‖x'‖ ^ (2 * m) • (‖θ'‖ ^ (2 * m - 2) • θ')) (0 : EuclideanSpace ℝ (Fin dx))
  let cx := tIplaPair (0 : EuclideanSpace ℝ (Fin dθ))
    (‖θ‖ ^ (2 * m) • (‖x‖ ^ (2 * m - 2) • x) -
      ‖θ'‖ ^ (2 * m) • (‖x'‖ ^ (2 * m - 2) • x'))
  have hsm {u : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)} {c₁ c₂ e : ℝ}
      (hc : 0 ≤ c₁) (hu : ‖u‖ ≤ c₂ * e) : ‖c₁ • u‖ ≤ (c₁ * c₂) * e := by
    rw [norm_smul, Real.norm_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left hu hc).trans_eq (by ring)
  have h1 := hsm (by positivity : 0 ≤ 4 * (m : ℝ)) (hd4.trans_eq (mul_assoc _ _ _))
  have h2 := hsm (by positivity : 0 ≤ 2 * (m : ℝ)) (hd2.trans_eq (mul_assoc _ _ _))
  have h3 := hsm (by positivity : 0 ≤ 2 * (m : ℝ)) (hcθ'.trans_eq (mul_assoc _ _ _))
  have h4 := hsm (by positivity : 0 ≤ 2 * (m : ℝ)) (hcx'.trans_eq (mul_assoc _ _ _))
  rw [show gradient (higherOrderCorePot (dθ := dθ) (dx := dx) m) v -
      gradient (higherOrderCorePot (dθ := dθ) (dx := dx) m) v' =
      (4 * (m : ℝ)) • p4 + (2 * (m : ℝ)) • p2 + (2 * (m : ℝ)) • cθ + (2 * (m : ℝ)) • cx from by
    rw [gradient_higherOrderCorePot, gradient_higherOrderCorePot, ← tIplaPair_sub]
    ext p; rcases p with i | j <;> simp [p4, p2, cθ, cx, θ, θ', x, x', add_smul, smul_smul] <;>
      ring]
  have hsum_le := ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)) h4))
  linarith [show (4 * (m : ℝ) * (4 * (m : ℝ) - 1) + 2 * (m : ℝ) * (4 * (m : ℝ) - 1) +
      2 * (m : ℝ) * (4 * (m : ℝ) - 1)) * (R ^ (4 * m - 2) * ‖v - v'‖) +
      2 * (m : ℝ) * (2 * (m : ℝ) - 1) * (R ^ (2 * m - 2) * ‖v - v'‖) =
      (8 * (m : ℝ) * (4 * (m : ℝ) - 1) * R ^ (4 * m - 2) +
        2 * (m : ℝ) * (2 * (m : ℝ) - 1) * R ^ (2 * m - 2)) * ‖v - v'‖ from by ring]

private lemma eighteen_mul_le_pow_four_add_five (m : ℕ) :
    18 * (m : ℝ) ≤ (2 : ℝ) ^ (4 * m) + 5 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · norm_num
    · have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (4 * m) :=
        (show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num).le.trans
          (pow_le_pow_right₀ (by norm_num) (by omega))
      rw [show (2 : ℝ) ^ (4 * (m + 1)) = 16 * (2 : ℝ) ^ (4 * m) by
        rw [mul_add, pow_add]; norm_num; ring]
      push_cast; linarith

private lemma norm_grad_higherOrderCorePot_one_sub_le {dθ dx : ℕ}
    (v v' : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    ‖gradient (higherOrderCorePot (dθ := dθ) (dx := dx) 1) v -
        gradient (higherOrderCorePot (dθ := dθ) (dx := dx) 1) v'‖ ≤
      24 * (1 + ‖v‖ ^ 2 + ‖v'‖ ^ 2) * ‖v - v'‖ := by
  have h0 := norm_grad_higherOrderCorePot_sub_le (dθ := dθ) (dx := dx) (m := 1) le_rfl v v'
  norm_num at h0
  have hmax : max ‖v‖ ‖v'‖ ^ 2 ≤ ‖v‖ ^ 2 + ‖v'‖ ^ 2 := by
    rcases le_total ‖v‖ ‖v'‖ with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)
  exact h0.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

private lemma rpow_four_mul_sub_two {m : ℕ} (hm : 1 ≤ m) (r : ℝ) :
    r ^ (4 * (m : ℝ) - 2) = r ^ (4 * m - 2) := by
  have hexp : ((4 * m - 2 : ℕ) : ℝ) = 4 * (m : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [← hexp, Real.rpow_natCast]

/-- Polynomial local Lipschitz gradient condition (`ℓ = 4 * m - 2`) for `higherOrderCorePot m`
whenever `1 ≤ m`. -/
theorem hasPolyLipGrad_higherOrderCorePot {dθ dx : ℕ} {m : ℕ} (hm : 1 ≤ m) :
    HasPolyLipGrad (2 * (m : ℝ) * (2 : ℝ) ^ (4 * m)) (4 * (m : ℝ) - 2)
      (higherOrderCorePot (dθ := dθ) (dx := dx) m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hℓ_pos : (0 : ℝ) < 4 * (m : ℝ) - 2 := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm; linarith
  refine ⟨contDiff_higherOrderCorePot m, by positivity, hℓ_pos, fun v v' ↦ ?_⟩
  rw [rpow_four_mul_sub_two hm, rpow_four_mul_sub_two hm]
  have hmax : max ‖v‖ ‖v'‖ ^ (4 * m - 2) ≤ ‖v‖ ^ (4 * m - 2) + ‖v'‖ ^ (4 * m - 2) := by
    rcases le_total ‖v‖ ‖v'‖ with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)
  have h0 := norm_grad_higherOrderCorePot_sub_le (dθ := dθ) (dx := dx) hm v v'
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have h1 := norm_grad_higherOrderCorePot_one_sub_le v v'; norm_num at h1 ⊢
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ‖v‖, sq_nonneg ‖v'‖])
      (norm_nonneg _))
  · have hlow : max ‖v‖ ‖v'‖ ^ (2 * m - 2) ≤ 1 + max ‖v‖ ‖v'‖ ^ (4 * m - 2) := by
      rcases le_or_gt (max ‖v‖ ‖v'‖) 1 with h1 | h1
      · exact (pow_le_one₀ (le_max_of_le_left (norm_nonneg _)) h1).trans
          (le_add_of_nonneg_right (pow_nonneg (le_max_of_le_left (norm_nonneg _)) _))
      · exact (pow_le_pow_right₀ h1.le (by omega : 2 * m - 2 ≤ 4 * m - 2)).trans
          (le_add_of_nonneg_left zero_le_one)
    have hbound : 8 * (m : ℝ) * (4 * (m : ℝ) - 1) * max ‖v‖ ‖v'‖ ^ (4 * m - 2) +
        2 * (m : ℝ) * (2 * (m : ℝ) - 1) * max ‖v‖ ‖v'‖ ^ (2 * m - 2) ≤
        (36 * (m : ℝ) ^ 2 - 10 * (m : ℝ)) * (1 + ‖v‖ ^ (4 * m - 2) + ‖v'‖ ^ (4 * m - 2)) := by
      have hsum_nn : 0 ≤ max ‖v‖ ‖v'‖ ^ (4 * m - 2) :=
        pow_nonneg (le_max_of_le_left (norm_nonneg _)) _
      nlinarith [(by nlinarith : (0 : ℝ) ≤ 2 * (m : ℝ) * (2 * (m : ℝ) - 1)),
        (by nlinarith : (0 : ℝ) ≤ 8 * (m : ℝ) * (4 * (m : ℝ) - 1))]
    have hconst : 36 * (m : ℝ) ^ 2 - 10 * (m : ℝ) ≤ 2 * (m : ℝ) * (2 : ℝ) ^ (4 * m) := by
      nlinarith [mul_le_mul_of_nonneg_left (eighteen_mul_le_pow_four_add_five m) hm_pos.le]
    exact h0.trans (mul_le_mul_of_nonneg_right
      (hbound.trans (mul_le_mul_of_nonneg_right hconst (by positivity))) (norm_nonneg _))

/-- Polynomial local Lipschitz gradient condition (`ℓ = 4 * m - 2`) for `higherOrderToyPot m`
whenever `1 ≤ m`. -/
theorem hasPolyLipGrad_higherOrderToyPot {dθ dx : ℕ} {m : ℕ} (hm : 1 ≤ m) :
    HasPolyLipGrad (3 * (m : ℝ) * (2 : ℝ) ^ (4 * m)) (4 * (m : ℝ) - 2)
      (higherOrderToyPot (dθ := dθ) (dx := dx) m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hℓ_pos : (0 : ℝ) < 4 * (m : ℝ) - 2 := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm; linarith
  refine ⟨contDiff_higherOrderToyPot m, by positivity, hℓ_pos, fun v v' ↦ ?_⟩
  rw [rpow_four_mul_sub_two hm, rpow_four_mul_sub_two hm]
  rw [show gradient (higherOrderToyPot (dθ := dθ) (dx := dx) m) v -
      gradient (higherOrderToyPot (dθ := dθ) (dx := dx) m) v' =
      (gradient (higherOrderCorePot (dθ := dθ) (dx := dx) m) v -
        gradient (higherOrderCorePot (dθ := dθ) (dx := dx) m) v') +
      (gradient (higherOrderCorePot (dθ := dθ) (dx := dx) 1) v -
        gradient (higherOrderCorePot (dθ := dθ) (dx := dx) 1) v') from by
    rw [show higherOrderToyPot (dθ := dθ) (dx := dx) m =
        higherOrderCorePot m + higherOrderCorePot 1 from funext (higherOrderToyPot_eq_add_core m),
      TauCeti.gradient_add ((hasGradientAt_higherOrderCorePot m v).differentiableAt)
        ((hasGradientAt_higherOrderCorePot 1 v).differentiableAt),
      TauCeti.gradient_add ((hasGradientAt_higherOrderCorePot m v').differentiableAt)
        ((hasGradientAt_higherOrderCorePot 1 v').differentiableAt)]; abel]
  have htri := norm_add_le
    (gradient (higherOrderCorePot (dθ := dθ) (dx := dx) m) v -
      gradient (higherOrderCorePot (dθ := dθ) (dx := dx) m) v')
    (gradient (higherOrderCorePot (dθ := dθ) (dx := dx) 1) v -
      gradient (higherOrderCorePot (dθ := dθ) (dx := dx) 1) v')
  have hcore_m := (hasPolyLipGrad_higherOrderCorePot (dθ := dθ) (dx := dx) hm).2.2.2 v v'
  rw [rpow_four_mul_sub_two hm, rpow_four_mul_sub_two hm] at hcore_m
  have hcore_1 := norm_grad_higherOrderCorePot_one_sub_le (dθ := dθ) (dx := dx) v v'
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have h1 := htri.trans (add_le_add hcore_1 hcore_1)
    norm_num at h1 ⊢; exact h1.trans_eq (by ring)
  · have hpow_le (r : ℝ) (hr : 0 ≤ r) : r ^ 2 ≤ 1 + r ^ (4 * m - 2) := by
      rcases le_or_gt r 1 with hr1 | hr1
      · exact (pow_le_one₀ hr hr1).trans (le_add_of_nonneg_right (pow_nonneg hr _))
      · exact (pow_le_pow_right₀ hr1.le (by omega : 2 ≤ 4 * m - 2)).trans
          (le_add_of_nonneg_left zero_le_one)
    have hsum_le : 1 + ‖v‖ ^ 2 + ‖v'‖ ^ 2 ≤
        3 * (1 + ‖v‖ ^ (4 * m - 2) + ‖v'‖ ^ (4 * m - 2)) := by
      linarith [hpow_le ‖v‖ (norm_nonneg _), hpow_le ‖v'‖ (norm_nonneg _),
        pow_nonneg (norm_nonneg v) (4 * m - 2), pow_nonneg (norm_nonneg v') (4 * m - 2)]
    have h72 : (72 : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ (4 * m) := by
      have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have h2m : (256 : ℝ) ≤ (2 : ℝ) ^ (4 * m) :=
        (show (256 : ℝ) = (2 : ℝ) ^ 8 by norm_num).le.trans
          (pow_le_pow_right₀ (by norm_num) (by omega))
      nlinarith
    have hcore_1' := hcore_1.trans (mul_le_mul_of_nonneg_right
      ((by linarith : 24 * (1 + ‖v‖ ^ 2 + ‖v'‖ ^ 2) ≤
        72 * (1 + ‖v‖ ^ (4 * m - 2) + ‖v'‖ ^ (4 * m - 2))).trans
        (mul_le_mul_of_nonneg_right h72 (by positivity))) (norm_nonneg _))
    calc _ ≤ _ := htri.trans (add_le_add hcore_m hcore_1')
      _ = 3 * (m : ℝ) * (2 : ℝ) ^ (4 * m) * (1 + ‖v‖ ^ (4 * m - 2) + ‖v'‖ ^ (4 * m - 2)) *
            ‖v - v'‖ := by ring

/-- Global `2`-strong convexity (`HasStrongConvexGrad 2`) of `higherOrderToyPot m`. -/
theorem hasStrongConvexGrad_higherOrderToyPot {dθ dx : ℕ} (m : ℕ) :
    HasStrongConvexGrad 2 (higherOrderToyPot (dθ := dθ) (dx := dx) m) := by
  refine (hasStrongConvexGrad_iff_strongConvexOn (contDiff_higherOrderToyPot m)
    (by norm_num)).mpr ?_
  rw [strongConvexOn_iff_convex]
  have hx2m := convexOn_norm_pow_linearMap (tIplaPairXCLM dθ dx).toLinearMap (2 * m)
  have hθ2m := convexOn_norm_pow_linearMap (tIplaPairThetaCLM dθ dx).toLinearMap (2 * m)
  have hcore : ConvexOn ℝ univ (higherOrderCorePot (dθ := dθ) (dx := dx) m) := by
    rw [show higherOrderCorePot (dθ := dθ) (dx := dx) m =
        ((fun v ↦ (1 / 2 : ℝ) * (‖tIplaPairX v‖ ^ (2 * m) + ‖tIplaPairTheta v‖ ^ (2 * m)) ^ 2 +
          (1 / 2 : ℝ) * ‖tIplaPairX v‖ ^ (4 * m) + (1 / 2 : ℝ) * ‖tIplaPairTheta v‖ ^ (4 * m)) +
          (fun v ↦ ‖tIplaPairX v‖ ^ (2 * m)) + (fun v ↦ ‖tIplaPairTheta v‖ ^ (2 * m)) +
          fun _ ↦ (1 : ℝ)) from by
      ext v; simp only [Pi.add_apply]; rw [higherOrderCorePot_def]; ring]
    exact (((convexOn_higherOrder_quartic_sum m).add hx2m).add hθ2m).add
      (convexOn_const 1 convex_univ)
  rw [show (fun v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) ↦
      higherOrderToyPot (dθ := dθ) (dx := dx) m v - (2 / 2 : ℝ) * ‖v‖ ^ 2) =
      (higherOrderCorePot (dθ := dθ) (dx := dx) m +
        (fun v ↦ (1 / 2 : ℝ) * (‖tIplaPairX v‖ ^ 2 + ‖tIplaPairTheta v‖ ^ 2) ^ 2 +
          (1 / 2 : ℝ) * ‖tIplaPairX v‖ ^ 4 + (1 / 2 : ℝ) * ‖tIplaPairTheta v‖ ^ 4) +
        fun _ ↦ (1 : ℝ)) from by
    ext v; simp only [Pi.add_apply]
    rw [higherOrderToyPot_eq_add_core, higherOrderCorePot_def 1,
      norm_sq_eq_tIplaPairTheta_add_tIplaPairX]; ring]
  exact (hcore.add (convexOn_higherOrder_quartic_sum 1)).add (convexOn_const 1 convex_univ)

/-- Sharp coordinate-wise dissipativity (`μ = 4`) for `higherOrderToyPot m`. -/
theorem hasCoordDissipativity_four_higherOrderToyPot {dθ dx : ℕ} (m : ℕ) :
    HasCoordDissipativity 4 (higherOrderToyPot (dθ := dθ) (dx := dx) m) := by
  refine ⟨by norm_num, fun v i ↦ ?_⟩
  rw [gradient_higherOrderToyPot_zero, PiLp.zero_apply, zero_pow two_ne_zero, mul_zero, sub_zero,
    gradient_higherOrderToyPot]
  rcases i with k | j
  · simp only [tIplaPair_apply_inl, PiLp.smul_apply, smul_eq_mul, tIplaPairTheta_apply]
    nlinarith [sq_nonneg (v (Sum.inl k)), sq_nonneg ‖tIplaPairTheta v‖, sq_nonneg ‖tIplaPairX v‖,
      (by positivity : 0 ≤ 4 * (m : ℝ) * ‖tIplaPairTheta v‖ ^ (4 * m - 2)),
      (by positivity : 0 ≤ 2 * (m : ℝ) * (‖tIplaPairX v‖ ^ (2 * m) + 1) *
        ‖tIplaPairTheta v‖ ^ (2 * m - 2))]
  · simp only [tIplaPair_apply_inr, PiLp.smul_apply, smul_eq_mul, tIplaPairX_apply]
    nlinarith [sq_nonneg (v (Sum.inr j)), sq_nonneg ‖tIplaPairTheta v‖, sq_nonneg ‖tIplaPairX v‖,
      (by positivity : 0 ≤ 4 * (m : ℝ) * ‖tIplaPairX v‖ ^ (4 * m - 2)),
      (by positivity : 0 ≤ 2 * (m : ℝ) * (‖tIplaPairTheta v‖ ^ (2 * m) + 1) *
        ‖tIplaPairX v‖ ^ (2 * m - 2))]

/-- Coordinate-wise dissipativity (`μ = 2`) for `higherOrderToyPot m`. -/
theorem hasCoordDissipativity_two_higherOrderToyPot {dθ dx : ℕ} (m : ℕ) :
    HasCoordDissipativity 2 (higherOrderToyPot (dθ := dθ) (dx := dx) m) := by
  obtain ⟨_, h4⟩ := hasCoordDissipativity_four_higherOrderToyPot (dθ := dθ) (dx := dx) m
  refine ⟨by norm_num, fun v i ↦ ?_⟩
  have hi := h4 v i
  rw [gradient_higherOrderToyPot_zero, PiLp.zero_apply, zero_pow two_ne_zero, mul_zero, sub_zero]
    at hi ⊢
  linarith [sq_nonneg (v i)]

/-- The unique global joint minimizer of `higherOrderToyPot m` is `0`. -/
theorem jointMinimizer_higherOrderToyPot {dθ dx : ℕ} {m : ℕ} (hm : 1 ≤ m) :
    jointMinimizer (higherOrderToyPot (dθ := dθ) (dx := dx) m) = 0 := by
  have hsc := (hasStrongConvexGrad_higherOrderToyPot (dθ := dθ) (dx := dx) m).strongConvexOn
  refine (eq_jointMinimizer_of_isMinOn hsc (by norm_num) fun v _ ↦ ?_).symm
  change higherOrderToyPot (dθ := dθ) (dx := dx) m 0 ≤
    higherOrderToyPot (dθ := dθ) (dx := dx) m v
  rw [higherOrderToyPot_def, higherOrderToyPot_def]
  simp only [tIplaPairX_zero, tIplaPairTheta_zero, norm_zero,
    zero_pow (by omega : 4 * m ≠ 0), zero_pow (by omega : 2 * m ≠ 0),
    zero_add, mul_one, add_zero, zero_pow (by norm_num : 4 ≠ 0), zero_pow two_ne_zero]
  nlinarith [pow_nonneg (norm_nonneg (tIplaPairX v)) (2 * m),
    pow_nonneg (norm_nonneg (tIplaPairTheta v)) (2 * m),
    pow_nonneg (norm_nonneg (tIplaPairX v)) (4 * m),
    pow_nonneg (norm_nonneg (tIplaPairTheta v)) (4 * m),
    sq_nonneg ‖tIplaPairX v‖, sq_nonneg ‖tIplaPairTheta v‖,
    pow_nonneg (norm_nonneg (tIplaPairX v)) 4, pow_nonneg (norm_nonneg (tIplaPairTheta v)) 4]

/-- The unique global marginal likelihood maximizer of `higherOrderToyPot m` is `0`. -/
theorem marginalMaximizer_higherOrderToyPot {dθ dx : ℕ} {m : ℕ} (hm : 1 ≤ m) :
    marginalMaximizer (higherOrderToyPot (dθ := dθ) (dx := dx) m) = 0 := by
  have hsc := (hasStrongConvexGrad_higherOrderToyPot (dθ := dθ) (dx := dx) m).strongConvexOn
  refine (eq_marginalMaximizer_of_isMaxOn hsc (by norm_num) fun θ _ ↦ ?_).symm
  change marginalLikelihood (higherOrderToyPot (dθ := dθ) (dx := dx) m) θ ≤
    marginalLikelihood (higherOrderToyPot (dθ := dθ) (dx := dx) m) 0
  rw [marginalLikelihood_def, marginalLikelihood_def]
  refine integral_mono (integrable_exp_neg_tIplaPair hsc (by norm_num) θ)
    (integrable_exp_neg_tIplaPair hsc (by norm_num) 0) fun x ↦
    Real.exp_le_exp.mpr (neg_le_neg ?_)
  rw [higherOrderToyPot_def, higherOrderToyPot_def, tIplaPairX_tIplaPair, tIplaPairTheta_tIplaPair,
    tIplaPairX_tIplaPair, tIplaPairTheta_tIplaPair]
  simp only [norm_zero, zero_pow (by omega : 4 * m ≠ 0), zero_pow (by omega : 2 * m ≠ 0),
    zero_add, mul_one, add_zero, zero_pow (by norm_num : 4 ≠ 0), zero_pow two_ne_zero]
  have ha : ‖x‖ ^ (2 * m) + 1 ≤ (‖x‖ ^ (2 * m) + 1) * (‖θ‖ ^ (2 * m) + 1) :=
    le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg θ) (2 * m)])
  have hb : ‖x‖ ^ 2 + 1 ≤ (‖x‖ ^ 2 + 1) * (‖θ‖ ^ 2 + 1) :=
    le_mul_of_one_le_right (by positivity) (by linarith [sq_nonneg ‖θ‖])
  linarith [pow_nonneg (norm_nonneg θ) (4 * m), pow_nonneg (norm_nonneg θ) 4]

end HigherOrderToy

/-! ### Part 2: Mixed-term superlinear toy example -/

section MixedTermToy

/-- Mixed-term superlinear toy potential
`⟪x, θ⟫_ℝ + ‖x‖ ^ 4 + (‖x‖ ^ 2 + 1) * (‖θ‖ ^ 2 + 1) + ‖θ‖ ^ 4`
on `EuclideanSpace ℝ (Fin d ⊕ Fin d)`. -/
def mixedTermToyPot {d : ℕ} (v : EuclideanSpace ℝ (Fin d ⊕ Fin d)) : ℝ :=
  ⟪tIplaPairX v, tIplaPairTheta v⟫_ℝ + ‖tIplaPairX v‖ ^ 4 +
    (‖tIplaPairX v‖ ^ 2 + 1) * (‖tIplaPairTheta v‖ ^ 2 + 1) + ‖tIplaPairTheta v‖ ^ 4

/-- Definitional formula for `mixedTermToyPot`. -/
theorem mixedTermToyPot_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    mixedTermToyPot v =
      ⟪tIplaPairX v, tIplaPairTheta v⟫_ℝ + ‖tIplaPairX v‖ ^ 4 +
        (‖tIplaPairX v‖ ^ 2 + 1) * (‖tIplaPairTheta v‖ ^ 2 + 1) + ‖tIplaPairTheta v‖ ^ 4 := rfl

private lemma mixedTermToyPot_eq {d : ℕ} (v : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    mixedTermToyPot v =
      ⟪tIplaPairX v, tIplaPairTheta v⟫_ℝ + higherOrderCorePot (dθ := d) (dx := d) 1 v := by
  rw [mixedTermToyPot_def, higherOrderCorePot_def]; ring

/-- Smoothness (`ContDiff ℝ n`) of `mixedTermToyPot`. -/
theorem contDiff_mixedTermToyPot {d : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (mixedTermToyPot (d := d)) := by
  rw [show mixedTermToyPot (d := d) = _ from funext mixedTermToyPot_eq]
  exact (contDiff_tIplaPairX.inner ℝ contDiff_tIplaPairTheta).add (contDiff_higherOrderCorePot 1)

private lemma hasGradientAt_inner_tIplaPair {d : ℕ} (v : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ ⟪tIplaPairX w, tIplaPairTheta w⟫_ℝ)
      (tIplaPair (tIplaPairX v) (tIplaPairTheta v)) v := by
  have hfd := ((tIplaPairXCLM d d).hasFDerivAt (x := v)).inner ℝ
    ((tIplaPairThetaCLM d d).hasFDerivAt (x := v))
  refine hasGradientAt_of_tIplaPair_fderiv hfd fun h ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
    tIplaPairXCLM_apply, tIplaPairThetaCLM_apply]
  rw [real_inner_comm (x := tIplaPairX h) (y := tIplaPairTheta v), add_comm]

/-- Exact gradient of `mixedTermToyPot`. -/
theorem gradient_mixedTermToyPot {d : ℕ} (v : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    gradient (mixedTermToyPot (d := d)) v =
      tIplaPair
        ((4 * ‖tIplaPairTheta v‖ ^ 2 + 2 * (‖tIplaPairX v‖ ^ 2 + 1)) • tIplaPairTheta v +
          tIplaPairX v)
        ((4 * ‖tIplaPairX v‖ ^ 2 + 2 * (‖tIplaPairTheta v‖ ^ 2 + 1)) • tIplaPairX v +
          tIplaPairTheta v) := by
  rw [show mixedTermToyPot (d := d) = (fun w ↦ ⟪tIplaPairX w, tIplaPairTheta w⟫_ℝ) +
      higherOrderCorePot (dθ := d) (dx := d) 1 from funext mixedTermToyPot_eq,
    TauCeti.gradient_add (hasGradientAt_inner_tIplaPair v).differentiableAt
      (hasGradientAt_higherOrderCorePot 1 v).differentiableAt,
    (hasGradientAt_inner_tIplaPair v).gradient, gradient_higherOrderCorePot 1, ← tIplaPair_add]
  congr 1 <;> norm_num <;> abel

/-- Vanishing of `gradient (mixedTermToyPot (d := d)) 0`. -/
theorem gradient_mixedTermToyPot_zero {d : ℕ} :
    gradient (mixedTermToyPot (d := d)) 0 = 0 := by
  rw [gradient_mixedTermToyPot]; simp

/-- Polynomial local Lipschitz gradient condition (`L = 52`, `ℓ = 3`) for `mixedTermToyPot`. -/
theorem hasPolyLipGrad_mixedTermToyPot {d : ℕ} :
    HasPolyLipGrad 52 3 (mixedTermToyPot (d := d)) := by
  refine ⟨contDiff_mixedTermToyPot, by norm_num, by norm_num, fun v v' ↦ ?_⟩
  have hdiff :
      gradient (mixedTermToyPot (d := d)) v - gradient (mixedTermToyPot (d := d)) v' =
        tIplaPair (tIplaPairX (v - v')) (tIplaPairTheta (v - v')) +
          (gradient (higherOrderCorePot (dθ := d) (dx := d) 1) v -
            gradient (higherOrderCorePot (dθ := d) (dx := d) 1) v') := by
    rw [show mixedTermToyPot (d := d) = (fun w ↦ ⟪tIplaPairX w, tIplaPairTheta w⟫_ℝ) +
        higherOrderCorePot (dθ := d) (dx := d) 1 from funext mixedTermToyPot_eq,
      TauCeti.gradient_add (hasGradientAt_inner_tIplaPair v).differentiableAt
        (hasGradientAt_higherOrderCorePot 1 v).differentiableAt,
      TauCeti.gradient_add (hasGradientAt_inner_tIplaPair v').differentiableAt
        (hasGradientAt_higherOrderCorePot 1 v').differentiableAt,
      (hasGradientAt_inner_tIplaPair v).gradient, (hasGradientAt_inner_tIplaPair v').gradient,
      add_sub_add_comm, ← tIplaPair_sub, tIplaPairX_sub, tIplaPairTheta_sub]
  rw [hdiff]
  have hlin_norm : ‖tIplaPair (tIplaPairX (v - v')) (tIplaPairTheta (v - v'))‖ = ‖v - v'‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [norm_sq_tIplaPair, norm_sq_eq_tIplaPairTheta_add_tIplaPairX]; ring)
  have htri := (norm_add_le _ _).trans
    (add_le_add hlin_norm.le (norm_grad_higherOrderCorePot_one_sub_le (dθ := d) (dx := d) v v'))
  have hcube (r : ℝ) (hr : 0 ≤ r) : 3 * r ^ 2 ≤ 1 + 2 * r ^ 3 := by
    nlinarith [sq_nonneg (r - 1), mul_nonneg (sq_nonneg (r - 1)) (by linarith : 0 ≤ 2 * r + 1)]
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  have hcoef : 1 + 24 * (1 + ‖v‖ ^ 2 + ‖v'‖ ^ 2) ≤ 52 * (1 + ‖v‖ ^ 3 + ‖v'‖ ^ 3) := by
    linarith [hcube ‖v‖ (norm_nonneg _), hcube ‖v'‖ (norm_nonneg _),
      pow_nonneg (norm_nonneg v) 3, pow_nonneg (norm_nonneg v') 3]
  exact (htri.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))

/-- Global `1`-strong convexity (`HasStrongConvexGrad 1`) of `mixedTermToyPot`. -/
theorem hasStrongConvexGrad_mixedTermToyPot {d : ℕ} :
    HasStrongConvexGrad 1 (mixedTermToyPot (d := d)) := by
  refine (hasStrongConvexGrad_iff_strongConvexOn contDiff_mixedTermToyPot one_pos).mpr ?_
  rw [strongConvexOn_iff_convex]
  rw [show (fun v : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦
      mixedTermToyPot (d := d) v - (1 / 2 : ℝ) * ‖v‖ ^ 2) =
      ((fun v ↦ (1 / 2 : ℝ) * (‖tIplaPairX v‖ ^ 2 + ‖tIplaPairTheta v‖ ^ 2) ^ 2 +
          (1 / 2 : ℝ) * ‖tIplaPairX v‖ ^ 4 + (1 / 2 : ℝ) * ‖tIplaPairTheta v‖ ^ 4) +
        (fun v ↦ (1 / 2 : ℝ) * ‖tIplaPairTheta v + tIplaPairX v‖ ^ 2) +
        fun _ ↦ (1 : ℝ)) from by
    ext v; simp only [Pi.add_apply]
    rw [mixedTermToyPot_def, norm_sq_eq_tIplaPairTheta_add_tIplaPairX, norm_add_sq_real,
      real_inner_comm (x := tIplaPairTheta v) (y := tIplaPairX v)]; ring]
  have hsum := (convexOn_norm_pow_linearMap
    ((tIplaPairThetaCLM d d).toLinearMap + (tIplaPairXCLM d d).toLinearMap) 2).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  exact ((convexOn_higherOrder_quartic_sum 1).add hsum).add (convexOn_const 1 convex_univ)

/-- Failure of coordinate-wise dissipativity (`HasCoordDissipativity μ`) for `mixedTermToyPot`
for every `μ : ℝ` whenever `0 < d`. -/
theorem not_hasCoordDissipativity_mixedTermToyPot {d : ℕ} (hd : 0 < d) (μ : ℝ) :
    ¬ HasCoordDissipativity μ (mixedTermToyPot (d := d)) := by
  intro ⟨hμ, hcoord⟩
  let idx : Fin d := ⟨0, hd⟩; let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single idx (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let θ := -e₀; let x := (1 / 8 : ℝ) • e₀; let v := tIplaPair θ x
  have htest := hcoord v (Sum.inr idx)
  rw [gradient_mixedTermToyPot_zero, PiLp.zero_apply, zero_pow two_ne_zero, mul_zero, sub_zero,
    gradient_mixedTermToyPot] at htest
  have hθnorm : ‖θ‖ ^ 2 = 1 := by simp [θ, he₀]
  have hxnorm : ‖x‖ ^ 2 = 1 / 64 := by
    rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (by norm_num)]; norm_num
  have hvi : v (Sum.inr idx) = 1 / 8 := by simp [v, x, e₀]
  have hgi : tIplaPair ((4 * ‖tIplaPairTheta v‖ ^ 2 + 2 * (‖tIplaPairX v‖ ^ 2 + 1)) •
      tIplaPairTheta v + tIplaPairX v)
      ((4 * ‖tIplaPairX v‖ ^ 2 + 2 * (‖tIplaPairTheta v‖ ^ 2 + 1)) • tIplaPairX v +
        tIplaPairTheta v) (Sum.inr idx) = -63 / 128 := by
    simp only [tIplaPair_apply_inr, tIplaPairTheta_tIplaPair, tIplaPairX_tIplaPair,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v, hθnorm, hxnorm, θ, x, e₀]; norm_num
  rw [hgi, hvi] at htest; linarith

/-- Coupled coordinate-wise dissipativity (`μ = 3`, `ρ = 1 / 2`) for `mixedTermToyPot`. -/
theorem hasCoupledCoordDissipativity_mixedTermToyPot {d : ℕ} :
    HasCoupledCoordDissipativity 3 (1 / 2) (mixedTermToyPot (d := d)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun θ x i ↦ ?_⟩
  rw [gradient_mixedTermToyPot_zero, tIplaPairTheta_zero, tIplaPairX_zero, PiLp.zero_apply,
    zero_pow two_ne_zero, mul_zero, sub_zero, gradient_mixedTermToyPot]
  simp only [tIplaPairTheta_tIplaPair, tIplaPairX_tIplaPair, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  constructor
  · nlinarith [sq_nonneg (θ i + x i), sq_nonneg (‖θ‖ * θ i), sq_nonneg (‖x‖ * θ i)]
  · nlinarith [sq_nonneg (θ i + x i), sq_nonneg (‖x‖ * x i), sq_nonneg (‖θ‖ * x i)]

end MixedTermToy

/-! ### Part 3: Joint intended-domain witnesses -/

section IntendedDomainWitnesses

/-- Concrete deterministic unit initial state `(1, ..., 1)` in
`EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))`. -/
def tIplaUnitInit (dθ dx N : ℕ) : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx)) :=
  tIplaState (WithLp.toLp 2 fun _ : Fin dθ ↦ (1 : ℝ))
    (fun _ : Fin N ↦ WithLp.toLp 2 fun _ : Fin dx ↦ (1 : ℝ))

/-- Definitional formula for `tIplaUnitInit`. -/
theorem tIplaUnitInit_def (dθ dx N : ℕ) :
    tIplaUnitInit dθ dx N =
      tIplaState (WithLp.toLp 2 fun _ : Fin dθ ↦ (1 : ℝ))
        (fun _ : Fin N ↦ WithLp.toLp 2 fun _ : Fin dx ↦ (1 : ℝ)) := rfl

private lemma tIplaUnitInit_ne_zero {dθ dx N : ℕ} (hdθ : 0 < dθ) :
    tIplaUnitInit dθ dx N ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun z : EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx)) ↦
    z (Sum.inl ⟨0, hdθ⟩)) h0
  simp [tIplaUnitInit_def] at hc

private lemma hasFiniteInitialMoment_dirac_tIplaUnitInit (dθ dx N : ℕ) (ℓ : ℝ) :
    HasFiniteInitialMoment ℓ (Measure.dirac (tIplaUnitInit dθ dx N)) id :=
  ⟨aestronglyMeasurable_id, integrable_dirac (by simp)⟩

/-- Joint intended-domain witness for `higherOrderToyPot m`: for every `1 ≤ m`, `0 < dθ`,
`0 < dx`, `0 < N`, the potential together with `tIplaUnitInit dθ dx N` simultaneously satisfies
polynomial Lipschitz gradient, strong convexity, coordinate-wise dissipativity (`μ = 4` and
`μ = 2`), finite initial `(4 * (ℓ + 1))`-th moment, and `jointMinimizer = 0`,
`marginalMaximizer = 0`. -/
theorem higherOrderToyPot_intendedDomain_witness {m dθ dx N : ℕ}
    (hm : 1 ≤ m) (hdθ : 0 < dθ) (hdx : 0 < dx) (hN : 0 < N) :
    tIplaUnitInit dθ dx N ≠ 0 ∧
      tIplaStateParticle (tIplaUnitInit dθ dx N) ⟨0, hN⟩ ≠ 0 ∧
      HasPolyLipGrad (3 * (m : ℝ) * (2 : ℝ) ^ (4 * m)) (4 * (m : ℝ) - 2)
        (higherOrderToyPot (dθ := dθ) (dx := dx) m) ∧
      HasStrongConvexGrad 2 (higherOrderToyPot (dθ := dθ) (dx := dx) m) ∧
      HasCoordDissipativity 4 (higherOrderToyPot (dθ := dθ) (dx := dx) m) ∧
      HasCoordDissipativity 2 (higherOrderToyPot (dθ := dθ) (dx := dx) m) ∧
      HasFiniteInitialMoment (4 * (m : ℝ) - 2) (Measure.dirac (tIplaUnitInit dθ dx N)) id ∧
      jointMinimizer (higherOrderToyPot (dθ := dθ) (dx := dx) m) = 0 ∧
      marginalMaximizer (higherOrderToyPot (dθ := dθ) (dx := dx) m) = 0 := by
  refine ⟨tIplaUnitInit_ne_zero hdθ, ?_,
    hasPolyLipGrad_higherOrderToyPot hm, hasStrongConvexGrad_higherOrderToyPot m,
    hasCoordDissipativity_four_higherOrderToyPot m,
    hasCoordDissipativity_two_higherOrderToyPot m,
    hasFiniteInitialMoment_dirac_tIplaUnitInit dθ dx N _,
    jointMinimizer_higherOrderToyPot hm, marginalMaximizer_higherOrderToyPot hm⟩
  intro h0
  have hc := congrArg (fun x : EuclideanSpace ℝ (Fin dx) ↦ x ⟨0, hdx⟩) h0
  simp [tIplaUnitInit_def] at hc

/-- Joint intended-domain witness for `mixedTermToyPot`: for every `0 < d` and `0 < N`,
`mixedTermToyPot` together with `tIplaUnitInit d d N` simultaneously satisfies polynomial Lipschitz
gradient (`L = 52`, `ℓ = 3`), strong convexity (`μ = 1`), coupled coordinate-wise dissipativity
(`μ = 3`, `ρ = 1 / 2`), failure of uncoupled coordinate-wise dissipativity for all `μ : ℝ`, and
finite initial `(4 * (3 + 1))`-th moment. -/
theorem mixedTermToyPot_intendedDomain_witness {d N : ℕ} (hd : 0 < d) (hN : 0 < N) :
    tIplaUnitInit d d N ≠ 0 ∧
      tIplaStateParticle (tIplaUnitInit d d N) ⟨0, hN⟩ ≠ 0 ∧
      HasPolyLipGrad 52 3 (mixedTermToyPot (d := d)) ∧
      HasStrongConvexGrad 1 (mixedTermToyPot (d := d)) ∧
      HasCoupledCoordDissipativity 3 (1 / 2) (mixedTermToyPot (d := d)) ∧
      (∀ μ : ℝ, ¬ HasCoordDissipativity μ (mixedTermToyPot (d := d))) ∧
      HasFiniteInitialMoment 3 (Measure.dirac (tIplaUnitInit d d N)) id := by
  refine ⟨tIplaUnitInit_ne_zero hd, ?_, hasPolyLipGrad_mixedTermToyPot,
    hasStrongConvexGrad_mixedTermToyPot, hasCoupledCoordDissipativity_mixedTermToyPot,
    not_hasCoordDissipativity_mixedTermToyPot hd,
    hasFiniteInitialMoment_dirac_tIplaUnitInit d d N 3⟩
  intro h0
  have hc := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) h0
  simp [tIplaUnitInit_def] at hc

/-- Combined intended-domain witness packaging all assumption suites for `higherOrderToyPot m` and
`mixedTermToyPot` for every `1 ≤ m`, `0 < dθ`, `0 < dx`, `0 < d`, `0 < N`. -/
theorem tIpla_examples_intendedDomain_witness {m dθ dx d N : ℕ}
    (hm : 1 ≤ m) (hdθ : 0 < dθ) (hdx : 0 < dx) (hd : 0 < d) (hN : 0 < N) :
    (tIplaUnitInit dθ dx N ≠ 0 ∧
      HasPolyLipGrad (3 * (m : ℝ) * (2 : ℝ) ^ (4 * m)) (4 * (m : ℝ) - 2)
        (higherOrderToyPot (dθ := dθ) (dx := dx) m) ∧
      HasStrongConvexGrad 2 (higherOrderToyPot (dθ := dθ) (dx := dx) m) ∧
      HasCoordDissipativity 4 (higherOrderToyPot (dθ := dθ) (dx := dx) m) ∧
      HasFiniteInitialMoment (4 * (m : ℝ) - 2) (Measure.dirac (tIplaUnitInit dθ dx N)) id) ∧
    (tIplaUnitInit d d N ≠ 0 ∧
      HasPolyLipGrad 52 3 (mixedTermToyPot (d := d)) ∧
      HasStrongConvexGrad 1 (mixedTermToyPot (d := d)) ∧
      HasCoupledCoordDissipativity 3 (1 / 2) (mixedTermToyPot (d := d)) ∧
      HasFiniteInitialMoment 3 (Measure.dirac (tIplaUnitInit d d N)) id) := by
  obtain ⟨h1, _, h2, h3, h4, _, h5, _, _⟩ := higherOrderToyPot_intendedDomain_witness hm hdθ hdx hN
  obtain ⟨m1, _, m2, m3, m4, _, m5⟩ := mixedTermToyPot_intendedDomain_witness hd hN
  exact ⟨⟨h1, h2, h3, h4, h5⟩, ⟨m1, m2, m3, m4, m5⟩⟩

end IntendedDomainWitnesses

end Papers.arxiv_2403_19587

end
end
