module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slavomír Hanzely, Farshed Abdukhakimov,
   Martin Takáč, "Newton Method Revisited: Global Convergence Rates up to $\mathcal
   {O}\left(k^{-3} \right)$ for Stepsize Schedules and Linesearch Procedures", arXiv:2405.18926
   (v1), https://arxiv.org/abs/2405.18926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18926.RootNewton

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse


/-!
# Strong Convexity, Smoothness, and Local Self-Concordance

Sufficient conditions for bounded consecutive Hessian change (`μ`-strong convexity with
`L`-smoothness, and local self-concordance near a solution via Affine-Invariant Cubic Newton) on
`EuclideanSpace ℝ (Fin d)` (`UN.tex`, `arXiv:2405.18926v1`).

## Main declarations

- `Papers.arxiv_2405_18926.HasPosDefHessian.localDualNorm_sq_le_inv_mul_norm_sq`,
  `Papers.arxiv_2405_18926.HasPosDefHessian.hasBoundedHessianChange_of_eigenvalue_bounds`,
  `Papers.arxiv_2405_18926.HasPosDefHessian.hasBoundedLevelSet_of_eigenvalue_bounds`,
  `Papers.arxiv_2405_18926.HasPosDefHessian.hasBoundedHessianChange_of_localNorm_sq_le`,
  `Papers.arxiv_2405_18926.IsLocalSelfConcordant`,
  `Papers.arxiv_2405_18926.IsLocalHessianHolder.isLocalSelfConcordant`,
  `Papers.arxiv_2405_18926.IsLocalSelfConcordant.hasBoundedHessianChange_of_localNorm_le`,
  `Papers.arxiv_2405_18926.IsLocalSelfConcordant.localDualNorm_sq_aicn_le`,
  `Papers.arxiv_2405_18926.IsLocalSelfConcordant.localDualNorm_sq_rnStep_three_le`.

## Source correspondence

- `UN.tex` (`arXiv:2405.18926v1`):
  - Section 4 (`\label{def:cbound}`, lines 477–506).
-/

public section

open Optimization Set
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2405_18926

/-! ### Strong convexity and smoothness sufficient conditions (`UN.tex`, lines 492–495) -/

section StrongConvexSmooth

variable {d : ℕ}

/-- Under `HasPosDefHessian f`, a uniform lower bound `μ * ‖h‖ ^ 2 ≤ ⟪gradHessian f x h, h⟫_ℝ`
(`0 < μ`) implies `localDualNorm f x g ^ 2 ≤ (1 / μ) * ‖g‖ ^ 2`. -/
theorem HasPosDefHessian.localDualNorm_sq_le_inv_mul_norm_sq
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    {x : EuclideanSpace ℝ (Fin d)} {μ : ℝ} (hμ : 0 < μ)
    (hlow : ∀ h, μ * ‖h‖ ^ 2 ≤ ⟪gradHessian f x h, h⟫_ℝ)
    (g : EuclideanSpace ℝ (Fin d)) :
    localDualNorm f x g ^ 2 ≤ (1 / μ) * ‖g‖ ^ 2 := by
  let v := invCLM (gradHessian f x) g
  have hHv : gradHessian f x v = g := (hf.isPosDefCLM x).apply_invCLM g
  have hsq : localDualNorm f x g ^ 2 = ⟪g, v⟫_ℝ := hf.localDualNorm_sq x g
  have hgv : μ * ‖v‖ ^ 2 ≤ ⟪g, v⟫_ℝ := by simpa [hHv] using hlow v
  have hcs : ⟪g, v⟫_ℝ ≤ ‖g‖ * ‖v‖ := real_inner_le_norm g v
  by_cases hv : v = 0
  · rw [hsq, hv, inner_zero_right]; positivity
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hv_le : ‖v‖ ≤ ‖g‖ / μ := (le_div_iff₀' hμ).mpr (by nlinarith)
    calc localDualNorm f x g ^ 2 = ⟪g, v⟫_ℝ := hsq
      _ ≤ ‖g‖ * (‖g‖ / μ) := hcs.trans (mul_le_mul_of_nonneg_left hv_le (norm_nonneg g))
      _ = (1 / μ) * ‖g‖ ^ 2 := by ring

/-- Under `HasPosDefHessian f`, a uniform upper bound `⟪gradHessian f x h, h⟫_ℝ ≤ L * ‖h‖ ^ 2`
(`0 < L`) implies `(1 / L) * ‖g‖ ^ 2 ≤ localDualNorm f x g ^ 2`. -/
theorem HasPosDefHessian.inv_mul_norm_sq_le_localDualNorm_sq
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    {x : EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL : 0 < L)
    (hup : ∀ h, ⟪gradHessian f x h, h⟫_ℝ ≤ L * ‖h‖ ^ 2)
    (g : EuclideanSpace ℝ (Fin d)) :
    (1 / L) * ‖g‖ ^ 2 ≤ localDualNorm f x g ^ 2 := by
  by_cases hg : g = 0
  · simp [hg]
  · have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
    have hcs : ‖g‖ ^ 2 ≤ localDualNorm f x g * localNorm f x g := by
      rw [← real_inner_self_eq_norm_sq]; exact hf.inner_le_localDualNorm_mul_localNorm x g g
    have hsq_cs : (‖g‖ ^ 2) ^ 2 ≤ localDualNorm f x g ^ 2 * localNorm f x g ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (sq_nonneg ‖g‖) hcs 2
    have hln : localNorm f x g ^ 2 ≤ L * ‖g‖ ^ 2 := by rw [hf.localNorm_sq]; exact hup g
    have hchain : (‖g‖ ^ 2) ^ 2 ≤ localDualNorm f x g ^ 2 * (L * ‖g‖ ^ 2) :=
      hsq_cs.trans (mul_le_mul_of_nonneg_left hln (sq_nonneg _))
    rw [one_div, inv_mul_le_iff₀ hL]; nlinarith

/-- For an `L`-smooth `μ`-strongly convex objective (`0 < μ`, `0 < L`), every iterate sequence
`x : ℕ → EuclideanSpace ℝ (Fin d)` satisfies `HasBoundedHessianChange f x (μ / L)`
(`UN.tex`, line 494). -/
theorem HasPosDefHessian.hasBoundedHessianChange_of_eigenvalue_bounds
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (heig : ∀ x h, μ * ‖h‖ ^ 2 ≤ ⟪gradHessian f x h, h⟫_ℝ ∧
      ⟪gradHessian f x h, h⟫_ℝ ≤ L * ‖h‖ ^ 2)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    HasBoundedHessianChange f x (μ / L) := by
  refine hasBoundedHessianChange_iff.mpr ⟨div_pos hμ hL, fun k ↦ ?_⟩
  let g := gradient f (x (k + 1))
  have h1 := hf.localDualNorm_sq_le_inv_mul_norm_sq hμ (fun h ↦ (heig (x (k + 1)) h).1) g
  have h2 := hf.inv_mul_norm_sq_le_localDualNorm_sq hL (fun h ↦ (heig (x k) h).2) g
  calc (μ / L) * localDualNorm f (x (k + 1)) g ^ 2
      ≤ (μ / L) * ((1 / μ) * ‖g‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (div_nonneg hμ.le hL.le)
    _ = (1 / L) * ‖g‖ ^ 2 := by field_simp [hμ.ne', hL.ne']
    _ ≤ localDualNorm f (x k) g ^ 2 := h2

/-- Under `HasPosDefHessian f`, uniform Hessian eigenvalue bounds `μ * ‖h‖ ^ 2 ≤ ⟪H_x h, h⟫_ℝ ≤
L * ‖h‖ ^ 2` (`0 < μ`, `0 < L`) and a global minimizer `x_star` imply `HasBoundedLevelSet` with
explicit finite diameter `2 * √(2 * (L / μ) * (f x₀ - f x_star))`. -/
theorem HasPosDefHessian.hasBoundedLevelSet_of_eigenvalue_bounds
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (heig : ∀ x h, μ * ‖h‖ ^ 2 ≤ ⟪gradHessian f x h, h⟫_ℝ ∧
      ⟪gradHessian f x h, h⟫_ℝ ≤ L * ‖h‖ ^ 2)
    {x_star : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn f Set.univ x_star)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    HasBoundedLevelSet f x₀ (2 * Real.sqrt (2 * (L / μ) * (f x₀ - f x_star))) := by
  have hfderiv_star : fderiv ℝ f x_star = 0 :=
    (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero
  have hquad_lb : ∀ y : EuclideanSpace ℝ (Fin d),
      (μ / 2) * ‖y - x_star‖ ^ 2 ≤ f y - f x_star := fun y ↦ by
    let w := y - x_star
    let φ : ℝ → ℝ := fun t ↦ f (x_star + t • w) - f x_star - (μ / 2) * t ^ 2 * ‖w‖ ^ 2
    let φ' : ℝ → ℝ := fun t ↦ ⟪gradient f (x_star + t • w), w⟫_ℝ - μ * t * ‖w‖ ^ 2
    have hdiff_grad : Differentiable ℝ (gradient f) := fun z ↦
      differentiableAt_gradient_iff_differentiableAt_fderiv.mpr
        ((hf.contDiff.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z)
    have hline : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ x_star + τ • w) w t := fun t ↦ by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const w).const_add x_star
    have hd1 : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
      have h1 : HasDerivAt (fun τ : ℝ ↦ f (x_star + τ • w))
          ⟪gradient f (x_star + t • w), w⟫_ℝ t := by
        simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
          (hf.differentiable (x_star + t • w)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t
            (hline t)
      exact (h1.sub_const (f x_star)).sub
        ((((hasDerivAt_pow 2 t).const_mul (μ / 2)).mul_const (‖w‖ ^ 2)).congr_deriv (by ring))
    have hd2 : ∀ t : ℝ, HasDerivAt φ'
        (⟪gradHessian f (x_star + t • w) w, w⟫_ℝ - μ * ‖w‖ ^ 2) t := fun t ↦ by
      have hg : HasDerivAt (fun τ : ℝ ↦ gradient f (x_star + τ • w))
          (gradHessian f (x_star + t • w) w) t := by
        simpa only [Function.comp_def] using
          (hasFDerivAt_gradHessian (hdiff_grad (x_star + t • w))).comp_hasDerivAt t (hline t)
      exact (by simpa using hg.inner ℝ (hasDerivAt_const t w) :
        HasDerivAt (fun τ ↦ ⟪gradient f (x_star + τ • w), w⟫_ℝ)
          ⟪gradHessian f (x_star + t • w) w, w⟫_ℝ t).sub
        ((((hasDerivAt_id t).const_mul μ).mul_const (‖w‖ ^ 2)).congr_deriv (by ring))
    have hφ'_mono : Monotone φ' := monotone_of_deriv_nonneg
      (fun t ↦ (hd2 t).differentiableAt) fun t ↦ by
        rw [(hd2 t).deriv]; linarith [(heig (x_star + t • w) w).1]
    have hφ_mono : MonotoneOn φ (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (Differentiable.continuous fun t ↦ (hd1 t).differentiableAt).continuousOn
        (fun t _ ↦ (hd1 t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
          rw [interior_Ici] at ht
          rw [(hd1 t).deriv, ← show φ' 0 = 0 by simp [φ', hfderiv_star]]
          exact hφ'_mono ht.le
    have h01 := hφ_mono (le_rfl : (0 : ℝ) ∈ Ici 0) zero_le_one zero_le_one
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφ1 : φ 1 = f y - f x_star - (μ / 2) * ‖y - x_star‖ ^ 2 := by simp [φ, w]
    linarith
  let R := Real.sqrt (2 * (f x₀ - f x_star) / μ)
  have hf0 : 0 ≤ f x₀ - f x_star := sub_nonneg.mpr (hmin (mem_univ x₀))
  refine hasBoundedLevelSet_iff.mpr ⟨by positivity, fun x hx y hy ↦ ?_⟩
  rw [mem_initialLevelSet_iff] at hx hy
  have hnorm_le : ∀ z, f z ≤ f x₀ → ‖z - x_star‖ ≤ R := fun z hz ↦ by
    have h1 : ‖z - x_star‖ ^ 2 ≤ R ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; exact (le_div_iff₀ hμ).mpr (by linarith [hquad_lb z])
    nlinarith [norm_nonneg (z - x_star), Real.sqrt_nonneg (2 * (f x₀ - f x_star) / μ)]
  have hxy_norm : ‖x - y‖ ≤ 2 * R := by
    have htri : ‖x - y‖ ≤ ‖x - x_star‖ + ‖y - x_star‖ := by
      simpa [sub_eq_add_neg, add_assoc] using norm_sub_le (x - x_star) (y - x_star)
    linarith [hnorm_le x hx, hnorm_le y hy]
  have hln_le : localNorm f x (x - y) ≤ Real.sqrt L * ‖x - y‖ := by
    have hsq : localNorm f x (x - y) ^ 2 ≤ (Real.sqrt L * ‖x - y‖) ^ 2 := by
      rw [hf.localNorm_sq, mul_pow, Real.sq_sqrt hL.le]; exact (heig x (x - y)).2
    nlinarith [localNorm_nonneg f x (x - y), mul_nonneg (Real.sqrt_nonneg L) (norm_nonneg (x - y))]
  calc localNorm f x (x - y)
      ≤ Real.sqrt L * (2 * R) :=
        hln_le.trans (mul_le_mul_of_nonneg_left hxy_norm (Real.sqrt_nonneg L))
    _ = 2 * Real.sqrt (2 * (L / μ) * (f x₀ - f x_star)) := by
        dsimp [R]; rw [mul_left_comm, ← Real.sqrt_mul hL.le]; congr 2; ring

/-- Under `HasPosDefHessian f`, a primal local-norm lower bound `c * ‖v‖_x ^ 2 ≤ ‖v‖_y ^ 2`
(`0 < c`) implies the dual local-norm bound `c * ‖g‖_y^{*2} ≤ ‖g‖_x^{*2}`
(`∇^2 f(y)⁻¹ ≼ c⁻¹ ∇^2 f(x)⁻¹`). -/
theorem HasPosDefHessian.mul_localDualNorm_sq_le_of_localNorm_sq_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    {x y : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : 0 < c)
    (hH : ∀ v, c * localNorm f x v ^ 2 ≤ localNorm f y v ^ 2)
    (g : EuclideanSpace ℝ (Fin d)) :
    c * localDualNorm f y g ^ 2 ≤ localDualNorm f x g ^ 2 := by
  by_cases hg : g = 0; · simp [hg]
  let v := invCLM (gradHessian f y) g
  have hvy : localNorm f y v = localDualNorm f y g := by
    rw [localNorm_def, localDualNorm_def]; exact (hf.isPosDefCLM y).opNormCLM_invCLM g
  have hpos : 0 < localDualNorm f y g ^ 2 := sq_pos_of_pos ((hf.localDualNorm_pos_iff y).mpr hg)
  have hcs : localDualNorm f y g ^ 2 ≤ localDualNorm f x g * localNorm f x v := by
    rw [hf.localDualNorm_sq y g]; exact hf.inner_le_localDualNorm_mul_localNorm x g v
  have hsq : (localDualNorm f y g ^ 2) ^ 2 ≤ localDualNorm f x g ^ 2 * localNorm f x v ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (sq_nonneg _) hcs 2
  have hchain : c * (localDualNorm f y g ^ 2) ^ 2 ≤
      localDualNorm f x g ^ 2 * localDualNorm f y g ^ 2 :=
    (mul_le_mul_of_nonneg_left hsq hc.le).trans <| by
      rw [← hvy]
      simpa [mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left (hH v) (sq_nonneg _)
  nlinarith

/-- Under `HasPosDefHessian f`, consecutive Hessian stability
`c_hat * ‖v‖_{x k} ^ 2 ≤ ‖v‖_{x (k + 1)} ^ 2` (`0 < c_hat`) implies
`HasBoundedHessianChange f x c_hat` (`UN.tex`, line 496). -/
theorem HasPosDefHessian.hasBoundedHessianChange_of_localNorm_sq_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {c_hat : ℝ} (hc : 0 < c_hat)
    (hstab : ∀ k v, c_hat * localNorm f (x k) v ^ 2 ≤ localNorm f (x (k + 1)) v ^ 2) :
    HasBoundedHessianChange f x c_hat :=
  hasBoundedHessianChange_iff.mpr ⟨hc, fun k ↦
    hf.mul_localDualNorm_sq_le_of_localNorm_sq_le hc (hstab k) (gradient f (x (k + 1)))⟩

end StrongConvexSmooth

/-! ### Local self-concordance and AICN inverse-Hessian stability -/

section SelfConcordant

variable {d : ℕ}

/-- Standard `L_sc`-self-concordance on `EuclideanSpace ℝ (Fin d)` (in the normalization of
Hanzely et al., 2022 and `UN.tex`, lines 132, 348, 501, 1117, without the factor `2`): `f` is
`C^3` with everywhere symmetric positive-definite Hessian, `0 ≤ L_sc`, and
`|⟪∇^3 f(x)[u, u], u⟫_ℝ| ≤ L_sc * ‖u‖_x ^ 3` for all `x, u`. -/
def IsLocalSelfConcordant (f : EuclideanSpace ℝ (Fin d) → ℝ) (L_sc : ℝ) : Prop :=
  HasPosDefHessian f ∧ ContDiff ℝ 3 f ∧ 0 ≤ L_sc ∧
    ∀ x u : EuclideanSpace ℝ (Fin d),
      |⟪thirdDerivVec f x u u, u⟫_ℝ| ≤ L_sc * localNorm f x u ^ 3

lemma isLocalSelfConcordant_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (L_sc : ℝ) :
    IsLocalSelfConcordant f L_sc =
      (HasPosDefHessian f ∧ ContDiff ℝ 3 f ∧ 0 ≤ L_sc ∧
        ∀ x u : EuclideanSpace ℝ (Fin d),
          |⟪thirdDerivVec f x u u, u⟫_ℝ| ≤ L_sc * localNorm f x u ^ 3) := by
  unfold IsLocalSelfConcordant; rfl

@[grind =]
lemma isLocalSelfConcordant_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {L_sc : ℝ} :
    IsLocalSelfConcordant f L_sc ↔
      HasPosDefHessian f ∧ ContDiff ℝ 3 f ∧ 0 ≤ L_sc ∧
        ∀ x u : EuclideanSpace ℝ (Fin d),
          |⟪thirdDerivVec f x u u, u⟫_ℝ| ≤ L_sc * localNorm f x u ^ 3 := by
  rw [isLocalSelfConcordant_def]

/-- `HasPosDefHessian` projection from `IsLocalSelfConcordant`. -/
theorem IsLocalSelfConcordant.hasPosDefHessian {f : EuclideanSpace ℝ (Fin d) → ℝ} {L_sc : ℝ}
    (hf : IsLocalSelfConcordant f L_sc) : HasPosDefHessian f := hf.1

/-- `C^3` smoothness projection from `IsLocalSelfConcordant`. -/
theorem IsLocalSelfConcordant.contDiff {f : EuclideanSpace ℝ (Fin d) → ℝ} {L_sc : ℝ}
    (hf : IsLocalSelfConcordant f L_sc) : ContDiff ℝ 3 f := hf.2.1

/-- Nonnegativity `0 ≤ L_sc` from `IsLocalSelfConcordant`. -/
theorem IsLocalSelfConcordant.nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ} {L_sc : ℝ}
    (hf : IsLocalSelfConcordant f L_sc) : 0 ≤ L_sc := hf.2.2.1

/-- Diagonal cubic third-derivative bound from `IsLocalSelfConcordant`. -/
theorem IsLocalSelfConcordant.abs_inner_thirdDerivVec_self_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L_sc : ℝ} (hf : IsLocalSelfConcordant f L_sc) (x u : EuclideanSpace ℝ (Fin d)) :
    |⟪thirdDerivVec f x u u, u⟫_ℝ| ≤ L_sc * localNorm f x u ^ 3 :=
  hf.2.2.2 x u

/-- Every `C^3` function satisfying `IsLocalHessianHolder f 1 L_sc` is `L_sc`-self-concordant
(`UN.tex`, lines 348, 1117). -/
theorem IsLocalHessianHolder.isLocalSelfConcordant {f : EuclideanSpace ℝ (Fin d) → ℝ} {L_sc : ℝ}
    (hf : IsLocalHessianHolder f 1 L_sc) (hcd : ContDiff ℝ 3 f) :
    IsLocalSelfConcordant f L_sc := by
  refine isLocalSelfConcordant_iff.mpr ⟨hf.hasPosDefHessian, hcd, hf.nonneg, fun x u ↦ ?_⟩
  calc |⟪thirdDerivVec f x u u, u⟫_ℝ|
      ≤ localDualNorm f x (thirdDerivVec f x u u) * localNorm f x u :=
        hf.hasPosDefHessian.abs_inner_le_localDualNorm_mul_localNorm x _ u
    _ ≤ (L_sc * localNorm f x u * localNorm f x u) * localNorm f x u :=
        mul_le_mul_of_nonneg_right (hf.localDualNorm_thirdDerivVec_le hcd x u u)
          (localNorm_nonneg f x u)
    _ = L_sc * localNorm f x u ^ 3 := by ring

private lemma szego_cubic_interp (α A B C D_val : ℝ) :
    let w := fun θ ↦ (1 / 9 : ℝ) * (1 + 2 * Real.cos (α - θ)) ^ 2
    let P := fun θ ↦
      Real.cos θ ^ 3 * A + 3 * Real.cos θ ^ 2 * Real.sin θ * B +
        3 * Real.cos θ * Real.sin θ ^ 2 * C + Real.sin θ ^ 3 * D_val
    let θ₀ := α / 3; let θ₁ := α / 3 + 2 * Real.pi / 3; let θ₂ := α / 3 - 2 * Real.pi / 3
    w θ₀ + w θ₁ + w θ₂ = 1 ∧
      w θ₀ * P θ₀ + w θ₁ * P θ₁ + w θ₂ * P θ₂ = Real.cos α * A + Real.sin α * B := by
  dsimp only; let φ := α / 3; let c := Real.cos φ; let s := Real.sin φ
  have hr2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr4 : Real.sqrt 3 ^ 4 = 9 := by rw [show 4 = 2 + 2 by rfl, pow_add, hr2]; norm_num
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  have hs3 : s ^ 3 = (1 - c ^ 2) * s := by rw [pow_succ, hs2]
  have hs4 : s ^ 4 = (1 - c ^ 2) ^ 2 := by rw [show 4 = 2 + 2 by rfl, pow_add, hs2]; ring
  have hs5 : s ^ 5 = (1 - c ^ 2) ^ 2 * s := by rw [pow_succ, hs4]
  have hc23 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hs23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hc_α : Real.cos α = 4 * c ^ 3 - 3 * c := by
    rw [show α = 3 * φ by dsimp [φ]; ring, Real.cos_three_mul]
  have hs_α : Real.sin α = 3 * s - 4 * s ^ 3 := by
    rw [show α = 3 * φ by dsimp [φ]; ring, Real.sin_three_mul]
  have hc_d0 : Real.cos (α - φ) = 2 * c ^ 2 - 1 := by
    rw [show α - φ = 2 * φ by dsimp [φ]; ring, Real.cos_two_mul]
  have hc_d1 : Real.cos (α - (φ + 2 * Real.pi / 3)) =
      -(c ^ 2) + (1 / 2 : ℝ) + Real.sqrt 3 * s * c := by
    rw [show α - (φ + 2 * Real.pi / 3) = 2 * φ - 2 * Real.pi / 3 by dsimp [φ]; ring,
      Real.cos_sub, Real.cos_two_mul φ, Real.sin_two_mul φ, hc23, hs23]; ring
  have hc_d2 : Real.cos (α - (φ - 2 * Real.pi / 3)) =
      -(c ^ 2) + (1 / 2 : ℝ) - Real.sqrt 3 * s * c := by
    rw [show α - (φ - 2 * Real.pi / 3) = 2 * φ + 2 * Real.pi / 3 by dsimp [φ]; ring,
      Real.cos_add, Real.cos_two_mul φ, Real.sin_two_mul φ, hc23, hs23]; ring
  have hc_1 : Real.cos (φ + 2 * Real.pi / 3) = -(1 / 2 : ℝ) * c - (Real.sqrt 3 / 2) * s := by
    rw [Real.cos_add, hc23, hs23]; ring
  have hs_1 : Real.sin (φ + 2 * Real.pi / 3) = -(1 / 2 : ℝ) * s + (Real.sqrt 3 / 2) * c := by
    rw [Real.sin_add, hc23, hs23]; ring
  have hc_2 : Real.cos (φ - 2 * Real.pi / 3) = -(1 / 2 : ℝ) * c + (Real.sqrt 3 / 2) * s := by
    rw [Real.cos_sub, hc23, hs23]; ring
  have hs_2 : Real.sin (φ - 2 * Real.pi / 3) = -(1 / 2 : ℝ) * s - (Real.sqrt 3 / 2) * c := by
    rw [Real.sin_sub, hc23, hs23]; ring
  change (1 / 9 : ℝ) * (1 + 2 * Real.cos (α - φ)) ^ 2 +
      (1 / 9 : ℝ) * (1 + 2 * Real.cos (α - (φ + 2 * Real.pi / 3))) ^ 2 +
      (1 / 9 : ℝ) * (1 + 2 * Real.cos (α - (φ - 2 * Real.pi / 3))) ^ 2 = 1 ∧
    (1 / 9 : ℝ) * (1 + 2 * Real.cos (α - φ)) ^ 2 *
        (c ^ 3 * A + 3 * c ^ 2 * s * B + 3 * c * s ^ 2 * C + s ^ 3 * D_val) +
      (1 / 9 : ℝ) * (1 + 2 * Real.cos (α - (φ + 2 * Real.pi / 3))) ^ 2 *
        (Real.cos (φ + 2 * Real.pi / 3) ^ 3 * A +
          3 * Real.cos (φ + 2 * Real.pi / 3) ^ 2 * Real.sin (φ + 2 * Real.pi / 3) * B +
          3 * Real.cos (φ + 2 * Real.pi / 3) * Real.sin (φ + 2 * Real.pi / 3) ^ 2 * C +
          Real.sin (φ + 2 * Real.pi / 3) ^ 3 * D_val) +
      (1 / 9 : ℝ) * (1 + 2 * Real.cos (α - (φ - 2 * Real.pi / 3))) ^ 2 *
        (Real.cos (φ - 2 * Real.pi / 3) ^ 3 * A +
          3 * Real.cos (φ - 2 * Real.pi / 3) ^ 2 * Real.sin (φ - 2 * Real.pi / 3) * B +
          3 * Real.cos (φ - 2 * Real.pi / 3) * Real.sin (φ - 2 * Real.pi / 3) ^ 2 * C +
          Real.sin (φ - 2 * Real.pi / 3) ^ 3 * D_val) =
      Real.cos α * A + Real.sin α * B
  rw [hc_d0, hc_d1, hc_d2, hc_1, hs_1, hc_2, hs_2, hc_α, hs_α]
  constructor
  · ring_nf; rw [hr2, hs2]; ring
  · ring_nf; simp only [hr2, hr4, hs2, hs3, hs4, hs5]; ring

private lemma abs_inner_thirdDerivVec_le_of_unit
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L_sc : ℝ} (hf : IsLocalSelfConcordant f L_sc)
    {x u₁ v₁ : EuclideanSpace ℝ (Fin d)}
    (hu₁_norm : localNorm f x u₁ = 1) (hv₁_norm : localNorm f x v₁ = 1) :
    |⟪thirdDerivVec f x u₁ v₁, v₁⟫_ℝ| ≤ L_sc := by
  have hp := hf.hasPosDefHessian; have hc3 := hf.contDiff.contDiffAt (x := x)
  let c : ℝ := ⟪gradHessian f x u₁, v₁⟫_ℝ
  have hvv : ⟪gradHessian f x v₁, v₁⟫_ℝ = 1 := by rw [← hp.localNorm_sq, hv₁_norm, one_pow]
  have huu : ⟪gradHessian f x u₁, u₁⟫_ℝ = 1 := by rw [← hp.localNorm_sq, hu₁_norm, one_pow]
  have hvu : ⟪gradHessian f x v₁, u₁⟫_ℝ = c := by
    rw [(hp.isPosDefCLM x).isSymmetric.apply_clm v₁ u₁, real_inner_comm]
  have hc_abs : |c| ≤ 1 := by
    calc |⟪gradHessian f x u₁, v₁⟫_ℝ|
        ≤ localDualNorm f x (gradHessian f x u₁) * localNorm f x v₁ :=
          hp.abs_inner_le_localDualNorm_mul_localNorm x _ v₁
      _ = localNorm f x u₁ * localNorm f x v₁ := by
          rw [localDualNorm_def, (hp.isPosDefCLM x).dualOpNormCLM_apply, ← localNorm_def]
      _ = 1 := by rw [hu₁_norm, hv₁_norm, mul_one]
  have hc_bounds : -1 ≤ c ∧ c ≤ 1 := abs_le.mp hc_abs
  have hnorm_orth : localNorm f x (u₁ - c • v₁) ^ 2 = 1 - c ^ 2 := by
    rw [hp.localNorm_sq, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, conj_trivial,
      huu, hvu, hvv]
    change 1 - c * c - (c * c - c * (c * 1)) = 1 - c ^ 2; ring
  let s : ℝ := Real.sqrt (1 - c ^ 2)
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith [hc_bounds.1, hc_bounds.2])
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (1 - c ^ 2)) with hs0 | hs_pos
  · have hnorm0 : localNorm f x (u₁ - c • v₁) = 0 := by
      have h1 : 1 - c ^ 2 = 0 := by rw [← hs_sq, show s = 0 from hs0.symm]; ring
      nlinarith [localNorm_nonneg f x (u₁ - c • v₁), hnorm_orth]
    have hu₁_eq : u₁ = c • v₁ := sub_eq_zero.mp ((hp.localNorm_eq_zero_iff x).mp hnorm0)
    rw [hu₁_eq, thirdDerivVec_smul_left, inner_smul_left, conj_trivial, abs_mul]
    calc |c| * |⟪thirdDerivVec f x v₁ v₁, v₁⟫_ℝ|
        ≤ 1 * (L_sc * localNorm f x v₁ ^ 3) :=
          mul_le_mul hc_abs (hf.abs_inner_thirdDerivVec_self_le x v₁) (abs_nonneg _) zero_le_one
      _ = L_sc := by rw [hv₁_norm]; ring
  · obtain ⟨e, he_def, he_norm, hve_orth⟩ : ∃ e : EuclideanSpace ℝ (Fin d),
        e = s⁻¹ • (u₁ - c • v₁) ∧ localNorm f x e = 1 ∧ ⟪gradHessian f x v₁, e⟫_ℝ = 0 := by
      refine ⟨s⁻¹ • (u₁ - c • v₁), rfl, ?_, ?_⟩
      · have hsq : localNorm f x (s⁻¹ • (u₁ - c • v₁)) ^ 2 = 1 := by
          rw [localNorm_smul, mul_pow, sq_abs, hnorm_orth, ← hs_sq, inv_pow,
            inv_mul_cancel₀ (sq_pos_of_pos hs_pos).ne']
        nlinarith [localNorm_nonneg f x (s⁻¹ • (u₁ - c • v₁))]
      · rw [inner_smul_right, inner_sub_right, inner_smul_right, hvu, hvv]; ring
    let α := Real.arccos c
    have hu₁_decomp : u₁ = Real.cos α • v₁ + Real.sin α • e := by
      rw [he_def, Real.cos_arccos hc_bounds.1 hc_bounds.2, Real.sin_arccos c, smul_smul,
        mul_inv_cancel₀ hs_pos.ne', one_smul, add_sub_cancel]
    let z : ℝ → EuclideanSpace ℝ (Fin d) := fun θ ↦ Real.cos θ • v₁ + Real.sin θ • e
    have hz_norm : ∀ θ : ℝ, localNorm f x (z θ) = 1 := fun θ ↦ by
      have hsq : localNorm f x (z θ) ^ 2 = 1 := by
        have hee : ⟪gradHessian f x e, e⟫_ℝ = 1 := by rw [← hp.localNorm_sq, he_norm, one_pow]
        have hev : ⟪gradHessian f x e, v₁⟫_ℝ = 0 := by
          rw [(hp.isPosDefCLM x).isSymmetric.apply_clm e v₁, real_inner_comm, hve_orth]
        dsimp only [z]
        rw [hp.localNorm_sq, map_add, map_smul, map_smul, inner_add_left, inner_add_right,
          inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, conj_trivial,
          conj_trivial, hvv, hee, hve_orth, hev]
        linarith [Real.sin_sq_add_cos_sq θ]
      nlinarith [localNorm_nonneg f x (z θ)]
    let A := ⟪thirdDerivVec f x v₁ v₁, v₁⟫_ℝ; let B := ⟪thirdDerivVec f x e v₁, v₁⟫_ℝ
    let C := ⟪thirdDerivVec f x v₁ e, e⟫_ℝ; let D_val := ⟪thirdDerivVec f x e e, e⟫_ℝ
    have hz_cubic : ∀ θ : ℝ, ⟪thirdDerivVec f x (z θ) (z θ), z θ⟫_ℝ =
        Real.cos θ ^ 3 * A + 3 * Real.cos θ ^ 2 * Real.sin θ * B +
          3 * Real.cos θ * Real.sin θ ^ 2 * C + Real.sin θ ^ 3 * D_val := fun θ ↦ by
      dsimp only [z]
      simp only [thirdDerivVec_add_left, thirdDerivVec_add_right, thirdDerivVec_smul_left,
        thirdDerivVec_smul_right, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, conj_trivial]
      have h_vve : ⟪thirdDerivVec f x v₁ v₁, e⟫_ℝ = B := by
        rw [inner_thirdDerivVec_swap_right hc3 v₁ v₁ e, thirdDerivVec_comm hc3 v₁ e]
      have h_vev : ⟪thirdDerivVec f x v₁ e, v₁⟫_ℝ = B := thirdDerivVec_comm hc3 v₁ e ▸ rfl
      have h_eve : ⟪thirdDerivVec f x e v₁, e⟫_ℝ = C := by rw [thirdDerivVec_comm hc3 e v₁]
      have h_eev : ⟪thirdDerivVec f x e e, v₁⟫_ℝ = C := by
        rw [inner_thirdDerivVec_swap_right hc3 e e v₁, thirdDerivVec_comm hc3 e v₁]
      rw [h_vve, h_vev, h_eve, h_eev]; dsimp only [A, B, C, D_val]; ring
    have hz_bound : ∀ θ : ℝ, |⟪thirdDerivVec f x (z θ) (z θ), z θ⟫_ℝ| ≤ L_sc := fun θ ↦ by
      simpa [hz_norm θ] using hf.abs_inner_thirdDerivVec_self_le x (z θ)
    obtain ⟨hw_sum, h_interp⟩ := szego_cubic_interp α A B C D_val
    dsimp only at hw_sum h_interp
    let θ₀ := α / 3; let θ₁ := α / 3 + 2 * Real.pi / 3; let θ₂ := α / 3 - 2 * Real.pi / 3
    let w := fun θ ↦ (1 / 9 : ℝ) * (1 + 2 * Real.cos (α - θ)) ^ 2
    have htarget : ⟪thirdDerivVec f x u₁ v₁, v₁⟫_ℝ = Real.cos α * A + Real.sin α * B := by
      rw [hu₁_decomp, thirdDerivVec_add_left, thirdDerivVec_smul_left, thirdDerivVec_smul_left,
        inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
    have hsum_eq :
        w θ₀ * ⟪thirdDerivVec f x (z θ₀) (z θ₀), z θ₀⟫_ℝ +
          w θ₁ * ⟪thirdDerivVec f x (z θ₁) (z θ₁), z θ₁⟫_ℝ +
          w θ₂ * ⟪thirdDerivVec f x (z θ₂) (z θ₂), z θ₂⟫_ℝ =
        Real.cos α * A + Real.sin α * B := by
      rw [hz_cubic θ₀, hz_cubic θ₁, hz_cubic θ₂]; exact h_interp
    have habs_w : ∀ θ : ℝ, |w θ * ⟪thirdDerivVec f x (z θ) (z θ), z θ⟫_ℝ| ≤ w θ * L_sc :=
      fun θ ↦ by
        have hw : 0 ≤ w θ := by dsimp only [w]; positivity
        rw [abs_mul, abs_of_nonneg hw]; exact mul_le_mul_of_nonneg_left (hz_bound θ) hw
    rw [htarget, ← hsum_eq]
    calc |w θ₀ * ⟪thirdDerivVec f x (z θ₀) (z θ₀), z θ₀⟫_ℝ +
            w θ₁ * ⟪thirdDerivVec f x (z θ₁) (z θ₁), z θ₁⟫_ℝ +
            w θ₂ * ⟪thirdDerivVec f x (z θ₂) (z θ₂), z θ₂⟫_ℝ|
        ≤ |w θ₀ * ⟪thirdDerivVec f x (z θ₀) (z θ₀), z θ₀⟫_ℝ| +
            |w θ₁ * ⟪thirdDerivVec f x (z θ₁) (z θ₁), z θ₁⟫_ℝ| +
            |w θ₂ * ⟪thirdDerivVec f x (z θ₂) (z θ₂), z θ₂⟫_ℝ| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ w θ₀ * L_sc + w θ₁ * L_sc + w θ₂ * L_sc :=
          add_le_add (add_le_add (habs_w θ₀) (habs_w θ₁)) (habs_w θ₂)
      _ = L_sc := by dsimp only [w, θ₀, θ₁, θ₂]; rw [← add_mul, ← add_mul, hw_sum, one_mul]

/-- Symmetric trilinear polarization for `IsLocalSelfConcordant`: the diagonal bound
`|⟪∇^3 f(x)[u, u], u⟫_ℝ| ≤ L_sc * ‖u‖_x ^ 3` implies
`|⟪∇^3 f(x)[u, v], v⟫_ℝ| ≤ L_sc * ‖u‖_x * ‖v‖_x ^ 2` for all `x, u, v` (Nesterov–Nemirovskii
1994, Proposition 2.1.1 / Appendix 1). -/
theorem IsLocalSelfConcordant.abs_inner_thirdDerivVec_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L_sc : ℝ} (hf : IsLocalSelfConcordant f L_sc)
    (x u v : EuclideanSpace ℝ (Fin d)) :
    |⟪thirdDerivVec f x u v, v⟫_ℝ| ≤ L_sc * localNorm f x u * localNorm f x v ^ 2 := by
  have hp := hf.hasPosDefHessian
  by_cases hu0 : u = 0; · simp [hu0]
  by_cases hv0 : v = 0; · simp [hv0]
  have hu_pos : 0 < localNorm f x u := (hp.localNorm_pos_iff x).mpr hu0
  have hv_pos : 0 < localNorm f x v := (hp.localNorm_pos_iff x).mpr hv0
  let u₁ := (localNorm f x u)⁻¹ • u; let v₁ := (localNorm f x v)⁻¹ • v
  have hu₁_norm : localNorm f x u₁ = 1 := by
    dsimp only [u₁]
    rw [localNorm_smul, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']
  have hv₁_norm : localNorm f x v₁ = 1 := by
    dsimp only [v₁]
    rw [localNorm_smul, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
  have hunit := abs_inner_thirdDerivVec_le_of_unit hf hu₁_norm hv₁_norm
  have hu_eq : u = localNorm f x u • u₁ := by
    dsimp only [u₁]; rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
  have hv_eq : v = localNorm f x v • v₁ := by
    dsimp only [v₁]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
  conv_lhs =>
    rw [hu_eq, hv_eq, thirdDerivVec_smul_left, thirdDerivVec_smul_right, inner_smul_left,
      inner_smul_left, inner_smul_right, conj_trivial, conj_trivial]
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hu_pos, abs_of_pos hv_pos]
  nlinarith [mul_pos hu_pos (sq_pos_of_pos hv_pos)]

private lemma dikin_dir_localNorm_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L_sc : ℝ} (hf : IsLocalSelfConcordant f L_sc)
    {x u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    (hr : (L_sc / 2) * localNorm f x u < 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    localNorm f (x + t • u) u ≤
      localNorm f x u / (1 - t * ((L_sc / 2) * localNorm f x u)) := by
  have hp := hf.hasPosDefHessian; let r := localNorm f x u
  have hr_pos : 0 < r := (hp.localNorm_pos_iff x).mpr hu
  have hLr_nn : 0 ≤ (L_sc / 2) * r := mul_nonneg (div_nonneg hf.nonneg zero_le_two) hr_pos.le
  let q : ℝ → ℝ := fun s ↦ ⟪gradHessian f (x + s • u) u, u⟫_ℝ
  have hq_eq : ∀ s : ℝ, q s = localNorm f (x + s • u) u ^ 2 :=
    fun s ↦ (hp.localNorm_sq (x + s • u) u).symm
  have hln_pos : ∀ s : ℝ, 0 < localNorm f (x + s • u) u :=
    fun s ↦ (hp.localNorm_pos_iff (x + s • u)).mpr hu
  have hq_pos : ∀ s : ℝ, 0 < q s := fun s ↦ by rw [hq_eq s]; exact sq_pos_of_pos (hln_pos s)
  have hsqrt_q : ∀ s : ℝ, Real.sqrt (q s) = localNorm f (x + s • u) u := fun s ↦ by
    rw [hq_eq s, Real.sqrt_sq (hln_pos s).le]
  let χ : ℝ → ℝ := fun s ↦ (Real.sqrt (q s))⁻¹ + (L_sc / 2) * s
  have hd_χ : ∀ s : ℝ,
      HasDerivAt χ
        (-(⟪thirdDerivVec f (x + s • u) u u, u⟫_ℝ / (2 * Real.sqrt (q s))) /
            (Real.sqrt (q s)) ^ 2 + L_sc / 2) s := fun s ↦ by
    have hd_q : HasDerivAt q ⟪thirdDerivVec f (x + s • u) u u, u⟫_ℝ s := by
      simpa [q] using (hasDerivAt_gradHessian_line hf.contDiff x u u s).inner ℝ
        (hasDerivAt_const s u)
    exact ((hd_q.sqrt (hq_pos s).ne').inv (Real.sqrt_pos.mpr (hq_pos s)).ne').add
      (by simpa using (hasDerivAt_id s).const_mul (L_sc / 2))
  have hmono : Monotone χ := monotone_of_deriv_nonneg
    (fun s ↦ (hd_χ s).differentiableAt) fun s ↦ by
      rw [(hd_χ s).deriv, hsqrt_q s]; let ns := localNorm f (x + s • u) u
      have hns_pos : 0 < ns := hln_pos s
      have hb := (abs_le.mp (hf.abs_inner_thirdDerivVec_self_le (x + s • u) u)).2
      have hdiv : ⟪thirdDerivVec f (x + s • u) u u, u⟫_ℝ / (2 * ns) / ns ^ 2 ≤ L_sc / 2 := by
        rw [div_div, show 2 * ns * ns ^ 2 = 2 * ns ^ 3 by ring]
        exact (div_le_iff₀ (by positivity : 0 < 2 * ns ^ 3)).mpr (by dsimp [ns]; linarith)
      rw [neg_div]
      change 0 ≤ -(⟪thirdDerivVec f (x + s • u) u u, u⟫_ℝ / (2 * ns) / ns ^ 2) + L_sc / 2
      linarith
  have h0t := hmono ht.1; dsimp only [χ] at h0t
  rw [hsqrt_q 0, hsqrt_q t, zero_smul, add_zero, mul_zero, add_zero] at h0t
  have h1t_pos : 0 < 1 - t * ((L_sc / 2) * r) := by
    linarith [mul_le_mul_of_nonneg_right ht.2 hLr_nn]
  have hinv_ge : (1 - t * ((L_sc / 2) * r)) / r ≤ (localNorm f (x + t • u) u)⁻¹ := by
    rw [show (1 - t * ((L_sc / 2) * r)) / r = r⁻¹ - (L_sc / 2) * t by field_simp [hr_pos.ne']]
    dsimp only [r] at h0t ⊢; linarith
  have hmul := mul_le_mul_of_nonneg_right hinv_ge (hln_pos t).le
  rw [inv_mul_cancel₀ (hln_pos t).ne', div_mul_eq_mul_div, div_le_one hr_pos] at hmul
  exact (le_div_iff₀' h1t_pos).mpr hmul

/-- Nesterov Dikin-ellipsoid Hessian lower bound under `IsLocalSelfConcordant f L_sc`:
whenever `(L_sc / 2) * ‖y - x‖_x < 1`,
`(1 - (L_sc / 2) * ‖y - x‖_x) ^ 2 * ‖v‖_x ^ 2 ≤ ‖v‖_y ^ 2` for every `v`. -/
theorem IsLocalSelfConcordant.one_sub_sq_mul_localNorm_sq_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L_sc : ℝ} (hf : IsLocalSelfConcordant f L_sc)
    {x y : EuclideanSpace ℝ (Fin d)} (hr : (L_sc / 2) * localNorm f x (y - x) < 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    (1 - (L_sc / 2) * localNorm f x (y - x)) ^ 2 * localNorm f x v ^ 2 ≤
      localNorm f y v ^ 2 := by
  have hp := hf.hasPosDefHessian; let u := y - x; let r := localNorm f x u
  by_cases hv : v = 0; · simp [hv]
  by_cases hu : u = 0; · have hyx : y = x := sub_eq_zero.mp hu; simp [hyx]
  have hr_pos : 0 < r := (hp.localNorm_pos_iff x).mpr hu
  have hLr_nn : 0 ≤ (L_sc / 2) * r := mul_nonneg (div_nonneg hf.nonneg zero_le_two) hr_pos.le
  let q : ℝ → ℝ := fun s ↦ ⟪gradHessian f (x + s • u) v, v⟫_ℝ
  have hq_eq : ∀ s : ℝ, q s = localNorm f (x + s • u) v ^ 2 :=
    fun s ↦ (hp.localNorm_sq (x + s • u) v).symm
  have hq_pos : ∀ s : ℝ, 0 < q s := fun s ↦ by
    rw [hq_eq s]; exact sq_pos_of_pos ((hp.localNorm_pos_iff (x + s • u)).mpr hv)
  have h1t_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 - s * ((L_sc / 2) * r) := fun s hs ↦ by
    linarith [mul_le_mul_of_nonneg_right hs.2 hLr_nn]
  let ψ : ℝ → ℝ := fun s ↦ Real.log (q s) - 2 * Real.log (1 - s * ((L_sc / 2) * r))
  have hd_ψ : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt ψ
        (⟪thirdDerivVec f (x + s • u) u v, v⟫_ℝ / q s -
          2 * (-((L_sc / 2) * r) / (1 - s * ((L_sc / 2) * r)))) s := fun s hs ↦ by
    have hd_q : HasDerivAt q ⟪thirdDerivVec f (x + s • u) u v, v⟫_ℝ s := by
      simpa [q] using (hasDerivAt_gradHessian_line hf.contDiff x u v s).inner ℝ
        (hasDerivAt_const s v)
    have hd_lin : HasDerivAt (fun τ : ℝ ↦ 1 - τ * ((L_sc / 2) * r)) (-((L_sc / 2) * r)) s := by
      simpa using
        (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id s).mul_const ((L_sc / 2) * r))
    exact (hd_q.log (hq_pos s).ne').fun_sub ((hd_lin.log (h1t_pos s hs).ne').const_mul 2)
  have hmono : MonotoneOn ψ (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun s hs ↦ (hd_ψ s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd_ψ s (interior_subset hs)).hasDerivWithinAt) fun s hs ↦ ?_
    have hs' : s ∈ Icc (0 : ℝ) 1 := interior_subset hs
    have hpol := (abs_le.mp (hf.abs_inner_thirdDerivVec_le (x + s • u) u v)).1
    rw [← hq_eq s] at hpol
    have hdiv_ge : -(L_sc * localNorm f (x + s • u) u) ≤
        ⟪thirdDerivVec f (x + s • u) u v, v⟫_ℝ / q s := by
      have h := div_le_div_of_nonneg_right hpol (hq_pos s).le
      rwa [neg_div, mul_div_cancel_right₀ _ (hq_pos s).ne'] at h
    have hdir := mul_le_mul_of_nonneg_left (dikin_dir_localNorm_le hf hu hr hs') hf.nonneg
    have hrhs_eq : L_sc * (r / (1 - s * ((L_sc / 2) * r))) =
        -(2 * (-((L_sc / 2) * r) / (1 - s * ((L_sc / 2) * r)))) := by
      field_simp [(h1t_pos s hs').ne']
    dsimp only [r] at hdir hrhs_eq; linarith
  have h01 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  dsimp only [ψ] at h01
  rw [hq_eq 0, hq_eq 1, zero_smul, add_zero, one_smul, show x + u = y by simp [u],
    zero_mul, sub_zero, Real.log_one, mul_zero, sub_zero, one_mul] at h01
  have h1r_pos : 0 < 1 - (L_sc / 2) * r := sub_pos.mpr hr
  have hexp := Real.exp_le_exp.mpr h01
  rw [Real.exp_sub, Real.exp_log (by simpa [hq_eq 0] using hq_pos 0),
    Real.exp_log (by simpa [hq_eq 1, u] using hq_pos 1),
    show 2 * Real.log (1 - (L_sc / 2) * r) = Real.log ((1 - (L_sc / 2) * r) ^ 2) by
      rw [Real.log_pow, Nat.cast_ofNat],
    Real.exp_log (sq_pos_of_pos h1r_pos), le_div_iff₀ (sq_pos_of_pos h1r_pos), mul_comm] at hexp
  exact hexp

/-- Inverse-Hessian / dual-norm stability on the Dikin ball (`∇^2 f(y)⁻¹ ≼ (1 - c₄)⁻² ∇^2 f(x)⁻¹`):
if `c₄ < 1` and `(L_sc / 2) * ‖y - x‖_x ≤ c₄`, then
`‖g‖_y^{*2} ≤ (1 - c₄)⁻¹ ^ 2 * ‖g‖_x^{*2}` for all `g`. -/
theorem IsLocalSelfConcordant.localDualNorm_sq_le_of_localNorm_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L_sc : ℝ} (hf : IsLocalSelfConcordant f L_sc)
    {x y : EuclideanSpace ℝ (Fin d)} {c₄ : ℝ} (hc₄ : c₄ < 1)
    (hle : (L_sc / 2) * localNorm f x (y - x) ≤ c₄) (g : EuclideanSpace ℝ (Fin d)) :
    localDualNorm f y g ^ 2 ≤ (1 - c₄)⁻¹ ^ 2 * localDualNorm f x g ^ 2 := by
  have h1c : 0 < 1 - c₄ := sub_pos.mpr hc₄
  have hlow : ∀ v, (1 - c₄) ^ 2 * localNorm f x v ^ 2 ≤ localNorm f y v ^ 2 := fun v ↦
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1c.le (by linarith) 2) (sq_nonneg _)).trans
      (hf.one_sub_sq_mul_localNorm_sq_le (hle.trans_lt hc₄) v)
  rw [inv_pow]; exact (le_inv_mul_iff₀ (sq_pos_of_pos h1c)).mpr
    (hf.hasPosDefHessian.mul_localDualNorm_sq_le_of_localNorm_sq_le (sq_pos_of_pos h1c) hlow g)

/-- Under `IsLocalSelfConcordant f L_sc`, any iterate sequence whose consecutive steps stay
inside the `c₄`-Dikin ball (`c₄ < 1`) satisfies `HasBoundedHessianChange f x ((1 - c₄) ^ 2)`
(`UN.tex`, line 498). -/
theorem IsLocalSelfConcordant.hasBoundedHessianChange_of_localNorm_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L_sc : ℝ} (hf : IsLocalSelfConcordant f L_sc)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {c₄ : ℝ} (hc₄ : c₄ < 1)
    (hstep : ∀ k, (L_sc / 2) * localNorm f (x k) (x (k + 1) - x k) ≤ c₄) :
    HasBoundedHessianChange f x ((1 - c₄) ^ 2) := by
  have h1c : 0 < 1 - c₄ := sub_pos.mpr hc₄
  refine hasBoundedHessianChange_iff.mpr ⟨sq_pos_of_pos h1c, fun k ↦ ?_⟩
  have h := hf.localDualNorm_sq_le_of_localNorm_le hc₄ (hstep k) (gradient f (x (k + 1)))
  rw [inv_pow] at h; exact (le_inv_mul_iff₀ (sq_pos_of_pos h1c)).mp h

/-- Along an AICN step `x_next = x - aicnStepsize f L_sc x • newtonDir f x` with `0 ≤ L_sc`,
`(L_sc / 2) * ‖x_next - x‖_x = (√(1 + 2 * L_sc * ‖∇f(x)‖_x^*) - 1) / 2`. -/
theorem HasPosDefHessian.half_mul_localNorm_aicn_sub
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    {L_sc : ℝ} (hL : 0 ≤ L_sc) (x : EuclideanSpace ℝ (Fin d)) :
    (L_sc / 2) * localNorm f x ((x - aicnStepsize f L_sc x • newtonDir f x) - x) =
      (Real.sqrt (1 + 2 * L_sc * localDualNorm f x (gradient f x)) - 1) / 2 := by
  let G := localDualNorm f x (gradient f x); let s := Real.sqrt (1 + 2 * L_sc * G)
  have hG : 0 ≤ G := localDualNorm_nonneg f x (gradient f x)
  have hs_sq : s ^ 2 = 1 + 2 * L_sc * G := Real.sq_sqrt (by positivity)
  have h1s : 1 + s ≠ 0 := by linarith [Real.sqrt_nonneg (1 + 2 * L_sc * G)]
  rw [localNorm_dampedNewton_sub hf x (aicnStepsize_pos f hL x).le, aicnStepsize_def]
  change (L_sc / 2) * (2 / (1 + s) * G) = (s - 1) / 2; field_simp [h1s]; nlinarith [hs_sq]

private lemma half_mul_aicn_step_le_of_grad_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    {L_sc c₄ : ℝ} (hL : 0 < L_sc) (hc₄_pos : 0 < c₄) {x : EuclideanSpace ℝ (Fin d)}
    (hx : localDualNorm f x (gradient f x) ≤ ((2 * c₄ + 1) ^ 2 - 1) / (2 * L_sc)) :
    (L_sc / 2) * localNorm f x ((x - aicnStepsize f L_sc x • newtonDir f x) - x) ≤ c₄ := by
  rw [hf.half_mul_localNorm_aicn_sub hL.le x]
  have hmul : 1 + 2 * L_sc * localDualNorm f x (gradient f x) ≤ (2 * c₄ + 1) ^ 2 := by
    have h := (le_div_iff₀' (by positivity : 0 < 2 * L_sc)).mp hx; linarith
  have hsqrt : Real.sqrt (1 + 2 * L_sc * localDualNorm f x (gradient f x)) ≤ 2 * c₄ + 1 :=
    (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_sq (by linarith))
  linarith

/-- Proposition 2 (`\label{prop:lsconv}`, `UN.tex`, lines 499–506; Hanzely et al., 2022,
Lemma 4): for an `L_sc`-self-concordant objective (`0 < L_sc`) and `0 < c₄ < 1`, if
`‖∇f(x)‖_x^* ≤ ((2 * c₄ + 1) ^ 2 - 1) / (2 * L_sc)`, then the AICN iterate
`x_next = x - aicnStepsize f L_sc x • newtonDir f x` satisfies
`‖g‖_{x_next}^{*2} ≤ (1 - c₄)⁻¹ ^ 2 * ‖g‖_x^{*2}` (`∇^2 f(x_next)⁻¹ ≼ (1 - c₄)⁻² ∇^2 f(x)⁻¹`). -/
theorem IsLocalSelfConcordant.localDualNorm_sq_aicn_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L_sc : ℝ} (hf : IsLocalSelfConcordant f L_sc)
    (hL : 0 < L_sc) {c₄ : ℝ} (hc₄_pos : 0 < c₄) (hc₄_lt : c₄ < 1)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : localDualNorm f x (gradient f x) ≤ ((2 * c₄ + 1) ^ 2 - 1) / (2 * L_sc))
    (g : EuclideanSpace ℝ (Fin d)) :
    localDualNorm f (x - aicnStepsize f L_sc x • newtonDir f x) g ^ 2 ≤
      (1 - c₄)⁻¹ ^ 2 * localDualNorm f x g ^ 2 :=
  hf.localDualNorm_sq_le_of_localNorm_le hc₄_lt
    (half_mul_aicn_step_le_of_grad_le hf.hasPosDefHessian hL hc₄_pos hx) g

/-- For `0 ≤ L_sc`, the Root Newton stepsize at `q = 3` (`1 / (1 + 3 * √(L_sc * ‖∇f(x)‖_x^*))`)
never exceeds `aicnStepsize f L_sc x`. -/
theorem rnStepsize_three_le_aicnStepsize (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {L_sc : ℝ} (hL : 0 ≤ L_sc) (x : EuclideanSpace ℝ (Fin d)) :
    rnStepsize f 3 L_sc x ≤ aicnStepsize f L_sc x := by
  let G := localDualNorm f x (gradient f x); have hG : 0 ≤ G := localDualNorm_nonneg f x _
  have hθ : rnTheta f 3 L_sc x = 3 * Real.sqrt (L_sc * G) := by
    rw [rnTheta_def, show (1 : ℝ) / (3 - 1) = 1 / 2 by norm_num,
      show ((3 : ℝ) - 2) / (3 - 1) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity),
      show 9 * L_sc * G = 3 ^ 2 * (L_sc * G) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [rnStepsize_def, hθ, aicnStepsize_def]
  change 1 / (1 + 3 * Real.sqrt (L_sc * G)) ≤ 2 / (1 + Real.sqrt (1 + 2 * L_sc * G))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsqrt : Real.sqrt (1 + 2 * L_sc * G) ≤ 1 + 6 * Real.sqrt (L_sc * G) :=
    (Real.sqrt_le_sqrt <| by
      nlinarith [Real.sqrt_nonneg (L_sc * G), Real.sq_sqrt (by positivity : 0 ≤ L_sc * G)]
    ).trans_eq (Real.sqrt_sq (by positivity))
  linarith

/-- Root Newton counterpart of Proposition 2: in the same neighborhood
`‖∇f(x)‖_x^* ≤ ((2 * c₄ + 1) ^ 2 - 1) / (2 * L_sc)` (`0 < L_sc`, `0 < c₄ < 1`), the `q = 3`
Root Newton step `rnStep f 3 L_sc x` satisfies
`‖g‖_{rnStep f 3 L_sc x}^{*2} ≤ (1 - c₄)⁻¹ ^ 2 * ‖g‖_x^{*2}`. -/
theorem IsLocalSelfConcordant.localDualNorm_sq_rnStep_three_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L_sc : ℝ} (hf : IsLocalSelfConcordant f L_sc)
    (hL : 0 < L_sc) {c₄ : ℝ} (hc₄_pos : 0 < c₄) (hc₄_lt : c₄ < 1)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : localDualNorm f x (gradient f x) ≤ ((2 * c₄ + 1) ^ 2 - 1) / (2 * L_sc))
    (g : EuclideanSpace ℝ (Fin d)) :
    localDualNorm f (rnStep f 3 L_sc x) g ^ 2 ≤
      (1 - c₄)⁻¹ ^ 2 * localDualNorm f x g ^ 2 := by
  refine hf.localDualNorm_sq_le_of_localNorm_le hc₄_lt ?_ g
  have hstep_le : localNorm f x (rnStep f 3 L_sc x - x) ≤
      localNorm f x ((x - aicnStepsize f L_sc x • newtonDir f x) - x) := by
    rw [rnStep_def, localNorm_dampedNewton_sub hf.hasPosDefHessian x
        (rnStepsize_pos f 3 hf.nonneg x).le,
      localNorm_dampedNewton_sub hf.hasPosDefHessian x (aicnStepsize_pos f hL.le x).le]
    exact mul_le_mul_of_nonneg_right (rnStepsize_three_le_aicnStepsize f hf.nonneg x)
      (localDualNorm_nonneg f x (gradient f x))
  exact (mul_le_mul_of_nonneg_left hstep_le (div_nonneg hf.nonneg zero_le_two)).trans
    (half_mul_aicn_step_le_of_grad_le hf.hasPosDefHessian hL hc₄_pos hx)

end SelfConcordant

end Papers.arxiv_2405_18926
