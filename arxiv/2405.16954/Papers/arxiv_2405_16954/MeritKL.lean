module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwen Qiu, Bohao Ma, Andre Milzarek,
   "Convergence of SGD with momentum in the nonconvex case: A time window-based analysis",
   arXiv:2405.16954, https://arxiv.org/abs/2405.16954. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16954.GlobalConvergence

import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
import PaperLib.Optimization.VariationalAnalysis.MoreauKL
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Gradient

/-!
# Merit Łojasiewicz Transfer and Trajectory KL Window Inequality (`arXiv:2405.16954`)

This module formalizes Subsection 4.3 (`lem:mer-kl`, `lem:kl-ineq`) and Appendix Section A.1.4 of
Junwen Qiu, Bohao Ma, and Andre Milzarek, *Convergence of SGD with momentum in the nonconvex
setting: A time window-based analysis*, `arXiv:2405.16954` (2024):

1. **Merit Łojasiewicz transfer (`lem:mer-kl`)**: transfer of `HasSmoothLojasiewiczAt f x^* θ`
   (`θ ∈ [1/2, 1)`) in an arbitrary real Hilbert space `E` to the joint Lyapunov merit function
   `merit f L lam` at `(x^*, x^*)`, proven via
   `VariationalAnalysis.hasTwoSidedLojasiewiczAt_highOrderProxJoint_diag`.
2. **Łojasiewicz time-window inequality (`lem:kl-ineq`)**: both the descent-based form
   (`kl_window_ineq_of_descent`), the unified form (`kl_window_ineq_unified`, valid for all
   `λ ∈ [0, 1)`, `ν ≥ 0` via `meritFirst`), and the exact literal form (`kl_window_ineq`, valid
   under `(0 < lam ∧ lam < 1 ∧ 0 ≤ nu) ∨ (lam = 0 ∧ nu = 0)`).

## Main declarations

* `Papers.arxiv_2405_16954.merit_smooth_lojasiewicz_at`: merit Łojasiewicz inequality at
  `(x^*, x^*)` (`lem:mer-kl`).
* `Papers.arxiv_2405_16954.klPotential`, `Papers.arxiv_2405_16954.kl_window_ineq_of_descent`,
  `Papers.arxiv_2405_16954.kl_window_ineq_unified`,
  `Papers.arxiv_2405_16954.kl_window_ineq`: trajectory KL window inequality (`lem:kl-ineq`).

## Source correspondence

* `\label{lem:mer-kl}` (`sgdm.tex`, lines 758–764):
  `merit_smooth_lojasiewicz_at`.
* `\label{lem:kl-ineq}` (`sgdm.tex`, lines 767–772, 1372–1417):
  `kl_window_ineq_unified`, `kl_window_ineq`.

## Formalization Notes

* `lem:kl-ineq` inherits the `λ = 0, ν > 0` obstruction from `lem:approx-desent`;
  `kl_window_ineq_unified` repairs it for all `λ ∈ [0, 1), ν ≥ 0` using `meritFirst`, while
  `kl_window_ineq` formalizes the literal statement under `(0 < lam ∧ lam < 1 ∧ 0 ≤ nu) ∨
  (lam = 0 ∧ nu = 0)`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2405_16954

section MeritKLAndWindowIneq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Łojasiewicz property of the merit function (`lem:mer-kl`)**: if `f` has `L`-Lipschitz
gradient and satisfies `HasSmoothLojasiewiczAt f xStar θ` with `θ ∈ [1/2, 1)`, then `merit f L lam`
satisfies the Łojasiewicz inequality at `(xStar, xStar)` with exponent `θ`: there exist an open
neighborhood `U ∈ 𝓝 xStar`, `η > 0`, and `C > 0` such that
`C * |merit f L lam x z - f xStar| ^ θ ≤ ‖meritGrad f L lam x z‖` for all `x, z ∈ U ∩ {y |
|f y - f xStar| < η}`. Proven in an arbitrary real Hilbert space `E` via
`VariationalAnalysis.hasTwoSidedLojasiewiczAt_highOrderProxJoint_diag`. -/
theorem merit_smooth_lojasiewicz_at {L fLow lam θ : ℝ} {f : E → ℝ} {xStar : E}
    (hf : IsSmoothLowerBounded L fLow f) (hlam : lam ∈ Set.Ico (0 : ℝ) 1)
    (hkl : HasSmoothLojasiewiczAt f xStar θ) :
    ∃ U ∈ 𝓝 xStar, ∃ η > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ x ∈ U ∩ {y : E | |f y - f xStar| < η},
        ∀ z ∈ U ∩ {y : E | |f y - f xStar| < η},
          C * |merit f L lam x z - f xStar| ^ θ ≤ ‖meritGrad f L lam x z‖ := by
  have hL : 0 < L := hf.pos
  have hζ_pos : 0 < meritZeta L lam := meritZeta_pos hL hlam.2
  have hθ_mem : θ ∈ Set.Ico (1 / 2 : ℝ) 1 := (hasSmoothLojasiewiczAt_iff.mp hkl).1
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ_mem.1
  have hf_cd : ContDiff ℝ 1 f := contDiff_one_of_hasLipschitzGrad hf.hasLipschitzGrad
  let φ : E → EReal := fun y ↦ (f y : EReal)
  have hφ_kl : VariationalAnalysis.HasTwoSidedLojasiewiczAt φ xStar θ :=
    (hasSmoothLojasiewiczAt_iff_hasTwoSidedLojasiewiczAt hf_cd hθ_mem).mp hkl
  let γ : ℝ := 1 / (2 * meritZeta L lam)
  have hγ_pos : 0 < γ := div_pos one_pos (mul_pos two_pos hζ_pos)
  have hp_θ : θ ∈ Set.Ico (((2 : ℝ) - 1) / 2) 1 := by
    simpa [show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num] using hθ_mem
  have hjoint_kl : VariationalAnalysis.HasTwoSidedLojasiewiczAt
      (VariationalAnalysis.highOrderProxJoint φ 2 γ) (WithLp.toLp 2 (xStar, xStar)) θ :=
    VariationalAnalysis.hasTwoSidedLojasiewiczAt_highOrderProxJoint_diag
      (by norm_num : (1 : ℝ) < 2) hγ_pos hp_θ hφ_kl
  rw [VariationalAnalysis.hasTwoSidedLojasiewiczAt_iff_exists_rpow_le_norm] at hjoint_kl
  obtain ⟨_, _, _, W, hW, η₀, hη₀, C, hC, hjoint_ineq⟩ := hjoint_kl
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hW
  let diffL : WithLp 2 (E × E) →L[ℝ] E := WithLp.sndL 2 ℝ E E - WithLp.fstL 2 ℝ E E
  let M_joint : WithLp 2 (E × E) → ℝ := fun w ↦ merit f L lam w.fst w.snd
  have hM_hasFDeriv : ∀ w : WithLp 2 (E × E),
      HasFDerivAt M_joint (innerSL ℝ (meritGrad f L lam w.fst w.snd)) w := by
    intro w
    have h1 : HasFDerivAt (fun u : WithLp 2 (E × E) ↦ f u.snd)
        ((innerSL ℝ (gradient f w.snd)).comp (WithLp.sndL 2 ℝ E E)) w :=
      (hf.hasLipschitzGrad.hasFDerivAt w.snd).comp w (WithLp.sndL 2 ℝ E E).hasFDerivAt
    have h2_norm : HasFDerivAt (fun u : WithLp 2 (E × E) ↦ ‖diffL u‖ ^ 2)
        (((2 : ℝ) • innerSL ℝ (w.snd - w.fst)).comp diffL) w := by
      have hsq := (TauCeti.hasFDerivAt_norm_sq_sub (0 : E) (diffL w)).comp w diffL.hasFDerivAt
      have hfn : ((fun y : E ↦ ‖y - 0‖ ^ 2) ∘ diffL) =
          fun u : WithLp 2 (E × E) ↦ ‖diffL u‖ ^ 2 := by
        ext u; simp only [Function.comp_apply, sub_zero]
      rw [hfn] at hsq
      refine hsq.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, sub_zero, two_smul, diffL, sub_apply,
        WithLp.sndL_apply, WithLp.fstL_apply]
    have h2 : HasFDerivAt (fun u : WithLp 2 (E × E) ↦ meritZeta L lam * ‖diffL u‖ ^ 2)
        (meritZeta L lam • (((2 : ℝ) • innerSL ℝ (w.snd - w.fst)).comp diffL)) w :=
      h2_norm.const_mul (meritZeta L lam)
    have hadd := h1.add h2
    have heq_f : ((fun u : WithLp 2 (E × E) ↦ f u.snd) +
        fun u : WithLp 2 (E × E) ↦ meritZeta L lam * ‖diffL u‖ ^ 2) = M_joint := by
      ext u; simp only [Pi.add_apply, M_joint, merit_def]; rfl
    rw [heq_f] at hadd
    refine hadd.congr_fderiv ?_
    ext v
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, sub_apply,
      WithLp.sndL_apply, WithLp.fstL_apply, innerSL_apply_apply, meritGrad_def, smul_eq_mul,
      diffL, WithLp.prod_inner_apply, inner_smul_left, inner_add_left, inner_sub_right,
      RCLike.conj_to_real]
    have hflip : ⟪w.fst - w.snd, v.ofLp.1⟫ = -⟪w.snd - w.fst, v.fst⟫ := by
      rw [← inner_neg_left, neg_sub]
      rfl
    have hv2 : v.ofLp.2 = v.snd := rfl
    rw [hflip, hv2]
    ring
  have hM_fderiv : ∀ w : WithLp 2 (E × E),
      fderiv ℝ M_joint w = innerSL ℝ (meritGrad f L lam w.fst w.snd) := fun w ↦
    (hM_hasFDeriv w).fderiv
  have hM_cd : ContDiff ℝ 1 M_joint := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun w ↦ (hM_hasFDeriv w).differentiableAt, ?_⟩
    have hfd_eq : fderiv ℝ M_joint = fun w ↦ innerSL ℝ (meritGrad f L lam w.fst w.snd) :=
      funext hM_fderiv
    rw [hfd_eq]
    have hcont_mg : Continuous (fun w : WithLp 2 (E × E) ↦ meritGrad f L lam w.fst w.snd) := by
      have hmg_eq : (fun w : WithLp 2 (E × E) ↦ meritGrad f L lam w.fst w.snd) =
          fun w ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm
            ((2 * meritZeta L lam) • (w.fst - w.snd),
              gradient f w.snd + (2 * meritZeta L lam) • (w.snd - w.fst)) := by
        ext w
        exact meritGrad_def f L lam w.fst w.snd
      rw [hmg_eq]
      refine (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.continuous.comp
        (Continuous.prodMk ?_ ?_)
      · exact continuous_const.smul
          ((WithLp.fstL 2 ℝ E E).continuous.sub (WithLp.sndL 2 ℝ E E).continuous)
      · exact (hf.hasLipschitzGrad.continuous_grad.comp (WithLp.sndL 2 ℝ E E).continuous).add
          (continuous_const.smul
            ((WithLp.sndL 2 ℝ E E).continuous.sub (WithLp.fstL 2 ℝ E E).continuous))
    exact (innerSL ℝ : WithLp 2 (E × E) →L[ℝ] (WithLp 2 (E × E) →L[ℝ] ℝ)).continuous.comp hcont_mg
  have hjoint_eq : ∀ w : WithLp 2 (E × E),
      VariationalAnalysis.highOrderProxJoint φ 2 γ w = (M_joint w : EReal) := by
    intro w
    rw [VariationalAnalysis.highOrderProxJoint_apply, VariationalAnalysis.highOrderProxObj_apply]
    have hpen : ‖w.fst - w.snd‖ ^ (2 : ℝ) / (2 * γ) =
        meritZeta L lam * ‖w.snd - w.fst‖ ^ 2 := by
      rw [Real.rpow_two, norm_sub_rev]
      dsimp only [γ]
      field_simp [hζ_pos.ne']
    rw [hpen, ← EReal.coe_add]
    congr 1
    exact (merit_def f L lam w.fst w.snd).symm
  let r₁ : ℝ := min (r₀ / 2) (Real.sqrt (η₀ / (8 * meritZeta L lam)))
  have hr₁_pos : 0 < r₁ :=
    lt_min (half_pos hr₀) (Real.sqrt_pos.mpr (div_pos hη₀ (by positivity)))
  refine ⟨Metric.ball xStar r₁, Metric.ball_mem_nhds xStar hr₁_pos, η₀ / 2, half_pos hη₀, C, hC,
    fun x hx z hz ↦ ?_⟩
  rcases eq_or_lt_of_le (abs_nonneg (merit f L lam x z - f xStar)) with hzero | hpos
  · rw [← hzero, Real.zero_rpow hθ_pos.ne', mul_zero]
    exact norm_nonneg _
  · let w : WithLp 2 (E × E) := WithLp.toLp 2 (x, z)
    let z₀ : WithLp 2 (E × E) := WithLp.toLp 2 (xStar, xStar)
    have hx_dist : ‖x - xStar‖ < r₁ := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hx.1
    have hz_dist : ‖z - xStar‖ < r₁ := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hz.1
    have hw_ball : w ∈ Metric.ball z₀ r₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖w - z₀‖ ^ 2 < r₀ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        have h1 : r₁ ^ 2 ≤ (r₀ / 2) ^ 2 :=
          pow_le_pow_left₀ hr₁_pos.le (min_le_left _ _) 2
        calc ‖(w - z₀).fst‖ ^ 2 + ‖(w - z₀).snd‖ ^ 2
            = ‖x - xStar‖ ^ 2 + ‖z - xStar‖ ^ 2 := rfl
          _ < r₁ ^ 2 + r₁ ^ 2 := add_lt_add
              (pow_lt_pow_left₀ hx_dist (norm_nonneg _) two_ne_zero)
              (pow_lt_pow_left₀ hz_dist (norm_nonneg _) two_ne_zero)
          _ ≤ 2 * (r₀ / 2) ^ 2 := by linarith
          _ = r₀ ^ 2 / 2 := by ring
          _ < r₀ ^ 2 := by nlinarith [sq_pos_of_pos hr₀]
      exact lt_of_pow_lt_pow_left₀ 2 hr₀.le hsq
    have hzx_lt : ‖z - x‖ < 2 * r₁ := by
      calc ‖z - x‖ = ‖(z - xStar) - (x - xStar)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ ‖z - xStar‖ + ‖x - xStar‖ := norm_sub_le _ _
        _ < r₁ + r₁ := add_lt_add hz_dist hx_dist
        _ = 2 * r₁ := by ring
    have hpen_lt : meritZeta L lam * ‖z - x‖ ^ 2 < η₀ / 2 := by
      have hr₁_sq : r₁ ^ 2 ≤ η₀ / (8 * meritZeta L lam) := by
        have hle : r₁ ≤ Real.sqrt (η₀ / (8 * meritZeta L lam)) := min_le_right _ _
        calc r₁ ^ 2 ≤ (Real.sqrt (η₀ / (8 * meritZeta L lam))) ^ 2 :=
              pow_le_pow_left₀ hr₁_pos.le hle 2
          _ = η₀ / (8 * meritZeta L lam) := Real.sq_sqrt (div_nonneg hη₀.le (by positivity))
      have hzx_sq : ‖z - x‖ ^ 2 < 4 * r₁ ^ 2 := by
        calc ‖z - x‖ ^ 2 < (2 * r₁) ^ 2 :=
              pow_lt_pow_left₀ hzx_lt (norm_nonneg _) two_ne_zero
          _ = 4 * r₁ ^ 2 := by ring
      calc meritZeta L lam * ‖z - x‖ ^ 2
          < meritZeta L lam * (4 * r₁ ^ 2) := mul_lt_mul_of_pos_left hzx_sq hζ_pos
        _ ≤ meritZeta L lam * (4 * (η₀ / (8 * meritZeta L lam))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr₁_sq (by norm_num)) hζ_pos.le
        _ = η₀ / 2 := by field_simp [hζ_pos.ne']; ring
    have hdiff_lt : |merit f L lam x z - f xStar| < η₀ := by
      have hpen_nn : 0 ≤ meritZeta L lam * ‖z - x‖ ^ 2 := mul_nonneg hζ_pos.le (sq_nonneg _)
      have hsub : merit f L lam x z - f xStar =
          (f z - f xStar) + meritZeta L lam * ‖z - x‖ ^ 2 := by
        rw [merit_def]; ring
      rw [hsub]
      calc |(f z - f xStar) + meritZeta L lam * ‖z - x‖ ^ 2|
          ≤ |f z - f xStar| + |meritZeta L lam * ‖z - x‖ ^ 2| := abs_add_le _ _
        _ = |f z - f xStar| + meritZeta L lam * ‖z - x‖ ^ 2 := by rw [abs_of_nonneg hpen_nn]
        _ < η₀ / 2 + η₀ / 2 := add_lt_add hz.2 hpen_lt
        _ = η₀ := by ring
    have hξ_mem : fderiv ℝ M_joint w ∈
        VariationalAnalysis.limitingSubdiff (VariationalAnalysis.highOrderProxJoint φ 2 γ) w := by
      have hfun_eq : VariationalAnalysis.highOrderProxJoint φ 2 γ = fun u ↦ (M_joint u : EReal) :=
        funext hjoint_eq
      rw [hfun_eq]
      rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hM_cd.contDiffAt]
      exact Set.mem_singleton _
    have hw_toReal :
        (VariationalAnalysis.highOrderProxJoint φ 2 γ w).toReal = merit f L lam x z := by
      rw [hjoint_eq, EReal.toReal_coe]; rfl
    have hz₀_toReal : (VariationalAnalysis.highOrderProxJoint φ 2 γ z₀).toReal = f xStar := by
      rw [hjoint_eq, EReal.toReal_coe]
      exact merit_diag f L lam xStar
    have hkl_w := hjoint_ineq w (hr₀_sub hw_ball) (by rw [hjoint_eq]; exact EReal.coe_ne_bot _)
      (by rw [hjoint_eq]; exact EReal.coe_ne_top _)
      (by rwa [hw_toReal, hz₀_toReal]) (by rwa [hw_toReal, hz₀_toReal])
      (fderiv ℝ M_joint w) hξ_mem
    rw [hw_toReal, hz₀_toReal, hM_fderiv w] at hkl_w
    simpa only [innerSL_apply_norm, w, WithLp.toLp_fst, WithLp.toLp_snd] using hkl_w

end MeritKLAndWindowIneq

section KLPotentialBase

/-- Concave KL desingularizing potential
`Ψ_k = (C * (1 - ϑ))⁻¹ * (merit f L lam a_k b_k - fStar + u_k) ^ (1 - ϑ)` (`lem:kl-ineq`). -/
def klPotential {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) (L lam C theta fStar : ℝ)
    (a b : E) (u : ℝ) : ℝ :=
  (C * (1 - theta))⁻¹ * (merit f L lam a b - fStar + u) ^ (1 - theta)

/-- Definitional unfolding of `klPotential`. -/
lemma klPotential_def {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) (L lam C theta fStar : ℝ)
    (a b : E) (u : ℝ) :
    klPotential f L lam C theta fStar a b u =
      (C * (1 - theta))⁻¹ * (merit f L lam a b - fStar + u) ^ (1 - theta) := by
  rfl

/-- Nonnegativity of `klPotential` whenever `0 < C`, `theta < 1`, and
`0 ≤ merit f L lam a b - fStar + u`. -/
lemma klPotential_nonneg {E : Type*} [NormedAddCommGroup E] {f : E → ℝ} {L lam C theta fStar : ℝ}
    (hC : 0 < C) (hϑ : theta < 1) {a b : E} {u : ℝ} (hy : 0 ≤ merit f L lam a b - fStar + u) :
    0 ≤ klPotential f L lam C theta fStar a b u := by
  rw [klPotential_def]
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg hC.le (sub_pos.mpr hϑ).le))
    (Real.rpow_nonneg hy (1 - theta))

private lemma rpow_one_sub_concavity {a b ϑ : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    (b - a) * ((1 - ϑ) * b ^ (-ϑ)) ≤ b ^ (1 - ϑ) - a ^ (1 - ϑ) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - ϑ)) (Set.Icc a b) := by
    intro t _
    exact (Real.continuousAt_rpow_const t (1 - ϑ) (Or.inr (sub_pos.mpr hϑ1).le)).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun s : ℝ ↦ s ^ (1 - ϑ)) ((1 - ϑ) * t ^ (1 - ϑ - 1)) t :=
    fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt ha ht.1).ne')
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - ϑ)) _ hab hcont hderiv
  have hξ_pos : 0 < ξ := lt_of_le_of_lt ha hξ.1
  have hξ_le : ξ ≤ b := hξ.2.le
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hslope_eq : (b ^ (1 - ϑ) - a ^ (1 - ϑ)) / (b - a) = (1 - ϑ) * ξ ^ (-ϑ) := by
    rw [← hslope]; ring_nf
  have hrpow_le : b ^ (-ϑ) ≤ ξ ^ (-ϑ) :=
    Real.rpow_le_rpow_of_nonpos hξ_pos hξ_le (by linarith)
  have hmul : (1 - ϑ) * b ^ (-ϑ) ≤ (b ^ (1 - ϑ) - a ^ (1 - ϑ)) / (b - a) := by
    rw [hslope_eq]
    exact mul_le_mul_of_nonneg_left hrpow_le (sub_pos.mpr hϑ1).le
  exact (le_div_iff₀' hba_pos).mp hmul

private lemma kl_window_ineq_alg {L T lam nu dk G cuk dPsi : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hnu : 0 ≤ nu) (hT0 : 0 < T)
    (hLT_eq : L * T = (1 - lam) ^ 3 / (50 * (1 + 2 * nu) ^ 2))
    (hdk_nn : 0 ≤ dk) (hcuk_nn : 0 ≤ cuk) (hG_nn : 0 ≤ G) (hdPsi_nn : 0 ≤ dPsi)
    (hbound : (L / 12) * dk ^ 2 + (T / (100 * (1 - lam))) * G ^ 2 ≤ (G + cuk) * dPsi) :
    dk ≤ (150 * (1 + 2 * nu) / (1 - lam) ^ 3) * dPsi + 3 * (1 + 2 * nu) * T * cuk := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have h1nu : 0 < 1 + 2 * nu := by linarith
  have h1lam_le1 : 1 - lam ≤ 1 := by linarith
  have h1lam_cub : (1 - lam) ^ 3 ≤ 1 / (1 - lam) := by
    have h4 : (1 - lam) ^ 4 ≤ 1 := by
      have h2 : (1 - lam) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (1 - lam)]
    have hpow4 : (1 - lam) ^ 3 * (1 - lam) = (1 - lam) ^ 4 := by ring
    exact (le_div_iff₀ h1lam).mpr (by linarith [hpow4])
  have hterm_d : ((1 - lam) ^ 3 / 200) * (2 * (dk / (3 * (1 + 2 * nu))) ^ 2) ≤
      T * ((L / 12) * dk ^ 2) := by
    have heq1 : T * ((L / 12) * dk ^ 2) = ((L * T) / 12) * dk ^ 2 := by ring
    rw [heq1, hLT_eq]
    have heq2 : ((1 - lam) ^ 3 / 200) * (2 * (dk / (3 * (1 + 2 * nu))) ^ 2) =
        ((1 - lam) ^ 3 / (900 * (1 + 2 * nu) ^ 2)) * dk ^ 2 := by
      field_simp [h1nu.ne']; ring
    have heq3 : ((1 - lam) ^ 3 / (50 * (1 + 2 * nu) ^ 2) / 12) * dk ^ 2 =
        ((1 - lam) ^ 3 / (600 * (1 + 2 * nu) ^ 2)) * dk ^ 2 := by
      field_simp [h1nu.ne']; ring
    rw [heq2, heq3]
    have h600 : 600 * (1 + 2 * nu) ^ 2 ≤ 900 * (1 + 2 * nu) ^ 2 := by
      nlinarith [sq_nonneg (1 + 2 * nu)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (pow_nonneg h1lam.le 3) (by positivity) h600) (sq_nonneg _)
  have hterm_g : ((1 - lam) ^ 3 / 200) * (2 * (T * G) ^ 2) ≤
      T * ((T / (100 * (1 - lam))) * G ^ 2) := by
    have heq1 : ((1 - lam) ^ 3 / 200) * (2 * (T * G) ^ 2) =
        ((1 - lam) ^ 3 / 100) * (T * G) ^ 2 := by ring
    have heq2 : T * ((T / (100 * (1 - lam))) * G ^ 2) =
        ((1 / (1 - lam)) / 100) * (T * G) ^ 2 := by
      field_simp [h1lam.ne']
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1lam_cub (by norm_num))
      (sq_nonneg _)
  have hmul_T := mul_le_mul_of_nonneg_left hbound hT0.le
  have hcomb_sq :
      (dk / (3 * (1 + 2 * nu)) + T * G) ^ 2 ≤
        4 * ((50 / (1 - lam) ^ 3) * dPsi) * (T * G + T * cuk) := by
    have hsq_le : (dk / (3 * (1 + 2 * nu)) + T * G) ^ 2 ≤
        2 * (dk / (3 * (1 + 2 * nu))) ^ 2 + 2 * (T * G) ^ 2 := by
      nlinarith [sq_nonneg (dk / (3 * (1 + 2 * nu)) - T * G)]
    have h2_le : ((1 - lam) ^ 3 / 200) *
          (2 * (dk / (3 * (1 + 2 * nu))) ^ 2 + 2 * (T * G) ^ 2) ≤
        T * (G + cuk) * dPsi := by
      calc ((1 - lam) ^ 3 / 200) * (2 * (dk / (3 * (1 + 2 * nu))) ^ 2 + 2 * (T * G) ^ 2)
          = ((1 - lam) ^ 3 / 200) * (2 * (dk / (3 * (1 + 2 * nu))) ^ 2) +
              ((1 - lam) ^ 3 / 200) * (2 * (T * G) ^ 2) := by ring
        _ ≤ T * ((L / 12) * dk ^ 2) + T * ((T / (100 * (1 - lam))) * G ^ 2) :=
            add_le_add hterm_d hterm_g
        _ = T * ((L / 12) * dk ^ 2 + (T / (100 * (1 - lam))) * G ^ 2) := by ring
        _ ≤ T * ((G + cuk) * dPsi) := hmul_T
        _ = T * (G + cuk) * dPsi := by ring
    have hdiv_c := mul_le_mul_of_nonneg_left h2_le (by positivity : 0 ≤ 200 / (1 - lam) ^ 3)
    have hleft : (200 / (1 - lam) ^ 3) * (((1 - lam) ^ 3 / 200) *
          (2 * (dk / (3 * (1 + 2 * nu))) ^ 2 + 2 * (T * G) ^ 2)) =
        2 * (dk / (3 * (1 + 2 * nu))) ^ 2 + 2 * (T * G) ^ 2 := by
      field_simp [h1lam.ne']
    have hright : (200 / (1 - lam) ^ 3) * (T * (G + cuk) * dPsi) =
        4 * ((50 / (1 - lam) ^ 3) * dPsi) * (T * G + T * cuk) := by
      ring
    rw [hleft, hright] at hdiv_c
    exact hsq_le.trans hdiv_c
  have h4XY :
      4 * ((50 / (1 - lam) ^ 3) * dPsi) * (T * G + T * cuk) ≤
        ((50 / (1 - lam) ^ 3) * dPsi + (T * G + T * cuk)) ^ 2 := by
    nlinarith [sq_nonneg ((50 / (1 - lam) ^ 3) * dPsi - (T * G + T * cuk))]
  have hlin : dk / (3 * (1 + 2 * nu)) + T * G ≤
      (50 / (1 - lam) ^ 3) * dPsi + (T * G + T * cuk) := by
    have hsq_cmp := hcomb_sq.trans h4XY
    have hl_nn : 0 ≤ dk / (3 * (1 + 2 * nu)) + T * G := by positivity
    have hr_nn : 0 ≤ (50 / (1 - lam) ^ 3) * dPsi + (T * G + T * cuk) := by positivity
    exact (sq_le_sq₀ hl_nn hr_nn).mp hsq_cmp
  have hd_div : dk / (3 * (1 + 2 * nu)) ≤ (50 / (1 - lam) ^ 3) * dPsi + T * cuk := by linarith
  have hm := mul_le_mul_of_nonneg_left hd_div (by positivity : 0 ≤ 3 * (1 + 2 * nu))
  have hleft_d : 3 * (1 + 2 * nu) * (dk / (3 * (1 + 2 * nu))) = dk := by
    field_simp [h1nu.ne']
  have hright_d : 3 * (1 + 2 * nu) * ((50 / (1 - lam) ^ 3) * dPsi + T * cuk) =
      (150 * (1 + 2 * nu) / (1 - lam) ^ 3) * dPsi + 3 * (1 + 2 * nu) * T * cuk := by
    ring
  linarith [hm, hleft_d, hright_d]

end KLPotentialBase

section KLWindowInequality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma kl_window_ineq_core {L lam nu : ℝ} {f : E → ℝ}
    (hL : 0 < L) (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    {xStar ak bk ak1 bk1 : E} {θ C ϑ uk uk1 s dk : ℝ}
    (hC : 0 < C) (hθ : θ ∈ Set.Ico (1 / 2 : ℝ) 1) (hϑ_lo : θ ≤ ϑ) (hϑ_hi : ϑ < 1)
    (hdk_nn : 0 ≤ dk) (huk_nn : 0 ≤ uk)
    (hu_diff : uk - uk1 = (8 / ((1 - lam) * canonicalWindow L lam nu)) * s ^ 2)
    (hdesc :
      let T := canonicalWindow L lam nu
      merit f L lam ak1 bk1 + (L / 12) * dk ^ 2 +
          (T / (100 * (1 - lam))) * ‖meritGrad f L lam ak bk‖ ^ 2 ≤
        merit f L lam ak bk + (8 / ((1 - lam) * T)) * s ^ 2)
    (hkl_k : C * |merit f L lam ak bk - f xStar| ^ θ ≤ ‖meritGrad f L lam ak bk‖)
    (hdiff_lt1 : |merit f L lam ak bk - f xStar| < 1)
    (hyk_nn : f xStar ≤ merit f L lam ak bk + uk)
    (hyk1_nn : f xStar ≤ merit f L lam ak1 bk1 + uk1) :
    let T := canonicalWindow L lam nu
    let Ψk := klPotential f L lam C ϑ (f xStar) ak bk uk
    let Ψk1 := klPotential f L lam C ϑ (f xStar) ak1 bk1 uk1
    dk ≤ (150 * (1 + 2 * nu) / (1 - lam) ^ 3) * (Ψk - Ψk1) +
      3 * (1 + 2 * nu) * C * T * uk ^ ϑ := by
  intro T Ψk Ψk1
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
  have hT0 : 0 < T := canonicalWindow_pos hL hlam.2 hnu
  have hϑ0 : 0 < ϑ := lt_of_lt_of_le (by norm_num) (hθ.1.trans hϑ_lo)
  let yk := merit f L lam ak bk - f xStar + uk
  let yk1 := merit f L lam ak1 bk1 - f xStar + uk1
  have hyk_ge0 : 0 ≤ yk := by dsimp [yk]; linarith
  have hyk1_ge0 : 0 ≤ yk1 := by dsimp [yk1]; linarith
  have hgap : (L / 12) * dk ^ 2 + (T / (100 * (1 - lam))) * ‖meritGrad f L lam ak bk‖ ^ 2 ≤
      yk - yk1 := by
    dsimp only [yk, yk1]
    linarith [hdesc, hu_diff]
  have hrpow_mono : |merit f L lam ak bk - f xStar| ^ ϑ ≤ |merit f L lam ak bk - f xStar| ^ θ := by
    rcases eq_or_lt_of_le (abs_nonneg (merit f L lam ak bk - f xStar)) with heq | hpos
    · rw [← heq, Real.zero_rpow hϑ0.ne',
        Real.zero_rpow (lt_of_lt_of_le (by norm_num) hθ.1).ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hpos hdiff_lt1.le hϑ_lo
  have hkl_ϑ : C * |merit f L lam ak bk - f xStar| ^ ϑ ≤ ‖meritGrad f L lam ak bk‖ :=
    (mul_le_mul_of_nonneg_left hrpow_mono hC.le).trans hkl_k
  have hyk_pow : C * yk ^ ϑ ≤ ‖meritGrad f L lam ak bk‖ + C * uk ^ ϑ := by
    have hyk_le : yk ≤ |merit f L lam ak bk - f xStar| + uk := by
      dsimp only [yk]
      linarith [le_abs_self (merit f L lam ak bk - f xStar)]
    have hpow1 : yk ^ ϑ ≤ (|merit f L lam ak bk - f xStar| + uk) ^ ϑ :=
      Real.rpow_le_rpow hyk_ge0 hyk_le hϑ0.le
    have hpow2 : (|merit f L lam ak bk - f xStar| + uk) ^ ϑ ≤
        |merit f L lam ak bk - f xStar| ^ ϑ + uk ^ ϑ :=
      Real.rpow_add_le_add_rpow (abs_nonneg _) huk_nn hϑ0.le hϑ_hi.le
    have hm := mul_le_mul_of_nonneg_left (hpow1.trans hpow2) hC.le
    linarith [hkl_ϑ]
  rcases eq_or_lt_of_le (show yk1 ≤ yk by
      have : 0 ≤ (L / 12) * dk ^ 2 + (T / (100 * (1 - lam))) *
          ‖meritGrad f L lam ak bk‖ ^ 2 := by positivity
      linarith) with heq_y | hlt_y
  · have hdk_le0 : (L / 12) * dk ^ 2 ≤ 0 := by
      have : 0 ≤ (T / (100 * (1 - lam))) * ‖meritGrad f L lam ak bk‖ ^ 2 := by positivity
      linarith
    have hdk_sq0 : dk ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hdk_le0 (by positivity)
    have hdk0 : dk = 0 := sq_eq_zero_iff.mp (le_antisymm hdk_sq0 (sq_nonneg dk))
    have hΨ_eq : Ψk - Ψk1 = 0 := by
      dsimp only [Ψk, Ψk1, klPotential]
      rw [show merit f L lam ak bk - f xStar + uk = yk from rfl,
        show merit f L lam ak1 bk1 - f xStar + uk1 = yk1 from rfl, heq_y, sub_self]
    rw [hdk0, hΨ_eq, mul_zero, zero_add]
    have h1nu : 0 ≤ 1 + 2 * nu := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hC.le) hT0.le)
      (Real.rpow_nonneg huk_nn ϑ)
  · have hyk_pos : 0 < yk := hyk1_ge0.trans_lt hlt_y
    have hmvt := rpow_one_sub_concavity hyk1_ge0 hlt_y hϑ0 hϑ_hi
    have hΨ_diff : ((C * yk ^ ϑ)⁻¹) * (yk - yk1) ≤ Ψk - Ψk1 := by
      dsimp only [Ψk, Ψk1, klPotential]
      change ((C * yk ^ ϑ)⁻¹) * (yk - yk1) ≤
        (C * (1 - ϑ))⁻¹ * yk ^ (1 - ϑ) - (C * (1 - ϑ))⁻¹ * yk1 ^ (1 - ϑ)
      have hCϑ : 0 < C * (1 - ϑ) := mul_pos hC (sub_pos.mpr hϑ_hi)
      rw [← mul_sub]
      calc (C * yk ^ ϑ)⁻¹ * (yk - yk1)
          = (C * (1 - ϑ))⁻¹ * ((yk - yk1) * ((1 - ϑ) * yk ^ (-ϑ))) := by
            rw [Real.rpow_neg hyk_pos.le]
            have h1 : 1 - ϑ ≠ 0 := (sub_pos.mpr hϑ_hi).ne'
            have h2 : yk ^ ϑ ≠ 0 := (Real.rpow_pos_of_pos hyk_pos ϑ).ne'
            field_simp [hC.ne', h1, h2]
        _ ≤ (C * (1 - ϑ))⁻¹ * (yk ^ (1 - ϑ) - yk1 ^ (1 - ϑ)) :=
            mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hCϑ.le)
    have hden_pos : 0 < ‖meritGrad f L lam ak bk‖ + C * uk ^ ϑ :=
      lt_of_lt_of_le (mul_pos hC (Real.rpow_pos_of_pos hyk_pos ϑ)) hyk_pow
    have hinv_le : (‖meritGrad f L lam ak bk‖ + C * uk ^ ϑ)⁻¹ ≤ (C * yk ^ ϑ)⁻¹ :=
      inv_anti₀ (mul_pos hC (Real.rpow_pos_of_pos hyk_pos ϑ)) hyk_pow
    have hgap_nn : 0 ≤ (L / 12) * dk ^ 2 + (T / (100 * (1 - lam))) *
        ‖meritGrad f L lam ak bk‖ ^ 2 := by positivity
    have hbound1 :
        ((L / 12) * dk ^ 2 + (T / (100 * (1 - lam))) * ‖meritGrad f L lam ak bk‖ ^ 2) ≤
          (‖meritGrad f L lam ak bk‖ + C * uk ^ ϑ) * (Ψk - Ψk1) := by
      have h1 : (‖meritGrad f L lam ak bk‖ + C * uk ^ ϑ)⁻¹ *
          ((L / 12) * dk ^ 2 + (T / (100 * (1 - lam))) * ‖meritGrad f L lam ak bk‖ ^ 2) ≤
          Ψk - Ψk1 := by
        calc (‖meritGrad f L lam ak bk‖ + C * uk ^ ϑ)⁻¹ *
              ((L / 12) * dk ^ 2 + (T / (100 * (1 - lam))) * ‖meritGrad f L lam ak bk‖ ^ 2)
            ≤ (C * yk ^ ϑ)⁻¹ *
                ((L / 12) * dk ^ 2 + (T / (100 * (1 - lam))) * ‖meritGrad f L lam ak bk‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hinv_le hgap_nn
          _ ≤ (C * yk ^ ϑ)⁻¹ * (yk - yk1) :=
              mul_le_mul_of_nonneg_left hgap (inv_nonneg.mpr
                (mul_pos hC (Real.rpow_pos_of_pos hyk_pos ϑ)).le)
          _ ≤ Ψk - Ψk1 := hΨ_diff
      exact (inv_mul_le_iff₀ hden_pos).mp h1
    have hLT_eq : L * T = (1 - lam) ^ 3 / (50 * (1 + 2 * nu) ^ 2) := by
      dsimp only [T]; rw [canonicalWindow_def]; field_simp [hL.ne']
    have hΨ_nn : 0 ≤ Ψk - Ψk1 := by
      have h1 : 0 ≤ (C * yk ^ ϑ)⁻¹ * (yk - yk1) :=
        mul_nonneg (inv_nonneg.mpr (mul_pos hC (Real.rpow_pos_of_pos hyk_pos ϑ)).le)
          (sub_nonneg.mpr hlt_y.le)
      exact h1.trans hΨ_diff
    have halg := kl_window_ineq_alg hlam.1 hlam.2 hnu hT0 hLT_eq hdk_nn
      (mul_nonneg hC.le (Real.rpow_nonneg huk_nn ϑ)) (norm_nonneg _) hΨ_nn hbound1
    linarith [halg]

/-- Trajectory-level KL time-window inequality given an explicit one-block approximate descent
bound (`hdesc`) and summable stochastic error event (`hω_s`), valid for all `λ ∈ [0, 1)` and
`ν ≥ 0`. -/
theorem kl_window_ineq_of_descent {Ω : Type*} {L fLow lam nu : ℝ} {f : E → ℝ}
    {α : ℕ → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f) (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    {ω : Ω} (hω_s : ω ∈ errorEvent α (fun _ ↦ 1) (canonicalWindow L lam nu) e)
    {xStar : E} {θ C ϑ : ℝ}
    (hC : 0 < C) (hθ : θ ∈ Set.Ico (1 / 2 : ℝ) 1) (hϑ_lo : θ ≤ ϑ) (hϑ_hi : ϑ < 1)
    {k : ℕ}
    (hdesc :
      let T := canonicalWindow L lam nu
      merit f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T (k + 1)))
          (auxZ lam (fun j ↦ x j ω) (windowIndex α T (k + 1))) +
        (L / 12) * windowDiam α T lam (fun j ↦ x j ω) k ^ 2 +
        (T / (100 * (1 - lam))) *
          ‖meritGrad f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
            (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))‖ ^ 2 ≤
      merit f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
          (auxZ lam (fun j ↦ x j ω) (windowIndex α T k)) +
        (8 / ((1 - lam) * T)) * aggError α T e k ω ^ 2)
    (hkl_k :
      let T := canonicalWindow L lam nu
      let a := meritFirst lam (fun j ↦ x j ω) (windowIndex α T k)
      let b := auxZ lam (fun j ↦ x j ω) (windowIndex α T k)
      C * |merit f L lam a b - f xStar| ^ θ ≤ ‖meritGrad f L lam a b‖)
    (hdiff_lt1 :
      let T := canonicalWindow L lam nu
      |merit f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
          (auxZ lam (fun j ↦ x j ω) (windowIndex α T k)) - f xStar| < 1)
    (hyk_nn :
      let T := canonicalWindow L lam nu
      f xStar ≤
        merit f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
          (auxZ lam (fun j ↦ x j ω) (windowIndex α T k)) +
        tailError lam T α e k ω)
    (hyk1_nn :
      let T := canonicalWindow L lam nu
      f xStar ≤
        merit f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T (k + 1)))
          (auxZ lam (fun j ↦ x j ω) (windowIndex α T (k + 1))) +
        tailError lam T α e (k + 1) ω) :
    windowDiam α (canonicalWindow L lam nu) lam (fun j ↦ x j ω) k ≤
      (150 * (1 + 2 * nu) / (1 - lam) ^ 3) *
        (klPotential f L lam C ϑ (f xStar)
            (meritFirst lam (fun j ↦ x j ω) (windowIndex α (canonicalWindow L lam nu) k))
            (auxZ lam (fun j ↦ x j ω) (windowIndex α (canonicalWindow L lam nu) k))
            (tailError lam (canonicalWindow L lam nu) α e k ω) -
          klPotential f L lam C ϑ (f xStar)
            (meritFirst lam (fun j ↦ x j ω) (windowIndex α (canonicalWindow L lam nu) (k + 1)))
            (auxZ lam (fun j ↦ x j ω) (windowIndex α (canonicalWindow L lam nu) (k + 1)))
            (tailError lam (canonicalWindow L lam nu) α e (k + 1) ω)) +
        3 * (1 + 2 * nu) * C * canonicalWindow L lam nu *
          tailError lam (canonicalWindow L lam nu) α e k ω ^ ϑ := by
  have hL : 0 < L := hf.pos
  have hT0 : 0 < canonicalWindow L lam nu := canonicalWindow_pos hL hlam.2 hnu
  have hsum_s : Summable fun j : ℕ ↦ aggError α (canonicalWindow L lam nu) e j ω ^ 2 := by
    simpa [mem_errorEvent_iff] using hω_s
  exact kl_window_ineq_core hL hlam hnu hC hθ hϑ_lo hϑ_hi
    (windowDiam_nonneg α (canonicalWindow L lam nu) lam _ k)
    (tailError_nonneg hlam.2 hT0 α e k ω)
    (tailError_sub_succ lam (canonicalWindow L lam nu) α e hsum_s (k := k))
    hdesc hkl_k hdiff_lt1 hyk_nn hyk1_nn

/-- Unified **Łojasiewicz time-window inequality (`lem:kl-ineq`)**: valid for all `λ ∈ [0, 1)` and
`ν ≥ 0` via `meritFirst`. -/
theorem kl_window_ineq_unified {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {L fLow lam nu σ : ℝ} {f : E → ℝ}
    {α β : ℕ → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f) (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    (hαβ : IsAdmissibleStepSize α β) (hx : IsSGDMProcess ℱ f lam nu α x e)
    (he : IsSGDMNoise e ℱ P σ) :
    ∃ K_T ≥ 1,
      let T := canonicalWindow L lam nu
      ∀ (ω : Ω), ω ∈ errorEvent α (fun _ ↦ 1) T e →
        ∀ (xStar : E) {θ C ϑ : ℝ},
          0 < C → θ ∈ Set.Ico (1 / 2 : ℝ) 1 → θ ≤ ϑ → ϑ < 1 →
          ∀ k ≥ K_T,
            let ak := meritFirst lam (fun j ↦ x j ω) (windowIndex α T k)
            let bk := auxZ lam (fun j ↦ x j ω) (windowIndex α T k)
            let ak1 := meritFirst lam (fun j ↦ x j ω) (windowIndex α T (k + 1))
            let bk1 := auxZ lam (fun j ↦ x j ω) (windowIndex α T (k + 1))
            (C * |merit f L lam ak bk - f xStar| ^ θ ≤ ‖meritGrad f L lam ak bk‖) →
            |merit f L lam ak bk - f xStar| < 1 →
            f xStar ≤ merit f L lam ak bk + tailError lam T α e k ω →
            f xStar ≤ merit f L lam ak1 bk1 + tailError lam T α e (k + 1) ω →
            let Ψk := klPotential f L lam C ϑ (f xStar) ak bk (tailError lam T α e k ω)
            let Ψk1 := klPotential f L lam C ϑ (f xStar) ak1 bk1 (tailError lam T α e (k + 1) ω)
            windowDiam α T lam (fun j ↦ x j ω) k ≤
              (150 * (1 + 2 * nu) / (1 - lam) ^ 3) * (Ψk - Ψk1) +
                3 * (1 + 2 * nu) * C * T * tailError lam T α e k ω ^ ϑ := by
  let T := canonicalWindow L lam nu
  have hL : 0 < L := hf.pos
  have hT0 : 0 < T := canonicalWindow_pos hL hlam.2 hnu
  have hT_le : T ≤ (1 - lam) ^ 3 / (50 * L * (1 + 2 * nu) ^ 2) :=
    (canonicalWindow_mem_descentIoc hL hlam.2 hnu).2
  obtain ⟨K_T, hK1, hdesc⟩ := approx_descent_unified hf hlam hnu hαβ hx he hT0 hT_le
  refine ⟨K_T, hK1, fun ω hω xStar θ C ϑ hC hθ hϑ_lo hϑ_hi k hk hkl_k hdiff_lt1
      hyk_nn hyk1_nn ↦ ?_⟩
  exact kl_window_ineq_of_descent hf hlam hnu hω hC hθ hϑ_lo hϑ_hi (hdesc ω k hk)
    hkl_k hdiff_lt1 hyk_nn hyk1_nn

/-- Exact **Łojasiewicz time-window inequality (`lem:kl-ineq`)** under `(0 < lam ∧ lam < 1 ∧
0 ≤ nu) ∨ (lam = 0 ∧ nu = 0)`. -/
theorem kl_window_ineq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {L fLow lam nu σ : ℝ} {f : E → ℝ}
    {α β : ℕ → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f)
    (hparam : (0 < lam ∧ lam < 1 ∧ 0 ≤ nu) ∨ (lam = 0 ∧ nu = 0))
    (hαβ : IsAdmissibleStepSize α β) (hx : IsSGDMProcess ℱ f lam nu α x e)
    (he : IsSGDMNoise e ℱ P σ) :
    ∃ K_T ≥ 1,
      let T := canonicalWindow L lam nu
      ∀ (ω : Ω), ω ∈ errorEvent α (fun _ ↦ 1) T e →
        ∀ (xStar : E) {θ C ϑ : ℝ},
          0 < C → θ ∈ Set.Ico (1 / 2 : ℝ) 1 → θ ≤ ϑ → ϑ < 1 →
          ∀ k ≥ K_T,
            let ak := x (windowIndex α T k) ω
            let bk := auxZ lam (fun j ↦ x j ω) (windowIndex α T k)
            let ak1 := x (windowIndex α T (k + 1)) ω
            let bk1 := auxZ lam (fun j ↦ x j ω) (windowIndex α T (k + 1))
            (C * |merit f L lam ak bk - f xStar| ^ θ ≤ ‖meritGrad f L lam ak bk‖) →
            |merit f L lam ak bk - f xStar| < 1 →
            f xStar ≤ merit f L lam ak bk + tailError lam T α e k ω →
            f xStar ≤ merit f L lam ak1 bk1 + tailError lam T α e (k + 1) ω →
            let Ψk := klPotential f L lam C ϑ (f xStar) ak bk (tailError lam T α e k ω)
            let Ψk1 := klPotential f L lam C ϑ (f xStar) ak1 bk1 (tailError lam T α e (k + 1) ω)
            windowDiam α T lam (fun j ↦ x j ω) k ≤
              (150 * (1 + 2 * nu) / (1 - lam) ^ 3) * (Ψk - Ψk1) +
                3 * (1 + 2 * nu) * C * T * tailError lam T α e k ω ^ ϑ := by
  let T := canonicalWindow L lam nu
  have hL : 0 < L := hf.pos
  have hlam : lam ∈ Set.Ico (0 : ℝ) 1 := by
    rcases hparam with ⟨h1, h2, _⟩ | ⟨rfl, _⟩
    · exact ⟨h1.le, h2⟩
    · exact ⟨le_rfl, zero_lt_one⟩
  have hnu : 0 ≤ nu := by
    rcases hparam with ⟨_, _, h3⟩ | ⟨_, rfl⟩
    · exact h3
    · exact le_rfl
  have hT0 : 0 < T := canonicalWindow_pos hL hlam.2 hnu
  have hT_le : T ≤ (1 - lam) ^ 3 / (50 * L * (1 + 2 * nu) ^ 2) :=
    (canonicalWindow_mem_descentIoc hL hlam.2 hnu).2
  obtain ⟨K_T, hK1, hdesc⟩ := approx_descent_all hf hparam hαβ hx he hT0 hT_le
  refine ⟨K_T, hK1, fun ω hω xStar θ C ϑ hC hθ hϑ_lo hϑ_hi k hk hkl_k hdiff_lt1
      hyk_nn hyk1_nn ↦ ?_⟩
  have hsum_s : Summable fun j : ℕ ↦ aggError α T e j ω ^ 2 := by
    simpa [mem_errorEvent_iff] using hω
  exact kl_window_ineq_core hL hlam hnu hC hθ hϑ_lo hϑ_hi
    (windowDiam_nonneg α T lam _ k)
    (tailError_nonneg hlam.2 hT0 α e k ω)
    (tailError_sub_succ lam T α e hsum_s (k := k))
    (hdesc ω k hk) hkl_k hdiff_lt1 hyk_nn hyk1_nn

end KLWindowInequality

end Papers.arxiv_2405_16954
