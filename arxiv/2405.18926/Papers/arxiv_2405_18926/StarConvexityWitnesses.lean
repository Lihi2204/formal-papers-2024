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

public import Papers.arxiv_2405_18926.StarConvexity

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Star-Convexity Witnesses and Compiled-TeX Discrepancy Counterexamples

Positive witness `isUniformlyStarConvex_half_norm_sq` (`s = 2`, `μ_2 = 1`) and genuine-carrier
counterexamples documenting the four source discrepancies in Theorem 7 and Appendix F of
`UN.tex` (`arXiv:2405.18926v1`).
-/

public section

namespace Papers.arxiv_2405_18926

open Optimization Set
open scoped ContDiff Gradient InnerProductSpace

section StarConvexWitnesses

/-! ### Shared 1D smooth-convexity helper on `EuclideanSpace ℝ (Fin 1)` -/

private noncomputable def e0_1d : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

private noncomputable def proj_1d : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ e0_1d

private lemma e0_1d_norm : ‖e0_1d‖ = 1 := by simp [e0_1d]

private lemma proj_1d_e0 : proj_1d e0_1d = 1 := by simp [proj_1d, e0_1d]

private lemma proj_1d_smul_e0 (c : ℝ) : proj_1d (c • e0_1d) = c := by
  rw [map_smul, proj_1d_e0, smul_eq_mul, mul_one]

private lemma eq_proj_1d_smul_e0 (z : EuclideanSpace ℝ (Fin 1)) : z = proj_1d z • e0_1d := by
  ext i; fin_cases i
  change z 0 = ⟪e0_1d, z⟫_ℝ * e0_1d 0
  simp [e0_1d, EuclideanSpace.inner_single_left]

private lemma oneD_hasPosDefHessian {φ φ' φ'' : ℝ → ℝ}
    (hcd : ContDiff ℝ 2 φ) (hd1 : ∀ t, HasDerivAt φ (φ' t) t)
    (hd2 : ∀ t, HasDerivAt φ' (φ'' t) t) (hpos : ∀ t, 0 < φ'' t) :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ φ (proj_1d z)
    HasPosDefHessian f ∧
      (∀ z, gradient f z = φ' (proj_1d z) • e0_1d) ∧
      (∀ z h, gradHessian f z h = (φ'' (proj_1d z) * proj_1d h) • e0_1d) ∧
      (∀ z v, localNorm f z v = Real.sqrt (φ'' (proj_1d z)) * |proj_1d v|) ∧
      (∀ z c, localDualNorm f z (c • e0_1d) = |c| / Real.sqrt (φ'' (proj_1d z))) := by
  intro f
  have hf_grad : ∀ z, gradient f z = φ' (proj_1d z) • e0_1d := fun z ↦ by
    have hfd : HasFDerivAt f ((φ' (proj_1d z)) • proj_1d) z :=
      (hd1 (proj_1d z)).comp_hasFDerivAt z proj_1d.hasFDerivAt
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hfd.congr_fderiv ?_
    ext v; simp [proj_1d]
  have hf_hess : ∀ z h, gradHessian f z h = (φ'' (proj_1d z) * proj_1d h) • e0_1d := fun z h ↦ by
    have hgd : HasFDerivAt (gradient f) (((φ'' (proj_1d z)) • proj_1d).smulRight e0_1d) z := by
      have h1 : HasFDerivAt (fun w ↦ φ' (proj_1d w)) ((φ'' (proj_1d z)) • proj_1d) z :=
        (hd2 (proj_1d z)).comp_hasFDerivAt z proj_1d.hasFDerivAt
      rw [show gradient f = fun w ↦ φ' (proj_1d w) • e0_1d from funext hf_grad]
      exact h1.smul_const e0_1d
    have huniq := (hasFDerivAt_gradHessian hgd.differentiableAt).unique hgd
    simpa using congr_arg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] _ ↦ L h) huniq
  have hcd_f : ContDiff ℝ 2 f := hcd.comp proj_1d.contDiff
  have hpd_clm : ∀ z, IsPosDefCLM (gradHessian f z) := fun z ↦ by
    refine isPosDefCLM_iff.mpr
      ⟨isSymmetric_gradHessian hcd_f.contDiffAt le_rfl, fun v hv ↦ ?_⟩
    rw [hf_hess z v, inner_smul_left, conj_trivial, mul_assoc]
    have hpv : proj_1d v ≠ 0 := fun h0 ↦
      hv (by rw [eq_proj_1d_smul_e0 v, h0, zero_smul])
    have hsq : 0 < proj_1d v * ⟪e0_1d, v⟫_ℝ := by
      change 0 < ⟪e0_1d, v⟫_ℝ * ⟪e0_1d, v⟫_ℝ
      exact mul_self_pos.mpr hpv
    exact mul_pos (hpos (proj_1d z)) hsq
  have hf_conv : ConvexOn ℝ Set.univ f := by
    have hstrict : StrictConvexOn ℝ Set.univ φ := by
      refine strictConvexOn_univ_of_deriv2_pos
        (Differentiable.continuous fun t ↦ (hd1 t).differentiableAt) fun t ↦ ?_
      have hd_eq : deriv φ = φ' := funext fun s ↦ (hd1 s).deriv
      rw [Function.iterate_succ_apply', Function.iterate_one, hd_eq, (hd2 t).deriv]
      exact hpos t
    exact hstrict.convexOn.comp_linearMap proj_1d.toLinearMap
  have hf_pd : HasPosDefHessian f := hasPosDefHessian_iff.mpr ⟨hcd_f, hf_conv, hpd_clm⟩
  have hnorm : ∀ z v, localNorm f z v = Real.sqrt (φ'' (proj_1d z)) * |proj_1d v| := fun z v ↦ by
    have hsq : localNorm f z v ^ 2 = (Real.sqrt (φ'' (proj_1d z)) * |proj_1d v|) ^ 2 := by
      rw [hf_pd.localNorm_sq z v, hf_hess z v, inner_smul_left, conj_trivial, mul_pow,
        Real.sq_sqrt (hpos (proj_1d z)).le, sq_abs]
      change φ'' (proj_1d z) * proj_1d v * proj_1d v = φ'' (proj_1d z) * proj_1d v ^ 2
      ring
    rw [← Real.sqrt_sq (localNorm_nonneg f z v),
      ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)), hsq]
  have hinv_e0 : ∀ z, invCLM (gradHessian f z) e0_1d = (φ'' (proj_1d z))⁻¹ • e0_1d := fun z ↦ by
    have h1 : gradHessian f z ((φ'' (proj_1d z))⁻¹ • e0_1d) = e0_1d := by
      rw [hf_hess, map_smul, proj_1d_e0, smul_eq_mul, mul_one,
        mul_inv_cancel₀ (hpos (proj_1d z)).ne', one_smul]
    exact (hpd_clm z).injective (by rw [(hpd_clm z).apply_invCLM, h1])
  have hdual : ∀ z c, localDualNorm f z (c • e0_1d) = |c| / Real.sqrt (φ'' (proj_1d z)) :=
    fun z c ↦ by
      have hsq : localDualNorm f z (c • e0_1d) ^ 2 =
          (|c| / Real.sqrt (φ'' (proj_1d z))) ^ 2 := by
        rw [hf_pd.localDualNorm_sq, map_smul, hinv_e0, smul_smul, inner_smul_left,
          inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, e0_1d_norm, one_pow,
          mul_one, div_pow, sq_abs, Real.sq_sqrt (hpos (proj_1d z)).le]
        ring
      rw [← Real.sqrt_sq (localDualNorm_nonneg _ _ _),
        ← Real.sqrt_sq (div_nonneg (abs_nonneg c) (Real.sqrt_nonneg _)), hsq]
  exact ⟨hf_pd, hf_grad, hf_hess, hnorm, hdual⟩

private lemma oneD_thirdDerivVec {φ φ'' φ''' : ℝ → ℝ}
    (hhess : ∀ z h, gradHessian (fun w ↦ φ (proj_1d w)) z h =
      (φ'' (proj_1d z) * proj_1d h) • e0_1d)
    (hd3 : ∀ t, HasDerivAt φ'' (φ''' t) t) (x h₁ h₂ : EuclideanSpace ℝ (Fin 1)) :
    thirdDerivVec (fun w ↦ φ (proj_1d w)) x h₁ h₂ =
      (φ''' (proj_1d x) * proj_1d h₁ * proj_1d h₂) • e0_1d := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ φ (proj_1d w)
  let T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := proj_1d.smulRight e0_1d
  have hgrad_eq : gradHessian f = fun z ↦ φ'' (proj_1d z) • T := by
    funext z; ext h : 1
    rw [hhess z h]; simp [T, smul_smul]
  have hfd : HasFDerivAt (gradHessian f) (((φ''' (proj_1d x)) • proj_1d).smulRight T) x := by
    rw [hgrad_eq]
    exact ((hd3 (proj_1d x)).comp_hasFDerivAt x proj_1d.hasFDerivAt).smul_const T
  rw [thirdDerivVec_def, hfd.fderiv]
  simp [T, smul_smul, mul_assoc]

/-! ### Positive witness: strongly convex quadratic -/

/-- Positive witness: `f(z) = (1 / 2) * ‖z‖ ^ 2` on `EuclideanSpace ℝ (Fin d)` is
`1`-uniformly star-convex of degree `2` in local norms w.r.t. every `x_star`. -/
theorem isUniformlyStarConvex_half_norm_sq {d : ℕ} (x_star : EuclideanSpace ℝ (Fin d)) :
    IsUniformlyStarConvex (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      x_star 2 1 := by
  have heig : ∀ (x h : EuclideanSpace ℝ (Fin d)),
      1 * ‖h‖ ^ 2 ≤ ⟪gradHessian (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x h, h⟫_ℝ ∧
        ⟪gradHessian (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x h, h⟫_ℝ ≤ 1 * ‖h‖ ^ 2 := fun x h ↦ by
    rw [(gradHessian_half_norm_sq x).2, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
      one_mul]
    exact ⟨le_rfl, le_rfl⟩
  simpa using (hasPosDefHessian_half_norm_sq (d := d)).isUniformlyStarConvex_of_eigenvalue_bounds
    zero_le_one one_pos heig x_star

/-! ### Compiled-TeX discrepancy counterexamples (Theorem 7 and Appendix F) -/

/-- Counterexample showing `rnSeq` (`\rn{}`) does not achieve the OPTAMI/regTaylor rate claimed in
Theorem 7 (`\label{th:optami_superlinear}`, `UN.tex`, lines 700–706 and 1139, `arXiv:2405.18926v1`)
with `q = 3, M_q = 1, σ = 1, s = 2, μ_s = 1`: on `f(z) = (1 / 2) ‖z‖^2` on
`EuclideanSpace ℝ (Fin 1)` from `x₀ = e₀`,
`f(rnSeq f 3 1 x₀ 1) - f 0 = 9 / 32 > (3 - √5) / 4 = (1 - η̂₀)(f x₀ - f 0)`. -/
theorem exists_counterexample_optami_rnSeq :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)),
      IsLocalHessianHolder f 1 1 ∧
      IsLocalThirdDerivHolder f 0 1 ∧
      IsUniformlyStarConvex f 0 2 1 ∧
      IsMinOn f Set.univ 0 ∧
      (1 - starConvexRateRoot 3 2 1 (1 / 2) (localNorm f x₀ (x₀ - 0))) * (f x₀ - f 0) <
        f (rnSeq f 3 1 x₀ 1) - f 0 := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let x₀ : EuclideanSpace ℝ (Fin 1) := e0_1d
  have hf_pd : HasPosDefHessian f := hasPosDefHessian_half_norm_sq
  have hf_cd3 : ContDiff ℝ 3 f := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hgrad : ∀ z, gradient f z = z := fun z ↦ (gradHessian_half_norm_sq z).1
  have hhess : ∀ z, gradHessian f z = ContinuousLinearMap.id ℝ _ :=
    fun z ↦ (gradHessian_half_norm_sq z).2
  have hnorm : ∀ z v, localNorm f z v = ‖v‖ := fun z v ↦ by
    rw [localNorm_def, hhess, opNormCLM_id]
  have hdual : ∀ z v, localDualNorm f z v = ‖v‖ := fun z v ↦ by
    rw [localDualNorm_def, hhess, dualOpNormCLM_id]
  have hnd : ∀ z, newtonDir f z = z := fun z ↦ by
    rw [newtonDir_def, hgrad, hhess, invCLM_id, ContinuousLinearMap.id_apply]
  have hf2 : IsLocalHessianHolder f 1 1 := by
    refine isLocalHessianHolder_iff.mpr ⟨hf_pd, ⟨zero_le_one, le_rfl⟩, zero_le_one, fun x y h ↦ ?_⟩
    rw [hhess x, hhess y, sub_self, localDualNorm_zero]
    exact mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg (localNorm_nonneg _ _ _) _))
      (localNorm_nonneg _ _ _)
  have hf3 : IsLocalThirdDerivHolder f 0 1 := by
    refine isLocalThirdDerivHolder_iff.mpr
      ⟨hf_cd3, hf_pd, ⟨le_rfl, zero_le_one⟩, zero_le_one, fun x y h₁ h₂ ↦ ?_⟩
    have hconst : gradHessian f = fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
      funext hhess
    have htd : ∀ z, thirdDerivVec f z h₁ h₂ = 0 := fun z ↦ by
      simp [thirdDerivVec_def, hconst]
    rw [htd x, htd y, sub_self, localDualNorm_zero, Real.rpow_zero, mul_one, one_mul]
    exact mul_nonneg (localNorm_nonneg _ _ _) (localNorm_nonneg _ _ _)
  have hsc : IsUniformlyStarConvex f 0 2 1 := isUniformlyStarConvex_half_norm_sq 0
  have hmin : IsMinOn f Set.univ 0 := fun z _ ↦ by simp [f]
  have hx₀_norm : localNorm f x₀ (x₀ - 0) = 1 := by rw [hnorm, sub_zero]; exact e0_1d_norm
  have hf0 : f 0 = 0 := by simp [f]
  have hfx₀ : f x₀ = 1 / 2 := by dsimp [f, x₀]; rw [e0_1d_norm]; norm_num
  have hθ : rnTheta f 3 1 x₀ = 3 := by
    rw [rnTheta_def, hdual, hgrad]
    dsimp [x₀]; rw [e0_1d_norm, Real.one_rpow, mul_one]
    have h9 : (9 * 1 : ℝ) ^ (1 / ((3 : ℝ) - 1)) = 3 := by
      rw [show (9 * 1 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num,
        show (1 / ((3 : ℝ) - 1)) = 1 / 2 by norm_num,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    exact h9
  have hrn1 : rnSeq f 3 1 x₀ 1 = (3 / 4 : ℝ) • x₀ := by
    rw [rnSeq_succ, rnSeq_zero, rnStep_def, rnStepsize_def, hθ, hnd]
    rw [show (1 / (1 + (3 : ℝ))) = 1 - 3 / 4 by norm_num, sub_smul, one_smul]
    abel
  have hfrn1 : f (rnSeq f 3 1 x₀ 1) - f 0 = 9 / 32 := by
    rw [hrn1, hf0, sub_zero]; dsimp [f, x₀]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), e0_1d_norm, mul_one]
    norm_num
  let η₀ : ℝ := (Real.sqrt 5 - 1) / 2
  have hsqrt5_gt : 2 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hη₀_pos : 0 < η₀ := by dsimp [η₀]; linarith
  have hη₀_root : starConvexRatePoly 3 2 1 (1 / 2) 1 η₀ = 0 := by
    rw [starConvexRatePoly_def, show (3 - 1 : ℝ) = 2 by norm_num,
      show (3 - 2 : ℝ) = 1 by norm_num, Real.rpow_two, Real.rpow_one, mul_one]
    dsimp [η₀]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith [hsq5]
  have hroot_eq : starConvexRateRoot 3 2 1 (1 / 2) (localNorm f x₀ (x₀ - 0)) = η₀ := by
    rw [hx₀_norm]
    exact (eq_starConvexRateRoot_of_pos_of_starConvexRatePoly_eq_zero
      one_pos le_rfl (by norm_num) (by norm_num) zero_le_one hη₀_pos hη₀_root).symm
  refine ⟨f, x₀, hf2, hf3, hsc, hmin, ?_⟩
  rw [hroot_eq, hfrn1, hfx₀, hf0, sub_zero]
  have h15_lt : (15 : ℝ) < 8 * Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  dsimp [η₀]; linarith

/-- Counterexample showing the `1 / (p + 1)!` Taylor remainder constant claimed in Appendix F
(`UN.tex`, line 1145, `arXiv:2405.18926v1`) fails already for `p = 2, ν = 0, M_q = 1`: on
`φ(t) = (1 / 2) t^2 + (1 / 100) √(1 + 100 t^2)`, `1 ≤ φ''(t) ≤ 2` gives
`IsLocalHessianHolder f 0 1` and `IsUniformlyStarConvex f 0 2 (1 / 2)`, yet at `x = 0, y = e₀`,
`f y + (1 / (2 + 1)!) * ‖y - x‖_x^2 < secondOrderTaylor f x y`. -/
theorem exists_counterexample_optami_factorial_const :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (x y : EuclideanSpace ℝ (Fin 1)),
      IsLocalHessianHolder f 0 1 ∧
      IsUniformlyStarConvex f 0 2 (1 / 2) ∧
      IsMinOn f Set.univ 0 ∧
      f y + (1 / ((2 + 1).factorial : ℝ)) * localNorm f x (y - x) ^ (2 : ℝ) <
        secondOrderTaylor f x y := by
  let φ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2 + (1 / 100 : ℝ) * Real.sqrt (1 + 100 * t ^ 2)
  let φ' : ℝ → ℝ := fun t ↦ t + t / Real.sqrt (1 + 100 * t ^ 2)
  let φ'' : ℝ → ℝ := fun t ↦
    1 + 1 / ((1 + 100 * t ^ 2) * Real.sqrt (1 + 100 * t ^ 2))
  have hne : ∀ t : ℝ, 1 + 100 * t ^ 2 ≠ 0 := fun t ↦ by positivity
  have hcd : ContDiff ℝ 2 φ := by
    have h1 : ContDiff ℝ 2 (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) :=
      contDiff_const.mul (contDiff_id.pow 2)
    have h2 : ContDiff ℝ 2 (fun t : ℝ ↦ 1 + 100 * t ^ 2) :=
      contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
    exact h1.add (contDiff_const.mul (h2.sqrt hne))
  have hd1 : ∀ t, HasDerivAt φ (φ' t) t := fun t ↦ by
    have h_inner : HasDerivAt (fun s : ℝ ↦ 1 + 100 * s ^ 2) (200 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (100 : ℝ)).const_add 1 |>.congr_deriv (by ring)
    have h_sqrt := (h_inner.sqrt (hne t)).const_mul (1 / 100 : ℝ)
    have h_sq := ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    refine (h_sq.add h_sqrt).congr_deriv ?_
    dsimp [φ']; ring
  have hd2 : ∀ t, HasDerivAt φ' (φ'' t) t := fun t ↦ by
    have hpos_u : 0 < 1 + 100 * t ^ 2 := by positivity
    have hs_pos : 0 < Real.sqrt (1 + 100 * t ^ 2) := Real.sqrt_pos.mpr hpos_u
    have h_inner : HasDerivAt (fun s : ℝ ↦ 1 + 100 * s ^ 2) (200 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (100 : ℝ)).const_add 1 |>.congr_deriv (by ring)
    have h_sqrt := h_inner.sqrt (hne t)
    have h_quot := (hasDerivAt_id t).div h_sqrt hs_pos.ne'
    refine ((hasDerivAt_id t).add h_quot).congr_deriv ?_
    have hsq : Real.sqrt (1 + 100 * t ^ 2) ^ 2 = 1 + 100 * t ^ 2 := Real.sq_sqrt hpos_u.le
    have hsq3 : Real.sqrt (1 + 100 * t ^ 2) ^ 3 =
        (1 + 100 * t ^ 2) * Real.sqrt (1 + 100 * t ^ 2) := by
      rw [pow_succ', hsq]; ring
    dsimp [φ'']
    field_simp [hs_pos.ne', hpos_u.ne']
    rw [hsq, hsq3]; ring
  have hφ''_ge : ∀ t, 1 ≤ φ'' t := fun t ↦ by
    dsimp [φ'']
    linarith [show (0 : ℝ) ≤ 1 / ((1 + 100 * t ^ 2) * Real.sqrt (1 + 100 * t ^ 2)) by positivity]
  have hφ''_le : ∀ t, φ'' t ≤ 2 := fun t ↦ by
    have h1 : 1 ≤ 1 + 100 * t ^ 2 := by linarith [sq_nonneg t]
    have h2 : 1 ≤ Real.sqrt (1 + 100 * t ^ 2) := Real.one_le_sqrt.mpr h1
    have h3 : 1 ≤ (1 + 100 * t ^ 2) * Real.sqrt (1 + 100 * t ^ 2) :=
      one_le_mul_of_one_le_of_one_le h1 h2
    have h4 : 1 / ((1 + 100 * t ^ 2) * Real.sqrt (1 + 100 * t ^ 2)) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact h3
    dsimp [φ'']; linarith
  have hpos : ∀ t, 0 < φ'' t := fun t ↦ lt_of_lt_of_le one_pos (hφ''_ge t)
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ φ (proj_1d z)
  obtain ⟨hf_pd, hf_grad, hf_hess, hnorm, hdual⟩ := oneD_hasPosDefHessian hcd hd1 hd2 hpos
  have hf2 : IsLocalHessianHolder f 0 1 := by
    refine isLocalHessianHolder_iff.mpr ⟨hf_pd, ⟨le_rfl, zero_le_one⟩, zero_le_one, fun x y h ↦ ?_⟩
    rw [Real.rpow_zero, one_mul, one_mul, hf_hess x h, hf_hess y h, ← sub_smul, hdual, hnorm]
    have habs : |φ'' (proj_1d x) * proj_1d h - φ'' (proj_1d y) * proj_1d h| ≤ |proj_1d h| := by
      rw [← sub_mul, abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      exact abs_le.mpr ⟨by linarith [hφ''_ge (proj_1d x), hφ''_le (proj_1d y)],
        by linarith [hφ''_le (proj_1d x), hφ''_ge (proj_1d y)]⟩
    have hsq_ge : 1 ≤ Real.sqrt (φ'' (proj_1d x)) := Real.one_le_sqrt.mpr (hφ''_ge _)
    calc |φ'' (proj_1d x) * proj_1d h - φ'' (proj_1d y) * proj_1d h| /
            Real.sqrt (φ'' (proj_1d x))
        ≤ |φ'' (proj_1d x) * proj_1d h - φ'' (proj_1d y) * proj_1d h| :=
          div_le_self (abs_nonneg _) hsq_ge
      _ ≤ 1 * |proj_1d h| := by linarith
      _ ≤ Real.sqrt (φ'' (proj_1d x)) * |proj_1d h| :=
          mul_le_mul_of_nonneg_right hsq_ge (abs_nonneg _)
  have heig : ∀ x h, 1 * ‖h‖ ^ 2 ≤ ⟪gradHessian f x h, h⟫_ℝ ∧
      ⟪gradHessian f x h, h⟫_ℝ ≤ 2 * ‖h‖ ^ 2 := fun x h ↦ by
    have hnorm_sq : ‖h‖ ^ 2 = proj_1d h ^ 2 := by
      conv_lhs => rw [eq_proj_1d_smul_e0 h]
      rw [norm_smul, Real.norm_eq_abs, e0_1d_norm, mul_one, sq_abs]
    rw [hf_hess x h, inner_smul_left, conj_trivial, hnorm_sq]
    change (1 : ℝ) * proj_1d h ^ 2 ≤ φ'' (proj_1d x) * proj_1d h * proj_1d h ∧
      φ'' (proj_1d x) * proj_1d h * proj_1d h ≤ 2 * proj_1d h ^ 2
    rw [mul_assoc, ← sq]
    exact ⟨mul_le_mul_of_nonneg_right (hφ''_ge _) (sq_nonneg _),
      mul_le_mul_of_nonneg_right (hφ''_le _) (sq_nonneg _)⟩
  have hsc : IsUniformlyStarConvex f 0 2 (1 / 2) :=
    hf_pd.isUniformlyStarConvex_of_eigenvalue_bounds zero_le_one two_pos heig 0
  have hmin : IsMinOn f Set.univ 0 := fun z _ ↦ by
    dsimp [f, φ]; rw [map_zero]
    have h0 : (1 / 2 : ℝ) * 0 ^ 2 + (1 / 100 : ℝ) * Real.sqrt (1 + 100 * 0 ^ 2) = 1 / 100 := by
      norm_num
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + 100 * proj_1d z ^ 2) :=
      Real.one_le_sqrt.mpr (by linarith [sq_nonneg (proj_1d z)])
    rw [h0]; nlinarith [sq_nonneg (proj_1d z)]
  refine ⟨f, 0, e0_1d, hf2, hsc, hmin, ?_⟩
  have hf0 : f 0 = 1 / 100 := by simp [f, φ]
  have hgrad0 : gradient f 0 = 0 := by rw [hf_grad, map_zero]; simp [φ']
  have hφ''0 : φ'' 0 = 2 := by norm_num [φ'']
  have hnorm0 : localNorm f 0 (e0_1d - 0) ^ 2 = 2 := by
    rw [sub_zero, hnorm, map_zero, hφ''0, proj_1d_e0, abs_one, mul_one,
      Real.sq_sqrt zero_le_two]
  have htay : secondOrderTaylor f 0 e0_1d = 101 / 100 := by
    rw [secondOrderTaylor_def, hf0, hgrad0, inner_zero_left, add_zero, hnorm0]; norm_num
  have hfe0 : f e0_1d = 1 / 2 + (1 / 100 : ℝ) * Real.sqrt 101 := by
    dsimp [f, φ]; rw [proj_1d_e0]; norm_num
  have hsqrt101 : Real.sqrt 101 < 11 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [htay, hfe0, Real.rpow_two, hnorm0]
  norm_num [Nat.factorial]
  linarith

/-- Counterexample showing `0 < μ_s` is necessary in Theorem 7 (`\label{th:optami_superlinear}`,
`UN.tex`, line 1155, `arXiv:2405.18926v1`): when `μ_s = 0` (`s = 2, q = 2, C = 1, r = 1`),
`starConvexRatePoly` has no positive root on `Ioc 0 1`; and on `f(z) = (1 / 2) ‖z‖^2` with
`σ = 0, M_q = 0, μ_s = 1`, `regTaylorStep f 0 0 x₀` reaches the minimizer in one step with
`starConvexRateRoot 3 2 1 0 ‖x₀ - 0‖_{x₀} = 1`. -/
theorem exists_counterexample_optami_mu_zero :
    (∀ η ∈ Ioc (0 : ℝ) 1, starConvexRatePoly 2 2 0 1 1 η < 0) ∧
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)),
      IsLocalHessianHolder f 0 0 ∧
      IsUniformlyStarConvex f 0 2 1 ∧
      IsMinOn f Set.univ 0 ∧
      0 < f x₀ - f 0 ∧
      starConvexRateRoot 3 2 1 0 (localNorm f x₀ (x₀ - 0)) = 1 ∧
      f (regTaylorStep f 0 0 x₀) - f 0 = 0 := by
  refine ⟨fun η hη ↦ ?_, ?_⟩
  · rw [starConvexRatePoly_def, zero_div, mul_zero, zero_sub, sub_self, Real.rpow_zero,
      show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one, mul_one, mul_one]
    linarith [hη.1]
  · let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 1) := e0_1d
    have hf_pd : HasPosDefHessian f := hasPosDefHessian_half_norm_sq
    have hf2 : IsLocalHessianHolder f 0 0 := by
      refine isLocalHessianHolder_iff.mpr ⟨hf_pd, ⟨le_rfl, zero_le_one⟩, le_rfl, fun x y h ↦ ?_⟩
      rw [(gradHessian_half_norm_sq x).2, (gradHessian_half_norm_sq y).2, sub_self,
        localDualNorm_zero, zero_mul, zero_mul]
    have hsc : IsUniformlyStarConvex f 0 2 1 := isUniformlyStarConvex_half_norm_sq 0
    have hmin : IsMinOn f Set.univ 0 := fun z _ ↦ by simp [f]
    have hstep0 : regTaylorStep f 0 0 x₀ = 0 := by
      rw [regTaylorStep_def, rootStepsize_zero_sigma, one_smul, newtonDir_def,
        (gradHessian_half_norm_sq x₀).1, (gradHessian_half_norm_sq x₀).2, invCLM_id,
        ContinuousLinearMap.id_apply, sub_self]
    refine ⟨f, x₀, hf2, hsc, hmin, ?_, ?_, ?_⟩
    · dsimp [f, x₀]; rw [norm_zero, e0_1d_norm]; norm_num
    · exact starConvexRateRoot_eq_one_of_C_eq_zero one_pos le_rfl (by norm_num)
        (localNorm_nonneg _ _ _)
    · rw [hstep0, sub_self]

/-- Counterexample showing `secondOrderTaylor` (`Φ_x(y)`) cannot replace `localThirdOrderTaylor`
(`Φ^{(3)}_x(y)`) when `p = 3` (`UN.tex`, lines 1142–1145, `arXiv:2405.18926v1`): on
`φ(t) = (1 / 2) t^2 + (1 / 2) t^3 + (1 / 4) t^4` (`IsLocalThirdDerivHolder f 1 96`,
`IsUniformlyStarConvex f 0 2 (1 / 24)`, `IsMinOn f univ 0`), at `x = 0` both the `regTaylorModel`
majorization at `σ = M_q` (`y₁ = (1 / 100) e₀`) and the `(M_q / (3 + 1)!)` lower Taylor bound
(`y₂ = (-1 / 100) e₀`) fail strictly. -/
theorem exists_counterexample_optami_secondOrderTaylor_p3 :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (x y₁ y₂ : EuclideanSpace ℝ (Fin 1)),
      IsLocalThirdDerivHolder f 1 96 ∧
      IsUniformlyStarConvex f 0 2 (1 / 24) ∧
      IsMinOn f Set.univ 0 ∧
      regTaylorModel f 96 2 x y₁ < f y₁ ∧
      f y₂ + (96 / ((3 + 1).factorial : ℝ)) * localNorm f x (y₂ - x) ^ (4 : ℝ) <
        secondOrderTaylor f x y₂ := by
  let φ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * t ^ 3 + (1 / 4 : ℝ) * t ^ 4
  let φ' : ℝ → ℝ := fun t ↦ t + (3 / 2 : ℝ) * t ^ 2 + t ^ 3
  let φ'' : ℝ → ℝ := fun t ↦ 1 + 3 * t + 3 * t ^ 2
  let φ''' : ℝ → ℝ := fun t ↦ 3 + 6 * t
  have hcd3 : ContDiff ℝ 3 φ :=
    ((contDiff_const.mul (contDiff_id.pow 2)).add
      (contDiff_const.mul (contDiff_id.pow 3))).add (contDiff_const.mul (contDiff_id.pow 4))
  have hd1 : ∀ t, HasDerivAt φ (φ' t) t := fun t ↦ by
    have h1 := (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)
    have h2 := (hasDerivAt_pow 3 t).const_mul (1 / 2 : ℝ)
    have h3 := (hasDerivAt_pow 4 t).const_mul (1 / 4 : ℝ)
    exact ((h1.add h2).add h3).congr_deriv (by dsimp [φ']; simp; ring)
  have hd2 : ∀ t, HasDerivAt φ' (φ'' t) t := fun t ↦ by
    have h2 := (hasDerivAt_pow 2 t).const_mul (3 / 2 : ℝ)
    exact (((hasDerivAt_id t).add h2).add (hasDerivAt_pow 3 t)).congr_deriv
      (by dsimp [φ'']; simp; ring)
  have hd3 : ∀ t, HasDerivAt φ'' (φ''' t) t := fun t ↦ by
    have h1 := (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul 3)
    have h2 := (hasDerivAt_pow 2 t).const_mul (3 : ℝ)
    exact (h1.add h2).congr_deriv (by dsimp [φ''']; simp; ring)
  have hφ''_ge : ∀ t, (1 / 4 : ℝ) ≤ φ'' t := fun t ↦ by
    dsimp [φ'']; nlinarith [sq_nonneg (t + 1 / 2)]
  have hpos : ∀ t, 0 < φ'' t := fun t ↦ lt_of_lt_of_le (by norm_num) (hφ''_ge t)
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ φ (proj_1d z)
  obtain ⟨hf_pd, hf_grad, hf_hess, hnorm, hdual⟩ :=
    oneD_hasPosDefHessian (hcd3.of_le (by norm_num)) hd1 hd2 hpos
  have hf3 : IsLocalThirdDerivHolder f 1 96 := by
    refine isLocalThirdDerivHolder_iff.mpr
      ⟨hcd3.comp proj_1d.contDiff, hf_pd, ⟨zero_le_one, le_rfl⟩, by norm_num, fun x y h₁ h₂ ↦ ?_⟩
    rw [oneD_thirdDerivVec hf_hess hd3 x, oneD_thirdDerivVec hf_hess hd3 y, ← sub_smul, hdual,
      Real.rpow_one, hnorm x (x - y), hnorm x h₁, hnorm x h₂]
    have hdiff_eq : φ''' (proj_1d x) * proj_1d h₁ * proj_1d h₂ -
        φ''' (proj_1d y) * proj_1d h₁ * proj_1d h₂ =
        6 * (proj_1d (x - y) * proj_1d h₁ * proj_1d h₂) := by
      rw [map_sub]; dsimp [φ''']; ring
    rw [hdiff_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_mul, abs_mul]
    have hs_pos : 0 < Real.sqrt (φ'' (proj_1d x)) := Real.sqrt_pos.mpr (hpos _)
    have hsq : Real.sqrt (φ'' (proj_1d x)) ^ 2 = φ'' (proj_1d x) :=
      Real.sq_sqrt (hpos (proj_1d x)).le
    have hsq_ge : (1 / 16 : ℝ) ≤ φ'' (proj_1d x) ^ 2 := by nlinarith [hφ''_ge (proj_1d x)]
    rw [div_le_iff₀ hs_pos]
    have hrhs : 96 * (Real.sqrt (φ'' (proj_1d x)) * |proj_1d (x - y)|) *
          (Real.sqrt (φ'' (proj_1d x)) * |proj_1d h₁|) *
          (Real.sqrt (φ'' (proj_1d x)) * |proj_1d h₂|) * Real.sqrt (φ'' (proj_1d x)) =
        (96 * φ'' (proj_1d x) ^ 2) * (|proj_1d (x - y)| * |proj_1d h₁| * |proj_1d h₂|) := by
      calc 96 * (Real.sqrt (φ'' (proj_1d x)) * |proj_1d (x - y)|) *
            (Real.sqrt (φ'' (proj_1d x)) * |proj_1d h₁|) *
            (Real.sqrt (φ'' (proj_1d x)) * |proj_1d h₂|) * Real.sqrt (φ'' (proj_1d x))
          = 96 * (Real.sqrt (φ'' (proj_1d x)) ^ 2) ^ 2 *
              (|proj_1d (x - y)| * |proj_1d h₁| * |proj_1d h₂|) := by ring
        _ = (96 * φ'' (proj_1d x) ^ 2) *
              (|proj_1d (x - y)| * |proj_1d h₁| * |proj_1d h₂|) := by rw [hsq]
    rw [hrhs]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hsc : IsUniformlyStarConvex f 0 2 (1 / 24) := by
    refine isUniformlyStarConvex_iff.mpr ⟨le_rfl, by norm_num, fun x η hη ↦ ?_⟩
    set t := proj_1d x
    have hpt : proj_1d (η • x + (1 - η) • (0 : EuclideanSpace ℝ (Fin 1))) = η * t := by
      rw [smul_zero, add_zero, map_smul, smul_eq_mul]
    have hnorm_x : localNorm f x (x - 0) ^ (2 : ℝ) = φ'' t * t ^ 2 := by
      rw [sub_zero, Real.rpow_two, hnorm, mul_pow, Real.sq_sqrt (hpos t).le, sq_abs]
    change φ (proj_1d (η • x + (1 - η) • 0)) ≤ η * φ (proj_1d x) + (1 - η) * φ (proj_1d 0) -
      (η * (1 - η) * (1 / 24) / 2) * localNorm f x (x - 0) ^ (2 : ℝ)
    rw [hpt, map_zero, show φ 0 = 0 by norm_num [φ], mul_zero, add_zero, hnorm_x]
    have ha : 0 < 3 + 4 * η + 4 * η ^ 2 := by nlinarith [hη.1, sq_nonneg η]
    have hsos : 0 ≤ ((3 + 4 * η + 4 * η ^ 2) * t + (7 + 8 * η) / 2) ^ 2 +
        (129 + 32 * η + 176 * η ^ 2) / 12 := by nlinarith [hη.1, sq_nonneg η]
    have hQ : 0 ≤ ((3 + 4 * η + 4 * η ^ 2) / 16) * t ^ 2 + ((7 + 8 * η) / 16) * t + 23 / 48 := by
      have hid : 16 * (3 + 4 * η + 4 * η ^ 2) *
          (((3 + 4 * η + 4 * η ^ 2) / 16) * t ^ 2 + ((7 + 8 * η) / 16) * t + 23 / 48) =
          ((3 + 4 * η + 4 * η ^ 2) * t + (7 + 8 * η) / 2) ^ 2 +
            (129 + 32 * η + 176 * η ^ 2) / 12 := by ring
      nlinarith [hid, ha, hsos]
    have hdiff_id : η * φ t - φ (η * t) - (η * (1 - η) * (1 / 24) / 2) * (φ'' t * t ^ 2) =
        η * (1 - η) * t ^ 2 *
          (((3 + 4 * η + 4 * η ^ 2) / 16) * t ^ 2 + ((7 + 8 * η) / 16) * t + 23 / 48) := by
      dsimp [φ, φ'']; ring
    have hnonneg : 0 ≤ η * φ t - φ (η * t) -
        (η * (1 - η) * (1 / 24) / 2) * (φ'' t * t ^ 2) := by
      rw [hdiff_id]
      exact mul_nonneg (mul_nonneg (mul_nonneg hη.1 (sub_nonneg.mpr hη.2)) (sq_nonneg t)) hQ
    linarith
  have hmin : IsMinOn f Set.univ 0 := fun z _ ↦ by
    dsimp [f, φ]; rw [map_zero]
    have h0 : (1 / 2 : ℝ) * 0 ^ 2 + (1 / 2 : ℝ) * 0 ^ 3 + (1 / 4 : ℝ) * 0 ^ 4 = 0 := by ring
    have hsq : (1 / 2 : ℝ) * proj_1d z ^ 2 + (1 / 2 : ℝ) * proj_1d z ^ 3 +
        (1 / 4 : ℝ) * proj_1d z ^ 4 =
        (1 / 4 : ℝ) * proj_1d z ^ 2 * ((proj_1d z + 1) ^ 2 + 1) := by ring
    rw [h0, hsq]; positivity
  let y₁ : EuclideanSpace ℝ (Fin 1) := (1 / 100 : ℝ) • e0_1d
  let y₂ : EuclideanSpace ℝ (Fin 1) := (-1 / 100 : ℝ) • e0_1d
  have hgrad0 : gradient f 0 = 0 := by rw [hf_grad, map_zero]; simp [φ']
  have hφ''0 : φ'' 0 = 1 := by norm_num [φ'']
  have hnorm0 : ∀ c : ℝ, localNorm f 0 (c • e0_1d - 0) = |c| := fun c ↦ by
    rw [sub_zero, hnorm, map_zero, hφ''0, Real.sqrt_one, one_mul, proj_1d_smul_e0]
  have htay0 : ∀ c : ℝ, secondOrderTaylor f 0 (c • e0_1d) = (1 / 2 : ℝ) * c ^ 2 := fun c ↦ by
    rw [secondOrderTaylor_def, show f 0 = 0 by simp [f, φ], hgrad0, inner_zero_left, zero_add,
      zero_add, hnorm0, sq_abs]
  refine ⟨f, 0, y₁, y₂, hf3, hsc, hmin, ?_, ?_⟩
  · have hm : regTaylorModel f 96 2 0 y₁ = (1 / 2 : ℝ) * (1 / 100) ^ 2 + 24 * (1 / 100) ^ 4 := by
      dsimp [y₁]
      rw [regTaylorModel_def, htay0, hnorm0, abs_of_pos (by norm_num),
        show (2 + (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hfy1 : f y₁ = (1 / 2 : ℝ) * (1 / 100) ^ 2 + (1 / 2 : ℝ) * (1 / 100) ^ 3 +
        (1 / 4 : ℝ) * (1 / 100) ^ 4 := by
      dsimp [f, φ, y₁]; rw [proj_1d_smul_e0]
    rw [hm, hfy1]; norm_num
  · dsimp [y₂]
    rw [htay0, hnorm0, show f ((-1 / 100 : ℝ) • e0_1d) =
        (1 / 2 : ℝ) * (-1 / 100 : ℝ) ^ 2 + (1 / 2 : ℝ) * (-1 / 100 : ℝ) ^ 3 +
          (1 / 4 : ℝ) * (-1 / 100 : ℝ) ^ 4 by dsimp [f, φ]; rw [proj_1d_smul_e0],
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num [Nat.factorial]

end StarConvexWitnesses

end Papers.arxiv_2405_18926
