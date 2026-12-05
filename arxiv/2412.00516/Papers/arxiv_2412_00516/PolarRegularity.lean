module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, Guy Bouchitté,
   "Kantorovich-Rubinstein duality theory for the Hessian", arXiv:2412.00516 (v3),
   https://arxiv.org/abs/2412.00516. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2412_00516.PolarPotential

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Regularity, Sharp Hessian Bounds, and Right-Angle $C^2$ Failure for `polarPotential`

Exact $C^1$, $W^{2,\infty}_{\mathrm{loc}}$, $1$-Lipschitz-gradient, a.e. Hessian bound, and
punctured-plane $C^2$ characterizations of `polarPotential`, together with the right-angle
counterexample for *Kantorovich-Rubinstein duality theory for the Hessian* (`arXiv:2412.00516v3`) by
Karol Bołbotowski and Guy Bouchitté, proved under standard Lean axioms.

## Source correspondence (`grillage_arxivV3.tex`)

* Subsection 4.3, Lemma 4.5 `\label{lem:u}` (lines 1605–1613) and Appendix C `\label{app:examples}`
  (lines 2048–2091): `polarGrad`, `sectorV1`, `sectorV2`, `contDiff_one_polarPotential`,
  `gradient_polarPotential`, `gradient_polarPotential_ray_zero`,
  `gradient_polarPotential_ray_theta0`, `lipschitzWith_gradient_polarPotential`,
  `memW2InftyLoc_polarPotential`, `hasOneLipGrad_polarPotential_iff`,
  `ae_hessianMatrix_mem_Icc_polarPotential_iff`, `not_contDiff_two_polarPotential`,
  `contDiffOn_two_polarPotential_compl_singleton_iff`,
  `erratum_lemma4_5_not_contDiff_two_at_right_angle`.

## Formalization notes

* In `arXiv:2412.00516v3`, Subsection 4.3, Lemma 4.5 `\label{lem:u}` (line 1607) and Appendix C
  (line 2050) state that $u \notin C^2(\mathbb{R}^2)$ unless
  $\langle x_2 - y_2, y_1 - x_1 \rangle = 0$ and claim that $\alpha = \beta$ corresponds to
  $\langle x_2 - y_2, y_1 - x_1 \rangle = 0$. At a right angle $\theta_0 = \pi/2$, however,
  $\alpha = 1$ and $\beta = 1/3 \ne \alpha$, so $u \notin C^2(\mathbb{R}^2 \setminus \{z_0\})$
  and $u \notin C^2(\mathbb{R}^2)$; furthermore $u \notin C^2(\mathbb{R}^2)$ for every
  $\theta_0 \in (0, \pi]$, while $u \in C^2(\mathbb{R}^2 \setminus \{z_0\})$ holds iff
  $\theta_0 = \pi$. See `erratum_lemma4_5_not_contDiff_two_at_right_angle`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ContDiff ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_00516

/-! ### 1. Regularity, Sharp Hessian Bounds, and Right-Angle $C^2$ Failure -/

section PolarRegularity

/-- Explicit gradient field of `polarPotential z₀ e₁ θ₀`. -/
@[expose] noncomputable def polarGrad (z₀ e₁ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let w := ξ - z₀
  hProfile θ₀ (polarAngle e₁ w) • w +
    ((1 / 2 : ℝ) * hProfileDeriv θ₀ (polarAngle e₁ w)) • rot90 w

/-- Open first sector $V_1 = \{ \xi \ne z_0 : 0 < \vartheta(\xi - z_0) < \theta_0 \}$. -/
@[expose] def sectorV1 (z₀ e₁ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {ξ | ξ ≠ z₀ ∧ 0 < polarAngle e₁ (ξ - z₀) ∧ polarAngle e₁ (ξ - z₀) < θ₀}

/-- Open second sector $V_2 = \{ \xi \ne z_0 : \theta_0 < \vartheta(\xi - z_0) < 2\pi \}$. -/
@[expose] def sectorV2 (z₀ e₁ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {ξ | ξ ≠ z₀ ∧ θ₀ < polarAngle e₁ (ξ - z₀)}

private noncomputable def sectorAngle (e₁ w₀ w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let z₀ := polarComplex e₁ w₀
  if 0 < z₀.im then Complex.arg (polarComplex e₁ w)
  else if z₀.im < 0 then Complex.arg (polarComplex e₁ w) + 2 * Real.pi
  else if 0 < z₀.re then Complex.arg (polarComplex e₁ w)
  else Real.pi + Complex.arg (-(polarComplex e₁ w))

private lemma hasFDerivAt_arg_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasFDerivAt Complex.arg (Complex.imCLM.comp (z⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z := by
  have him : Complex.arg = fun x ↦ Complex.imCLM (Complex.log x) :=
    funext fun x ↦ (Complex.log_im x).symm
  rw [him]
  exact Complex.imCLM.hasFDerivAt.comp z (Complex.hasStrictFDerivAt_log_real hz).hasFDerivAt

private lemma contDiffAt_arg_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ Complex.arg z := by
  have him : Complex.arg = fun x ↦ Complex.imCLM (Complex.log x) :=
    funext fun x ↦ (Complex.log_im x).symm
  rw [him]; exact Complex.imCLM.contDiff.contDiffAt.comp z
    ((Complex.contDiffAt_log hz (n := ∞)).restrict_scalars ℝ)

private lemma im_inv_polarComplex {e₁ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1)
    (w v : EuclideanSpace ℝ (Fin 2)) :
    (Complex.imCLM.comp ((polarComplex e₁ w)⁻¹ • ContinuousLinearMap.id ℝ ℂ))
        (polarComplexCLM e₁ v) = ((‖w‖ ^ 2)⁻¹ • innerSL ℝ (rot90 w)) v := by
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, Complex.imCLM_apply, smul_eq_mul, polarComplexCLM_apply]
  rw [Complex.inv_def, mul_assoc, Complex.mul_im, Complex.mul_im]
  have hns : Complex.normSq (polarComplex e₁ w) = ‖w‖ ^ 2 := by
    rw [← Complex.sq_norm, norm_polarComplex e₁ he₁ w]
  have hcr := inner_rot90_eq_cross e₁ he₁ w v
  simp only [Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, polarComplex_re, polarComplex_im] at hns ⊢
  rw [hns, innerSL_apply_apply, hcr]; ring

private lemma polarAngle_eq_pi_add_arg_neg_of_re_neg {z : ℂ} (hre : z.re < 0) :
    (if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi) =
      Real.pi + Complex.arg (-z) := by
  rcases lt_trichotomy z.im 0 with him | him | him
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h.not_gt (Complex.arg_neg_iff.mpr him)),
      Complex.arg_neg_eq_arg_add_pi_of_im_neg him]; ring
  · rw [Complex.arg_eq_pi_iff.mpr ⟨hre, him⟩,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h Real.pi_pos.le),
      Complex.arg_eq_zero_iff.mpr ⟨by simp [hre.le], by simp [him]⟩, add_zero]
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (Complex.arg_nonneg_iff.mpr him.le)),
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]; ring

private lemma sectorAngle_properties {e₁ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1)
    {w₀ : EuclideanSpace ℝ (Fin 2)} (hw₀ : w₀ ≠ 0) :
    ContDiffAt ℝ ∞ (sectorAngle e₁ w₀) w₀ ∧
      (∀ᶠ w in 𝓝 w₀, HasFDerivAt (sectorAngle e₁ w₀)
        ((‖w‖ ^ 2)⁻¹ • innerSL ℝ (rot90 w)) w) ∧
      (∀ᶠ w in 𝓝 w₀,
        (∀ θ₀, hProfile θ₀ (polarAngle e₁ w) = hProfile θ₀ (sectorAngle e₁ w₀ w)) ∧
        (∀ θ₀, hProfileDeriv θ₀ (polarAngle e₁ w) = hProfileDeriv θ₀ (sectorAngle e₁ w₀ w))) ∧
      (polarAngle e₁ w₀ ≠ 0 → ∀ᶠ w in 𝓝 w₀, polarAngle e₁ w = sectorAngle e₁ w₀ w) := by
  let z₀ := polarComplex e₁ w₀
  have hz₀_ne : z₀ ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_polarComplex e₁ he₁ w₀]; exact norm_ne_zero_iff.mpr hw₀)
  have hφ_cd : ContDiff ℝ ∞ (polarComplex e₁) := by
    simpa only [funext (polarComplexCLM_apply e₁)] using (polarComplexCLM e₁).contDiff
  have hφ_fd : ∀ w, HasFDerivAt (polarComplex e₁) (polarComplexCLM e₁) w := fun w ↦ by
    simpa only [funext (polarComplexCLM_apply e₁)] using (polarComplexCLM e₁).hasFDerivAt
  have hderiv_slit : ∀ w, polarComplex e₁ w ∈ Complex.slitPlane →
      HasFDerivAt (Complex.arg ∘ polarComplex e₁) ((‖w‖ ^ 2)⁻¹ • innerSL ℝ (rot90 w)) w :=
    fun w hws ↦ ((hasFDerivAt_arg_slitPlane hws).comp w (hφ_fd w)).congr_fderiv
      (ContinuousLinearMap.ext (im_inv_polarComplex he₁ w))
  rcases lt_trichotomy 0 z₀.im with him_pos | him_zero | him_neg
  · have hopen : {w | 0 < (polarComplex e₁ w).im} ∈ 𝓝 w₀ :=
      (isOpen_lt continuous_const (Complex.continuous_im.comp hφ_cd.continuous)).mem_nhds him_pos
    have hfn : sectorAngle e₁ w₀ = Complex.arg ∘ polarComplex e₁ := funext fun w ↦ by
      dsimp [sectorAngle]; exact ite_eq_left_iff.mpr fun h ↦ absurd him_pos h
    rw [hfn]
    refine ⟨(contDiffAt_arg_slitPlane (Complex.mem_slitPlane_iff.mpr (Or.inr him_pos.ne'))).comp
        w₀ hφ_cd.contDiffAt,
      Filter.eventually_of_mem hopen fun w hw ↦
        hderiv_slit w (Complex.mem_slitPlane_iff.mpr (Or.inr hw.ne')),
      Eventually.of_forall fun w ↦
        ⟨fun θ₀ ↦ hProfile_polarAngle_eq_arg θ₀ e₁ w,
         fun θ₀ ↦ hProfileDeriv_polarAngle_eq_arg θ₀ e₁ w⟩,
      fun _ ↦ Filter.eventually_of_mem hopen fun w hw ↦ by
        rw [polarAngle_def]; simp [Complex.arg_nonneg_iff.mpr hw.le]⟩
  · by_cases hre_pos : 0 < z₀.re
    · have hopen : {w | 0 < (polarComplex e₁ w).re} ∈ 𝓝 w₀ :=
        (isOpen_lt continuous_const (Complex.continuous_re.comp hφ_cd.continuous)).mem_nhds hre_pos
      have hfn : sectorAngle e₁ w₀ = Complex.arg ∘ polarComplex e₁ := funext fun w ↦ by
        dsimp [sectorAngle]
        rw [ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_right_iff.mpr fun h ↦ by linarith,
          ite_eq_left_iff.mpr fun h ↦ absurd hre_pos h]
      rw [hfn]
      refine ⟨(contDiffAt_arg_slitPlane (Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos))).comp
          w₀ hφ_cd.contDiffAt,
        Filter.eventually_of_mem hopen fun w hw ↦
          hderiv_slit w (Complex.mem_slitPlane_iff.mpr (Or.inl hw)),
        Eventually.of_forall fun w ↦
          ⟨fun θ₀ ↦ hProfile_polarAngle_eq_arg θ₀ e₁ w,
           fun θ₀ ↦ hProfileDeriv_polarAngle_eq_arg θ₀ e₁ w⟩,
        fun h0 ↦ False.elim (h0 (by
          rw [polarAngle_def]
          rw [Complex.arg_eq_zero_iff.mpr ⟨hre_pos.le, him_zero.symm⟩,
            ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]))⟩
    · have hz_neg : z₀.re < 0 :=
        lt_of_le_of_ne (not_lt.mp hre_pos) fun hr ↦ hz₀_ne (Complex.ext hr him_zero.symm)
      have hopen : {w | (polarComplex e₁ w).re < 0} ∈ 𝓝 w₀ :=
        (isOpen_lt (Complex.continuous_re.comp hφ_cd.continuous) continuous_const).mem_nhds hz_neg
      have hfn : sectorAngle e₁ w₀ = (fun z ↦ Real.pi + Complex.arg (-z)) ∘ polarComplex e₁ :=
        funext fun w ↦ by
          dsimp [sectorAngle]
          rw [ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_right_iff.mpr fun h ↦ by linarith,
            ite_eq_right_iff.mpr fun h ↦ by linarith]
      rw [hfn]
      have hneg_slit : -z₀ ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hz_neg]))
      refine ⟨(contDiffAt_const.add ((contDiffAt_arg_slitPlane hneg_slit).comp z₀
          (contDiff_neg.contDiffAt (x := z₀)))).comp w₀ hφ_cd.contDiffAt, ?_, ?_, ?_⟩
      · filter_upwards [hopen] with w hw
        have hws : -(polarComplex e₁ w) ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hw]))
        refine (((hasFDerivAt_arg_slitPlane hws).comp w (hφ_fd w).neg).const_add
          Real.pi).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        simp only [ContinuousLinearMap.comp_apply, neg_apply, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.id_apply, Complex.imCLM_apply, inv_neg, neg_smul, map_neg, neg_neg]
        exact im_inv_polarComplex he₁ w v
      · filter_upwards [hopen] with w hw
        have heq := polarAngle_eq_pi_add_arg_neg_of_re_neg hw
        exact ⟨fun θ₀ ↦ by rw [polarAngle_def, heq]; rfl,
          fun θ₀ ↦ by rw [polarAngle_def, heq]; rfl⟩
      · intro _; filter_upwards [hopen] with w hw; exact polarAngle_eq_pi_add_arg_neg_of_re_neg hw
  · have hopen : {w | (polarComplex e₁ w).im < 0} ∈ 𝓝 w₀ :=
      (isOpen_lt (Complex.continuous_im.comp hφ_cd.continuous) continuous_const).mem_nhds him_neg
    have hfn : sectorAngle e₁ w₀ = (fun z ↦ Complex.arg z + 2 * Real.pi) ∘ polarComplex e₁ :=
      funext fun w ↦ by
        dsimp [sectorAngle]
        rw [ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_left_iff.mpr fun h ↦ absurd him_neg h]
    rw [hfn]
    refine ⟨((contDiffAt_arg_slitPlane (Complex.mem_slitPlane_iff.mpr
        (Or.inr him_neg.ne))).add contDiffAt_const).comp w₀ hφ_cd.contDiffAt,
      Filter.eventually_of_mem hopen fun w hw ↦
        (hderiv_slit w (Complex.mem_slitPlane_iff.mpr (Or.inr hw.ne))).add_const _,
      Filter.eventually_of_mem hopen fun w _ ↦
        ⟨fun θ₀ ↦ (hProfile_polarAngle_eq_arg θ₀ e₁ w).trans (hProfile_periodic θ₀ _).symm,
         fun θ₀ ↦ (hProfileDeriv_polarAngle_eq_arg θ₀ e₁ w).trans
           (hProfileDeriv_periodic θ₀ _).symm⟩,
      fun _ ↦ Filter.eventually_of_mem hopen fun w hw ↦ by
        rw [polarAngle_def]; simp [(Complex.arg_neg_iff.mpr hw).not_ge]⟩

private lemma hasGradientAt_polarPotential (z₀ : EuclideanSpace ℝ (Fin 2))
    {e₁ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1) {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi)
    (ξ₀ : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (polarPotential z₀ e₁ θ₀) (polarGrad z₀ e₁ θ₀ ξ₀) ξ₀ := by
  by_cases hξ₀ : ξ₀ = z₀
  · rw [show polarGrad z₀ e₁ θ₀ ξ₀ = 0 by simp [polarGrad, hξ₀, rot90_zero_eq],
      hasGradientAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) (mul_pos two_pos hc)]
      with h hh
    rw [mem_ball_zero_iff] at hh
    rw [hξ₀, polarPotential_origin, sub_zero, inner_zero_left, sub_zero, Real.norm_eq_abs,
      polarPotential_def, add_sub_cancel_left, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), abs_sq]
    nlinarith [abs_hProfile_le_one θ₀ (polarAngle e₁ h), norm_nonneg h]
  · let w₀ := ξ₀ - z₀
    have hw₀ : w₀ ≠ 0 := sub_ne_zero.mpr hξ₀
    obtain ⟨_, hsa_fd, hsa_prof, _⟩ := sectorAngle_properties he₁ hw₀
    let θf : EuclideanSpace ℝ (Fin 2) → ℝ := (sectorAngle e₁ w₀) ∘ fun ξ ↦ ξ - z₀
    have hθf_fd : HasFDerivAt θf ((‖w₀‖ ^ 2)⁻¹ • innerSL ℝ (rot90 w₀)) ξ₀ :=
      (hsa_fd.self_of_nhds.comp ξ₀ ((hasFDerivAt_id ξ₀).sub_const z₀)).congr_fderiv (by ext v; simp)
    have hsub : Tendsto (fun ξ ↦ ξ - z₀) (𝓝 ξ₀) (𝓝 w₀) :=
      (continuous_id.sub continuous_const).continuousAt
    have hns_fd : HasFDerivAt (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖ξ - z₀‖ ^ 2)
        ((2 : ℝ) • toDual ℝ (EuclideanSpace ℝ (Fin 2)) w₀) ξ₀ :=
      (((hasFDerivAt_id (𝕜 := ℝ) ξ₀).sub_const z₀).norm_sq).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by
          simp only [id_eq, map_sub, ContinuousLinearMap.comp_id, smul_apply, sub_apply,
            coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat, toDual_apply_apply]
          dsimp [w₀]; rw [inner_sub_left])
    have hh_fd := (hasDerivAt_hProfile hθ (θf ξ₀)).comp_hasFDerivAt ξ₀ hθf_fd
    have hF_fd : HasFDerivAt (fun ξ ↦ (1 / 2 : ℝ) * hProfile θ₀ (θf ξ) * ‖ξ - z₀‖ ^ 2)
        (toDual ℝ (EuclideanSpace ℝ (Fin 2)) (polarGrad z₀ e₁ θ₀ ξ₀)) ξ₀ := by
      refine ((hh_fd.const_mul (1 / 2 : ℝ)).mul hns_fd).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      have hself := hsa_prof.self_of_nhds
      have hnw : ‖w₀‖ ≠ 0 := norm_ne_zero_iff.mpr hw₀
      simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, toDual_apply_apply,
        polarGrad, inner_add_left, real_inner_smul_left, Function.comp_apply]
      change _ = hProfile θ₀ (polarAngle e₁ w₀) * ⟪w₀, v⟫ +
        ((1 / 2 : ℝ) * hProfileDeriv θ₀ (polarAngle e₁ w₀)) * ⟪rot90 w₀, v⟫
      dsimp [θf]; rw [← hself.1 θ₀, ← hself.2 θ₀, show ‖ξ₀ - z₀‖ ^ 2 = ‖w₀‖ ^ 2 from rfl]
      field_simp [hnw]
    rw [hasGradientAt_iff_hasFDerivAt]
    exact hF_fd.congr_of_eventuallyEq (by
      filter_upwards [hsub.eventually hsa_prof] with ξ hξ
      dsimp [θf]; rw [polarPotential_def, hξ.1 θ₀])

private lemma continuous_polarGrad (z₀ : EuclideanSpace ℝ (Fin 2))
    {e₁ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1) {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) :
    Continuous (polarGrad z₀ e₁ θ₀) := by
  rw [continuous_iff_continuousAt]; intro ξ₀
  by_cases hξ₀ : ξ₀ = z₀
  · rw [Metric.continuousAt_iff]; intro ε hε
    let C : ℝ := 1 + polarAlpha θ₀; have hC : 0 < C := by linarith [polarAlpha_pos hθ]
    refine ⟨ε / C, div_pos hε hC, fun ξ hξ ↦ ?_⟩
    rw [show polarGrad z₀ e₁ θ₀ ξ₀ = 0 by simp [polarGrad, hξ₀, rot90_zero_eq], dist_zero_right]
    have h1 : ‖hProfile θ₀ (polarAngle e₁ (ξ - z₀)) • (ξ - z₀)‖ ≤ 1 * ‖ξ - z₀‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_hProfile_le_one _ _) (norm_nonneg _)
    have h2 : ‖((1 / 2 : ℝ) * hProfileDeriv θ₀ (polarAngle e₁ (ξ - z₀))) • rot90 (ξ - z₀)‖ ≤
        polarAlpha θ₀ * ‖ξ - z₀‖ := by
      rw [norm_smul, norm_rot90, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (by linarith [abs_hProfileDeriv_le hθ (polarAngle e₁ (ξ - z₀))]) (norm_nonneg _)
    rw [dist_eq_norm, hξ₀] at hξ
    exact ((norm_add_le _ _).trans (by dsimp [polarGrad, C]; linarith)).trans_lt
      ((mul_lt_mul_of_pos_left hξ hC).trans_eq (mul_div_cancel₀ ε hC.ne'))
  · obtain ⟨hcd, _, hev, _⟩ := sectorAngle_properties he₁ (sub_ne_zero.mpr hξ₀)
    have hsub : ContinuousAt (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ - z₀) ξ₀ :=
      continuousAt_id.sub continuousAt_const
    have hθf : ContinuousAt ((sectorAngle e₁ (ξ₀ - z₀)) ∘ fun ξ ↦ ξ - z₀) ξ₀ :=
      ContinuousAt.comp (f := fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ - z₀) hcd.continuousAt hsub
    exact ((((contDiff_one_hProfile hθ).continuous.continuousAt.comp hθf).smul hsub).add
      ((continuousAt_const.mul ((continuous_hProfileDeriv hθ).continuousAt.comp hθf)).smul
        (rot90CLM.continuous.continuousAt.comp hsub))).congr
      (by filter_upwards [hsub.eventually hev] with ξ hξ
          dsimp [polarGrad]; rw [hξ.1 θ₀, hξ.2 θ₀]; rfl)

theorem contDiff_one_polarPotential (z₀ : EuclideanSpace ℝ (Fin 2))
    {e₁ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1) {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) :
    ContDiff ℝ 1 (polarPotential z₀ e₁ θ₀) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun ξ ↦ (hasGradientAt_polarPotential z₀ he₁ hθ ξ).differentiableAt, ?_⟩
  rw [show fderiv ℝ (polarPotential z₀ e₁ θ₀) =
      (toDual ℝ (EuclideanSpace ℝ (Fin 2))) ∘ (polarGrad z₀ e₁ θ₀) from funext fun ξ ↦ by
    rw [Function.comp_apply,
      (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_polarPotential z₀ he₁ hθ ξ)).fderiv]]
  exact (toDual ℝ (EuclideanSpace ℝ (Fin 2))).continuous.comp (continuous_polarGrad z₀ he₁ hθ)

theorem gradient_polarPotential (z₀ : EuclideanSpace ℝ (Fin 2))
    {e₁ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1) {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) :
    gradient (polarPotential z₀ e₁ θ₀) = polarGrad z₀ e₁ θ₀ :=
  funext fun ξ ↦ (hasGradientAt_polarPotential z₀ he₁ hθ ξ).gradient

lemma gradient_polarPotential_ray_zero (z₀ : EuclideanSpace ℝ (Fin 2))
    {e₁ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1) {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi)
    {t : ℝ} (ht : 0 ≤ t) :
    gradient (polarPotential z₀ e₁ θ₀) (z₀ + t • e₁) = (z₀ + t • e₁) - z₀ := by
  rw [gradient_polarPotential z₀ he₁ hθ]; dsimp [polarGrad]
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [rot90_zero_eq]
  · have harg : polarAngle e₁ ((z₀ + t • e₁) - z₀) = 0 := by
      rw [add_sub_cancel_left]; simpa using polarAngle_smul_add he₁ hpos le_rfl Real.two_pi_pos
    rw [harg, hProfile_zero hθ, hProfileDeriv_zero hθ]; simp

lemma gradient_polarPotential_ray_theta0 (z₀ : EuclideanSpace ℝ (Fin 2))
    {e₁ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1) {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi)
    {t : ℝ} (ht : 0 ≤ t) :
    gradient (polarPotential z₀ e₁ θ₀) (z₀ + t • (Real.cos θ₀ • e₁ + Real.sin θ₀ • rot90 e₁)) =
      -((z₀ + t • (Real.cos θ₀ • e₁ + Real.sin θ₀ • rot90 e₁)) - z₀) := by
  rw [gradient_polarPotential z₀ he₁ hθ]; dsimp [polarGrad]
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [rot90_zero_eq]
  · have harg : polarAngle e₁ ((z₀ + t • (Real.cos θ₀ • e₁ + Real.sin θ₀ • rot90 e₁)) - z₀) =
        θ₀ := by
      rw [add_sub_cancel_left]
      exact polarAngle_smul_add he₁ hpos hθ.1.le (hθ.2.trans_lt (by linarith [Real.pi_pos]))
    rw [harg, hProfile_theta0 hθ, hProfileDeriv_theta0 hθ]; module

private noncomputable def sectorDerivMap (e_r : EuclideanSpace ℝ (Fin 2)) (s k φ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let e_θ := rot90 e_r
  (Real.cos φ) • ((innerSL ℝ e_r).smulRight e_r) +
    (s * k * Real.sin φ) • ((innerSL ℝ e_θ).smulRight e_r + (innerSL ℝ e_r).smulRight e_θ) +
    ((1 - 2 * k ^ 2) * Real.cos φ) • ((innerSL ℝ e_θ).smulRight e_θ)

private lemma sectorDerivMap_norm_sq {e_r : EuclideanSpace ℝ (Fin 2)} (her : ‖e_r‖ = 1)
    (s k φ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖sectorDerivMap e_r s k φ v‖ ^ 2 =
      (Real.cos φ * ⟪e_r, v⟫ + s * k * Real.sin φ * ⟪rot90 e_r, v⟫) ^ 2 +
      (s * k * Real.sin φ * ⟪e_r, v⟫ + (1 - 2 * k ^ 2) * Real.cos φ * ⟪rot90 e_r, v⟫) ^ 2 := by
  have hval : sectorDerivMap e_r s k φ v =
      (Real.cos φ * ⟪e_r, v⟫ + s * k * Real.sin φ * ⟪rot90 e_r, v⟫) • e_r +
        (s * k * Real.sin φ * ⟪e_r, v⟫ + (1 - 2 * k ^ 2) * Real.cos φ * ⟪rot90 e_r, v⟫) •
          rot90 e_r := by
    dsimp [sectorDerivMap]; simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_add, smul_smul]; module
  rw [hval, norm_add_sq_real, norm_smul, norm_smul, her, norm_rot90, her, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right, inner_self_rot90, mul_zero, mul_zero, mul_zero, add_zero]

private lemma sectorDerivMap_opNorm_le_general {e_r : EuclideanSpace ℝ (Fin 2)} (her : ‖e_r‖ = 1)
    {s : ℝ} (hs : s ^ 2 = 1) (k φ : ℝ) (hk : 0 ≤ k) :
    ‖sectorDerivMap e_r s k φ‖ ≤ 2 + 2 * k + 2 * k ^ 2 := by
  have hs1 : |s| = 1 := by rw [← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]
  have hnr : ‖(innerSL ℝ e_r).smulRight e_r‖ = 1 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, her, mul_one]
  have hnrθ : ‖(innerSL ℝ (rot90 e_r)).smulRight e_r‖ = 1 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, norm_rot90, her, mul_one]
  have hrθn : ‖(innerSL ℝ e_r).smulRight (rot90 e_r)‖ = 1 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, norm_rot90, her, mul_one]
  have hnθ : ‖(innerSL ℝ (rot90 e_r)).smulRight (rot90 e_r)‖ = 1 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, norm_rot90, her, mul_one]
  have h1 : ‖Real.cos φ • ((innerSL ℝ e_r).smulRight e_r)‖ ≤ 1 := by
    rw [norm_smul, hnr, mul_one, Real.norm_eq_abs]; exact Real.abs_cos_le_one φ
  have h2 : ‖(s * k * Real.sin φ) •
      ((innerSL ℝ (rot90 e_r)).smulRight e_r + (innerSL ℝ e_r).smulRight (rot90 e_r))‖ ≤
      2 * k := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, hs1, one_mul, abs_of_nonneg hk, mul_assoc]
    calc k * (|Real.sin φ| * ‖(innerSL ℝ (rot90 e_r)).smulRight e_r +
            (innerSL ℝ e_r).smulRight (rot90 e_r)‖)
        ≤ k * (1 * (1 + 1)) := by
          gcongr
          · exact Real.abs_sin_le_one φ
          · exact (norm_add_le _ _).trans (by rw [hnrθ, hrθn])
      _ = 2 * k := by ring
  have h3 : ‖((1 - 2 * k ^ 2) * Real.cos φ) • ((innerSL ℝ (rot90 e_r)).smulRight (rot90 e_r))‖ ≤
      1 + 2 * k ^ 2 := by
    rw [norm_smul, hnθ, mul_one, Real.norm_eq_abs, abs_mul]
    calc |1 - 2 * k ^ 2| * |Real.cos φ| ≤ (1 + 2 * k ^ 2) * 1 := by
          gcongr
          · exact (abs_sub _ _).trans (by rw [abs_one, abs_mul, abs_of_pos two_pos, abs_sq])
          · exact Real.abs_cos_le_one φ
      _ = 1 + 2 * k ^ 2 := mul_one _
  dsimp [sectorDerivMap]
  exact (norm_add_le _ _).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3).trans_eq (by ring))

private lemma sectorDerivMap_opNorm_le_one {e_r : EuclideanSpace ℝ (Fin 2)} (her : ‖e_r‖ = 1)
    {s : ℝ} (hs : s ^ 2 = 1) {k : ℝ} (hk1 : k ^ 2 ≤ 1) (φ : ℝ) :
    ‖sectorDerivMap e_r s k φ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_; rw [one_mul]
  have hc2 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq φ)
  have hdiff : ‖v‖ ^ 2 - ‖sectorDerivMap e_r s k φ v‖ ^ 2 =
      (1 - k ^ 2) * ((⟪e_r, v⟫ * Real.sin φ - 2 * s * k * ⟪rot90 e_r, v⟫ * Real.cos φ) ^ 2 +
        ⟪rot90 e_r, v⟫ ^ 2 * Real.sin φ ^ 2) := by
    rw [sectorDerivMap_norm_sq her s k φ v, orthonorm_norm_sq e_r her v]
    ring_nf; rw [hs, hc2]; ring
  nlinarith [sub_nonneg.mpr hk1, norm_nonneg (sectorDerivMap e_r s k φ v), norm_nonneg v,
    sq_nonneg (⟪e_r, v⟫ * Real.sin φ - 2 * s * k * ⟪rot90 e_r, v⟫ * Real.cos φ),
    mul_nonneg (sq_nonneg ⟪rot90 e_r, v⟫) (sq_nonneg (Real.sin φ))]

private lemma sectorDerivMap_opNorm_ge_of_gt_one {e_r : EuclideanSpace ℝ (Fin 2)} (her : ‖e_r‖ = 1)
    {s : ℝ} (hs : s ^ 2 = 1) {k : ℝ} (hk : 1 < k) (φ : ℝ) :
    k ≤ ‖sectorDerivMap e_r s k φ‖ := by
  let v := rot90 e_r
  have hv_norm : ‖v‖ = 1 := by rw [norm_rot90, her]
  have hsq : k ^ 2 ≤ ‖sectorDerivMap e_r s k φ v‖ ^ 2 := by
    rw [sectorDerivMap_norm_sq her s k φ v, inner_self_rot90 e_r,
      show ⟪rot90 e_r, v⟫ = 1 by rw [inner_rot90_rot90, real_inner_self_eq_norm_sq, her, one_pow]]
    simp only [mul_zero, zero_add, mul_one]
    rw [show (s * k * Real.sin φ) ^ 2 = k ^ 2 * Real.sin φ ^ 2 by
      calc _ = s ^ 2 * k ^ 2 * Real.sin φ ^ 2 := by ring
        _ = _ := by rw [hs, one_mul]]
    nlinarith [Real.sin_sq_add_cos_sq φ, mul_pos (show 0 < k ^ 2 - 1 by nlinarith)
      (show 0 < 4 * k ^ 2 - 1 by nlinarith), sq_nonneg (Real.cos φ)]
  have hle : ‖sectorDerivMap e_r s k φ v‖ ≤ ‖sectorDerivMap e_r s k φ‖ := by
    simpa [hv_norm] using ContinuousLinearMap.le_opNorm (sectorDerivMap e_r s k φ) v
  nlinarith [norm_nonneg (sectorDerivMap e_r s k φ v), norm_nonneg (sectorDerivMap e_r s k φ)]

private lemma continuous_polarAngle_of_ne_zero {e₁ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1)
    {w₀ : EuclideanSpace ℝ (Fin 2)} (hw₀ : w₀ ≠ 0) (h0 : polarAngle e₁ w₀ ≠ 0) :
    ContinuousAt (polarAngle e₁) w₀ :=
  let ⟨hcd, _, _, hev⟩ := sectorAngle_properties he₁ hw₀
  hcd.continuousAt.congr (EventuallyEq.symm (hev h0))

lemma isOpen_sectorV1 (z₀ : EuclideanSpace ℝ (Fin 2)) {e₁ : EuclideanSpace ℝ (Fin 2)}
    (he₁ : ‖e₁‖ = 1) (θ₀ : ℝ) : IsOpen (sectorV1 z₀ e₁ θ₀) := by
  rw [isOpen_iff_mem_nhds]; intro ξ₀ ⟨hξ₀, h0, hlt⟩
  have hc : ContinuousAt (polarAngle e₁ ∘ fun ξ ↦ ξ - z₀) ξ₀ :=
    ContinuousAt.comp (f := fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ - z₀)
      (continuous_polarAngle_of_ne_zero he₁ (sub_ne_zero.mpr hξ₀) h0.ne')
      (continuousAt_id.sub continuousAt_const)
  filter_upwards [isOpen_ne.mem_nhds hξ₀, hc.eventually (lt_mem_nhds h0),
    hc.eventually (gt_mem_nhds hlt)] with ξ h1 h2 h3 using ⟨h1, h2, h3⟩

lemma isOpen_sectorV2 (z₀ : EuclideanSpace ℝ (Fin 2)) {e₁ : EuclideanSpace ℝ (Fin 2)}
    (he₁ : ‖e₁‖ = 1) {θ₀ : ℝ} (hθ0 : 0 ≤ θ₀) : IsOpen (sectorV2 z₀ e₁ θ₀) := by
  rw [isOpen_iff_mem_nhds]; intro ξ₀ ⟨hξ₀, hgt⟩
  have hc : ContinuousAt (polarAngle e₁ ∘ fun ξ ↦ ξ - z₀) ξ₀ :=
    ContinuousAt.comp (f := fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ - z₀)
      (continuous_polarAngle_of_ne_zero he₁ (sub_ne_zero.mpr hξ₀) (hθ0.trans_lt hgt).ne')
      (continuousAt_id.sub continuousAt_const)
  filter_upwards [isOpen_ne.mem_nhds hξ₀, hc.eventually (lt_mem_nhds hgt)] with ξ h1 h2
  exact ⟨h1, h2⟩

lemma nonempty_sectorV1 (z₀ : EuclideanSpace ℝ (Fin 2)) {e₁ : EuclideanSpace ℝ (Fin 2)}
    (he₁ : ‖e₁‖ = 1) {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) : (sectorV1 z₀ e₁ θ₀).Nonempty := by
  let v := Real.cos (θ₀ / 2) • e₁ + Real.sin (θ₀ / 2) • rot90 e₁
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [show v = _ from rfl, norm_add_sq_real, norm_smul, norm_smul, he₁, norm_rot90, he₁,
        mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right, inner_self_rot90, mul_zero, mul_zero,
        mul_zero, add_zero, add_comm, Real.sin_sq_add_cos_sq]
    nlinarith [norm_nonneg v]
  refine ⟨z₀ + v, fun h ↦ by simpa [hv_norm] using congrArg (fun u ↦ ‖u - z₀‖) h, ?_⟩
  rw [add_sub_cancel_left]
  have hpa : polarAngle e₁ v = θ₀ / 2 := by
    simpa [v] using polarAngle_smul_add he₁ one_pos (by linarith [hθ.1])
      (by linarith [hθ.2, Real.pi_pos])
  rw [hpa]; exact ⟨by linarith [hθ.1], by linarith [hθ.1]⟩

private lemma sector_fderiv_grad_helper (z₀ : EuclideanSpace ℝ (Fin 2))
    {e₁ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1) {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi)
    {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ξ₀ ≠ z₀) (h0_ang : polarAngle e₁ (ξ₀ - z₀) ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU_open : IsOpen U) (hξU : ξ₀ ∈ U)
    {s k c₀ : ℝ} (hs : s ^ 2 = 1)
    (hh : ∀ ξ ∈ U, hProfile θ₀ (polarAngle e₁ (ξ - z₀)) =
      Real.cos (2 * k * (c₀ - s * polarAngle e₁ (ξ - z₀))))
    (hhd : ∀ ξ ∈ U, hProfileDeriv θ₀ (polarAngle e₁ (ξ - z₀)) =
      2 * s * k * Real.sin (2 * k * (c₀ - s * polarAngle e₁ (ξ - z₀)))) :
    ContDiffAt ℝ ∞ (polarPotential z₀ e₁ θ₀) ξ₀ ∧
      HasFDerivAt (gradient (polarPotential z₀ e₁ θ₀))
        (sectorDerivMap (‖ξ₀ - z₀‖⁻¹ • (ξ₀ - z₀)) s k
          (2 * k * (c₀ - s * polarAngle e₁ (ξ₀ - z₀)))) ξ₀ := by
  let w₀ := ξ₀ - z₀; have hw₀ : w₀ ≠ 0 := sub_ne_zero.mpr hξ₀
  obtain ⟨hsa_cd, hsa_fd, _, hsa_eq⟩ := sectorAngle_properties he₁ hw₀
  let θf : EuclideanSpace ℝ (Fin 2) → ℝ := (sectorAngle e₁ w₀) ∘ fun ξ ↦ ξ - z₀
  have hθf_eq : ∀ᶠ ξ in 𝓝 ξ₀, polarAngle e₁ (ξ - z₀) = θf ξ :=
    (continuous_id.sub continuous_const).continuousAt.eventually (hsa_eq h0_ang)
  have hθf_self : θf ξ₀ = polarAngle e₁ w₀ := hθf_eq.self_of_nhds.symm
  have hθf_fd : HasFDerivAt θf ((‖w₀‖ ^ 2)⁻¹ • innerSL ℝ (rot90 w₀)) ξ₀ :=
    (hsa_fd.self_of_nhds.comp ξ₀ ((hasFDerivAt_id ξ₀).sub_const z₀)).congr_fderiv (by ext v; simp)
  have hid_sub : HasFDerivAt (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ - z₀)
      (ContinuousLinearMap.id ℝ _) ξ₀ := (hasFDerivAt_id ξ₀).sub_const z₀
  have hns_cd : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖ξ - z₀‖ ^ 2) := by
    rw [show (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖ξ - z₀‖ ^ 2) = fun ξ ↦ ⟪ξ - z₀, ξ - z₀⟫ from
      funext fun ξ ↦ (real_inner_self_eq_norm_sq _).symm]
    exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
  let fcos : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun ξ ↦ (1 / 2 : ℝ) * Real.cos (2 * k * (c₀ - s * θf ξ))
  have hfcos_cd : ContDiffAt ℝ ∞ fcos ξ₀ := contDiffAt_const.mul
    ((contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_const.mul
      (hsa_cd.comp ξ₀ (contDiffAt_id.sub contDiffAt_const))))).cos)
  have hcd : ContDiffAt ℝ ∞ (polarPotential z₀ e₁ θ₀) ξ₀ :=
    (hfcos_cd.mul hns_cd.contDiffAt).congr_of_eventuallyEq
      (by filter_upwards [hU_open.mem_nhds hξU, hθf_eq] with ξ hξ hteq
          rw [polarPotential_def, hh ξ hξ, hteq])
  let φ₀ := 2 * k * (c₀ - s * polarAngle e₁ w₀)
  have hφ_fd : HasFDerivAt (fun ξ ↦ 2 * k * (c₀ - s * θf ξ))
      ((-2 * k * s) • ((‖w₀‖ ^ 2)⁻¹ • innerSL ℝ (rot90 w₀))) ξ₀ :=
    (((hθf_fd.const_mul s).const_sub c₀).const_mul (2 * k)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp only [smul_apply, neg_apply, smul_eq_mul]; ring)
  have hc_fd : HasFDerivAt (fun ξ ↦ Real.cos (2 * k * (c₀ - s * θf ξ)))
      ((2 * s * k * Real.sin φ₀) • ((‖w₀‖ ^ 2)⁻¹ • innerSL ℝ (rot90 w₀))) ξ₀ := by
    have h := hφ_fd.cos; rw [hθf_self] at h
    exact h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      dsimp [φ₀]; simp only [smul_apply, smul_eq_mul]; ring)
  have hd_fd : HasFDerivAt (fun ξ ↦ s * k * Real.sin (2 * k * (c₀ - s * θf ξ)))
      ((-2 * k ^ 2 * Real.cos φ₀) • ((‖w₀‖ ^ 2)⁻¹ • innerSL ℝ (rot90 w₀))) ξ₀ := by
    have h := (hφ_fd.sin).const_mul (s * k); rw [hθf_self] at h
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    dsimp [φ₀]; simp only [smul_apply, smul_eq_mul]
    rw [show s * k * (Real.cos (2 * k * (c₀ - s * polarAngle e₁ w₀)) *
        (-2 * k * s * ((‖w₀‖ ^ 2)⁻¹ * innerSL ℝ (rot90 w₀) v))) =
      (-2 * k ^ 2 * Real.cos (2 * k * (c₀ - s * polarAngle e₁ w₀)) *
        ((‖w₀‖ ^ 2)⁻¹ * innerSL ℝ (rot90 w₀) v)) * s ^ 2 by ring, hs, mul_one]
  let e_r := ‖w₀‖⁻¹ • w₀; have hnw_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
  have her : ‖e_r‖ = 1 := by
    dsimp [e_r]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnw_pos.le), inv_mul_cancel₀ hnw_pos.ne']
  have hw_eq : w₀ = ‖w₀‖ • e_r := by
    dsimp [e_r]; rw [smul_smul, mul_inv_cancel₀ hnw_pos.ne', one_smul]
  have hrot_eq : rot90 w₀ = ‖w₀‖ • rot90 e_r := by conv_lhs => rw [hw_eq, rot90_smul]
  have hfd_sum : HasFDerivAt (fun ξ ↦ Real.cos (2 * k * (c₀ - s * θf ξ)) • (ξ - z₀) +
        (s * k * Real.sin (2 * k * (c₀ - s * θf ξ))) • rot90 (ξ - z₀))
      (sectorDerivMap e_r s k φ₀) ξ₀ := by
    refine ((hc_fd.smul hid_sub).add
        (hd_fd.smul (rot90CLM.hasFDerivAt.comp ξ₀ hid_sub))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    have hv_dec := orthonorm_decomp e_r her v
    have hrot_v : rot90 v = ⟪e_r, v⟫ • rot90 e_r - ⟪rot90 e_r, v⟫ • e_r := by
      calc rot90 v = rot90 (⟪e_r, v⟫ • e_r + ⟪rot90 e_r, v⟫ • rot90 e_r) := congrArg rot90 hv_dec
        _ = ⟪e_r, v⟫ • rot90 e_r + ⟪rot90 e_r, v⟫ • rot90 (rot90 e_r) := by
              rw [rot90_add, rot90_smul]; congr 1; exact rot90_smul _ _
        _ = ⟪e_r, v⟫ • rot90 e_r - ⟪rot90 e_r, v⟫ • e_r := by rw [rot90_rot90]; module
    have hL : ((‖w₀‖ ^ 2)⁻¹ • innerSL ℝ (rot90 w₀)) v = ‖w₀‖⁻¹ * ⟪rot90 e_r, v⟫ := by
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, hrot_eq, real_inner_smul_left]
      field_simp [hnw_pos.ne']
    have hm1 : (2 * s * k * Real.sin φ₀ * (‖w₀‖⁻¹ * ⟪rot90 e_r, v⟫)) * ‖w₀‖ =
        2 * s * k * Real.sin φ₀ * ⟪rot90 e_r, v⟫ := by field_simp [hnw_pos.ne']
    have hm2 : (-2 * k ^ 2 * Real.cos φ₀ * (‖w₀‖⁻¹ * ⟪rot90 e_r, v⟫)) * ‖w₀‖ =
        -2 * k ^ 2 * Real.cos φ₀ * ⟪rot90 e_r, v⟫ := by field_simp [hnw_pos.ne']
    have hm1' : (2 * s * k * Real.sin φ₀ * (‖w₀‖⁻¹ * ⟪rot90 e_r, v⟫)) • w₀ =
        (2 * s * k * Real.sin φ₀ * ⟪rot90 e_r, v⟫) • e_r := by
      calc (2 * s * k * Real.sin φ₀ * (‖w₀‖⁻¹ * ⟪rot90 e_r, v⟫)) • w₀
          = (2 * s * k * Real.sin φ₀ * (‖w₀‖⁻¹ * ⟪rot90 e_r, v⟫)) • (‖w₀‖ • e_r) :=
              congrArg (_ • ·) hw_eq
        _ = (2 * s * k * Real.sin φ₀ * ⟪rot90 e_r, v⟫) • e_r := by rw [smul_smul, hm1]
    have hm2' : (-2 * k ^ 2 * Real.cos φ₀ * (‖w₀‖⁻¹ * ⟪rot90 e_r, v⟫)) • rot90 w₀ =
        (-2 * k ^ 2 * Real.cos φ₀ * ⟪rot90 e_r, v⟫) • rot90 e_r := by
      rw [hrot_eq, smul_smul, hm2]
    have h1 : Real.cos φ₀ • v =
        Real.cos φ₀ • (⟪e_r, v⟫ • e_r + ⟪rot90 e_r, v⟫ • rot90 e_r) :=
      congrArg (Real.cos φ₀ • ·) hv_dec
    have h2 : (s * k * Real.sin φ₀) • rot90 v =
        (s * k * Real.sin φ₀) • (⟪e_r, v⟫ • rot90 e_r - ⟪rot90 e_r, v⟫ • e_r) :=
      congrArg ((s * k * Real.sin φ₀) • ·) hrot_v
    dsimp [sectorDerivMap]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      rot90CLM_apply, hθf_self, hL]
    change (Real.cos φ₀ • v + (2 * s * k * Real.sin φ₀ * (‖w₀‖⁻¹ * ⟪rot90 e_r, v⟫)) • w₀) +
        ((s * k * Real.sin φ₀) • rot90 v +
          (-2 * k ^ 2 * Real.cos φ₀ * (‖w₀‖⁻¹ * ⟪rot90 e_r, v⟫)) • rot90 w₀) = _
    rw [hm1', hm2', h1, h2]; module
  exact ⟨hcd, hfd_sum.congr_of_eventuallyEq (by
    filter_upwards [hU_open.mem_nhds hξU, hθf_eq] with ξ hξ hteq
    rw [gradient_polarPotential z₀ he₁ hθ]; dsimp [polarGrad]
    rw [hh ξ hξ, hhd ξ hξ, hteq]; ring_nf)⟩

private lemma sector_contDiff_and_fderiv_grad (z₀ : EuclideanSpace ℝ (Fin 2))
    {e₁ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1) {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi)
    {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hsec : ξ₀ ∈ sectorV1 z₀ e₁ θ₀ ∪ sectorV2 z₀ e₁ θ₀) :
    ContDiffAt ℝ ∞ (polarPotential z₀ e₁ θ₀) ξ₀ ∧
      (ξ₀ ∈ sectorV1 z₀ e₁ θ₀ → HasFDerivAt (gradient (polarPotential z₀ e₁ θ₀))
        (sectorDerivMap (‖ξ₀ - z₀‖⁻¹ • (ξ₀ - z₀)) (-1) (polarAlpha θ₀)
          (2 * polarAlpha θ₀ * polarAngle e₁ (ξ₀ - z₀))) ξ₀) ∧
      (ξ₀ ∈ sectorV2 z₀ e₁ θ₀ → HasFDerivAt (gradient (polarPotential z₀ e₁ θ₀))
        (sectorDerivMap (‖ξ₀ - z₀‖⁻¹ • (ξ₀ - z₀)) 1 (polarBeta θ₀)
          (2 * polarBeta θ₀ * (2 * Real.pi - polarAngle e₁ (ξ₀ - z₀)))) ξ₀) := by
  rcases hsec with h1 | h2
  · obtain ⟨hcd, hfd⟩ := sector_fderiv_grad_helper z₀ he₁ hθ h1.1 h1.2.1.ne'
      (isOpen_sectorV1 z₀ he₁ θ₀) h1 (s := -1) (k := polarAlpha θ₀) (c₀ := 0) (by norm_num)
      (fun ξ hξ ↦ by rw [hProfile_eq_cos_alpha hξ.2.1.le hξ.2.2 hθ.2]; congr 1; ring)
      (fun ξ hξ ↦ by rw [hProfileDeriv_eq_alpha hξ.2.1.le hξ.2.2 hθ.2]; ring_nf)
    exact ⟨hcd, fun _ ↦ by simpa [sub_neg_eq_add, zero_add] using hfd,
      fun h2 ↦ False.elim (lt_asymm h1.2.2 h2.2)⟩
  · obtain ⟨hcd, hfd⟩ := sector_fderiv_grad_helper z₀ he₁ hθ h2.1 (hθ.1.trans h2.2).ne'
      (isOpen_sectorV2 z₀ he₁ hθ.1.le) h2 (s := 1) (k := polarBeta θ₀) (c₀ := 2 * Real.pi)
      (by norm_num)
      (fun ξ hξ ↦ by
        rw [hProfile_eq_cos_beta hθ.1.le hξ.2.le (polarAngle_lt_two_pi _ _)]; simp only [one_mul])
      (fun ξ hξ ↦ by
        rw [hProfileDeriv_eq_beta hθ.1.le hξ.2.le (polarAngle_lt_two_pi _ _)]
        simp only [one_mul]; ring)
    exact ⟨hcd, fun h1 ↦ False.elim (lt_asymm h1.2.2 h2.2), fun _ ↦ by simpa [one_mul] using hfd⟩

private lemma norm_sub_le_of_continuousOn_deriv_le_open {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g g' : ℝ → F} {a b M : ℝ} (hab : a ≤ b) (_hM : 0 ≤ M)
    (hc : ContinuousOn g (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt g (g' t) t ∧ ‖g' t‖ ≤ M) :
    ‖g b - g a‖ ≤ M * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  let ε : ℕ → ℝ := fun n ↦ (b - a) / ((n : ℝ) + 3)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ div_pos (sub_pos.mpr hlt) (by positivity)
  have hε_lt : ∀ n, a + ε n < b - ε n := fun n ↦ by
    have hd3 : ε n ≤ (b - a) / 3 := div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by positivity)
      (by linarith [show (0 : ℝ) ≤ n by positivity])
    linarith
  have hstep : ∀ n, ‖g (b - ε n) - g (a + ε n)‖ ≤ M * ((b - ε n) - (a + ε n)) := fun n ↦ by
    have h := (convex_Icc (a + ε n) (b - ε n)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := g')
      (fun t ht ↦
        (hd t ⟨by linarith [ht.1, hε_pos n], by linarith [ht.2, hε_pos n]⟩).1.hasDerivWithinAt)
      (fun t ht ↦ (hd t ⟨by linarith [ht.1, hε_pos n], by linarith [ht.2, hε_pos n]⟩).2)
      (left_mem_Icc.mpr (hε_lt n).le) (right_mem_Icc.mpr (hε_lt n).le)
    rwa [Real.norm_of_nonneg (sub_nonneg.mpr (hε_lt n).le)] at h
  have hlim_eps : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ha_t : Tendsto (fun n ↦ a + ε n) atTop (𝓝[Set.Icc a b] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add hlim_eps,
      Eventually.of_forall fun n ↦ ⟨by linarith [hε_pos n], by linarith [hε_lt n, hε_pos n]⟩⟩
  have hb_t : Tendsto (fun n ↦ b - ε n) atTop (𝓝[Set.Icc a b] b) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.sub hlim_eps,
      Eventually.of_forall fun n ↦ ⟨by linarith [hε_lt n, hε_pos n], by linarith [hε_pos n]⟩⟩
  have hlim_rhs : Tendsto (fun n ↦ M * ((b - ε n) - (a + ε n))) atTop (𝓝 (M * (b - a))) := by
    simpa using (tendsto_const_nhds (x := M)).mul
      (((tendsto_const_nhds (x := b)).sub hlim_eps).sub
        ((tendsto_const_nhds (x := a)).add hlim_eps))
  exact le_of_tendsto_of_tendsto'
    ((((hc b (right_mem_Icc.mpr hab)).tendsto.comp hb_t).sub
      ((hc a (left_mem_Icc.mpr hab)).tendsto.comp ha_t)).norm)
    hlim_rhs hstep

private lemma norm_sub_le_of_continuousOn_deriv_le_except_one {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g g' : ℝ → F} {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hc : ContinuousOn g (Set.Icc a b)) (t₁ : ℝ)
    (hd : ∀ t ∈ Set.Ioo a b, t ≠ t₁ → HasDerivAt g (g' t) t ∧ ‖g' t‖ ≤ M) :
    ‖g b - g a‖ ≤ M * (b - a) := by
  by_cases ht : t₁ ∈ Set.Ioo a b
  · have h1 := norm_sub_le_of_continuousOn_deriv_le_open ht.1.le hM
      (hc.mono (Set.Icc_subset_Icc le_rfl ht.2.le))
      fun t hti ↦ hd t ⟨hti.1, hti.2.trans ht.2⟩ hti.2.ne
    have h2 := norm_sub_le_of_continuousOn_deriv_le_open ht.2.le hM
      (hc.mono (Set.Icc_subset_Icc ht.1.le le_rfl))
      fun t hti ↦ hd t ⟨ht.1.trans hti.1, hti.2⟩ hti.1.ne'
    calc ‖g b - g a‖ = ‖(g b - g t₁) + (g t₁ - g a)‖ := by abel_nf
      _ ≤ ‖g b - g t₁‖ + ‖g t₁ - g a‖ := norm_add_le _ _
      _ ≤ M * (b - t₁) + M * (t₁ - a) := add_le_add h2 h1
      _ = M * (b - a) := by ring
  · exact norm_sub_le_of_continuousOn_deriv_le_open hab hM hc fun t hti ↦
      hd t hti fun h ↦ ht (h ▸ hti)

private lemma norm_sub_le_of_continuousOn_deriv_le_except_two {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g g' : ℝ → F} {M : ℝ} (hM : 0 ≤ M) (hc : ContinuousOn g (Set.Icc 0 1))
    (t₁ t₂ : ℝ) (hd : ∀ t ∈ Set.Ioo 0 1, t ≠ t₁ → t ≠ t₂ → HasDerivAt g (g' t) t ∧ ‖g' t‖ ≤ M) :
    ‖g 1 - g 0‖ ≤ M := by
  by_cases ht : t₂ ∈ Set.Ioo 0 1
  · have h1 := norm_sub_le_of_continuousOn_deriv_le_except_one ht.1.le hM
      (hc.mono (Set.Icc_subset_Icc le_rfl ht.2.le)) t₁
      fun t hti hne1 ↦ hd t ⟨hti.1, hti.2.trans ht.2⟩ hne1 hti.2.ne
    have h2 := norm_sub_le_of_continuousOn_deriv_le_except_one ht.2.le hM
      (hc.mono (Set.Icc_subset_Icc ht.1.le le_rfl)) t₁
      fun t hti hne1 ↦ hd t ⟨ht.1.trans hti.1, hti.2⟩ hne1 hti.1.ne'
    calc ‖g 1 - g 0‖ = ‖(g 1 - g t₂) + (g t₂ - g 0)‖ := by abel_nf
      _ ≤ ‖g 1 - g t₂‖ + ‖g t₂ - g 0‖ := norm_add_le _ _
      _ ≤ M * (1 - t₂) + M * (t₂ - 0) := add_le_add h2 h1
      _ = M := by ring
  · simpa using norm_sub_le_of_continuousOn_deriv_le_except_one zero_le_one hM hc t₁
      fun t hti hne1 ↦ hd t hti hne1 fun h ↦ ht (h ▸ hti)

private lemma det_ne_zero_of_linearIndependent {u v : EuclideanSpace ℝ (Fin 2)}
    (hlin : LinearIndependent ℝ ![u, v]) : u 0 * v 1 - u 1 * v 0 ≠ 0 := fun hdet ↦ by
  have h0 : ∀ k : Fin 2, u k = 0 := fun k ↦ neg_eq_zero.mp <|
    Fintype.linearIndependent_iff.mp hlin ![v k, -u k] (by
      rw [Fin.sum_univ_two]; ext i; fin_cases k <;> fin_cases i <;> simp <;> linarith) 1
  have hc := Fintype.linearIndependent_iff.mp hlin ![1, 0]
    (by simp [Fin.sum_univ_two, show u = 0 by ext i; fin_cases i <;> exact h0 _]) 0
  norm_num at hc

private lemma lipschitzWith_gradient_polarPotential_bound (z₀ : EuclideanSpace ℝ (Fin 2))
    {e₁ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1) {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi)
    {M : ℝ≥0}
    (hbd : ∀ ξ, ξ ∈ sectorV1 z₀ e₁ θ₀ ∪ sectorV2 z₀ e₁ θ₀ →
      ‖fderiv ℝ (gradient (polarPotential z₀ e₁ θ₀)) ξ‖ ≤ M) :
    LipschitzWith M (gradient (polarPotential z₀ e₁ θ₀)) := by
  let gradU := gradient (polarPotential z₀ e₁ θ₀)
  have hcont : Continuous gradU := by
    rw [show gradU = polarGrad z₀ e₁ θ₀ from gradient_polarPotential z₀ he₁ hθ]
    exact continuous_polarGrad z₀ he₁ hθ
  have hlin_bound : ∀ x y : EuclideanSpace ℝ (Fin 2),
      LinearIndependent ℝ ![x - z₀, y - z₀] → ‖gradU y - gradU x‖ ≤ (M : ℝ) * ‖y - x‖ := by
    intro x y hlin
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x + t • (y - x)
    let w : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ γ t - z₀
    have hw_lin : ∀ t, w t = (1 - t) • (x - z₀) + t • (y - z₀) := fun t ↦ by dsimp [w, γ]; module
    have hw_ne : ∀ t, w t ≠ 0 := fun t ht ↦ by
      rw [hw_lin] at ht
      have hc := Fintype.linearIndependent_iff.mp hlin ![1 - t, t]
        (by simpa [Fin.sum_univ_two] using ht)
      have h0 : 1 - t = 0 := hc 0
      have h1 : t = 0 := hc 1
      linarith
    have hroot : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
        ∃ t₀ : ℝ, ∀ t : ℝ, ⟪v, w t⟫ = 0 → t = t₀ := fun v hv ↦ by
      by_cases hab : ⟪v, y - z₀⟫ = ⟪v, x - z₀⟫
      · refine ⟨0, fun t ht ↦ False.elim ?_⟩
        rw [hw_lin, inner_add_right, real_inner_smul_right, real_inner_smul_right, hab] at ht
        have ha0 : v 0 * (x - z₀) 0 + v 1 * (x - z₀) 1 = 0 := by
          simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
            using (by linarith : ⟪v, x - z₀⟫ = 0)
        have hb0 : v 0 * (y - z₀) 0 + v 1 * (y - z₀) 1 = 0 := by
          simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
            using (by linarith : ⟪v, y - z₀⟫ = 0)
        have hdet := det_ne_zero_of_linearIndependent hlin
        have hv0 : v 0 = 0 := (mul_eq_zero.mp
          (by linear_combination (y - z₀) 1 * ha0 - (x - z₀) 1 * hb0)).resolve_right hdet
        have hv1 : v 1 = 0 := (mul_eq_zero.mp
          (by linear_combination -(y - z₀) 0 * ha0 + (x - z₀) 0 * hb0)).resolve_right hdet
        exact hv (by ext i; fin_cases i <;> assumption)
      · refine ⟨⟪v, x - z₀⟫ / (⟪v, x - z₀⟫ - ⟪v, y - z₀⟫), fun t ht ↦ ?_⟩
        rw [hw_lin, inner_add_right, real_inner_smul_right, real_inner_smul_right] at ht
        exact eq_div_of_mul_eq (sub_ne_zero.mpr (Ne.symm hab)) (by linarith)
    let e_θ₀ := Real.cos θ₀ • e₁ + Real.sin θ₀ • rot90 e₁
    have he_θ₀_ne : rot90 e_θ₀ ≠ 0 := fun h0 ↦ by
      have h1 : ‖rot90 e_θ₀‖ ^ 2 = 1 := by
        rw [norm_rot90, show e_θ₀ = _ from rfl, norm_add_sq_real, norm_smul, norm_smul, he₁,
          norm_rot90, he₁, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
          real_inner_smul_left, real_inner_smul_right, inner_self_rot90, mul_zero, mul_zero,
          mul_zero, add_zero, add_comm, Real.sin_sq_add_cos_sq]
      rw [h0, norm_zero, zero_pow two_ne_zero] at h1; norm_num at h1
    obtain ⟨t₁, ht₁⟩ := hroot (rot90 e₁) (fun h ↦ by
      have := norm_rot90 e₁; rw [h, norm_zero, he₁] at this; norm_num at this)
    obtain ⟨t₂, ht₂⟩ := hroot (rot90 e_θ₀) he_θ₀_ne
    have hγ_deriv : ∀ t, HasDerivAt γ (y - x) t := fun t ↦ by
      simpa [γ] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    simpa [γ] using norm_sub_le_of_continuousOn_deriv_le_except_two (g := gradU ∘ γ)
      (g' := fun t ↦ fderiv ℝ gradU (γ t) (y - x))
      (mul_nonneg M.coe_nonneg (norm_nonneg _))
      (hcont.comp (by fun_prop : Continuous γ)).continuousOn t₁ t₂ fun t _ hne1 hne2 ↦ by
        have hpa0 : polarAngle e₁ (w t) ≠ 0 :=
          fun h0 ↦ hne1 (ht₁ t (polarAngle_eq_zero_iff.mp h0).2)
        have hpaθ : polarAngle e₁ (w t) ≠ θ₀ := fun hθt ↦ hne2 (ht₂ t (by
          have hw_eq := eq_norm_smul_cos_add_sin he₁ (hw_ne t)
          rw [hθt, show Real.cos θ₀ • e₁ + Real.sin θ₀ • rot90 e₁ = e_θ₀ from rfl] at hw_eq
          rw [hw_eq, real_inner_smul_right, real_inner_comm, inner_self_rot90, mul_zero]))
        have hsec : γ t ∈ sectorV1 z₀ e₁ θ₀ ∪ sectorV2 z₀ e₁ θ₀ := by
          rcases lt_or_gt_of_ne hpaθ with hlt | hgt
          · exact Or.inl
              ⟨sub_ne_zero.mp (hw_ne t), lt_of_le_of_ne (polarAngle_nonneg _ _) hpa0.symm, hlt⟩
          · exact Or.inr ⟨sub_ne_zero.mp (hw_ne t), hgt⟩
        have hfd : HasFDerivAt gradU (fderiv ℝ gradU (γ t)) (γ t) := by
          rcases hsec with hs1 | hs2
          · have h := (sector_contDiff_and_fderiv_grad z₀ he₁ hθ (Or.inl hs1)).2.1 hs1
            rwa [h.fderiv]
          · have h := (sector_contDiff_and_fderiv_grad z₀ he₁ hθ (Or.inr hs2)).2.2 hs2
            rwa [h.fderiv]
        exact ⟨hfd.comp_hasDerivAt t (hγ_deriv t), (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hbd (γ t) hsec) (norm_nonneg _))⟩
  have hne_z₀ : ∀ x y : EuclideanSpace ℝ (Fin 2), x ≠ z₀ →
      ‖gradU y - gradU x‖ ≤ (M : ℝ) * ‖y - x‖ := fun x y hxz ↦ by
    by_cases hlin : LinearIndependent ℝ ![x - z₀, y - z₀]
    · exact hlin_bound x y hlin
    · have hdet : (x - z₀) 0 * (y - z₀) 1 - (x - z₀) 1 * (y - z₀) 0 = 0 := by
        by_contra hne; exact hlin (TwoPointConfig.linearIndependent_of_det_ne_zero hne)
      let yₙ : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ y + (((n : ℝ) + 1)⁻¹) • rot90 (x - z₀)
      have hstep : ∀ n : ℕ, ‖gradU (yₙ n) - gradU x‖ ≤ (M : ℝ) * ‖yₙ n - x‖ := fun n ↦ by
        refine hlin_bound x (yₙ n) (TwoPointConfig.linearIndependent_of_det_ne_zero ?_)
        have hnsq : (x - z₀) 0 ^ 2 + (x - z₀) 1 ^ 2 = ‖x - z₀‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have hy0 : (yₙ n - z₀) 0 = (y - z₀) 0 - ((n : ℝ) + 1)⁻¹ * (x - z₀) 1 := by
          dsimp [yₙ]; simp; ring
        have hy1 : (yₙ n - z₀) 1 = (y - z₀) 1 + ((n : ℝ) + 1)⁻¹ * (x - z₀) 0 := by
          dsimp [yₙ]; rw [add_sub_right_comm]
        have hd_eq : (x - z₀) 0 * (yₙ n - z₀) 1 - (x - z₀) 1 * (yₙ n - z₀) 0 =
            ((n : ℝ) + 1)⁻¹ * ‖x - z₀‖ ^ 2 := by
          rw [hy0, hy1]; linear_combination hdet + ((n : ℝ) + 1)⁻¹ * hnsq
        rw [hd_eq]
        exact mul_ne_zero (by positivity)
          (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxz)))
      have hy_tend : Tendsto yₙ atTop (𝓝 y) := by
        simpa [yₙ] using (tendsto_const_nhds (x := y)).add ((tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).smul_const
          (rot90 (x - z₀)))
      exact le_of_tendsto_of_tendsto'
        ((hcont.continuousAt.tendsto.comp hy_tend).sub tendsto_const_nhds).norm
        ((tendsto_const_nhds (x := (M : ℝ))).mul (hy_tend.sub tendsto_const_nhds).norm) hstep
  dsimp only [gradU] at hne_z₀
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_; rw [dist_eq_norm, dist_eq_norm]
  by_cases hxz : x = z₀
  · by_cases hyz : y = z₀
    · simp [hxz, hyz]
    · exact hne_z₀ y x hyz
  · rw [norm_sub_rev (gradient _ x) (gradient _ y), norm_sub_rev x y]
    exact hne_z₀ x y hxz

theorem lipschitzWith_gradient_polarPotential (z₀ : EuclideanSpace ℝ (Fin 2))
    {e₁ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1) {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) :
    ∃ L : ℝ≥0, LipschitzWith L (gradient (polarPotential z₀ e₁ θ₀)) := by
  let k := polarAlpha θ₀; let L₀ : ℝ := 2 + 2 * k + 2 * k ^ 2
  have hb_le : polarBeta θ₀ ≤ k := (eq_or_lt_of_le hθ.2).elim
    (fun h ↦ ((polarBeta_eq_polarAlpha_iff hθ).mpr h).le)
    fun h ↦ (polarBeta_lt_polarAlpha hθ.1 h).le
  refine ⟨Real.toNNReal L₀, lipschitzWith_gradient_polarPotential_bound z₀ he₁ hθ fun ξ hsec ↦ ?_⟩
  have hnw : ‖‖ξ - z₀‖⁻¹ • (ξ - z₀)‖ = 1 := by
    have hn : 0 < ‖ξ - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hsec.elim (·.1) (·.1)))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hcd := sector_contDiff_and_fderiv_grad z₀ he₁ hθ hsec
  rw [Real.coe_toNNReal L₀ (by dsimp [L₀]; have := polarAlpha_pos hθ; positivity)]
  rcases hsec with h1 | h2
  · rw [(hcd.2.1 h1).fderiv]
    exact sectorDerivMap_opNorm_le_general hnw (by norm_num) _ _ (polarAlpha_pos hθ).le
  · rw [(hcd.2.2 h2).fderiv]
    refine (sectorDerivMap_opNorm_le_general hnw (by norm_num) _ _ (polarBeta_pos hθ).le).trans ?_
    dsimp [L₀, k]; nlinarith [polarBeta_pos hθ]

theorem memW2InftyLoc_polarPotential (z₀ : EuclideanSpace ℝ (Fin 2))
    {e₁ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1) {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) :
    MemW2InftyLoc (polarPotential z₀ e₁ θ₀) :=
  let ⟨_, hL⟩ := lipschitzWith_gradient_polarPotential z₀ he₁ hθ
  memW2InftyLoc_of_contDiff_one_lipschitz (contDiff_one_polarPotential z₀ he₁ hθ) hL

theorem hasOneLipGrad_polarPotential_iff (z₀ : EuclideanSpace ℝ (Fin 2))
    {e₁ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1) {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) :
    MeasureTheory.HasOneLipGrad (polarPotential z₀ e₁ θ₀) ↔ Real.pi / 2 ≤ θ₀ := by
  constructor
  · intro hu; by_contra hlt; push Not at hlt
    have ha_gt : 1 < polarAlpha θ₀ :=
      lt_of_not_ge ((polarAlpha_le_one_iff hθ).not.mpr (not_le.mpr hlt))
    obtain ⟨ξ, hξ⟩ := nonempty_sectorV1 z₀ he₁ hθ
    have hfd := (sector_contDiff_and_fderiv_grad z₀ he₁ hθ (Or.inl hξ)).2.1 hξ
    have hnw : ‖‖ξ - z₀‖⁻¹ • (ξ - z₀)‖ = 1 := by
      have hn : 0 < ‖ξ - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hξ.1)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    have hge := sectorDerivMap_opNorm_ge_of_gt_one hnw (s := -1) (by norm_num) ha_gt
      (2 * polarAlpha θ₀ * polarAngle e₁ (ξ - z₀))
    have hle : ‖fderiv ℝ (gradient (polarPotential z₀ e₁ θ₀)) ξ‖ ≤ 1 := by
      simpa using norm_fderiv_le_of_lipschitz ℝ (MeasureTheory.hasOneLipGrad_iff.mp hu).2 (x₀ := ξ)
    rw [hfd.fderiv] at hle; linarith
  · intro hpi2
    have ha1 : polarAlpha θ₀ ≤ 1 := (polarAlpha_le_one_iff hθ).mpr hpi2
    have hb1 : polarBeta θ₀ ≤ 1 := polarBeta_le_one hθ
    refine MeasureTheory.hasOneLipGrad_iff.mpr ⟨contDiff_one_polarPotential z₀ he₁ hθ,
      lipschitzWith_gradient_polarPotential_bound z₀ he₁ hθ fun ξ hsec ↦ ?_⟩
    have hnw : ‖‖ξ - z₀‖⁻¹ • (ξ - z₀)‖ = 1 := by
      have hn : 0 < ‖ξ - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hsec.elim (·.1) (·.1)))
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    have hcd := sector_contDiff_and_fderiv_grad z₀ he₁ hθ hsec
    rcases hsec with h1 | h2
    · rw [(hcd.2.1 h1).fderiv, NNReal.coe_one]
      exact sectorDerivMap_opNorm_le_one hnw (s := -1) (by norm_num)
        (by nlinarith [polarAlpha_pos hθ]) _
    · rw [(hcd.2.2 h2).fderiv, NNReal.coe_one]
      exact sectorDerivMap_opNorm_le_one hnw (s := 1) (by norm_num)
        (by nlinarith [polarBeta_pos hθ]) _

theorem ae_hessianMatrix_mem_Icc_polarPotential_iff (z₀ : EuclideanSpace ℝ (Fin 2))
    {e₁ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1) {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) :
    (∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
        hessianMatrix (polarPotential z₀ e₁ θ₀) ξ ∈
          Set.Icc (-1 : Matrix (Fin 2) (Fin 2) ℝ) 1) ↔ Real.pi / 2 ≤ θ₀ := by
  constructor
  · intro hae; by_contra hlt; push Not at hlt
    have ha_gt : 1 < polarAlpha θ₀ :=
      lt_of_not_ge ((polarAlpha_le_one_iff hθ).not.mpr (not_le.mpr hlt))
    have hpos : (volume : Measure (EuclideanSpace ℝ (Fin 2))) (sectorV1 z₀ e₁ θ₀) ≠ 0 :=
      ((isOpen_sectorV1 z₀ he₁ θ₀).measure_pos volume (nonempty_sectorV1 z₀ he₁ hθ)).ne'
    have hex : ∃ ξ ∈ sectorV1 z₀ e₁ θ₀,
        hessianMatrix (polarPotential z₀ e₁ θ₀) ξ ∈ Set.Icc (-1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
      by_contra hnone; push Not at hnone
      exact hpos (measure_mono_null (fun ξ h ↦ hnone ξ h) (ae_iff.mp hae))
    obtain ⟨ξ, hξ, hmem⟩ := hex
    have hfd := (sector_contDiff_and_fderiv_grad z₀ he₁ hθ (Or.inl hξ)).2.1 hξ
    have hnorm1 : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        (hessianMatrix (polarPotential z₀ e₁ θ₀) ξ)‖ ≤ 1 := by
      simpa [spectralSymmNorm_apply] using
        (isSymm_and_spectralSymmNorm_le_one_iff_mem_Icc.mpr hmem).2
    rw [toEuclideanCLM_hessianMatrix_eq_fderiv_gradient hfd.differentiableAt, hfd.fderiv] at hnorm1
    have hnw : ‖‖ξ - z₀‖⁻¹ • (ξ - z₀)‖ = 1 := by
      have hn : 0 < ‖ξ - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hξ.1)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    linarith [sectorDerivMap_opNorm_ge_of_gt_one hnw (s := -1) (by norm_num) ha_gt
      (2 * polarAlpha θ₀ * polarAngle e₁ (ξ - z₀))]
  · intro hpi2
    have hu := (hasOneLipGrad_polarPotential_iff z₀ he₁ hθ).mpr hpi2
    filter_upwards [(hasBoundedHessianNorm_iff.mp
        (hasBoundedHessianNorm_spectralSymmNorm_iff.mpr hu)).2.2,
      (hasWeakHessian_iff.mp (hasWeakHessian_of_hasOneLipGrad hu)).2.2.2] with ξ h1 h2
    exact isSymm_and_spectralSymmNorm_le_one_iff_mem_Icc.mp ⟨h2, h1⟩

private lemma hProfile_pi_lt_one {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) :
    hProfile θ₀ Real.pi < 1 := by
  rw [hProfile_eq_cos_beta hθ.1.le hθ.2 (by linarith [Real.pi_pos])]
  have h2pos : 0 < 2 * Real.pi - θ₀ := by linarith [hθ.2, Real.pi_pos]
  rw [show 2 * polarBeta θ₀ * (2 * Real.pi - Real.pi) = Real.pi * Real.pi / (2 * Real.pi - θ₀) by
    rw [polarBeta_eq_pi_div hθ]; field_simp [h2pos.ne']; ring]
  exact (Real.cos_neg_of_pi_div_two_lt_of_lt
    (by rw [lt_div_iff₀ h2pos]; nlinarith [Real.pi_pos, hθ.1])
    (by rw [div_lt_iff₀ h2pos]; nlinarith [Real.pi_pos, hθ.2])).trans zero_lt_one

private lemma deriv_deriv_quad (c : ℝ) {g : ℝ → ℝ} {t₀ : ℝ}
    (hev : g =ᶠ[𝓝 t₀] fun t ↦ (1 / 2 : ℝ) * c * t ^ 2) : deriv (deriv g) t₀ = c := by
  have hd1 : deriv g =ᶠ[𝓝 t₀] fun t ↦ c * t := hev.deriv.trans (Eventually.of_forall fun t ↦
    (((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * c)).congr_deriv (by ring)).deriv)
  rw [hd1.deriv.eq_of_nhds]
  exact (((hasDerivAt_id t₀).const_mul c).congr_deriv (by ring)).deriv

theorem not_contDiff_two_polarPotential (z₀ : EuclideanSpace ℝ (Fin 2))
    {e₁ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1) {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) :
    ¬ ContDiff ℝ 2 (polarPotential z₀ e₁ θ₀) := by
  intro hcd
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ z₀ + t • e₁
  have h2_cont : Continuous (deriv (deriv (polarPotential z₀ e₁ θ₀ ∘ γ))) := by
    simpa [iteratedDeriv_eq_iterate] using
      (hcd.comp (contDiff_const.add (contDiff_id.smul contDiff_const))).continuous_iteratedDeriv' 2
  have hpos_val : ∀ {t : ℝ}, 0 < t → deriv (deriv (polarPotential z₀ e₁ θ₀ ∘ γ)) t = 1 :=
    fun {t} ht ↦ deriv_deriv_quad 1 <| by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have harg : polarAngle e₁ (γ s - z₀) = 0 := by
        dsimp [γ]; rw [add_sub_cancel_left]
        simpa using polarAngle_smul_add he₁ hs le_rfl Real.two_pi_pos
      have hn : ‖γ s - z₀‖ = s := by
        dsimp [γ]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le, he₁, mul_one]
      change polarPotential z₀ e₁ θ₀ (γ s) = _
      rw [polarPotential_def, harg, hProfile_zero hθ, hn]
  have hneg_val : ∀ {t : ℝ}, t < 0 →
      deriv (deriv (polarPotential z₀ e₁ θ₀ ∘ γ)) t = hProfile θ₀ Real.pi :=
    fun {t} ht ↦ deriv_deriv_quad (hProfile θ₀ Real.pi) <| by
      filter_upwards [Iio_mem_nhds ht] with s hs
      have harg : polarAngle e₁ (γ s - z₀) = Real.pi := by
        dsimp [γ]; rw [add_sub_cancel_left, show s • e₁ =
          (-s) • (Real.cos Real.pi • e₁ + Real.sin Real.pi • rot90 e₁) by simp [neg_smul]]
        exact polarAngle_smul_add he₁ (neg_pos.mpr hs) Real.pi_pos.le (by linarith [Real.pi_pos])
      have hn : ‖γ s - z₀‖ ^ 2 = s ^ 2 := by
        dsimp [γ]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he₁, mul_one, sq_abs]
      change polarPotential z₀ e₁ θ₀ (γ s) = _; rw [polarPotential_def, harg, hn]
  have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htendN : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using htend.neg
  have hlim1 : deriv (deriv (polarPotential z₀ e₁ θ₀ ∘ γ)) 0 = 1 :=
    tendsto_nhds_unique (h2_cont.continuousAt.tendsto.comp htend)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hpos_val (by positivity)).symm))
  have hlim2 : deriv (deriv (polarPotential z₀ e₁ θ₀ ∘ γ)) 0 = hProfile θ₀ Real.pi :=
    tendsto_nhds_unique (h2_cont.continuousAt.tendsto.comp htendN)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦
        (hneg_val (neg_lt_zero.mpr (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)))).symm))
  linarith [hProfile_pi_lt_one hθ]

theorem contDiffOn_two_polarPotential_compl_singleton_iff (z₀ : EuclideanSpace ℝ (Fin 2))
    {e₁ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1) {θ₀ : ℝ} (hθ : θ₀ ∈ Set.Ioc 0 Real.pi) :
    ContDiffOn ℝ 2 (polarPotential z₀ e₁ θ₀) {z₀}ᶜ ↔ θ₀ = Real.pi := by
  constructor
  · intro hcd; by_contra hne
    have hθ_lt : θ₀ < Real.pi := lt_of_le_of_ne hθ.2 hne
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ z₀ + (Real.cos t • e₁ + Real.sin t • rot90 e₁)
    have hγ_cd : ContDiff ℝ 2 γ := contDiff_const.add
      ((Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const))
    have hcirc : ∀ t, ‖γ t - z₀‖ ^ 2 = 1 := fun t ↦ by
      dsimp [γ]; rw [add_sub_cancel_left, norm_add_sq_real, norm_smul, norm_smul, he₁, norm_rot90,
        he₁, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right, inner_self_rot90, mul_zero, mul_zero,
        mul_zero, add_zero, add_comm, Real.sin_sq_add_cos_sq]
    have hcomp : ContDiff ℝ 2 (polarPotential z₀ e₁ θ₀ ∘ γ) := contDiff_iff_contDiffAt.mpr fun t ↦
      (hcd.contDiffAt ((isClosed_singleton.isOpen_compl).mem_nhds fun ht ↦ by
        have hsq := hcirc t
        rw [Set.mem_singleton_iff.mp ht, sub_self, norm_zero, zero_pow two_ne_zero] at hsq
        norm_num at hsq)).comp t hγ_cd.contDiffAt
    have h2_cont : Continuous (deriv (deriv (polarPotential z₀ e₁ θ₀ ∘ γ))) := by
      simpa [iteratedDeriv_eq_iterate] using hcomp.continuous_iteratedDeriv' 2
    have hcos_d2 : ∀ (k t : ℝ),
        deriv (deriv fun s ↦ (1 / 2 : ℝ) * Real.cos (2 * k * s)) t =
          -2 * k ^ 2 * Real.cos (2 * k * t) := fun k t ↦ by
      rw [show deriv (fun s ↦ (1 / 2 : ℝ) * Real.cos (2 * k * s)) =
          fun s ↦ -k * Real.sin (2 * k * s) from funext fun s ↦
        ((((hasDerivAt_id s).const_mul (2 * k)).cos.const_mul (1 / 2 : ℝ)).congr_deriv
          (by simp; ring)).deriv]
      exact ((((hasDerivAt_id t).const_mul (2 * k)).sin.const_mul (-k)).congr_deriv
        (by simp; ring)).deriv
    have hpos_val : ∀ {t : ℝ}, t ∈ Set.Ioo 0 θ₀ →
        deriv (deriv (polarPotential z₀ e₁ θ₀ ∘ γ)) t =
          -2 * polarAlpha θ₀ ^ 2 * Real.cos (2 * polarAlpha θ₀ * t) := fun {t} ht ↦ by
      have hev : (polarPotential z₀ e₁ θ₀ ∘ γ) =ᶠ[𝓝 t]
          fun s ↦ (1 / 2 : ℝ) * Real.cos (2 * polarAlpha θ₀ * s) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        have hpa : polarAngle e₁ (γ s - z₀) = s := by
          dsimp [γ]; rw [add_sub_cancel_left]
          simpa using polarAngle_smul_add he₁ one_pos (θ := s) hs.1.le
            (hs.2.trans_le (hθ.2.trans (by linarith [Real.pi_pos])))
        change polarPotential z₀ e₁ θ₀ (γ s) = _
        rw [polarPotential_def, hpa, hProfile_eq_cos_alpha hs.1.le hs.2 hθ.2, hcirc s, mul_one]
      rw [hev.deriv.deriv.eq_of_nhds, hcos_d2]
    have hneg_val : ∀ {t : ℝ}, t ∈ Set.Ioo (-Real.pi) 0 →
        deriv (deriv (polarPotential z₀ e₁ θ₀ ∘ γ)) t =
          -2 * polarBeta θ₀ ^ 2 * Real.cos (2 * polarBeta θ₀ * t) := fun {t} ht ↦ by
      have hev : (polarPotential z₀ e₁ θ₀ ∘ γ) =ᶠ[𝓝 t]
          fun s ↦ (1 / 2 : ℝ) * Real.cos (2 * polarBeta θ₀ * s) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        have hpa : polarAngle e₁ (γ s - z₀) = s + 2 * Real.pi := by
          dsimp [γ]; rw [add_sub_cancel_left, ← Real.cos_add_two_pi s, ← Real.sin_add_two_pi s]
          simpa using polarAngle_smul_add he₁ one_pos (θ := s + 2 * Real.pi)
            (by linarith [hs.1, Real.pi_pos]) (by linarith [hs.2])
        change polarPotential z₀ e₁ θ₀ (γ s) = _
        rw [polarPotential_def, hpa,
          hProfile_eq_cos_beta hθ.1.le (by linarith [hs.1, hθ_lt]) (by linarith [hs.2]), hcirc s,
          mul_one, show 2 * polarBeta θ₀ * (2 * Real.pi - (s + 2 * Real.pi)) =
            -(2 * polarBeta θ₀ * s) by ring, Real.cos_neg]
      rw [hev.deriv.deriv.eq_of_nhds, hcos_d2]
    let seqPos : ℕ → ℝ := fun n ↦ min (θ₀ / 2) (((n : ℝ) + 1)⁻¹)
    let seqNeg : ℕ → ℝ := fun n ↦ -(min (Real.pi / 2) (((n : ℝ) + 1)⁻¹))
    have htend0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htendP : Tendsto seqPos atTop (𝓝 0) := by
      simpa [seqPos, min_eq_right (half_pos hθ.1).le] using
        (tendsto_const_nhds (x := θ₀ / 2)).min htend0
    have htendN : Tendsto seqNeg atTop (𝓝 0) := by
      simpa [seqNeg, min_eq_right (half_pos Real.pi_pos).le] using
        ((tendsto_const_nhds (x := Real.pi / 2)).min htend0).neg
    have hcontP : Continuous fun t : ℝ ↦
        -2 * polarAlpha θ₀ ^ 2 * Real.cos (2 * polarAlpha θ₀ * t) := by fun_prop
    have hlimP : Tendsto (fun n ↦ -2 * polarAlpha θ₀ ^ 2 * Real.cos (2 * polarAlpha θ₀ * seqPos n))
        atTop (𝓝 (-2 * polarAlpha θ₀ ^ 2)) := by
      simpa only [Function.comp_def, mul_zero, Real.cos_zero, mul_one] using
        hcontP.continuousAt.tendsto.comp htendP
    have hcontN : Continuous fun t : ℝ ↦
        -2 * polarBeta θ₀ ^ 2 * Real.cos (2 * polarBeta θ₀ * t) := by fun_prop
    have hlimN : Tendsto (fun n ↦ -2 * polarBeta θ₀ ^ 2 * Real.cos (2 * polarBeta θ₀ * seqNeg n))
        atTop (𝓝 (-2 * polarBeta θ₀ ^ 2)) := by
      simpa only [Function.comp_def, mul_zero, Real.cos_zero, mul_one] using
        hcontN.continuousAt.tendsto.comp htendN
    have h1 : deriv (deriv (polarPotential z₀ e₁ θ₀ ∘ γ)) 0 = -2 * polarAlpha θ₀ ^ 2 :=
      tendsto_nhds_unique (h2_cont.continuousAt.tendsto.comp htendP)
        (hlimP.congr' (Eventually.of_forall fun n ↦ by
          have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          exact (hpos_val ⟨lt_min (half_pos hθ.1) hpos,
            (min_le_left _ _).trans_lt (half_lt_self hθ.1)⟩).symm))
    have h2 : deriv (deriv (polarPotential z₀ e₁ θ₀ ∘ γ)) 0 = -2 * polarBeta θ₀ ^ 2 :=
      tendsto_nhds_unique (h2_cont.continuousAt.tendsto.comp htendN)
        (hlimN.congr' (Eventually.of_forall fun n ↦ by
          have hm : min (Real.pi / 2) (((n : ℝ) + 1)⁻¹) ≤ Real.pi / 2 := min_le_left _ _
          have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          exact (hneg_val ⟨by linarith [Real.pi_pos],
            neg_lt_zero.mpr (lt_min (half_pos Real.pi_pos) hpos)⟩).symm))
    exact hne ((polarBeta_eq_polarAlpha_iff hθ).mp
      (by nlinarith [polarAlpha_pos hθ, polarBeta_pos hθ]))
  · rintro rfl
    have heq : polarPotential z₀ e₁ Real.pi = fun ξ ↦ (1 / 2 : ℝ) * ⟪e₁, ξ - z₀⟫ * ‖ξ - z₀‖ := by
      funext ξ; rw [polarPotential_def]
      by_cases hξ : ξ = z₀
      · simp [hξ]
      · have hw : ξ - z₀ ≠ 0 := sub_ne_zero.mpr hξ
        have hprof : ∀ θ, hProfile Real.pi θ = Real.cos θ := fun θ ↦ by
          obtain ⟨k, hk⟩ := shift_Ico θ
          have hper : hProfile Real.pi θ = hProfile Real.pi (θ - (k : ℝ) * (2 * Real.pi)) := by
            simpa [sub_eq_add_neg, zsmul_eq_mul] using
              ((hProfile_periodic Real.pi).int_mul (-k) θ).symm
          have hcos_per : Real.cos θ = Real.cos (θ - (k : ℝ) * (2 * Real.pi)) := by
            simpa [sub_eq_add_neg, zsmul_eq_mul] using (Real.cos_periodic.int_mul (-k) θ).symm
          have ha : polarAlpha Real.pi = 1 / 2 := by rw [polarAlpha_def]; field_simp
          have hb : polarBeta Real.pi = 1 / 2 := by rw [polarBeta_def, ha]; norm_num
          rw [hper, hcos_per]
          by_cases hlt : θ - (k : ℝ) * (2 * Real.pi) < Real.pi
          · rw [hProfile_eq_cos_alpha hk.1 hlt le_rfl, ha]; ring_nf
          · rw [hProfile_eq_cos_beta Real.pi_pos.le (not_lt.mp hlt) hk.2, hb,
              show 2 * (1 / 2 : ℝ) * (2 * Real.pi - (θ - (k : ℝ) * (2 * Real.pi))) =
                2 * Real.pi - (θ - (k : ℝ) * (2 * Real.pi)) by ring,
              Real.cos_two_pi_sub]
        have hcos : Real.cos (polarAngle e₁ (ξ - z₀)) = ⟪e₁, ξ - z₀⟫ / ‖ξ - z₀‖ := by
          have hz : polarComplex e₁ (ξ - z₀) ≠ 0 :=
            norm_ne_zero_iff.mp (by rw [norm_polarComplex e₁ he₁]; exact norm_ne_zero_iff.mpr hw)
          rw [cos_polarAngle, Complex.cos_arg hz, norm_polarComplex e₁ he₁]; rfl
        rw [hprof, hcos]; field_simp [norm_ne_zero_iff.mpr hw]
    rw [heq]; intro ξ hξ
    have hns : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - z₀‖) =
        fun x ↦ √⟪x - z₀, x - z₀⟫ := funext fun x ↦ by
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    have hpos : ⟪ξ - z₀, ξ - z₀⟫ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hξ))
    have hcd_n : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - z₀‖) ξ := by
      rw [hns]
      exact (Real.contDiffAt_sqrt hpos).comp ξ
        ((contDiffAt_id.sub contDiffAt_const).inner ℝ (contDiffAt_id.sub contDiffAt_const))
    exact ((contDiffAt_const.mul ((innerSL ℝ e₁).contDiff.contDiffAt.comp ξ
      (contDiffAt_id.sub contDiffAt_const))).mul hcd_n).contDiffWithinAt

/-- Right-angle ($\theta_0 = \pi/2$) counterexample showing $\alpha = 1 \ne 1/3 = \beta$ and
`HasOneLipGrad`, while `polarPotential` fails to be $C^2$ both on $\mathbb{R}^2$ and on
$\mathbb{R}^2 \setminus \{z_0\}$. -/
theorem erratum_lemma4_5_not_contDiff_two_at_right_angle (z₀ : EuclideanSpace ℝ (Fin 2))
    {e₁ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1) :
    polarAlpha (Real.pi / 2) = 1 ∧
      polarBeta (Real.pi / 2) = 1 / 3 ∧
      polarAlpha (Real.pi / 2) ≠ polarBeta (Real.pi / 2) ∧
      MeasureTheory.HasOneLipGrad (polarPotential z₀ e₁ (Real.pi / 2)) ∧
      ¬ ContDiff ℝ 2 (polarPotential z₀ e₁ (Real.pi / 2)) ∧
      ¬ ContDiffOn ℝ 2 (polarPotential z₀ e₁ (Real.pi / 2)) {z₀}ᶜ := by
  have hθ : (Real.pi / 2 : ℝ) ∈ Set.Ioc 0 Real.pi :=
    ⟨half_pos Real.pi_pos, half_le_self Real.pi_pos.le⟩
  refine ⟨polarAlpha_pi_div_two, polarBeta_pi_div_two, by norm_num,
    (hasOneLipGrad_polarPotential_iff z₀ he₁ hθ).mpr le_rfl,
    not_contDiff_two_polarPotential z₀ he₁ hθ, ?_⟩
  rw [contDiffOn_two_polarPotential_compl_singleton_iff z₀ he₁ hθ]; linarith [Real.pi_pos]

end PolarRegularity

end Papers.arxiv_2412_00516
