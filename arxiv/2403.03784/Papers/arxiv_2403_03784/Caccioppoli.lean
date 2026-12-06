/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqing Wang, Yuan Zhou, "A quantitative
   second order Sobolev regularity for (inhmogeneous) normalized $p(\cdot)$-Laplace equations",
   arXiv:2403.03784v1, https://arxiv.org/abs/2403.03784. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.NormalizedPLaplace.Viscosity
public import Papers.arxiv_2403_03784.CaccioppoliPointwise
public import Papers.arxiv_2403_03784.Defs

import PaperLib.Analysis.PDE.NormalizedPLaplace.Sigma2Continuity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Section 3 (Part 2): Integral Caccioppoli $\sigma_2$-Estimate and Concentric-Ball Cutoff

Establishes the integral Caccioppoli inequality (`\eqref{eq4.2}`), paper-level **Lemma 3.1**
(`lem3_1_sigma2_and_caccioppoli`), the smooth radial ball cutoff with $\|\nabla \varphi\| \le 8/R$
(`exists_contDiff_ball_cutoff`), and the concentric-ball Caccioppoli estimate (`\eqref{vepsupper}`,
`setIntegral_frobeniusNorm_sq_jacobianMatrix_powerGradient_halfBall_le`) of Wang–Zhou
(`arXiv:2403.03784v1`).

## Main declarations

* `Papers.arxiv_2403_03784.setIntegral_frobeniusNorm_sq_jacobianMatrix_powerGradient_mul_sq_le`.
* `Papers.arxiv_2403_03784.lem3_1_sigma2_and_caccioppoli`.
* `Papers.arxiv_2403_03784.exists_contDiff_ball_cutoff`.
* `Papers.arxiv_2403_03784.setIntegral_frobeniusNorm_sq_jacobianMatrix_powerGradient_halfBall_le`.

## Source correspondence

* Section 3, Lemma 3.1 (`\label{lem3-1}`, `\eqref{neq3.1}`, `\eqref{eq4.2}`, `main.tex` L1113–1180;
  `lem3_1_sigma2_and_caccioppoli` omits the unused smoothness hypothesis $p \in C^\infty(B)$ once
  $v \in C^2(B)$ is a classical solution) and Section 4 concentric-ball cutoff (`\eqref{vepsupper}`,
  `main.tex` L1617–1625) of `arXiv:2403.03784v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_03784

open Filter InnerProductSpace MeasureTheory Metric NormalizedPLaplace PaperLib.Curvilinear
  PaperLib.NormalizedPLaplace Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian Matrix
  Matrix.Norms.Frobenius RealInnerProductSpace Topology

noncomputable section

section IntegralCaccioppoli

private lemma regSolution_mono {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω₁ Ω₂ : Set E} {p g : E → ℝ} {ε : ℝ} {v : E → ℝ}
    (hv : IsClassicalRegNormalizedPLaplaceSolution Ω₂ p g ε v) (hsub : Ω₁ ⊆ Ω₂) :
    IsClassicalRegNormalizedPLaplaceSolution Ω₁ p g ε v := by
  rw [isClassicalRegNormalizedPLaplaceSolution_iff] at hv ⊢
  exact ⟨hv.1.mono hsub, fun x hx ↦ hv.2 x (hsub hx)⟩

private lemma continuous_mul_of_tsupport_subset {E : Type*} [TopologicalSpace E]
    {U : Set E} (hU : IsOpen U) {f χ : E → ℝ}
    (hf : ContinuousOn f U) (hχ : Continuous χ) (hχ_sub : tsupport χ ⊆ U) :
    Continuous (fun x ↦ f x * χ x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact (hf.continuousAt (hU.mem_nhds hx)).mul hχ.continuousAt
  · have h0 : (fun y ↦ f y * χ y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hχ_sub h)] with y hy
      simp [hy]
    exact continuousAt_const.congr h0.symm

private lemma integrableOn_mul_of_tsupport_subset {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f χ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f U) (hχ : Continuous χ)
    (hχ_supp : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U) :
    IntegrableOn (fun x ↦ f x * χ x) U volume :=
  ((continuous_mul_of_tsupport_subset hU hf hχ hχ_sub).integrable_of_hasCompactSupport
    hχ_supp.mul_left).integrableOn

lemma contDiffOn_coord_of_contDiffOn {n : ℕ} {k : WithTop ℕ∞}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffOn ℝ k F U) (i : Fin n) :
    ContDiffOn ℝ k (fun x ↦ F x i) U := by
  have hproj : (fun x ↦ F x i) = (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) ∘ F := by
    ext x; simp [EuclideanSpace.inner_single_left]
  rw [hproj]
  exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp_contDiffOn hF

lemma continuousOn_jacobianMatrix_apply {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffOn ℝ 1 F U) (i j : Fin n) :
    ContinuousOn (fun x ↦ jacobianMatrix F x i j) U := by
  simpa only [PaperLib.Curvilinear.jacobianMatrix_apply,
      PaperLib.Curvilinear.partialDeriv_eq_fderiv] using
    ((contDiffOn_coord_of_contDiffOn hF i).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      continuousOn_const

private lemma continuousOn_frobeniusNorm_sq_jacobianMatrix {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiffOn ℝ 1 F U) :
    ContinuousOn (fun x ↦ frobeniusNorm (jacobianMatrix F x) ^ 2) U := by
  simp only [frobeniusNorm_sq]
  exact continuousOn_finsetSum Finset.univ fun i _ ↦
    continuousOn_finsetSum Finset.univ fun j _ ↦
      (continuousOn_jacobianMatrix_apply hU hF i j).pow 2

/-- Integral Caccioppoli inequality for classical $C^2$ solutions to the regularized normalized
$p(\cdot)$-Laplace equation against a compactly supported $C^2$ cutoff $\varphi$. -/
theorem setIntegral_frobeniusNorm_sq_jacobianMatrix_powerGradient_mul_sq_le
    {n : ℕ} (hn : 2 ≤ n) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {p g : EuclideanSpace ℝ (Fin n) → ℝ} {ε β t_minus t_plus : ℝ}
    (hε : 0 < ε) (ht_minus : 1 < t_minus) (ht_plus : t_minus ≤ t_plus)
    (hp : ∀ x ∈ U, t_minus ≤ p x ∧ p x ≤ t_plus) (hβ : betaStar n t_plus < β)
    (hg : ContinuousOn g U)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : IsClassicalRegNormalizedPLaplaceSolution U p g ε v)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ U)
    (c : EuclideanSpace ℝ (Fin n)) :
    ∫ x in U,
        frobeniusNorm (jacobianMatrix (fun y ↦ powerGradient β ε (∇ v y)) x) ^ 2 * φ x ^ 2 ≤
      caccioppoliConst t_minus t_plus n β *
        ((∫ x in U, ‖powerGradient β ε (∇ v x) - c‖ ^ 2 * ‖∇ φ x‖ ^ 2) +
          ∫ x in U, (‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2 * φ x ^ 2) := by
  set F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ powerGradient β ε (∇ v y)
  have hv_cd : ContDiffOn ℝ 2 v U := (isClassicalRegNormalizedPLaplaceSolution_iff.mp hv).1
  have hF : ContDiffOn ℝ 1 F U := contDiffOn_powerGradient_gradient β hε hU hv_cd
  have hgrad_cont : ContinuousOn (∇ v) U := fun x hx ↦
    ((hv_cd.contDiffAt (hU.mem_nhds hx)).gradient_right (m := 1) le_rfl).continuousAt
      |>.continuousWithinAt
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hφ2_tsupp : tsupport (fun x ↦ φ x ^ 2) ⊆ tsupport φ := by
    refine closure_minimal (fun x hx ↦ subset_tsupport φ ?_) (isClosed_tsupport φ)
    intro h0; exact hx (by simp [h0])
  have hφ2_supp : HasCompactSupport (fun x ↦ φ x ^ 2) :=
    hφ_supp.of_isClosed_subset (isClosed_tsupport _) hφ2_tsupp
  have hφ2_sub : tsupport (fun x ↦ φ x ^ 2) ⊆ U := hφ2_tsupp.trans hφ_sub
  have hfrob_cont : ContinuousOn (fun x ↦ frobeniusNorm (jacobianMatrix F x) ^ 2) U :=
    continuousOn_frobeniusNorm_sq_jacobianMatrix hU hF
  have hσ₂_cont : ContinuousOn (fun x ↦ sigma2Matrix (jacobianMatrix F x)) U := by
    simp only [sigma2Matrix_def]
    refine ContinuousOn.neg (continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_finsetSum Finset.univ fun j _ ↦ ?_)
    split_ifs
    · exact ((continuousOn_jacobianMatrix_apply hU hF i i).mul
        (continuousOn_jacobianMatrix_apply hU hF j j)).sub
        ((continuousOn_jacobianMatrix_apply hU hF i j).mul
          (continuousOn_jacobianMatrix_apply hU hF j i))
    · exact continuousOn_const
  have hrhs_cont : ContinuousOn (fun x ↦ (‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2) U :=
    (((hgrad_cont.norm.pow 2).add continuousOn_const).rpow_const
      fun x _ ↦ Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) hε).ne').mul
      ((hg.sub hv_cd.continuousOn).pow 2)
  have hint_frob : IntegrableOn (fun x ↦ frobeniusNorm (jacobianMatrix F x) ^ 2 * φ x ^ 2) U
      volume :=
    integrableOn_mul_of_tsupport_subset hU hfrob_cont (hφ.continuous.pow 2) hφ2_supp hφ2_sub
  have hint_σ₂ : IntegrableOn (fun x ↦ sigma2Matrix (jacobianMatrix F x) * φ x ^ 2) U volume :=
    integrableOn_mul_of_tsupport_subset hU hσ₂_cont (hφ.continuous.pow 2) hφ2_supp hφ2_sub
  have hint_rhs : IntegrableOn (fun x ↦ (‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2 * φ x ^ 2) U
      volume :=
    integrableOn_mul_of_tsupport_subset hU hrhs_cont (hφ.continuous.pow 2) hφ2_supp hφ2_sub
  set C_star := caccioppoliSigma2Const t_minus t_plus n β
  set C_rhs := caccioppoliRhsConst t_minus t_plus n β
  have hC_star_pos : 0 < C_star := caccioppoliSigma2Const_pos t_minus t_plus n β
  have hpt_lem := frobeniusNorm_sq_jacobianMatrix_powerGradient_le_sigma2_add_rhs
    hn hU hε ht_minus ht_plus hp hβ hv
  have hint_step1 : ∫ x in U, frobeniusNorm (jacobianMatrix F x) ^ 2 * φ x ^ 2 ≤
      C_star * (∫ x in U, sigma2Matrix (jacobianMatrix F x) * φ x ^ 2) +
        C_rhs * ∫ x in U, (‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2 * φ x ^ 2 := by
    have hsum_int : IntegrableOn
        (fun x ↦ C_star * (sigma2Matrix (jacobianMatrix F x) * φ x ^ 2) +
          C_rhs * ((‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2 * φ x ^ 2)) U volume :=
      (hint_σ₂.const_mul C_star).add (hint_rhs.const_mul C_rhs)
    have hmono := setIntegral_mono_on hint_frob hsum_int hU.measurableSet fun x hx ↦ by
      have hm := mul_le_mul_of_nonneg_right (hpt_lem x hx) (sq_nonneg (φ x))
      change frobeniusNorm (jacobianMatrix F x) ^ 2 * φ x ^ 2 ≤ _ at hm
      linarith
    rwa [integral_add (hint_σ₂.const_mul C_star) (hint_rhs.const_mul C_rhs),
      integral_const_mul, integral_const_mul] at hmono
  have hη_abs : 0 < 1 / (2 * C_star) := div_pos one_pos (by positivity)
  have habs_σ₂ := abs_setIntegral_sigma2Matrix_powerGradient_mul_sq_le β hε hU hv_cd hφ1 hφ_supp
    hφ_sub c hη_abs
  have hle_abs : ∫ x in U, sigma2Matrix (jacobianMatrix F x) * φ x ^ 2 ≤
      |∫ x in U, sigma2Matrix (jacobianMatrix F x) * φ x ^ 2| := le_abs_self _
  have hibp_bound : C_star * (∫ x in U, sigma2Matrix (jacobianMatrix F x) * φ x ^ 2) ≤
      (1 / 2 : ℝ) * (∫ x in U, frobeniusNorm (jacobianMatrix F x) ^ 2 * φ x ^ 2) +
        2 * ((n : ℝ) + 1) ^ 2 * C_star ^ 2 * (∫ x in U, ‖F x - c‖ ^ 2 * ‖∇ φ x‖ ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left (hle_abs.trans habs_σ₂) hC_star_pos.le
    have hc1 : C_star * (1 / (2 * C_star)) = 1 / 2 := by field_simp [hC_star_pos.ne']
    have hc2 : C_star * (((n : ℝ) + 1) ^ 2 / (1 / (2 * C_star))) =
        2 * ((n : ℝ) + 1) ^ 2 * C_star ^ 2 := by field_simp [hC_star_pos.ne']
    calc C_star * (∫ x in U, sigma2Matrix (jacobianMatrix F x) * φ x ^ 2)
        ≤ C_star * ((1 / (2 * C_star)) *
              (∫ x in U, frobeniusNorm (jacobianMatrix F x) ^ 2 * φ x ^ 2) +
            (((n : ℝ) + 1) ^ 2 / (1 / (2 * C_star))) *
              ∫ x in U, ‖F x - c‖ ^ 2 * ‖∇ φ x‖ ^ 2) := hm
      _ = (C_star * (1 / (2 * C_star))) *
              (∫ x in U, frobeniusNorm (jacobianMatrix F x) ^ 2 * φ x ^ 2) +
            (C_star * (((n : ℝ) + 1) ^ 2 / (1 / (2 * C_star)))) *
              ∫ x in U, ‖F x - c‖ ^ 2 * ‖∇ φ x‖ ^ 2 := by ring
      _ = _ := by rw [hc1, hc2]
  have hI₁_nn : 0 ≤ ∫ x in U, ‖F x - c‖ ^ 2 * ‖∇ φ x‖ ^ 2 :=
    setIntegral_nonneg hU.measurableSet fun _ _ ↦ by positivity
  have hI₂_nn : 0 ≤ ∫ x in U, (‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2 * φ x ^ 2 :=
    setIntegral_nonneg hU.measurableSet fun _ _ ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) β) (sq_nonneg _)) (sq_nonneg _)
  have hc1 : 4 * ((n : ℝ) + 1) ^ 2 * C_star ^ 2 ≤ caccioppoliConst t_minus t_plus n β := by
    have hn_sq : 4 * ((n : ℝ) + 1) ^ 2 ≤ 8 * ((n : ℝ) ^ 2 + 1) := by
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    calc 4 * ((n : ℝ) + 1) ^ 2 * C_star ^ 2
        ≤ 8 * ((n : ℝ) ^ 2 + 1) * C_star ^ 2 :=
          mul_le_mul_of_nonneg_right hn_sq (sq_nonneg _)
      _ ≤ caccioppoliConst t_minus t_plus n β := by
          rw [caccioppoliConst_def]; exact le_max_left _ _
  have hc2 : 2 * C_rhs ≤ caccioppoliConst t_minus t_plus n β := by
    rw [caccioppoliConst_def]; exact le_max_right _ _
  have hm1 := mul_le_mul_of_nonneg_right hc1 hI₁_nn
  have hm2 := mul_le_mul_of_nonneg_right hc2 hI₂_nn
  linarith

/-- Combined pointwise $\sigma_2$ estimate and integral Caccioppoli inequality on a ball
$B(z, R) \subset \mathbb{R}^n$ ($n \ge 2$, $R > 0$) for classical $C^2(B(z, R))$ solutions $v$ to
$-\Delta v - (p(x) - 2)\frac{\Delta_\infty v}{\|\nabla v\|^2 + \varepsilon} + v = g$ with
$g \in C^\infty(B(z, R))$, $\varepsilon \in (0, 1)$, $1 < t_- \le p(x) \le t_+$ on $B(z, R)$, and
$\beta > \beta_\star(n, t_+)$, with explicit constants $\ge 1$ depending only on
$(t_-, t_+, n, \beta)$. -/
theorem lem3_1_sigma2_and_caccioppoli {n : ℕ} (hn : 2 ≤ n)
    (z : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {p g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_smooth : ContDiffOn ℝ ∞ g (ball z R))
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : IsClassicalRegNormalizedPLaplaceSolution (ball z R) p g ε v)
    {t_minus t_plus β : ℝ} (ht_minus : 1 < t_minus)
    (hp_bnd : ∀ x ∈ ball z R, t_minus ≤ p x ∧ p x ≤ t_plus)
    (hβ : betaStar n t_plus < β) :
    let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun y ↦ powerGradient β ε (∇ v y)
    1 ≤ caccioppoliSigma2Const t_minus t_plus n β ∧
      1 ≤ caccioppoliRhsConst t_minus t_plus n β ∧
      1 ≤ caccioppoliConst t_minus t_plus n β ∧
      (∀ x ∈ ball z R,
        frobeniusNorm (jacobianMatrix F x) ^ 2 ≤
          caccioppoliSigma2Const t_minus t_plus n β * sigma2Matrix (jacobianMatrix F x) +
            caccioppoliRhsConst t_minus t_plus n β * (‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2) ∧
      ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n)),
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball z R →
          ∫ x in ball z R, frobeniusNorm (jacobianMatrix F x) ^ 2 * φ x ^ 2 ≤
            caccioppoliConst t_minus t_plus n β *
              ((∫ x in ball z R, ‖F x - c‖ ^ 2 * ‖∇ φ x‖ ^ 2) +
                ∫ x in ball z R, (‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2 * φ x ^ 2) := by
  intro F
  have ht_plus : t_minus ≤ t_plus :=
    (hp_bnd z (mem_ball_self hR)).1.trans (hp_bnd z (mem_ball_self hR)).2
  refine ⟨one_le_caccioppoliSigma2Const t_minus t_plus n β,
    one_le_caccioppoliRhsConst t_minus t_plus n β,
    one_le_caccioppoliConst t_minus t_plus n β,
    frobeniusNorm_sq_jacobianMatrix_powerGradient_le_sigma2_add_rhs hn isOpen_ball hε.1 ht_minus
      ht_plus hp_bnd hβ hv,
    fun φ c hφ hφc hφB ↦ setIntegral_frobeniusNorm_sq_jacobianMatrix_powerGradient_mul_sq_le hn
      isOpen_ball hε.1 ht_minus ht_plus hp_bnd hβ hg_smooth.continuousOn hv
      (hφ.of_le (by simp)) hφc hφB c⟩

end IntegralCaccioppoli

/-! ### Section 4: Smooth Radial Ball Cutoff and Concentric-Ball Caccioppoli Estimate -/

section ConcentricBalls

/-- For any center $z \in \mathbb{R}^n$ and radius $R > 0$, there exists a smooth compactly
supported radial cutoff $\varphi : \mathbb{R}^n \to \mathbb{R}$ with
$\mathrm{tsupport}\,\varphi \subseteq B(z, \frac{3}{4} R)$, $0 \le \varphi \le 1$ everywhere,
$\varphi = 1$ on $B(z, \frac{1}{2} R)$, and $\|\nabla \varphi(x)\| \le 8 / R$ everywhere. -/
theorem exists_contDiff_ball_cutoff {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ Metric.ball z ((3 / 4 : ℝ) * R) ∧
        (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
        (∀ x ∈ Metric.ball z ((1 / 2 : ℝ) * R), φ x = 1) ∧
        (∀ x, ‖∇ φ x‖ ≤ 8 / R) := by
  set a : ℝ := ((1 / 2 : ℝ) * R) ^ 2
  set b : ℝ := ((11 / 16 : ℝ) * R) ^ 2
  set τ : ℝ := 16 / (3 * R ^ 2)
  have hab : a < b := by dsimp only [a, b]; nlinarith [sq_pos_of_pos hR]
  have hvτ : (1 : ℝ) < τ * (b - a) := by
    have hcalc : τ * (b - a) = 19 / 16 := by
      dsimp only [a, b, τ]; field_simp [hR.ne']; norm_num
    rw [hcalc]; norm_num
  obtain ⟨μ, hμ_cd, hμ_anti, hμ_nn, hμ_zero, hμ_one, hμ_deriv_le, hμ_deriv_zero⟩ :=
    TauCeti.exists_contDiff_antitone_cutoff_abs_deriv_le hab zero_le_one hvτ
  set φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ μ (‖x - z‖ ^ 2)
  have hφ_cd : ContDiff ℝ ∞ φ := hμ_cd.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have htsupp_cb : tsupport φ ⊆ Metric.closedBall z ((11 / 16 : ℝ) * R) := by
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hgt
    push Not at hgt
    exact hx (hμ_zero _ (pow_le_pow_left₀ (by positivity) hgt.le 2))
  have hφ_supp : HasCompactSupport φ :=
    (isCompact_closedBall z ((11 / 16 : ℝ) * R)).of_isClosed_subset (isClosed_tsupport φ) htsupp_cb
  have hφ_sub : tsupport φ ⊆ Metric.ball z ((3 / 4 : ℝ) * R) :=
    htsupp_cb.trans (Metric.closedBall_subset_ball (by linarith))
  have hμ0 : μ 0 = 1 := hμ_one 0 (by positivity)
  refine ⟨φ, hφ_cd, hφ_supp, hφ_sub, fun x ↦ ⟨hμ_nn _, (hμ_anti (sq_nonneg _)).trans_eq hμ0⟩,
    fun x hx ↦ ?_, fun x ↦ ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hx
    exact hμ_one _ (pow_le_pow_left₀ (norm_nonneg _) hx.le 2)
  · have hgrad : ∇ φ x = (2 * deriv μ (‖x - z‖ ^ 2)) • (x - z) := by
      have hdμ : HasDerivAt μ (deriv μ (‖x - z‖ ^ 2)) (‖x - z‖ ^ 2) :=
        ((hμ_cd.differentiable (by simp)) (‖x - z‖ ^ 2)).hasDerivAt
      have hcomp := HasDerivAt.comp_hasGradientAt (g := fun y ↦ ‖y - z‖ ^ 2) hdμ
        (TauCeti.hasGradientAt_norm_sq_sub z x)
      refine hcomp.gradient.trans ?_
      rw [smul_smul]
      congr 1; ring
    rw [hgrad, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
    rcases le_or_gt ‖x - z‖ ((3 / 4 : ℝ) * R) with hle | hgt
    · calc 2 * |deriv μ (‖x - z‖ ^ 2)| * ‖x - z‖
          ≤ 2 * τ * ((3 / 4 : ℝ) * R) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hμ_deriv_le _) zero_le_two) hle
              (norm_nonneg _) (by positivity)
        _ = 8 / R := by dsimp only [τ]; field_simp [hR.ne']; ring
    · have hnot : ‖x - z‖ ^ 2 ∉ Set.Ioo a b := fun hmem ↦ by
        have hb_lt : b < ‖x - z‖ ^ 2 :=
          (pow_lt_pow_left₀ (by linarith : (11 / 16 : ℝ) * R < (3 / 4 : ℝ) * R)
            (by positivity) two_ne_zero).trans
            (pow_lt_pow_left₀ hgt (by positivity) two_ne_zero)
        linarith [hmem.2]
      rw [hμ_deriv_zero _ hnot, abs_zero, mul_zero, zero_mul]
      positivity

/-- Concentric-ball Caccioppoli inequality on $\frac{1}{2} B(z, R)$ vs. $\frac{3}{4} B(z, R)$ for
classical $C^2$ solutions to the regularized normalized $p(\cdot)$-Laplace equation on $B(z, R)$
($R > 0$). -/
theorem setIntegral_frobeniusNorm_sq_jacobianMatrix_powerGradient_halfBall_le
    {n : ℕ} (hn : 2 ≤ n) (z : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {p g : EuclideanSpace ℝ (Fin n) → ℝ} {ε β t_minus t_plus : ℝ}
    (hε : 0 < ε) (ht_minus : 1 < t_minus) (ht_plus : t_minus ≤ t_plus)
    (hp : ∀ x ∈ Metric.ball z R, t_minus ≤ p x ∧ p x ≤ t_plus)
    (hβ : betaStar n t_plus < β) (hg : ContinuousOn g (Metric.ball z R))
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : IsClassicalRegNormalizedPLaplaceSolution (Metric.ball z R) p g ε v)
    (c : EuclideanSpace ℝ (Fin n)) :
    ∫ x in Metric.ball z ((1 / 2 : ℝ) * R),
        frobeniusNorm (jacobianMatrix (fun y ↦ powerGradient β ε (∇ v y)) x) ^ 2 ≤
      2 ^ 6 * caccioppoliConst t_minus t_plus n β *
        ((1 / R ^ 2) *
            (∫ x in Metric.ball z ((3 / 4 : ℝ) * R), ‖powerGradient β ε (∇ v x) - c‖ ^ 2) +
          ∫ x in Metric.ball z ((3 / 4 : ℝ) * R),
            (‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2) := by
  set B₁₂ := Metric.ball z ((1 / 2 : ℝ) * R)
  set B₃₄ := Metric.ball z ((3 / 4 : ℝ) * R)
  set CB₃₄ := Metric.closedBall z ((3 / 4 : ℝ) * R)
  set F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ powerGradient β ε (∇ v y)
  have hB₁₂_sub : B₁₂ ⊆ B₃₄ := Metric.ball_subset_ball (by linarith)
  have hCB₃₄_sub : CB₃₄ ⊆ Metric.ball z R := Metric.closedBall_subset_ball (by linarith)
  have hB₃₄_sub : B₃₄ ⊆ Metric.ball z R := Metric.ball_subset_closedBall.trans hCB₃₄_sub
  have hCB_cpt : IsCompact CB₃₄ := isCompact_closedBall z ((3 / 4 : ℝ) * R)
  obtain ⟨φ, hφ_cd, hφ_supp, hφ_sub, hφ_bnd, hφ_one, hφ_grad⟩ :=
    exists_contDiff_ball_cutoff z hR
  have hφ2 : ContDiff ℝ 2 φ := hφ_cd.of_le (by simp)
  have hcacc := setIntegral_frobeniusNorm_sq_jacobianMatrix_powerGradient_mul_sq_le
    hn Metric.isOpen_ball hε ht_minus ht_plus (fun x hx ↦ hp x (hB₃₄_sub hx)) hβ
    (hg.mono hB₃₄_sub) (regSolution_mono hv hB₃₄_sub) hφ2 hφ_supp hφ_sub c
  have hv_cd : ContDiffOn ℝ 2 v (Metric.ball z R) :=
    (isClassicalRegNormalizedPLaplaceSolution_iff.mp hv).1
  have hF_cd : ContDiffOn ℝ 1 F (Metric.ball z R) :=
    contDiffOn_powerGradient_gradient β hε Metric.isOpen_ball hv_cd
  have hgrad_cont : ContinuousOn (∇ v) (Metric.ball z R) := fun x hx ↦
    ((hv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).gradient_right (m := 1) le_rfl)
      |>.continuousAt.continuousWithinAt
  have hfrob_cont : ContinuousOn (fun x ↦ frobeniusNorm (jacobianMatrix F x) ^ 2)
      (Metric.ball z R) :=
    continuousOn_frobeniusNorm_sq_jacobianMatrix Metric.isOpen_ball hF_cd
  have hrhs_cont : ContinuousOn (fun x ↦ (‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2)
      (Metric.ball z R) :=
    (((hgrad_cont.norm.pow 2).add continuousOn_const).rpow_const
      fun x _ ↦ Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) hε).ne').mul
      ((hg.sub hv_cd.continuousOn).pow 2)
  have hint_on : ∀ {h : EuclideanSpace ℝ (Fin n) → ℝ}, ContinuousOn h (Metric.ball z R) →
      IntegrableOn h B₃₄ volume := fun hh ↦
    (hh.mono hCB₃₄_sub).integrableOn_compact hCB_cpt |>.mono_set Metric.ball_subset_closedBall
  have hdiff_cont : ContinuousOn (fun x ↦ ‖F x - c‖ ^ 2) (Metric.ball z R) :=
    ((hF_cd.continuousOn.sub (continuousOn_const (c := c))).norm).pow 2
  have hint_frob_B₃₄ : IntegrableOn
      (fun x ↦ frobeniusNorm (jacobianMatrix F x) ^ 2 * φ x ^ 2) B₃₄ volume :=
    hint_on (hfrob_cont.mul (hφ2.continuous.pow 2).continuousOn)
  have hint_diff_B₃₄ : IntegrableOn (fun x ↦ ‖F x - c‖ ^ 2) B₃₄ volume := hint_on hdiff_cont
  have hint_rhs_B₃₄ : IntegrableOn
      (fun x ↦ (‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2) B₃₄ volume := hint_on hrhs_cont
  have hint_diff_φ : IntegrableOn (fun x ↦ ‖F x - c‖ ^ 2 * ‖∇ φ x‖ ^ 2) B₃₄ volume :=
    hint_on (hdiff_cont.mul
      (((hφ2.of_le (by norm_num)).continuous_gradient one_ne_zero).norm.pow 2).continuousOn)
  have hint_rhs_φ : IntegrableOn
      (fun x ↦ (‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2 * φ x ^ 2) B₃₄ volume :=
    hint_on (hrhs_cont.mul (hφ2.continuous.pow 2).continuousOn)
  have hlhs : ∫ x in B₁₂, frobeniusNorm (jacobianMatrix F x) ^ 2 ≤
      ∫ x in B₃₄, frobeniusNorm (jacobianMatrix F x) ^ 2 * φ x ^ 2 := by
    have heq : ∫ x in B₁₂, frobeniusNorm (jacobianMatrix F x) ^ 2 =
        ∫ x in B₁₂, frobeniusNorm (jacobianMatrix F x) ^ 2 * φ x ^ 2 :=
      setIntegral_congr_fun measurableSet_ball fun x hx ↦ by rw [hφ_one x hx, one_pow, mul_one]
    rw [heq]
    exact setIntegral_mono_set hint_frob_B₃₄
      (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      hB₁₂_sub.eventuallySubset
  have hrhs1 : ∫ x in B₃₄, ‖F x - c‖ ^ 2 * ‖∇ φ x‖ ^ 2 ≤
      2 ^ 6 * ((1 / R ^ 2) * (∫ x in B₃₄, ‖F x - c‖ ^ 2)) := by
    have hmono := setIntegral_mono_on hint_diff_φ
      (hint_diff_B₃₄.const_mul ((8 / R) ^ 2)) measurableSet_ball fun x _ ↦ by
        calc ‖F x - c‖ ^ 2 * ‖∇ φ x‖ ^ 2
            ≤ ‖F x - c‖ ^ 2 * (8 / R) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hφ_grad x) 2)
                (sq_nonneg _)
          _ = (8 / R) ^ 2 * ‖F x - c‖ ^ 2 := mul_comm _ _
    rw [integral_const_mul] at hmono
    have h64 : (8 / R) ^ 2 = 2 ^ 6 * (1 / R ^ 2) := by ring
    rw [h64, mul_assoc] at hmono
    exact hmono
  have hrhs2 : ∫ x in B₃₄, (‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2 * φ x ^ 2 ≤
      2 ^ 6 * ∫ x in B₃₄, (‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2 := by
    have hmono : ∫ x in B₃₄, (‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2 * φ x ^ 2 ≤
        ∫ x in B₃₄, (‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2 :=
      setIntegral_mono_on hint_rhs_φ hint_rhs_B₃₄ measurableSet_ball fun x _ ↦
        mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg (by positivity) β) (sq_nonneg _))
          (by simpa using pow_le_pow_left₀ (hφ_bnd x).1 (hφ_bnd x).2 2)
    have hnn_int : 0 ≤ ∫ x in B₃₄, (‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun x _ ↦
        mul_nonneg (Real.rpow_nonneg (by positivity) β) (sq_nonneg _)
    linarith
  have hC_pos : 0 ≤ caccioppoliConst t_minus t_plus n β :=
    (caccioppoliConst_pos t_minus t_plus n β).le
  calc ∫ x in B₁₂, frobeniusNorm (jacobianMatrix F x) ^ 2
      ≤ ∫ x in B₃₄, frobeniusNorm (jacobianMatrix F x) ^ 2 * φ x ^ 2 := hlhs
    _ ≤ caccioppoliConst t_minus t_plus n β *
          ((∫ x in B₃₄, ‖F x - c‖ ^ 2 * ‖∇ φ x‖ ^ 2) +
            ∫ x in B₃₄, (‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2 * φ x ^ 2) := hcacc
    _ ≤ caccioppoliConst t_minus t_plus n β *
          (2 ^ 6 * ((1 / R ^ 2) * (∫ x in B₃₄, ‖F x - c‖ ^ 2)) +
            2 ^ 6 * ∫ x in B₃₄, (‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hrhs1 hrhs2) hC_pos
    _ = 2 ^ 6 * caccioppoliConst t_minus t_plus n β *
          ((1 / R ^ 2) * (∫ x in B₃₄, ‖F x - c‖ ^ 2) +
            ∫ x in B₃₄, (‖∇ v x‖ ^ 2 + ε) ^ β * (g x - v x) ^ 2) := by ring

end ConcentricBalls

end

end Papers.arxiv_2403_03784
